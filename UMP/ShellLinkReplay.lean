import UMP.ShellLinkDelta

/-! # From arbitrary sequences of masks to maintained components

A mask selects direct contacts and spokes. The update computes the
multiset difference of the two compressed record streams, then performs
the corresponding counted deletions and insertions on the nested forest.
-/

namespace UMP.Connect.Tower
variable {V W : Type} [DecidableEq V] [Fintype V] {b : Book V} {m : ℕ}

def Book.many (b : Book V) (inc : Bool) : List (Edge V) → Book V
  | [] => b
  | e :: t =>
    let a := b.many inc t
    a.set e (if inc then a.index.count e + 1 else a.index.count e - 1)

def Book.edit (b : Book V) (p : Edit V) := (b.many false p.lose).many true p.gain

theorem Account.many (h : Account b m) (inc : Bool) (es : List (Edge V)) :
    Account (b.many inc es) (m + es.length) := by
  induction es with
  | nil => exact h
  | cons e t ih => exact ih.set e _

theorem Account.edit (h : Account b m) (p : Edit V) :
    Account (b.edit p) (m+p.size) := by
  rw [Edit.size,← Nat.add_assoc]
  exact (h.many false _).many true _

theorem Book.many_count (b : Book V) (inc : Bool) (es : List (Edge V)) (a : Edge V) :
    (b.many inc es).index.count a =
      if inc then b.index.count a + es.count a else b.index.count a - es.count a := by
  induction es with
  | nil => simp [many]
  | cons e t ih =>
    simp only [many,set_count,List.count_cons,beq_iff_eq]
    by_cases eq : a = e
    · subst e
      cases inc <;> simp at ih ⊢ <;> omega
    · simp [eq,Ne.symm eq,ih]

theorem Book.delta_count (b : Book V) (p q : List (Edge V)) (a : Edge V)
    (h : b.index.count a = p.count a) :
    (b.edit (delta p q)).index.count a = q.count a := by
  simp only [edit,many_count,delta,h,List.count_diff,ite_true,Bool.false_eq_true,ite_false]
  omega

def off (V W : Type) : Mask V W := ⟨fun _ => false,fun _ _ => false⟩

def Book.change (b : Book V) (G : Graph V W) (order : List W) (p q : Mask V W) :=
  b.edit (delta ((p.clip G).records order) ((q.clip G).records order))

def play (G : Graph V W) (order : List W) (p : Mask V W) (b : Book V) :
    List (Mask V W) → Book V
  | [] => b
  | q :: t => play G order q (b.change G order p q) t

def changes (G : Graph V W) (order : List W) (p : Mask V W) :
    List (Mask V W) → ℕ
  | [] => 0
  | q :: t => changed G p q order + changes G order q t

def lastMask (p : Mask V W) : List (Mask V W) → Mask V W
  | [] => p
  | q :: t => lastMask q t

def run (G : Graph V W) (order : List W) (xs : List (Mask V W)) :=
  play G order (off V W) (start V) xs

variable [Fintype W] {G : Graph V W} {p : Mask V W} {order : List W}

omit [Fintype V] in
theorem mass_records (G : Graph V W) (hn : order.Nodup) (all : ∀ w, w ∈ order)
    (a : Edge V) : (G.records order).count a = G.mass a := by
  have e := (G.build_spec order hn all).weight a
  rw [Graph.build,Index.addAll_count] at e
  exact (Nat.zero_add _).symm.trans e

theorem change_spec (h : Account b m) (ok : Maintains (p.clip G) b.index)
    (hn : order.Nodup) (all : ∀ w, w ∈ order) (q : Mask V W) :
    let z := b.change G order p q
    Account z (m + 3*changed G p q order) ∧ Maintains (q.clip G) z.index := by
  intro z
  have acc : Account z (m + 3*changed G p q order) :=
    (h.edit _).more (Nat.add_le_add_left (changed_bound G p q order) _)
  refine ⟨acc,acc.correct,?_⟩
  intro a
  exact (b.delta_count _ _ a ((ok.weight a).trans (mass_records _ hn all a).symm)).trans
    (mass_records _ hn all a)

theorem play_spec (h : Account b m) (ok : Maintains (p.clip G) b.index)
    (hn : order.Nodup) (all : ∀ w, w ∈ order) (xs : List (Mask V W)) :
    let z := play G order p b xs
    Account z (m + 3*changes G order p xs) ∧
      Maintains ((lastMask p xs).clip G) z.index := by
  induction xs generalizing p b m with
  | nil => simpa [play,changes,lastMask] using And.intro h ok
  | cons q t ih =>
    obtain ⟨a,c⟩ := change_spec h ok hn all q
    simp only [play,changes,lastMask,Nat.mul_add,← Nat.add_assoc]
    exact ih a c

theorem run_spec (G : Graph V W) (hn : order.Nodup) (all : ∀ w, w ∈ order)
    (xs : List (Mask V W)) :
    let z := run G order xs
    Maintains ((lastMask (off V W) xs).clip G) z.index ∧
      Good (cap V) 0 z.index.view z.levels ∧ z.levels.length = depth V ∧
      z.cost ≤ 9*depth V*changes G order (off V W) xs := by
  have init : Maintains ((off V W).clip G) (start V).index := by
    have eq : (off V W).clip G = blank V W := by simp [Mask.clip,off,blank]
    rw [eq]
    exact blank_maintains
  obtain ⟨a,c⟩ := play_spec start_ok init hn all xs
  exact ⟨c,a.good,a.len,a.total.trans_eq (by ring)⟩

end UMP.Connect.Tower
