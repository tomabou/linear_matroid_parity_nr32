import UMP.UnitCutRead

/-! # Direct lookup of the least containing cut and its physical list -/
namespace UMP.UnitSearch
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Dictionary Augment Cover Finset

variable {V F : Type} {x b : V} {q : Page V} {i : ℕ} {l : List (Page V)}

def earliest (x : V) : List (Page V) → List V
  | [] => []
  | a::l =>
    match a.owner x with
    | some b => a.groups b
    | none => earliest x l

theorem earliest_eq (hit : l[i]? = some q) (own : q.owner x = some b)
    (prior : ∀ h < i, ∀ a, l[h]? = some a → a.owner x = none) :
    earliest x l = q.groups b := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp at hit
    | cons a l => cases Option.some.inj hit; rw [earliest,own]
  | succ i ih =>
    cases l with
    | nil => simp at hit
    | cons a l =>
      rw [earliest,prior 0 (by omega) a rfl]
      exact ih (l := l) hit (fun h p => prior (h+1) (by omega))

variable {n r N j : ℕ} {s : Selection n} {Z : Finset (Fin r)}
    {H : Finset (Node n r N)} {t : State (Node n r N) F}
    {book : List (Page (Node n r N))} {e : Node n r N × Node n r N}

theorem in_cuts :
    H ∈ cuts s Z t j ↔ H ∈ t.cuts ∧ t.tick H < ((setup s Z N).view t).nextTick j H := by
  erw [Finset.mem_filter]
  change H ∈ t.cuts ∧ 0 < ((((setup s Z N).view t).nextTick j H : ℤ) - t.tick H) ↔ _
  simp only [sub_pos,Int.ofNat_lt]

theorem in_cuts_at (lt : i < j) (a : Active t i H) : H ∈ cuts s Z t j := by
  obtain ⟨m,w,u⟩ := (active_time (setup s Z N) lt).mp a
  exact in_cuts.mpr ⟨m,w.trans_lt u⟩

theorem ordered_list [DecidableEq V] {key : V → ℕ} (inj : Function.Injective key)
    (S : Finset V) {xs : List V} (nd : xs.Nodup) (mem : ∀ x, x ∈ xs ↔ x ∈ S)
    (order : xs.Pairwise fun x y => key x < key y) :
    xs = Peel.ordered key inj S := by
  let := LinearOrder.lift' key inj
  have pw : xs.Pairwise (· ≤ ·) := order.imp fun h => Nat.le_of_lt h
  exact List.Perm.eq_of_pairwise (fun a b _ _ h g => le_antisymm h g) pw
    (S.pairwise_sort (· ≤ ·)) ((List.perm_ext_iff_of_nodup nd (S.sort_nodup _)).mpr
      (fun a => by simp [mem]))

theorem list_eq (H : Finset (Node n r N)) :
    (vertices n r N).filter (fun v => decide (v ∈ H)) =
      Peel.ordered wallID wallID_inj H :=
  ordered_list wallID_inj H ((all n r N).1.filter _)
    (fun a => by simp [(all n r N).2]) ((ordered n r N).filter _)

theorem least_owner (d : Diary (vertices n r N) book t j)
    (m : H ∈ cuts s Z t j) {x : Node n r N}
    (inside : x ∈ H) (least : ∀ K ∈ cuts s Z t j, x ∈ K → H ⊆ K) :
    earliest x book.reverse = Peel.ordered wallID wallID_inj H := by
  obtain ⟨lt,act⟩ := (active_first (setup s Z N) t H j).mpr (in_cuts.mp m)
  obtain ⟨p,atP,v⟩ := d.rows _ lt
  obtain ⟨b,u,eq⟩ := v.covers _ act
  have mem := (v.owner b x).mpr ⟨u,eq.symm ▸ inside⟩
  rw [earliest_eq atP mem, v.order _ u,eq,list_eq]
  intro i hi a ha
  obtain ⟨p',q',ok⟩ := d.rows i (hi.trans lt)
  cases Option.some.inj (q'.symm.trans ha)
  cases h : a.owner x with
  | none => rfl
  | some b' =>
    obtain ⟨here,w⟩ := (ok.owner b' x).mp h
    have src := (ok.source b' here).1
    have mem : a.set b' ∈ cuts s Z t j := in_cuts_at (hi.trans lt) src
    have small := least _ mem w
    have tick := src.2.1
    by_cases eq : H = a.set b'
    · rw [eq] at hi; omega
    have strict := cut_tick_strict m mem (Finset.ssubset_iff_subset_ne.mpr ⟨small,eq⟩)
    omega

def destination (pages : List (Page V)) (e : V × V) := e.2 :: earliest e.1 pages

variable [Field F] {A : PairMatrix F r n} {h : Completed A s Z}
    {ps : List (Frozen.Pivot (Node n r N))}

theorem destinations (d : Diary (vertices n r N) book t j) (c : Contacts h t j ps)
    (m : e ∈ undoSources s Z t j ps) :
    destination book.reverse e = undoDest s Z t j e := by
  obtain ⟨p,w,_,le⟩ := c.undoCut_spec (c.source_mem.mp m)
  exact congrArg (e.2 :: ·) (least_owner d p w le)

end UMP.UnitSearch
