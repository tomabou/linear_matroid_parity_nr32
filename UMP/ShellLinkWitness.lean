import UMP.ShellLinkReplay

/-! # Obtaining an actual contact from a nonconstant label (§7.3)

Inspect only tree edges of the cover and one spoke per wide vertex
to detect a mismatch. Expand a selected compressed tree edge using
a direct edge or the two contacts witnessing one path record.
-/

namespace UMP.Connect.Tower
variable {V W B : Type} [DecidableEq V] [DecidableEq B]
    {G : Graph V W} {s : Index V}

abbrev Contact (V W : Type) := Edge (V ⊕ W)

def expand (G : Graph V W) (order : List W) (f : V ⊕ W → B)
    (e : Edge V) : Option (Contact V W) :=
  if e ∈ G.direct then some (.inl e.1,.inl e.2) else
  (order.find? fun w => decide (e ∈ path (G.star w))).map fun w =>
    if f (.inl e.1) = f (.inr w) then (.inr w,.inl e.2) else (.inl e.1,.inr w)

def spoke (G : Graph V W) (f : V ⊕ W → B) (w : W) :=
  match G.star w with
  | [] => false
  | x::_ => f (.inl x) != f (.inr w)

def locate (s : Index V) (G : Graph V W) (order : List W)
    (f : V ⊕ W → B) : Option (Contact V W) :=
  match s.view.tree.find? fun e => f (.inl e.1) != f (.inl e.2) with
  | some e => expand G order f e
  | none =>
    (order.find? (spoke G f)).bind fun w =>
      (G.star w).head?.map fun x => (.inl x,.inr w)

def Answer (G : Graph V W) (f : V ⊕ W → B) : Option (Contact V W) → Prop
  | some e => G.Adj e.1 e.2 ∧ f e.1 ≠ f e.2
  | none => ∀ x y, G.Adj x y → f x = f y

variable [Fintype W] {order : List W} {f : V ⊕ W → B}

theorem expand_spec (h : Maintains G s) (all : ∀ w, w ∈ order)
    {e : Edge V} (mem : e ∈ s.view.tree) (ne : f (.inl e.1) ≠ f (.inl e.2)) :
    Answer G f (expand G order f e) := by
  unfold expand
  split
  · next hd => exact ⟨.inl hd,ne⟩
  · next hd =>
    have inE : e ∈ s.view.edges := List.mem_append.mpr (.inl mem)
    obtain ⟨w,hw⟩ := ((h.witness e).mp inE).resolve_left hd
    cases eq : order.find? (fun w => decide (e ∈ path (G.star w))) with
    | none =>
      have no := List.find?_eq_none.mp eq w (all w)
      simp [hw] at no
    | some v =>
      have hv : e ∈ path (G.star v) := of_decide_eq_true
        (List.find?_some (p := fun w => decide (e ∈ path (G.star w))) eq)
      simp only [Option.map_some]
      split
      · next hf => exact ⟨(path_mem hv).2,fun he => ne (hf.trans he)⟩
      · next hf => exact ⟨(path_mem hv).1,hf⟩

theorem locate_spec (h : Maintains G s) (all : ∀ w, w ∈ order)
    (f : V ⊕ W → B) : Answer G f (locate s G order f) := by
  unfold locate
  cases e : s.view.tree.find? (fun v => f (.inl v.1) != f (.inl v.2)) with
  | some a =>
    refine expand_spec h all (List.mem_of_find?_eq_some e) ?_
    simpa using (List.find?_some (p := fun v : Edge V => f (.inl v.1) != f (.inl v.2)) e)
  | none =>
    cases z : order.find? (spoke G f) with
    | some w =>
      have hz := List.find?_some (p := spoke G f) z
      cases hw : G.star w with
      | nil => simp [spoke,hw] at hz
      | cons x t =>
        simp only [Option.bind_some,hw,List.head?_cons,Option.map_some]
        exact ⟨show x ∈ G.star w by simp [hw],by simpa [spoke,hw] using hz⟩
    | none =>
      have qt : Quiet s.view.tree (fun v => f (.inl v)) := by
        intro a ha
        simpa using List.find?_eq_none.mp e a ha
      have same (v : V ⊕ W) : f v = f (s.name G v) := by
        cases v with
        | inl x => exact (reach_label _ x).map qt
        | inr w =>
          have hz := List.find?_eq_none.mp z w (all w)
          dsimp only [Index.name]
          cases hw : G.star w with
          | nil => rfl
          | cons x t =>
            have eq : f (.inl x) = f (.inr w) := by simpa [spoke,hw] using hz
            exact eq.symm.trans ((reach_label _ x).map qt)
      intro x y he
      exact (same x).trans ((congrArg f (h.names.edge x y he)).trans (same y).symm)

theorem locate_complete (h : Maintains G s) (all : ∀ w, w ∈ order)
    {x y : V ⊕ W} (same : s.name G x = s.name G y) (ne : f x ≠ f y) :
    ∃ e, locate s G order f = some e ∧ G.Adj e.1 e.2 ∧ f e.1 ≠ f e.2 := by
  have ans := locate_spec h all f
  cases eq : locate s G order f with
  | some e => rw [eq] at ans; exact ⟨e,rfl,ans⟩
  | none =>
    rw [eq] at ans
    change ∀ x y, G.Adj x y → f x = f y at ans
    have hc := (h.names.same x y).mp same (fun z => f x = f z)
      (fun i j he => congrArg (f x = ·) (ans i j he))
    exact (ne (Eq.mp hc rfl)).elim

end UMP.Connect.Tower
