import UMP.ShellLiveRun

/-! # A linear-sized witness list of genuine contacts from a maintained index

The same list works for every labeling of the rows, including repeated
entrance labels. Uncompressing a tree record can take a search through
the stars. Its running time is separate from the length bound.
-/

namespace UMP.Connect.Tower
variable {V W : Type} [DecidableEq V]
    {G : Graph V W} {s : Index V} {order : List W}

def unpackEdge (G : Graph V W) (order : List W) (e : Edge V) : List (Contact V W) :=
  if e ∈ G.direct then [(.inl e.1,.inl e.2)] else
  match order.find? fun w => decide (e ∈ path (G.star w)) with
  | none => []
  | some w => [(.inl e.1,.inr w),(.inr w,.inl e.2)]

def pin (G : Graph V W) (w : W) : List (Contact V W) :=
  match G.star w with
  | [] => []
  | x::_ => [(.inl x,.inr w)]

def skeleton (s : Index V) (G : Graph V W) (order : List W) :=
  s.view.tree.flatMap (unpackEdge G order) ++ order.flatMap (pin G)

def listed (s : Index V) (G : Graph V W) (order : List W) (x y : V ⊕ W) :=
  (x,y) ∈ skeleton s G order

theorem real_edge {x y : V ⊕ W} (m : listed s G order x y) : G.Adj x y := by
  rcases List.mem_append.mp m with e|e
  · obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp e
    unfold unpackEdge at ha
    split at ha
    · next hd =>
      rcases List.mem_singleton.mp ha with h
      cases h
      exact Or.inl hd
    · split at ha
      · contradiction
      · next w hw =>
        have ep := path_mem (of_decide_eq_true
          (List.find?_some (p := fun w => decide (a ∈ path (G.star w))) hw))
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ha
        rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ep.1
        · exact ep.2
  · obtain ⟨w,_,h⟩ := List.mem_flatMap.mp e
    unfold pin at h
    split at h
    · contradiction
    · next a t eq =>
      cases List.mem_singleton.mp h
      exact show a ∈ G.star w by rw [eq]; exact List.mem_cons_self

theorem flat_le {A B : Type} {f : A → List B} {k : ℕ}
    (l : List A) (h : ∀ a, (f a).length ≤ k) :
    (l.flatMap f).length ≤ k*l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have := h a
    omega

variable [Fintype W]

theorem skeleton_length [Fintype V] (h : Maintains G s) (order : List W) :
    (skeleton s G order).length ≤ 2*Fintype.card V + order.length := by
  rw [skeleton,List.length_append]
  refine Nat.add_le_add ((flat_le _ ?_).trans (Nat.mul_le_mul_left 2 h.valid.space.2.2))
    ((flat_le _ ?_).trans (Nat.one_mul _).le)
  · intro e
    unfold unpackEdge
    split <;> [skip; split] <;> simp
  · intro w
    unfold pin
    split <;> simp

theorem skeleton_names (h : Maintains G s) (all : ∀ w, w ∈ order) :
    Names (listed s G order) (s.name G) := by
  refine ⟨fun _ _ m => h.names.edge _ _ (real_edge m),?_⟩
  intro f ok x
  have quiet : Quiet s.view.tree (fun v => f (.inl v)) := by
    intro a ha
    have e : ∀ z ∈ unpackEdge G order a, f z.1 = f z.2 :=
      fun z hz => ok _ _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,ha,hz⟩))
    unfold unpackEdge at e
    split at e
    · exact e _ List.mem_cons_self
    · next no =>
      have ma : a ∈ s.view.edges := List.mem_append_left _ ha
      obtain ⟨w,hw⟩ := ((h.witness a).mp ma).resolve_left no
      split at e
      · next bad => simpa [hw] using List.find?_eq_none.mp bad w (all w)
      · exact (e _ List.mem_cons_self).trans (e _ (List.mem_cons_of_mem _ List.mem_cons_self))
  cases x with
  | inl x => exact (reach_label _ x).map quiet
  | inr w =>
    simp only [Index.name]
    cases hw : G.star w with
    | nil => rfl
    | cons x xs =>
      have e : listed s G order (.inl x) (.inr w) :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,all w,by simp [pin,hw]⟩)
      exact (ok _ _ e).symm.trans ((reach_label _ x).map quiet)

end UMP.Connect.Tower
