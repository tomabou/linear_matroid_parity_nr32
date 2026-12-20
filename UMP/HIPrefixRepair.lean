import UMP.HIRelink

/-! # Real-pair alternatives in the terminal HI table -/

namespace UMP.HI.Bulk
open Dictionary Config Cover Layers Finset Reverse
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s u v : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}


def livePath (s u : UMP.Selection n) (p : List (Vertex n r (N+1))) : Bool :=
  p.all fun z => match z with
    | .inl (i,_) => decide (i ∉ s ∆ u)
    | _ => true

def link (s u : UMP.Selection n) (t : State (Vertex n r (N+1)) F)
    (a : Vertex n r (N+1)) : Vertex n r (N+1) → List (Arc (Vertex n r (N+1)))
  | .inr _ => []
  | .inl (i,b) =>
    let z : Vertex n r (N+1) := .inl (i,!b)
    let h := (setup s ∅ N).height t
    if i ∉ s ∆ u ∧ t.labeled a = true ∧ t.labeled z = true ∧ h z = h a+1 then
      [⟨a,.inl (i,b),z⟩]
    else []

def links (s u : UMP.Selection n) (t : State (Vertex n r (N+1)) F) :=
  (grid s t).flatMap fun e =>
    if t.A e.1 e.2 = 0 then [] else
      link s u t e.1 e.2 ++ link s u t e.2 e.1

def restored (s u : UMP.Selection n) (t : State (Vertex n r (N+1)) F) :=
  let h := (setup s ∅ N).height t
  Arc.fill (livePath s u) ((links s u t).mergeSort (Arc.order h)) t.path

omit [Field F] [DecidableEq F] in
theorem usable_link (a b : Vertex n r (N+1)) (e) (m : e ∈ link s u t a b) :
    Arc.Usable (livePath s u) ((setup s ∅ N).height t) e := by
  rcases b with ⟨i,d⟩|z
  · rw [link] at m
    split at m
    · next h =>
      obtain ⟨clean,_,_,step⟩ := h
      rw [List.mem_singleton] at m
      subst e
      refine ⟨step,?_⟩
      intro p hp
      simpa [livePath,clean] using hp
    · contradiction
  · simp [link] at m

theorem restored_closed (s u : UMP.Selection n) (t : State (Vertex n r (N+1)) F)
    (e) (m : e ∈ links s u t) (live : livePath s u (restored s u t e.src) = true) :
    livePath s u (restored s u t e.dst) = true := by
  let h := (setup s ∅ N).height t
  have eq := (List.mergeSort_perm (links s u t) (Arc.order h))
  have ok : ∀ b ∈ (links s u t).mergeSort (Arc.order h), Arc.Usable (livePath s u) h b := by
    intro b mem
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp (eq.mem_iff.mp mem)
    split at ha
    · contradiction
    · exact (List.mem_append.mp ha).elim (usable_link _ _ _) (usable_link _ _ _)
  exact Arc.closed _ h ok (Arc.sorted _ _) t.path e (eq.mem_iff.mpr m) live

theorem restored_kept (s u : UMP.Selection n) (t : State (Vertex n r (N+1)) F)
    (z) (ok : livePath s u (t.path z) = true) :
    restored s u t z = t.path z := Arc.keep _ ok _

end UMP.HI.Bulk
