import UMP.ColorPermDefs
import UMP.ColorDomainDefs

/-!
# Reduction to unary restrictions

Each join preserves all assignments satisfying the corresponding edge.
After all joins, every variable equality required by an edge is expressed
in a common representative coordinate, so it remains to check fixed
points. Clauses and edges contribute one item each to the reduced input.
-/

namespace UMP.ColorPerm
open ColorSat (Clause)

variable {V D : Type} {f : V → D} {P : List (Edge V D)}

theorem twist_iff (σ : Reps V D) (p : Edge V D) (g : V → D) :
    Holds p (decode σ g) ↔ g (σ p.1).1 = twist σ p (g (σ p.2.1).1) := by
  simp [Holds,decode,twist,Equiv.eq_symm_apply]

theorem atom_iff (σ : Reps V D) (a : V × D) (g : V → D) :
    g (rewriteAtom σ a).1 = (rewriteAtom σ a).2 ↔ decode σ g a.1 = a.2 := by
  simp [rewriteAtom,decode,Equiv.eq_symm_apply]

theorem clauses_iff (σ : Reps V D) (C : List (Clause V D)) (g : V → D) :
    ColorSat.Sat (clauses σ C) g ↔ ColorSat.Sat C (decode σ g) := by
  have he (c : Clause V D) :
      ColorSat.Holds g (rewriteClause σ c) ↔ ColorSat.Holds (decode σ g) c := by
    simp only [ColorSat.Holds,rewriteClause,atom_iff]
  constructor
  · intro h c hc
    exact (he c).mp (h _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
  · intro h c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact (he a).mpr (h a ha)

@[simp] theorem clauses_length (σ : Reps V D) (C : List (Clause V D)) :
    (clauses σ C).length = C.length := List.length_map _

@[simp] theorem restrictions_length (σ : Reps V D) (P : List (Edge V D)) :
    (restrictions σ P).length = P.length := List.length_map _

variable [DecidableEq V]

theorem link_rep (σ : Reps V D) (p : Edge V D) (i : V) :
    (link σ p i).1 = if (σ i).1 = (σ p.1).1 then (σ p.2.1).1 else (σ i).1 := by
  by_cases h : (σ p.1).1 = (σ p.2.1).1 <;>
    by_cases hi : (σ i).1 = (σ p.1).1 <;> simp_all [link]

theorem link_joined (σ : Reps V D) (p : Edge V D) :
    (link σ p p.1).1 = (link σ p p.2.1).1 := by
  rw [link_rep,link_rep]
  simp

theorem link_decode (σ : Reps V D) (p : Edge V D) (g : V → D)
    (h : Holds p (decode σ g)) : decode (link σ p) g = decode σ g := by
  have he := (twist_iff σ p g).mp h
  funext i
  by_cases hs : (σ p.1).1 = (σ p.2.1).1
  · simp [link,hs]
  by_cases hi : (σ i).1 = (σ p.1).1 <;> simp [decode,link,hs,hi,he]

theorem preserve (σ : Reps V D) (P : List (Edge V D)) {i j : V}
    (h : (σ i).1 = (σ j).1) :
    (P.foldl link σ i).1 = (P.foldl link σ j).1 := by
  induction P generalizing σ with
  | nil => exact h
  | cons p P ih =>
    rw [List.foldl_cons]
    apply ih
    rw [link_rep,link_rep,h]

theorem joined (σ : Reps V D) (P : List (Edge V D)) :
    ∀ p ∈ P, (P.foldl link σ p.1).1 = (P.foldl link σ p.2.1).1 := by
  induction P generalizing σ with
  | nil => simp
  | cons p P ih =>
    intro q hq
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hq with rfl|ht
    · exact preserve _ _ (link_joined _ _)
    · exact ih _ q ht

theorem fold_decode (σ : Reps V D) (P : List (Edge V D)) (g : V → D)
    (h : PermSat P (decode σ g)) : decode (P.foldl link σ) g = decode σ g := by
  induction P generalizing σ with
  | nil => rfl
  | cons p P ih =>
    have he := link_decode σ p g (h p (by simp))
    rw [List.foldl_cons,ih,he]
    rw [he]
    exact fun q hq => h q (List.mem_cons_of_mem p hq)

theorem decode_build (h : PermSat P f) : decode (build P) f = f :=
  fold_decode initial P f h

variable [DecidableEq D]

theorem allowed_iff (U : List (V × Equiv.Perm D)) (i : V) (d : D) :
    allowed U i d = true ↔ ∀ z ∈ U, i = z.1 → d = z.2 d := by
  rw [allowed,List.all_eq_true]
  simp [imp_iff_not_or]

theorem covered (U : List (V × Equiv.Perm D)) :
    ∀ i d, allowed U i d = false → i ∈ U.map Prod.fst := by
  intro i d h
  by_contra hn
  have ht : allowed U i d = true := by
    apply (allowed_iff _ _ _).mpr
    intro z hz he
    exact (hn (List.mem_map.mpr ⟨z,hz,he.symm⟩)).elim
  simp [ht] at h

theorem allowed_of_joined (σ : Reps V D) (P : List (Edge V D)) (g : V → D)
    (he : ∀ p ∈ P, (σ p.1).1 = (σ p.2.1).1) :
    (∀ i, allowed (restrictions σ P) i (g i) = true) ↔ PermSat P (decode σ g) := by
  constructor
  · intro h p hp
    apply (twist_iff σ p g).mpr
    rw [← he p hp]
    exact (allowed_iff _ _ _).mp (h (σ p.1).1)
      ((σ p.1).1,twist σ p) (List.mem_map.mpr ⟨p,hp,rfl⟩) rfl
  · intro h i
    apply (allowed_iff _ _ _).mpr
    intro z hz hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    change i = (σ p.1).1 at hi
    rw [hi]
    have ht := (twist_iff σ p g).mp (h p hp)
    rw [← he p hp] at ht
    exact ht

theorem allowed_build (P : List (Edge V D)) (g : V → D) :
    (∀ i, allowed (restrictions (build P) P) i (g i) = true) ↔ PermSat P (decode (build P) g) :=
  allowed_of_joined (build P) P g (joined initial P)

theorem reduce_iff (C : List (Clause V D)) (P : List (Edge V D)) (g : V → D) :
    ColorDomain.Sat (clauses (build P) C) (allowed (restrictions (build P) P)) g ↔
      Sat C P (decode (build P) g) := by
  rw [ColorDomain.Sat,clauses_iff,allowed_build,Sat]

theorem reduce_complete {C : List (Clause V D)} (h : Sat C P f) :
    ColorDomain.Sat (clauses (build P) C) (allowed (restrictions (build P) P)) f := by
  rw [reduce_iff,decode_build h.2]
  exact h

def solve [Inhabited D] (values : List D) (C : List (Clause V D)) (P : List (Edge V D)) :
    Option (V → D) :=
  let σ := build P
  let U := restrictions σ P
  (ColorDomain.solve values (U.map Prod.fst) (clauses σ C) (allowed U)).map (decode σ)

end UMP.ColorPerm
