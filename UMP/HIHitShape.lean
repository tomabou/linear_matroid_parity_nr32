import UMP.HIProjection

/-! # A contact always has the correct gain size and distance -/

namespace UMP.HI.Reverse
open Dictionary Config Finset
open scoped symmDiff
variable {r n N : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {p : List (Vertex n r (N+1))}

theorem Paired.card (a : Paired p) (nd : p.Nodup) {j : ℕ}
    (mass : Path.At (setup s Z N).real p j) : (UMP.Reserve.names p).card = j := by
  let w := fun v : Vertex n r (N+1) => if (setup s Z N).real v then (1:ℤ) else 0
  have count (q : List (Vertex n r (N+1))) :
      (q.map w).sum = (Path.mass (setup s Z N).real q : ℤ) := by
    induction q with
    | nil => rfl
    | cons v q ih =>
      cases h : (setup s Z N).real v <;> simp [w,Path.mass,h,add_comm] at ih ⊢ <;> assumption
  have eq := a.sum nd w (fun _ => rfl)
  rw [count,mass] at eq
  simp [w,setup] at eq
  omega

theorem Paired.gain (a : Paired p) (nd : p.Nodup)
    (bal : ∀ w b, (setup s Z N).Weights w b → (p.map w).sum = b) :
    (s ∆ UMP.Reserve.names p).card = s.card + 1 := by
  let w : Vertex n r (N+1) → ℤ
    | .inl (i,false) => if i ∈ s then -1 else 1
    | _ => 0
  have ok : (setup s Z N).Weights w 1 := by
    constructor
    · rintro (x|x) h
      · cases h
      · rfl
    · rintro (⟨i,b⟩|x) h
      · cases b <;> simp [setup,w]
      · cases h
  let D := UMP.Reserve.names p
  have h := bal _ _ ok
  rw [a.sum nd w (fun _ => rfl)] at h
  simp only [w,zero_add] at h
  change (∑ i ∈ D, if i ∈ s then (-1:ℤ) else 1) = 1 at h
  have diff : (∑ i ∈ D, if i ∈ s then (-1:ℤ) else 1) =
      ∑ i ∈ D, ((1:ℤ) - (if i ∈ s then 2 else 0)) := by
    apply sum_congr rfl
    intro i _
    split <;> norm_num
  have filter : D.filter (fun i => i ∈ s) = D ∩ s := by ext; simp
  rw [diff,sum_sub_distrib,← sum_filter,filter] at h
  simp at h
  have overlap := distance_overlap s D
  rw [inter_comm] at overlap
  change (s ∆ D).card = _
  rw [← distance_card]
  omega

open Cover Layers
variable {F : Type} [Field F] [DecidableEq F] {j k : ℕ}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem hit_shape (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let v := s ∆ UMP.Reserve.names (t.path x ++ t.path y)
    v.card = s.card+1 ∧ distance s v = 2*j+1 := by
  obtain ⟨nd,mass,bal⟩ := hit_paths hs bound hit
  have paired := paired_of_balance nd bal
  refine ⟨paired.gain nd bal,?_⟩
  rw [distance_card,symmDiff_symmDiff_cancel_left]
  exact paired.card nd mass

theorem hit_check (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let v := s ∆ UMP.Reserve.names (t.path x ++ t.path y)
    UMP.Reserve.check A s j v = rankTest A v := by
  obtain ⟨hc,hd⟩ := hit_shape hs bound hit
  simp [UMP.Reserve.check,hc,hd]

end UMP.HI.Reverse
