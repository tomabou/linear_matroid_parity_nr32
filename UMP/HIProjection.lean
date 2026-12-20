import UMP.HIHitPaths

/-! # Projection onto complete original lines -/

namespace UMP.HI.Reverse
open Dictionary Config Finset
open scoped symmDiff
variable {r n N : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {p : List (Vertex n r (N+1))}

def Paired (p : List (Vertex n r (N+1))) :=
  ∀ i : Fin n, Sum.inl (i,false) ∈ p ↔ Sum.inl (i,true) ∈ p

theorem paired_of_balance (nd : p.Nodup)
    (bal : ∀ w b, (setup s Z N).Weights w b → (p.map w).sum = b) : Paired p := by
  intro i
  let w := fun v : Vertex n r (N+1) =>
    (if v = .inl (i,false) then (1:ℤ) else 0) - (if v = .inl (i,true) then 1 else 0)
  have a : (setup s Z N).Weights w 0 := by
    constructor
    · rintro (x|x) h <;> simp [setup,w] at *
    · rintro (⟨j,b⟩|x) h
      · cases b <;> by_cases e : j = i <;> simp [w,setup,e]
      · cases h
  have h := bal w 0 a
  rw [← List.sum_toFinset _ nd] at h
  simp only [w,sum_sub_distrib,sum_ite_eq',List.mem_toFinset] at h
  split_ifs at h <;> simp_all

theorem Paired.names (a : Paired p) (i : Fin n) (b : Bool) :
    i ∈ UMP.Reserve.names p ↔ Sum.inl (i,b) ∈ p := by
  simp only [UMP.Reserve.names,List.mem_toFinset,List.mem_filterMap]
  constructor
  · rintro ⟨(⟨j,c⟩|x),mem,e⟩
    · have eq : j = i := Option.some.inj e
      subst j
      cases b <;> cases c <;> first | exact mem | exact (a i).mp mem | exact (a i).mpr mem
    · cases e
  · exact fun h => ⟨_,h,rfl⟩

theorem Paired.sum (a : Paired p) (nd : p.Nodup) (w : Vertex n r (N+1) → ℤ)
    (zero : ∀ x, w (.inr x) = 0) :
    (p.map w).sum = ∑ i ∈ UMP.Reserve.names p, (w (.inl (i,true)) + w (.inl (i,false))) := by
  have all : univ.filter (fun v => v ∈ p.toFinset) = p.toFinset := by ext; simp
  rw [← List.sum_toFinset _ nd,← all,sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,zero,ite_self,sum_const_zero,add_zero,List.mem_toFinset,← a.names]
  have names : univ.filter (fun i => i ∈ UMP.Reserve.names p) = UMP.Reserve.names p := by ext; simp
  conv => rhs; rw [← names,sum_filter]
  apply sum_congr rfl
  intro i _
  split <;> simp

end UMP.HI.Reverse
