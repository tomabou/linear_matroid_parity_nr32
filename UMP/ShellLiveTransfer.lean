import UMP.ShellLiveStage

/-! # The true transfer and signed equations for an arbitrary change of directions -/

namespace UMP.Shell.Phase

open UMP.Connect UMP.Connect.Tower UMP.Restore
variable {K E X I R V U : Type} [Field K] [AddCommGroup X] [Module K X] [DecidableEq E]

variable {L : Layer K E X I (V ⊕ U)} {z y : Frame E X I (V ⊕ U) R}
    {G : Graph V U} {order : List U} {xs ys : List (Frame E X I (V ⊕ U) R)}

/-- The two supports in a transfer minor are chosen independently. As
in (4.3), both assignments must be added with their signs before testing. -/
def Layer.lifted (L : Layer K E X I (V ⊕ U)) (P : Finset E) (G : Graph V U) (i j : I) :=
  ∃ a b, L.edge P G a b ∧ Coupled (L.exit i) (L.exit j) P
    (wedge (L.link i a) (L.link i b) (L.link j a) (L.link j b))

/-- A true projected edge cannot appear when the commitment increases. -/
theorem Layer.lifted_back {i j : I} {P Q : Finset E} (e : L.lifted Q G i j)
    (pq : P ⊆ Q) : L.lifted P G i j := by
  obtain ⟨a,b,he,h⟩ := e
  exact ⟨a,b,Layer.edge_back he pq,h.back pq⟩

def Layer.equations (L : Layer K E X I (V ⊕ U)) (P : Finset E) (G : Graph V U)
    (D : I → I → Prop) (v : I → K) :=
  ∀ i j, D i j ∨ L.lifted P G i j → ∀ T, L.lower.admits P T →
    L.entry i (L.lower.value T) * v j = L.entry j (L.lower.value T) * v i

theorem Fits.ratio (h : Fits L z) (i j : I) (v : I → K) :
    (∀ T, L.lower.admits z.fixed T →
      L.entry i (L.lower.value T) * v j = L.entry j (L.lower.value T) * v i) ↔
      Beta.Balanced (L.incoming z) v i j := by
  let A := v j • L.entry i - v i • L.entry j
  have eq (x : X) : A x = 0 ↔ L.entry i x * v j = L.entry j x * v i := by
    simp only [A,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      sub_eq_zero,mul_comm (v j),mul_comm (v i)]
  constructor
  · intro p r
    apply (eq _).mp
    by_contra ne
    obtain ⟨T,ht,k⟩ := (h.lower A).mp ⟨r,ne⟩
    exact k ((eq _).mpr (p T ht))
  · intro p T ht
    apply (eq _).mp
    by_contra ne
    obtain ⟨r,k⟩ := (h.lower A).mpr ⟨T,ht,ne⟩
    exact k ((eq _).mpr (p r))

variable [Fintype R] [DecidableEq K]

theorem Fits.lifted (h : Fits L z) (G : Graph V U) (i j : I) :
    L.lifted z.fixed G i j ↔
      Beta.Lift ((L.stage z).raw G).Adj (L.transfer z) Prod.fst i j := by
  rw [h.adj]
  constructor
  · rintro ⟨a,b,e,c⟩
    obtain ⟨r,s,k⟩ := (coupled_iff (h.exit i) (h.exit j) _).mpr c
    exact ⟨(i,r),(j,s),a,b,rfl,rfl,e,k⟩
  · rintro ⟨r,s,a,b,rfl,rfl,e,k⟩
    exact ⟨a,b,e,(coupled_iff (h.exit _) (h.exit _) _).mp ⟨r.2,s.2,k⟩⟩

theorem Fits.beta (h : Fits L z) (G : Graph V U) (D : I → I → Prop) (v : I → K) :
    L.equations z.fixed G D v ↔ Beta.Vanishes
      (Beta.Plus D ((L.stage z).raw G).Adj (L.transfer z) Prod.fst) (L.incoming z) v := by
  unfold Layer.equations Beta.Vanishes Beta.Plus
  simp only [h.lifted,h.ratio]

end UMP.Shell.Phase
