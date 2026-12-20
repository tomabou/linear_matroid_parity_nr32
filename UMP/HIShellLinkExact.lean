import UMP.HIShellLinkHit
import UMP.HIShellLinkSum

/-! # Exact shell tests for the last possible gain

For every contact, nonzero sums certify a shortest gain. If there are
exactly two active singletons, the converse holds for each positive cut.
A singleton scan certifies success regardless of the remaining rank.
-/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset Frozen Augment UMP.Shell.Contact
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

theorem hit_shells_exact (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let c := setup s (Blocks.active A s) N
    let D := (c.frozen t j).positivePart
    let W := Blocks.active A s \ spent (t.path x ++ t.path y)
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
        (L : Frozen.Selection (Vertex n r (N+1)) I)
        (σ : Equiv.Perm I) (B : Support (Vertex n r (N+1))),
      L.vertices = footprint t x y ∧ L.term t.A σ ≠ 0 ∧
      ((L.minor t.A).det ≠ 0 ↔ Completed A (project s t x y) W) ∧
      B.vertices = footprint t x y ∧ B.dummy = t.dummy ∧ B.real.card = 2*j+1 ∧
      ∀ H ∈ D.cuts, ∃ tip ∈ t.dummy, tip.1 ∈ H ∧ tip.2 ∉ H ∧
        let b := decide (Chart.excess c.base (footprint t x y) H = 1)
        let u := UMP.Shell.Contact.axis b L.row L.col
        let v := UMP.Shell.Contact.axis b L.col L.row
        let M := face b (L.minor t.A)
        let R := UMP.Shell.Contact.slots H u
        let C := UMP.Shell.Contact.slots H v
        let X := offered H u fun z => t.labeled z = true ∧
          c.height t z = c.height t tip.1 + (interior H B.real).card
        let τ := UMP.Shell.Contact.order b σ
        (M.det = (L.minor t.A).det) ∧
        ∃ q, Through R C X τ q ∧ Decomposes M R C X τ (τ q) ∧
          let U := UMP.Shell.Contact.contacts M R C X τ (τ q)
          let z := ∑ e ∈ U, (UMP.Shell.Contact.mark M R C (isolate F e.1 e.2)).det
          M.det = z ∧
          (z ≠ 0 → Shortest A s (project s t x y)) ∧
          (r = 2*s.card+2 → (z ≠ 0 ↔ Shortest A s (project s t x y))) ∧
          (¬ Independent A (project s t x y) → U.card = 0 ∨ 2 ≤ U.card) := by
  intro c D W
  obtain ⟨I,fi,de,L,σ,B,sel,term,test,support,dummy,size,all⟩ := hit_shells hs bound hit
  refine ⟨I,fi,de,L,σ,B,sel,term,test,support,dummy,size,?_⟩
  intro H m
  obtain ⟨tip,ht,inH,outH,eq,q,through,dc⟩ := all H m
  refine ⟨tip,ht,inH,outH,?_⟩
  intro b u v M R C X τ
  refine ⟨eq,q,through,dc,?_⟩
  intro U z
  have sub : X ⊆ R := filter_subset _ _
  have ez : M.det = z := dc.sum_isolated sub
  have en : (L.minor t.A).det = z := eq.symm.trans ez
  have sh : (project s t x y).card = s.card + 1 ∧ distance s (project s t x y) = 2*j+1 :=
    hit_shape hs bound hit
  have ok (nz : z ≠ 0) : Shortest A s (project s t x y) := by
    have a := (test.mp (en.trans_ne nz)).independent
    exact ⟨⟨a,sh.1⟩,fun _ g => sh.2.le.trans ((hit_ready hs bound hit).2.2 _ g)⟩
  refine ⟨ez,ok,fun cap => ⟨ok,?_⟩,?_⟩
  · intro shortest
    have h := (Certified.table_spec hs).1.2
    have valid := (Certified.table_spec shortest.1.1).1
    have hw : W.card = 0 := by
      obtain ⟨sub',two⟩ := hit_spent hs bound hit
      unfold W
      rw [card_sdiff_of_subset sub']
      omega
    have hv : (Blocks.active A (project s t x y)).card = 0 := by
      have := valid.2
      omega
    rw [← en,test]
    rw [card_eq_zero.mp hv] at valid
    change Completed A (project s t x y) W
    rwa [card_eq_zero.mp hw]
  · intro fail
    have no : U.card ≠ 1 := fun one => fail (ok (ez.symm.trans_ne (dc.singleton sub one))).1.1
    omega

end UMP.HI.Reverse
