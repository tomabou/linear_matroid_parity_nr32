import UMP.HIWallMaskPanel
import UMP.HIShellPrinted
import UMP.ShellRestingForced

/-! # A stationary ordinary child can be removed in every parent probe

The probe is allowed to use the child's bud. Only the empty child's tip
must have no other contact, including at the formal test position.
-/

namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Matrix Sum Face.Stair
set_option synthInstance.maxSize 1024

section

variable {F V J : Type} [Field F] [DecidableEq V] [Fintype V] [Fintype J] [DecidableEq J]

def withIdle (tip : V → F) (bud : V) (R : Matrix V J F) :
    Matrix V (Shell.Border.Marked Unit J) F :=
  Matrix.of fun x => Sum.elim (fun _ => tip x)
    (Sum.elim (fun _ => (Pi.single bud 1 : V → F) x) (fun j => R x j))

theorem remove_one_idle {X : Matrix V V F} (alt : Alt X) (R : Matrix V J F)
    {u v : V} (hit : X u v ≠ 0) {tip : V → F}
    (axis : ∃ c : Fˣ, tip = (c : F) • Pi.single u 1)
    (away : ∀ y j, R y j ≠ 0 → X u y = 0) :
    (Wall.pull X (withIdle tip v R)).det ≠ 0 ↔ (Wall.pull X R).det ≠ 0 := by
  obtain ⟨c,rfl⟩ := axis
  let S := withIdle ((c : F) • Pi.single u 1) v R
  let M := Wall.pull X S
  have skew (i j) : M i j = -M j i := by
    rw [show M = Wall.pull X S from rfl,Wall.entry,Wall.entry]
    exact eq_neg_of_add_eq_zero_left (alt.swap _ _)
  have rest (i : Unit) (j) (ne : j ≠ Shell.Border.bud i) : M (inl i) j = 0 := by
    rcases j with a|a|a
    · exact (Wall.entry X S _ _).trans (alt _)
    · exact (ne rfl).elim
    · rw [show M = Wall.pull X S from rfl,Wall.entry]
      change ((c : F) • (Pi.single u 1 : V → F)) ⬝ᵥ (X *ᵥ R.col a) = 0
      rw [smul_dotProduct,single_dotProduct,one_mul]
      have zero : (X *ᵥ R.col a) u = 0 := by
        apply sum_eq_zero
        intro y _
        by_cases nz : R y a = 0
        · simp [nz]
        · simp [away y a nz]
      rw [zero,smul_zero]
  have own (i : Unit) : M (inl i) (Shell.Border.bud i) ≠ 0 := by
    rw [show M = Wall.pull X S from rfl,Wall.entry]
    change ((c : F) • (Pi.single u 1 : V → F)) ⬝ᵥ (X *ᵥ Pi.single v 1) ≠ 0
    simpa [smul_dotProduct] using mul_ne_zero c.ne_zero hit
  refine (Shell.Border.dormant_iff M skew rest).trans ?_
  rw [and_iff_right own]
  rfl

end

variable {F J : Type} [Field F] [Fintype J] [DecidableEq J] {n r N j : ℕ}
    {s : UMP.Selection n} {A : PairMatrix F r n} {Z : Finset (Fin r)}
    {t : State (Node n r N) F} {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Finset (Node n r N)} {e p : Node n r N × Node n r N}

theorem Contacts.ordinary_delete (c : Contacts h t j ps) (m : H ∈ cuts s Z t j)
    (par : Split (keptPairs s Z t j) H e)
    (ch : Child ((setup s Z N).frozen t j).positivePart H C)
    (sp : Split (keptPairs s Z t j) C p) (ne : p ≠ e)
    (R : Matrix (Option (Node n r N ⊕ Node n r N)) J F)
    (away : ∀ x k, R (some x) k ≠ 0 →
      Sum.elim id id x ∉ C ∧ Sum.elim id id x ≠ p.2)
    (eligible : Node n r N → Bool) (b : Bool)
    (β : (Node n r N ⊕ Node n r N → F) →ₗ[F] F) :
    let X := Named.full (tightTable s Z t j ps) (fun z => eligible z && visibleLocal s Z t j H z) β b
    let tip := Named.pad _ F (wallColumn s Z t j ps C ∅)
    (Wall.pull X (withIdle tip (some (tagged s Z p.2)) R)).det ≠ 0 ↔ (Wall.pull X R).det ≠ 0 := by
  intro X tip
  obtain ⟨_,_,_,only,hide⟩ := ordinary_anchor c m par ch sp ne
  obtain ⟨u,eq⟩ := local_empty_axis c ch.1 sp.1 sp.2.1 sp.2.2
  have own : X (some (tagged s Z p.1)) (some (tagged s Z p.2)) ≠ 0 :=
    c.src.tagged_contact (c.src.own sp.1)
  apply remove_one_idle (Named.full_alt _ _ _ _) R own
  · refine ⟨u,?_⟩
    unfold tip
    rw [eq,map_smul]
    congr 1
    funext x
    cases x <;> simp [Named.pad,Pi.single_apply,tagged]
  · rintro (_|x) k nz
    · simp [Named.full,Named.probeAt,tag_name,hide]
    · by_contra edge
      have adj := slot_contact
        (show fixedForm s Z t j ps (tagged s Z p.1) x ≠ 0 from edge)
      rw [tag_name] at adj
      exact (away x k nz).2 ((only _ (away x k nz).1).mp adj)

end UMP.HI.PhaseLink.Reduced
