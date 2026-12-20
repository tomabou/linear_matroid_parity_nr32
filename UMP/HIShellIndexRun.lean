import UMP.HIShellIndex

/-! # One static finite table gives the same extension predicate

The first occurrence of an old support never moves, even if the height
increases. A Schur step computed in finite coordinates agrees with the
mathematical tape test. We only use the prefix property of the cumulative
selection, never of the new records by themselves.
-/
namespace UMP.HI.Face.Stair.Layout
open Finset Matrix Shell.Chain Sum
open scoped symmDiff
variable {I E F : Type} {n r : ℕ} {L : I → ℕ} {m : Menu I n}
    [DecidableEq I] {g : Fin n → I} {P Q : Selection n} {w v : Tape I n}
    {h l : I → ℕ} {Z W Y : Finset (Fin r)}

def advanceIndex (ok : Genuine g L m) (fit : Fits g m v Q) (h : I → ℕ)
    (a : Slots (gap h (size g Q))) :=
  pick ok fit a.1 (h a.1 + a.2.val) (by
    have := a.2.isLt
    unfold gap at this
    omega)

def append (ok : Genuine g L m) (fit : Fits g m v Q) (h : I → ℕ)
    (D : Finset (Fin r)) :=
  choose (advanceIndex ok fit h) (Subtype.val : ↥D → Fin r)

theorem pick_same (ok : Genuine g L m) (old : Fits g m w P) (next : Fits g m v Q)
    (keep : Keeps g w v P) (i : I) (j : ℕ) (hj : j < size g P i)
    (hl : j < size g Q i) :
    pick ok old i j hj = pick ok next i j hl := by
  unfold pick
  dsimp only
  congr 1
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  apply Fin.ext
  exact congrArg (fun z => (entries (m i (j+1))).idxOf z)
    (keep i _ (by omega) hj).symm

theorem fixed (ok : Genuine g L m) (fit : Fits g m w P) (next : Fits g m v Q)
    (inc : ∀ i, size g P i ≤ size g Q i) (old : W ⊆ Z) (sub : Y ⊆ W)
    (keep : Keeps g w v P) :
    Sum.elim (used ok fit (Z \ W)) (append ok next (size g P) (W \ Y)) =
      used ok next (Z \ Y) ∘ together inc old sub := by
  funext u
  rcases u with (a|(a|d))|(a|(a|d))
  · exact congrArg inl (pick_same ok fit next keep a.1 a.2.val a.2.isLt
      (a.2.isLt.trans_le (inc a.1)))
  · exact congrArg (fun p => inr (inl p)) (pick_same ok fit next keep a.1 a.2.val
      a.2.isLt (a.2.isLt.trans_le (inc a.1)))
  · rfl
  · rfl
  · rfl
  · rfl

variable [Fintype I] [Zero E] [Field F] (B : Table I E F r) (x : I → Selection n → E)

/-- Test only the newly appended cells. -/
theorem finite_test (ok : Genuine g L m) (fit : Fits g m w P) (next : Fits g m v Q)
    (inc : ∀ i, size g P i ≤ size g Q i) (old : W ⊆ Z) (sub : Y ⊆ W)
    (keep : Keeps g w v P)
    (nz : (boundary B x g (size g P) (Z \ W) P).det ≠ 0) :
    let M := table B x L m
    let p := used ok fit (Z \ W)
    let q := append ok next (size g P) (W \ Y)
    (((residual M p).submatrix q q).det ≠ 0 ↔
      (boundary B x g (size g Q) (Z \ Y) Q).det ≠ 0) ∧
    (((residual M p).submatrix q q).det ≠ 0 →
      residual (residual M p) q = residual M (used ok next (Z \ Y))) := by
  intro M p q
  have before : (M.submatrix p p).det ≠ 0 := by
    rw [physical_det]
    exact nz
  have eq := fixed ok fit next inc old sub keep
  constructor
  · have d := det_union M p q before
    unfold p q at d
    rw [eq,← submatrix_submatrix,det_submatrix_equiv_self] at d
    rw [← physical_det B x ok next,show table B x L m = M from rfl,d,
      mul_ne_zero_iff,and_iff_right before]
  · exact residual_join _ _ _ _ _ eq before

theorem finite_trial {s t u : Selection n} {a : ℕ}
    (ok : Genuine g L m) (fit : Fits g m w (s ∆ t)) (next : Fits g m v (s ∆ u))
    (old : W ⊆ Z) (sub : Y ⊆ W) (two : (W \ Y).card = 2)
    (keep : Keeps g w v (s ∆ t)) (inc : ∀ i, size g (s ∆ t) i ≤ size g (s ∆ u) i)
    (cost : added g (s ∆ t) (s ∆ u) = 2*a+1)
    (nz : (boundary B x g (size g (s ∆ t)) (Z \ W) (s ∆ t)).det ≠ 0) :
    let M := table B x L m
    let p := used ok fit (Z \ W)
    let q := append ok next (size g (s ∆ t)) (W \ Y)
    ((residual M p).submatrix q q).det ≠ 0 ↔ Trial B g m x w Z a s t W u Y v := by
  intro M p q
  have before : ((full B).submatrix (points x (size g (s ∆ t)) (Z \ W) w)
      (points x (size g (s ∆ t)) (Z \ W) w)).det ≠ 0 := by
    rw [unpack B x g _ _ fit rfl]
    exact nz
  have e := (test_extra x B inc old sub (v := v) keep before).1
  rw [unpack B x g _ _ next rfl] at e
  exact (finite_test B x ok fit next inc old sub keep nz).1.trans
    (e.symm.trans ⟨fun h => ⟨sub,two,next,keep,inc,cost,h⟩,fun h => h.2.2.2.2.2.2⟩)

end UMP.HI.Face.Stair.Layout

namespace UMP.HI.Face.Stair.Layout
open Matrix Shell.Chain Sum
variable {I E F J K : Type} {n r : ℕ} {L : I → ℕ} {m : Menu I n}
    [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Field F] [AddCommGroup E] [Module F E]
    {g : Fin n → I} {B : Table I E F r} {x : I → Selection n → E}

/-- In the reverse direction no tape, height profile, or support is
assumed. Every successful cumulative selection is an actual prefix,
and all its maximal records are genuine and have nonzero vector. -/
theorem successful_records (ok : Genuine g L m) (law : Law B)
    (q : J → Index L m) (u : K → Fin r)
    (nz : ((table B x L m).submatrix (choose q u) (choose q u)).det ≠ 0) :
    Prefix (fun j => (q j).1) (fun j => offset (q j)) ∧
      ∀ j, (¬ ∃ k, (q j).1 = (q k).1 ∧ offset (q j)+1 = offset (q k)) →
        support (q j) ∈ m (q j).1 (offset (q j)+1) ∧
        support (q j) ⊆ block g (q j).1 ∧ (support (q j)).card = offset (q j)+1 ∧
        x (q j).1 (support (q j)) ≠ 0 := by
  have proj : locate x ∘ choose q u = choose (record x ∘ q) u := by
    funext a
    rcases a with a|(a|v) <;> rfl
  rw [table,submatrix_submatrix,proj,full,restrict_expanded] at nz
  refine ⟨prefix_of_det _ _ _ nz,?_⟩
  intro j last
  obtain ⟨v,ne⟩ := terminal_contact _ _ _ nz j last
  obtain ⟨f,lin⟩ := law.rows
  have real : (record x (q j)).2.2 ≠ 0 := by
    intro dead
    apply ne
    change B (inr (inl ((q j).1,offset (q j),(record x (q j)).2.2))) _ = 0
    rw [lin,dead,map_zero]
  rcases read x ok (q j) with ⟨mem,sub,len,ev⟩|fake
  · exact ⟨mem,sub,len,ev ▸ real⟩
  · exact (real fake.2.2).elim

end UMP.HI.Face.Stair.Layout
