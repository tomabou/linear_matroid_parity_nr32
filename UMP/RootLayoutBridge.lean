import UMP.RootLayoutSeat

/-! # Physical determinant tests and paths in the actual recursive device -/
namespace UMP.HI.Face.Stair.Layout
open Finset Matrix Sum Shell.Chain Root.UnitStep.Stack

variable {I F : Type} {n r : ℕ} {L : I → ℕ} {m : Menu I n}
    {start tip : I → ℕ} {a : ℕ} {Z : Finset (Fin r)}

theorem family_exists (q : Batch a → Index L m) (s : Fin 2 → ↥Z)
    (live : ∀ j, Live start tip (2*a+1) (q j))
    (ord : ∀ z, depth start a (q z) = level z) :
    ∃ (c : Tier L m start tip a (a+1)) (h : Family L m start tip a Z),
      h (a+1) le_rfl = two (centerPair Z c).1 (centerPair Z c).2 ∧
      readBatch c h = q ∧ readSource h = s := by
  let c : Tier L m start tip a (a+1) := ⟨q (inl ()),live _,ord _⟩
  let h : Family L m start tip a Z
    | 0, _, u => s u
    | j+1, hj, u =>
      if lt : j < a then
        let z : Batch a := inr (⟨j,lt⟩,u)
        (⟨q z,live z,ord z⟩,⟨false,Or.inr rfl⟩)
      else (show a = j by omega) ▸ two (centerPair Z c).1 (centerPair Z c).2 u
  refine ⟨c,h,?_,?_,rfl⟩
  · funext u
    simp [h]
  · funext z
    rcases z with ⟨⟩|⟨j,u⟩
    · rfl
    · simp [readBatch,h,j.isLt]

theorem mask_pop {s : Fin 2 → ↥Z} {W : Finset (Fin r)} {f : ↥Z → Bool}
    (mask : ∀ z : ↥Z, f z = true ↔ z.val ∈ W) (z : ↥Z) :
    Root.UnitStep.erase f (s 0) (s 1) z = true ↔
      z.val ∈ W \ univ.image (Subtype.val ∘ s) := by
  have iff : z.val ∈ univ.image (Subtype.val ∘ s) ↔ z = s 0 ∨ z = s 1 := by
    constructor
    · intro v
      obtain ⟨u,_,eq⟩ := mem_image.mp v
      have h : z = s u := Subtype.ext eq.symm
      fin_cases u <;> simp [h]
    · rintro (rfl|rfl)
      · exact mem_image.mpr ⟨0,mem_univ _,rfl⟩
      · exact mem_image.mpr ⟨1,mem_univ _,rfl⟩
  rw [mem_sdiff,iff,Root.UnitStep.erase]
  split <;> simp_all

variable [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]

theorem layout_unroll (order : ∀ j, List (Band L m start tip a Z j))
    (qs : List (LastBand L m start tip a Z × LastBand L m start tip a Z))
    (list : ∀ t, t ∈ qs ↔ ∃ p, t = centerPair Z p) :
    Unroll a (Batch a) (Tower.build F (Band L m start tip a Z) low high order (a+1)) qs := by
  intro y W mask i j t mem base
  obtain ⟨c,mid⟩ := (list _).mp mem
  obtain ⟨h,top,rep⟩ := Tower.decode F (Band L m start tip a Z) low high order (a+1) i j t
  obtain ⟨e,eq⟩ := read_seats rep top mid
  refine ⟨readBatch c h,Subtype.val ∘ readSource h,e,?_,eq,?_⟩
  · obtain ⟨yes,no,_⟩ := (rep.src y).mp base
    intro u
    fin_cases u
    · exact (mask _).mp yes
    · exact (mask _).mp no
  · intro z
    rw [rep.pop]
    exact mask_pop (s := readSource h) mask z

omit [Fintype I] [DecidableEq I] [DecidableEq F] in
private theorem distinct {D : Matrix (Cell L m r) (Cell L m r) F}
    (q : Batch a → Index L m) (s : Fin 2 → Fin r)
    (nz : (D.submatrix (choose q s) (choose q s)).det ≠ 0) : s 0 ≠ s 1 := by
  intro eq
  apply nz
  apply Matrix.det_zero_of_row_eq (i := inr (inr 0)) (j := inr (inr 1)) (by simp)
  funext v
  simp [Shell.Chain.choose,eq]

theorem layout_rolls (cap : ∀ i, start i + L i ≤ 2*a+1)
    (order : ∀ j, List (Band L m start tip a Z j))
    (qs : List (LastBand L m start tip a Z × LastBand L m start tip a Z))
    (list : ∀ t, t ∈ qs ↔ ∃ p, t = centerPair Z p) :
    Rolls start tip a (Batch a)
      (Tower.build F (Band L m start tip a Z) low high order (a+1)) qs := by
  intro D y W tight sub mask q src live mem test
  obtain ⟨e,ord⟩ := depth_order cap tight q src test
  let s : Fin 2 → ↥Z := fun u => ⟨src u,sub (mem u)⟩
  obtain ⟨c,h,top,read,sources⟩ := family_exists (q ∘ e) s (fun z => live (e z)) ord
  let pair := centerPair Z c
  obtain ⟨t,rep⟩ := Tower.encode F (Band L m start tip a Z) low high order (a+1)
    pair.1 pair.2 h top
  obtain ⟨d,eq⟩ := read_seats rep top (c := c) rfl
  refine ⟨(pair,t),(list _).mpr ⟨c,rfl⟩,?_,?_⟩
  · apply (rep.src y).mpr
    change Base _ (readSource h 0) (readSource h 1) ()
    rw [sources]
    exact ⟨(mask _).mpr (mem 0),(mask _).mpr (mem 1),fun e =>
      distinct q src test (congrArg Subtype.val e)⟩
  · let l := e.sumCongr (e.sumCongr (Equiv.refl (Fin 2)))
    have same : choose (q ∘ e) (Subtype.val ∘ s) = choose q src ∘ l := by
      funext z
      rcases z with z|(z|u) <;> rfl
    rw [read,sources,same] at eq
    dsimp only
    rw [eq,← submatrix_submatrix,det_submatrix_equiv_self,← submatrix_submatrix,
      det_submatrix_equiv_self]
    exact test

end UMP.HI.Face.Stair.Layout
