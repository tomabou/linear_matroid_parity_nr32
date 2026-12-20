import UMP.ThreePanelLink

/-!
# End-to-end local semantics of the two-panel sweep

The live-bit vector and both numerical rectangles describe one cumulative
Schur complement. A successful test advances the actual selection. A
missing test rules out every actual gain of length three.
-/
namespace UMP.Dictionary.Three.Batch
open Matrix Finset Sum Augment HI.Face.Stair.Direct Shell.Chain Root.UnitStep.Stack
variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ}
  {s t : Selection n} {Z W : Finset (Fin r)} {A : PairMatrix F r n}
  {i : ↥s} {j k : New s} {x y : ↥Z}

structure Inv (h : Completed A s Z) (t : Selection n) (W : Finset (Fin r))
    (m : Bank s Z F) : Prop where
  done : Completed A t W
  block : Blocked A t
  sub : W ⊆ Z
  count : ∃ a : ℕ, (Z \ W).card = 2*a ∧ distance s t = 3*a
  mask : ∀ z : ↥Z, m.2.2 z = true ↔ z.val ∈ W
  table : reads s Z (pick h) (reduced h t W) m

variable {h : Completed A s Z} {m : Bank s Z F}

theorem begin_inv (h : Completed A s Z) (b : Blocked A s) :
    Inv h s Z (startBank (fundamental h)) := by
  refine ⟨h,b,Subset.rfl,⟨0,by simp,by simp [distance]⟩,fun z => ?_,?_⟩
  · simp [startBank,z.property]
  · rw [reduced_start]
    exact initial_reads h

theorem Inv.nonzero (u : Inv h t W m) (b : Blocked A s) :
    ((chartMatrix h).submatrix (named s t Z W) key).det ≠ 0 := by
  obtain ⟨a,num,len⟩ := u.count
  exact (key_exchange h b u.sub num len).mpr u.done

theorem Inv.graded (u : Inv h t W m) (b : Blocked A s) :
    Complementary 3 (grade s (pick h)) (reduced h t W) :=
  Complementary.after (grade_chart h) _ (u.nonzero b)

theorem Inv.test (u : Inv h t W m) (b : Blocked A s)
    (i : ↥s) (j k : New s) (x y : ↥Z) :
    legal s Z m (i,false) (i,true) (path j k x y) ↔
       (x.val ∈ W ∧ y.val ∈ W ∧ x ≠ y) ∧
       ((reduced h t W).submatrix (nodes (pick h) i j k x y) (nodes (pick h) i j k x y)).det ≠ 0 := by
  have sk := skew_after (flip h) _ (u.nonzero b)
  rw [(Batch.correct s Z (pick h)).minor u.table (u.graded b) sk]
  apply and_congr_left
  intro _
  change (m.2.2 x = true ∧ m.2.2 y = true ∧ x ≠ y) ↔ _
  rw [u.mask,u.mask]

omit [DecidableEq F] in
private theorem append_inj {I R U : Type} [Fintype I] [Fintype R]
    [DecidableEq I] [DecidableEq R] (M : Matrix U U F) (i : I → U) (j : R → U)
    (hi : (M.submatrix i i).det ≠ 0)
    (hj : ((Shell.Chain.residual M i).submatrix j j).det ≠ 0) :
    Function.Injective (Sum.elim i j) := by
  intro c d eq
  by_contra ne
  have nz := mul_ne_zero hi hj
  rw [← det_union M i j hi] at nz
  exact nz (Matrix.det_zero_of_row_eq ne (funext fun e => by simp [Matrix.submatrix_apply,eq]))

theorem Inv.hit (u : Inv h t W m) (b : Blocked A s)
    (yes : legal s Z m (i,false) (i,true) (path j k x y)) :
    Shortest A t (change t i j k) ∧ distance t (change t i j k) = 3 ∧
    Inv h (change t i j k) (drop W x y)
      ((machine s Z F).commit m (i,false) (i,true) (path j k x y)) := by
  obtain ⟨⟨left,right,xy⟩,nd⟩ := (u.test b i j k x y).mp yes
  have nz := u.nonzero b
  have inj := append_inj (chartMatrix h) (named s t Z W) (nodes (pick h) i j k x y) nz nd
  have f := free_of_inj (pick h) inj left right xy
  obtain ⟨a,num,len⟩ := u.count
  obtain ⟨num',len'⟩ := f.accumulate u.sub num len
  have sub' : drop W x y ⊆ Z := sdiff_subset.trans u.sub
  have done : Completed A (change t i j k) (drop W x y) := by
    apply (key_exchange h b sub' num' len').mp
    rw [f.equal_det u.sub h nz]
    exact mul_ne_zero nz nd
  obtain ⟨dist,size,_⟩ := f.shape
  have sh : Shortest A t (change t i j k) :=
    ⟨⟨done.independent,size⟩,fun _ g => dist.trans_le (gain_bound u.block g)⟩
  refine ⟨sh,dist,done,still_blocked u.done.independent sh dist,sub',⟨a+1,num',len'⟩,?_,?_⟩
  · intro z
    change Root.UnitStep.erase m.2.2 x y z = true ↔ _
    simp only [Root.UnitStep.erase,drop,mem_sdiff,mem_insert,mem_singleton,
      ← Subtype.ext_iff]
    split <;> simp_all only [u.mask,Bool.false_eq_true] <;> grind
  · obtain ⟨e,he⟩ := f.order (pick h) u.sub
    unfold reduced
    rw [← residual_join _ _ _ _ e he nz nd]
    have c := Batch.correct s Z (pick h)
    exact c.update _ _ u.table (u.graded b) _ _ _ _
      ((layout s Z (pick h)).matches_points 1 (i,false) (i,true) (path j k x y))
      (c.grades _ _ _) nd

theorem Inv.close (u : Inv h t W m) (b : Blocked A s)
    (no : ¬ ∃ p, Candidate (legal s Z m) (centers s) p) :
    ∀ v, Gain A t v → 5 ≤ distance t v := by
  intro v g
  by_contra bad
  have d : distance t v = 3 := by
    have := gain_bound u.block g
    have := g.length
    omega
  have sh : Shortest A t v := ⟨g,fun _ gain => d.trans_le (gain_bound u.block gain)⟩
  obtain ⟨Y,sub',ok,pair⟩ := shortest_completed u.done sh
  obtain ⟨a,num,len⟩ := u.count
  obtain ⟨i,j,k,x,y,f,rfl,rfl⟩ := witness h b u.sub num len g d sub' pair ok
  obtain ⟨num',len'⟩ := f.accumulate u.sub num len
  have det := (key_exchange h b (sub'.trans u.sub) num' len').mpr ok
  apply no
  refine ⟨(((i,false),(i,true)),path j k x y), (centers_mem s).mpr ⟨i,rfl,rfl⟩,
    (u.test b i j k x y).mpr ⟨⟨f.left,f.right,f.xy⟩,?_⟩⟩
  rw [f.equal_det u.sub h (u.nonzero b)] at det
  exact right_ne_zero_of_mul det

end UMP.Dictionary.Three.Batch
