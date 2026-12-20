import UMP.DictionaryThree

/-!
# The four-by-four minor for an actual length-three gain

A choice names one removed pair, two incoming pairs, and two dropped
singletons. Use one row and column order in which the tight matrix is
block diagonal. The two small determinants are the root tests at the two
successive ages.
-/

namespace UMP.Dictionary.Three

open Augment Finset

variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ} {A : PairMatrix F r n}
  {s t : Selection n} {Z W : Finset (Fin r)}

structure Four (s t : Selection n) (Z W : Finset (Fin r)) where
  i : ↥s
  j : Fin n
  k : Fin n
  x : ↥Z
  y : ↥Z
  out : s \ t = {i.val}
  incoming : t \ s = {j,k}
  drops : Z \ W = {x.val,y.val}
  jk : j ≠ k
  xy : x ≠ y

def two {α : Type} (a b : α) (u : Fin 2) : α := if u = 0 then a else b

theorem two_inj {α : Type} {a b : α} (hne : a ≠ b) : Function.Injective (two a b) := by
  intro i j eq
  unfold two at eq
  split at eq <;> split at eq <;> first | contradiction | omega | exact absurd eq.symm hne

noncomputable section

namespace Four

variable (f : Four s t Z W)

include f in
theorem singles : (Z \ W).card = 2 := by
  rw [f.drops]
  simp [show f.x.val ≠ f.y.val from fun he => f.xy (Subtype.ext he)]

include f in
theorem length : distance s t = 3 := by
  simp [distance,f.out,f.incoming,f.jk]

theorem old_out : f.i.val ∉ t :=
  (mem_sdiff.mp (show f.i.val ∈ s \ t by rw [f.out]; simp)).2

theorem coming (u : Fin 2) : two f.j f.k u ∈ t \ s := by
  rw [f.incoming]
  unfold two
  split <;> simp

theorem leaves (u : Fin 2) : (two f.x f.y u).val ∉ W := by
  refine (mem_sdiff.mp (show (two f.x f.y u).val ∈ Z \ W from ?_)).2
  rw [f.drops]
  unfold two
  split <;> simp

def rows : Fin 2 ⊕ Fin 2 → ↥(removed s t Z W)
  | .inl u => ⟨.inl (f.i,two false true u), (removed_real _).mpr f.old_out⟩
  | .inr u => ⟨.inr (two f.x f.y u), (removed_single _).mpr (f.leaves u)⟩

theorem rows_inj : Function.Injective f.rows := by
  rintro (u|u) (v|v) he
  · exact congrArg Sum.inl (two_inj Bool.false_ne_true
      (congrArg Prod.snd (Sum.inl.inj (congrArg Subtype.val he))))
  · simp [rows] at he
  · simp [rows] at he
  · exact congrArg Sum.inr (two_inj f.xy (Sum.inr.inj (congrArg Subtype.val he)))

def rowOrder : Fin 2 ⊕ Fin 2 ≃ ↥(removed s t Z W) :=
  Equiv.ofBijective f.rows ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨f.rows_inj,by simp [removal_count,f.out,f.singles]⟩)

variable (b : Fin n → Bool)

def col (u : Fin 2) (a : Bool) : Fresh s t :=
  (⟨two f.j f.k u,f.coming u⟩,a)

def cols : Fin 2 ⊕ Fin 2 → Fresh s t
  | .inl u => f.col u (b (two f.j f.k u))
  | .inr u => f.col u (!b (two f.j f.k u))

theorem cols_inj : Function.Injective (f.cols b) := by
  rintro (u|u) (v|v) he <;>
    have a := two_inj f.jk (congrArg (fun z : Fresh s t => z.1.val) he) <;> subst v <;>
      simp [cols,col] at he ⊢

def colOrder : Fin 2 ⊕ Fin 2 ≃ Fresh s t :=
  Equiv.ofBijective (f.cols b) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨f.cols_inj b,by simp only [Fresh,Fintype.card_prod,Fintype.card_coe]; simp [f.incoming,f.jk]⟩)

def order : ↥(removed s t Z W) ≃ Fresh s t := f.rowOrder.symm.trans (f.colOrder b)

def index : Fin 2 ⊕ Fin 2 ≃ ↥(removed s t Z W) ⊕ Fin 0 :=
  f.rowOrder.trans (Equiv.sumEmpty _ _).symm

theorem row_left (u : Fin 2) :
    (view (f.order b) side).row (f.index (.inl u)) = .inl (f.i.val,two false true u) := rfl

theorem row_right (u : Fin 2) :
    (view (f.order b) side).row (f.index (.inr u)) = .inr (.inl (two f.x f.y u).val) := rfl

theorem col_at (u : Fin 2 ⊕ Fin 2) :
    (view (f.order b) side).col (f.index u) = .inl (name (f.cols b u)) := by
  change Sum.inl (name (f.order b (f.rowOrder u))) = _
  rw [order,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

end Four

variable (h : Completed A s Z)

def low (i : ↥s) (a : Bool) (j : Fin n) : F :=
  tight h (.inl (i.val,a)) (.inl (j,(pick h j).1))

def high (j : Fin n) (x : ↥Z) : F :=
  tight h (.inr (.inl x.val)) (.inl (j,!(pick h j).1))

theorem high_off (i : ↥s) (a : Bool) (j : Fin n) (hj : j ∉ s) :
    tight h (.inl (i.val,a)) (.inl (j,!(pick h j).1)) = 0 := by
  simp [tight,Frozen.Chart.keepTight,Frozen.Chart.slack,Frozen.Chart.deadline,
    chart,i.property,hj]

theorem low_off (x : ↥Z) (j : Fin n) (hj : j ∉ s) :
    tight h (.inr (.inl x.val)) (.inl (j,(pick h j).1)) = 0 := by
  simp [tight,Frozen.Chart.keepTight,Frozen.Chart.slack,Frozen.Chart.deadline,
    chart,hj]

namespace Four

variable (f : Four s t Z W)

def L : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun a u => low h f.i (two false true a) (two f.j f.k u)

def H : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun a u => high h (two f.j f.k u) (two f.x f.y a)

theorem blocks :
    (((view (f.order (fun j => (pick h j).1)) side).minor (tight h)).submatrix f.index f.index) =
      Matrix.fromBlocks (f.L h) 0 0 (f.H h) := by
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.submatrix_apply,Frozen.Selection.minor,Matrix.of_apply,
      f.row_left,f.row_right,f.col_at]
  · rfl
  · rename_i a u
    exact high_off h f.i (two false true a) _ (mem_sdiff.mp (f.coming u)).2
  · rename_i a u
    exact low_off h (two f.x f.y a) _ (mem_sdiff.mp (f.coming u)).2
  · rfl

/-- The column enumeration is chosen so no residual permutation sign is needed. -/
theorem determinant (b : Blocked A s) :
    (minor h (f.order (fun j => (pick h j).1))).det = (f.L h).det * (f.H h).det := by
  rw [← tight_det h _ b (k := 1) f.singles f.length,
    ← Matrix.det_submatrix_equiv_self f.index,f.blocks h,Matrix.det_fromBlocks_zero₁₂]

theorem test (b : Blocked A s) (hw : W ⊆ Z) :
    Completed A t W ↔
      Root.Cross (low h f.i false) (low h f.i true) f.j f.k ∧
      Root.Cross (high h f.j) (high h f.k) f.x f.y := by
  rw [← minor_iff h (f.order (fun j => (pick h j).1)) hw,f.determinant h b,
    Matrix.det_fin_two,Matrix.det_fin_two,mul_ne_zero_iff,sub_ne_zero,sub_ne_zero]
  change (_ ∧ high h f.j f.x * high h f.k f.y ≠ high h f.k f.x * high h f.j f.y) ↔ _
  rw [mul_comm (high h f.k f.x)]
  rfl

end Four
def replace (i : ↥s) (j k : Fin n) : Selection n :=
  insert j (insert k (s.erase i.val))

theorem replace_out (i : ↥s) {j k : Fin n} (hj : j ∉ s) (hk : k ∉ s) :
    s \ replace i j k = {i.val} := by
  rw [replace,sdiff_insert_of_notMem hj,sdiff_insert_of_notMem hk,sdiff_erase i.property]
  simp

theorem replace_in (i : ↥s) {j k : Fin n} (hj : j ∉ s) (hk : k ∉ s) :
    replace i j k \ s = {j,k} := by
  ext u
  simp only [replace,mem_sdiff,mem_insert,mem_singleton,mem_erase]
  by_cases h : u = j
  · subst u
    simp [hj]
  by_cases h' : u = k
  · subst u
    simp [hk]
  simp [h,h']

theorem from_diffs (i : ↥s) {j k : Fin n} (ha : s \ t = {i.val})
    (hb : t \ s = {j,k}) : t = replace i j k := by
  ext u
  have a : (u ∈ s ∧ u ∉ t) ↔ u = i.val := by
    rw [← mem_sdiff,ha,mem_singleton]
  have b : (u ∈ t ∧ u ∉ s) ↔ u = j ∨ u = k := by
    rw [← mem_sdiff,hb,mem_insert,mem_singleton]
  simp only [replace,mem_insert,mem_erase]
  by_cases ht : u ∈ t <;> by_cases hs : u ∈ s <;> simp [ht,hs] at a b ⊢ <;> tauto

theorem from_cross (b : Blocked A s) (i : ↥s) {j k : Fin n}
    (hj : j ∉ s) (hk : k ∉ s)
    (lo : Root.Cross (low h i false) (low h i true) j k)
    (hi : Root.Independent (high h j) (high h k)) :
    Shortest A s (replace i j k) ∧ distance s (replace i j k) = 3 := by
  obtain ⟨x,y,cross⟩ := hi
  have xy : x ≠ y := by intro e; subst y; exact cross rfl
  have jk : j ≠ k := by intro e; subst k; exact lo rfl
  let W := Z \ {x.val,y.val}
  have hz : {x.val,y.val} ⊆ Z := insert_subset_iff.mpr ⟨x.property,singleton_subset_iff.mpr y.property⟩
  let f : Four s (replace i j k) Z W :=
    ⟨i,j,k,x,y,replace_out i hj hk,replace_in i hj hk,Finset.sdiff_sdiff_eq_self hz,jk,xy⟩
  have hw : W ⊆ Z := sdiff_subset
  have ok := (f.test h b hw).mpr ⟨lo,cross⟩
  have g := (sound h ((pivot_iff h).mpr ⟨hw,ok⟩) f.singles).1
  exact ⟨⟨g,fun _ gu => f.length.le.trans (gain_bound b gu)⟩,f.length⟩

theorem to_cross (b : Blocked A s) (g : Gain A s t) (len : distance s t = 3) :
    ∃ (i : ↥s) (j k : Fin n), j ∉ s ∧ k ∉ s ∧ t = replace i j k ∧
      Root.Cross (low h i false) (low h i true) j k ∧
      Root.Independent (high h j) (high h k) := by
  have st : Shortest A s t := ⟨g,fun _ gu => len.le.trans (gain_bound b gu)⟩
  obtain ⟨W,hw,ok,size⟩ := shortest_completed h st
  have a := g.length
  unfold distance at len a
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (s \ t).card = 1 by omega)
  obtain ⟨j,k,jk,hjk⟩ := card_eq_two.mp (show (t \ s).card = 2 by omega)
  obtain ⟨x,y,xy,hxy⟩ := card_eq_two.mp size
  let p : ↥s := ⟨i,(mem_sdiff.mp (show i ∈ s \ t by rw [hi]; simp)).1⟩
  let u : ↥Z := ⟨x,(mem_sdiff.mp (show x ∈ Z \ W by rw [hxy]; simp)).1⟩
  let v : ↥Z := ⟨y,(mem_sdiff.mp (show y ∈ Z \ W by rw [hxy]; simp)).1⟩
  let f : Four s t Z W := ⟨p,j,k,u,v,hi,hjk,hxy,jk,fun e => xy (congrArg Subtype.val e)⟩
  obtain ⟨lo,highTest⟩ := (f.test h b hw).mp ok
  exact ⟨p,j,k,(mem_sdiff.mp (show j ∈ t \ s by rw [hjk]; simp)).2,
    (mem_sdiff.mp (show k ∈ t \ s by rw [hjk]; simp)).2,
    from_diffs p hi hjk,lo,u,v,highTest⟩

theorem root_ray (b : Blocked A s) :
    (∃ t, Gain A s t ∧ distance s t = 3) ↔
      ∃ i : ↥s,
        Root.Independent
          (Root.ray (fun j : ↥(univ \ s) => high h j.val) (fun j => low h i false j.val))
          (Root.ray (fun j : ↥(univ \ s) => high h j.val) (fun j => low h i true j.val)) := by
  constructor
  · rintro ⟨t,g,len⟩
    obtain ⟨i,j,k,hj,hk,_,lo,hi⟩ := to_cross h b g len
    refine ⟨i,(Root.equal_age _ _ _).mpr ?_⟩
    exact ⟨⟨j,mem_sdiff.mpr ⟨mem_univ _,hj⟩⟩,⟨k,mem_sdiff.mpr ⟨mem_univ _,hk⟩⟩,lo,hi⟩
  · rintro ⟨i,ind⟩
    obtain ⟨j,k,lo,hi⟩ := (Root.equal_age _ _ _).mp ind
    obtain ⟨g,len⟩ := from_cross h b i (mem_sdiff.mp j.property).2 (mem_sdiff.mp k.property).2 lo hi
    exact ⟨_,g.1,len⟩

end
end UMP.Dictionary.Three
