import UMP.RootStackGrade

/-!
# Reading and updating rectangular panels of a single complementary matrix

Map a returned path to the two endpoints of every selected option, with
one low grade and one high grade per panel. Repetitions are allowed. The
bridge holds for every stack, not just for successful calls. It works on
the new positions only and does not require them to form prefixes.
-/

namespace UMP.Root.UnitStep.Stack
open UMP.Shell.Chain Matrix

variable {F K X S T R U J M : Type} [Field F] [Field K] {k a : ℕ}
    {g : U → ℕ}

def two (i j : R) (u : Fin 2) : R := if u = 0 then i else j

structure Grid (R T U : Type) where
  lo : R → R → T → ℕ → Fin 2 → U
  hi : R → R → T → ℕ → Fin 2 → U

def seedGrid (x : X → U) : Grid X Unit U where
  lo i j _ _ := two (x i) (x j)
  hi i j _ _ := two (x i) (x j)

def Grid.add (b : Grid R T U) (k : ℕ) (x : R → U) (y : J → U) :
    Grid J (Path R T) U where
  lo _ _ t l := if l = k then x ∘ two t.1.1 t.1.2 else b.lo t.1.1 t.1.2 t.2 l
  hi i j t l := if l = k then y ∘ two i j else b.hi t.1.1 t.1.2 t.2 l

abbrev Points (a : ℕ) (U : Type) := Fin 2 × Fin (2*a+1+1) → U

def Grid.points (b : Grid R T U) (a : ℕ) (i j : R) (p : T) : Points a U :=
  fun (u,l) => if l.val ≤ a then b.lo i j p l.val u else b.hi i j p l.rev.val u

def Matches (k : ℕ) (b : Grid R T U) (i j : R) (t : T) (f : Points a U) : Prop :=
  ∀ l : Fin (2*a+1+1), l.val < k →
    slots f (Equiv.refl _) l = b.lo i j t l.val ∧
    slots f (Equiv.refl _) l.rev = b.hi i j t l.val

def Local (b : Grid R T U) (D : Matrix U U F) (i j : R) (t : T) (n : ℕ) : Prop :=
  (D.submatrix (b.lo i j t n) (b.hi i j t n)).det ≠ 0

/-- Read a new panel from the same global table as its child. -/
def Reads (rel : Matrix U U F → M → Prop) (x : R → U) (y : J → U)
    (D : Matrix U U F) (m : Panel J R F M) : Prop :=
  rel D m.2 ∧ ∀ i j, m.1 j i = D (x i) (y j)

def Ground (base : M → R → R → T → Prop) (m : Panel J R F M)
    (_ _ : J) (p : Path R T) : Prop := base m.2 p.1.1 p.1.2 p.2

structure Panels (a k : ℕ) (g : U → ℕ) (d : Device R S T M) (b : Grid R T U)
    (rel : Matrix U U F → M → Prop) (base chain : M → R → R → T → Prop) : Prop where
  ages : ∀ i j p n, n < k → ∀ u,
    g (b.lo i j p n u) = n ∧ g (b.hi i j p n u) = 2*a+1-n
  test : ∀ D m, rel D m → ∀ i j t,
    chain m i j t ↔ base m i j t ∧ ∀ n, n < k → Local b D i j t n
  update : ∀ D m, rel D m → Complementary (2*a+1) g D →
    ∀ i j t (f : Points a U), Matches k b i j t f →
    Graded g f (Equiv.refl _) → (D.submatrix f f).det ≠ 0 →
    rel (residual D f) (d.commit m i j t)

theorem seed_panels [DecidableEq X] (a : ℕ) (g : U → ℕ) (x : X → U) :
    Panels (F := F) a 0 g origin (seedGrid x) (fun _ _ => True) Base Base := by
  exact ⟨fun _ _ _ _ h => False.elim (Nat.not_lt_zero _ h),
    fun _ _ _ _ _ _ => by simp,fun _ _ _ _ _ _ _ _ _ _ _ => trivial⟩

variable {d : Device R S T M} {b : Grid R T U} {rel : Matrix U U F → M → Prop}
    {base chain : M → R → R → T → Prop}

theorem Panels.add [DecidableEq R] [Fintype R] [DecidableEq F]
    (h : Panels a k g d b rel base chain) (bound : k ≤ a)
    (x : R → U) (y : J → U) (hx : ∀ r, g (x r) = k)
    (hy : ∀ j, g (y j) = 2*a+1-k) (xs : List R) :
    Panels a (k+1) g (d.rise xs) (b.add k x y) (Reads rel x y) (Ground base)
      (fun m => Chain m.1 (chain m.2)) := by
  constructor
  · intro i j t n hn u
    by_cases eq : n = k
    · simp [Grid.add,eq,hx,hy]
    · simpa [Grid.add,eq] using h.ages t.1.1 t.1.2 t.2 n (by omega) u
  · rintro D ⟨A,m⟩ ⟨read,mat⟩ i j ⟨⟨e,f⟩,p⟩
    change ∀ i j, A j i = D (x i) (y j) at mat
    let t : Path R T := ((e,f),p)
    have top : Local (b.add k x y) D i j t k ↔ Cross (A i) (A j) e f := by
      simp [Local,Grid.add,t,det_fin_two,two,mat,Cross,sub_ne_zero,mul_comm (D (x e) (y j))]
    have lower (n : ℕ) (hn : n < k) :
        Local (b.add k x y) D i j t n ↔ Local b D e f p n := by
      simp [Local,Grid.add,hn.ne,t]
    change Cross (A i) (A j) e f ∧ chain m e f p ↔
      base m e f p ∧ ∀ n, n < k+1 → Local (b.add k x y) D i j t n
    rw [h.test _ _ read]
    constructor
    · rintro ⟨cross,src,old⟩
      refine ⟨src,?_⟩
      intro n hn
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | lt
      · exact top.mpr cross
      · exact (lower n lt).mpr (old n lt)
    · rintro ⟨src,all⟩
      exact ⟨top.mp (all k (by omega)),src,fun n hn => (lower n hn).mp (all n (by omega))⟩
  · rintro D ⟨A,m⟩ ⟨read,mat⟩ tight i j ⟨⟨u,v⟩,p⟩ f cover graded det
    change ∀ i j, A j i = D (x i) (y j) at mat
    have old : Matches k b u v p f := by
      intro l hl
      simpa [Grid.add,hl.ne] using cover l (by omega)
    let l : Fin (2*a+1+1) := ⟨k,by omega⟩
    have top := cover l (Nat.lt_succ_self k)
    have xl : slots f (Equiv.refl _) l = x ∘ two u v := by
      simpa [Grid.add,l] using top.1
    have yl : slots f (Equiv.refl _) l.rev = y ∘ two i j := by
      simpa [Grid.add,l] using top.2
    refine ⟨h.update _ _ read tight _ _ _ f old graded det,?_⟩
    intro z w
    have upd := tight.eliminate2 graded det l x hx (two u v)
      (fun j => by rw [xl]; rfl) (y w) z
    simp only [Device.rise,correct_eq]
    rw [upd,yl]
    simp [two,Root.eliminate2,minor2,mat]

theorem Grid.matches_points (b : Grid R T U) (a : ℕ) (i j : R) (t : T) :
    Matches (a+1) b i j t (b.points a i j t) := by
  intro l hl
  have high : ¬ l.rev.val ≤ a := by rw [Fin.val_rev]; omega
  constructor
  · funext u
    simp [Grid.points,slots,Nat.le_of_lt_succ hl]
  · funext u
    simp only [slots,Grid.points,Equiv.refl_apply,high,↓reduceIte,Fin.rev_rev]

theorem Panels.grades (h : Panels a (a+1) g d b rel base chain) (i j : R) (t : T) :
    Graded g (b.points a i j t) (Equiv.refl _) := by
  intro l u
  by_cases low : l.val ≤ a
  · simpa [Grid.points,low] using (h.ages i j t l.val (by omega) u).1
  · have high : l.rev.val < a+1 := by rw [Fin.val_rev]; omega
    have age := (h.ages i j t _ high u).2
    have eq : 2*a+1-l.rev.val = l.val := by rw [Fin.val_rev]; omega
    rw [eq] at age
    simpa [Grid.points,low] using age

def Minor (b : Grid R T U) (a : ℕ) (D : Matrix U U F) (base : R → R → T → Prop)
    (i j : R) (t : T) : Prop :=
  base i j t ∧ (D.submatrix (b.points a i j t) (b.points a i j t)).det ≠ 0

theorem Panels.minor (h : Panels a (a+1) g d b rel base chain)
    {D : Matrix U U F} {m : M} (full : rel D m) (tight : Complementary (2*a+1) g D)
    (skew : ∀ u v, D u v = -D v u) : chain m = Minor b a D (base m) := by
  funext i j t
  apply propext
  rw [h.test _ _ full,Minor,tight.det_iff_half (h.grades i j t) skew]
  apply and_congr_right
  intro _
  have eq (l : Fin (2*a+1+1)) (hl : l.val < a+1) :
      panel2 D (b.points a i j t) (Equiv.refl _) l =
        D.submatrix (b.lo i j t l.val) (b.hi i j t l.val) := by
    obtain ⟨x,y⟩ := b.matches_points a i j t l hl
    rw [panel2,x,y]
  constructor
  · intro all l hl
    rw [eq l (by omega)]
    exact all _ (by omega)
  · intro all n hn
    let l : Fin (2*a+1+1) := ⟨n,by omega⟩
    have nz := all l (Nat.le_of_lt_succ hn)
    rw [eq l hn] at nz
    exact nz


theorem skew_after {I : Type} [Fintype I] [DecidableEq I]
    {D : Matrix U U F} (skew : ∀ u v, D u v = -D v u)
    (f : I → U) (det : (D.submatrix f f).det ≠ 0) :
    ∀ u v, residual D f u v = -residual D f v u := by
  have flip {A B : Type} (x : A → U) (y : B → U) :
      (D.submatrix x y)ᵀ = -(D.submatrix y x) := by
    ext i j
    exact skew _ _
  have neg : Dᵀ = -D := by
    ext i j
    exact skew _ _
  have inv : (D.submatrix f f)⁻¹ᵀ = -(D.submatrix f f)⁻¹ := by
    rw [transpose_nonsing_inv,flip]
    apply inv_eq_left_inv
    rw [Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det)]
  have eq : (residual D f)ᵀ = -residual D f := by
    unfold residual
    rw [transpose_sub,transpose_mul,transpose_mul,inv,flip,flip,neg]
    simp [Matrix.mul_assoc,sub_eq_add_neg,add_comm]
  intro u v
  exact congrArg (fun L : Matrix U U F => L v u) eq

/-- Iterate the actual global residual on the returned path list. It is
a mathematical reference function, independent of the numerical device. -/
noncomputable def applyAll (a : ℕ) (b : Grid R T U) :
    Matrix U U F → List (Path R T) → Matrix U U F
  | D, [] => D
  | D, ((i,j),t)::ps => applyAll a b (residual D (b.points a i j t)) ps

theorem Panels.steps (h : Panels a (a+1) g d b rel base chain)
    {D : Matrix U U F} {m n : M} {ps : List (Path R T)} (full : rel D m)
    (tight : Complementary (2*a+1) g D) (skew : ∀ u v, D u v = -D v u)
    (run : Steps d chain m ps n) :
    let E := applyAll a b D ps
    rel E n ∧ Complementary (2*a+1) g E ∧ ∀ u v, E u v = -E v u := by
  induction run generalizing D with
  | done => exact ⟨full,tight,skew⟩
  | @more m n i j t ps yes _ ih =>
    rw [h.minor full tight skew] at yes
    have det := yes.2
    have updated := h.update _ _ full tight i j t _ (b.matches_points a i j t)
      (h.grades i j t) det
    exact ih updated (tight.after _ det) (skew_after skew _ det)

variable [Fintype R] [DecidableEq R] [DecidableEq X] {σ : F →+* K}
    {directions : M → R → X → K} {valid : M → S → Prop}
    {record : M → R → R → T → S → Prop}
    {D : Matrix U U F} {m : M}

theorem Panels.findNext (h : Panels a (a+1) g d b rel base chain)
    (model : Model σ d directions valid chain record) (full : rel D m)
    (tight : Complementary (2*a+1) g D) (skew : ∀ u v, D u v = -D v u)
    (qs : List (R × R)) {s : Registry R S} (hs : Valid (directions m) (valid m) s) :
    let z := Stack.findNext (d.snap m) qs s
    (∀ p, z.out = some p → Candidate (Minor b a D (base m)) qs p ∧
      rel (residual D (b.points a p.1.1 p.1.2 p.2)) (d.commit m p.1.1 p.1.2 p.2)) ∧
    (z.out = none ↔ ¬ ∃ p, Candidate (Minor b a D (base m)) qs p) := by
  have run := model.correct m
  refine ⟨?_,?_⟩
  · intro p hit
    have win := ((run.findNext qs hs).2.2.1 _ hit).1
    rw [h.minor full tight skew] at win
    exact ⟨win,h.update _ _ full tight _ _ _ _ (b.matches_points _ _ _ _)
      (h.grades _ _ _) win.2.2⟩
  · rw [← h.minor full tight skew]
    exact run.findNext_none_iff qs hs

/-- The residual reached by the single pass has no feasible path from
the original list of central pairs. Failed requests are included in the
visit bound. -/
theorem Panels.phase (h : Panels a (a+1) g d b rel base chain)
    (model : Model σ d directions valid chain record) (full : rel D m)
    (tight : Complementary (2*a+1) g D) (skew : ∀ u v, D u v = -D v u)
    (qs : List (R × R)) :
    let z := Stack.phase d qs m
    let E := applyAll a b D z.pivots
    rel E z.table ∧ (¬ ∃ p, Candidate (Minor b a E (base z.table)) qs p) ∧
    z.visits ≤ credit (d.snap m) (id,d.init) +
      z.pivots.length * ((d.snap m).cap + (d.snap m).toll) := by
  obtain ⟨_,steps,_,stop,cost⟩ := model.phase qs m
  obtain ⟨next,comp,neg⟩ := h.steps full tight skew steps
  rw [h.minor next comp neg] at stop
  exact ⟨next,stop,cost⟩

end UMP.Root.UnitStep.Stack
