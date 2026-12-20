import UMP.WallRecoverShape

/-! # Transport of a physical witness between two test rows

The ordinary entries are fixed. Neither lower reachability nor the inner
two-column continuations touch the test position. At the join the two
entries come from one and the same predecessor. -/

namespace UMP.Shell.Chain.Probe

variable {X F : Type*} [Field F] {h p f b : ℕ} {a : X → ℕ}
    {sw : X → X} {r t u x y : X} {M B : Matrix X X F}

theorem Reach.change_test (path : Reach M a sw p r b u)
    (tight : Complementary (2*h+1) a M)
    (same : ∀ i, i ≠ t → ∀ j, j ≠ t → M i j = B i j)
    (gt : a t = 2*h+1-f) (bf : b ≤ f) (bt : b ≤ 2*h+1-f) :
    Reach B a sw p r b u := by
  induction path with
  | start => exact .start
  | @step n v w _ gv gw nz ih =>
    have e := tight _ _ nz
    have nv : v ≠ t := fun eq => by rw [eq] at gv; omega
    have nw : sw w ≠ t := fun eq => by rw [eq] at e; omega
    exact .step (ih (by omega) (by omega)) gv gw ((same v nv _ nw).symm.trans_ne nz)

theorem Tail.change_test (path : Tail M a sw h b x y)
    (tight : Complementary (2*h+1) a M)
    (same : ∀ i, i ≠ t → ∀ j, j ≠ t → M i j = B i j)
    (tb : a t ≤ b) : Tail B a sw h b x y := by
  induction path with
  | middle eq => exact .middle eq
  | @step n x y u v nh gx gy nz _ ih =>
    obtain ⟨_,gu,gv⟩ := minor_grades tight gx gy nz
    have nx : sw x ≠ t := fun eq => by rw [eq] at gx; omega
    have ny : sw y ≠ t := fun eq => by rw [eq] at gy; omega
    have nu : u ≠ t := fun eq => by rw [eq] at gu; omega
    have nv : v ≠ t := fun eq => by rw [eq] at gv; omega
    refine .step nh gx gy ?_ (ih (by omega))
    rw [minor,same _ nx _ nu,same _ nx _ nv,same _ ny _ nu,same _ ny _ nv] at nz
    exact nz

variable {E : Type*} [AddCommGroup E] [Module F E] {v : X → E} {β : E →ₗ[F] F}

/-- The negative test row in the alternating table contributes exactly
one minus sign to the boundary minor, in every characteristic. -/
theorem direction_neg_row (tx : B t x = -β (v x)) (ty : B t y = -β (v y))
    (ux : M u x = B u x) (uy : M u y = B u y) :
    minor B u t x y = -β (direction M v u x y) := by
  have e : minor B u t x y = (-β) (direction B v u x y) :=
    direction_test B v (-β) u t x y tx ty
  rw [e,LinearMap.neg_apply,direction,direction,ux,uy]

/-- Only ordinary data are read. The terminal directions are independent
of the test, including the stored common predecessor. -/
def Recovered (M : Matrix X X F) (a : X → ℕ) (sw : X → X) (r t : X)
    (h p f : ℕ) (v : X → E) (z : E) : Prop :=
  if f ≤ h then
    ∃ u, Reach M a sw p r f u ∧ a u = f ∧ v u = z
  else
    let b := 2*h+1-f
    ∃ u x y, Reach M a sw p r b u ∧ a u = b ∧ u ≠ t ∧ a x = f ∧ a y = f ∧
      Tail M a sw h b x y ∧ direction M v u x y = z

variable {z : E} [Fintype X] [DecidableEq X]

/-- Even a zero direction has a complete physical profile if its two
paths fit together. The two high endpoints cannot coincide because a
middle pair has no fixed point and each later step is a nonzero minor. -/
theorem Recovered.profile (path : Recovered M a sw r t h p f v z)
    (L : Layout a sw r t h p f) (pf : p ≤ f) (size : Fintype.card X = 2*(f-p+1))
    (tight : Complementary (2*h+1) a M) : Shape a h p f := by
  unfold Recovered at path
  split at path
  · obtain ⟨u,prev,gu,_⟩ := path
    exact prev.profile_single tight size gu L.probe pf (by assumption)
  · obtain ⟨u,x,y,prev,gu,nu,gx,gy,back,_⟩ := path
    have cap := L.cap
    have nr : x ≠ r := fun e => by rw [e,L.anchor] at gx; omega
    have nt : x ≠ t := fun e => by rw [e,L.probe] at gx; omega
    have ne : x ≠ y := by
      intro eq
      subst y
      generalize 2*h+1-f = b at back
      cases back with
      | middle fixed => exact (L.pair x nr nt).1 fixed
      | step _ _ _ nz _ => exact nz (by rw [minor,mul_comm,sub_self])
    exact prev.profile_double back tight size gu L.probe nu gx gy ne L.cap (by omega)

/-- One fixed recovery suffix and prefix work simultaneously for all
tests detecting their direction. There is no shape or prefix hypothesis. -/
theorem Recovered.det (path : Recovered M a sw r t h p f v z)
    (L : Layout a sw r t h p f) (pf : p ≤ f) (size : Fintype.card X = 2*(f-p+1))
    (old : Complementary (2*h+1) a M) (tight : Complementary (2*h+1) a B)
    (skew : ∀ i j, B i j = -B j i)
    (same : ∀ i, i ≠ t → ∀ j, j ≠ t → M i j = B i j)
    (row : ∀ i, a i = f → B t i = -β (v i)) (nz : β z ≠ 0) :
    B.det ≠ 0 := by
  have cap := L.cap
  have gt := L.probe
  apply det_of_path L tight skew size pf
  unfold Recovered at path
  by_cases low : f ≤ h
  · rw [ite_eq_left low] at path ⊢
    obtain ⟨u,prev,gu,rfl⟩ := path
    refine ⟨u,prev.change_test old same gt le_rfl (by omega),gu,?_⟩
    rw [skew,row _ gu,neg_neg]
    exact nz
  · rw [ite_eq_right low] at path ⊢
    obtain ⟨u,x,y,prev,gu,nu,gx,gy,back,rfl⟩ := path
    have nx : x ≠ t := fun e => by rw [e] at gx; omega
    have ny : y ≠ t := fun e => by rw [e] at gy; omega
    refine ⟨u,x,y,prev.change_test old same gt (by omega) le_rfl,gu,?_,
      back.change_test old same gt.le⟩
    rw [direction_neg_row (row _ gx) (row _ gy) (same _ nu _ nx) (same _ nu _ ny)]
    exact neg_ne_zero.mpr nz

/-- Here the path may depend on the test. Its contacts are already in
the ordinary matrix, even if the test annihilates other choices. -/
theorem recover_detect (L : Layout a sw r t h p f)
    (tight : Complementary (2*h+1) a B)
    (skew : ∀ i j, B i j = -B j i)
    (same : ∀ i, i ≠ t → ∀ j, j ≠ t → M i j = B i j)
    (row : ∀ i, a i = f → B t i = -β (v i))
    (sh : Shape a h p f) (nz : B.det ≠ 0) :
    ∃ z, Recovered M a sw r t h p f v z ∧ β z ≠ 0 := by
  have cap := L.cap
  have gt := L.probe
  have back : ∀ i, i ≠ t → ∀ j, j ≠ t → B i j = M i j :=
    fun i ni j nj => (same i ni j nj).symm
  by_cases low : f ≤ h
  · obtain ⟨u,prev,gu,hit⟩ := forward_low L tight nz low
    refine ⟨v u,?_,?_⟩
    · rw [Recovered,ite_eq_left low]
      exact ⟨u,prev.change_test tight back gt le_rfl (by omega),gu,rfl⟩
    · rw [skew,row _ gu,neg_neg] at hit
      exact hit
  · obtain ⟨u,x,y,prev,gu,hit,tail⟩ := forward_high L tight nz sh (by omega)
    obtain ⟨_,cx,cy⟩ := minor_grades tight gu gt hit
    have gx : a x = f := by omega
    have gy : a y = f := by omega
    have nu : u ≠ t := fun e => hit (by rw [minor,e,mul_comm,sub_self])
    have nx : x ≠ t := fun e => by rw [e] at gx; omega
    have ny : y ≠ t := fun e => by rw [e] at gy; omega
    refine ⟨direction M v u x y,?_,?_⟩
    · rw [Recovered,ite_eq_right low]
      exact ⟨u,x,y,prev.change_test tight back gt (by omega) le_rfl,gu,nu,gx,gy,
        tail.change_test tight back gt.le,rfl⟩
    · rw [direction_neg_row (row _ gx) (row _ gy) (same _ nu _ nx) (same _ nu _ ny)] at hit
      exact neg_ne_zero.mp hit

/-- Shape for a successful physical minor in its own indexing. -/
theorem physical_shape {I : Type*} [Fintype I] [DecidableEq I]
    {age : V I Bool → ℕ} {T : Matrix (V I Bool) (V I Bool) F}
    (L : Layout age swap (anchor _) (test _) h p f)
    (tight : Complementary (2*h+1) age T) (nz : T.det ≠ 0) :
    Shape age h p f := by
  let i : I → V I Bool := Sum.inl
  let j : I → V I Bool := fun k => .inr (.inl k)
  let s : Bool → V I Bool := fun b => .inr (.inr b)
  have pair (k : I) : age (i k) + age (j k) = 2*h+1+1 :=
    (L.pair (j k) (by simp [j,anchor]) (by simp [j,test])).2
  have eq : Sum.elim i (Sum.elim j s) = id := by
    funext x
    rcases x with _|_|_ <;> rfl
  have sh := shape tight i j s pair (p := p) (f := f) L.anchor L.probe L.ph L.cap
    (by rw [eq,Matrix.submatrix_id_id]; exact nz)
  rw [eq,Function.comp_id] at sh
  exact sh

end UMP.Shell.Chain.Probe
