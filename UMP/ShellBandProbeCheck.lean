import UMP.ShellBandProbeRun

/-! # A finite test for one chosen family of position pairs -/
namespace UMP.Shell.Chain.Probe

variable {X F : Type*} [Field F] [DecidableEq F] [Fintype X] [DecidableEq X]
    {M : Matrix X X F} {a : X → ℕ} {sw : X → X} {ids : ℕ → List X}
    {r t : X} {h p f : ℕ}

def fits (a : X → ℕ) (h p f : ℕ) : Bool :=
  decide ((∀ x, a x ≤ 2*h+1) ∧ ∀ b : Fin (h+1),
    (atGrade a b).card = (if p ≤ b.val ∧ b.val ≤ f then
      (if 2*h+1-f ≤ b.val then 2 else 1) else 0) ∧
      (atGrade a (2*h+1-b)).card = (atGrade a b).card)

omit [DecidableEq X] in
theorem fits_iff : fits a h p f = true ↔ Shape a h p f := by
  rw [fits,decide_eq_true_eq]
  exact ⟨fun ⟨bd,k⟩ => ⟨bd,fun b bh => (k ⟨b,by omega⟩).1,fun b bh => (k ⟨b,by omega⟩).2⟩,
    fun s => ⟨s.bound,fun b => ⟨s.width _ (by omega),s.opp _ (by omega)⟩⟩⟩

def run (M : Matrix X X F) (a : X → ℕ) (sw : X → X) (ids : ℕ → List X)
    (r t : X) (h p f : ℕ) : Bool :=
  fits a h p f &&
  if f ≤ h then
    ((front M a sw ids p r (f-p)).map Prod.fst).any fun u =>
      decide (a u = f ∧ M u t ≠ 0)
  else
    let b := 2*h+1-f
    let next := (rear M a sw ids h (h-b)).map Prod.fst
    ((front M a sw ids p r (b-p)).map Prod.fst).any fun u =>
      decide (a u = b) && next.any fun e => decide (minor M u t e.1 e.2 ≠ 0)

theorem run_iff (L : Layout a sw r t h p f) (tight : Complementary (2*h+1) a M)
    (all : ∀ b x, x ∈ ids b ↔ a x = b) :
    run M a sw ids r t h p f = true ↔ Shape a h p f ∧
      if f ≤ h then Low M a sw r t p f else High M a sw r t h p f := by
  rw [run,Bool.and_eq_true_iff,fits_iff]
  refine and_congr_right fun sh => ?_
  have cap := L.cap
  have pf : p ≤ f := by
    obtain ⟨b,pb,_,bf,_⟩ := sh.covers r
    omega
  by_cases low : f ≤ h
  · simp only [low,↓reduceIte,List.any_eq_true,front_spec all,decide_eq_true_eq,
      Nat.add_sub_of_le pf,Low]
  · let b := 2*h+1-f
    have pb : p ≤ 2*h+1-f := by omega
    simp only [low,↓reduceIte,List.any_eq_true,front_spec all,decide_eq_true_eq,
      Nat.add_sub_of_le pb,Bool.and_eq_true_iff,High]
    have bh : b ≤ h := by unfold b; omega
    have tailEq {u x y} (gu : a u = b) (nz : minor M u t x y ≠ 0) :
        (x,y) ∈ (rear M a sw ids h (h-b)).map Prod.fst ↔ Tail M a sw h b x y := by
      obtain ⟨_,gx,gy⟩ := minor_grades tight gu L.probe nz
      exact rear_spec all tight _ b (by omega) gx gy
    constructor
    · rintro ⟨u,path,gu,⟨x,y⟩,back,nz⟩
      exact ⟨u,x,y,path,gu,nz,(tailEq gu nz).mp back⟩
    · rintro ⟨u,x,y,path,gu,nz,back⟩
      exact ⟨u,path,gu,(x,y),(tailEq gu nz).mpr back,nz⟩

/-- The available list of physical IDs may be ordered arbitrarily.
No determinant computation is used by run. -/
theorem check_det {I U : Type*} [Fintype I] [DecidableEq I]
    {g : U → ℕ} {B : Matrix U U F}
    (tight : Complementary (2*h+1) g B) (skew : ∀ u v, B u v = -B v u)
    (i j : I → U) (s : Bool → U)
    (pair : ∀ k, g (i k) + g (j k) = 2*h+1+1)
    (ps : g (s false) = p) (qs : g (s true) = 2*h+1-f)
    (ph : p ≤ h) (cap : f ≤ 2*h+1-p)
    (ids : ℕ → List (V I Bool))
    (all : ∀ b x, x ∈ ids b ↔ g (Sum.elim i (Sum.elim j s) x) = b) :
    let u := Sum.elim i (Sum.elim j s)
    run (B.submatrix u u) (g ∘ u) swap ids (anchor I) (test I) h p f = true ↔
      (B.submatrix u u).det ≠ 0 := by
  intro u
  exact (run_iff (M := B.submatrix u u) (layout i j s pair ps qs ph cap)
    (fun x y => tight (u x) (u y)) all).trans (det_iff tight skew i j s pair ps qs ph cap).symm

variable {k : ℕ}

def positions (k : ℕ) : List (V (Fin k) Bool) :=
  (List.finRange k).map Sum.inl ++
    ((List.finRange k).map (fun x => Sum.inr (Sum.inl x)) ++ [anchor (Fin k),test (Fin k)])

def indexed (a : V (Fin k) Bool → ℕ) (b : ℕ) :=
  (positions k).filter fun x => a x == b

theorem indexed_mem (a : V (Fin k) Bool → ℕ) (b : ℕ) (x : V (Fin k) Bool) :
    x ∈ indexed a b ↔ a x = b := by
  have mem : x ∈ positions k := by
    rcases x with (i | i | (_|_)) <;> simp [positions,anchor,test]
  simp [indexed,mem]

private theorem positions_nodup (k : ℕ) : (positions k).Nodup := by
  refine List.nodup_append.mpr ⟨(List.nodup_finRange k).map Sum.inl_injective,?_,?_⟩
  · refine List.nodup_append.mpr ⟨(List.nodup_finRange k).map
      (fun _ _ eq => Sum.inl.inj (Sum.inr.inj eq)),by simp [anchor,test],?_⟩
    simp [anchor,test]
  · simp [anchor,test]

theorem indexed_width {a : V (Fin k) Bool → ℕ} (sh : Shape a h p f) (b : ℕ) :
    (indexed a b).length ≤ 2 := by
  have eq : (indexed a b).toFinset = atGrade a b := by
    ext x
    simp [indexed_mem]
  have nd : (indexed a b).Nodup := (positions_nodup k).filter _
  rw [← List.toFinset_card_of_nodup nd,eq]
  by_cases pos : (atGrade a b).Nonempty
  · obtain ⟨x,m⟩ := pos
    have gb := mem_grade.mp m
    obtain ⟨c,_,ch,_,side⟩ := sh.covers x
    have size := sh.width c ch
    have eqc : (atGrade a b).card = (atGrade a c).card := by
      rcases side with lo|hi
      · rw [← gb,lo]
      · rw [show b = 2*h+1-c by omega,sh.opp c ch]
    rw [eqc,size]
    split_ifs <;> omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp pos]

omit [Fintype X] [DecidableEq X] in
private theorem pairs_four (xs : List X) (bound : xs.length ≤ 2) : (pairs xs).length ≤ 4 := by
  rcases xs with _|⟨x,_|⟨y,_|⟨z,zs⟩⟩⟩ <;> simp [pairs] at bound ⊢

/-- Bounds on retained records per pass layer, not instruction counts. -/
theorem link_counts {a : V (Fin k) Bool → ℕ} (sh : Shape a h p f)
    (B : Matrix (V (Fin k) Bool) (V (Fin k) Bool) F) (n : ℕ) :
    (front B a swap (indexed a) p (anchor _) n).length ≤ 2 ∧
    (rear B a swap (indexed a) h n).length ≤ 4 := by
  cases n with
  | zero =>
    refine ⟨by simp [front],?_⟩
    rw [rear,List.length_map]
    exact (List.length_filter_le _ _).trans (pairs_four _ (indexed_width sh _))
  | succ n =>
    rw [front,rear]
    exact ⟨(List.length_filterMap_le _ _).trans (indexed_width sh _),
      (List.length_filterMap_le _ _).trans (pairs_four _ (indexed_width sh _))⟩

def check {U : Type*} (B : Matrix U U F) (g : U → ℕ) (i j : Fin k → U) (s : Bool → U)
    (h p f : ℕ) :=
  let u := Sum.elim i (Sum.elim j s)
  run (B.submatrix u u) (g ∘ u) swap (indexed (g ∘ u)) (anchor _) (test _) h p f

/-- Specialization with no supplied grade index. -/
theorem check_iff {U : Type*} {g : U → ℕ} {B : Matrix U U F}
    (tight : Complementary (2*h+1) g B) (skew : ∀ u v, B u v = -B v u)
    (i j : Fin k → U) (s : Bool → U)
    (pair : ∀ z, g (i z) + g (j z) = 2*h+1+1)
    (ps : g (s false) = p) (qs : g (s true) = 2*h+1-f)
    (ph : p ≤ h) (cap : f ≤ 2*h+1-p) :
    check B g i j s h p f = true ↔
      (B.submatrix (Sum.elim i (Sum.elim j s)) (Sum.elim i (Sum.elim j s))).det ≠ 0 :=
  check_det tight skew i j s pair ps qs ph cap _ (indexed_mem _)

end UMP.Shell.Chain.Probe
