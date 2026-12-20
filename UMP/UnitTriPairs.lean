import UMP.UnitTriRead

/-! # Tabulation of the two rows and two columns at a pivot

Both queries read the pre-commit arrays. The two physical object IDs
are parameters, so all selectors in these programs take constant work.
-/
namespace UMP.Root.UnitStep.Stack.Buffer.Physical
open UnitCost
variable {F : Type} [Field F] [DecidableEq F] {r n a c : ℕ}

abbrev Vec (F : Type) := Array (Gather.Pair F)
abbrev Request (F : Type) := ℕ × Query F

def atPair (cols : Bool) : Code F (Query F × ℕ) (Gather.Pair F) :=
  let d : Code F (Query F × ℕ) (Data F) := .pipe .fst .fst
  let uv : Code F (Query F × ℕ) (ℕ × ℕ) := .pipe .fst .snd
  if cols then
    .both (.pipe (.both d (.both .snd (.pipe uv .fst))) lookup)
          (.pipe (.both d (.both .snd (.pipe uv .snd))) lookup)
  else
    .both (.pipe (.both d (.both (.pipe uv .fst) .snd)) lookup)
          (.pipe (.both d (.both (.pipe uv .snd) .snd)) lookup)

def collect (cols : Bool) : Code F (Request F) (Vec F) :=
  .tab .fst (.pipe (.both (.pipe .fst .snd) .snd) (atPair cols))

variable (A : PairMatrix F r n)

private theorem collect_run (cols : Bool) (m : ℕ) (q : Query F)
    (f : Fin m → Gather.Pair F) (d : ℕ)
    (ok : ∀ i : Fin m, (atPair cols).run A (q,i.val) = (f i,d)) :
    (collect cols).run A (m,q) = (Array.ofFn f,3+m*(9+d)) := by
  simp only [collect,Code.run,build]
  apply Prod.ext
  · simp only [ok]
  · rw [← Fin.sum_univ_eq_sum_range]
    simp [ok, Finset.sum_const, smul_eq_mul]
    ring

theorem columns (s : Buffer (Fin a) (Fin c) F) (i j : Fin c) :
    (collect true).run A (a,encode s,i.val,j.val) =
      (Array.ofFn (fun x => (s.read i x,s.read j x)),3+a*(106+190*s.tail.length)) := by
  rw [show 106+190*s.tail.length = 9+(97+190*s.tail.length) by omega]
  refine collect_run A _ _ _ _ _ fun x => ?_
  simp [atPair,Code.run,lookup_spec]
  omega

theorem rows (s : Buffer (Fin a) (Fin c) F) (e f : Fin a) :
    (collect false).run A (c,encode s,e.val,f.val) =
      (Array.ofFn (fun v => (s.read v e,s.read v f)),3+c*(106+190*s.tail.length)) := by
  rw [show 106+190*s.tail.length = 9+(97+190*s.tail.length) by omega]
  refine collect_run A _ _ _ _ _ fun v => ?_
  simp [atPair,Code.run,lookup_spec]
  omega

def getPair : Code F (Vec F × ℕ) (Gather.Pair F) :=
  .pipe (.both .arg (.both (.scalar 0) (.scalar 0))) .read

abbrev Two (F : Type) := Gather.Pair F × Gather.Pair F
abbrev Prepared (F : Type) := Vec F × Two F × F

def prepare : Code F (Vec F × ℕ × ℕ) (Prepared F) :=
  let uv : Code F (Vec F × ℕ × ℕ) (Two F) :=
    .both (.pipe (.both .fst (.pipe .snd .fst)) getPair)
          (.pipe (.both .fst (.pipe .snd .snd)) getPair)
  .pipe (.both .fst uv) (.both .fst (.both .snd (.pipe .snd Gather.det)))

def coeff : Code F (Prepared F × ℕ) (Gather.Pair F) :=
  let x : Code F (Prepared F × ℕ) (Gather.Pair F) :=
    .pipe (.both (.pipe .fst .fst) .snd) getPair
  let p : Code F (Prepared F × ℕ) (Two F × F) := .pipe .fst .snd
  .pipe (.both (.pipe p .fst) (.both (.pipe p .snd) x)) Gather.ratios

def factor : Code F (Vec F × ℕ × ℕ) (Vec F) :=
  .pipe prepare (.tab (.pipe .fst .size) coeff)

def delta (x y : Gather.Pair F) := x.1*y.2-y.1*x.2

theorem prepare_spec (p : Fin a → Gather.Pair F) (e f : Fin a) :
    prepare.run A (Array.ofFn p,e.val,f.val) =
      ((Array.ofFn p,(p e,p f),delta (p e) (p f)),59) := by
  simp [prepare,Code.run,Gather.det,delta,getPair]

theorem coeff_spec (p : Fin a → Gather.Pair F) (u v : Gather.Pair F) (d : F) (x : Fin a) :
    let z := coeff.run A ((Array.ofFn p,(u,v),d),x.val)
    z.1 = (delta (p x) v / d,delta u (p x) / d) ∧ z.2 ≤ 123 := by
  have eq := Gather.ratios_spec u v (p x) d
  have same : Gather.ratios.run A ((u,v),d,p x) = Gather.closed Gather.ratios ((u,v),d,p x) := by
    simp only [Gather.closed,Gather.ratios,Code.run,Gather.det]
    rfl
  simp [coeff,Code.run,getPair,same]
  exact ⟨eq.1, by have := eq.2; omega⟩

theorem factor_spec (p : Fin a → Gather.Pair F) (e f : Fin a) :
    let z := factor.run A (Array.ofFn p,e.val,f.val)
    let d := delta (p e) (p f)
    z.1 = Array.ofFn (fun x => (delta (p x) (p f) / d,delta (p e) (p x) / d)) ∧
      z.2 ≤ 65 + 126*a := by
  simp only [factor,Code.run,prepare_spec,Array.size_ofFn]
  simp only [build]
  constructor
  · exact congrArg Array.ofFn (funext fun x => (coeff_spec A p (p e) (p f) (delta (p e) (p f)) x).1)
  · rw [← Fin.sum_univ_eq_sum_range]
    have ht : (∑ x : Fin a, ((coeff.run A
        ((Array.ofFn p,(p e,p f),delta (p e) (p f)),x.val)).2+3)) ≤ 126*a := by
      apply le_trans (b := ∑ _x : Fin a, 126)
      · apply Finset.sum_le_sum
        intro x _
        have := (coeff_spec A p (p e) (p f) (delta (p e) (p f)) x).2
        omega
      · simp [Nat.mul_comm]
    omega

end UMP.Root.UnitStep.Stack.Buffer.Physical
