import UMP.UnitLater

/-!
# A single phase on four ordinary arrays

The short branch executes one blocking phase and the long branch at
most one exchange. The caller supplies the layer number for the short
branch. There is no iteration over the remaining phases in this rule.
At each boundary we decode the actual arrays and emit all four updated
arrays, charging both operations even on a terminating search.
-/
namespace UMP.UnitIteration
open UnitFirst UnitSearch HI HI.PhaseLink Dictionary
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {n r q k : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (seed : Rect.Seed F q k) (hq : 2 ≤ q)

abbrev Result (F : Type) (r n : ℕ) := UnitSecond.Input F r n × Bool × ℕ

def single (T : Stored.Packed F s Z) : Result F r n :=
  let z := launch T (r/2)
  match z.1 with
  | .done _ => (⟨s,Z,T⟩,true,z.2+100)
  | .hit p _ x y =>
    let d := UnitSearch.decode s Z (p.desk.word x) (p.desk.word y)
    let c := UnitRestore.exchange seed hq d.1.1 d.1.2 T
    (⟨d.1.1,d.1.2,c.1⟩,false,z.2+d.2+c.2+100)

def phase (T : Stored.Packed F s Z) (tail : Bool) (i : ℕ) : Result F r n :=
  if tail then single seed hq T else
    let z := UnitLater.turn seed hq T i
    (z.1,false,z.2)

def run (r n : ℕ) (x : (Bool × ℕ) × Encoded F) : (Encoded F × Bool) × ℕ :=
  let d := UnitSecond.decode r n x.2
  let z := phase seed hq d.1.table x.1.1 x.1.2
  let out := UnitSecond.emit z.1.table
  ((out.1,z.2.1),d.2+z.2.2+out.2+12)

def after (f : ℕ) (a : Result F r n) : Selection n × ℕ :=
  if a.2.1 then (a.1.chosen,a.2.2)
  else
    let z := UnitSearch.suffix seed hq f a.1.table
    (z.1,a.2.2+z.2)

theorem single_next (T : Stored.Packed F s Z) (f : ℕ) :
    UnitSearch.suffix seed hq (f+1) T = after seed hq f (single seed hq T) := by
  rw [UnitSearch.suffix]
  dsimp only
  split <;> rename_i e <;> simp only [single,e] <;> rfl

theorem start_paid (T : Stored.Packed F s Z) (i : ℕ) :
    600*(n+r+1) ≤ (launch T i).2 := by
  simp only [launch,toll,entryFee,width]
  omega

theorem entry (T : Stored.Packed F s Z) (tail : Bool) (i : ℕ) :
    600*(n+r+1) ≤ (phase seed hq T tail i).2.2 := by
  cases tail with
  | true =>
    have pay := start_paid T (r/2)
    simp only [phase,ite_true,single]
    cases (launch T (r/2)).1 <;> dsimp only <;> omega
  | false =>
    have pay := start_paid T (i+1)
    simp only [phase,Bool.false_eq_true,ite_false,UnitLater.turn]
    cases (launch T (i+1)).1 <;> dsimp only <;> omega

def stored (t : UnitSecond.Input F r n) := encode t.chosen t.active t.table

/-- The two scans and all the scalar control instructions of the caller
fit within one more copy of the actual search charge. No bound on the
number of successful calls is needed for this inequality. -/
theorem run_spec (hn : 0 < n) (T : Stored.Packed F s Z) (tail : Bool) (i : ℕ) :
    let u := run seed hq r n ((tail,i),encode s Z T)
    let z := phase seed hq T tail i
    u.1 = (stored z.1,z.2.1) ∧ u.2 + 40 ≤ 2*z.2.2 := by
  obtain ⟨e,low⟩ := UnitSecond.decode_spec T hn
  obtain ⟨out,up⟩ := UnitSecond.emit_spec (phase seed hq T tail i).1.table
  have pay := entry seed hq T tail i
  dsimp only [run]
  rw [e]
  dsimp only
  rw [out]
  exact ⟨rfl,by omega⟩

end UMP.UnitIteration
