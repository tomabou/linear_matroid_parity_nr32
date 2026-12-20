import UMP.UnitCellLoad

/-!
# A complete HI lookup

First use the physical row and column numbers to form one bounded
address. The address and log are read separately and both tests are
charged. Charge the fallback even on a hit. This is a pointwise
refinement of the view of any partially written numerical grid.
-/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)

abbrev Site (n r N : ℕ) := Node n r N
abbrev Key (n r N : ℕ) := Site n r N × Site n r N

/-- The two node identifiers are already scalar indices. The nine
additional operations cover fetching the width and passing arguments. -/
def locate (a : Array ℕ) (w i j : ℕ) :=
  let c := Code.size.run A a
  let p := Code.timesTo.run A (c.1,w,i)
  let z := Code.plusTo.run A (c.1,j,p.1)
  (z.1,c.2+p.2+z.2+9)

theorem locate_spec (a : Array ℕ) (x y : Site n r N)
    (h : address (x,y) < a.size) :
    locate A a (width n r N) (wallID x) (wallID y) = (address (x,y),14) := by
  have b : width n r N * wallID x ≤ a.size := (Nat.le_add_left _ _).trans h.le
  change wallID y + width n r N * wallID x < a.size at h
  simp only [locate,Code.run,min_eq_right b,min_eq_right h.le]
  rfl

/-- The two guarded scalar reads, tests and argument passing. -/
def fetch (b : Buffers X) (i len : ℕ) (fallback : X) :=
  let p := Code.read.run A ((b.1,i),0)
  let ok := Code.lt.run A (p.1,len)
  if ok.1 then
    let z := Code.read.run A ((b.2,p.1),(i,fallback))
    let valid := Code.eq.run A (i,z.1.1)
    (if valid.1 then z.1.2 else fallback,p.2+ok.2+z.2+valid.2+14)
  else (fallback,p.2+ok.2+8)

theorem fetch_spec (b : Buffers X) (i len : ℕ) (d : X) :
    let z := fetch A b i len d
    z.1 = value b i len d ∧ z.2 ≤ 20 := by
  by_cases ok : b.1[i]?.getD 0 < len
  · simp [fetch,value,Code.run,ok]
    by_cases same : i = (b.2[b.1[i]?.getD 0]?.getD (i,d)).1
    · erw [ite_eq_left (decide_eq_true same),ite_eq_left same]
    · erw [ite_eq_right (mt of_decide_eq_true same),ite_eq_right same]
  · simp [fetch,value,Code.run,ok]

/-- An arbitrary old directory is permitted. Only the valid prefix of
the log can influence the result. -/
structure Image (g : Grid (Site n r N) F) (b : Buffers F) : Prop where
  represented : ∃ u : Scratch (Key n r N) F, Packed address u b ∧
    u.size = g.cells.size ∧ u.get (Function.uncurry g.base) = g.cells.get (Function.uncurry g.base)

omit [Field F] [DecidableEq F] in
theorem start (f : Site n r N → Site n r N → F) (b : Buffers F)
    (space : width n r N * width n r N ≤ b.1.size) : Image (Grid.start f) b := by
  refine ⟨beginAt address b,begin_packed (fun x => (address_lt x).trans_le space),rfl,?_⟩
  simp only [begin_read,Grid.start,Scratch.empty_get]

def probe (e : Encoded F) (b : Buffers F) (len : ℕ) (x y : Site n r N) :=
  let i := locate A b.1 (width n r N) (wallID x) (wallID y)
  let d := base A e x y
  let z := fetch A b i.1 len d.1
  (z.1,i.2+d.2+z.2+8)

variable {g : Grid (Site n r N) F} {b : Buffers F} {T : Stored.Packed F s Z}

theorem probe_spec (rep : Image g b) (init : g.base = origin T N) (x y : Site n r N) :
    let z := probe A (encode s Z T) b g.cells.size x y
    z.1 = g.view x y ∧ z.2 ≤ 78 := by
  obtain ⟨u,h,sz,eq⟩ := rep.represented
  have ij : address (x,y) < b.1.size := (Array.getElem?_eq_some_iff.mp
    (h.address (x,y))).choose
  obtain ⟨out,d⟩ := base_spec A T x y
  obtain ⟨look,cost⟩ := fetch_spec A b (address (x,y)) u.size (g.base x y)
  have same := h.value_eq address_inj (x,y) (Function.uncurry g.base)
  rw [eq] at same
  dsimp only [probe]
  rw [locate_spec A _ _ _ ij,out,← init,← sz,look]
  exact ⟨same,by dsimp only; omega⟩

end UMP.UnitCost.ProbeCell
