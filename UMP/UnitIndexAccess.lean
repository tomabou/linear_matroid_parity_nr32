import UMP.UnitIndexTable

/-! # Reading and advancing a checked index with scalar instructions -/

namespace UMP.UnitCost.DirectIndex
open UnitSearch UnitWall Sparse
set_option synthInstance.maxSize 4096
variable {K X Y F : Type} [Field F] [DecidableEq F] {n r N m : ℕ} (A : PairMatrix F r n)


namespace Table
variable (d : Layout K) (z : Table)

def get (x : K) := z.raw (d.addr x)

/-- Also check the boundary on every unsuccessful read. -/
def probe (x : K) :=
  let lim := Code.size.run A z.mem.1
  let i := d.apply A lim.1 x
  let ok := Code.lt.run A (i.1,lim.1)
  if ok.1 then
    let v := ProbeCell.fetch A z.mem i.1 z.used 0
    (v.1,lim.2+i.2+ok.2+v.2+8)
  else (0,lim.2+i.2+ok.2+8)

theorem probe_spec (x : K) :
    (probe A d z x).1 = get d z x ∧ (probe A d z x).2 ≤ d.fee+30 := by
  obtain ⟨e,c⟩ := d.correct A z.room x
  obtain ⟨v,p⟩ := ProbeCell.fetch_spec A z.mem (d.addr x) z.used 0
  simp only [probe,Code.run,← show z.room = z.mem.1.size from rfl,e,get,raw,decide_eq_true_eq]
  by_cases t : d.addr x < z.room
  · simp only [min_eq_right t.le,t,ite_true,v]
    exact ⟨trivial,by omega⟩
  · simp only [min_eq_left (le_of_not_gt t),lt_self_iff_false,ite_false,t]
    exact ⟨trivial,by omega⟩

def write (x : K) (w : ℕ) :=
  let lim := Code.size.run A z.mem.1
  let i := d.apply A lim.1 x
  let t := (cells (.index : Plain F ℕ)).step (fun j w => body.run A (((),j),w))
    z.used (((i.1,w),z.used),z.mem)
  ((⟨t.1.1.1.2,t.1.1.2⟩ : Table),lim.2+i.2+t.2+8)

theorem write_spec {x : K} (inside : d.addr x < z.room) (w : ℕ) :
    (write A d z x w).1 = z.extend (d.addr x) w ∧ (write A d z x w).2 ≤ d.fee+89 := by
  obtain ⟨e,c⟩ := d.correct A z.room x
  rw [min_eq_right inside.le] at e
  obtain ⟨out,cost⟩ := put_run A .index z.mem (d.addr x) z.used z.used w
  simp only [write,show Code.size.run A z.mem.1 = (z.room,1) from rfl,e,out]
  exact ⟨rfl,by omega⟩

end Table

end UMP.UnitCost.DirectIndex
