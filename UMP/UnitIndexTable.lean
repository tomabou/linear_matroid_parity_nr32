import UMP.UnitIndexLayout

/-! # A checked address table containing scalar ordinals only -/

namespace UMP.UnitCost.DirectIndex
open UnitSearch UnitWall Sparse
set_option synthInstance.maxSize 4096
variable {K X Y F : Type} [Field F] [DecidableEq F] {n r N m : ℕ} (A : PairMatrix F r n)


structure Table where
  used : ℕ
  mem : Buffers ℕ

namespace Table

def start (b : Buffers ℕ) : Table := ⟨0,b⟩
def room (z : Table) := z.mem.1.size
def left (z : Table) := z.mem.2.size

def raw (z : Table) (i : ℕ) :=
  if i < z.room then value z.mem i z.used 0 else 0

structure Valid (h : ℕ) (z : Table) : Prop where
  span : z.room = h
  image : ∃ s : Scratch (Fin h) ℕ, Packed Fin.val s z.mem ∧ s.size = z.used

theorem initial (b : Buffers ℕ) : Valid b.1.size (start b) :=
  ⟨rfl,beginAt Fin.val b,begin_packed (fun i => i.isLt),rfl⟩

theorem blank (b : Buffers ℕ) (i : ℕ) : (start b).raw i = 0 := by
  simp [start,raw,Sparse.value]

/-- The same paired write as for the numerical table, with indices
instead of coefficients. All writes replace the value, including ties. -/
def extend (z : Table) (i value : ℕ) : Table := ⟨z.used+1,Sparse.put z.mem i z.used value⟩

theorem extent (z : Table) (i v : ℕ) :
    (z.extend i v).room = z.room ∧ (z.extend i v).left = z.left := by
  simp [extend,room,left,Sparse.put]

theorem extend_spec {h : ℕ} {z : Table} (ok : Valid h z) (fit : z.used < z.left)
    {i : ℕ} (lt : i < h) (v : ℕ) :
    Valid h (z.extend i v) ∧
    ∀ j, (z.extend i v).raw j = if j = i then v else z.raw j := by
  obtain ⟨s,rep,sz⟩ := ok.image
  let k := (⟨i,lt⟩ : Fin h)
  have space : s.size < z.mem.2.size := sz.trans_lt fit
  have tab : Packed Fin.val (s.write k v) (z.extend i v).mem := by
    have t := rep.put Fin.val_injective space k v
    rw [sz] at t
    exact t
  have size : (s.write k v).size = (z.extend i v).used :=
    congrArg Nat.succ sz
  refine ⟨⟨(extent _ _ _).1.trans ok.span,_,tab,size⟩,?_⟩
  intro j
  simp only [raw,(extent z i v).1,ok.span]
  by_cases l : j < h
  · let a := (⟨j,l⟩ : Fin h)
    have prev := rep.value_eq Fin.val_injective a (fun _ => 0)
    have now := tab.value_eq Fin.val_injective a (fun _ => 0)
    rw [sz] at prev
    rw [size,Scratch.write_get] at now
    simp only [l,ite_true]
    simp only [show j = a.val from rfl]
    rw [prev,now,Function.update_apply]
    simp [a,k]
  · simp [l,show j ≠ i by omega]

end Table

end UMP.UnitCost.DirectIndex
