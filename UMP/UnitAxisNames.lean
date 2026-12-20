import UMP.UnitAxisCollect

/-! # Bounded axes and concrete labels for all physical panels -/
namespace UMP.UnitFold.Packed
open Shell Shell.Chain Shell.Chain.Probe Shell.Chain.Probe.Sweep Shell.Chain.Probe.Sweep.Fold
open Shell.TreeBasis Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Beta Shell.HubCut
set_option synthInstance.maxSize 4096
variable {K J X Y F : Type} {m : ℕ}

variable [DecidableEq K] (key : Position m → K)

/-- Physical positions, including anchor and test, use the same bound. -/
structure Axis (key : Position m → K) where
  space : Range K
  small : ∀ x, space.Fits (key x)

namespace Axis

variable {key} (a : Axis key)
def row (allow mask : Position m → Bool) : Axis (rowKey key allow mask) :=
  ⟨a.space.flags,fun x => a.space.flags_fit (a.small (swap x)) _ _⟩

theorem bound (i : Idx key) : a.space.Fits i.val := by
  obtain ⟨x,_,e⟩ := List.mem_map.mp (List.mem_dedup.mp i.property)
  exact e ▸ a.small x

def scan : (Idx key → Position m) × List (Idx key) :=
  let d := a.space.collect key (positions m)
  let read := a.space.get none d.1
  let idx := d.2.attachWith (fun k => k ∈ names key) (by
    intro k h
    unfold names
    rw [← a.space.order key _ (fun x _ => a.small x)]
    exact h)
  (fun i => (read i.val).getD (anchor _),idx)

theorem scan_eq : a.scan = (rep key,ids key) := by
  apply Prod.ext
  · change (fun i : Idx key => (a.space.table key (positions m) i.val).getD (anchor _)) = _
    rw [a.space.table_eq key _ (fun x _ => a.small x)]
    rfl
  · rw [ids_eq]
    exact List.attachWith_congr (a.space.order key _ (fun x _ => a.small x))

def dir (d : (Idx key → Position m) × List (Idx key)) (e : d = a.scan) :
    Groups (Position m) (Idx key) :=
  ⟨d.1,tag key,by rw [e,a.scan_eq]; exact (groups key).exactKey⟩

theorem dir_eq : a.dir a.scan rfl = groups key := by
  simp only [dir,a.scan_eq]; rfl

end Axis

end UMP.UnitFold.Packed
