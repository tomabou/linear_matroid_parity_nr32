import UMP.UnitAxisNames

/-! # Ordinal and flag dictionaries for the descriptor probes -/
namespace UMP.UnitFold.Packed
open Shell Shell.Chain Shell.Chain.Probe Shell.Chain.Probe.Sweep Shell.Chain.Probe.Sweep.Fold
open Shell.TreeBasis Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Beta Shell.HubCut
set_option synthInstance.maxSize 4096
variable {K J X Y F : Type} {m : ℕ}

variable [DecidableEq K] {key : Position m → K} (a : Axis key)
    [Field F] [DecidableEq F] (B : Position m → Position m → F)
    (allow mask : Position m → Bool) (es : List (K × K))

namespace Axis

def hits (rs : List (Idx (rowKey key allow mask))) (cs : List (Idx key))
    (panel : Idx (rowKey key allow mask) → Idx key → F) :=
  let r := a.space.bits.table (fun y => (y.val.1,y.val.2.2)) (rs.filter fun y => y.val.2.1)
  let c := a.space.table Subtype.val (cs.filter fun _ => true)
  (Fiber.tries es).filterMap (Fiber.probe panel r c)

theorem hits_eq (rs : List (Idx (rowKey key allow mask))) (cs : List (Idx key))
    (panel : Idx (rowKey key allow mask) → Idx key → F) :
    a.hits allow mask es rs cs panel =
      locate panel (fun y => y.val.1) (fun x => x.val) (fun y => y.val.2.2)
        (fun y => y.val.2.1) (fun _ => true) rs cs es := by
  have e (y : Idx (rowKey key allow mask)) : a.space.bits.Fits (y.val.1,y.val.2.2) := by
    obtain ⟨x,_,h⟩ := List.mem_map.mp (List.mem_dedup.mp y.property)
    rw [← h]
    exact a.space.bits_fit (a.small (swap x)) _
  simp only [hits,locate,a.space.bits.table_eq _ _ (fun y _ => e y),
    a.space.table_eq _ _ (fun x _ => a.bound x)]

def build :=
  let r := (a.row allow mask).scan
  let c := a.scan
  let d := a.hits allow mask es r.2 c.2 (fun y x => B (r.1 y) (c.1 x))
  let z := Fiber.address r.2 c.2 (num ∘ r.1) (num ∘ c.1) d
  (⟨z.1,z.2.1,3*(r.2.length+c.2.length)+6*es.length+d.length+7*z.2.2⟩ :
    Fiber.Output (Idx (rowKey key allow mask)) (Idx key))

theorem build_eq : a.build B allow mask es = UnitFold.build B key allow mask es := by
  simp only [build,hits_eq,scan_eq,UnitFold.build,address]

end Axis

end UMP.UnitFold.Packed
