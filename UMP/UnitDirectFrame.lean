import UMP.UnitDirectAsk

/-! # The executable data of a stack level, without a comparison device -/
namespace UMP.UnitBand.Direct
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower
set_option synthInstance.maxSize 4096
variable {F X U J S T : Type} [Field F] [DecidableEq F] {a b : ℕ}


/-- The types describe nested tuples of registers, paths, table views,
delayed numerical buffers and lists of remaining row IDs. None of the
specification engine, its banks or its certificates is stored. -/
structure Frame (F U X J : Type) where
  S : Type
  T : Type
  M : Type
  W : Type
  H : Type
  start : S
  empty : H
  init : Matrix U U F → M
  pack : M → W
  view : W → M
  update : W → J → J → T → W × ℕ
  refresh : M → H → H × ℕ
  live : M → H → J → Bool
  ask : M → H → ScanCost.Ask J S T
  grid : Grid J T U
  mask : M → X → Bool
  volume : ℕ

def source (F : Type) (x : Fin a → U) : Frame F U (Fin a) (Fin a) where
  S := Unit
  T := Unit
  M := Fin a → Bool
  W := Fin a → Bool
  H := Unit
  start := ()
  empty := ()
  init _ := Arrays.tab fun _ => true
  pack := id
  view := id
  update m i j _ := (Function.update (Function.update m i false) j false,10)
  refresh _ _ := ((),1)
  live m _ := m
  ask m _ := ScanCost.source m
  grid := seedGrid x
  mask := id
  volume := 2*a

variable {q d : ℕ} (R : Rect.Seed F q d) (hq : 2 ≤ q)

def raise (t : Frame F U X (Fin a)) (k : ℕ) (x : Fin a → U) (y : Fin b → U) :
    Frame F U X (Fin b) where
  S := Registry (Fin a) t.S
  T := Path (Fin a) t.T
  M := (Fin b → Fin a → F) × t.M
  W := Buffer (Fin a) (Fin b) F × t.W
  H := (Fin b → List (Fin a)) × t.H
  start := (id,t.start)
  empty := (fun _ => List.finRange a,t.empty)
  init A := (Arrays.tab (fun v => Arrays.tab (fun u => A (x u) (y v))),t.init A)
  pack m := (Buffer.start m.1,t.pack m.2)
  view m := ((fun j i => (ScanCost.readScalar m.1 j i).1),t.view m.2)
  update m i j p :=
    let v := Buffer.indexedCommit R hq (List.finRange a) (List.finRange b)
      id id m.1 i j p.1.1 p.1.2
    let u := t.update m.2 p.1.1 p.1.2 p.2
    ((v.1,u.1),v.2+u.2+20)
  refresh m h :=
    let u := t.refresh m.2 h.2
    let keep := t.live m.2 u.1
    let w := Arrays.tab fun v => seek (nz (masked keep (m.1 v))) (h.1 v)
    ((fun v => (w v).rest,u.1),u.2+1+((List.finRange b).map fun v => 1+(w v).visits).sum)
  live _ h v := (h.1 v).head?.isSome
  ask m h := query (t.ask m.2 h.2) (t.live m.2 h.2) m.1
  grid := t.grid.add k x y
  mask m := t.mask m.2
  volume := t.volume + 2*b*(5*a+1)

end UMP.UnitBand.Direct
