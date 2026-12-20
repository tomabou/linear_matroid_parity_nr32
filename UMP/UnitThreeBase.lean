import UMP.UnitThreeMask
import UMP.UnitThreeAsk
import UMP.UnitTriOrders

/-! # Two numerical buffers and direct-ID cursor tables

The tree has exactly two numerical levels. At the base a direct bit table
records which singletons survive. Each successful stack clears two slots.
The reference stage and reference mask functions occur in proofs only.
-/
namespace UMP.Dictionary.Three.Batch.Indexed
open Root.UnitStep.Stack Root.Cursor Finset UMP.Cost.ChainPanel

variable {F : Type} [Field F] [DecidableEq F] {n r : ℕ} {s : Selection n} {Z : Finset (Fin r)}

def canonical (s : Selection n) (Z : Finset (Fin r)) : Orders s Z :=
  ⟨roots Z,unused s,Dense.pairs s,centers s⟩

structure Frame (s : Selection n) (Z : Finset (Fin r)) (F : Type) where
  hi : Buffer (New s) (Old s) F
  lo : Buffer (↥Z) (New s) F
  live : Vector Bool r
  top : Vector (List (New s)) (2*n)
  mid : Vector (List (↥Z)) n
  sw : Vector F n × Vector F n
  sr : Vector F r × Vector F r

def sourceBits (f : ↥Z → Bool) : List ↥Z → Vector Bool r × ℕ
  | [] => (Vector.replicate r false,2+3*r)
  | i::xs =>
    let t := sourceBits f xs
    (t.1.set i.val.val (f i),1+1+1+1+1+t.2)

theorem sourceBits_spec (f : ↥Z → Bool) (xs : List ↥Z) :
    (∀ i ∈ xs, (sourceBits f xs).1[i.val.val] = f i) ∧ (sourceBits f xs).2 = 2+3*r+5*xs.length := by
  induction xs with
  | nil => simp [sourceBits]
  | cons i xs ih =>
    constructor
    · intro j mem
      by_cases e : i = j
      · subst i; simp [sourceBits]
      · have ne : i.val.val ≠ j.val.val := fun h => e (Subtype.ext (Fin.ext h))
        simpa [sourceBits,ne,Ne.symm ne] using ih.1 j ((List.mem_cons.mp mem).resolve_left (Ne.symm e))
    · simp [sourceBits,ih.2]; omega

def Frame.src (a : Frame s Z F) (z : ↥Z) := a.live[z.val.val]
def Frame.midAt (a : Frame s Z F) := load (fun i : New s => i.val) a.mid
def Frame.topAt (a : Frame s Z F) := load (key s) a.top

def Frame.weight (a : Frame s Z F) (o : Orders s Z) :=
  potential (key s) a.top o.old + potential (fun i : New s => i.val) a.mid o.fresh

def Frame.sync (a : Frame s Z F) (t : ℕ) := a.hi.Sync t ∧ a.lo.Sync t

def Frame.rescan (a : Frame s Z F) (o : Orders s Z) : Frame s Z F × ℕ :=
  let low := renew (fun i : New s => i.val) a.lo a.src a.mid o.fresh
  let keep (i : New s) := (load (fun i : New s => i.val) low.1 i).head?.isSome
  let high := renew (key s) a.hi keep a.top o.old
  ({a with top := high.1,mid := low.1},low.2+high.2)

def Frame.ask (a : Frame s Z F) (o : Orders s Z) :=
  let low := ScanCost.fromBuffer a.sr (fun z : ↥Z => z.val) (ScanCost.source a.src) a.src o.single a.lo
  ScanCost.fromBuffer a.sw (fun i : New s => i.val) low (fun i => (a.midAt i).head?.isSome) o.fresh a.hi

def Frame.screen (a : Frame s Z F) (i : Old s) := (a.topAt i).head?.isSome

def Frame.reset (m : Bank s Z F) (o : Orders s Z) : Frame s Z F × ℕ :=
  let b := sourceBits m.2.2 o.single
  let a : Frame s Z F := ⟨Buffer.start m.1,Buffer.start m.2.1,b.1,
    Vector.replicate (2*n) o.fresh,Vector.replicate n o.single,
    (Vector.replicate n 0,Vector.replicate n 0),(Vector.replicate r 0,Vector.replicate r 0)⟩
  let z := a.rescan o
  (z.1,b.2+(2+3*(2*n))+(2+3*n)+2*(2+3*n)+2*(2+3*r)+z.2)

def stages (F : Type) [Field F] [DecidableEq F] (s : Selection n) (Z : Finset (Fin r)) :
    Stage (machine s Z F) :=
  ((Stage.source origin).add (roots Z) (unused s)).add (unused s) (Dense.pairs s)

def cursors (F : Type) [Field F] [DecidableEq F] (s : Selection n) (Z : Finset (Fin r)) :=
  (((Masks.source (origin (X := ↥Z)) (fun _ _ _ _ _ => True)).add
    (F := F) (roots Z) (unused s))).add (F := F) (unused s) (Dense.pairs s)

abbrev model (F : Type) [Field F] [DecidableEq F] (s : Selection n) (Z : Finset (Fin r)) :=
  (cursors F s Z).device (stages F s Z) (stages F s Z).put

def Frame.view (a : Frame s Z F) : (stages F s Z).Store × (cursors F s Z).H :=
  ((a.hi,a.lo,a.src),a.topAt,a.midAt,())

theorem rescan_eq (a : Frame s Z F) :
    (a.rescan (canonical s Z)).1.view =
      (a.view.1,(cursors F s Z).refresh ((stages F s Z).get a.view.1) a.view.2) := by
  have all : ∀ i, i ∈ unused s := by intro; simp [unused]
  simp only [Frame.rescan,Frame.view,Frame.topAt,Frame.midAt,canonical,stages,cursors,
    Stage.add,Stage.source,Masks.add,Masks.reseek,Masks.source,Masks.withMask,cache_eq,
    renew_eq (key s) (key_inj s) _ _ _ _ (pairs_spec s).2.1,
    renew_eq (fun i : New s => i.val) Subtype.val_injective _ _ _ _ all]
  rfl

theorem reset_eq (m : Bank s Z F) :
    (Frame.reset m (canonical s Z)).1.view =
      ((stages F s Z).pack m,(cursors F s Z).refresh m (cursors F s Z).empty) := by
  let a : Frame s Z F := ⟨Buffer.start m.1,Buffer.start m.2.1,(sourceBits m.2.2 (roots Z)).1,
    Vector.replicate (2*n) (unused s),Vector.replicate n (roots Z),
    (Vector.replicate n 0,Vector.replicate n 0),(Vector.replicate r 0,Vector.replicate r 0)⟩
  change (a.rescan (canonical s Z)).1.view = _
  have eq : a.view = ((stages F s Z).pack m,(cursors F s Z).empty) := by
    have live : a.src = m.2.2 := funext fun i =>
      (sourceBits_spec m.2.2 (roots Z)).1 i (by simp [roots])
    simp only [Frame.view,live]
    simp [a,Frame.topAt,Frame.midAt,stages,cursors,Stage.add,Stage.source,Masks.add,Masks.source]
    constructor <;> funext i <;> simp [load]
  rw [rescan_eq,eq]
  simp only [Stage.unpack]

theorem screen_eq (a : Frame s Z F) :
    a.screen = ((model F s Z).snap a.view).active := by
  simp only [model,cursors,Masks.device,Masks.add,Masks.withMask,cache_eq]
  rfl

theorem ask_spec (a : Frame s Z F) {u : ℕ}
    (hi : 48+48*a.hi.tail.length ≤ u) (lo : 48+48*a.lo.tail.length ≤ u) :
    ScanCost.Tracks u (a.ask (canonical s Z)) ((model F s Z).snap a.view) := by
  have L := ScanCost.fromBuffer_spec a.sr (fun z : ↥Z => z.val) Subtype.val_injective (ScanCost.tracks_source a.src u)
    (order := roots Z) (by intro; simp [roots]) (by simp [roots]) a.lo lo
  let q := { (start a.src).step (roots Z) a.lo.read with
    active := fun i => (a.midAt i).head?.isSome }
  have ok : ScanCost.Tracks u _ q := L
  have H := ScanCost.fromBuffer_spec a.sw (fun i : New s => i.val) Subtype.val_injective ok (order := unused s) (by intro; simp [unused]) (by simp [unused,New,card_sdiff_of_subset (subset_univ s)]) a.hi hi
  intro i j w
  simp only [model,stages,cursors,Stage.add,Stage.source,Masks.device,Masks.add,Masks.withMask,
    Masks.source,cache_eq]
  exact H i j w

def beginView (m : Bank s Z F) :=
  ((stages F s Z).pack m,(cursors F s Z).refresh m (cursors F s Z).empty)

theorem project (m : Bank s Z F) :
    (cursors F s Z).project (stages F s Z)
      (phase (model F s Z) (centers s) (beginView m)) = Dense.pass s Z m := by
  have lo := (origin_model F (↥Z)).rise (New s) (roots Z) (by intro; simp [roots])
  have hi := lo.rise (Old s) (unused s) (by intro; simp [unused])
  rw [Dense.pass_eq]
  refine (cursors F s Z).project_sweep (stages F s Z) ?_ _
    ((stages F s Z).unpack m) _ ((cursors F s Z).fresh m)
  refine hi.audit ?_ _ _ _ (Valid.fresh _ (hi.fresh m))
  intro a i j t w good yes logged
  exact ⟨lo.from_order (unused s) a i j t w good yes logged.1,logged.1,
    (origin_model F (↥Z)).from_order (roots Z) a.2 _ _ _ _ good.2 yes.2 logged.2.1,
    logged.2.1,trivial⟩

theorem lengths (m : Bank s Z F) :
    let z := Dense.pass s Z m
    2*z.pivots.length ≤ Z.card ∧ 2*z.pivots.length ≤ n-s.card ∧
      2*z.pivots.length ≤ 2*s.card ∧ z.visits ≤ budget s Z := by
  rw [Dense.pass_eq]
  have lo := (origin_model F (↥Z)).rise (New s) (roots Z) (by intro; simp [roots])
  have hi := lo.rise (Old s) (unused s) (by intro; simp [unused])
  obtain ⟨run',_,vis⟩ := run_spec s Z m
  let z := run s Z m
  change Steps (machine s Z F) (legal s Z) m z.pivots z.table at run'
  have h := (hi.history run').capacity
  have lr : Steps (origin.rise (F := F) (J := New s) (roots Z)) (fun z => Chain z.1 (Base z.2))
      m.2 (z.pivots.map Prod.snd) z.table.2 := Steps.lower (xs := unused s) run'
  have l := (lo.history lr).capacity
  have p := ((origin_model F (↥Z)).history lr.lower).capacity
  simp only [Old,New,List.length_map,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,
    card_sdiff_of_subset (subset_univ s),card_univ,Fintype.card_fin] at h l p
  exact ⟨p,l,h.trans_eq (Nat.mul_comm _ _),vis⟩

end UMP.Dictionary.Three.Batch.Indexed
