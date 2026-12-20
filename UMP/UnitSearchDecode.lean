import UMP.UnitBitLists
import UMP.UnitSignal
import UMP.UnitRestoreLong

/-! # Reading the augmenting names from projected trails

The two singleton rows are read from the roots. Each original pair
is marked once or twice and toggled only once, in the output pass.
-/
namespace UMP.UnitSearch
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink Dictionary
open Augment Cover Meter.Augmented
open scoped symmDiff

set_option synthInstance.maxSize 4096
variable {F : Type} {n r N k j : ℕ} {s : Selection n} {Z : Finset (Fin r)}
    {m : Memory (Node n r N) F} {t : State (Node n r N) F}
    {x y : Node n r N}

def emitSet (f : Fin n → Bool) : Selection n :=
  ⟨↑((List.finRange n).filter f),(List.nodup_finRange n).filter _⟩

@[simp] theorem emit_mem (f : Fin n → Bool) (i : Fin n) : i ∈ emitSet f ↔ f i = true := by
  change i ∈ (List.finRange n).filter f ↔ _
  simp

@[simp] theorem in_bits (s : Selection n) (i : Fin n) : bits s i = true ↔ i ∈ s :=
  CostSets.scatterSet_bit _ _

def pairIDs (l : List (Node n r N)) :=
  l.filterMap fun x => match x with
    | .inl (i,_) => some i
    | .inr _ => none

theorem pairs_real (s : Selection n) (Z : Finset (Fin r)) (l : List (Node n r N)) :
    pairIDs (l.filter (setup s Z N).real) = pairIDs l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rcases x with ⟨i,b⟩ | z | d <;> simp [pairIDs,setup] at ih ⊢ <;> exact ih

def decode (s : Selection n) (Z : Finset (Fin r)) (u v : Trail (Node n r N)) :=
  let a := bits s
  let b := bits Z
  let names := bitmap (pairIDs (u.line ++ v.line))
  let chosen := emitSet fun i => a i != names i
  let spent := fun i => decide (u.root = some (.inr (.inl i)) ∨ v.root = some (.inr (.inl i)))
  let left := emitSet fun i => b i && !spent i
  ((chosen,left),100*(n+r+u.line.length+v.line.length+1))

variable [Field F] [DecidableEq F] {A : PairMatrix F r n} {T : Stored.Packed F s Z}

theorem Contact.decode (p : Contact s Z m t j x y) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h) (big : 2*n ≤ N)
    (hit : (schedule T N k).1 = .hit t j x y) :
    (UnitSearch.decode s Z (m.desk.word x) (m.desk.word y)).1 = (Carry.decode s Z t x y).1 := by
  rw [schedule_normal h good] at hit
  have hs := (Coord.independent h s).mpr h.independent
  obtain ⟨ctx,lx,ly,_⟩ := hit_data hs big hit
  obtain ⟨_,log⟩ := hit_log hs big hit
  obtain ⟨_,tr⟩ := ctx.1.2.2.2
  have cens := (setup_bank big).census tr
  have part {v} := path_singleton (x := v) cens ctx.2.2.1 ctx.2.2.2 (history_core _ ctx) log
  obtain ⟨i,_,hx,mx⟩ := part lx
  obtain ⟨l,_,hy,my⟩ := part ly
  rw [p.fit.word _ lx,p.fit.word _ ly,Carry.decode_eq]
  apply Prod.ext
  · ext a
    simp only [UnitSearch.decode,trail,← List.filter_append,pairs_real,emit_mem,bitmap_eq,mark_eq,
      bits,side_eq,HI.Reverse.project,Finset.mem_symmDiff]
    have g : a ∈ pairIDs (t.path x ++ t.path y) ↔ a ∈ UMP.Reserve.names (t.path x ++ t.path y) :=
      by simp only [pairIDs,UMP.Reserve.names,List.mem_toFinset,List.mem_filterMap];
         apply exists_congr; intro z; cases z <;> rfl
    by_cases u : a ∈ s <;> by_cases v : a ∈ UMP.Reserve.names (t.path x ++ t.path y) <;>
      simp [g,u,v]
  · ext a
    simp [UnitSearch.decode,trail,hx,hy,HI.Reverse.spent,mx,my,ne_comm]

theorem Contact.price (p : Contact s Z m t j x y) (ad : Admissible A) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h) (big : 2*n ≤ N) (bound : N ≤ 2*n+r)
    (hit : (schedule T N k).1 = .hit t j x y) :
    (UnitSearch.decode s Z (m.desk.word x) (m.desk.word y)).2 ≤ 3200*(n*r) := by
  rw [schedule_normal h good] at hit
  obtain ⟨ctx,lx,ly,_⟩ := hit_data ((Coord.independent h s).mpr h.independent) big hit
  have nr := dim ad
  have hr := ad.1
  have cap (v) (l : t.labeled v = true) : (m.desk.word v).line.length ≤ 14*n := by
    rw [p.fit.word _ l]
    exact ((ctx.2.2.1.simple _ l).filter (setup s Z N).real).length_le_card.trans
      (width_bound hr nr bound)
  have := cap x lx
  have := cap y ly
  have := Nat.le_mul_of_pos_right n hr
  dsimp only [UnitSearch.decode]
  omega

end UMP.UnitSearch
