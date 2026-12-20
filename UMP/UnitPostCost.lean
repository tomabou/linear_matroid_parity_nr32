import UMP.UnitSlotPost

/-!
# A uniform linear-in-area bound for the entire wall bank
-/
namespace UMP.UnitWall
open UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H C : Wall n r N}
open HI.Reverse.ExternalBuds
variable {B : Catalog n r N F} {prev : Cache n r N F}
variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {D : Bank n r N F} {l i : ℕ}
open Stream
variable [DecidableEq F]

def stock (B : Catalog n r N F) :=
  let z := Packed.collect B B.order
  (z.1,z.2+1000*(1+width n r N * (B.atlas.rows.size+1)))

private theorem budget {a b c d e v z l : ℕ} (lo : 2 ≤ j) (hi : j < longLayer r)
    (len : l*j ≤ 14*(n*r)) (scan : v ≤ l+n*j)
    (slots : b ≤ n*j) (rows : a ≤ 5*(n*j)) (contacts : 2*c ≤ 25*(n*r))
    (anchors : d ≤ 5*(n*j)) (wires : e ≤ a) (batch : z ≤ 200000*(n*r)) :
    (j+1)*(a+b+l)+(c+d+e)+v+z ≤ 201000*(n*r) := by
  have layer : 2*j+1 ≤ (r-1).sqrt := by unfold longLayer at hi; omega
  have sq : j*j ≤ r := (Nat.le_sqrt.mp (show j ≤ (r-1).sqrt by omega)).trans (Nat.sub_le _ _)
  have jr : n*j ≤ n*r := Nat.mul_le_mul_left _ (by have := Nat.sqrt_le_self (r-1); omega)
  have jl : (j+1)*l ≤ 28*(n*r) := by
    have d := Nat.mul_le_mul_left l lo
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm j l]
    omega
  have main : (j+1)*(a+b) ≤ 12*(n*r) := by
    calc
      _ ≤ 2*j*(6*(n*j)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 12*(n*(j*j)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sq)
  rw [Nat.mul_add (j+1)]
  have := Nat.le_mul_of_pos_left l (show 0 < j+1 by omega)
  omega

variable {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (fit : Fits B s Z t j (ds.map Step2.pivot))
include good big hit fit

theorem stock_spec (ad : Admissible A) (size : N = 2*n+r) (lo : 2 ≤ j) (hi : j < longLayer r) :
    let log := ds.map Step2.pivot
    let cache := (Prune.integrated s Z t j log (scheduleWalls (cuts s Z t j))).1.1.cache
    Aligned B.atlas (stock B).1 cache ∧ StorageBound s Z t j cache ∧
      (Prune.integratedHit s Z t j log).1.1.Local log ∧ (stock B).2 ≤ 3000000000000*(n*r) := by
  have c := scheduleLog_contacts h good big hit
  have w := fit.sound
  obtain ⟨all,_,order⟩ := schedule_spec (cuts s Z t j)
  have mem (J) : J ∈ scheduleWalls (cuts s Z t j) ↔ J ∈ cuts s Z t j := by
    rw [← List.mem_toFinset,all]
  have closed := fun J m => And.intro ((mem J).mp m)
    (show ∀ C ∈ cuts s Z t j, C ⊂ J → C ∈ scheduleWalls (cuts s Z t j) from
      fun C w _ => (mem C).mpr w)
  have eq := congrArg Prod.fst (Prune.integrated_spec h good big hit order closed).1
  rw [Prune.erase] at eq
  obtain ⟨ok,paid⟩ := post_spec h good big hit fit B.order (fun _ m => fit.member.mp m)
    (by rw [fit.order_eq c];exact order) (by rw [fit.order_eq c];exact closed)
  rw [fit.order_eq c] at ok paid
  obtain ⟨loc,sto,slots,wires,rows,anchors,contacts⟩ :=
    (Join.foldSweep_models h good big hit).tabulated h good big hit
  dsimp only [stock]
  rw [Packed.order_eq B fit]
  refine ⟨ok,?_,?_,?_⟩
  · rw [eq]; exact sto
  · dsimp only [Prune.integratedHit]
    rw [eq]; exact loc
  have nr := dim ad
  have many : B.order.length * j ≤ 14*(n*r) := by
    rw [fit.count]
    apply (Nat.mul_le_mul_right _ w.length_le).trans
    rw [w.volume_eq s Z]
    exact c.src.positive_volume_short size nr lo hi
  have scan := fit.sum_le c
  rw [fit.capacity_sum,← fit.count] at scan
  have bill := budget lo hi many
    (scan.trans (Nat.add_le_add_left (logged_total_volume h good big hit) _))
    (slots.trans (min_le_left _ _)) rows contacts anchors wires
    (Prune.integratedHit_spec h good big hit lo hi).2.2
  rw [eq] at paid
  have p := paid.trans (Nat.mul_le_mul_left _ bill)
  have small : j+1 ≤ r := by have := Nat.sqrt_le_self (r-1); unfold longLayer at hi; omega
  have pos := (Nat.mul_pos (show 0 < n by have := ad.1; omega) ad.1)
  have bound : width n r N * (j+1) ≤ 14*(n*r) :=
    (Nat.mul_le_mul (show width n r N ≤ 14*n by unfold width; omega) small).trans_eq (by ring)
  rw [w.size]
  omega

end UMP.UnitWall
