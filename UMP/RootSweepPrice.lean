import UMP.RootSweepTiled

/-!
# Rectangular product charges from the actual successful paths

The same tensor seed serves every panel and every batch size. A full
batch has width w with w² at most four times *each* outer dimension,
and at most 4r even when the long outer dimension is much larger than r.
-/

namespace UMP.Root.UnitStep.Stack
open Finset Real UMP.Cost.ChainPanel

variable {R J F : Type} [Field F] {q h : ℕ} {C δ : ℝ}

/-- The uniform cost API supplied by Virtual.all_products. -/
def Rate (seed : Rect.Seed F q h) (hq : 2 ≤ q) (C δ : ℝ) : Prop :=
  ∀ a b c r : ℕ, ∀ (ha : 0 < a) (hb : 0 < b), b^2 ≤ r →
    ∀ (X : Matrix (Fin a) (Fin b) F) (Y : Matrix (Fin b) (Fin c) F),
      (((Virtual.plan c ha hb).product seed hq X Y).work:ℝ) ≤
        C * (r:ℝ)^δ * Cost.shape a c ((b:ℝ)^2)

theorem rate_exists (F : Type) [Field F] (hδ : 0 < δ) :
    ∃ (q h : ℕ) (hq : 2 ≤ q) (seed : Rect.Seed F q h) (C : ℝ),
      0 < C ∧ Rate seed hq C δ := by
  obtain ⟨q,h,hq,seed,C,pos,hp⟩ := Virtual.all_products hδ (Rect.uniform F hδ)
  exact ⟨q,h,hq,seed,C,pos,fun a b c r ha hb hr X Y => (hp a b c r ha hb hr X Y).2⟩

namespace Buffer

omit [Field F] in
theorem ticket_dim {us : List (Ticket R J F)} {t : ℕ} (ok : us.map Ticket.width = widths t)
    {u : Ticket R J F} (mem : u ∈ us) :
    0 < u.width ∧ u.width^2 ≤ 4*(2*t) := by
  have inside := List.mem_map_of_mem (f := Ticket.width) mem
  rw [ok,widths,List.mem_map] at inside
  obtain ⟨i,hi,eq⟩ := inside
  have hb : i+1 ≤ (after t).flushed := List.mem_range.mp hi
  rw [← eq]
  have hsq : (i+1)^2 ≤ (after t).flushed^2 := by gcongr
  constructor
  · omega
  · nlinarith [(inventory t).2]

private theorem shape_bound {a c b : ℕ} (ha : b^2 ≤ 4*a) (hc : b^2 ≤ 4*c) :
    Cost.shape a c ((b:ℝ)^2) ≤ 9*(a:ℝ)*c := by
  have x : (b:ℝ)^2 ≤ 4*a := by exact_mod_cast ha
  have y : (b:ℝ)^2 ≤ 4*c := by exact_mod_cast hc
  unfold Cost.shape
  nlinarith [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α := ℝ) c),
    mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α := ℝ) a)]

variable {seed : Rect.Seed F q h} {hq : 2 ≤ q}

theorem ticket_cost (rate : Rate seed hq C δ) (pos : 0 < C) (xs : List R) (ys : List J)
    {t r : ℕ} (hr : 2*t ≤ r) (ha : 2*t ≤ xs.length) (hc : 2*t ≤ ys.length)
    {u : Ticket R J F} (dim : 0 < u.width ∧ u.width^2 ≤ 4*(2*t)) :
    ((u.execute xs ys seed hq).work : ℝ) ≤
      C * (4*(r:ℝ))^δ * (9*(xs.length:ℝ)*ys.length) := by
  unfold Ticket.execute
  split
  · rename_i hxs
    rw [dite_eq_left dim.1]
    have p := rate _ _ _ (4*r) hxs dim.1 (by omega) (u.X xs) (u.Y ys)
    push_cast at p
    exact p.trans (mul_le_mul_of_nonneg_left (shape_bound (by omega) (by omega)) (by positivity))
  · simp only [Nat.cast_zero]
    positivity

def work (seed : Rect.Seed F q h) (hq : 2 ≤ q) (xs : List R) (ys : List J)
    (us : List (Ticket R J F)) := (us.map fun u => (u.eager xs ys seed hq).work).sum

private theorem list_bound {A : Type} (us : List A) (w : A → ℕ) (b : ℝ)
    (ok : ∀ u ∈ us, (w u : ℝ) ≤ b) :
    ((us.map w).sum : ℝ) ≤ us.length * b := by
  induction us with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [ok u List.mem_cons_self,ih fun v hv => ok v (List.mem_cons_of_mem _ hv)]

theorem work_le (rate : Rate seed hq C δ) (pos : 0 < C) (xs : List R) (ys : List J)
    {t r : ℕ} (hr : 2*t ≤ r) (ha : 2*t ≤ xs.length) (hc : 2*t ≤ ys.length)
    {us : List (Ticket R J F)} (ok : us.map Ticket.width = widths t) :
    (work seed hq xs ys us : ℝ) ≤
      (18 * C * (4*(r:ℝ))^δ * √(1+(t:ℝ))) * (xs.length*ys.length : ℕ) := by
  have len : us.length = (after t).flushed := by
    simpa only [List.length_map,widths,List.length_range] using congrArg List.length ok
  simp only [work,Ticket.eager_eq]
  refine (list_bound us _ _ fun u hu => ticket_cost rate pos xs ys hr ha hc
    (ticket_dim ok hu)).trans ?_
  rw [len,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (flush_bound t) (by positivity)).trans_eq (by ring)

end Buffer
end UMP.Root.UnitStep.Stack

namespace UMP.Root.UnitStep.Stack.Tower
open Finset Real UMP.Cost.ChainPanel

variable {F : Type} [Field F] {q h : ℕ} {C δ : ℝ}
    (seed : Rect.Seed F q h) (hq : 2 ≤ q) [DecidableEq F]
    {U : Type} (B : ℕ → Type) [∀ j, DecidableEq (B j)] [∀ j, Fintype (B j)]
    (x : ∀ j, B j → U) (y : ∀ j, B (j+1) → U) (order : ∀ j, List (B j))
    (k : ℕ) (m : (build F B x y order k).M)
    (ps : List (Path (B k) (build F B x y order k).T))

def rectWork :=
  ∑ j : Fin k, Buffer.work seed hq (order j.val) (order (j.val+1))
    (tickets F B x y order k j.val j.isLt m ps)

theorem rectWork_le (rate : Rate seed hq C δ) (pos : 0 < C) {r : ℕ}
    (rows : ∀ j, (order j).Nodup ∧ ∀ u, u ∈ order j)
    (hr : 2*ps.length ≤ r) (fit : fits B k ps.length) :
    (rectWork seed hq B x y order k m ps : ℝ) ≤
      (18 * C * (4*(r:ℝ))^δ * √(1+(ps.length:ℝ))) * footprint B k := by
  have len (j : ℕ) : (order j).length = Fintype.card (B j) := by
    rw [← List.toFinset_card_of_nodup (rows j).1,show (order j).toFinset = univ from
      Finset.eq_univ_iff_forall.mpr fun u => List.mem_toFinset.mpr ((rows j).2 u),card_univ]
  unfold rectWork footprint
  rw [Nat.cast_sum,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← len,← len]
  obtain ⟨lo,hi⟩ := le_min_iff.mp (fit j)
  rw [← len] at lo hi
  exact Buffer.work_le rate pos _ _ hr lo hi (tickets_width F B x y order k _ _ _ _)

end UMP.Root.UnitStep.Stack.Tower
