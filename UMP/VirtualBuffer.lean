import UMP.Rect
import UMP.VirtualTiles
import UMP.Virtual

/-!
# A bounded queue of outer products (§§8.1–8.3)

Each scalar probe reads the materialized base and the pending factors,
without invoking matrix multiplication. Every full flush executes the
tiled rectangular program. An optional final flush also works for a
partially filled queue. All statements are uniform over the entries and
over the order of the factors, so factors may depend on previous probes.
-/

namespace UMP.Virtual.Buffer

open Matrix

variable {F : Type} [CommRing F] {a b c q k : ℕ}

abbrev Factor (F : Type) (a c : ℕ) := (Fin a → F) × (Fin c → F)

def outer (f : Factor F a c) := vecMulVec f.1 f.2

/-- The counters are instrumentation. The update decisions only use
the current queue length. -/
structure State (F : Type) (a c : ℕ) where
  base : Matrix (Fin a) (Fin c) F
  pending : List (Factor F a c)
  flushes : ℕ
  cost : ℕ

def init (M : Matrix (Fin a) (Fin c) F) : State F a c := ⟨M, [], 0, 0⟩

/-- Specification, used only in proofs. -/
def value (s : State F a c) := s.base + (s.pending.map outer).sum

def readAux (i : Fin a) (j : Fin c) : List (Factor F a c) → F
  | [] => 0
  | f :: t => f.1 i * f.2 j + readAux i j t

def read (s : State F a c) (i : Fin a) (j : Fin c) :=
  s.base i j + readAux i j s.pending

theorem readAux_eq (i : Fin a) (j : Fin c) (l : List (Factor F a c)) :
    readAux i j l = (l.map outer).sum i j := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    rw [readAux, ih, List.map_cons, List.sum_cons]
    rfl

theorem read_eq (s : State F a c) (i : Fin a) (j : Fin c) :
    read s i j = value s i j := by
  rw [read, readAux_eq]
  rfl

def readOps : List (Factor F a c) → ℕ
  | [] => 1
  | _ :: t => readOps t + 2

omit [CommRing F] in
theorem readOps_eq (l : List (Factor F a c)) : readOps l = 1 + 2 * l.length := by
  induction l with
  | nil => rfl
  | cons _ l ih => rw [readOps, ih, List.length_cons]; omega

/-- Before materialization convert the factor spine to an indexed array
once. Neither matrix below indexes a linked list in its inner loop. -/
def left (l : List (Factor F a c)) : Matrix (Fin a) (Fin l.length) F :=
  let arr := l.toArray
  Rect.table fun i t => (arr[t.val]'(by simp [arr])).1 i

def right (l : List (Factor F a c)) : Matrix (Fin l.length) (Fin c) F :=
  let arr := l.toArray
  Rect.table fun t j => (arr[t.val]'(by simp [arr])).2 j

theorem factors_eq (l : List (Factor F a c)) :
    left l * right l = (l.map outer).sum := by
  have hs : (l.map outer).sum = ∑ t : Fin l.length, outer (l.get t) := by
    rw [← List.sum_ofFn, ← Function.comp_def (g := l.get) (f := outer),
      ← List.map_ofFn, List.ofFn_get]
  rw [hs]
  ext i j
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp [left, right, outer, vecMulVec_apply]

variable (p : Plan a c b) (R : Rect.Seed F q k) (hq : 2 ≤ q)

def materialize (l : List (Factor F a c)) : Product F a c :=
  p.product R hq (Rect.pad a b (left l)) (Rect.pad b c (right l))

theorem materialize_eq {l : List (Factor F a c)} (hl : l.length ≤ b) :
    (materialize p R hq l).value = (l.map outer).sum := by
  rw [materialize, Plan.product_eq, ← factors_eq]
  ext i j
  exact pad_rect le_rfl hl le_rfl (left l) (right l) i j

def flush (s : State F a c) : State F a c :=
  let out := materialize p R hq s.pending
  ⟨Rect.table (fun i j => s.base i j + out.value i j), [],
    s.flushes + 1, s.cost + out.work⟩

theorem flush_eq {s : State F a c} (hl : s.pending.length ≤ b) :
    value (flush p R hq s) = value s := by
  ext i j
  simp [value, flush, materialize_eq p R hq hl]

def stage (s : State F a c) (f : Factor F a c) : State F a c :=
  {s with pending := f :: s.pending}

theorem stage_eq (s : State F a c) (f : Factor F a c) :
    value (stage s f) = value s + outer f := by
  simp only [value, stage, List.map_cons, List.sum_cons]
  rw [add_comm (outer f), add_assoc]

def push (s : State F a c) (f : Factor F a c) : State F a c :=
  let t := stage s f
  if t.pending.length < b then t else flush p R hq t

/-- The cost field charges the materializations. The exact scalar-probe
cost is handled separately by readOps_eq and Valid.read_bound. -/
structure Valid (s : State F a c) (b n : ℕ) (W : ℝ) : Prop where
  short : s.pending.length < b
  count : s.flushes * b + s.pending.length = n
  cost : (s.cost : ℝ) ≤ s.flushes * W

omit [CommRing F] in
theorem init_valid (M : Matrix (Fin a) (Fin c) F) (hb : 0 < b) (W : ℝ) :
    Valid (init M) b 0 W := by
  exact ⟨hb, by simp [init], by simp [init]⟩

variable {s : State F a c} {n : ℕ} {W : ℝ}

omit [CommRing F] in
theorem Valid.read_bound (ok : Valid s b n W) :
    readOps s.pending ≤ 2 * b := by
  rw [readOps_eq]
  have := ok.short
  omega

theorem Valid.push_eq (ok : Valid s b n W) (f : Factor F a c) :
    value (push p R hq s f) = value s + outer f := by
  unfold push
  dsimp only
  split
  · exact stage_eq s f
  · exact (flush_eq p R hq (s := stage s f) ok.short).trans (stage_eq s f)

def Budget (W : ℝ) : Prop :=
  ∀ l : List (Factor F a c), l.length ≤ b → ((materialize p R hq l).work : ℝ) ≤ W

theorem Valid.push_ok (ok : Valid s b n W) (hw : Budget p R hq W) (f : Factor F a c) :
    Valid (push p R hq s f) b (n+1) W := by
  have hcount : s.flushes * b + (stage s f).pending.length = n+1 := by
    rw [stage, List.length_cons, ← Nat.add_assoc, ok.count]
  unfold push
  dsimp only
  split
  · exact ⟨by assumption, hcount, ok.cost⟩
  · rename_i hfull
    have hshort : (stage s f).pending.length ≤ b := ok.short
    have he := le_antisymm hshort (le_of_not_gt hfull)
    refine ⟨Nat.zero_lt_of_lt ok.short, ?_, ?_⟩
    · change (s.flushes + 1) * b + 0 = n + 1
      rw [Nat.succ_mul, add_zero]
      rw [he] at hcount
      exact hcount
    · change ((s.cost + (materialize p R hq (stage s f).pending).work : ℕ) : ℝ) ≤
        ((s.flushes + 1 : ℕ) : ℝ) * W
      push_cast
      rw [add_mul, one_mul]
      exact add_le_add ok.cost (hw _ hshort)

def enqueue (s : State F a c) (l : List (Factor F a c)) := l.foldl (push p R hq) s

theorem Valid.enqueue_spec (ok : Valid s b n W) (hw : Budget p R hq W)
    (l : List (Factor F a c)) :
    let out := enqueue p R hq s l
    Valid out b (n + l.length) W ∧ value out = value s + (l.map outer).sum := by
  induction l generalizing s n with
  | nil => exact ⟨ok, by simp [enqueue]⟩
  | cons f l ih =>
    obtain ⟨hk, he⟩ := ih (ok.push_ok p R hq hw f)
    constructor
    · rw [List.length_cons, Nat.add_comm l.length 1, ← Nat.add_assoc]
      exact hk
    · rw [List.map_cons, List.sum_cons, ← add_assoc, ← ok.push_eq p R hq f]
      exact he

theorem Valid.final_cost (ok : Valid s b n W) (hw : Budget p R hq W) (hw0 : 0 ≤ W) :
    value (flush p R hq s) = value s ∧
      ((flush p R hq s).cost:ℝ) ≤ ((n:ℝ)/b + 1) * W := by
  refine ⟨flush_eq p R hq ok.short.le, ?_⟩
  have hfl : (s.flushes:ℝ) ≤ (n:ℝ)/b := by
    rw [le_div_iff₀ (by exact_mod_cast Nat.zero_lt_of_lt ok.short)]
    exact_mod_cast (show s.flushes*b ≤ n by have := ok.count; omega)
  change ((s.cost + (materialize p R hq s.pending).work : ℕ) : ℝ) ≤ _
  rw [Nat.cast_add, add_mul, one_mul]
  exact add_le_add (ok.cost.trans (mul_le_mul_of_nonneg_right hfl hw0))
    (hw _ ok.short.le)

/-- A single coefficient seed suffices for every sequence of updates.
The charged quantity includes the final partial flush. Scalar probes at
arbitrary earlier prefixes use the same prefix theorem with a shorter list. -/
theorem bounded_queue (F : Type) [CommRing F] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Rect.Seed F q k) (C : ℝ), 0 < C ∧
      ∀ a b c r : ℕ, ∀ (ha : 0 < a) (hb : 0 < b), b^2 ≤ r →
      let p := plan c ha hb
      let W := C * (r:ℝ)^δ * Cost.shape a c ((b:ℝ)^2)
      Budget p R hq W ∧
      ∀ (M : Matrix (Fin a) (Fin c) F) (l : List (Factor F a c)),
        let s := enqueue p R hq (init M) l
        let out := flush p R hq s
        Valid s b l.length W ∧ readOps s.pending ≤ 2*b ∧
          (∀ i j, read s i j = (M + (l.map outer).sum) i j) ∧
          out.base = M + (l.map outer).sum ∧
          (out.cost:ℝ) ≤ ((l.length:ℝ)/b + 1) * W := by
  obtain ⟨q,k,hq,R,C,hC,hp⟩ := all_products hδ (Rect.uniform F hδ)
  refine ⟨q,k,hq,R,C,hC,?_⟩
  intro a b c r ha hb hr p W
  have hw : Budget p R hq W := by
    intro l _
    exact (hp a b c r ha hb hr (Rect.pad a b (left l)) (Rect.pad b c (right l))).2
  have hw0 : 0 ≤ W := by unfold W Cost.shape; positivity
  refine ⟨hw, ?_⟩
  intro M l s out
  obtain ⟨hvalid, heq⟩ := (init_valid M hb W).enqueue_spec p R hq hw l
  rw [Nat.zero_add] at hvalid
  have hv : value s = M + (l.map outer).sum := heq.trans (by simp [value, init])
  obtain ⟨hf, hc⟩ := hvalid.final_cost p R hq hw hw0
  refine ⟨hvalid, hvalid.read_bound, ?_, ?_, hc⟩
  · intro i j
    rw [read_eq, hv]
  · have hfinal : value out = M + (l.map outer).sum := hf.trans hv
    simpa only [out, value, flush, List.map_nil, List.sum_nil, add_zero] using hfinal

section RowUpdate

variable {E : Type} [Field E] (p' : Plan a c b) (R' : Rect.Seed E q k)

/-- Cache the pivot row before enqueuing the negative factor. -/
def snapshot (s : State E a c) (i : Fin a) : Fin c → E :=
  (Vector.ofFn (fun j => read s i j)).get

theorem snapshot_eq (s : State E a c) (i : Fin a) : snapshot s i = (value s).row i := by
  funext j
  rw [snapshot, Rect.vec_get, read_eq]
  rfl

def bufferedSweep (s : State E a c) (x : Fin a → E) (i : Fin a) : State E a c :=
  push p' R' hq s (-coeff x i, snapshot s i)

def bufferedCorrect (s : State E a c) (x : Fin a → E) (i : Fin a) (v : Fin c → E) :
    State E a c :=
  push p' R' hq (bufferedSweep hq p' R' s x i) (Pi.single i (x i), v)

/-- The same operation implements a sweep of the basis or pending-factor
table. Computing the old pivot row uses at most 2*b*c scalar operations. -/
theorem bufferedSweep_spec {s : State E a c} (ok : Valid s b n W)
    (hw : Budget p' R' hq W) (x : Fin a → E) (i : Fin a) :
    let t := bufferedSweep hq p' R' s x i
    Valid t b (n+1) W ∧ value t = sweep x i (value s) ∧
      readOps s.pending * c ≤ 2 * b * c := by
  refine ⟨ok.push_ok p' R' hq hw _, ?_, Nat.mul_le_mul_right c ok.read_bound⟩
  rw [bufferedSweep, ok.push_eq p' R' hq, snapshot_eq, outer, neg_vecMulVec,
    ← sub_eq_add_neg, sweep]

/-- The additional pivot-row correction adds just one more queued term. -/
theorem bufferedCorrect_spec {s : State E a c} (ok : Valid s b n W)
    (hw : Budget p' R' hq W) (x : Fin a → E) (i : Fin a) (v : Fin c → E) :
    let t := bufferedCorrect hq p' R' s x i v
    Valid t b (n+2) W ∧ value t = correct x i (value s) v := by
  obtain ⟨h1, h2, _⟩ := bufferedSweep_spec hq p' R' ok hw x i
  refine ⟨h1.push_ok p' R' hq hw _, ?_⟩
  rw [bufferedCorrect, h1.push_eq p' R' hq, h2, correct]
  rfl

end RowUpdate

end UMP.Virtual.Buffer
