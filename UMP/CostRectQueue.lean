import UMP.CostRectFlush

/-! # Amortizing materializations over actual queue runs

The spine stores references to immutable factor vectors. Each update
carries the current fill level, so the program never computes a list
length at a branch. The last call materializes a partial queue as well.
Only the proof mentions divisions by the capacity. A separate scalar
probe can inspect a buffer between any two updates.
-/

namespace UMP.Rect.Scalar.Queue
open Virtual Buffer
variable {F : Type} [CommRing F] {a b c q k : ℕ}

def dot (i : Fin a) (j : Fin c) : List (Factor F a c) → F × ℕ
  | [] => (0,2)
  | f::l =>
    let z := dot i j l
    (f.1 i * f.2 j + z.1, z.2 + 8)

def probe (s : State F a c) (i : Fin a) (j : Fin c) : F × ℕ :=
  let z := dot i j s.pending
  (s.base i j + z.1,z.2+2)

/-- A test, a next link, two factor references, two scalar reads,
one multiplication and one addition per pair. -/
theorem probe_spec (s : State F a c) (i : Fin a) (j : Fin c) :
    (probe s i j).1 = value s i j ∧
    (probe s i j).2 = 4+8*s.pending.length := by
  have aux (l : List (Factor F a c)) :
      (dot i j l).1 = readAux i j l ∧ (dot i j l).2 = 2+8*l.length := by
    induction l with
    | nil => simp [dot,readAux]
    | cons f l ih =>
      simp [dot,readAux,ih.1,ih.2]
      ring
  rw [← read_eq]
  simp [Buffer.read,probe,(aux _).1,(aux _).2]
  ring

variable (R : Seed F q k) (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b)

/-- On each cons, test and read the next link and both factor references,
write three pending-node fields, increment the count, and test capacity.
Resetting a full buffer also writes two initializers. -/
def drain : Matrix (Fin a) (Fin c) F → List (Factor F a c) → ℕ →
    List (Factor F a c) → Built F a c
  | M,p,_,[] =>
    let z := flush R hq ha hb ⟨M,p,0,0⟩
    ⟨z.grid,1+z.steps⟩
  | M,p,t,f::l =>
    if t+1 < b then
      let z := drain M (f::p) (t+1) l
      ⟨z.grid,9+z.steps⟩
    else
      let x := flush R hq ha hb ⟨M,f::p,0,0⟩
      let z := drain x.grid [] 0 l
      ⟨z.grid,9+x.steps+2+z.steps⟩

theorem drain_spec {W : ℝ} (hW : 0 ≤ W)
    (h : ∀ s : State F a c, s.pending.length ≤ b →
      (flush R hq ha hb s).grid = value s ∧ ((flush R hq ha hb s).steps:ℝ) ≤ W)
    (M : Matrix (Fin a) (Fin c) F) (p l : List (Factor F a c)) (hp : p.length < b) :
    let z := drain R hq ha hb M p p.length l
    z.grid = M + (p.map outer).sum + (l.map outer).sum ∧
      (z.steps:ℝ) ≤ 1 + 11*(l.length:ℝ) + (((p.length:ℝ)+l.length)/b + 1) * W := by
  induction l generalizing M p with
  | nil =>
    obtain ⟨he,hc⟩ := h ⟨M,p,0,0⟩ hp.le
    simp only [drain,List.map_nil,List.sum_nil,add_zero,List.length_nil,Nat.cast_add,
      Nat.cast_one,Nat.cast_zero,mul_zero]
    refine ⟨he,?_⟩
    linarith only [hc,show 0 ≤ (p.length:ℝ)/b * W by positivity]
  | cons f l ih =>
    have eq : M + ((f::p).map outer).sum + (l.map outer).sum =
        M + (p.map outer).sum + ((f::l).map outer).sum := by
      simp only [List.map_cons,List.sum_cons]
      rw [add_comm (outer f) (p.map outer).sum]
      simp only [add_assoc]
    dsimp only
    rw [drain]
    split
    · rename_i hl
      obtain ⟨he,hc⟩ := ih M (f::p) hl
      refine ⟨he.trans eq,?_⟩
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hc ⊢
      rw [add_right_comm (p.length:ℝ) 1,add_assoc (p.length:ℝ)] at hc
      linarith only [hc]
    · rename_i hl
      let x : State F a c := ⟨M,f::p,0,0⟩
      obtain ⟨he,hc⟩ := h x hp
      obtain ⟨hg,ht⟩ := ih (flush R hq ha hb x).grid [] hb
      refine ⟨?_,?_⟩
      · simp only [List.map_nil,List.sum_nil,add_zero] at hg
        rw [←eq]
        exact hg.trans (congrArg (fun d => d + (l.map outer).sum) he)
      · have hb' : (b:ℝ) ≠ 0 := by positivity
        have e : (p.length:ℝ) + ((l.length:ℝ)+1) = b + (l.length:ℝ) := by
          exact_mod_cast (show p.length + (l.length+1) = b+l.length by omega)
        simp only [List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_one,Nat.cast_zero,
          Nat.cast_ofNat,zero_add] at ht ⊢
        rw [e,add_div,div_self hb']
        unfold x at ht hc
        linarith only [ht,hc]

def run (M : Matrix (Fin a) (Fin c) F) (l : List (Factor F a c)) : Built F a c :=
  let z := drain R hq ha hb M [] 0 l
  ⟨z.grid,2+z.steps⟩

/-- A fixed seed and a single traversal, including the last partial
materialization. No assumption on the factor stream length. -/
theorem uniform (F : Type) [CommRing F] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q k : ℕ) (hq : 2 ≤ q) (R : Seed F q k) (C : ℝ), 0 < C ∧
      ∀ a b c r : ℕ, ∀ (ha : 0 < a) (hb : 0 < b), b^2 ≤ r →
        ∀ (M : Matrix (Fin a) (Fin c) F) (l : List (Factor F a c)),
          let z := run R hq ha hb M l
          z.grid = M + (l.map outer).sum ∧ (z.steps:ℝ) ≤
            3 + 11*(l.length:ℝ) + ((l.length:ℝ)/b+1) *
              (C * (r:ℝ)^δ * Cost.shape a c ((b:ℝ)^2)) := by
  obtain ⟨q,k,hq,R,C,hC,h⟩ := flush_uniform F hδ
  refine ⟨q,k,hq,R,C,hC,?_⟩
  intro a b c r ha hb hr M l z
  obtain ⟨he,hc⟩ := drain_spec R hq ha hb (W := C * (r:ℝ)^δ * Cost.shape a c ((b:ℝ)^2))
    (by unfold Cost.shape; positivity) (h a b c r ha hb hr) M [] l hb
  simp only [List.length_nil,List.map_nil,List.sum_nil,add_zero,Nat.cast_zero,zero_add] at he hc
  refine ⟨he,?_⟩
  simp only [z,run,Nat.cast_add,Nat.cast_ofNat]
  linarith only [hc]

end UMP.Rect.Scalar.Queue
