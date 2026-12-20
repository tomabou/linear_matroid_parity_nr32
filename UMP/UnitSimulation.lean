import UMP.HIRoundMeter

/-!
# A simulation rule for scans with a stopping cursor

The machine returns its work. The comparison run returns only a
count of pair inspections. The end condition flows backward and
supplies bounds on the lanes and on the actual final queue lengths.
Ordinary loop invariants and amortization flow forward. There is
no access to the final run by the machine.
-/
namespace UMP.UnitSearch
open HI HI.Meter Finset
variable {V S T : Type}

structure Rules (T S V : Type) where
  before : S → Prop
  hit : T → S → ℕ → V → V → Prop
  funds : T → S → ℕ

inductive Related (d : Rules T S V) (J : T → S → Prop) :
    HI.Result T V → HI.Result S V → Prop
  | done {t s} : J t s → Related d J (.done t) (.done s)
  | hit {t s k x y} : d.hit t s k x y → Related d J (.hit t k x y) (.hit s k x y)

def toll (w : ℕ) (z : Scored T V) : Scored T V := (z.1,z.2+w)

structure Flow (d : Rules T S V) (I J : T → S → Prop) (extra : ℕ)
    (f : T → Scored T V) (g : S → Scored S V) : Prop where
  prev : ∀ s, d.before (g s).1.state → d.before s
  sim : ∀ t s, I t s → d.before (g s).1.state →
    Related d J (f t).1 (g s).1 ∧
      (f t).2 + d.funds t s ≤
        d.funds (f t).1.state (g s).1.state + 400*(g s).2 + extra

namespace Flow

variable {d : Rules T S V} {I J K : T → S → Prop} {u v : ℕ}
    {f f' : T → Scored T V} {g g' : S → Scored S V}

theorem weaken (h : Flow d I J u f g) (le : u ≤ v) : Flow d I J v f g := by
  refine ⟨h.prev,fun t s i b => ?_⟩
  obtain ⟨r,c⟩ := h.sim t s i b
  exact ⟨r,by omega⟩

theorem extra (h : Flow d I J u f g) (w : ℕ) :
    Flow d I J (u+w) (fun t => toll w (f t)) g := by
  refine ⟨h.prev,fun t s i b => ?_⟩
  obtain ⟨r,c⟩ := h.sim t s i b
  exact ⟨r,by dsimp only [toll]; omega⟩

theorem pre (h : Flow d I J u f g) (p : ∀ t s, K t s → I t s) :
    Flow d K J u f g := ⟨h.prev,fun t s i => h.sim t s (p t s i)⟩

theorem post (h : Flow d I J u f g) (p : ∀ t s, J t s → K t s) :
    Flow d I K u f g := by
  refine ⟨h.prev,fun t s i b => ?_⟩
  obtain ⟨r,c⟩ := h.sim t s i b
  refine ⟨?_,c⟩
  generalize (f t).1 = a, (g s).1 = l at r ⊢
  cases r with
  | done j => exact .done (p _ _ j)
  | hit j => exact .hit j

theorem join (h : Flow d I J u f g) (l : Flow d J K v f' g') :
    Flow d I K (u+v) (fun t => Meter.seq (f t) f') (fun s => Meter.seq (g s) g') := by
  have prior (s) (b : d.before (Meter.seq (g s) g').1.state) : d.before (g s).1.state := by
    generalize g s = z at b ⊢
    rcases z with ⟨e,w⟩
    cases e with
    | done a => exact l.prev a b
    | hit => exact b
  refine ⟨fun s b => h.prev s (prior s b),fun t s i b => ?_⟩
  obtain ⟨r,c⟩ := h.sim t s i (prior s b)
  generalize f t = a, g s = z at b r c ⊢
  rcases a with ⟨a,p⟩
  rcases z with ⟨z,q⟩
  dsimp only at r c
  cases r with
  | @done t' s' j =>
    obtain ⟨out,le⟩ := l.sim t' s' j b
    exact ⟨out,by dsimp only [Meter.seq,HI.Result.state] at *; omega⟩
  | hit j => exact ⟨.hit j,by dsimp only [Meter.seq] at *; omega⟩

theorem nil (p : ∀ t s, I t s → J t s) (w : ℕ) :
    Flow d I J w (fun t => (.done t,0)) (fun s => (.done s,0)) :=
  ⟨fun _ b => b,fun t s i _ => ⟨.done (p t s i),by simp [HI.Result.state]⟩⟩

variable {f : ℕ → T → Scored T V} {g : ℕ → S → Scored S V}

theorem fullScan (P : ℕ → T → S → Prop) (price : ℕ → ℕ) (n : ℕ)
    (step : ∀ i < n, Flow d (P i) (P (i+1)) (price i) (f i) (g i)) :
    Flow d (P 0) (P n) (∑ i ∈ range n, price i) (full f n) (full g n) := by
  induction n with
  | zero => exact nil (fun _ _ i => i) _
  | succ n ih =>
    rw [sum_range_succ]
    exact (ih fun i hi => step i (by omega)).join (step n (by omega))

theorem shortScan (P : ℕ → T → S → Prop) (lt : T → ℕ) (ls : S → ℕ) (n cap w : ℕ)
    (size : ∀ i < n, ∀ t s, P i t s → lt t = ls s)
    (len : ∀ s, d.before s → ls s ≤ cap)
    (step : ∀ i < n, Flow d (P i) (P (i+1)) w (f i) (g i))
    (skip : ∀ i < n, ∀ t s, P i t s → ls s ≤ i → P n t s) :
    Flow d (P 0) (P n) (w*cap) (short lt f n 0) (short ls g n 0) := by
  suffices ∀ m i, i+m = n →
      Flow d (P i) (P n) (w*(cap-i)) (short lt f m i) (short ls g m i) from
    this n 0 (by omega)
  intro m
  induction m with
  | zero =>
    intro i e
    subst n
    exact nil (fun _ _ h => h) _
  | succ m ih =>
    intro i e
    have hi : i < n := by omega
    have pass := (step i hi).join (ih (i+1) (by omega))
    constructor
    · intro s b
      rw [short] at b
      split at b
      · exact pass.prev _ b
      · exact b
    · intro t s p b
      rw [short] at b
      rw [short,short,size i hi _ _ p]
      split at b
      · next cont =>
        have bound := len s (pass.prev s b)
        have eq : w*(cap-i) = w + w*(cap-(i+1)) := by
          rw [show cap-i = (cap-(i+1))+1 by omega,Nat.mul_succ,add_comm]
        simp only [ite_eq_left cont,eq]
        exact pass.sim _ _ p b
      · next done =>
        simp only [ite_eq_right done]
        exact ⟨.done (skip _ hi _ _ p (not_lt.mp done)),by simp [HI.Result.state]⟩

end Flow
end UMP.UnitSearch
