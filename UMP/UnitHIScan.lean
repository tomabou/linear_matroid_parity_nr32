import UMP.HICacheScan
import UMP.UnitHIFork

/-! # Induction through the counted HI scheduler, including skipped slots -/
namespace UMP.UnitCost.HIFork
open HI HI.Meter HI.Meter.Augmented

variable {V S W : Type}
def Tracks (B : S × W → Prop) (I J : S → Prop)
    (f : S × W → Scored (S × W) V) (g : S → Scored S V) :=
  ∀ z, B z → I z.1 → Good B (f z) (g z.1) ∧ Ensures J (fun _ _ _ _ => True) (g z.1).1

namespace Tracks
variable {B : S × W → Prop} {I J K : S → Prop}
    {f f' : S × W → Scored (S × W) V} {g g' : S → Scored S V}

theorem map (h : Tracks B I J f g) (p : ∀ z, J z → K z) :
    Tracks B I K f g :=
  fun z b i => ⟨(h z b i).1,(h z b i).2.map p⟩

theorem seq (h : Tracks B I J f g) (t : Tracks B J K f' g') :
    Tracks B I K (fun z => Meter.seq (f z) f') (fun s => Meter.seq (g s) g') := by
  intro z b i
  obtain ⟨⟨eq,ok⟩,j⟩ := h z b i
  dsimp only
  rw [← eq] at j ⊢
  clear eq
  generalize f z = w at j ok ⊢
  obtain ⟨r,c⟩ := w
  cases r with
  | hit => exact ⟨⟨rfl,ok⟩,trivial⟩
  | done s =>
    obtain ⟨⟨res,b'⟩,p⟩ := t s ok j
    refine ⟨?_,p⟩
    simp only [Meter.seq,erasure,forget]
    rw [← res]
    exact ⟨rfl,b'⟩

variable {f : ℕ → S × W → Scored (S × W) V} {g : ℕ → S → Scored S V}

theorem all (P : ℕ → S → Prop) (n : ℕ)
    (step : ∀ i < n, Tracks B (P i) (P (i+1)) (f i) (g i)) :
    Tracks B (P 0) (P n) (full f n) (full g n) := by
  induction n with
  | zero => exact fun z b h => ⟨⟨rfl,b⟩,h⟩
  | succ n ih => exact (ih fun i hi => step i (by omega)).seq (step n (by omega))

theorem brief (P : ℕ → S → Prop) (lim : S → ℕ) (n : ℕ)
    (step : ∀ i < n, Tracks B (P i) (P (i+1)) (f i) (g i))
    (skip : ∀ i < n, ∀ s, P i s → lim s ≤ i → P n s) :
    Tracks B (P 0) (P n) (short (fun z => lim z.1) f n 0) (short lim g n 0) := by
  suffices ∀ m i, i+m = n → Tracks B (P i) (P n)
    (short (fun z => lim z.1) f m i) (short lim g m i) from this n 0 (by omega)
  intro m
  induction m with
  | zero =>
    intro i e z b h
    subst n
    exact ⟨⟨rfl,b⟩,h⟩
  | succ m ih =>
    intro i e z b h
    rw [short,short]
    split
    · exact ((step i (by omega)).seq (ih (i+1) (by omega))) z b h
    · next he => exact ⟨⟨rfl,b⟩,skip i (by omega) _ h (not_lt.mp he)⟩

end Tracks
end UMP.UnitCost.HIFork
