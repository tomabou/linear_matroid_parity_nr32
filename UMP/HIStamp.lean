import UMP.HIRoundChart

/-!
# Permanent and pending endpoint labels in the HI trees

An ordered pair records its lower (or tip) endpoint first. It costs
one on real lines and zero on dummy lines. A pending pair remembers
the exact current predecessor of its upper vertex. Once closed it
remembers the first common cut in the current family.
-/

namespace UMP.HI.Model.Frame

open Frozen Finset

variable {V F S : Type} {f g : Frame V F} {x y : V} {H : Finset V} {k c : ℕ}

def Blank (f : Frame V F) (x : V) := ¬f.o.known x ∧ ¬f.o.labeled x

def Pair (f : Frame V F) (c : ℕ) (x y : V) : Prop :=
  f.o.labeled x ∧
    ((f.Outside x y ∧ f.o.known y ∧ ¬f.o.labeled y ∧
      f.o.level x = f.o.level (f.o.parent y) + c) ∨
      (f.o.labeled y ∧ ∃ H, f.First x y H ∧ ∃ a : ℕ,
        f.o.level x = a+c ∧ f.o.level y+a = 2*f.tick H+1))

def Real (f : Frame V F) (x y : V) : Prop :=
  (f.Blank x ∧ f.Blank y ∧ f.Outside x y) ∨ f.Pair 1 x y ∨ f.Pair 1 y x

structure Stamps (f : Frame V F) (J : Finset V) (E D : Finset (V × V)) : Prop where
  roots : ∀ x ∈ J, f.o.labeled x ∧ f.o.level x = 0
  real : ∀ e ∈ E, f.Real e.1 e.2
  dummy : ∀ e ∈ D, f.Pair 0 e.1 e.2
  outside : ∀ H ∈ f.cuts, ∀ x ∈ J, x ∉ H
  complete : ∀ H ∈ f.cuts, ∀ e ∈ E, e.1 ∈ H ↔ e.2 ∈ H
  split : ∀ H ∈ f.cuts, Chart.TipCut D H

theorem Stamps.start {J : Finset V} {E : Finset (V × V)} (zero : f.cuts = ∅)
    (roots : ∀ x ∈ J, f.o.labeled x ∧ f.o.level x = 0)
    (blank : ∀ e ∈ E, f.Blank e.1 ∧ f.Blank e.2) : f.Stamps J E ∅ := by
  refine ⟨roots,fun e he => .inl ⟨(blank _ he).1,(blank _ he).2,?_⟩,?_,?_,?_,?_⟩
  all_goals simp [Outside,zero]

variable [DecidableEq V] {m : Model S V} {s : S} {σ : V → Status}

def Present (f : Frame V F) (m : Model S V) (s : S) (k : ℕ)
    (σ : V → Status) (x : V) := f.Represents m s k x (σ x)

theorem Present.level (r : f.Present m s k σ x) (l : f.o.labeled x) :
    (f.chart k σ).level x = (f.o.level x : ℤ) := Represents.knownPrice r l

theorem Present.unseen (r : f.Present m s k σ x) (b : f.Blank x) :
    (f.chart k σ).level x = (k:ℤ)+1 := by
  unfold Present at r
  change Status.price k (σ x) = _
  generalize σ x = z at r ⊢
  cases r with
  | old l => exact (b.2 l).elim
  | unseen => rfl
  | pending h => exact (b.1 h).elim

theorem Present.waiting (r : f.Present m s k σ x) (a : f.o.known x) (b : ¬f.o.labeled x) :
    (f.chart k σ).level x = 2*(k:ℤ)+1-f.o.level (f.o.parent x) := by
  unfold Present at r
  change Status.price k (σ x) = _
  generalize σ x = z at r ⊢
  cases r with
  | old l => exact (b l).elim
  | unseen _ n => exact (n a).elim
  | pending => rfl

theorem Pair.freeze (p : f.Pair c x y) (rx : f.Present m s k σ x)
    (ry : f.Present m s k σ y) :
    ∃ t a : ℤ, (f.chart k σ).StampedAt f.time x y t ∧
      (f.chart k σ).level x = a+c ∧ (f.chart k σ).level y = t-a := by
  obtain ⟨l,h⟩ := p
  rw [rx.level l]
  rcases h with ⟨out,known,un,ep⟩|⟨ly,H,first,a,hx,hy⟩
  · refine ⟨_,f.o.level (f.o.parent y),.root out,by omega,ry.waiting known un⟩
  · refine ⟨_,a,.inner H first,by omega,?_⟩
    rw [ry.level ly,time]
    omega

theorem Real.freeze (p : f.Real x y) (rx : f.Present m s k σ x)
    (ry : f.Present m s k σ y) :
    ∃ t, (f.chart k σ).StampedAt f.time x y t ∧
      RealStamp ((f.chart k σ).level x) ((f.chart k σ).level y) t := by
  rcases p with ⟨bx,by',out⟩|p|p
  · exact ⟨_,.root out,.middle k rfl (rx.unseen bx) (ry.unseen by')⟩
  · obtain ⟨t,a,at',l,r⟩ := p.freeze rx ry
    exact ⟨t,at',.forward a (by simpa using l) r⟩
  · obtain ⟨t,a,at',l,r⟩ := p.freeze ry rx
    refine ⟨t,?_,.backward a (by simpa using l) r⟩
    cases at' with
    | root out => exact .root (fun K hK h => out K hK h.symm)
    | inner H h =>
      exact .inner H ⟨h.1,h.2.2.1,h.2.1,fun K hK hx hy => h.2.2.2 K hK hy hx⟩

theorem Pair.dummy (p : f.Pair 0 x y) (rx : f.Present m s k σ x)
    (ry : f.Present m s k σ y) :
    ∃ t a : ℤ, (f.chart k σ).StampedAt f.time x y t ∧
      (f.chart k σ).level x = a ∧ (f.chart k σ).level y = t-a := by
  obtain ⟨t,a,h,l,r⟩ := p.freeze rx ry
  exact ⟨t,a,h,by simpa using l,r⟩

end UMP.HI.Model.Frame
