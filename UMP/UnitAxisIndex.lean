import UMP.UnitFoldStep

/-! # Direct vector cells for bounded ordinal keys with flags -/
namespace UMP.UnitFold.Packed
open Shell Shell.Chain Shell.Chain.Probe Shell.Chain.Probe.Sweep Shell.Chain.Probe.Sweep.Fold
open Shell.TreeBasis Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Beta Shell.HubCut
set_option synthInstance.maxSize 4096
variable {K J X Y F : Type} {m : ℕ}

/-- The key type can be infinite. Only actual writes must fit.
An out-of-range lookup returns the specified default. -/
structure Range (K : Type) where
  width : ℕ
  index : K → ℕ
  inj : Function.Injective index

namespace Range

def bits (a : Range K) : Range (K × Bool) :=
  ⟨2*a.width,fun p => 2*a.index p.1+p.2.toNat,by
    rintro ⟨x,b⟩ ⟨y,c⟩ h
    cases b <;> cases c <;> simp [Bool.toNat] at h ⊢
    all_goals first | omega | exact a.inj (by omega)⟩

def flags (a : Range K) : Range (K × Bool × Bool) :=
  ⟨4*a.width,fun p => 4*a.index p.1+2*p.2.1.toNat+p.2.2.toNat,by
    rintro ⟨x,b,u⟩ ⟨y,c,v⟩ h
    cases b <;> cases c <;> cases u <;> cases v <;> simp [Bool.toNat] at h ⊢
    all_goals first | omega | exact a.inj (by omega)⟩

variable (a : Range K)

def Fits (x : K) := a.index x < a.width

theorem bits_fit {x : K} (f : a.Fits x) (b : Bool) : a.bits.Fits (x,b) := by
  cases b <;> simp [Fits,bits,Bool.toNat] at * <;> omega

theorem flags_fit {x : K} (f : a.Fits x) (b c : Bool) : a.flags.Fits (x,b,c) := by
  cases b <;> cases c <;> simp [Fits,flags,Bool.toNat] at * <;> omega

abbrev Store (X : Type) := Vector X a.width

def blank (z : X) : a.Store X := Vector.ofFn (fun _ => z)

def get (z : X) (t : a.Store X) (x : K) : X :=
  if h : a.index x < a.width then t[a.index x] else z

def set (t : a.Store X) (x : K) (u : X) : a.Store X :=
  if h : a.index x < a.width then t.set (a.index x) u h else t

theorem get_blank (z : X) : a.get z (a.blank z) = fun _ => z := by
  funext x
  simp [get,blank]

theorem get_set [DecidableEq K] (z : X) (t : a.Store X) (x : K) (u : X)
    (f : a.Fits x) :
    a.get z (a.set t x u) = Function.update (a.get z t) x u := by
  funext y
  unfold Fits at f
  simp only [set,dite_eq_left f,Function.update_apply,get]
  by_cases h : y = x
  · subst y; simp [f]
  simp only [h,ite_false]
  split
  · simp [a.inj.eq_iff,Ne.symm h]
  rfl

end Range

end UMP.UnitFold.Packed
