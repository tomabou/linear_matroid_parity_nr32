import UMP.WallFiberIndex

/-! # Lifting a port stream to a compressed transfer

One lookup for each column port and one for each (row port, live bit)
suffice. The sole hypothesis on the stream is coverage of every nonzero.
False positives are tested and duplicate descriptors are allowed.
-/
namespace UMP.Shell.Chain.Probe.Fiber

section
variable {K X : Type} [DecidableEq K] [Hashable K]
    (key : X → K) (ok : X → Bool) (xs : List X)

def dictionary :=
  let f := read ((xs.filter ok).map fun x => (key x,x))
  fun k => (f k).head?

theorem dictionary_get (all : ∀ x, x ∈ xs)
    (inj : ∀ x z, ok x = true → ok z = true → key x = key z → x = z)
    (x : X) (q : ok x = true) : dictionary key ok xs (key x) = some x := by
  let ys := (xs.filter ok).map fun x => (key x,x)
  have hit : x ∈ read ys (key x) := (read_mem _ _ _).mpr
    (List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨all x,q⟩,rfl⟩)
  change (read ys (key x)).head? = some x
  cases e : read ys (key x) with
  | nil => simp [e] at hit
  | cons z zs =>
    obtain ⟨u,mu,eq⟩ := List.mem_map.mp
      ((read_mem ys (key x) z).mp (by rw [e]; simp))
    have same := inj u x (List.mem_filter.mp mu).2 q (congrArg Prod.fst eq)
    have uz : u = z := congrArg Prod.snd eq
    exact congrArg some (uz.symm.trans same)
end

section
variable {K : Type} [DecidableEq K] [Hashable K]

def unique (xs : List K) := (Std.HashMap.ofList (xs.map fun x => (x,()))).keys

theorem unique_length (xs : List K) : (unique xs).length ≤ xs.length := by
  rw [unique,Std.HashMap.length_keys]
  exact Std.HashMap.size_ofList_le.trans (List.length_map _).le

theorem unique_nodup (xs : List K) : (unique xs).Nodup := Std.HashMap.nodup_keys

theorem unique_mem (xs : List K) (x : K) : x ∈ unique xs ↔ x ∈ xs := by
  simp [unique,Std.HashMap.mem_keys,Std.HashMap.mem_ofList,Function.comp_def]
end

variable {R C W F : Type} [Zero F] [DecidableEq F]

def probe (A : R → C → F) (row : W × Bool → Option R) (col : W → Option C)
    (z : (W × W) × Bool) : Option (R × C) :=
  match row (z.1.1,z.2), col z.1.2 with
  | some y,some x => if A y x ≠ 0 then some (y,x) else none
  | _,_ => none

theorem probe_nz (A : R → C → F) (row : W × Bool → Option R) (col : W → Option C)
    (z : (W × W) × Bool) {y : R} {x : C} (ok : probe A row col z = some (y,x)) :
    A y x ≠ 0 := by
  unfold probe at ok
  split at ok
  · split at ok
    · cases ok
      assumption
    · contradiction
  · contradiction

def tries (es : List (W × W)) :=
  es.flatMap fun z => [(z,false),(z,true)]

theorem tries_length (es : List (W × W)) : (tries es).length = 2*es.length := by
  simp [tries,List.length_flatMap,List.map_const',List.sum_replicate,smul_eq_mul,
    Nat.mul_comm]

variable [DecidableEq R] [DecidableEq C] [DecidableEq W] [Hashable R] [Hashable C]
    [Hashable W] (A : R → C → F) (row : R → W) (col : C → W) (flag vr : R → Bool)
    (vc : C → Bool) (rs : List R) (cs : List C) (es : List (W × W))

def hits :=
  let r := dictionary (fun y => (row y,flag y)) vr rs
  let c := dictionary col vc cs
  (tries es).filterMap (probe A r c)

omit [Hashable R] [Hashable C] [DecidableEq R] [DecidableEq C] in
theorem hits_le : (hits A row col flag vr vc rs cs es).length ≤ 2*es.length :=
  (List.length_filterMap_le _ _).trans (tries_length es).le

omit [Hashable R] [Hashable C] [DecidableEq R] [DecidableEq C] in
theorem hits_mem (ar : ∀ y, y ∈ rs) (ac : ∀ x, x ∈ cs)
    (ir : ∀ y z, vr y = true → vr z = true → row y = row z → flag y = flag z → y = z)
    (ic : ∀ x z, vc x = true → vc z = true → col x = col z → x = z)
    (cov : ∀ y x, A y x ≠ 0 → vr y = true ∧ vc x = true ∧ (row y,col x) ∈ es)
    (y : R) (x : C) : (y,x) ∈ hits A row col flag vr vc rs cs es ↔ A y x ≠ 0 := by
  unfold hits
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨z,_,pass⟩
    exact probe_nz _ _ _ z pass
  · intro nz
    obtain ⟨ry,cx,mem⟩ := cov _ _ nz
    refine ⟨((row y,col x),flag y),?_,?_⟩
    · refine List.mem_flatMap.mpr ⟨_,mem,?_⟩
      cases flag y <;> simp
    · have r := dictionary_get (fun u => (row u,flag u)) vr rs ar
        (fun a b ua ub eq => ir a b ua ub (congrArg Prod.fst eq) (congrArg Prod.snd eq)) y ry
      simp only [probe,r,dictionary_get col vc cs ac ic x cx,ite_eq_left nz]

end UMP.Shell.Chain.Probe.Fiber
