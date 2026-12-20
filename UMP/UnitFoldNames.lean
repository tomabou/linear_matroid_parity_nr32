import UMP.WallFiberPhysical
import UMP.UnitPlanner

/-!
# Linear scans for both orders of a compressed axis

The last occurrence fixes enumeration order. The first physical position
determines all lookups. The keys below are instantiated by an ordinal or
an ordinal with two flags, so every right-to-left assignment is to an
individual scalar slot.
-/
namespace UMP.UnitFold
open Shell Shell.Chain Shell.Chain.Probe Shell.Chain.Probe.Sweep Shell.Chain.Probe.Sweep.Fold
open Shell.TreeBasis Shell.TreeTransfer Shell.TreeTransfer.Twins Shell.Beta Shell.HubCut
set_option synthInstance.maxSize 4096

variable {F K J X : Type} {m : ℕ}

section
variable [DecidableEq K]

def first (key : X → K) : List X → K → Option X
  | [] => fun _ => none
  | x::xs => Function.update (first key xs) (key x) (some x)

theorem first_eq (key : X → K) (xs : List X) (k : K) :
    first key xs k = xs.find? (fun x => decide (key x = k)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : k = key x
    · subst k; simp [first]
    · simp [first,e,Ne.symm e,ih]

theorem head_eq [Hashable K] (key : X → K) (xs : List X) (k : K) :
    first key xs k = (Fiber.read (xs.map fun x => (key x,x)) k).head? := by
  induction xs with
  | nil => simp [first,Fiber.read_nil]
  | cons x xs ih =>
    by_cases e : k = key x
    · subst k; simp [first,Fiber.read_cons]
    · simp [first,Fiber.read_cons,e,Ne.symm e,ih]

def keep : List K → (K → Bool) × List K
  | [] => (fun _ => false,[])
  | i::l =>
    let v := keep l
    if v.1 i then v else (Function.update v.1 i true,i::v.2)

theorem keep_eq (l : List K) : (∀ k, (keep l).1 k = true ↔ k ∈ l) ∧ (keep l).2 = l.dedup := by
  induction l with
  | nil => simp [keep]
  | cons u l ih =>
    rw [keep,List.dedup_cons]
    by_cases mem : u ∈ l
    · rw [ite_eq_left ((ih.1 _).mpr mem),ite_eq_left mem]
      refine ⟨fun x => ?_,ih.2⟩
      rw [ih.1,List.mem_cons]
      exact ⟨Or.inr,fun e => e.elim (fun h => h.symm ▸ mem) id⟩
    · rw [ite_eq_right (mt (ih.1 _).mp mem),ite_eq_right mem]
      refine ⟨fun x => ?_,congrArg (u::·) ih.2⟩
      by_cases e : x = u <;> simp [e,ih.1]

def cache (d : K → X) (f : K → X) : List K → K → X
  | [] => d
  | k::ks => Function.update (cache d f ks) k (f k)

theorem cache_mem (d f : K → X) {k : K} {l : List K} (u : k ∈ l) : cache d f l k = f k := by
  induction l with
  | nil => contradiction
  | cons v l ih =>
    by_cases e : k = v
    · subst k; simp [cache]
    rw [cache,Function.update_of_ne e]
    exact ih ((List.mem_cons.mp u).resolve_left e)

variable (key : Position m → K)

def ids : List (Idx key) :=
  let z := (positions m).map key
  (keep z).2.attachWith (fun k => k ∈ names key)
    (by intro k h; unfold names; rw [← (keep_eq z).2]; exact h)

theorem ids_eq : ids key = keys key :=
  List.attachWith_congr (keep_eq _).2

def rep :=
  let d := first key (positions m)
  fun x : Idx key => (d x.val).getD (anchor _)

theorem rep_eq : rep key = Fold.pick key := by
  funext i; simp only [rep,first_eq,Fold.pick]

def address (key : Position m → K) : Idx key → Fin (2*m+2) :=
  num ∘ rep key

theorem address_eq [Hashable K] : address key = physicalID key := by
  rw [address,rep_eq,physicalID,firstCopy_eq]

def groups : Groups (Position m) (Idx key) :=
  ⟨rep key,tag key,by rw [rep_eq]; exact (group key).exactKey⟩

theorem groups_eq : groups key = group key := by simp only [groups,rep_eq];rfl

def load (f : Idx key → List X) := cache (fun _ => []) f (ids key)

theorem load_eq (f : Idx key → List X) : load key f = f := by
  funext i; exact cache_mem _ f (by rw [ids_eq]; exact all_keys _ _)

end

section
variable [DecidableEq K] [DecidableEq F] [Zero F] {R C : Type}

def locate (A : R → C → F) (row : R → K) (col : C → K) (flag vr : R → Bool)
    (vc : C → Bool) (rs : List R) (cs : List C) (es : List (K × K)) :=
  let r := first (fun y => (row y,flag y)) (rs.filter vr)
  let c := first col (cs.filter vc)
  (Fiber.tries es).filterMap (Fiber.probe A r c)

theorem locate_eq [Hashable K] (A : R → C → F) (row : R → K) (col : C → K)
    (flag vr : R → Bool) (vc : C → Bool) (rs : List R) (cs : List C) (es : List (K × K)) :
    locate A row col flag vr vc rs cs es = Fiber.hits A row col flag vr vc rs cs es := by
  have e {T W : Type} [DecidableEq W] [Hashable W] (f : T → W) (p : T → Bool) (l : List T) :
      first f (l.filter p) = Fiber.dictionary f p l :=
    funext fun i => head_eq f _ i
  simp only [locate,e,Fiber.hits]

end
end UMP.UnitFold
