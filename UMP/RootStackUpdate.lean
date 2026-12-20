import UMP.RootStack

/-!
# Committing a successful stack

Only the completed answer triggers an update. A device combines a numerical
snapshot with a way of committing a path. The model is constructed from the
source and steps. Its ghost directions are never evaluated by the device.
-/

namespace UMP.Root.UnitStep.Stack
open UMP.Profile Cursor

variable {F K R S T X J M : Type} [Field F] [Field K]

structure Device (R S T M : Type) where
  snap : M → Engine R S T
  commit : M → R → R → T → M
  init : S

def origin [DecidableEq X] : Device X Unit Unit (X → Bool) where
  snap := start
  commit a e f _ := erase a e f
  init := ()

abbrev Panel (J R F M : Type) := (J → R → F) × M

/-- Cache the two pivot columns once and the two pivot coordinates once
per updated column. The table may be read on arbitrary row orders. -/
def correct [DecidableEq R] (xs : List R) (A : J → R → F) (i j : J) (e f : R) :
    J → R → F :=
  let c := cache xs (A i)
  let d := cache xs (A j)
  let δ := minor2 c d e f
  fun v =>
    let z := A v
    let l := z e
    let u := z f
    fun x => z x - (minor2 c d x f / δ) * l - (minor2 c d e x / δ) * u

theorem correct_eq [DecidableEq R] (xs : List R) (A : J → R → F) (i j : J) (e f : R) :
    correct xs A i j e f = fun v => eliminate2 (A i) (A j) e f (A v) := by
  simp only [correct,cache_eq]
  rfl

def Device.rise [Fintype R] [DecidableEq R] [DecidableEq F]
    (d : Device R S T M) (xs : List R) :
    Device J (Registry R S) (Path R T) (Panel J R F M) where
  snap m := (d.snap m.2).step xs m.1
  commit m i j t :=
    (correct xs m.1 i j t.1.1 t.1.2,d.commit m.2 t.1.1 t.1.2 t.2)
  init := (id,d.init)

variable [DecidableEq X]

/-- Runs on changed snapshots can be priced against the same potential. -/
structure Model (σ : F →+* K) (d : Device R S T M)
    (r : M → R → X → K) (ok : M → S → Prop)
    (chain : M → R → R → T → Prop) (trace : M → R → R → T → S → Prop) : Prop where
  correct : ∀ m, Exact (d.snap m) (r m) (ok m) (chain m) (trace m)
  fresh : ∀ m, ok m d.init
  price : ∀ m n, (d.snap m).cap = (d.snap n).cap ∧
    (d.snap m).toll = (d.snap n).toll ∧ (d.snap m).bank = (d.snap n).bank
  next : ∀ m i j t s, ok m s → chain m i j t →
    Round F X σ (r m) (r (d.commit m i j t)) i j ∧ ok (d.commit m i j t) s

theorem origin_model (F X : Type) [Field F] [DecidableEq X] :
    Model (RingHom.id F) (origin (X := X)) (source F) (fun _ _ => True)
      Base (fun _ _ _ _ _ => True) := by
  refine ⟨start_exact F,fun _ => trivial,fun _ _ => ⟨rfl,rfl,rfl⟩,?_⟩
  rintro a i j t s _ ⟨hi,hj,ne⟩
  exact ⟨.start hi hj ne,trivial⟩

variable {σ : F →+* K} {d : Device R S T M}
    {r : M → R → X → K} {ok : M → S → Prop}
    {chain : M → R → R → T → Prop} {trace : M → R → R → T → S → Prop}

variable [Fintype R] [DecidableEq R] [DecidableEq F]

theorem Model.rise (h : Model σ d r ok chain trace) (J : Type)
    (xs : List R) (covers : ∀ i, i ∈ xs) :
    Model ((asGeneric R K).comp (MvPolynomial.C.comp σ)) (d.rise (J := J) xs)
      (fun m i => pass (r m.2) (σ ∘ m.1 i))
      (fun m => Valid (r m.2) (ok m.2))
      (fun m => Chain m.1 (chain m.2))
      (fun m => Trace (xs.filter (d.snap m.2).active) m.1 (trace m.2)) := by
  constructor
  · intro m
    exact (h.correct _).step σ xs covers _
  · intro m
    exact Valid.fresh _ (h.fresh _)
  · intro m n
    obtain ⟨c,t,b⟩ := h.price m.2 n.2
    simp only [Device.rise,Engine.step,c,t,b,and_self]
  · rintro ⟨A,m⟩ i j ⟨⟨e,f⟩,p⟩ ⟨color,s⟩ ⟨sound,valid⟩ ⟨cross,path⟩
    obtain ⟨run,next⟩ := h.next m e f p s valid path
    let pivot : Pivot R F := ⟨e,f,A i,A j,cross⟩
    simp only [Device.rise,correct_eq]
    exact ⟨.rise A i j pivot rfl rfl run,run.valid.sound sound,next⟩

/-- Any old zero prefix, including the one stopping on a hit, survives
the update performed by the actual comparator. No hypothetical oracle
answer or pre-merge color order is used. -/
theorem Model.keep_gap (h : Model σ d r ok chain trace)
    (xs : List R) (covers : ∀ i, i ∈ xs)
    (m : Panel J R F M) (i j : J) (s : Registry R S) (valid : Valid (r m.2) (ok m.2) s)
    (p : Path R T) (hit : (((d.rise xs).snap m).ask i j s).out = some p)
    (v : J) (rest : List R) (gap : Gap xs rest (masked (d.snap m.2).active (m.1 v))) :
    let n := (d.rise xs).commit m i j p
    Gap xs rest (masked (d.snap n.2).active (n.1 v)) := by
  obtain ⟨good,_,yes,_⟩ := ((h.correct m.2).step σ xs covers m.1).run i j s valid
  obtain ⟨⟨cross,path⟩,ord,_⟩ := yes p hit
  obtain ⟨run,_⟩ := h.next m.2 p.1.1 p.1.2 p.2 _ good.2 path
  let pivot : Pivot R F := ⟨p.1.1,p.1.2,m.1 i,m.1 j,cross⟩
  let n := d.commit m.2 p.1.1 p.1.2 p.2
  have keep (e : R) := ((h.correct n).screen e).mp
  have old := (h.correct m.2).screen
  have use := run.valid
  have gd : Good R xs (.pivot (m.1 i) (m.1 j) p.1.1 p.1.2 (d.snap n).active) := by
    refine ⟨_,_,ord,?_⟩
    intro e he
    have live := keep e he
    exact ⟨(old _).mpr (use.live _ live),
      fun eq => (independent_iff _ _).mp (use.left e live) (good.1 _ _ eq),
      fun eq => (independent_iff _ _).mp (use.right e live) (good.1 _ _ eq)⟩
  simp only [Device.rise,correct_eq]
  exact (Progress.mask_update (p := pivot) use old keep (m.1 v)) ▸ gap.pivot gd

end UMP.Root.UnitStep.Stack
