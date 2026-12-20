import UMP.RootSweepPass

/-!
# Failure journals on every level, including failed recursive calls

These are proof observers, never retained by the numerical program.
Each level keeps its failed asks in reverse chronological order. A
skipped target and a successful ask do not perform a class union.
Every actual union appears in the journal. Replaying it recovers the
persistent registry even after a later commit.
-/

namespace UMP.Root.UnitStep.Stack.Failures

open Cursor

variable {R S T M J F E : Type} [Field F]

abbrev Log (R E : Type) := List (R × R) × E

def record (q : Engine R E T) : Engine R (Log R E) T where
  active := q.active
  ask i j s :=
    let b := q.ask i j s.2
    ⟨(if b.out.isSome then s.1 else (i,j)::s.1,b.state),b.out,b.visits⟩
  cap := q.cap
  toll := q.toll
  bank s := q.bank s.2

variable (π : E → S) (ok : E → Prop)

def Agrees (v : Answer E T) (u : Answer S T) : Prop :=
  π v.state = u.state ∧ ok v.state ∧ v.out = u.out ∧ v.visits = u.visits

def Tracks (q : Engine R S T) (q' : Engine R (Log R E) T) : Prop :=
  q'.active = q.active ∧ ∀ i j s, ok s.2 →
    let b := q'.ask i j s
    Agrees (π ∘ Prod.snd) (ok ∘ Prod.snd) b (q.ask i j (π s.2)) ∧
      b.state.1 = if b.out.isSome then s.1 else (i,j)::s.1

theorem tracks_record {q : Engine R S T} {q' : Engine R E T}
    (active : q'.active = q.active)
    (run : ∀ i j e, ok e → Agrees π ok (q'.ask i j e) (q.ask i j (π e))) :
    Tracks π ok q (record q') :=
  ⟨active,fun i j _ good => ⟨run i j _ good,rfl⟩⟩

def eraseLog (s : Registry R (Log R E)) : Registry R S := (s.1,π s.2.2)

variable [DecidableEq R]

def replay : List (R × R) → R → R
  | [] => id
  | (i,j)::l => combine (replay l) i j

def ValidLog (s : Registry R (Log R E)) : Prop :=
  ok s.2.2 ∧ s.1 = replay s.2.1

variable {π ok} {q : Engine R S T} {q' : Engine R (Log R E) T}

section
variable [DecidableEq F]

theorem Tracks.climbing (tr : Tracks π ok q q') (c d : R → F) (a : R) (g : Option R)
    (fuel : ℕ) (color : R → R) (e : Log R E) (tail : List R)
    (good : ok e.2) (cls : color = replay e.1) :
    Agrees (eraseLog π) (ValidLog ok) (climb q' c d a g fuel color e tail)
      (climb q c d a g fuel color (π e.2) tail) := by
  induction fuel generalizing color e tail with
  | zero => exact ⟨rfl,⟨good,cls⟩,rfl,rfl⟩
  | succ fuel ih =>
    rw [climb,climb]
    dsimp only
    split
    · exact ⟨rfl,⟨good,cls⟩,rfl,rfl⟩
    · rename_i i j h
      obtain ⟨⟨state,valid,out,visits⟩,changes⟩ := tr.2 i j e good
      dsimp only [Function.comp_apply] at state valid
      rw [← out,← state,← visits]
      cases eq : (q'.ask i j e).out with
      | none =>
        have fresh : combine color i j = replay (q'.ask i j e).state.1 := by
          simp [changes,eq,replay,cls]
        have subrun := ih _ _ (seek (beta c d a color) tail).rest valid fresh
        dsimp only
        exact ⟨subrun.1,subrun.2.1,subrun.2.2.1,congrArg (_ + ·) subrun.2.2.2⟩
      | some t =>
        have keep : color = replay (q'.ask i j e).state.1 := by simp [changes,eq,cls]
        exact ⟨rfl,⟨valid,keep⟩,rfl,rfl⟩

variable [Fintype R]

theorem Tracks.comparing (tr : Tracks π ok q q') (xs : List R) (c d : R → F)
    (s : Registry R (Log R E)) (good : ValidLog ok s) :
    Agrees (eraseLog π) (ValidLog ok) (compare q' xs c d s)
      (compare q xs c d (eraseLog π s)) := by
  unfold compare
  rw [tr.1]
  dsimp only [eraseLog]
  split
  · exact ⟨rfl,good,rfl,rfl⟩
  · rename_i a ha
    have subrun := tr.climbing c d a
      (seek (fun i => decide (Cross c d a i)) (xs.filter q.active)).rest.head?
      (Fintype.card R + 1) s.1 s.2 (xs.filter q.active) good.1 good.2
    exact ⟨subrun.1,subrun.2.1,subrun.2.2.1,congrArg (_ + ·) subrun.2.2.2⟩

theorem Tracks.up (tr : Tracks π ok q q') (xs : List R) (A : J → R → F) :
    Tracks (eraseLog π) (ValidLog ok) (q.step xs A) (record (q'.step xs A)) := by
  apply tracks_record
  · simp only [Engine.step,tr.1]
  · exact fun _ _ _ good => tr.comparing xs _ _ _ good

end

theorem Tracks.opened (tr : Tracks π ok q q') (i j : R)
    (s : Registry R (Log R E)) (good : ValidLog ok s) :
    Agrees (eraseLog π) (ValidLog ok) (openPair q' i j s)
      (openPair q i j (eraseLog π s)) := by
  unfold eraseLog openPair
  rw [tr.1]
  dsimp only
  by_cases live : q.active i = true ∧ q.active j = true ∧ s.1 i ≠ s.1 j
  · rw [ite_eq_left live,ite_eq_left live]
    obtain ⟨⟨state,valid,out,visits⟩,changes⟩ := tr.2 i j s.2 good.1
    dsimp only [Function.comp_apply] at state valid
    rw [← out,← state,← visits]
    cases eq : (q'.ask i j s.2).out with
    | none =>
      exact ⟨rfl,⟨valid,by simp [changes,eq,replay,good.2]⟩,rfl,rfl⟩
    | some t =>
      exact ⟨rfl,⟨valid,by simp [changes,eq,good.2]⟩,rfl,rfl⟩
  · rw [ite_eq_right live,ite_eq_right live]
    exact ⟨rfl,good,rfl,rfl⟩

end UMP.Root.UnitStep.Stack.Failures

namespace UMP.Root.UnitStep.Stack
namespace Failures

variable {R S T M J F : Type} [Field F]

structure Watch (d : Device R S T M) where
  E : Type
  π : E → S
  ok : E → Prop
  snap : M → Engine R (Log R E) T
  init : E
  fresh : ok init
  init_eq : π init = d.init
  tracks : ∀ m, Tracks π ok (d.snap m) (snap m)

namespace Watch

variable {d : Device R S T M}

def device (w : Watch d) : Device R (Log R w.E) T M where
  snap := w.snap
  commit := d.commit
  init := ([],w.init)

def source (d : Device R S T M) : Watch d where
  E := S
  π := id
  ok _ := True
  snap m := record (d.snap m)
  init := d.init
  fresh := trivial
  init_eq := rfl
  tracks _ := tracks_record _ _ rfl (fun _ _ _ _ => ⟨rfl,trivial,rfl,rfl⟩)

def staged (w : Watch d) (g : Stage d) : Watch g.device where
  E := w.E
  π := w.π
  ok := w.ok
  snap m := w.snap (g.get m)
  init := w.init
  fresh := w.fresh
  init_eq := w.init_eq
  tracks m := w.tracks (g.get m)

variable [DecidableEq R]

def add [Fintype R] [DecidableEq F] (w : Watch d) (xs : List R) :
    Watch (d.rise (F := F) (J := J) xs) where
  E := Registry R (Log R w.E)
  π := eraseLog w.π
  ok := ValidLog w.ok
  snap m := record ((w.snap m.2).step xs m.1)
  init := (id,[],w.init)
  fresh := ⟨w.fresh,rfl⟩
  init_eq := by simp [eraseLog,w.init_eq,Device.rise]
  tracks m := (w.tracks m.2).up xs m.1

def project (w : Watch d) (v : Run R (Log R w.E) T M) : Run R S T M :=
  ⟨v.table,eraseLog w.π v.state,v.pivots,v.visits⟩

theorem sweep_spec (w : Watch d) (qs : List (R × R)) (m : M)
    (s : Registry R (Log R w.E)) (good : ValidLog w.ok s) :
    let z := sweep w.device qs m (w.snap m) s
    w.project z = sweep d qs m (d.snap m) (eraseLog w.π s) ∧ ValidLog w.ok z.state := by
  induction qs generalizing m s with
  | nil => exact ⟨rfl,good⟩
  | cons pair qs ih =>
    obtain ⟨i,j⟩ := pair
    obtain ⟨state,valid,out,visits⟩ := (w.tracks m).opened i j s good
    rw [sweep,sweep]
    dsimp only
    rw [← out,← visits,← state]
    cases (openPair (w.snap m) i j s).out with
    | none =>
      dsimp only
      rw [← (ih m _ valid).1]
      exact ⟨rfl,(ih m _ valid).2⟩
    | some t =>
      dsimp only
      rw [← (ih (d.commit m i j t) _ valid).1]
      exact ⟨rfl,(ih (d.commit m i j t) _ valid).2⟩

theorem phase_spec (w : Watch d) (qs : List (R × R)) (m : M) :
    let z := phase w.device qs m
    w.project z = phase d qs m ∧ ValidLog w.ok z.state := by
  have h := w.sweep_spec qs m (id,[],w.init) ⟨w.fresh,rfl⟩
  rw [show eraseLog w.π (id,([] : List (R × R)),w.init) = (id,d.init) from
    Prod.ext rfl w.init_eq] at h
  exact h

end Watch
end Failures

namespace Tower
open Failures

variable (F : Type) [Field F] [DecidableEq F] {U : Type} (B : ℕ → Type)
    [∀ j, DecidableEq (B j)] [∀ j, Fintype (B j)]
    (x : ∀ j, B j → U) (y : ∀ j, B (j+1) → U) (order : ∀ j, List (B j))

def watch : (k : ℕ) → Watch (build F B x y order k).d
  | 0 => Watch.source _
  | k+1 => (watch k).add (order k)

variable {F} in
theorem watch_tiled {q h : ℕ} (seed : Rect.Seed F q h) (hq : 2 ≤ q)
    (k : ℕ) (covers : ∀ j, j ≤ k → ∀ u, u ∈ order j)
    (qs : List (B k × B k)) (m : (build F B x y order k).M) :
    let g := staged F B x y order k
    let w := (watch F B x y order k).staged g
    let z := phase w.device qs (g.pack m)
    w.project z = phase (tiled seed hq B x y order k) qs (g.pack m) ∧
      ValidLog w.ok z.state := by
  rw [tiled_eq _ _ _ _ _ _ _ covers]
  exact Watch.phase_spec _ _ _

end Tower
end UMP.Root.UnitStep.Stack
