import UMP.UnitVectorQuery

/-! # Carry the top-level class vector through every query -/
namespace UMP.UnitBand.Direct
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower ScanCost
set_option synthInstance.maxSize 4096
variable {F X U J S T M W W' R : Type} {a b : ℕ}

variable (k : Kit (Fin a) S T M)

def drive : List (Fin a × Fin a) → M → (Fin a → Bool) → Ask (Fin a) S T →
    Register a S → Run (Fin a) S T M × ℕ × ℕ
  | [],m,_,_,s => (⟨m,reveal s,[],0⟩,1,0)
  | (i,j)::qs,m,on,query,s =>
    let b := load on query i j s
    match b.1.out with
    | none =>
      let u := drive qs m on query b.1.state
      ({u.1 with visits := b.1.visits + u.1.visits},b.2+5+u.2.1,u.2.2)
    | some t =>
      let z := k.advance m i j t
      let u := drive qs z.1 (k.live z.1) (k.ask z.1) b.1.state
      ({u.1 with pivots := ((i,j),t)::u.1.pivots,visits := b.1.visits+u.1.visits},
        b.2+8+z.2.1+u.2.1,z.2.2+u.2.2)

theorem drive_eq (qs : List (Fin a × Fin a)) (m : M) (on : Fin a → Bool)
    (q : Ask (Fin a) S T) (s : Register a S) :
    drive k qs m on q s = k.proceed qs m on q (reveal s) := by
  induction qs generalizing m on q s with
  | nil => rfl
  | cons p qs ih =>
    obtain ⟨i,j⟩ := p
    simp only [drive,Kit.proceed,← load_eq,respond,ih]
    cases (load on q i j s).1.out <;> rfl

def begin (qs : List (Fin a × Fin a)) (m : M) (s : S) :=
  drive k qs m (k.live m) (k.ask m) (Vector.ofFn id,s)

theorem begin_eq (qs : List (Fin a × Fin a)) (m : M) (s : S) :
    begin k qs m s = k.walk qs m (id,s) := by
  have e : (Vector.ofFn (id : Fin a → Fin a)).get = id := by funext i; simp
  rw [begin,drive_eq,reveal,e]
  rfl

end UMP.UnitBand.Direct
