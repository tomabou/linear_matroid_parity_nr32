import UMP.UnitGroupGrow

/-! # Shared pre-update reads and ordered arrival writes in a shrink -/
namespace UMP.UnitSearch.Direct
open UnitClasses
variable {V X F : Type} {m : ℕ}

open HI HI.Config HI.Reverse HI.Reverse.Heads
variable (a : Axis V m) [DecidableEq V] (u : Data V m) (g : Groups V m)


def afterPivot : Option (Step2 V × V) → Data V m
  | none => u
  | some (d,_) => pivot a u d

def retiring : Option (Step2 V × V) → V → Bool
  | none => read a u.dead
  | some (d,_) => fun x => if x = d.g then true else read a u.dead x

theorem retiring_eq (op : Option (Step2 V × V)) :
    retiring a u op = (desk a (afterPivot a u op) g).dead := by
  match op with
  | none => rfl
  | some (d,_) =>
    rw [afterPivot,pivot_eq]
    funext i
    simp only [retiring,Desk.pivot,desk,Function.update_apply]

/-- Read every input of the turn, including the pre-pivot parent and
level. The temporary list contains just one job per arrival. -/
def fromLabels (pathsAt : V → Trail V) (k : ℕ) (x y b : V) (arms : Arms V) (groups : List V)
    (op : Option (Step2 V × V)) (walk : ℕ) : Pending V m :=
  let p := desk a u g
  let ret := retiring a u op
  let l := sorted p.guide ret arms
  let span := (read a u.word x).line.length + (read a u.word y).line.length
  let tasks := jobs pathsAt l.1
  let active := l.1.filter fun z => !ret z
  let q := afterPivot a u op
  let s := applyJobs a q l.1 active tasks
  let h := record a s b k
  ⟨h,op,some (b,groups),walk+l.2+1900+(800+140*span)*l.1.length⟩

def assemble (c : Config V) (k : ℕ) (x y b : V) (arms : Arms V) (groups : List V)
    (op : Option (Step2 V × V)) (walk : ℕ) : Pending V m :=
  fromLabels a u g (paths (desk a u g) c x y arms) k x y b arms groups op walk

theorem assemble_eq (c : Config V) (k : ℕ) (x y b : V) (arms : Arms V) (groups : List V)
    (op : Option (Step2 V × V)) (walk : ℕ) :
    action a g (assemble a u g c k x y b arms groups op walk) =
      UnitSearch.assemble (desk a u g) (desk a (afterPivot a u op) g)
        c k x y b arms groups op walk := by
  have word : (desk a u g).word = read a u.word := rfl
  simp only [action,commit,assemble,fromLabels,UnitSearch.assemble,Desk.install,
    ← retiring_eq,word,← applyJobs_eq,← record_eq,after_eq]
  congr 1
  omega

end UMP.UnitSearch.Direct
