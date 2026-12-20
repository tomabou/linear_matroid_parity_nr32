import UMP.UnitRenameStep

/-! # The complete run uses the same physical order at all levels -/
namespace UMP.UnitBand
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack
set_option synthInstance.maxSize 4096

variable {R R' S S' T T' M M' V V' F : Type}
open UMP.Profile
variable {e : R ≃ R'} {f : S → S'} {g : T → T'} {u : M → M'}
    {q : Engine R S T} {q' : Engine R' S' T'}
    {d : Device R S T M} {d' : Device R' S' T' M'}

def move (e : R ≃ R') (f : S → S') (g : T → T') (u : M → M')
    (z : Run R S T M) : Run R' S' T' M' :=
  ⟨u z.table,registry e f z.state,z.pivots.map (path e g),z.visits⟩

def source (e : R ≃ R') (m : R → Bool) := m ∘ e.symm

variable [DecidableEq R] [DecidableEq R']

theorem same_origin (e : R ≃ R') : Same e id id (source e) origin origin := by
  refine ⟨fun m => ⟨fun i => ?_,fun i j s => ?_⟩,?_,rfl⟩
  · simp [source,origin,start]
  · simp [source,origin,start,initial,reply]
  · intro m i j t
    funext x
    obtain ⟨k,rfl⟩ := e.surjective x
    simp [origin,erase,source]

namespace Same
variable (w : Same e f g u d d')
include w

theorem sweep_eq (l : List (R × R)) (m : M) (s : Registry R S) :
    sweep d' (l.map (twice e)) (u m) (d'.snap (u m)) (registry e f s) =
      move e f g u (sweep d l m (d.snap m) s) := by
  induction l generalizing m s with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨i,j⟩ := z
    simp only [List.map_cons,twice,sweep,opened (w.snap m),reply]
    cases (openPair (d.snap m) i j s).out with
    | none => simp only [Option.map_none,ih,move]
    | some t => simp only [Option.map_some,w.commit,ih,move,List.map_cons,path,twice]

theorem phase_eq (l : List (R × R)) (m : M) :
    phase d' (l.map (twice e)) (u m) = move e f g u (phase d l m) := by
  have first : (id,d'.init) = registry e f (id,d.init) := Prod.ext (color_id e).symm w.init
  rw [phase,phase,first,w.sweep_eq]

end Same
end UMP.UnitBand
