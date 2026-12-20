import UMP.HIPlainZone

/-! # Direct gain recovery for every hit before the first auxiliary insertion -/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

open Peel

theorem plain_rest (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) (zero : t.used = 0) :
    let v := project s t x y
    let R := required t s v
    let C := incoming t s v
    let U := R ∪ (liveRoots t).image (unitRow n N)
    rest (fun x y => t.A y x) C R = ∅ ∧ rest t.A U C = ∅ := by
  intro v R C U
  have a := (plain_data hs bound hit zero).1
  obtain ⟨rows,cols,all⟩ := plain_zone hs bound hit zero
  constructor
  · obtain ⟨sub,closed,_⟩ := rest_spec (fun x y => t.A y x) C R
    apply a.empty (fun z hz => (rows z (sub hz)).1)
    intro z hz u m e
    have nz := (a.core.bi.row (rows z (sub hz)).2).mp e.symm
    have cu : u ∈ C := (cols _).mpr ⟨m,(a.core.bi _ _ nz).2⟩
    obtain ⟨w,mem,ne,edge⟩ := closed z hz u cu nz
    exact ⟨w,mem,ne,.inr edge⟩
  · obtain ⟨sub,closed,_⟩ := rest_spec t.A U C
    apply a.empty (fun z hz => ((cols z).mp (sub hz)).1)
    intro z hz u m e
    have nz := (a.core.bi.col ((cols z).mp (sub hz)).2).mp e.symm
    have ru : u ∈ U := all u m (a.core.bi _ _ nz).1
    obtain ⟨w,mem,ne,edge⟩ := closed z hz u ru nz
    exact ⟨w,mem,ne,.inl edge⟩

theorem plain_test (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) (zero : t.used = 0) :
    localTest s t (project s t x y) = (true,0) := by
  obtain ⟨a,b⟩ := plain_rest hs bound hit zero
  simp [localTest,Peel.solve,a,b]

theorem plain_shortest (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) (zero : t.used = 0) :
    Shortest A s (project s t x y) :=
  local_shortest hs bound hit (by rw [plain_test hs bound hit zero])

/-- Applied only to the projection of the current contact. -/
def accept (s : UMP.Selection n) (t : State (Vertex n r (N+1)) F)
    (v : UMP.Selection n) :=
  if t.used = 0 then true else (localTest s t v).1

theorem accept_eq (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let v := s ∆ UMP.Reserve.names (t.path x ++ t.path y)
    accept s t v = rankTest A v := by
  intro v
  rw [← local_eq hs bound hit,accept]
  split
  · next zero => exact (congrArg Prod.fst (plain_test hs bound hit zero)).symm
  · rfl

theorem accept_shortest (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y)
    (ok : accept s t (project s t x y) = true) :
    Shortest A s (project s t x y) :=
  hit_shortest hs bound hit ((hit_check hs bound hit).trans ((accept_eq hs bound hit).symm.trans ok))

end UMP.HI.Reverse
