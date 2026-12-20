import UMP.UnitGraphs

/-! # Last occurrences of physical row labels, in input order -/
namespace UMP.UnitWall
open UnitSearch HI.PhaseLink.Reduced.Static

variable {K X Y : Type} [DecidableEq K]

def unique (f : X → K) : List X → Scratch K Bool × List X
  | [] => (empty _ _,[])
  | x::l =>
    let s := unique f l
    if s.1.get (fun _ => false) (f x) then s else
      (s.1.write (f x) true,x::s.2)

theorem unique_spec (f : X → K) (l : List X) :
    (∀ k, (unique f l).1.get (fun _ => false) k = true ↔ k ∈ (unique f l).2.map f) ∧
    (unique f l).2 = Join.distinctBy f l := by
  induction l with
  | nil => simp [unique,empty,Scratch.empty_get,Join.distinctBy]
  | cons x l ih =>
    rw [unique,Join.distinctBy,← ih.2]
    split
    · next m =>
      rw [ite_eq_left ((ih.1 _).mp m)]
      exact ⟨ih.1,rfl⟩
    · next m =>
      rw [ite_eq_right (mt (ih.1 _).mpr m)]
      refine ⟨fun k => ?_,rfl⟩
      rw [Scratch.write_get]
      by_cases e : k = f x <;> simp [e,ih.1]

theorem unique_eq [DecidableEq Y] {f : X → K} {g : X → Y} {l : List X}
    (eq : ∀ u ∈ l, ∀ v ∈ l, f u = f v ↔ g u = g v) :
    (unique f l).2 = Join.distinctBy g l := by
  rw [(unique_spec _ _).2]
  induction l with
  | nil => rfl
  | cons x l ih =>
    have k := ih fun u a v b => eq u (.tail _ a) v (.tail _ b)
    have e : f x ∈ (Join.distinctBy g l).map f ↔ g x ∈ (Join.distinctBy g l).map g := by
      simp only [List.mem_map]
      exact exists_congr fun v => and_congr_right fun mv =>
        eq v (.tail _ ((Join.distinctBy_spec g l).1 _ mv)) x (.head _)
    simp only [Join.distinctBy,k,e]

end UMP.UnitWall
