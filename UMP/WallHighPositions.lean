import UMP.WallVisibleCover

/-! # Physical representatives of the visible vertices at a positive grade

The owner is determined by the record name alone. Its representative is
taken from the same band, even if the full table contains several copies.
Neither search consults the probe functional. -/

namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {j : ℕ} {H : Wall n r N} {prev : Cache n r N F} {i : ℕ}

private theorem found {α : Type} (L : List α) (p : α → Prop) [DecidablePred p]
    (fallback : α) (x : α) (mem : x ∈ L) (ok : p x) :
    p ((L.find? (fun y => decide (p y))).getD fallback) := by
  cases e : L.find? (fun y => decide (p y)) with
  | none => exact (List.find?_eq_none.mp e x mem (decide_eq_true ok)).elim
  | some _ =>
    have hit := List.find?_some e
    exact of_decide_eq_true hit

section
variable (s Z t j H prev i)

abbrev highEnds := Visible.bucket s Z t j H prev (limit s Z t j H) i

def projectPos (x : Visible.Pos (table s Z t j H prev)) :
    Visible.Vertex prev (highEnds s Z t j H prev i) :=
  let E := highEnds s Z t j H prev i
  let target := Visible.ofPos (table s Z t j H prev) x
  ((List.finRange (Visible.size prev E)).find?
    (fun u => decide (Visible.key prev E u = target))).getD (Visible.helper prev E)

def repPos (u : Visible.Vertex prev (highEnds s Z t j H prev i)) :
    Visible.Pos (table s Z t j H prev) :=
  let xs := table s Z t j H prev
  let target := Visible.key prev (highEnds s Z t j H prev i) u
  ((Probe.positions xs.length).find? (fun x => decide
    (Visible.ofPos xs x = target ∧
      recoveryGrade s Z t j H (i+1) xs x = beginAt s Z t j H + (i+1)))).getD (.inr (.inr false))

end

theorem graded_not_helper {xs : List (Records.Pair n r N F)} {x : Visible.Pos xs}
    (grade : recoveryGrade s Z t j H (i+1) xs x = beginAt s Z t j H + (i+1)) :
    Visible.ofPos xs x ≠ .helper := by
  obtain ⟨a,_,_,lab,_⟩ := Visible.pos_end grade
  rw [← lab]
  exact Visible.label_ne_helper a

variable [DecidableEq F] {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {v₁ v₂ : Node n r N}

theorem projectPos_spec (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j v₁ v₂)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (hi : i < limit s Z t j H) {x : Visible.Pos (table s Z t j H prev)}
    (grade : recoveryGrade s Z t j H (i+1) (table s Z t j H prev) x = beginAt s Z t j H + (i+1)) :
    Visible.key prev (highEnds s Z t j H prev i) (projectPos s Z t j H prev i x) =
        Visible.ofPos (table s Z t j H prev) x ∧
      Visible.image s Z t j H prev (highEnds s Z t j H prev i) (projectPos s Z t j H prev i x) =
        recoveryVector s Z t j H (i+1) (table s Z t j H prev) x := by
  obtain ⟨u,⟨eq,_⟩,_⟩ := Visible.cover h good bound hit cut valid hi (fun _ m => m) grade
  let E := highEnds s Z t j H prev i
  have key := found (List.finRange (Visible.size prev E))
    (fun v => Visible.key prev E v = Visible.ofPos (table s Z t j H prev) x)
    (Visible.helper prev E) u (List.mem_finRange u) eq
  exact ⟨key,Visible.image_ofPos h good bound hit cut valid (fun _ m => m) grade key⟩

theorem repPos_spec (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j v₁ v₂)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (hi : i < limit s Z t j H) {x : Visible.Pos (table s Z t j H prev)}
    (grade : recoveryGrade s Z t j H (i+1) (table s Z t j H prev) x = beginAt s Z t j H + (i+1)) :
    Visible.ofPos (table s Z t j H prev)
        (repPos s Z t j H prev i (projectPos s Z t j H prev i x)) =
          Visible.ofPos (table s Z t j H prev) x ∧
      recoveryGrade s Z t j H (i+1) (table s Z t j H prev)
        (repPos s Z t j H prev i (projectPos s Z t j H prev i x)) =
          beginAt s Z t j H + (i+1) := by
  let xs := table s Z t j H prev
  let u := projectPos s Z t j H prev i x
  have key := (projectPos_spec h good bound hit cut valid hi grade).1
  have mem : x ∈ Probe.positions xs.length := by
    rcases x with (a | a | (_|_)) <;> simp [Probe.positions,Probe.anchor,Probe.test,xs]
  have sel := found (Probe.positions xs.length)
    (fun y => Visible.ofPos xs y = Visible.key prev (highEnds s Z t j H prev i) u ∧
      recoveryGrade s Z t j H (i+1) xs y = beginAt s Z t j H + (i+1))
    (.inr (.inr false)) x mem ⟨key.symm,grade⟩
  exact ⟨sel.1.trans key,sel.2⟩

end UMP.HI.PhaseLink.Reduced.Static.Join
