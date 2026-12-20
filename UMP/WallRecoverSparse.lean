import UMP.WallRecoverPhysical

/-! # The signed direction recovered from the actual records has width two

A high grade has at most two physical occurrences. If one of them is a
genuine two-coordinate vector, the other position is forced to be a
private wire, hence invisible. This also handles the central record. -/

namespace UMP.HI.PhaseLink.Reduced.Static.Records.Plan

open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Shell.Chain
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {H : Wall n r N} {prev : Cache n r N F} {xs : List (Pair n r N F)}

private theorem pair_sparse {X W : Type} {h p f : ℕ} {a : X → ℕ} {v : X → W → F}
    [Fintype X] [DecidableEq X] (sh : Probe.Shape a h p f)
    (high : h < f) (cap : f ≤ 2*h+1-p)
    (narrow : ∀ w, Band.Two (v w))
    (reflect : ∀ w, a w = f → ¬Band.Axis (v w) → ∃ q, q ≠ w ∧ a q = f ∧ v q = 0)
    {u x y : X} (M : Matrix X X F) (gx : a x = f) (gy : a y = f) :
    Band.Two (Probe.direction M v u x y) := by
  have small : (Probe.atGrade a f).card ≤ 2 := by
    have bh : 2*h+1-f ≤ h := by omega
    have eq : 2*h+1-(2*h+1-f) = f := by omega
    have e := sh.opp _ bh
    rw [eq,sh.width _ bh] at e
    split_ifs at e <;> omega
  have dead {i j : X} (gi : a i = f) (gj : a j = f) (diff : j ≠ i)
      (wide : ¬Band.Axis (v i)) : v j = 0 := by
    obtain ⟨q,nq,gq,zero⟩ := reflect i gi wide
    have one : ((Probe.atGrade a f).erase i).card ≤ 1 := by
      rw [card_erase_of_mem (Probe.mem_grade.mpr gi)]
      omega
    have eq := card_le_one_iff.mp one (mem_erase.mpr ⟨diff,Probe.mem_grade.mpr gj⟩)
      (mem_erase.mpr ⟨nq,Probe.mem_grade.mpr gq⟩)
    rwa [eq]
  have target : ∃ i j, ∀ w, v x w ≠ 0 ∨ v y w ≠ 0 → w = i ∨ w = j := by
    by_cases eq : x = y
    · subst y
      obtain ⟨i,j,z⟩ := narrow x
      exact ⟨i,j,fun w m => z w (m.elim id id)⟩
    by_cases ax : Band.Axis (v x)
    · by_cases ay : Band.Axis (v y)
      · obtain ⟨i,l⟩ := ax
        obtain ⟨j,r⟩ := ay
        exact ⟨i,j,fun w m => m.imp (l w) (r w)⟩
      · obtain ⟨i,j,z⟩ := narrow y
        rw [dead gy gx eq ay]
        exact ⟨i,j,fun w m => z w (m.resolve_left (by simp))⟩
    · obtain ⟨i,j,z⟩ := narrow x
      rw [dead gx gy (Ne.symm eq) ax]
      exact ⟨i,j,fun w m => z w (m.resolve_right (by simp))⟩
  obtain ⟨i,j,cover⟩ := target
  refine ⟨i,j,fun w nz => cover w ?_⟩
  by_contra! zero
  exact nz (by simp [Probe.direction,zero.1,zero.2])

variable [DecidableEq F] {x y : Node n r N} {T : Stored.Packed F s Z}
    {ds : List (Step2 (Node n r N))} {fuel : ℕ}

theorem recovered_sparse (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev) (pre : Prefixes xs)
    (cap : k ≤ limit s Z t j H)
    (sh : Probe.Shape (recoveryGrade s Z t j H k xs) (t.tick H) (beginAt s Z t j H)
      (beginAt s Z t j H+k))
    {M : Matrix (Probe.Position xs.length) (Probe.Position xs.length) F}
    {z : Node n r N ⊕ Node n r N → F}
    (path : Probe.Recovered M (recoveryGrade s Z t j H k xs) Probe.swap
        (Probe.anchor _) (Probe.test _) (t.tick H) (beginAt s Z t j H)
        (beginAt s Z t j H+k) (recoveryVector s Z t j H k xs) z) :
    Band.Two z := by
  have c := scheduleLog_contacts h good bound hit
  have L := recovery_layout h good bound hit mh valid onTable cap
  have one := recovery_two (k := k) c mh valid onTable
  unfold Probe.Recovered at path
  split at path
  · obtain ⟨u,_,_,rfl⟩ := path
    exact one u
  · obtain ⟨u,i,l,_,_,_,gi,gl,_,rfl⟩ := path
    have high : t.tick H < beginAt s Z t j H + k := by omega
    exact pair_sparse sh high L.cap one
      (fun _ => recovery_private h good bound hit mh valid onTable pre high) M gi gl

end UMP.HI.PhaseLink.Reduced.Static.Records.Plan
