import UMP.ShellBandProbeShape

/-! # Forward reachability and backward chains of nonzero two-row minors

The positions are physical. No intermediate visibility test is imposed.
In the high case the two coefficients of the probe minor have exactly
the same reachable predecessor.
-/
namespace UMP.Shell.Chain.Probe
open Finset Matrix

variable {X F : Type*} [Field F] {h p f : ℕ} {a : X → ℕ}
    {sw : X → X} {r t : X} {M : Matrix X X F}

/-- The involution exchanges a record's two occurrences and fixes
the anchor and the test. -/
structure Layout (a : X → ℕ) (sw : X → X) (r t : X) (h p f : ℕ) : Prop where
  ph : p ≤ h
  cap : f ≤ 2*h+1-p
  anchor : a r = p
  probe : a t = 2*h+1-f
  diff : r ≠ t
  back : Function.Involutive sw
  pair : ∀ x, x ≠ r → x ≠ t → sw x ≠ x ∧ a (sw x) + a x = 2*h+1+1

inductive Reach (M : Matrix X X F) (a : X → ℕ) (sw : X → X) (p : ℕ) (r : X) :
    ℕ → X → Prop
  | start : Reach M a sw p r p r
  | step {b u x} : Reach M a sw p r b u → a u = b → a x = b+1 →
      M u (sw x) ≠ 0 → Reach M a sw p r (b+1) x

/-- Index b represents the low row level opposite columns x,y.
The corresponding record band is b+1, including the central band. -/
inductive Tail (M : Matrix X X F) (a : X → ℕ) (sw : X → X) (h : ℕ) :
    ℕ → X → X → Prop
  | middle {x y} : sw x = y → Tail M a sw h h x y
  | step {b x y u v} : b < h → a (sw x) = b+1 → a (sw y) = b+1 →
      minor M (sw x) (sw y) u v ≠ 0 → Tail M a sw h (b+1) u v → Tail M a sw h b x y

def Low (M : Matrix X X F) (a : X → ℕ) (sw : X → X) (r t : X) (p f : ℕ) : Prop :=
  ∃ u, Reach M a sw p r f u ∧ a u = f ∧ M u t ≠ 0

def High (M : Matrix X X F) (a : X → ℕ) (sw : X → X) (r t : X) (h p f : ℕ) : Prop :=
  let b := 2*h+1-f
  ∃ u x y, Reach M a sw p r b u ∧ a u = b ∧
    minor M u t x y ≠ 0 ∧ Tail M a sw h b x y

variable [Fintype X] [DecidableEq X] (L : Layout a sw r t h p f)
    (tight : Complementary (2*h+1) a M) (nz : M.det ≠ 0) (sh : Shape a h p f)

include L tight nz in
theorem reach {b : ℕ} {u : X} (bh : b ≤ h) (bf : b ≤ 2*h+1-f)
    (gu : a u = b) (ne : u ≠ t) : Reach M a sw p r b u := by
  by_cases start : u = r
  · have eq := (congrArg a start).symm.trans gu
    rw [L.anchor] at eq
    rw [start,← eq]
    exact .start
  obtain ⟨_,grade⟩ := L.pair u start ne
  obtain ⟨w,hit⟩ := row_ne (M := Mᵀ) (by rwa [det_transpose]) (sw u)
  change M w (sw u) ≠ 0 at hit
  have edge := tight _ _ hit
  cases b with
  | zero => omega
  | succ b =>
    have gw : a w = b := by omega
    have diff : w ≠ t := fun same => by rw [same,L.probe] at gw; omega
    exact .step (reach (by omega) (by omega) gw diff) gw gu hit
termination_by b

include L tight nz in
theorem forward_low (low : f ≤ h) : Low M a sw r t p f := by
  obtain ⟨u,hit⟩ := row_ne (M := Mᵀ) (by rwa [det_transpose]) t
  change M u t ≠ 0 at hit
  have := tight _ _ hit
  have eq := L.probe
  have gu : a u = f := by omega
  exact ⟨u,reach L tight nz low (by omega) gu (fun same => by rw [same] at gu; omega),gu,hit⟩

include L tight nz sh in
theorem tail {b : ℕ} {x y : X} (high : h < f) (lo : 2*h+1-f ≤ b) (bh : b ≤ h)
    (ne : x ≠ y) (gx : a x + b = 2*h+1) (gy : a y + b = 2*h+1) :
    Tail M a sw h b x y := by
  have gr := L.anchor
  have gt := L.probe
  have cap := L.cap
  have px := L.pair x (fun e => by rw [e] at gx; omega) (fun e => by rw [e] at gx; omega)
  have py := L.pair y (fun e => by rw [e] at gy; omega) (fun e => by rw [e] at gy; omega)
  by_cases middle : b = h
  · subst b
    apply Tail.middle
    have size : (atGrade a (2*h+1-h)).card = 2 := by
      rw [sh.opp h le_rfl,sh.width h le_rfl]
      split_ifs <;> omega
    have set : atGrade a (2*h+1-h) = {x,y} := by
      symm
      refine eq_of_subset_of_card_le ?_ (by simp [size,ne])
      simp [insert_subset_iff,show a x = 2*h+1-h by omega,show a y = 2*h+1-h by omega]
    have mem : sw x ∈ atGrade a (2*h+1-h) := mem_grade.mpr (by omega)
    rw [set,mem_insert,mem_singleton] at mem
    exact mem.resolve_left px.1
  have sx : a (sw x) = b+1 := by omega
  have sy : a (sw y) = b+1 := by omega
  obtain ⟨u,v,n⟩ := rows_ne nz (L.back.injective.ne ne)
  obtain ⟨diff,gu,gv⟩ := minor_grades tight sx sy n
  exact .step (by omega) sx sy n (tail high (by omega) (by omega) diff gu gv)
termination_by h-b

include L tight nz sh in
theorem forward_high (high : h < f) : High M a sw r t h p f := by
  let b := 2*h+1-f
  have cap := L.cap
  have bh : b ≤ h := by unfold b; omega
  have size : (atGrade a b).card = 2 := by
    rw [sh.width _ bh]
    unfold b
    split_ifs <;> omega
  obtain ⟨u,gu,ne⟩ : ∃ u, a u = b ∧ u ≠ t := by
    by_contra! no
    have le : (atGrade a b).card ≤ 1 :=
      card_le_one.mpr fun x mx y my =>
        (no x (mem_grade.mp mx)).trans (no y (mem_grade.mp my)).symm
    omega
  obtain ⟨x,y,n⟩ := rows_ne nz ne
  obtain ⟨diff,gx,gy⟩ := minor_grades tight gu L.probe n
  exact ⟨u,x,y,reach L tight nz bh le_rfl gu ne,gu,n,
    tail L tight nz sh high le_rfl bh diff gx gy⟩

end UMP.Shell.Chain.Probe
