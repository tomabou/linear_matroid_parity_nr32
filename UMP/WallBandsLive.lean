import UMP.WallBandsLift

/-! # Alignment of reachable rows on two successive upper grades -/
namespace UMP.Shell.Chain.Probe.Sweep
open TreeBasis TreeTransfer TreeTransfer.Twins Beta

variable {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    {M : Matrix (Position m) (Position m) F} {a : Position m → ℕ} {h p f top : ℕ}

section
variable (M a h p f)

def active (x : Position m) :=
  (rowsAt M a h p f).any fun u => decide (M u x ≠ 0)

def marks (x : Position m) (_ : Unit) : F := if active M a h p f x then 1 else 0

end

theorem active_iff (x : Position m) :
    active M a h p f x = true ↔ Live (marks M a h p f) x := by
  cases e : active M a h p f x <;> simp [Live,marks,e]

theorem live_iff (x : Position m) :
    Live (marks M a h p f) x ↔ ∃ u ∈ rowsAt M a h p f, M u x ≠ 0 := by
  simp only [← active_iff,active,List.any_eq_true,decide_eq_true_eq]

omit [DecidableEq F] in
theorem avoid {b : ℕ} {x : Position m}
    (tight : Complementary (2*h+1) a M)
    (path : Reach M a swap p (anchor _) b x) (le : b ≤ h) :
    x ≠ test _ := by
  intro e
  subst x
  cases path with
  | step _ gu gx nz =>
    have eq := tight _ _ nz
    change _ + a (test _) = _ at eq
    omega

/-- Even a numerically dead upper position participates in the dense
panel. Only the supports fed to the planner drop dead successor rows. -/
theorem aligned (L : Layout a swap (anchor _) (test _) h p top)
    (tight : Complementary (2*h+1) a M) (high : h < f) (cap : f+1 ≤ top)
    (x : Position m) :
    Live (marks M a h p f) x ↔
      UMP.Connect.Live (Beta.restrict (panel M a h f) id (marks M a h p (f+1))) x := by
  let b := 2*h+1-(f+1)
  have room := L.cap
  have ph := L.ph
  have next : 2*h+1-f = b+1 := by dsimp [b]; omega
  have bh : b < h := by dsimp [b]; omega
  have pb : p ≤ b := by dsimp [b]; omega
  rw [live_iff]
  constructor
  · rintro ⟨r,mr,nz⟩
    obtain ⟨path,gr,nt⟩ := (rows_iff (show p ≤ 2*h+1-f by omega)).mp mr
    rw [next] at path gr
    have na : r ≠ anchor _ := by
      intro e
      rw [e,L.anchor] at gr
      omega
    have pair := (L.pair r na nt).2
    have g : a (swap r) = f+1 := by omega
    have live : Live (marks M a h p (f+1)) (swap r) := by
      apply (live_iff _).mpr
      generalize eq : b+1 = q at path
      cases path with
      | start => omega
      | @step k u _ old gu _ hit =>
        have same : b = k := by omega
        rw [same] at pb
        refine ⟨u,(rows_iff (show p ≤ 2*h+1-(f+1) from le_trans pb same.symm.le)).mpr
          ⟨by rwa [show 2*h+1-(f+1) = k by exact same],by omega,avoid tight old (by omega)⟩,hit⟩
    refine ⟨⟨swap r,live⟩,?_⟩
    change panel M a h f (swap r) x ≠ 0
    rw [panel,L.back r,ite_eq_left ⟨g,gr.trans next.symm⟩]
    exact nz
  · rintro ⟨⟨y,ly⟩,nz⟩
    change Live (marks M a h p (f+1)) y at ly
    change panel M a h f y x ≠ 0 at nz
    unfold panel at nz
    split at nz
    · next g =>
      obtain ⟨u,mu,n⟩ := (live_iff _).mp ly
      obtain ⟨old,gu,_⟩ := (rows_iff pb).mp mu
      have step : Reach M a swap p (anchor _) (b+1) (swap y) :=
        .step old gu (g.2.trans next) (by rwa [L.back y])
      refine ⟨swap y,(rows_iff (show p ≤ 2*h+1-f by omega)).mpr ⟨?_,g.2,?_⟩,nz⟩
      · rwa [next]
      · exact avoid tight step (by omega)
    · contradiction

end UMP.Shell.Chain.Probe.Sweep
