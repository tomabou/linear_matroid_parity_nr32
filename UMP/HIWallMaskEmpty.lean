import UMP.HIWallMask

/-!
# The empty axis at arbitrary depth

Use a one-wall report on the empty exchange. Its schedule contains
exactly this cut and its descendants. The global empty minor witnesses
nonvanishing without any assumption about a parent or another support.
-/

namespace UMP.HI.PhaseLink.Reduced
set_option synthInstance.maxSize 1024
open Dictionary Config Cover Finset Augment Peel Reverse
open UMP.Shell.Contact UMP.Shell.Border
open scoped symmDiff

section

variable {V I F : Type} [DecidableEq V] [Fintype I] [DecidableEq I] [Field F]
    {L : Frozen.Selection V I} {g : Gate V} {A : V → V → F} {l : List (Gate V)}
    {sh : V → Bool} {U : Finset V} {base : V → Bool}

theorem Named.Placed.nonzero (pl : Named.Placed L U g.H base)
    (mg : g ∈ l) (valid : ∀ q ∈ l, q.Valid L.row L.col (L.minor A))
    (conf : ∀ x ∈ g.H, ∀ y ∉ g.H, Adj A x y → sh x = true)
    (nz : (L.minor A).det ≠ 0) :
    Named.read U base g (Cuts.below g l) A sh ≠ 0 := by
  let G : Unit → Gate V := fun _ => g
  let d := Cuts.below g l
  have iso : Cuts.Isolated G L.row L.col (L.minor A) sh := by
    intro x y hit _ hx hy
    apply conf _ hx _ hy
    rcases x with x|x <;> rcases y with y|y <;> simp [Cuts.alt] at hit
    · exact .inl hit
    · exact .inr hit
  have pass : (Cuts.test G L.row L.col d (L.minor A) sh).det ≠ 0 :=
    (Cuts.report_iff (fun i j ne => (ne (Subsingleton.elim i j)).elim)
      (fun _ m => ⟨(),(Cuts.mem_below.mp m).2⟩) iso
      (fun _ => Cuts.mem_below.mpr ⟨mg,Subset.rfl⟩)
      (fun q m => valid q (Cuts.mem_below.mp m).1)).mp nz
  have twice : Cuts.below (G ()) d = Cuts.below g l := by
    simp [G,d,Cuts.below,List.filter_filter]
  obtain ⟨w,hw⟩ := Named.Placed.column (G := G) (i := ()) pl d A sh
  rw [twice] at hw
  intro zero
  rw [zero,smul_zero] at hw
  have inj : Function.Injective (Sum.map L.row L.col) :=
    L.row_injective.sumMap L.col_injective
  have vanish (x : I ⊕ I) : Cuts.column G L.row L.col d (L.minor A) sh () x = 0 := by
    have eq := congrFun hw (Sum.map L.row L.col x)
    simpa only [inj.eq_iff,sum_ite_eq,mem_univ,ite_true,Pi.zero_apply] using eq
  apply pass
  apply Matrix.det_eq_zero_of_column_eq_zero (.inl ())
  intro y
  simp [Cuts.test,Matrix.mul_apply,Cuts.report,vanish]

end

variable {F : Type} [Field F] {n r N j a : ℕ} {s v : UMP.Selection n}
    {A : PairMatrix F r n} {Z W : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {I : Type} [Fintype I] [DecidableEq I]
    {L : Frozen.Selection (Node n r N) I} {B : Frozen.Support (Node n r N)}
    {H : Finset (Node n r N)} {e : Node n r N × Node n r N}

theorem Contacts.local_isolated (c : Contacts h t j ps) (m : H ∈ cuts s Z t j)
    (x) (hx : x ∈ H) (y) (hy : y ∉ H)
    (edge : Adj (tightTable s Z t j ps) x y) : visibleLocal s Z t j H x = true := by
  refine visibleLocal_iff.mpr ?_
  rintro p hp rfl bud
  exact (c.tight.fence H m p hp hx y edge).elim hy (fun eq => hy (eq.symm ▸ bud))

theorem Frame.wall_nonzero (f : Frame h t j ps v W a L B)
    (c : Contacts h t j ps) (m : H ∈ cuts s Z t j) (ok : Completed A v W) :
    wallColumn s Z t j ps H (localSupport (touched s v) H) ≠ 0 := by
  have ord := c.src.ordered v
  have mg : gate s Z t j v H ∈ cutOrder s Z t j v := (ord.2.2 _).mpr ⟨H,m,rfl⟩
  have nz := Named.Placed.nonzero (f.placed_local m) mg (f.schedule ord)
    (c.local_isolated m) (by rw [f.tight_det,f.test]; exact ok)
  rw [ord.below_local,restrict_gate s v Z t j (Subset.refl H)] at nz
  exact nz

theorem Contacts.wall_empty_nonzero (c : Contacts h t j ps) (m : H ∈ cuts s Z t j) :
    wallColumn s Z t j ps H ∅ ≠ 0 := by
  let d := Fintype.equivOfCardEq ((dimensions (t := s) h (Subset.refl Z)).mpr h.2)
  have sh : Shape s s j 0 := ⟨rfl,by simp [distance]⟩
  have f := c.src.materialize sh (Subset.refl Z) (by simp) d
  simpa only [show localSupport (touched s s) H = ∅ by simp [localSupport,touched]]
    using f.wall_nonzero c m h

/-- A rectangular minor containing only auxiliary names cannot expose
a non-tip. This applies before the final visibility projection. -/
theorem Named.read_tip {V : Type} [DecidableEq V] {U : Finset V}
    {base : V → Bool} {g : Gate V} {l : List (Gate V)} {M : V → V → F}
    {sh : V → Bool} {P : Finset (V × V)}
    (uniq : ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q)
    (mate : ∀ z ∈ U ∩ g.H, ¬IsTip P z →
      ∃ p ∈ P, p.2 = z ∧ p.1 ∈ U ∩ g.H ∧ base p.1 ≠ base z)
    (quiet : ∀ p ∈ P, ∀ q ∈ P, ¬Adj M p.1 q.1)
    {x} (nz : Named.read U base g l M sh x ≠ 0) :
    ∃ z ∈ inside U g.H base g.b, x = Named.tag g.b z ∧ sh z = true ∧ IsTip P z := by
  classical
  obtain ⟨h,b⟩ := Named.read_balance U base g l M sh (fun eq => nz (congrFun eq x))
  simp only [Named.read,ite_eq_left b,dite_eq_left h,scatter] at nz
  obtain ⟨k,_,hit⟩ := exists_ne_zero_of_sum_ne_zero nz
  split at hit
  case isFalse => contradiction
  rename_i eq
  unfold UMP.Shell.Border.visible UMP.Shell.Border.project at hit
  split at hit
  case isFalse => contradiction
  rename_i ok
  refine ⟨_,(Named.idx U base g h k).property,eq,(Bool.and_eq_true_iff.mp ok).2,?_⟩
  refine cofactor_support (u := Named.large U base g h) (v := Subtype.val)
    (Subtype.val_injective.comp (Named.idx U base g h).injective) uniq ?_ ?_ k hit
  · intro i out
    obtain ⟨mi,side⟩ := mem_filter.mp (Named.idx U base g h i).property
    obtain ⟨p,hp,bud,tip,ne⟩ := mate _ mi out
    have opp : base p.1 = !g.b := by
      rw [side] at ne
      exact Bool.eq_not_of_ne ne
    exact ⟨p,hp,bud,⟨p.1,mem_filter.mpr ⟨tip,opp⟩⟩,rfl⟩
  · rintro i z ⟨p,hp,lt⟩ ⟨q,hq,rt⟩
    have zero : M (Named.large U base g h i) z.val = 0 := by
      rw [← lt,← rt]
      exact by_contra fun ne => quiet _ hp _ hq (.inl ne)
    have zero' : M z.val (Named.large U base g h i) = 0 := by
      rw [← lt,← rt]
      exact by_contra fun ne => quiet _ hp _ hq (.inr ne)
    simp [Named.rect,Gate.mask,zero,zero']

theorem Contacts.empty_tip (c : Contacts h t j ps) (m : H ∈ cuts s Z t j)
    {sh : Node n r N → Bool} {x}
    (nz : Named.read (region s Z t j s) (setup s Z N).base (gate s Z t j s H)
      (Cuts.below (gate s Z t j s H) (cutOrder s Z t j s)) (tightTable s Z t j ps) sh x ≠ 0) :
    ∃ p ∈ keptPairs s Z t j, p.1 ∈ H ∧
      x = Named.tag ((setup s Z N).base p.1) p.1 ∧ sh p.1 = true := by
  have mate : ∀ z ∈ region s Z t j s ∩ H, ¬IsTip (keptPairs s Z t j) z →
      ∃ p ∈ keptPairs s Z t j, p.2 = z ∧ p.1 ∈ region s Z t j s ∩ H ∧
        (setup s Z N).base p.1 ≠ (setup s Z N).base z := by
    intro z hz out
    obtain ⟨mem,inH⟩ := mem_inter.mp hz
    rw [region,mem_band] at mem
    rcases mem with ⟨i,mi,_⟩|⟨p,hp,rfl|rfl⟩
    · simp [touched] at mi
    · exact (out ⟨p,hp,rfl⟩).elim
    · refine ⟨p,hp,rfl,mem_inter.mpr ⟨?_,c.reduced_external_buds.bud_inside m hp inH⟩,
        c.src.aux_opposite hp⟩
      rw [region,mem_band]
      exact .inr ⟨p,hp,.inl rfl⟩
  obtain ⟨z,mz,eq,ok,p,hp,ep⟩ := Named.read_tip
    (fun p hp q hq => c.walls.tipUnique p (mem_filter.mp hp).1 q (mem_filter.mp hq).1)
    mate c.tight.separate nz
  obtain ⟨inside,side⟩ := mem_filter.mp mz
  rw [← side] at eq
  subst z
  exact ⟨p,hp,(mem_inter.mp inside).2,eq,ok⟩

theorem local_empty_axis (c : Contacts h t j ps) (m : H ∈ cuts s Z t j)
    (me : e ∈ keptPairs s Z t j) (l : e.1 ∈ H) (r : e.2 ∉ H) :
    ∃ u : Fˣ, wallColumn s Z t j ps H ∅ =
      (u : F) • Pi.single (Named.tag ((setup s Z N).base e.1) e.1) 1 := by
  have only (x) (nz : wallColumn s Z t j ps H ∅ x ≠ 0) :
      x = Named.tag ((setup s Z N).base e.1) e.1 := by
    simp only [wallColumn,show s ∆ ∅ = s by simp] at nz
    obtain ⟨p,hp,lp,eq,ok⟩ := c.empty_tip m nz
    have pair : p = e := (c.reduced_external_buds.unique_split m).unique
      ⟨hp,fun cr => visibleLocal_iff.mp ok p hp rfl (cr.mp lp)⟩
      ⟨me,fun cr => r (cr.mp l)⟩
    exact pair ▸ eq
  have witness : ∃ x, wallColumn s Z t j ps H ∅ x ≠ 0 := by
    by_contra! zero
    exact c.wall_empty_nonzero m (funext zero)
  obtain ⟨x,nz⟩ := witness
  refine ⟨Units.mk0 _ nz,?_⟩
  rw [← only x nz]
  funext y
  by_cases eq : y = x
  · simp [eq]
  · have zero : wallColumn s Z t j ps H ∅ y = 0 :=
      by_contra fun ne => eq ((only y ne).trans (only x nz).symm)
    simp [zero,eq]

end UMP.HI.PhaseLink.Reduced
