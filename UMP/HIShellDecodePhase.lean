import UMP.HIShellDecodeRead

/-! # The history and the negative certificate from one recursive stack run -/
namespace UMP.HI.Face.Stair.Layout
open Finset Matrix Shell.Chain Sum Root.UnitStep.Stack
open scoped symmDiff
variable {I J R E F : Type} {n r a k : ℕ} {L start tip : I → ℕ} {m : Menu I n}
    [Field F] {g : Fin n → I} {s t : Selection n} {w : Tape I n}
    {Z W : Finset (Fin r)} {B : Table I E F r} {x : I → Selection n → E}
    {b : Tower F (Cell L m r) ↥Z R} {qs : List (R × R)}

variable [Fintype J] [DecidableEq J]
variable [DecidableEq I] [Fintype I] [AddCommGroup E] [Module F E]

/-- The matrix and mask belong to this exact chain, not to a possibly
different realization of a shortest path. -/
structure AtTape (ok : Genuine g L m) (B : Table I E F r) (x : I → Selection n → E)
    (Z : Finset (Fin r)) (a : ℕ) (s : Selection n) (k : ℕ)
    (t : Selection n) (W : Finset (Fin r)) (w : Tape I n)
    (D : Matrix (Cell L m r) (Cell L m r) F) : Prop where
  run : Stair.History B g m x Z a s k t W w
  fit : Fits g m w (s ∆ t)
  old : W ⊆ Z
  before : (boundary B x g (size g (s ∆ t)) (Z \ W) (s ∆ t)).det ≠ 0
  state : D = residual (table B x L m) (used ok fit (Z \ W))

variable {D : Matrix (Cell L m r) (Cell L m r) F} {ok : Genuine g L m}

omit [Module F E] in
theorem AtTape.init (ok : Genuine g L m) (B : Table I E F r) (x : I → Selection n → E)
    (Z : Finset (Fin r)) (a : ℕ) (s : Selection n) :
    AtTape ok B x Z a s 0 s Z (fun _ _ => ∅) (table B x L m) := by
  have fit : Fits g m (fun _ _ => ∅) (s ∆ s) := by
    rw [symmDiff_self]
    exact Stair.start _ _ _
  let : IsEmpty (Slots (size g (s ∆ s))) := ⟨fun u => by
    have h := u.2.isLt
    simp [size,part] at h⟩
  let : IsEmpty ↥(Z \ Z) := ⟨fun z => by
    have h := z.property
    simp at h⟩
  refine ⟨.init,fit,Subset.rfl,?_,(residual_empty _ _).symm⟩
  rw [← physical_det B x ok fit,Matrix.det_isEmpty]
  exact one_ne_zero

theorem AtTape.step (h : AtTape ok B x Z a s k t W w D)
    (nd : ∀ i j, (m i j).Nodup) (law : Law B) (num : Fintype.card J = 2*a+1)
    (q : J → Index L m) (src : Fin 2 → Fin r) (mem : ∀ l, src l ∈ W)
    (yes : (D.submatrix (choose q src) (choose q src)).det ≠ 0) :
    ∃ u v, ∃ next : AtTape ok B x Z a s (k+1) u (W \ univ.image src) v
      (residual D (choose q src)), occupied ok next.fit = occupied ok h.fit ∪ univ.image q := by
  rw [h.state] at yes
  obtain ⟨hit,next,state⟩ := candidate_trial ok nd law h.fit h.old q src num
    (Fintype.card_fin 2) mem h.before yes
  refine ⟨_,_,⟨.push h.run hit,next,hit.1.trans h.old,?_,?_⟩,?_⟩
  · exact (finite_test B x ok h.fit next hit.2.2.2.2.1 h.old hit.1 hit.2.2.2.1 h.before).1.mp
      ((finite_trial B x ok h.fit next h.old hit.1 hit.2.1 hit.2.2.2.1
        hit.2.2.2.2.1 hit.2.2.2.2.2.1 h.before).mpr hit)
  · exact (congrArg (fun M => residual M (Shell.Chain.choose q src)) h.state).trans state
  · obtain ⟨pre,term⟩ := cumulative_success ok law h.fit q src h.before yes
    exact occupied_collect ok h.fit q nd pre term next (symmDiff_symmDiff_cancel_left _ _)

omit [Module F E] in
theorem AtTape.stopped (h : AtTape ok B x Z a s k t W w D)
    (cap : ∀ i, start i + L i ≤ 2*a+1) (bits : ∀ i, tip i ≤ 1)
    (grade : Complementary (2*a+1) (stage start (2*a+1)) B)
    (bi : Complementary 1 (exterior tip) B)
    (num : Fintype.card J = 2*a+1) (cover : Rolls start tip a J b qs)
    {y : b.M} (mask : SourceMask b y W)
    (tight : Complementary (2*a+1) (height start (2*a+1)) D)
    (halt : ¬ ∃ p, Candidate (Minor b.grid a D (b.base y)) qs p) :
    ¬ ∃ u Y v, Trial B g m x w Z a s t W u Y v := by
  rintro ⟨u,Y,v,trial⟩
  obtain ⟨q,src,mem,_,test⟩ := trial_candidate ok h.fit h.old num (Fintype.card_fin 2)
    h.before trial
  have before : ((table B x L m).submatrix (used ok h.fit (Z \ W))
      (used ok h.fit (Z \ W))).det ≠ 0 := by rw [physical_det]; exact h.before
  have active := live_after x cap bits (by omega) grade bi _ before q src test
  rw [← h.state] at test
  exact halt (cover D y W tight h.old mask q src active mem test)


variable {z y : b.M} {ps : List (Path R b.T)}

theorem AtTape.steps (nd : ∀ i j, (m i j).Nodup) (law : Law B)
    (num : Fintype.card J = 2*a+1) (read : Unroll a J b qs)
    (panels : Panels a (a+1) (height start (2*a+1)) b.d b.grid b.rel b.base b.chain)
    (steps : Steps b.d b.chain y ps z)
    (listed : ∀ p ∈ ps, p.1 ∈ qs)
    (h : AtTape ok B x Z a s k t W w D) (mask : SourceMask b y W) (rel : b.rel D y)
    (tight : Complementary (2*a+1) (height start (2*a+1)) D)
    (skew : ∀ i j, D i j = -D j i) :
    let D' := applyAll a b.grid D ps
    ∃ u Y v, ∃ last : AtTape ok B x Z a s (k+ps.length) u Y v D',
      occupied ok last.fit = occupied ok h.fit ∪ gather a b ps ∧
      SourceMask b z Y ∧ Complementary (2*a+1) (height start (2*a+1)) D' := by
  induction steps generalizing D k t W w with
  | done => exact ⟨_,_,_,h,by simp [gather],mask,tight⟩
  | @more y z i j p ps yes _ ih =>
    rw [panels.minor rel tight skew] at yes
    obtain ⟨q,src,e,mem,eq,after⟩ := read y W mask i j p
      (listed ((i,j),p) List.mem_cons_self) yes.1
    have test := yes.2
    rw [eq,← submatrix_submatrix,det_submatrix_equiv_self] at test
    have win := h.step nd law num q src mem test
    have commit := panels.update _ _ rel tight i j p _ (b.grid.matches_points _ _ _ _)
      (panels.grades _ _ _) yes.2
    have he : residual D (b.grid.points a i j p) = residual D (choose q src) := by
      rw [eq,residual_equiv]
    rw [← he] at win
    obtain ⟨u,v,next,added⟩ := win
    obtain ⟨t',W',w',last,all,source,gr⟩ := ih (fun t ht => listed t (List.mem_cons_of_mem _ ht))
      next after commit (tight.after _ yes.2) (skew_after skew _ yes.2)
    rw [List.length_cons,show k+(ps.length+1) = k+1+ps.length by omega]
    refine ⟨t',W',w',last,?_,source,gr⟩
    rw [all,added,union_assoc]
    change _ = occupied ok h.fit ∪ (entrances (b.grid.points a i j p) ∪ gather a b ps)
    rw [eq,entrances_eq]

variable [Fintype R] [DecidableEq R] {bill : ℕ}

/-- This implication needs no assumption about the original dictionary,
contracted minors or spanning. It is a theorem about one execution. -/
theorem decoded_phase (ok : Genuine g L m)
    (nd : ∀ i j, (m i j).Nodup) (law : Law B)
    (cap : ∀ i, start i + L i ≤ 2*a+1) (bits : ∀ i, tip i ≤ 1)
    (grade : Complementary (2*a+1) (stage start (2*a+1)) B)
    (bi : Complementary 1 (exterior tip) B)
    (num : Fintype.card J = 2*a+1) (read : Unroll a J b qs)
    (cover : Rolls start tip a J b qs)
    (sound : Tower.Sound a (a+1) (height start (2*a+1)) b bill)
    (x : I → Selection n → E) (s : Selection n) :
    let D := table B x L m
    let z := phase b.d qs (b.load D fun _ => true)
    let D' := applyAll a b.grid D z.pivots
    let out := readStack s a b z.pivots z.table
    z.visits ≤ bill ∧ b.rel D' z.table ∧
    ∃ w, AtTape ok B x Z a s z.pivots.length out.1 out.2 w D' ∧ SourceMask b z.table out.2 ∧
      ¬ ∃ u Y v, Trial B g m x w Z a s out.1 out.2 u Y v := by
  intro D z D' out
  have tight := physical_grade (m := m) x cap grade
  have skew : ∀ i j, D i j = -D j i := fun i j =>
    full_skew law.skew (locate x i) (locate x j)
  obtain ⟨mask,sub,steps,rel,stop,pay⟩ := sound.listed D tight skew (fun _ => true) qs
  have init : SourceMask b (b.load D fun _ => true) Z := by
    intro p
    rw [mask]
    exact ⟨fun _ => p.property,fun _ => rfl⟩
  have result := AtTape.steps nd law num read sound.panels steps
    (fun p hp => sub.subset (List.mem_map.mpr ⟨p,hp,rfl⟩))
    (AtTape.init ok B x Z a s) init (sound.loaded D _) tight skew
  rw [zero_add] at result
  obtain ⟨t,W,w,h,keys,last,after⟩ := result
  rw [occupied_init,empty_union] at keys
  have output : out = (t,W) := by
    unfold out readStack
    rw [← keys,tips_occupied,symmDiff_symmDiff_cancel_left,mask_output last h.old]
  rw [output]
  exact ⟨pay,rel,w,h,last,h.stopped cap bits grade bi num cover last after stop⟩

end UMP.HI.Face.Stair.Layout
