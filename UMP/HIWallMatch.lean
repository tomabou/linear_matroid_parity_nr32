import UMP.HIWallMatchCofactor
import UMP.HIShellStagePassBuds

/-! # A retained bud forces activity at every positive cut it splits

The support is local and arbitrary.  The test coordinate is the only
deleted endpoint.  Below the maximal wall, imbalance forces an eligible
crossing, while the confinement of tips forces a real endpoint.
-/
namespace UMP.HI.PhaseLink.Reduced
open Dictionary Config Cover Finset Frozen Augment Peel Reverse
open UMP.Shell.Contact UMP.Shell.Border
open scoped symmDiff
set_option synthInstance.maxSize 1024

variable {V F : Type} [Field F]

namespace Named
variable [DecidableEq V] {U H : Finset V} {base : V → Bool} {l : List (Gate V)}
    {A : V → V → F} {f : V → V} {z : V} {g : Gate V}

/-- Counting the deleted coordinate as matched to the test, every
descendant has exactly one outward endpoint. This also handles ancestors
of the deleted coordinate, where the matching has no other crossing. -/
theorem Matching.one_exit (m : Matching ((U ∩ H).erase z) base l A f)
    (bal : balance U base g) (mg : g ∈ l) (sub : g.H ⊆ H)
    (test : z ∈ g.H → base z = g.b ∧ g.eligible z = true) :
    ∃ x ∈ inside U g.H base g.b, g.eligible x = true ∧
      ∀ y ∈ U ∩ g.H, (y = z ∨ f y ∉ g.H) ↔ y = x := by
  let small := inside U g.H base (!g.b)
  let big := inside U g.H base g.b
  have mem {x} (hx : x ∈ U ∩ g.H) (ne : x ≠ z) : x ∈ (U ∩ H).erase z :=
    mem_erase.mpr ⟨ne,mem_inter.mpr ⟨(mem_inter.mp hx).1,sub (mem_inter.mp hx).2⟩⟩
  have dom {x} (hx : x ∈ small) : x ∈ (U ∩ H).erase z := by
    obtain ⟨p,q⟩ := mem_filter.mp hx
    refine mem p ?_
    rintro rfl
    exact Bool.eq_not_iff.mp q (test (mem_inter.mp p).2).1
  have inc : small.image f ⊆ big := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨p,q⟩ := mem_filter.mp hy
    have h := dom hy
    have within : f y ∈ g.H := by_contra fun out => Bool.eq_not_iff.mp q
      (m.passes y h g mg (mem_inter.mp p).2 out).2
    exact mem_filter.mpr ⟨mem_inter.mpr
      ⟨(mem_inter.mp (mem_erase.mp (m.within y h)).2).1,within⟩,
      Bool.not_eq_not.mp (q ▸ (m.flip y h).symm)⟩
  have count : (big \ small.image f).card = 1 := by
    have sz : big.card = small.card + 1 := bal
    rw [card_sdiff_of_subset inc,card_image_of_injOn
      (fun _ hx _ hy => m.inj (dom hx) (dom hy)),sz,Nat.add_sub_cancel_left]
  obtain ⟨x,hx⟩ := card_eq_one.mp count
  have spec (y) (hy : y ∈ U ∩ g.H) :
      (y = z ∨ f y ∉ g.H) ↔ y = x := by
    rw [← show y ∈ ({x} : Finset V) ↔ y = x from mem_singleton,← hx,mem_sdiff]
    constructor
    · intro out
      refine ⟨mem_filter.mpr ⟨hy,?_⟩,?_⟩
      · by_cases eq : y = z
        · subst y
          exact (test (mem_inter.mp hy).2).1
        exact (m.passes _ (mem hy eq) g mg (mem_inter.mp hy).2 (out.resolve_left eq)).2
      · intro bad
        obtain ⟨a,ma,rfl⟩ := mem_image.mp bad
        have n := out.resolve_left (mem_erase.mp (m.within _ (dom ma))).1
        rw [m.back a (dom ma)] at n
        exact n (mem_inter.mp (mem_filter.mp ma).1).2
    · rintro ⟨bigY,n⟩
      refine or_iff_not_imp_left.mpr fun ne stays => n (mem_image.mpr ⟨f y,?_,m.back y (mem hy ne)⟩)
      exact mem_filter.mpr ⟨mem_inter.mpr
        ⟨(mem_inter.mp (mem_erase.mp (m.within _ (mem hy ne))).2).1,stays⟩,
        Bool.eq_not_of_ne (fun eq => m.flip y (mem hy ne) ((mem_filter.mp bigY).2.trans eq.symm))⟩
  have bigX : x ∈ big := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self x)).1
  have inner := (mem_filter.mp bigX).1
  refine ⟨x,bigX,?_,spec⟩
  by_cases eq : x = z
  · subst x
    exact (test (mem_inter.mp inner).2).2
  exact (m.passes x (mem inner eq) g mg (mem_inter.mp inner).2
    (((spec x inner).mpr rfl).resolve_left eq)).1

/-- One and the same determinant term witnesses all descendant exits.
The endpoint at the test is included if the descendant contains it. -/
theorem read_one_exit {showAt : V → Bool} {d : Bool}
    (nz : read U base g l A showAt (tag d z) ≠ 0) :
    ∃ f, Matching ((U ∩ g.H).erase z) base l A f ∧
      ∀ c ∈ l, c.H ⊆ g.H → ∃ x ∈ inside U c.H base c.b, c.eligible x = true ∧
        ∀ y ∈ U ∩ c.H, (y = z ∨ f y ∉ c.H) ↔ y = x := by
  obtain ⟨f,m⟩ := read_matching nz
  obtain ⟨x,inner,eq,pass,_⟩ := read_support _ _ _ _ _ _ nz
  have same : z = x := by
    simpa [tag,apply_ite (Sum.elim id id)] using congrArg (Sum.elim id id) eq
  subst x
  have bal := (read_balance _ _ _ _ _ _ (fun eq => nz (congrFun eq _))).2
  refine ⟨f,m,fun c mc sub => m.one_exit (bal c mc) mc sub ?_⟩
  intro mem
  exact ⟨(mem_filter.mp inner).2.trans (pass c mc mem).1.symm,(pass c mc mem).2⟩

end Named

variable {n r N j : ℕ} {s P : UMP.Selection n} {A : PairMatrix F r n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {C H : Finset (Node n r N)} {q : Node n r N × Node n r N}

/-- If every tip in C had an auxiliary mate, this would induce an
injective self-map of the pairs with tip in C missing the split pair. -/
private theorem real_inside (c : Contacts h t j ps)
    (mq : q ∈ keptPairs s Z t j)
    (mC : C ∈ cuts s Z t j) (sub : C ⊆ H) (tip : q.1 ∈ C) (bud : q.2 ∉ C)
    {l f}
    (m : Named.Matching (((region s Z t j (s ∆ P)) ∩ H).erase q.2)
      (setup s Z N).base l (tightTable s Z t j ps) f) :
    0 < (localSupport P C).card := by
  let I := ↥((keptPairs s Z t j).filter (fun e => e.1 ∈ C))
  let T := ((region s Z t j (s ∆ P)) ∩ H).erase q.2
  have pair (e : I) : e.val ∈ keptPairs s Z t j ∧ e.val.1 ∈ C :=
    mem_filter.mp e.property
  have mem (e : I) : e.val.1 ∈ T := by
    refine mem_erase.mpr ⟨fun eq => bud (eq ▸ (pair e).2),
      mem_inter.mpr ⟨?_,sub (pair e).2⟩⟩
    rw [region,mem_band]
    exact .inr ⟨e.val,(pair e).1,.inl rfl⟩
  have stays (e : I) : f e.val.1 ∈ C := by
    rcases c.tight.fence C mC _ (pair e).1 (pair e).2 _ (m.link _ (mem e)) with hit|own
    · exact hit
    by_contra outside
    have split : e.val = q := (c.reduced_external_buds.unique_split mC).unique
      ⟨(pair e).1,fun h => outside (own ▸ h.mp (pair e).2)⟩
      ⟨mq,fun h => bud (h.mp tip)⟩
    exact (mem_erase.mp (m.within _ (mem e))).1 (own.trans (congrArg Prod.snd split))
  by_contra no
  have next (e : I) : ∃ d : I, f e.val.1 = d.val.2 := by
    have inner := stays e
    have bandMem := (mem_inter.mp (mem_erase.mp (m.within _ (mem e))).2).1
    rw [region,mem_band] at bandMem
    rcases bandMem with ⟨a,ma,b,eq⟩|⟨d,md,eq|eq⟩
    · have touched_eq : touched s (s ∆ P) = P := symmDiff_symmDiff_cancel_left _ _
      exact (no (card_pos.mpr ⟨a,mem_filter.mpr ⟨touched_eq ▸ ma,b,eq.symm ▸ inner⟩⟩)).elim
    · exact (c.tight.separate _ (pair e).1 _ md (eq ▸ m.link _ (mem e))).elim
    · exact ⟨⟨d,mem_filter.mpr ⟨md,c.reduced_external_buds.bud_inside mC md
        (eq ▸ inner)⟩⟩,eq⟩
  choose g hg using next
  have inj : Function.Injective g := by
    intro e d eq
    have same := m.inj (mem e) (mem d)
      ((hg e).trans ((congrArg (fun i : I => i.val.2) eq).trans (hg d).symm))
    exact Subtype.ext (c.walls.tipUnique _ (mem_filter.mp (pair e).1).1
      _ (mem_filter.mp (pair d).1).1 same)
  obtain ⟨e,hit⟩ := Finite.surjective_of_injective inj ⟨q,mem_filter.mpr ⟨mq,tip⟩⟩
  exact (mem_erase.mp (m.within _ (mem e))).1
    ((hg e).trans (congrArg (fun i : I => i.val.2) hit))

/-- No global completion, calibrated child column, or choice of a
spanning subfamily is used in this test of a local support. -/
theorem Contacts.bud_pass_at (c : Contacts h t j ps)
    (H : Finset (Node n r N)) {P : UMP.Selection n} {q}
    (mq : q ∈ keptPairs s Z t j) (_left : q.1 ∈ H) (_right : q.2 ∈ H)
    (nz : localColumn s Z t j ps H P (tagged s Z q.2) ≠ 0)
    {C} (mC : C ∈ cuts s Z t j) (sub : C ⊆ H) (tip : q.1 ∈ C) (bud : q.2 ∉ C) :
    0 < (localSupport P C).card ∧ ∃ z ∈ C, (gate s Z t j (s ∆ P) C).eligible z = true := by
  let G := gate s Z t j (s ∆ P)
  let l := Cuts.below (G H) (cutOrder s Z t j (s ∆ P))
  have mg : G C ∈ l := Cuts.mem_below.mpr
    ⟨((c.src.ordered (s ∆ P)).2.2 _).mpr ⟨C,mC,rfl⟩,sub⟩
  unfold localColumn tagged at nz
  obtain ⟨f,m,exits⟩ := Named.read_one_exit nz
  refine ⟨real_inside c mq mC sub tip bud m,?_⟩
  obtain ⟨x,inside,pass,_⟩ := exits _ mg sub
  exact ⟨x,(mem_inter.mp (mem_filter.mp inside).1).2,pass⟩

theorem Contacts.bud_pass (c : Contacts h t j ps)
    (H : ↥(maxima s Z t j)) {P : UMP.Selection n} {q}
    (mq : q ∈ keptPairs s Z t j) (_left : q.1 ∈ H.val) (_right : q.2 ∈ H.val)
    (nz : localColumn s Z t j ps H.val P (tagged s Z q.2) ≠ 0)
    {C} (mC : C ∈ cuts s Z t j) (sub : C ⊆ H.val) (tip : q.1 ∈ C) (bud : q.2 ∉ C) :
    0 < (localSupport P C).card ∧ ∃ z ∈ C, (gate s Z t j (s ∆ P) C).eligible z = true :=
  c.bud_pass_at H.val mq _left _right nz mC sub tip bud

end UMP.HI.PhaseLink.Reduced
