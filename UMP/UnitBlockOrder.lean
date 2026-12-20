import UMP.UnitBlocks

/-! # Order of the packed blocks and correspondence with the semantic group order -/
namespace UMP.UnitRoot
open UnitWall
open UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H C : Wall n r N}
open HI.Reverse.ExternalBuds
variable {B : Catalog n r N F} {prev : Cache n r N F}
variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {D : Bank n r N F} {l i : ℕ}
open HI.Face.Stair HI.Face.Stair.Layout
variable {o : WallOutput s Z t j} {g b : ShellGroup s Z t j} {u : ↥(maxima s Z t j)}

def ordered (X : Type) [Fintype X] [LinearOrder X] : List X := univ.sort (· ≤ ·)

theorem ordered_enum {X Y K : Type} [Fintype X] [LinearOrder X] [LinearOrder K]
    {f : X → Y} {key : Y → K} {l : List Y}
    (mono : StrictMono (key ∘ f)) (sort : l.Pairwise fun x y => key x ≤ key y)
    (nd : l.Nodup) (all : ∀ z, z ∈ l ↔ ∃ x, f x = z) :
    l = (univ.sort (· ≤ ·)).map f := by
  have inj : Function.Injective f := fun _ _ e => mono.injective (congrArg key e)
  have perm := (List.perm_ext_iff_of_nodup nd ((univ.sort_nodup (· ≤ ·)).map inj)).mpr
    (by simp [all])
  apply List.Perm.eq_of_pairwise _ sort _ perm
  · intro y z a b c d
    obtain ⟨u,rfl⟩ := (all y).mp a
    obtain ⟨v,rfl⟩ := (all z).mp (perm.mem_iff.mpr b)
    exact congrArg f (mono.injective (le_antisymm c d))
  · exact List.pairwise_map.mpr ((univ.pairwise_sort (· ≤ ·)).imp (fun e => mono.monotone e))

namespace Placed
variable (w : Placed h t j ps B)
include w

theorem least (u : ↥(maxima s Z t j)) :
    keyOf B (w.name (.inl u)) = minimumID u.val := by
  exact (w.fit.info _ (w.known u)).2.2.2.2.2.2.2.trans
    (congrArg minimumID (w.top u).2)

theorem full (u : ↥(maxima s Z t j)) : u.val.Nonempty := by
  rw [← (w.top u).2]
  exact w.fit.sound.inhabited (w.known u)

theorem min_inj {u v : ↥(maxima s Z t j)}
    (eq : minimumID u.val = minimumID v.val) : u = v := by
  by_contra ne
  obtain ⟨x,hx,ex⟩ := mem_image.mp (minimum_present (w.full u))
  obtain ⟨y,hy,ey⟩ := mem_image.mp (minimum_present (w.full v))
  have e : x = y := wallID_inj (ex.trans (eq.trans ey.symm))
  subst y
  exact disjoint_left.mp (w.c.src.disjoint s u v ne) hx hy

theorem increasing :
    ∀ {i k : ShellGroup s Z t j}, groupKey i < groupKey k →
      keyOf B (w.name i) < keyOf B (w.name k) := by
  intro g b h
  rcases g with u|u <;> rcases b with v|v
  · rw [w.least,w.least]
    obtain ⟨l,p⟩ := key_head (w.full u)
    obtain ⟨m,q⟩ := key_head (w.full v)
    refine lt_of_le_of_ne ?_ (fun e => h.ne (by rw [w.min_inj e]))
    rw [groupKey,groupKey,p,q] at h
    exact le_of_not_gt fun gt => (not_lt.mpr h.le) (List.Lex.cons (List.Lex.rel gt))
  · rw [w.least]
    exact lt_of_lt_of_le (key_bounds u.val).2 (Nat.le_add_right _ _)
  · exact ((not_lt.mpr h.le) (List.Lex.rel (show 0 < 1 from Nat.zero_lt_one))).elim
  · apply Nat.add_lt_add_left
    refine lt_of_le_of_ne ?_ ?_
    · exact le_of_not_gt fun gt => (not_lt.mpr h.le) (List.Lex.cons (List.Lex.rel gt))
    · exact fun e => h.ne (by rw [show u = v from Subtype.ext (Fin.ext e)])

theorem nodup : (unsorted B).Nodup := by
  have nd : B.top.Nodup := by
    apply List.Nodup.of_map B.atlas.set
    rw [w.fit.top,w.fit.sound.maximal_order w.c]
    exact (Static.schedule_spec _).2.1
  apply List.nodup_append.mpr
  refine ⟨nd.map Sum.inl_injective,
    ((List.nodup_finRange _).filter _).map Sum.inr_injective,?_⟩
  simp

theorem arranged :
    let := imposed (groupOrder s Z t j)
    groups B = (ordered (ShellGroup s Z t j)).map w.name := by
  let := imposed (groupOrder s Z t j)
  have bound (z) (m : z ∈ unsorted B) : keyOf B z < width n r N + n := by
    obtain ⟨u|e,rfl⟩ := (w.unsorted_spec z).mp m
    · rw [w.least]
      exact lt_of_lt_of_le (key_bounds u.val).2 (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left e.val.isLt _
  have p : (groups B).Perm (unsorted B) :=
    (List.reverse_perm _).trans (UnitRadix.perm w.nodup bound)
  refine ordered_enum (key := keyOf B) (f := w.name) (fun {_ _} e => w.increasing e) (List.pairwise_reverse.mpr ?_) (p.symm.nodup w.nodup)
    fun z => p.mem_iff.trans (w.unsorted_spec z)
  exact (UnitRadix.order _ _ w.nodup).imp fun e => e.1

end Placed
end UMP.UnitRoot
