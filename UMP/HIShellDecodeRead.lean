import UMP.HIShellDecodeEquiv
import UMP.HIShellDecodeCodec

/-! # Explicit readback of the pivot list without an oracle for the final support -/
namespace UMP.HI.Face.Stair.Layout
open Finset Matrix Shell.Chain Sum Root.UnitStep.Stack
open scoped symmDiff
variable {I J R F : Type} {n r a : ℕ} {L : I → ℕ} {m : Menu I n}
    [DecidableEq I] {g : Fin n → I} {P Q s t : Selection n} {w : Tape I n}
    {Z W : Finset (Fin r)} {b : Tower F (Cell L m r) ↥Z R}

/-- Keep one occurrence per pair by reading only the entrance. -/
def entrances {U : Type} [Fintype U] (f : U → Cell L m r) : Finset (Index L m) :=
  univ.biUnion fun z => Sum.elim (fun p => {p}) (fun _ => ∅) (f z)

theorem entrances_mem {U : Type} [Fintype U] (f : U → Cell L m r) (p : Index L m) :
    p ∈ entrances f ↔ ∃ z, f z = inl p := by
  rw [entrances,mem_biUnion]
  simp only [mem_univ,true_and]
  apply exists_congr
  intro z
  cases f z <;> simp [eq_comm]

theorem entrances_eq [Fintype J] {U : Type} [Fintype U] (q : J → Index L m)
    (src : Fin 2 → Fin r) (e : U ≃ Shell.Chain.V J (Fin 2)) :
    entrances (Shell.Chain.choose q src ∘ e) = univ.image q := by
  ext p
  rw [entrances_mem,mem_image]
  constructor
  · rintro ⟨z,h⟩
    rcases hj : e z with j|(j|k) <;> rw [Function.comp_apply,hj] at h
    · exact ⟨j,mem_univ _,inl.inj h⟩
    all_goals contradiction
  · rintro ⟨j,_,rfl⟩
    exact ⟨e.symm (inl j),by rw [Function.comp_apply,e.apply_symm_apply]; rfl⟩

def gather (a : ℕ) (b : Tower F (Cell L m r) ↥Z R)
    (ps : List (Path R b.T)) : Finset (Index L m) :=
  ps.foldr (fun p U => entrances (b.grid.points a p.1.1 p.1.2 p.2) ∪ U) ∅

/-- Among the records of each group, only the last one contributes. -/
def tips (U : Finset (Index L m)) : Selection n :=
  U.biUnion fun p =>
    if ∃ q ∈ U, p.1 = q.1 ∧ offset p + 1 = offset q then ∅ else support p

def readStack (s : Selection n) (a : ℕ) (b : Tower F (Cell L m r) ↥Z R)
    (ps : List (Path R b.T)) (z : b.M) : Selection n × Finset (Fin r) :=
  (s ∆ tips (gather a b ps), (Z.attach.filter fun p => b.mask z p).image Subtype.val)

omit [DecidableEq I] in
theorem mask_output {z : b.M} (mask : SourceMask b z W) (sub : W ⊆ Z) :
    (Z.attach.filter fun p => b.mask z p).image Subtype.val = W := by
  ext u
  rw [mem_image]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (mask p).mp (mem_filter.mp hp).2
  · intro hu
    exact ⟨⟨u,sub hu⟩,mem_filter.mpr ⟨mem_attach _ _,(mask _).mpr hu⟩,rfl⟩

variable [Fintype I]

def occupied (ok : Genuine g L m) (fit : Fits g m w P) : Finset (Index L m) :=
  univ.image fun a : Slots (size g P) => pick ok fit a.1 a.2.val a.2.isLt

theorem occupied_init (ok : Genuine g L m) (fit : Fits g m w (s ∆ s)) :
    occupied ok fit = ∅ := by
  ext p
  simp only [occupied,mem_image,notMem_empty,iff_false]
  rintro ⟨j,_,_⟩
  have h := j.2.isLt
  simp [size,part] at h

theorem occupied_top (ok : Genuine g L m) (fit : Fits g m w P)
    (a : Slots (size g P)) :
    (∃ q ∈ occupied ok fit, a.1 = q.1 ∧ a.2.val + 1 = offset q) ↔
      a.2.val + 1 < size g P a.1 := by
  constructor
  · rintro ⟨q,hq,h,e⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    change a.1 = j.1 at h
    change a.2.val + 1 = j.2.val at e
    rw [e,h]
    exact j.2.isLt
  · intro h
    let j : Slots (size g P) := ⟨a.1,⟨a.2.val+1,h⟩⟩
    exact ⟨_,mem_image_of_mem _ (mem_univ j),rfl,rfl⟩

theorem tips_occupied (ok : Genuine g L m) (fit : Fits g m w P) :
    tips (occupied ok fit) = P := by
  ext u
  rw [tips,mem_biUnion]
  constructor
  · rintro ⟨p,hp,hu⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    split at hu
    · contradiction
    · rename_i last
      have h := mt (occupied_top ok fit j).mpr last
      have eq := le_antisymm j.2.isLt (not_lt.mp h)
      rw [pick_support,eq,fit.2.2 j.1 (by omega)] at hu
      exact (mem_inter.mp hu).1
  · intro hu
    have mem : u ∈ part g P (g u) := mem_inter.mpr ⟨hu,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have pos : 0 < size g P (g u) := card_pos.mpr ⟨u,mem⟩
    let j : Slots (size g P) := ⟨g u,⟨size g P (g u)-1,by omega⟩⟩
    have eq : j.2.val + 1 = size g P (g u) := Nat.sub_add_cancel pos
    have last := mt (occupied_top ok fit j).mp (show ¬ j.2.val+1 < size g P j.1 by
      rw [eq]
      exact lt_irrefl _)
    refine ⟨_,mem_image_of_mem _ (mem_univ j),?_⟩
    split
    · rename_i h; exact (last h).elim
    rw [pick_support,eq]
    change u ∈ w (g u) (size g P (g u))
    rw [fit.2.2 _ pos]
    exact mem

theorem occupied_collect [Fintype J] (ok : Genuine g L m) (fit : Fits g m w P)
    (q : J → Index L m) (nd : ∀ i j, (m i j).Nodup)
    (pre : Prefix (fun j => (collect ok fit q j).1)
      (fun j => offset (collect ok fit q j)))
    (term : Terminal (collect ok fit q))
    (next : Fits g m (decodeTape (collect ok fit q)) Q)
    (eq : Q = decodeSupport (collect ok fit q)) :
    occupied ok next = occupied ok fit ∪ univ.image q := by
  let f := collect ok fit q
  have len (i : I) : size g Q i = depthOf f i := by
    rw [eq]
    exact (decode_parts _ ok pre term i).2
  have all (p : Index L m) : p ∈ occupied ok fit ∪ univ.image q ↔ ∃ j, f j = p := by
    rw [mem_union,occupied,mem_image,mem_image]
    constructor
    · rintro (⟨j,_,e⟩|⟨j,_,e⟩)
      · exact ⟨inl j,e⟩
      · exact ⟨inr j,e⟩
    · rintro ⟨j|j,rfl⟩
      · exact Or.inl ⟨j,mem_univ _,rfl⟩
      · exact Or.inr ⟨j,mem_univ _,rfl⟩
  ext p
  rw [all,occupied,mem_image]
  constructor
  · rintro ⟨j,_,rfl⟩
    obtain ⟨k,hk,ek⟩ := (decode_prefix f pre j.1 j.2.val).mp
      (j.2.isLt.trans_eq (len j.1))
    refine ⟨k,record_eq nd hk ek ?_⟩
    rw [pick_support,← decode_get f pre k,hk,ek]
  · rintro ⟨k,rfl⟩
    have lt := (within_depth f k).trans_eq (len (f k).1).symm
    exact ⟨⟨(f k).1,⟨offset (f k),lt⟩⟩,mem_univ _,
      pick_of_record ok next nd _ lt (decode_get f pre k)⟩

end UMP.HI.Face.Stair.Layout
