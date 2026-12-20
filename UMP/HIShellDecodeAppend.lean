import UMP.HIShellDecode

/-! # Extending the old tape at the actual physical addresses -/
namespace UMP.HI.Face.Stair.Layout
open Finset Matrix Shell.Chain Sum
variable {I J : Type} {n : ℕ} {L : I → ℕ} {m : Menu I n}
    [DecidableEq I] {g : Fin n → I} {P Q : Selection n} {w v : Tape I n}
    (ok : Genuine g L m) (fit : Fits g m w P) (q : J → Index L m)

/-- Cumulative record family, in no particular order inside the new batch. -/
def collect : Slots (size g P) ⊕ J → Index L m :=
  Sum.elim (fun p => pick ok fit p.1 p.2.val p.2.isLt) q

variable [Fintype I] [Fintype J]

theorem decode_keeps
    (pre : Prefix (fun j => (collect ok fit q j).1)
      (fun j => offset (collect ok fit q j))) :
    Keeps g w (decodeTape (collect ok fit q)) P := by
  intro i j pos le
  let k : Slots (size g P) := ⟨i,⟨j-1,by omega⟩⟩
  have e : decodeTape (collect ok fit q) i (j-1+1) = w i (j-1+1) :=
    (decode_get _ pre (inl k)).trans (pick_support ok fit i (j-1) k.2.isLt)
  rwa [Nat.sub_add_cancel pos] at e

theorem decode_monotone
    (pre : Prefix (fun j => (collect ok fit q j).1)
      (fun j => offset (collect ok fit q j)))
    (len : ∀ i, size g Q i = depthOf (collect ok fit q) i) :
    ∀ i, size g P i ≤ size g Q i := by
  intro i
  rw [len]
  by_contra! lt
  let k : Slots (size g P) := ⟨i,⟨_,lt⟩⟩
  exact (lt_irrefl _) ((decode_prefix _ pre _ _).mpr ⟨inl k,rfl,rfl⟩)

omit [Fintype I] [Fintype J] in
theorem fresh_level
    (pre : Prefix (fun j => (collect ok fit q j).1)
      (fun j => offset (collect ok fit q j))) (j : J) :
    size g P (q j).1 ≤ offset (q j) := by
  by_contra! lt
  let k : Slots (size g P) := ⟨(q j).1,⟨_,lt⟩⟩
  have eq : inl k = (inr j : Slots (size g P) ⊕ J) := pre.1 rfl
  contradiction

/-- Every new key lies in the suffix of its block. Conversely every suffix
slot is present, since it is covered and cannot have come from the old tape. -/
theorem decode_append (nd : ∀ i j, (m i j).Nodup)
    (pre : Prefix (fun j => (collect ok fit q j).1)
      (fun j => offset (collect ok fit q j)))
    (len : ∀ i, size g Q i = depthOf (collect ok fit q) i)
    (next : Fits g m v Q) (eq : v = decodeTape (collect ok fit q)) :
    ∃ e : J ≃ Slots (gap (size g P) (size g Q)),
      ∀ j, advanceIndex ok next (size g P) (e j) = q j := by
  have lo := fresh_level ok fit q pre
  have hi (j : J) : offset (q j) < size g Q (q j).1 := by
    rw [len]
    exact within_depth (collect ok fit q) (inr j)
  let f : J → Slots (gap (size g P) (size g Q)) := fun j =>
    ⟨(q j).1,⟨offset (q j) - size g P (q j).1,by
      unfold gap
      have := lo j
      have := hi j
      omega⟩⟩
  have hit (j : J) : advanceIndex ok next (size g P) (f j) = q j := by
    have he : size g P (q j).1 + (f j).2.val = offset (q j) := Nat.add_sub_of_le (lo j)
    apply record_eq nd
    · rfl
    · exact he
    · unfold advanceIndex
      rw [pick_support]
      change v (q j).1 (size g P (q j).1 + (f j).2.val + 1) = _
      rw [eq,he]
      exact decode_get _ pre (inr j)
  have inj : Function.Injective f := by
    intro j k e
    have e' : q j = q k := (hit j).symm.trans ((congrArg _ e).trans (hit k))
    exact Sum.inr.inj (pre.1 (a₁ := inr j) (a₂ := inr k) (congrArg
      (fun p : Index L m => (p.1,offset p)) e'))
  have sur : Function.Surjective f := by
    rintro ⟨i,t⟩
    have lt := t.isLt
    unfold gap at lt
    have hs : size g P i + t.val < depthOf (collect ok fit q) i := by
      rw [← len]
      omega
    obtain ⟨j,hj,he⟩ := (decode_prefix _ pre _ _).mp hs
    rcases j with ⟨b,k⟩|j
    · change b = i at hj
      subst b
      change k.val = size g P i + t.val at he
      omega
    · change (q j).1 = i at hj
      change offset (q j) = size g P i + t.val at he
      subst i
      refine ⟨j,Sigma.ext rfl (heq_of_eq (Fin.ext ?_))⟩
      change offset (q j) - size g P (q j).1 = t.val
      omega
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,hit⟩

/-- Allow arbitrary ordering of the new singletons. The updated mask
remembers their set, while the inverse witnesses their exact reindexing. -/
theorem decode_sources {r : ℕ} {W : Finset (Fin r)} (src : J → Fin r)
    (mem : ∀ j, src j ∈ W) (inj : Function.Injective src) :
    let Y := W \ univ.image src
    Y ⊆ W ∧ ∃ e : J ≃ ↥(W \ Y), ∀ j, (e j).val = src j := by
  intro Y
  let f : J → ↥(W \ Y) := fun j =>
    ⟨src j,mem_sdiff.mpr ⟨mem j,fun h =>
      (mem_sdiff.mp h).2 (mem_image_of_mem src (mem_univ j))⟩⟩
  have sur : Function.Surjective f := by
    intro z
    obtain ⟨memZ,no⟩ := mem_sdiff.mp z.property
    have yes : z.val ∈ univ.image src := by
      by_contra ne
      exact no (mem_sdiff.mpr ⟨memZ,ne⟩)
    obtain ⟨j,_,hj⟩ := mem_image.mp yes
    exact ⟨j,Subtype.ext hj⟩
  exact ⟨sdiff_subset,Equiv.ofBijective f ⟨fun _ _ e => inj (congrArg Subtype.val e),sur⟩,
    fun _ => rfl⟩

end UMP.HI.Face.Stair.Layout
