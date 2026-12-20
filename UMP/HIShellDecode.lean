import UMP.HIShellIndexRun

/-!
# Decoding selected physical records

Read precisely the records selected by a minor. The supremum is the
height in each block (including empty blocks). Unions below are over
the finite domain of a selected family. Under the prefix invariant,
at most one record contributes at any given step. No search through
other supports is needed.
-/
namespace UMP.HI.Face.Stair.Layout
open Finset Matrix Shell.Chain Sum
variable {I J : Type} {n : ℕ} {L : I → ℕ} {m : Menu I n}
    [DecidableEq I] {g : Fin n → I} {Q : Selection n} {w : Tape I n}

theorem entries_nodup {l : List (Selection n)} (h : l.Nodup) : (entries l).Nodup := by
  cases l with
  | nil => simp [entries]
  | cons a t => simpa [entries] using h

omit [DecidableEq I] in
/-- Equality of the block, step and stored support pins down the
physical address, including at a dummy. -/
theorem record_eq (nd : ∀ i j, (m i j).Nodup) {p q : Index L m}
    (i : p.1 = q.1) (j : offset p = offset q) (e : support p = support q) : p = q := by
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨d,f,k⟩
  change a = d at i
  subst d
  change b.val = f.val at j
  have same : b = f := Fin.ext j
  subst f
  have v : c = k := List.nodup_iff_injective_get.mp (entries_nodup (nd a (b.val+1))) e
  subst k
  rfl

theorem pick_of_record (ok : Genuine g L m) (fit : Fits g m w Q)
    (nd : ∀ i j, (m i j).Nodup) (p : Index L m)
    (hj : offset p < size g Q p.1) (hp : w p.1 (offset p+1) = support p) :
    pick ok fit p.1 (offset p) hj = p :=
  record_eq nd rfl rfl ((pick_support ok fit _ _ hj).trans hp)

variable [Fintype J] (q : J → Index L m)

/-- Number of occupied levels when the keys form a prefix. -/
def depthOf (i : I) : ℕ :=
  univ.sup fun j => if (q j).1 = i then offset (q j) + 1 else 0

def decodeTape : Tape I n := fun i k =>
  univ.biUnion fun j =>
    if (q j).1 = i ∧ offset (q j) + 1 = k then support (q j) else ∅

theorem within_depth (j : J) : offset (q j) < depthOf q (q j).1 :=
  Finset.lt_sup_iff.mpr ⟨j,mem_univ _,by simp⟩

theorem decode_prefix (pre : Prefix (fun j => (q j).1) (fun j => offset (q j)))
    (i : I) (k : ℕ) :
    k < depthOf q i ↔ ∃ j, (q j).1 = i ∧ offset (q j) = k := by
  constructor
  · intro lt
    obtain ⟨j,_,hj⟩ := Finset.lt_sup_iff.mp lt
    split at hj
    · rename_i hi
      by_cases e : offset (q j) = k
      · exact ⟨j,hi,e⟩
      obtain ⟨p,hp,hk⟩ := Prefix.earlier _ _ pre j k (show k < offset (q j) by omega)
      exact ⟨p,hp.trans hi,hk⟩
    · omega
  · rintro ⟨j,rfl,rfl⟩
    exact within_depth q j

theorem decode_get (pre : Prefix (fun j => (q j).1) (fun j => offset (q j))) (j : J) :
    decodeTape q (q j).1 (offset (q j)+1) = support (q j) := by
  ext a
  rw [decodeTape,mem_biUnion]
  constructor
  · rintro ⟨k,_,h⟩
    split at h
    · rename_i e
      have eq : k = j := pre.1 (Prod.ext e.1 (Nat.succ.inj e.2))
      exact eq ▸ h
    · contradiction
  · exact fun h => ⟨j,mem_univ _,by simpa using h⟩

/-- The terminal menu membership is the part that requires the determinant.
It is produced for the combined family by successful_records. -/
def Terminal : Prop :=
  ∀ j, (¬ ∃ k, (q j).1 = (q k).1 ∧ offset (q j)+1 = offset (q k)) →
    support (q j) ∈ m (q j).1 (offset (q j)+1)

theorem decode_top (pre : Prefix (fun j => (q j).1) (fun j => offset (q j)))
    (term : Terminal q) (i : I) (pos : 0 < depthOf q i) :
    decodeTape q i (depthOf q i) ∈ m i (depthOf q i) := by
  obtain ⟨j,hj,eq⟩ := (decode_prefix q pre i (depthOf q i-1)).mp (by omega)
  have last : offset (q j) + 1 = depthOf q i := by omega
  have mem := term j (by
    rintro ⟨k,hk,he⟩
    have lt := within_depth q k
    rw [← hk,hj] at lt
    omega)
  rw [← decode_get q pre,hj,last] at mem
  exact mem

theorem decode_zero (i : I) : decodeTape q i 0 = ∅ := by
  ext
  simp [decodeTape]

variable [Fintype I]

def decodeSupport : Selection n := univ.biUnion fun i => decodeTape q i (depthOf q i)

theorem decode_parts (ok : Genuine g L m)
    (pre : Prefix (fun j => (q j).1) (fun j => offset (q j))) (term : Terminal q)
    (i : I) :
    part g (decodeSupport q) i = decodeTape q i (depthOf q i) ∧
    size g (decodeSupport q) i = depthOf q i := by
  have localData (a : I) : decodeTape q a (depthOf q a) ⊆ block g a ∧
      (decodeTape q a (depthOf q a)).card = depthOf q a := by
    rcases Nat.eq_zero_or_pos (depthOf q a) with h|h
    · simp [h,decode_zero]
    exact (ok _ _ _ (decode_top q pre term a h)).2.2
  have eq : part g (decodeSupport q) i = decodeTape q i (depthOf q i) := by
    ext a
    rw [part,mem_inter,decodeSupport,mem_biUnion]
    constructor
    · rintro ⟨⟨j,_,hj⟩,hi⟩
      have e : j = i := (mem_filter.mp ((localData j).1 hj)).2.symm.trans
        (mem_filter.mp hi).2
      exact e ▸ hj
    · exact fun h => ⟨⟨i,mem_univ _,h⟩,(localData i).1 h⟩
  exact ⟨eq,(congrArg card eq).trans (localData i).2⟩

theorem decode_fits (ok : Genuine g L m)
    (pre : Prefix (fun j => (q j).1) (fun j => offset (q j))) (term : Terminal q) :
    Fits g m (decodeTape q) (decodeSupport q) := by
  have eq := decode_parts q ok pre term
  refine ⟨?_,?_,?_⟩
  · intro i pos
    rw [(eq i).2] at pos
    rw [(eq i).1,(eq i).2]
    exact decode_top q pre term i pos
  · intro i j pos le
    rw [(eq i).2] at le
    obtain ⟨k,hk,ek⟩ := (decode_prefix q pre i (j-1)).mp (by omega)
    have last : offset (q k) + 1 = j := by omega
    have mem : support (q k) ∈ entries (m (q k).1 (offset (q k)+1)) := List.get_mem _ _
    rw [← decode_get q pre,hk,last] at mem
    exact (entries_mem _ _).mp mem
  · intro i _
    rw [(eq i).1,(eq i).2]

end UMP.HI.Face.Stair.Layout
