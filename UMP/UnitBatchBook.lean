import UMP.UnitBatchRows

/-! # Physical row ownership and the two-column test on a live mask -/

namespace UMP.UnitBatch
open Augment Dictionary UnitPhase Finset
variable {F : Type} [Field F] {r n : ℕ} {A M : PairMatrix F r n} {i : Fin n} {x y : Fin r}

structure Book (r n : ℕ) where
  live : Vector Bool r
  history : List (Fin n × Fin r × Fin r)

namespace Book
def empty (r n : ℕ) : Book r n := ⟨Vector.replicate r true, []⟩

def chosen (a : Book r n) := (a.history.map Prod.fst).toFinset

def active (a : Book r n) := univ.filter (fun z : Fin r => a.live[z.val])

def slot (a : Book r n) (i : Fin n) (d : Bool) :=
  (a.history.find? (fun w => w.1 == i)).map (fun w => if d then w.2.2 else w.2.1)

def next (a : Book r n) (i : Fin n) (x y : Fin r) : Book r n :=
  ⟨Vector.ofFn (fun z => decide (z ≠ x ∧ z ≠ y) && a.live[z.val]), (i,x,y) :: a.history⟩

@[simp] theorem mem (a : Book r n) (z : Fin r) :
    z ∈ a.active ↔ a.live[z.val] = true := by simp [active]

@[simp] theorem active_empty : (empty r n).active = univ := by
  ext
  simp [empty]

@[simp] theorem chosen_empty : (empty r n).chosen = ∅ := rfl

@[simp] theorem chosen_next (a : Book r n) : (a.next i x y).chosen = insert i a.chosen := by
  simp [next,chosen]

@[simp] theorem active_next (a : Book r n) :
    (a.next i x y).active = (a.active.erase x).erase y := by
  ext z
  simp [next]
  tauto

@[simp] theorem slot_next (a : Book r n) (d : Bool) :
    (a.next i x y).slot i d = some (if d then y else x) := by
  simp [slot,next]

theorem slot_ne (a : Book r n) (d : Bool) {j : Fin n} (e : j ≠ i) :
    (a.next i x y).slot j d = a.slot j d := by
  simp [slot,next,e.symm]
end Book

structure Correct (A M : PairMatrix F r n) (a : Book r n) : Prop where
  basis : Completed A a.chosen a.active
  singles : ∀ z ∈ a.active, Knows A a.chosen a.active M z none
  held : ∀ j ∈ a.chosen, ∀ b, ∃ z, a.slot j b = some z ∧ z ∉ a.active ∧
    Knows A a.chosen a.active M z (some (j,b))

namespace Correct
variable {a : Book r n}

theorem start (A : PairMatrix F r n) : Correct A A (Book.empty r n) := by
  constructor
  · rw [Book.chosen_empty,Book.active_empty]
    exact initial A
  · intro z _
    rw [Book.chosen_empty,Book.active_empty]
    exact Knows.start A z
  · simp

theorem valid (h : Correct A M a) : Valid h.basis M :=
  fun z i b => Knows.single h.basis z (h.singles z z.property) (i,b)

theorem step (h : Correct A M a) (fresh : i ∉ a.chosen)
    (hx : x ∈ a.active) (hy : y ∈ a.active) (d : delta M i x y ≠ 0) :
    Correct A (mix M i x y) (a.next i x y) := by
  have kx := h.singles x hx
  have ky := h.singles y hy
  have ne : x ≠ y := by rintro rfl; exact d (by simp [delta])
  constructor
  · rw [Book.chosen_next,Book.active_next]
    apply (hit_step h.basis fresh (x := ⟨x,hx⟩) (y := ⟨y,hy⟩) _).next
    unfold Hit Root.Cross
    rw [← h.valid,← h.valid,← h.valid,← h.valid]
    exact sub_ne_zero.mp d
  · intro z hz
    rw [Book.active_next] at hz
    obtain ⟨zy,hz⟩ := mem_erase.mp hz
    obtain ⟨zx,hz⟩ := mem_erase.mp hz
    rw [Book.chosen_next, Book.active_next]
    simpa only [renew,ite_eq_right zx,ite_eq_right zy] using
      (h.singles z hz).change kx ky d (by simp) (fun _ => rfl)
  · intro j hj b
    rw [Book.chosen_next] at hj
    rcases mem_insert.mp hj with eq|old
    · subst j
      cases b
      · refine ⟨x,Book.slot_next _ false,by simp,?_⟩
        rw [Book.chosen_next,Book.active_next]
        simpa [renew] using kx.change kx ky d (by simp) (fun _ => rfl)
      · refine ⟨y,Book.slot_next _ true,by simp,?_⟩
        rw [Book.chosen_next,Book.active_next]
        simpa [renew,ne.symm] using ky.change kx ky d (by simp) (fun _ => rfl)
    · obtain ⟨z,slot,off,kz⟩ := h.held j old b
      have ji : j ≠ i := by rintro rfl; contradiction
      have zx : z ≠ x := by rintro rfl; contradiction
      have zy : z ≠ y := by rintro rfl; contradiction
      refine ⟨z,(Book.slot_ne a b ji).trans slot,?_,?_⟩
      · rw [Book.active_next]
        exact fun hz => off (mem_of_mem_erase (mem_of_mem_erase hz))
      · rw [Book.chosen_next, Book.active_next]
        simpa [renew,zx,zy] using kz.change kx ky d (by simp [ji]) (by simp [zx,zy])

end Correct

variable [DecidableEq F]

def masked (a : Book r n) (u : Fin r → F) (z : Fin r) := if a.live[z.val] then u z else 0

def seek (a : Book r n) (u v : Fin r → F) :=
  Root.scan (List.finRange r) (masked a u) (masked a v) id

theorem seek_spec {a : Book r n} (h : Correct A M a) (fresh : i ∉ a.chosen) :
    match seek a (fun z => M z (i,false)) (fun z => M z (i,true)) with
    | none => ¬Independent A (insert i a.chosen)
    | some (x,y) => x ∈ a.active ∧ y ∈ a.active ∧ delta M i x y ≠ 0 := by
  let u := masked a (fun z => M z (i,false))
  let v := masked a (fun z => M z (i,true))
  have spec := Root.scan_spec (List.finRange r) (by simp) u v id
  unfold seek
  change Root.ScanSpec u v id (Root.scan (List.finRange r) u v id) at spec
  change (match Root.scan (List.finRange r) u v id with
    | none => ¬Independent A (insert i a.chosen)
    | some (x,y) => x ∈ a.active ∧ y ∈ a.active ∧ delta M i x y ≠ 0)
  cases e : Root.scan (List.finRange r) u v id with
  | none =>
    rw [e] at spec
    intro good
    obtain ⟨x,y,hit⟩ := (unit_minor h.basis fresh).mp good
    refine spec ⟨x.val,y.val,?_,?_⟩
    · have hx := (Book.mem a _).mp x.property
      have hy := (Book.mem a _).mp y.property
      unfold Hit Root.Cross at hit
      rw [← h.valid, ← h.valid, ← h.valid, ← h.valid] at hit
      simpa only [Root.Cross,u,v,masked,ite_eq_left hx,ite_eq_left hy] using hit
    · intro eq
      obtain rfl := (Subtype.ext eq : x = y)
      exact hit rfl
  | some w =>
    obtain ⟨x,y⟩ := w
    rw [e] at spec
    have hit : Root.Cross u v x y := spec.1
    have active (z : Fin r) (h : Root.Incident u v z) : z ∈ a.active := by
      by_contra bad
      rw [Book.mem] at bad
      simp [u,v,masked,bad,Root.Incident] at h
    have hx := active x hit.left
    have hy := active y hit.flip.left
    refine ⟨hx,hy,sub_ne_zero.mpr ?_⟩
    simpa [Root.Cross,u,v,masked,(Book.mem a _).mp hx,(Book.mem a _).mp hy] using hit

end UMP.UnitBatch
