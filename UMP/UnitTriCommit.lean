import UMP.UnitTriFlush

/-! # Indexed rank-two updates for a panel in the length-three phase

The two key functions are physical scalar IDs (or an ID and a bit).
All routing uses dense inverse arrays. The bound includes rebuilding
the inverse arrays even when the previous update used the same order.
-/
namespace UMP.Root.UnitStep.Stack.Buffer
open Panels.Exec.Buffering Cost.ChainPanel Real

variable {R J T F : Type} [Field F] [DecidableEq F] {q h m l : ℕ}
    (seed : Rect.Seed F q h) (hq : 2 ≤ q)
    (xs : List R) (ys : List J) (kx : R → Fin m) (ky : J → Fin l)

private def measure {I : Type} : List I → ℕ × ℕ
  | [] => (0,1)
  | _ :: xs =>
    let z := measure xs
    (z.1+1,z.2+3)

private theorem measure_spec {I : Type} (xs : List I) :
    measure xs = (xs.length,1+3*xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [measure,ih]
    omega

/-- The two factors for the new pivot are built from the same input
buffer. At the triangular boundary they join the current product. -/
def indexedCommit (s : Buffer R J F) (i j : J) (e f : R) : Buffer R J F × ℕ :=
  let a := makeIndex kx xs
  let b := makeIndex ky ys
  let t := measure s.tail
  let u := Gather.packedTicket xs ys a.1 b.1 s i j e f
  let g := a.2+b.2+t.2+(measure xs).2+(measure ys).2+u.2+6
  if t.1 = 2*s.full then
    let z := Gather.flush xs ys u.1 seed hq a.1 b.1
    (⟨z.1,[],s.full+1⟩,g+z.2+2)
  else (⟨s.base,u.1.factors,s.full⟩,g)

variable [DecidableEq R] [DecidableEq J]

theorem indexedCommit_eq (hx : ∀ x, x ∈ xs) (hy : ∀ v, v ∈ ys)
    (hkx : Function.Injective kx) (hky : Function.Injective ky)
    (s : Buffer R J F) (i j : J) (e f : R) :
    (indexedCommit seed hq xs ys kx ky s i j e f).1 = commit xs ys s i j e f := by
  have w : 0 < (ticket xs ys s i j e f).width := by simp [ticket,Ticket.width]
  simp only [indexedCommit,measure_spec,(makeIndex_spec kx hkx xs).1,
    (makeIndex_spec ky hky ys).1,Gather.packedTicket_eq xs ys hx hy]
  split
  · rename_i eq
    dsimp only
    rw [Gather.flush_eq xs ys _ seed hq hx hy w]
    simp only [ticket,
      commit,eq,ite_true,cache_eq]
    rfl
  · rename_i miss
    simp only [commit,miss,ite_false,ticket]

theorem indexedCommit_le (hx : ∀ x, x ∈ xs) (hy : ∀ v, v ∈ ys)
    (hkx : Function.Injective kx) (hky : Function.Injective ky)
    (s : Buffer R J F) (i j : J) (e f : R) :
    (indexedCommit seed hq xs ys kx ky s i j e f).2 ≤
      1000*(m+l+xs.length+ys.length+1)*(s.tail.length+1) +
      (if s.tail.length = 2*s.full then
        1000*(xs.length*ys.length) + 3*((ticket xs ys s i j e f).execute xs ys seed hq).work
       else 0) := by
  let ix := fun x => xs.idxOf x
  let iy := fun v => ys.idxOf v
  let u := ticket xs ys s i j e f
  have ha : 0 < xs.length := Nat.zero_lt_of_lt (List.idxOf_lt_length_of_mem (hx e))
  have hw : 0 < u.width := by simp [u,ticket,Ticket.width]
  have w : u.width = s.tail.length+2 := rfl
  have p := Gather.packedTicket_le xs ys ix iy s i j e f
  have z := Gather.flush_le xs ys u seed hq ix iy ha hw
  rw [w] at z
  simp only [indexedCommit,measure_spec,(makeIndex_spec kx hkx xs).1,
    (makeIndex_spec ky hky ys).1,(makeIndex_spec kx hkx xs).2,
    (makeIndex_spec ky hky ys).2,Gather.packedTicket_eq xs ys hx hy]
  dsimp only [ix,iy,u] at p z
  split <;> dsimp only <;>
    nlinarith only [p,z,Nat.zero_le m,Nat.zero_le l,Nat.zero_le xs.length,Nat.zero_le ys.length,
      Nat.zero_le s.tail.length, Nat.zero_le (m*s.tail.length),Nat.zero_le (l*s.tail.length),
      Nat.zero_le (xs.length*s.tail.length),Nat.zero_le (ys.length*s.tail.length),
      Nat.zero_le (xs.length*ys.length)]

/-- This recurrence follows the returned numerical buffer of each update.
The journal and the mathematical commit only occur in the proof. -/
def commitFees : Buffer R J F → List (Path J (Path R T)) → ℕ
  | _, [] => 0
  | s, ((i,j),((e,f),_)) :: ps =>
    let z := indexedCommit seed hq xs ys kx ky s i j e f
    z.2 + commitFees z.1 ps

private theorem sequence_aux (hx : ∀ x, x ∈ xs) (hy : ∀ v, v ∈ ys)
    (hkx : Function.Injective kx) (hky : Function.Injective ky)
    (s : Buffer R J F) (ps : List (Path J (Path R T))) {t L : ℕ} (h : s.Sync t)
    (le : t+ps.length ≤ L) :
    (commitFees seed hq xs ys kx ky s ps : ℝ) ≤
      5000 * (↑(m+l+xs.length+ys.length+1):ℝ) * ps.length * √(1+(L:ℝ)) +
      1000 * (↑(xs.length*ys.length):ℝ) * (journal xs ys s ps).length +
      3*(work seed hq xs ys (journal xs ys s ps):ℝ) := by
  induction ps generalizing s t with
  | nil => simp [commitFees,journal,work]
  | cons a ps ih =>
    rcases a with ⟨⟨i,j⟩,⟨⟨e,f⟩,_⟩⟩
    rw [List.length_cons] at le
    have tail := ih _ (h.next xs ys i j e f) (by omega)
    have unit : (↑(1000*(m+l+xs.length+ys.length+1)*(s.tail.length+1):ℕ):ℝ) ≤
        5000 * (↑(m+l+xs.length+ys.length+1):ℝ) * √(1+(L:ℝ)) := by
      have b := read_bound (i := t) (t := L) (by omega)
      rw [h.2,Nat.cast_mul,Nat.cast_mul,Nat.cast_add (2*_),Nat.cast_mul,Nat.cast_one,
        Nat.cast_ofNat,Nat.cast_ofNat]
      linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ)
        (m+l+xs.length+ys.length+1))]
    have cap := Nat.cast_le (α := ℝ) |>.mpr
      (indexedCommit_le seed hq xs ys kx ky hx hy hkx hky s i j e f)
    rw [Nat.cast_add] at cap
    have pivot := cap.trans (add_le_add unit le_rfl)
    rw [commitFees,indexedCommit_eq seed hq xs ys kx ky hx hy hkx hky,Nat.cast_add,journal]
    split
    · rename_i full
      rw [ite_eq_left full] at pivot
      simp only [work,List.map_cons,List.sum_cons,Ticket.eager_eq,List.length_cons,
        Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at tail pivot ⊢
      linarith only [tail,pivot]
    · rename_i miss
      rw [ite_eq_right miss,Nat.cast_zero,add_zero] at pivot
      rw [List.length_cons,Nat.cast_add ps.length,Nat.cast_one]
      linarith only [tail,pivot]

theorem indexed_sequence_le (hx : ∀ x, x ∈ xs) (hy : ∀ v, v ∈ ys)
    (hkx : Function.Injective kx) (hky : Function.Injective ky)
    (A : J → R → F) (ps : List (Path J (Path R T))) :
    (commitFees seed hq xs ys kx ky (start A) ps : ℝ) ≤
      (5000 * (↑(m+l+xs.length+ys.length+1):ℝ) * ps.length +
        2000*(↑(xs.length*ys.length):ℝ))*√(1+(ps.length:ℝ)) +
      3*(work seed hq xs ys (journal xs ys (start A) ps):ℝ) := by
  have h := sequence_aux seed hq xs ys kx ky hx hy hkx hky (start A) ps
    (start_sync A) (L := ps.length) (by omega)
  have len : (journal xs ys (start A) ps).length = (after ps.length).flushed := by
    simpa only [List.length_map,widths,List.length_range] using
      congrArg List.length (journal_start xs ys A ps)
  rw [len] at h
  linarith only [h,mul_le_mul_of_nonneg_left (flush_bound ps.length)
    (Nat.cast_nonneg (α := ℝ) (xs.length*ys.length))]

end UMP.Root.UnitStep.Stack.Buffer
