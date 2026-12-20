import UMP.UnitQueueBuffer

/-! # Copying an array preserves exactly its initialized prefix -/
namespace UMP.UnitSearch.Queues
variable {V X : Type}


namespace Buffer
variable (b : Buffer X)

theorem beyond {i : ℕ} (h : b.used ≤ i) : b.peek i = none := by
  simp [peek,not_lt.mpr h]

theorem peek_push (x : X) (i : ℕ) :
    (b.push x).1.peek i = if i = b.used then some x else b.peek i := by
  rcases lt_trichotomy i b.used with l|e|h
  · have lt := l.trans_le b.fits
    have big : i < 2*b.used+1 := by omega
    rw [peek,pushed,ite_eq_left (by omega),ite_eq_right l.ne,peek,ite_eq_left l]
    unfold push
    split
    · simp [l.ne']
    simp [big,Array.getElem?_eq_getElem lt]
  · subst i
    rw [peek,pushed,ite_eq_left (by omega),ite_eq_left rfl]
    unfold push
    split
    · next h => simp [h]
    · next h =>
      have big : b.used < 2*b.used+1 := by omega
      simp [big,Array.getElem?_eq_none (le_of_not_gt h)]
  rw [beyond _ (by rw [pushed]; omega),ite_eq_right h.ne',beyond b h.le]

theorem peek_put (x : X) {i : ℕ} (lim : i < b.used) (j : ℕ) :
    (b.put i x).peek j = if j = i then some x else b.peek j := by
  rw [put,dite_eq_left lim,peek,peek]
  by_cases e : j = i
  · subst j
    simp [lim,lim.trans_le b.fits]
  simp [e,Ne.symm e]

end Buffer

end UMP.UnitSearch.Queues
