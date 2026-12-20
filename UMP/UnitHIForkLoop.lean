import UMP.UnitHIForkCode

/-! # Exact fork exits and a fee proportional to the arrivals

Ascent stops at the common block. Each further iteration would have
needed another unlabelled name in one of the remaining arms. -/
namespace UMP.UnitCost.HIFork
open HI HI.Config Finset
variable {F V : Type} {n r m : ℕ} {s : State V F}
    {x y u v : V} {p q : List V}

private theorem finish (a : ToJoint s u x p) (b : ToJoint s v y q)
    (w : Walks s) (same : s.block u = s.block v)
    (apart : ∀ i ∈ p, ∀ j ∈ q, s.block i ≠ s.block j)
    (done : s.block x = s.block y) : x = u ∧ y = v := by
  rcases a.endpt w with ⟨_,e⟩|hx <;> rcases b.endpt w with ⟨_,g⟩|hy
  · exact ⟨e,g⟩
  · exact (b.away y hy (same.symm.trans ((congrArg s.block e.symm).trans done))).elim
  · exact (a.away x hx (same.trans ((congrArg s.block g.symm).trans done.symm))).elim
  · exact (apart x hx y hy done).elim

variable [Field F] [DecidableEq F] [DecidableEq V] [Fintype V]
    {c : Config V} (A : PairMatrix F r n) (e : V ≃ Fin m)

def loop (T : Array Row) (j : Pair) (l : List ℕ) (x y : V) :=
  stopping (fun i z => step.run A (((T,j),i),z)) l (ids e x y)

theorem loop_spec (bank : c.Bank) (ok : c.ChartSource s)
    (lu : s.labeled u = true) (lv : s.labeled v = true)
    (same : s.block u = s.block v) (j : Pair) (l : List ℕ)
    (a : ToJoint s u x p) (b : ToJoint s v y q)
    (apart : ∀ i ∈ p, ∀ k ∈ q, s.block i ≠ s.block k)
    (fuel : (incoming s p).card + (incoming s q).card ≤ l.length) :
    let z := loop A e (view e c s) j l x y
    z.1 = ids e u v ∧ z.2 ≤ 403*((incoming s p).card + (incoming s q).card + 1) := by
  induction l generalizing x y p q with
  | nil =>
    have done : s.block x = s.block y := by
      by_contra diff
      rcases pushRight bank ok a b lu lv same diff with ⟨first,last⟩
      cases dir : c.moveRight s x y with
      | true =>
        obtain ⟨_,_,q',_,_,lt⟩ := b.climb (first dir) bank ok
        simp only [List.length_nil] at fuel
        omega
      | false =>
        obtain ⟨_,_,p',_,_,lt⟩ := a.climb (last dir) bank ok
        simp only [List.length_nil] at fuel
        omega
    obtain ⟨e₁,e₂⟩ := finish a b ok.2.2.1.walks same apart done
    rw [e₁,e₂]
    exact ⟨rfl,by change 1 ≤ _; omega⟩
  | cons i l ih =>
    obtain ⟨eq,fee⟩ := step_spec A e c s j i x y
    dsimp only [loop,stopping]
    rw [eq]
    by_cases done : s.block x = s.block y
    · obtain ⟨e₁,e₂⟩ := finish a b ok.2.2.1.walks same apart done
      simp only [ite_eq_left done,ite_true]
      exact ⟨by rw [e₁,e₂],by omega⟩
    · obtain ⟨first,last⟩ := pushRight bank ok a b lu lv same done
      rw [ite_eq_right done]
      simp only [Bool.false_eq_true,ite_false]
      simp only [List.length_cons] at fuel
      cases dir : c.moveRight s x y with
      | true =>
        obtain ⟨_,_,q',next,sub,lt⟩ := b.climb (first dir) bank ok
        obtain ⟨ret,cost⟩ := ih a next (fun i h k g => apart i h k (sub g)) (by omega)
        simp only [ite_true]
        unfold loop at ret cost
        exact ⟨ret,by omega⟩
      | false =>
        obtain ⟨_,_,p',next,sub,lt⟩ := a.climb (last dir) bank ok
        obtain ⟨ret,cost⟩ := ih next b (fun i h k g => apart i (sub h) k g) (by omega)
        simp only [Bool.false_eq_true,ite_false]
        unfold loop at ret cost
        exact ⟨ret,by omega⟩

end UMP.UnitCost.HIFork
