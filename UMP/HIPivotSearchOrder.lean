import UMP.HIPivotOrder

/-!
# Search order across an ordinary numerical insertion

Lemma 4.18, Case 2. Prove SO1 and SO2 for the order obtained by
placing the tip immediately after the predecessor, redirecting the
appropriate parents and appending the newly labeled old vertices.
The argument uses the old invariants, including entry and ancestry,
and checks adjacency in the actual updated matrix.
-/

namespace UMP.HI

variable {V F : Type} [Field F] [DecidableEq V] {A : V → V → F}
  {d : Step2 V} {base : V → Bool} {x y : V}

/-- The old predecessor loses every old contact in the block, dual
to the retiring vertex losing every contact outside the block. -/
theorem Step2.Valid.noPred (v : d.Valid base A) (hx : d.old x) (hi : d.inside x = true) :
    ¬Adj (d.after A) d.c x := by
  have nz := v.ins.nz
  cases e : d.tipRow
  · rw [v.preserved.col (v.side.trans e),Step2.old_old hx v.old_c]
    simp [Step2.copy,e] at nz
    simp [Step2.copy,Frozen.Insertion.insert,Frozen.Insertion.copiedColumn,
      Frozen.Insertion.copiedRow,e,hi,v.pred,mul_assoc,inv_mul_cancel₀ nz]
  · rw [v.preserved.row (v.side.trans e),Step2.old_old v.old_c hx]
    simp [Step2.copy,e] at nz
    simp [Step2.copy,Frozen.Insertion.insert,Frozen.Insertion.copiedColumn,
      Frozen.Insertion.copiedRow,e,hi,v.pred,mul_inv_cancel₀ nz]

namespace Model

variable {S : Type} {m : Model S V} {s t : S} {o n : Tree V}

/-- Data describing the order update only. No edge information is
included, in particular no post-pivot search-order conditions. -/
structure Step3 (d : Step2 V) (o n : Tree V) : Prop where
  known : ∀ x, n.known x → (d.old x ∧ o.known x) ∨ x = d.bud ∨ x = d.tip
  old : ∀ x, o.labeled x → d.old x
  upper : ∀ x, d.old x → o.known x → n.upper x = o.upper x
  bud : n.upper d.bud = d.bud
  first : n.parent d.bud = d.c
  second : n.parent d.tip = d.c
  redirect : ∀ x, d.old x → o.known x → n.parent x =
    if d.inside x = true ∧ o.parent x = d.c then d.tip else o.parent x
  keep : ∀ x y, o.labeled x → o.labeled y → o.rank x ≤ o.rank y → n.rank x ≤ n.rank y
  after : n.rank d.c ≤ n.rank d.tip
  next : ∀ y, o.labeled y → o.rank d.c < o.rank y → n.rank d.tip ≤ n.rank y
  append : ∀ y, n.labeled y → ¬o.labeled y → y ≠ d.tip →
    n.rank d.tip ≤ n.rank y ∧ ∀ z, o.labeled z → n.rank z ≤ n.rank y

/-- For an old vertex and a previously labeled partner there is only
one possible orientation of a new contact. -/
theorem Ordered.oldPartner (ord : m.Ordered s A o) (br : m.Branch s o d)
    (up : Step3 d o n) (hx : d.old x) (ly : o.labeled y)
    (edge : Adj (d.after A) x y) :
    Adj A x y ∨ (d.inside x = true ∧ o.parent x = d.c ∧ Adj A d.g y) := by
  by_cases old : Adj A x y
  · exact .inl old
  rcases Step2.added hx (up.old y ly) edge old with a | a
  · exact .inr ⟨a.1,(ord.child br hx a.1 a.2.2.1).1,a.2.2.2⟩
  · exact ((ord.child br (up.old _ ly) a.1 a.2.2.1).2.2 ly).elim

theorem Ordered.so1_old (ord : m.Ordered s A o) (br : m.Branch s o d)
    (v : d.Valid base A) (up : Step3 d o n) (hx : d.old x) (kx : o.known x)
    (ly : o.labeled y) (edge : Adj (d.after A) x y) : n.rank (n.parent x) ≤ n.rank y := by
  have prior : o.rank (o.parent x) ≤ o.rank y := by
    rcases ord.oldPartner br up hx ly edge with a | ⟨_,px,gy⟩
    · exact ord.so1 _ _ kx ly a
    · have pg := (ord.child br v.old_g v.gone v.arc.symm).1
      rw [px,← pg]
      exact ord.so1 _ _ (br.ancestor _ v.old_g v.gone).1 ly gy
  rw [up.redirect x hx kx]
  split
  · next redir =>
    apply up.next y ly
    rw [redir.2] at prior
    refine lt_of_le_of_ne prior ?_
    intro eq
    have ey := ord.unique _ _ br.root ly eq
    exact v.noPred hx redir.1 (ey.symm ▸ edge.symm)
  · exact up.keep _ _ (ord.pred _ kx) ly prior

theorem Ordered.step_so1 (ord : m.Ordered s A o) (br : m.Branch s o d)
    (v : d.Valid base A) (up : Step3 d o n) (kx : n.known x)
    (ly : n.labeled y) (edge : Adj (d.after A) x y) : n.rank (n.parent x) ≤ n.rank y := by
  by_cases old : o.labeled y
  · rcases up.known x kx with ⟨hx,k⟩ | rfl | rfl
    · exact ord.so1_old br v up hx k old edge
    · rw [up.first]
      apply up.keep _ _ br.root old
      have pg := (ord.child br v.old_g v.gone v.arc.symm).1
      rw [← pg]
      exact ord.so1 _ _ (br.ancestor _ v.old_g v.gone).1 old ((v.bud (up.old y old)).mp edge).2
    · obtain ⟨inside,e⟩ := (v.tip (up.old _ old)).mp edge
      exact ((ord.child br (up.old _ old) inside e.symm).2.2 old).elim
  by_cases tip : y = d.tip
  · subst y
    rcases up.known x kx with ⟨hx,k⟩ | rfl | rfl
    · obtain ⟨inside,e⟩ := (v.tip hx).mp edge.symm
      have px := (ord.child br hx inside e.symm).1
      rw [up.redirect _ hx k,ite_eq_left (And.intro inside px)]
    · rw [up.first]
      exact up.after
    · rw [up.second]
      exact up.after
  obtain ⟨ltip,lold⟩ := up.append _ ly old tip
  rcases up.known x kx with ⟨hx,k⟩ | rfl | rfl
  · rw [up.redirect _ hx k]
    split
    · exact ltip
    · exact lold _ (ord.pred _ k)
  · rw [up.first]
    exact lold _ br.root
  · rw [up.second]
    exact lold _ br.root

theorem Ordered.step_so2 (ord : m.Ordered s A o) (br : m.Branch s o d)
    (v : d.Valid base A) (up : Step3 d o n)
    (apart : ∀ a b, m.separate t a b = true → m.separate s a b = true)
    (kx : n.known x) (sep : m.separate t x (n.parent x) = true)
    (edge : Adj (d.after A) x (n.parent x)) : n.upper x = x := by
  rcases up.known x kx with ⟨hx,k⟩ | rfl | rfl
  · rw [up.upper _ hx k]
    rw [up.redirect x hx k] at sep edge
    by_cases h : d.inside x = true ∧ o.parent x = d.c
    · rw [ite_eq_left h] at edge
      exact (ord.child br hx h.1 ((v.tip hx).mp edge.symm).2.symm).2.1
    · rw [ite_eq_right h] at sep edge
      rcases ord.oldPartner br up hx (ord.pred _ k) edge with was | ⟨inside,eq,_⟩
      · exact ord.so2 _ k (apart _ _ sep) was
      · exact (h ⟨inside,eq⟩).elim
  · exact up.bud
  · rw [up.second] at edge
    exact (v.no_tip v.pred edge).elim

end Model
end UMP.HI
