import UMP.UnitTape

/-!
# Maintaining the maximal cuts, without materializing all cuts

At the end of each round only the maximal cuts matter. The record for
an active registered name consists of the current block, its name, and
a timestamp. A registration changes just one timestamp. Old entries
at names which have ceased to be representatives need not be cleared.
-/

namespace UMP.UnitSearch
open HI HI.Config Finset

variable {V F : Type} [DecidableEq V] [Fintype V]
    {s t : State V F} {x y b : V} {k i : ℕ} {m : V → Bool} {born : V → Option ℕ}

def body (s : State V F) (b : V) := Finset.univ.filter fun x => s.block x = b ∧ x ≠ b

@[simp] theorem in_body : x ∈ body s b ↔ s.block x = b ∧ x ≠ b := by simp [body]

/-- Every cut is inside a currently registered block and those
blocks, after dropping the name, are actual cuts with their own times. -/
structure Front (born : V → Option ℕ) (s : State V F) : Prop where
  sound : ∀ b i, s.block b = b → born b = some i →
    body s b ∈ s.cuts ∧ s.tick (body s b) = i
  cover : ∀ H ∈ s.cuts, ∃ b i, s.block b = b ∧ born b = some i ∧ H ⊆ body s b
  lit : ∀ H ∈ s.cuts, ∀ x ∈ H, s.labeled x = true
  nonempty : ∀ H ∈ s.cuts, H.Nonempty
  used : ∀ b i, born b = some i → s.known b = true

/-- A mutation can only add cuts stamped by the current round. -/
structure Change (s t : State V F) (k : ℕ) : Prop where
  keep : ∀ H ∈ s.cuts, H ∈ t.cuts ∧ t.tick H = s.tick H
  fresh : ∀ H ∈ t.cuts, H ∉ s.cuts → t.tick H = k

theorem Front.start (c : Config V) (A : V → V → F) :
    Front (fun _ => none) (c.start A) := by
  constructor <;> simp [Config.start]

omit [Fintype V] [DecidableEq V] in
theorem Change.refl (s : State V F) (k : ℕ) : Change s s k :=
  ⟨fun _ h => ⟨h,rfl⟩,fun _ h miss => (miss h).elim⟩

omit [DecidableEq V] [Fintype V] in
theorem Change.same (k : ℕ) (cuts : t.cuts = s.cuts) (tick : t.tick = s.tick) :
    Change s t k := by
  constructor <;> simp [cuts,tick]
  exact fun _ h miss => (miss h).elim

theorem body_register (a : s.Register t k m b) : body t b = cut m b := by
  ext z
  rw [in_body,State.in_cut]
  cases e : m z with
  | true => simp [a.rewrite e]
  | false =>
    have ne : s.block z ≠ b := fun eq => Bool.noConfusion (e.symm.trans (a.repr _ eq))
    simp [a.stay e,ne]

theorem body_out (a : s.Register t k m b) (fix : s.block x = x) (out : m x = false) :
    body t x = body s x := by
  have ne : b ≠ x := fun eq => Bool.noConfusion ((eq ▸ a.inside : m x = true).symm.trans out)
  ext y
  rw [in_body,in_body]
  cases e : m y with
  | false => rw [a.stay e]
  | true =>
    have miss : s.block y ≠ x :=
      fun h => Bool.noConfusion (e.symm.trans ((a.whole _ _ (h.trans fix.symm)).trans out))
    simp [a.rewrite e,ne,miss]

theorem Front.register (h : Front born s) (a : s.Register t k m b)
    (known : ∀ x, s.known x = true → t.known x = true)
    (wit : ∃ z ∈ cut m b, s.labeled z = false) :
    Front (Function.update born b (some k)) t ∧ Change s t k := by
  obtain ⟨z,mz,un⟩ := wit
  have new : cut m b ∉ s.cuts :=
    fun hH => Bool.noConfusion ((h.lit _ hH z mz).symm.trans un)
  have prev (H) (mH : H ∈ s.cuts) : t.tick H = s.tick H := by
    have ne : H ≠ cut m b := fun e => new (e ▸ mH)
    simp [a.tick,ne]
  have add : cut m b ∈ t.cuts := by rw [a.cuts]; exact mem_insert_self _ _
  have fix := a.rewrite a.inside
  have bornB : Function.update born b (some k) b = some k := by simp
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩
  · intro v j fv bv
    by_cases e : v = b
    · subst v
      rw [bornB] at bv
      rw [body_register a]
      exact ⟨add,by simp [a.tick,Option.some.inj bv]⟩
    have out : m v = false := Bool.eq_false_iff.mpr fun hit => e (fv.symm.trans (a.rewrite hit))
    have old := (a.stay out).symm.trans fv
    rw [Function.update_of_ne e] at bv
    obtain ⟨prior,ti⟩ := h.sound v j old bv
    rw [body_out a old out,prev _ prior,a.cuts]
    exact ⟨mem_insert_of_mem prior,ti⟩
  · intro H mH
    rw [a.cuts] at mH
    rcases mem_insert.mp mH with rfl|prior
    · exact ⟨b,k,fix,bornB,(body_register a).symm.subset⟩
    obtain ⟨v,j,fv,bv,sub⟩ := h.cover H prior
    cases e : m v with
    | false =>
      have ne : v ≠ b := fun eq => Bool.noConfusion (e.symm.trans (eq.symm ▸ a.inside))
      exact ⟨v,j,(a.stay e).trans fv,by rw [Function.update_of_ne ne]; exact bv,
        by rw [body_out a fv e]; exact sub⟩
    | true =>
      refine ⟨b,k,fix,bornB,?_⟩
      intro w mw
      have same := (in_body.mp (sub mw)).1.trans fv.symm
      have ins := (a.whole w v same).trans e
      refine in_body.mpr ⟨a.rewrite ins,?_⟩
      rintro rfl
      exact Bool.noConfusion ((a.keep _ (h.lit H prior _ mw)).symm.trans a.bud.2)
  · intro H mH v mv
    rw [a.cuts] at mH
    rcases mem_insert.mp mH with rfl|prior
    · exact a.assign _ (State.in_cut.mp mv).1 (State.in_cut.mp mv).2
    · exact a.keep _ (h.lit H prior v mv)
  · intro H mH
    rw [a.cuts] at mH
    rcases mem_insert.mp mH with rfl|prior
    · exact ⟨z,mz⟩
    · exact h.nonempty H prior
  · intro v j bv
    by_cases eq : v = b
    · subst v; exact a.bud.1
    rw [Function.update_of_ne eq] at bv
    exact known _ (h.used v j bv)
  · intro H mH
    rw [a.cuts]
    exact ⟨mem_insert_of_mem mH,prev _ mH⟩
  · intro H mH miss
    rw [a.cuts] at mH
    rw [(mem_insert.mp mH).resolve_right miss]
    simp [a.tick]

variable [Field F] [DecidableEq F] {c : Config V}
theorem Front.plain (h : Front born s) (core : c.Core s) (u : V) (v : c.Virgin s y) :
    Front born (c.lower (c.prepare s u y) (s.path u) y none) := by
  let t := c.lower (c.prepare s u y) (s.path u) y none
  have stable (z i) (bz : born z = some i) : t.block z = s.block z := by
    have e : c.pair y z ≠ true := fun hit => Bool.noConfusion
      ((h.used _ _ bz).symm.trans (v.fresh _ (pair_iff.mp hit)).1)
    simp [t,lower,prepare,e]
  have eq (z i) (bz : born z = some i) (fix : s.block z = z) :
      body t z = body s z := by
    have off : y ≠ z := fun e => Bool.noConfusion ((h.used _ _ bz).symm.trans
      (v.fresh _ (.inl e.symm)).1)
    ext w
    rw [in_body,in_body]
    by_cases hit : c.pair y w = true
    · have miss : s.block w ≠ z := by
        intro ew
        have un := (v.fresh _ (pair_iff.mp hit)).1
        have ne : w ≠ z := fun e => Bool.noConfusion (un.symm.trans (e.symm ▸ h.used _ _ bz))
        exact ne (core.single _ un z (fix.trans ew.symm)).symm
      simp [t,lower,prepare,hit,off,miss]
    · simp [t,lower,prepare,hit]
  change Front born t
  constructor
  · intro z i fix bz
    rw [stable z i bz] at fix
    rw [eq _ _ bz fix]
    exact h.sound _ _ fix bz
  · intro H hH
    obtain ⟨z,i,fix,bz,sub⟩ := h.cover H hH
    exact ⟨z,i,(stable _ _ bz).trans fix,bz,by rw [eq _ _ bz fix]; exact sub⟩
  · intro H mH z mz
    have old := h.lit H mH z mz
    simp [t,lower,prepare,old]
  · exact h.nonempty
  · intro z i bz
    simp [t,lower,prepare,h.used _ _ bz]

end UMP.UnitSearch
