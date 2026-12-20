import UMP.HIDryRegion

/-! # Stability of original paths across joined-block updates -/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
    {c : Config V} {s t : State V F} {k m : ℕ} {x y z u v : V} {f : Fork V}
    {P : State V F → Prop} {A : V → V → F}

omit [DecidableEq F] in
theorem Region.join (a : c.Region A s) (q : Walks t)
    {mask : V → Bool} {b : V} (reg : s.Register t k mask b)
    (name : ∀ z, t.bud z = if mask z then b else s.bud z)
    (dummy : OnDummy t b) (mono : ∀ z, OnDummy s z → OnDummy t z)
    (known : ∀ z, s.known z = true → t.known z = true)
    (inside : ∀ z, mask z = true → t.known z = true)
    (matrix : ∀ z w, mask z = false → mask w = false → t.A z w = s.A z w)
    (par : ∀ z, mask z = false → t.parent z = s.parent z)
    (back : ∀ z, mask z = false → t.labeled z = true → CleanPath t z →
      s.labeled z = true ∧ t.path z = s.path z)
    (forth : ∀ z, s.labeled z = true → (∀ v ∈ s.path z, mask v = false) →
      t.path z = s.path z) :
    c.Region A t := by
  have old (z) (hz : Clear t z) : mask z = false ∧ Clear s z := by
    have h := hz.1
    rw [name] at h
    cases e : mask z
    · exact ⟨rfl,by simpa [e] using h,fun q => hz.2 (mono _ q)⟩
    · rw [ite_eq_left e] at h
      exact (hz.2 (h ▸ dummy)).elim
  constructor
  · intro z ne
    rw [name] at ne ⊢
    cases e : mask z
    · rw [ite_eq_right (by decide)]
      rw [ite_eq_right (by simp [e])] at ne
      obtain ⟨h,u,g⟩ := a.dirty _ ne
      exact ⟨mono _ h,(reg.stay e).trans u,known _ g⟩
    · rw [ite_eq_left rfl]
      exact ⟨dummy,reg.rewrite e,inside _ e⟩
  · intro z w hz hw
    rw [matrix _ _ (old z hz).1 (old w hw).1]
    exact a.same _ _ (old z hz).2 (old w hw).2
  · intro x lx clean
    have mx : x ∈ t.path x := q.last lx
    obtain ⟨lab,px⟩ := back x (old x (clean _ mx)).1 lx clean
    have height : c.height t x = c.height s x := by rw [Config.height,Config.height,px]
    have clean' (z) (hz : z ∈ s.path x) : mask z = false ∧ Clear s z :=
      old _ (clean z (px.symm ▸ hz))
    rcases a.route _ lab (fun z m => (clean' z m).2) with h|⟨z,u,pend,pu,lu,e,dist,na⟩
    · exact .inl ⟨px.trans h.1,height.trans h.2⟩
    have outside := (clean' z (by simp [e])).1
    have path := forth u lu (fun z m => (clean' z (by rw [e]; exact List.mem_append_left _ m)).1)
    have hu : c.height t u = c.height s u := by rw [Config.height,Config.height,path]
    exact .inr ⟨z,u,reg.outside _ outside pend,(par z outside).trans pu,reg.keep _ lu,
      by rw [px,e,path],by rw [height,dist,hu],na⟩

variable {d : Step2 V}

omit [DecidableEq F] in
theorem Region.pivot (a : c.Region A s) (q : Walks t) (r : c.PivotData s t k d)
    (name : ∀ z, t.bud z = if d.inside z then d.bud else s.bud z)
    (dummy : t.dummy = insert (d.tip,d.bud) s.dummy)
    (inside : ∀ z, d.inside z = true → t.known z = true)
    (prior : ∀ z, d.inside z = false → t.labeled z = true → s.labeled z = true)
    (paths : ∀ z, s.labeled z = true → t.path z = s.liftPath d z) :
    c.Region A t := by
  have bud : OnDummy t d.bud :=
    ⟨(d.tip,d.bud),by rw [dummy]; exact Finset.mem_insert_self _ _,.inr rfl⟩
  refine a.join q r.register name bud ?_ r.known inside ?_ (fun z h => (r.external z h).2) ?_ ?_
  · rintro z ⟨e,m,b⟩
    exact ⟨e,by rw [dummy]; exact Finset.mem_insert_of_mem m,b⟩
  · intro z w h j
    rw [r.matrix,Step2.same (r.valid.outside h) (r.valid.outside j) (h.trans j.symm)]
  · intro z h l clean
    have p := prior z h l
    refine ⟨p,?_⟩
    rw [paths _ p,State.liftPath,ite_eq_right (r.valid.outside h).2]
    split
    · next hit =>
      have mem : d.bud ∈ t.path z := by
        simp [paths _ p,State.liftPath,(r.valid.outside h).2,hit,Path.splice]
      exact ((clean d.bud mem).2 bud).elim
    · rfl
  · intro z l miss
    have nope : ¬ (s.path z).any d.inside = true := by
      rintro h
      obtain ⟨v,m,ins⟩ := List.any_eq_true.mp h
      exact Bool.noConfusion (ins.symm.trans (miss v m))
    rw [paths _ l,State.liftPath,ite_eq_right (r.extension.fresh _ l).2,ite_eq_right nope]

end UMP.HI.Config
