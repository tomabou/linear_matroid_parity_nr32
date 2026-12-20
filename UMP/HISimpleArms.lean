import UMP.HISimpleGrow

/-!
# Simplicity of paths installed by Blossom

Last-hit selection already separates the high suffix from the entire
low path. For the low suffix the analogous separation from the high
prefix remains a geometric requirement. A splice adds only fresh
vertices and does not change the tail reversed by Step 4.
-/

namespace UMP.HI.Config
variable {V F : Type} [DecidableEq V] {s w : State V F} {c : Config V}
    {x y z g : V} {f : Fork V} {a b tail : List V} {d : Step2 V} {k : ℕ}

theorem suffix_nd (h : a.Nodup) (x : V) : (x :: suffix a x).Nodup := by
  induction a with
  | nil => simp [suffix]
  | cons z a ih =>
    by_cases e : z = x
    · subst z
      simpa [suffix] using h
    · simpa [suffix,e] using ih (List.nodup_cons.mp h).2

theorem upper_simple (p : a.Nodup) (q : b.Nodup) (hz : z ∈ tail)
    (sub : suffix a z ⊆ tail) (apart : ∀ v ∈ tail, v ∉ b) :
    (Path.upper b a z).Nodup := by
  have eq : Path.upper b a z = b ++ (z :: suffix a z).reverse := by
    simp [Path.upper,Path.turn,suffix,List.append_assoc]
  rw [eq,List.nodup_append]
  refine ⟨q,List.nodup_reverse.mpr (suffix_nd p z),?_⟩
  rintro v hv _ hw rfl
  apply apart v _ hv
  rcases List.mem_cons.mp (List.mem_reverse.mp hw) with rfl|mem
  · exact hz
  · exact sub mem

theorem high_apart (fork : s.fork x y = some f) (p : (s.path x).Nodup) :
    ∀ v ∈ f.high, v ∉ s.path y := by
  obtain ⟨_,⟨a,b,pa,miss⟩,_,hi,_⟩ := s.fork_spec fork
  rw [pa] at p hi
  rw [suffix_of_simple p] at hi
  rw [hi]
  intro v hv mem
  have meets : s.meets v y = true :=
    List.any_eq_true.mpr ⟨v,mem,beq_iff_eq.mpr rfl⟩
  exact Bool.noConfusion (meets.symm.trans (miss _ hv))

theorem SimplePaths.install (p : SimplePaths s) (q : SimplePaths w)
    (fork : s.fork x y = some f) (lx : s.labeled x = true) (ly : s.labeled y = true)
    (wx : w.labeled x = true) (wy : w.labeled y = true)
    (apart : ∀ v ∈ f.low, v ∉ s.path x)
    (keep : ∀ z, s.labeled z = true → ∀ v ∈ f.arms, v ∈ w.path z → v ∈ s.path z)
    (same : ∀ z ∈ w.batch c f, suffix (w.path (chosen f x y z)) z =
      suffix (s.path (chosen f x y z)) z) (ret : Option (V × V)) :
    SimplePaths (w.install c (w.batch c f) (w.armsPath f x y) ret) := by
  have px := p _ lx
  have py := p _ ly
  obtain ⟨_,_,_,hi,lo⟩ := s.fork_spec fork
  intro z hz
  simp only [State.install,Bool.or_eq_true,List.contains_iff_mem] at hz ⊢
  split
  · next m =>
    have e := same z m
    unfold State.armsPath
    split
    · next h =>
      simp only [chosen,h,ite_true] at e
      refine upper_simple (q _ wx) (q _ wy) h ?_ ?_
      · rw [e,hi]
        rw [hi] at h
        exact after_sub px h
      · exact fun v hv mem => high_apart fork px v hv (keep y ly v (List.mem_append_left _ hv) mem)
    · next h =>
      simp only [chosen,ite_eq_right h] at e
      have low := (List.mem_append.mp (State.batch_mem.mp m).1).resolve_left h
      refine upper_simple (q _ wy) (q _ wx) low ?_ ?_
      · rw [e,lo]
        rw [lo] at low
        exact after_sub py low
      · exact fun v hv mem => apart v hv (keep x lx v (List.mem_append_right _ hv) mem)
  · next h => exact q z (hz.resolve_right h)

variable [Field F]

theorem Splice.old_mem (h : c.Splice s d) (lab : s.labeled x = true)
    (old : d.old z) (mem : z ∈ (s.pivot d).path x) : z ∈ s.path x := by
  simp only [State.pivot,State.liftPath,ite_eq_right (h.fresh _ lab).2] at mem
  split at mem
  · next hit =>
    rw [h.meet _ lab hit]
    simpa [Path.splice,old.1,old.2] using mem
  · exact mem

variable [Fintype V] [DecidableEq F]

theorem NewArm.simple (m : c.NewArm s f g) (core : c.Local s) (sp : c.Space s)
    (p : SimplePaths s) (r : c.Route s x y f) (fork : s.fork x y = some f)
    (lx : s.labeled x = true) (ly : s.labeled y = true)
    (apart : ∀ v ∈ f.low, v ∉ s.path x) :
    SimplePaths (c.insertArm s k x y f (c.step s f g)) := by
  let d := c.step s f g
  let w := s.pivot d
  have valid := m.valid core.toCore sp
  have diff : d.bud ≠ d.tip :=
    fun e => valid.preserved.flip valid.bud_tip (congrArg c.base e)
  have q : SimplePaths w := p.pivot m.splice diff (fun _ l _ h => core.fresh sp l h)
  have lab : ∀ z, s.labeled z = true → w.labeled z = true := by
    intro z h
    simp [w,State.pivot,h]
  refine p.install (c := c) q fork lx ly (lab _ lx) (lab _ ly) apart ?_ ?_ (some (g,d.bud))
  · exact fun _ l _ h => m.splice.old_mem l (sp.old (.inr (r.known _ (f.contains s h))))
  · intro z hz
    obtain ⟨arm,fr⟩ := State.batch_mem.mp hz
    have n : arrivals s f z := ⟨arm,(Bool.or_eq_false_iff.mp fr).1⟩
    exact m.tail sp r n (by unfold chosen; split <;> assumption)

end UMP.HI.Config
