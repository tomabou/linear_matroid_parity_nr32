import UMP.WallTightTrace

/-! # No nonzero physical contact is lost by stage scattering

The same oriented descriptor witnesses both lookups whenever the
applicable grade lies in the retained range. The one probe is handled
separately by the test functional. No degree or shape condition is
imposed on the selected list.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Matrix
open Records Records.Plan Shell.Chain Sum Stream.Bands
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {H : Wall n r N} {prev : Cache n r N F} {xs : List (Records.Pair n r N F)}
    {u v : V (Fin xs.length) Bool} {β : Test n r N F}
    {x y : Node n r N} {T : Stored.Packed F s Z}
    {ds : List (Step2 (Node n r N))} {fuel : ℕ}

theorem expandedTest_traced (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (nu : u ≠ inr (inr true)) (nv : v ≠ inr (inr true))
    (nz : expandedTest s Z t j H (ds.map Step2.pivot) xs k β u v ≠ 0) :
    Traced (lookupTip s Z t j H) (Matrix.of (tightTable s Z t j (ds.map Step2.pivot)))
      (Stream.frame s Z t j H prev) (portAt s Z t j H xs k u) (portAt s Z t j H xs k v)
      (expandedTest s Z t j H (ds.map Step2.pivot) xs k β u v) := by
  have c := scheduleLog_contacts h good bound hit
  have off (w : V (Fin xs.length) Bool) (ne : w ≠ inr (inr true)) :
      project (owner xs) w ≠ probe xs := by
    rcases w with i|i|(_|_) <;> first | exact (ne rfl).elim | simp [Shell.Chain.project,probe]
  rw [expandedTest,physical,expanded,Matrix.of_apply] at nz ⊢
  by_cases a : later (Plan.step xs) u = true
  · rw [ite_eq_left a] at nz ⊢
    by_cases e : forced (owner xs) (Plan.step xs) u v = true
    · rw [ite_eq_left e]
      exact forced_traced c mh onTable e k
    · exact (nz (ite_eq_right e)).elim
  rw [ite_eq_right a] at nz ⊢
  by_cases b : later (Plan.step xs) v = true
  · rw [ite_eq_left b] at nz ⊢
    by_cases e : forced (owner xs) (Plan.step xs) v u = true
    · rw [ite_eq_left e]
      exact (forced_traced c mh onTable e k).swap
    · exact (nz (ite_eq_right e)).elim
  rw [ite_eq_right b,installPin,Matrix.of_apply] at nz ⊢
  have lu := Bool.eq_false_iff.mpr a
  have lv := Bool.eq_false_iff.mpr b
  by_cases pa : pin s Z t j H xs (project (owner xs) u) = true
  · rw [ite_eq_left pa] at nz ⊢
    by_cases e : project (owner xs) v = inr (inr false)
    · rw [ite_eq_left e]
      exact pinned_traced c mh onTable lu pa e k
    · exact (nz (ite_eq_right e)).elim
  rw [ite_eq_right pa] at nz ⊢
  by_cases pb : pin s Z t j H xs (project (owner xs) v) = true
  · rw [ite_eq_left pb] at nz ⊢
    by_cases e : project (owner xs) u = inr (inr false)
    · rw [ite_eq_left e]
      exact (pinned_traced c mh onTable lv pb e k).swap
    · exact (nz (ite_eq_right e)).elim
  rw [ite_eq_right pb] at nz ⊢
  exact numeric_traced h good bound hit mh valid onTable lu lv (off u nu) (off v nv) nz

theorem expandedTest_bucket (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (nu : u ≠ inr (inr true)) (nv : v ≠ inr (inr true))
    (nz : expandedTest s Z t j H (ds.map Step2.pivot) xs k β u v ≠ 0) (l : ℕ) :
    let f := Stream.frame s Z t j H prev
    let g := recoveryGrade s Z t j H k xs
    ∃ a ∈ arcs f,
      Stream.Bands.endpoints f a = (portAt s Z t j H xs k u,portAt s Z t j H xs k v) ∧
      arcValue (lookupTip s Z t j H) (Matrix.of (tightTable s Z t j (ds.map Step2.pivot))) f a =
        expandedTest s Z t j H (ds.map Step2.pivot) xs k β u v ∧
      ∀ i < l, (a ∈ ((prepare f l).get i).entries ↔ g v = f.start.grade + (i+1)) ∧
        (a ∈ ((prepare f l).get i).forward ↔ g u = f.start.grade + i) := by
  intro f g
  obtain ⟨⟨a,b⟩,m,eq,value⟩ := expandedTest_traced h good bound hit mh valid onTable nu nv nz
  refine ⟨(a,b),m,eq,value,fun i hi => ?_⟩
  have listed : a ∈ contacts f := mem_arcs.mp m
  rw [entries_iff hi,forward_iff hi,and_iff_right listed,and_iff_right listed,eq]
  simp only [portAt_grade,g,and_self,iff_self]

end UMP.HI.PhaseLink.Reduced.Static.Join
