import UMP.WallTightSupport

/-! # Complementarity of the numerical and test contacts

The least common positive cut of surviving endpoint coordinates is
their parent. For a test edge the mask itself certifies the height,
including the case of a linear combination with cancellations.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Sum Matrix

set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {H : Wall n r N} {prev : Cache n r N F} {xs : List (Records.Pair n r N F)}
    {h : Completed A s Z} {ps : List (Frozen.Pivot (Node n r N))}
    {u v : V (Fin xs.length) Bool} {β : Test n r N F}

theorem covered_price (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    {a : Node n r N} (ma : a ∈ H) :
    ((setup s Z N).frozen t j).positivePart.level a = ((setup s Z N).height t a : ℤ) := by
  change Model.Status.price j ((setup s Z N).status t a) = _
  simp [status,c.src.covered H mh a ma,Model.Status.price]

theorem tight_pair_level (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (time : ((setup s Z N).frozen t j).positivePart.nodeTime H = 2*(t.tick H : ℤ)+1)
    {a b : Node n r N} (ma : a ∈ H) (mb : b ∈ H)
    (apart : ∀ C, Child ((setup s Z N).frozen t j).positivePart H C → a ∈ C → b ∉ C)
    (nz : tightTable s Z t j ps a b ≠ 0) :
    let D := ((setup s Z N).frozen t j).positivePart
    (D.level a).toNat + (D.level b).toNat = 2*t.tick H+1 := by
  intro D
  have least : D.LCA a b H := by
    refine ⟨mh,ma,mb,?_⟩
    intro J mj aj bj
    by_contra no
    have sub := (c.reduced_external_buds.tree _ mh _ mj _ ma aj).resolve_left no
    obtain ⟨C,ch,inC⟩ := c.reduced_external_buds.child_over mh mj ⟨sub,no⟩
    exact apart C ch (inC aj) (inC bj)
  have slack : D.slack (a,b) = 0 := by
    unfold tightTable Frozen.Chart.keepTight at nz
    split at nz
    · assumption
    · contradiction
  change D.level a + D.level b - D.deadline a b = 0 at slack
  rw [least.time,time] at slack
  dsimp only [D] at slack ⊢
  rw [covered_price c mh ma,covered_price c mh mb] at slack ⊢
  omega

theorem tight_alt_level (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (time : ((setup s Z N).frozen t j).positivePart.nodeTime H = 2*(t.tick H : ℤ)+1)
    {a b : Node n r N ⊕ Node n r N}
    (ma : Sum.elim id id a ∈ H) (mb : Sum.elim id id b ∈ H)
    (apart : ∀ C, Child ((setup s Z N).frozen t j).positivePart H C →
      Sum.elim id id a ∈ C → Sum.elim id id b ∉ C)
    (nz : Shell.Border.Cuts.alt (Matrix.of (tightTable s Z t j ps)) a b ≠ 0) :
    slotLevel s Z t j a + slotLevel s Z t j b = 2*t.tick H+1 := by
  cases a <;> cases b <;> simp [Shell.Border.Cuts.alt] at nz
  · exact tight_pair_level c mh time ma mb apart nz
  · rw [Nat.add_comm]
    exact tight_pair_level c mh time mb ma (fun C ch v w => apart C ch w v) nz

variable [DecidableEq F] {x y : Node n r N} {T : Stored.Packed F s Z}
    {ds : List (Step2 (Node n r N))} {fuel : ℕ}

theorem ordinary_level (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (left : later (Plan.step xs) u = false) (right : later (Plan.step xs) v = false)
    (nu : project (owner xs) u ≠ probe xs) (nv : project (owner xs) v ≠ probe xs)
    (nz : numeric s Z t j H (ds.map Step2.pivot) xs k β
      (project (owner xs) u) (project (owner xs) v) ≠ 0) :
    recoveryGrade s Z t j H k xs u + recoveryGrade s Z t j H k xs v = 2*t.tick H+1 := by
  have c := scheduleLog_contacts h good bound hit
  have ne : project (owner xs) u ≠ project (owner xs) v := by
    intro e
    exact nz (by rw [e,numeric_diag])
  have clear : clash (lookupTip s Z t j H) (collapseKey xs (project (owner xs) u))
      (collapseKey xs (project (owner xs) v)) = false := by
    by_contra! bad
    exact nz (by simp [numeric,bad])
  rw [numeric_contact _ _ _ _ _ _ _ _ _ _ _ nu nv,clear,ite_eq_right (by decide),
    projected_column c mh onTable left,projected_column c mh onTable right] at nz
  obtain ⟨a,_,term⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨na,sum⟩ := mul_ne_zero_iff.mp term
  obtain ⟨b,_,term'⟩ := exists_ne_zero_of_sum_ne_zero sum
  obtain ⟨edge,nb⟩ := mul_ne_zero_iff.mp term'
  obtain ⟨ma,la⟩ := physical_level h good bound hit mh valid onTable na k
  obtain ⟨mb,lb⟩ := physical_level h good bound hit mh valid onTable nb k
  rw [← la,← lb]
  apply tight_alt_level c mh (logged_nodeTime h good bound hit mh) ma mb _ edge
  exact fun _ => physical_apart h good bound hit mh valid onTable ne clear na nb

theorem test_level (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (left : later (Plan.step xs) u = false)
    (nz : numeric s Z t j H (ds.map Step2.pivot) xs k β
      (probe xs) (project (owner xs) u) ≠ 0) :
    recoveryGrade s Z t j H k xs u = beginAt s Z t j H + k ∧
      beginAt s Z t j H + k ≤ 2*t.tick H+1 := by
  have c := scheduleLog_contacts h good bound hit
  have ne : project (owner xs) u ≠ probe xs := by
    intro e
    exact nz (by rw [e,numeric_diag])
  rw [numeric_test _ _ _ _ _ _ _ _ _ _ ne,projected_column c mh onTable left,
    neg_ne_zero] at nz
  have nonzero : ∃ w, Named.maskedVector (stageMask s Z t j H k)
      (recoveryColumn s Z t j H xs u) w ≠ 0 := by
    by_contra! all
    exact nz ((congrArg β (show Named.maskedVector (stageMask s Z t j H k)
      (recoveryColumn s Z t j H xs u) = 0 from funext all)).trans (map_zero β))
  obtain ⟨w,hw⟩ := nonzero
  rw [Named.maskedVector] at hw
  split at hw
  next mask =>
    obtain ⟨mw,lw⟩ := physical_level h good bound hit mh valid onTable hw k
    rw [stageMask_inside c mh k mw] at mask
    have lev := of_decide_eq_true (Bool.and_eq_true_iff.mp mask).1
    obtain ⟨mq,inside,out⟩ := split_read c mh
    have roof := (local_height_range h good bound hit mh mq inside out mw).2.2.2
    have time := logged_nodeTime h good bound hit mh
    unfold slotLevel at lw
    unfold beginAt
    rw [covered_price c mh mw] at lw
    rw [covered_price c mh inside]
    rw [time,covered_price c mh mw,covered_price c mh inside] at roof
    simp only [Int.toNat_natCast] at lw ⊢
    omega
  next => contradiction

theorem numeric_levels (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (left : later (Plan.step xs) u = false) (right : later (Plan.step xs) v = false)
    (nz : numeric s Z t j H (ds.map Step2.pivot) xs k β
      (project (owner xs) u) (project (owner xs) v) ≠ 0) :
    recoveryGrade s Z t j H k xs u + recoveryGrade s Z t j H k xs v = 2*t.tick H+1 := by
  have gr {a : V (Fin xs.length) Bool} (eq : project (owner xs) a = probe xs) :
      recoveryGrade s Z t j H k xs a = 2*t.tick H+1-(beginAt s Z t j H+k) := by
    rcases a with (i|i|(_|_)) <;> first | rfl | simp [Shell.Chain.project,probe] at eq
  by_cases nu : project (owner xs) u = probe xs
  · rw [nu] at nz
    obtain ⟨l,r⟩ := test_level h good bound hit mh valid onTable right nz
    rw [gr nu,l]
    omega
  by_cases nv : project (owner xs) v = probe xs
  · rw [nv,numeric_skew,neg_ne_zero] at nz
    obtain ⟨l,r⟩ := test_level h good bound hit mh valid onTable left nz
    rw [gr nv,l]
    omega
  exact ordinary_level h good bound hit mh valid onTable left right nu nv nz

end UMP.HI.PhaseLink.Reduced.Static.Join
