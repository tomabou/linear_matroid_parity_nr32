import UMP.WallVisibleBlocks
import UMP.WallVisibleList
import UMP.WallVisiblePos
import UMP.WallTightPort

/-!
# Identifying a physical endpoint from its port

Even the endpoints with zero image can be distinguished by wiring and
grade. In particular, a private entrance and the preceding dummy exit
have the same wire but their grades cannot be equal. Only copies of a
shared entrance can require more than one table address for one name.
-/
namespace UMP.HI.PhaseLink.Reduced.Static
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Shell.Chain
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N j : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {H : Wall n r N} {prev : Cache n r N F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}

namespace Visible
variable {a b : PortID n r N}

private theorem hidden_cases (ma : Present s Z t j H prev a) (na : a ≠ .helper)
    (off : live s Z t j H a = false) :
    ((port s Z t j H prev a).wire = .anchor ∧
      ∃ C, Child ((setup s Z N).frozen t j).positivePart H C ∧
        lookupTip s Z t j H ∈ C ∧ a = .enter C 1) ∨
    ∃ C l, (port s Z t j H prev a).wire = .joint C l ∧
      a = if (port s Z t j H prev a).grade = beginAt s Z t j C + l
        then .exit C l none else .enter C (l+1) := by
  cases a with
  | helper => exact (na rfl).elim
  | atom i d => simp [live] at off
  | exit C l p =>
    cases p with
    | some q => simp [live] at off
    | none => exact Or.inr ⟨C,l,rfl,(ite_eq_left rfl).symm⟩
  | enter C k =>
    obtain ⟨ch,lo,_⟩ := ma
    by_cases eq : k = 1
    · subst k
      have inside : lookupTip s Z t j H ∈ C := by simpa [live] using off
      exact Or.inl ⟨by simp [port,entrance,inside], C,ch,inside,rfl⟩
    · refine Or.inr ⟨C,k-1,by simp [port,entrance,eq],?_⟩
      have ne : 2*t.tick H+2-(beginAt s Z t j C+k) ≠ beginAt s Z t j C + (k-1) := by
        omega
      simp [port,entrance,eq,ne,Nat.sub_add_cancel lo]

private theorem hidden_unique (c : Contacts h t j ps)
    (ma : Present s Z t j H prev a) (mb : Present s Z t j H prev b)
    (na : a ≠ .helper) (nb : b ≠ .helper)
    (oa : live s Z t j H a = false) (ob : live s Z t j H b = false)
    (eq : port s Z t j H prev a = port s Z t j H prev b) : a = b := by
  have left := hidden_cases ma na oa
  have right := hidden_cases mb nb ob
  rw [eq] at left
  rcases left with ⟨wa,C,ch,inside,ea⟩|⟨C,l,wa,ea⟩ <;>
    rcases right with ⟨wb,D,dh,there,eb⟩|⟨D,m,wb,eb⟩
  · have same := c.reduced_external_buds.child_unique ch dh inside there
    rw [ea,eb,same]
  · cases wa.symm.trans wb
  · cases wa.symm.trans wb
  · obtain ⟨rfl,rfl⟩ := Wire.joint.inj (wa.symm.trans wb)
    exact ea.trans eb.symm

private theorem live_unique (c : Contacts h t j ps) (cut : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (ma : Present s Z t j H prev a) (mb : Present s Z t j H prev b)
    (oa : live s Z t j H a = true) (ob : live s Z t j H b = true)
    (eq : value s Z t j H prev a = value s Z t j H prev b) : a = b := by
  let two : Finset (PortID n r N) := {a,b}
  have info : ∀ i : ↥two, Present s Z t j H prev i.val := by
    rintro ⟨i,mi⟩
    simp only [two,mem_insert,mem_singleton] at mi
    rcases mi with rfl|rfl
    · exact ma
    · exact mb
  have li := (displays c cut valid Subtype.val_injective info).on
  let i : ↥two := ⟨a,by simp [two]⟩
  let d : ↥two := ⟨b,by simp [two]⟩
  have same := li.injective (a₁ := ⟨i,oa⟩) (a₂ := ⟨d,ob⟩) eq
  exact congrArg (fun w => w.val.val) same

end Visible

variable [DecidableEq F] {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {x y : Node n r N}

namespace Visible

theorem port_unique (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    {u v : End n r N F} (mu : u.1 ∈ table s Z t j H prev) (mv : v.1 ∈ table s Z t j H prev)
    (eq : side u = side v) : label u = label v := by
  have c := scheduleLog_contacts h good bound hit
  obtain ⟨ma,ea⟩ := label_spec c cut mu
  obtain ⟨mb,eb⟩ := label_spec c cut mv
  have pe := (ea.trans eq).trans eb.symm
  have ve : value s Z t j H prev (label u) = value s Z t j H prev (label v) :=
    congrArg Port.value pe
  by_cases off : value s Z t j H prev (label u) = 0
  · exact hidden_unique c ma mb (label_ne_helper u) (label_ne_helper v)
      ((value_zero_iff c valid ma).mp off) ((value_zero_iff c valid mb).mp (ve.symm.trans off)) pe
  · apply live_unique c cut valid ma mb _ _ ve
    · exact Bool.eq_true_of_not_eq_false (fun e => off ((value_zero_iff c valid ma).mpr e))
    · exact Bool.eq_true_of_not_eq_false (fun e => off (ve.trans ((value_zero_iff c valid mb).mpr e)))

end Visible

namespace Join

private theorem position_port (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (k : ℕ) {u : Visible.Pos (table s Z t j H prev)} (nu : u ≠ Probe.test _)
    (au : u ≠ Probe.anchor _) :
    ∃ p : Visible.End n r N F, p.1 ∈ table s Z t j H prev ∧
      Visible.side p = portAt s Z t j H (table s Z t j H prev) k u ∧
      Visible.label p = Visible.ofPos (table s Z t j H prev) u ∧
      beginAt s Z t j H < (portAt s Z t j H (table s Z t j H prev) k u).grade := by
  let xs := table s Z t j H prev
  rcases u with i|i|(_|_)
  · exact ⟨(xs.get i,false), xs.get_mem i, rfl, rfl,
      (table_bounded h good bound hit cut valid (xs.get_mem i)).1⟩
  · exact ⟨(xs.get i,true), xs.get_mem i, rfl, rfl,
      (table_bounded h good bound hit cut valid (xs.get_mem i)).2.2.1⟩
  · exact (au rfl).elim
  · exact (nu rfl).elim

theorem pos_unique (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    {k : ℕ} {u v : Visible.Pos (table s Z t j H prev)}
    (nu : u ≠ Probe.test _) (nv : v ≠ Probe.test _)
    (eq : portAt s Z t j H (table s Z t j H prev) k u =
      portAt s Z t j H (table s Z t j H prev) k v) :
    u = v ∨ (Visible.ofPos (table s Z t j H prev) u =
      Visible.ofPos (table s Z t j H prev) v ∧ u ≠ Probe.anchor _ ∧ v ≠ Probe.anchor _) := by
  by_cases au : u = Probe.anchor _
  · by_cases av : v = Probe.anchor _
    · exact Or.inl (au.trans av.symm)
    obtain ⟨_,_,_,_,gt⟩ := position_port h good bound hit cut valid k nv av
    rw [← eq, au] at gt
    exact (Nat.lt_irrefl _ gt).elim
  obtain ⟨p,mp,ep,lp,gt⟩ := position_port h good bound hit cut valid k nu au
  by_cases av : v = Probe.anchor _
  · rw [eq, av] at gt
    exact (Nat.lt_irrefl _ gt).elim
  obtain ⟨q,mq,eq',lq,_⟩ := position_port h good bound hit cut valid k nv av
  have same := Visible.port_unique h good bound hit cut valid mp mq ((ep.trans eq).trans eq'.symm)
  exact Or.inr ⟨(lp.symm.trans same).trans lq,au,av⟩

end Join
end UMP.HI.PhaseLink.Reduced.Static
