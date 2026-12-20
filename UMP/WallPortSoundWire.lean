import UMP.WallPortSoundNumeric

/-! # Private unit wires in the converse direction

An arbitrary occurrence of the receiving port can be replaced by the one
from the wire descriptor, even for the first inherited entrance.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Shell.Chain Stream.Bands Sum Matrix
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N j k i : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {H C : Wall n r N} {prev : Cache n r N F}
    {x y : Node n r N} {T : Stored.Packed F s Z}
    {ds : List (Step2 (Node n r N))} {fuel : ℕ}
    {u v u' v' : PointAt s Z t j H prev}
    {a d : Stream.Address n r N} {h₀ : Completed A s Z}
    {ps : List (Frozen.Pivot (Node n r N))}
    {β : Test n r N F}

variable {p q : Records.Pair n r N F}

private theorem joint_next (c : Contacts h₀ t j ps) (cut : H ∈ cuts s Z t j)
    (mp : p ∈ table s Z t j H prev) (mq : q ∈ table s Z t j H prev)
    (ep : p.exit.wire = Wire.joint C i) (eq : q.enter.wire = Wire.joint C i) :
    p.owner = q.owner ∧ p.index-1+1 = q.index-1 := by
  rcases (mem_table c cut).mp mp with ⟨e,_,rfl⟩|⟨J,_,a,d,m,rfl⟩
  · contradiction
  obtain ⟨rfl,rfl⟩ := Wire.joint.inj ep
  have pos := (mem_ladder.mp m).1
  rcases (mem_table c cut).mp mq with ⟨e,_,rfl⟩|⟨K,_,b,l,_,rfl⟩
  · contradiction
  change (entrance s Z t j H K b).wire = Wire.joint J a at eq
  by_cases one : b = 1
  · by_cases yes : lookupTip s Z t j H ∈ K <;> simp [entrance,one,yes] at eq
  rw [entrance,ite_eq_right one] at eq
  obtain ⟨rfl,st⟩ := Wire.joint.inj eq
  exact ⟨rfl,by change a-1+1 = b-1; omega⟩

private theorem pin_first (c : Contacts h₀ t j ps) (cut : H ∈ cuts s Z t j)
    (mq : q ∈ table s Z t j H prev) (eq : q.enter.wire = Wire.anchor) :
    q.index = 1 ∧ pin s Z t j H (table s Z t j H prev) (inl q.owner) = true := by
  rcases (mem_table c cut).mp mq with ⟨e,_,rfl⟩|⟨K,_,b,l,_,rfl⟩
  · contradiction
  change (entrance s Z t j H K b).wire = Wire.anchor at eq
  by_cases one : b = 1
  · by_cases yes : lookupTip s Z t j H ∈ K
    · exact ⟨one,decide_eq_true yes⟩
    · simp [entrance,one,yes] at eq
  · simp [entrance,one] at eq

variable [DecidableEq F]
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
include h good bound hit cut valid

theorem replace_port (nu : u ≠ Probe.test _) (nv : v ≠ Probe.test _)
    (eq : cell s Z t j H prev k u = cell s Z t j H prev k v)
    (w : PointAt s Z t j H prev) :
    expandedTest s Z t j H (ds.map Step2.pivot) (table s Z t j H prev) k β w u =
      expandedTest s Z t j H (ds.map Step2.pivot) (table s Z t j H prev) k β w v := by
  rcases pos_unique h good bound hit cut valid nu nv eq with rfl|⟨same,ne,_⟩
  · rfl
  have ok : Visible.ofPos (table s Z t j H prev) u ≠ .helper := by
    rcases u with i|i|(_|_)
    · exact Visible.label_ne_helper _
    · exact Visible.label_ne_helper _
    · exact (ne rfl).elim
    · exact (nu rfl).elim
  exact copy_col (scheduleLog_contacts h good bound hit) cut (fun _ m => m) k β ok same w

theorem replace_ports (nu : u ≠ Probe.test _) (nv : v ≠ Probe.test _)
    (nu' : u' ≠ Probe.test _) (nv' : v' ≠ Probe.test _)
    (left : cell s Z t j H prev k u = cell s Z t j H prev k u')
    (right : cell s Z t j H prev k v = cell s Z t j H prev k v') :
    expandedTest s Z t j H (ds.map Step2.pivot) (table s Z t j H prev) k β u v =
      expandedTest s Z t j H (ds.map Step2.pivot) (table s Z t j H prev) k β u' v' := by
  rw [replace_port h good bound hit cut valid nv nv' right u]
  rw [expanded_skew _ _ _ _ _ _ _ _ _ u v',expanded_skew _ _ _ _ _ _ _ _ _ u' v',
    replace_port h good bound hit cut valid nu nu' left v']

theorem joint_cell (nu : u ≠ Probe.test _) (nv : v ≠ Probe.test _)
    (member : (some p,cell s Z t j H prev k v) ∈ Records.links s Z t j H prev)
    (left : p.exit = cell s Z t j H prev k u) :
    expandedTest s Z t j H (ds.map Step2.pivot) (table s Z t j H prev) k β u v = -1 := by
  have c := scheduleLog_contacts h good bound hit
  obtain ⟨mp,⟨q,mq,right⟩,J,i,ep,ev⟩ := (links_joint c cut).mp member
  have eq := joint_next c cut mp mq ep ((congrArg Port.wire right).trans ev)
  obtain ⟨a,ha⟩ := List.mem_iff_get.mp mp
  obtain ⟨b,hb⟩ := List.mem_iff_get.mp mq
  subst p q
  let xs := table s Z t j H prev
  have yes : forced (owner xs) (Plan.step xs) (.inl b) (.inr (.inl a) : Probe.Position xs.length) =
      true := decide_eq_true eq
  have late : later (Plan.step xs) (.inl b : Probe.Position xs.length) = true :=
    decide_eq_true (show (xs.get b).index - 1 ≠ 0 by rw [← eq.2]; omega)
  rw [replace_ports h good bound hit cut valid nu nv (u' := .inr (.inl a)) (v' := .inl b)
    (by simp [Probe.test]) (by simp [Probe.test]) left.symm right.symm]
  rw [expandedTest,physical,expanded,of_apply,ite_eq_right (by exact Bool.false_ne_true),
    ite_eq_left late,ite_eq_left yes]

theorem pin_cell (nv : v ≠ Probe.test _)
    (member : (none,cell s Z t j H prev k v) ∈ Records.links s Z t j H prev) :
    expandedTest s Z t j H (ds.map Step2.pivot) (table s Z t j H prev) k β (Probe.anchor _) v =
      -1 := by
  have c := scheduleLog_contacts h good bound hit
  obtain ⟨⟨q,mq,right⟩,ev⟩ := (links_anchor c cut).mp member
  obtain ⟨first,mark⟩ := pin_first c cut mq ((congrArg Port.wire right).trans ev)
  obtain ⟨b,hb⟩ := List.mem_iff_get.mp mq
  subst q
  let xs := table s Z t j H prev
  have early : later (Plan.step xs) (.inl b : Probe.Position xs.length) = false :=
    decide_eq_false (show ¬ (xs.get b).index - 1 ≠ 0 by rw [first]; decide)
  rw [replace_port h good bound hit cut valid nv (v := .inl b) (by simp [Probe.test]) right.symm]
  rw [expandedTest,physical,expanded,of_apply,ite_eq_right (by exact Bool.false_ne_true),
    ite_eq_right (Bool.eq_false_iff.mp early),installPin,of_apply,
    ite_eq_right (by exact Bool.false_ne_true)]
  have yes : pin s Z t j H xs (project (owner xs) (.inl b)) = true := mark
  rw [ite_eq_left yes]
  exact ite_eq_left (show Shell.Chain.project (owner xs) (Probe.anchor _) = inr (inr false) from rfl)

end UMP.HI.PhaseLink.Reduced.Static.Join
