import UMP.WallRecordList
import UMP.HIWallTestCache
import UMP.HIShellGroupGrade
import UMP.ShellBandSparseHI

/-! The last saved column is nonzero, so it bounds even the intermediate
zero steps. Both reflected stages are strictly above the parent's tip. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Records
set_option synthInstance.maxSize 4096
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open scoped symmDiff
variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H C : Wall n r N} {k : ℕ} {row : ℕ → Entry n r N F}
    {q : Node n r N × Node n r N}

open Shell.Chain

/-- The bud with the same splitting pair as the tip. -/
def wallBud (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) : Node n r N :=
  let E := (keptPairs s Z t j).filter fun q => q.1 ∈ H ∧ q.2 ∉ H
  let B := E.image Prod.snd
  let := LinearOrder.lift' wallID (wallID_inj (n := n) (r := r) (N := N))
  if m : B.Nonempty then B.min' m else .inr (.inr (0,false))

def beginAt (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F)
    (j : ℕ) (H : Wall n r N) : ℕ :=
  (((setup s Z N).frozen t j).positivePart.level (lookupTip s Z t j H)).toNat

theorem endpoints (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (sp : Split (keptPairs s Z t j) H q) :
    lookupTip s Z t j H = q.1 ∧ wallBud s Z t j H = q.2 := by
  let E := (keptPairs s Z t j).filter fun p => p.1 ∈ H ∧ p.2 ∉ H
  let := LinearOrder.lift' wallID (wallID_inj (n := n) (r := r) (N := N))
  have both (f : Node n r N × Node n r N → Node n r N) :
      ∃ ne : (E.image f).Nonempty, (E.image f).min' ne = f q := by
    have ne : (E.image f).Nonempty := ⟨_,mem_image_of_mem f (mem_filter.mpr sp)⟩
    obtain ⟨p,mp,e⟩ := mem_image.mp (Finset.min'_mem _ ne)
    refine ⟨ne,e.symm.trans (congrArg f ?_)⟩
    exact c.reduced_external_buds.split_unique mh (mem_filter.mp mp) sp
  obtain ⟨nt,et⟩ := both Prod.fst
  obtain ⟨nb,eb⟩ := both Prod.snd
  rw [lookupTip,wallBud,dite_eq_left nt,dite_eq_left nb]
  exact ⟨et,eb⟩

theorem split_read (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j) :
    Split (keptPairs s Z t j) H (lookupTip s Z t j H,wallBud s Z t j H) := by
  obtain ⟨q,m,l,r,_⟩ := c.reduced_external_buds.split _ mh
  obtain ⟨a,b⟩ := endpoints c mh (q := q) ⟨m,l,r⟩
  rw [a,b]
  exact ⟨m,l,r⟩

theorem saved (c : Contacts h t j ps) (mc : C ∈ cuts s Z t j)
    (valid : CorrectAt s Z t j ps C row) (m : (k,some P) ∈ ladder C row) :
    localSupport P C = P ∧ P.card = k ∧
      wallColumn s Z t j ps C P ≠ 0 ∧ Band.Two (wallColumn s Z t j ps C P) ∧
      ∃ u : Fˣ, (row k).read P = (u : F) • wallColumn s Z t j ps C P := by
  obtain ⟨lo,hi,op⟩ := mem_ladder.mp m
  have cap := hi.trans (last_le C row)
  have l : P ∈ atLength row k := by
    rw [atLength,ite_eq_right lo.ne']
    exact mem_options.mp op
  have b := valid.basis c mc cap
  obtain ⟨sub,num⟩ := b.genuine _ l
  refine ⟨filter_eq_self.mpr (fun _ q => (mem_filter.mp (sub q)).2),num,?_,b.sparse _ l,?_⟩
  · obtain ⟨i,e⟩ := List.mem_iff_get.mp l
    exact e ▸ b.independent.ne_zero i
  · have ray := valid.vector c mc cap l
    rw [atVector,ite_eq_right lo.ne'] at ray
    exact ray

def column (row : ℕ → Entry n r N F) (k : ℕ) : Option (UMP.Selection n) →
    Node n r N ⊕ Node n r N → F
  | none => 0
  | some P => (row k).read P

variable {a : Option (UMP.Selection n)}

theorem column_zero (c : Contacts h t j ps) (mc : C ∈ cuts s Z t j)
    (valid : CorrectAt s Z t j ps C row) (m : (k,a) ∈ ladder C row) :
    column row k a = 0 ↔ a = none := by
  cases a with
  | none => simp [column]
  | some P =>
    obtain ⟨_,_,nz,_,u,ray⟩ := saved c mc valid m
    simp [column,ray,u.ne_zero,nz]

theorem child_record (c : Contacts h t j ps)
    (ch : Child ((setup s Z N).frozen t j).positivePart H C)
    (valid : CorrectAt s Z t j ps C row) (m : (k,a) ∈ ladder C row) :
    ChildRecord s Z t j ps H (beginAt s Z t j C) (k-1) (column row k a) := by
  obtain ⟨mq,l,r⟩ := split_read c ch.1
  cases a with
  | none => exact .inl ⟨.inl (lookupTip s Z t j C),fun _ nz => (nz rfl).elim⟩
  | some P =>
    obtain ⟨all,num,_,two,u,ray⟩ := saved c ch.1 valid m
    have lo := (mem_ladder.mp m).1
    refine .inr ⟨C,ch.1,ch.2,_,mq,l,r,rfl,P,by rw [all,num]; omega,two,?_⟩
    intro z nz zero
    exact nz (by rw [column,ray,Pi.smul_apply,zero,smul_zero])

variable [DecidableEq F] {x y : Node n r N} {T : Stored.Packed F s Z}
    {ds : List (Step2 (Node n r N))} {fuel : ℕ}

theorem column_support (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mc : C ∈ cuts s Z t j) (valid : CorrectAt s Z t j (ds.map Step2.pivot) C row)
    (m : (k,a) ∈ ladder C row) {w} (nz : column row k a w ≠ 0) :
    (∃ z ∈ C, w = tagged s Z z) ∧ slotLevel s Z t j w = beginAt s Z t j C + k := by
  have c := scheduleLog_contacts h good bound hit
  cases a with
  | none => exact (nz rfl).elim
  | some P =>
    obtain ⟨all,num,_,_,u,ray⟩ := saved c mc valid m
    have trueNZ : wallColumn s Z t j (ds.map Step2.pivot) C P w ≠ 0 :=
      fun zero => nz (by rw [column,ray,Pi.smul_apply,zero,smul_zero])
    obtain ⟨z,inside,name,pass,_⟩ := Named.read_support _ _ _ _ _ _ trueNZ
    have mz : z ∈ C := (mem_inter.mp (mem_filter.mp inside).1).2
    have ok := (pass _ (local_gate_self c.src mc (s ∆ P)) mz).2
    obtain ⟨mq,l,r⟩ := split_read c mc
    have eq := c.eligible_level mc mq l r ok
    obtain ⟨nn,_⟩ := local_height_range h good bound hit mc mq l r mz
    constructor
    · refine ⟨z,mz,?_⟩
      rw [tagged,(mem_filter.mp inside).2,name]
    · rw [name,level_tag,beginAt]
      dsimp only at eq nn
      rw [all,num] at eq
      omega

theorem last_room (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (ch : Child ((setup s Z N).frozen t j).positivePart H C)
    (valid : CorrectAt s Z t j (ds.map Step2.pivot) C row)
    (pos : 0 < last C row) :
    let D := ((setup s Z N).frozen t j).positivePart
    let p := beginAt s Z t j C
    p + last C row + p ≤ (D.nodeTime C).toNat ∧
      p + last C row + p + 2 ≤ (D.nodeTime H).toNat := by
  intro D p
  have c := scheduleLog_contacts h good bound hit
  obtain ⟨P,m⟩ := List.exists_mem_of_ne_nil _ (last_nonempty pos)
  have mem := ladder_complete pos (last_le C row) m
  obtain ⟨all,num,nz,_,_⟩ := saved c ch.1 valid mem
  obtain ⟨mq,l,r⟩ := split_read c ch.1
  have room := child_exit_room h good bound hit ch.1 ch.2 mq l r nz
  obtain ⟨w,mw⟩ : ∃ w, wallColumn s Z t j (ds.map Step2.pivot) C P w ≠ 0 := by
    by_contra! all
    exact nz (funext all)
  obtain ⟨z,inside,_,pass,_⟩ := Named.read_support _ _ _ _ _ _ mw
  have mz : z ∈ C := (mem_inter.mp (mem_filter.mp inside).1).2
  have ok := (pass _ (local_gate_self c.src ch.1 (s ∆ P)) mz).2
  have eq := c.eligible_level ch.1 mq l r ok
  obtain ⟨nn,_,_,ceil⟩ := local_height_range h good bound hit ch.1 mq l r mz
  dsimp only [D,p,beginAt] at *
  rw [all,num] at room eq
  omega

theorem grades (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j)
    (ch : Child ((setup s Z N).frozen t j).positivePart H C)
    (valid : CorrectAt s Z t j (ds.map Step2.pivot) C row)
    (m : (k,a) ∈ ladder C row) :
    let p := beginAt s Z t j H
    let D := 2*t.tick H + 1
    let out := beginAt s Z t j C + k
    let enter := D + 1 - out
    p < out ∧ out ≤ D - p ∧ p < enter ∧ enter ≤ D - p ∧ enter + out = D + 1 := by
  obtain ⟨lo,hi,_⟩ := mem_ladder.mp m
  have room := (last_room h good bound hit ch valid (lo.trans_le hi)).2
  have c := scheduleLog_contacts h good bound hit
  have sp := split_read c mh
  have child := split_read c ch.1
  have lower := (local_height_range h good bound hit mh sp.1 sp.2.1 sp.2.2
    (ch.2.1.1 child.2.1)).2.2.1
  have low : beginAt s Z t j H ≤ beginAt s Z t j C := Int.toNat_le_toNat lower
  rw [logged_nodeTime h good bound hit mh] at room
  dsimp only
  omega

end UMP.HI.PhaseLink.Reduced.Static.Records
