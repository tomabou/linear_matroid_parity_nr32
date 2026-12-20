import UMP.WallWidth
import UMP.WallLocalBuds

/-! # Contact widths and occupied stages of a cached wall -/

namespace UMP.HI.PhaseLink.Reduced.Static
set_option synthInstance.maxSize 2048
open Dictionary Config Cover Finset Augment Peel Reverse
open Shell Shell.ChainWidth
open scoped symmDiff

variable {F : Type} [Field F] {n r N j : ℕ} {s P : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}
    {H : Wall n r N} {q : Node n r N × Node n r N} {b : Bool}
    {row : ℕ → Entry n r N F} {L i : ℕ}

variable [DecidableEq F] {k : ℕ} {T : Stored.Packed F s Z} {x y : Node n r N}
    {ds : List (Step2 (Node n r N))}

/-- Count all genuine stored exits, including when H is strictly below a
maximal wall. No nonvanishing at a larger wall is needed. -/
theorem CorrectAt.exitWidth_le (ok : CorrectAt s Z t j ps H row) (c : Contacts h t j ps)
    (good : Stored.unpack T = fundamental h) (bound : 2*n ≤ N)
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y) (cut : H ∈ cuts s Z t j)
    (mq : q ∈ keptPairs s Z t j) (l : q.1 ∈ H) (o : q.2 ∉ H)
    (b : Bool) (le : L ≤ capacity H) :
    exitWidth row (tipSide s Z q.1 b) L ≤ 4 * (localSupport (sideSet s b) H).card := by
  classical
  let U := localSupport (sideSet s b) H
  let m := fun a => (row a).ids
  let V := wallBuds s Z t j ps H b m
  let name : (↥U × Bool) ⊕ ↥V → Node n r N ⊕ Node n r N :=
    Sum.elim (fun e => tagged s Z (.inl (e.1.val,e.2))) (fun p => tagged s Z p.val.2)
  refine le_trans (pack_width (stages (tipSide s Z q.1 b) L) (fun i => m (i+1))
    (localColumn s Z t j ps H) name (widthGrade s Z t j q.1) ?_ ?_) ?_
  · intro i mi
    have il := mem_range.mp (mem_filter.mp mi).1
    exact ((ok (i+1) (by omega) (by omega)).basis (Named.localTest_iff s Z t j ps H)).independent
  · intro i mi R mR z nz
    have il := mem_range.mp (mem_filter.mp mi).1
    obtain ⟨sub,num⟩ := (ok (i+1) (by omega) (by omega)).actual R mR
    obtain ⟨ht,atSite⟩ := width_site c cut mq l o sub num (mem_filter.mp mi).2 nz
    refine ⟨ht,?_⟩
    rcases atSite with ⟨e,me,d,eq⟩|⟨p,mp,left,right,sd,eq⟩
    · exact ⟨.inl (⟨e,me⟩,d),eq.symm⟩
    · have mv : p ∈ V := by
        simp only [V,wallBuds,mem_filter]
        exact ⟨mp,left,right,sd,i,by omega,R,mR,by rw [← eq]; exact nz⟩
      exact ⟨.inr ⟨p,mv⟩,eq.symm⟩
  · rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Fintype.card_coe]
    have : V.card ≤ 2 * U.card := c.wallBuds_bound good bound hit cut b m
    change U.card * 2 + V.card ≤ 4 * U.card
    omega

open Records

/-- External contacts of one child. Private links and empty dummy exits
have no external numerical coefficient. -/
def contactWidth (s : UMP.Selection n) (Z : Finset (Fin r)) (H : Wall n r N)
    (row : ℕ → Entry n r N F) (q : Node n r N × Node n r N) (b : Bool) :=
  exitWidth row (tipSide s Z q.1 b) (last H row) + entranceWidth s Z q.2 b (last H row)

theorem CorrectAt.contactWidth_le (ok : CorrectAt s Z t j ps H row) (c : Contacts h t j ps)
    (good : Stored.unpack T = fundamental h) (bound : 2*n ≤ N)
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y) (cut : H ∈ cuts s Z t j)
    (mq : q ∈ keptPairs s Z t j) (l : q.1 ∈ H) (o : q.2 ∉ H) (b : Bool) :
    contactWidth s Z H row q b ≤ 5 * (localSupport (sideSet s b) H).card := by
  unfold contactWidth
  have := ok.exitWidth_le c good bound hit cut mq l o b (last_le H row)
  have := ok.entranceWidth_le c cut mq l o b
  omega

/-- All options on a side, including a single zero placeholder at each gap. -/
theorem CorrectAt.optionsWidth_le (ok : CorrectAt s Z t j ps H row) (c : Contacts h t j ps)
    (good : Stored.unpack T = fundamental h) (bound : 2*n ≤ N)
    (hit : (scheduleLog T N k).1 = .hit (t,ds) j x y) (cut : H ∈ cuts s Z t j)
    (mq : q ∈ keptPairs s Z t j) (l : q.1 ∈ H) (o : q.2 ∉ H) (b : Bool) :
    (∑ i ∈ stages (tipSide s Z q.1 b) (last H row), (options row (i+1)).length) ≤
      5 * (localSupport (sideSet s b) H).card := by
  refine le_trans (sum_le_sum (fun i _ => options_length_le row (i+1))) ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  have paid := ok.exitWidth_le c good bound hit cut mq l o b (last_le H row)
  unfold exitWidth at paid
  have := ok.stages_le c cut mq l o b
  omega

/-- One entry per external exit, plus the first entrance if present.
The two kinds are distinguished by some and none. -/
def contactList (s : UMP.Selection n) (Z : Finset (Fin r)) (H : Wall n r N)
    (row : ℕ → Entry n r N F) (q : Node n r N × Node n r N) (b : Bool) :
    List (Option (ℕ × UMP.Selection n)) :=
  let L := last H row
  let live := (List.range L).filter fun i => i%2 == tipSide s Z q.1 b
  (live.flatMap fun i => (row (i+1)).ids.map fun P => some (i+1,P)) ++
    if 0 < L ∧ (setup s Z N).base q.2 = b then [none] else []

omit [Field F] [DecidableEq F] in
theorem contactList_length (s : UMP.Selection n) (Z : Finset (Fin r)) (H : Wall n r N)
    (row : ℕ → Entry n r N F) (q : Node n r N × Node n r N) (b : Bool) :
    (contactList s Z H row q b).length = contactWidth s Z H row q b := by
  let live := (List.range (last H row)).filter fun i => i%2 == tipSide s Z q.1 b
  have nd : live.Nodup := List.nodup_range.filter _
  have set : live.toFinset = stages (tipSide s Z q.1 b) (last H row) := by
    ext i
    simp [live,stages]
  simp only [contactList,List.length_append,contactWidth,exitWidth]
  congr 1
  · simp only [List.length_flatMap,List.length_map]
    rw [← set,List.sum_toFinset _ nd]
  · unfold entranceWidth
    split <;> rfl

omit [Field F] [DecidableEq F] in
theorem mem_contactList_none :
    none ∈ contactList s Z H row q b ↔ 0 < last H row ∧ (setup s Z N).base q.2 = b := by
  simp only [contactList,List.mem_append,List.mem_flatMap,List.mem_map]
  split <;> simp_all

omit [Field F] [DecidableEq F] in
theorem mem_contactList_some :
    some (i+1,P) ∈ contactList s Z H row q b ↔
      i < last H row ∧ i%2 = tipSide s Z q.1 b ∧ P ∈ (row (i+1)).ids := by
  simp only [contactList,List.mem_append,List.mem_flatMap,List.mem_map]
  split <;> simp [and_assoc]

end UMP.HI.PhaseLink.Reduced.Static
