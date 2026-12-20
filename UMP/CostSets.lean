import UMP.PanelsExecDictionary

/-!
A closed scalar trace for the sets needed at the entrance to a panel exchange.
The input convention for an unordered finite set is one occurrence of each
of its indices, in any order. The only loop that inspects this order is
scatter. Its output, including its trace, is invariant under permutations.
-/
namespace UMP.CostSets

variable {n r : ℕ}

inductive Op where
  | read | write | test | step

open Op

/-- The trace is instrumentation. Its events are charged individually. -/
abbrev Trace := List Op

def clear : (n : ℕ) → Vector Bool n × Trace
  | 0 => (#v[], [test])
  | n+1 =>
    let a := clear n
    (a.1.push false, test :: step :: write :: a.2)

theorem clear_spec (n : ℕ) :
    clear n = (Vector.replicate n false, (List.replicate n [test,step,write]).flatten ++ [test]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [clear,ih,List.replicate_succ,List.flatten_cons,List.append_assoc]
    congr 1
    ext i h
    rw [Vector.getElem_push]
    split <;> simp

def scatter : List (Fin n) → Vector Bool n × Trace
  | [] =>
    let z := clear n
    (z.1, test :: z.2)
  | i::xs =>
    let z := scatter xs
    (z.1.set i.val true, test :: step :: read :: write :: z.2)

theorem scatter_bit (xs : List (Fin n)) (i : Fin n) :
    (scatter xs).1[i.val] = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [scatter,clear_spec]
  | cons j xs ih =>
    by_cases h : i.val = j.val
    · obtain rfl := Fin.ext h
      simp [scatter]
    · have h' : i ≠ j := by exact fun he => h (congrArg Fin.val he)
      simp [scatter,Ne.symm h,h',ih]

theorem scatter_trace (xs : List (Fin n)) :
    (scatter xs).2 = (List.replicate xs.length [test,step,read,write]).flatten ++
                      test :: (clear n).2 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp [scatter,ih,List.replicate_succ]

def scatterSet (s : Finset (Fin n)) : Vector Bool n × Trace :=
  Quot.lift (scatter (n := n)) (by
    intro xs ys hp
    apply Prod.ext
    · ext i hi
      apply Bool.eq_iff_iff.mpr
      exact (scatter_bit xs ⟨i,hi⟩).trans (hp.mem_iff.trans (scatter_bit ys ⟨i,hi⟩).symm)
    · rw [scatter_trace, scatter_trace,hp.length_eq]) s.val

theorem scatterSet_bit (s : Finset (Fin n)) (i : Fin n) :
    (scatterSet s).1[i.val] = true ↔ i ∈ s := by
  rcases s with ⟨⟨xs⟩,hs⟩
  exact scatter_bit xs i

theorem scatterSet_le (s : Finset (Fin n)) :
    (scatterSet s).2.length ≤ 7*n+2 := by
  have h : s.card ≤ n := by simpa using Finset.card_le_univ s
  rcases s with ⟨⟨xs⟩,hs⟩
  change xs.length ≤ n at h
  change (scatter xs).2.length ≤ _
  rw [scatter_trace,clear_spec]
  simp
  omega

/-- Scan the whole range once. A surviving index carries just an erased
membership proof. Both membership tests read a single bit. -/
def scan (s t : Finset (Fin n)) (a b : Vector Bool n)
    (ha : ∀ i : Fin n, a[i.val] = true ↔ i ∈ s) :
    List (Fin n) → List ↥s × Trace
  | [] => ([],[test])
  | i::xs =>
    let z := scan s t a b ha xs
    if h : a[i.val] = true then
      if b[i.val] = true then
        (z.1,test :: step :: read :: test :: read :: test :: z.2)
      else
        (⟨i, (ha i).mp h⟩ :: z.1,
          test :: step :: read :: test :: read :: test :: write :: step :: z.2)
    else
      (z.1,test :: step :: read :: test :: z.2)

def select (S : Finset (Fin n)) (i : Fin n) : Option ↥S :=
  if h : i ∈ S then some ⟨i,h⟩ else none

theorem select_sorted (S : Finset (Fin n)) :
    (List.finRange n).filterMap (select S) = S.attach.sort (· ≤ ·) := by
  have vals (xs : List (Fin n)) :
      (xs.filterMap (select S)).map Subtype.val = xs.filter (fun i => decide (i ∈ S)) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      by_cases h : i ∈ S <;> simp [select,h,ih]
  have sorted : (List.finRange n).filter (fun i => decide (i ∈ S)) =
      (S.attach.sort (· ≤ ·)).map Subtype.val := by
    apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    · exact List.Pairwise.filter _ ((List.pairwise_lt_finRange _).imp (fun h => le_of_lt h))
    · exact List.Pairwise.map _ (fun _ _ h => h) (S.attach.pairwise_sort (· ≤ ·))
    apply (List.perm_ext_iff_of_nodup (List.Nodup.filter _ (List.nodup_finRange n))
      (List.Nodup.map Subtype.val_injective (S.attach.sort_nodup _))).mpr
    intro j
    rw [List.mem_filter,List.mem_map]
    constructor
    · rintro ⟨_,h⟩
      exact ⟨⟨j,of_decide_eq_true h⟩,by simp,rfl⟩
    · rintro ⟨i,_,rfl⟩
      exact ⟨List.mem_finRange _,decide_eq_true i.property⟩
  apply List.map_injective_iff.mpr Subtype.val_injective
  rw [vals,sorted]

theorem scan_spec (s t : Finset (Fin n)) (a b : Vector Bool n)
    (ha : ∀ i : Fin n, a[i.val] = true ↔ i ∈ s)
    (hb : ∀ i : Fin n, b[i.val] = true ↔ i ∈ t) (xs : List (Fin n)) :
    (scan s t a b ha xs).1 =
      (xs.filterMap (select s)).filter (fun x => decide (x.val ∉ t)) ∧
    (scan s t a b ha xs).2.length ≤ 8*xs.length+1 := by
  induction xs with
  | nil => simp [scan]
  | cons i xs ih =>
    rw [scan]
    by_cases hs : i ∈ s
    · rw [dite_eq_left ((ha i).mpr hs)]
      by_cases ht : i ∈ t
      · rw [ite_eq_left ((hb i).mpr ht)]
        simp [select,hs,ht,ih.1]
        omega
      · rw [ite_eq_right (mt (hb i).mp ht)]
        simp [select,hs,ht,ih.1]
        omega
    · rw [dite_eq_right (mt (ha i).mp hs)]
      simp [select,hs,ih.1]
      omega

def diff (s t : Finset (Fin n)) : List ↥s × Trace :=
  let a := scatterSet s
  let b := scatterSet t
  let z := scan s t a.1 b.1 (scatterSet_bit s) (List.finRange n)
  (z.1, a.2 ++ b.2 ++ z.2)

theorem diff_spec (s t : Finset (Fin n)) :
    (diff s t).1 = (s.attach.sort (· ≤ ·)).filter (fun x => decide (x.val ∉ t)) ∧
    (diff s t).1.length ≤ n ∧ (diff s t).2.length ≤ 22*n+5 := by
  have h := scan_spec s t _ _ (scatterSet_bit s) (scatterSet_bit t) (List.finRange n)
  rw [select_sorted,List.length_finRange] at h
  simp only [diff, List.length_append, h.1, true_and]
  constructor
  · refine (List.length_filter_le _ _).trans ?_
    simpa using Finset.card_le_univ s
  · have := scatterSet_le s
    have := scatterSet_le t
    omega

/-- One output write for each singleton. -/
def singletonOut {s : Finset (Fin n)} {Z : Finset (Fin r)} :
    List ↥Z → List (Dictionary.Index s Z) × Trace
  | [] => ([], [test])
  | x::xs =>
    let z := singletonOut xs
    (.inr x :: z.1, test :: read :: step :: write :: step :: z.2)

/-- Two sequential output writes per pair. Passing the already emitted
singleton suffix avoids a final copying pass. -/
def rowOut {s : Finset (Fin n)} {Z : Finset (Fin r)}
    (tail : List (Dictionary.Index s Z)) : List ↥s → List (Dictionary.Index s Z) × Trace
  | [] => (tail, [test])
  | x::xs =>
    let z := rowOut tail xs
    (.inl (x,false) :: .inl (x,true) :: z.1,
     test :: read :: step :: write :: step :: write :: step :: z.2)

def colOut {s : Finset (Fin n)} :
    List ↥s → List (Fin n × Bool) × Trace
  | [] => ([], [test])
  | x::xs =>
    let z := colOut xs
    ((x.val,false) :: (x.val,true) :: z.1,
     test :: read :: step :: write :: step :: write :: step :: z.2)

theorem singletonOut_spec (s : Finset (Fin n)) {Z : Finset (Fin r)} (xs : List ↥Z) :
    let z := singletonOut (s := s) xs
    z.1 = xs.map Sum.inr ∧ z.2.length = 5*xs.length+1 := by
  induction xs with
  | nil => simp [singletonOut]
  | cons i xs ih =>
    simp [singletonOut, ih.1, ih.2, Nat.mul_add, Nat.add_assoc]

theorem rowOut_spec {s : Finset (Fin n)} {Z : Finset (Fin r)}
    (tail : List (Dictionary.Index s Z)) (xs : List ↥s) :
    let z := rowOut tail xs
    z.1 = (xs ×ˢ [false,true]).map Sum.inl ++ tail ∧ z.2.length = 7*xs.length+1 := by
  induction xs with
  | nil => simp [rowOut]
  | cons i xs ih =>
    simp [rowOut, ih.1, ih.2, List.product_cons, Nat.mul_add, Nat.add_assoc]

theorem colOut_spec {s : Finset (Fin n)} (xs : List ↥s) :
    let z := colOut xs
    z.1 = xs.map Subtype.val ×ˢ [false,true] ∧ z.2.length = 7*xs.length+1 := by
  induction xs with
  | nil => simp [colOut]
  | cons i xs ih =>
    simp [colOut, ih.1, ih.2, List.product_cons, Nat.mul_add, Nat.add_assoc]

open Dictionary Panels.Exec

def scanRows (s t : Finset (Fin n)) (Z W : Finset (Fin r)) :
    List (Index s Z) × Trace :=
  let a := diff s t
  let b := diff Z W
  let c := singletonOut (s := s) b.1
  let d := rowOut c.1 a.1
  (d.1, a.2 ++ b.2 ++ c.2 ++ d.2)

def scanCols (s t : Finset (Fin n)) : List (Fin n × Bool) × Trace :=
  let a := diff t s
  let b := colOut a.1
  (b.1, a.2 ++ b.2)

theorem scanRows_spec (s t : Finset (Fin n)) (Z W : Finset (Fin r)) :
    (scanRows s t Z W).1 = rows s t Z W ∧
    (scanRows s t Z W).2.length ≤ 29*n+27*r+12 := by
  have h := diff_spec s t
  have k := diff_spec Z W
  have a := singletonOut_spec s (diff Z W).1
  have b := rowOut_spec (singletonOut (s := s) (diff Z W).1).1 (diff s t).1
  constructor
  · have left (xs : List ↥s) :
        ((xs ×ˢ [false,true]).map Sum.inl).filter (fun i => decide (i ∈ removed s t Z W)) =
        ((xs.filter (fun i => decide (i.val ∉ t))) ×ˢ [false,true]).map Sum.inl := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        by_cases ht : x.val ∈ t <;> simp [List.product_cons,ht,ih]
    have right (xs : List ↥Z) :
        (xs.map Sum.inr).filter (fun i => decide (i ∈ removed s t Z W)) =
        (xs.filter (fun i => decide (i.val ∉ W))).map Sum.inr := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        by_cases hw : x.val ∈ W <;> simp [hw,ih]
    simp only [scanRows]
    rw [b.1,a.1,h.1,k.1]
    simp only [rows, List.filter_append, left, right]
  · simp only [scanRows,List.length_append,b.2,a.2]
    omega

theorem scanCols_spec (s t : Finset (Fin n)) :
    (scanCols s t).1 = cols s t ∧
    (scanCols s t).2.length ≤ 29*n+6 := by
  have h := diff_spec t s
  have b := colOut_spec (diff t s).1
  constructor
  · simp only [scanCols,cols]
    rw [b.1,h.1]
    congr 1
    apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    · exact List.Pairwise.map _ (fun _ _ h => h) (List.Pairwise.filter _
        (t.attach.pairwise_sort (· ≤ ·)))
    · exact (t \ s).pairwise_sort (· ≤ ·)
    apply (List.perm_ext_iff_of_nodup (List.Nodup.map Subtype.val_injective
      (List.Nodup.filter _ (t.attach.sort_nodup _))) ((t \ s).sort_nodup _)).mpr
    intro j
    simp [and_comm]
  · simp only [scanCols,List.length_append,b.2]
    omega

end UMP.CostSets
