import UMP.DictionaryThreeScan

/-!
# Returning the two actual singleton labels for a length-three exchange

After a positive low scan the two high columns are independent. A second
root scan chooses two dropped singleton rows witnessing that independence.
This lets the next iteration start with a concrete completed basis.
-/

namespace UMP.Dictionary.Three

open Finset Augment

variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ} {A : PairMatrix F r n}
  {s : Selection n} {Z : Finset (Fin r)}

variable (M : Data s Z F)

def rowProbe (j k : Fin n) : Option (↥Z × ↥Z) :=
  Root.scan (Z.attach.sort (· ≤ ·)) (readHigh M j) (readHigh M k) id

def select (i : ↥s) (j k : Fin n) : Option (Selection n × Finset (Fin r)) :=
  (rowProbe M j k).map (fun p => (replace i j k, Z \ {p.1.val,p.2.val}))

def scanWithRows : List ↥s → Option (Selection n × Finset (Fin r))
  | [] => none
  | i :: is =>
    match probe M i with
    | none => scanWithRows is
    | some (j,k) => select M i j k

def next := scanWithRows M (s.attach.sort (· ≤ ·))

variable (h : Completed A s Z)

theorem rowProbe_spec {j k : Fin n} (hj : j ∉ s) (hk : k ∉ s)
    (hi : Root.Independent (high h j) (high h k)) :
    ∃ x y, rowProbe (fundamental h) j k = some (x,y) ∧
      Root.Cross (high h j) (high h k) x y := by
  have scan : Root.ScanSpec (readHigh (fundamental h) j) (readHigh (fundamental h) k) id
      (rowProbe (fundamental h) j k) :=
    Root.scan_spec (Z.attach.sort (· ≤ ·)) (by intro; simp) _ _ _
  rw [high_eq h hj,high_eq h hk] at scan
  cases eq : rowProbe (fundamental h) j k with
  | none =>
    obtain ⟨x,y,c⟩ := hi
    rw [eq] at scan
    exact (scan ⟨x,y,c,by intro he; change x = y at he; subst y; exact c rfl⟩).elim
  | some p =>
    obtain ⟨x,y⟩ := p
    rw [eq] at scan
    exact ⟨x,y,rfl,scan.1⟩

theorem select_spec (b : Blocked A s) {i : ↥s} {j k : Fin n}
    (p : probe (fundamental h) i = some (j,k)) :
    ∃ W ⊆ Z, select (fundamental h) i j k = some (replace i j k, W) ∧
      Completed A (replace i j k) W := by
  have scan : Root.ScanSpec (readLow (fundamental h) i false)
      (readLow (fundamental h) i true) (color (fundamental h)) (probe (fundamental h) i) :=
    Root.scan_spec (List.finRange n) (by intro; simp) _ _ _
  rw [p] at scan
  obtain ⟨hj,hk,lo,hi⟩ := (test_iff h i j k).mp scan
  obtain ⟨x,y,eq,cross⟩ := rowProbe_spec h hj hk hi
  have xy : x ≠ y := by intro e; subst y; exact cross rfl
  have jk : j ≠ k := by intro e; subst k; exact lo rfl
  let W := Z \ {x.val,y.val}
  have hz : {x.val,y.val} ⊆ Z :=
    insert_subset_iff.mpr ⟨x.property,singleton_subset_iff.mpr y.property⟩
  let f : Four s (replace i j k) Z W :=
    ⟨i,j,k,x,y,replace_out i hj hk,replace_in i hj hk,Finset.sdiff_sdiff_eq_self hz,jk,xy⟩
  have hw : W ⊆ Z := sdiff_subset
  exact ⟨W,hw,by simp [select,eq,W],(f.test h b hw).mpr ⟨lo,cross⟩⟩

theorem scanWithRows_spec (b : Blocked A s) (xs : List ↥s) :
    match scanWithRows (fundamental h) xs with
    | none => search (fundamental h) xs = none
    | some (t,W) => search (fundamental h) xs = some t ∧ W ⊆ Z ∧ Completed A t W := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    rw [scanWithRows,search]
    cases p : probe (fundamental h) i with
    | none => exact ih
    | some a =>
      obtain ⟨j,k⟩ := a
      obtain ⟨W,hw,he,ok⟩ := select_spec h b p
      simp only [he]
      exact ⟨trivial,hw,ok⟩

theorem next_spec (b : Blocked A s) :
    match next (fundamental h) with
    | none => ∀ t, Gain A s t → 5 ≤ distance s t
    | some (t,W) => Shortest A s t ∧ distance s t = 3 ∧ W ⊆ Z ∧ Completed A t W := by
  have a := run_spec h b
  have c := scanWithRows_spec h b (s.attach.sort (· ≤ ·))
  unfold run at a
  unfold next
  cases e : scanWithRows (fundamental h) (s.attach.sort (· ≤ ·)) with
  | none =>
    rw [e] at c
    rw [c] at a
    exact a
  | some p =>
    obtain ⟨t,W⟩ := p
    rw [e] at c
    rw [c.1] at a
    exact ⟨a.1,a.2,c.2⟩

end UMP.Dictionary.Three
