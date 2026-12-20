import UMP.PanelsExecDictionary

/-!
# Exact executable batched restoration

Inside a panel, retain the factors of the rank-one corrections. At its
boundary the whole table is recovered by a single product of inner
dimension equal to the width of that panel. The proof here is semantic.
A scalar instruction count for evaluations of the factors is separate.
-/

namespace UMP.Panels.Exec
open Matrix Module Augment Dictionary
variable {F I J : Type} [Field F] [DecidableEq I]

abbrev Term (I J F : Type) := (I → F) × (J → F)

def term (M : Matrix I J F) (i : I) (j : J) : Term I J F :=
  let a := (M i j)⁻¹
  (fun k => if k = i then a - 1 else -(M k j * a), M i)

def flush (M : Matrix I J F) (ts : List (Term I J F)) : Matrix I J F :=
  let L := Matrix.of fun i k => (ts.get k).1 i
  let R := Matrix.of fun k j => (ts.get k).2 j
  M + L * R

omit [DecidableEq I] in
@[simp] theorem flush_nil (M : Matrix I J F) : flush M [] = M := by
  ext i j
  simp [flush]

theorem flush_step (M : Matrix I J F) (i : I) (j : J) (ts : List (Term I J F)) :
    flush M (term M i j :: ts) = flush (update M i j) ts := by
  ext k l
  simp only [flush, Matrix.add_apply, Matrix.mul_apply, List.length_cons]
  rw [Fin.sum_univ_succ]
  simp only [Matrix.of_apply, List.get_cons_zero, ← add_assoc]
  congr 1
  by_cases h : k = i
  · subst k; simp [term, update, sub_mul]
  · simp [term, update, h, sub_eq_add_neg]

variable [DecidableEq F]

def prepare (fresh : List J) :
    List I → Matrix I J F → Option (List (Term I J F) × (I → Option J))
  | [], _ => some ([],fun _ => none)
  | i :: is,M =>
    match fresh.find? (fun j => M i j != 0) with
    | none => none
    | some j => (prepare fresh is (update M i j)).map (fun z =>
        (term M i j :: z.1,Function.update z.2 i (some j)))

def panel (fresh : List J) (rs : List I) (M : Matrix I J F) : Option (Output I J F) :=
  (prepare fresh rs M).map (fun z => (flush M z.1, z.2))

theorem panel_eq (fresh : List J) (rs : List I) (M : Matrix I J F) :
    panel fresh rs M = run fresh rs M := by
  unfold panel
  induction rs generalizing M with
  | nil => simp [prepare, run]
  | cons i is ih =>
    rw [prepare, run]
    cases fresh.find? (fun j => M i j != 0) with
    | none => rfl
    | some j =>
      simp only [← ih]
      cases prepare fresh is (update M i j) <;> simp [flush_step]

theorem width (fresh : List J) (rs : List I) (M : Matrix I J F)
    {ts : List (Term I J F)} {src : I → Option J}
    (h : prepare fresh rs M = some (ts,src)) :
    ts.length = rs.length := by
  induction rs generalizing M ts src with
  | nil => simp [prepare] at h; simp [h.1]
  | cons i is ih =>
    rw [prepare] at h
    split at h
    · contradiction
    · next j _ =>
      cases he : prepare fresh is (update M i j) with
      | none => simp [he] at h
      | some z =>
        simp [he] at h
        rw [← h.1,List.length_cons,List.length_cons,ih _ he]

def join (early late : I → Option J) (i : I) := (early i).or (late i)

theorem run_append (fresh : List J) (a b : List I) (M : Matrix I J F) :
    run fresh (a ++ b) M =
      (run fresh a M).bind fun z => (run fresh b z.1).map fun y => (y.1,join z.2 y.2) := by
  induction a generalizing M with
  | nil =>
    simp only [List.nil_append,run,Option.bind_some]
    cases run fresh b M with
    | none => rfl
    | some z => rfl
  | cons i is ih =>
    simp only [List.cons_append, run, ih]
    cases fresh.find? (fun j => M i j != 0) with
    | none => rfl
    | some j =>
      simp only
      cases run fresh is (update M i j) with
      | none => rfl
      | some z =>
        simp only [Option.map_some,Option.bind_some]
        cases run fresh b z.1 with
        | none => rfl
        | some y =>
          simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
          funext k
          by_cases h : k = i
          · subst k; simp [join]
          · simp [join,h]

def batches (b : ℕ) (fresh : List J) :
    ℕ → List I → Matrix I J F → Option (Output I J F)
  | 0,_,M => some (M,fun _ => none)
  | k+1,rs,M => (panel fresh (rs.take b) M).bind fun z =>
      (batches b fresh k (rs.drop b) z.1).map fun y => (y.1,join z.2 y.2)

theorem batches_eq (b : ℕ) (fresh : List J) (k : ℕ) (rs : List I) (M : Matrix I J F)
    (hk : rs.length ≤ b*k) : batches b fresh k rs M = run fresh rs M := by
  induction k generalizing rs M with
  | zero =>
    have e : rs = [] := by simpa using hk
    rw [e]; rfl
  | succ k ih =>
    have h : (rs.drop b).length ≤ b*k := by
      rw [List.length_drop]
      rw [Nat.mul_succ] at hk
      omega
    have he := run_append fresh (rs.take b) (rs.drop b) M
    rw [List.take_append_drop] at he
    rw [he,batches,panel_eq]
    simp only [fun A => ih (rs.drop b) A h]

def batched (b : ℕ) (fresh : List J) (rs : List I) (M : Matrix I J F) :=
  batches b fresh ((rs.length + b - 1) / b) rs M

theorem batched_eq {b : ℕ} (hb : 0 < b) (fresh : List J) (rs : List I)
    (M : Matrix I J F) : batched b fresh rs M = run fresh rs M := by
  apply batches_eq
  have h := Nat.lt_mul_div_succ (rs.length + b - 1) hb
  rw [Nat.mul_succ] at h
  omega

variable {r n : ℕ} {A : PairMatrix F r n} {s t : Selection n} {Z W : Finset (Fin r)}

def restoreBatched (b : ℕ) (s t : Selection n) (Z W : Finset (Fin r))
    (M : Matrix (Index s Z) (Fin n × Bool) F) :=
  batched b (cols s t) (rows s t Z W) M

/-- The batched program accepts the old fundamental matrix directly.
For a legal exchange it succeeds and returns the new table and label map. -/
theorem restoreBatched_spec (h : Completed A s Z) (h' : Completed A t W) (hw : W ⊆ Z)
    {b : ℕ} (hb : 0 < b) :
    ∃ (δ : Index s Z ≃ Index t W) (src : Index s Z → Option (Fin n × Bool)),
      restoreBatched b s t Z W (fundamental h) =
        some ((fundamental h').submatrix δ id,src) ∧
      (∀ i ∈ removed s t Z W, ∃ j : Fin n × Bool,
        j.1 ∈ t \ s ∧ src i = some j ∧ h'.basis (δ i) = fun x => A x j) ∧
      (∀ i ∉ removed s t Z W, src i = none ∧ h'.basis (δ i) = h.basis i) := by
  unfold restoreBatched
  rw [batched_eq hb]
  exact restoreTable_spec h h' hw

theorem rows_length (s t : Selection n) (Z W : Finset (Fin r)) :
    (rows s t Z W).length = (removed s t Z W).card := by
  have he : (rows s t Z W).toFinset = removed s t Z W := by ext; simp
  rw [← he, List.toFinset_card_of_nodup (rows_nodup s t Z W)]

end UMP.Panels.Exec
