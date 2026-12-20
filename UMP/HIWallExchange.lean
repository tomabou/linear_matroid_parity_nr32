import UMP.StoredFast

/-!
# Row-wise packing after dictionary exchange

For a successful batch, find the old position once per active target row.
The source row is chosen before materializing its vector. The result
agrees as a packed value, including inactive positions and failure cases.
-/

namespace UMP.Stored
open Augment Dictionary Dictionary.Three Finset Panels.Exec

variable {F : Type} {r n : ℕ} {s t : Selection n} {Z W : Finset (Fin r)}

theorem mem_all_rows (i : Index s Z) : i ∈ rows s ∅ Z ∅ := by
  rw [mem_rows]
  cases i <;> simp

theorem mem_all_cols (j : Fin n × Bool) : j ∈ cols ∅ univ := by simp

theorem all_cols_nodup (n : ℕ) :
    (cols (∅ : Selection n) univ).Nodup :=
  (Finset.sort_nodup _ _).product (by decide : [false,true].Nodup)

theorem all_cols_length (n : ℕ) :
    (cols (∅ : Selection n) univ).length = 2*n := by
  simp [cols,List.length_product,Nat.mul_comm]

theorem all_rows_length [Field F] {A : PairMatrix F r n} (h : Completed A s Z) :
    (rows s ∅ Z ∅).length = r := by
  have full : removed s ∅ Z ∅ = univ :=
    eq_univ_of_forall fun i => (mem_rows i).mp (mem_all_rows i)
  rw [rows_length,full,Finset.card_univ]
  simpa [Index,Nat.mul_comm] using h.2

/-- Materialize each active row once. No call to the reader on inactive slots. -/
def packLines (read : Index t W → Line F n) : Packed F t W :=
  ⟨Vector.ofFn fun i =>
    if h : i ∈ t then some (read (.inl (⟨i,h⟩,false)),read (.inl (⟨i,h⟩,true)))
    else none,
   Vector.ofFn fun i => if h : i ∈ W then some (read (.inr ⟨i,h⟩)) else none⟩

variable [Field F]

def orderPack (s t : Selection n) (Z W : Finset (Fin r))
    (z : Option (Output (Index s Z) (Fin n × Bool) F)) : Packed F t W :=
  match z with
  | none => pack 0
  | some (N,src) =>
    packLines fun k =>
      match locate src k with
      | none => line (fun _ => 0)
      | some i => line (N i)

theorem orderPack_some (t : Selection n) (W : Finset (Fin r))
    (N : Data s Z F) (src : Index s Z → Option (Fin n × Bool)) :
    orderPack s t Z W (some (N,src)) =
      pack (Matrix.of fun k j => match locate src k with
        | none => 0
        | some i => N i j) := by
  let M : Data t W F := Matrix.of fun k j => match locate src k with
    | none => 0
    | some i => N i j
  change orderPack s t Z W (some (N,src)) = packLines (fun k => line (M k))
  rw [orderPack]
  apply congrArg packLines
  funext k
  unfold M
  cases he : locate src k <;> apply congrArg line <;> funext j <;> simp [he]

variable [DecidableEq F]

theorem orderPack_run (t : Selection n) (W : Finset (Fin r)) (T : Packed F s Z) :
    orderPack s t Z W (Panels.Exec.run (cols s t) (rows s t Z W) (unpack T)) =
      exchange t W T := by
  simp only [exchange,pivots_eq]
  cases Panels.Exec.run (cols s t) (rows s t Z W) (unpack T) with
  | none => rfl
  | some z =>
    obtain ⟨N,src⟩ := z
    exact orderPack_some t W N src

theorem orderPack_batched {b : ℕ} (hb : 0 < b) (t : Selection n)
    (W : Finset (Fin r)) (T : Packed F s Z) :
    orderPack s t Z W (restoreBatched b s t Z W (unpack T)) = exchange t W T := by
  rw [restoreBatched,batched_eq hb,orderPack_run]

theorem orderPack_fundamental {A : PairMatrix F r n} {b : ℕ} (hb : 0 < b)
    (h : Completed A s Z) (h' : Completed A t W) (hw : W ⊆ Z)
    {T : Packed F s Z} (good : unpack T = fundamental h) :
    orderPack s t Z W (restoreBatched b s t Z W (unpack T)) =
      pack (fundamental h') := by
  rw [orderPack_batched hb,← restoreOrdered_spec h h' hw,← good,← exchange_eq]
  unfold exchange
  rw [unpack_pack]

end UMP.Stored
