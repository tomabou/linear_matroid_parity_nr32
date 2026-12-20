import UMP.RootStack

/-!
# anchorを利用したクラス併合

各比較の開始時点のクラス名Cを固定し、
印配列Mと現在の代表名ρだけで、
比較中に発生した全ての併合を表現する。

このファイルのFunction.updateは数学的な参照実装。
実RAM版では直接番地のload/storeに対応させる。
-/

namespace UMP.Root.UnitStep.Stack

open Cursor

variable {R : Type} [DecidableEq R]

/-- 現在の論理的クラス名。 -/
def tagged (C : R → R) (M : R → Bool) (ρ x : R) : R :=
  if M (C x) then ρ else C x

/-- anchorの現在クラスを含む併合は、
    二つの印と代表名の更新によって正確に表現できる。 -/
theorem tagged_step (C : R → R) (M : R → Bool) (ρ a e f : R)
    (hr : M ρ = true) (ha : M (C a) = true)
    (h : tagged C M ρ e = tagged C M ρ a ∨
         tagged C M ρ f = tagged C M ρ a) :
    let M' := Function.update (Function.update M (C e) true) (C f) true
    let ρ' := tagged C M ρ e
    M' ρ' = true ∧ M' (C a) = true ∧
      combine (tagged C M ρ) e f = tagged C M' ρ' := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [tagged, Function.update_apply]
    grind
  · simp [Function.update_apply,ha]
  · funext x
    simp only [combine, tagged, Function.update_apply] at h ⊢
    grind

/-- chooseの全成功分岐はanchorの現在クラスを含む。 -/
theorem choose_anchor {K : Type} [Field K] [DecidableEq K]
    {c d : R → K} {C : R → R} {a e f : R} {b g : Option R}
    (h : choose c d C a b g = some (e,f)) :
    C e = C a ∨ C f = C a := by
  unfold choose at h
  split at h <;> grind

variable {K S T : Type} [Field K] [DecidableEq K]
    (q : Engine R S T) (c d : R → K)
    (a : R) (g : Option R) (C : R → R)

/-- 印配列と代表名を用いるclimb。
    下位比較の結果と変更後の下位registryを保持する。 -/
def taggedClimb :
    ℕ → (R → Bool) → R → S → List R →
    Answer (Registry R S) (Path R T)
  | 0, M, ρ, s, _ =>
    ⟨(tagged C M ρ,s),none,0⟩
  | fuel+1, M, ρ, s, tail =>
    let v := tagged C M ρ
    let p := seek (beta c d a v) tail
    match choose c d v a p.rest.head? g with
    | none =>
      ⟨(v,s),none,p.visits⟩
    | some (e,f) =>
      let b := q.ask e f s
      match b.out with
      | some t =>
        ⟨(v,b.state),some ((e,f),t),p.visits+b.visits⟩
      | none =>
        let M' := Function.update
          (Function.update M (C e) true) (C f) true
        let u := taggedClimb fuel M' (v e) b.state p.rest
        ⟨u.state,u.out,p.visits+b.visits+u.visits⟩

/-- 任意の有効な中間状態から元のclimbと完全一致する。 -/
theorem taggedClimb_eq (k : ℕ) (M : R → Bool)
    (ρ : R) (s : S) (xs : List R)
    (hr : M ρ = true) (ha : M (C a) = true) :
    taggedClimb q c d a g C k M ρ s xs =
      climb q c d a g k (tagged C M ρ) s xs := by
  induction k generalizing M ρ s xs with
  | zero => rfl
  | succ k ih =>
    rw [taggedClimb,climb]
    dsimp only
    split
    · rename_i h
      rw [h]
    · rename_i e f h
      rw [h]
      dsimp only
      split
      · rename_i hit
        rw [hit]
      · rename_i miss
        rw [miss]
        obtain ⟨hr',ha',step⟩ :=
          tagged_step C M ρ a e f hr ha (choose_anchor h)
        rw [step,ih _ _ _ _ hr' ha']

/-- 初期状態からの完全一致。
    比較結果、全registry、訪問数のいずれも保存する。 -/
theorem tagged_start (k : ℕ) (s : S) (xs : List R) :
    taggedClimb q c d a g C k
      (fun x => decide (x = C a)) (C a) s xs =
    climb q c d a g k C s xs := by
  rw [taggedClimb_eq q c d a g C k _ _ s xs (by simp) (by simp)]
  have hi : tagged C (fun x => decide (x = C a)) (C a) = C := by
    funext x
    simp [tagged]
    grind
  rw [hi]

end UMP.Root.UnitStep.Stack
