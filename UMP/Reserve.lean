import UMP.CoverPartition
import UMP.DictionaryThreeScan

/-!
# Short representative lists for one group of incoming pairs

The vectors are supplied in coordinates modulo a fixed retained span.
Keep at most b pivot labels. Any space containing the retained span with
less than b extra dimensions that contains all retained pivot vectors
also contains every offered vector. The selected labels are original
indices and the construction never enumerates a field.
-/

namespace UMP.Reserve
open Module Submodule

variable {F X J : Type} [Field F] [DecidableEq F]

def clear (p : X) (u v : X → F) : X → F :=
  let c := v p / u p
  fun y => v y - c * u y

def trim (rows : List X) (v : J → X → F) (cap : ℕ) : List J → List J
  | [] => []
  | j :: js =>
    if cap = 0 then []
    else
      let pivot := v j
      match rows.find? (fun x => pivot x != 0) with
      | none => trim rows v cap js
      | some p => j :: trim rows (fun i => clear p pivot (v i)) (cap-1) js

theorem trim_spec (rows : List X) (v : J → X → F) (cap : ℕ) (js : List J) :
    (trim rows v cap js).Sublist js ∧ (trim rows v cap js).length ≤ cap := by
  induction js generalizing cap v with
  | nil => simp [trim]
  | cons j js ih =>
    rw [trim]
    split
    · simp
    · dsimp only
      cases he : rows.find? (fun x => v j x != 0) with
      | none => exact ⟨(ih v cap).1.cons j,(ih v cap).2⟩
      | some p =>
        obtain ⟨hs,hc⟩ := ih (fun i => clear p (v j) (v i)) (cap-1)
        exact ⟨hs.cons_cons j,by rw [List.length_cons]; omega⟩

variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

omit [DecidableEq F] in
def clearMap (p : X) (u : X → F) : (X → F) →ₗ[F] (X → F) where
  toFun := clear p u
  map_add' x y := by ext i; simp only [clear, Pi.add_apply,add_div]; ring
  map_smul' c x := by ext i; simp only [clear, Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_div_assoc]; ring

omit [DecidableEq F] in
theorem kernel_step (L : V →ₗ[F] (X → F)) (p : X) (w : V) (hp : L w p ≠ 0)
    (U : Submodule F V) (hU : LinearMap.ker L ≤ U) (hw : w ∈ U) :
    let D := (clearMap p (L w)).comp L
    LinearMap.ker D ≤ U ∧ finrank F (LinearMap.ker L) < finrank F (LinearMap.ker D) := by
  intro D
  constructor
  · intro x hx
    have he := LinearMap.mem_ker.mp hx
    let c := L x p / L w p
    have hc : x - c • w ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker,map_sub,map_smul]
      exact he
    have hm := U.add_mem (hU hc) (U.smul_mem c hw)
    rwa [sub_add_cancel] at hm
  · apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (fun x hx => ?_) (fun e => ?_)
    · rw [LinearMap.mem_ker] at hx ⊢
      rw [show D x = clearMap p (L w) (L x) from rfl,hx,map_zero]
    · have hin : w ∈ LinearMap.ker D := by
        rw [LinearMap.mem_ker]
        funext i
        change L w i - (L w p / L w p) * L w i = 0
        rw [div_self hp,one_mul,sub_self]
      rw [← e,LinearMap.mem_ker] at hin
      exact hp (congrFun hin p)

/-- Completeness tested against any smaller extension of the kernel. -/
theorem trim_hits (rows : List X) (all : ∀ x, x ∈ rows) (w : J → V)
    (L : V →ₗ[F] (X → F)) (U : Submodule F V) (hU : LinearMap.ker L ≤ U)
    (cap : ℕ) (hc : finrank F U < finrank F (LinearMap.ker L) + cap)
    (js : List J) (inside : ∀ j ∈ trim rows (fun i => L (w i)) cap js, w j ∈ U) :
    ∀ j ∈ js, w j ∈ U := by
  induction js generalizing cap L with
  | nil => simp
  | cons j js ih =>
    have pos : cap ≠ 0 := by have := Submodule.finrank_mono hU; omega
    rw [trim,ite_eq_right pos] at inside
    dsimp only at inside
    cases he : rows.find? (fun x => L (w j) x != 0) with
    | none =>
      rw [he] at inside
      have hz : L (w j) = 0 := by
        funext x
        simpa using List.find?_eq_none.mp he x (all x)
      exact List.forall_mem_cons.mpr ⟨hU (LinearMap.mem_ker.mpr hz),ih L hU cap hc inside⟩
    | some p =>
      rw [he] at inside
      have hp : L (w j) p ≠ 0 := by simpa using List.find?_some he
      obtain ⟨hw,hrest⟩ := List.forall_mem_cons.mp inside
      obtain ⟨hD,hg⟩ := kernel_step L p (w j) hp U hU hw
      exact List.forall_mem_cons.mpr ⟨hw,ih _ hD (cap-1) (by omega) hrest⟩

end UMP.Reserve
