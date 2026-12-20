import UMP.ShellStaticSum
import UMP.HIShellDecodeContacts

/-! # Finite menus of mixed stage bases

Trim trailing empty levels before allocating cells. Interior empty lists
still produce one dummy cell. A single topmost nonzero record certifies
the terminal counts on both sides.
-/
namespace UMP.HI.Face.Stair.Layout
open Finset

variable {I W F : Type} {n : ℕ} [Field F] {L : I → ℕ}
    (T : ∀ i, Fin (L i) → List (Selection n))

def staged : Menu I n := fun i j =>
  if hj : 0 < j ∧ j ≤ L i then T i ⟨j-1,by omega⟩ else []

theorem staged_succ (i : I) (k : Fin (L i)) : staged T i (k.val + 1) = T i k := by
  rw [staged,dite_eq_left ⟨by omega, k.isLt⟩]
  rfl

def ceiling (i : I) :=
  (range (L i + 1)).sup (fun j => if (staged T i j).isEmpty then 0 else j)

theorem ceiling_le (i : I) : ceiling T i ≤ L i := by
  apply Finset.sup_le
  intro k m
  have := mem_range.mp m
  split <;> omega

theorem staged_bounds {i j} {R : Selection n} (m : R ∈ staged T i j) :
    0 < j ∧ j ≤ ceiling T i := by
  have hi : 0 < j ∧ j ≤ L i := by
    unfold staged at m
    split at m
    · assumption
    · contradiction
  have no := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem m)
  have bot := Finset.le_sup (f := fun k => if (staged T i k).isEmpty then 0 else k)
    (mem_range.mpr (Nat.lt_succ_of_le hi.2))
  simp only [no,Bool.false_eq_true,↓reduceIte] at bot
  exact ⟨hi.1,bot⟩

theorem ceiling_last (i : I) (pos : 0 < ceiling T i) :
    ∃ R, R ∈ staged T i (ceiling T i) := by
  obtain ⟨k,_,e⟩ := Finset.exists_mem_eq_sup (range (L i+1))
    ⟨0,mem_range.mpr (by omega)⟩ (fun j => if (staged T i j).isEmpty then 0 else j)
  change ceiling T i = _ at e
  split at e
  · omega
  · rename_i ok
    rw [e]
    by_contra! empty
    exact ok (by rw [List.eq_nil_iff_forall_not_mem.mpr empty];rfl)

variable [DecidableEq I] {g : Fin n → I} {x : I → Selection n → W → F}

/-- All groups, including singleton strays, use the same representation. -/
def StagedBases (g : Fin n → I) (x : I → Selection n → W → F) : Prop :=
  ∀ i k, StageBasis (x i) (block g i) (k.val+1) (fun _ => True) (T i k)

namespace StagedBases

variable {T} (h : StagedBases T g x)
include h

theorem atStage (i : I) (j : ℕ) (lo : 0 < j) (hi : j ≤ L i) :
    StageBasis (x i) (block g i) j (fun _ => True) (staged T i j) := by
  cases j with
  | zero => omega
  | succ m =>
    rw [show staged T i (m+1) = T i ⟨m,hi⟩ from staged_succ T i ⟨m,hi⟩]
    exact h i ⟨m,hi⟩

theorem genuine : Genuine g (ceiling T) (staged T) := by
  intro i j R mem
  obtain ⟨lo,hi⟩ := staged_bounds T mem
  exact ⟨lo,hi,(h.atStage i j lo (hi.trans (ceiling_le T i))).genuine R mem⟩

theorem nodup (i : I) (j : ℕ) : (staged T i j).Nodup := by
  by_cases ok : 0 < j ∧ j ≤ L i
  · apply List.nodup_iff_injective_get.mpr
    intro a b e
    exact (h.atStage i j ok.1 ok.2).independent.injective (congrArg (x i) e)
  simp [staged,ok]

theorem spans (stop : ∀ i (R : Selection n), R ⊆ block g i → L i < R.card → x i R = 0) :
    Spans g (staged T) x F := by
  intro i R sub pos
  by_cases hi : R.card ≤ L i
  · exact (h.atStage i R.card pos hi).span R sub rfl trivial
  rw [stop i R sub (by omega)]
  exact Submodule.zero_mem _

theorem terminals {s : Selection n} {tip : I → ℕ} (i : I) (bits : tip i ≤ 1)
    (count : ∀ (R : Selection n), R ⊆ block g i → 0 < R.card → x i R ≠ 0 →
      ∃ u : ℕ, u ≤ 1 ∧ 2*(R ∩ s).card + tip i = R.card + u) :
    ∃ R : Selection n, ∃ u : ℕ, R.card = ceiling T i ∧ u ≤ 1 ∧
      2*(R ∩ part g s i).card + tip i = ceiling T i + u ∧
      2*(R ∩ part g (univ \ s) i).card + (1 - tip i) = ceiling T i + (1-u) := by
  by_cases pos : 0 < ceiling T i
  · obtain ⟨R,hm⟩ := ceiling_last T i pos
    obtain ⟨_,_,sub,len⟩ := h.genuine i _ R hm
    have ne : x i R ≠ 0 := by
      obtain ⟨k,e⟩ := List.mem_iff_get.mp hm
      rw [← e]
      exact (h.atStage i _ pos (ceiling_le T i)).independent.ne_zero k
    obtain ⟨u,bu,term⟩ := count R sub (by omega) ne
    have left : R ∩ part g s i = R ∩ s := by
      rw [part,← inter_assoc,inter_right_comm,inter_eq_left.mpr sub]
    have right : R ∩ part g (univ \ s) i = R \ s := by
      rw [part,← inter_assoc,inter_right_comm,inter_eq_left.mpr sub]
      ext
      simp
    refine ⟨R,u,len,bu,?_⟩
    rw [left,right]
    have := card_sdiff_add_card_inter R s
    omega
  · refine ⟨∅,tip i,by simp; omega,bits,?_⟩
    simp [show ceiling T i = 0 by omega]

end StagedBases
end UMP.HI.Face.Stair.Layout
