import UMP.WallTightArc
import UMP.ShellTreeBasis

/-!
# Arithmetic for the wall columns

A displayed ray has at most two nonzero coordinates. To combine two
rays we form at most four terms, add equal coordinates and delete zeros.
A product reads the signed matrix on at most four ordered pairs.
The functions on the whole coordinate space occur only in the proofs.
-/
namespace UMP.UnitWall
open Shell.TreeBasis Matrix

structure Tiny (W F : Type) where
  terms : List (W × F)
  small : terms.length ≤ 2

namespace Tiny
variable {W F I X : Type} [DecidableEq W] [Field F]

def zero : Tiny W F := ⟨[],by simp⟩
def one (w : W) : Tiny W F := ⟨[(w,1)],by simp⟩

def expand : List (W × F) → W → F
  | [] => 0
  | (i,u)::l => Pi.single i u + expand l

def value (x : Tiny W F) := expand x.terms

theorem value_one (w : W) : (one w : Tiny W F).value = Pi.single w 1 := by
  simp [value,one,expand]

def eval (x : Tiny W F) (i : W) :=
  (x.terms.map fun z => if i = z.1 then z.2 else 0).sum

theorem eval_eq (x : Tiny W F) : x.eval = x.value := by
  funext i
  unfold eval value
  induction x.terms with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨k,u⟩ := a
    simp only [List.map_cons,List.sum_cons,expand,Pi.add_apply,Pi.single_apply,ih]

theorem absent (x : Tiny W F) (i : W) (m : i ∉ x.terms.map Prod.fst) : x.value i = 0 := by
  unfold value
  revert m
  induction x.terms with
  | nil => intros; rfl
  | cons a l ih =>
    intro m
    obtain ⟨k,u⟩ := a
    rw [List.map_cons,List.mem_cons,not_or] at m
    simp [expand,m.1,ih m.2]

theorem trace (f : W → F) (l : List W) (nd : l.Nodup) (i : W) :
    expand (l.map fun x => (x,f x)) i = if i ∈ l then f i else 0 := by
  induction l with
  | nil => simp [expand]
  | cons k l ih =>
    obtain ⟨ne,rest⟩ := List.nodup_cons.mp nd
    by_cases e : i = k
    · subst k; simp [expand,ih rest,ne]
    simp [expand,ih rest,e]

variable [DecidableEq F]

def gather (l : List W) (f : W → F) : Tiny W F :=
  let s := l.dedup.filter fun i => decide (f i ≠ 0)
  ⟨(s.take 2).map (fun i => (i,f i)), by simp⟩

def Narrow (f : W → F) := ∃ i k, ∀ j, f j ≠ 0 → j = i ∨ j = k

theorem gather_eq {l : List W} {f : W → F} (cover : ∀ i, f i ≠ 0 → i ∈ l)
    (narrow : Narrow f) : (gather l f).value = f := by
  obtain ⟨a,b,hs⟩ := narrow
  let s := l.dedup.filter fun i => decide (f i ≠ 0)
  have m (i : W) : i ∈ s ↔ f i ≠ 0 := by simp [s,and_iff_right_of_imp (cover i)]
  have nd : s.Nodup := (List.nodup_dedup _).filter _
  have sub : s.toFinset ⊆ ({a,b} : Finset W) := by
    intro i h
    simpa using hs i ((m i).mp (List.mem_toFinset.mp h))
  have size : s.length ≤ 2 := by
    rw [← List.toFinset_card_of_nodup nd]
    exact (Finset.card_le_card sub).trans (Finset.card_le_two)
  change expand ((s.take 2).map _) = f
  rw [List.take_of_length_le size]
  funext i
  rw [trace f s nd]
  split
  · rfl
  · next e => exact (not_not.mp (mt (m i).mpr e)).symm

def combine (a b : F) (x y : Tiny W F) :=
  gather (x.terms.map Prod.fst ++ y.terms.map Prod.fst)
    fun i => a * y.eval i - b * x.eval i

theorem combine_eq (a b : F) (x y : Tiny W F) (h : Narrow (a • y.value - b • x.value)) :
    (combine a b x y).value = a • y.value - b • x.value := by
  simp only [combine,eval_eq]
  apply gather_eq _ h
  intro i nz
  by_contra e
  rw [List.mem_append,not_or] at e
  simp [absent _ _ e.1,absent _ _ e.2] at nz

def dot (x : Tiny W F) (f : W → F) := (x.terms.map fun z => z.2 * f z.1).sum

def product (M : W → W → F) (x y : Tiny W F) := x.dot (fun i => y.dot (M i))

omit [DecidableEq F] in
theorem dot_eq [Fintype W] (x : Tiny W F) (f : W → F) : x.dot f = x.value ⬝ᵥ f := by
  unfold dot value
  induction x.terms with
  | nil => simp [expand]
  | cons a l ih =>
    obtain ⟨k,u⟩ := a
    simp [expand,add_dotProduct,single_dotProduct,ih]

omit [DecidableEq F] in
theorem product_eq [Fintype W] (M : Matrix W W F) (x y : Tiny W F) :
    product M x y = x.value ⬝ᵥ (M *ᵥ y.value) := by
  simp only [product,dot_eq,fun i => dotProduct_comm y.value (M i)]
  rfl

end Tiny
end UMP.UnitWall
