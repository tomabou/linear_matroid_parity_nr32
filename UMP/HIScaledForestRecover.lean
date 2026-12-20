import UMP.HIScaledForest
import UMP.ShellStaticSparse
import UMP.ShellTreeTransferBatch

/-!
# Sparse recovery for a compact traversal

The executable input is just a list of endpoint pairs, coefficients on
actual lower rows and their sparse supports. Branches ask for one parent
entry. A two-row seed uses one more request, a minor with the same lower
row at both endpoints. Charge the complete candidate pool even on failure.
-/
namespace UMP.Shell.TreeBasis.Sparse
open Finset Restore HubCut
variable {W X Y F : Type} [Field F] {a : W → Y → F} {b : W → X → F}
    {D : W → List X} {t : W → Bool} {es : List (W × W)}
    {l : List (Pick W Y)} {q : W → Prop}

def candidates (D : W → List X) (i : W) : Option (W × X) → List X
  | none => (D i).head?.toList
  | some (j,_) => TreeTransfer.pool D j i

theorem complete (d : Supports (fun x i => b i x) D) (i : W) (k : Option (W × X))
    (nz : ∃ x, request b i k x ≠ 0) :
    ∃ x ∈ candidates D i k, request b i k x ≠ 0 := by
  cases k with
  | none => exact TreeTransfer.leader d nz
  | some pair =>
    obtain ⟨j,w⟩ := pair
    obtain ⟨x,test⟩ := nz
    let f := fun y => (b j y,b i y)
    have span := Static.thin_span (f := f) (d.hit j) (d.hit i) (d.nodup i) x
    by_contra! all
    apply test
    refine Submodule.span_induction
      (p := fun z : F × F => fun _ => z.2 * b j w - b i w * z.1 = 0) ?_ ?_ ?_ ?_ span
    · rintro _ ⟨y,mem,rfl⟩
      exact all y mem
    · simp
    · intro u v _ _ hu hv
      simp only [Prod.fst_add,Prod.snd_add,add_mul,mul_add]
      rw [sub_eq_zero.mp hu,sub_eq_zero.mp hv,sub_self]
    · intro c u _ hu
      simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_assoc]
      rw [sub_eq_zero.mp hu,mul_left_comm c,sub_self]

variable [DecidableEq F]

def ask (b : W → X → F) (D : W → List X) (i : W) (k : Option (W × X)) :=
  (candidates D i k).find? fun y => decide (request b i k y ≠ 0)

theorem reports (d : Supports (fun x i => b i x) D) : Reports b (ask b D) := by
  intro i k nz
  obtain ⟨x,mem,test⟩ := complete d i k nz
  cases h : ask b D i k with
  | none => exact (List.find?_eq_none.mp h x mem (decide_eq_true test)).elim
  | some y => exact ⟨y,rfl,of_decide_eq_true (List.find?_some (p := fun y => decide (request b i k y ≠ 0)) h)⟩

variable [DecidableEq W]

def recover (b : W → X → F) (D : W → List X) :
    List (W × W) → Option (List (Pick W X)) × ℕ
  | [] => (some [],0)
  | (i,j)::s =>
    let rest := recover b D s
    match rest.1 with
    | none => (none,rest.2)
    | some m =>
      let k := key j m
      ((ask b D i k).map fun w => ⟨i,j,w⟩ :: m,
        rest.2 + (candidates D i k).length)

theorem recover_eq (b : W → X → F) (D : W → List X) (l : List (Pick W Y)) :
    (recover b D (edges l)).1 = replay (ask b D) l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change (recover b D ((p.src,p.dst)::edges l)).1 = _
    rw [recover,replay]
    dsimp only
    rw [ih]
    cases replay (ask b D) l <;> rfl

def budget (D : W → List X) (s : List (W × W)) :=
  (s.map fun p => 2 * (D p.2).length + 1).sum

omit [DecidableEq F] in
theorem candidates_le (D : W → List X) (i j : W) (m : List (Pick W X)) :
    (candidates D i (key j m)).length ≤ 2 * (D j).length + 1 := by
  have short : (candidates D i none).length ≤ 2 * (D j).length + 1 := by
    unfold candidates
    cases (D i).head? <;> simp
  cases m with
  | nil => exact short
  | cons p m =>
    rw [key]
    split
    · exact TreeTransfer.pool_length D j i
    · exact short

theorem recover_charge (b : W → X → F) (D : W → List X) (s : List (W × W)) :
    (recover b D s).2 ≤ budget D s := by
  induction s with
  | nil => exact le_rfl
  | cons p s ih =>
    obtain ⟨i,j⟩ := p
    change _ ≤ 2 * (D j).length + 1 + budget D s
    rw [recover]
    dsimp only
    cases (recover b D s).1 with
    | none => exact ih.trans (Nat.le_add_left _ _)
    | some m =>
      rw [Nat.add_comm _ (budget D s)]
      exact Nat.add_le_add ih (candidates_le D i j m)

omit [DecidableEq F] in
theorem budget_le (D : W → List X) (build : Build a t es l q) :
    budget D (edges l) ≤ l.length + 4 * ∑ j ∈ (l.map Pick.dst).toFinset, (D j).length := by
  have unseen {m : List (Pick W Y)} {j} (h : Fresh m j) : j ∉ (m.map Pick.dst).toFinset := by
    intro mem
    obtain ⟨p,hp,e⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    exact (h p hp).2 e
  induction build with
  | start => simp [budget,edges]
  | pass _ _ _ ih => exact ih
  | @branch es l q i j x _ _ fresh _ _ _ ih =>
    simp only [budget,edges,List.map_cons,List.length_cons,List.sum_cons,
      List.toFinset_cons,sum_insert (unseen fresh)] at ih ⊢
    omega
  | @seed es l q i j x y _ _ _ fresh _ _ _ _ ih =>
    simp only [budget,edges,List.map_cons,List.length_cons,List.sum_cons,
      List.toFinset_cons,insert_idem,sum_insert (unseen fresh)] at ih ⊢
    omega

theorem recover_spec [Fintype W] (d : Supports (fun x i => b i x) D)
    (build : Build a t es l q) (same : Same a b) :
    let z := recover b D (edges l)
    (∃ m, z.1 = some m ∧ Build b t es m q ∧ edges m = edges l) ∧
    z.2 ≤ l.length + 4 * ∑ j, (D j).length := by
  intro z
  constructor
  · unfold z
    rw [recover_eq]
    exact build.replay same (reports d)
  · exact (recover_charge b D _).trans ((budget_le D build).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))) _))

end UMP.Shell.TreeBasis.Sparse
