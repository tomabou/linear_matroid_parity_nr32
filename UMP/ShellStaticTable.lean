import UMP.ShellStaticWitness
import UMP.ShellStaticSparse

/-!
# Explicit support lists on retained edges

The input carries witnesses only for oriented edges in the retained list.
The output records the inner witness once and materialises the full real
lists of at most two selected prefix rows. Row predicate calls are counted
from the same run. This is a size bound and a row-test count, not a RAM
instruction bound.
-/

namespace UMP.Shell.Static
open Fold

/-- A prefix ending at left.t has at most left.t pairs. -/
structure Wire (D : ℕ) (I R A B : Type) where
  child : I
  parent : I
  left : Gate D A
  right : Gate D A
  other : List (Gate D A)
  matched : Matched [left.u,right.u] [] other
  ids : Gate D A → List B
  sizes : ∀ g ∈ left :: right :: other, (ids g).length = g.u - g.t
  front : R → List B
  short : ∀ i, (front i).length ≤ left.t

namespace Wire
variable {D : ℕ} {I R A B F : Type} (w : Wire D I R A B)

def inside : List B := (w.left :: w.right :: w.other).flatMap w.ids

theorem exact_length : w.left.t + w.right.t + w.inside.length = D :=
  Matched.inner_length (e := w.left) (g := w.right) w.matched w.ids w.sizes

/-- No duplicate IDs are needed for the size bound. Disjointness is
used only to deduce the real cardinality. -/
theorem joined_card [DecidableEq B] (i : R) (p : ℕ)
    (len : p + (w.front i).length = w.left.t)
    (nf : (w.front i).Nodup) (ni : w.inside.Nodup) (apart : (w.front i).Disjoint w.inside) :
    (w.front i ++ w.inside).toFinset.card = D - w.right.t - p := by
  have ns := List.nodup_append.mpr ⟨nf,ni,fun _ h _ k e => apart h (e.symm ▸ k)⟩
  rw [List.toFinset_card_of_nodup ns,List.length_append]
  have := w.exact_length
  omega

variable [Field F] [DecidableEq F] (M : I → R → F) (S : I → List R)

def pair (i : R) := (M w.child i,-M w.parent i)

def run : List (List B) × ℕ :=
  let q := chooseRows (w.pair M) (thin (S w.child) (S w.parent))
  let inner := w.inside
  (inner :: q.1.map (fun i => w.front i ++ inner), q.2)

/-- The cost bounds do not rely on a successful search. -/
theorem bound :
    (w.run M S).2 ≤ 4 * (S w.child).length + 2 ∧
    (w.run M S).1.length ≤ 3 ∧
    ∀ z ∈ (w.run M S).1, z.length ≤ D := by
  have h := chooseRows_spec (w.pair M) (thin (S w.child) (S w.parent))
  refine ⟨h.visits.trans ?_,?_,?_⟩
  · rw [thin,List.length_append,List.length_take]; omega
  · simp only [run,List.length_cons,List.length_map]
    exact Nat.succ_le_succ h.width
  · intro z hz
    have := w.exact_length
    rcases List.mem_cons.mp hz with rfl | hz
    · omega
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    rw [List.length_append]
    have := w.short i
    omega

/-- Apply the local algebra theorem directly to the IDs emitted by run.
The rows may have arbitrary lower dimensions. -/
theorem real {V J : Type} [AddCommGroup V] [Module F V] [Fintype J] [DecidableEq J]
    (s : R → Entry F V) (a b : V →ₗ[F] F)
    (ca : ∀ i, M w.child i = a (s i).read) (cb : ∀ i, M w.parent i = b (s i).read)
    (nz : ∀ v i, i ∈ S v ↔ M v i ≠ 0) (nd : (S w.parent).Nodup)
    (P : ∀ i, Matrix J (Fin (s i).size ⊕ Unit) F) (H : Matrix J J F) (hn : H.det ≠ 0) :
    let ray := fun i => (s i).extend a b (P i) H
    ∃ l : List R, l ⊆ S w.child ++ S w.parent ∧ l.length ≤ 2 ∧
      (w.run M S).1 = w.inside :: l.map (fun i => w.front i ++ w.inside) ∧
      LinearIndependent F (ray ∘ l.get) ∧
      ∀ t : Entry F V, t.read ∈ Submodule.span F (Set.range fun i => (s i).read) →
      ∀ (k : ℕ) (Q : Matrix (Fin k) (Fin t.size ⊕ Unit) F) (L : Matrix (Fin k) (Fin k) F),
        covers (F := F) ray l (t.extend a b Q L) := by
  intro ray
  have eq : w.pair M = coordinates a b ∘ fun i => (s i).read := by
    ext i <;> simp [pair,ca,cb]
  have hx (i : R) : i ∈ S w.child ↔ a (s i).read ≠ 0 := by rw [nz,ca]
  have hy (i : R) : i ∈ S w.parent ↔ b (s i).read ≠ 0 := by rw [nz,cb]
  obtain ⟨_,width,sub,ind,sp⟩ := sparse_local_basis s a b P H hn _ _ hx hy nd
  refine ⟨_,sub,width,?_,ind,sp⟩
  rw [run,eq]

end Wire

/-- Only retained edges need witnesses. An oriented edge charges the
sparse scan to its first vertex. -/
structure Batch (F B : Type) [Field F] where
  D : ℕ
  I : Type
  R : Type
  A : Type
  [finite : Fintype I]
  M : I → R → F
  S : I → List R
  edges : List (Wire D I R A B)
  fresh : (edges.map Wire.child).Nodup

namespace Batch
attribute [local instance] Batch.finite
variable {F B : Type} [Field F] [DecidableEq F] (t : Batch F B)

def width : ℕ := Fintype.card t.I
def nnz : ℕ := ∑ i : t.I, (t.S i).length

def run : List (List B) × ℕ :=
  let q := t.edges.map (fun w => w.run t.M t.S)
  (q.flatMap Prod.fst, (q.map Prod.snd).sum)

theorem count : (t.run.1.length ≤ 3 * t.width) ∧ (∀ z ∈ t.run.1, z.length ≤ t.D) ∧
    t.run.2 ≤ 4 * t.nnz + 2 * t.width := by
  classical
  have n : t.edges.length ≤ t.width := by
    simpa only [List.length_map,width] using t.fresh.length_le_card
  have charge : ((t.edges.map Wire.child).map fun i => (t.S i).length).sum ≤ t.nnz := by
    rw [← List.sum_toFinset _ t.fresh]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have b (l : List (Wire t.D t.I t.R t.A B)) :
      ((l.map fun w => w.run t.M t.S).flatMap Prod.fst).length ≤ 3*l.length ∧
      ((l.map fun w => w.run t.M t.S).map Prod.snd).sum ≤
        4 * ((l.map Wire.child).map fun i => (t.S i).length).sum + 2*l.length := by
    induction l with
    | nil => simp
    | cons w l ih =>
      obtain ⟨tests,words,_⟩ := w.bound t.M t.S
      simp only [List.map_cons,List.flatMap_cons,List.length_append,List.sum_cons,
        List.length_cons]
      omega
  obtain ⟨words,tests⟩ := b t.edges
  refine ⟨words.trans (Nat.mul_le_mul_left 3 n),?_,tests.trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ charge) (Nat.mul_le_mul_left _ n))⟩
  intro z hz
  obtain ⟨p,hp,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hp
  exact (w.bound t.M t.S).2.2 z hz

end Batch

variable {F B : Type} [Field F] [DecidableEq F]

/-- Group all retained lists, with their row-test counts. -/
def store (ts : List (Batch F B)) : List (List B) × ℕ :=
  let q := ts.map Batch.run
  (q.flatMap Prod.fst, (q.map Prod.snd).sum)

theorem store_count {ts : List (Batch F B)} {d : ℕ} (hd : ∀ t ∈ ts, t.D ≤ d) :
    (store ts).1.length ≤ 3 * (ts.map Batch.width).sum ∧
    (∀ z ∈ (store ts).1, z.length ≤ d) ∧
    (store ts).2 ≤ 4 * (ts.map Batch.nnz).sum + 2 * (ts.map Batch.width).sum := by
  induction ts with
  | nil => simp [store]
  | cons t ts ih =>
    obtain ⟨len,size,tests⟩ := ih (fun _ m => hd _ (List.mem_cons_of_mem _ m))
    obtain ⟨len',size',tests'⟩ := t.count
    have eq : store (t :: ts) = (t.run.1 ++ (store ts).1, t.run.2 + (store ts).2) := rfl
    rw [eq]
    simp only [List.length_append,List.map_cons,List.sum_cons]
    refine ⟨by omega,fun z hz => ?_,by omega⟩
    exact (List.mem_append.mp hz).elim
      (fun h => (size' z h).trans (hd t List.mem_cons_self)) (size z)

theorem stored_words {ts : List (Batch F B)} {d r N k : ℕ}
    (short : d*d < r) (hd : ∀ t ∈ ts, t.D ≤ d)
    (slots : (ts.map Batch.width).sum ≤ k * N * d) :
    (store ts).1.flatten.length ≤ 3 * k * N * r ∧
    (store ts).2 ≤ 4 * (ts.map Batch.nnz).sum + 2 * k * N * d := by
  obtain ⟨len,size,tests⟩ := store_count hd
  have flat (l : List (List B)) (h : ∀ z ∈ l, z.length ≤ d) :
      l.flatten.length ≤ l.length * d := by
    induction l with
    | nil => simp
    | cons z l ih =>
      have := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
      have := h z List.mem_cons_self
      rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]; omega
  constructor
  · calc
      _ ≤ _ := flat _ size
      _ ≤ 3 * (k * N * d) * d :=
        Nat.mul_le_mul_right d (len.trans (Nat.mul_le_mul_left _ slots))
      _ = 3 * k * N * (d * d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ short.le
  · rw [show 2*k*N*d = 2*(k*N*d) by ring]
    exact tests.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 slots) _)

omit [DecidableEq F] in
/-- An injective allocation by role, owner, layer supplies the slot count.
No enumeration of potential edges is charged here. -/
theorem slots_of_keys {ts : List (Batch F B)} {d N k : ℕ}
    (key : ∀ t : Batch F B, Fin t.width → Fin k × Fin N × Fin d)
    (once : (ts.flatMap fun t => (List.finRange t.width).map (key t)).Nodup) :
    (ts.map Batch.width).sum ≤ k * N * d := by
  have le := once.length_le_card
  simpa only [List.length_flatMap,List.length_map,List.length_finRange,
    Fintype.card_prod,Fintype.card_fin,Nat.mul_assoc] using le

end UMP.Shell.Static
