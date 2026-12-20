import UMP.UnitSparse
import UMP.WallForwardIndex

/-!
# Stable numbering of a finite list with repeated keys

The backwards pass writes consecutive positive integers, so an earlier
occurrence overwrites a later one. Zero is reserved for missing keys.
The direct-address implementation checks the validity of an arbitrary
initial scratch pointer against a packed sequence of actual writes.
-/
namespace UMP.UnitWall
open UnitSearch Shell.Chain.Probe
variable {K I L V : Type} [DecidableEq K]

def empty (K V : Type) : Scratch K V := Scratch.empty (fun _ => 0) (fun _ => none)

def ranks : List K → Scratch K ℕ
  | [] => empty K ℕ
  | a::l =>
    let s := ranks l
    s.write a (s.size+1)

theorem ranks_size (l : List K) : (ranks l).size = l.length := by
  induction l <;> simp_all [ranks,Scratch.write,empty,Scratch.empty]

theorem ranks_bound (l : List K) (k : K) : (ranks l).get (fun _ => 0) k ≤ l.length := by
  induction l with
  | nil => simp only [ranks,empty,Scratch.empty_get,List.length_nil,le_refl]
  | cons a l ih =>
    rw [ranks,Scratch.write_get,ranks_size,List.length_cons]
    by_cases e : k = a
    · simp [e]
    rw [Function.update_of_ne e]
    exact Nat.le_succ_of_le ih

@[macro_inline] def rank (l : List I) (f : I → K) : K → Fin (l.length+1) :=
  let a := ranks (l.map f)
  fun k => ⟨a.get (fun _ => 0) k,Nat.lt_succ_of_le (by simpa using ranks_bound (l.map f) k)⟩

theorem rank_eq [DecidableEq L] [Hashable L] {f : I → K} {g : I → L} {k : K} {b : L}
    {l : List I} (e : ∀ i ∈ l, f i = k ↔ g i = b) :
    (rank l f k).val = (Front.encode (l.map g) b).val := by
  change (ranks (l.map f)).get (fun _ => 0) k = (Front.directory (l.map g)).2.getD b 0
  induction l with
  | nil => simp [ranks,empty,Scratch.empty_get,Front.directory,Std.HashMap.getD_eq_getD_getElem?]
  | cons a l ih =>
    have ee := e a List.mem_cons_self
    have h := ih (fun i m => e i (List.mem_cons_of_mem _ m))
    simp only [List.map_cons,ranks,Scratch.write_get,Front.directory,ranks_size,
      Front.directory_size,Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_insert,
      beq_iff_eq,List.length_map] at h ⊢
    by_cases eq : f a = k
    · simp [eq,ee.mp eq]
    simp [Ne.symm eq,mt ee.mpr eq,h]

def indexBy (key : I → K) : List I → Scratch K (Option I)
  | [] => empty _ _
  | a::l => (indexBy key l).write (key a) (some a)

@[macro_inline] def indexed (key : I → K) (l : List I) := (indexBy key l).get (fun _ => none)

theorem indexed_eq (key : I → K) (l : List I) (k : K) :
    indexed key l k = l.find? (fun x => decide (key x = k)) := by
  unfold indexed
  induction l with
  | nil => simp [indexBy,empty,Scratch.empty_get]
  | cons a l ih =>
    rw [indexBy,Scratch.write_get]
    by_cases e : k = key a
    · simp [e]
    simp [e,Ne.symm e,ih]

theorem indexed_semantic {l : List I} (key : I → K) (k : K) (p : I → Bool)
    (e : ∀ x ∈ l, key x = k ↔ p x = true) : indexed key l k = l.find? p := by
  rw [indexed_eq]
  apply List.find?_congr
  intro x m
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (e x m))

end UMP.UnitWall
