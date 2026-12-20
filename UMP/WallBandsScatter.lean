import UMP.WallBandsBucket
import UMP.WallStreamRun

namespace UMP.HI.PhaseLink.Reduced.Static.Stream.Bands
open Finset

variable {n r N : ℕ} {F : Type}
abbrev End (n r N : ℕ) (F : Type) := Records.Pair n r N F × Bool

def port (e : End n r N F) := if e.2 then e.1.exit else e.1.enter

/-- Keep the physical record, including a separate position for each
copy of a shared entrance. No private links are multiplied by this count. -/
def ends (f : Frame n r N F) : List (End n r N F) :=
  f.records.flatMap fun p => [(p,false),(p,true)]

theorem mem_ends {f : Frame n r N F} {p : Records.Pair n r N F} {b : Bool} :
    (p,b) ∈ ends f ↔ p ∈ f.records := by
  cases b <;> simp [ends]

theorem ends_length (f : Frame n r N F) : (ends f).length = 2 * f.records.length := by
  simp [ends,List.length_flatMap,List.map_const',List.sum_replicate,smul_eq_mul,
    Nat.mul_comm]

/-- Numerical contacts are stored by address. A wire keeps its sending
record (or the anchor) and its common receiving entrance. -/
inductive Contact (n r N : ℕ) (F : Type) where
  | cross (a b : Address n r N)
  | spoke (a : Address n r N)
  | link (p : Option (Records.Pair n r N F)) (v : Records.Port n r N F)

def ports (f : Frame n r N F) : Contact n r N F →
    Records.Port n r N F × Records.Port n r N F
  | .cross a b => (f.port a,f.port b)
  | .spoke a => (f.start,f.port a)
  | .link none v => (f.start,v)
  | .link (some p) v => (p.exit,v)

def contacts (f : Frame n r N F) : List (Contact n r N F) :=
  f.pairs.map (fun (a,b) => .cross a b) ++
  f.spokes.map Contact.spoke ++ f.links.map (fun (p,v) => .link p v)

abbrev Arc (n r N : ℕ) (F : Type) := Contact n r N F × Bool

def endpoints (f : Frame n r N F) (a : Arc n r N F) :=
  let z := ports f a.1
  if a.2 then z.swap else z

def arcs (f : Frame n r N F) : List (Arc n r N F) :=
  (contacts f).flatMap fun a => [(a,false),(a,true)]

theorem arcs_length (f : Frame n r N F) :
    (arcs f).length = 2 * (f.pairs.length + f.spokes.length + f.links.length) := by
  have len : (contacts f).length = f.pairs.length + f.spokes.length + f.links.length := by
    simp only [contacts,List.length_append,List.length_map]
  rw [← len]
  simp [arcs,List.length_flatMap,List.map_const',List.sum_replicate,
    smul_eq_mul,Nat.mul_comm]

theorem mem_arcs {f : Frame n r N F} {a : Contact n r N F} {b : Bool} :
    (a,b) ∈ arcs f ↔ a ∈ contacts f := by
  cases b <;> simp [arcs]

structure Index (n r N : ℕ) (F : Type) where
  positions : Array (List (End n r N F))
  entries : Array (List (Arc n r N F))
  forward : Array (List (Arc n r N F))

def prepare (f : Frame n r N F) (l : ℕ) : Index n r N F :=
  let index := Buckets.idx f.start.grade l
  let ds := arcs f
  ⟨Buckets.build (fun e => index (port e).grade) l (ends f),
    Buckets.build (fun a => index (endpoints f a).2.grade) l ds,
    Buckets.build (fun a => index ((endpoints f a).1.grade + 1)) l ds⟩

structure Band (n r N : ℕ) (F : Type) where
  positions : List (End n r N F)
  entries : List (Arc n r N F)
  forward : List (Arc n r N F)

def Index.get (z : Index n r N F) (i : ℕ) : Band n r N F :=
  ⟨z.positions[i]?.getD [],z.entries[i]?.getD [],z.forward[i]?.getD []⟩

variable {f : Frame n r N F} {i l : ℕ}

theorem positions_iff (hi : i < l) (p : Records.Pair n r N F) (b : Bool) :
    (p,b) ∈ ((prepare f l).get i).positions ↔
      p ∈ f.records ∧ (port (p,b)).grade = f.start.grade + (i+1) := by
  simp only [prepare,Index.get,Buckets.lookup _ l i hi,List.mem_filter,mem_ends,
    beq_iff_eq,Buckets.idx_eq hi]

theorem ends_nodup (h : f.records.Nodup) : (ends f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun x _ => by simp,?_⟩
  apply h.imp
  intro x y ne z ma mb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ma mb
  rcases ma with rfl|rfl <;> rcases mb with eq|eq <;> exact ne (congrArg Prod.fst eq)

theorem positions_nodup (hi : i < l) (h : f.records.Nodup) :
    ((prepare f l).get i).positions.Nodup := by
  simp only [prepare,Index.get,Buckets.lookup _ l i hi]
  exact (ends_nodup h).filter _

theorem entries_iff (hi : i < l) (a : Contact n r N F) (b : Bool) :
    (a,b) ∈ ((prepare f l).get i).entries ↔
      a ∈ contacts f ∧ (endpoints f (a,b)).2.grade = f.start.grade + (i+1) := by
  simp only [prepare,Index.get,Buckets.lookup _ l i hi,List.mem_filter,mem_arcs,
    beq_iff_eq,Buckets.idx_eq hi]

/-- Forward propagation to f=p+i+1 needs the row f−1. Bucketing that
edge only at its column grade D+1−f would miss it when the retained
length limit is smaller than D+1−f−p. -/
theorem forward_iff (hi : i < l) (a : Contact n r N F) (b : Bool) :
    (a,b) ∈ ((prepare f l).get i).forward ↔
      a ∈ contacts f ∧ (endpoints f (a,b)).1.grade = f.start.grade + i := by
  simp only [prepare,Index.get,Buckets.lookup _ l i hi,List.mem_filter,mem_arcs,
    beq_iff_eq,Buckets.idx_eq hi]
  exact and_congr_right fun _ => by omega

theorem forward_volume (f : Frame n r N F) (l : ℕ) :
    (∑ i ∈ range l, ((prepare f l).get i).forward.length) ≤
      2 * (f.pairs.length + f.spokes.length + f.links.length) := by
  rw [← arcs_length]
  exact Buckets.total _ _ _

theorem volume (f : Frame n r N F) (l : ℕ) :
    (∑ i ∈ range l, ((prepare f l).get i).positions.length) ≤ 2 * f.records.length ∧
    (∑ i ∈ range l, ((prepare f l).get i).entries.length) ≤
      2 * (f.pairs.length + f.spokes.length + f.links.length) := by
  rw [← ends_length,← arcs_length]
  exact ⟨Buckets.total _ _ _,Buckets.total _ _ _⟩

end UMP.HI.PhaseLink.Reduced.Static.Stream.Bands
