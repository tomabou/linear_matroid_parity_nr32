import UMP.CertifiedPipeline

/-!
# Total work at the certificate checkpoints, in combinatorial units

We upper bound each request by running both the disjoint partition test
and the projective solver, even on early exit. Units are the partition
row probes, constraint cells, permutation traversal pops, forbidden
color tests and records, Boolean clauses and propagation steps. This
does not measure scalar RAM time for dictionary restoration, the
preliminary constant-guard test, table operations, or fallback search.
-/

namespace UMP.Certified
open Cover ColorPerm ColorPerm.Walk Dictionary Augment

variable {F : Type} [Field F] [DecidableEq F] {r n q : ℕ}
  {s : Selection n} {Z : Finset (Fin r)} {A : PairMatrix F r n}

def work (e : F ≃ Fin q) (M : Lines.Data F s Z) : ℕ :=
  let values := Lines.palette e
  let C := Lines.positives M
  let P := Lines.links M
  let U := restrictions (Walk.build P).1 P
  let E := Walk.encode values C P
  (Separate.tested M ∅).2 + (Lines.places s Z).length +
    ((Walk.build P).2 + (U ×ˢ values).length + (Walk.forbidden values U).card +
      E.length + 2*(TwoSat.Parallel.run E).2)

def rate (q : ℕ) := 4 + 13*(1+2*(q+1))

theorem work_bound (e : F ≃ Fin q) (h : Completed A s Z) :
    work e (fundamental h) ≤ rate q * (n*r) := by
  let M := fundamental h
  let C := Lines.positives M
  let P := Lines.links M
  have h1 : (Separate.tested M ∅).2 ≤ 3*(n*r) := by
    rw [← Nat.mul_assoc]
    exact Separate.tested_le M ∅ h.2
  have h2 : (Lines.places s Z).length ≤ n*r := by
    have eq : (Cover.order s Z).length = s.card + Z.card := by simp [Cover.order]
    rw [Lines.places,List.length_product,eq,List.length_finRange,Nat.mul_comm]
    exact Nat.mul_le_mul_left n (by have := h.2; omega)
  have hw := Walk.count (Lines.palette e) C P
  have hl : (Lines.palette e).length = q+1 := by simp [Lines.palette]
  have hc : C.length + P.length ≤ n*r := Lines.size _ h.2
  refine (Nat.add_le_add (Nat.add_le_add h1 h2) hw).trans ?_
  rw [hl,rate,Nat.add_mul 4]
  have hm := Nat.mul_le_mul_left (13*(1+2*(q+1))) hc
  rw [Nat.mul_add (13*(1+2*(q+1)))] at hm
  have hp := Nat.mul_le_mul_right P.length (show 3 + 15*(q+1) ≤ 13*(1+2*(q+1)) by omega)
  rw [Nat.add_mul 3,Nat.mul_assoc 15] at hp
  rw [Nat.mul_assoc 13 _ C.length,Nat.mul_assoc 13 _ P.length] at hm
  rw [Nat.mul_assoc 13] at hp
  omega

def charges (e : F ≃ Fin q) (A : PairMatrix F r n) (rest : List (Selection n)) :=
  (rest.map fun t => work e (Blocks.table A t)).sum

theorem charges_le (e : F ≃ Fin q) (A : PairMatrix F r n) (l : List (Selection n))
    (hv : ∀ s ∈ l, Independent A s) :
    charges e A l ≤ l.length * (rate q * (n*r)) := by
  induction l with
  | nil => simp [charges]
  | cons t l ih =>
    obtain ⟨h,he⟩ := table_spec (hv t (List.mem_cons_self ..))
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    change work e (Blocks.table A t) + charges e A l ≤ _
    rw [he]
    exact Nat.add_le_add (work_bound e h) (ih (fun s hs => hv s (List.mem_cons_of_mem _ hs)))

def total (e : F ≃ Fin q) (A : PairMatrix F r n) :=
  let x := Stored.firstPhase A
  work e (Stored.unpack (Guarded.packAt A x.chosen x.active)) +
    charges e A (pipeline e A).requests.tail

theorem budget (e : F ≃ Fin q) (A : PairMatrix F r n) :
    let t := pipeline e A
    Route A ∅ t.answer.1 t.answer.2 ∧ Optimal A t.answer.2 ∧
    t.requests.length ≤ 2*r.sqrt+2 ∧
    total e A ≤ (2*r.sqrt+2) * (rate q * (n*r)) := by
  intro t
  have hr := route_checked e A
  obtain ⟨_,hv,hc⟩ := checked e A
  refine ⟨hr,hr.optimal,hc,?_⟩
  obtain ⟨_,_,h,he⟩ := Guarded.initial_spec A
  dsimp only [total]
  rw [he]
  refine (Nat.add_le_add (work_bound e h)
    (charges_le e A (pipeline e A).requests.tail
      (fun s hs => hv s (List.mem_of_mem_tail hs)))).trans ?_
  rw [Nat.add_comm,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by rw [List.length_tail]; omega)

end UMP.Certified
