import UMP.ConnectPromote

/-!
# Searching incident records at the current level

Each failed inspection is promoted and the first successful one is the
replacement. Filtering out nonincident records and records already at a
higher level cannot change the first crossing. The bound on inspections
counts the supplied incident list. Building that list by a filter in
this specification is a separate operation.
-/

namespace UMP.Connect
variable {V : Type} [DecidableEq V] {U B C : List (Edge V)} {e v : Edge V}

structure Search (V : Type) where
  found : Option (Edge V)
  failed : List (Edge V)
  cost : ℕ

def inspect (f : V → V) : List (Edge V) → Search V
  | [] => ⟨none,[],0⟩
  | v::L =>
    if f v.1 = f v.2 then
      let t := inspect f L
      ⟨t.found, v :: t.failed,t.cost + 1⟩
    else ⟨some v,[],1⟩

theorem inspect_cost (f : V → V) (L : List (Edge V)) :
    let z := inspect f L
    z.cost = z.failed.length + (if z.found.isSome then 1 else 0) := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    dsimp only [inspect]
    split
    · dsimp only
      rw [List.length_cons]
      dsimp only at ih
      omega
    · rfl

theorem inspect_failed (f : V → V) (L : List (Edge V)) :
    List.Sublist (inspect f L).failed L ∧ ∀ v ∈ (inspect f L).failed, f v.1 = f v.2 := by
  induction L with
  | nil => exact ⟨.slnil,by intro _ h; contradiction⟩
  | cons a L ih =>
    rw [inspect]
    split
    next he =>
      refine ⟨ih.1.cons_cons _,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|h
      · exact he
      · exact ih.2 v h
    next => exact ⟨List.nil_sublist _,by intro _ h; contradiction⟩

theorem inspect_found (U L : List (Edge V)) :
    (inspect (label U) L).found = crossing U L := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    unfold crossing at *
    by_cases he : label U v.1 = label U v.2 <;> simp [inspect,he,ih]

theorem crossing_filter (p : Edge V → Bool)
    (hp : ∀ a ∈ B, ¬ Reach U a.1 a.2 → p a = true) :
    crossing U (B.filter p) = crossing U B := by
  induction B with
  | nil => rfl
  | cons a B ih =>
    have ht := ih fun b hb => hp b (List.mem_cons_of_mem _ hb)
    unfold crossing at *
    by_cases he : Reach U a.1 a.2
    · have hn := reach_iff.mp he
      cases h : p a <;> simpa [h,hn] using ht
    · have hx := hp a (List.mem_cons_self ..) he
      have hn := mt reach_iff.mpr he
      simp [hx,hn]

variable [Fintype V]

/-- Only incident records not already in the next layer can be charged. -/
def incident (U : List (Edge V)) (r : V) (H : State V) (B : List (Edge V)) :=
  B.filter fun a => decide (a ∉ H.spare ∧ (a.1 ∈ part U r ∨ a.2 ∈ part U r))

theorem touches (hv : Reach (e::U) v.1 v.2)
    (hn : ¬ Reach U v.1 v.2) :
    v.1 ∈ part U (smaller U e) ∨ v.2 ∈ part U (smaller U e) := by
  simp only [mem_part,smaller,reach_iff,label,link] at *
  split_ifs at * <;> grind

variable {H : State V}

theorem incident_crossing (hh : Valid H)
    (ht : H.tree ⊆ U) (hs : ∀ a ∈ B, Reach (e::U) a.1 a.2) :
    crossing U (incident U (smaller U e) H B) = crossing U B := by
  apply crossing_filter
  intro a ha hn
  exact decide_eq_true ⟨fun hm => hn ((hh.spans _ hm).mono ht),touches (hs _ ha) hn⟩

def scan (U : List (Edge V)) (e : Edge V) (H : State V) (B : List (Edge V)) :=
  inspect (label U) (incident U (smaller U e) H B)

theorem scan_failed {a : Edge V} (ha : a ∈ (scan U e H B).failed) :
    a ∈ B ∧ a ∉ H.spare ∧ a.1 ∈ part U (smaller U e) ∧ a.2 ∈ part U (smaller U e) := by
  obtain ⟨hm,hf⟩ := inspect_failed (label U) (incident U (smaller U e) H B)
  obtain ⟨hb,ho⟩ := List.mem_filter.mp (hm.subset ha)
  obtain ⟨hn,hi⟩ := of_decide_eq_true ho
  have he := (reach_iff.mpr (hf a ha)).side (smaller U e)
  exact ⟨hb,hn,hi.elim (fun h => ⟨h,he.mp h⟩) (fun h => ⟨he.mpr h,h⟩)⟩

theorem scan_found (hh : Valid H)
    (ht : H.tree ⊆ U) (hs : ∀ a ∈ B, Reach (e::U) a.1 a.2) :
    (scan U e H B).found = crossing U B :=
  (inspect_found _ _).trans (incident_crossing hh ht hs)

end UMP.Connect
