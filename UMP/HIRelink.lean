import UMP.HIArmChoice

/-! # Propagate usable prefixes in increasing height order -/

namespace UMP.HI.Bulk

structure Arc (V : Type) where
  src : V
  via : V
  dst : V

namespace Arc
variable {V : Type} [DecidableEq V] (live : List V → Bool)
    (h : V → ℕ) {p : V → List V} {es : List (Arc V)}

def step (e : Arc V) (p : V → List V) : V → List V :=
  if live (p e.src) && !live (p e.dst) then
    Function.update p e.dst (p e.src ++ [e.via,e.dst])
  else p

def fill : List (Arc V) → (V → List V) → V → List V
  | [],p => p
  | e :: es,p => fill es (step live e p)

def Usable (e : Arc V) :=
  h e.dst = h e.src + 1 ∧ ∀ a, live a = true → live (a ++ [e.via,e.dst]) = true

def order (a b : Arc V) := decide (h a.src ≤ h b.src)

omit [DecidableEq V] in
theorem sorted (es : List (Arc V)) :
    (es.mergeSort (order h)).Pairwise (fun a b => order h a b = true) := by
  apply List.pairwise_mergeSort
  · simp only [order,decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  · simp only [order,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _

theorem keep {z : V} (good : live (p z) = true) (es : List (Arc V)) :
    fill live es p z = p z := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    have eq : step live e p z = p z := by
      by_cases a : z = e.dst
      · subst z
        simp [step,good]
      · unfold step
        split <;> simp [a]
    exact (ih (by rw [eq]; exact good)).trans eq

theorem fixed {z : V} (no : ∀ e ∈ es, z ≠ e.dst) :
    fill live es p z = p z := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    rw [fill,ih (fun x hx => no x (List.mem_cons_of_mem _ hx))]
    have ne := no e List.mem_cons_self
    unfold step
    split <;> simp [ne]

/-- A single sorted pass closes reachability, including prefixes
made usable by other repairs in the same pass. -/
theorem closed (ok : ∀ e ∈ es, Usable live h e)
    (asc : es.Pairwise (fun a b => order h a b = true)) (p : V → List V) :
    ∀ e ∈ es, live (fill live es p e.src) = true → live (fill live es p e.dst) = true := by
  induction es generalizing p with
  | nil => simp
  | cons a es ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp asc
    have sub : ∀ e ∈ es, Usable live h e := fun e he => ok _ (List.mem_cons_of_mem _ he)
    intro e mem
    rcases List.mem_cons.mp mem with rfl|m
    · have here := ok e List.mem_cons_self
      have before : ∀ b ∈ e :: es, e.src ≠ b.dst := by
        intro b hb ne
        have low : h e.src ≤ h b.src := by
          rcases List.mem_cons.mp hb with rfl|m
          · exact le_rfl
          · exact of_decide_eq_true (le _ m)
        rw [ne,(ok b hb).1] at low
        omega
      rw [fixed live before,fill]
      intro act
      have good : live (step live e p e.dst) = true := by
        cases w : live (p e.dst) with
        | true => simp [step,w]
        | false => simpa [step,w,act] using here.2 _ act
      rw [keep live good]
      exact good
    · exact ih sub tail (step live a p) _ m

end Arc
end UMP.HI.Bulk
