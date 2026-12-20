import UMP.HIScaledForestTransfer

/-!
# One witnessed live neighbour per row class

Keep the successor pair when reversing an edge. The row order changes its
minor only by a sign. The index is built before projection to the owners.
-/
namespace UMP.Shell.TreeTransfer.Twins
open TreeBasis UMP.Restore
variable {P Q C F : Type}

def flip (e : Edge C Q) : Edge C Q := ⟨e.x,e.y,e.j,e.i⟩

def pairs (l : List (Edge C Q)) : List (Q × Q) := l.map fun e => (e.i,e.j)

def oriented (l : List (Edge C Q)) := l ++ l.map flip

theorem oriented_length (l : List (Edge C Q)) : (oriented l).length = 2*l.length := by
  simp [oriented,two_mul]

theorem oriented_iff {l : List (Edge C Q)} {i j : Q} :
    tree (pairs l) i j ↔ ∃ e ∈ oriented l, e.i = i ∧ e.j = j := by
  simp only [tree,pairs,List.mem_map,Prod.mk.injEq,oriented,List.mem_append]
  constructor
  · rintro (⟨e,m,a,b⟩|⟨e,m,a,b⟩)
    · exact ⟨e,.inl m,a,b⟩
    · exact ⟨flip e,.inr ⟨e,m,rfl⟩,b,a⟩
  · rintro ⟨e,m,a,b⟩
    rcases m with le|⟨e,le,rfl⟩
    · exact .inl ⟨e,le,a,b⟩
    · exact .inr ⟨e,le,b,a⟩

theorem oriented_valid [Field F] {M : Q → C → F} {es : List (C × C)}
    {l : List (Edge C Q)} (valid : ∀ e ∈ l, Valid M es e) :
    ∀ e ∈ oriented l, Valid M es e := by
  intro e m
  rcases List.mem_append.mp m with hit|rev
  · exact valid e hit
  · obtain ⟨u,mem,rfl⟩ := List.mem_map.mp rev
    obtain ⟨edge,nz⟩ := valid u mem
    exact ⟨edge,by simp only [flip,minor_swap (M u.j) (M u.i),neg_ne_zero]; exact nz⟩

def move (f : Q → P) (e : Edge C Q) : Edge C P := ⟨e.x,e.y,f e.i,f e.j⟩

def spokeAt (f : Q → P) (i : P) (e : Edge C Q) : Edge C P :=
  ⟨e.x,e.y,i,f e.j⟩

variable [DecidableEq Q]

/-- A single pass from the tail installs the first incident edge
with a live opposite row. -/
def register (active : Q → Bool) : List (Edge C Q) → Q → Option (Edge C Q)
  | [] => fun _ => none
  | e :: l =>
    let prev := register active l
    if active e.j then Function.update prev e.i (some e) else prev

theorem sound {active : Q → Bool} {l : List (Edge C Q)} {i : Q} {z : Edge C Q}
    (h : register active l i = some z) : z ∈ l ∧ z.i = i ∧ active z.j = true := by
  induction l with
  | nil => contradiction
  | cons e l ih =>
    by_cases eq : i = e.i
    · by_cases ok : active e.j = true
      · simp [register,eq,ok] at h
        subst z
        exact ⟨List.mem_cons_self,eq.symm,ok⟩
      · have a := ih (by simpa [register,ok] using h)
        exact ⟨List.mem_cons_of_mem _ a.1,a.2⟩
    · have a := ih (by simpa [register,ite_apply,Function.update_of_ne eq] using h)
      exact ⟨List.mem_cons_of_mem _ a.1,a.2⟩

theorem filled {active : Q → Bool} {l : List (Edge C Q)} {e : Edge C Q}
    (m : e ∈ l) (live : active e.j = true) : ∃ z, register active l e.i = some z := by
  induction l with
  | nil => contradiction
  | cons u l ih =>
    by_cases eq : e.i = u.i
    · by_cases ok : active u.j = true
      · exact ⟨u,by simp [register,eq,ok]⟩
      · have diff : e ≠ u := by rintro rfl; contradiction
        simpa [register,ok] using ih ((List.mem_cons.mp m).resolve_left diff)
    · have diff : e ≠ u := by rintro rfl; contradiction
      simpa [register,ite_apply,Function.update_of_ne eq] using ih ((List.mem_cons.mp m).resolve_left diff)

structure Groups (P Q : Type) where
  rep : Q → P
  key : P → Q
  exactKey : Function.LeftInverse key rep

variable (g : Groups P Q)

def expand (active : Q → Bool) (extra : List P) (l : List (Edge C Q)) : List (Edge C P) :=
  let table := register active (oriented l)
  l.map (move g.rep) ++ extra.filterMap fun i => (table (g.key i)).map (spokeAt g.rep i)

theorem expand_length (active : Q → Bool) (extra : List P) (l : List (Edge C Q)) :
    (expand g active extra l).length ≤ l.length + extra.length := by
  simp only [expand,List.length_append,List.length_map]
  exact Nat.add_le_add le_rfl (List.length_filterMap_le _ _)

theorem expand_valid [Field F] {M : P → C → F} {es : List (C × C)}
    (same : ∀ i, M (g.rep (g.key i)) = M i)
    {l : List (Edge C Q)} (valid : ∀ e ∈ l, Valid (M ∘ g.rep) es e)
    (active : Q → Bool) (extra : List P) :
    ∀ e ∈ expand g active extra l, Valid M es e := by
  intro e me
  rcases List.mem_append.mp me with h|h
  · obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
    exact valid x m
  · obtain ⟨i,m,h⟩ := List.mem_filterMap.mp h
    obtain ⟨z,hz,eq⟩ := Option.map_eq_some_iff.mp h
    subst e
    obtain ⟨mz,src,_⟩ := sound hz
    obtain ⟨edge,nz⟩ := oriented_valid valid _ mz
    simp only [Function.comp_apply,src,same] at nz
    exact ⟨edge,nz⟩

end UMP.Shell.TreeTransfer.Twins
