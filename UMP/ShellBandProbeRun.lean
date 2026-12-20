import UMP.ShellBandProbe

/-! # Forward and backward finite passes for a fixed physical record list

The first matching predecessor or successor is stored, with no path
duplication. The backward pass is a direct test of the small grade
fibres of a fixed proposal, not the forest compression of a full menu.
-/
namespace UMP.Shell.Chain.Probe

variable {X Y F : Type*}

def links (xs : List X) (ys : List Y) (ok : X → Y → Bool) : List (X × Y) :=
  xs.filterMap fun x => (ys.find? (ok x)).map (x,·)

theorem links_spec {xs : List X} {ys : List Y} {ok : X → Y → Bool}
    {x : X} {y : Y} (m : (x,y) ∈ links xs ys ok) :
    x ∈ xs ∧ y ∈ ys ∧ ok x y = true := by
  obtain ⟨u,hu,e⟩ := List.mem_filterMap.mp m
  obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp e
  cases eq
  exact ⟨hu,List.mem_of_find?_eq_some hv,List.find?_some hv⟩

theorem links_keys {xs : List X} {ys : List Y} {ok : X → Y → Bool} {x : X} :
    x ∈ (links xs ys ok).map Prod.fst ↔ x ∈ xs ∧ ∃ y ∈ ys, ok x y = true := by
  constructor
  · intro m
    obtain ⟨⟨u,v⟩,mem,rfl⟩ := List.mem_map.mp m
    obtain ⟨hu,hv,hit⟩ := links_spec mem
    exact ⟨hu,v,hv,hit⟩
  · rintro ⟨mx,y,my,hit⟩
    cases e : ys.find? (ok x) with
    | none => exact ((List.find?_eq_none.mp e y my) hit).elim
    | some u => exact List.mem_map.mpr ⟨(x,u),List.mem_filterMap.mpr ⟨x,mx,by simp [e]⟩,rfl⟩

variable [Field F] [DecidableEq F] (M : Matrix X X F) (a : X → ℕ) (sw : X → X)
    (ids : ℕ → List X) (p : ℕ) (r : X) (h : ℕ)

/-- The layer at p+n. Store a single physical predecessor per live
record. The visibility vector does not occur in this computation. -/
def front : ℕ → List (X × X)
  | 0 => [(r,r)]
  | n+1 =>
    let prev := front n
    links (ids (p+n+1)) (prev.map Prod.fst)
      fun x u => decide (a u = p+n ∧ M u (sw x) ≠ 0)

def pairs (xs : List X) : List (X × X) := xs.flatMap fun x => xs.map (x,·)

/-- Fuel h-b for the tail beginning at b. An edge contains a pair of
column positions and its actual continuation edge. -/
def rear [DecidableEq X] : ℕ → List ((X × X) × (X × X))
  | 0 =>
    let xs := pairs (ids (h+1))
    (xs.filter fun e => decide (sw e.1 = e.2)).map fun e => (e,e)
  | n+1 =>
    let b := h-(n+1)
    let prev := rear n
    links (pairs (ids (2*h+1-b))) (prev.map Prod.fst) fun e d =>
      decide (a (sw e.1) = b+1 ∧ a (sw e.2) = b+1 ∧
        minor M (sw e.1) (sw e.2) d.1 d.2 ≠ 0)

variable {M a sw ids p r h}

theorem front_spec (all : ∀ b x, x ∈ ids b ↔ a x = b) (n : ℕ) (x : X) :
    x ∈ (front M a sw ids p r n).map Prod.fst ↔ Reach M a sw p r (p+n) x := by
  induction n generalizing x with
  | zero =>
    simp only [front,List.map_cons,List.map_nil,List.mem_singleton,Nat.add_zero]
    constructor
    · rintro rfl
      exact .start
    · intro path
      generalize eq : p = b at path
      cases path with
      | start => rfl
      | step prior _ _ _ =>
        have lower {k m u} (pt : Reach M a sw k r m u) : k ≤ m := by
          induction pt with
          | start => exact le_rfl
          | step => omega
        have := lower prior
        omega
  | succ n ih =>
    rw [front,links_keys,all]
    constructor
    · rintro ⟨gx,u,prev,ok⟩
      exact .step ((ih u).mp prev) (of_decide_eq_true ok).1 gx (of_decide_eq_true ok).2
    · intro path
      generalize eq : p + n.succ = b at path
      cases path with
      | start => omega
      | @step m u _ prev gu gx nz =>
        have same : m = p+n := by omega
        rw [same] at prev gu gx ⊢
        exact ⟨gx,u,(ih u).mpr prev,decide_eq_true ⟨gu,nz⟩⟩

private theorem pairs_mem {xs : List X} {x y : X} :
    (x,y) ∈ pairs xs ↔ x ∈ xs ∧ y ∈ xs := by simp [pairs]

theorem rear_spec [DecidableEq X] (all : ∀ b x, x ∈ ids b ↔ a x = b)
    (tight : Complementary (2*h+1) a M)
    (n b : ℕ) (sum : n+b = h) {x y : X}
    (gx : a x + b = 2*h+1) (gy : a y + b = 2*h+1) :
    (x,y) ∈ (rear M a sw ids h n).map Prod.fst ↔ Tail M a sw h b x y := by
  induction n generalizing b x y with
  | zero =>
    have eq : b = h := by omega
    subst b
    have ax : x ∈ ids (h+1) := (all _ _).mpr (by omega)
    have ay : y ∈ ids (h+1) := (all _ _).mpr (by omega)
    rw [rear]
    simp [List.map_map,Function.comp_def,pairs_mem,ax,ay]
    constructor
    · exact fun e => .middle e
    · intro ht
      cases ht with
      | middle eq => exact eq
      | step => omega
  | succ n ih =>
    have shift : h-(n+1) = b := by omega
    rw [rear]
    simp only [shift,links_keys,pairs_mem,all,decide_eq_true_eq]
    constructor
    · rintro ⟨_,⟨u,v⟩,mem,hs,ht,nz⟩
      obtain ⟨_,gu,gv⟩ := minor_grades tight hs ht nz
      exact .step (by omega) hs ht nz ((ih (b+1) (by omega) gu gv).mp mem)
    · intro ht
      cases ht with
      | middle => omega
      | @step _ _ _ u v _ hs ht nz path =>
        obtain ⟨_,gu,gv⟩ := minor_grades tight hs ht nz
        exact ⟨⟨by omega,by omega⟩,(u,v),(ih _ (by omega) gu gv).mpr path,hs,ht,nz⟩

end UMP.Shell.Chain.Probe
