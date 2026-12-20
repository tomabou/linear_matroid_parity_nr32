import UMP.UnitRootStream

/-! # Ordering a layer and its two incidences at the center -/
namespace UMP.UnitRoot
open UnitWall
open UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H C : Wall n r N}
open HI.Reverse.ExternalBuds
variable {B : Catalog n r N F} {prev : Cache n r N F}
variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {D : Bank n r N F} {l i : ℕ}
open HI.Face.Stair HI.Face.Stair.Layout
variable {o : WallOutput s Z t j} {g b : ShellGroup s Z t j} {u : ↥(maxima s Z t j)}
open Stream.Bands
variable {z : Token n r N}

section Sorted
variable {X Y K J : Type} [Fintype X] [LinearOrder K] [LinearOrder J]

def orderedBy (k : X → K) (i : Function.Injective k) :=
  let := LinearOrder.lift' k i
  ordered X

theorem orderedBy_eq {k : X → K} (i : Function.Injective k) {f : X → Y} {p : Y → J}
    {l : List Y} (mono : ∀ {x y}, k x < k y → p (f x) < p (f y))
    (pw : l.Pairwise fun a b => p a < p b) (mem : ∀ z, z ∈ l ↔ ∃ x, f x = z) :
    l = (orderedBy k i).map f := by
  let := LinearOrder.lift' k i
  exact ordered_enum (key := p) (fun {_ _} h => mono h) (pw.imp fun e => e.le)
    (pw.imp fun h e => h.ne (congrArg p e)) mem

end Sorted

section Semantic
variable {I : Type} {L S T : I → ℕ} {m : Menu I n}

def upKey (u : Layout.Band L m S T j Z (l+1)) :=
  toLex (tierKey u.1,u.2.val)

theorem upKey_inj : Function.Injective (@upKey n r j Z l I L S T m) := by
  intro p q eq
  obtain ⟨a,b⟩ := Prod.mk.inj (toLex.injective eq)
  exact Prod.ext (tierKey_injective a) (Subtype.ext b)

variable [Fintype I] [LinearOrder I]

theorem band_upper (L : I → ℕ) (m : Menu I n) (S T : I → ℕ) (j : ℕ)
    (Z : Finset (Fin r)) (l) :
    bandOrder L m S T j Z (l+1) = orderedBy upKey upKey_inj := by
  rfl

theorem center_eq (L : I → ℕ) (m : Menu I n) (S T : I → ℕ) (j : ℕ)
    (Z : Finset (Fin r)) :
    centralPairs L m S T j Z = (orderedBy tierKey tierKey_injective).map (centerPair Z) := by
  rfl

end Semantic

def incident {X : Type} (j l : ℕ) (p : X) :=
  if l = j then [(p,false),(p,true)] else [(p,false)]

def spread {X : Type} (j l : ℕ) (xs : List X) :=
  xs.flatMap (incident j l)

theorem spread_mem {X : Type} {xs : List X} {z : X × Bool} :
    z ∈ spread j l xs ↔ z.1 ∈ xs ∧ (l = j ∨ z.2 = false) := by
  rcases z with ⟨x,b⟩
  by_cases e : l = j <;> cases b <;> simp [spread,incident,e]

theorem spread_order {X K : Type} [LinearOrder K] {xs : List X} {k : X → K}
    (pw : xs.Pairwise (fun a b => k a < k b)) :
    (spread j l xs).Pairwise (fun u v => toLex (k u.1,u.2) < toLex (k v.1,v.2)) := by
  rw [spread,List.pairwise_flatMap]
  constructor
  · intro x _
    unfold incident
    split <;> simp [Prod.Lex.toLex_lt_toLex]
  refine pw.imp ?_
  intro a b le u hu v hv
  have fst (x : X) (y) (m : y ∈ incident j l x) : y.1 = x := by
    unfold incident at m
    split at m <;> simp at m <;> grind
  exact Prod.Lex.left _ _ (by rw [fst _ _ hu,fst _ _ hv]; exact le)

def ordering (o : WallOutput s Z t j) :=
  let := imposed (groupOrder s Z t j)
  bandOrder (ceiling (menus o)) (staged (menus o)) (startOf s Z t j) (tipBit s Z t j) j Z

def central (o : WallOutput s Z t j) :=
  let := imposed (groupOrder s Z t j)
  centralPairs (ceiling (menus o)) (staged (menus o)) (startOf s Z t j) (tipBit s Z t j) j Z

theorem ordering_spec (o : WallOutput s Z t j) (l : ℕ) :
    (ordering o l).Nodup ∧ ∀ z, z ∈ ordering o l := by
  let := imposed (groupOrder s Z t j)
  exact bandOrder_spec _ _ _ _ _ _ _

end UMP.UnitRoot
