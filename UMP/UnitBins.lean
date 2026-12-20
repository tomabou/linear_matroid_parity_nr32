import UMP.UnitArcs

/-!
# Stable grade buckets

The same direct scatter is used for the two directions of the lower
scan, for the terminal names and for the upper transfer. Each lookup
is a reference to a list in an already filled array.
-/
namespace UMP.UnitWall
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
open Stream.Bands

section
variable {X Y : Type} {f : X → ℕ} {g : Y → ℕ} {d : X → Y}
    {x : X} {xs : List X} {ys : List Y}

@[macro_inline] def bin (f : X → ℕ) (l : ℕ) (xs : List X) :=
  let a := Buckets.build f l xs
  fun i : ℕ => a[i]?.getD []

theorem beyond (hi : l ≤ i) : bin f l xs i = [] := by
  simp [bin,Array.getElem?_eq_none (show (Buckets.build f l xs).size ≤ i by
    rw [Buckets.size]; exact hi)]

theorem in_bin (m : x ∈ bin f l xs i) : x ∈ xs := by
  rcases lt_or_ge i l with lt|ge
  · simp only [bin,Buckets.lookup f l i lt] at m
    exact (List.mem_filter.mp m).1
  rw [beyond ge] at m
  contradiction

theorem bin_eq (e : xs.map d = ys) (ok : ∀ x ∈ xs, f x = g (d x)) (l i : ℕ) :
    (bin f l xs i).map d = bin g l ys i := by
  subst ys
  rcases lt_or_ge i l with lt|ge
  · simp only [bin,Buckets.lookup _ l i lt,List.filter_map]
    apply congrArg
    exact List.filter_congr fun x m => by simp only [Function.comp_apply,ok _ m]
  rw [beyond ge,beyond ge,List.map_nil]

end

abbrev End (n r N : ℕ) := Ticket n r N × Bool

def terminals (ts : List (Ticket n r N)) : List (End n r N) :=
  ts.flatMap fun u => [(u,false),(u,true)]

def tag (e : End n r N) := label e.1 e.2

@[macro_inline] def stage (B : Catalog n r N F) (p : ID n r N) (l : ℕ) (ts : List (Ticket n r N)) :=
  bin (fun e => Buckets.idx (B.info p).start l (level B p (tag e))) l (terminals ts)

@[macro_inline] def entryBin (B : Catalog n r N F) (p : ID n r N) (l : ℕ) (es : List (Arc n r N)) :=
  bin (fun e => Buckets.idx (B.info p).start l (level B p (ends e).2)) l es

@[macro_inline] def nextBin (B : Catalog n r N F) (p : ID n r N) (l : ℕ) (es : List (Arc n r N)) :=
  bin (fun e => Buckets.idx (B.info p).start l (level B p (ends e).1 + 1)) l es

@[macro_inline] def backBin (B : Catalog n r N F) (p : ID n r N) (l : ℕ) (es : List (Arc n r N)) :=
  bin (fun e => 2*p.1 + 1 - level B p (ends e).1 - (p.1 + 1)) l es

def unfoldEnd (s : UMP.Selection n) (Z : Finset (Fin r)) (t : State (Node n r N) F) (j : ℕ)
    (prev : Cache n r N F) (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) :=
  Prod.map (explain s Z t j (B.atlas.set p) prev B.atlas D) (id : Bool → Bool)

theorem terminal_mem {ts : List (Ticket n r N)} {e : End n r N} (m : e ∈ terminals ts) :
    e.1 ∈ ts := by
  obtain ⟨i,u,v⟩ := List.mem_flatMap.mp m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v
  rcases v with rfl|rfl <;> exact u

end UMP.UnitWall
