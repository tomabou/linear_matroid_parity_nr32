import UMP.UnitRootBands
import UMP.UnitRename

/-! # Materialized arrays for all root levels -/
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

def EntryAt (n r N : ℕ) : ℕ → Type
  | 0 => Fin r
  | _+1 => End n r N

abbrev Book (n r N : ℕ) := (l : ℕ) → Array (EntryAt n r N l)

def page (U : Array (List (Token n r N))) (j l : ℕ) :=
  (spread j l (U[l+1]?.getD [])).toArray

@[macro_inline] def assemble (Z : Finset (Fin r)) (j : ℕ) (U : Array (List (Token n r N))) :
    Book n r N :=
  let head := (sources Z).toArray
  let pages := ((List.range (j+1)).map (page U j)).toArray
  fun i => match i with
    | 0 => head
    | l+1 => pages[l]?.getD #[]

def book (B : Catalog n r N F) (D : Bank n r N F) (j : ℕ) (Z : Finset (Fin r)) :=
  assemble Z j (layers B D j)

theorem book_zero (B : Catalog n r N F) (D : Bank n r N F) (j : ℕ) (Z : Finset (Fin r)) :
    (book B D j Z 0).toList = sources Z := by simp [book,assemble]; rfl

theorem book_succ (B : Catalog n r N F) (D : Bank n r N F) (j : ℕ) (Z : Finset (Fin r)) (l) :
    (book B D j Z (l+1)).toList = endsAt B D j l := by
  by_cases lo : l < j+1
  · simp [book,assemble,lo,page,endsAt,slice]; rfl
  · have z : slice B D j (l+1) = [] := by
      rw [slice,layers,Array.getElem?_eq_none (by rw [Buckets.size]; omega)]
      rfl
    simp [book,assemble,lo,endsAt,z,spread]; rfl

abbrev Number (U : Book n r N) (l : ℕ) := Fin (U l).size

def enumerate (U : Book n r N) (l : ℕ) : List (Number U l) :=
  List.finRange _

def fetch (U : Book n r N) (l : ℕ) (i : Number U l) : EntryAt n r N l :=
  (U l)[i.val]

def adjacent {X : Type} : List X → List (X × X)
  | x :: y :: rest => (x,y) :: adjacent rest
  | _ => []

def queries (U : Book n r N) (j : ℕ) :=
  adjacent (enumerate U (j+1))

theorem adjacent_map {X Y : Type} (f : X → Y) (l : List X) :
    (adjacent l).map (fun z => (f z.1,f z.2)) = adjacent (l.map f) := by
  induction l using adjacent.induct with
  | case1 x y l ih => simp [adjacent,ih]
  | case2 l g => rcases l with _|⟨a,_|⟨b,l⟩⟩
                 · rfl
                 · rfl
                 exact (g _ _ _ rfl).elim

theorem adjacent_spread {X : Type} (j : ℕ) (l : List X) :
    adjacent (spread j j l) = l.map both := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [show spread j j (x :: xs) = (x,false) :: (x,true) :: spread j j xs from
      by simp [spread,incident],adjacent,ih]
    rfl

section Numbering
variable {X Y : Type} {xs : Array X} {ys : List Y} {f : Y → X}

theorem numbering (e : xs.toList = ys.map f) (nd : ys.Nodup) (cov : ∀ y, y ∈ ys) :
    ∃ b : Fin xs.size ≃ Y, (List.finRange xs.size).map b = ys ∧
      ∀ i, xs[i.val] = f (b i) := by
  have size : xs.size = ys.length := by simpa using congrArg List.length e
  let b := Equiv.ofBijective ys.get ⟨List.nodup_iff_injective_get.mp nd,
    fun y => List.mem_iff_get.mp (cov y)⟩
  let a := (finCongr size).trans b
  have ord : (List.finRange xs.size).map a = ys := by
    change (List.finRange xs.size).map (b ∘ finCongr size) = ys
    rw [← List.map_map]
    have h (m n) (eq : m = n) :
        (List.finRange m).map (finCongr eq) = List.finRange n := by
      subst n
      exact List.map_id _
    rw [h]
    exact List.map_get_finRange _
  refine ⟨a,ord,?_⟩
  intro i
  have le := (show i.val < xs.toList.length from by simp)
  have de : xs.toList[i.val] = (ys.map f)[i.val]'(e ▸ le) := by simp only [e]
  simpa only [Array.getElem_toList,List.getElem_map] using! de

end Numbering
end UMP.UnitRoot
