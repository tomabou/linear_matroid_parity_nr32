import UMP.UnitPresent

/-!
# Enumerating contacts at one owner

Each child is scanned by length. The two parity lists contain exactly
the real output offsets and, on one side, the first entrance if present.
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

abbrev Owner (n r N : ℕ) := Fin n ⊕ ID n r N

def owners (B : Catalog n r N F) (p : ID n r N) : List (Owner n r N) :=
  (B.info p).direct.map Sum.inl ++ (B.children p).map Sum.inr

def group (a : Atlas (Node n r N)) : Owner n r N → Stream.Owner n r N :=
  Sum.map id a.set

def address (a : Atlas (Node n r N)) (D : Bank n r N F) (p : ID n r N) :
    Tag n r N → Stream.Address n r N
  | .atom i b => .inl (i,b)
  | .enter q _ => .inr (a.set q,none)
  | .exit q k i => .inr (a.set q,i.map (fun u => (k,support D q k u)))
  | .helper => .inr (a.set p,none)

def side (B : Catalog n r N F) (D : Bank n r N F) : Owner n r N → Bool → List (Tag n r N)
  | .inl i,b => if B.base (.inl (i,false)) = b then [.atom i false,.atom i true] else []
  | .inr q,b =>
    let L := highest B D q
    let live := (List.range L).filter fun i =>
      i%2 == (decide (B.base (B.info q).tip = b)).toNat
    (live.flatMap fun i => (List.range (D q (i+1)).size).map fun u => .exit q (i+1) (some u)) ++
      if 0 < L ∧ B.base (B.info q).bud = b then [.enter q 1] else []

namespace Here
variable {o : Owner n r N} {b : Bool} {z : Tag n r N}
variable (w : Here h t j ps B D p prev)
include w

theorem owners_eq :
    (owners B p).map (group B.atlas) = Stream.owners s Z t j (B.atlas.set p) := by
  rw [owners,List.map_append,List.map_map,List.map_map,w.direct,Stream.owners,← w.order,
    List.map_map]
  rfl

omit w [Field F] in
theorem owns_child (m : Sum.inr q ∈ owners B p) : q ∈ B.children p := by simpa [owners] using m

theorem side_eq (m : o ∈ owners B p) (b : Bool) :
    (side B D o b).map (address B.atlas D p) =
      Stream.positions s Z t j prev (group B.atlas o) b := by
  cases o with
  | inl e =>
    rw [side,w.fits.base]
    change List.map _ (if decide (e ∈ s) = b then _ else _) =
      Stream.positions s Z t j prev (.inl e) b
    rw [Stream.positions]; split <;> rfl
  | inr q =>
    have mq := w.known (owns_child m)
    have f := w.fits.info _ mq
    change _ = Stream.positions s Z t j prev (.inr (B.atlas.set q)) b
    simp only [side,Stream.positions,highest_eq w.fits w.rows mq,f.1,f.2.1,w.fits.base,
      contactList,Stream.splitAt,tipSide,List.map_append,List.map_flatMap]
    congr 1
    · apply List.flatMap_congr
      intro i _
      rw [← (w.rows q mq (i+1)).all]
      simp only [List.map_map,Function.comp_def,address,support,Option.map_some]
    · split <;> rename_i hy <;> simp [hy,address]

theorem exit_present (mq : q ∈ B.children p) (lo : 0 < l) (hi : l ≤ highest B D q)
    {x : Option ℕ} (m : x ∈ indices (D q l)) : Present B D p s Z t j prev (.exit q l x) := by
  have a := w.known mq
  rw [highest_eq w.fits w.rows a] at hi
  refine ⟨⟨a,m⟩,w.child mq,Records.mem_ladder.mpr ⟨lo,hi,?_⟩⟩
  rw [← indices_eq w.rows a]
  exact List.mem_map_of_mem m

theorem enter_present (mq : q ∈ B.children p) (lo : 0 < l) (hi : l ≤ highest B D q) :
    Present B D p s Z t j prev (.enter q l) := by
  rw [highest_eq w.fits w.rows (w.known mq)] at hi
  exact ⟨w.known mq,w.child mq,lo,hi⟩

theorem placed (mo : o ∈ owners B p) (m : z ∈ side B D o b) :
    Present B D p s Z t j prev z ∧
      denotes s Z t j (B.atlas.set p) prev B.atlas D z =
        Stream.read s Z t j (B.atlas.set p) prev (address B.atlas D p z) := by
  cases o with
  | inl e =>
    have mem : e ∈ Records.directIds s Z t j (B.atlas.set p) := by
      simpa [owners,w.direct] using mo
    rw [side] at m
    split at m
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl <;> exact ⟨⟨trivial,mem⟩,rfl⟩
    contradiction
  | inr q =>
    have mq := owns_child mo
    rw [side,List.mem_append] at m
    rcases m with e|a
    · obtain ⟨i,mi,ms⟩ := List.mem_flatMap.mp e
      have hi := List.mem_range.mp (List.mem_filter.mp mi).1
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp ms
      refine ⟨w.exit_present mq (Nat.succ_pos _) hi ?_,rfl⟩
      have lt := List.mem_range.mp mu
      rw [indices,ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_of_lt lt))]
      exact List.mem_map_of_mem mu
    · split at a
      · next yes =>
        rw [List.mem_singleton] at a
        subst z
        exact ⟨w.enter_present mq (by decide) yes.1,rfl⟩
      contradiction

end Here
end UMP.UnitWall
