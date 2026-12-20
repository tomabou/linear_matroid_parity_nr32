import UMP.HIWallSchedule

/-! # Cross-unit contacts with multiplicities

The lists store the physical contacts, including repeated numerical values.
Only the real support sets are used to pay for the products. -/
namespace UMP.HI.PhaseLink.Reduced.Static.Stream
open Finset
variable {α U : Type} {n : ℕ}

/-- In a block with an empty side, do not iterate over the other side. -/
def tile (x y : List α) : List (α × α) :=
  if y.isEmpty then [] else x ×ˢ y

@[simp] theorem mem_tile {a b : α} {x y : List α} :
    (a,b) ∈ tile x y ↔ a ∈ x ∧ b ∈ y := by
  cases y <;> simp [tile]

@[simp] theorem length_tile (x y : List α) :
    (tile x y).length = x.length * y.length := by
  cases y <;> simp [tile,List.length_product]

abbrev Block (α : Type) := Bool → List α

def join (v w : Block α) : Block α := fun b => w b ++ v b

def sweep (p : U → Block α) : Block α → List U → List (α × α)
  | _, [] => []
  | v, x::xs => tile (p x true) (v false) ++
      (tile (v true) (p x false) ++ sweep p (join v (p x)) xs)

def emit (p : U → Block α) := sweep p (fun _ => [])

variable {p : U → Block α} {v : Block α} {a b : α} {xs : List U}

/-- Either one contact was already accumulated, or both are still to come.
This statement also covers contacts with the same numerical vector. -/
theorem mem_sweep (nd : xs.Nodup) :
    (a,b) ∈ sweep p v xs ↔
      (∃ x ∈ xs, a ∈ p x true ∧ b ∈ v false) ∨
      (∃ x ∈ xs, a ∈ v true ∧ b ∈ p x false) ∨
      ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ a ∈ p x true ∧ b ∈ p y false := by
  induction xs generalizing v with
  | nil => simp [sweep]
  | cons u xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [sweep,List.mem_append,mem_tile,List.mem_append,mem_tile,ih tail]
    constructor
    · rintro (⟨h,g⟩|⟨h,g⟩|⟨x,m,h,g⟩|⟨x,m,h,g⟩|⟨x,m,y,l,ne,h,g⟩)
      · exact .inl ⟨_,List.mem_cons_self,h,g⟩
      · exact .inr (.inl ⟨_,List.mem_cons_self,h,g⟩)
      · rcases List.mem_append.mp g with r|r
        · exact .inr (.inr ⟨x,.tail _ m,u,.head _,by rintro rfl; contradiction,h,r⟩)
        · exact .inl ⟨x,.tail _ m,h,r⟩
      · rcases List.mem_append.mp h with r|r
        · exact .inr (.inr ⟨u,.head _,x,.tail _ m,by rintro rfl; contradiction,r,g⟩)
        · exact .inr (.inl ⟨x,.tail _ m,r,g⟩)
      · exact .inr (.inr ⟨x,.tail _ m,y,.tail _ l,ne,h,g⟩)
    · rintro (⟨x,m,h,g⟩|⟨x,m,h,g⟩|⟨x,m,y,l,ne,h,g⟩)
      · rcases List.mem_cons.mp m with rfl|m
        · exact .inl ⟨h,g⟩
        · exact .inr (.inr (.inl ⟨x,m,h,List.mem_append_right _ g⟩))
      · rcases List.mem_cons.mp m with rfl|m
        · exact .inr (.inl ⟨h,g⟩)
        · exact .inr (.inr (.inr (.inl ⟨x,m,List.mem_append_right _ h,g⟩)))
      · right; right
        rcases List.mem_cons.mp m with eq|m
        · subst x
          exact .inr (.inl ⟨y,(List.mem_cons.mp l).resolve_left ne.symm,
            List.mem_append_left _ h,g⟩)
        rcases List.mem_cons.mp l with eq|l
        · subst y
          exact .inl ⟨x,m,h,List.mem_append_left _ g⟩
        exact .inr (.inr ⟨x,m,y,l,ne,h,g⟩)

theorem mem_emit (nd : xs.Nodup) :
    (a,b) ∈ emit p xs ↔
      ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ a ∈ p x true ∧ b ∈ p y false := by
  simp [emit,mem_sweep nd]

variable {s X Y : UMP.Selection n} {w : Block α}

def Fits (s X : UMP.Selection n) (v : Block α) : Prop :=
  (v true).length ≤ 5 * (X ∩ s).card ∧ (v false).length ≤ 5 * (X \ s).card

theorem Fits.joined (x : Fits s X v) (y : Fits s Y w) (d : Disjoint X Y) :
    Fits s (X ∪ Y) (join v w) := by
  have a : Disjoint (X ∩ s) (Y ∩ s) := d.mono inter_subset_left inter_subset_left
  have b : Disjoint (X \ s) (Y \ s) := d.mono sdiff_subset sdiff_subset
  have eq : (X ∪ Y) \ s = (X \ s) ∪ (Y \ s) := by ext; simp; tauto
  unfold Fits join
  rw [union_inter_distrib_right,eq,card_union_of_disjoint a,card_union_of_disjoint b,
    List.length_append,List.length_append]
  unfold Fits at x y
  omega

theorem Fits.tile_bound (x : Fits s X v) (y : Fits s Y w) (d : Disjoint X Y) :
    (w true).length * (v false).length + (v true).length * (w false).length ≤
      25 * (across s X Y).card := by
  have e : Disjoint ((X ∩ s) ×ˢ (Y \ s)) ((Y ∩ s) ×ˢ (X \ s)) :=
    disjoint_left.mpr fun _ a b => disjoint_left.mp d
      (mem_inter.mp (mem_product.mp a).1).1 (mem_inter.mp (mem_product.mp b).1).1
  rw [across,card_union_of_disjoint e,card_product,card_product]
  refine (Nat.add_le_add (Nat.mul_le_mul y.1 x.2) (Nat.mul_le_mul x.1 y.2)).trans ?_
  exact le_of_eq (by ring)

variable {keyOf : U → UMP.Selection n} {allowed : Finset (Fin n × Fin n)}

theorem sweep_bound
    (ok : ∀ x ∈ xs, Fits s (keyOf x) (p x))
    (start : Fits s X v)
    (sep : (X :: xs.map keyOf).Pairwise (Apart s allowed)) :
    (sweep p v xs).length ≤ 25 * ((crossScan s X (xs.map keyOf)).map card).sum := by
  induction xs generalizing X v with
  | nil => simp [sweep]
  | cons u xs ih =>
    rw [List.map_cons] at sep
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp sep
    obtain ⟨second,tail⟩ := List.pairwise_cons.mp rest
    have d := (head _ List.mem_cons_self).1
    have f := ok _ List.mem_cons_self
    have more := ih (fun x m => ok _ (.tail _ m)) (start.joined f d)
      (List.pairwise_cons.mpr ⟨fun z m => (head _ (.tail _ m)).append (second z m),tail⟩)
    rw [sweep,List.length_append,List.length_append,length_tile,length_tile,
      List.map_cons,crossScan,List.map_cons,List.sum_cons,Nat.mul_add,← Nat.add_assoc]
    exact Nat.add_le_add (start.tile_bound f d) more

/-- Physical list lengths, with both orientations charged to disjoint
least-common-wall cells. Zero entries need not be filtered out. -/
theorem emit_bound
    (ok : ∀ x ∈ xs, Fits s (keyOf x) (p x))
    (sep : (xs.map keyOf).Pairwise (Apart s allowed)) :
    (emit p xs).length ≤ 25 * allowed.card := by
  have e : ((∅ : UMP.Selection n) :: xs.map keyOf).Pairwise (Apart s allowed) :=
    List.pairwise_cons.mpr ⟨by simp [Apart,across],sep⟩
  exact (sweep_bound ok (v := fun _ => []) (by simp [Fits]) e).trans
    (Nat.mul_le_mul_left _ ((crossScan_bound e).trans (card_le_card sdiff_subset)))

end UMP.HI.PhaseLink.Reduced.Static.Stream
