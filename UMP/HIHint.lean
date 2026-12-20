import UMP.HIInput
import UMP.ReserveCached

/-!
# A checked cross-root proposal in an unconditional shortest phase

Read real labels directly from the two computed paths. Project to original
pair names, change membership, then check size, distance and numerical rank.
On success the single forward pass need only consider the surviving old
labels. Neither completeness of the paths nor preservation of the search
tree is needed for this safe use of the actual numerical run.
-/

namespace UMP.Reserve
open Dictionary Layers Candidates Finset
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r n a N : ℕ}
    {s t : Selection n} {A : PairMatrix F r n}

def names (p : List (Vertex n r N)) : Selection n :=
  (p.filterMap fun x => match x with
    | .inl (i,_) => some i
    | .inr _ => none).toFinset

def proposal (A : PairMatrix F r n) (s : Selection n) (a : ℕ) : Option (Selection n) :=
  match (HI.Reverse.execute A s (2*n+r) (a+1)).1 with
  | .done _ => none
  | .hit z k x y =>
    if k = a then some (s ∆ names (z.path x ++ z.path y)) else none

def check (A : PairMatrix F r n) (s : Selection n) (a : ℕ) (t : Selection n) :=
  decide (t.card = s.card+1 ∧ distance s t = 2*a+1) && rankTest A t

def hint (A : PairMatrix F r n) (s : Selection n) (a : ℕ) :=
  (proposal A s a).filter (check A s a)

theorem accepted (h : hint A s a = some t) : Gain A s t ∧ distance s t = 2*a+1 := by
  have he := (Option.filter_eq_some_iff.mp h).2
  obtain ⟨hc,hi⟩ := (Bool.and_eq_true _ _).mp he
  obtain ⟨hc,hd⟩ := of_decide_eq_true hc
  exact ⟨⟨rankTest_iff.mp hi,hc⟩,hd⟩

def consume (A : PairMatrix F r n) (a : ℕ) (s : Selection n) (choice : Option (Selection n)) :=
  match choice with
  | none => (cached A (a-1) (labels s) s).answer
  | some t =>
    let y := cached A (a-1) (labels (s ∩ t)) t
    (t :: y.answer.1,y.answer.2)

def guided (A : PairMatrix F r n) (a : ℕ) (s : Selection n) :=
  consume A a s (hint A s a)

omit [DecidableEq F] in
theorem survivors (hs : Ready A (a+1) s) (ht : Gain A s t) (hd : distance s t = 2*(a+1)+1) :
    CoversDrops A a t (labels (s ∩ t)).toFinset := by
  intro u hu he j hj
  obtain ⟨_,_,_,hold⟩ := persistent hs ht hd hu he hj
  exact List.mem_toFinset.mpr (mem_labels.mpr
    (mem_inter.mpr ⟨(mem_sdiff.mp hold).1,(mem_sdiff.mp hj).1⟩))

theorem guided_spec (ha : 1 ≤ a) (hs : Ready A a s) :
    Segment A s (a+1) (guided A a s) := by
  cases a with
  | zero => omega
  | succ a =>
    simp only [guided,consume,cached_eq]
    cases e : hint A s (a+1) with
    | none => exact once_spec ha hs
    | some t =>
      obtain ⟨ht,hd⟩ := accepted e
      have hy := scan_spec _ (next_ready hs ht hd) (survivors hs ht hd)
      refine ⟨hy.ready,?_,?_⟩
      · dsimp only
        rw [Nat.add_sub_cancel,hy.count,ht.2,List.length_cons]
        omega
      · intro l u hr
        exact Route.advance hs.1 ⟨ht,fun _ h => hd.le.trans (hs.2 _ h)⟩ (hy.join hr)

/-- A safe upper count. The extra one pays for the possible path check. -/
def ceiling (A : PairMatrix F r n) (a : ℕ) (s : Selection n) :=
  match hint A s a with
  | none => (once A a s).calls + 1
  | some t => (scan A (a-1) (labels (s ∩ t)) t).calls + 1

theorem guided_tests [Fintype F] (A : PairMatrix F r n) (ha : 1 ≤ a) (s : Selection n) :
    ceiling A a s ≤ s.card.choose a * (width (Fintype.card F) a).choose (a+1) + 1 := by
  rw [ceiling]
  cases hint A s a with
  | none => exact Nat.succ_le_succ (once_tests A ha s)
  | some t =>
    cases a with
    | zero => omega
    | succ a =>
      have hx := scan_tests A a (labels (s ∩ t)) t
      rw [length_labels] at hx
      exact Nat.succ_le_succ (hx.trans (Nat.mul_le_mul_right _
        (Nat.choose_le_choose _ (card_le_card inter_subset_left))))

end UMP.Reserve
