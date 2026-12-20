import UMP.UnitSearchBill
import UMP.UnitVertex
import UMP.UnitGroupRounds

/-! # Entering HI with a packed dictionary and two occurrence lists -/
namespace UMP.UnitSearch
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink Dictionary
open Augment Cover Meter.Augmented

set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {n r N k q : ℕ} {s : Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {T : Stored.Packed F s Z}

/-- One masked load of a packed line. Subtype witnesses are erased. -/
def load (T : Stored.Packed F s Z) (a : Fin n → Bool) (b : Fin r → Bool)
    (ha : ∀ i, a i = true → i ∈ s) (hb : ∀ i, b i = true → i ∈ Z) (N : ℕ) :
    Node n r N → Node n r N → F
  | .inl (i,u), .inl j =>
    if h : a i then
      if a j.1 then 0 else Stored.unpack T (.inl (⟨i,ha i h⟩,u)) j
    else 0
  | .inr (.inl i), .inl j =>
    if h : b i then
      if a j.1 then 0 else Stored.unpack T (.inr ⟨i,hb i h⟩) j
    else 0
  | _,_ => 0

theorem hit_mem (s : Selection n) (i : Fin n) : bits s i = true → i ∈ s :=
  (CostSets.scatterSet_bit s i).mp

theorem load_eq (T : Stored.Packed F s Z) (N : ℕ) :
    load T (bits s) (bits Z) (hit_mem s) (hit_mem Z) N = fill (Stored.unpack T) (N+1) := by
  have bit (x : ℕ) (t : Selection x) (i : Fin x) : bits t i = true ↔ i ∈ t :=
    CostSets.scatterSet_bit t i
  funext x y
  rcases x with ⟨i,u⟩|i|d <;> rcases y with j|w|p <;> simp only [load,fill,bit]

def shape (a : Fin n → Bool) (b : Fin r → Bool) (N : ℕ) : Input (Node n r N) :=
  let c := options a b N
  let size := 2*((List.finRange n).filter a).length + ((List.finRange r).filter b).length
  ⟨c,vertices n r N,width n r N,size,c.input.toArray⟩

/-- The two scatters include clearing the bit arrays. The linear
entrance allowance charges enumeration, stable partition, slots,
the two lanes, directories, masks and initial root stamps. The initial
table uses load on demand plus the checked sparse write buffer. -/
def entryFee (s : Selection n) (Z : Finset (Fin r)) (N : ℕ) :=
  (CostSets.scatterSet s).2.length + (CostSets.scatterSet Z).2.length + 600*(width n r N+1)

variable [DecidableEq F]

/-- Every array is addressed by the ordinal of its vertex. -/
def axis (n r N : ℕ) : Direct.Axis (Node n r N) (width n r N) :=
  ⟨fun x => ⟨Reduced.wallID x,Reduced.wallID_lt x⟩,atID n r N,
    fun _ => Reduced.wallID_inj (atID_eq _)⟩

def launch (T : Stored.Packed F s Z) (k : ℕ) :=
  let a := bits s
  let b := bits Z
  let N := 2*n+r
  let v := Direct.run (axis n r N) (shape a b N) k (load T a b (hit_mem s) (hit_mem Z) N)
  toll (entryFee s Z N) v

theorem launch_eq (T : Stored.Packed F s Z) (k : ℕ) :
    let N := 2*n+r
    launch T k = toll (entryFee s Z N)
      (machine (shape (bits s) (bits Z) N) (load T (bits s) (bits Z) (hit_mem s) (hit_mem Z) N) k) := by
  simp only [launch,Direct.run_eq]

def spec (T : Stored.Packed F s Z) (N k q : ℕ) : Scope (Node n r N) F :=
  let z := (Heads.run T N k).1.state
  ⟨setup s Z N,vertices n r N,fill (Stored.unpack T) (N+1),n,r,
    UnitAlphabet.depth q r,2*s.card+Z.card,z.2,z.1.1.vl.size⟩

theorem shape_eq (T : Stored.Packed F s Z) (N k q : ℕ) :
    shape (bits s) (bits Z) N = (spec T N k q).layout := by
  unfold shape
  rw [options_eq]
  have e (m : ℕ) (x : Selection m) : ((List.finRange m).filter (bits x)).length = x.card := by
    unfold bits
    rw [side_eq]
    exact Candidates.length_labels x
  simp only [e,Scope.layout,spec,width_eq]

theorem valid (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (cap : Fintype.card (Node n r N) ≤ 2^(UnitAlphabet.depth q r)) (k : ℕ) :
    (spec T N k q).Valid := by
  let M := fill (Stored.unpack T) (N+1)
  let c := setup s Z N
  have sd : c.Seed M := seed _
  have bk : c.Bank := setup_bank bound
  have rank := sd.rankRules bk (by
    unfold M
    rw [good,fill_eq]
    exact support_padded h)
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  have iv := (rank.search bk ne setup_lines.inv).invariant bk ne
  have supply : c.Supply (c.start M) := by
    apply Supply.start
    · intro i b
      simp [c,setup]
    · rintro i b (⟨j,a⟩|z|d) <;> simp [Adj,c,M,fill,setup]
  exact ⟨all _ _ _,sd,bk,cap,iv,⟨sd.history,supply,.start _ _,.start _ _⟩,HI.Reverse.sorted,ne,
    Online.fits h good bound k⟩

def FitsSize (n r q : ℕ) := 32*n ≤ 2^(UnitAlphabet.depth q r)

omit [DecidableEq F] in
theorem dim (ad : Admissible A) : r ≤ 2*n := by
  simpa [ad.2,Nat.mul_comm] using Matrix.rank_le_card_width A

theorem launch_spec (ad : Admissible A) (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (cap : FitsSize n r q) (le : k ≤ r) :
    let D := spec T (2*n+r) k q
    D.Outcome k (launch T k).1 (Heads.run T (2*n+r) k).1 ∧
      (launch T k).2 ≤ 2250000*(q+1)*(n*r) := by
  let N := 2*n+r
  let D := spec T N k q
  have nr := dim ad
  have hr := ad.1
  have cap' := width_bound hr nr (N := N) le_rfl
  have big := Nat.le_add_right (2*n) r
  have ok := valid h good big (q := q) (cap'.trans ((by omega : 14*n ≤ 32*n).trans cap)) k
  have size : D.Size q := ⟨hr,nr,cap'.trans (by omega : 14*n ≤ 16*n),rfl⟩
  have erase := (Heads.simulation T N k).1
  have trace : (scheduleLog T N k).1.state = (Heads.run T N k).1.state.1 := by
    rw [← erase,erasure,forget_state]
  obtain ⟨tests,len,_,_⟩ := scheduleLog_terminal h good big trace
  obtain ⟨row,col⟩ := scheduleLog_sides h good big trace
  have probes : (Heads.run T N k).2 ≤ 3*(2*n)*r := (congrArg Prod.snd erase).trans_le tests
  have sides : Online.budget n r (Heads.run T N k).1.state.1.2 ≤ 8*(n*r) :=
    (Nat.add_le_add (Nat.mul_le_mul_left (2*r) col) (Nat.mul_le_mul_left (4*n) row)).trans_eq
      (by ring)
  obtain ⟨out,w⟩ := Scope.charge ok size le rfl rfl probes len sides
  simp only [launch,Direct.run_eq,toll]
  rw [shape_eq T _ k q,load_eq]
  refine ⟨out,(Nat.add_le_add w (le_refl (entryFee s Z N))).trans ?_⟩
  change 2200000*(q+1)*(n*r)+entryFee s Z (2*n+r) ≤ _
  have := CostSets.scatterSet_le s
  have := CostSets.scatterSet_le Z
  have := Nat.le_mul_of_pos_right n hr
  have := Nat.zero_le (q*(n*r))
  unfold entryFee width
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  omega

end UMP.UnitSearch
