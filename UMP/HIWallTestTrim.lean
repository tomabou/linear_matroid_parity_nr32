import UMP.HIWallTestReplace
import UMP.HIReducedColumnTransfer

/-! # Moving the top mask onto the external probe

Only strict descendants are contracted. The entrance test of the
current wall stays on the original physical coordinates of the probe.
-/
namespace UMP.HI.PhaseLink.Reduced.Named

open UMP.Shell.Contact UMP.Shell.Border Finset Matrix

variable {V F : Type} [DecidableEq V] [Field F] {U T : Finset V} {base : V → Bool}
    {g : Gate V} {l : List (Gate V)} {A : V → V → F} {sh : V → Bool}

def proper (g : Gate V) (l : List (Gate V)) :=
  l.filter (fun q => decide (q.H ⊆ g.H ∧ q.H ≠ g.H))

theorem mem_proper {q : Gate V} : q ∈ proper g l ↔ q ∈ l ∧ q.H ⊆ g.H ∧ q.H ≠ g.H := by
  simp [proper]

theorem below_proper {q : Gate V} (sub : q.H ⊆ g.H) (ne : q.H ≠ g.H) (l : List (Gate V)) :
    Cuts.below q (proper g l) = Cuts.below q l := by
  have eq (a : Gate V) : ((a.H ⊆ g.H ∧ a.H ≠ g.H) ∧ a.H ⊆ q.H) ↔ a.H ⊆ q.H :=
    ⟨And.right,fun m => ⟨⟨m.trans sub,fun e =>
      ne (Subset.antisymm sub (e ▸ m))⟩,m⟩⟩
  simp only [Cuts.below,proper,List.filter_filter]
  congr 1
  funext a
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact and_comm.trans (eq a)

theorem split_probe (self : g ∈ l) (same : ∀ q ∈ l, q.H = g.H → q = g) :
    read U base g (Cuts.below g l) A sh =
      read U base g (proper g l) A (fun x => g.eligible x && sh x) := by
  classical
  have part {q} (m : q ∈ Cuts.below g l) : q ∈ proper g l ∨ q = g := by
    obtain ⟨mem,sub⟩ := Cuts.mem_below.mp m
    by_cases e : q.H = g.H
    · exact Or.inr (same q mem e)
    · exact Or.inl (mem_proper.mpr ⟨mem,sub,e⟩)
  have inc {q} (m : q ∈ proper g l) : q ∈ Cuts.below g l := by
    obtain ⟨mem,sub,_⟩ := mem_proper.mp m
    exact Cuts.mem_below.mpr ⟨mem,sub⟩
  by_cases bal : balance U base g
  case neg => simp [read,bal]
  have b : (∀ q ∈ Cuts.below g l, balance U base q) ↔
      ∀ q ∈ proper g l, balance U base q :=
    ⟨fun ok q m => ok q (inc m),fun ok q m => (part m).elim (ok q) (fun e => e.symm ▸ bal)⟩
  have neutral (x y : V) (mx : x ∈ g.H) (my : y ∈ g.H) :
      Gate.mask (Cuts.below g l) id id (Matrix.of A) x y =
        Gate.mask (proper g l) id id (Matrix.of A) x y := by
    have gg : g.permit x y := by cases d : g.b <;> simp [Gate.permit,Gate.direct,d,mx,my]
    have eq : (∀ q ∈ Cuts.below g l, q.permit x y) ↔ (∀ q ∈ proper g l, q.permit x y) :=
      ⟨fun ok q m => ok q (inc m),fun ok q m =>
        (part m).elim (ok q) (fun e => e.symm ▸ gg)⟩
    simp only [Gate.mask,of_apply,id_eq,eq]
    split_ifs <;> rfl
  have big (i) : large U base g bal i ∈ g.H :=
    (mem_inter.mp (mem_filter.mp (idx U base g bal i).property).1).2
  have mat : rect U base g (Cuts.below g l) A bal = rect U base g (proper g l) A bal := by
    ext i k
    have small : k.val ∈ g.H := (mem_inter.mp (mem_filter.mp k.property).1).2
    simp only [rect,of_apply,neutral _ _ (big i) small,neutral _ _ small (big i)]
  have flags : keep U base g (Cuts.below g l) sh bal =
      keep U base g (proper g l) (fun x => g.eligible x && sh x) bal := by
    funext i
    apply Bool.eq_iff_iff.mpr
    have m : g ∈ Cuts.below g l := Cuts.mem_below.mpr ⟨self,Subset.rfl⟩
    simp only [keep,Bool.and_eq_true,Cuts.mark_true]
    constructor
    · rintro ⟨p,hx⟩
      exact ⟨fun q mq => p q (inc mq),(p g m (big i)).2,hx⟩
    · rintro ⟨p,e,hx⟩
      refine ⟨fun q mq hq => ?_,hx⟩
      rcases part mq with v|rfl
      · exact p q v hq
      · exact ⟨rfl,e⟩
  simp only [read,b,dite_eq_left bal,mat,flags]

/-- An auxiliary value indexed by explicit finite sets, to transport
equalities of named subsets without fixing any compatible permutations. -/
private noncomputable def sides (D C : Finset V) (b : Bool) (m : List (Gate V))
    (B : V → V → F) (showAt : V → Bool) (h : D.card = C.card + 1) :=
  let e : Option ↥C ≃ ↥D := Fintype.equivOfCardEq (by
    rw [Fintype.card_option,Fintype.card_coe,Fintype.card_coe,h])
  let T := Gate.mask m id id (Matrix.of B)
  scatter (Matrix.of fun i k => if b then T (e i).val (k : ↥C).val else -T k.val (e i).val)
    (fun i => Cuts.mark m b (e i).val && showAt (e i).val)
    (fun i => tag b (e i).val)

theorem read_local (agree : ∀ z ∈ g.H, z ∈ U ↔ z ∈ T) (sub : ∀ q ∈ l, q.H ⊆ g.H) :
    read U base g l A sh = read T base g l A sh := by
  classical
  have sets (K : Finset V) (sk : K ⊆ g.H) (b : Bool) :
      inside U K base b = inside T K base b := by
    have eq : U ∩ K = T ∩ K := by
      ext z
      simp only [mem_inter]
      exact and_congr_left fun m => agree z (sk m)
    rw [inside,inside,eq]
  have bal (q : Gate V) (s : q.H ⊆ g.H) : balance U base q ↔ balance T base q := by
    rw [balance,balance,sets _ s,sets _ s]
  have all : (∀ q ∈ l, balance U base q) ↔ ∀ q ∈ l, balance T base q :=
    forall_congr' fun q => forall_congr' fun m => bal q (sub q m)
  by_cases a : ∀ q ∈ l, balance U base q
  case neg => simp [read,a,mt all.mpr a]
  by_cases b : balance U base g
  case neg => simp [read,b,mt (bal g (Subset.refl _)).mpr b]
  have c := (bal g (Subset.refl _)).mp b
  simp only [read,ite_eq_left a,ite_eq_left (all.mp a),dite_eq_left b,dite_eq_left c]
  change sides (inside U g.H base g.b) (inside U g.H base (!g.b)) g.b l A sh b =
    sides (inside T g.H base g.b) (inside T g.H base (!g.b)) g.b l A sh c
  generalize_proofs h k
  congr 1 <;> apply sets _ (Subset.refl _)

end UMP.HI.PhaseLink.Reduced.Named
