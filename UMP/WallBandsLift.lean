import UMP.WallHighGraph
import UMP.WallTwinThin

/-! # Physical tail graphs as iterated lifts

All intermediate grades use the same physical table, including its probe
grade. A minor is tested before projecting any position to its owner.
-/
namespace UMP.Shell.Chain.Probe.Sweep
open TreeBasis TreeTransfer TreeTransfer.Twins Beta

variable {F : Type} [Field F] {m : ℕ}
    {M : Matrix (Position m) (Position m) F} {a : Position m → ℕ} {h p f top : ℕ} {x y : Position m}

section
variable (M a h f)

def tails (x y : Position m) : Prop :=
  a x = f ∧ a y = f ∧ Tail M a swap h (2*h+1-f) x y

def center :=
  ((positions m).filter (fun x => decide (a x = h+1 ∧ a (swap x) = h+1))).map
    (fun x => (x,swap x))

def panel (x : Position m) :=
  if a x = f+1 ∧ a (swap x) = 2*h+1-f then M (swap x)
  else (0 : Position m → F)

end

theorem tails_symm (e : tails M a h f x y) : tails M a h f y x := by
  refine ⟨e.2.1,e.1,?_⟩
  have t : ∀ b i j, Tail M a swap h b i j → Tail M a swap h b j i := by
    intro b i j q
    cases q with
    | middle eq =>
      apply Tail.middle
      subst j
      rcases i with r|r|r <;> rfl
    | step lt g k nz t =>
      refine .step lt k g ?_ t
      change UMP.Restore.minor (M (swap j)) (M (swap i)) _ _ ≠ 0
      rw [UMP.Restore.minor_swap]
      exact neg_ne_zero.mpr nz
  exact t _ _ _ e.2.2

theorem center_iff : tree (center a h) x y ↔ tails M a h (h+1) x y := by
  have mid : 2*h+1-(h+1) = h := by omega
  have one (u v : Position m) (mem : (u,v) ∈ center a h) : tails M a h (h+1) u v := by
    obtain ⟨x,q,e⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨gx,gy⟩ := of_decide_eq_true (List.mem_filter.mp q).2
    exact ⟨gx,gy,mid.symm ▸ Tail.middle rfl⟩
  constructor
  · rintro (e|e)
    · exact one _ _ e
    · exact tails_symm (one _ _ e)
  · rintro ⟨gx,gy,t⟩
    rw [mid] at t
    cases t with
    | step lt => omega
    | middle eq =>
      subst y
      have mem : x ∈ positions m := by
        rcases x with i|i|(_|_) <;> simp [positions,anchor,test]
      exact .inl (List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨mem,decide_eq_true ⟨gx,gy⟩⟩,rfl⟩)

theorem advance_iff (tight : Complementary (2*h+1) a M)
    (high : h < f) (cap : f+1 ≤ 2*h+1) :
    tails M a h (f+1) = Lift (tails M a h f) (panel M a h f) id := by
  let b := 2*h+1-(f+1)
  have next : 2*h+1-f = b+1 := by dsimp [b]; omega
  have bh : b < h := by dsimp [b]; omega
  funext x y
  apply propext
  rw [lift_id]
  constructor
  · rintro ⟨gx,gy,t⟩
    generalize eq : 2*h+1-(f+1) = v at t
    cases t with
    | middle => omega
    | @step w _ _ u v _ sx sy nz more =>
      obtain ⟨_,gu,gv⟩ := minor_grades tight sx sy nz
      refine ⟨u,v,⟨by omega,by omega,?_⟩,?_⟩
      · rwa [show 2*h+1-f = (2*h+1-(f+1))+1 by omega,eq]
      · rw [panel,panel,ite_eq_left (show a x = f+1 ∧ a (swap x) = 2*h+1-f by omega),
          ite_eq_left (show a y = f+1 ∧ a (swap y) = 2*h+1-f by omega)]
        exact nz
  · rintro ⟨u,v,⟨_,_,more⟩,nz⟩
    rw [panel,panel] at nz
    split_ifs at nz with hx hy hy
    · rw [next] at more hx hy
      exact ⟨hx.1,hy.1,.step bh hx.2 hy.2 nz more⟩
    all_goals simp [UMP.Restore.minor] at nz

variable [DecidableEq F]

theorem edges_eq (tight : Complementary (2*h+1) a M)
    (high : h < f) (cap : f ≤ 2*h+1) :
    tree (linksAt M a h f) = tails M a h f := by
  funext x y
  apply propext
  rw [tree,links_iff tight high cap,links_iff tight high cap]
  exact or_iff_left_of_imp tails_symm

end UMP.Shell.Chain.Probe.Sweep
