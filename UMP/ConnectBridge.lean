import UMP.ConnectNames
import UMP.ShellBridge

/-!
# Constructing the component witness for the shell bridge

The component ID is a live fixed point of the computed labeling. A
hypothetical cut inside one ID extends by false to all other IDs.
Since the labeling respects every active contact, that extension
would also be a cut of the graph represented by the forest.
-/

namespace UMP.Connect
open UMP.Shell.Bridge

variable {U R K : Type} [Field K]

def Live (M : R → U → K) (x : U) := ∃ a, M a x ≠ 0

def active (E : U → U → Prop) (M : R → U → K) (x y : U) :=
  E x y ∧ Live M x ∧ Live M y

abbrev ID (M : R → U → K) (rep : U → U) :=
  {x : U // rep x = x ∧ Live M x}

def members (M : R → U → K) (rep : U → U) (b : ID M rep) : Set U :=
  {x | rep x = b.val ∧ Live M x}

variable {M : R → U → K} {E : U → U → Prop} {rep : U → U}

theorem Names.live_root (h : Names (active E M) rep) {x : U} (hx : Live M x) :
    Live M (rep x) :=
  Eq.mp (h.cut (Live M) (fun _ _ he => propext ⟨fun _ => he.2.2,fun _ => he.2.1⟩) x) hx

theorem Names.connected (h : Names (active E M) rep) (b : ID M rep) :
    UMP.Restore.CutConnected (fun i j : members M rep b => E i j) := by
  intro test htest
  by_contra hn
  have agree (x y : members M rep b) (he : E x y) : test x = test y :=
    by_contra fun hxy => hn ⟨x,y,he,hxy⟩
  let f : U → Prop := fun x => ∃ hx : x ∈ members M rep b, test ⟨x,hx⟩
  have same (i : members M rep b) : f i.val = test i :=
    propext ⟨fun ⟨_,hi⟩ => hi,fun hi => ⟨i.property,hi⟩⟩
  have stable (x y : U) (he : active E M x y) : f x = f y := by
    have hs := h.edge _ _ he
    apply propext
    constructor
    · rintro ⟨hx,hx'⟩
      have hy : y ∈ members M rep b := ⟨hs.symm.trans hx.1,he.2.2⟩
      exact ⟨hy,Eq.mp (agree ⟨x,hx⟩ ⟨y,hy⟩ he.1) hx'⟩
    · rintro ⟨hy,hy'⟩
      have hx : x ∈ members M rep b := ⟨hs.trans hy.1,he.2.1⟩
      exact ⟨hx,Eq.mpr (agree ⟨x,hx⟩ ⟨y,hy⟩ he.1) hy'⟩
  obtain ⟨i,j,hij⟩ := htest
  exact hij ((same i).symm.trans (((h.same _ _).mp
    (i.property.1.trans j.property.1.symm) f stable).trans (same j)))

def Names.parts (h : Names (active E M) rep) : Components E M (ID M rep) where
  part := members M rep
  hit _ _ hi := hi.2
  conn := h.connected
  cover x y he hx hy :=
    ⟨⟨rep x,h.root x,h.live_root hx⟩,⟨rfl,hx⟩,⟨(h.edge x y ⟨he,hx,hy⟩).symm,hy⟩⟩

variable {V W : Type} [DecidableEq V] [Fintype W]
variable {G : Graph V W} {s : Index V} {N : R → V ⊕ W → K}

def selected [Fintype R] [DecidableEq K] (N : R → V ⊕ W → K) (x : V ⊕ W) : Bool :=
  decide (∃ a, N a x ≠ 0)

variable [Fintype R] [DecidableEq K]

theorem active_names (h : Maintains (G.restrict (selected N)) s) :
    Names (active G.Adj N) (s.name (G.restrict (selected N))) := by
  have he : active G.Adj N = (G.restrict (selected N)).Adj := by
    funext x y
    simp [Graph.restrict_adj,selected,active,Live]
  rw [he]
  exact h.names

def parts (h : Maintains (G.restrict (selected N)) s) :
    Components G.Adj N (ID N (s.name (G.restrict (selected N)))) :=
  (active_names h).parts

variable [LinearOrder R]

theorem active_exact (h : Maintains (G.restrict (selected N)) s) {B : Type} (b : R → B) :
    Safe G.Adj N b ↔ ∀ c, HubSafe ((parts h).block c) b :=
  UMP.Shell.Bridge.active_exact (parts h) b

theorem inactive_exact (h : Maintains (G.restrict (selected N)) s) (u : V ⊕ W → K) :
    Hit G.Adj N u ↔ (parts h).flag u :=
  UMP.Shell.Bridge.inactive_exact (parts h) G.symmetric u

end UMP.Connect
