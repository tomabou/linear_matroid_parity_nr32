import Mathlib.Data.List.Perm.Basic

/-!
# Connectivity of finite edge records via cuts

Edges are stored with an orientation for identification. Connectivity
ignores orientation, loops and parallel copies. The executable label
function merges two classes per edge and names each class by a vertex.
The characterization by cuts is the one used by the shell bridge.
-/

namespace UMP.Connect
variable {V : Type}

abbrev Edge (V : Type) := V × V

def Quiet {B : Type} (L : List (Edge V)) (f : V → B) : Prop :=
  ∀ e ∈ L, f e.1 = f e.2

def Reach (L : List (Edge V)) (x y : V) : Prop :=
  ∀ f : V → Prop, Quiet L f → f x = f y

variable {L M : List (Edge V)} {e v : Edge V} {x y z : V}

theorem Reach.edge (h : e ∈ L) : Reach L e.1 e.2 := fun _ hf => hf e h

theorem Reach.refl (L : List (Edge V)) (x : V) : Reach L x x := fun _ _ => rfl

theorem Reach.symm (h : Reach L x y) : Reach L y x := fun f hf => (h f hf).symm

theorem Reach.trans (h : Reach L x y) (g : Reach L y z) : Reach L x z :=
  fun f hf => (h f hf).trans (g f hf)

theorem Reach.map {B : Type} (h : Reach L x y) {f : V → B} (hf : Quiet L f) :
    f x = f y := by
  have he := h (fun i => f x = f i) (fun e hm => congrArg (fun t => f x = t) (hf e hm))
  exact Eq.mp he rfl

theorem Reach.lift (h : Reach L x y) (hm : ∀ e ∈ L, Reach M e.1 e.2) : Reach M x y :=
  fun f hf => h f fun e he => hm e he f hf

theorem Reach.mono (h : Reach L x y) (hm : L ⊆ M) : Reach M x y :=
  h.lift fun _ he => Reach.edge (hm he)

theorem Reach.keep (h : Reach L x y) (e : Edge V) : Reach (e :: L) x y :=
  h.mono (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem Reach.reinsert (h : Reach (e::L) x y) (he : Reach M e.1 e.2) (hl : L ⊆ M) :
    Reach M x y := by
  apply h.lift
  intro v hv
  rcases List.mem_cons.mp hv with rfl | h'
  · exact he
  · exact Reach.edge (hl h')

theorem quiet_cons {B : Type} {f : V → B} :
    Quiet (e :: L) f ↔ f e.1 = f e.2 ∧ Quiet L f := by
  constructor
  · intro h
    exact ⟨h e (List.mem_cons_self ..),fun a ha => h a (List.mem_cons_of_mem _ ha)⟩
  · rintro ⟨he,hl⟩ a ha
    rcases List.mem_cons.mp ha with rfl|h
    · exact he
    · exact hl _ h

variable [DecidableEq V]

/-- Both labels are evaluated once before installing the next lookup function. -/
def link (f : V → V) (e : Edge V) : V → V :=
  let a := f e.1
  let b := f e.2
  fun x =>
    let c := f x
    if c = a then b else c

def label : List (Edge V) → V → V
  | [] => id
  | e :: L => link (label L) e

theorem quiet_label (L : List (Edge V)) : Quiet L (label L) := by
  induction L with
  | nil => intro _ h; contradiction
  | cons e L ih =>
    apply quiet_cons.mpr
    rw [label]
    refine ⟨?_,?_⟩
    · simp [link]
    · intro v hv
      simp only [link,ih v hv]

theorem reach_label (L : List (Edge V)) (x : V) : Reach L x (label L x) := by
  induction L generalizing x with
  | nil => exact Reach.refl _ _
  | cons e L ih =>
    dsimp only [label,link]
    split
    next h =>
      have hr := ih x
      rw [h] at hr
      have he : Reach (e::L) e.1 e.2 := Reach.edge (List.mem_cons_self ..)
      exact (((hr.trans (ih e.1).symm).keep e).trans he).trans ((ih e.2).keep e)
    next => exact (ih x).keep e

theorem reach_iff : Reach L x y ↔ label L x = label L y := by
  refine ⟨fun h => h.map (quiet_label _),?_⟩
  intro h
  have he := reach_label L x
  rw [h] at he
  exact he.trans (reach_label _ _).symm

omit [DecidableEq V] in
/-- One replacement reconnects the endpoints of the deleted edge. -/
theorem exchange (h : Reach (e::L) v.1 v.2) (hn : ¬ Reach L v.1 v.2) :
    Reach (v::L) e.1 e.2 := by
  classical
  simp only [reach_iff,label,link] at *
  split_ifs at * <;> grind

end UMP.Connect
