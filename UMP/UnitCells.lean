import UMP.UnitGuarded

/-! # Exact transitions, including inactive slots and cross-root hits -/
namespace UMP.UnitSearch.Scope
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.Meter HI.Model

variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
    {D : Scope V F} {m : Memory V F} {z z' : Ref V F} {x y : V} {k i j h : ℕ}

def Cell (D : Scope V F) (k : ℕ) (J : State V F → Prop) (m : Memory V F)
    (z : Ref V F) (f : Scored (Memory V F) V) (v : HI.Result (Ref V F) V) :=
  D.before v.state →
    Related D.rules (D.At k J) f.1 v ∧
      f.2 + D.funds m z ≤ D.funds f.1.state v.state + 400

variable {J : State V F → Prop}

theorem idle (rd : D.Match k m z) (j : J z.1.1) :
    D.Cell k J m z (.done m,200) (.done z) :=
  fun _ => ⟨.done ⟨rd,j⟩,by simp [HI.Result.state]; omega⟩

theorem progress (ok : D.Valid) (rd : D.Match k m z) {act : Act V}
    (e : Effect D m z z' k act) (j : J z'.1.1) :
    D.Cell k J m z (applyAct m act) (.done z') := by
  intro b
  obtain ⟨m',eq,h,price⟩ := e.perform rd ok b
  rw [eq]
  exact ⟨.done ⟨h,j⟩,price⟩

theorem ref_vl (p : D.c.Core z.1.1) : D.ref.vl z = z.1.1.vl.read := p.screen_vl
theorem ref_edge (p : D.c.Core z.1.1) : D.ref.edge z = HI.edge z.1.1.A := p.screen_edge

theorem lower (ok : D.Valid) (lim : k ≤ D.r)
    (hi : i < Fintype.card V) (hj : j < D.c.input.length) :
    Flow D.rules (D.At k (D.c.model.Growing D.P k i j))
      (D.At k (D.c.model.Growing D.P k i (j+1))) 0
      (lowerCell D.layout k i j) (single (D.ref.growOne k i j)) := by
  refine ⟨fun z => lower_prev z,?_⟩
  rintro m z ⟨rd,stage⟩
  change D.Cell k (D.c.model.Growing D.P k i (j+1)) m z (lowerCell _ _ _ _ m)
    (D.ref.growOne k i j z)
  have core := ok.inv.core _ stage.good
  have post := ok.inv.paths.updates.law.growOne_spec stage hi hj
  have inp : D.ref.input = fun j => D.c.input[j]? := rfl
  have un : D.ref.unseen z = fun y => !z.1.1.known y && !z.1.1.labeled y := rfl
  have mate : D.ref.mate = D.c.mate := rfl
  simp only [lowerCell,rd.fit.queue,Tape.read_eq,layout,List.getElem?_toArray,
    rd.fit.seen,rd.fit.lit,rd.actual,Model.growOne,ref_vl core,ref_edge core,inp,un,mate]
  simp only [Model.growOne,model,interface] at post
  cases hx : z.1.1.vl.read k i with
  | none =>
    simp only [hx] at post
    exact idle rd post
  | some x =>
    cases hy : D.c.input[j]? with
    | none =>
      simp only [hx,hy] at post
      exact idle rd post
    | some y =>
      simp only [hx,hy] at post
      dsimp only
      split
      · next pass =>
        obtain ⟨u,e⟩ := Bool.and_eq_true_iff.mp pass
        have q : UnitSearch.Growing D.c z.1.1 k x y :=
          ⟨chart stage.good,⟨i,hx⟩,⟨j,hy⟩,u,e⟩
        erw [ite_eq_left pass] at post
        exact progress ok rd (lower_effect ok lim rd q) post
      · next fail =>
        erw [ite_eq_right fail] at post
        exact idle rd post

theorem upper (ok : D.Valid) (lim : k ≤ D.r)
    (hk : k < h) (hh : h ≤ 2*k+1) (hi : i < Fintype.card V) (hj : j < Fintype.card V) :
    Flow D.rules (D.At k (D.c.model.Inspecting D.P k h i j))
      (D.At k (D.c.model.Inspecting D.P k h i (j+1))) 0
      (upperCell D.layout k h i j) (single (D.ref.inspectOne k h i j)) := by
  refine ⟨fun z => upper_prev z,?_⟩
  rintro m z ⟨rd,stage⟩
  change D.Cell k (D.c.model.Inspecting D.P k h i (j+1)) m z (upperCell _ _ _ _ _ m)
    (D.ref.inspectOne k h i j z)
  have core := ok.inv.core _ stage.good
  have post := ok.inv.paths.updates.law.inspectOne_spec stage hk hh hi hj
  have sep : D.ref.separate z = fun x y => z.1.1.block x != z.1.1.block y := rfl
  have same : D.ref.sameRoot z = fun x y =>
      (z.1.1.path x).head? == (z.1.1.path y).head? := rfl
  simp only [upperCell,rd.fit.queue,Tape.read_eq,rd.fit.names,rd.actual,
    Model.inspectOne,ref_vl core,ref_edge core,sep,same]
  simp only [Model.inspectOne,model,interface] at post
  cases hx : z.1.1.vl.read h i with
  | none =>
    simp only [hx] at post
    exact idle rd post
  | some x =>
    cases hy : z.1.1.vl.read (2*k+1-h) j with
    | none =>
      simp only [hx,hy] at post
      exact idle rd post
    | some y =>
      simp only [hx,hy] at post
      have lx : z.1.1.labeled x = true := (core.ord.slots _ _ _ hx).1
      have ly : z.1.1.labeled y = true := (core.ord.slots _ _ _ hy).1
      dsimp only
      rw [rd.fit.word _ lx,rd.fit.word _ ly]
      dsimp only [trail]
      split
      · next pass =>
        erw [ite_eq_left pass] at post
        split
        · next joint =>
          erw [ite_eq_left joint] at post
          erw [ite_eq_left joint]
          obtain ⟨u,e⟩ := Bool.and_eq_true_iff.mp pass
          have q : D.c.MergeScan z.1.1 k x y := ⟨h,i,j,
            ⟨⟨chart stage.good,stage.fits,stage.edge,stage.free⟩,stage.cursor⟩,hk,hh,hi,hj,hx,hy,u,e,joint⟩
          exact progress ok rd (upper_effect ok lim rd q) post
        · next apart =>
          erw [ite_eq_right apart]
          exact fun _ => ⟨.hit ⟨rd,stage.good,lx,ly⟩,by simp [HI.Result.state]; omega⟩
      · next fail =>
        erw [ite_eq_right fail] at post
        exact idle rd post

end UMP.UnitSearch.Scope
