import UMP.UnitCellAct

/-! # The two HI callbacks with packed memory, including all misses -/
namespace UMP.UnitCost.ProbeCell
open UnitSearch UnitFirst HI HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open Sparse
set_option synthInstance.maxSize 4096
variable {F X V : Type} [Field F] [DecidableEq F] {r n N : ℕ}
    {s : Selection n} {Z : Finset (Fin r)} (A : PairMatrix F r n)
open HI.Meter
variable {T : Stored.Packed F s Z} {m : Mem n r N F} {b : Buffers F} {u : Array Bool}

variable (p : UnitSearch.Input (Site n r N)) (k h i j : ℕ)

def lower (e : Encoded F) (l : Live n r N F) : Scored (Live n r N F) (Site n r N) :=
  match l.desk.queue.read k i,p.targets[j]? with
  | some x,some y =>
    let z := adjacent A e l.buf l.pos x y
    if (!l.desk.seen y && !l.desk.lit y) && z.1 then
      let second := adjacent A e l.buf l.pos x (p.conf.mate y)
      act A e l z.2 (.grow y (p.conf.mate y) second.2)
        (grow p.conf l.desk k x y second.1)
    else (.done l,z.2+30)
  | _,_ => (.done l,30)

def apart {V : Type} [DecidableEq V] (x y : V) := x != y
def rooted {V : Type} [DecidableEq V] (x y : Option V) := x == y

def upper (e : Encoded F) (l : Live n r N F) : Scored (Live n r N F) (Site n r N) :=
  match l.desk.queue.read h i,l.desk.queue.read (2*k+1-h) j with
  | some x,some y =>
    let z := adjacent A e l.buf l.pos x y
    if z.1 && (apart (l.desk.dir.name x) (l.desk.dir.name y)) then
      if rooted (l.desk.word x).root (l.desk.word y).root then
        let t := ascend l.desk.guide p.width x y [] []
        act A e l z.2 (.merge t.1) (shrinkAt l.desk p.conf k x y t.1 t.2)
      else (.hit l k x y,z.2+30)
    else (.done l,z.2+30)
  | _,_ => (.done l,30)

omit [DecidableEq F] in
theorem idle {l : Live n r N F} (atM : At T l m) {w : ℕ} (le : w ≤ 200) :
    Linked T l (.done l,w) (.done m,200) :=
  ⟨.done atM,le,Nat.le_add_right _ _⟩

theorem lower_sim : Sim T (lower A p k i j (encode s Z T)) (lowerCell p k i j) := by
  intro l m ok room
  cases ok with
  | @state _ b u rep init clear =>
    have atM : At T (layout m b u) m := .state rep init clear
    dsimp only [lower,lowerCell] at room ⊢
    cases hx : m.desk.queue.read k i with
    | none =>
      simp only [layout,hx]
      exact idle atM (by exact show 30 ≤ 200 by decide)
    | some x =>
      cases hy : p.targets[j]? with
      | none =>
        simp only [layout,hx]
        exact idle atM (by exact show 30 ≤ 200 by decide)
      | some y =>
        obtain ⟨eq,le⟩ := adjacent_spec A rep init x y
        obtain ⟨sec,pay⟩ := adjacent_spec A rep init x (p.conf.mate y)
        change _ = edge m.table x y at eq
        simp only [layout,hx,hy,eq] at room ⊢
        split
        · rename_i test
          erw [ite_eq_left test] at room
          rw [sec]
          exact act_spec A rep init clear
            (Request.forGrow A m.desk p.conf x y k clear _ _ pay) le room
        · exact idle atM (Nat.add_le_add_right le 30)

theorem upper_sim : Sim T (upper A p k h i j (encode s Z T)) (upperCell p k h i j) := by
  intro l m ok room
  cases ok with
  | @state _ b u rep init clear =>
    have atM : At T (layout m b u) m := .state rep init clear
    dsimp only [upper,upperCell] at room ⊢
    cases hx : m.desk.queue.read h i with
    | none =>
      simp only [layout,hx]
      exact idle atM (by exact show 30 ≤ 200 by decide)
    | some x =>
      cases hy : m.desk.queue.read (2*k+1-h) j with
      | none =>
        simp only [layout,hx,hy]
        exact idle atM (by exact show 30 ≤ 200 by decide)
      | some y =>
        obtain ⟨eq,le⟩ := adjacent_spec A rep init x y
        change _ = edge m.table x y at eq
        simp only [layout,hx,hy,eq] at room ⊢
        split
        · rename_i test
          erw [ite_eq_left test] at room ⊢
          by_cases sameRoot : rooted (m.desk.word x).root (m.desk.word y).root = true
          · erw [ite_eq_left sameRoot] at room
            erw [ite_eq_left sameRoot,ite_eq_left sameRoot]
            exact act_spec A rep init clear
              (Request.forJoint A m.desk p.conf x y k clear _ _) le room
          · erw [ite_eq_right sameRoot,ite_eq_right sameRoot]
            exact ⟨.hit atM,Nat.add_le_add_right le 30,Nat.le_add_right _ _⟩
        · rename_i miss
          erw [ite_eq_right miss]
          exact idle atM (Nat.add_le_add_right le 30)

end UMP.UnitCost.ProbeCell
