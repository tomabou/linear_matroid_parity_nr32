import UMP.WallPlanSparse

/-!
# Two forest passes using only vertex slots

For the pinned pass the first bit is the working set. The second
pass reads their disjunction. Each destination is marked as it is
discovered. The buckets are in the same order as the directed list.
Lists of outgoing arcs pushed on the stack can be linked in one step.
Each such list is pushed at most once across the two passes.
-/
namespace UMP.UnitPlanner
open Shell Shell.TreeBasis Shell.TreeBasis.Planner Shell.HubCut
variable {W X F : Type} [DecidableEq W] {D : W → List X} {es : List (W × W)}
    {ps : List (Pick W X)} {s : State W X} {z : Pick W X}

structure Store (W X : Type) where
  es : List (W × W)
  rows : List (Pick W X)
  fixed : W → Bool
  free : W → Bool

def project (s : State W X) : Store W X :=
  ⟨s.es,s.rows,fun u => decide (u ∈ s.q),fun u => decide (u ∈ s.u)⟩

def Store.test (r : Store W X) (first : Bool) (u : W) :=
  r.fixed u || (!first && r.free u)

def Store.step (r : Store W X) (first : Bool) (z : Pick W X) : Store W X :=
  let a := (z.src,z.dst)::r.es
  let b := z::r.rows
  if first then ⟨a,b,Function.update r.fixed z.dst true,r.free⟩
  else ⟨a,b,r.fixed,Function.update r.free z.dst true⟩

def Store.begin (r : Store W X) (w : W) : Store W X :=
  {r with free := Function.update r.free w true}

theorem bit (S : Finset W) (i : W) :
    Function.update (fun x => decide (x ∈ S)) i true =
      fun x => decide (x ∈ insert i S) := by
  funext x
  by_cases e : x = i <;> simp [e]

theorem test_eq (b : Bool) (w : W) :
    (project s).test b w = decide (w ∈ (if b then s.q else seen s)) := by
  cases b <;> simp [Store.test,project,seen]

theorem step_eq (b : Bool) : (project s).step b z = project ((if b then pin else visit) s z) := by
  cases b <;> simp [Store.step,project,pin,visit,bit]

theorem begin_eq (w : W) : (project s).begin w = project (root s w) := by
  simp [Store.begin,project,root,bit]; rfl

def index : List (Pick W X) → W → List (Pick W X)
  | [] => fun _ => []
  | p::l =>
    let r := index l
    Function.update r p.src (p :: r p.src)

theorem index_eq (ps : List (Pick W X)) (w : W) : index ps w = outgoing ps w := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases e : w = p.src
    · subst w; simp [index,ih,outgoing] at *
    · simp [index,e,Ne.symm e,ih,outgoing] at *

variable (idx : W → List (Pick W X))

def drain (b : Bool) : ℕ → Store W X → List (Pick W X) → Store W X × ℕ
  | 0,s,_ | _+1,s,[] => (s,0)
  | k+1,s,p::l =>
    let z := if s.test b p.dst then drain b k s l
      else drain b k (s.step b p) (idx p.dst ++ l)
    (z.1,z.2+1)

theorem drain_eq (b : Bool) (k : ℕ) (s : State W X) (l : List (Pick W X)) :
    drain idx b k (project s) l =
      Prod.map project id (fill idx (fun r => if b then r.q else seen r)
        (if b then pin else visit) k s l) := by
  induction k generalizing s l with
  | zero => rfl
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons p l =>
      rw [drain,fill,test_eq,step_eq]
      cases b <;> simp only [decide_eq_true_eq,ite_true,Bool.false_eq_true,ite_false] at ih ⊢ <;>
        split <;> rw [ih] <;> rfl

def complete (fuel : ℕ) : List (Pick W X) → Store W X → Store W X × ℕ
  | [],r => (r,0)
  | p::l,r =>
    if r.test false p.src then complete fuel l r
    else
      let a := drain idx false fuel (r.begin p.src) (idx p.src)
      let z := complete fuel l a.1
      (z.1,a.2+z.2)

theorem complete_eq (k : ℕ) (l : List (Pick W X)) (s : State W X) :
    complete idx k l (project s) = Prod.map project id (roots idx k l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih =>
    rw [complete,roots,test_eq]
    simp only [Bool.false_eq_true,ite_false,decide_eq_true_eq]
    split
    · exact ih _
    rw [begin_eq,drain_eq]
    simp only [Bool.false_eq_true,ite_false,Prod.map_fst,Prod.map_snd,id_eq,ih]
    rfl

def both (ps : List (Pick W X)) (r : Store W X) : Store W X × ℕ :=
  let adj := index ps
  let fuel := ps.length
  let left := drain adj true fuel r (ps.filter fun p => r.fixed p.src)
  let right := complete adj fuel ps left.1
  (right.1,left.2 + right.2)

variable [Hashable W] [LawfulHashable W]

theorem both_eq (ps : List (Pick W X)) (s : State W X) :
    let z := indexedPass ps s
    both ps (project s) = (project z.state,z.pinnedPops + z.freePops) := by
  have eq : (fun i => (buckets ps).getD i []) = index ps :=
    funext fun i => (buckets_spec _ _).trans (index_eq _ _).symm
  simp only [indexedPass,eq,passes,both,drain_eq,ite_true,Prod.map_fst,Prod.map_snd,
    complete_eq,id_eq]
  rfl

def sparseEdges (D : W → List X) (es : List (W × W)) :=
  both (arcs D es) ⟨[],[],fun _ => false,fun _ => false⟩

theorem sparseEdges_eq (D : W → List X) (es : List (W × W)) :
    let z := thin D es
    sparseEdges D es = (project z.state,z.pinnedPops + z.freePops) := by
  have e : project (start W X) = ⟨[],[],fun _ => false,fun _ => false⟩ := by
    simp [project,start]
  rw [sparseEdges,← e]
  exact both_eq _ _

end UMP.UnitPlanner
