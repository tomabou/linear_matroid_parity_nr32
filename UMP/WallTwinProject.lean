import UMP.WallTwinExpand

/-!
# Projection to owners after reconstructing the physical rows

Represent the published edges by their physical records, dropping only
self-loops. The full reference graph can still include loops.
-/
namespace UMP.Shell.TreeTransfer.Twins
open TreeBasis Beta
variable {P W X C F : Type}

def Push (owner : P → W) (G : P → P → Prop) (i j : W) : Prop :=
  ∃ u v, G u v ∧ owner u = i ∧ owner v = j

variable {owner : P → W} {G H : P → P → Prop}

theorem push_preserves [Field F] {a : W → X → F} {b : P → X → F}
    (agree : ∀ u, Live b u ↔ Live a (owner u))
    (p : Preserves b H G) :
    Preserves a (fun i j => i ≠ j ∧ Push owner H i j) (Push owner G) := by
  refine ⟨?_,?_,?_⟩
  · rintro i j ⟨_,u,v,h,rfl,rfl⟩
    exact ⟨u,v,p.sub _ _ h,rfl,rfl⟩
  · intro color kept
    have small : Keeps H b (color ∘ owner) := by
      intro u v h liveU liveV
      by_cases same : owner u = owner v
      · exact congrArg color same
      · exact kept _ _ ⟨same,u,v,h,rfl,rfl⟩ ((agree _).mp liveU) ((agree _).mp liveV)
    rintro _ _ ⟨u,v,h,rfl,rfl⟩ lu lv
    exact p.connected _ small u v h ((agree _).mpr lu) ((agree _).mpr lv)
  · rintro i dead ⟨j,⟨u,v,h,rfl,rfl⟩,live⟩
    obtain ⟨w,e,lw⟩ := p.marked u (mt (agree _).mp dead) ⟨v,h,(agree _).mpr live⟩
    have l := (agree w).mp lw
    exact ⟨_,⟨fun eq => dead (eq.symm ▸ l),u,w,e,rfl,rfl⟩,l⟩

theorem push_lift [Field F] (owner : P → W) (E : C → C → Prop) (M : P → C → F) :
    Push owner (Lift E M id) = Lift E M owner := by
  funext i j
  apply propext
  constructor
  · rintro ⟨u,v,⟨r,s,x,y,a,b,e,nz⟩,a',b'⟩
    exact ⟨r,s,x,y,(congrArg owner a).trans a',(congrArg owner b).trans b',e,nz⟩
  · rintro ⟨r,s,x,y,a,b,e,nz⟩
    exact ⟨r,s,⟨r,s,x,y,rfl,rfl,e,nz⟩,a,b⟩

variable [DecidableEq W]

def project (owner : P → W) (l : List (Edge C P)) :=
  l.filter fun e => decide (owner e.i ≠ owner e.j)

def published (owner : P → W) (l : List (Edge C P)) :=
  (project owner l).map fun e => (owner e.i,owner e.j)

theorem published_length (owner : P → W) (l : List (Edge C P)) :
    (published owner l).length ≤ l.length := by
  rw [published,List.length_map]
  exact List.length_filter_le _ _

theorem published_iff {l : List (Edge C P)} {i j : W} :
    tree (published owner l) i j ↔ i ≠ j ∧ Push owner (tree (pairs l)) i j := by
  have step (x y : W) : (x,y) ∈ published owner l ↔
      x ≠ y ∧ ∃ u v, (u,v) ∈ pairs l ∧ owner u = x ∧ owner v = y := by
    simp only [published,project,List.mem_map,List.mem_filter,decide_eq_true_eq,
      pairs,Prod.mk.injEq]
    constructor
    · rintro ⟨e,⟨h,ne⟩,rfl,rfl⟩
      exact ⟨ne,e.i,e.j,⟨e,h,rfl,rfl⟩,rfl,rfl⟩
    · rintro ⟨ne,u,v,⟨e,h,rfl,rfl⟩,rfl,rfl⟩
      exact ⟨e,⟨h,ne⟩,rfl,rfl⟩
  rw [tree,step,step]
  constructor
  · rintro (⟨ne,u,v,e,rfl,rfl⟩|⟨ne,u,v,e,rfl,rfl⟩)
    · exact ⟨ne,u,v,.inl e,rfl,rfl⟩
    · exact ⟨ne.symm,v,u,.inr e,rfl,rfl⟩
  · rintro ⟨ne,u,v,(e|e),rfl,rfl⟩
    · exact .inl ⟨ne,u,v,e,rfl,rfl⟩
    · exact .inr ⟨ne.symm,v,u,e,rfl,rfl⟩

theorem owner_preserves [Field F] {a : W → X → F} {l : List (Edge C P)}
    {E : C → C → Prop} {M : P → C → F}
    (p : Preserves (a ∘ owner) (tree (pairs l)) (Lift E M id)) (direct : List (W × W)) :
    Preserves a (tree (direct ++ published owner l)) (Plus (tree direct) E M owner) := by
  have ps := push_preserves (owner := owner) (a := a) (fun _ => Iff.rfl) p
  rw [push_lift] at ps
  have both (i j : W) :
      tree (direct ++ published owner l) i j ↔
      tree direct i j ∨ i ≠ j ∧ Push owner (tree (pairs l)) i j := by
    rw [← published_iff]
    simp only [tree,List.mem_append]
    tauto
  refine ⟨fun i j h => ((both i j).mp h).imp id (ps.sub i j),?_,?_⟩
  · intro color kept
    have k := ps.connected color (fun i j h => kept i j ((both _ _).mpr (.inr h)))
    rintro i j (h|h)
    · exact kept i j ((both _ _).mpr (.inl h))
    · exact k i j h
  · rintro i dead ⟨j,h,live⟩
    rcases h with e|e
    · exact ⟨j,(both _ _).mpr (.inl e),live⟩
    · obtain ⟨w,m,lw⟩ := ps.marked i dead ⟨j,e,live⟩
      exact ⟨w,(both _ _).mpr (.inr m),lw⟩

end UMP.Shell.TreeTransfer.Twins
