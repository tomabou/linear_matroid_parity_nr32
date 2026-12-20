import UMP.WallTwinForest

/-!
# Collapsing successor columns

The quotient uses the whole numerical column, including its entries at
inactive rows. For directions we additionally require the visible image
to factor through the same quotient. A retained edge keeps its physical
preimage even if both endpoints have many copies.
-/
namespace UMP.Shell.TreeTransfer.Twins
open Beta TreeBasis UMP.Restore
variable {C U P Q T X W Y F : Type} [Field F]

def unpack (slot : U → C) (M : P → C → F) (i : P) (x : U) := M i (slot x)

theorem lift_push (G : U → U → Prop) (M : P → C → F) (owner : P → W) (slot : U → C) :
    Lift (Push slot G) M owner = Lift G (unpack slot M) owner := by
  funext i j
  apply propext
  constructor
  · rintro ⟨r,s,x,y,a,b,⟨u,v,e,rfl,rfl⟩,nz⟩
    exact ⟨r,s,u,v,a,b,e,nz⟩
  · rintro ⟨r,s,u,v,a,b,e,nz⟩
    exact ⟨r,s,slot u,slot v,a,b,⟨u,v,e,rfl,rfl⟩,nz⟩

theorem space_push {V : Type} [AddCommGroup V] [Module F V] (G : U → U → Prop)
    (a : C → X → F) (v : C → V) (slot : U → C) :
    space (Push slot G) a v = space G (a ∘ slot) (v ∘ slot) := by
  unfold space
  congr 1
  ext w
  constructor
  · rintro ⟨⟨i,j,k⟩,⟨x,y,h,hx,hy⟩,rfl⟩
    change slot x = i at hx
    change slot y = j at hy
    subst i j
    exact ⟨⟨x,y,k⟩,h,rfl⟩
  · rintro ⟨p,h,rfl⟩
    exact ⟨⟨slot p.src,slot p.dst,p.row⟩,⟨_,_,h,rfl,rfl⟩,rfl⟩

theorem push_symm {G : U → U → Prop} (slot : U → C) (symm : ∀ i j, G i j → G j i) :
    ∀ i j, Push slot G i j → Push slot G j i := by
  rintro _ _ ⟨x,y,e,rfl,rfl⟩
  exact ⟨y,x,symm x y e,rfl,rfl⟩

variable {M : P → C → F} {a : W → X → F} {owner : P → W} {slot : U → C}
  {g : Groups P Q} {b : Q → Y → F}

def coeff (M : P → C → F) (owner : P → W) (a : W → X → F)
    (x : C) (r : ActiveRows a owner) := M r.val x

theorem live_coeff (same : ∀ u, M (g.rep (g.key u)) = M u)
    (align : ∀ u, Live a (owner u) ↔ Live b (g.key u)) (x : C) :
    Live (coeff M owner a) x ↔ UMP.Connect.Live (restrict (M ∘ g.rep) id b) x := by
  constructor
  · rintro ⟨⟨u,lu⟩,m⟩
    refine ⟨⟨g.key u,(align u).mp lu⟩,?_⟩
    change M (g.rep (g.key u)) x ≠ 0
    rw [same]
    exact m
  · rintro ⟨⟨q,lq⟩,m⟩
    exact ⟨⟨g.rep q,(align _).mpr (by rw [g.exactKey]; exact lq)⟩,m⟩

variable [DecidableEq C] {l : List (Edge T U)} {G : U → U → Prop}

theorem published_preserves {c : C → X → F}
    (p : Preserves (c ∘ slot) (tree (pairs l)) G) :
    Preserves c (tree (published slot l)) (Push slot G) := by
  have eq : tree (published slot l) = fun i j => i ≠ j ∧ Push slot (tree (pairs l)) i j := by
    funext i j
    exact propext published_iff
  rw [eq]
  exact push_preserves (fun _ => Iff.rfl) p

theorem published_span {V : Type} [AddCommGroup V] [Module F V] {c : C → X → F}
    (p : Preserves (c ∘ slot) (tree (pairs l)) G)
    (symm : ∀ i j, G i j → G j i) (v : C → V) :
    space (tree (published slot l)) c v = space G (c ∘ slot) (v ∘ slot) :=
  ((published_preserves p).span (fun _ _ e => Or.symm e) (push_symm _ symm) v).trans
    (space_push G c v slot)

end UMP.Shell.TreeTransfer.Twins
