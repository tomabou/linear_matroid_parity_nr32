import UMP.WallForwardDirect

/-! # One common address space for the joint scan

After endpoints have been named, neither live bits nor physical parents
require dictionary operations. This adapter obtains the numerical edge
list by calling one shared wall dictionary. The table and edge encodings
are passed to the direct driver independently of this adapter. -/
namespace UMP.Shell.Chain.Probe.Front
open Finset
variable {K : Type} [DecidableEq K] [Hashable K] {m : ℕ}
    (key : Position m → K) (es : ℕ → List (K × K)) (g : Position m → ℕ)
    (p h l : ℕ)

def pool :=
  let a := encode ((positions m).map key)
  let code := Sweep.cells (a ∘ key)
  let buckets := Scatter.ids (Scatter.index g p h l) p h l
  drive code (fun i => (es i).map (Prod.map a a)) buckets p l

theorem in_pool (i : ℕ) (x y : Position m) :
    let a := encode ((positions m).map key)
    ((a ∘ key) y,(a ∘ key) x) ∈ (es i).map (Prod.map a a) ↔
      (key y,key x) ∈ es i := by
  intro a
  refine ⟨?_,fun e => List.mem_map.mpr ⟨_,e,rfl⟩⟩
  intro r
  obtain ⟨⟨v,w⟩,memb,e⟩ := List.mem_map.mp r
  have inj (z : Position m) (u) : a (key z) = a u ↔ key z = u :=
    encode_inj _ _ _ (List.mem_map.mpr ⟨_,Sweep.allPositions z,rfl⟩)
  have ey := (inj y v).mp (congrArg Prod.fst e.symm)
  have ex := (inj x w).mp (congrArg Prod.snd e.symm)
  rwa [ey,ex]

theorem pool_tape :
    (pool key es g p h l).tape = (full key es g p h l).1 := by
  dsimp only [pool,full]
  rw [Sweep.cells_eq]
  exact drive_tape _ _ _ _ _ _ (in_pool key es) _

theorem pool_mask {i : ℕ} (hi : i < l) :
    let ids := Scatter.ids (Scatter.index g p h l) p h l
    (pool key es g p h l).masks[i]? =
      some (signal key (es i) ((walk key es ids p i).1.now.map Prod.fst)).1 := by
  dsimp only [pool]
  rw [Sweep.cells_eq]
  exact drive_flag _ _ _ _ _ _ (in_pool key es) _ _ hi

/-- Besides the direct driver, count directory inserts, address
lookups, physical keys cached, grade scatter, and the lookup of both
endpoints of each surviving directed edge. -/
def steps :=
  (pool key es g p h l).events + 4*(2*m+2) + (2*l+1) +
    2*(∑ i ∈ range l, (es i).length)

theorem pool_bound :
    steps key es g p h l ≤ 4 + 9*(2*m+2) + (2*(2*m+2)+5)*l +
      5*(∑ i ∈ range l, (es i).length) := by
  let a := encode ((positions m).map key)
  let ids := Scatter.ids (Scatter.index g p h l) p h l
  have q := drive_le (Sweep.cells (a ∘ key)) (fun i => (es i).map (Prod.map a a)) ids p l
  dsimp only at q
  have size : ((positions m).map key).length = 2*m+2 := by
    simp [positions];omega
  simp only [List.length_map (Prod.map a a),size] at q
  have sum := widths g p h l
  dsimp only [steps,pool]
  dsimp only [a,ids] at q
  rw [show (2*(2*m+2)+5)*l = (2*((2*m+2)+1)+1)*l + 2*l by ring]
  omega

end UMP.Shell.Chain.Probe.Front
