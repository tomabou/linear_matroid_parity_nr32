import UMP.WallRearTape
import UMP.WallRecoverScan

/-! # Unthinned physical graph, including the central pair

Row identities are actual lower positions. An edge is a pair with a
continuation. The two coefficients are always taken from the same row.
-/
namespace UMP.Shell.Chain.Probe
open Matrix
variable {F E : Type} [Field F] [DecidableEq F] [AddCommGroup E] [Module F E]
    {m : ℕ} {M : Matrix (Position m) (Position m) F}
    {a : Position m → ℕ} {h p f b : ℕ} {v : Position m → E} {x y u : Position m} {z : E}

section
variable (M a h p f)
def rowsAt : List (Position m) :=
  let b := 2*h+1-f
  ((forward M a (indexed a) p (b-p)).now.map Prod.fst).filter
    fun r => decide (a r = b ∧ r ≠ test _)

def linksAt : List (Position m × Position m) :=
  let b := 2*h+1-f
  ((rear M a swap (indexed a) h (h-b)).map Prod.fst).filter
    fun e => decide (a e.1 = f ∧ a e.2 = f)
end

theorem rows_iff (pb : p ≤ 2*h+1-f) :
    u ∈ rowsAt M a h p f ↔
      Reach M a swap p (anchor _) (2*h+1-f) u ∧ a u = 2*h+1-f ∧ u ≠ test _ := by
  simp only [rowsAt,List.mem_filter,decide_eq_true_eq,forward_iff (indexed_mem a),
    Nat.add_sub_of_le pb]

theorem links_iff (tight : Complementary (2*h+1) a M)
    (high : h < f) (limit : f ≤ 2*h+1) :
    (x,y) ∈ linksAt M a h f ↔
      a x = f ∧ a y = f ∧ Tail M a swap h (2*h+1-f) x y := by
  simp only [linksAt,List.mem_filter,decide_eq_true_eq]
  have pass (gx : a x = f) (gy : a y = f) :=
    rear_spec (indexed_mem a) (sw := swap) (x := x) (y := y) tight
      (h-(2*h+1-f)) (2*h+1-f) (by omega) (by omega) (by omega)
  exact ⟨fun ⟨r,gx,gy⟩ => ⟨gx,gy,(pass gx gy).mp r⟩,
    fun ⟨gx,gy,r⟩ => ⟨(pass gx gy).mpr r,gx,gy⟩⟩

theorem high_iff (L : Layout a swap (anchor _) (test _) h p f)
    (tight : Complementary (2*h+1) a M) (high : h < f) :
    Recovered M a swap (anchor _) (test _) h p f v z ↔
      ∃ u ∈ rowsAt M a h p f, ∃ x y, (x,y) ∈ linksAt M a h f ∧
        direction M v u x y = z := by
  have cap := L.cap
  have ph := L.ph
  simp only [Recovered,ite_eq_right (not_le.mpr high),rows_iff
    (show p ≤ 2*h+1-f by omega),links_iff tight high (by omega)]
  constructor
  · rintro ⟨u,x,y,r,gu,ne,gx,gy,e,eq⟩
    exact ⟨u,⟨r,gu,ne⟩,x,y,⟨gx,gy,e⟩,eq⟩
  · rintro ⟨u,⟨r,gu,ne⟩,x,y,⟨gx,gy,e⟩,eq⟩
    exact ⟨u,x,y,r,gu,ne,gx,gy,e,eq⟩

omit [DecidableEq F] in
theorem Recovered.high_project {l : ℕ} {B : Matrix (Position l) (Position l) F}
    {g : Position l → ℕ} {w : Position l → E} (q : Fin l → Fin m)
    (sub : M.submatrix (choose q id) (choose q id) = B)
    (grades : a ∘ choose q id = g) (vec : ∀ i, v (choose q id i) = w i)
    (high : h < f) (path : Recovered B g swap (anchor _) (test _) h p f w z) :
    Recovered M a swap (anchor _) (test _) h p f v z := by
  simp only [Recovered,ite_eq_right (not_le.mpr high)] at path ⊢
  obtain ⟨r,i,j,pr,gr,ne,gi,gj,tail,eq⟩ := path
  refine ⟨_,_,_,Reach.project q sub grades pr,(congrFun grades r).trans gr,?_,
    (congrFun grades i).trans gi,(congrFun grades j).trans gj,
    Tail.project q sub grades tail,?_⟩
  · rcases r with k|k|(_|_) <;> simp [choose,test] at ne ⊢
  · subst B
    simpa only [direction,submatrix_apply,vec] using eq

theorem last_length (L : Layout a swap (anchor _) (test _) h p f)
    (mem : u ∈ rowsAt M a h p f) :
    let b := 2*h+1-f
    let r := forward M a (indexed a) p (b-p)
    u ∈ r.now.map Prod.fst ∧ (backtrack r.history u).length = b-p := by
  intro b r
  obtain ⟨m,gu,ne⟩ := List.mem_filter.mp mem |>.imp_right of_decide_eq_true
  refine ⟨m,?_⟩
  have t := L.probe
  have ph := L.ph
  have cap := L.cap
  have diff : p ≤ b := by dsimp [b]; omega
  cases e : b-p with
  | zero =>
    dsimp only [r]
    rw [e]
    rw [show u = anchor _ from by
      change u ∈ (forward M a (indexed a) p (b-p)).now.map Prod.fst at m
      simpa [e,forward] using m]
    rfl
  | succ n =>
    dsimp only [r] at m ⊢
    rw [e] at m ⊢
    obtain ⟨_,prev,_,_⟩ := parent_step (indexed_mem a) m
    have below : p+n < a (test _) := by dsimp [b] at e diff; omega
    have small := backtrack_length (indexed_mem a) L.anchor below prev
    have one : (slot u).length = 1 := by
      rcases u with i|i|(_|_)
      · rfl
      · rfl
      · change a (anchor _) = b at gu
        rw [L.anchor] at gu
        omega
      · exact (ne rfl).elim
    change (slot u ++ backtrack (forward M a (indexed a) p n).history
      (parent (forward M a (indexed a) p (n+1)).now u)).length = _
    rw [List.length_append,one,small,Nat.add_comm]

end UMP.Shell.Chain.Probe
