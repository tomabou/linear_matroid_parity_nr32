import UMP.ShellStaticTable

/-!
# Joining a true low prefix and a retained inner edge

The folded count proves disjointness by the levels of the direct
owners, even when different exits of an object use different real IDs.
A nonzero joined cofactor supplies both local matchings.
-/
namespace UMP.Shell.Fold
variable {D p : ℕ} {A B : Type*} {e g : Gate D A} {s l : List (Gate D A)}

theorem Matched.join_edge (pre : Matched [p] [e.t] l)
    (edge : Matched [e.u,g.u] [] s) :
    Matched [p] [D-g.t] (l ++ e :: g :: s) := by
  obtain ⟨m,hm⟩ := pre
  obtain ⟨n,hn⟩ := edge
  have hD := e.step.le.trans e.bound
  refine ⟨⟨e.t,by omega⟩ :: (m ++ n),?_⟩
  rw [List.flatMap_append,← List.append_assoc]
  apply (hm.append_right _).trans
  have eq : links D (m ++ n) = links D m ++ links D n := List.flatMap_append
  change (e.t :: (links D m ++ (D-e.t) :: e.u :: (D-g.t) :: g.u :: s.flatMap Gate.ends)).Perm
    ((D-g.t) :: e.t :: (D-e.t) :: links D (m ++ n))
  rw [eq]
  have mv : (links D m ++ e.u :: (D-g.t) :: g.u :: s.flatMap Gate.ends).Perm
      ((D-g.t) :: (links D m ++ links D n)) :=
    ((List.Perm.swap (D-g.t) e.u _).append_left _).trans
      (List.perm_middle.trans ((hn.append_left _).cons _))
  exact ((List.perm_middle.trans (mv.cons _)).cons _).trans
    (((List.Perm.swap (D-g.t) (D-e.t) _).cons _).trans (List.Perm.swap (D-g.t) e.t _))

theorem Matched.apart (pre : Matched [p] [e.t] l)
    (ceiling : ∀ i ∈ l, i.t + i.u ≤ D)
    (later : ∀ j ∈ g :: s, e.t ≤ j.t)
    (prefixIDs innerIDs : Gate D A → List B) (owner : B → ℕ)
    (outer : ∀ i ∈ l, ∀ b ∈ prefixIDs i, owner b = i.t)
    (inner : ∀ j ∈ e :: g :: s, ∀ b ∈ innerIDs j, owner b = j.t) :
    (l.flatMap prefixIDs).Disjoint ((e :: g :: s).flatMap innerIDs) := by
  intro b h k
  obtain ⟨i,hi,bi⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,bj⟩ := List.mem_flatMap.mp k
  have lt := i.step.trans_le (child_ceiling pre hi (ceiling i hi))
  have ge : e.t ≤ j.t := (List.mem_cons.mp hj).elim (fun eq => eq ▸ le_rfl) (later j)
  have := (outer i hi b bi).symm.trans (inner j hj b bj)
  omega

end UMP.Shell.Fold

namespace UMP.Shell.Static
open Fold Matrix Sum
variable {F V E I J : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup E] [Module F E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private theorem agree {M N : Matrix I I F} (r : I)
    (h : ∀ i j, i ≠ r → M i j = N i j) :
    Restore.slotCofactor M r = Restore.slotCofactor N r := by
  ext k
  change (M.updateRow r (Pi.single k 1)).det = (N.updateRow r (Pi.single k 1)).det
  congr 1
  ext i j
  by_cases he : i = r
  · simp [he]
  · simp [updateRow_apply,he,h i j he]

/-- Read the two named entries of the full signed cofactor. The absent
test column can contain arbitrary values in this padded representation. -/
def raw (r : I) (x y : E) (N : Matrix ((I ⊕ Unit) ⊕ J) ((I ⊕ Unit) ⊕ J) F) : E :=
  project J r x y (Restore.slotCofactor Nᵀ (inl (inr ())))

/-- Across a complementary interval, forbidden entries vanish without
any non-cancellation assumption. The arbitrary reverse contacts need not
be inspected. The outer rectangular part omits only the test column. -/
theorem raw_eq (M : Matrix I I F) (r : I) (embed : (I → F) →ₗ[F] V) (a b : V →ₗ[F] F)
    (x y : E) (N : Matrix ((I ⊕ Unit) ⊕ J) ((I ⊕ Unit) ⊕ J) F)
    (D j : ℕ) (out : I ⊕ Unit → ℕ) (inn : J → ℕ)
    (outer : ∀ i, out i < j ∨ D-j < out i) (inner : ∀ k, j ≤ inn k ∧ inn k ≤ D-j)
    (tight : ∀ i k, N (inl i) (inr k) ≠ 0 → out i + inn k = D)
    (old : ∀ i t, N (inl i) (inl (inl t)) =
      fork M r (Fold.probe embed a) (Fold.probe embed b) 0 0 i (inl t)) :
    raw r x y N = (N.submatrix inr inr).det • turn a b x y (embed (Restore.slotCofactor M r)) := by
  let P := N.submatrix inr inl
  let H := N.submatrix inr inr
  rw [← exposed_eq M r embed a b x y P H]
  apply congrArg (project J r x y)
  apply agree
  intro u v h
  rcases v with i|i
  · rcases u with (t|_)|t
    · exact old i t
    · exact False.elim (h rfl)
    · change N (inl i) (inr t) = (0 : F)
      by_contra hn
      have := outer i
      have := inner t
      have := tight i t hn
      omega
  · cases u <;> rfl

theorem split_nonzero (w : V) (a b : V →ₗ[F] F) (x y : E) (c : F)
    (nz : c • turn a b x y w ≠ 0) : c ≠ 0 ∧ w ≠ 0 := by
  constructor
  · intro h
    exact nz (by simp [h])
  · intro h
    exact nz (by simp [h])

variable {D p : ℕ} {A B : Type*} {e g : Gate D A} {s l : List (Gate D A)}

/-- A single nonzero signed result gives both matchings and their glued
matching. Inputs to the two pairing arguments are just level inventories
and constraints on the nonzero matrix entries. -/
theorem split_matching (M : Matrix I I F) (r : I) (embed : (I → F) →ₗ[F] V)
    (a b : V →ₗ[F] F) (x y : E) (H : Matrix J J F)
    (nz : H.det • turn a b x y (embed (Restore.slotCofactor M r)) ≠ 0)
    (L : List I) (nd : (r::L).Nodup) (full : ∀ i, i ∈ r::L)
    (row col : I → ℕ)
    (levels : ([p] ++ l.flatMap Gate.ends).Perm ((r::L).map col ++ L.map row))
    (tight : ∀ i j, i ≠ r → M i j ≠ 0 → col j + row i = D)
    (terminal : ∀ j, embed (Pi.single j 1) ≠ 0 → col j = e.t)
    (K : List J) (nk : K.Nodup) (all : ∀ i, i ∈ K)
    (u v : J → ℕ)
    (interior : (e.u :: g.u :: s.flatMap Gate.ends).Perm (K.map v ++ K.map u))
    (pair : ∀ i j, H i j ≠ 0 → v j + u i = D) :
    Matched [p] [e.t] l ∧ Matched [e.u,g.u] [] s ∧
      Matched [p] [D-g.t] (l ++ e :: g :: s) := by
  obtain ⟨det,live⟩ := split_nonzero _ _ _ _ _ _ nz
  have pre := slot_matched M r embed live L nd full row col levels tight terminal
  have edge := inner_matched (e := e) (g := g) H det K nk all u v interior pair
  exact ⟨pre,edge,Matched.join_edge (e := e) (g := g) pre edge⟩

theorem glued_real [DecidableEq B] (pre : Matched [p] [e.t] l)
    (edge : Matched [e.u,g.u] [] s)
    (ceiling : ∀ i ∈ l, i.t + i.u ≤ D)
    (later : ∀ j ∈ g :: s, e.t ≤ j.t)
    (ids : Gate D A → List B) (owner : B → ℕ)
    (width : ∀ i ∈ l ++ e :: g :: s, (ids i).length = i.u - i.t)
    (tag : ∀ i ∈ l ++ e :: g :: s, ∀ b ∈ ids i, owner b = i.t)
    (nf : (l.flatMap ids).Nodup) (ni : ((e :: g :: s).flatMap ids).Nodup) :
    let real := (l ++ e :: g :: s).flatMap ids
    real.Nodup ∧ p + real.toFinset.card = D - g.t := by
  intro real
  have sep := Matched.apart (e := e) pre ceiling later ids ids owner
    (fun i hi => tag i (List.mem_append_left _ hi))
    (fun j hj => tag j (List.mem_append_right _ hj))
  have nd : real.Nodup := by
    unfold real
    rw [List.flatMap_append]
    exact List.nodup_append.mpr ⟨nf,ni,fun _ h _ k e => sep h (e.symm ▸ k)⟩
  refine ⟨nd,?_⟩
  rw [List.toFinset_card_of_nodup nd]
  unfold real
  rw [List.length_flatMap,List.map_congr_left width]
  exact exposure (Matched.join_edge (e := e) (g := g) pre edge)

end UMP.Shell.Static
