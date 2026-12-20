import UMP.UnitBoard

/-!
# Sparse numerical table from physical descriptors

A scatter writes only nonzero contacts. Repeated writes to a slot
agree. The numerical table is a lookup closure, so its construction
never iterates over a square set of physical positions.
-/
namespace UMP.UnitWall
open UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H C : Wall n r N}
open HI.Reverse.ExternalBuds
variable {B : Catalog n r N F} {prev : Cache n r N F}
variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {D : Bank n r N F} {l i : ℕ}
open Shell.Chain Shell.Chain.Probe
variable {m : ℕ}
open Stream
section
variable [DecidableEq F]

def kept (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) (es : List (Arc n r N)) :=
  es.filter (fun e => decide (value B D p e ≠ 0))


abbrev Cell (n r N : ℕ) (F : Type) := (Tag n r N × Tag n r N) × F

/-- Evaluate each descriptor exactly once before forming the directory.
A repeated lookup uses just the stored value, including on the upper
transfer and in the recovery menu. -/
def samples (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N) :
    List (Arc n r N) → List (Cell n r N F)
  | [] => []
  | e::es =>
    let v := value B D p e
    if v = 0 then samples B D p es else (ends e,v)::samples B D p es

theorem stored_eq (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N)
    (es : List (Arc n r N)) (k : Tag n r N × Tag n r N) :
    (indexed Prod.fst (samples B D p es) k).map Prod.snd =
      (indexed ends (kept B D p es) k).map (value B D p) := by
  simp only [indexed_eq,kept]
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : value B D p e = 0
    · simp [samples,h,ih]
    · by_cases z : ends e = k <;> simp [samples,h,z,ih]


@[macro_inline] def matrix (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N)
    (f : Fin m → Ticket n r N) (es : List (Arc n r N)) :
    Matrix (Position m) (Position m) F :=
  let lookup := indexed Prod.fst (samples B D p es)
  Matrix.of fun x y =>
    if x = Probe.test _ ∨ y = Probe.test _ then 0 else
      ((lookup (name f x,name f y)).map Prod.snd).getD 0
end

namespace Here
variable {x' y' : Join.PointAt s Z t j (B.atlas.set p) prev} {z : Tag n r N}
variable [DecidableEq F] {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (w : Here h t j (ds.map Step2.pivot) B D p prev)
include good big hit w

theorem addresses (nx : x' ≠ Probe.test _) (ny : y' ≠ Probe.test _)
    {e : Arc n r N} (me : e ∈ arcs B D p) :
    let H := B.atlas.set p
    let f := Stream.frame s Z t j H prev
    let a := unfoldArc s Z t j prev B D p e
    ends e = (name (read B D p _) x',name (read B D p _) y') ↔
      Bands.endpoints f a = (Join.cell s Z t j H prev 0 x',Join.cell s Z t j H prev 0 y') := by
  obtain ⟨e1,e2,eq,_⟩ := w.arc_spec me
  dsimp only
  rw [← eq,← w.cell nx,← w.cell ny]
  simp only [Prod.ext_iff,Prod.map_fst,Prod.map_snd,
    w.same h good big hit e1 (w.present x'),w.same h good big hit e2 (w.present y')]

theorem covered (nz : Join.ordinaryTable s Z t j (B.atlas.set p) (ds.map Step2.pivot)
    (Records.table s Z t j (B.atlas.set p) prev) x' y' ≠ 0) :
    ∃ e ∈ kept B D p (arcs B D p),
      ends e = (name (read B D p _) x',name (read B D p _) y') := by
  obtain ⟨nx,ny,m⟩ := (Join.ordinary_mem h good big hit w.cut w.ready _ _).mp nz
  simp only [Join.activeKeys,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq,
    ← w.arcs_eq] at m
  obtain ⟨_,⟨⟨e,me,rfl⟩,val⟩,eq⟩ := m
  refine ⟨e,List.mem_filter.mpr ⟨me,?_⟩,(w.addresses h good big hit nx ny me).mpr eq⟩
  exact decide_eq_true (by rw [(w.arc_spec me).2.2.2]; exact val)

theorem sound_value (nx : x' ≠ Probe.test _) (ny : y' ≠ Probe.test _)
    {e : Arc n r N} (m : e ∈ kept B D p (arcs B D p))
    (eq : ends e = (name (read B D p _) x',name (read B D p _) y')) :
    value B D p e = Join.ordinaryTable s Z t j (B.atlas.set p) (ds.map Step2.pivot)
      (Records.table s Z t j (B.atlas.set p) prev) x' y' := by
  obtain ⟨me,ne⟩ := List.mem_filter.mp m
  have a := (w.arc_spec me).2.2.2
  have mem : unfoldArc s Z t j prev B D p e ∈
      Bands.arcs (Stream.frame s Z t j (B.atlas.set p) prev) :=
    w.arcs_eq ▸ List.mem_map_of_mem me
  rw [Join.ordinaryTable_eq _ _ _ _ _ _ _ 0,a]
  exact (Join.arc_sound h good big hit w.cut w.ready nx ny mem
    ((w.addresses h good big hit nx ny me).mp eq) (a ▸ of_decide_eq_true ne)).symm

theorem matrix_eq :
    matrix B D p (read B D p _) (arcs B D p) =
      Join.ordinaryTable s Z t j (B.atlas.set p) (ds.map Step2.pivot)
        (Records.table s Z t j (B.atlas.set p) prev) := by
  ext x y
  have notest := (Join.ordinary_mem h good big hit w.cut w.ready x y).mp
  rw [matrix,Matrix.of_apply,stored_eq,indexed_eq]
  split
  · next e =>
    symm
    by_contra ne
    exact e.elim (notest ne).1 (notest ne).2.1
  · next e =>
    obtain ⟨nx,ny⟩ := not_or.mp e
    cases a : List.find? _ _ with
    | none =>
      symm
      by_contra ne
      obtain ⟨u,m,eq⟩ := w.covered h good big hit ne
      exact (List.find?_eq_none.mp a u m) (decide_eq_true eq)
    | some u =>
      have ok := List.find?_some a
      exact w.sound_value h good big hit nx ny (List.mem_of_find?_eq_some a)
        (of_decide_eq_true ok)

end Here
end UMP.UnitWall
