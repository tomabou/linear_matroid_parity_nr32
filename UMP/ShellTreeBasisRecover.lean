import UMP.ShellTreeBasisLayer

/-!
# Realizing a fixed sparse traversal by actual lower supports

First run the local rules on a compact frame. Its rows may be arbitrary
linear combinations. For recovery, one nonzero linear test per output
suffices. Neither the retained edges, their order nor which edges are
two-row seeds need to be recomputed.
-/
namespace UMP.Shell.TreeBasis

open UMP.Restore UMP.Shell.Beta

variable {K I X Y : Type} [Field K] {a : I → X → K} {b : I → Y → K}
    {t : I → Bool} {es : List (I × I)} {q : I → Prop} {l : List (Pick I X)}
    {i j : I}

/-- Exactly the information needed by the traversal. -/
structure Same (a : I → X → K) (b : I → Y → K) : Prop where
  live : ∀ i, Live a i → Live b i
  ratio : ∀ i j z, Balanced a z i j ↔ Balanced b z i j

/-- Once a pivot is fixed, a bad ratio is itself a linear test. -/
theorem minor_row {x : X} :
    (∀ y, minor (a i) (a j) x y = 0) ↔ Balanced a (fun k => a k x) i j := by
  simp only [Balanced,minor,sub_eq_zero]
  exact ⟨fun h y => (h y).symm.trans (mul_comm _ _),fun h y => (mul_comm _ _).trans (h y).symm⟩


theorem all_minor {x : X} (hx : a i x ≠ 0) (h : ∀ y, minor (a i) (a j) x y = 0) :
    ∀ z w, minor (a i) (a j) z w = 0 := by
  intro z w
  apply sub_eq_zero.mpr
  apply mul_left_cancel₀ hx
  calc
    _ = a i z * (a i x * a j w) := by ring
    _ = a i z * (a i w * a j x) := by rw [sub_eq_zero.mp (h w)]
    _ = a i w * (a i z * a j x) := by ring
    _ = _ := by rw [← sub_eq_zero.mp (h z)]; ring

theorem Same.minors (s : Same a b) :
    (∀ z w, minor (a i) (a j) z w = 0) ↔ (∀ z w, minor (b i) (b j) z w = 0) := by
  constructor
  · intro h y
    apply minor_row.mpr
    apply (s.ratio i j _).mp
    intro x
    exact (mul_comm _ _).trans (((s.ratio i j _).mp (minor_row.mp (h x)) y).symm.trans (mul_comm _ _))
  · intro h x
    apply minor_row.mpr
    apply (s.ratio i j _).mpr
    intro y
    exact (mul_comm _ _).trans (((s.ratio i j _).mpr (minor_row.mp (h y)) x).symm.trans (mul_comm _ _))

/-- Fix *any* real nonzero pivot. If the old edge was a seed, a single
ratio test finds a second real row which retains its nonsingularity. -/
theorem Same.seed (s : Same a b) {x y : X} (det : minor (a i) (a j) x y ≠ 0)
    {w : Y} (hw : b i w ≠ 0) : ∃ u, minor (b i) (b j) u w ≠ 0 := by
  rcases test_or_seed (j := j) hw with h|⟨u,_,hu⟩
  · exact (det (s.minors.mpr (all_minor hw h) x y)).elim
  · exact ⟨u,hu⟩

def edges (l : List (Pick I X)) := l.map (fun p => (p.src,p.dst))

theorem Fresh.remap {m : List (Pick I Y)} (h : Fresh l i) (same : edges m = edges l) :
    Fresh m i := by
  intro p hp
  have mem : (p.src,p.dst) ∈ edges l := same ▸
    (show (p.src,p.dst) ∈ edges m from List.mem_map_of_mem hp)
  obtain ⟨r,hr,e⟩ := List.mem_map.mp mem
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  rw [← e₁,← e₂]
  exact h r hr

def request (b : I → Y → K) (i : I) : Option (I × Y) → Y → K
  | none => b i
  | some (j,w) => fun y => minor (b i) (b j) y w

/-- The oracle is required to return a witness only on a positive test.
Each request is a single entry form or a linear combination of two. -/
def Reports (b : I → Y → K) (ask : I → Option (I × Y) → Option Y) :=
  ∀ i k, (∃ y, request b i k y ≠ 0) →
    ∃ y, ask i k = some y ∧ request b i k y ≠ 0

variable [DecidableEq I] {ask : I → Option (I × Y) → Option Y}

/-- In a valid reverse traversal a repeated destination is precisely
the second row of a seed, immediately adjacent to its first row. -/
def key (j : I) : List (Pick I Y) → Option (I × Y)
  | [] => none
  | p::_ => if p.dst = j then some (j,p.row) else none

theorem Fresh.key_none {m : List (Pick I Y)} (h : Fresh m j) : key j m = none := by
  cases m with
  | nil => rfl
  | cons p m => exact ite_eq_right (h p List.mem_cons_self).2

/-- One actual lookup per retained direction. An unsuccessful lookup aborts. -/
def replay (ask : I → Option (I × Y) → Option Y) :
    List (Pick I X) → Option (List (Pick I Y))
  | [] => some []
  | p::l => (replay ask l).bind fun m =>
      (ask p.src (key p.dst m)).map fun w => ⟨p.src,p.dst,w⟩::m

theorem replay_mem {m : List (Pick I Y)} (run : replay ask l = some m)
    {bank : List Y} (stored : ∀ i k y, ask i k = some y → y ∈ bank) :
    ∀ p ∈ m, p.row ∈ bank := by
  induction l generalizing m with
  | nil =>
    simp [replay] at run
    subst m
    simp
  | cons p l ih =>
    rw [replay] at run
    cases e : replay ask l with
    | none => simp [e] at run
    | some r =>
      cases f : ask p.src (key p.dst r) with
      | none => simp [e,f] at run
      | some y =>
        simp [e,f] at run
        subst m
        intro u hu
        rcases List.mem_cons.mp hu with rfl|hu
        · exact stored _ _ _ f
        · exact ih e _ hu

theorem Build.replay (h : Build a t es l q) (s : Same a b) (ok : Reports b ask) :
    ∃ m, TreeBasis.replay ask l = some m ∧ Build b t es m q ∧ edges m = edges l := by
  induction h with
  | start => exact ⟨_,rfl,.start,rfl⟩
  | pass _ hi hj ih =>
    obtain ⟨m,run,bm,e⟩ := ih
    exact ⟨m,run,bm.pass hi hj,e⟩
  | @branch es l q i j x _ ne fresh hj hx test ih =>
    obtain ⟨m,run,bm,e⟩ := ih
    obtain ⟨w,hit,hw⟩ := ok i none (s.live i ⟨x,hx⟩)
    have valid := test.imp_right (fun h => s.minors.mp (all_minor hx h) w)
    refine ⟨_,?_,bm.branch ne (fresh.remap e) hj hw valid,congrArg (List.cons (i,j)) e⟩
    simp [TreeBasis.replay,run,(fresh.remap e).key_none,hit]
  | @seed es l q i j x y _ ne fi fj hi hj hy det ih =>
    obtain ⟨m,run,bm,e⟩ := ih
    obtain ⟨w,hit,hw⟩ := ok i none (s.live i ⟨y,hy⟩)
    obtain ⟨u,find,hu⟩ := ok i (some (j,w)) (s.seed det hw)
    refine ⟨_,?_,bm.seed ne (fi.remap e) (fj.remap e) hi hj hw hu,
      congrArg (List.cons (i,j)) (congrArg (List.cons (i,j)) e)⟩
    simp only [TreeBasis.replay,run,Option.bind_some,(fj.remap e).key_none,hit,Option.map_some]
    simp [key,find]

theorem Build.remap (h : Build a t es l q) (s : Same a b) :
    ∃ m, Build b t es m q ∧ edges m = edges l := by
  classical
  let ask : I → Option (I × Y) → Option Y := fun i k =>
    if e : ∃ y, request b i k y ≠ 0 then some e.choose else none
  have ok : Reports b ask := by
    intro i k e
    exact ⟨e.choose,by simp [ask,e],e.choose_spec⟩
  obtain ⟨m,_,bm,eq⟩ := h.replay s ok
  exact ⟨m,bm,eq⟩

end UMP.Shell.TreeBasis

namespace UMP.Shell.Phase

open UMP.Shell.TreeBasis
variable {K E X I R V U : Type} [Field K] [AddCommGroup X] [Module K X] [DecidableEq E]
    {L : Layer K E X I (V ⊕ U)} {z : Frame E X I (V ⊕ U) R}

theorem Fits.same (h : Fits L z) : Same (L.incoming z) (L.prefixRows z.fixed) := by
  constructor
  · intro i hi
    obtain ⟨s,hs,ne⟩ := (h.entry i).mp hi
    exact ⟨⟨s,hs⟩,ne⟩
  · intro i j v
    rw [← h.ratio]
    exact ⟨fun hh x => hh x.val x.property,fun hh s hs => hh ⟨s,hs⟩⟩

/-- For any already selected traversal, replace its numerical rows by true
lower supports. Even the sequence of edge references is unchanged. -/
theorem Fits.recover [DecidableEq I] (h : Fits L z) {t : I → Bool}
    {es : List (I × I)} {q : I → Prop} {l : List (Pick I R)}
    (selected : Build (L.incoming z) t es l q) :
    ∃ m : List (Pick I {S // L.lower.admits z.fixed S}),
      Build (L.prefixRows z.fixed) t es m q ∧ edges m = edges l ∧
      (∀ p ∈ m, L.lower.value p.row.val ≠ 0) ∧
      LinearIndependent K (out (L.prefixRows z.fixed) t m).get ∧
      Submodule.span K (Set.range (out (L.prefixRows z.fixed) t m).get) =
        Submodule.span K (Set.range (out (L.incoming z) t l).get) := by
  obtain ⟨m,bm,e⟩ := selected.remap h.same
  have zero : ∀ i, t i = false → axis K t i = 0 := fun i hi => by simp [axis,hi]
  refine ⟨m,bm,e,?_,bm.independent,?_⟩
  · intro p hp hz
    apply nonzero bm.independent p hp
    simp [ray,Layer.prefixRows,hz]
  · exact (bm.span _ zero).trans ((h.prefixSpan _ _).trans (selected.span _ zero).symm)

/-- One request is a linear test on the lower supply, even in the case
where it replaces the second row of a seed. -/
def Layer.rowTest (L : Layer K E X I (V ⊕ U)) (P : Finset E) (i : I) :
    Option (I × {S // L.lower.admits P S}) → (X →ₗ[K] K)
  | none => L.entry i
  | some (j,w) => L.prefixRows P j w • L.entry i - L.prefixRows P i w • L.entry j

theorem Layer.rowTest_eq (L : Layer K E X I (V ⊕ U)) (P : Finset E) (i : I)
    (k : Option (I × {S // L.lower.admits P S})) (y : {S // L.lower.admits P S}) :
    L.rowTest P i k (L.lower.value y.val) = request (L.prefixRows P) i k y := by
  cases k with
  | none => rfl
  | some k =>
    rcases k with ⟨j,w⟩
    simp [Layer.rowTest,request,Layer.prefixRows,Restore.minor]
    ring

variable [DecidableEq K]

/-- Reference implementation on an already stored lower basis.
The linear scan is not charged as one RAM instruction. -/
def Layer.lookup (L : Layer K E X I (V ⊕ U)) (P : Finset E)
    (bank : List {S // L.lower.admits P S}) (i : I)
    (k : Option (I × {S // L.lower.admits P S})) :=
  bank.find? (fun y => decide (request (L.prefixRows P) i k y ≠ 0))

theorem Layer.lookup_reports (L : Layer K E X I (V ⊕ U)) (P : Finset E)
    (bank : List {S // L.lower.admits P S})
    (valid : Exact K L.lower P (fun i => L.lower.value (bank.get i).val)) :
    Reports (L.prefixRows P) (L.lookup P bank) := by
  rintro i k ⟨y,hy⟩
  obtain ⟨r,hr⟩ := (valid (L.rowTest P i k)).mpr
    ⟨y.val,y.property,by rw [L.rowTest_eq]; exact hy⟩
  rw [L.rowTest_eq] at hr
  unfold lookup
  cases e : bank.find? (fun u => decide (request (L.prefixRows P) i k u ≠ 0)) with
  | none =>
    have z := List.find?_eq_none.mp e (bank.get r) (List.get_mem _ _)
    exact (z (decide_eq_true hr)).elim
  | some u => exact ⟨u,rfl,by simpa using (List.find?_some e)⟩

/-- Executing recovery with a list of actual lower supports known to be
exact never aborts. This requires no enumeration of other supports. -/
theorem Fits.recoverBank [DecidableEq I] (h : Fits L z) {t : I → Bool}
    {es : List (I × I)} {q : I → Prop} {l : List (Pick I R)}
    (selected : Build (L.incoming z) t es l q)
    (bank : List {S // L.lower.admits z.fixed S})
    (valid : Exact K L.lower z.fixed (fun i => L.lower.value (bank.get i).val)) :
    ∃ m, replay (L.lookup z.fixed bank) l = some m ∧ edges m = edges l ∧
      (∀ p ∈ m, p.row ∈ bank ∧ L.lower.value p.row.val ≠ 0) ∧
      LinearIndependent K (out (L.prefixRows z.fixed) t m).get ∧
      Submodule.span K (Set.range (out (L.prefixRows z.fixed) t m).get) =
        Submodule.span K (Set.range (out (L.incoming z) t l).get) := by
  obtain ⟨m,run,bm,e⟩ := selected.replay h.same (L.lookup_reports z.fixed bank valid)
  have zero : ∀ i, t i = false → axis K t i = 0 := fun i hi => by simp [axis,hi]
  refine ⟨m,run,e,?_,bm.independent,?_⟩
  · intro p hp
    refine ⟨replay_mem run (fun _ _ _ hit => List.mem_of_find?_eq_some hit) p hp,?_⟩
    intro hz
    apply nonzero bm.independent p hp
    simp [ray,Layer.prefixRows,hz]
  · exact (bm.span _ zero).trans ((h.prefixSpan _ _).trans (selected.span _ zero).symm)

end UMP.Shell.Phase
