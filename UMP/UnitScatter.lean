import UMP.UnitGraphs

/-!
# Resolving the ordered sparse writes by two directories

A repeated destination name has the same numerical value at a fixed
source. It is therefore enough to find its first physical vertex and
test that coefficient. There is no scan for each requested address.
-/
namespace UMP.UnitWall
open HI.PhaseLink.Reduced.Static.Stream.Bands
variable {F X Y K L : Type} [Zero F] [DecidableEq F] [DecidableEq K] [DecidableEq L]
    {m v : ℕ}

def sink (dst : K → Option (Fin v)) (val : Fin v → F) (k : K) :=
  (dst k).filter fun a => decide (val a ≠ 0)

def scatterWrites (src : Fin m → K) (dst : Fin v → K) (val : Fin m → Fin v → F) (addr : X → K × K)
    (es : List X) :=
  let r := indexed src (List.finRange m)
  let c := indexed dst (List.finRange v)
  let find := fun e =>
    let z := addr e
    (r z.1).bind fun i => (sink c (val i) z.2).map fun a => (⟨a,i.val,val i a⟩ : Store v F)
  es.filterMap find

@[macro_inline] def scatter (src : Fin m → K) (dst : Fin v → K) (val : Fin m → Fin v → F) (addr : X → K × K)
    (es : List X) :=
  Store.pack (scatterWrites src dst val addr es)

omit [DecidableEq K] [DecidableEq L] in
theorem filter_find (p : X → Bool) (val : X → F)
    (eq : ∀ x y, p x → p y → val x = val y) (l : List X) :
    (l.find? p).filter (fun a => decide (val a ≠ 0)) =
      l.find? (fun a => p a && decide (val a ≠ 0)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.find?_cons,List.find?_cons]
    by_cases hx : p x = true
    · by_cases he : val x = 0
      · have none : l.find? (fun a => p a && decide (val a ≠ 0)) = none := by
          refine List.find?_eq_none.mpr fun a _ e => ?_
          obtain ⟨ha,ne⟩ := Bool.and_eq_true_iff.mp e
          exact (of_decide_eq_true ne) ((eq a x ha hx).trans he)
        rw [none]; simp [hx,he,Option.filter]
      simp [hx,he,Option.filter]
    have off := Bool.eq_false_iff.mpr hx
    simp only [off,Bool.false_and,ih]

theorem scatter_eq {src : Fin m → K} {dst : Fin v → K} {val : Fin m → Fin v → F}
    {addr : X → K × K} {es : List X} {g : X → Y}
    {r : Fin m → L} {c : Fin v → L} {a : Y → L × L}
    (rows : ∀ e ∈ es, ∀ x, src x = (addr e).1 ↔ r x = (a (g e)).1)
    (cols : ∀ e ∈ es, ∀ x, dst x = (addr e).2 ↔ c x = (a (g e)).2)
    (coherent : ∀ i x y, c x = c y → val i x = val i y) :
    scatter src dst val addr es =
      HI.PhaseLink.Reduced.Static.Stream.Bands.scatter r c val a (es.map g) := by
  simp only [scatter,scatterWrites,HI.PhaseLink.Reduced.Static.Stream.Bands.scatter,List.filterMap_map]
  apply congrArg
  apply List.filterMap_congr
  intro e me
  have re : indexed src (List.finRange m) (addr e).1 =
      (List.finRange m).find? (fun x => decide (r x = (a (g e)).1)) :=
    indexed_semantic _ _ _ fun x _ => (rows e me x).trans decide_eq_true_iff.symm
  have ce : indexed dst (List.finRange v) (addr e).2 =
      (List.finRange v).find? (fun x => decide (c x = (a (g e)).2)) :=
    indexed_semantic _ _ _ fun x _ => (cols e me x).trans decide_eq_true_iff.symm
  simp only [Function.comp_apply,resolve,re,sink,ce]
  congr 1
  funext i
  have ct (x y : Fin v) (hx : decide (c x = (a (g e)).2) = true)
      (hy : decide (c y = (a (g e)).2) = true) : val i x = val i y :=
    coherent i x y ((of_decide_eq_true hx).trans (of_decide_eq_true hy).symm)
  simp only [filter_find _ _ ct]
  apply congrArg
  apply List.find?_congr
  intro z _; simp

end UMP.UnitWall
