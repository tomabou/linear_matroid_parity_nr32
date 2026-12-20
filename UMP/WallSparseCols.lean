import UMP.WallSparseWrite
import UMP.WallBandsPrune
import UMP.WallPortUnique

/-! # Reached rows and sparse addressing in the actual wall table

Deduplication retains a physical row. Equal ports on the reached side
are interchangeable even for private and zero-vector ports.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Reverse.ExternalBuds
open Records Records.Plan Sum
open scoped symmDiff
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N : ℕ} {s P : UMP.Selection n}
    {Z : Finset (Fin r)} {t : State (Node n r N) F} {j : ℕ}
    {H C : Wall n r N} {prev : Cache n r N F} {ps : List (Frozen.Pivot (Node n r N))}
    {xs : List (Records.Pair n r N F)} {d : Plan n r N}
open Shell.Chain Shell.Chain.Probe
variable [Field F] [DecidableEq F]
variable {i k l : ℕ}
open Stream.Bands

omit [Field F] in
def portEq : DecidableEq (Records.Port n r N F) :=
  fun a b => decidable_of_iff (a.grade = b.grade ∧ a.wire = b.wire ∧ a.value = b.value)
    (by cases a; cases b; simp)

local instance : DecidableEq (Records.Port n r N F) := portEq
section
variable (s Z t j H prev ps i)

abbrev addressAt := portAt s Z t j H (table s Z t j H prev) (i+1)

def uniqueRows :=
  distinctBy (addressAt s Z t j H prev i) (frontRows s Z t j H prev ps (i+1))

def packedCols (es : List (Arc n r N F)) :=
  let rows := uniqueRows s Z t j H prev ps i
  let key := addressAt s Z t j H prev i
  let f := Stream.frame s Z t j H prev
  scatter (key ∘ rows.get) (key ∘ repPos s Z t j H prev i)
    (profile s Z t j H prev ps i ∘ rows.get) (Stream.Bands.endpoints f) es

theorem packed_weight (es : List (Arc n r N F)) :
    weight (packedCols s Z t j H prev ps i es) ≤ es.length :=
  scatter_weight _ _ _ _ _

theorem unique_sub :
    ∀ u ∈ uniqueRows s Z t j H prev ps i, u ∈ frontRows s Z t j H prev ps (i+1) :=
  (distinctBy_spec _ _).1

theorem row_injective :
    Function.Injective
      (addressAt s Z t j H prev i ∘ (uniqueRows s Z t j H prev ps i).get) := by
  let rows := uniqueRows s Z t j H prev ps i
  let a := addressAt s Z t j H prev i
  have nd : (rows.map a).Nodup := (distinctBy_spec _ _).2.1
  intro u v eq
  have ee : (rows.map a).get ⟨u.val,by rw [List.length_map]; exact u.isLt⟩ =
      (rows.map a).get ⟨v.val,by rw [List.length_map]; exact v.isLt⟩ := by
    simp only [List.get_eq_getElem,List.getElem_map]
    exact eq
  have e := congrArg Fin.val (nd.get_inj_iff.mp ee)
  exact Fin.ext e

end

theorem front_ne {u : PointAt s Z t j H prev}
    (m : u ∈ frontRows s Z t j H prev ps k) : u ≠ Probe.test _ :=
  (of_decide_eq_true (List.mem_filter.mp m).2).2

variable {A : PairMatrix F r n} {x y : Node n r N}
    {fuel : ℕ} {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
variable (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (cut : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
include h good bound hit cut valid

theorem unique_covers :
    ∀ u ∈ frontRows s Z t j H prev (ds.map Step2.pivot) (i+1),
      ∃ w ∈ uniqueRows s Z t j H prev (ds.map Step2.pivot) i,
        profile s Z t j H prev (ds.map Step2.pivot) i u =
        profile s Z t j H prev (ds.map Step2.pivot) i w := by
  intro u mu
  let ys := table s Z t j H prev
  let log := ds.map Step2.pivot
  obtain ⟨w,mw,eq⟩ := (distinctBy_spec (addressAt s Z t j H prev i) _).2.2 u mu
  refine ⟨w,mw,?_⟩
  have off := front_ne (unique_sub s Z t j H prev log i w mw)
  rcases pos_unique h good bound hit cut valid off (front_ne mu) eq with rfl|⟨same,na,_⟩
  · rfl
  have non : Visible.ofPos ys w ≠ .helper := by
    rcases w with a|a|(_|_)
    · exact Visible.label_ne_helper _
    · exact Visible.label_ne_helper _
    · exact (na rfl).elim
    · exact (off rfl).elim
  funext a
  let v := repPos s Z t j H prev i a
  have c := scheduleLog_contacts h good bound hit
  unfold profile
  rw [expanded_skew s Z t j H log ys (i+1) 0 u v,
    expanded_skew s Z t j H log ys (i+1) 0 w v,
    copy_col c cut (fun _ m => m) (i+1) 0 non same v]

end UMP.HI.PhaseLink.Reduced.Static.Join
