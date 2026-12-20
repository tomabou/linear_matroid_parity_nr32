import UMP.WallFiberDirect
import UMP.WallFiberCached

/-! # Eliminating pair-key hashing in a compressed transfer

Direct slots are physical representatives. The scalar charge carried by
the result is the original logical score, so that the input to the next
stage is identical. The direct addressing work is bounded separately.
Only the initial lookup of a port in the candidate stream still uses
the port dictionaries of `hits`. -/
namespace UMP.Shell.Chain.Probe.Fiber
open UMP.HI.PhaseLink.Reduced.Static.Stream.Bands

variable {R C : Type} [DecidableEq R] [DecidableEq C] {p q : ℕ}

@[macro_inline] def ready (rs : List R) (r : R → Fin p) (c : C → Fin q) (xs : List (R × C)) :=
  let a := directRead r xs
  let ys := rs.flatMap fun x => (a x).map (fun y => (y,x))
  let b := Buckets.build (fun e : C × R => (c e.1).val) q ys
  let z := b.map fun l => squeeze (l.map Prod.snd)
  fun y => z[(c y).val]?.getD []

omit [DecidableEq C] in
theorem ready_eq (rs : List R) (r : R → Fin p) (c : C → Fin q) (xs : List (R × C)) :
    ready rs r c xs = ordered rs r c xs := by
  funext y
  let a := directRead r xs
  let ys := rs.flatMap fun x => (a x).map (fun y => (y,x))
  let b := Buckets.build (fun e : C × R => (c e.1).val) q ys
  change (b.map (fun l => squeeze (l.map Prod.snd)))[(c y).val]?.getD [] =
    squeeze ((b[(c y).val]?.getD []).map Prod.snd)
  rw [Array.getElem?_map]
  cases b[(c y).val]? <;> rfl

variable [Hashable R] [Hashable C] (rs : List R) (cs : List C)
    (r : R → Fin p) (c : C → Fin q) (raw : List (R × C))

def address :=
  let rows := ready cs c r (raw.map Prod.swap)
  let cols := ready rs r c raw
  let fresh := (rs.map fun y => (rows y).length).sum
  (rows,cols,fresh)

theorem address_eq (nr : rs.Nodup) (nc : cs.Nodup) (ar : ∀ y, y ∈ rs) (ac : ∀ x, x ∈ cs)
    (ir : Function.Injective r) (ic : Function.Injective c) :
    let z := address rs cs r c raw
    let ss := invert rs (unique raw)
    let tt := invert cs ss
    z.1 = read tt ∧ z.2.1 = read ss ∧ z.2.2 = (unique raw).length := by
  intro z ss tt
  have nd := unique_nodup raw
  have nc' : z.2.1 = read ss := by
    change ready rs r c raw = read (invert rs (unique raw))
    rw [ready_eq,ordered_eq rs nr r c ir ic]
    funext y
    rw [invert_read _ _ nd]
    simp only [unique_mem]
  have nr' : z.1 = read tt := by
    change ready cs c r (raw.map Prod.swap) = read (invert cs ss)
    rw [ready_eq,ordered_eq cs nc c r ic ir]
    funext y
    rw [invert_read _ _ (invert_nodup rs nr (unique raw) nd)]
    apply List.filter_congr
    intro x _
    apply decide_eq_decide.mpr
    rw [← read_mem (invert rs (unique raw)) x y,invert_read _ _ nd]
    simp [ar,unique_mem]
  have cost : z.2.2 = (unique raw).length := by
    change (rs.map (fun y => (z.1 y).length)).sum = _
    rw [nr',read_total rs nr ar tt]
    exact (invert_length cs nc ac ss).trans (invert_length rs nr ar (unique raw))
  exact ⟨nr',nc',cost⟩

variable {W F : Type} [Zero F] [DecidableEq F] [DecidableEq W] [Hashable W]
    (A : R → C → F) (row : R → W) (col : C → W) (flag vr : R → Bool)
    (vc : C → Bool) (es : List (W × W))

def buildDirect : Output R C :=
  let candidates := hits A row col flag vr vc rs cs es
  let z := address rs cs r c candidates
  ⟨z.1,z.2.1,3*(rs.length+cs.length)+6*es.length+candidates.length+7*z.2.2⟩

theorem buildDirect_eq (nr : rs.Nodup) (nc : cs.Nodup) (ar : ∀ y, y ∈ rs) (ac : ∀ x, x ∈ cs)
    (ir : Function.Injective r) (ic : Function.Injective c) :
    buildDirect rs cs r c A row col flag vr vc es = build A row col flag vr vc rs cs es := by
  let candidates := hits A row col flag vr vc rs cs es
  let ss := invert rs (unique candidates)
  let tt := invert cs ss
  obtain ⟨x,y,z⟩ := address_eq rs cs r c candidates nr nc ar ac ir ic
  unfold buildDirect
  change Output.mk _ _ _ = Output.mk (read tt) (read ss)
    (3*(rs.length+cs.length)+6*es.length+candidates.length+
      3*(unique candidates).length + 2*ss.length + 2*tt.length)
  change Output.mk (address rs cs r c candidates).1 (address rs cs r c candidates).2.1
    (3*(rs.length+cs.length)+6*es.length+candidates.length+
      7*(address rs cs r c candidates).2.2) = _
  rw [x,y,z,show tt.length = ss.length from invert_length cs nc ac ss,
    show ss.length = (unique candidates).length from invert_length rs nr ar _]
  congr 1
  omega

end UMP.Shell.Chain.Probe.Fiber
