import UMP.WallSparseList
import UMP.WallBandsStep

/-! # One possible coefficient write per oriented descriptor

Addresses need only be unique on the nonzero columns of each row.
No assumption of uniqueness or of nonzero values on the input tape.
-/
namespace UMP.HI.PhaseLink.Reduced.Static.Stream.Bands

variable {J F P : Type} [Zero F] [DecidableEq P] [DecidableEq F] {q v : ℕ}
    (src : Fin q → P) (dst : Fin v → P) (val : Fin q → Fin v → F) (addr : J → P × P)

def resolve (e : J) : Option (Store v F) :=
  let t := addr e
  ((List.finRange q).find? (fun i => decide (src i = t.1))).bind fun i =>
    ((List.finRange v).find? (fun a => decide (dst a = t.2 ∧ val i a ≠ 0))).map
      fun a => ⟨a,i.val,val i a⟩

def scatter (es : List J) := Store.pack (es.filterMap (resolve src dst val addr))

theorem scatter_weight (es : List J) :
    weight (scatter src dst val addr es) ≤ es.length :=
  (Store.footprint _).trans (List.length_filterMap_le _ _)

private theorem resolve_find {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (u : Fin n) (ok : p u) (uniq : ∀ w, p w → w = u) :
    (List.finRange n).find? (fun w => decide (p w)) = some u := by
  cases r : (List.finRange n).find? (fun w => decide (p w)) with
  | none => exact ((List.find?_eq_none.mp r u (List.mem_finRange _)) (by simp [ok])).elim
  | some w =>
    have t := List.find?_some r
    exact congrArg some (uniq w (of_decide_eq_true t))

theorem scatter_read (es : List J) (inj : Function.Injective src)
    (unique : ∀ i a b, val i a ≠ 0 → val i b ≠ 0 → dst a = dst b → a = b)
    (full : ∀ i a, val i a ≠ 0 → ∃ e ∈ es, addr e = (src i,dst a))
    (a : Fin v) (r : ℕ) :
    (((scatter src dst val addr es) a)[r]?).getD 0 =
      if h : r < q then val ⟨r,h⟩ a else 0 := by
  apply Store.read_agree
  · intro w mw cw rw
    obtain ⟨e,_,ew⟩ := List.mem_filterMap.mp mw
    obtain ⟨i,_,get⟩ := Option.bind_eq_some_iff.mp ew
    obtain ⟨b,_,eq⟩ := Option.map_eq_some_iff.mp get
    change (⟨b,i.val,val i b⟩ : Store v F) = w at eq
    subst w
    change b = a at cw
    change i.val = r at rw
    subst a r
    rw [dite_eq_left i.isLt]
  · split
    · next h =>
      intro nz
      let i : Fin q := ⟨r,h⟩
      obtain ⟨e,mem,eq⟩ := full i a nz
      refine List.mem_filterMap.mpr ⟨e,mem,?_⟩
      simp only [resolve,eq]
      have row := resolve_find (fun b => src b = src i) i rfl (fun _ ne => inj ne)
      have col := resolve_find (fun b => dst b = dst a ∧ val i b ≠ 0) a ⟨rfl,nz⟩
        (fun b hb => unique i b a hb.2 nz hb.1)
      rw [row,Option.bind_some,col]
      rfl
    · exact fun nz => (nz rfl).elim

end UMP.HI.PhaseLink.Reduced.Static.Stream.Bands
