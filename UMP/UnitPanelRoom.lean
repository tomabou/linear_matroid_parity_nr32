import UMP.UnitPanelStore

/-! # Scratch storage for the numerical directory, with arbitrary previous words -/
namespace UMP.UnitCost.Panel
open UnitSearch UnitWall Sparse HI.PhaseLink Shell.Chain Shell.Chain.Probe DirectIndex
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [DecidableEq F] {r n N m : ℕ} (A : PairMatrix F r n)
    (B : Catalog n r N F) (D : Bank n r N F) (p : ID n r N)

abbrev Key (n r N : ℕ) := UnitWall.Tag n r N × UnitWall.Tag n r N

def layout (n r N : ℕ) := (Layout.tag n r N).both (Layout.tag n r N)

theorem layout_fee (n r N : ℕ) : (layout n r N).fee ≤ 540 :=
  (Layout.fees n r N 0 0).2.2.1

structure Room (es : List (Arc n r N)) (b : Buffers ℕ) : Prop where
  keys : ∀ e ∈ es, (layout n r N).addr (ends e) < b.1.size
  space : es.length ≤ b.2.size

/-- Only an existence statement. Evaluation does not allocate or erase
an address area, and may start with any values at these locations. -/
theorem room_exists (es : List (Arc n r N)) : ∃ b, Room es b := by
  let a := (layout n r N).addr ∘ ends
  refine ⟨(Array.replicate (UnitRoot.Flags.span a es) 0,
    Array.replicate es.length (0,0)),?_,?_⟩
  · intro e h
    rw [Array.size_replicate]
    exact UnitRoot.Flags.below a h
  · simp

variable {b : Buffers ℕ} {es : List (Arc n r N)}

include A in
theorem room (h : Room es b) :
    Fits (layout n r N) Prod.fst b (samples B D p es) := by
  induction es with
  | nil =>
    constructor <;> simp [samples]
  | cons e es ih =>
    obtain ⟨keys,space⟩ := h
    rw [List.length_cons] at space
    obtain ⟨small,len⟩ := ih ⟨fun x m => keys _ (List.mem_cons_of_mem e m),by omega⟩
    have le := keys e List.mem_cons_self
    rw [samples]
    split
    · exact ⟨small,len⟩
    · constructor
      · intro x m
        rcases List.mem_cons.mp m with rfl|t
        · exact le
        · exact small x t
      · have size := (collect_spec A B D p es).2.2
        rw [List.length_cons]; omega

end UMP.UnitCost.Panel
