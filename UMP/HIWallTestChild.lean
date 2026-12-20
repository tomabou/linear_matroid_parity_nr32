import UMP.HIWallTestNames

/-! # The child used in a successful formal test is an actual named column

All signs from the ordering of local slots are absorbed by a single unit.
The signed read on the child side contains no reference to the probe.
-/
namespace UMP.HI.PhaseLink.Reduced.Named

open UMP.Shell.Contact UMP.Shell.Border Finset Matrix

variable {V F I : Type} [DecidableEq V] [Field F]
    {U : Finset V} {base : V → Bool} {g : Gate V}
    (h : balance U base g) (G : I → Gate V) (l : List (Gate V))
    (A : V → V → F) (showAt : V → Bool) (β : (V ⊕ V → F) →ₗ[F] F)

private theorem block_entry (q : Gate V) (i k : Slot U base g) {x y : V}
    (big : axis (lift g.b q).b (rowName U base g h) (colName U base g) i = some x)
    (small : axis (lift g.b q).b (colName U base g) (rowName U base g h) k = some y) :
    let b := (lift g.b q).b
    let M := Gate.mask (l.map (lift g.b)) (rowName U base g h) (colName U base g)
      (matrix U base g [] A showAt β h)
    (if b then M i k else -M k i) =
      (if q.b then Gate.mask l id id (Matrix.of A) x y
      else -Gate.mask l id id (Matrix.of A) y x) := by
  dsimp only
  have s := lift_sign g.b q
  by_cases side : (lift g.b q).b = true
  · simp only [axis,side,↓reduceIte] at big small ⊢
    rw [at_pair h l A showAt β i k big small]
    rw [side] at s
    by_cases b : g.b = true <;> simp [b] at s <;> simp [b,← s]
  · simp only [axis,ite_eq_right side] at big small ⊢
    rw [at_pair h l A showAt β k i small big]
    have side' := Bool.eq_false_iff.mpr side
    rw [side'] at s
    by_cases b : g.b = true <;> simp [b] at s <;> simp [b,← s]
    simp [s]

private theorem on_big (q : Gate V) (i : Slot U base g) {x : V}
    (big : axis (lift g.b q).b (rowName U base g h) (colName U base g) i = some x) :
    address h (if (lift g.b q).b then .inl i else .inr i) = some (tag q.b x) := by
  have s := lift_sign g.b q
  by_cases side : (lift g.b q).b = true
  · simp only [axis,side,↓reduceIte] at big ⊢
    simp only [address,Sum.elim_inl,big,Option.map_some]
    rw [side] at s
    by_cases b : g.b = true <;> simp [b] at s <;> simp [b,← s]
  · simp only [axis,ite_eq_right side] at big ⊢
    simp only [address,Sum.elim_inr,big,Option.map_some]
    have side' := Bool.eq_false_iff.mpr side
    rw [side'] at s
    by_cases b : g.b = true <;> simp [b] at s <;> simp [b,← s]

/-- Only balance on the chosen support is needed. It follows for every
child from a single successful parent probe. -/
theorem child_column (sub : ∀ q ∈ l, q.H ⊆ g.H)
    (i : I) (mem : G i ∈ l) (bal : ∀ q ∈ l, balance U base q) :
    ∃ w : Fˣ, Cuts.column (lift g.b ∘ G) (rowName U base g h) (colName U base g)
      (l.map (lift g.b)) (matrix U base g [] A showAt β h) (fun _ => true) i =
        (w : F) • wire h F (read U base (G i) (Cuts.below (G i) l) A (fun _ => true)) := by
  classical
  let K := lift g.b ∘ G
  let u := rowName U base g h
  let v := colName U base g
  let M := matrix U base g [] A showAt β h
  let L := l.map (lift g.b)
  let m := Cuts.below (G i) l
  have s := sub (G i) mem
  have q := bal (G i) mem
  have p : (K i).Balanced u v := (lift_balance U base g h (G i) s).mpr q
  have desc : ∀ a ∈ m, balance U base a :=
    fun a ma => bal a (Cuts.mem_below.mp ma).1
  have all : ∀ a ∈ Cuts.below (K i) L, a.Balanced u v := by
    rw [show Cuts.below (K i) L = m.map (lift g.b) from lift_below _ _ _]
    intro a ma
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp ma
    exact (lift_balance U base g h b (sub b (Cuts.mem_below.mp mb).1)).mpr (desc b mb)
  obtain ⟨a,ha⟩ := largeNames h (G i) s
  obtain ⟨f,hf⟩ := smallNames h (G i) s
  let e := (Cuts.index (G := K) i p).trans (a.trans (idx U base (G i) q).symm)
  have big (k) : axis (K i).b u v (Cuts.index i p k).val =
      some (large U base (G i) q (e k)) := by
    rw [large,show idx U base (G i) q (e k) = a (Cuts.index i p k) from
      Equiv.apply_symm_apply _ _]
    exact ha _
  have mat : Cuts.rectangle K u v L M i p = (rect U base (G i) m A q).submatrix e f := by
    ext k t
    let W := Gate.mask (m.map (lift g.b)) u v M
    have z := block_entry h m A showAt β (G i) _ _ (big k) (hf t)
    rw [Cuts.rectangle,show Cuts.below (K i) L = m.map (lift g.b) from lift_below _ _ _]
    change Cuts.alt W (Cuts.big K u v i (Cuts.index i p k)) (Cuts.small K u v i t) = _
    refine Eq.trans ?_ z
    by_cases b : (K i).b = true
    · simp only [Cuts.big,Cuts.small,b,↓reduceIte]
      exact (ite_eq_left b).symm
    · simp only [Cuts.big,Cuts.small,ite_eq_right b]
      exact (ite_eq_right b).symm
  have flag : Cuts.flag K u v L (fun _ => true) i p =
      keep U base (G i) m (fun _ => true) q ∘ e := by
    funext k
    let x := Cuts.big K u v i (Cuts.index i p k)
    have nm : Sum.elim u v x = some (large U base (G i) q (e k)) := by
      rw [← big]
      unfold x Cuts.big axis
      split <;> rfl
    have sd : Cuts.side x = (K i).b := by
      unfold x Cuts.big
      split <;> rename_i b <;> simp [Cuts.side,b]
    dsimp only [Cuts.flag]
    rw [show Cuts.below (K i) L = m.map (lift g.b) from lift_below _ _ _,nm,sd,lift_pass]
    rw [show (if g.b then (K i).b else !(K i).b) = (G i).b from lift_sign g.b (G i)]
    rfl
  let z (k) := Cuts.big K u v i (Cuts.index i p k)
  let addr := tag (G i).b ∘ large U base (G i) q
  have site (k) : address h (z k) = some ((addr ∘ e) k) := on_big h _ _ (big k)
  refine ⟨orderSign e f F,?_⟩
  change Cuts.column K u v L M _ i = _ • wire h F (read U base (G i) m A _)
  funext y
  simp only [Cuts.column,ite_eq_left all,dite_eq_left p,read,ite_eq_left desc,dite_eq_left q]
  change scatter (Cuts.rectangle K u v L M i p) (Cuts.flag K u v L (fun _ => true) i p) z y = _
  rw [mat,flag,← wire_scatter h _ _ _ _ site,scatter_reorder,Units.smul_def,map_smul]

end UMP.HI.PhaseLink.Reduced.Named
