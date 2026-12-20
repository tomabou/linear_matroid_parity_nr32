import UMP.HICycleOrderTerm

/-! # A changed circuit has two contacts at each endpoint.
A circuit of actual gate edges is impossible by the strict rank drop.
-/

namespace UMP.HI.Reverse
open Config Frozen Finset
variable {V F ι : Type} [DecidableEq V] [Field F] [Fintype ι] [DecidableEq ι]
  {A : V → V → F} {base : V → Bool} {L : Frozen.Selection V ι}
  {σ τ : Equiv.Perm ι} {U : Finset ι} {ps : List (Pivot V)}

def turned (L : Frozen.Selection V ι) (σ : Equiv.Perm ι) (U : Finset ι) : Finset V :=
  U.image (L.row ∘ σ) ∪ U.image L.col

omit [Fintype ι] [DecidableEq ι] in
theorem turned_iff {v : V} :
    v ∈ turned L σ U ↔ ∃ i ∈ U, v = L.row (σ i) ∨ v = L.col i := by
  simp only [turned,mem_union,mem_image,Function.comp_apply,← exists_or,← and_or_left]
  simp [eq_comm]

theorem turned_other (nz : L.term A σ ≠ 0) (nt : L.term A τ ≠ 0)
    (h : L.Circuit A σ τ U) (v) (hv : v ∈ turned L σ U) (w : V) :
    ∃ z ∈ turned L σ U, z ≠ w ∧ Adj A v z := by
  have row (i) (m : i ∈ U) : L.row (σ i) ∈ turned L σ U := turned_iff.mpr ⟨i,m,.inl rfl⟩
  have col (i) (m : i ∈ U) : L.col i ∈ turned L σ U := turned_iff.mpr ⟨i,m,.inr rfl⟩
  have one (i) : Adj A (L.row (σ i)) (L.col i) :=
    .inl (L.term_nonzero nz (e := L.edge σ i) (mem_image_of_mem _ (mem_univ i)))
  have two (i) : Adj A (L.row (τ i)) (L.col i) :=
    .inl (L.term_nonzero nt (e := L.edge τ i) (mem_image_of_mem _ (mem_univ i)))
  obtain ⟨i,m,rfl|rfl⟩ := turned_iff.mp hv
  · by_cases ne : L.col i ≠ w
    · exact ⟨_,col _ m,ne,one i⟩
    obtain ⟨j,e⟩ := τ.surjective (σ i)
    have mj : j ∈ U := by
      by_contra no
      have ji := σ.injective ((h.fixed _ no).symm.trans e)
      exact no (ji.symm ▸ m)
    exact ⟨_,col _ mj,fun he =>
      h.moves i m ((L.col_injective (he.trans (not_not.mp ne).symm)) ▸ e),e ▸ two j⟩
  · by_cases ne : L.row (σ i) ≠ w
    · exact ⟨_,row _ m,ne,(one i).symm⟩
    obtain ⟨j,mj,e⟩ := h.inside i m
    exact ⟨_,row _ mj,fun he =>
      h.moves i m (e.trans (L.row_injective (he.trans (not_not.mp ne).symm))),e ▸ (two i).symm⟩

omit [DecidableEq V] in
theorem last_tip (non : ps ≠ []) (rev : Pivot.Reverse A ps) :
    ∃ p ∈ ps, ∀ q ∈ ps, p = q ∨ p.Avoids A q := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    by_cases h : ps = []
    · subst ps
      exact ⟨p,List.mem_cons_self,fun _ m => .inl (List.mem_singleton.mp m).symm⟩
    obtain ⟨q,m,a⟩ := ih h rev.2.2
    refine ⟨q,List.mem_cons_of_mem _ m,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|mem
    · exact .inr (rev.2.1 q m)
    · exact a u mem

end UMP.HI.Reverse

namespace UMP.HI.Config
open Finset
variable {V F : Type} [DecidableEq V] [Field F] [DecidableEq F] [Fintype V]
    {c : Config V} {s : State V F} {k : ℕ} {x y z u v w : V}


theorem OuterHit.no_gates (a : c.OuterHit s k x y)
    {D : Finset V} (non : D.Nonempty)
    (rot : ∀ v ∈ D, ∀ w, ∃ z ∈ D, z ≠ w ∧ Adj s.A v z)
    (gates : ∀ v ∈ D, ∃ w ∈ D, GateEdge s x y v w ∨ GateEdge s x y w v) : False := by
  have aux (v w) (h : GateEdge s x y v w) :
      Outer s x y v ∧ (s.labeled v = false → s.parent v = w) ∧
      (s.labeled v = true → s.labeled w = true → v = x ∨ v = y) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨m,p,rfl⟩|⟨m,p,rfl⟩
    · exact ⟨.inl (.inl rfl),by simp [a.lx],fun _ _ => .inl rfl⟩
    · exact ⟨.inr (.inl (.inl rfl)),by simp [a.ly],fun _ _ => .inr rfl⟩
    · have lab : s.labeled (s.parent w) = true := a.core.ord.pred _ p.1
      exact ⟨(a.parent (.inr (.inr ⟨m,p⟩)) p.2).2.2.1,by simp [lab],by simp [p.2]⟩
    · exact ⟨.inr (.inr ⟨m,p⟩),fun _ => rfl,by simp [p.2]⟩
  have g (v) (hv : v ∈ D) : ∃ w ∈ D, GateEdge s x y v w := by
    obtain ⟨w,m,h⟩ := gates v hv
    refine ⟨w,m,h.elim id ?_⟩
    unfold GateEdge
    tauto
  have outer (v) (hv : v ∈ D) : Outer s x y v := by
    obtain ⟨w,_,p⟩ := g v hv
    exact (aux v w p).1
  have lab (v) (hv : v ∈ D) : s.labeled v = true := by
    by_contra! fail
    let S := D.filter fun z => s.labeled z = false
    have ne : S.Nonempty := ⟨v,mem_filter.mpr ⟨hv,Bool.eq_false_iff.mpr fail⟩⟩
    obtain ⟨z,mz,least⟩ := S.exists_min_image (fun z => c.rank s (s.parent z)) ne
    obtain ⟨m,l⟩ := mem_filter.mp mz
    obtain ⟨w,mw,h⟩ := g z m
    have edge := (aux z w h).2.1 l
    obtain ⟨r,mr,ne,e⟩ := rot (s.parent z) (edge.symm ▸ mw) z
    obtain ⟨lr,lt⟩ := a.smaller (outer z m) (outer r mr) l ne e
    exact lt.not_ge (least _ (mem_filter.mpr ⟨mr,lr⟩))
  have endpt (v) (m : v ∈ D) : v = x ∨ v = y := by
    obtain ⟨w,mw,h⟩ := g v m
    exact (aux _ _ h).2.2 (lab _ m) (lab _ mw)
  obtain ⟨z,mz⟩ := non
  rcases endpt z mz with rfl|rfl
  · obtain ⟨u,mu,diff,e⟩ := rot _ mz y
    exact a.core.bi.flip e (congrArg c.base ((endpt u mu).resolve_right diff).symm)
  · obtain ⟨u,mu,diff,e⟩ := rot _ mz x
    exact a.core.bi.flip e (congrArg c.base ((endpt u mu).resolve_left diff).symm)

end UMP.HI.Config
