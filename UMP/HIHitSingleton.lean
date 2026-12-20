import UMP.HICensus
import UMP.HIHitLog

/-! # The two active singleton rows consumed by a contact -/

namespace UMP.HI.Reverse
open Dictionary Config Cover Layers Finset
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {t : State (Vertex n r (N+1)) F} {x y : Vertex n r (N+1)}

open Frozen Model
variable {ps : List (Pivot (Vertex n r (N+1)))} {Z : Finset (Fin r)}

omit [DecidableEq F] [Field F] in
theorem onDummy_iff {V : Type} [DecidableEq V] {z : State V F}
    {qs : List (Pivot V)} (E : Origin n r → V) (eq : z.dummy = pairs qs) (v : V) :
    OnDummy z v ↔ ∃ i b, names E qs (extra (i,b)) = v := by
  constructor
  · rintro ⟨e,he,h⟩
    rw [eq,mem_pairs] at he
    obtain ⟨p,hp,rfl⟩ := he
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
    rw [← named_pair E qs i] at h
    exact h.elim (fun a => ⟨i,false,a.symm⟩) (fun a => ⟨i,true,a.symm⟩)
  · rintro ⟨i,b,rfl⟩
    refine ⟨Frame.Named (qs.get i),by rw [eq,mem_pairs]; exact ⟨_,qs.get_mem i,rfl⟩,?_⟩
    rw [← named_pair E qs i]
    cases b
    · exact .inl rfl
    · exact .inr rfl

omit [DecidableEq F] in
theorem Log.not_original {M} (log : Log (Set.range (embed n r (N+1))) M t ps)
    (o : Origin n r) : ¬ OnDummy t (embed n r (N+1) o) := by
  intro h
  obtain ⟨i,b,e⟩ := (onDummy_iff (embed n r (N+1)) log.stored _).mp h
  exact log.chain.separate.reserved _ (ps.get_mem i) b ⟨o,e.symm⟩

theorem path_singleton (cens : (setup s Z N).Census t)
    (forest : Forest t) (orig : Origins t) (core : (setup s Z N).Core t)
    {M} (log : Log (Set.range (embed n r (N+1))) M t ps) (lab : t.labeled x = true) :
    ∃ i ∈ Z, (t.path x).head? = some (.inr (.inl i)) ∧
      ∀ l, Sum.inr (Sum.inl l) ∈ t.path x ↔ l = i := by
  have walk := forest.walks.path _ lab
  have nd := forest.simple _ lab
  have visible := forest.tracked.table.paths x
  obtain ⟨a,he⟩ := forest.walks.ends _ lab
  cases e : t.path x with
  | nil => simp [e] at he
  | cons v q =>
    rw [e] at walk nd visible
    have fresh := (walk.root _ _ rfl).2.2
    have lv := (visible _ List.mem_cons_self).resolve_left (by simp [fresh])
    have root := cens.1 _ lv fresh
    simp only [setup,List.mem_map,List.mem_filter,List.mem_finRange,decide_eq_true_eq,
      true_and] at root
    obtain ⟨i,hi,rfl⟩ := root
    refine ⟨i,hi,rfl,fun l => ⟨?_,by rintro rfl; exact List.mem_cons_self⟩⟩
    intro mem
    rcases List.mem_cons.mp mem with h|h
    · exact Sum.inl.inj (Sum.inr.inj h)
    · have used := cens.2 _ (orig.tail core walk.chain nd _ h)
      exact ((log.not_original (.inr l)) (used.resolve_left (by simp [setup]))).elim

def spent (p : List (Vertex n r (N+1))) :=
  univ.filter fun i : Fin r => Sum.inr (Sum.inl i) ∈ p.toFinset

theorem hit_spent (hs : Independent A s) (bound : 2*n ≤ N)
    (hit : (execute A s N k).1 = .hit t j x y) :
    let D := spent (t.path x ++ t.path y)
    D ⊆ Blocks.active A s ∧ D.card = 2 := by
  obtain ⟨ctx,lx,ly,_,diff⟩ := hit_data hs bound hit
  obtain ⟨_,log⟩ := hit_log hs bound hit
  obtain ⟨_,tr⟩ := ctx.1.2.2.2
  have cens := (setup_bank bound).census tr
  have part {v} := path_singleton (x := v) cens ctx.2.2.1 ctx.2.2.2 (history_core _ ctx) log
  obtain ⟨i,hi,ex,mx⟩ := part lx
  obtain ⟨l,hl,ey,my⟩ := part ly
  have ne : i ≠ l := fun eq => diff (ex.trans (eq ▸ ey.symm))
  have eq : spent (t.path x ++ t.path y) = {i,l} := by
    ext a
    simp [spent,mx,my]
  dsimp only
  rw [eq]
  exact ⟨insert_subset hi (singleton_subset_iff.mpr hl),by simp [ne]⟩

end UMP.HI.Reverse
