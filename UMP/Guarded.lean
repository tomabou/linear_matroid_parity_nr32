import UMP.CoverSearch
import UMP.LayerCost
import UMP.Algorithm

/-!
# Deterministic certificate exit after the singleton sweep

The packed dictionary is constructed once and is passed on to the
distance-three search if the guard search fails. The algorithm preserves
the entire sequence of selected sets of the layered algorithm.
-/

namespace UMP.Guarded

open Dictionary Augment Cover Cover.Binary Finset Layers Layered
variable {F : Type} [Field F] [DecidableEq F] {r n q : ℕ}

def packAt (A : PairMatrix F r n) (s : Selection n) (Z : Finset (Fin r)) :=
  Stored.exchange s Z (Stored.pack (Three.input A))

theorem initial_spec (A : PairMatrix F r n) :
    let x := Stored.firstPhase A
    UnitPhase.Prefix A ∅ (List.finRange n) x.path x.chosen ∧
    Three.Blocked A x.chosen ∧
    ∃ h : Completed A x.chosen x.active,
      Stored.unpack (packAt A x.chosen x.active) = fundamental h := by
  rw [Stored.firstPhase_eq]
  obtain ⟨p,h,_⟩ := UnitPhase.numerical_prefix A
  refine ⟨p,fun i hi => (p.rejected i (List.mem_finRange i)).resolve_left hi,h,?_⟩
  dsimp only [packAt]
  rw [Stored.exchange_eq,Stored.unpack_pack,Three.input_eq,
    Panels.Exec.restoreOrdered_spec (initial A) h (subset_univ _)]

def certify (e : F ≃ Fin q) (A : PairMatrix F r n) :=
  let x := Stored.firstPhase A
  Cover.Binary.search e (Stored.unpack (packAt A x.chosen x.active))

theorem certificate (e : F ≃ Fin q) (A : PairMatrix F r n) :
    let s := (Stored.firstPhase A).chosen
    match certify e A with
    | some side => Certifies A s side ∧ Optimal A s
    | none => ∀ side, ¬ Certifies A s side := by
  obtain ⟨_,_,h,he⟩ := initial_spec A
  dsimp only [certify]
  rw [he]
  exact search_spec e h

theorem walk_optimal {A : PairMatrix F r n} {s : Selection n}
    (h : Optimal A s) (f a : ℕ) : walk r (seek A) f a s = ([],s) := by
  induction f generalizing a with
  | zero => rfl
  | succ f ih =>
    rw [walk]
    split
    · rfl
    · simp only [unchanged h,ih,List.nil_append]

theorem run_optimal {A : PairMatrix F r n} (ho : Optimal A (Stored.firstPhase A).chosen) :
    Layered.run A = ((Stored.firstPhase A).path,(Stored.firstPhase A).chosen) := by
  obtain ⟨_,b,h,he⟩ := initial_spec A
  have hn : Three.next (fundamental h) = none := by
    have hstep := Three.next_spec h b
    cases hc : Three.next (fundamental h) with
    | none => rfl
    | some p =>
      obtain ⟨t,W⟩ := p
      rw [hc] at hstep
      exact ((optimal_iff_no_gain ho.1).mp ho ⟨t,hstep.1.1⟩).elim
  have eq : Stored.fast A = ((Stored.firstPhase A).path,(Stored.firstPhase A).chosen) := by
    dsimp only [Stored.fast,packAt] at he ⊢
    rw [Stored.iterate_eq,he,Three.loop,hn]
    simp
  simp only [Layered.run,early,eq,walk_optimal ho,List.append_nil]

def resumeAt {s : Selection n} {Z : Finset (Fin r)}
    (A : PairMatrix F r n) (path : List (Selection n)) (M : Stored.Packed F s Z) :=
  let v := Stored.iterate (r/2+1) s Z M
  let x := walk r (seek A) (cutoff r - 2) 2 v.2
  let y := walk r (seek A) (r/2 - cutoff r) (cutoff r) x.2
  (((path ++ v.1) ++ x.1) ++ y.1,y.2)

def run (e : F ≃ Fin q) (A : PairMatrix F r n) :=
  let x := Stored.firstPhase A
  let M := packAt A x.chosen x.active
  match Cover.Binary.search e (Stored.unpack M) with
  | some _ => (x.path,x.chosen)
  | none => resumeAt A x.path M

theorem run_eq (e : F ≃ Fin q) (A : PairMatrix F r n) :
    run e A = Layered.run A := by
  have h := certificate e A
  dsimp only [run,certify] at h ⊢
  split
  · next he => rw [he] at h; exact (run_optimal h.2).symm
  · rfl

theorem route (e : F ≃ Fin q) (A : PairMatrix F r n) : Route A ∅ (run e A).1 (run e A).2 := by
  rw [run_eq]
  exact Layered.route A

def compressed (e : F ≃ Fin q) (A : PairMatrix F r n) :=
  let c := Dedup.compression e A
  let z := run e c.reduced
  (z.1.map c.lift,c.lift z.2)

theorem compressed_eq (e : F ≃ Fin q) (A : PairMatrix F r n) :
    compressed e A = Algorithm.run e A := by
  simp only [compressed,run_eq,Algorithm.run]

theorem optimal (e : F ≃ Fin q) (A : PairMatrix F r n) :
    Optimal A (compressed e A).2 := by
  rw [compressed_eq]
  exact Algorithm.optimal e A

end UMP.Guarded
