import UMP.RootStackPhase

/-!
# Renaming rows in the actual comparison procedure

An enumeration supplies an equivalence from physical array indices
to the mathematical rows. The order of every probe, including retries
at the first successful beta position, is preserved.
-/
namespace UMP.UnitBand
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack
set_option synthInstance.maxSize 4096

variable {R R' S S' T T' M M' V V' F : Type}

def twice (e : R ≃ R') (v : R × R) := (e v.1,e v.2)

def path (e : R ≃ R') (g : T → T') (p : Path R T) := (twice e p.1,g p.2)

def color (e : R ≃ R') (C : R → R) := fun i => e (C (e.symm i))

def registry (e : R ≃ R') (f : S → S') (s : Registry R S) := (color e s.1,f s.2)

def reply (f : S → S') (g : T → T') (a : Answer S T) : Answer S' T' :=
  ⟨f a.state,a.out.map g,a.visits⟩

structure Match (e : R ≃ R') (f : S → S') (g : T → T')
    (q : Engine R S T) (q' : Engine R' S' T') : Prop where
  live : ∀ i, q'.active (e i) = q.active i
  ask : ∀ i j s, q'.ask (e i) (e j) (f s) = reply f g (q.ask i j s)

structure Same (e : R ≃ R') (f : S → S') (g : T → T') (u : M → M')
    (d : Device R S T M) (d' : Device R' S' T' M') : Prop where
  snap : ∀ m, Match e f g (d.snap m) (d'.snap (u m))
  commit : ∀ m i j t, d'.commit (u m) (e i) (e j) (g t) = u (d.commit m i j t)
  init : d'.init = f d.init

theorem color_eq (e : R ≃ R') (C : R → R) (i : R) : color e C (e i) = e (C i) := by
  simp [color]

theorem color_id (e : R ≃ R') : color e id = id := by
  funext i; simp [color]

theorem renamed (e : R ≃ R') {p : R → Bool} {p' : R' → Bool}
    (hp : ∀ i, p' (e i) = p i) (l : List R) :
    seek p' (l.map e) = ⟨(seek p l).rest.map e,(seek p l).visits⟩ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,seek,seek,hp]
    split <;> simp only [ih,List.map_cons]

variable [DecidableEq R] [DecidableEq R']
theorem merged (e : R ≃ R') (C : R → R) (i j : R) :
    combine (color e C) (e i) (e j) = color e (combine C i j) := by
  funext z
  obtain ⟨k,rfl⟩ := e.surjective z
  simp only [combine,color_eq,Equiv.apply_eq_iff_eq]
  split <;> rfl

variable [Field F] [DecidableEq F] {c d : R → F} {c' d' : R' → F}
    {e : R ≃ R'} (ec : ∀ i, c' (e i) = c i) (ed : ∀ i, d' (e i) = d i)
include ec ed

theorem chosen (C : R → R) (a : R) (b w : Option R) :
    choose c' d' (color e C) (e a) (b.map e) (w.map e) =
      (choose c d C a b w).map (twice e) := by
  cases b <;> cases w <;>
    simp only [choose,Option.map_none,Option.map_some,Cross,ec,ed,color_eq,
      ne_eq,Equiv.apply_eq_iff_eq] <;> split_ifs <;> rfl

variable {f : S → S'} {g : T → T'} {q : Engine R S T} {q' : Engine R' S' T'}
    (m : Match e f g q q')
include m

theorem climbing (a : R) (w : Option R) (k : ℕ) (C : R → R) (s : S) (l : List R) :
    climb q' c' d' (e a) (w.map e) k (color e C) (f s) (l.map e) =
      reply (registry e f) (path e g) (climb q c d a w k C s l) := by
  induction k generalizing s C l with
  | zero => rfl
  | succ k ih =>
    have hb : ∀ i, beta c' d' (e a) (color e C) (e i) = beta c d a C i := by
      simp [beta,Incident,ec,ed,color_eq]
    rw [climb,climb,renamed e hb l]
    simp only [List.head?_map,chosen ec ed]
    cases choose c d C a (seek (beta c d a C) l).rest.head? w with
    | none => rfl
    | some z =>
      obtain ⟨i,j⟩ := z
      simp only [Option.map_some,twice,m.ask,reply]
      cases (q.ask i j s).out with
      | some t => rfl
      | none =>
        simp only [Option.map_none,merged,ih,reply]

end UMP.UnitBand
