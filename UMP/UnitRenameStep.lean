import UMP.UnitRename

/-! # Row numbering commutes with the panel comparison and commit -/
namespace UMP.UnitBand
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack
set_option synthInstance.maxSize 4096

variable {R R' S S' T T' M M' V V' F : Type}
variable {e : R ≃ R'} {f : S → S'} {g : T → T'} {u : M → M'}
    {q : Engine R S T} {q' : Engine R' S' T'}
    {d : Device R S T M} {d' : Device R' S' T' M'}
variable [DecidableEq R] [DecidableEq R']
variable (m : Match e f g q q')
include m

theorem opened (i j : R) (s : Registry R S) :
    openPair q' (e i) (e j) (registry e f s) =
      reply (registry e f) g (openPair q i j s) := by
  simp only [openPair,registry,m.live,color_eq,ne_eq,Equiv.apply_eq_iff_eq]
  split
  · simp only [m.ask,reply]
    cases (q.ask i j s.2).out with
    | none => simp only [Option.map_none,merged,registry]
    | some t => rfl
  · rfl

variable [Field F] [DecidableEq F] [Fintype R] [Fintype R']
  {c b : R → F} {c' b' : R' → F} {i : V ≃ V'}
  {A : V → R → F} {A' : V' → R' → F} {xs : List R}

theorem compared (ec : ∀ i, c' (e i) = c i) (eb : ∀ i, b' (e i) = b i)
    (xs : List R) (s : Registry R S) :
    Stack.compare q' (xs.map e) c' b' (registry e f s) =
      reply (registry e f) (path e g) (Stack.compare q xs c b s) := by
  have keep : (xs.map e).filter q'.active = (xs.filter q.active).map e := by
    rw [List.filter_map]
    simp only [Function.comp_def,m.live]
  have inc : ∀ i, decide (Incident c' b' (e i)) = decide (Incident c b i) := by
    simp [Incident,ec,eb]
  have cr (i : R) : ∀ j, decide (Cross c' b' (e i) (e j)) = decide (Cross c b i j) := by
    simp [Cross,ec,eb]
  simp only [Stack.compare,keep,renamed e (p':=fun i => decide (Incident c' b' i)) inc,List.head?_map,List.length_map]
  cases (seek (fun r => decide (Incident c b r)) (xs.filter q.active)).rest.head? with
  | none => rfl
  | some a =>
    simp only [Option.map_some,renamed e (p':=fun i => decide (Cross c' b' (e a) i)) (cr a),List.head?_map,
      ← Fintype.card_congr e,registry,climbing ec eb m,reply]

omit [DecidableEq R] [DecidableEq R'] [Fintype R] [Fintype R'] in
theorem active (ec : ∀ i, c' (e i) = c i) (xs : List R) :
    ((xs.map e).find? (nz (masked q'.active c'))).isSome =
      (xs.find? (nz (masked q.active c))).isSome := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have eq : nz (masked q'.active c') (e a) = nz (masked q.active c) a := by
      simp [nz,masked,m.live,ec]
    rw [List.map_cons,List.find?_cons,List.find?_cons,eq]
    split
    · rfl
    · exact ih

theorem Match.step (a : ∀ v k, A' (i v) (e k) = A v k) (xs : List R) :
    Match i (registry e f) (path e g) (q.step xs A) (q'.step (xs.map e) A') := by
  refine ⟨?_,fun v w s => compared m (a v) (a w) xs s⟩
  intro v
  simp only [Engine.step,cache_eq]
  exact UnitBand.active m (a v) xs

omit m

def panel (i : V ≃ V') (e : R ≃ R') (u : M → M') (a : Panel V R F M) :
    Panel V' R' F M' := (fun v x => a.1 (i.symm v) (e.symm x),u a.2)

theorem Same.rise (h : Same e f g u d d') (i : V ≃ V') (xs : List R) :
    Same i (registry e f) (path e g) (panel i e u)
      (d.rise (J:=V) (F:=F) xs) (d'.rise (xs.map e)) := by
  refine ⟨?_,?_,?_⟩
  · intro a
    exact (h.snap a.2).step (fun v k => by simp [panel]) xs
  · intro a v w z
    apply Prod.ext
    · funext b x
      obtain ⟨l,rfl⟩ := i.surjective b
      obtain ⟨r,rfl⟩ := e.surjective x
      simp only [Device.rise,panel,path,twice,correct_eq,eliminate2,minor2,
        Equiv.symm_apply_apply]
    exact h.commit _ _ _ _
  · exact Prod.ext (color_id e).symm h.init

end UMP.UnitBand
