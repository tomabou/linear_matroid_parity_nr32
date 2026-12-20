import UMP.UnitDeadline

/-! # Frozen endpoint levels and constant-time numerical queries -/
namespace UMP.UnitSearch.Atlas
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H K : Wall n r N}

def price (p : Desk (Node n r N)) (j : ℕ) (x : Node n r N) : ℤ :=
  if p.lit x then (p.word x).level
  else if p.seen x then 2*(j:ℤ)+1-(p.word (p.par x)).level
  else match x with
    | .inl _ => (j:ℤ)+1
    | .inr _ => 0

def lookup [Zero F] (a : Atlas (Node n r N)) (d : Desk (Node n r N))
    (B : Grid (Node n r N) F) (x y : Node n r N) : F :=
  let z := price d a.rows.size x + price d a.rows.size y
  if a.atPrice x y z then B.view x y else 0

variable {d : Desk (Node n r N)} {B : Grid (Node n r N) F}

theorem price_eq (ok : Fits d (setup s Z N) t) (j : ℕ)
    (pred : ∀ x, t.known x = true → t.labeled (t.parent x) = true) (x : Node n r N) :
    price d j x = ((setup s Z N).frozen t j).positivePart.level x := by
  change price d j x = Model.Status.price j ((setup s Z N).status t x)
  rw [price.eq_def,ok.lit,ok.seen,status]
  by_cases l : t.labeled x = true
  · rw [ite_eq_left l,ite_eq_left l,ok.word x l]; rfl
  rw [ite_eq_right l,ite_eq_right l]
  by_cases mem : t.known x = true
  · rw [ite_eq_left mem,ite_eq_left mem,ok.pred x (.inr (Bool.eq_false_iff.mpr l)),
      ok.word _ (pred _ mem)]; rfl
  rw [ite_eq_right mem,ite_eq_right mem]
  rcases x with ⟨i,b⟩|z
  · rw [ite_eq_left (mem_input i b)]; rfl
  · rw [ite_eq_right (by simp [setup])]; rfl

variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
variable [DecidableEq F] {T : Stored.Packed F s Z} {ds : List (Step2 (Node n r N))}
    {u y : Node n r N} {k : ℕ}

theorem pred_at (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y) :
    ∀ x, t.known x = true → t.labeled (t.parent x) = true := by
  have normal := (scheduleLog_hit hit).1
  rw [schedule_normal h good] at normal
  have hs := (Coord.independent h s).mpr h.independent
  have ctx := (metered_input hs big k).2.2.1
  have core := history_core _ ctx
  rw [normal] at core
  exact core.ord.pred

theorem Valid.lookup_eq (v : a.Sound t j)
    (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (big : 2*n ≤ N) (hit : (scheduleLog T N k).1 = .hit (t,ds) j u y)
    (ok : Fits d (setup s Z N) t) (eq : B.view = reduced (setup s Z N) t j (ds.map Step2.pivot)) :
    a.lookup d B = tightTable s Z t j (ds.map Step2.pivot) := by
  have c := scheduleLog_contacts h good big hit
  have pre := pred_at h good big hit
  funext x z
  simp only [lookup,v.size,price_eq ok j pre,v.tight c (fun _ => logged_nodeTime h good big hit),eq,
    tightTable,Chart.keepTight,Chart.slack,sub_eq_zero]

end UMP.UnitSearch.Atlas
