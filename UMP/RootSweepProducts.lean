import UMP.RootSweepBudget

/-!
# Actual rectangular inputs, in order, for every level of a stack

The journal is an observer. A stored numerical table contains only the
current base, the outstanding factors and one counter. The journal can
be reconstructed from the actual successful paths and the initial table.
-/

namespace UMP.Root.UnitStep.Stack

open UMP.Cost.ChainPanel

namespace Buffer

variable {R J T F : Type} [Field F]

structure Ticket (R J F : Type) where
  base : J → R → F
  factors : List (Atom R J F)

def Ticket.output (u : Ticket R J F) (v : J) (x : R) :=
  u.base v x - (left u.factors * right u.factors) x v

def Ticket.width (u : Ticket R J F) := u.factors.length

variable [DecidableEq R] [DecidableEq J] (xs : List R) (ys : List J)

def ticket (s : Buffer R J F) (i j : J) (e f : R) : Ticket R J F :=
  let p := gather xs ys s.read i j e f
  ⟨s.base,p.1 :: p.2 :: s.tail⟩

theorem emitted {s : Buffer R J F} (full : s.tail.length = 2 * s.full)
    (i j : J) (e f : R) :
    let u := ticket xs ys s i j e f
    let n := commit xs ys s i j e f
    u.width = 2*(s.full+1) ∧ n.base = u.output ∧ n.tail = [] ∧ n.full = s.full+1 := by
  simp only [ticket,Ticket.width,commit,full,↓reduceIte,cache_eq,List.length_cons]
  exact ⟨by omega,rfl,trivial,trivial⟩

def journal : Buffer R J F → List (Path J (Path R T)) → List (Ticket R J F)
  | _, [] => []
  | s, ((i,j),((e,f),_))::ps =>
    let rest := journal (commit xs ys s i j e f) ps
    if s.tail.length = 2*s.full then ticket xs ys s i j e f :: rest else rest

def widths (t : ℕ) := (List.range (after t).flushed).map (fun i => 2*(i+1))

theorem journal_width {s : Buffer R J F} {t : ℕ} (h : s.Sync t)
    (ps : List (Path J (Path R T))) :
    widths t ++ (journal xs ys s ps).map Ticket.width = widths (t+ps.length) := by
  induction ps generalizing s t with
  | nil => simp [journal]
  | cons p ps ih =>
    rcases p with ⟨⟨i,j⟩,⟨⟨e,f⟩,u⟩⟩
    have tail := ih (h.next xs ys i j e f)
    rw [List.length_cons,show t+(ps.length+1) = t+1+ps.length by omega,← tail]
    rw [journal]
    by_cases full : s.tail.length = 2*s.full
    · have eq : widths (t+1) = widths t ++ [2*(s.full+1)] := by
        simp [widths,after,push,h.flush.mp full,List.range_succ,h.1]
      simp only [full,↓reduceIte,List.map_cons,eq,List.append_assoc,List.singleton_append,
        (emitted xs ys full i j e f).1]
    · have eq : widths (t+1) = widths t := by
        simp [widths,after,push,mt h.flush.mpr full]
      simp only [full,↓reduceIte,eq]

theorem journal_start (A : J → R → F) (ps : List (Path J (Path R T))) :
    (journal xs ys (start A) ps).map Ticket.width = widths ps.length := by
  simpa only [show widths 0 = [] from rfl,List.nil_append,Nat.zero_add] using
    journal_width xs ys (start_sync A) ps

end Buffer

namespace Tower

variable (F : Type) [Field F] [DecidableEq F] {U : Type} (B : ℕ → Type)
    [∀ j, DecidableEq (B j)] [∀ j, Fintype (B j)]
    (x : ∀ j, B j → U) (y : ∀ j, B (j+1) → U) (order : ∀ j, List (B j))

/-- A missed comparison has no entry here. At a successful comparison
the path reduces by Prod.snd just as the actual staged commit does. -/
def tickets : (k l : ℕ) → l < k → (build F B x y order k).M →
    List (Path (B k) (build F B x y order k).T) → List (Buffer.Ticket (B l) (B (l+1)) F)
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | k+1, l, h =>
    if e : l = k then
      e.symm ▸ (fun (m : (build F B x y order (k+1)).M) =>
        Buffer.journal (order k) (order (k+1)) (Buffer.start m.1))
    else fun m ps => tickets k l (by omega) m.2 (ps.map Prod.snd)

theorem tickets_width (k l : ℕ) (h : l < k) (m : (build F B x y order k).M)
    (ps : List (Path (B k) (build F B x y order k).T)) :
    (tickets F B x y order k l h m ps).map Buffer.Ticket.width = Buffer.widths ps.length := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : l = k
    · subst l
      simp only [tickets,↓reduceDIte]
      exact Buffer.journal_start _ _ _ _
    · change List (Path (B (k+1)) (Path (B k) (build F B x y order k).T)) at ps
      simp only [tickets,e,↓reduceDIte,ih,List.length_map]
      rfl

end Tower

end UMP.Root.UnitStep.Stack
