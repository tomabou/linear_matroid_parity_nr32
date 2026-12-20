import UMP.UnitBandArrays

/-! # Materialized class colors and the two writes on a failed descent -/
namespace UMP.UnitBand.Direct
open Root Root.Cursor Root.UnitStep Root.UnitStep.Stack Root.UnitStep.Stack.Tower
set_option synthInstance.maxSize 4096
variable {F X U J S T : Type} [Field F] [DecidableEq F] {a b : ℕ}

open ScanCost

def marks (u : Fin a) := Vector.ofFn (fun i => decide (i = u))

def touch (v : Vector Bool a) (i j : Fin a) :=
  (v.set i.val true i.isLt).set j.val true j.isLt

theorem touch_get (v : Vector Bool a) (i j : Fin a) :
    (touch v i j).get = Function.update (Function.update v.get i true) j true := by
  funext k
  change (touch v i j)[k.val] = _
  simp only [touch,Vector.getElem_set,Fin.val_inj,Function.update_apply]
  by_cases e : k = j
  · subst k; simp
  by_cases f : k = i
  · subst k; simp [e,Ne.symm e]
  simp only [e,f,Ne.symm e,Ne.symm f,ite_false]; rfl

theorem marks_get (u : Fin a) :
    clear (fun _ => false) u (List.finRange a) = ((marks u).get,5*a+1) := by
  obtain ⟨h,w⟩ := clear_spec (fun _ => false) u (List.finRange a) (List.mem_finRange ·)
  rw [List.length_finRange] at w
  exact Prod.ext (h.trans (by funext i; simp [marks])) w

def colors (C : Fin a → Fin a) (M : Vector Bool a) (u : Fin a) :=
  (Arrays.tab (fun i => (color C M.get u i).1),7*a+1)

theorem colors_eq (C : Fin a → Fin a) (M : Vector Bool a) (u : Fin a) :
    colors C M u = flush C M.get u (List.finRange a) := by
  obtain ⟨h,w⟩ := flush_spec C M.get u (List.finRange a) (List.mem_finRange ·)
  rw [List.length_finRange] at w
  rw [colors,Arrays.tab_eq]
  exact Prod.ext h.symm w.symm

end UMP.UnitBand.Direct
