import UMP.ThreePanelStack
import UMP.DictionaryThreeScan

/-!
# Physical panel layout

Computationally the first matrix is indexed by singleton, unused pair;
the second by unused pair, old endpoint. A common index chooses both
ends of one unused pair. No implicit test for a nonzero direction appears
in the input to either rectangle.
-/
namespace UMP.Dictionary.Three.Batch
open Root.UnitStep.Stack Finset Sum Matrix Shell.Chain

variable {F : Type} [Field F] [DecidableEq F] {r n : ℕ}
  {s : Selection n} {Z : Finset (Fin r)}

abbrev Site (n r : ℕ) := (Fin n × Bool) ⊕ Fin r

def grade (s : Selection n) (q : Fin n → Bool × F) : Site n r → ℕ
  | inl (j,b) => if j ∈ s then 2 else if b = (q j).1 then 1 else 3
  | inr _ => 0

def startBank (M : Data s Z F) : Bank s Z F :=
  let q := choice M
  (fun i j => -(M (inl i) (j.val,(q j.val).1) +
    (q j.val).2 * M (inl i) (j.val,!(q j.val).1)),
   fun j z => M (inr z) (j.val,!(q j.val).1),
   fun _ => true)

variable (s Z) (q : Fin n → Bool × F)
def rootAt (z : ↥Z) : Site n r := inr z.val
def freshAt (j : New s) : Site n r := inl (j.val,(q j.val).1)
def highAt (j : New s) : Site n r := inl (j.val,!(q j.val).1)
def centerAt (i : Old s) : Site n r := inl (i.1.val,i.2)

def layout : Grid (Old s) (Trail s Z) (Site n r) :=
  ((seedGrid (rootAt Z)).add 0 (rootAt Z) (highAt s q)).add 1 (freshAt s q) (centerAt s)

def reads := Reads (Reads (fun _ _ : _ => True) (rootAt Z) (highAt s q))
  (freshAt s q) (centerAt s) (F := F) (M := Panel (New s) (↥Z) F (↥Z → Bool))

def live (m : Bank s Z F) := Ground (Ground Base) m

theorem correct :
    Panels 1 2 (grade s q) (machine s Z F) (layout s Z q) (reads s Z q) (live s Z) (legal s Z) := by
  have e0 := seed_panels (F := F) 1 (grade s q) (rootAt Z)
  have e1 := e0.add (by decide) (rootAt Z) (highAt s q) (fun _ => rfl)
    (by intro j; simp [grade,highAt,(mem_sdiff.mp j.property).2]) (roots Z)
  exact e1.add (by decide) (freshAt s q) (centerAt s)
    (by intro j; simp [grade,freshAt,(mem_sdiff.mp j.property).2])
    (by intro i; simp [grade,centerAt,i.1.property]) (unused s)

variable {s Z}

def path (j k : New s) (x y : ↥Z) : Trail s Z := ((j,k),(x,y),())

def nodes (i : ↥s) (j k : New s) (x y : ↥Z) :=
  (layout s Z q).points 1 (i,false) (i,true) (path j k x y)

omit [Field F] [DecidableEq F] in
theorem nodes_range (i : ↥s) (j k : New s) (x y : ↥Z) (v : Site n r) :
    v ∈ Set.range (nodes q i j k x y) ↔
      Sum.elim (fun z => z.1 ∈ ({i.val, j.val, k.val} : Finset (Fin n)))
        (fun z => z ∈ ({x.val,y.val} : Finset (Fin r))) v := by
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    fin_cases a <;> fin_cases b <;>
      simp [nodes,layout,path,Grid.points,Grid.add,rootAt,highAt,freshAt,centerAt,
        Root.UnitStep.Stack.two,Fin.rev]
  · rcases v with ⟨z,b⟩|z
    · simp only [Sum.elim_inl,mem_insert,mem_singleton]
      rintro (rfl|rfl|rfl)
      · cases b
        · exact ⟨(0,2),rfl⟩
        · exact ⟨(1,2),rfl⟩
      · by_cases e : b = (q j.val).1
        · subst b
          exact ⟨(0,1),rfl⟩
        · have he : b = !(q j.val).1 := by cases c : (q j.val).1 <;> cases b <;> simp_all
          subst b
          exact ⟨(0,3),rfl⟩
      · by_cases e : b = (q k.val).1
        · subst b
          exact ⟨(1,1),rfl⟩
        · have he : b = !(q k.val).1 := by cases c : (q k.val).1 <;> cases b <;> simp_all
          subst b
          exact ⟨(1,3),rfl⟩
    · simp only [Sum.elim_inr,mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact ⟨(0,0),rfl⟩
      · exact ⟨(1,0),rfl⟩

theorem nodes_inj (i : ↥s) {j k : New s} {x y : ↥Z}
    (jk : j ≠ k) (xy : x ≠ y) : Function.Injective (nodes q i j k x y) := by
  rintro ⟨u,a⟩ ⟨v,b⟩ e
  have h := correct s Z q
  have ha := h.grades (i,false) (i,true) (path j k x y) a u
  have hb := h.grades (i,false) (i,true) (path j k x y) b v
  change grade s q (nodes q i j k x y (u,a)) = a.val at ha
  change grade s q (nodes q i j k x y (v,b)) = b.val at hb
  have ab := Fin.ext ((ha.symm.trans (congrArg (grade s q) e)).trans hb)
  subst b
  by_cases uv : u = v
  · rw [uv]
  exfalso
  have base (l : Fin 4) : nodes q i j k x y (0,l) ≠ nodes q i j k x y (1,l) := by
    fin_cases l
    · exact fun he => xy (Subtype.ext (Sum.inr.inj he))
    · exact fun he => jk (Subtype.ext (congrArg Prod.fst (Sum.inl.inj he)))
    · exact fun he => Bool.false_ne_true (congrArg Prod.snd (Sum.inl.inj he))
    · exact fun he => jk (Subtype.ext (congrArg Prod.fst (Sum.inl.inj he)))
  fin_cases u <;> fin_cases v
  · exact uv rfl
  · exact base a e
  · exact base a e.symm
  · exact uv rfl

end UMP.Dictionary.Three.Batch
