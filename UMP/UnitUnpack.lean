import UMP.UnitHere

/-!
# Two passes to expand one witness

Read the maximum occupied index at each child with validated scratch
accesses. Copy a child list only at that index. Intermediate exits may
be empty. No equality of support lists is tested by this computation.
-/
namespace UMP.UnitWall
open UnitSearch HI HI.Config HI.Reverse HI.Reverse.Heads HI.PhaseLink HI.PhaseLink.Reduced
open HI.PhaseLink.Reduced.Static Dictionary Augment Cover Finset Frozen
set_option synthInstance.maxSize 4096

variable {F : Type} {n r N j : ℕ} {s : UMP.Selection n} {Z : Finset (Fin r)}
    {A : PairMatrix F r n} {t : State (Node n r N) F}
    {a : Atlas (Node n r N)} {p q : Slot (Node n r N)} {x : Node n r N}
    {H C : Wall n r N}
open HI.Reverse.ExternalBuds
variable {B : Catalog n r N F} {prev : Cache n r N F}
variable [Field F] {ps : List (Pivot (Node n r N))} {h : Completed A s Z}
    {D : Bank n r N F} {l i : ℕ}
open Records.Plan

def tops : List (Ticket n r N) → Scratch (ID n r N) ℕ
  | [] => .empty (fun _ => 0) (fun _ => none)
  | .inl _ :: xs => tops xs
  | .inr (q,k,_) :: xs =>
    let z := tops xs
    z.write q (max k (z.get (fun _ => 0) q))

def piece (D : Bank n r N F) (d : ID n r N → ℕ) : Ticket n r N → List (Fin n)
  | .inl e => [e]
  | .inr (q,k,i) =>
    if k = d q then (i.map fun u => (choiceAt (D q k) u).1).getD [] else []

def unpack (D : Bank n r N F) (xs : List (Ticket n r N)) : List (Fin n) :=
  xs.flatMap (piece D ((tops xs).get fun _ => 0))

variable {xs : List (Ticket n r N)}

theorem tops_le (v : a.Sound t j) (mq : q ∈ a.ring)
    (mx : ∀ z ∈ xs, legal a D z) (k : ℕ) :
    (tops xs).get (fun _ => 0) q ≤ k ↔
      ∀ u ∈ xs.map (explain s Z t j H prev a D), u.owner = .inr (a.set q) → u.index ≤ k := by
  induction xs with
  | nil => simp [tops,Scratch.empty_get]
  | cons z xs ih =>
    specialize ih (fun y m => mx _ (List.mem_cons_of_mem _ m))
    rcases z with e|⟨p,b,i⟩
    · simp only [tops,List.map_cons,List.forall_mem_cons,explain,Records.direct,
        reduceCtorEq,false_implies,true_and]
      exact ih
    have mp : p ∈ a.ring := (mx _ List.mem_cons_self).1
    have eq : a.set p = a.set q ↔ p = q := ⟨v.inj mp mq,congrArg _⟩
    simp only [tops,Scratch.write_get,List.map_cons,List.forall_mem_cons,explain,
      Records.materialize,Sum.inr.injEq,eq]
    by_cases e : p = q
    · subst p
      simp only [Function.update_self,max_le_iff,ih,true_implies]
    simp only [Function.update_of_ne (Ne.symm e),e,false_implies,true_and]
    exact ih

theorem tops_eq (v : a.Sound t j) (mq : q ∈ a.ring)
    (mx : ∀ z ∈ xs, legal a D z) :
    (tops xs).get (fun _ => 0) q =
      (extract (xs.map (explain s Z t j H prev a D))).count (a.set q) := by
  apply Nat.le_antisymm
  · exact (tops_le (s:=s) (Z:=Z) (H:=H) (prev:=prev) v mq mx _).mpr
      fun _ m e => extract_le m e
  simp only [extract]
  apply Finset.sup_le
  intro i mi
  obtain ⟨u,m,e,rfl⟩ := mem_indices.mp mi
  exact (tops_le (s:=s) (Z:=Z) (H:=H) (prev:=prev) v mq mx _).mp le_rfl u m e

def Lands (d : Records.Plan n r N) (u : Records.Pair n r N F) (e : Fin n) :=
  u.owner = .inl e ∨ ∃ C, u.owner = .inr C ∧ u.index = d.count C ∧ e ∈ d.terminal C

variable {ys : List (Records.Pair n r N F)} {e : Fin n}
    {u v : Records.Pair n r N F}

theorem lands_union (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (l : Packet.listed s Z t j H prev i ys) :
    e ∈ decode s Z t j H (extract ys) ↔ ∃ u ∈ ys, Lands (extract ys) u e := by
  simp only [decode,splice,mem_union,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro (m|⟨k,m⟩)
    · obtain ⟨u,mu,eq⟩ := extract_atom.mp (directPart_iff.mp m).1
      exact ⟨u,mu,.inl eq⟩
    have ne : (extract ys).count k.val ≠ 0 := by
      intro z; simp [terminal,z] at m
    obtain ⟨u,mu,own,eq⟩ := extract_max (Nat.pos_of_ne_zero ne)
    exact ⟨u,mu,.inr ⟨_,own,eq,m⟩⟩
  rintro ⟨u,mu,eq|⟨C,own,_,m⟩⟩
  · exact .inl (directPart_iff.mpr ⟨extract_atom.mpr ⟨u,mu,eq⟩,
      (directPart_iff.mp (table_atom c mh (l.1 u mu) eq).1).2⟩)
  exact .inr ⟨⟨C,(table_child c mh (l.1 u mu) own).1⟩,m⟩

theorem lands_unique (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (ok : ChildrenOK s Z t j ps H prev) (l : Packet.listed s Z t j H prev i ys)
    (mu : u ∈ ys) (mv : v ∈ ys) (lu : Lands (extract ys) u e)
    (lv : Lands (extract ys) v e) : u = v := by
  have vd := extract_valid c mh l.1 l.2.1 l.2.2.1
  have no (m : e ∈ Records.directIds s Z t j H) {C} (mc : C ∈ wallKids s Z t j H)
      (me : e ∈ (extract ys).terminal C) : False :=
    (directPart_iff.mp m).2 ⟨C,mc⟩ ((vd.tip c mh ok ⟨C,mc⟩).1 me)
  rcases lu with a|⟨C,a,b,mc⟩ <;> rcases lv with d|⟨E,d,g,me⟩
  · exact (table_atom c mh (l.1 u mu) a).2.symm.trans
      (table_atom c mh (l.1 v mv) d).2
  · exact (no (table_atom c mh (l.1 u mu) a).1
      (table_child c mh (l.1 v mv) d).1 me).elim
  · exact (no (table_atom c mh (l.1 v mv) d).1
      (table_child c mh (l.1 u mu) a).1 mc).elim
  have hc := (table_child c mh (l.1 u mu) a).1
  have he := (table_child c mh (l.1 v mv) d).1
  by_cases eq : C = E
  · subst E
    exact l.2.1.unique mu mv (a.trans d.symm) (b.trans g.symm)
  exact (disjoint_left.mp (c.src.kid_real_disjoint (H:=H) (i:=⟨C,hc⟩) (k:=⟨E,he⟩)
    (fun e => eq (congrArg Subtype.val e))) ((vd.tip c mh ok ⟨C,hc⟩).1 mc)
      ((vd.tip c mh ok ⟨E,he⟩).1 me)).elim

end UMP.UnitWall
