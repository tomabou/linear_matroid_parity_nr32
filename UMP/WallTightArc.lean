import UMP.WallBandsScatter

/-! # Oriented values on the streamed contacts

Always use the signed rectangular form in the listed orientation.
An ordinary anchor contact to an exit of its own child is masked by
the wire label. A private link sends from the old endpoint to the
new entrance, hence the coefficient in its listed orientation is -1.
-/

namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Matrix Shell.Border
open UMP.HI.PhaseLink.Reduced.Static.Stream Stream.Bands
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N j : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {H : Wall n r N} {prev : Cache n r N F}
    {h : Completed A s Z} {ps : List (Frozen.Pivot (Node n r N))}
    {p q : Records.Pair n r N F} {u v : Records.Port n r N F}
    {f : Stream.Frame n r N F} {tip : Node n r N} {M : Matrix (Node n r N) (Node n r N) F}

def productAt (M : Matrix (Node n r N) (Node n r N) F)
    (u v : Records.Port n r N F) := u.value ⬝ᵥ (Cuts.alt M *ᵥ v.value)

theorem productAt_flip (M : Matrix (Node n r N) (Node n r N) F) (u v : Records.Port n r N F) :
    productAt M u v = -productAt M v u := by
  simp only [productAt,dotProduct,mulVec,Finset.mul_sum]
  rw [sum_comm,← sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro y _
  rw [Cuts.flip]
  ring

def hiddenExit (tip : Node n r N) (u : Records.Port n r N F) : Bool :=
  match u.wire with
  | .joint C _ => decide (tip ∈ C)
  | _ => false

def coefficient (tip : Node n r N) (M : Matrix (Node n r N) (Node n r N) F)
    (f : Stream.Frame n r N F) : Contact n r N F → F
  | .cross a b => productAt M (f.port a) (f.port b)
  | .spoke a => if hiddenExit tip (f.port a) then 0 else productAt M f.start (f.port a)
  | .link _ _ => -1

def arcValue (tip : Node n r N) (M : Matrix (Node n r N) (Node n r N) F)
    (f : Stream.Frame n r N F) (a : Arc n r N F) : F :=
  if a.2 then -coefficient tip M f a.1 else coefficient tip M f a.1

def Traced (tip : Node n r N) (M : Matrix (Node n r N) (Node n r N) F)
    (f : Stream.Frame n r N F) (u v : Records.Port n r N F) (z : F) : Prop :=
  ∃ a ∈ arcs f, Stream.Bands.endpoints f a = (u,v) ∧ arcValue tip M f a = z

theorem Traced.swap {z : F} (w : Traced tip M f u v z) : Traced tip M f v u (-z) := by
  obtain ⟨⟨a,b⟩,mem,eq,ev⟩ := w
  refine ⟨(a,!b),mem_arcs.mpr (mem_arcs.mp mem),?_,?_⟩
  · have e := congrArg Prod.swap eq
    cases b <;> simpa [Stream.Bands.endpoints] using e
  · rw [← ev]
    cases b <;> simp [arcValue]

theorem link_traced {o : Option (Records.Pair n r N F)} (m : (o,v) ∈ f.links) :
    Traced tip M f (o.elim f.start Records.Pair.exit) v (-1) := by
  refine ⟨(.link o v,false),mem_arcs.mpr (List.mem_append_right _ ?_),?_,rfl⟩
  · exact List.mem_map.mpr ⟨(o,v),m,rfl⟩
  · cases o <;> rfl

theorem spoke_traced (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev) (mp : p ∈ Records.table s Z t j H prev)
    (port : v = p.enter ∨ v = p.exit)
    (ok : hiddenExit tip v = false)
    (nz : productAt M (Records.anchor s Z t j H) v ≠ 0) :
    Traced tip M (Stream.frame s Z t j H prev) (Records.anchor s Z t j H) v
      (productAt M (Records.anchor s Z t j H) v) := by
  obtain ⟨a,m,_,e⟩ := spokes_complete c mh valid mp port M nz
  refine ⟨(.spoke a,false),mem_arcs.mpr (List.mem_append_left _ (List.mem_append_right _ ?_)),?_,?_⟩
  · exact List.mem_map.mpr ⟨a,m,rfl⟩
  · exact Prod.ext rfl e
  · change (if hiddenExit tip (read s Z t j H prev a) then 0
      else productAt M (Records.anchor s Z t j H) (read s Z t j H prev a)) = _
    rw [e,ok,ite_eq_right (by decide)]

theorem cross_traced (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (valid : ChildrenOK s Z t j ps H prev)
    (mp : p ∈ Records.table s Z t j H prev) (mq : q ∈ Records.table s Z t j H prev)
    (ne : p.owner ≠ q.owner) (l : u = p.enter ∨ u = p.exit) (rv : v = q.enter ∨ v = q.exit)
    (nz : productAt M u v ≠ 0) :
    Traced tip M (Stream.frame s Z t j H prev) u v (productAt M u v) := by
  have build {u v : Records.Port n r N F} {a b : Stream.Address n r N}
      (m : (a,b) ∈ cells s Z t j H prev)
      (e : read s Z t j H prev a = u) (d : read s Z t j H prev b = v) :
      Traced tip M (Stream.frame s Z t j H prev) u v (productAt M u v) := by
    refine ⟨(.cross a b,false),mem_arcs.mpr (List.mem_append_left _ (List.mem_append_left _ ?_)),
      Prod.ext e d,?_⟩
    · exact List.mem_map.mpr ⟨(a,b),m,rfl⟩
    · exact congrArg₂ (productAt M) e d
  obtain ⟨x,_,term⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨sx,rest⟩ := mul_ne_zero_iff.mp term
  obtain ⟨y,_,term'⟩ := exists_ne_zero_of_sum_ne_zero rest
  obtain ⟨entry,sy⟩ := mul_ne_zero_iff.mp term'
  have diff := Cuts.different entry
  cases ex : Cuts.side x <;> cases ey : Cuts.side y <;>
    try exact (diff (ex.trans ey.symm)).elim
  · obtain ⟨a,b,m,_,_,e,d⟩ := table_complete c mh valid mq mp ne.symm rv l sy ey sx ex
    rw [productAt_flip]
    exact (build m e d).swap
  · obtain ⟨a,b,m,_,_,e,d⟩ := table_complete c mh valid mp mq ne l rv sx ex sy ey
    exact build m e d

end UMP.HI.PhaseLink.Reduced.Static.Join
