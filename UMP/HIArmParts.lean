import UMP.HIFragCoherent

/-!
# Stored HI fragments on a live search arm

A live label has its actual stored fragment as a suffix, ending at the
label. The only possible exception to its rank bound is a retired
vertex at exactly the same height. No vertex of such a suffix is a
pending entry. A splice that meets an arm therefore inserts its pair
strictly before the suffix.
-/

namespace UMP.HI.Config

variable {V F : Type} {s t : State V F} {x y z u g : V}
  {c : Config V} {f : Fork V} {d : Step2 V} {k : ℕ}

def ArmPart (c : Config V) (s : State V F) (x : V) :=
  ∃ a b : List V, s.path x = a ++ s.frag x ∧ s.frag x = b ++ [x] ∧
    ∀ y ∈ s.frag x, s.labeled y = true ∧
      (c.rank s y ≤ c.rank s x ∨ (s.retired y = true ∧ c.height s y = c.height s x))

def ArmParts (c : Config V) (s : State V F) :=
  ∀ x, s.labeled x = true → s.retired x = false → c.ArmPart s x

theorem ArmPart.suffix (h : c.ArmPart s x) : s.frag x <:+ s.path x := by
  obtain ⟨a,_,p,_⟩ := h
  exact ⟨a,p.symm⟩

theorem ArmPart.last (h : c.ArmPart s x) : (s.frag x).getLast? = some x := by
  obtain ⟨_,b,_,e,_⟩ := h
  exact List.getLast?_eq_some_iff.mpr ⟨b,e⟩

theorem ArmPart.member (h : c.ArmPart s x) (m : y ∈ s.frag x) :
    s.labeled y = true ∧
      (c.rank s y ≤ c.rank s x ∨ (s.retired y = true ∧ c.height s y = c.height s x)) := by
  obtain ⟨_,_,_,_,all⟩ := h
  exact all y m

theorem ArmPart.single (p : Forest s) (l : s.labeled x = true)
    (e : s.frag x = [x]) : c.ArmPart s x := by
  obtain ⟨a,eq⟩ := p.walks.ends _ l
  refine ⟨a,[],by rw [e,eq],e,?_⟩
  intro y m
  simp [e] at m
  subst y
  exact ⟨l,.inl le_rfl⟩

theorem ArmPart.move (h : c.ArmPart s x) (lx : s.labeled x = true)
    (eq : t.frag x = s.frag x) (tail : s.frag x <:+ t.path x)
    (keep : c.KeepsRanks s t) (stable : ∀ v, s.labeled v = true → c.height t v = c.height s v)
    (active : ∀ v, s.labeled v = true → t.labeled v = true)
    (retire : ∀ v, s.retired v = true → t.retired v = true) :
    c.ArmPart t x := by
  obtain ⟨a,p⟩ := tail
  obtain ⟨_,b,_,e,all⟩ := h
  refine ⟨a,b,by rw [eq,p],eq.trans e,?_⟩
  rw [eq]
  intro v m
  obtain ⟨l,r⟩ := all v m
  exact ⟨active v l,r.imp (keep v x l lx) fun h =>
    ⟨retire v h.1, by rw [stable v l,stable x lx,h.2]⟩⟩

theorem Link.of_label (a : Origins s) (e : Link s x y) (ne : x ≠ y)
    (l : s.labeled y = true) : s.block x = s.block y := by
  rcases e with same|⟨name,par⟩
  · exact same
  cases k : s.known y with
  | false => exact (ne (par.symm.trans (a.root y k))).elim
  | true => exact Bool.noConfusion (l.symm.trans (a.name y k name))

theorem chain_block (a : Origins s) {p : List V} (ch : p.IsChain (Link s)) (nd : p.Nodup)
    (lab : ∀ z ∈ p, s.labeled z = true) (mx : x ∈ p) (my : y ∈ p) :
    s.block x = s.block y := by
  have same : ∀ u, ∀ q : List V, p = u :: q → ∀ v ∈ p, s.block u = s.block v := by
    clear mx my
    induction p with
    | nil => simp
    | cons u q ih =>
      rintro _ _ h v m
      cases h
      rcases List.mem_cons.mp m with rfl|mem
      · rfl
      cases q with
      | nil => contradiction
      | cons w q =>
        obtain ⟨first,rest⟩ := List.isChain_cons_cons.mp ch
        obtain ⟨miss,nd'⟩ := List.nodup_cons.mp nd
        have live := fun z h => lab z (List.mem_cons_of_mem _ h)
        exact (first.of_label a (fun eq => miss (eq ▸ List.mem_cons_self))
          (live w List.mem_cons_self)).trans (ih rest nd' live w q rfl v mem)
  cases p with
  | nil => contradiction
  | cons u q => exact (same u q rfl _ mx).symm.trans (same u q rfl _ my)

theorem ArmPart.block (h : c.ArmPart s x) (p : Forest s) (a : Origins s)
    (lx : s.labeled x = true) (m : y ∈ s.frag x) : s.block y = s.block x := by
  have ch := (p.walks.path x lx).chain
  have sub := h.suffix
  obtain ⟨u,e⟩ := sub
  have nd := p.simple _ lx
  rw [← e] at ch nd
  refine chain_block a (List.isChain_append.mp ch).2.1 (List.nodup_append.mp nd).2.1
    (fun _ mem => (h.member mem).1) m ?_
  obtain ⟨b,eq⟩ := List.getLast?_eq_some_iff.mp h.last
  simp [eq]

variable [DecidableEq V]

/-- Exact rightmost cut, including the case with no bad vertex. -/
theorem arm_cut {p : List V} {bad : V → Bool} (nd : p.Nodup)
    (last : p.getLast? = some x) (ok : bad x = false) :
    let q := match lastHit p bad with
      | none => p
      | some z => suffix p z
    (q <:+ p) ∧ q.getLast? = some x ∧ (∀ y ∈ q, bad y = false) ∧
      (q = p ∨ ∃ a z, p = a ++ z :: q ∧ bad z = true) := by
  cases cut : lastHit p bad with
  | none =>
    refine ⟨⟨[],rfl⟩,last,fun y m => Bool.eq_false_iff.mpr ?_,.inl rfl⟩
    exact List.find?_eq_none.mp cut _ (List.mem_reverse.mpr m)
  | some z =>
    obtain ⟨yes,a,b,eq,no⟩ := lastHit_spec cut
    rw [eq] at nd last ⊢
    simp only [suffix_of_simple nd]
    have ne : b ≠ [] := by
      rintro rfl
      simp at last
      exact Bool.noConfusion (yes.symm.trans (last ▸ ok))
    rw [List.getLast?_append_of_ne_nil _ (by simp),List.getLast?_cons_of_ne_nil ne] at last
    exact ⟨⟨a ++ [z],by simp⟩,last,no,.inr ⟨a,z,rfl,yes⟩⟩

theorem ArmPart.fresh (p : Forest s) (l : s.labeled x = true)
    {retiring : Option (V × V)} (stop : ∀ g b, retiring = some (g,b) → x ≠ g)
    (eq : s.frag x = s.basic c retiring x) : c.ArmPart s x := by
  let bad := fun y => !s.labeled y || decide (c.rank s x < c.rank s y)
  have ok : bad x = false := by simp [bad,l]
  obtain ⟨⟨a,e⟩,last,all,_⟩ := arm_cut (p.simple _ l)
    (List.getLast?_eq_some_iff.mpr (p.walks.ends _ l)) ok
  obtain ⟨b,q⟩ := List.getLast?_eq_some_iff.mp last
  have same : s.frag x = match lastHit (s.path x) bad with
      | none => s.path x
      | some y => HI.suffix (s.path x) y := by
    rw [eq]
    cases retiring with
    | none => rfl
    | some pair =>
      obtain ⟨g,b⟩ := pair
      simp [State.basic,stop g b rfl,bad]
      rfl
  refine ⟨a,b,by rw [same]; exact e.symm,same.trans q,?_⟩
  rw [same]
  intro v m
  have info := all v m
  simp [bad] at info
  exact ⟨info.1,.inl info.2⟩

end UMP.HI.Config
