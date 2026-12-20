import UMP.ShellHubCut

/-!
# Sparse row transfer along actual retained edges

Orient a spanning forest toward its roots. To classify a child-parent
edge we inspect only the child's support and a prefix of the parent's
support. An independent edge supplies two pivot rows. We emit their
minor and attach each endpoint's support to them only on the first
independent incidence. Earlier attachments are reused via a pivot
which is nonzero at that endpoint. Thus all emitted witnesses are
genuine, even when the retained edges are a strict subgraph.
-/

namespace UMP.Shell.TreeTransfer
open UMP.Restore UMP.Connect UMP.Shell.HubCut

variable {K R C B : Type} [Field K] {M : R → C → K} {D : C → List R}
  {x y v : C} {i j : R} {c : R → B}

def pool (D : C → List R) (x y : C) :=
  D x ++ (D y).take ((D x).length + 1)

theorem pool_length (D : C → List R) (x y : C) :
    (pool D x y).length ≤ 2 * (D x).length + 1 := by
  simp only [pool,List.length_append,List.length_take]
  omega

theorem pool_complete (d : Supports M D) (hi : M i x ≠ 0)
    (h : ∀ k ∈ pool D x y, minor (M i) (M k) x y = 0) :
    ∀ a b, minor (M a) (M b) x y = 0 := by
  classical
  let l := (D y).take ((D x).length + 1)
  have sub : l.toFinset ⊆ (D x).toFinset := by
    intro k hk
    have hk' : k ∈ l := List.mem_toFinset.mp hk
    apply List.mem_toFinset.mpr
    apply (d.hit x k).mpr
    intro z
    exact triangular_minor hi ((d.hit y k).mp (List.mem_of_mem_take hk')) z
      (h k (List.mem_append.mpr (.inr hk')))
  have nd : l.Nodup := (d.nodup y).sublist (List.take_sublist _ _)
  have bound := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup (d.nodup x)] at bound
  unfold l at bound
  rw [List.length_take] at bound
  have le : (D y).length ≤ (D x).length + 1 := by omega
  have all (k : R) : minor (M i) (M k) x y = 0 := by
    by_cases mem : k ∈ D x ∨ k ∈ D y
    · exact h k (by simpa only [pool,List.take_of_length_le le,List.mem_append] using mem)
    · simp only [d.hit,ne_eq,not_or,not_not] at mem
      simp [minor,mem.1,mem.2]
  intro a b
  by_contra hn
  exact (one_partner hn (Or.inl hi)).elim (fun e => e (all a)) (fun e => e (all b))

variable [DecidableEq K]

def probe (M : R → C → K) (D : C → List R) (x y : C) : Option (R × R) :=
  match (D x).head? with
  | none => none
  | some p =>
    ((pool D x y).find? (fun k => decide (minor (M p) (M k) x y ≠ 0))).map (p,·)

theorem probe_spec (d : Supports M D) (x y : C) :
    match probe M D x y with
    | none => ∀ a b, minor (M a) (M b) x y = 0
    | some (a,b) => minor (M a) (M b) x y ≠ 0 := by
  unfold probe
  cases e : (D x).head? with
  | none =>
    have z (a : R) : M a x = 0 := by
      by_contra nz
      simpa [List.head?_eq_none_iff.mp e] using (d.hit x a).mpr nz
    intro a b
    simp [minor,z]
  | some p =>
    have hp := (d.hit x p).mp (List.mem_of_mem_head? e)
    dsimp only
    cases f : (pool D x y).find? (fun k => decide (minor (M p) (M k) x y ≠ 0)) with
    | none =>
      apply pool_complete d hp
      intro k hk
      simpa using List.find?_eq_none.mp f k hk
    | some k =>
      simpa using List.find?_some f

structure Edge (C R : Type) where
  x : C
  y : C
  i : R
  j : R
  deriving Repr

def Quiet (c : R → B) (l : List (Edge C R)) : Prop :=
  ∀ e ∈ l, c e.i = c e.j

def Mono (M : R → C → K) (c : R → B) (v : C) : Prop :=
  ∀ a b, M a v ≠ 0 → M b v ≠ 0 → c a = c b

def Valid (M : R → C → K) (es : List (C × C)) (e : Edge C R) : Prop :=
  (e.x,e.y) ∈ es ∧ minor (M e.i) (M e.j) e.x e.y ≠ 0

def spoke (M : R → C → K) (x y : C) (i j k : R) : Edge C R :=
  ⟨x,y,k,if minor (M k) (M i) x y ≠ 0 then i else j⟩

variable [DecidableEq C] {s : Finset C} {es : List (C × C)}

def attach (M : R → C → K) (D : C → List R) (x y : C) (i j : R)
    (s : Finset C) (v : C) :=
  if v ∈ s then [] else (D v).map (spoke M x y i j)

/-- The list is processed tail first. The set records already expanded supports. -/
def build (M : R → C → K) (D : C → List R) :
    List (C × C) → Finset C × List (Edge C R)
  | [] => (∅,[])
  | (x,y)::es =>
    let t := build M D es
    match probe M D x y with
    | none => t
    | some (i,j) =>
      (insert x (insert y t.1), ⟨x,y,i,j⟩ ::
        (attach M D x y i j t.1 x ++ attach M D x y i j t.1 y ++ t.2))

theorem attach_valid (d : Supports M D) (h : minor (M i) (M j) x y ≠ 0)
    (hv : v = x ∨ v = y) (he : (x,y) ∈ es)
    (e : Edge C R) (mem : e ∈ attach M D x y i j s v) : Valid M es e := by
  unfold attach at mem
  split at mem
  · contradiction
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
  have nz := (d.hit v k).mp hk
  have support : M k x ≠ 0 ∨ M k y ≠ 0 := by
    rcases hv with rfl|rfl
    · exact .inl nz
    · exact .inr nz
  refine ⟨he,?_⟩
  simp only [spoke]
  split
  · assumption
  · exact (one_partner h support).resolve_left (by assumption)

theorem build_valid (d : Supports M D) :
    ∀ e ∈ (build M D es).2, Valid M es e := by
  induction es with
  | nil => simp [build]
  | cons p es ih =>
    obtain ⟨x,y⟩ := p
    have tail (e) (m : e ∈ (build M D es).2) : Valid M ((x,y)::es) e :=
      ⟨List.mem_cons_of_mem _ (ih e m).1,(ih e m).2⟩
    have spec := probe_spec d x y
    cases eq : probe M D x y with
    | none => simpa only [build,eq] using tail
    | some q =>
      obtain ⟨i,j⟩ := q
      rw [eq] at spec
      simp only [build,eq,List.mem_cons,List.mem_append]
      rintro e (rfl | ((m | m) | m))
      · exact ⟨List.mem_cons_self ..,spec⟩
      · exact attach_valid d spec (.inl rfl) (List.mem_cons_self ..) e m
      · exact attach_valid d spec (.inr rfl) (List.mem_cons_self ..) e m
      · exact tail e m

theorem attach_quiet (d : Supports M D) (h : minor (M i) (M j) x y ≠ 0)
    (hv : v = x ∨ v = y) (old : v ∈ s → Mono M c v) (eq : c i = c j)
    (q : Quiet c (attach M D x y i j s v)) :
    ∀ k, M k v ≠ 0 → c k = c i := by
  intro k hk
  by_cases seen : v ∈ s
  · by_cases hi : M i v ≠ 0
    · exact old seen k i hk hi
    have hj : M j v ≠ 0 := by
      intro z
      push Not at hi
      apply h
      rcases hv with rfl|rfl <;> simp [minor,hi,z]
    exact (old seen k j hk hj).trans eq.symm
  · have m : spoke M x y i j k ∈ attach M D x y i j s v := by
      simp only [attach,seen, ↓reduceIte]
      exact List.mem_map_of_mem ((d.hit v k).mpr hk)
    have e := q _ m
    simp only [spoke] at e
    split at e
    · exact e
    · exact e.trans eq.symm

omit [DecidableEq K] [DecidableEq C] in
theorem mono_pair (hx : ∀ k, M k x ≠ 0 → c k = c i)
    (hy : ∀ k, M k y ≠ 0 → c k = c i) : Same M c x y := by
  intro a b ne
  by_cases z : M a x ≠ 0 ∨ M a y ≠ 0
  · have ca : c a = c i := z.elim (hx a) (hy a)
    have bx : M b x = 0 := by_contra fun nz => ne (ca.trans (hx b nz).symm)
    have by' : M b y = 0 := by_contra fun nz => ne (ca.trans (hy b nz).symm)
    simp [minor,bx,by']
  · push Not at z
    simp [minor,z.1,z.2]

theorem build_quiet (d : Supports M D) (q : Quiet c (build M D es).2) :
    (∀ v ∈ (build M D es).1, Mono M c v) ∧ ∀ p ∈ es, Same M c p.1 p.2 := by
  induction es with
  | nil => simp [build]
  | cons p es ih =>
    obtain ⟨x,y⟩ := p
    have spec := probe_spec d x y
    cases eq : probe M D x y with
    | none =>
      rw [eq] at spec
      simp only [build,eq] at q ⊢
      obtain ⟨hm,hs⟩ := ih q
      exact ⟨hm,fun p hp => (List.mem_cons.mp hp).elim
        (fun ep => ep.symm ▸ (show Same M c x y from fun a b _ => spec a b)) (hs p)⟩
    | some p =>
      obtain ⟨i,j⟩ := p
      rw [eq] at spec
      simp only [build,eq] at q ⊢
      simp only [Quiet,List.mem_cons,List.mem_append] at q
      obtain ⟨hm,hs⟩ := ih (fun e m => q e (.inr (.inr m)))
      have hit : c i = c j := q ⟨x,y,i,j⟩ (.inl rfl)
      have hx := attach_quiet d spec (.inl rfl) (hm x) hit (fun e m =>
        q e (.inr (.inl (.inl m))))
      have hy := attach_quiet d spec (.inr rfl) (hm y) hit (fun e m =>
        q e (.inr (.inl (.inr m))))
      constructor
      · simp only [Finset.mem_insert]
        rintro v (rfl|rfl|m)
        · exact fun a b ha hb => (hx a ha).trans (hx b hb).symm
        · exact fun a b ha hb => (hy a ha).trans (hy b hb).symm
        · exact hm v m
      · intro p m
        rcases List.mem_cons.mp m with rfl|mem
        · exact mono_pair hx hy
        · exact hs p mem

/-- Every child is charged at most twice its support, plus one. -/
theorem pool_total (D : C → List R) (h : (es.map Prod.fst).Nodup) :
    (es.map fun p => (pool D p.1 p.2).length).sum ≤
      2 * (∑ x ∈ (es.map Prod.fst).toFinset, (D x).length) + es.length := by
  induction es with
  | nil => simp
  | cons p es ih =>
    rw [List.map_cons,List.nodup_cons] at h
    specialize ih h.2
    have fresh : p.1 ∉ (es.map Prod.fst).toFinset := by simpa using h.1
    rw [List.map_cons,List.sum_cons,List.map_cons,List.toFinset_cons,
      Finset.sum_insert fresh,List.length_cons]
    have := pool_length D p.1 p.2
    omega

theorem build_length (M : R → C → K) (D : C → List R) (es : List (C × C)) :
    (build M D es).2.length ≤ es.length +
      ∑ v ∈ (build M D es).1, (D v).length := by
  induction es with
  | nil => simp [build]
  | cons p es ih =>
    obtain ⟨x,y⟩ := p
    cases eq : probe M D x y with
    | none =>
      simp only [build,eq,List.length_cons]
      omega
    | some p =>
      obtain ⟨i,j⟩ := p
      have ne : x ≠ y := by
        rintro rfl
        unfold probe at eq
        cases hp : (D x).head? with
        | none => simp [hp] at eq
        | some a =>
          have z' : (pool D x x).find? (fun k => decide (minor (M a) (M k) x x ≠ 0)) = none := by
            simp [List.find?_eq_none,minor]
          simp only [hp,z',Option.map_none,reduceCtorEq] at eq
      have step (s : Finset C) (v : C) :
          ∑ z ∈ insert v s, (D z).length =
            (attach M D x y i j s v).length + ∑ z ∈ s, (D z).length := by
        by_cases h : v ∈ s
        · simp [attach,h,Finset.insert_eq_of_mem h]
        · simp [attach,h,Finset.sum_insert h]
      have swap : attach M D x y i j (insert y (build M D es).1) x =
          attach M D x y i j (build M D es).1 x := by simp [attach,ne]
      simp only [build,eq,List.length_cons,List.length_append]
      rw [step,step,swap]
      omega

/-- Directed edges are retained in their true orientation. A dead boundary
vertex needs just one link to a live vertex, stored dead end first. -/
structure Covers (E : C → C → Prop) (M : R → C → K) (es : List (C × C)) : Prop where
  genuine : ∀ x y, (x,y) ∈ es → E x y
  paths : ∀ x y, E x y → Live M x → Live M y →
    Relation.EqvGen (active (fun i j => (i,j) ∈ es) M) x y
  border : ∀ x y, (E x y ∨ E y x) → ¬Live M x → Live M y →
    ∃ z, (x,z) ∈ es ∧ Live M z

variable {E : C → C → Prop}

omit [DecidableEq K] [DecidableEq C] in
theorem along {A : Type} {P : A → C → K} {b : A → B}
    (incl : ∀ z, Live M z → Live P z) (edges : ∀ p ∈ es, Same P b p.1 p.2)
    (path : Relation.EqvGen (active (fun i j => (i,j) ∈ es) M) x y) :
    x = y ∨ Live M x ∧ Live M y ∧ Same P b x y := by
  induction path with
  | rel x y h => exact .inr ⟨h.2.1,h.2.2,edges (x,y) h.1⟩
  | refl x => exact .inl rfl
  | symm x y _ ih =>
    rcases ih with rfl|⟨hx,hy,eq⟩
    · exact .inl rfl
    · exact .inr ⟨hy,hx,eq.symm⟩
  | trans x y z _ _ ih jh =>
    rcases ih with rfl|⟨hx,hy,eq⟩
    · exact jh
    rcases jh with rfl|⟨_,hz,eq'⟩
    · exact .inr ⟨hx,hy,eq⟩
    · exact .inr ⟨hx,hz,eq.trans eq' (incl y hy)⟩

omit [DecidableEq K] [DecidableEq C] in
theorem lives (h : minor (M i) (M j) x y ≠ 0) : Live M x ∧ Live M y := by
  constructor
  · by_contra hn
    unfold Live at hn
    push Not at hn
    exact h (by simp [minor,hn])
  · by_contra hn
    unfold Live at hn
    push Not at hn
    exact h (by simp [minor,hn])

/-- Exact preservation of every cut of the rows. The colors can already
factor through the identification of row labels. -/
theorem quiet_iff (d : Supports M D) (cover : Covers E M es) :
    Quiet c (build M D es).2 ↔ Bridge.Safe E M c := by
  constructor
  · intro q a b x y he ne
    have live := lives ne
    have path := cover.paths x y he live.1 live.2
    rcases along (fun _ h => h) (build_quiet d q).2 path with rfl|⟨_,_,eq⟩
    · exact (ne (sub_self _)).elim
    · exact by_contra fun diff => ne (eq a b diff)
  · intro safe e m
    obtain ⟨he,nz⟩ := build_valid d e m
    exact safe _ _ _ _ (cover.genuine _ _ he) nz

/-- Only actual non-loop edges survive identifying the row labels. -/
def emitted (l : List (Edge C R)) (label : R → B) (a b : B) : Prop :=
  a ≠ b ∧ ∃ e ∈ l, label e.i = a ∧ label e.j = b

def full (E : C → C → Prop) (M : R → C → K) (label : R → B) (a b : B) : Prop :=
  a ≠ b ∧ ∃ i j x y, label i = a ∧ label j = b ∧ E x y ∧ minor (M i) (M j) x y ≠ 0

omit [DecidableEq K] [DecidableEq C] in
theorem reach_color {r : B → B → Prop} {a b t : B} (h : Relation.EqvGen r a b) :
    Relation.EqvGen r t a = Relation.EqvGen r t b :=
  propext ⟨fun e => .trans _ _ _ e h,fun e => .trans _ _ _ e (.symm _ _ h)⟩

omit [DecidableEq K] [DecidableEq C] in
theorem reach_extend {r p : B → B → Prop} {a b : B}
    (f : ∀ x y, r x y → Relation.EqvGen p x y) (h : Relation.EqvGen r a b) :
    Relation.EqvGen p a b := by
  induction h with
  | rel x y e => exact f x y e
  | refl x => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

theorem components_iff (d : Supports M D) (cover : Covers E M es) (label : R → B) (a b : B) :
    Relation.EqvGen (emitted (build M D es).2 label) a b ↔
    Relation.EqvGen (full E M label) a b := by
  constructor
  · apply reach_extend
    rintro _ _ ⟨ne,e,m,rfl,rfl⟩
    have h := build_valid d e m
    exact .rel _ _ ⟨ne,e.i,e.j,e.x,e.y,rfl,rfl,cover.genuine _ _ h.1,h.2⟩
  · apply reach_extend
    rintro _ _ ⟨_,i,j,x,y,rfl,rfl,he,nz⟩
    let r := emitted (build M D es).2 label
    have q : Quiet (fun k => Relation.EqvGen r (label i) (label k)) (build M D es).2 := by
      intro e m
      by_cases aeq : label e.i = label e.j
      · exact congrArg (Relation.EqvGen r (label i)) aeq
      · exact reach_color (Relation.EqvGen.rel _ _ (r := r) ⟨aeq,e,m,rfl,rfl⟩)
    have h : Relation.EqvGen r (label i) (label i) = Relation.EqvGen r (label i) (label j) :=
      (quiet_iff d cover).mp q i j x y he nz
    exact h.mp (.refl _)

variable {u : C → K}

omit [DecidableEq K] [DecidableEq C] in
theorem dead_hit (cover : Covers E M es) (he : E x y ∨ E y x)
    (dx : ¬Live M x) (ly : Live M y) (h : u x ≠ 0) :
    Bridge.Hit (fun a b => (a,b) ∈ es) M u := by
  obtain ⟨z,m,k,hk⟩ := cover.border x y he dx ly
  exact ⟨k,x,z,m,triangular_minor h hk (by_contra fun nz => dx ⟨k,nz⟩)⟩

/- A full inactive witness exists iff there is a retained one. The path
argument only uses the active interior. A boundary hit is rerouted to
the saved live neighbor of its dead endpoint. -/
omit [DecidableEq K] [DecidableEq C] in
theorem hit_iff (cover : Covers E M es) :
    Bridge.Hit (fun a b => (a,b) ∈ es) M u ↔ Bridge.Hit E M u := by
  constructor
  · rintro ⟨i,x,y,m,nz⟩
    exact ⟨i,x,y,cover.genuine _ _ m,nz⟩
  · rintro ⟨i,x,y,he,ne⟩
    by_cases hx : Live M x
    · by_cases hy : Live M y
      · by_contra bad
        have safe := (safe_append _ _ _).mpr bad
        have inc (v : C) (l : Live M v) : Live (appendRow M u) v := by
          obtain ⟨k,hk⟩ := l
          exact ⟨some k,hk⟩
        have edges : ∀ p ∈ es, Same (appendRow M u) Option.isSome p.1 p.2 := by
          rintro ⟨a,b⟩ hp k l diff
          exact by_contra fun nz => diff (safe _ _ a b hp nz)
        rcases along inc edges (cover.paths x y he hx hy) with rfl|⟨_,_,s⟩
        · exact ne (sub_self _)
        · exact ne (s none (some i) Bool.false_ne_true)
      · have z : M i y = 0 := by_contra fun nz => hy ⟨i,nz⟩
        exact dead_hit cover (.inr he) hy hx (fun zz => ne (by simp [minor,z,zz]))
    · have z : M i x = 0 := by_contra fun nz => hx ⟨i,nz⟩
      have ly : Live M y := ⟨i,fun zz => ne (by simp [minor,z,zz])⟩
      exact dead_hit cover (.inl he) hx ly (fun zz => ne (by simp [minor,z,zz]))

end UMP.Shell.TreeTransfer
