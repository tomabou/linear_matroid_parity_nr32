import UMP.ShellTreeTransfer

/-!
# Sparse inactive-row queries on a retained forest

Tabulate at most two active rows per edge. Store each incidence only if
the opposite endpoint is live. Scan the lists at the nonzeros of the
new row and stop on the first hit. Every failed incidence then has
both ends in the new support. Charge it to its child, at most twice.

The counter measures inspected incidences. The table is represented
extensionally and no bound on the running time of Lean's function
updates or on the implementing RAM program is asserted.
-/

namespace UMP.Shell.TreeTransfer
open UMP.Restore UMP.Connect UMP.Shell.HubCut

variable {K R C : Type} [Field K] {M : R → C → K} {D : C → List R}
  {x y v : C} {u : C → K} {es : List (C × C)} {E : C → C → Prop}

structure Ticket (C R : Type) where
  x : C
  y : C
  rows : List R
  deriving Repr

structure Answer (C R : Type) where
  x : C
  y : C
  row : R
  deriving Repr

def Correct (E : C → C → Prop) (M : R → C → K) (u : C → K) (a : Answer C R) :=
  E a.x a.y ∧ minor u (M a.row) a.x a.y ≠ 0

def Incidence (M : R → C → K) (x y v : C) :=
  (v = x ∧ Live M y) ∨ (v = y ∧ Live M x)

variable [DecidableEq K]

def pivots (M : R → C → K) (D : C → List R) (x y : C) : List R :=
  match probe M D x y with
  | some (a,b) => [a,b]
  | none => (D x).head?.toList ++ (D y).head?.toList

def ticket (M : R → C → K) (D : C → List R) (x y : C) : Ticket C R :=
  ⟨x,y,pivots M D x y⟩

theorem pivots_length (M : R → C → K) (D : C → List R) (x y : C) :
    (pivots M D x y).length ≤ 2 := by
  unfold pivots
  split
  · simp
  · cases (D x).head? <;> cases (D y).head? <;> simp

omit [DecidableEq K] in
theorem leader (d : Supports M D) (hx : Live M x) :
    ∃ i, i ∈ (D x).head?.toList ∧ M i x ≠ 0 := by
  cases e : (D x).head? with
  | none =>
    obtain ⟨a,h⟩ := hx
    simpa [List.head?_eq_none_iff.mp e] using (d.hit x a).mpr h
  | some i => exact ⟨i,by simp,(d.hit x i).mp (List.mem_of_mem_head? e)⟩

theorem pivots_complete (d : Supports M D) {a : R} (nz : minor u (M a) x y ≠ 0) :
    ∃ i ∈ pivots M D x y, minor u (M i) x y ≠ 0 := by
  have nzU : u x ≠ 0 ∨ u y ≠ 0 := by
    by_contra h
    push Not at h
    exact nz (by simp [minor,h.1,h.2])
  have s := probe_spec d x y
  unfold pivots
  cases eq : probe M D x y with
  | some p =>
    obtain ⟨i,j⟩ := p
    rw [eq] at s
    rcases one_partner s nzU with h|h
    · exact ⟨i,by simp,h⟩
    · exact ⟨j,by simp,h⟩
  | none =>
    rw [eq] at s
    have exists_leader : ∃ i ∈ (D x).head?.toList ++ (D y).head?.toList,
        M i x ≠ 0 ∨ M i y ≠ 0 := by
      by_cases hx : Live M x
      · obtain ⟨i,m,h⟩ := leader d hx
        exact ⟨i,List.mem_append.mpr (.inl m),.inl h⟩
      · have z : M a x = 0 := by_contra fun e => hx ⟨a,e⟩
        have hy : Live M y := ⟨a,fun e => nz (by simp [minor,z,e])⟩
        obtain ⟨i,m,h⟩ := leader d hy
        exact ⟨i,List.mem_append.mpr (.inr m),.inr h⟩
    obtain ⟨i,m,h⟩ := exists_leader
    have q := (one_partner nz h).resolve_right (fun e => e (s i a))
    exact ⟨i,m,by rw [minor_swap]; exact neg_ne_zero.mpr q⟩

def inspect (M : R → C → K) (u : C → K) (t : Ticket C R) : Option (Answer C R) :=
  (t.rows.find? (fun i => decide (minor u (M i) t.x t.y ≠ 0))).map
    (fun i => ⟨t.x,t.y,i⟩)

theorem inspect_spec (d : Supports M D) (he : E x y) (u : C → K) :
    match inspect M u (ticket M D x y) with
    | none => ∀ a, minor u (M a) x y = 0
    | some a => Correct E M u a := by
  unfold inspect ticket
  dsimp only
  cases e : (pivots M D x y).find? (fun i => decide (minor u (M i) x y ≠ 0)) with
  | none =>
    intro a
    by_contra hn
    obtain ⟨i,m,h⟩ := pivots_complete d hn
    exact List.find?_eq_none.mp e i m (decide_eq_true h)
  | some i =>
    exact ⟨he,by simpa using List.find?_some e⟩

omit [DecidableEq K] in
theorem internal_fail (hv : Incidence M x y v) (nz : u v ≠ 0)
    (no : ∀ a, minor u (M a) x y = 0) : u x ≠ 0 ∧ u y ≠ 0 := by
  rcases hv with ⟨rfl,k,hk⟩|⟨rfl,k,hk⟩
  · exact ⟨nz,fun z => (mul_ne_zero nz hk) (by simpa [minor,z] using no k)⟩
  · exact ⟨fun z => (mul_ne_zero nz hk) (by simpa [minor,z] using no k),nz⟩

variable [DecidableEq C]

abbrev Table (C R : Type) := C → List (Ticket C R)

def register (T : Table C R) (v : C) (t : Ticket C R) : Table C R :=
  Function.update T v (t :: T v)

def install (D : C → List R) (T : Table C R) (t : Ticket C R) : Table C R :=
  let T' := if (D t.y).isEmpty then T else register T t.x t
  if (D t.x).isEmpty then T' else register T' t.y t

def prepare (M : R → C → K) (D : C → List R) : List (C × C) → Table C R
  | [] => fun _ => []
  | (x,y)::es => install D (prepare M D es) (ticket M D x y)

theorem register_mem (T : Table C R) (x v : C) (t f : Ticket C R) :
    t ∈ register T x f v ↔ (v = x ∧ t = f) ∨ t ∈ T v := by
  by_cases h : v = x
  · subst v
    simp [register]
  · simp [register,h]

omit [DecidableEq K] in
theorem install_mem (d : Supports M D) (T : Table C R) (v : C) (t f : Ticket C R) :
    t ∈ install D T f v ↔ (t = f ∧ Incidence M f.x f.y v) ∨ t ∈ T v := by
  have live (z) : Live M z ↔ ¬ (D z).isEmpty = true := by
    simp only [Live,← d.hit,List.isEmpty_iff]
    cases D z <;> simp
  unfold install
  split <;> split <;> simp only [register_mem,Incidence,live] <;> tauto

theorem prepare_mem (d : Supports M D) (t : Ticket C R) (v : C) :
    t ∈ prepare M D es v ↔
      ∃ x y, (x,y) ∈ es ∧ t = ticket M D x y ∧ Incidence M x y v := by
  induction es with
  | nil => simp [prepare]
  | cons p es ih =>
    obtain ⟨x,y⟩ := p
    rw [prepare,install_mem d,ih]
    simp only [ticket,List.mem_cons,Prod.mk.injEq]
    constructor
    · rintro (⟨eq,h⟩|⟨a,b,m,e,h⟩)
      · exact ⟨x,y,.inl ⟨rfl,rfl⟩,eq,h⟩
      · exact ⟨a,b,.inr m,e,h⟩
    · rintro ⟨a,b,(⟨rfl,rfl⟩|m),e,h⟩
      · exact .inl ⟨e,h⟩
      · exact .inr ⟨a,b,m,e,h⟩

def internal (u : C → K) (t : Ticket C R) :=
  decide (u t.x ≠ 0 ∧ u t.y ≠ 0)

def mass (u : C → K) (T : Table C R) (S : List C) :=
  (S.map fun v => ((T v).filter (internal u)).length).sum

def scan (M : R → C → K) (u : C → K) :
    List (Ticket C R) → ℕ × Option (Answer C R)
  | [] => (0,none)
  | t::ts =>
    match inspect M u t with
    | some a => (1,some a)
    | none =>
      let r := scan M u ts
      (r.1 + 1,r.2)

def query (M : R → C → K) (T : Table C R) (u : C → K) :
    List C → ℕ × Option (Answer C R)
  | [] => (0,none)
  | v::vs =>
    let r := scan M u (T v)
    match r.2 with
    | some a => (r.1,some a)
    | none =>
      let q := query M T u vs
      (r.1 + q.1,q.2)

omit [DecidableEq C] in
theorem scan_spec (d : Supports M D) (nz : u v ≠ 0)
    {l : List (Ticket C R)}
    (good : ∀ t ∈ l, ∃ x y, E x y ∧ t = ticket M D x y ∧ Incidence M x y v) :
    match (scan M u l).2 with
    | none => (∀ t ∈ l, ∀ a, minor u (M a) t.x t.y = 0) ∧
        (scan M u l).1 ≤ (l.filter (internal u)).length
    | some a => Correct E M u a ∧
        (scan M u l).1 ≤ (l.filter (internal u)).length + 1 := by
  induction l with
  | nil => simp [scan]
  | cons t ts ih =>
    specialize ih (fun f m => good f (List.mem_cons_of_mem _ m))
    obtain ⟨x,y,e,rfl,inc⟩ := good t (List.mem_cons_self ..)
    have spec := inspect_spec d e u
    cases h : inspect M u (ticket M D x y) with
    | some a =>
      rw [h] at spec
      simp only [scan,h]
      exact ⟨spec,by omega⟩
    | none =>
      rw [h] at spec
      have hit : internal u (ticket M D x y) = true :=
        decide_eq_true (internal_fail inc nz spec)
      simp only [scan,h,List.filter_cons,hit, ↓reduceIte,List.length_cons]
      cases q : (scan M u ts).2 with
      | none =>
        rw [q] at ih
        obtain ⟨clear,le⟩ := ih
        refine ⟨?_,by omega⟩
        intro t m
        rcases List.mem_cons.mp m with rfl|mem
        · exact spec
        · exact clear t mem
      | some a =>
        rw [q] at ih
        obtain ⟨ok,le⟩ := ih
        exact ⟨ok,by omega⟩

variable {S : List C}

theorem query_spec (d : Supports M D) (sub : ∀ v ∈ S, u v ≠ 0) :
    match (query M (prepare M D es) u S).2 with
    | none =>
      (∀ v ∈ S, ∀ t ∈ prepare M D es v, ∀ a, minor u (M a) t.x t.y = 0) ∧
      (query M (prepare M D es) u S).1 ≤ mass u (prepare M D es) S
    | some a => Correct (fun x y => (x,y) ∈ es) M u a ∧
      (query M (prepare M D es) u S).1 ≤ mass u (prepare M D es) S + 1 := by
  induction S with
  | nil => simp [query,mass]
  | cons v vs ih =>
    specialize ih (fun z m => sub z (List.mem_cons_of_mem _ m))
    have spec := scan_spec (E := fun x y => (x,y) ∈ es) d (sub v (List.mem_cons_self ..))
      (l := prepare M D es v) (fun t m => (prepare_mem d t v).mp m)
    have step : mass u (prepare M D es) (v::vs) =
        ((prepare M D es v).filter (internal u)).length + mass u (prepare M D es) vs := by
      simp [mass]
    cases h : (scan M u (prepare M D es v)).2 with
    | some a =>
      rw [h] at spec
      obtain ⟨ok,le⟩ := spec
      simp only [query,h,step]
      exact ⟨ok,by omega⟩
    | none =>
      rw [h] at spec
      obtain ⟨clear,le⟩ := spec
      simp only [query,h,step]
      cases e : (query M (prepare M D es) u vs).2 with
      | some a =>
        rw [e] at ih
        obtain ⟨ok,le'⟩ := ih
        exact ⟨ok,by omega⟩
      | none =>
        rw [e] at ih
        obtain ⟨clear',le'⟩ := ih
        refine ⟨?_,by omega⟩
        intro z m
        rcases List.mem_cons.mp m with rfl|mem
        · exact clear
        · exact clear' z mem

theorem mass_register (u : C → K) (nd : S.Nodup) (T : Table C R) (v : C)
    (t : Ticket C R) :
    mass u (register T v t) S =
      mass u T S + if v ∈ S ∧ internal u t then 1 else 0 := by
  unfold mass
  induction S with
  | nil => simp
  | cons w ws ih =>
    rw [List.nodup_cons] at nd
    by_cases eq : w = v
    · subst w
      have old : (ws.map fun z => ((register T v t z).filter (internal u)).length) =
          (ws.map fun z => ((T z).filter (internal u)).length) := by
        apply List.map_congr_left
        intro z m
        have ne : z ≠ v := by rintro rfl; exact nd.1 m
        simp [register,ne]
      simp only [List.map_cons,List.sum_cons,old]
      cases h : internal u t <;> simp [register,h]
      omega
    · specialize ih nd.2
      have same : register T v t w = T w := by simp [register,eq]
      simp only [List.map_cons,List.sum_cons,same,ih,List.mem_cons,Ne.symm eq,false_or]
      omega

theorem mass_install (u : C → K) (nd : S.Nodup) (D : C → List R) (T : Table C R)
    (t : Ticket C R) :
    mass u (install D T t) S ≤ mass u T S + if u t.x ≠ 0 then 2 else 0 := by
  unfold install
  by_cases nz : u t.x ≠ 0
  · rw [ite_eq_left nz]
    split <;> split <;> simp only [mass_register u nd] <;> (try split_ifs) <;> omega
  · have fail : internal u t = false := by simp [internal,nz]
    rw [ite_eq_right nz]
    split <;> split <;> simp [mass_register u nd,fail]

theorem mass_prepare (u : C → K) (nd : S.Nodup) (M : R → C → K) (D : C → List R)
    (es : List (C × C)) :
    mass u (prepare M D es) S ≤
      2 * ((es.map Prod.fst).filter (fun x => decide (u x ≠ 0))).length := by
  induction es with
  | nil => simp [mass,prepare]
  | cons p es ih =>
    obtain ⟨x,y⟩ := p
    have h := mass_install u nd D (prepare M D es) (ticket M D x y)
    rw [prepare,List.map_cons,List.filter_cons]
    change mass u (install D (prepare M D es) (ticket M D x y)) S ≤
      mass u (prepare M D es) S + (if u x ≠ 0 then 2 else 0) at h
    by_cases nz : u x ≠ 0
    · rw [ite_eq_left nz] at h
      rw [ite_eq_left (decide_eq_true nz),List.length_cons]
      omega
    · rw [ite_eq_right nz] at h
      rw [ite_eq_right (fun e => nz (of_decide_eq_true e))]
      omega

theorem mass_bound (nd : S.Nodup) (sub : ∀ x, u x ≠ 0 → x ∈ S)
    (forest : (es.map Prod.fst).Nodup) (M : R → C → K) (D : C → List R) :
    mass u (prepare M D es) S ≤ 2 * S.length := by
  apply (mass_prepare u nd M D es).trans
  apply Nat.mul_le_mul_left
  apply List.Nodup.length_le_of_subset (forest.filter _)
  intro x m
  exact sub x (of_decide_eq_true (List.mem_filter.mp m).2)

omit [DecidableEq K] [DecidableEq C] in
theorem incident_of_minor {a : R} (nz : minor u (M a) x y ≠ 0) :
    ∃ v, u v ≠ 0 ∧ Incidence M x y v := by
  by_cases yes : u x ≠ 0 ∧ M a y ≠ 0
  · exact ⟨x,yes.1,.inl ⟨rfl,a,yes.2⟩⟩
  · have z : u x * M a y = 0 := by
      by_contra h
      exact yes ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
    have h : u y * M a x ≠ 0 := fun e => nz (by simp [minor,z,e])
    exact ⟨y,left_ne_zero_of_mul h,.inr ⟨rfl,a,right_ne_zero_of_mul h⟩⟩

/-- The very execution exhibiting a retained witness or certifying global
absence tests at most twice the support size plus one incidences, each
with at most two candidates. A boundary link is oriented from its dead end. -/
theorem query_forest (d : Supports M D) (cover : Covers E M es)
    (forest : (es.map Prod.fst).Nodup) (nd : S.Nodup)
    (support : ∀ v, v ∈ S ↔ u v ≠ 0) :
    (query M (prepare M D es) u S).1 ≤ 2 * S.length + 1 ∧
      match (query M (prepare M D es) u S).2 with
      | none => ¬ Bridge.Hit E M u
      | some a => (a.x,a.y) ∈ es ∧ Correct E M u a := by
  have spec := query_spec (es := es) d (fun v => (support v).mp)
  have bound := mass_bound nd (fun v => (support v).mpr) forest M D
  cases h : (query M (prepare M D es) u S).2 with
  | some a =>
    rw [h] at spec
    obtain ⟨⟨he,nz⟩,le⟩ := spec
    exact ⟨by omega,he,cover.genuine _ _ he,nz⟩
  | none =>
    rw [h] at spec
    obtain ⟨clear,le⟩ := spec
    refine ⟨by omega,?_⟩
    intro hit
    obtain ⟨a,x,y,m,nz⟩ := (hit_iff cover).mpr hit
    obtain ⟨v,nonzero,inc⟩ := incident_of_minor nz
    have mem := (prepare_mem (es := es) d (ticket M D x y) v).mpr ⟨x,y,m,rfl,inc⟩
    exact nz (clear v ((support v).mpr nonzero) _ mem a)

end UMP.Shell.TreeTransfer
