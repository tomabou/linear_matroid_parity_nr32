import UMP.Problem

/-! # Ordered inversion of sparse adjacency lists

Each dictionary is built in a single pass. Two transposes restore a
prescribed physical order without sorting, even if the untrusted list of
keys contains repetitions and the hash map enumerates keys arbitrarily. -/
namespace UMP.Shell.Chain.Probe.Fiber

variable {K X : Type} [DecidableEq K] [Hashable K]

def bucket : List (K × X) → Std.HashMap K (List X)
  | [] => ∅
  | (k,x)::tail =>
    let d := bucket tail
    d.insert k (x :: d.getD k [])

def read (xs : List (K × X)) :=
  let d := bucket xs
  fun k => d.getD k []

theorem read_nil (k : K) : read ([] : List (K × X)) k = [] := by
  simp [read,bucket,Std.HashMap.getD_eq_getD_getElem?]

theorem read_cons (k h : K) (x : X) (xs : List (K × X)) :
    read ((h,x)::xs) k = if h = k then x :: read xs k else read xs k := by
  by_cases e : h = k <;> simp [read,bucket,Std.HashMap.getD_eq_getD_getElem?,
    Std.HashMap.getElem?_insert,e]

theorem read_mem (xs : List (K × X)) (k : K) (x : X) :
    x ∈ read xs k ↔ (k,x) ∈ xs := by
  induction xs with
  | nil => simp [read_nil]
  | cons a xs ih =>
    obtain ⟨y,v⟩ := a
    rw [read_cons]
    by_cases e : y = k
    · simp [e,ih]
    · simp [e,Ne.symm e,ih]

theorem read_nodup (xs : List (K × X)) (nd : xs.Nodup) (k : K) :
    (read xs k).Nodup := by
  induction xs with
  | nil => simp [read_nil]
  | cons a xs ih =>
    obtain ⟨y,v⟩ := a
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [read_cons]
    split
    · next e =>
      subst y
      exact List.nodup_cons.mpr ⟨mt (read_mem _ _ _).mp fresh,ih rest⟩
    · exact ih rest

theorem read_append (a b : List (K × X)) (k : K) :
    read (a ++ b) k = read a k ++ read b k := by
  induction a with
  | nil => simp [read_nil]
  | cons a xs ih =>
    obtain ⟨y,v⟩ := a
    rw [List.cons_append,read_cons,read_cons,ih]
    split <;> simp

theorem read_one (k : K) (ys : List K) (d : ys.Nodup) (x : X) :
    read (ys.map (fun i => (i,x))) k = if k ∈ ys then [x] else [] := by
  induction ys with
  | nil => simp [read_nil]
  | cons i ys ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp d
    rw [List.map_cons, read_cons, ih rest]
    by_cases e : i = k
    · subst i
      simp [fresh]
    · simp [e,Ne.symm e]

theorem read_total (ks : List K) (nk : ks.Nodup) (all : ∀ k, k ∈ ks)
    (xs : List (K × X)) :
    (ks.map (fun k => (read xs k).length)).sum = xs.length := by
  induction xs with
  | nil => simp [read_nil]
  | cons a xs ih =>
    obtain ⟨h,x⟩ := a
    have eq (i : K) : (read ((h,x)::xs) i).length =
        (read xs i).length + if h = i then 1 else 0 := by
      rw [read_cons]
      split <;> simp
    simp only [eq,List.length_cons,← List.sum_toFinset _ nk] at ih ⊢
    rw [Finset.sum_add_distrib,ih,Finset.sum_ite_eq]
    simp [all]

variable [DecidableEq X] [Hashable X]

def invert (xs : List X) (es : List (X × K)) :=
  let d := read es
  xs.flatMap fun x => (d x).map (fun y => (y,x))

omit [DecidableEq K] [Hashable K] in
theorem invert_length (xs : List X) (nx : xs.Nodup) (all : ∀ x, x ∈ xs)
    (es : List (X × K)) :
    (invert xs es).length = es.length := by
  simp only [invert,List.length_flatMap,List.length_map]
  exact read_total xs nx all es

theorem invert_read (xs : List X) (es : List (X × K)) (nd : es.Nodup) (k : K) :
    read (invert xs es) k = xs.filter fun x => decide ((x,k) ∈ es) := by
  induction xs with
  | nil => simp [invert,read_nil]
  | cons x xs ih =>
    change read (((read es x).map (fun y => (y,x))) ++ invert xs es) k = _
    rw [read_append,ih,read_one _ _ (read_nodup es nd x),List.filter_cons]
    by_cases e : (x,k) ∈ es <;> simp [read_mem,e]

omit [DecidableEq K] [Hashable K] in
theorem invert_nodup (xs : List X) (nx : xs.Nodup) (es : List (X × K)) (nd : es.Nodup) :
    (invert xs es).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun x _ => (read_nodup es nd x).map
    (fun _ _ eq => congrArg Prod.fst eq),?_⟩
  apply nx.imp
  intro x y ne z mx my
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mx
  obtain ⟨_,_,e⟩ := List.mem_map.mp my
  exact ne (congrArg Prod.snd e.symm)

end UMP.Shell.Chain.Probe.Fiber
