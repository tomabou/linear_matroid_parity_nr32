import UMP.WallForwardBuckets

/-! # Compact local addresses and the exact first-winner operation

Names on the two sides are numbered independently. A missing address
has number zero, which cannot be the number of any retained edge.
Map calls here are events, with neither key construction nor the
internal implementation of hashing charged as machine instructions. -/
namespace UMP.Shell.Chain.Probe.Front
variable {X K : Type} [DecidableEq K] [Hashable K]

def directory : List K → ℕ × Std.HashMap K ℕ
  | [] => (0,∅)
  | a :: xs =>
    let z := directory xs
    (z.1+1,z.2.insert a (z.1+1))

theorem directory_size (xs : List K) : (directory xs).1 = xs.length := by
  induction xs <;> simp_all [directory]

theorem directory_at (xs : List K) (k : K) :
    ((directory xs).2.getD k 0) + xs.idxOf k = xs.length := by
  induction xs with
  | nil => simp [directory,Std.HashMap.getD_eq_getD_getElem?]
  | cons a xs ih =>
    simp only [directory,Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_insert,
      beq_iff_eq,directory_size,List.length_cons] at *
    by_cases e : a = k
    · simp [e]
    · simp [e]
      omega

def encode (xs : List K) : K → Fin (xs.length+1) :=
  let book := (directory xs).2
  fun k => ⟨book.getD k 0,Nat.lt_succ_of_le (by
    have c := directory_at xs k
    dsimp only [book]
    omega)⟩

theorem encode_inj (xs : List K) (a k : K) (ha : a ∈ xs) :
    encode xs a = encode xs k ↔ a = k := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  apply (List.idxOf_inj ha).mp
  have hl := directory_at xs a
  have hr := directory_at xs k
  have eq : (directory xs).2.getD a 0 = (directory xs).2.getD k 0 := congrArg Fin.val h
  omega

def src (es : List (K × K)) : K → Fin (es.length+1) :=
  let code := encode (es.map Prod.fst)
  fun k => ⟨(code k).val,by simpa [code] using (code k).isLt⟩

def dst (es : List (K × K)) : K → Fin (es.length+1) :=
  let code := encode (es.map Prod.snd)
  fun k => ⟨(code k).val,by simpa [code] using (code k).isLt⟩

theorem edge_mem (es : List (K × K)) (a b : K) :
    (src es a,dst es b) ∈ es.map (Prod.map (src es) (dst es)) ↔ (a,b) ∈ es := by
  refine ⟨?_,fun m => List.mem_map.mpr ⟨_,m,rfl⟩⟩
  rintro mem
  obtain ⟨⟨i,j⟩,m,e⟩ := List.mem_map.mp mem
  have l : i = a := (encode_inj (es.map Prod.fst) i a
      (List.mem_map.mpr ⟨_,m,rfl⟩)).mp
    (Fin.ext (congrArg (fun z => z.1.val) e))
  have r : j = b := (encode_inj (es.map Prod.snd) j b
      (List.mem_map.mpr ⟨_,m,rfl⟩)).mp
    (Fin.ext (congrArg (fun z => z.2.val) e))
  rwa [← l,← r]

/-- Each side has one vector of size e+1. The event count charges
two directory insertions, two address lookups, one read and one write
per edge, three operations per source, two per target, both vector fills
and the actual number of advertisements, including overwritten ones. -/
def stage (U V : X → K) (es : List (K × K)) (xs ys : List X) : List (X × X) × ℕ :=
  let s := src es
  let d := dst es
  let z := consume (s ∘ U) ys (build (es.map (Prod.map s d)))
  (xs.filterMap (fun x => (z.1.get (d (V x))).map (x,·)),
    8*es.length + 2 + 3*ys.length + 2*xs.length + z.2)

theorem stage_eq (U V : X → K) (es : List (K × K)) (xs ys : List X) :
    (stage U V es xs ys).1 =
      links xs ys (fun x y => decide ((U y,V x) ∈ es)) := by
  simp only [stage,links,consume_eq,Function.comp_apply,build_mem,edge_mem]

theorem stage_le (U V : X → K) (es : List (K × K)) (xs ys : List X) :
    (stage U V es xs ys).2 ≤ 9*es.length + 2 + 3*ys.length + 2*xs.length := by
  have h := consume_le (src es ∘ U) ys (build (es.map (Prod.map (src es) (dst es))))
  rw [build_load,List.length_map] at h
  dsimp only [stage]
  omega

end UMP.Shell.Chain.Probe.Front
