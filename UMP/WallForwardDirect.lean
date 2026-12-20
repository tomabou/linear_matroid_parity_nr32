import UMP.WallForwardSignal

/-! # Direct arrays for the joint lower tape and complementary masks

All names entering a scan are already integer addresses. The physical
winner for each destination gives both the ordered next links and the
live mask. Thus the two queries reuse a single consumption of the bucket.
-/
namespace UMP.Shell.Chain.Probe.Front
open Finset

variable {d m : ℕ}

/-- A cell in the mask array stores the winners for the whole band,
accessed at an already computed physical address. -/
structure Trace (m : ℕ) where
  tape : Tape (Fin m)
  masks : Array (Position m → Bool)
  events : ℕ

def drive (code : Position m → Fin d) (es : ℕ → List (Fin d × Fin d))
    (ids : ℕ → List (Position m)) (p : ℕ) : ℕ → Trace m
  | 0 => ⟨⟨[(anchor _,anchor _)],[]⟩,#[],0⟩
  | i+1 =>
    let past := drive code es ids p i
    let xs := ids (p+i+1)
    let ys := past.tape.now.map Prod.fst
    let ls := es i
    let z := consume code ys (build ls)
    let next := xs.filterMap fun x => (z.1.get (code (swap x))).map (x,·)
    let live := fun x => (z.1.get (code x)).isSome
    ⟨⟨next,past.tape.history⟩,past.masks.push live,
      past.events + 2*d + 1 + 2*ls.length + 3*ys.length + 2*xs.length + z.2⟩

variable (code : Position m → Fin d) (es : ℕ → List (Fin d × Fin d))
    (ids : ℕ → List (Position m)) (p : ℕ)

theorem drive_le (l : ℕ) :
    let z := drive code es ids p l
    z.events + 3*z.tape.now.length ≤ 3 + (2*d+1)*l +
      3*(∑ i ∈ range l, (es i).length) + 5*(∑ i ∈ range l, (ids (p+i+1)).length) := by
  induction l with
  | zero => simp [drive]
  | succ i ih =>
    let q := drive code es ids p i
    let xs := ids (p+i+1)
    let ys := q.tape.now.map Prod.fst
    let z := consume code ys (build (es i))
    let next := xs.filterMap fun x => (z.1.get (code (swap x))).map (x,·)
    have width : next.length ≤ xs.length := List.length_filterMap_le _ _
    have used : z.2 ≤ (es i).length := (consume_le code ys _).trans_eq (build_load _)
    rw [sum_range_succ,sum_range_succ,Nat.mul_succ]
    change q.events + 2*d + 1 + 2*(es i).length + 3*ys.length + 2*xs.length + z.2 +
      3*next.length ≤ _
    change q.events + 3*q.tape.now.length ≤ _ at ih
    have len : ys.length = q.tape.now.length := List.length_map _
    dsimp only [xs] at *
    omega

theorem drive_size (l : ℕ) : (drive code es ids p l).masks.size = l := by
  induction l <;> simp_all [drive]

theorem drive_mask (l i : ℕ) (hi : i < l) :
    (drive code es ids p l).masks[i]? = some
      (fun x => (((drive code es ids p i).tape.now.map Prod.fst).find?
        fun y => decide ((code y,code x) ∈ es i)).isSome) := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [drive]
    simp only [Array.getElem?_push,drive_size]
    by_cases w : i < l
    · simp [w.ne,ih w]
    · have e : i = l := by omega
      subst i
      simp [consume_eq,build_mem]

variable {K : Type} [DecidableEq K] [Hashable K]
    (key : Position m → K) (ls : ℕ → List (K × K))

theorem drive_tape
    (occ : ∀ i x y, (code y,code x) ∈ es i ↔ (key y,key x) ∈ ls i) (l : ℕ) :
    (drive code es ids p l).tape = (walk key ls ids p l).1 := by
  induction l with
  | zero => rfl
  | succ i ih =>
    simp only [drive,walk,stage_eq,ih,links,consume_eq,build_mem,occ,Function.comp_apply]

theorem drive_flag
    (occ : ∀ i x y, (code y,code x) ∈ es i ↔ (key y,key x) ∈ ls i)
    (l i : ℕ) (hi : i < l) :
    (drive code es ids p l).masks[i]? = some
      (signal key (ls i) ((walk key ls ids p i).1.now.map Prod.fst)).1 := by
  rw [drive_mask _ _ _ _ l i hi,drive_tape code es ids p key ls occ]
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [signal_iff,List.find?_isSome,occ]

end UMP.Shell.Chain.Probe.Front
