import UMP.WallFiberProbe

/-! # A stable two-pass compressed support builder

Read each candidate port pair twice, once per row bit. The result has
the exact reference order on both sides. The counter charges dictionary
requests and numerical tests, including unsuccessful probes. It counts
an insertion or lookup once, without assigning unit RAM cost to hashing. -/
namespace UMP.Shell.Chain.Probe.Fiber

structure Output (R C : Type) where
  rows : R → List C
  cols : C → List R
  work : ℕ

variable {R C W F : Type} [Zero F] [DecidableEq F]
    [DecidableEq R] [DecidableEq C] [DecidableEq W] [Hashable R] [Hashable C]
    [Hashable W] (A : R → C → F) (row : R → W) (col : C → W) (flag vr : R → Bool)
    (vc : C → Bool) (rs : List R) (cs : List C) (es : List (W × W))

/-- Work charges up to two requests per representative at dictionary
construction, plus one retrieval per representative in the transposes.
Each trial pays for two lookups and a nonzero test. Each success pays an
insertion into the deduplication map. Each distinct emitted pair pays for
enumeration and two requests at each of three bucket insertions. -/
def build : Output R C :=
  let raw := hits A row col flag vr vc rs cs es
  let q := unique raw
  let first := read q
  let ss := rs.flatMap fun y => (first y).map fun x => (x,y)
  let cols := read ss
  let tt := cs.flatMap fun x => (cols x).map fun y => (y,x)
  let rows := read tt
  ⟨rows,cols,3*(rs.length+cs.length)+6*es.length+raw.length+3*q.length+
    2*ss.length+2*tt.length⟩

theorem build_spec (nr : rs.Nodup) (nc : cs.Nodup) (ar : ∀ y, y ∈ rs) (ac : ∀ x, x ∈ cs)
    (ir : ∀ y z, vr y = true → vr z = true → row y = row z → flag y = flag z → y = z)
    (ic : ∀ x z, vc x = true → vc z = true → col x = col z → x = z)
    (cov : ∀ y x, A y x ≠ 0 → vr y = true ∧ vc x = true ∧ (row y,col x) ∈ es) :
    let b := build A row col flag vr vc rs cs es
    b.rows = (fun y => cs.filter fun x => decide (A y x ≠ 0)) ∧
    b.cols = (fun x => rs.filter fun y => decide (A y x ≠ 0)) ∧
    b.work ≤ 3*(rs.length+cs.length) + 24*es.length ∧
    (rs.map (fun y => (b.rows y).length)).sum ≤ 2*es.length ∧
    (cs.map (fun x => (b.cols x).length)).sum ≤ 2*es.length := by
  let raw := hits A row col flag vr vc rs cs es
  let q := unique raw
  let ss := invert rs q
  let tt := invert cs ss
  have nd : q.Nodup := unique_nodup raw
  have sn : ss.Nodup := invert_nodup rs nr q nd
  have lookup (x : C) : read ss x = rs.filter fun y => decide (A y x ≠ 0) := by
    rw [show ss = invert rs q from rfl,invert_read _ _ nd]
    apply List.filter_congr
    intro y _
    simp only [q,raw,unique_mem,hits_mem A row col flag vr vc rs cs es ar ac ir ic cov]
  have hl : raw.length ≤ 2*es.length := hits_le A row col flag vr vc rs cs es
  have ql : q.length ≤ raw.length := unique_length raw
  have sl : ss.length = q.length := invert_length rs nr ar q
  have tl : tt.length = ss.length := invert_length cs nc ac ss
  refine ⟨?_,funext lookup,?_,?_,?_⟩
  · funext y
    change read (invert cs ss) y = _
    rw [invert_read _ _ sn]
    apply List.filter_congr
    intro x _
    simp only [← read_mem ss x y,lookup,List.mem_filter,ar y,true_and,decide_eq_true_eq]
  · change 3*(rs.length+cs.length)+6*es.length+raw.length+3*q.length+
      2*ss.length+2*tt.length ≤ _
    omega
  · exact (read_total rs nr ar tt).le.trans (by omega)
  · exact (read_total cs nc ac ss).le.trans (by omega)

end UMP.Shell.Chain.Probe.Fiber
