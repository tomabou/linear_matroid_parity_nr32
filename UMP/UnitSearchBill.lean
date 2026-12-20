import UMP.UnitSearchRun
import UMP.UnitCompress

/-! # Total work of an HI invocation

Every visited upper row has a permanent slot in the final list of
one level. Global uniqueness, including retired labels, bounds the
row loop controls by the number of vertices in each round.
-/
namespace UMP.UnitSearch.Scope
open HI HI.Config HI.Reverse HI.Reverse.Heads HI.Meter HI.Model Finset

variable {V F : Type} [Fintype V] {v : VL V} {base : V → Bool} {k q : ℕ}

theorem total (a : v.Good base) (k : ℕ) :
    (∑ i ∈ range (k+1), v.size (k+1+i)) ≤ Fintype.card V := by
  let I := (i : Fin (k+1)) × Fin (v.size (k+1+i.val))
  let f : I → V := fun z => (v.bucket (k+1+z.1.val))[z.2.val]
  have spec (z : I) : v.read (k+1+z.1.val) z.2.val = some (f z) :=
    List.getElem?_eq_getElem z.2.isLt
  have inj : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,w⟩ eq
    obtain ⟨e,h⟩ := a.injective ((spec ⟨i,u⟩).trans (congrArg some eq)) (spec ⟨j,w⟩)
    have ij : i = j := Fin.ext (Nat.add_left_cancel e)
    subst j
    rw [show u = w from Fin.ext h]
  rw [← Fin.sum_univ_eq_sum_range (fun i => v.size (k+1+i))]
  simpa [I,Fintype.card_sigma] using
    Fintype.card_le_of_injective f inj

variable [DecidableEq V] [Field F] [DecidableEq F] {D : Scope V F}

structure Size (D : Scope V F) (q : ℕ) : Prop where
  pos : 0 < D.r
  rank : D.r ≤ 2*D.n
  width : Fintype.card V ≤ 16*D.n
  depth : D.a = UnitAlphabet.depth q D.r

omit [DecidableEq V] [Field F] [DecidableEq F] in
theorem round_le (d : Size D q) (endp : v.Good base) (eq : D.sizes = v.size) (le : k ≤ D.r) :
    roundCost D k ≤ 8000*D.n := by
  have t := total endp k
  have w := endp.cap (p := k)
  have := d.width
  have := d.rank
  have := d.pos
  unfold roundCost topCost
  rw [eq,sum_add_distrib,← mul_sum,sum_const,card_range,smul_eq_mul]
  omega

omit [DecidableEq V] [Field F] [DecidableEq F] in
theorem controls (d : Size D q) (endp : v.Good base) (eq : D.sizes = v.size) (le : k ≤ D.r) :
    (∑ i ∈ range k, roundCost D i) + 32*(k+1) ≤ 8100*(D.n*D.r) := by
  have hr := d.pos
  have hn : 0 < D.n := by have := d.rank; omega
  have h := Finset.sum_le_sum (s := range k) fun i m =>
    round_le d endp eq ((mem_range.mp m).le.trans le)
  rw [sum_const,card_range,smul_eq_mul] at h
  have : k*(8000*D.n) ≤ 8000*(D.n*D.r) := by
    rw [mul_left_comm, mul_comm k]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)
  have := Nat.le_mul_of_pos_left D.r hn
  omega

omit [DecidableEq V] [Field F] [DecidableEq F] in
theorem bank_fee (d : Size D q) :
    (tariff D.r D.a + 16*D.a)*Fintype.card V ≤ 2000000*(q+1)*(D.n*D.r) := by
  have h : tariff D.r D.a + 16*D.a ≤ 125000*(q+1)*D.r := by
    unfold tariff
    rw [d.depth,UnitAlphabet.depth]
    nlinarith only [d.pos,Nat.zero_le (q*D.r)]
  exact (Nat.mul_le_mul h d.width).trans_eq (by ring)

theorem charge (ok : D.Valid) (d : Size D q) (le : k ≤ D.r)
    (ends : D.E = (Heads.measured ok.sorted D.M k).1.state.2)
    (queues : D.sizes = (Heads.measured ok.sorted D.M k).1.state.1.1.vl.size)
    (probes : (Heads.measured ok.sorted D.M k).2 ≤ 3*(2*D.n)*D.r)
    (steps : (Heads.measured ok.sorted D.M k).1.state.1.2.length ≤ 2*D.n)
    (sides : Online.budget D.n D.r (Heads.measured ok.sorted D.M k).1.state.1.2 ≤ 8*(D.n*D.r)) :
    let v := machine D.layout D.M k
    let w := Heads.measured ok.sorted D.M k
    D.Outcome k v.1 w.1 ∧ v.2 ≤ 2200000*(q+1)*(D.n*D.r) := by
  have pre : D.before (Heads.measured ok.sorted D.M k).1.state := ⟨⟨[],ends⟩,queues.ge⟩
  obtain ⟨p,h⟩ := sim ok le pre
  refine ⟨p,?_⟩
  obtain ⟨⟨i,rd⟩,ctx⟩ := p.state
  have ctl := controls d (ok.inv.core _ ctx).good queues le
  have cr := (credit_le (s := (Heads.measured ok.sorted D.M k).1.state.1.1)
    (r := D.r) _ ok.cap rd.fit.good).trans (bank_fee d)
  have := Nat.le_mul_of_pos_right D.n d.pos
  rw [← mul_assoc,show 3*2 = (6:ℕ) by decide,mul_assoc] at probes
  unfold funds at h
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at cr ⊢
  omega

end UMP.UnitSearch.Scope
