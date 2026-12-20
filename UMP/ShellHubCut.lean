import UMP.ShellLiveWitness

/-!
# Recovering a colored minor by one binary cut query (§7.3)

For nonzero columns, absence of a minor on differently colored rows is
transitive. Comparing each column with its own component name therefore
gives one bit per column. Any actual edge crossing those bits yields a
minor, and no crossing rules out every such minor. No full list of
uncompressed forest edges is needed.
-/

namespace UMP.Shell.HubCut
open UMP.Restore UMP.Connect UMP.Connect.Tower

variable {K R C B : Type} [Field K] {M : R → C → K} {c : R → B} {x y z : C}

/-- A pair of columns which cannot witness a crossing of the given row colors. -/
def Same (M : R → C → K) (c : R → B) (x y : C) : Prop :=
  ∀ a b, c a ≠ c b → minor (M a) (M b) x y = 0

theorem Same.refl (M : R → C → K) (c : R → B) (x : C) : Same M c x x :=
  fun _ _ _ => sub_self _

theorem Same.symm (e : Same M c x y) : Same M c y x :=
  fun i j ne => sub_eq_zero.mpr (sub_eq_zero.mp (e i j ne)).symm

/-- If the middle column is zero on both proposed witness rows, a nonzero
coordinate of that column forces one of the witness rows to vanish. -/
theorem Same.trans (e : Same M c x y) (f : Same M c y z) (hy : Live M y) :
    Same M c x z := by
  intro i j ne
  obtain ⟨a,ha⟩ := hy
  have drop (b : R) (h : M b y = 0) (diff : c b ≠ c a) :
      M b x = 0 ∧ M b z = 0 := by
    constructor
    · exact (mul_eq_zero.mp (show M b x * M a y = 0 by
        simpa [minor,h] using e b a diff)).resolve_right ha
    · exact (mul_eq_zero.mp (show M b z * M a y = 0 by
        simpa [minor,h] using f.symm b a diff)).resolve_right ha
  by_cases hit : M i y ≠ 0 ∨ M j y ≠ 0
  · by_contra bad
    rcases one_partner (x := fun b => M b x) (y := fun b => M b z)
      (u := fun b => M b y) (i := i) (j := j)
      (by simpa only [minor,mul_comm] using bad) hit with h|h
    · exact h (by simpa only [minor,mul_comm] using e.symm i j ne)
    · exact h (by simpa only [minor,mul_comm] using f i j ne)
  · push Not at hit
    by_cases ca : c i = c a
    · have h := drop j hit.2 (fun hj => ne (ca.trans hj.symm))
      simp [minor,h.1,h.2]
    · have h := drop i hit.1 ca
      simp [minor,h.1,h.2]

variable [DecidableEq K] [DecidableEq B] {rows : List R}

def find (M : R → C → K) (c : R → B) (rows : List R) (x y : C) :=
  Root.scan rows (fun i => M i x) (fun i => M i y) c

theorem find_spec (all : ∀ i, i ∈ rows) (M : R → C → K) (c : R → B) (x y : C) :
    match find M c rows x y with
    | none => Same M c x y
    | some (i,j) => minor (M i) (M j) x y ≠ 0 ∧ c i ≠ c j := by
  have h := Root.scan_spec rows all (fun i => M i x) (fun i => M i y) c
  change Root.ScanSpec _ _ _ (find M c rows x y) at h
  have eq (i j : R) : Root.Cross (fun a => M a x) (fun a => M a y) i j ↔
      minor (M i) (M j) x y ≠ 0 := by
    rw [Root.Cross,minor,mul_comm (M i y),sub_ne_zero]
  cases e : find M c rows x y with
  | none =>
    rw [e] at h
    exact fun i j ne => by_contra fun hn => h ⟨i,j,(eq i j).mpr hn,ne⟩
  | some p =>
    rw [e] at h
    exact ⟨(eq _ _).mp h.1,h.2⟩

/-- This bit can be tabulated before the recursive request. -/
def bit (M : R → C → K) (c : R → B) (rows : List R) (rep : C → C) (v : C) :=
  (find M c rows (rep v) v).isSome

theorem clear (all : ∀ i, i ∈ rows) (rep : C → C) (v : C) :
    bit M c rows rep v = false ↔ Same M c (rep v) v := by
  have h := find_spec all M c (rep v) v
  unfold bit
  cases e : find M c rows (rep v) v with
  | none => rw [e] at h; exact ⟨fun _ => h,fun _ => rfl⟩
  | some p =>
    rw [e] at h
    exact ⟨fun hbad => by contradiction,fun live => (h.1 (live _ _ h.2)).elim⟩

variable {rep : C → C} {E : C → C → Prop}

theorem constant (all : ∀ i, i ∈ rows) (names : Names (active E M) rep)
    (a : active E M x y) (same : Same M c x y) :
    bit M c rows rep x = bit M c rows rep y := by
  have imp : bit M c rows rep x = false ↔ bit M c rows rep y = false := by
    rw [clear all,clear all,names.edge _ _ a]
    exact ⟨fun h => h.trans same a.2.1, fun h => h.trans same.symm a.2.2⟩
  cases hx : bit M c rows rep x <;> cases hy : bit M c rows rep y <;> simp_all only [Bool.true_eq_false,iff_false,iff_true,not_true_eq_false]

theorem safe (all : ∀ i, i ∈ rows) (names : Names (active E M) rep)
    (quiet : ∀ i j, active E M i j → bit M c rows rep i = bit M c rows rep j) :
    Bridge.Safe E M c := by
  have eq (i : C) : Same M c (rep i) i := by
    apply (clear all rep i).mp
    have t := names.cut (fun v => bit M c rows rep v = false)
      (fun u v h => congrArg (· = false) (quiet u v h)) i
    apply Eq.mpr t
    rw [clear all,names.root]
    exact Same.refl _ _ _
  intro a b i j e nz
  have hi : Live M i := by
    by_contra! no
    unfold Live at no
    push Not at no
    exact nz (by simp [minor,no])
  have hj : Live M j := by
    by_contra! no
    unfold Live at no
    push Not at no
    exact nz (by simp [minor,no])
  have t := (eq i).symm
  have u := eq j
  rw [← names.edge i j ⟨e,hi,hj⟩] at u
  exact by_contra fun ne => nz ((t.trans u (names.live_root hi)) a b ne)


variable {V W : Type} [DecidableEq V] [Fintype W] [Fintype R]
    {G : Graph V W} {s : Index V} {N : R → V ⊕ W → K} {order : List W}

/-- Run exactly one locator on the compressed graph. Only the selected
contact requires a row scan after this request. -/
def recover (s : Index V) (G : Graph V W) (order : List W) (N : R → V ⊕ W → K)
    (rows : List R) (c : R → B) : Option (Contact V W × R × R) :=
  let g := G.restrict (selected N)
  let flag := bit N c rows (s.name g)
  (locate s g order flag).bind fun e =>
    (find N c rows e.1 e.2).map fun p => (e,p)

theorem recover_spec (h : Maintains (G.restrict (selected N)) s)
    (all : ∀ w, w ∈ order) (cover : ∀ r, r ∈ rows) (c : R → B) :
    PickSpec G.Adj N c (recover s G order N rows c) := by
  let g := G.restrict (selected N)
  let rep := s.name g
  let flag := bit N c rows rep
  have names : Names (active G.Adj N) rep := active_names h
  have adj (i j : V ⊕ W) : g.Adj i j ↔ active G.Adj N i j := by
    simp only [g,Graph.restrict_adj,active,Live,selected,decide_eq_true_iff]
  have ans : Answer g flag (locate s g order flag) := locate_spec h all flag
  change PickSpec G.Adj N c ((locate s g order flag).bind fun e =>
    (find N c rows e.1 e.2).map fun p => (e,p))
  cases e : locate s g order flag with
  | none =>
    rw [e] at ans
    exact safe cover names (fun i j m => ans i j ((adj i j).mpr m))
  | some p =>
    rw [e] at ans
    have a := (adj _ _).mp ans.1
    have ok := find_spec cover N c p.1 p.2
    simp only [Option.bind_some]
    cases q : find N c rows p.1 p.2 with
    | none =>
      rw [q] at ok
      exact (ans.2 (constant cover names a ok)).elim
    | some u =>
      rw [q] at ok
      exact ⟨a.1,ok⟩

end UMP.Shell.HubCut

namespace UMP.Shell.Phase
open UMP.Connect UMP.Connect.Tower UMP.Restore

variable {K E X I R V U B : Type} [Field K] [AddCommGroup X] [Module K X] [DecidableEq E]
    [Fintype R] [DecidableEq K] [Fintype I] [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq B]
    {L : Layer K E X I (V ⊕ U)} {z : Frame E X I (V ⊕ U) R} {order : List U}

/-- The same true-support specification as the skeleton scan, now using
the one-bit request and the index returned by the layer history. -/
def Layer.cutQuery (L : Layer K E X I (V ⊕ U)) (G : Graph V U) (order : List U)
    (xs : List (Frame E X I (V ⊕ U) R)) (z : Frame E X I (V ⊕ U) R)
    (rows : List (I × R)) (color : I → B) :=
  HubCut.recover (L.build G order xs z).index ((L.stage z).raw G) order
    (L.activeRows z) rows (fun r => color r.1)

theorem Fits.cutQuery (a : Fits L z) (G : Graph V U)
    (hn : order.Nodup) (all : ∀ w, w ∈ order) (xs : List (Frame E X I (V ⊕ U) R))
    (rows : List (I × R)) (cover : ∀ r, r ∈ rows) (color : I → B) :
    L.result z.fixed G color (L.cutQuery G order xs z rows color) := by
  have h := HubCut.recover_spec (history_spec G hn all (xs.map L.stage) (L.stage z)).1 all
    cover (fun r => color r.1)
  change PickSpec ((L.stage z).raw G).Adj (L.activeRows z) (fun r => color r.1)
    (L.cutQuery G order xs z rows color) at h
  cases q : L.cutQuery G order xs z rows color with
  | none =>
    rw [q] at h
    intro i j hi hj e
    obtain ⟨r,t,x,y,rfl,rfl,he,nz⟩ := (a.lifted G i j).mp e
    apply h r t x y he
    rw [active_row L z r ((a.entry _).mpr hi),active_row L z t ((a.entry _).mpr hj)]
    exact nz
  | some p =>
    rw [q] at h
    rcases p with ⟨e,r,t⟩
    rcases h with ⟨mem,ne,diff⟩
    have hr : Beta.Live (L.incoming z) r.1 := by
      by_contra dead
      simp [minor,dead_row L z r dead] at ne
    have ht : Beta.Live (L.incoming z) t.1 := by
      by_contra dead
      simp [minor,dead_row L z t dead] at ne
    rw [active_row L z r hr,active_row L z t ht] at ne
    rw [a.adj] at mem
    exact ⟨(a.entry _).mp hr,(a.entry _).mp ht,diff,mem,
      (coupled_iff (a.exit r.1) (a.exit t.1) _).mp ⟨r.2,t.2,ne⟩⟩

end UMP.Shell.Phase

namespace UMP.Shell.HubCut
open UMP.Restore UMP.Connect UMP.Connect.Tower

variable {K R C B : Type} [Field K] {M : R → C → K} {c : R → B} {x y : C}
    {p : R} {L : C → List R}

/-- The nonzero rows of a column, without duplicates. -/
structure Supports (M : R → C → K) (L : C → List R) : Prop where
  nodup : ∀ v, (L v).Nodup
  hit : ∀ v i, i ∈ L v ↔ M i v ≠ 0

theorem mono (hp : M p x ≠ 0) (h : ∀ b, M b x ≠ 0 → c b = c p) :
    Same M c x y ↔ ∀ b, M b y ≠ 0 → c b = c p := by
  constructor
  · intro e b hb
    by_contra hn
    have hz : M b x = 0 := by_contra fun nz => hn (h b nz)
    exact triangular_minor hp hb hz (e p b (Ne.symm hn))
  · intro f i j ne
    by_cases a : c i = c p
    · have b : c j ≠ c p := fun eq => ne (a.trans eq.symm)
      have h₁ : M j x = 0 := by_contra fun nz => b (h j nz)
      have h₂ : M j y = 0 := by_contra fun nz => b (f j nz)
      simp [minor,h₁,h₂]
    · have h₁ : M i x = 0 := by_contra fun nz => a (h i nz)
      have h₂ : M i y = 0 := by_contra fun nz => a (f i nz)
      simp [minor,h₁,h₂]

/-- It is enough to probe the second column's support against a fixed
pivot. The support sizes detect missing rows of the first column. -/
theorem mixed (s : Supports M L) (hp : M p x ≠ 0)
    (diff : ¬∀ b, M b x ≠ 0 → c b = c p) (hy : Live M y) :
    Same M c x y ↔ (L x).length = (L y).length ∧
      ∀ i ∈ L y, minor (M p) (M i) x y = 0 := by
  classical
  push Not at diff
  obtain ⟨q,hq,ne⟩ := diff
  have back (i : R) (hi : M i y ≠ 0) (eq : minor (M p) (M i) x y = 0) :
      M i x ≠ 0 ∧ M p y ≠ 0 := by
    have nz : M p y * M i x ≠ 0 := (sub_eq_zero.mp eq) ▸ mul_ne_zero hp hi
    exact ⟨fun z => nz (by rw [z,mul_zero]),fun z => nz (by rw [z,zero_mul])⟩
  constructor
  · intro h
    have eq (i : R) : minor (M p) (M i) x y = 0 := by
      by_cases t : c i = c p
      · by_contra bad
        rcases one_partner bad (u := M q) (Or.inl hq) with hn|hn
        · exact hn (h q p ne)
        · exact hn (h q i (t.symm ▸ ne))
      · exact h p i (Ne.symm t)
    obtain ⟨j,hj⟩ := hy
    have nz := (back j hj (eq j)).2
    have same : (L x).toFinset = (L y).toFinset := by
      ext i
      rw [List.mem_toFinset,List.mem_toFinset,s.hit,s.hit]
      exact ⟨fun hix hiy => mul_ne_zero nz hix
        (by simpa [minor,hiy] using eq i), fun hiy => (back i hiy (eq i)).1⟩
    exact ⟨by rw [← List.toFinset_card_of_nodup (s.nodup x),same,
                    List.toFinset_card_of_nodup (s.nodup y)],fun i _ => eq i⟩
  · rintro ⟨len,eq⟩ i j _
    have sub : (L y).toFinset ⊆ (L x).toFinset := by
      intro a ha
      rw [List.mem_toFinset] at ha ⊢
      exact (s.hit x a).mpr (back a ((s.hit y a).mp ha) (eq a ha)).1
    have same := Finset.eq_of_subset_of_card_le sub
      (by rw [List.toFinset_card_of_nodup (s.nodup x),
              List.toFinset_card_of_nodup (s.nodup y),len])
    have all (b : R) : minor (M p) (M b) x y = 0 := by
      by_cases h : b ∈ L y
      · exact eq b h
      · have e₁ : b ∉ L x := by rw [← List.mem_toFinset,← same,List.mem_toFinset]; exact h
        have hx := not_not.mp (mt (s.hit x b).mpr e₁)
        have hy' := not_not.mp (mt (s.hit y b).mpr h)
        simp [minor,hx,hy']
    by_contra bad
    rcases one_partner bad (u := M p) (Or.inl hp) with hn|hn
    · exact hn (all i)
    · exact hn (all j)


variable [DecidableEq B] [DecidableEq K]

/-- For each reference column, store a pivot, monochromaticity, and size. -/
def prepare (c : R → B) (xs : List R) : Option (R × Bool × ℕ) :=
  match xs.head? with
  | none => none
  | some p => some (p, xs.all (fun i => decide (c i = c p)), xs.length)

/-- The query only scans the support of y once the reference is prepared. -/
def sparseBit (M : R → C → K) (c : R → B) (x y : C) (ys : List R)
    (summary : Option (R × Bool × ℕ)) : Bool :=
  match summary with
  | none => false
  | some (p,single,size) =>
    if ys.isEmpty then false else
    if single then !(ys.all fun b => decide (c b = c p))
    else !(decide (size = ys.length) &&
      ys.all fun b => decide (minor (M p) (M b) x y = 0))

theorem sparseBit_spec (s : Supports M L) (c : R → B) (x y : C) :
    sparseBit M c x y (L y) (prepare c (L x)) = false ↔ Same M c x y := by
  unfold prepare
  cases h : (L x).head? with
  | none =>
    have e : L x = [] := List.head?_eq_none_iff.mp h
    have hzero (i : R) : M i x = 0 := by simpa [e] using (s.hit x i).symm
    exact ⟨fun _ i j _ => by simp [minor,hzero],fun _ => rfl⟩
  | some p =>
    have hp := (s.hit x p).mp (List.mem_of_mem_head? h)
    by_cases hy : (L y).isEmpty
    · have e : L y = [] := List.isEmpty_iff.mp hy
      have hzero (i : R) : M i y = 0 := by simpa [e] using (s.hit y i).symm
      exact ⟨fun _ i j _ => by simp [minor,hzero],fun _ => by simp [sparseBit,hy]⟩
    have live : Live M y := by
      cases e : L y with
      | nil => simp [e] at hy
      | cons a l => exact ⟨a,(s.hit y a).mp (by simp [e])⟩
    have mono_test : (L x).all (fun i => decide (c i = c p)) = true ↔
        ∀ i, M i x ≠ 0 → c i = c p := by
      simp only [List.all_eq_true,s.hit,decide_eq_true_iff]
    by_cases hmono : ∀ i, M i x ≠ 0 → c i = c p
    · rw [mono hp hmono]
      simp [sparseBit,hy,mono_test.mpr hmono,s.hit]
    · rw [mixed s hp hmono live]
      simp [sparseBit,hy,mt mono_test.mp hmono]

theorem sparseBit_eq (s : Supports M L) (c : R → B) {rows : List R}
    (all : ∀ r, r ∈ rows) (rep : C → C) :
    (fun y => sparseBit M c (rep y) y (L y) (prepare c (L (rep y)))) =
      bit M c rows rep := by
  funext y
  have eq := (sparseBit_spec s c (rep y) y).trans (clear (M := M) (c := c) all rep y).symm
  cases h : sparseBit M c (rep y) y (L y) (prepare c (L (rep y))) <;>
    cases g : bit M c rows rep y <;> simp_all


variable {V W : Type} [DecidableEq V] [Fintype W] [Fintype R]
    {G : Graph V W} {s : Index V} {N : R → V ⊕ W → K} {order : List W}
    {D : V ⊕ W → List R}

/-- Sparse version of the cut algorithm. The supports can be supplied by the
transfer table and the summaries by one preprocessing pass. -/
def sparseRecover (s : Index V) (G : Graph V W) (order : List W) (N : R → V ⊕ W → K)
    (rows : List R) (c : R → B) (D : V ⊕ W → List R)
    (table : V ⊕ W → Option (R × Bool × ℕ)) : Option (Contact V W × R × R) :=
  let g := G.restrict (fun x => !(D x).isEmpty)
  let rep := s.name g
  let flag := fun y => sparseBit N c (rep y) y (D y) (table (rep y))
  (locate s g order flag).bind fun e =>
    (find N c rows e.1 e.2).map fun p => (e,p)

omit [Fintype W] in
theorem sparseRecover_eq (s : Index V) (G : Graph V W) (order : List W)
    (support : Supports N D) {rows : List R} (cover : ∀ r, r ∈ rows) (c : R → B) :
    sparseRecover s G order N rows c D (fun x => prepare c (D x)) =
      recover s G order N rows c := by
  have sel : (fun x => !(D x).isEmpty) = selected N := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [selected,decide_eq_true_iff,← support.hit]
    cases D x <;> simp
  unfold sparseRecover recover
  rw [sel]
  dsimp only
  rw [sparseBit_eq support c cover]

theorem sparseRecover_spec (h : Maintains (G.restrict (selected N)) s)
    (all : ∀ w, w ∈ order) (support : Supports N D)
    {rows : List R} (cover : ∀ r, r ∈ rows) (c : R → B) :
    PickSpec G.Adj N c
      (sparseRecover s G order N rows c D (fun x => prepare c (D x))) := by
  rw [sparseRecover_eq s G order support cover c]
  exact recover_spec h all cover c

/-- Appending exactly one specified inactive row, colored differently from
all active rows, covers the other kind of hub witness. -/
def appendRow (M : R → C → K) (u : C → K) : Option R → C → K
  | none => u
  | some a => M a

omit [DecidableEq K] [Fintype R] in
theorem safe_append (E : C → C → Prop) (M : R → C → K) (u : C → K) :
    Bridge.Safe E (appendRow M u) Option.isSome ↔ ¬ Bridge.Hit E M u := by
  constructor
  · rintro quiet ⟨a,i,j,e,ne⟩
    exact Bool.false_ne_true (quiet none (some a) i j e ne)
  · intro no a b i j e ne
    cases a <;> cases b
    · rfl
    · exact (no ⟨_,i,j,e,ne⟩).elim
    · rename_i a
      exact (no ⟨a,i,j,e,by rw [minor_swap]; exact neg_ne_zero.mpr ne⟩).elim
    · rfl

end UMP.Shell.HubCut
