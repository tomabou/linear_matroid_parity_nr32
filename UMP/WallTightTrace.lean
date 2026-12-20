import UMP.WallTightPort

/-! # Physical sources for every numerical or private nonzero entry -/
namespace UMP.HI.PhaseLink.Reduced.Static.Join
open Dictionary Config Cover Finset Augment Peel Reverse Matrix
open Records Records.Plan Shell.Chain Sum Stream.Bands
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {n r N j k : ℕ} {s : UMP.Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {H : Wall n r N} {prev : Cache n r N F} {xs : List (Records.Pair n r N F)}
    {h : Completed A s Z} {ps : List (Frozen.Pivot (Node n r N))}
    {u v : V (Fin xs.length) Bool} {β : Test n r N F}
    {M : Matrix (Node n r N) (Node n r N) F} {tip : Node n r N}

theorem forced_traced (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (pair : forced (owner xs) (Plan.step xs) u v = true) (k : ℕ) :
    Traced tip M (Stream.frame s Z t j H prev)
      (portAt s Z t j H xs k u) (portAt s Z t j H xs k v) 1 := by
  rcases u with i|i|b <;> rcases v with l|l|a <;> try contradiction
  have mi := onTable _ (xs.get_mem i)
  have ml := onTable _ (xs.get_mem l)
  obtain ⟨same,nextStep⟩ := of_decide_eq_true pair
  change (xs.get l).owner = (xs.get i).owner at same
  change (xs.get l).index - 1 + 1 = (xs.get i).index - 1 at nextStep
  have pos := table_pos c mh ml
  have link : (some (xs.get l),(xs.get i).enter) ∈ links s Z t j H prev := by
    apply (links_joint c mh).mpr
    refine ⟨ml,⟨_,mi,rfl⟩,?_⟩
    cases eq : (xs.get i).owner with
    | inl e =>
      have one : (xs.get i).index = 1 := congrArg Pair.index (table_atom c mh mi eq).2.symm
      omega
    | inr C =>
      have a := (table_child c mh mi eq).2.2
      have b := (table_child c mh ml (same.trans eq)).2.2
      refine ⟨C,(xs.get l).index,?_,?_⟩
      · exact congrArg (fun p => p.exit.wire) b.symm
      · have ne : (xs.get i).index ≠ 1 := by omega
        rw [← a]
        simp only [Records.materialize,Records.entrance,ite_eq_right ne,show (xs.get i).index-1 = (xs.get l).index by omega]
  have traced := (link_traced (tip := tip) (M := M) (f := Stream.frame s Z t j H prev)
    (o := some (xs.get l)) (v := (xs.get i).enter) link).swap
  rw [neg_neg] at traced
  exact traced

theorem pinned_traced (c : Contacts h t j ps) (mh : H ∈ cuts s Z t j)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (early : later (Plan.step xs) u = false)
    (pinned : pin s Z t j H xs (project (owner xs) u) = true)
    (start : project (owner xs) v = inr (inr false)) (k : ℕ) :
    Traced tip M (Stream.frame s Z t j H prev)
      (portAt s Z t j H xs k u) (portAt s Z t j H xs k v) 1 := by
  rcases u with i|i|b <;> try contradiction
  have mi := onTable _ (xs.get_mem i)
  have zero : (xs.get i).index-1 = 0 := by_contra fun no =>
      Bool.false_ne_true (early.symm.trans (decide_eq_true no))
  have pos := table_pos c mh mi
  have one : (xs.get i).index = 1 := by omega
  have ag : portAt s Z t j H xs k v = Records.anchor s Z t j H := by
    rcases v with (l|l|(_|_)) <;> first | rfl | simp [Shell.Chain.project] at start
  rw [ag]
  have link : (none,(xs.get i).enter) ∈ links s Z t j H prev := by
    apply (links_anchor c mh).mpr
    refine ⟨⟨_,mi,rfl⟩,?_⟩
    change pin s Z t j H xs (inl (xs.get i).owner) = true at pinned
    cases eq : (xs.get i).owner with
    | inl e => rw [eq] at pinned; contradiction
    | inr C =>
      rw [eq] at pinned
      have inner : lookupTip s Z t j H ∈ C := of_decide_eq_true pinned
      rw [← (table_child c mh mi eq).2.2]
      simp only [Records.materialize,Records.entrance,ite_eq_left one,ite_eq_left inner]
  have traced := (link_traced (tip := tip) (M := M) (f := Stream.frame s Z t j H prev)
    (o := none) (v := (xs.get i).enter) link).swap
  rw [neg_neg] at traced
  exact traced

variable [DecidableEq F] {x y : Node n r N} {T : Stored.Packed F s Z}
    {ds : List (Step2 (Node n r N))} {fuel : ℕ}

theorem numeric_traced (h : Completed A s Z) (good : Stored.unpack T = fundamental h)
    (bound : 2*n ≤ N) (hit : (scheduleLog T N fuel).1 = .hit (t,ds) j x y)
    (mh : H ∈ cuts s Z t j) (valid : ChildrenOK s Z t j (ds.map Step2.pivot) H prev)
    (onTable : ∀ p ∈ xs, p ∈ table s Z t j H prev)
    (left : later (Plan.step xs) u = false) (right : later (Plan.step xs) v = false)
    (nu : project (owner xs) u ≠ probe xs) (nv : project (owner xs) v ≠ probe xs)
    (nz : numeric s Z t j H (ds.map Step2.pivot) xs k β
      (project (owner xs) u) (project (owner xs) v) ≠ 0) :
    Traced (lookupTip s Z t j H) (Matrix.of (tightTable s Z t j (ds.map Step2.pivot)))
      (Stream.frame s Z t j H prev) (portAt s Z t j H xs k u) (portAt s Z t j H xs k v)
      (numeric s Z t j H (ds.map Step2.pivot) xs k β (project (owner xs) u)
        (project (owner xs) v)) := by
  have c := scheduleLog_contacts h good bound hit
  have clear : clash (lookupTip s Z t j H) (collapseKey xs (project (owner xs) u))
      (collapseKey xs (project (owner xs) v)) = false := by
    by_contra! bad
    exact nz (by simp [numeric,bad])
  have grade := ordinary_level h good bound hit mh valid onTable left right nu nv nz
  rw [← portAt_grade,← portAt_grade] at grade
  let M := Matrix.of (tightTable s Z t j (ds.map Step2.pivot))
  have eq : numeric s Z t j H (ds.map Step2.pivot) xs k β (project (owner xs) u)
      (project (owner xs) v) = productAt M (portAt s Z t j H xs k u) (portAt s Z t j H xs k v) := by
    rw [numeric_contact _ _ _ _ _ _ _ _ _ _ _ nu nv,clear,ite_eq_right (by decide),
      projected_column c mh onTable left,projected_column c mh onTable right,
      productAt,portAt_column,portAt_column]
  rw [eq] at nz ⊢
  have both (p : Records.Pair n r N F) (b : Bool) : port (p,b) = p.enter ∨ port (p,b) = p.exit :=
    by cases b <;> simp [port]
  rcases portAt_cases c mh onTable left nu k with ⟨ea,ka⟩|⟨p,mp,b,ea,ka,ba⟩ <;>
    rcases portAt_cases c mh onTable right nv k with ⟨eb,kb⟩|⟨q,mq,d,eb,kb,bb⟩ <;>
      rw [ea,eb] at grade nz ⊢
  · omega
  · rw [ka,kb] at clear
    exact spoke_traced c mh valid mq (both q d) ((hidden_mask c mh mq bb).trans clear) nz
  · rw [clash_swap,ka,kb] at clear
    rw [productAt_flip] at nz ⊢
    exact (spoke_traced c mh valid mp (both p b) ((hidden_mask c mh mp ba).trans clear)
      (neg_ne_zero.mp nz)).swap
  · rw [ka,kb] at clear
    have gp := (table_bounded h good bound hit mh valid mp).2.2.2.2
    have gq := (table_bounded h good bound hit mh valid mq).2.2.2.2
    exact cross_traced c mh valid mp mq (different_owner c mh mp mq gp gq ba bb clear grade)
      (both p b) (both q d) nz

end UMP.HI.PhaseLink.Reduced.Static.Join
