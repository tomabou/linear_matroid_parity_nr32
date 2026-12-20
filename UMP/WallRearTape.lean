import UMP.WallFrontTape

/-! # Stored continuations for the whole upper interval

Every admitted ordered pair remembers the same continuation for both
rows of its minor. The middle pair uses only one record. Projection and
restriction preserve the order, including when the representing list
duplicates a record. -/
namespace UMP.Shell.Chain.Probe

abbrev Joint (I : Type) := V I Bool × V I Bool
abbrev Joins (I : Type) := List (Joint I × Joint I)

structure RearTape (I : Type) where
  now : Joins I
  past : List (Joins I)

variable {F : Type} [Field F] [DecidableEq F] {I J : Type} [DecidableEq I]
    {M : Matrix (V I Bool) (V I Bool) F} {a : V I Bool → ℕ}
    {p h m f : ℕ} {x y : V I Bool} {ids : ℕ → List (V I Bool)}

def backward (M : Matrix (V I Bool) (V I Bool) F) (a : V I Bool → ℕ)
    (ids : ℕ → List (V I Bool)) (h : ℕ) : ℕ → RearTape I
  | 0 => ⟨rear M a swap ids h 0,[]⟩
  | n+1 =>
    let old := backward M a ids h n
    let b := h-(n+1)
    let next := links (pairs (ids (2*h+1-b))) (old.now.map Prod.fst) fun e d =>
      decide (a (swap e.1) = b+1 ∧ a (swap e.2) = b+1 ∧
        minor M (swap e.1) (swap e.2) d.1 d.2 ≠ 0)
    ⟨next,old.now :: old.past⟩

def RearTape.history (t : RearTape I) := t.now :: t.past

theorem backward_now (n : ℕ) :
    (backward M a ids h n).now = rear M a swap ids h n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rear,backward,ih]

theorem backward_drop {k l : ℕ} (kl : k ≤ l) :
    (backward M a ids h l).history.drop (l-k) = (backward M a ids h k).history := by
  induction l,kl using Nat.le_induction with
  | base => simp
  | succ l le ih =>
    rw [Nat.succ_sub le]
    exact ih

def continuation (l : Joins I) (q : Joint I) : Joint I :=
  ((l.find? fun e => decide (e.1 = q)).getD (q,q)).2

omit [DecidableEq F] in
theorem continuation_mem {l : Joins I} {q : Joint I} (m : q ∈ l.map Prod.fst) :
    (q,continuation l q) ∈ l := by
  unfold continuation
  cases e : l.find? (fun y => decide (y.1 = q)) with
  | none =>
    obtain ⟨y,my,eq⟩ := List.mem_map.mp m
    exact ((List.find?_eq_none.mp e y my) (by simp [eq])).elim
  | some y =>
    have ok := List.find?_some e
    have eq : y.1 = q := of_decide_eq_true ok
    change (q,y.2) ∈ l
    rw [← eq]
    exact List.mem_of_find?_eq_some e

def traceRear : List (Joins I) → Joint I → List I
  | [],_ => []
  | [_],q => slot q.1
  | l::m::ls,q => slot q.1 ++ slot q.2 ++ traceRear (m::ls) (continuation l q)

theorem next_pair (all : ∀ b x, x ∈ ids b ↔ a x = b)
    (tight : Complementary (2*h+1) a M) (n b : ℕ) (sum : n+1+b = h)
    (gx : a x + b = 2*h+1) (gy : a y + b = 2*h+1)
    (path : Tail M a swap h b x y) :
    let d := continuation (backward M a ids h (n+1)).now (x,y)
    a (swap x) = b+1 ∧ a (swap y) = b+1 ∧
    minor M (swap x) (swap y) d.1 d.2 ≠ 0 ∧
    a d.1 + (b+1) = 2*h+1 ∧ a d.2 + (b+1) = 2*h+1 ∧
    Tail M a swap h (b+1) d.1 d.2 := by
  have mem := (rear_spec all tight _ _ sum gx gy).mpr path
  rw [backward_now]
  have sel := continuation_mem mem
  generalize continuation (rear M a swap ids h (n+1)) (x,y) = d at sel ⊢
  rw [rear,show h-(n+1) = b by omega] at sel
  obtain ⟨_,prev,ok⟩ := links_spec sel
  obtain ⟨sx,sy,nz⟩ := of_decide_eq_true ok
  obtain ⟨_,u,v⟩ := minor_grades tight sx sy nz
  exact ⟨sx,sy,nz,u,v,(rear_spec all tight n (b+1) (by omega) u v).mp prev⟩

omit [DecidableEq F] [DecidableEq I] in
theorem Tail.project {M' : Matrix (V J Bool) (V J Bool) F}
    {a' : V J Bool → ℕ} {u v : V J Bool} (q : J → I)
    (sub : M.submatrix (choose q id) (choose q id) = M')
    (grades : a ∘ choose q id = a') (path : Tail M' a' swap h m u v) :
    Tail M a swap h m (choose q id u) (choose q id v) := by
  subst M' a'
  induction path with
  | middle eq =>
    apply Tail.middle
    rw [← choose_swap,eq]
  | @step b x y u v bh gx gy ne _ ih =>
    refine .step bh ?_ ?_ ?_ ih
    · rwa [Function.comp_apply,choose_swap] at gx
    · rwa [Function.comp_apply,choose_swap] at gy
    · simpa only [minor,Matrix.submatrix_apply,choose_swap] using ne

section
variable {M : Matrix (V (Fin m) Bool) (V (Fin m) Bool) F}
    {a : V (Fin m) Bool → ℕ} {x y : V (Fin m) Bool}

def suffix (M : Matrix (V (Fin m) Bool) (V (Fin m) Bool) F)
    (a : V (Fin m) Bool → ℕ) (h n : ℕ) (x y : V (Fin m) Bool) :=
  traceRear (backward M a (indexed a) h n).history (x,y)

theorem suffix_succ (n : ℕ) :
    let d := continuation (backward M a (indexed a) h (n+1)).now (x,y)
    suffix M a h (n+1) x y = slot x ++ slot y ++ suffix M a h n d.1 d.2 := rfl

theorem suffix_length (L : Layout a swap (anchor _) (test _) h p f)
    (tight : Complementary (2*h+1) a M) (high : h < f)
    (n b : ℕ) (sum : n+b = h) (gx : a x + b = 2*h+1) (gy : a y + b = 2*h+1)
    (path : Tail M a swap h b x y) :
    (suffix M a h n x y).length = 2*n+1 := by
  have one {w} (r : ℕ) (rh : r ≤ h) (u : a w + r = 2*h+1) : (slot w).length = 1 := by
    have lo := L.ph
    rcases w with i|i|(_|_)
    · rfl
    · rfl
    · change a (anchor _) + r = _ at u
      rw [L.anchor] at u
      omega
    · change a (test _) + r = _ at u
      rw [L.probe] at u
      omega
  induction n generalizing x y b with
  | zero => exact one b (by omega) gx
  | succ n ih =>
    obtain ⟨_,_,_,u,v,tail⟩ := next_pair (indexed_mem a) tight n b sum gx gy path
    rw [suffix_succ,List.length_append,List.length_append,one b (by omega) gx,
      one b (by omega) gy,ih (b+1) (by omega) u v tail]
    omega

theorem suffix_in (_L : Layout a swap (anchor _) (test _) h p f)
    (tight : Complementary (2*h+1) a M) (_high : h < f)
    (n b : ℕ) (sum : n+b = h) (gx : a x + b = 2*h+1) (gy : a y + b = 2*h+1)
    (path : Tail M a swap h b x y) (q : J → Fin m)
    (cover : ∀ i ∈ suffix M a h n x y, ∃ j, q j = i) :
    ∃ u v, choose q id u = x ∧ choose q id v = y ∧
      Tail (M.submatrix (choose q id) (choose q id)) (a ∘ choose q id) swap h b u v := by
  induction n generalizing x y b with
  | zero =>
    obtain ⟨u,e⟩ := slot_lift (x := x) q cover
    have middle : swap x = y := by
      cases path with
      | middle same => exact same
      | step => omega
    exact ⟨u,swap u,e,by rw [choose_swap,e,middle],by rw [show b = h by omega]; exact .middle rfl⟩
  | succ n ih =>
    obtain ⟨sx,sy,nz,g₁,g₂,tail⟩ := next_pair (indexed_mem a) tight n b sum gx gy path
    rw [suffix_succ] at cover
    obtain ⟨u,eu⟩ := slot_lift (x := x) q (fun i m => cover i
      (List.mem_append_left _ (List.mem_append_left _ m)))
    obtain ⟨v,ev⟩ := slot_lift (x := y) q (fun i m => cover i
      (List.mem_append_left _ (List.mem_append_right _ m)))
    obtain ⟨s,t,es,et,trace⟩ := ih (b+1) (by omega) g₁ g₂ tail
      (fun i m => cover i (List.mem_append_right _ m))
    refine ⟨u,v,eu,ev,.step (by omega) ?_ ?_ ?_ trace⟩
    · rw [Function.comp_apply,choose_swap,eu,sx]
    · rw [Function.comp_apply,choose_swap,ev,sy]
    · simp only [minor,Matrix.submatrix_apply,choose_swap,eu,ev,es,et]
      exact nz

end
end UMP.Shell.Chain.Probe
