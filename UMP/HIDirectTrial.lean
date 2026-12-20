import UMP.HIMergeSolver
import UMP.HICutContractHistory

/-!
# A complete trial finder for the direct table

This is a reference implementation. It performs a new HI search on the
stored table after every gain. Only for this partition is growth equivalent
to inclusion of the underlying set of real pairs.
-/

namespace UMP.HI.Face.Stair.Direct
open Finset Dictionary Augment Reverse Layers Cover
open scoped symmDiff

variable {F : Type} [Field F] {n r a k : ℕ} {s t u : Selection n}
    {Z W Y : Finset (Fin r)} {A : PairMatrix F r n} {b : Completed A s Z}
    {w v : Tape (Fin n) n} {T : Stored.Packed F t W}

theorem trial_gain (rd : Ready A a s)
    (hist : History (table b) id menu exposure Z a s k t W w)
    (trial : Trial (table b) id menu exposure w Z a s t W u Y v) :
    Gain A t u ∧ distance t u = 2*a+1 := by
  obtain ⟨f,fit⟩ := hist.sound rd (contracts b a)
  obtain ⟨p,test⟩ := f.run rd
  have tight := (p.endpoint rd).1
  have push := (trial_iff _ _ _ _ _ rd f fit (contracts b a)).mp trial
  have ch := ((push_iff id menu w fit).mp ⟨v,push⟩).1
  obtain ⟨tu,sizeU,_⟩ := ch.move tight test
  have sub : s ∆ t ⊆ s ∆ u := by
    intro i hi
    have le := trial.2.2.2.2.1 i
    by_contra hu
    simp [level_eq,hi,hu] at le
  have endpt := (tight.residual rd).mpr ⟨tu,sub⟩
  exact ⟨⟨tu.1,sizeU⟩,by simpa using (weight_iff sizeU).mp endpt.2⟩

theorem trial_from_gain (rd : Ready A a s)
    (hist : History (table b) id menu exposure Z a s k t W w)
    (gain : Gain A t u) (dist : distance t u = 2*a+1)
    (sub : Y ⊆ W) (two : (W \ Y).card = 2) (comp : Completed A u Y) :
    Trial (table b) id menu exposure w Z a s t W u Y
      (extend id menu w (s ∆ t) (s ∆ u)) := by
  obtain ⟨f,fit⟩ := hist.sound rd (contracts b a)
  obtain ⟨p,test⟩ := f.run rd
  have tight := (p.endpoint rd).1
  have mv : Move A a (cells id) s t u := move_of_gain rd tight gain dist
  have gr := (refresh_iff id).mp mv.2.2
  have live : Live id menu (s ∆ u) := by
    intro i pos
    have hi : i ∈ s ∆ u := by by_contra h; simp [level_eq,h] at pos
    have eq : part id (s ∆ u) i = {i} := by
      ext j
      simp only [part,block,mem_inter,mem_filter,mem_univ,true_and,id_eq,mem_singleton]
      exact ⟨And.right,fun e => ⟨e.symm ▸ hi,e⟩⟩
    simp [level_eq,hi,eq,menu]
  obtain ⟨ok,keep⟩ := Stair.fill id menu w fit gr live
  refine (trial_iff _ _ _ _ _ rd f fit (contracts b a)).mpr
    ⟨sub,two,ok,keep,gr.le,?_,(pivot_iff b).mpr ⟨sub.trans test.1,comp⟩⟩
  have count := (p.endpoint rd).2
  have more : u.card = s.card + (k+1) := by rw [gain.2,count,Nat.add_assoc]
  have diff := added_delta id gr
  rw [(weight_iff count).mp tight.2,(weight_iff more).mp mv.1.2,Nat.succ_mul k] at diff
  exact (Nat.add_left_cancel diff).symm

variable [DecidableEq F]

def findNext (s : Selection n) (a : ℕ) (w : Tape (Fin n) n) (T : Stored.Packed F t W) :
    Option (Selection n × Finset (Fin r) × Tape (Fin n) n) :=
  match (schedule T (2*n+r) (a+1)).1 with
  | .done _ => none
  | .hit z _ x y =>
    let u := project t z x y
    some (u, W \ spent (z.path x ++ z.path y), extend id menu w (s ∆ t) (s ∆ u))

theorem findNext_spec (rd : Ready A a s)
    (hist : History (table b) id menu exposure Z a s k t W w)
    (h : Completed A t W) (good : Stored.unpack T = fundamental h) :
    match findNext s a w T with
    | some (u,Y,v) => Trial (table b) id menu exposure w Z a s t W u Y v ∧
        ∃ g : Completed A u Y, Stored.unpack (Stored.exchange u Y T) = fundamental g
    | none => ¬∃ u Y v, Trial (table b) id menu exposure w Z a s t W u Y v := by
  have limit := Nat.le_add_right (2*n) r
  have ht := (Coord.independent h t).mpr h.independent
  rw [findNext]
  cases hit : (schedule T (2*n+r) (a+1)).1 with
  | done z =>
    rw [schedule_normal h good] at hit
    have next := (Coord.ready h _ _).mp (pause_input ht limit hit).2.2.2.2
    rintro ⟨u,Y,v,tr⟩
    obtain ⟨g,d⟩ := trial_gain rd hist tr
    have := next.2 u g
    omega
  | hit z j x y =>
    obtain ⟨sh,g,update⟩ := Carry.schedule_hit h good limit hit
    rw [schedule_normal h good] at hit
    obtain ⟨sub,two⟩ := hit_spent ht limit hit
    rw [Coord.active h] at sub
    have len : distance t (project t z x y) = 2*j+1 := (hit_shape ht limit hit).2
    have lt := (hit_ready ht limit hit).1
    have ok := ((hist.sound rd (contracts b a)).1.run rd).1
    have low := ((ok.endpoint rd).1.ready rd).2 _ sh.1
    have eq : j = a := by omega
    refine ⟨trial_from_gain rd hist sh.1 (by rw [len,eq]) sdiff_subset ?_ g,g,update⟩
    rw [Finset.sdiff_sdiff_eq_self sub,two]

theorem findNext_push (rd : Ready A a s)
    (hist : History (table b) id menu exposure Z a s k t W w)
    (h : Completed A t W) (good : Stored.unpack T = fundamental h)
    (yes : findNext s a w T = some (u,Y,v)) :
    Trial (table b) id menu exposure w Z a s t W u Y v ∧
      History (table b) id menu exposure Z a s (k+1) u Y v ∧
      ∃ g : Completed A u Y, Stored.unpack (Stored.exchange u Y T) = fundamental g := by
  have p := findNext_spec rd hist h good
  rw [yes] at p
  exact ⟨p.1,hist.push p.1,p.2⟩

theorem findNext_none_iff (rd : Ready A a s)
    (hist : History (table b) id menu exposure Z a s k t W w)
    (h : Completed A t W) (good : Stored.unpack T = fundamental h) :
    findNext s a w T = none ↔
      ¬∃ u Y v, Trial (table b) id menu exposure w Z a s t W u Y v := by
  have p := findNext_spec rd hist h good
  cases e : findNext s a w T with
  | none => rw [e] at p; exact iff_of_true rfl p
  | some z =>
    obtain ⟨u,Y,v⟩ := z
    rw [e] at p
    exact iff_of_false (by simp) (fun bad => bad ⟨u,Y,v,p.1⟩)

/-- Includes the final unsuccessful call. The table in the output can
be used as input for the next phase without a change of coordinates. -/
structure End (F : Type) (r n : ℕ) where
  last : Selection n
  active : Finset (Fin r)
  tape : Tape (Fin n) n
  data : Stored.Packed F last active
  calls : ℕ

def batch (s : Selection n) (a : ℕ) : ℕ → (t : Selection n) → (W : Finset (Fin r)) →
    Tape (Fin n) n → Stored.Packed F t W → End F r n
  | 0,t,W,w,T => ⟨t,W,w,T,0⟩
  | f+1,t,W,w,T =>
    match findNext s a w T with
    | none => ⟨t,W,w,T,1⟩
    | some (u,Y,v) =>
      let z := batch s a f u Y v (Stored.exchange u Y T)
      {z with calls := z.calls+1}

theorem batch_spec (rd : Ready A a s)
    (hist : History (table b) id menu exposure Z a s k t W w)
    (h : Completed A t W) (good : Stored.unpack T = fundamental h)
    {f : ℕ} (fuel : r/2 < t.card + f) :
    let z := batch s a f t W w T
    ∃ j, z.calls = j+1 ∧ History (table b) id menu exposure Z a s (k+j) z.last z.active z.tape ∧
      (∃ g : Completed A z.last z.active, Stored.unpack z.data = fundamental g) ∧
      ¬∃ u Y v, Trial (table b) id menu exposure z.tape Z a s z.last z.active u Y v := by
  induction f generalizing k t W w with
  | zero => have := h.independent.bound; omega
  | succ f ih =>
    rw [batch]
    cases e : findNext s a w T with
    | none => exact ⟨0,rfl,hist,⟨h,good⟩,(findNext_none_iff rd hist h good).mp e⟩
    | some p =>
      obtain ⟨u,Y,v⟩ := p
      obtain ⟨tr,next,g,update⟩ := findNext_push rd hist h good e
      have count := (trial_gain rd hist tr).1.2
      obtain ⟨j,eq,prior,ok,stop⟩ := ih next g update (by omega)
      rw [show k+1+j = k+(j+1) by omega] at prior
      exact ⟨j+1,congrArg Nat.succ eq,prior,ok,stop⟩

def phase (T : Stored.Packed F s Z) (a : ℕ) :=
  batch s a (r/2+1) s Z (fun _ _ => ∅) T

theorem phase_spec (rd : Ready A a s) {P : Stored.Packed F s Z}
    (good : Stored.unpack P = fundamental b) :
    let z := phase P a
    (∃ g : Completed A z.last z.active, Stored.unpack z.data = fundamental g) ∧
      ∃ l : List (Selection n), z.calls = l.length + 1 ∧ Segment A s (a+1) (l,z.last) ∧
        distance s z.last = l.length*(2*a+1) ∧ l.length*(2*a+1) ≤ r ∧
        ∀ tail q, lengths s (l ++ tail) q =
          if tail.length < q ∧ q ≤ tail.length + l.length then 2*a+1 else lengths z.last tail q := by
  obtain ⟨j,count,run,val,stop⟩ := batch_spec (f := r/2+1) (b := b) rd .init b good (by omega)
  rw [Nat.zero_add] at run
  obtain ⟨_,_,d,cap,l,len,seg,idx⟩ := run.close rd (contracts b a) (law b) (spans F n) stop
  subst j
  exact ⟨val,l,count,seg,d,cap,idx⟩

end UMP.HI.Face.Stair.Direct
