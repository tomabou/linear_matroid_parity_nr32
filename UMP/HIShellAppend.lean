import UMP.HIShellTest

/-! # A prefix-only stopping test for the actual frozen basis

No containment of the previous set of *real labels* is required. The
singletons, added length and heights are preserved by compression.
-/
namespace UMP.HI.Face.Stair
open Finset Dictionary Augment Layers
open scoped symmDiff
variable {n r a k : ℕ} {I V F : Type} [DecidableEq I] [Fintype I]
    [Field F] [AddCommGroup V] [Module F V] {A : PairMatrix F r n}
    {s t u : Selection n} {Z W Y : Finset (Fin r)} {b : Completed A s Z}
    (g : Fin n → I) (m : Menu I n) (x : I → Selection n → V)
    (w : Tape I n)

def Push (b : Completed A s Z) (a : ℕ) (t : Selection n) (W : Finset (Fin r))
    (u : Selection n) (Y : Finset (Fin r)) (v : Tape I n) : Prop :=
  Y ⊆ W ∧ (W \ Y).card = 2 ∧ Fits g m v (s ∆ u) ∧ Keeps g w v (s ∆ t) ∧
  (∀ i, size g (s ∆ t) i ≤ size g (s ∆ u) i) ∧
  added g (s ∆ t) (s ∆ u) = 2*a+1 ∧ PivotOK b u Y

theorem push_iff (fit : Fits g m w (s ∆ t)) :
    (∃ v, Push g m w b a t W u Y v) ↔
      Change b a (cells g) t W u Y ∧ Live g m (s ∆ u) := by
  constructor
  · rintro ⟨v,sub,two,hv,keep,inc,c,piv⟩
    have gr := readback g m w v fit hv keep inc
    exact ⟨⟨sub,two,(refresh_iff g).mpr gr,by rw [added_delta g gr,c],piv⟩,hv.1⟩
  · rintro ⟨⟨sub,two,re,d,piv⟩,live⟩
    have gr := (refresh_iff g).mp re
    obtain ⟨v,hv,keep,inc⟩ := (extension_iff g m w fit).mpr ⟨gr,live⟩
    exact ⟨v,sub,two,hv,keep,inc,Nat.add_left_cancel ((added_delta g gr).symm.trans d),piv⟩

def Probes (b : Completed A s Z) (a : ℕ) (t : Selection n) (W : Finset (Fin r)) : Prop :=
  ∀ Y : Finset (Fin r), Y ⊆ W → (W \ Y).card = 2 →
    Tests g x F (distance s t + (2*a+1)) (fun Q => PivotOK b (s ∆ Q) Y)

theorem lift_change (fit : Fits g m w (s ∆ t)) (sp : Spans g m x F)
    (probes : Probes g x b a t W) (c : Change b a (cells g) t W u Y) :
    ∃ u' v, Push g m w b a t W u' Y v ∧
      ∀ i, size g (s ∆ u') i = size g (s ∆ u) i := by
  obtain ⟨sub,two,re,d,piv⟩ := c
  have num : (s ∆ u).card = distance s t + (2*a+1) := by
    rw [← volume g,volume_delta,d]
  obtain ⟨U,hU,grow,lenU,live⟩ := normalize g m x sp (probes Y sub two) num
    (by simpa only [symmDiff_symmDiff_cancel_left] using piv)
    ((refresh_iff g).mp re) fit.1
  have len : distance s (s ∆ U) = distance s t + (2*a+1) := by
    rw [← d,← volume_delta g,← volume_delta g s u,symmDiff_symmDiff_cancel_left]
    exact sum_congr rfl (fun i _ => lenU i)
  have ex : ∃ v, Push g m w b a t W (s ∆ U) Y v := by
    apply (push_iff g m w fit).mpr
    rw [symmDiff_symmDiff_cancel_left]
    exact ⟨⟨sub,two,(refresh_iff g).mpr (by rwa [symmDiff_symmDiff_cancel_left]),len,hU⟩,live⟩
  obtain ⟨v,hv⟩ := ex
  exact ⟨_,_,hv,by rwa [symmDiff_symmDiff_cancel_left]⟩

theorem close (rd : Ready A a s) (f : Frozen b a (cells g) k t W)
    (fit : Fits g m w (s ∆ t)) (sp : Spans g m x F)
    (probes : Probes g x b a t W)
    (fail : ¬∃ u Y v, Push g m w b a t W u Y v) :
    PivotOK b t W ∧ (Z \ W).card = 2*k ∧ distance s t = k*(2*a+1) ∧ k*(2*a+1) ≤ r ∧
    ∃ l, l.length = k ∧ Segment A s (a+1) (l,t) ∧
      ∀ tail q, lengths s (l ++ tail) q =
        if tail.length < q ∧ q ≤ tail.length + k then 2*a+1 else lengths t tail q := by
  apply f.close rd
  rintro ⟨u,Y,c⟩
  obtain ⟨u',v,push,_⟩ := lift_change g m x w fit sp probes c
  exact fail ⟨u',Y,v,push⟩

end UMP.HI.Face.Stair
