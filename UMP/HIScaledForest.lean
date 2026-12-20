import UMP.HIScaledPass

/-!
# Reading the ray and real support of the same forest record

A physical index addresses the original pick. Its two endpoints and
lower row remain available for recovery. The support-based lookup is
only for the logical interface of the compressed surface. A table may
read by position, without searching the list for the support again.
-/

namespace UMP.HI.Face.Stair.Layout
open Shell.TreeBasis
variable {I W X F : Type} [Field F] [DecidableEq W] {n r : ℕ}

namespace Forest

variable (a : Forest W X F n)

def witness (R : Selection n) : Option (Pick W X) :=
  a.picks[a.records.idxOf R]?

def representative (R : Selection n) : W → F :=
  ((a.witness R).map a.dir).getD 0

def atOffset (k : ℕ) : W → F := (a.picks[k]?.map a.dir).getD 0

variable {a} {x : Selection n → W → F} {U : Selection n} {j : ℕ}

theorem Sound.witness (h : a.Sound x U j) {R : Selection n} (mem : R ∈ a.records) :
    ∃ p ∈ a.picks, a.witness R = some p ∧ tree a.edges p.src p.dst ∧
      a.decode p = R ∧ a.representative R = a.dir p ∧
      ∃ c : Fˣ, a.dir p = (c : F) • x R := by
  have pick := List.getElem?_idxOf mem
  rw [records,List.getElem?_map] at pick
  cases hp : a.picks[a.records.idxOf R]? with
  | none =>
    change a.picks[a.records.idxOf R]?.map a.decode = some R at pick
    rw [hp] at pick
    contradiction
  | some p =>
    change a.picks[a.records.idxOf R]?.map a.decode = some R at pick
    rw [hp] at pick
    have decode : a.decode p = R := Option.some.inj pick
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hp
    have inList : p ∈ a.picks := eq ▸ List.getElem_mem lt
    obtain ⟨_,build⟩ := h.build
    obtain ⟨u,ev⟩ := (h.real p inList).2.2
    refine ⟨p,inList,hp,build.actual p inList,decode,?_,u⁻¹,?_⟩
    · simp [representative,Forest.witness,hp]
    · rw [← decode,ev,Units.smul_def,smul_smul,Units.inv_mul,one_smul]

theorem Sound.atOffset (h : a.Sound x U j) {R : Selection n} {k : ℕ}
    (slot : (entries a.records)[k]? = some R) (pos : 0 < j) :
    a.atOffset k = if R = ∅ then 0 else a.representative R := by
  by_cases dead : a.records = []
  · have zero : a.picks = [] := List.map_eq_nil_iff.mp dead
    have : R = ∅ := by
      obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp slot
      have m : R ∈ entries a.records := e ▸ List.getElem_mem lt
      simpa [entries,dead] using m
    simp [Forest.atOffset,zero,this]
  rw [entries,ite_eq_right dead] at slot
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp slot
  have m : R ∈ a.records := e ▸ List.getElem_mem lt
  have nonempty : R ≠ ∅ := by
    have len := (h.genuine R m).2
    exact (Finset.card_pos.mp (len.symm ▸ pos)).ne_empty
  have nd : a.records.Nodup :=
    List.nodup_iff_injective_get.mpr fun _ _ eq => h.independent.injective (congrArg x eq)
  have address : a.records.idxOf R = k := by rw [← e,nd.idxOf_getElem k lt]
  rw [ite_eq_right nonempty,representative,Forest.witness,address]
  rfl

end Forest

namespace ForestMenu

variable {L : I → ℕ} (T : ∀ i, Fin (L i) → Forest W X F n)

def lists (i : I) (k : Fin (L i)) := (T i k).records

def readRay (i : I) (R : Selection n) : W → F :=
  if valid : 0 < R.card ∧ R.card ≤ L i then
    (T i ⟨R.card-1,by omega⟩).representative R
  else 0

/-- Direct addressing uses no cofactor or inverse map from supports. -/
def physical (p : Index (ceiling (lists T)) (staged (lists T))) : Choice I (W → F) :=
  (p.1,offset p,(T p.1 ⟨offset p,p.2.1.isLt.trans_le (ceiling_le _ _)⟩).atOffset p.2.2.val)

variable [DecidableEq I] {g : Fin n → I} {x : I → Selection n → W → F}
    {T} (built : Built T g x)

include built

theorem bases : StagedBases (lists T) g x := fun i k => (built i k).stageBasis

theorem listed : MatchesMenu (staged (lists T)) x (readRay T) := by
  intro i j R mem
  obtain ⟨lo,hi,_,len⟩ := (bases built).genuine i j R mem
  have bound := hi.trans (ceiling_le _ _)
  have valid : 0 < R.card ∧ R.card ≤ L i := by omega
  subst j
  rw [staged,dite_eq_left valid] at mem
  obtain ⟨p,_,_,_,_,val,unit⟩ := (built i _).witness mem
  rw [readRay,dite_eq_left valid,val]
  exact unit

theorem physical_eq :
    physical T = record (L := ceiling (lists T)) (m := staged (lists T)) (readRay T) := by
  funext p
  let k : Fin (L p.1) := ⟨offset p,p.2.1.isLt.trans_le (ceiling_le _ _)⟩
  have slot : (entries (T p.1 k).records)[p.2.2.val]? = some (support p) := by
    change (entries (lists T p.1 k))[p.2.2.val]? = _
    rw [← staged_succ (lists T) p.1 k]
    exact List.getElem?_eq_getElem p.2.2.isLt
  have he := (built p.1 k).atOffset slot (Nat.succ_pos _)
  change (_,_,(T p.1 k).atOffset p.2.2.val) = (_,_,safe (readRay T) p.1 (support p))
  rw [he,safe]
  by_cases empty : support p = ∅
  · simp [empty]
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp slot
  have hit : support p ∈ entries (T p.1 k).records := e ▸ List.getElem_mem lt
  have mem := ((entries_mem _ _).mp hit).resolve_right fun m => empty m.2
  have len := ((built p.1 k).genuine _ mem).2
  simp [readRay,len,k.isLt]

theorem physical_table (B : Table I (W → F) F r) :
    let f : Cell (ceiling (lists T)) (staged (lists T)) r →
        Shell.Chain.V (Choice I (W → F)) (Fin r) := Shell.Chain.choose (physical T) id
    (full B).submatrix f f = table B (readRay T) (ceiling (lists T)) (staged (lists T)) := by
  rw [physical_eq built]
  rfl

end ForestMenu
end UMP.HI.Face.Stair.Layout
