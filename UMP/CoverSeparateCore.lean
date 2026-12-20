import UMP.Problem

/-!
# Group rows by common support

Each hyperedge is specified by a Boolean predicate on rows. Start from
singletons, then merge all blocks touched by each edge. Empty blocks join
the next merge unconditionally. This keeps at most one empty block while
giving a containing block even to an empty hyperedge.

The output covers each edge and refines every coloring constant on edges.
-/

namespace UMP.Cover.Separate
variable {X J Y : Type}

def touched (p : X → Bool) (B : List X) : Bool :=
  B.isEmpty || B.any p

def merge (p : X → Bool) (P : List (List X)) : List (List X) :=
  let parts := P.partition (touched p)
  parts.1.flatten :: parts.2

theorem merge_eq (p : X → Bool) (P : List (List X)) :
    merge p P =
      (P.filter (touched p)).flatten :: P.filter (fun B => !touched p B) := by
  simp only [merge,List.partition_eq_filter_filter,Function.comp_def]

theorem merge_perm (p : X → Bool) (P : List (List X)) :
    (merge p P).flatten.Perm P.flatten := by
  rw [merge_eq,List.flatten_cons,← List.flatten_append]
  exact (List.filter_append_perm _ _).flatten

def Grows (P Q : List (List X)) : Prop := ∀ B ∈ P, ∃ C ∈ Q, B ⊆ C

theorem merge_grows (p : X → Bool) (P : List (List X)) : Grows P (merge p P) := by
  intro B hB
  rw [merge_eq]
  by_cases hb : touched p B = true
  · refine ⟨_,List.mem_cons_self,?_⟩
    exact fun _ hx => List.mem_flatten.mpr ⟨B,List.mem_filter.mpr ⟨hB,hb⟩,hx⟩
  · exact ⟨B,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hB,by simp [hb]⟩),
      List.Subset.refl B⟩

theorem merge_covers (p : X → Bool) (P : List (List X)) (hp : ∀ x, x ∈ P.flatten) :
    ∃ B ∈ merge p P, ∀ x, p x = true → x ∈ B := by
  rw [merge_eq]
  refine ⟨_,List.mem_cons_self,?_⟩
  intro x hx
  obtain ⟨B,hB,hxB⟩ := List.mem_flatten.mp (hp x)
  refine List.mem_flatten.mpr ⟨B,List.mem_filter.mpr ⟨hB,?_⟩,hxB⟩
  simp [touched,show B.any p = true from List.any_eq_true.mpr ⟨x,hxB,hx⟩]

variable (touch : J → X → Bool)

def group (P : List (List X)) : List J → List (List X)
  | [] => P
  | j :: js => group (merge (touch j) P) js

theorem group_perm (P : List (List X)) (js : List J) :
    (group touch P js).flatten.Perm P.flatten := by
  induction js generalizing P with
  | nil => exact List.Perm.refl _
  | cons j js ih => exact (ih _).trans (merge_perm (touch j) P)

theorem group_grows (P : List (List X)) (js : List J) : Grows P (group touch P js) := by
  induction js generalizing P with
  | nil => exact fun B hB => ⟨B,hB,List.Subset.refl B⟩
  | cons j js ih =>
    intro B hB
    obtain ⟨C,hC,hBC⟩ := merge_grows (touch j) P B hB
    obtain ⟨D,hD,hCD⟩ := ih _ C hC
    exact ⟨D,hD,List.Subset.trans hBC hCD⟩

theorem group_covers (P : List (List X)) (hp : ∀ x, x ∈ P.flatten)
    (js : List J) (j : J) (hj : j ∈ js) :
    ∃ B ∈ group touch P js, ∀ x, touch j x = true → x ∈ B := by
  induction js generalizing P with
  | nil => simp at hj
  | cons k js ih =>
    rcases List.mem_cons.mp hj with rfl|h
    · obtain ⟨B,hB,hx⟩ := merge_covers (touch j) P hp
      obtain ⟨C,hC,hBC⟩ := group_grows touch _ js _ hB
      exact ⟨C,hC,fun x hx' => hBC (hx x hx')⟩
    · exact ih _ (fun x => (merge_perm (touch k) P).mem_iff.mpr (hp x)) h

def components (rows : List X) (js : List J) :=
  group touch (rows.map fun x => [x]) js

theorem flatten_singletons (rows : List X) : (rows.map fun x => [x]).flatten = rows := by
  induction rows with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem components_perm (rows : List X) (js : List J) :
    (components touch rows js).flatten.Perm rows := by
  simpa only [components,flatten_singletons] using group_perm touch (rows.map fun x => [x]) js

theorem components_cover (rows : List X) (hr : ∀ x, x ∈ rows)
    (js : List J) (j : J) (hj : j ∈ js) :
    ∃ B ∈ components touch rows js, ∀ x, touch j x = true → x ∈ B :=
  group_covers touch _ (by simpa only [flatten_singletons] using hr) js j hj


def Uniform (c : X → Y) (P : List (List X)) : Prop :=
  ∀ B ∈ P, ∀ x ∈ B, ∀ y ∈ B, c x = c y

theorem merge_uniform (c : X → Y) (P : List (List X)) (p : X → Bool)
    (hc : Uniform c P) (hp : ∀ x, p x = true → ∀ y, p y = true → c x = c y) :
    Uniform c (merge p P) := by
  have witness (x : X) (hx : x ∈ (P.filter (touched p)).flatten) :
      ∃ z, p z = true ∧ c x = c z := by
    obtain ⟨B,hB,hxB⟩ := List.mem_flatten.mp hx
    obtain ⟨h,hb⟩ := List.mem_filter.mp hB
    have hn : B ≠ [] := by rintro rfl; simp at hxB
    simp only [touched,Bool.or_eq_true,List.isEmpty_iff,List.any_eq_true] at hb
    obtain ⟨z,hz,hpz⟩ := hb.resolve_left hn
    exact ⟨z,hpz,hc B h x hxB z hz⟩
  intro B hB x hx y hy
  rw [merge_eq] at hB
  rcases List.mem_cons.mp hB with rfl|h
  · obtain ⟨w,hw,hxw⟩ := witness x hx
    obtain ⟨z,hz,hyz⟩ := witness y hy
    exact hxw.trans ((hp w hw z hz).trans hyz.symm)
  · exact hc B (List.mem_filter.mp h).1 x hx y hy

theorem group_uniform (c : X → Y) (P : List (List X)) (js : List J) (hc : Uniform c P)
    (hp : ∀ j ∈ js, ∀ x, touch j x = true → ∀ y, touch j y = true → c x = c y) :
    Uniform c (group touch P js) := by
  induction js generalizing P with
  | nil => exact hc
  | cons j js ih =>
    exact ih _ (merge_uniform c P _ hc (hp j List.mem_cons_self))
      (fun k hk => hp k (List.mem_cons_of_mem j hk))

/-- No merge crosses any coloring that is constant on each support. -/
theorem components_refine (c : X → Y) (rows : List X) (js : List J)
    (hp : ∀ j ∈ js, ∀ x, touch j x = true → ∀ y, touch j y = true → c x = c y) :
    Uniform c (components touch rows js) := by
  refine group_uniform touch c _ js ?_ hp
  intro B hB x hx y hy
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hB
  rw [List.mem_singleton.mp hx,List.mem_singleton.mp hy]

end UMP.Cover.Separate
