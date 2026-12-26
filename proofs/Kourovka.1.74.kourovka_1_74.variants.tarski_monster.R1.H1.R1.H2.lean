import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Markov's topologizability criterion for countable groups (A. A. Markov, 1946).
-- A sequence `g` is chosen one term at a time so that the approximations `V h g d n` of the
-- basic neighborhoods `⋃ d, V h g d n` avoid prescribed elements.

namespace OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H2

/-- Depth `d` approximation of the `n`-th neighborhood of `1` in which `g` tends to `1`. -/
def V {H : Type} [Group H] (h g : ℕ → H) : ℕ → ℕ → Set H
  | 0, _ => {1}
  | d + 1, n => ({1, g n, (g n)⁻¹} ∪
      Set.image2 (fun x y => x * y) (V h g d (n + 1)) (V h g d (n + 1))) ∪
      (fun x => h n * x * (h n)⁻¹) '' V h g d (n + 1)

section
variable {H : Type} [Group H] (h g : ℕ → H)

lemma V_finite (d : ℕ) : ∀ n, (V h g d n).Finite := by
  induction d with
  | zero => intro n; exact Set.finite_singleton 1
  | succ d ih =>
    intro n
    exact ((Set.toFinite _).union ((ih _).image2 _ (ih _))).union ((ih _).image _)

lemma one_mem_V (d n : ℕ) : (1 : H) ∈ V h g d n := by
  cases d with
  | zero => exact Set.mem_singleton 1
  | succ d => exact Or.inl (Or.inl (Or.inl rfl))

lemma V_mono_succ (d : ℕ) : ∀ n, V h g d n ⊆ V h g (d + 1) n := by
  induction d with
  | zero =>
    intro n x hx
    rw [show x = 1 from hx]
    exact one_mem_V h g 1 n
  | succ d ih =>
    intro n
    exact Set.union_subset_union (Set.union_subset_union le_rfl
      (Set.image2_subset (ih _) (ih _))) (Set.image_mono (ih _))

lemma V_mono (n : ℕ) : Monotone (fun d => V h g d n) :=
  monotone_nat_of_le_succ (fun d => V_mono_succ h g d n)

lemma V_inv (d : ℕ) : ∀ n, ∀ x ∈ V h g d n, x⁻¹ ∈ V h g d n := by
  induction d with
  | zero =>
    intro n x hx
    rw [show x = 1 from hx, inv_one]
    exact Set.mem_singleton 1
  | succ d ih =>
    rintro n x ((hx | ⟨a, ha, b, hb, rfl⟩) | ⟨a, ha, rfl⟩)
    · refine Or.inl (Or.inl ?_)
      rcases hx with rfl | rfl | hx
      · exact Or.inl inv_one
      · exact Or.inr (Or.inr rfl)
      · rw [show x = (g n)⁻¹ from hx, inv_inv]
        exact Or.inr (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨b⁻¹, ih _ b hb, a⁻¹, ih _ a ha, (mul_inv_rev a b).symm⟩)
    · exact Or.inr ⟨a⁻¹, ih _ a ha, by group⟩

lemma V_congr {g g' : ℕ → H} (d : ℕ) :
    ∀ n, (∀ i, i < n + d → g i = g' i) → V h g d n = V h g' d n := by
  induction d with
  | zero => intro n _; rfl
  | succ d ih =>
    intro n hi
    simp only [V, ih (n + 1) (fun i hlt => hi i (by omega)), hi n (by omega)]

lemma V_top_one {g g' : ℕ → H} (d : ℕ) :
    ∀ n, (∀ i, i < n + d → g' i = g i) → g' (n + d) = 1 → V h g' (d + 1) n ⊆ V h g d n := by
  induction d with
  | zero =>
    intro n _ h1 x hx
    have h1' : g' n = 1 := h1
    rcases hx with (hx | ⟨a, ha, b, hb, rfl⟩) | ⟨a, ha, rfl⟩
    · rcases hx with rfl | rfl | hx
      · exact Set.mem_singleton 1
      · exact h1'
      · rw [show x = (g' n)⁻¹ from hx, h1', inv_one]
        exact Set.mem_singleton 1
    · rw [show a = 1 from ha, show b = 1 from hb]
      exact mul_one 1
    · rw [show a = 1 from ha]
      change h n * 1 * (h n)⁻¹ = 1
      group
  | succ d ih =>
    intro n hi h1
    have hsub := ih (n + 1) (fun i hlt => hi i (by omega))
      (by rw [show n + 1 + d = n + (d + 1) by omega]; exact h1)
    have hn := hi n (by omega)
    rw [V, V, hn]
    exact Set.union_subset_union (Set.union_subset_union le_rfl
      (Set.image2_subset hsub hsub)) (Set.image_mono hsub)

lemma V_map {K : Type} [Group K] (φ : H →* K) (h' g' : ℕ → K) (hh : ∀ i, φ (h i) = h' i)
    (hg : ∀ i, φ (g i) = g' i) (d : ℕ) :
    ∀ n, V h' g' d n = φ '' V h g d n := by
  induction d with
  | zero => intro n; simp [V]
  | succ d ih =>
    intro n
    simp only [V, ih, Set.image_union, Set.image_insert_eq, Set.image_singleton, map_one,
      map_inv, hg]
    congr 1
    · congr 1
      rw [Set.image_image2, Set.image2_image_left, Set.image2_image_right]
      simp only [map_mul]
    · simp only [Set.image_image, map_mul, map_inv, hh]

end

lemma step {G : Type} [Group G]
    (hM : ∀ S : Finset (FreeGroup (Option G)),
      (∀ w ∈ S, FreeGroup.lift (fun o : Option G => o.getD 1) w ≠ 1) →
      ∃ g : G, g ≠ 1 ∧ ∀ w ∈ S, FreeGroup.lift (fun o : Option G => o.getD g) w ≠ 1)
    (h e : ℕ → G) (k : ℕ) (g : ℕ → G)
    (hg : ∀ j d, j + d = k → e j ≠ 1 → e j ∉ V h g d j) :
    ∃ x : G, x ≠ 1 ∧
      ∀ j d, j + d = k + 1 → e j ≠ 1 → e j ∉ V h (Function.update g k x) d j := by
  classical
  let h' : ℕ → FreeGroup (Option G) := fun i => FreeGroup.of (some (h i))
  let g' : ℕ → FreeGroup (Option G) :=
    Function.update (fun i => FreeGroup.of (some (g i))) k (FreeGroup.of none)
  have hh : ∀ x i, FreeGroup.lift (fun o : Option G => o.getD x) (h' i) = h i := by
    intro x i; simp [h']
  have hg' : ∀ x i, FreeGroup.lift (fun o : Option G => o.getD x) (g' i) =
      Function.update g k x i := by
    intro x i
    by_cases hi : i = k
    · subst hi; simp [g']
    · simp [g', Function.update_of_ne hi]
  have hV : ∀ x d n, V h (Function.update g k x) d n =
      FreeGroup.lift (fun o : Option G => o.getD x) '' V h' g' d n := fun x d n =>
    V_map h' g' _ h _ (hh x) (hg' x) d n
  let S : Finset (FreeGroup (Option G)) :=
    ((Finset.range (k + 1)).filter (fun j => e j ≠ 1)).biUnion
      (fun j => (V_finite h' g' (k + 1 - j) j).toFinset.image
        (fun w => w * (FreeGroup.of (some (e j)))⁻¹))
  obtain ⟨x, hx1, hx⟩ := hM S (by
    intro w hw
    obtain ⟨j, hj, hw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨hjk, hej⟩ := Finset.mem_filter.mp hj
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    have hv' := (Set.Finite.mem_toFinset _).mp hv
    have hjk' := Finset.mem_range.mp hjk
    intro h0
    rw [map_mul, map_inv, FreeGroup.lift_apply_of, Option.getD_some, mul_inv_eq_one] at h0
    have h1 : e j ∈ V h (Function.update g k 1) (k - j + 1) j := by
      rw [hV, ← h0]
      rw [show k - j + 1 = k + 1 - j by omega]
      exact Set.mem_image_of_mem _ hv'
    exact hg j (k - j) (by omega) hej (V_top_one h (k - j) j
      (fun i hi => Function.update_of_ne (by omega) _ _)
      (by rw [show j + (k - j) = k by omega]; exact Function.update_self _ _ _) h1))
  refine ⟨x, hx1, fun j d hjd hej hmem => ?_⟩
  cases d with
  | zero => exact hej hmem
  | succ d =>
    rw [hV] at hmem
    obtain ⟨v, hv, hve⟩ := hmem
    refine hx (v * (FreeGroup.of (some (e j)))⁻¹) ?_ ?_
    · refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hej⟩, Finset.mem_image_of_mem _ ?_⟩
      rw [Set.Finite.mem_toFinset, show k + 1 - j = d + 1 by omega]
      exact hv
    · rw [map_mul, map_inv, FreeGroup.lift_apply_of, Option.getD_some, hve, mul_inv_cancel]

lemma exists_seq {G : Type} [Group G]
    (hM : ∀ S : Finset (FreeGroup (Option G)),
      (∀ w ∈ S, FreeGroup.lift (fun o : Option G => o.getD 1) w ≠ 1) →
      ∃ g : G, g ≠ 1 ∧ ∀ w ∈ S, FreeGroup.lift (fun o : Option G => o.getD g) w ≠ 1)
    (h e : ℕ → G) :
    ∃ g : ℕ → G, (∀ k, g k ≠ 1) ∧ ∀ j d, e j ≠ 1 → e j ∉ V h g d j := by
  classical
  have hst := step hM h e
  choose! X hX1 hX using hst
  let s : ℕ → ℕ → G := fun k => Nat.rec (fun _ => 1) (fun k g => Function.update g k (X k g)) k
  have hs : ∀ k, s (k + 1) = Function.update (s k) k (X k (s k)) := fun k => rfl
  have hP : ∀ k, ∀ j d, j + d = k → e j ≠ 1 → e j ∉ V h (s k) d j := by
    intro k
    induction k with
    | zero =>
      intro j d hjd hej hmem
      obtain rfl : d = 0 := by omega
      exact hej hmem
    | succ k ih =>
      rw [hs]
      exact hX k (s k) ih
  have hstab : ∀ i m, s (i + 1 + m) i = s (i + 1) i := by
    intro i m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← add_assoc, hs, Function.update_of_ne (by omega), ih]
  refine ⟨fun k => s (k + 1) k, fun k => ?_, fun j d hej => ?_⟩
  · change s (k + 1) k ≠ 1
    rw [hs, Function.update_self]
    exact hX1 k (s k) (hP k)
  · rw [V_congr h (g' := s (j + d)) d j (fun i hi => by
      have h2 := hstab i (j + d - (i + 1))
      rw [show i + 1 + (j + d - (i + 1)) = j + d by omega] at h2
      exact h2.symm)]
    exact hP (j + d) j d rfl hej

lemma markov (G : Type) [Group G] [Countable G]
    (hM : ∀ S : Finset (FreeGroup (Option G)),
      (∀ w ∈ S, FreeGroup.lift (fun o : Option G => o.getD 1) w ≠ 1) →
      ∃ g : G, g ≠ 1 ∧ ∀ w ∈ S, FreeGroup.lift (fun o : Option G => o.getD g) w ≠ 1) :
    ∃ (_ : TopologicalSpace G), IsTopologicalGroup G ∧ T2Space G ∧ ¬ DiscreteTopology G := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat G
  let h : ℕ → G := fun n => e n.unpair.1
  obtain ⟨g, hg1, hg⟩ := exists_seq hM h e
  let U : ℕ → Set G := fun n => ⋃ d, V h g d n
  have hone : ∀ n, (1 : G) ∈ U n := fun n => Set.mem_iUnion.mpr ⟨0, one_mem_V h g 0 n⟩
  have hmul : ∀ n, ∀ x ∈ U (n + 1), ∀ y ∈ U (n + 1), x * y ∈ U n := by
    intro n x hx y hy
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨max a b + 1, Or.inl (Or.inr
      ⟨x, V_mono h g (n + 1) (le_max_left a b) ha, y,
        V_mono h g (n + 1) (le_max_right a b) hb, rfl⟩)⟩
  have hanti : Antitone U := antitone_nat_of_succ_le (fun n x hx => by
    have := hmul n x hx 1 (hone _)
    rwa [mul_one] at this)
  have hconj : ∀ n, ∀ x ∈ U (n + 1), h n * x * (h n)⁻¹ ∈ U n := by
    intro n x hx
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨a + 1, Or.inr ⟨x, ha, rfl⟩⟩
  have hinv : ∀ n, ∀ x ∈ U n, x⁻¹ ∈ U n := by
    intro n x hx
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨a, V_inv h g a n x ha⟩
  have hgU : ∀ n, g n ∈ U n := fun n =>
    Set.mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inr (Or.inl rfl)))⟩
  let B : GroupFilterBasis G :=
    { sets := Set.range U
      nonempty := ⟨U 0, 0, rfl⟩
      inter_sets := by
        rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
        exact ⟨U (max i j), ⟨_, rfl⟩, fun x hx =>
          ⟨hanti (le_max_left i j) hx, hanti (le_max_right i j) hx⟩⟩
      one' := by
        rintro _ ⟨k, rfl⟩
        exact hone k
      mul' := by
        rintro _ ⟨k, rfl⟩
        refine ⟨U (k + 1), ⟨_, rfl⟩, ?_⟩
        intro z hz
        rcases Set.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
        exact hmul k x hx y hy
      inv' := by
        rintro _ ⟨k, rfl⟩
        exact ⟨U k, ⟨k, rfl⟩, fun x hx => hinv k x hx⟩
      conj' := by
        rintro a _ ⟨k, rfl⟩
        obtain ⟨i, rfl⟩ := he a
        refine ⟨U (Nat.pair i k + 1), ⟨_, rfl⟩, fun x hx => ?_⟩
        have h3 := hconj (Nat.pair i k) x hx
        have h4 : h (Nat.pair i k) = e i := by simp [h]
        rw [h4] at h3
        exact hanti (Nat.right_le_pair i k) h3 }
  letI : TopologicalSpace G := B.topology
  haveI : IsTopologicalGroup G := B.isTopologicalGroup
  have hUn : ∀ n, U n ∈ nhds (1 : G) := by
    intro n
    rw [B.nhds_one_eq, FilterBasis.mem_filter_iff]
    exact ⟨U n, ⟨n, rfl⟩, Set.Subset.rfl⟩
  refine ⟨B.topology, B.isTopologicalGroup, ?_, ?_⟩
  · rw [IsTopologicalGroup.t2Space_iff_one_closed, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hx1 : x ≠ 1 := by simpa using hx
    obtain ⟨j, rfl⟩ := he x
    have hc : Filter.Tendsto (fun y : G => y⁻¹ * e j) (nhds (e j)) (nhds 1) := by
      have h5 : Continuous (fun y : G => y⁻¹ * e j) := by fun_prop
      have h6 := h5.tendsto (e j)
      rwa [inv_mul_cancel] at h6
    refine Filter.mem_of_superset (hc (hUn j)) ?_
    intro y hy hy1
    rw [Set.mem_preimage, show y = 1 from hy1, inv_one, one_mul] at hy
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hy
    exact hg j d hx1 hd
  · intro hdisc
    have h1 : ({1} : Set G) ∈ nhds (1 : G) := by
      rw [nhds_discrete G]
      exact Filter.mem_pure.mpr rfl
    rw [B.nhds_one_eq, FilterBasis.mem_filter_iff] at h1
    obtain ⟨_, ⟨k, rfl⟩, hsub⟩ := h1
    exact hg1 k (hsub (hgU k))

end OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1.H2 :=
  fun G _ hc hM =>
    haveI := hc
    OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H2.markov G hM
