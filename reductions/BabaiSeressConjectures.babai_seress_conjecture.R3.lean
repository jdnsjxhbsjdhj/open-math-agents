import FormalConjectures.Wikipedia.DiameterSimpleFiniteGroups

/-!
# Diameter from coset escape and a structure theorem for almost periods

For each proper subgroup H, test escape only from unions of at most
sqrt [G : H] left cosets. H1 asks for a polylogarithmic escape radius r.
H2 concerns sets of density between one quarter and one half. It asks
that their right almost periods at relative error below 1/m be covered
by such a union, with a polylogarithmic m independent of the set.

For any smaller nonempty set we construct a balanced union of its left
translates. Averaging guarantees that at least half of each new translate
is fresh. This costs a factor of at most two in the relative boundary,
simultaneously for all right translations.

Applying both hypotheses to this union gives a short word growing the
original ball. An injection counts new points. We double in blocks of
2m steps and intersect two balls of radius r (1 + 2m floor(log₂ |G|)).
Both hypotheses remain open here.
-/

namespace OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R3

open BabaiSeressConjectures
open scoped ENat

/-- Escape from a sparse union of cosets, with a radius uniform in the subgroup. -/
def H1 : Prop :=
  ∃ a : ℕ, ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    (∃ x y : G, x * y ≠ y * x) →
    ∀ S : Set G, Subgroup.closure S = ⊤ →
    ∃ r : ℕ, (r : ℝ) ≤ Real.log (Fintype.card G) ^ a ∧
      ∀ (H : Subgroup G) (T : Finset G), H ≠ ⊤ →
        T.card ^ 2 * Nat.card H ≤ Fintype.card G →
        ∃ g : G, (cayleyGraph S).edist 1 g ≤ r ∧ ∀ t ∈ T, t⁻¹ * g ∉ H

/-- The right almost periods of a balanced set have a sparse coset cover. -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G] [DecidableEq G],
    (∃ x y : G, x * y ≠ y * x) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.log (Fintype.card G) ^ b ∧
      ∀ X : Finset G, Fintype.card G ≤ 4 * X.card → 2 * X.card ≤ Fintype.card G →
        ∃ (H : Subgroup G) (T : Finset G), H ≠ ⊤ ∧ T.card ^ 2 * Nat.card H ≤ Fintype.card G ∧
          ∀ g : G, (∀ t ∈ T, t⁻¹ * g ∉ H) →
            X.card ≤ m * (X.filter fun x => x * g ∉ X).card

/-- At least half of some left translate lies outside the old set. -/
lemma pick_translate {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (X Y : Finset G) (hy : 2 * Y.card ≤ Fintype.card G) :
    ∃ a : G, X.card ≤ 2 * (X.filter fun x => a * x ∉ Y).card := by
  classical
  have count (x : G) : (∑ a : G, if a * x ∉ Y then 1 else 0 : ℕ) =
      Fintype.card G - Y.card := by
    calc
      _ = ∑ a : G, if a ∉ Y then 1 else 0 :=
        Equiv.sum_comp (Equiv.mulRight x) (fun a => if a ∉ Y then 1 else 0)
      _ = (Finset.univ \ Y).card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1
        ext
        simp
      _ = _ := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  by_contra! h
  have bad := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun a (_ : a ∈ Finset.univ) => h a)
  have heq : ∑ a : G, 2 * (X.filter fun x => a * x ∉ Y).card =
      X.card * (2 * (Fintype.card G - Y.card)) := by
    simp_rw [Finset.card_filter, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [count]
    simp
    ring
  rw [heq, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm (Fintype.card G)] at bad
  exact bad.not_ge (Nat.mul_le_mul_left _ (by omega))

/-- Enlarge a small set to density in [1/4, 1/2] with simultaneous control
of its relative right boundary. This works in every finite group. -/
lemma amplify {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (X : Finset G) (hpos : 0 < X.card) (hx : 2 * X.card ≤ Fintype.card G) :
    ∃ Y : Finset G, Fintype.card G ≤ 4 * Y.card ∧ 2 * Y.card ≤ Fintype.card G ∧
      ∀ g : G, X.card * (Y.filter fun y => y * g ∉ Y).card ≤
        2 * Y.card * (X.filter fun x => x * g ∉ X).card := by
  classical
  let P (Y : Finset G) := 2 * Y.card ≤ Fintype.card G ∧ X.card ≤ Y.card ∧
    ∀ g : G, X.card * (Y.filter fun y => y * g ∉ Y).card ≤
      2 * Y.card * (X.filter fun x => x * g ∉ X).card
  have base : P X := ⟨hx, le_rfl, fun _ => Nat.mul_le_mul_right _ (by omega)⟩
  let good := (Finset.univ : Finset (Finset G)).filter P
  obtain ⟨Y, hY, mx⟩ := Finset.exists_max_image good Finset.card
    ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, base⟩⟩
  obtain ⟨hy, hxy, inv⟩ := (Finset.mem_filter.mp hY).2
  refine ⟨Y, ?_, hy, inv⟩
  by_contra! hh
  obtain ⟨a, ha⟩ := pick_translate X Y hy
  let Z := Y ∪ X.image (fun x => a * x)
  have hsub : Y ⊆ Z := Finset.subset_union_left
  have hl : X.card ≤ 2 * (Z.card - Y.card) := by
    rw [← Finset.card_sdiff_of_subset hsub]
    refine ha.trans (Nat.mul_le_mul_left _ (Finset.card_le_card_of_injOn (fun x => a*x) ?_ ?_))
    · intro x hx'
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hx'
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ h1)),h2⟩
    · intro x _ y _ e
      exact mul_left_cancel e
  have hu : Z.card ≤ Y.card + X.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have hz : P Z := by
    refine ⟨by omega, by omega, ?_⟩
    intro g
    let B (A : Finset G) := A.filter fun x => x*g ∉ A
    have sb : B Z ⊆ B Y ∪ (B X).image (fun x => a*x) := by
      intro z h
      obtain ⟨hz',hout⟩ := Finset.mem_filter.mp h
      rcases Finset.mem_union.mp hz' with hy' | hi
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hy', fun he => hout (hsub he)⟩))
      obtain ⟨x, ex, rfl⟩ := Finset.mem_image.mp hi
      refine Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ex, ?_⟩)))
      intro h'
      apply hout
      rw [mul_assoc]
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ h'))
    have hc : (B Z).card ≤ (B Y).card + (B X).card :=
      (Finset.card_le_card sb).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_image_le _))
    calc
      _ ≤ X.card * ((B Y).card + (B X).card) := Nat.mul_le_mul_left _ hc
      _ ≤ (2 * Y.card + X.card) * (B X).card := by
        rw [Nat.mul_add, Nat.add_mul]
        exact Nat.add_le_add_right (inv g) _
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have := mx Z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
  omega

lemma shift {G : Type} [Group G] (S : Set G) (x g : G) (r : ℕ)
    (h : (cayleyGraph S).edist 1 g ≤ r) :
    (cayleyGraph S).edist x (x * g) ≤ r := by
  let f : SimpleGraph.Hom (cayleyGraph S) (cayleyGraph S) :=
    { toFun := fun y => x * y
      map_rel' := by
        intro u v huv
        simp only [cayleyGraph, SimpleGraph.fromRel_adj] at huv ⊢
        simpa [mul_assoc] using huv }
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_of_lt (lt_of_le_of_lt h (by simp)))
  have ht := (p.map f).edist_le
  rw [SimpleGraph.Walk.length_map, hp] at ht
  change (cayleyGraph S).edist (x * 1) (x * g) ≤ _ at ht
  rw [mul_one] at ht
  exact ht.trans h

lemma more_points {G : Type} [Group G] [DecidableEq G] (X Y : Finset G)
    (sub : X ⊆ Y) (g : G) (moves : ∀ x ∈ X, x * g ∈ Y) :
    (X.filter fun x => x * g ∉ X).card ≤ Y.card - X.card := by
  rw [← Finset.card_sdiff_of_subset sub]
  refine Finset.card_le_card_of_injOn (fun x => x * g) ?_ ?_
  · intro x hx
    obtain ⟨hx, hnot⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_sdiff.mpr ⟨moves x hx, hnot⟩
  · intro x _ y _ h
    exact mul_right_cancel h

/-- At every scale below the cutoff, m steps suffice to double. -/
lemma double_block (v : ℕ → ℕ) (hmv : Monotone v) (m L : ℕ) (hm : 0 < m)
    (step : ∀ i, i ≥ 1 → 2 * v i ≤ L → v i ≤ m * (v (i+1) - v i))
    (i : ℕ) (hi : 1 ≤ i) (h : 2 * v (i + m) ≤ L) :
    2 * v i ≤ v (i + m) := by
  have aux : ∀ j ≤ m, j * v i ≤ m * (v (i + j) - v i) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h0 := hmv (show i ≤ i + j by omega)
      have h1 := hmv (show i + j ≤ i + j.succ by omega)
      have h2 := hmv (show i + j ≤ i + m by omega)
      have inc := step (i + j) (by omega) (by omega)
      rw [Nat.succ_mul, show v (i + j.succ) - v i =
        (v (i + j) - v i) + (v (i + j + 1) - v (i + j)) by
          change v (i + j) ≤ v (i + j + 1) at h1
          change v (i + j + 1) - v i = _
          omega, Nat.mul_add]
      exact Nat.add_le_add (ih (by omega)) (Nat.le_trans h0 inc)
  have := Nat.le_of_mul_le_mul_left (aux m le_rfl) hm
  omega

lemma above_half (v : ℕ → ℕ) (hmv : Monotone v) (m L : ℕ) (hm : 0 < m)
    (start : 1 ≤ v 1)
    (step : ∀ i, i ≥ 1 → 2 * v i ≤ L → v i ≤ m * (v (i+1) - v i)) :
    L < 2 * v (1 + Nat.log 2 L * m) := by
  by_contra! h
  have aux : ∀ j ≤ Nat.log 2 L, 2 ^ j ≤ v (1 + j * m) := by
    intro j
    induction j with
    | zero => simpa using start
    | succ j ih =>
      intro hj
      have mon := hmv (Nat.add_le_add (Nat.le_refl 1) (Nat.mul_le_mul_right m hj))
      rw [Nat.succ_mul, ← Nat.add_assoc] at mon ⊢
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans
        (double_block v hmv m L hm step _ (by omega) (by omega))
  have p := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) L
  rw [pow_succ'] at p
  have := aux _ le_rfl
  omega

lemma two_large {G : Type} [Fintype G] (X Y : Finset G)
    (hx : Fintype.card G < 2 * X.card) (hy : Fintype.card G < 2 * Y.card) :
    ∃ z, z ∈ X ∧ z ∈ Y := by
  classical
  by_contra! h
  have hd : Disjoint X Y := Finset.disjoint_left.mpr h
  have ht := Finset.card_le_univ (X ∪ Y)
  rw [Finset.card_union_of_disjoint hd] at ht
  omega

lemma scale (N a b r m : ℕ) (hN : 3 ≤ N)
    (hr : (r : ℝ) ≤ Real.log N ^ a) (hm : (m : ℝ) ≤ 2 * Real.log N ^ b) :
    ((2 * ((1 + Nat.log 2 N * m) * r) : ℕ) : ℝ) ≤ Real.log N ^ (b + 1 + a + 32) := by
  let L := Real.log N
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 1.09 ≤ L := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3
    unfold L
    linarith [Real.log_three_gt_d9]
  have hpos : 0 < L := by linarith
  have hlarge : 1 ≤ L := by linarith
  have hlog : (Nat.log 2 N : ℝ) ≤ 2 * L := by
    have hd : (2 : ℝ) ^ Nat.log 2 N ≤ N := by
      exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    have hh := Real.log_le_log (by positivity) hd
    rw [Real.log_pow] at hh
    change _ ≤ L at hh
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  have hc : (10 : ℝ) ≤ L ^ 32 := by
    calc
      _ ≤ (1.09 : ℝ) ^ 32 := by norm_num
      _ ≤ L ^ 32 := by gcongr
  have hpow : 1 ≤ L ^ (b+1) := one_le_pow₀ hlarge
  push_cast
  change 2 * ((1 + (Nat.log 2 N : ℝ) * m) * r) ≤ L ^ (b + 1 + a + 32)
  change (r : ℝ) ≤ L ^ a at hr
  change (m : ℝ) ≤ 2 * L ^ b at hm
  calc
    _ ≤ 2 * ((L ^ (b+1) + (2 * L) * (2 * L ^ b)) * L ^ a) := by gcongr
    _ = L ^ (b+1+a) * 10 := by rw [pow_add, pow_succ]; ring
    _ ≤ L ^ (b+1+a) * L ^ 32 := by gcongr
    _ = _ := (pow_add _ _ _).symm

theorem main : H1 → H2 → type_of% @BabaiSeressConjectures.babai_seress_conjecture := by
  classical
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨b + 1 + a + 32, ?_⟩
  intro G _ _ _ hnon
  let N := Fintype.card G
  have hN : 3 ≤ N := by
    obtain ⟨x, y, hxy⟩ := hnon
    have hx : x ≠ 1 := by rintro rfl; simp at hxy
    have hy : y ≠ 1 := by rintro rfl; simp at hxy
    have hne : x ≠ y := by rintro rfl; simp at hxy
    have h := Finset.card_le_univ ({x, y, 1} : Finset G)
    simpa [hx, hy, hne, N] using h
  obtain ⟨q, hq, hqL, trap⟩ := hb G hnon
  let m := 2 * q
  have hm : 0 < m := by unfold m; omega
  have hmL : (m : ℝ) ≤ 2 * Real.log N ^ b := by
    unfold m
    push_cast
    exact mul_le_mul_of_nonneg_left hqL (by norm_num)
  have target : ∀ S : Set G, Subgroup.closure S = ⊤ →
      ((cayleyGraph S).diam : ℝ) ≤ Real.log N ^ (b+1+a+32) := by
    intro S hS
    obtain ⟨r, hr, escape⟩ := ha G hnon S hS
    let D := cayleyGraph S
    let B (u : G) (i : ℕ) := Finset.univ.filter fun z => D.edist u z ≤ (↑(i*r) : ℕ∞)
    have mem (u z : G) (i : ℕ) : z ∈ B u i ↔ D.edist u z ≤ (↑(i*r) : ℕ∞) := by
      simp [B]
    have monoB (u : G) : Monotone (B u) := by
      intro i j hij z hz
      apply (mem _ _ _).mpr
      exact ((mem _ _ _).mp hz).trans (by exact_mod_cast Nat.mul_le_mul_right r hij)
    have grow (u g : G) (hg : D.edist 1 g ≤ r) (i : ℕ) (x : G) (hx : x ∈ B u i) :
        x * g ∈ B u (i+1) := by
      apply (mem _ _ _).mpr
      rw [Nat.succ_mul, Nat.cast_add]
      exact D.edist_triangle.trans (add_le_add ((mem _ _ _).mp hx) (shift S x g r hg))
    let k := 1 + Nat.log 2 N * m
    have large (u : G) : N < 2 * (B u k).card := by
      have mcard : Monotone (fun i => (B u i).card) :=
        fun _ _ hij => Finset.card_le_card (monoB u hij)
      refine above_half _ mcard m N hm ?_ ?_
      · exact Finset.card_pos.mpr ⟨u, (mem u u 1).mpr (by simp)⟩
      intro i _hi hsmall
      have pos : 0 < (B u i).card := Finset.card_pos.mpr ⟨u, (mem u u i).mpr (by simp)⟩
      obtain ⟨Y, hy, hy', bd⟩ := amplify (B u i) pos hsmall
      obtain ⟨H, T, hH, ht, inc⟩ := trap Y hy hy'
      obtain ⟨g, hg, out⟩ := escape H T hH ht
      have py : 0 < Y.card := by change N ≤ 4 * Y.card at hy; omega
      have cross := Nat.mul_le_mul_left (B u i).card (inc g out)
      have bound : (B u i).card ≤ m * ((B u i).filter fun x => x * g ∉ B u i).card := by
        apply Nat.le_of_mul_le_mul_right _ py
        refine cross.trans ?_
        rw [mul_left_comm]
        refine (Nat.mul_le_mul_left q (bd g)).trans ?_
        unfold m
        exact le_of_eq (by ring)
      exact bound.trans (Nat.mul_le_mul_left m
        (more_points _ _ (monoB u (Nat.le_succ i)) g (grow u g hg i)))
    have hd : D.ediam ≤ (↑(2 * (k*r)) : ℕ∞) := by
      refine SimpleGraph.ediam_le_of_edist_le fun u v => ?_
      obtain ⟨z, hu, hv⟩ := two_large _ _ (large u) (large v)
      rw [two_mul, Nat.cast_add]
      have hv' := (mem v z k).mp hv
      rw [SimpleGraph.edist_comm] at hv'
      exact D.edist_triangle.trans (add_le_add ((mem u z k).mp hu) hv')
    have dn : D.diam ≤ 2 * (k*r) := by
      simpa [SimpleGraph.diam] using ENat.toNat_le_toNat hd (ENat.natCast_ne_top _)
    exact le_trans (Nat.cast_le.mpr dn) (scale N a b r m hN hr hmL)
  let d := Real.log N ^ (b+1+a+32)
  have hd : 0 ≤ d := pow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) _
  suffices groupDiam G ≤ ⌊d⌋₊ from (Nat.cast_le.mpr this).trans (Nat.floor_le hd)
  unfold groupDiam
  apply csSup_le
  · exact ⟨_, Set.univ, Subgroup.closure_univ, rfl⟩
  rintro n ⟨S, hS, hn⟩
  exact Nat.le_floor (by rw [← hn]; exact target S hS)

end OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R3
