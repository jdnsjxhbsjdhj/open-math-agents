import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1
import Mathlib

/-!
Every torsion-free non-abelian 2-generated δ-hyperbolic group contains four nontrivial
elements with pairwise non-conjugate nonzero powers.

Strategy:
1. Word metric properties, linear growth of powers, and cyclicity of centralizers.
2. Doubled Gromov product `gp` and the local-to-global chain lemma.
3. Construction of a Schottky pair `(U, V)` from powers of the two non-commuting generators
   with uniformly bounded corner Gromov products `≤ C` and large step lengths.
4. Rectangle-pinching lemma for quasi-geodesic axes of `x_r = U^r * V^r` and `y = x_s^{±1}`.
5. Choosing `r_0 < r_1 < r_2 < r_3` spaced by `2 * |Ball(R₀)| * r_k + 1`, pigeonhole on
   both the `U`-run and `V`-run of `x_{r_i}` forces a conjugate of `U` and a conjugate of `V`
   to commute with `x_{r_j}`, contradicting non-commutativity of `U` and `V`.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1_H2

/- ### Part 1: Word metric, linear growth, and cyclic centralizers -/

private noncomputable def wd {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (u v : G) : ℕ :=
  sInf {k : ℕ | ∃ s : FreeGroup (Fin 2), s.toWord.length = k ∧ f s = u⁻¹ * v}

private lemma wd_nonempty {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (u v : G) :
    {k : ℕ | ∃ s : FreeGroup (Fin 2), s.toWord.length = k ∧ f s = u⁻¹ * v}.Nonempty := by
  obtain ⟨s, hs⟩ := hsurj (u⁻¹ * v)
  exact ⟨s.toWord.length, s, rfl, hs⟩

private lemma wd_spec {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (u v : G) :
    ∃ s : FreeGroup (Fin 2), s.toWord.length = wd f u v ∧ f s = u⁻¹ * v :=
  Nat.sInf_mem (wd_nonempty f hsurj u v)

private lemma wd_le_of_eq {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    {u v : G} {s : FreeGroup (Fin 2)} (hs : f s = u⁻¹ * v) :
    wd f u v ≤ s.toWord.length :=
  Nat.sInf_le ⟨s, rfl, hs⟩

private lemma wd_le_list {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    {u v : G} {L : List (Fin 2 × Bool)} (hL : f (FreeGroup.mk L) = u⁻¹ * v) :
    wd f u v ≤ L.length := by
  have h1 : wd f u v ≤ (FreeGroup.mk L).toWord.length := wd_le_of_eq f hL
  have h2 : (FreeGroup.mk L).toWord.length ≤ L.length := FreeGroup.norm_mk_le
  exact h1.trans h2

private lemma wd_self {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (u : G) :
    wd f u u = 0 := by
  apply Nat.eq_zero_of_le_zero
  have h := wd_le_of_eq f (u := u) (v := u) (s := 1) (by simp)
  simpa using h

private lemma wd_mul_left {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (x u v : G) :
    wd f (x * u) (x * v) = wd f u v := by
  unfold wd
  congr 1
  ext k
  simp [mul_inv_rev, mul_assoc]

private lemma wd_one_inv {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (x : G) :
    wd f 1 x⁻¹ = wd f 1 x := by
  have hle : ∀ y : G, wd f 1 y⁻¹ ≤ wd f 1 y := by
    intro y
    obtain ⟨s, hslen, hsf⟩ := wd_spec f hsurj 1 y
    have hinv : f s⁻¹ = (1 : G)⁻¹ * y⁻¹ := by
      simp [map_inv, hsf]
    have h1 := wd_le_of_eq f hinv
    have h2 : s⁻¹.toWord.length = s.toWord.length := by
      rw [FreeGroup.toWord_inv, FreeGroup.invRev_length]
    omega
  exact le_antisymm (hle x) (by simpa using hle x⁻¹)

private lemma wd_symm {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (u v : G) :
    wd f u v = wd f v u := by
  have h1 : wd f u v = wd f 1 (u⁻¹ * v) := by
    rw [← wd_mul_left f u⁻¹ u v, inv_mul_cancel]
  have h2 : wd f v u = wd f 1 (v⁻¹ * u) := by
    rw [← wd_mul_left f v⁻¹ v u, inv_mul_cancel]
  rw [h1, h2, ← wd_one_inv f hsurj (u⁻¹ * v)]
  simp [mul_inv_rev]

private lemma wd_triangle {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (u v w : G) :
    wd f u w ≤ wd f u v + wd f v w := by
  obtain ⟨s₁, hl₁, hf₁⟩ := wd_spec f hsurj u v
  obtain ⟨s₂, hl₂, hf₂⟩ := wd_spec f hsurj v w
  have hL : f (FreeGroup.mk (s₁.toWord ++ s₂.toWord)) = u⁻¹ * w := by
    rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord, FreeGroup.mk_toWord, map_mul, hf₁, hf₂]
    group
  have hle := wd_le_list f hL
  simpa [List.length_append, hl₁, hl₂] using hle

private lemma wd_pow_le {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (g : G) (n : ℕ) :
    wd f 1 (g ^ n) ≤ n * wd f 1 g := by
  induction n with
  | zero => simp [wd_self]
  | succ n ih =>
    calc
      wd f 1 (g ^ (n + 1)) = wd f 1 (g ^ n * g) := by rw [pow_succ]
      _ ≤ wd f 1 (g ^ n) + wd f (g ^ n) (g ^ n * g) := wd_triangle f hsurj 1 (g ^ n) (g ^ n * g)
      _ = wd f 1 (g ^ n) + wd f 1 g := by
        rw [← wd_mul_left f (g ^ n) 1 g, mul_one]
      _ ≤ n * wd f 1 g + wd f 1 g := Nat.add_le_add_right ih _
      _ = (n + 1) * wd f 1 g := by ring

private lemma wd_zpow_natAbs {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (g : G) (k : ℤ) :
    wd f 1 (g ^ k) = wd f 1 (g ^ k.natAbs) := by
  cases Int.natAbs_eq k with
  | inl h =>
    have : (k.natAbs : ℤ) = k := h.symm
    rw [← zpow_natCast, this]
  | inr h =>
    have : (k.natAbs : ℤ) = -k := by omega
    rw [← zpow_natCast, this, zpow_neg, wd_one_inv f hsurj]

private lemma wd_geodesic_point {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (u v : G) (k : ℕ) (hk : k ≤ wd f u v) :
    ∃ x : G, wd f u x = k ∧ wd f x v = wd f u v - k := by
  obtain ⟨s, hslen, hsf⟩ := wd_spec f hsurj u v
  let L₁ := s.toWord.take k
  let L₂ := s.toWord.drop k
  let x := u * f (FreeGroup.mk L₁)
  have h1 : wd f u x ≤ k := by
    have h := wd_le_list f (u := u) (v := x) (L := L₁) (by simp [x])
    exact h.trans (by simp [L₁, hslen, hk])
  have h2 : wd f x v ≤ wd f u v - k := by
    have hL : f (FreeGroup.mk L₂) = x⁻¹ * v := by
      have happ : FreeGroup.mk L₁ * FreeGroup.mk L₂ = s := by
        rw [FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]
      have hmul : f (FreeGroup.mk L₁) * f (FreeGroup.mk L₂) = u⁻¹ * v := by
        rw [← map_mul, happ, hsf]
      calc
        f (FreeGroup.mk L₂) = (f (FreeGroup.mk L₁))⁻¹ * (u⁻¹ * v) := by
          rw [← hmul]; group
        _ = x⁻¹ * v := by simp [x, mul_inv_rev, mul_assoc]
    have h := wd_le_list f hL
    exact h.trans (by simp [L₂, hslen])
  have htri := wd_triangle f hsurj u x v
  exact ⟨x, by omega, by omega⟩

private lemma finite_ball {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (R : ℕ) :
    {x : G | wd f 1 x ≤ R}.Finite := by
  let S : Set (List (Fin 2 × Bool)) := {L | L.length ≤ R}
  have hSfin : S.Finite := by
    let φ : (Σ k : Fin (R + 1), Fin k.1 → Fin 2 × Bool) → List (Fin 2 × Bool) :=
      fun ⟨_, g⟩ => List.ofFn g
    have hsub : S ⊆ Set.range φ := by
      intro L hL
      refine ⟨⟨⟨L.length, Nat.lt_succ_of_le hL⟩, fun i => L.get i⟩, ?_⟩
      simp [φ]
    exact (Set.finite_range φ).subset hsub
  have hsubG : {x : G | wd f 1 x ≤ R} ⊆ (fun L => f (FreeGroup.mk L)) '' S := by
    intro x hx
    obtain ⟨s, hslen, hsf⟩ := wd_spec f hsurj 1 x
    refine ⟨s.toWord, by simpa [S, hslen] using hx, ?_⟩
    simpa [FreeGroup.mk_toWord] using hsf
  exact (hSfin.image _).subset hsubG

private lemma pow_inj_of_tf {G : Type} [Group G]
    (hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1) {g : G} (hg : g ≠ 1) :
    Function.Injective (fun n : ℕ => g ^ n) := by
  intro a b hab
  wlog hle : a ≤ b generalizing a b
  · exact (this hab.symm (le_of_not_ge hle)).symm
  by_contra hne
  have hsub : g ^ (b - a) = 1 := by
    dsimp only at hab
    have h1 : g ^ a * g ^ (b - a) = g ^ a * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hab]
    exact mul_left_cancel h1
  exact hg (hTF g (b - a) (by omega) hsub)

private lemma zpow_ne_one_of_tf {G : Type} [Group G]
    (hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    {g : G} (hg : g ≠ 1) {k : ℤ} (hk : k ≠ 0) : g ^ k ≠ 1 := by
  intro hgk
  have hnat : g ^ k.natAbs = 1 := by
    cases Int.natAbs_eq k with
    | inl h =>
      have : (k.natAbs : ℤ) = k := h.symm
      rw [← zpow_natCast, this]
      exact hgk
    | inr h =>
      have : (k.natAbs : ℤ) = -k := by omega
      rw [← zpow_natCast, this, zpow_neg, hgk, inv_one]
  exact hg (hTF g k.natAbs (Int.natAbs_ne_zero.mpr hk) hnat)

private lemma exists_lin_le_two_pow (a b : ℕ) : ∃ j : ℕ, a * j + b ≤ 2 ^ j := by
  have hquad : ∀ k : ℕ, 4 ≤ k → k * k ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk4 : k < 4
      · interval_cases k <;> omega
      · have h1 := ih (by omega)
        rw [pow_succ, mul_two]
        nlinarith
  refine ⟨a + b + 4, ?_⟩
  have h1 := hquad (a + b + 4) (by omega)
  nlinarith

private lemma linear_growth {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    {g : G} (hg : g ≠ 1) :
    ∃ B : ℕ, 0 < B ∧ ∀ m : ℕ, m / B ≤ wd f 1 (g ^ m) + B * wd f 1 g := by
  classical
  let ballFin : Finset G := (finite_ball f hsurj (4 * δ + 1)).toFinset
  let B : ℕ := ballFin.card
  have hBpos : 0 < B := by
    refine Finset.card_pos.mpr ⟨1, ?_⟩
    simp [ballFin, wd_self]
  let D (m : ℕ) : ℕ := (Finset.range (m + 1)).sup (fun k => wd f 1 (g ^ k))
  have hD_le : ∀ m k, k ≤ m → wd f 1 (g ^ k) ≤ D m := fun m k hk =>
    Finset.le_sup (f := fun k => wd f 1 (g ^ k)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hD_exists : ∀ m, ∃ k ≤ m, wd f 1 (g ^ k) = D m := by
    intro m
    have hne : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
    obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range (m + 1)) hne
      (fun k => wd f 1 (g ^ k))
    exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), hmax.symm⟩
  have hD_mono : Monotone D := by
    intro a b hab
    exact Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hab 1))
  have hD_step : ∀ n : ℕ, D n < D (n + B) := by
    intro n
    by_contra hnot
    have hDeq : D (n + B) = D n := le_antisymm (le_of_not_gt hnot) (hD_mono (Nat.le_add_right n B))
    obtain ⟨k₀, hk₀, hDk₀⟩ := hD_exists n
    let D₀ : ℕ := wd f 1 (g ^ k₀)
    have hD₀_eq : D₀ = D (n + B) := hDk₀.trans hDeq.symm
    obtain ⟨x, hx1, hx2⟩ := wd_geodesic_point f hsurj 1 (g ^ k₀) (D₀ / 2) (Nat.div_le_self _ _)
    have hsub : ∀ j : ℤ, j.natAbs ≤ n + B → ((k₀ : ℤ) - j).natAbs ≤ n + B →
        wd f x (g ^ j) ≤ (D₀ - D₀ / 2) + 2 * δ := by
      intro j hj1 hj2
      have h1j : wd f 1 (g ^ j) ≤ D₀ := by
        rw [wd_zpow_natAbs f hsurj, hD₀_eq]
        exact hD_le (n + B) j.natAbs hj1
      have hkj : wd f (g ^ k₀) (g ^ j) ≤ D₀ := by
        have heq : wd f (g ^ k₀) (g ^ j) = wd f 1 (g ^ (j - (k₀ : ℤ))) := by
          rw [← wd_mul_left f (g ^ (-(k₀ : ℤ))) (g ^ k₀) (g ^ j)]
          have hl : g ^ (-(k₀ : ℤ)) * g ^ k₀ = 1 := by
            rw [← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero]
          have hr : g ^ (-(k₀ : ℤ)) * g ^ j = g ^ (j - (k₀ : ℤ)) := by
            rw [← zpow_add]; ring_nf
          rw [hl, hr]
        rw [heq, wd_zpow_natAbs f hsurj, hD₀_eq]
        have habs : (j - (k₀ : ℤ)).natAbs = ((k₀ : ℤ) - j).natAbs := by
          rw [← Int.natAbs_neg]; ring_nf
        rw [habs]
        exact hD_le (n + B) _ hj2
      have h4 := hδ 1 (g ^ k₀) x (g ^ j)
      have hmax : max (wd f 1 x + wd f (g ^ k₀) (g ^ j)) (wd f 1 (g ^ j) + wd f (g ^ k₀) x) ≤
          D₀ + (D₀ - D₀ / 2) := by
        rw [wd_symm f hsurj (g ^ k₀) x]
        apply max_le <;> omega
      omega
    have hmap : ∀ p : Fin (B + 1), x⁻¹ * g ^ (p : ℕ) * x ∈ ballFin := by
      intro p
      have hpB : (p : ℕ) ≤ B := Nat.lt_succ_iff.mp p.2
      have hj1 : wd f x (g ^ ((k₀ : ℤ) - (p : ℕ))) ≤ (D₀ - D₀ / 2) + 2 * δ :=
        hsub ((k₀ : ℤ) - (p : ℕ)) (by omega) (by
          have : (k₀ : ℤ) - ((k₀ : ℤ) - (p : ℕ)) = (p : ℕ) := by ring
          rw [this]; simp; omega)
      have hj2 : wd f x (g ^ (-(p : ℕ) : ℤ)) ≤ (D₀ - D₀ / 2) + 2 * δ :=
        hsub (-(p : ℕ) : ℤ) (by simp; omega) (by
          have : (k₀ : ℤ) - (-(p : ℕ) : ℤ) = ((k₀ + p : ℕ) : ℤ) := by push_cast; ring
          rw [this]; simp; omega)
      have h4 := hδ x (g ^ (p : ℕ) * x) 1 (g ^ k₀)
      have hd1 : wd f x (g ^ (p : ℕ) * x) = wd f 1 (x⁻¹ * g ^ (p : ℕ) * x) := by
        rw [← wd_mul_left f x⁻¹ x (g ^ (p : ℕ) * x), inv_mul_cancel, mul_assoc]
      have hd2 : wd f (g ^ (p : ℕ) * x) (g ^ k₀) = wd f x (g ^ ((k₀ : ℤ) - (p : ℕ))) := by
        rw [← wd_mul_left f (g ^ (-(p : ℕ) : ℤ)) (g ^ (p : ℕ) * x) (g ^ k₀)]
        have hl : g ^ (-(p : ℕ) : ℤ) * (g ^ (p : ℕ) * x) = x := by
          rw [← mul_assoc, ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
        have hr : g ^ (-(p : ℕ) : ℤ) * g ^ k₀ = g ^ ((k₀ : ℤ) - (p : ℕ)) := by
          rw [← zpow_natCast, ← zpow_add]; ring_nf
        rw [hl, hr]
      have hd3 : wd f (g ^ (p : ℕ) * x) 1 = wd f x (g ^ (-(p : ℕ) : ℤ)) := by
        rw [← wd_mul_left f (g ^ (-(p : ℕ) : ℤ)) (g ^ (p : ℕ) * x) 1]
        have hl : g ^ (-(p : ℕ) : ℤ) * (g ^ (p : ℕ) * x) = x := by
          rw [← mul_assoc, ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
        rw [hl, mul_one]
      have hx1' : wd f x 1 = D₀ / 2 := by rw [wd_symm f hsurj x 1, hx1]
      rw [hd1, hd2, hd3, hx1'] at h4
      have hbound : wd f 1 (x⁻¹ * g ^ (p : ℕ) * x) ≤ 4 * δ + 1 := by
        have hmax : max (D₀ / 2 + wd f x (g ^ ((k₀ : ℤ) - (p : ℕ))))
            (wd f x (g ^ k₀) + wd f x (g ^ (-(p : ℕ) : ℤ))) ≤ D₀ + 2 * δ + 1 := by
          apply max_le <;> omega
        omega
      simpa [ballFin] using hbound
    have hinj : Function.Injective (fun p : Fin (B + 1) => x⁻¹ * g ^ (p : ℕ) * x) := by
      intro p₁ p₂ heq
      have hpow : g ^ (p₁ : ℕ) = g ^ (p₂ : ℕ) := by
        have h1 : x⁻¹ * g ^ (p₁ : ℕ) = x⁻¹ * g ^ (p₂ : ℕ) := mul_right_cancel heq
        exact mul_left_cancel h1
      exact Fin.ext (pow_inj_of_tf hTF hg hpow)
    have hcard : B + 1 ≤ B := by
      have h1 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (B + 1))))
        (t := ballFin) (fun p : Fin (B + 1) => x⁻¹ * g ^ (p : ℕ) * x)
        (fun p _ => hmap p) (fun p₁ _ p₂ _ h => hinj h)
      simpa [B] using h1
    omega
  have hD_lin : ∀ q : ℕ, q ≤ D (q * B) := by
    intro q
    induction q with
    | zero => exact Nat.zero_le _
    | succ q ih =>
      have hstep := hD_step (q * B)
      have heq : (q + 1) * B = q * B + B := by ring
      rw [heq]
      omega
  refine ⟨B, hBpos, ?_⟩
  intro m
  by_cases hm : m < B
  · rw [Nat.div_eq_of_lt hm]
    exact Nat.zero_le _
  · push Not at hm
    obtain ⟨k₀, hk₀, hDk₀⟩ := hD_exists m
    have hk₀_gt : m - B < k₀ := by
      by_contra hle
      push Not at hle
      have h1 : D m ≤ D (m - B) := by
        rw [← hDk₀]
        exact hD_le (m - B) k₀ hle
      have h2 := hD_step (m - B)
      rw [Nat.sub_add_cancel hm] at h2
      omega
    have htri := wd_triangle f hsurj 1 (g ^ m) (g ^ k₀)
    have hdiff : wd f (g ^ m) (g ^ k₀) ≤ B * wd f 1 g := by
      have heq : wd f (g ^ m) (g ^ k₀) = wd f 1 (g ^ (m - k₀)) := by
        rw [wd_symm f hsurj (g ^ m) (g ^ k₀), ← wd_mul_left f (g ^ k₀)⁻¹ (g ^ k₀) (g ^ m),
          inv_mul_cancel]
        have hmul : (g ^ k₀)⁻¹ * g ^ m = g ^ (m - k₀) := by
          rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_of_le hk₀]
        rw [hmul]
      rw [heq]
      exact (wd_pow_le f hsurj g (m - k₀)).trans (Nat.mul_le_mul_right _ (by omega))
    have hDm : m / B ≤ D m := by
      have hmul : (m / B) * B ≤ m := Nat.div_mul_le_self m B
      exact (hD_lin (m / B)).trans (hD_mono hmul)
    omega

private lemma doubling_bound {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    {g w : G} (hcomm : w * g = g * w)
    (hmin : ∀ k : ℤ, wd f 1 w ≤ wd f 1 (w * g ^ k))
    {N : ℕ} (hN : wd f 1 (g ^ N) ≤ wd f 1 w) :
    wd f 1 (g ^ (2 * N)) ≤ wd f 1 (g ^ N) + 4 * δ := by
  have hcommN : w * g ^ N = g ^ N * w := (Commute.pow_right hcomm N).eq
  have h4a := hδ 1 (w * g ^ N) w (g ^ N)
  have hda1 : wd f (w * g ^ N) (g ^ N) = wd f 1 w := by
    rw [wd_symm f hsurj, ← wd_mul_left f (g ^ N)⁻¹ (g ^ N) (w * g ^ N), inv_mul_cancel, hcommN,
      inv_mul_cancel_left]
  have hda2 : wd f (w * g ^ N) w = wd f 1 (g ^ N) := by
    rw [wd_symm f hsurj, ← wd_mul_left f w⁻¹ w (w * g ^ N), inv_mul_cancel, inv_mul_cancel_left]
  have hda3 : wd f w (g ^ N) = wd f 1 (w * g ^ (-(N : ℤ))) := by
    rw [wd_symm f hsurj, ← wd_mul_left f (g ^ N)⁻¹ (g ^ N) w, inv_mul_cancel]
    have heq : (g ^ N)⁻¹ * w = w * g ^ (-(N : ℤ)) := by
      rw [zpow_neg, zpow_natCast, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hcommN, mul_assoc,
        mul_inv_cancel, mul_one]
    rw [heq]
  rw [hda1, hda2, hda3] at h4a
  have hmin1 : wd f 1 w ≤ wd f 1 (w * g ^ N) := by simpa [zpow_natCast] using hmin (N : ℤ)
  have hmin2 : wd f 1 w ≤ wd f 1 (w * g ^ (-(N : ℤ))) := hmin (-(N : ℤ))
  have hup1 : wd f 1 (w * g ^ N) ≤ wd f 1 w + 2 * δ := by omega
  have hup2 : wd f 1 (w * g ^ (-(N : ℤ))) ≤ wd f 1 w + 2 * δ := by omega
  have h4b := hδ (w * g ^ N) (w * g ^ (-(N : ℤ))) 1 w
  have hdb1 : wd f (w * g ^ N) (w * g ^ (-(N : ℤ))) = wd f 1 (g ^ (2 * N)) := by
    rw [wd_mul_left f w (g ^ N) (g ^ (-(N : ℤ))),
      ← wd_mul_left f (g ^ N)⁻¹ (g ^ N) (g ^ (-(N : ℤ))), inv_mul_cancel]
    have heq : (g ^ N)⁻¹ * g ^ (-(N : ℤ)) = (g ^ (2 * N))⁻¹ := by
      rw [zpow_neg, zpow_natCast, ← mul_inv_rev, ← pow_add, two_mul]
    rw [heq, wd_one_inv f hsurj]
  have hdb2 : wd f (w * g ^ N) 1 = wd f 1 (w * g ^ N) := wd_symm f hsurj _ _
  have hdb3 : wd f (w * g ^ (-(N : ℤ))) 1 = wd f 1 (w * g ^ (-(N : ℤ))) := wd_symm f hsurj _ _
  have hdb4 : wd f (w * g ^ (-(N : ℤ))) w = wd f 1 (g ^ N) := by
    rw [wd_symm f hsurj, ← wd_mul_left f w⁻¹ w (w * g ^ (-(N : ℤ))), inv_mul_cancel,
      inv_mul_cancel_left, zpow_neg, zpow_natCast, wd_one_inv f hsurj]
  rw [hdb1, hdb2, hdb3, hdb4, hda2] at h4b
  omega

private lemma centralizer_isCyclic {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    {g : G} (hg : g ≠ 1) :
    ∃ d : G, ∀ u : G, u * g = g * u → u ∈ Subgroup.zpowers d := by
  classical
  obtain ⟨B, hBpos, hlin⟩ := linear_growth f hsurj hδ hTF hg
  let L₀ : ℕ := wd f 1 g
  obtain ⟨j₀, hj₀'⟩ := exists_lin_le_two_pow (B * (4 * δ)) (B * (L₀ + B * L₀ + 1))
  have hj₀ : B * (L₀ + 4 * j₀ * δ + B * L₀ + 1) ≤ 2 ^ j₀ := by
    have : B * (L₀ + 4 * j₀ * δ + B * L₀ + 1) = B * (4 * δ) * j₀ + B * (L₀ + B * L₀ + 1) := by
      ring
    omega
  let Rmax : ℕ := L₀ + 4 * j₀ * δ
  have hcoset_bound : ∀ u : G, u * g = g * u → ∃ k : ℤ, wd f 1 (u * g ^ k) ≤ Rmax := by
    intro u hu
    let S : Set ℕ := {r | ∃ k : ℤ, wd f 1 (u * g ^ k) = r}
    have hSne : S.Nonempty := ⟨wd f 1 u, 0, by simp⟩
    obtain ⟨k, hk⟩ := Nat.sInf_mem hSne
    refine ⟨k, ?_⟩
    let w : G := u * g ^ k
    have hwcomm : w * g = g * w := by
      simp only [w, mul_assoc]
      have hgcomm : g ^ k * g = g * g ^ k := (Commute.zpow_left (Commute.refl g) k).eq
      rw [hgcomm, ← mul_assoc, hu, mul_assoc]
    have hwmin : ∀ m : ℤ, wd f 1 w ≤ wd f 1 (w * g ^ m) := by
      intro m
      rw [hk]
      exact Nat.sInf_le ⟨k + m, by simp [w, mul_assoc, ← zpow_add]⟩
    by_contra hgt
    push Not at hgt
    have hgt' : Rmax < wd f 1 w := hgt
    have hind : ∀ j : ℕ, j ≤ j₀ → wd f 1 (g ^ (2 ^ j)) ≤ L₀ + 4 * j * δ := by
      intro j hj
      induction j with
      | zero => simp [L₀]
      | succ j ih =>
        have hprev := ih (by omega)
        have hleR : wd f 1 (g ^ (2 ^ j)) ≤ wd f 1 w := by
          have h1 : 4 * j * δ ≤ 4 * j₀ * δ := by nlinarith
          have h2 : L₀ + 4 * j * δ ≤ Rmax := by
            dsimp only [Rmax]
            omega
          dsimp only [L₀, Rmax] at hprev h2 hgt' ⊢
          omega
        have hdub := doubling_bound f hsurj hδ hwcomm hwmin hleR
        have heq : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        rw [heq]
        have : 4 * (j + 1) * δ = 4 * j * δ + 4 * δ := by ring
        omega
    have hup := hind j₀ le_rfl
    have hlo := hlin (2 ^ j₀)
    have hdiv : L₀ + 4 * j₀ * δ + B * L₀ + 1 ≤ 2 ^ j₀ / B :=
      (Nat.le_div_iff_mul_le hBpos).mpr (by simpa [mul_comm] using hj₀)
    have hL₀_eq : L₀ = wd f 1 g := rfl
    rw [hL₀_eq] at hup hdiv
    omega
  let H : Subgroup G := Subgroup.centralizer ({g} : Set G)
  have hgH : g ∈ H := Subgroup.mem_centralizer_iff.mpr fun m hm => by
    rw [Set.mem_singleton_iff] at hm
    subst hm
    rfl
  let g₀ : H := ⟨g, hgH⟩
  let Z : Subgroup H := Subgroup.zpowers g₀
  have hH_comm : ∀ x : H, x.1 * g = g * x.1 := fun x =>
    (Subgroup.mem_centralizer_iff.mp x.2 g rfl).symm
  have hZ_central : ∀ (x : H) (z : Z), x * z.1 = z.1 * x := by
    intro x z
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp z.2
    apply Subtype.ext
    have hzk : z.1.1 = g ^ k := by
      have := congrArg Subtype.val hk
      simpa [g₀] using this.symm
    change x.1 * z.1.1 = z.1.1 * x.1
    rw [hzk]
    exact (Commute.zpow_right (hH_comm x) k).eq
  have hZ_norm : Z.Normal := ⟨fun z hz x => by
    have := hZ_central x ⟨z, hz⟩
    rw [this, mul_inv_cancel_right]
    exact hz⟩
  have : Z.Normal := hZ_norm
  let Q := H ⧸ Z
  have hQ_fin : Finite Q := by
    let SH : Set H := {w : H | wd f 1 w.1 ≤ Rmax}
    have hSH_fin : SH.Finite :=
      (finite_ball f hsurj Rmax).preimage (Subtype.val_injective.injOn)
    have hsurjQ : (Set.univ : Set Q) ⊆ QuotientGroup.mk '' SH := by
      intro q _
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨k, hk⟩ := hcoset_bound u.1 (hH_comm u)
      let w : H := u * g₀ ^ k
      have hwS : w ∈ SH := by
        change wd f 1 (u.1 * g ^ k) ≤ Rmax
        exact hk
      refine ⟨w, hwS, ?_⟩
      change QuotientGroup.mk (u * g₀ ^ k) = QuotientGroup.mk u
      rw [QuotientGroup.mk_mul]
      have hgk : (QuotientGroup.mk (g₀ ^ k) : Q) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩)
      rw [hgk, mul_one]
    exact Set.finite_univ_iff.mp ((hSH_fin.image _).subset hsurjQ)
  let _ : Fintype Q := Fintype.ofFinite Q
  have hzpow_inj : Function.Injective (fun k : ℤ => g ^ k) := by
    rw [injective_zpow_iff_not_isOfFinOrder, isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, hpow⟩
    exact hg (hTF g n hn.ne' hpow)
  let expZ (z : Z) : ℤ := Classical.choose (Subgroup.mem_zpowers_iff.mp z.2)
  have hexpZ : ∀ z : Z, g ^ expZ z = z.1.1 := by
    intro z
    have h := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp z.2)
    have hval := congrArg Subtype.val h
    simpa [g₀, expZ] using hval
  have hexpZ_eq : ∀ (z : Z) (k : ℤ), g ^ k = z.1.1 → expZ z = k := fun z k hk =>
    hzpow_inj ((hexpZ z).trans hk.symm)
  have hexpZ_one : expZ 1 = 0 := hexpZ_eq 1 0 (by simp)
  have hexpZ_mul : ∀ a b : Z, expZ (a * b) = expZ a + expZ b := by
    intro a b
    apply hexpZ_eq
    rw [zpow_add, hexpZ a, hexpZ b]
    rfl
  choose sec hsec using QuotientGroup.mk_surjective (s := Z)
  have hcoc_mem : ∀ (x : H) (q : Q), sec q * x * (sec (q * QuotientGroup.mk x))⁻¹ ∈ Z := by
    intro x q
    rw [← QuotientGroup.eq_one_iff]
    simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hsec]
  let coc (x : H) (q : Q) : Z := ⟨sec q * x * (sec (q * QuotientGroup.mk x))⁻¹, hcoc_mem x q⟩
  let V : H →* Multiplicative ℤ :=
    { toFun := fun x => Multiplicative.ofAdd (∑ q : Q, expZ (coc x q))
      map_one' := by
        have h1 : ∀ q : Q, expZ (coc 1 q) = 0 := fun q => by
          have hc : coc 1 q = 1 := Subtype.ext (by simp [coc])
          rw [hc, hexpZ_one]
        simp [h1]
      map_mul' := fun x y => by
        have hmul : ∀ q : Q, expZ (coc (x * y) q) =
            expZ (coc x q) + expZ (coc y (q * QuotientGroup.mk x)) := by
          intro q
          rw [← hexpZ_mul]
          congr 1
          apply Subtype.ext
          change sec q * (x * y) * (sec (q * QuotientGroup.mk (x * y)))⁻¹ =
            (sec q * x * (sec (q * QuotientGroup.mk x))⁻¹) *
              (sec (q * QuotientGroup.mk x) * y *
                (sec (q * QuotientGroup.mk x * QuotientGroup.mk y))⁻¹)
          rw [QuotientGroup.mk_mul, mul_assoc q]
          group
        change Multiplicative.ofAdd (∑ q : Q, expZ (coc (x * y) q)) =
          Multiplicative.ofAdd ((∑ q : Q, expZ (coc x q)) + ∑ q : Q, expZ (coc y q))
        congr 1
        calc
          ∑ q : Q, expZ (coc (x * y) q)
            = ∑ q : Q, (expZ (coc x q) + expZ (coc y (q * QuotientGroup.mk x))) := by
              congr 1; funext q; exact hmul q
          _ = (∑ q : Q, expZ (coc x q)) + ∑ q : Q, expZ (coc y (q * QuotientGroup.mk x)) :=
              Finset.sum_add_distrib
          _ = (∑ q : Q, expZ (coc x q)) + ∑ q : Q, expZ (coc y q) := by
              congr 1
              exact Fintype.sum_equiv (Equiv.mulRight (QuotientGroup.mk x)) _ _ (fun _ => rfl) }
  have hVz : ∀ z : Z, Multiplicative.toAdd (V z.1) = (Fintype.card Q : ℤ) * expZ z := by
    intro z
    have hconst : ∀ q : Q, coc z.1 q = z := by
      intro q
      apply Subtype.ext
      have hq : QuotientGroup.mk z.1 = (1 : Q) := (QuotientGroup.eq_one_iff _).mpr z.2
      change sec q * z.1 * (sec (q * QuotientGroup.mk z.1))⁻¹ = z.1
      rw [hq, mul_one, hZ_central (sec q) z, mul_inv_cancel_right]
    change ∑ q : Q, expZ (coc z.1 q) = (Fintype.card Q : ℤ) * expZ z
    simp [hconst]
  have hV_inj : Function.Injective V := by
    rw [injective_iff_map_eq_one]
    intro x hx
    let k : ℕ := orderOf (QuotientGroup.mk x : Q)
    have hk_pos : 0 < k := orderOf_pos (QuotientGroup.mk x : Q)
    have hxk_mem : x ^ k ∈ Z := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
      exact pow_orderOf_eq_one (QuotientGroup.mk x : Q)
    let z : Z := ⟨x ^ k, hxk_mem⟩
    have hcard_pos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨1⟩
    have hVk : Multiplicative.toAdd (V z.1) = 0 := by
      have : V z.1 = 1 := by
        change V (x ^ k) = 1
        rw [map_pow, hx, one_pow]
      rw [this]
      rfl
    have hexp0 : expZ z = 0 := by
      have hmul0 : (Fintype.card Q : ℤ) * expZ z = 0 := (hVz z).symm.trans hVk
      rcases mul_eq_zero.mp hmul0 with hcard0 | hz0
      · exact absurd (Int.natCast_eq_zero.mp hcard0) hcard_pos.ne'
      · exact hz0
    have hxpow : x.1 ^ k = 1 := by
      have h1 := hexpZ z
      rw [hexp0, zpow_zero] at h1
      simpa [z] using h1.symm
    exact Subtype.ext (hTF x.1 k hk_pos.ne' hxpow)
  have hZcyc : IsCyclic V.range := inferInstance
  obtain ⟨⟨d₀, hd₀_range⟩, hd₀_gen⟩ := hZcyc
  obtain ⟨dH, hdH⟩ := hd₀_range
  refine ⟨dH.1, ?_⟩
  intro u hu
  let uH : H := ⟨u, Subgroup.mem_centralizer_iff.mpr fun m hm => by
    rw [Set.mem_singleton_iff] at hm
    subst hm
    exact hu.symm⟩
  obtain ⟨k, hk⟩ := hd₀_gen ⟨V uH, uH, rfl⟩
  have hVk : V (dH ^ k) = V uH := by
    have h1 := congrArg Subtype.val hk
    simpa [← hdH, map_zpow] using h1
  have huEq : dH ^ k = uH := hV_inj hVk
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, by
    have := congrArg Subtype.val huEq
    simpa [uH] using this⟩

private lemma commute_of_zpow_commute {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcomm : x ^ m * y ^ n = y ^ n * x ^ m) : x * y = y * x := by
  have hxm : x ^ m ≠ 1 := zpow_ne_one_of_tf hTF hx hm
  have hyn : y ^ n ≠ 1 := zpow_ne_one_of_tf hTF hy hn
  obtain ⟨d₁, hd₁⟩ := centralizer_isCyclic f hsurj hδ hTF hxm
  have hx_mem : x ∈ Subgroup.zpowers d₁ :=
    hd₁ x (Commute.zpow_right (Commute.refl x) m).eq
  have hyn_mem : y ^ n ∈ Subgroup.zpowers d₁ := hd₁ (y ^ n) hcomm.symm
  obtain ⟨k₁, hk₁⟩ := Subgroup.mem_zpowers_iff.mp hx_mem
  obtain ⟨k₂, hk₂⟩ := Subgroup.mem_zpowers_iff.mp hyn_mem
  have hxy_n : x * y ^ n = y ^ n * x := by
    rw [← hk₁, ← hk₂, ← zpow_add, ← zpow_add, add_comm]
  obtain ⟨d₂, hd₂⟩ := centralizer_isCyclic f hsurj hδ hTF hyn
  have hx_mem2 : x ∈ Subgroup.zpowers d₂ := hd₂ x hxy_n
  have hy_mem2 : y ∈ Subgroup.zpowers d₂ :=
    hd₂ y (Commute.zpow_right (Commute.refl y) n).eq
  obtain ⟨j₁, hj₁⟩ := Subgroup.mem_zpowers_iff.mp hx_mem2
  obtain ⟨j₂, hj₂⟩ := Subgroup.mem_zpowers_iff.mp hy_mem2
  rw [← hj₁, ← hj₂, ← zpow_add, ← zpow_add, add_comm]

private lemma not_zpow_eq_of_not_commute {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    {x y : G} (hnc : ¬ Commute x y) :
    ∀ p q : ℤ, p ≠ 0 → x ^ p ≠ y ^ q := by
  intro p q hp heq
  have hx : x ≠ 1 := fun h => hnc (by rw [h]; exact Commute.one_left y)
  have hy : y ≠ 1 := fun h => hnc (by rw [h]; exact Commute.one_right x)
  have hxp : x ^ p ≠ 1 := zpow_ne_one_of_tf hTF hx hp
  have hq : q ≠ 0 := by
    rintro rfl
    rw [zpow_zero] at heq
    exact hxp heq
  have hcomm : x ^ p * y ^ q = y ^ q * x ^ p := by rw [heq]
  exact hnc (commute_of_zpow_commute f hsurj hδ hTF hx hy hp hq hcomm)

/- ### Part 2: Doubled Gromov product and the Chain Lemma -/

private noncomputable def gp {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (w x y : G) : ℕ :=
  wd f x w + wd f y w - wd f x y

private lemma gp_add_dist {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (w x y : G) :
    gp f w x y + wd f x y = wd f x w + wd f y w := by
  have htri : wd f x y ≤ wd f x w + wd f y w := by
    rw [wd_symm f hsurj y w]
    exact wd_triangle f hsurj x w y
  dsimp only [gp]
  omega

private lemma gp_symm {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (w x y : G) :
    gp f w x y = gp f w y x := by
  dsimp only [gp]
  rw [wd_symm f hsurj x y, add_comm]

private lemma gp_mul_left {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (g w x y : G) :
    gp f (g * w) (g * x) (g * y) = gp f w x y := by
  simp only [gp, wd_mul_left]

private lemma gp_self_left {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (w y : G) :
    gp f w w y = 0 := by
  simp only [gp, wd_self, zero_add]
  rw [wd_symm f hsurj y w]
  omega

private lemma gp_self_right {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (w x : G) :
    gp f w x w = 0 := by
  rw [gp_symm f hsurj, gp_self_left f hsurj]

private lemma gp_pair_sum {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (a b c : G) :
    gp f a b c + gp f b a c = 2 * wd f a b := by
  have h1 := gp_add_dist f hsurj a b c
  have h2 := gp_add_dist f hsurj b a c
  have hs1 := wd_symm f hsurj a b
  have hs2 := wd_symm f hsurj b c
  have hs3 := wd_symm f hsurj a c
  omega

private lemma gp_ultrametric {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (w x y z : G) :
    min (gp f w x y) (gp f w y z) ≤ gp f w x z + 2 * δ := by
  have h4 := hδ x z y w
  have hxy := gp_add_dist f hsurj w x y
  have hyz := gp_add_dist f hsurj w y z
  have hxz := gp_add_dist f hsurj w x z
  have hs1 := wd_symm f hsurj z w
  have hs2 := wd_symm f hsurj y z
  have hs3 := wd_symm f hsurj x w
  have hs4 := wd_symm f hsurj y w
  rcases le_total (wd f x y + wd f z w) (wd f x w + wd f z y) with h | h
  · have h4' : wd f x z + wd f y w ≤ wd f x w + wd f z y + 2 * δ := by
      have hmax : max (wd f x y + wd f z w) (wd f x w + wd f z y) = wd f x w + wd f z y :=
        max_eq_right h
      omega
    have hyz_le : gp f w y z ≤ gp f w x z + 2 * δ := by omega
    exact (min_le_right _ _).trans hyz_le
  · have h4' : wd f x z + wd f y w ≤ wd f x y + wd f z w + 2 * δ := by
      have hmax : max (wd f x y + wd f z w) (wd f x w + wd f z y) = wd f x y + wd f z w :=
        max_eq_left h
      omega
    have hxy_le : gp f w x y ≤ gp f w x z + 2 * δ := by omega
    exact (min_le_left _ _).trans hxy_le

private lemma gp_le_two_dist_left {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (w x y : G) :
    gp f w x y ≤ 2 * wd f x w := by
  have h1 := gp_add_dist f hsurj w x y
  have htri := wd_triangle f hsurj y x w
  have hs1 := wd_symm f hsurj x y
  have hs2 := wd_symm f hsurj y x
  omega

private lemma chain_gp_forward {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (p : ℕ → G) (n A : ℕ)
    (hstep : ∀ k < n, A + 2 * δ < wd f (p k) (p (k + 1)))
    (hcorner : ∀ k, 0 < k → k < n → gp f (p k) (p (k - 1)) (p (k + 1)) ≤ A) :
    ∀ j, j < n → ∀ i, i < j → gp f (p j) (p i) (p (j + 1)) ≤ A + 2 * δ := by
  intro j
  induction j with
  | zero =>
    intro _ i hi
    omega
  | succ j ih =>
    intro hjn i hi
    by_cases hij : i = j
    · subst hij
      have hc := hcorner (i + 1) (by omega) hjn
      have : i + 1 - 1 = i := by omega
      rw [this] at hc
      omega
    · have hij_lt : i < j := by omega
      have hih := ih (by omega) i hij_lt
      have hps := gp_pair_sum f hsurj (p j) (p (j + 1)) (p i)
      have hsym1 := gp_symm f hsurj (p j) (p (j + 1)) (p i)
      have hsym2 := gp_symm f hsurj (p (j + 1)) (p j) (p i)
      have hst := hstep j (by omega)
      have hbig : A + 2 * δ < gp f (p (j + 1)) (p j) (p i) := by omega
      have hult := gp_ultrametric f hsurj hδ (p (j + 1)) (p j) (p i) (p (j + 2))
      have hc := hcorner (j + 1) (by omega) hjn
      have h1 : j + 1 - 1 = j := by omega
      have h2 : j + 1 + 1 = j + 2 := by omega
      rw [h1, h2] at hc
      have hmin : min (gp f (p (j + 1)) (p j) (p i)) (gp f (p (j + 1)) (p i) (p (j + 2))) ≤
          A + 2 * δ := by omega
      rcases le_total (gp f (p (j + 1)) (p j) (p i)) (gp f (p (j + 1)) (p i) (p (j + 2))) with h | h
      · rw [min_eq_left h] at hmin; omega
      · rw [min_eq_right h] at hmin; exact hmin

private lemma chain_gp_backward {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (p : ℕ → G) (n A : ℕ)
    (hstep : ∀ k < n, A + 2 * δ < wd f (p k) (p (k + 1)))
    (hcorner : ∀ k, 0 < k → k < n → gp f (p k) (p (k - 1)) (p (k + 1)) ≤ A)
    {i j : ℕ} (hi : 0 < i) (hij : i < j) (hjn : j ≤ n) :
    gp f (p i) (p (i - 1)) (p j) ≤ A + 2 * δ := by
  let q : ℕ → G := fun k => p (n - k)
  have hstep_q : ∀ k < n, A + 2 * δ < wd f (q k) (q (k + 1)) := by
    intro k hk
    dsimp only [q]
    have h1 : n - k = (n - (k + 1)) + 1 := by omega
    rw [h1, wd_symm f hsurj]
    exact hstep (n - (k + 1)) (by omega)
  have hcorner_q : ∀ k, 0 < k → k < n → gp f (q k) (q (k - 1)) (q (k + 1)) ≤ A := by
    intro k hk1 hk2
    dsimp only [q]
    have h1 : n - (k - 1) = (n - k) + 1 := by omega
    have h2 : n - (k + 1) = (n - k) - 1 := by omega
    rw [h1, h2, gp_symm f hsurj]
    exact hcorner (n - k) (by omega) (by omega)
  have hres := chain_gp_forward f hsurj hδ q n A hstep_q hcorner_q
    (n - i) (by omega) (n - j) (by omega)
  dsimp only [q] at hres
  have h1 : n - (n - i) = i := by omega
  have h2 : n - (n - j) = j := by omega
  have h3 : n - (n - i + 1) = i - 1 := by omega
  rw [h1, h2, h3, gp_symm f hsurj] at hres
  exact hres

private lemma chain_gp_interior {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (p : ℕ → G) (n A : ℕ)
    (hstep : ∀ k < n, A + 3 * δ < wd f (p k) (p (k + 1)))
    (hcorner : ∀ k, 0 < k → k < n → gp f (p k) (p (k - 1)) (p (k + 1)) ≤ A)
    {i : ℕ} (hi : i ≤ n) :
    gp f (p i) (p 0) (p n) ≤ A + 4 * δ := by
  by_cases hi0 : i = 0
  · subst hi0; rw [gp_self_left f hsurj]; omega
  by_cases hin : i = n
  · subst hin; rw [gp_self_right f hsurj]; omega
  have hstep2 : ∀ k < n, A + 2 * δ < wd f (p k) (p (k + 1)) := fun k hk => by
    have := hstep k hk; omega
  have hback : gp f (p i) (p (i - 1)) (p n) ≤ A + 2 * δ :=
    chain_gp_backward f hsurj hδ p n A hstep2 hcorner (by omega) (by omega) le_rfl
  have hbig : A + 4 * δ < gp f (p i) (p (i - 1)) (p 0) := by
    by_cases hi1 : i = 1
    · subst hi1
      have hst := hstep 0 (by omega)
      simp only [zero_add] at hst
      have hgp : gp f (p 1) (p 0) (p 0) = 2 * wd f (p 0) (p 1) := by
        simp only [gp, wd_self, Nat.sub_zero]; omega
      simp only [Nat.sub_self]
      omega
    · have hfwd : gp f (p (i - 1)) (p 0) (p i) ≤ A + 2 * δ := by
        have h := chain_gp_forward f hsurj hδ p n A hstep2 hcorner (i - 1) (by omega) 0 (by omega)
        have : i - 1 + 1 = i := by omega
        rwa [this] at h
      have hps := gp_pair_sum f hsurj (p (i - 1)) (p i) (p 0)
      have hsym := gp_symm f hsurj (p (i - 1)) (p i) (p 0)
      have hst := hstep (i - 1) (by omega)
      have : i - 1 + 1 = i := by omega
      rw [this] at hst
      omega
  have hult := gp_ultrametric f hsurj hδ (p i) (p (i - 1)) (p 0) (p n)
  have hmin : min (gp f (p i) (p (i - 1)) (p 0)) (gp f (p i) (p 0) (p n)) ≤ A + 4 * δ := by omega
  rcases le_total (gp f (p i) (p (i - 1)) (p 0)) (gp f (p i) (p 0) (p n)) with h | h
  · rw [min_eq_left h] at hmin; omega
  · rw [min_eq_right h] at hmin; exact hmin

private lemma chain_dist_ge {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (p : ℕ → G) (n A : ℕ)
    (hstep : ∀ k < n, A + 2 * δ < wd f (p k) (p (k + 1)))
    (hcorner : ∀ k, 0 < k → k < n → gp f (p k) (p (k - 1)) (p (k + 1)) ≤ A) :
    ∀ j, j ≤ n → j ≤ wd f (p 0) (p j) := by
  intro j
  induction j with
  | zero => intro _; exact Nat.zero_le _
  | succ j ih =>
    intro hjn
    by_cases hj0 : j = 0
    · subst hj0
      have hst := hstep 0 (by omega)
      omega
    · have hih := ih (by omega)
      have hfwd := chain_gp_forward f hsurj hδ p n A hstep hcorner j (by omega) 0 (by omega)
      have hadd := gp_add_dist f hsurj (p j) (p 0) (p (j + 1))
      have hst := hstep j (by omega)
      have hsym := wd_symm f hsurj (p (j + 1)) (p j)
      omega

/- ### Part 3: Almost-geodesic powers, bounded overlap, and Schottky pair -/

private lemma exists_good_power {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    {g : G} (hg : g ≠ 1) :
    ∃ k : ℕ, 0 < k ∧ gp f 1 (g ^ k)⁻¹ (g ^ k) + 10 * δ < wd f 1 (g ^ k) := by
  obtain ⟨B, hBpos, hlin⟩ := linear_growth f hsurj hδ hTF hg
  by_contra hnone
  push Not at hnone
  have hstep : ∀ j : ℕ, wd f 1 (g ^ (2 ^ (j + 1))) ≤ wd f 1 (g ^ (2 ^ j)) + 10 * δ := by
    intro j
    have hkpos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hbad := hnone (2 ^ j) hkpos
    let U : G := g ^ (2 ^ j)
    have hbad' : wd f 1 U ≤ gp f 1 U⁻¹ U + 10 * δ := hbad
    have hgp : gp f 1 U⁻¹ U + wd f U⁻¹ U = wd f U⁻¹ 1 + wd f U 1 := gp_add_dist f hsurj 1 U⁻¹ U
    have h1 : wd f U⁻¹ 1 = wd f 1 U := by rw [wd_symm f hsurj, wd_one_inv f hsurj]
    have h2 : wd f U 1 = wd f 1 U := wd_symm f hsurj U 1
    have h3 : wd f U⁻¹ U = wd f 1 (g ^ (2 ^ (j + 1))) := by
      rw [← wd_mul_left f U U⁻¹ U, mul_inv_cancel]
      have : U * U = g ^ (2 ^ (j + 1)) := by
        simp only [U, ← pow_add, pow_succ, mul_two]
      rw [this]
    change wd f 1 (g ^ (2 ^ (j + 1))) ≤ wd f 1 U + 10 * δ
    omega
  have hind : ∀ j : ℕ, wd f 1 (g ^ (2 ^ j)) ≤ wd f 1 g + 10 * δ * j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hs := hstep j
      have : 10 * δ * (j + 1) = 10 * δ * j + 10 * δ := by ring
      omega
  obtain ⟨j₀, hj₀'⟩ := exists_lin_le_two_pow (B * (10 * δ)) (B * (wd f 1 g + B * wd f 1 g + 1))
  have hj₀ : B * (wd f 1 g + 10 * δ * j₀ + B * wd f 1 g + 1) ≤ 2 ^ j₀ := by
    have : B * (wd f 1 g + 10 * δ * j₀ + B * wd f 1 g + 1) =
        B * (10 * δ) * j₀ + B * (wd f 1 g + B * wd f 1 g + 1) := by ring
    omega
  have hup := hind j₀
  have hlo := hlin (2 ^ j₀)
  have hdiv : wd f 1 g + 10 * δ * j₀ + B * wd f 1 g + 1 ≤ 2 ^ j₀ / B :=
    (Nat.le_div_iff_mul_le hBpos).mpr (by simpa [mul_comm] using hj₀)
  omega

private lemma pow_chain_gp {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    {U : G} (hU : gp f 1 U⁻¹ U + 10 * δ < wd f 1 U) :
    (∀ k m : ℕ, gp f 1 (U ^ (-(k : ℤ))) (U ^ (m : ℤ)) ≤ gp f 1 U⁻¹ U + 4 * δ) ∧
    (∀ k : ℕ, k ≤ wd f 1 (U ^ k)) := by
  let A₀ : ℕ := gp f 1 U⁻¹ U
  have hstep_gen : ∀ n : ℕ, ∀ k < n, A₀ + 3 * δ < wd f (U ^ k) (U ^ (k + 1)) := by
    intro n k _
    rw [← wd_mul_left f (U ^ k)⁻¹ (U ^ k) (U ^ (k + 1)), inv_mul_cancel]
    have : (U ^ k)⁻¹ * U ^ (k + 1) = U := by rw [pow_succ, inv_mul_cancel_left]
    rw [this]; omega
  have hcorner_gen : ∀ n : ℕ, ∀ k, 0 < k → k < n →
      gp f (U ^ k) (U ^ (k - 1)) (U ^ (k + 1)) ≤ A₀ := by
    intro n k hk _
    have heq : gp f (U ^ k) (U ^ (k - 1)) (U ^ (k + 1)) = gp f 1 U⁻¹ U := by
      rw [← gp_mul_left f (U ^ k)⁻¹ (U ^ k) (U ^ (k - 1)) (U ^ (k + 1)), inv_mul_cancel]
      have h1 : (U ^ k)⁻¹ * U ^ (k - 1) = U⁻¹ := by
        have hpow : U ^ k = U ^ (k - 1) * U := by rw [← pow_succ, Nat.sub_add_cancel hk]
        rw [hpow, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      have h2 : (U ^ k)⁻¹ * U ^ (k + 1) = U := by rw [pow_succ, inv_mul_cancel_left]
      rw [h1, h2]
    rw [heq]
  refine ⟨?_, ?_⟩
  · intro k m
    have hint := chain_gp_interior f hsurj hδ (fun i => U ^ i) (k + m) A₀
      (hstep_gen (k + m)) (hcorner_gen (k + m)) (i := k) (by omega)
    rw [← gp_mul_left f (U ^ k)⁻¹ (U ^ k) (U ^ 0) (U ^ (k + m)), inv_mul_cancel] at hint
    have h1 : (U ^ k)⁻¹ * U ^ 0 = U ^ (-(k : ℤ)) := by simp [zpow_neg, zpow_natCast]
    have h2 : (U ^ k)⁻¹ * U ^ (k + m) = U ^ (m : ℤ) := by
      rw [pow_add, inv_mul_cancel_left, zpow_natCast]
    rwa [h1, h2] at hint
  · intro k
    have hdist := chain_dist_ge f hsurj hδ (fun i => U ^ i) k A₀
      (fun j hj => by have := hstep_gen k j hj; omega) (hcorner_gen k) k le_rfl
    simpa using hdist

private lemma exists_approx_dist {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (q : ℕ → G) (M_step : ℕ) :
    ∀ (N' T : ℕ),
      (∀ j < N', wd f (q j) (q (j + 1)) ≤ M_step) →
      T ≤ wd f (q 0) (q N') →
      ∃ j ≤ N', wd f (q 0) (q j) ≤ T + M_step ∧ T ≤ wd f (q 0) (q j) + M_step := by
  intro N'
  induction N' with
  | zero =>
    intro T _ hT
    rw [wd_self] at hT
    exact ⟨0, le_rfl, by rw [wd_self]; omega, by rw [wd_self]; omega⟩
  | succ N' ih =>
    intro T hstep hT
    by_cases hle : T ≤ wd f (q 0) (q N')
    · obtain ⟨j, hj, h1, h2⟩ := ih T (fun k hk => hstep k (by omega)) hle
      exact ⟨j, by omega, h1, h2⟩
    · have htri := wd_triangle f hsurj (q 0) (q N') (q (N' + 1))
      have hs := hstep N' (Nat.lt_succ_self N')
      exact ⟨N', Nat.le_succ N', by omega, by omega⟩

private lemma exists_ge_dist {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (q : ℕ → G) (M_step : ℕ) :
    ∀ (N' T : ℕ),
      (∀ j < N', wd f (q j) (q (j + 1)) ≤ M_step) →
      T ≤ wd f (q 0) (q N') →
      ∃ j ≤ N', T ≤ wd f (q 0) (q j) ∧ wd f (q 0) (q j) ≤ T + M_step := by
  intro N'
  induction N' with
  | zero =>
    intro T _ hT
    rw [wd_self] at hT
    exact ⟨0, le_rfl, by rw [wd_self]; omega, by rw [wd_self]; omega⟩
  | succ N' ih =>
    intro T hstep hT
    by_cases hle : T ≤ wd f (q 0) (q N')
    · obtain ⟨j, hj, h1, h2⟩ := ih T (fun k hk => hstep k (by omega)) hle
      exact ⟨j, by omega, h1, h2⟩
    · have htri := wd_triangle f hsurj (q 0) (q N') (q (N' + 1))
      have hs := hstep N' (Nat.lt_succ_self N')
      exact ⟨N' + 1, le_rfl, hT, by omega⟩

private lemma bounded_overlap {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    {X Y : G} (hdisj : ∀ p q : ℤ, p ≠ 0 → X ^ p ≠ Y ^ q)
    {A_X A_Y : ℕ}
    (hAX : ∀ i k : ℕ, i ≤ k → gp f (X ^ i) 1 (X ^ k) ≤ A_X)
    (hAY : ∀ j m : ℕ, j ≤ m → gp f (Y ^ j) 1 (Y ^ m) ≤ A_Y) :
    ∃ B : ℕ, ∀ k m : ℕ, gp f 1 (X ^ k) (Y ^ m) ≤ B := by
  classical
  let R : ℕ := wd f 1 Y + max A_X A_Y + 4 * δ
  let ballR : Finset G := (finite_ball f hsurj R).toFinset
  let N_ball : ℕ := ballR.card
  refine ⟨2 * (N_ball + 1) * wd f 1 X + 2 * wd f 1 Y, ?_⟩
  intro k m
  by_contra hgt
  push Not at hgt
  have hgp_le_X : gp f 1 (X ^ k) (Y ^ m) ≤ 2 * wd f 1 (X ^ k) := by
    have h := gp_le_two_dist_left f hsurj 1 (X ^ k) (Y ^ m)
    rwa [wd_symm f hsurj (X ^ k) 1] at h
  have hgp_le_Y : gp f 1 (X ^ k) (Y ^ m) ≤ 2 * wd f 1 (Y ^ m) := by
    have h := gp_le_two_dist_left f hsurj 1 (Y ^ m) (X ^ k)
    rw [gp_symm f hsurj] at h
    rwa [wd_symm f hsurj (Y ^ m) 1] at h
  have hmul2 : 2 * (N_ball + 1) * wd f 1 X = 2 * ((N_ball + 1) * wd f 1 X) := by ring
  have hk_ge : N_ball + 1 ≤ k := by
    have h1 : wd f 1 (X ^ k) ≤ k * wd f 1 X := wd_pow_le f hsurj X k
    by_contra hlt
    push Not at hlt
    have h2 : k * wd f 1 X ≤ (N_ball + 1) * wd f 1 X := Nat.mul_le_mul_right _ (by omega)
    omega
  have hYstep : ∀ j < m, wd f (Y ^ j) (Y ^ (j + 1)) ≤ wd f 1 Y := by
    intro j _
    rw [← wd_mul_left f (Y ^ j)⁻¹ (Y ^ j) (Y ^ (j + 1)), inv_mul_cancel]
    have : (Y ^ j)⁻¹ * Y ^ (j + 1) = Y := by rw [pow_succ, inv_mul_cancel_left]
    rw [this]
  have hpair : ∀ i : Fin (N_ball + 1), ∃ j ≤ m, (X ^ i.1)⁻¹ * Y ^ j ∈ ballR := by
    intro i
    have hi_le_k : i.1 ≤ k := by omega
    have hXi_le : wd f 1 (X ^ i.1) ≤ (N_ball + 1) * wd f 1 X :=
      (wd_pow_le f hsurj X i.1).trans (Nat.mul_le_mul_right _ (by omega))
    have hXi_le_Ym : wd f 1 (X ^ i.1) ≤ wd f 1 (Y ^ m) := by omega
    obtain ⟨j, hjm, hY_ge, hY_le⟩ := exists_ge_dist f hsurj (fun r => Y ^ r) (wd f 1 Y) m
      (wd f 1 (X ^ i.1)) hYstep (by simpa using hXi_le_Ym)
    simp only [pow_zero] at hY_ge hY_le
    refine ⟨j, hjm, ?_⟩
    have hgpX : 2 * wd f 1 (X ^ i.1) ≤ gp f 1 (X ^ i.1) (X ^ k) + A_X := by
      have hps := gp_pair_sum f hsurj 1 (X ^ i.1) (X ^ k)
      have hax := hAX i.1 k hi_le_k
      omega
    have hgpY : 2 * wd f 1 (Y ^ j) ≤ gp f 1 (Y ^ j) (Y ^ m) + A_Y := by
      have hps := gp_pair_sum f hsurj 1 (Y ^ j) (Y ^ m)
      have hay := hAY j m hjm
      omega
    have hult1 := gp_ultrametric f hsurj hδ 1 (X ^ k) (Y ^ m) (Y ^ j)
    have hult2 := gp_ultrametric f hsurj hδ 1 (X ^ i.1) (X ^ k) (Y ^ j)
    have hsymY := gp_symm f hsurj 1 (Y ^ m) (Y ^ j)
    have hlow1 : 2 * wd f 1 (X ^ i.1) ≤ gp f 1 (X ^ k) (Y ^ j) + max A_X A_Y + 2 * δ := by
      have hA : A_Y ≤ max A_X A_Y := le_max_right _ _
      rcases le_total (gp f 1 (X ^ k) (Y ^ m)) (gp f 1 (Y ^ m) (Y ^ j)) with h | h
      · rw [min_eq_left h] at hult1; omega
      · rw [min_eq_right h] at hult1; omega
    have hlow2 : 2 * wd f 1 (X ^ i.1) ≤ gp f 1 (X ^ i.1) (Y ^ j) + max A_X A_Y + 4 * δ := by
      have hA : A_X ≤ max A_X A_Y := le_max_left _ _
      rcases le_total (gp f 1 (X ^ i.1) (X ^ k)) (gp f 1 (X ^ k) (Y ^ j)) with h | h
      · rw [min_eq_left h] at hult2; omega
      · rw [min_eq_right h] at hult2; omega
    have hadd := gp_add_dist f hsurj 1 (X ^ i.1) (Y ^ j)
    have hs1 := wd_symm f hsurj (X ^ i.1) 1
    have hs2 := wd_symm f hsurj (Y ^ j) 1
    have hdist : wd f (X ^ i.1) (Y ^ j) ≤ R := by
      dsimp only [R]; omega
    have hmul : wd f 1 ((X ^ i.1)⁻¹ * Y ^ j) = wd f (X ^ i.1) (Y ^ j) := by
      rw [← wd_mul_left f (X ^ i.1) 1 ((X ^ i.1)⁻¹ * Y ^ j), mul_one, mul_inv_cancel_left]
    simpa [ballR, hmul] using hdist
  choose jOf hjOf_le hjOf_mem using hpair
  let mapF : Fin (N_ball + 1) → {g : G // g ∈ ballR} :=
    fun i => ⟨(X ^ i.1)⁻¹ * Y ^ (jOf i), hjOf_mem i⟩
  have hcard : Fintype.card {g : G // g ∈ ballR} < Fintype.card (Fin (N_ball + 1)) := by
    simp [N_ball]
  obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt mapF hcard
  have hval : (X ^ i₁.1)⁻¹ * Y ^ (jOf i₁) = (X ^ i₂.1)⁻¹ * Y ^ (jOf i₂) :=
    congrArg Subtype.val heq
  have hpow : X ^ ((i₂.1 : ℤ) - (i₁.1 : ℤ)) = Y ^ ((jOf i₂ : ℤ) - (jOf i₁ : ℤ)) := by
    rw [zpow_sub, zpow_sub, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
    calc
      X ^ i₂.1 * (X ^ i₁.1)⁻¹ = X ^ i₂.1 * ((X ^ i₁.1)⁻¹ * Y ^ (jOf i₁)) * (Y ^ (jOf i₁))⁻¹ := by
        group
      _ = X ^ i₂.1 * ((X ^ i₂.1)⁻¹ * Y ^ (jOf i₂)) * (Y ^ (jOf i₁))⁻¹ := by rw [hval]
      _ = Y ^ (jOf i₂) * (Y ^ (jOf i₁))⁻¹ := by group
  have hp_ne : (i₂.1 : ℤ) - (i₁.1 : ℤ) ≠ 0 := by
    intro h0
    exact hne (Fin.ext (by omega))
  exact hdisj _ _ hp_ne hpow

/- ### Part 4: Rectangle-pinching lemma and blockWord chains -/

private lemma rect_pinch {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    {P Q S R p q : G} {L A M_step : ℕ}
    (hPS : wd f P S ≤ L) (hQR : wd f Q R ≤ L)
    (hp : gp f p S R ≤ A) (hq : gp f q P Q ≤ A)
    (hs_lo : 3 * L + A ≤ wd f S p)
    (hs_hi : wd f S p + 3 * L + M_step ≤ wd f S R)
    (ht_lo : wd f S p + wd f P R ≤ wd f P q + wd f S R + M_step)
    (ht_hi : wd f P q + wd f S R ≤ wd f S p + wd f P R + M_step) :
    wd f p q ≤ M_step + A + 6 * δ := by
  have hp_add := gp_add_dist f hsurj p S R
  have hq_add := gp_add_dist f hsurj q P Q
  have htri_PR1 := wd_triangle f hsurj P S R
  have htri_PR2 := wd_triangle f hsurj S P R
  have htri_PR3 := wd_triangle f hsurj P Q R
  have htri_PR4 := wd_triangle f hsurj P R Q
  have hs_PS := wd_symm f hsurj P S
  have hs_QR := wd_symm f hsurj Q R
  have hs_PR := wd_symm f hsurj P R
  have hs_pS := wd_symm f hsurj p S
  have hs_pR := wd_symm f hsurj p R
  have hs_qP := wd_symm f hsurj q P
  have hs_qQ := wd_symm f hsurj q Q
  have hs_qR := wd_symm f hsurj q R
  have hs_pP := wd_symm f hsurj p P
  -- Step A: bound `wd f q R + wd f P q`
  have hA : wd f q R + wd f P q ≤ wd f P R + A + 2 * δ := by
    have h4 := hδ q R P Q
    have h1 : wd f q P + wd f R Q + wd f P q ≤ wd f P Q + wd f P R + A := by omega
    have h2 : wd f q Q + wd f R P + wd f P q ≤ wd f P Q + wd f P R + A := by omega
    rcases le_total (wd f q P + wd f R Q) (wd f q Q + wd f R P) with h | h
    · rw [max_eq_right h] at h4; omega
    · rw [max_eq_left h] at h4; omega
  -- Step B: bound `wd f p P + wd f S R`
  have hB : wd f p P + wd f S R ≤ wd f S p + wd f P R + 2 * δ := by
    have h4 := hδ p P S R
    have h1 : wd f p S + wd f P R ≤ wd f S p + wd f P R := by omega
    have h2 : wd f p R + wd f P S ≤ wd f S p + wd f P R := by omega
    rcases le_total (wd f p S + wd f P R) (wd f p R + wd f P S) with h | h
    · rw [max_eq_right h] at h4; omega
    · rw [max_eq_left h] at h4; omega
  -- Step C: combine on `(p, q, P, R)`
  have h4 := hδ p q P R
  have h1 : wd f p P + wd f q R ≤ wd f P R + M_step + A + 4 * δ := by omega
  have h2 : wd f p R + wd f q P ≤ wd f P R + M_step + A := by omega
  rcases le_total (wd f p P + wd f q R) (wd f p R + wd f q P) with h | h
  · rw [max_eq_right h] at h4; omega
  · rw [max_eq_left h] at h4; omega

private def blockWord {G : Type} [Group G] (X Y : G) (r : ℕ) (idx : ℕ) : G :=
  let q := idx / (2 * r)
  let rem := idx % (2 * r)
  if rem < r then
    (X ^ r * Y ^ r) ^ q * X ^ rem
  else
    (X ^ r * Y ^ r) ^ q * X ^ r * Y ^ (rem - r)

private lemma blockWord_zero {G : Type} [Group G] (X Y : G) (r : ℕ) (hr : 0 < r) :
    blockWord X Y r 0 = 1 := by
  simp [blockWord, hr]

private lemma blockWord_mul {G : Type} [Group G] (X Y : G) (r : ℕ) (hr : 0 < r) (k : ℕ) :
    blockWord X Y r (2 * r * k) = (X ^ r * Y ^ r) ^ k := by
  have h2r : 0 < 2 * r := by omega
  simp [blockWord, Nat.mul_div_cancel_left k h2r, hr]

private lemma blockWord_first_half {G : Type} [Group G] (X Y : G) (r : ℕ) (hr : 0 < r)
    (k a : ℕ) (ha : a < r) :
    blockWord X Y r (2 * r * k + a) = (X ^ r * Y ^ r) ^ k * X ^ a := by
  have h2r : 0 < 2 * r := by omega
  have hdiv : (2 * r * k + a) / (2 * r) = k := by
    rw [Nat.mul_add_div h2r, Nat.div_eq_of_lt (by omega), add_zero]
  have hmod : (2 * r * k + a) % (2 * r) = a := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  simp [blockWord, hdiv, hmod, ha]

private lemma blockWord_second_half {G : Type} [Group G] (X Y : G) (r : ℕ) (hr : 0 < r)
    (k b : ℕ) (hb : b < r) :
    blockWord X Y r (2 * r * k + r + b) = (X ^ r * Y ^ r) ^ k * X ^ r * Y ^ b := by
  have h2r : 0 < 2 * r := by omega
  have heq : 2 * r * k + r + b = 2 * r * k + (r + b) := by omega
  rw [heq]
  have hdiv : (2 * r * k + (r + b)) / (2 * r) = k := by
    rw [Nat.mul_add_div h2r, Nat.div_eq_of_lt (by omega), add_zero]
  have hmod : (2 * r * k + (r + b)) % (2 * r) = r + b := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hnotlt : ¬ (r + b < r) := by omega
  simp [blockWord, hdiv, hmod, hnotlt]

private lemma blockWord_step {G : Type} [Group G] (X Y : G) (r : ℕ) (hr : 0 < r) (idx : ℕ) :
    blockWord X Y r (idx + 1) =
      blockWord X Y r idx * (if idx % (2 * r) < r then X else Y) := by
  have h2r : 0 < 2 * r := by omega
  let q := idx / (2 * r)
  let rem := idx % (2 * r)
  have hidx : idx = 2 * r * q + rem := (Nat.div_add_mod idx (2 * r)).symm
  have hrem : rem < 2 * r := Nat.mod_lt idx h2r
  by_cases h1 : rem < r
  · rw [if_pos h1]
    have hcur : blockWord X Y r idx = (X ^ r * Y ^ r) ^ q * X ^ rem := by
      rw [hidx]; exact blockWord_first_half X Y r hr q rem h1
    by_cases h2 : rem + 1 < r
    · have hnxt : blockWord X Y r (idx + 1) = (X ^ r * Y ^ r) ^ q * X ^ (rem + 1) := by
        have : idx + 1 = 2 * r * q + (rem + 1) := by omega
        rw [this]; exact blockWord_first_half X Y r hr q (rem + 1) h2
      rw [hcur, hnxt, pow_succ, mul_assoc]
    · have hrem_eq : rem + 1 = r := by omega
      have hnxt : blockWord X Y r (idx + 1) = (X ^ r * Y ^ r) ^ q * X ^ r * Y ^ 0 := by
        have : idx + 1 = 2 * r * q + r + 0 := by omega
        rw [this]; exact blockWord_second_half X Y r hr q 0 hr
      rw [hcur, hnxt, pow_zero, mul_one, ← hrem_eq, pow_succ]
      group
  · rw [if_neg h1]
    let b := rem - r
    have hb : b < r := by omega
    have hcur : blockWord X Y r idx = (X ^ r * Y ^ r) ^ q * X ^ r * Y ^ b := by
      have : idx = 2 * r * q + r + b := by omega
      rw [this]; exact blockWord_second_half X Y r hr q b hb
    by_cases h2 : b + 1 < r
    · have hnxt : blockWord X Y r (idx + 1) = (X ^ r * Y ^ r) ^ q * X ^ r * Y ^ (b + 1) := by
        have : idx + 1 = 2 * r * q + r + (b + 1) := by omega
        rw [this]; exact blockWord_second_half X Y r hr q (b + 1) h2
      rw [hcur, hnxt, pow_succ]
      group
    · have hb_eq : b + 1 = r := by omega
      have hnxt : blockWord X Y r (idx + 1) = (X ^ r * Y ^ r) ^ (q + 1) := by
        have hmul : 2 * r * (q + 1) = 2 * r * q + 2 * r := by ring
        have : idx + 1 = 2 * r * (q + 1) := by omega
        rw [this]; exact blockWord_mul X Y r hr (q + 1)
      rw [hcur, hnxt, pow_succ, ← hb_eq, pow_succ]
      group

private lemma blockWord_same_mod {G : Type} [Group G] (X Y : G) (r : ℕ) (_hr : 0 < r)
    {j₁ j₂ : ℕ} (hmod : j₁ % (2 * r) = j₂ % (2 * r)) :
    blockWord X Y r j₂ * (blockWord X Y r j₁)⁻¹ =
      (X ^ r * Y ^ r) ^ (((j₂ / (2 * r) : ℕ) : ℤ) - ((j₁ / (2 * r) : ℕ) : ℤ)) := by
  let w : G := X ^ r * Y ^ r
  dsimp only [blockWord]
  rw [← hmod]
  split_ifs
  · calc
      (w ^ (j₂ / (2 * r)) * X ^ (j₁ % (2 * r))) *
          (w ^ (j₁ / (2 * r)) * X ^ (j₁ % (2 * r)))⁻¹
        = w ^ (j₂ / (2 * r)) * (w ^ (j₁ / (2 * r)))⁻¹ := by group
      _ = w ^ (((j₂ / (2 * r) : ℕ) : ℤ) - ((j₁ / (2 * r) : ℕ) : ℤ)) := by
        rw [zpow_sub, zpow_natCast, zpow_natCast]
  · calc
      (w ^ (j₂ / (2 * r)) * X ^ r * Y ^ (j₁ % (2 * r) - r)) *
          (w ^ (j₁ / (2 * r)) * X ^ r * Y ^ (j₁ % (2 * r) - r))⁻¹
        = w ^ (j₂ / (2 * r)) * (w ^ (j₁ / (2 * r)))⁻¹ := by group
      _ = w ^ (((j₂ / (2 * r) : ℕ) : ℤ) - ((j₁ / (2 * r) : ℕ) : ℤ)) := by
        rw [zpow_sub, zpow_natCast, zpow_natCast]

private lemma blockWord_chain_props {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    {X Y : G} {C M_step r : ℕ} (hr : 0 < r)
    (hX_lo : C + 10 * δ < wd f 1 X) (hY_lo : C + 10 * δ < wd f 1 Y)
    (hX_hi : wd f 1 X ≤ M_step) (hY_hi : wd f 1 Y ≤ M_step)
    (hXX : gp f 1 X⁻¹ X ≤ C) (hYY : gp f 1 Y⁻¹ Y ≤ C)
    (hXY : gp f 1 X⁻¹ Y ≤ C) (hYX : gp f 1 Y⁻¹ X ≤ C) :
    (∀ idx, wd f (blockWord X Y r idx) (blockWord X Y r (idx + 1)) ≤ M_step) ∧
    (∀ n idx, idx ≤ n → gp f (blockWord X Y r idx) 1 (blockWord X Y r n) ≤ C + 4 * δ) ∧
    (∀ idx, idx ≤ wd f 1 (blockWord X Y r idx)) ∧
    (∀ idx, wd f 1 (blockWord X Y r idx) ≤ idx * M_step) := by
  have hstep_lo : ∀ idx, C + 3 * δ < wd f (blockWord X Y r idx) (blockWord X Y r (idx + 1)) := by
    intro idx
    rw [blockWord_step X Y r hr idx, ← wd_mul_left f (blockWord X Y r idx)⁻¹,
      inv_mul_cancel, inv_mul_cancel_left]
    split_ifs <;> omega
  have hstep_hi : ∀ idx, wd f (blockWord X Y r idx) (blockWord X Y r (idx + 1)) ≤ M_step := by
    intro idx
    rw [blockWord_step X Y r hr idx, ← wd_mul_left f (blockWord X Y r idx)⁻¹,
      inv_mul_cancel, inv_mul_cancel_left]
    split_ifs <;> assumption
  have hcorner : ∀ k, 0 < k →
      gp f (blockWord X Y r k) (blockWord X Y r (k - 1)) (blockWord X Y r (k + 1)) ≤ C := by
    intro k hk
    have hk1 : k - 1 + 1 = k := by omega
    have hprev : blockWord X Y r k =
        blockWord X Y r (k - 1) * (if (k - 1) % (2 * r) < r then X else Y) := by
      rw [← hk1]; exact blockWord_step X Y r hr (k - 1)
    have hnext := blockWord_step X Y r hr k
    let s₁ : G := if (k - 1) % (2 * r) < r then X else Y
    let s₂ : G := if k % (2 * r) < r then X else Y
    have hgp_eq : gp f (blockWord X Y r k) (blockWord X Y r (k - 1)) (blockWord X Y r (k + 1)) =
        gp f 1 s₁⁻¹ s₂ := by
      rw [← gp_mul_left f (blockWord X Y r k)⁻¹, inv_mul_cancel]
      have h1 : (blockWord X Y r k)⁻¹ * blockWord X Y r (k - 1) = s₁⁻¹ := by
        rw [hprev]
        change (blockWord X Y r (k - 1) * s₁)⁻¹ * blockWord X Y r (k - 1) = s₁⁻¹
        group
      have h2 : (blockWord X Y r k)⁻¹ * blockWord X Y r (k + 1) = s₂ := by
        rw [hnext]
        change (blockWord X Y r k)⁻¹ * (blockWord X Y r k * s₂) = s₂
        group
      rw [h1, h2]
    rw [hgp_eq]
    dsimp only [s₁, s₂]
    split_ifs <;> assumption
  refine ⟨hstep_hi, ?_, ?_, ?_⟩
  · intro n idx hidx
    have hint := chain_gp_interior f hsurj hδ (blockWord X Y r) n C
      (fun k _ => hstep_lo k) (fun k hk _ => hcorner k hk) hidx
    rwa [blockWord_zero X Y r hr] at hint
  · intro idx
    have hdist := chain_dist_ge f hsurj hδ (blockWord X Y r) idx C
      (fun k _ => by have := hstep_lo k; omega) (fun k hk _ => hcorner k hk) idx le_rfl
    rwa [blockWord_zero X Y r hr] at hdist
  · intro idx
    induction idx with
    | zero => rw [blockWord_zero X Y r hr, wd_self]; exact Nat.zero_le _
    | succ idx ih =>
      have htri := wd_triangle f hsurj 1 (blockWord X Y r idx) (blockWord X Y r (idx + 1))
      have hs := hstep_hi idx
      have : (idx + 1) * M_step = idx * M_step + M_step := by ring
      omega

private lemma run_pigeonhole {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {X₂ Y₂ : G} {r_small R₀ : ℕ} (hr_small : 0 < r_small)
    {base step : G}
    (hclose : ∀ a : Fin (2 * (finite_ball f hsurj R₀).toFinset.card * r_small + 1),
      ∃ j : ℕ, wd f (base * step ^ a.1) (blockWord X₂ Y₂ r_small j) ≤ R₀) :
    ∃ (d : ℕ) (e : ℤ), 0 < d ∧
      (base * step * base⁻¹) ^ d = (X₂ ^ r_small * Y₂ ^ r_small) ^ e := by
  classical
  let ballR := (finite_ball f hsurj R₀).toFinset
  let M := ballR.card
  let N := 2 * M * r_small
  choose jOf hjOf using hclose
  have hmem : ∀ a : Fin (N + 1),
      (blockWord X₂ Y₂ r_small (jOf a))⁻¹ * (base * step ^ a.1) ∈ ballR := by
    intro a
    have h1 := hjOf a
    have h2 : wd f 1 ((blockWord X₂ Y₂ r_small (jOf a))⁻¹ * (base * step ^ a.1)) =
        wd f (base * step ^ a.1) (blockWord X₂ Y₂ r_small (jOf a)) := by
      rw [wd_symm f hsurj (base * step ^ a.1),
        ← wd_mul_left f (blockWord X₂ Y₂ r_small (jOf a)) 1, mul_one, mul_inv_cancel_left]
    simpa [ballR, h2] using h1
  let mapF : Fin (N + 1) → {g : G // g ∈ ballR} × Fin (2 * r_small) :=
    fun a => (⟨(blockWord X₂ Y₂ r_small (jOf a))⁻¹ * (base * step ^ a.1), hmem a⟩,
      ⟨jOf a % (2 * r_small), Nat.mod_lt _ (by omega)⟩)
  have hcard : Fintype.card ({g : G // g ∈ ballR} × Fin (2 * r_small)) <
      Fintype.card (Fin (N + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    change M * (2 * r_small) < 2 * M * r_small + 1
    have : M * (2 * r_small) = 2 * M * r_small := by ring
    omega
  obtain ⟨a₁, a₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt mapF hcard
  wlog hlt : a₁.1 < a₂.1 generalizing a₁ a₂
  · exact this a₂ a₁ hne.symm heq.symm (by
      have : a₁.1 ≠ a₂.1 := fun h => hne (Fin.ext h)
      omega)
  have hval : (blockWord X₂ Y₂ r_small (jOf a₁))⁻¹ * (base * step ^ a₁.1) =
      (blockWord X₂ Y₂ r_small (jOf a₂))⁻¹ * (base * step ^ a₂.1) :=
    congrArg (fun p => p.1.1) heq
  have hmod : jOf a₁ % (2 * r_small) = jOf a₂ % (2 * r_small) :=
    congrArg (fun p => p.2.1) heq
  have hqeq : (base * step ^ a₂.1) * (base * step ^ a₁.1)⁻¹ =
      blockWord X₂ Y₂ r_small (jOf a₂) * (blockWord X₂ Y₂ r_small (jOf a₁))⁻¹ := by
    calc
      (base * step ^ a₂.1) * (base * step ^ a₁.1)⁻¹
        = blockWord X₂ Y₂ r_small (jOf a₂) *
            ((blockWord X₂ Y₂ r_small (jOf a₂))⁻¹ * (base * step ^ a₂.1)) *
            (base * step ^ a₁.1)⁻¹ := by group
      _ = blockWord X₂ Y₂ r_small (jOf a₂) *
            ((blockWord X₂ Y₂ r_small (jOf a₁))⁻¹ * (base * step ^ a₁.1)) *
            (base * step ^ a₁.1)⁻¹ := by rw [← hval]
      _ = blockWord X₂ Y₂ r_small (jOf a₂) * (blockWord X₂ Y₂ r_small (jOf a₁))⁻¹ := by group
  have hconj : (base * step * base⁻¹) ^ (a₂.1 - a₁.1) =
      (base * step ^ a₂.1) * (base * step ^ a₁.1)⁻¹ := by
    rw [conj_pow]
    have hpow : step ^ a₂.1 * (step ^ a₁.1)⁻¹ = step ^ (a₂.1 - a₁.1) := by
      rw [mul_inv_eq_iff_eq_mul, ← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
    calc
      base * step ^ (a₂.1 - a₁.1) * base⁻¹
        = base * (step ^ a₂.1 * (step ^ a₁.1)⁻¹) * base⁻¹ := by rw [hpow]
      _ = (base * step ^ a₂.1) * (base * step ^ a₁.1)⁻¹ := by group
  refine ⟨a₂.1 - a₁.1, ((jOf a₂ / (2 * r_small) : ℕ) : ℤ) - ((jOf a₁ / (2 * r_small) : ℕ) : ℤ),
    by omega, ?_⟩
  rw [hconj, hqeq]
  exact blockWord_same_mod X₂ Y₂ r_small hr_small hmod

/- ### Part 5: Schottky pair construction and main theorem -/

private def rSeq (M : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2 * M * 1 + 1
  | ⟨2, _⟩ => 2 * M * (2 * M * 1 + 1) + 1
  | ⟨3, _⟩ => 2 * M * (2 * M * (2 * M * 1 + 1) + 1) + 1

private lemma rSeq_pos (M : ℕ) (i : Fin 4) : 0 < rSeq M i := by
  fin_cases i <;> simp [rSeq]

private lemma rSeq_gap (M : ℕ) (hM : 0 < M) (i j : Fin 4) (hji : j < i) :
    2 * M * rSeq M j < rSeq M i := by
  fin_cases i <;> fin_cases j <;> simp_all [rSeq]

private lemma exists_schottky_pair {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    (hnoncomm : ¬ Commute (f (FreeGroup.of 0)) (f (FreeGroup.of 1))) :
    ∃ (U V : G) (C : ℕ),
      ¬ Commute U V ∧
      C + 10 * δ < wd f 1 U ∧ C + 10 * δ < wd f 1 V ∧
      gp f 1 U⁻¹ U ≤ C ∧ gp f 1 V⁻¹ V ≤ C ∧
      gp f 1 U V ≤ C ∧ gp f 1 U V⁻¹ ≤ C ∧ gp f 1 U⁻¹ V ≤ C ∧ gp f 1 U⁻¹ V⁻¹ ≤ C := by
  let a : G := f (FreeGroup.of 0)
  let b : G := f (FreeGroup.of 1)
  have ha_ne : a ≠ 1 := fun h => hnoncomm (by change Commute a b; rw [h]; exact Commute.one_left b)
  have hb_ne : b ≠ 1 := fun h => hnoncomm (by change Commute a b; rw [h]; exact Commute.one_right a)
  obtain ⟨k_a, hka_pos, hka_good⟩ := exists_good_power f hsurj hδ hTF ha_ne
  obtain ⟨k_b, hkb_pos, hkb_good⟩ := exists_good_power f hsurj hδ hTF hb_ne
  let U₀ : G := a ^ k_a
  let V₀ : G := b ^ k_b
  obtain ⟨hU₀_gp, hU₀_dist⟩ := pow_chain_gp f hsurj hδ hka_good
  obtain ⟨hV₀_gp, hV₀_dist⟩ := pow_chain_gp f hsurj hδ hkb_good
  let A_u : ℕ := gp f 1 U₀⁻¹ U₀ + 4 * δ
  let A_v : ℕ := gp f 1 V₀⁻¹ V₀ + 4 * δ
  have hU₀_nc : ¬ Commute U₀ V₀ := fun h => hnoncomm (commute_of_zpow_commute f hsurj hδ hTF
    ha_ne hb_ne (Int.natCast_ne_zero.mpr hka_pos.ne') (Int.natCast_ne_zero.mpr hkb_pos.ne')
    (by simpa [U₀, V₀, zpow_natCast] using h.eq))
  have hU₀_int : ∀ i k : ℕ, i ≤ k → gp f (U₀ ^ i) 1 (U₀ ^ k) ≤ A_u := by
    intro i k hik
    rw [← gp_mul_left f (U₀ ^ i)⁻¹ (U₀ ^ i) 1 (U₀ ^ k), inv_mul_cancel, mul_one]
    have h1 : (U₀ ^ i)⁻¹ = U₀ ^ (-(i : ℤ)) := by rw [zpow_neg, zpow_natCast]
    have h2 : (U₀ ^ i)⁻¹ * U₀ ^ k = U₀ ^ ((k - i : ℕ) : ℤ) := by
      rw [zpow_natCast, inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_of_le hik]
    rw [h2, h1]
    exact hU₀_gp i (k - i)
  have hU₀inv_int : ∀ i k : ℕ, i ≤ k → gp f (U₀⁻¹ ^ i) 1 (U₀⁻¹ ^ k) ≤ A_u := by
    intro i k hik
    rw [← gp_mul_left f (U₀⁻¹ ^ i)⁻¹ (U₀⁻¹ ^ i) 1 (U₀⁻¹ ^ k), inv_mul_cancel, mul_one]
    have h1 : (U₀⁻¹ ^ i)⁻¹ = U₀ ^ (i : ℤ) := by rw [inv_pow, inv_inv, zpow_natCast]
    have h2 : (U₀⁻¹ ^ i)⁻¹ * U₀⁻¹ ^ k = U₀ ^ (-((k - i : ℕ) : ℤ)) := by
      have hk : U₀ ^ k = U₀ ^ (k - i) * U₀ ^ i := by rw [← pow_add, Nat.sub_add_cancel hik]
      rw [inv_pow, inv_inv, inv_pow, hk, mul_inv_rev, mul_inv_cancel_left, zpow_neg, zpow_natCast]
    rw [h2, h1, gp_symm f hsurj]
    exact hU₀_gp (k - i) i
  have hV₀_int : ∀ i k : ℕ, i ≤ k → gp f (V₀ ^ i) 1 (V₀ ^ k) ≤ A_v := by
    intro i k hik
    rw [← gp_mul_left f (V₀ ^ i)⁻¹ (V₀ ^ i) 1 (V₀ ^ k), inv_mul_cancel, mul_one]
    have h1 : (V₀ ^ i)⁻¹ = V₀ ^ (-(i : ℤ)) := by rw [zpow_neg, zpow_natCast]
    have h2 : (V₀ ^ i)⁻¹ * V₀ ^ k = V₀ ^ ((k - i : ℕ) : ℤ) := by
      rw [zpow_natCast, inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_of_le hik]
    rw [h2, h1]
    exact hV₀_gp i (k - i)
  have hV₀inv_int : ∀ i k : ℕ, i ≤ k → gp f (V₀⁻¹ ^ i) 1 (V₀⁻¹ ^ k) ≤ A_v := by
    intro i k hik
    rw [← gp_mul_left f (V₀⁻¹ ^ i)⁻¹ (V₀⁻¹ ^ i) 1 (V₀⁻¹ ^ k), inv_mul_cancel, mul_one]
    have h1 : (V₀⁻¹ ^ i)⁻¹ = V₀ ^ (i : ℤ) := by rw [inv_pow, inv_inv, zpow_natCast]
    have h2 : (V₀⁻¹ ^ i)⁻¹ * V₀⁻¹ ^ k = V₀ ^ (-((k - i : ℕ) : ℤ)) := by
      have hk : V₀ ^ k = V₀ ^ (k - i) * V₀ ^ i := by rw [← pow_add, Nat.sub_add_cancel hik]
      rw [inv_pow, inv_inv, inv_pow, hk, mul_inv_rev, mul_inv_cancel_left, zpow_neg, zpow_natCast]
    rw [h2, h1, gp_symm f hsurj]
    exact hV₀_gp (k - i) i
  have hdisj_pp : ∀ p q : ℤ, p ≠ 0 → U₀ ^ p ≠ V₀ ^ q :=
    not_zpow_eq_of_not_commute f hsurj hδ hTF hU₀_nc
  have hdisj_pm : ∀ p q : ℤ, p ≠ 0 → U₀ ^ p ≠ V₀⁻¹ ^ q := by
    intro p q hp heq
    rw [inv_zpow, ← zpow_neg] at heq
    exact hdisj_pp p (-q) hp heq
  have hdisj_mp : ∀ p q : ℤ, p ≠ 0 → U₀⁻¹ ^ p ≠ V₀ ^ q := by
    intro p q hp heq
    rw [inv_zpow, ← zpow_neg] at heq
    exact hdisj_pp (-p) q (neg_ne_zero.mpr hp) heq
  have hdisj_mm : ∀ p q : ℤ, p ≠ 0 → U₀⁻¹ ^ p ≠ V₀⁻¹ ^ q := by
    intro p q hp heq
    rw [inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg] at heq
    exact hdisj_pp (-p) (-q) (neg_ne_zero.mpr hp) heq
  obtain ⟨B_pp, hB_pp⟩ := bounded_overlap f hsurj hδ hdisj_pp hU₀_int hV₀_int
  obtain ⟨B_pm, hB_pm⟩ := bounded_overlap f hsurj hδ hdisj_pm hU₀_int hV₀inv_int
  obtain ⟨B_mp, hB_mp⟩ := bounded_overlap f hsurj hδ hdisj_mp hU₀inv_int hV₀_int
  obtain ⟨B_mm, hB_mm⟩ := bounded_overlap f hsurj hδ hdisj_mm hU₀inv_int hV₀inv_int
  let C : ℕ := max A_u (max A_v (max B_pp (max B_pm (max B_mp B_mm))))
  let K : ℕ := C + 10 * δ + 1
  let U : G := U₀ ^ K
  let V : G := V₀ ^ K
  have hU_lo : C + 10 * δ < wd f 1 U := by
    have h : K ≤ wd f 1 U := hU₀_dist K
    dsimp only [K] at h; omega
  have hV_lo : C + 10 * δ < wd f 1 V := by
    have h : K ≤ wd f 1 V := hV₀_dist K
    dsimp only [K] at h; omega
  have hU_ne : U ≠ 1 := by
    intro h; rw [h, wd_self] at hU_lo; omega
  have hV_ne : V ≠ 1 := by
    intro h; rw [h, wd_self] at hV_lo; omega
  have hUV_nc : ¬ Commute U V := by
    intro h
    have hU₀_ne : U₀ ≠ 1 := fun he => hU_ne (by simp [U, he])
    have hV₀_ne : V₀ ≠ 1 := fun he => hV_ne (by simp [V, he])
    have hK_ne : (K : ℤ) ≠ 0 := by dsimp only [K]; omega
    exact hU₀_nc (commute_of_zpow_commute f hsurj hδ hTF hU₀_ne hV₀_ne hK_ne hK_ne
      (by simpa [U, V, zpow_natCast] using h.eq))
  refine ⟨U, V, C, hUV_nc, hU_lo, hV_lo, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hU₀_gp K K
    rw [zpow_neg, zpow_natCast] at h
    exact h.trans (le_max_left _ _)
  · have h := hV₀_gp K K
    rw [zpow_neg, zpow_natCast] at h
    exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hB_pp K K).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · have h := hB_pm K K
    rw [inv_pow] at h
    exact h.trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  · have h := hB_mp K K
    rw [inv_pow] at h
    exact h.trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))
  · have h := hB_mm K K
    rw [inv_pow, inv_pow] at h
    exact h.trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))

private lemma no_conj_pair {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    {U V : G} {C : ℕ}
    (hUV_nc : ¬ Commute U V)
    (hU_lo : C + 10 * δ < wd f 1 U) (hV_lo : C + 10 * δ < wd f 1 V)
    (hU_gp : gp f 1 U⁻¹ U ≤ C) (hV_gp : gp f 1 V⁻¹ V ≤ C)
    (hUV_pm : gp f 1 U V⁻¹ ≤ C) (hUV_mp : gp f 1 U⁻¹ V ≤ C)
    {r_big r_small : ℕ} (hr_big : 0 < r_big) (hr_small : 0 < r_small)
    (hgap : 2 * (finite_ball f hsurj (max (wd f 1 U) (wd f 1 V) + (C + 4 * δ) + 6 * δ)).toFinset.card *
      r_small < r_big)
    {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    ¬ IsConj ((U ^ r_big * V ^ r_big) ^ m) ((U ^ r_small * V ^ r_small) ^ n) := by
  classical
  intro hconj
  let M_step : ℕ := max (wd f 1 U) (wd f 1 V)
  let A : ℕ := C + 4 * δ
  let R₀ : ℕ := M_step + A + 6 * δ
  let M : ℕ := (finite_ball f hsurj R₀).toFinset.card
  let x_big : G := U ^ r_big * V ^ r_big
  let x_small : G := U ^ r_small * V ^ r_small
  have hU_ne : U ≠ 1 := by intro h; rw [h, wd_self] at hU_lo; omega
  have hV_ne : V ≠ 1 := by intro h; rw [h, wd_self] at hV_lo; omega
  have hUinv_lo : C + 10 * δ < wd f 1 U⁻¹ := by rw [wd_one_inv f hsurj]; exact hU_lo
  have hVinv_lo : C + 10 * δ < wd f 1 V⁻¹ := by rw [wd_one_inv f hsurj]; exact hV_lo
  have hUU_inv : gp f 1 (U⁻¹)⁻¹ U⁻¹ ≤ C := by rw [inv_inv, gp_symm f hsurj]; exact hU_gp
  have hVV_inv : gp f 1 (V⁻¹)⁻¹ V⁻¹ ≤ C := by rw [inv_inv, gp_symm f hsurj]; exact hV_gp
  have hnorm : ∃ (h : G) (m' n' : ℕ) (X₂ Y₂ : G),
      0 < m' ∧ 0 < n' ∧
      ((X₂ = U ∧ Y₂ = V) ∨ (X₂ = V⁻¹ ∧ Y₂ = U⁻¹)) ∧
      h * (x_big ^ m') * h⁻¹ = (X₂ ^ r_small * Y₂ ^ r_small) ^ n' := by
    obtain ⟨h, hh⟩ := isConj_iff.mp hconj
    by_cases hmpos : 0 < m
    · by_cases hnpos : 0 < n
      · refine ⟨h, m.natAbs, n.natAbs, U, V, by omega, by omega, Or.inl ⟨rfl, rfl⟩, ?_⟩
        have hm' : x_big ^ m.natAbs = x_big ^ m := by
          rw [← zpow_natCast, Int.natAbs_of_nonneg (le_of_lt hmpos)]
        have hn' : x_small ^ n.natAbs = x_small ^ n := by
          rw [← zpow_natCast, Int.natAbs_of_nonneg (le_of_lt hnpos)]
        change h * x_big ^ m.natAbs * h⁻¹ = x_small ^ n.natAbs
        rw [hm', hn']; exact hh
      · refine ⟨h, m.natAbs, n.natAbs, V⁻¹, U⁻¹, by omega, by omega, Or.inr ⟨rfl, rfl⟩, ?_⟩
        have hm' : x_big ^ m.natAbs = x_big ^ m := by
          rw [← zpow_natCast, Int.natAbs_of_nonneg (le_of_lt hmpos)]
        have hn' : (V⁻¹ ^ r_small * U⁻¹ ^ r_small) ^ n.natAbs = x_small ^ n := by
          have hinv : V⁻¹ ^ r_small * U⁻¹ ^ r_small = x_small⁻¹ := by
            simp [x_small, inv_pow, mul_inv_rev]
          have hna : (n.natAbs : ℤ) = -n := by omega
          rw [hinv, inv_pow, ← zpow_natCast, hna, zpow_neg, inv_inv]
        rw [hm', hn']; exact hh
    · have hh_inv : h * (x_big ^ (-m)) * h⁻¹ = x_small ^ (-n) := by
        have := congrArg Inv.inv hh
        simpa [mul_inv_rev, mul_assoc, zpow_neg] using this
      by_cases hnpos : 0 < -n
      · refine ⟨h, (-m).natAbs, (-n).natAbs, U, V, by omega, by omega, Or.inl ⟨rfl, rfl⟩, ?_⟩
        have hm' : x_big ^ (-m).natAbs = x_big ^ (-m) := by
          rw [← zpow_natCast, Int.natAbs_of_nonneg (by omega)]
        have hn' : x_small ^ (-n).natAbs = x_small ^ (-n) := by
          rw [← zpow_natCast, Int.natAbs_of_nonneg (le_of_lt hnpos)]
        change h * x_big ^ (-m).natAbs * h⁻¹ = x_small ^ (-n).natAbs
        rw [hm', hn']; exact hh_inv
      · refine ⟨h, (-m).natAbs, (-n).natAbs, V⁻¹, U⁻¹, by omega, by omega, Or.inr ⟨rfl, rfl⟩, ?_⟩
        have hm' : x_big ^ (-m).natAbs = x_big ^ (-m) := by
          rw [← zpow_natCast, Int.natAbs_of_nonneg (by omega)]
        have hn' : (V⁻¹ ^ r_small * U⁻¹ ^ r_small) ^ (-n).natAbs = x_small ^ (-n) := by
          have hinv : V⁻¹ ^ r_small * U⁻¹ ^ r_small = x_small⁻¹ := by
            simp [x_small, inv_pow, mul_inv_rev]
          have hna : ((-n).natAbs : ℤ) = n := by omega
          rw [hinv, inv_pow, ← zpow_natCast, hna, ← zpow_neg]
        rw [hm', hn']; exact hh_inv
  obtain ⟨h, m', n', X₂, Y₂, hm'_pos, hn'_pos, hXY₂, hconj'⟩ := hnorm
  let Y_base : G := X₂ ^ r_small * Y₂ ^ r_small
  obtain ⟨h1_step, h1_int, h1_ge, h1_le⟩ := blockWord_chain_props f hsurj hδ hr_big
    hU_lo hV_lo (le_max_left _ _) (le_max_right _ _)
    hU_gp hV_gp hUV_mp (by rw [gp_symm f hsurj]; exact hUV_pm)
  have h2_props :
      (∀ idx, wd f (blockWord X₂ Y₂ r_small idx) (blockWord X₂ Y₂ r_small (idx + 1)) ≤ M_step) ∧
      (∀ n idx, idx ≤ n →
        gp f (blockWord X₂ Y₂ r_small idx) 1 (blockWord X₂ Y₂ r_small n) ≤ C + 4 * δ) ∧
      (∀ idx, idx ≤ wd f 1 (blockWord X₂ Y₂ r_small idx)) ∧
      (∀ idx, wd f 1 (blockWord X₂ Y₂ r_small idx) ≤ idx * M_step) := by
    rcases hXY₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact blockWord_chain_props f hsurj hδ hr_small
        hU_lo hV_lo (le_max_left _ _) (le_max_right _ _)
        hU_gp hV_gp hUV_mp (by rw [gp_symm f hsurj]; exact hUV_pm)
    · exact blockWord_chain_props f hsurj hδ hr_small
        hVinv_lo hUinv_lo
        (by rw [wd_one_inv f hsurj]; exact le_max_right _ _)
        (by rw [wd_one_inv f hsurj]; exact le_max_left _ _)
        hVV_inv hUU_inv
        (by rw [inv_inv, gp_symm f hsurj]; exact hUV_mp)
        (by rw [inv_inv]; exact hUV_pm)
  obtain ⟨h2_step, h2_int, h2_ge, _⟩ := h2_props
  have hY_ne : Y_base ≠ 1 := by
    intro hy1
    have hd := h2_ge (2 * r_small * 1)
    rw [blockWord_mul X₂ Y₂ r_small hr_small 1, pow_one] at hd
    change 2 * r_small * 1 ≤ wd f 1 Y_base at hd
    rw [hy1, wd_self] at hd
    omega
  let L : ℕ := wd f 1 h
  let k_mid : ℕ := 3 * L + A + 1
  let K_mult : ℕ := (k_mid + 1) * M_step + 3 * L + M_step + 1
  let N₁ : ℕ := 2 * r_big * (m' * K_mult)
  let N₂ : ℕ := 2 * r_small * (n' * K_mult)
  let P : G := 1
  let Q : G := Y_base ^ (n' * K_mult)
  let S : G := h
  let R : G := h * x_big ^ (m' * K_mult)
  have hQR_eq : Q⁻¹ * R = h := by
    have hpow : h * x_big ^ (m' * K_mult) * h⁻¹ = Y_base ^ (n' * K_mult) := by
      rw [pow_mul, pow_mul, ← conj_pow, hconj']
    dsimp only [Q, R]
    rw [← hpow]
    group
  have hPS : wd f P S ≤ L := le_rfl
  have hQR : wd f Q R ≤ L := by
    have : wd f Q R = wd f 1 (Q⁻¹ * R) := by
      rw [← wd_mul_left f Q⁻¹ Q R, inv_mul_cancel]
    rw [this, hQR_eq]
  have hbw_R : h * blockWord U V r_big N₁ = R := by
    dsimp only [N₁, R, x_big]
    rw [blockWord_mul U V r_big hr_big (m' * K_mult)]
  have hbw_Q : blockWord X₂ Y₂ r_small N₂ = Q := by
    dsimp only [N₂, Q, Y_base]
    rw [blockWord_mul X₂ Y₂ r_small hr_small (n' * K_mult)]
  have hclose_mid : ∀ idx : ℕ, 2 * r_big * k_mid ≤ idx → idx ≤ 2 * r_big * (k_mid + 1) →
      ∃ j : ℕ, wd f (h * blockWord U V r_big idx) (blockWord X₂ Y₂ r_small j) ≤ R₀ := by
    intro idx hidx_lo hidx_hi
    have hidx_le_N₁ : idx ≤ N₁ := by
      have hM1 : 1 ≤ M_step := by
        have : wd f 1 U ≤ M_step := le_max_left _ _
        omega
      have h1 : k_mid + 1 ≤ m' * K_mult := by
        have hle1 : k_mid + 1 ≤ (k_mid + 1) * M_step := Nat.le_mul_of_pos_right _ (by omega)
        have hle2 : (k_mid + 1) * M_step ≤ K_mult := by dsimp only [K_mult]; omega
        exact (hle1.trans hle2).trans (Nat.le_mul_of_pos_left _ hm'_pos)
      exact hidx_hi.trans (Nat.mul_le_mul_left (2 * r_big) h1)
    let p : G := h * blockWord U V r_big idx
    have hp_gp : gp f p S R ≤ A := by
      have h_int := h1_int N₁ idx hidx_le_N₁
      rw [← gp_mul_left f h (blockWord U V r_big idx) 1 (blockWord U V r_big N₁),
        mul_one, hbw_R] at h_int
      exact h_int
    have hs_val : wd f S p = wd f 1 (blockWord U V r_big idx) := by
      dsimp only [S, p]
      rw [← wd_mul_left f h⁻¹ h, inv_mul_cancel, inv_mul_cancel_left]
    have hD'_val : wd f S R = wd f 1 (blockWord U V r_big N₁) := by
      dsimp only [S]
      rw [← hbw_R, ← wd_mul_left f h⁻¹ h, inv_mul_cancel, inv_mul_cancel_left]
    have hs_lo : 3 * L + A ≤ wd f S p := by
      have hge := h1_ge idx
      have h2r : 1 ≤ 2 * r_big := by omega
      have hk1 : k_mid ≤ 2 * r_big * k_mid := Nat.le_mul_of_pos_left _ h2r
      have hk2 : 3 * L + A ≤ k_mid := by dsimp only [k_mid]; omega
      rw [hs_val]
      omega
    have hs_hi : wd f S p + 3 * L + M_step ≤ wd f S R := by
      have h1 : wd f 1 (blockWord U V r_big idx) ≤ idx * M_step := h1_le idx
      have h2 : N₁ ≤ wd f 1 (blockWord U V r_big N₁) := h1_ge N₁
      have h3 : idx * M_step ≤ 2 * r_big * (k_mid + 1) * M_step :=
        Nat.mul_le_mul_right M_step hidx_hi
      have h4 : 2 * r_big * K_mult ≤ N₁ := by
        dsimp only [N₁]
        exact Nat.mul_le_mul_left (2 * r_big) (Nat.le_mul_of_pos_left K_mult hm'_pos)
      have h5 : 2 * r_big * ((k_mid + 1) * M_step) + (3 * L + M_step) ≤ 2 * r_big * K_mult := by
        have h2r : 1 ≤ 2 * r_big := by omega
        have hmul : 3 * L + M_step ≤ 2 * r_big * (3 * L + M_step + 1) :=
          (by omega : 3 * L + M_step ≤ 3 * L + M_step + 1).trans (Nat.le_mul_of_pos_left _ h2r)
        have hexp : 2 * r_big * K_mult =
            2 * r_big * ((k_mid + 1) * M_step) + 2 * r_big * (3 * L + M_step + 1) := by
          dsimp only [K_mult]; ring
        omega
      have hassoc : 2 * r_big * (k_mid + 1) * M_step = 2 * r_big * ((k_mid + 1) * M_step) := by ring
      rw [hs_val, hD'_val]
      omega
    have htri_PR1 := wd_triangle f hsurj P S R
    have htri_PR3 := wd_triangle f hsurj P Q R
    have hs_PS := wd_symm f hsurj P S
    have hs_QR := wd_symm f hsurj Q R
    have htri_SR : wd f S R ≤ wd f P R + L := by
      have := wd_triangle f hsurj S P R; omega
    have htri_PRQ : wd f P R ≤ wd f P Q + L := by omega
    let t_star : ℕ := wd f S p + wd f P R - wd f S R
    have ht_star_le : t_star ≤ wd f (blockWord X₂ Y₂ r_small 0) (blockWord X₂ Y₂ r_small N₂) := by
      rw [blockWord_zero X₂ Y₂ r_small hr_small, hbw_Q]
      change wd f S p + wd f P R - wd f S R ≤ wd f P Q
      omega
    obtain ⟨j, hj_le, hq_hi, hq_lo⟩ := exists_approx_dist f hsurj (blockWord X₂ Y₂ r_small)
      M_step N₂ t_star (fun k _ => h2_step k) ht_star_le
    rw [blockWord_zero X₂ Y₂ r_small hr_small] at hq_hi hq_lo
    let q : G := blockWord X₂ Y₂ r_small j
    have hq_gp : gp f q P Q ≤ A := by
      have h_int := h2_int N₂ j hj_le
      rwa [hbw_Q] at h_int
    have ht_lo : wd f S p + wd f P R ≤ wd f P q + wd f S R + M_step := by
      change wd f S p + wd f P R - wd f S R ≤ wd f P q + M_step at hq_lo
      omega
    have ht_hi : wd f P q + wd f S R ≤ wd f S p + wd f P R + M_step := by
      change wd f P q ≤ wd f S p + wd f P R - wd f S R + M_step at hq_hi
      omega
    refine ⟨j, ?_⟩
    exact rect_pinch f hsurj hδ hPS hQR hp_gp hq_gp hs_lo hs_hi ht_lo ht_hi
  let w : G := x_big ^ k_mid
  have hmul_succ : 2 * r_big * (k_mid + 1) = 2 * r_big * k_mid + 2 * r_big := by ring
  have hclose_U : ∀ a : Fin (2 * M * r_small + 1),
      ∃ j : ℕ, wd f ((h * w) * U ^ a.1) (blockWord X₂ Y₂ r_small j) ≤ R₀ := by
    intro a
    have ha_lt : a.1 < r_big := by
      have : 2 * M * r_small < r_big := hgap
      omega
    have hbw := blockWord_first_half U V r_big hr_big k_mid a.1 ha_lt
    obtain ⟨j, hj⟩ := hclose_mid (2 * r_big * k_mid + a.1) (by omega) (by omega)
    refine ⟨j, ?_⟩
    rw [hbw] at hj
    simpa only [w, x_big, mul_assoc] using hj
  obtain ⟨d₁, e₁, hd₁_pos, heq₁⟩ := run_pigeonhole f hsurj hr_small hclose_U
  have hclose_V : ∀ b : Fin (2 * M * r_small + 1),
      ∃ j : ℕ, wd f ((h * w * U ^ r_big) * V ^ b.1) (blockWord X₂ Y₂ r_small j) ≤ R₀ := by
    intro b
    have hb_lt : b.1 < r_big := by
      have : 2 * M * r_small < r_big := hgap
      omega
    have hbw := blockWord_second_half U V r_big hr_big k_mid b.1 hb_lt
    obtain ⟨j, hj⟩ := hclose_mid (2 * r_big * k_mid + r_big + b.1) (by omega) (by omega)
    refine ⟨j, ?_⟩
    rw [hbw] at hj
    simpa only [w, x_big, mul_assoc] using hj
  obtain ⟨d₂, e₂, hd₂_pos, heq₂⟩ := run_pigeonhole f hsurj hr_small hclose_V
  let u' : G := (h * w) * U * (h * w)⁻¹
  let v' : G := (h * w) * V * (h * w)⁻¹
  have hu'_ne : u' ≠ 1 := by
    intro h1
    have : U = 1 := by
      calc
        U = (h * w)⁻¹ * u' * (h * w) := by dsimp only [u']; group
        _ = 1 := by rw [h1]; group
    exact hU_ne this
  have hv'_ne : v' ≠ 1 := by
    intro h1
    have : V = 1 := by
      calc
        V = (h * w)⁻¹ * v' * (h * w) := by dsimp only [v']; group
        _ = 1 := by rw [h1]; group
    exact hV_ne this
  have he₁_ne : e₁ ≠ 0 := by
    rintro rfl
    rw [zpow_zero] at heq₁
    exact hu'_ne (hTF u' d₁ hd₁_pos.ne' heq₁)
  have hu'_comm_Y : u' * Y_base = Y_base * u' := by
    apply commute_of_zpow_commute f hsurj hδ hTF hu'_ne hY_ne
      (Int.natCast_ne_zero.mpr hd₁_pos.ne') he₁_ne
    rw [zpow_natCast, heq₁]
  have hv'_pow : v' ^ d₂ = Y_base ^ e₂ := by
    have hconj_v : (h * w * U ^ r_big) * V * (h * w * U ^ r_big)⁻¹ =
        u' ^ r_big * v' * (u' ^ r_big)⁻¹ := by
      dsimp only [u', v']
      rw [conj_pow]
      group
    rw [hconj_v, conj_pow] at heq₂
    have hu'_r_comm : u' ^ r_big * Y_base ^ e₂ = Y_base ^ e₂ * u' ^ r_big :=
      ((Commute.pow_left hu'_comm_Y r_big).zpow_right e₂).eq
    calc
      v' ^ d₂ = (u' ^ r_big)⁻¹ * (u' ^ r_big * v' ^ d₂ * (u' ^ r_big)⁻¹) * u' ^ r_big := by
        group
      _ = (u' ^ r_big)⁻¹ * Y_base ^ e₂ * u' ^ r_big := by rw [heq₂]
      _ = (u' ^ r_big)⁻¹ * (u' ^ r_big * Y_base ^ e₂) := by rw [mul_assoc, ← hu'_r_comm]
      _ = Y_base ^ e₂ := inv_mul_cancel_left _ _
  have he₂_ne : e₂ ≠ 0 := by
    rintro rfl
    rw [zpow_zero] at hv'_pow
    exact hv'_ne (hTF v' d₂ hd₂_pos.ne' hv'_pow)
  have hv'_comm_Y : v' * Y_base = Y_base * v' := by
    apply commute_of_zpow_commute f hsurj hδ hTF hv'_ne hY_ne
      (Int.natCast_ne_zero.mpr hd₂_pos.ne') he₂_ne
    rw [zpow_natCast, hv'_pow]
  obtain ⟨dY, hdY⟩ := centralizer_isCyclic f hsurj hδ hTF hY_ne
  obtain ⟨ku, hku⟩ := Subgroup.mem_zpowers_iff.mp (hdY u' hu'_comm_Y)
  obtain ⟨kv, hkv⟩ := Subgroup.mem_zpowers_iff.mp (hdY v' hv'_comm_Y)
  have huv'_comm : u' * v' = v' * u' := by
    rw [← hku, ← hkv, ← zpow_add, ← zpow_add, add_comm]
  apply hUV_nc
  change U * V = V * U
  calc
    U * V = (h * w)⁻¹ * (u' * v') * (h * w) := by dsimp only [u', v']; group
    _ = (h * w)⁻¹ * (v' * u') * (h * w) := by rw [huv'_comm]
    _ = V * U := by dsimp only [u', v']; group

private theorem exists_four_nonconj_powers :
    OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1.H2 := by
  classical
  dsimp only [OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1.H2]
  intro G _ f hsurj hFP hTF hnoncomm
  obtain ⟨δ, hδ⟩ := hFP
  obtain ⟨U, V, C, hUV_nc, hU_lo, hV_lo, hU_gp, hV_gp, _, hUV_pm, hUV_mp, _⟩ :=
    exists_schottky_pair f hsurj hδ hTF hnoncomm
  let R₀ : ℕ := max (wd f 1 U) (wd f 1 V) + (C + 4 * δ) + 6 * δ
  let M : ℕ := (finite_ball f hsurj R₀).toFinset.card
  have hM_pos : 0 < M := Finset.card_pos.mpr ⟨1, by simp [wd_self]⟩
  let x : Fin 4 → G := fun i => U ^ (rSeq M i) * V ^ (rSeq M i)
  have hx_ne : ∀ i : Fin 4, x i ≠ 1 := by
    intro i hx1
    obtain ⟨_, _, hdist, _⟩ := blockWord_chain_props f hsurj hδ (rSeq_pos M i)
      hU_lo hV_lo (le_max_left _ _) (le_max_right _ _)
      hU_gp hV_gp hUV_mp (by rw [gp_symm f hsurj]; exact hUV_pm)
    have hd := hdist (2 * rSeq M i * 1)
    rw [blockWord_mul U V (rSeq M i) (rSeq_pos M i) 1, pow_one] at hd
    change 2 * rSeq M i * 1 ≤ wd f 1 (x i) at hd
    rw [hx1, wd_self] at hd
    have := rSeq_pos M i
    omega
  refine ⟨x, hx_ne, ?_⟩
  intro i j hij m n hm hn
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · intro hconj
    exact no_conj_pair f hsurj hδ hTF hUV_nc hU_lo hV_lo hU_gp hV_gp hUV_pm hUV_mp
      (rSeq_pos M j) (rSeq_pos M i) (rSeq_gap M hM_pos j i hlt) hn hm hconj.symm
  · exact no_conj_pair f hsurj hδ hTF hUV_nc hU_lo hV_lo hU_gp hV_gp hUV_pm hUV_mp
      (rSeq_pos M i) (rSeq_pos M j) (rSeq_gap M hM_pos i j hgt) hm hn

end OMA.P_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1_H2.exists_four_nonconj_powers
