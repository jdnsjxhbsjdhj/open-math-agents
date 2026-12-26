import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1
import Mathlib

/-!
In a torsion-free 2-generated δ-hyperbolic group, every nontrivial element has its
elementary closure contained in a cyclic subgroup.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1_H1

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

/-- Linear growth of `d(1, g^m)` via the Chebyshev-midpoint pigeonhole argument. -/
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

/-- Doubling upper bound for a minimal-length coset representative `w ∈ C_G(g)`. -/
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

/-- Every centralizer `C_G(g)` (`g ≠ 1`) in a torsion-free 2-generated δ-hyperbolic group
is cyclic. -/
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
  -- Choose `j₀` so large that `2^j₀ / B > L₀ + 4 * j₀ * δ + B * L₀`
  have hex_j : ∃ j₀ : ℕ, B * (L₀ + 4 * j₀ * δ + B * L₀ + 1) ≤ 2 ^ j₀ := by
    have hex_lin : ∀ a b : ℕ, ∃ j : ℕ, a * j + b ≤ 2 ^ j := by
      intro a b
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
    obtain ⟨j₀, hj₀⟩ := hex_lin (B * (4 * δ)) (B * (L₀ + B * L₀ + 1))
    refine ⟨j₀, ?_⟩
    have : B * (L₀ + 4 * j₀ * δ + B * L₀ + 1) = B * (4 * δ) * j₀ + B * (L₀ + B * L₀ + 1) := by
      ring
    omega
  obtain ⟨j₀, hj₀⟩ := hex_j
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
  -- Now set `H = C_G(g)` and `Z = ⟨g⟩ ≤ H`, and construct the transfer homomorphism `V : H →* Z`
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

private theorem elementary_closure_cyclic :
    OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1.H1]
  intro G _ f hsurj hFP hTF g hg
  obtain ⟨δ, hδ⟩ := hFP
  obtain ⟨d, hd⟩ := centralizer_isCyclic f hsurj hδ hTF hg
  refine ⟨d, ?_⟩
  intro u ⟨n, hn, hcases⟩
  have hgn_ne : g ^ n ≠ 1 := fun h => hg (hTF g n hn h)
  obtain ⟨dn, hdn⟩ := centralizer_isCyclic f hsurj hδ hTF hgn_ne
  rcases hcases with hpos | hneg
  · -- `u * g ^ n * u⁻¹ = g ^ n`, so `u` and `g` both lie in the cyclic group `C_G(g ^ n)`
    have hu_comm : u * g ^ n = g ^ n * u := by
      calc
        u * g ^ n = (u * g ^ n * u⁻¹) * u := by group
        _ = g ^ n * u := by rw [hpos]
    have hg_comm : g * g ^ n = g ^ n * g := by
      rw [← pow_succ', ← pow_succ]
    obtain ⟨ku, hku⟩ := Subgroup.mem_zpowers_iff.mp (hdn u hu_comm)
    obtain ⟨kg, hkg⟩ := Subgroup.mem_zpowers_iff.mp (hdn g hg_comm)
    have hug : u * g = g * u := by
      rw [← hku, ← hkg, ← zpow_add, ← zpow_add, add_comm]
    exact hd u hug
  · -- `u * g ^ n * u⁻¹ = (g ^ n)⁻¹` is impossible in a torsion-free hyperbolic group
    exfalso
    have hu_ne : u ≠ 1 := by
      rintro rfl
      simp only [one_mul, inv_one, mul_one] at hneg
      have h2 : g ^ (2 * n) = 1 := by
        rw [two_mul, pow_add]
        nth_rw 2 [hneg]
        exact mul_inv_cancel _
      exact hg (hTF g (2 * n) (by omega) h2)
    have hu2_ne : u ^ 2 ≠ 1 := fun h => hu_ne (hTF u 2 (by omega) h)
    have hu2_comm : u ^ 2 * g ^ n = g ^ n * u ^ 2 := by
      have h1 : u * (u * g ^ n * u⁻¹) * u⁻¹ = g ^ n := by
        rw [hneg]
        calc
          u * (g ^ n)⁻¹ * u⁻¹ = (u * g ^ n * u⁻¹)⁻¹ := by group
          _ = ((g ^ n)⁻¹)⁻¹ := by rw [hneg]
          _ = g ^ n := inv_inv _
      calc
        u ^ 2 * g ^ n = (u * (u * g ^ n * u⁻¹) * u⁻¹) * u ^ 2 := by rw [pow_two]; group
        _ = g ^ n * u ^ 2 := by rw [h1]
    have hgn_comm : g ^ n * g ^ n = g ^ n * g ^ n := rfl
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hdn (g ^ n) hgn_comm)
    obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp (hdn (u ^ 2) hu2_comm)
    have hr_ne : r ≠ 0 := by rintro rfl; exact hgn_ne (by simpa using hr.symm)
    have hs_ne : s ≠ 0 := by rintro rfl; exact hu2_ne (by simpa using hs.symm)
    have hpow_eq : (u ^ 2) ^ r = (g ^ n) ^ s := by
      rw [← hs, ← hr, ← zpow_mul, ← zpow_mul, mul_comm]
    have hconj_eq : u * (u ^ 2) ^ r * u⁻¹ = ((u ^ 2) ^ r)⁻¹ := by
      rw [hpow_eq, ← conj_zpow, hneg, inv_zpow]
    have hconj_self : u * (u ^ 2) ^ r * u⁻¹ = (u ^ 2) ^ r := by
      have hcomm : Commute u ((u ^ 2) ^ r) :=
        ((Commute.refl u).pow_right 2).zpow_right r
      rw [hcomm.eq, mul_inv_cancel_right]
    have hsq : ((u ^ 2) ^ r) ^ (2 : ℤ) = 1 := by
      have h1 : (u ^ 2) ^ r = ((u ^ 2) ^ r)⁻¹ := hconj_self.symm.trans hconj_eq
      calc
        ((u ^ 2) ^ r) ^ (2 : ℤ) = (u ^ 2) ^ r * (u ^ 2) ^ r := by
          rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, pow_two]
        _ = (u ^ 2) ^ r * ((u ^ 2) ^ r)⁻¹ := by nth_rw 2 [h1]
        _ = 1 := mul_inv_cancel _
    have hu_pow : u ^ (4 * r) = 1 := by
      calc
        u ^ (4 * r) = ((u ^ (2 : ℤ)) ^ r) ^ (2 : ℤ) := by
          rw [← zpow_mul, ← zpow_mul]; ring_nf
        _ = ((u ^ 2) ^ r) ^ (2 : ℤ) := by norm_cast
        _ = 1 := hsq
    have hnat : u ^ (4 * r).natAbs = 1 := by
      cases Int.natAbs_eq (4 * r) with
      | inl h =>
        have : ((4 * r).natAbs : ℤ) = 4 * r := h.symm
        rw [← zpow_natCast, this]; exact hu_pow
      | inr h =>
        have : ((4 * r).natAbs : ℤ) = -(4 * r) := by omega
        rw [← zpow_natCast, this, zpow_neg, hu_pow, inv_one]
    exact hu_ne (hTF u (4 * r).natAbs (Int.natAbs_ne_zero.mpr (by omega)) hnat)

end OMA.P_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1_H1.elementary_closure_cyclic
