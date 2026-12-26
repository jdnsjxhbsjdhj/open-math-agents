import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1
import Mathlib

/-!
Proof of `OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1.H3`:
every torsion-free non-abelian 2-generated Gromov-hyperbolic group admits a finite
relative presentation with a linear relative Dehn function with respect to any two
primitive non-conjugate cyclic subgroups.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1_H3

/- Part 1: Word metric, Gromov product, linear growth, centralizers, and good powers -/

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
    wd f u v ≤ L.length :=
  (wd_le_of_eq f hL).trans FreeGroup.norm_mk_le

private lemma wd_self {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (u : G) :
    wd f u u = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa using wd_le_of_eq f (u := u) (v := u) (s := 1) (by simp)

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
    have hinv : f s⁻¹ = (1 : G)⁻¹ * y⁻¹ := by simp [map_inv, hsf]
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
  simpa [List.length_append, hl₁, hl₂] using wd_le_list f hL

private lemma wd_pow_le {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (g : G) (n : ℕ) :
    wd f 1 (g ^ n) ≤ n * wd f 1 g := by
  induction n with
  | zero => simp [wd_self]
  | succ n ih =>
    calc
      wd f 1 (g ^ (n + 1)) = wd f 1 (g ^ n * g) := by rw [pow_succ]
      _ ≤ wd f 1 (g ^ n) + wd f (g ^ n) (g ^ n * g) := wd_triangle f hsurj 1 (g ^ n) (g ^ n * g)
      _ = wd f 1 (g ^ n) + wd f 1 g := by rw [← wd_mul_left f (g ^ n) 1 g, mul_one]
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
  have h1 : wd f u x ≤ k :=
    (wd_le_list f (u := u) (v := x) (L := L₁) (by simp [x])).trans (by simp [L₁, hslen, hk])
  have h2 : wd f x v ≤ wd f u v - k := by
    have hL : f (FreeGroup.mk L₂) = x⁻¹ * v := by
      have happ : FreeGroup.mk L₁ * FreeGroup.mk L₂ = s := by
        rw [FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]
      have hmul : f (FreeGroup.mk L₁) * f (FreeGroup.mk L₂) = u⁻¹ * v := by
        rw [← map_mul, happ, hsf]
      calc
        f (FreeGroup.mk L₂) = (f (FreeGroup.mk L₁))⁻¹ * (u⁻¹ * v) := by rw [← hmul]; group
        _ = x⁻¹ * v := by simp [x, mul_inv_rev, mul_assoc]
    exact (wd_le_list f hL).trans (by simp [L₂, hslen])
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
      exact ⟨⟨⟨L.length, Nat.lt_succ_of_le hL⟩, fun i => L.get i⟩, by simp [φ]⟩
    exact (Set.finite_range φ).subset hsub
  have hsubG : {x : G | wd f 1 x ≤ R} ⊆ (fun L => f (FreeGroup.mk L)) '' S := by
    intro x hx
    obtain ⟨s, hslen, hsf⟩ := wd_spec f hsurj 1 x
    exact ⟨s.toWord, by simpa [S, hslen] using hx, by simpa [FreeGroup.mk_toWord] using hsf⟩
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

private lemma exists_forall_lin_le_two_pow (a b : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → a * k + b ≤ 2 ^ k := by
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
  refine ⟨a + b + 4, fun k hk => ?_⟩
  have h1 := hquad k (by omega)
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
  have hBpos : 0 < B := Finset.card_pos.mpr ⟨1, by simp [ballFin, wd_self]⟩
  let D (m : ℕ) : ℕ := (Finset.range (m + 1)).sup (fun k => wd f 1 (g ^ k))
  have hD_le : ∀ m k, k ≤ m → wd f 1 (g ^ k) ≤ D m := fun m k hk =>
    Finset.le_sup (f := fun k => wd f 1 (g ^ k)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hD_exists : ∀ m, ∃ k ≤ m, wd f 1 (g ^ k) = D m := by
    intro m
    have hne : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
    obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range (m + 1)) hne
      (fun k => wd f 1 (g ^ k))
    exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), hmax.symm⟩
  have hD_mono : Monotone D := fun a b hab =>
    Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hab 1))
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
      have hpow : g ^ (p₁ : ℕ) = g ^ (p₂ : ℕ) :=
        mul_left_cancel (mul_right_cancel heq)
      exact Fin.ext (pow_inj_of_tf hTF hg hpow)
    have hcard : B + 1 ≤ B := by
      have h1 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (B + 1))))
        (t := ballFin) (fun p : Fin (B + 1) => x⁻¹ * g ^ (p : ℕ) * x)
        (fun p _ => hmap p) (fun p₁ _ p₂ _ h => hinj h)
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      exact h1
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
  refine ⟨B, hBpos, fun m => ?_⟩
  by_cases hm : m < B
  · rw [Nat.div_eq_of_lt hm]; exact Nat.zero_le _
  · push Not at hm
    obtain ⟨k₀, hk₀, hDk₀⟩ := hD_exists m
    have hk₀_gt : m - B < k₀ := by
      by_contra hle
      push Not at hle
      have h1 : D m ≤ D (m - B) := by rw [← hDk₀]; exact hD_le (m - B) k₀ hle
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
    have hDm : m / B ≤ D m := (hD_lin (m / B)).trans (hD_mono (Nat.div_mul_le_self m B))
    omega

private noncomputable def gp {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (w x y : G) : ℕ :=
  wd f x w + wd f y w - wd f x y

private lemma gp_add_dist {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (w x y : G) :
    gp f w x y + wd f x y = wd f x w + wd f y w := by
  have htri : wd f x y ≤ wd f x w + wd f y w := by
    rw [wd_symm f hsurj y w]; exact wd_triangle f hsurj x w y
  dsimp only [gp]; omega

private lemma gp_symm {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (w x y : G) :
    gp f w x y = gp f w y x := by
  dsimp only [gp]; rw [wd_symm f hsurj x y, add_comm]

private lemma gp_mul_left {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (g w x y : G) :
    gp f (g * w) (g * x) (g * y) = gp f w x y := by
  simp only [gp, wd_mul_left]

private lemma gp_self_left {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (w y : G) :
    gp f w w y = 0 := by
  simp only [gp, wd_self, zero_add]; rw [wd_symm f hsurj y w]; omega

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
  · rw [max_eq_right h] at h4
    exact (min_le_right _ _).trans (by omega)
  · rw [max_eq_left h] at h4
    exact (min_le_left _ _).trans (by omega)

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
  | zero => intro _ i hi; omega
  | succ j ih =>
    intro hjn i hi
    by_cases hij : i = j
    · subst hij
      have hc := hcorner (i + 1) (by omega) hjn
      have : i + 1 - 1 = i := by omega
      rw [this] at hc; omega
    · have hih := ih (by omega) i (by omega)
      have hps := gp_pair_sum f hsurj (p j) (p (j + 1)) (p i)
      have hsym1 := gp_symm f hsurj (p j) (p (j + 1)) (p i)
      have hsym2 := gp_symm f hsurj (p (j + 1)) (p j) (p i)
      have hst := hstep j (by omega)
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
    intro k hk; dsimp only [q]
    have h1 : n - k = (n - (k + 1)) + 1 := by omega
    rw [h1, wd_symm f hsurj]; exact hstep (n - (k + 1)) (by omega)
  have hcorner_q : ∀ k, 0 < k → k < n → gp f (q k) (q (k - 1)) (q (k + 1)) ≤ A := by
    intro k hk1 hk2; dsimp only [q]
    have h1 : n - (k - 1) = (n - k) + 1 := by omega
    have h2 : n - (k + 1) = (n - k) - 1 := by omega
    rw [h1, h2, gp_symm f hsurj]; exact hcorner (n - k) (by omega) (by omega)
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
      simp only [Nat.sub_self]; omega
    · have hfwd : gp f (p (i - 1)) (p 0) (p i) ≤ A + 2 * δ := by
        have h := chain_gp_forward f hsurj hδ p n A hstep2 hcorner (i - 1) (by omega) 0 (by omega)
        have : i - 1 + 1 = i := by omega
        rwa [this] at h
      have hps := gp_pair_sum f hsurj (p (i - 1)) (p i) (p 0)
      have hsym := gp_symm f hsurj (p (i - 1)) (p i) (p 0)
      have hst := hstep (i - 1) (by omega)
      have : i - 1 + 1 = i := by omega
      rw [this] at hst; omega
  have hult := gp_ultrametric f hsurj hδ (p i) (p (i - 1)) (p 0) (p n)
  have hmin : min (gp f (p i) (p (i - 1)) (p 0)) (gp f (p i) (p 0) (p n)) ≤ A + 4 * δ := by omega
  rcases le_total (gp f (p i) (p (i - 1)) (p 0)) (gp f (p i) (p 0) (p n)) with h | h
  · rw [min_eq_left h] at hmin; omega
  · rw [min_eq_right h] at hmin; exact hmin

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
    have hbad := hnone (2 ^ j) (Nat.two_pow_pos j)
    let U : G := g ^ (2 ^ j)
    have hgp : gp f 1 U⁻¹ U + wd f U⁻¹ U = wd f U⁻¹ 1 + wd f U 1 := gp_add_dist f hsurj 1 U⁻¹ U
    have h1 : wd f U⁻¹ 1 = wd f 1 U := by rw [wd_symm f hsurj, wd_one_inv f hsurj]
    have h2 : wd f U 1 = wd f 1 U := wd_symm f hsurj U 1
    have h3 : wd f U⁻¹ U = wd f 1 (g ^ (2 ^ (j + 1))) := by
      rw [← wd_mul_left f U U⁻¹ U, mul_inv_cancel]
      have : U * U = g ^ (2 ^ (j + 1)) := by simp only [U, ← pow_add, pow_succ, mul_two]
      rw [this]
    have hbad' : wd f 1 U ≤ gp f 1 U⁻¹ U + 10 * δ := hbad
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

private lemma pow_chain_gp_interior {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    {U : G} (hU : gp f 1 U⁻¹ U + 10 * δ < wd f 1 U) :
    ∀ i q : ℕ, i ≤ q → gp f (U ^ i) 1 (U ^ q) ≤ gp f 1 U⁻¹ U + 4 * δ := by
  intro i q hiq
  let A₀ : ℕ := gp f 1 U⁻¹ U
  have hstep : ∀ k < q, A₀ + 3 * δ < wd f (U ^ k) (U ^ (k + 1)) := by
    intro k _
    rw [← wd_mul_left f (U ^ k)⁻¹ (U ^ k) (U ^ (k + 1)), inv_mul_cancel]
    have : (U ^ k)⁻¹ * U ^ (k + 1) = U := by rw [pow_succ, inv_mul_cancel_left]
    rw [this]; omega
  have hcorner : ∀ k, 0 < k → k < q → gp f (U ^ k) (U ^ (k - 1)) (U ^ (k + 1)) ≤ A₀ := by
    intro k hk _
    have heq : gp f (U ^ k) (U ^ (k - 1)) (U ^ (k + 1)) = gp f 1 U⁻¹ U := by
      rw [← gp_mul_left f (U ^ k)⁻¹ (U ^ k) (U ^ (k - 1)) (U ^ (k + 1)), inv_mul_cancel]
      have h1 : (U ^ k)⁻¹ * U ^ (k - 1) = U⁻¹ := by
        have hpow : U ^ k = U ^ (k - 1) * U := by rw [← pow_succ, Nat.sub_add_cancel hk]
        rw [hpow, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      have h2 : (U ^ k)⁻¹ * U ^ (k + 1) = U := by rw [pow_succ, inv_mul_cancel_left]
      rw [h1, h2]
    rw [heq]
  have hint := chain_gp_interior f hsurj hδ (fun k => U ^ k) q A₀ hstep hcorner hiq
  simpa only [pow_zero] using hint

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

/- Part 2: Thin triangles, thin chains, and quasiconvexity of cyclic subgroups -/

private lemma wd_thin_triangle {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (x y z p : G) (hp : wd f x p + wd f p y = wd f x y) :
    ∃ q : G, wd f p q ≤ 4 * δ ∧
      ((wd f x q + wd f q z = wd f x z) ∨ (wd f z q + wd f q y = wd f z y)) := by
  by_cases hle : 2 * wd f x p ≤ gp f x y z
  · have hpx_le : wd f x p ≤ wd f x z := by
      have hgp := gp_add_dist f hsurj x y z
      have htri := wd_triangle f hsurj y z x
      have hs1 := wd_symm f hsurj y x
      have hs2 := wd_symm f hsurj z x
      omega
    obtain ⟨q, hq1, hq2⟩ := wd_geodesic_point f hsurj x z (wd f x p) hpx_le
    have hgp_py : gp f x p y = 2 * wd f x p := by
      have h1 := gp_add_dist f hsurj x p y
      have hs1 := wd_symm f hsurj p x
      have hs2 := wd_symm f hsurj y x
      omega
    have hgp_zq : gp f x z q = 2 * wd f x p := by
      have h1 := gp_add_dist f hsurj x z q
      have hs1 := wd_symm f hsurj z x
      have hs2 := wd_symm f hsurj q x
      have hs3 := wd_symm f hsurj z q
      omega
    have hu1 := gp_ultrametric f hsurj hδ x p y z
    have hgp_pz : 2 * wd f x p ≤ gp f x p z + 2 * δ := by
      rcases le_total (gp f x p y) (gp f x y z) with h | h
      · rw [min_eq_left h] at hu1; omega
      · rw [min_eq_right h] at hu1; omega
    have hu2 := gp_ultrametric f hsurj hδ x p z q
    have hgp_pq : 2 * wd f x p ≤ gp f x p q + 4 * δ := by
      rcases le_total (gp f x p z) (gp f x z q) with h | h
      · rw [min_eq_left h] at hu2; omega
      · rw [min_eq_right h] at hu2; omega
    have hadd := gp_add_dist f hsurj x p q
    have hs1 := wd_symm f hsurj p x
    have hs2 := wd_symm f hsurj q x
    exact ⟨q, by omega, Or.inl (by omega)⟩
  · have hle' : 2 * wd f y p ≤ gp f y x z := by
      have h1 := gp_add_dist f hsurj x y z
      have h2 := gp_add_dist f hsurj y x z
      have hs1 := wd_symm f hsurj y x
      have hs2 := wd_symm f hsurj z x
      have hs3 := wd_symm f hsurj z y
      have hs4 := wd_symm f hsurj y p
      omega
    have hpy_le : wd f y p ≤ wd f y z := by
      have hgp := gp_add_dist f hsurj y x z
      have htri := wd_triangle f hsurj x z y
      have hs1 := wd_symm f hsurj x y
      have hs2 := wd_symm f hsurj z y
      omega
    obtain ⟨q, hq1, hq2⟩ := wd_geodesic_point f hsurj y z (wd f y p) hpy_le
    have hgp_px : gp f y p x = 2 * wd f y p := by
      have h1 := gp_add_dist f hsurj y p x
      have hs1 := wd_symm f hsurj p y
      have hs2 := wd_symm f hsurj x y
      have hs3 := wd_symm f hsurj p x
      omega
    have hgp_zq : gp f y z q = 2 * wd f y p := by
      have h1 := gp_add_dist f hsurj y z q
      have hs1 := wd_symm f hsurj z y
      have hs2 := wd_symm f hsurj q y
      have hs3 := wd_symm f hsurj z q
      omega
    have hu1 := gp_ultrametric f hsurj hδ y p x z
    have hgp_pz : 2 * wd f y p ≤ gp f y p z + 2 * δ := by
      rcases le_total (gp f y p x) (gp f y x z) with h | h
      · rw [min_eq_left h] at hu1; omega
      · rw [min_eq_right h] at hu1; omega
    have hu2 := gp_ultrametric f hsurj hδ y p z q
    have hgp_pq : 2 * wd f y p ≤ gp f y p q + 4 * δ := by
      rcases le_total (gp f y p z) (gp f y z q) with h | h
      · rw [min_eq_left h] at hu2; omega
      · rw [min_eq_right h] at hu2; omega
    have hadd := gp_add_dist f hsurj y p q
    have hs1 := wd_symm f hsurj p y
    have hs2 := wd_symm f hsurj q y
    have hs3 := wd_symm f hsurj z q
    have hs4 := wd_symm f hsurj q y
    have hs5 := wd_symm f hsurj z y
    exact ⟨q, by omega, Or.inr (by omega)⟩

private lemma wd_geod_two_delta {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (u v p q : G)
    (hp : wd f u p + wd f p v = wd f u v)
    (hq : wd f u q + wd f q v = wd f u v)
    (heq : wd f u p = wd f u q) :
    wd f p q ≤ 2 * δ := by
  have h4 := hδ p q u v
  have hs1 := wd_symm f hsurj p u
  have hs2 := wd_symm f hsurj q u
  rcases le_total (wd f p u + wd f q v) (wd f p v + wd f q u) with h | h
  · rw [max_eq_right h] at h4; omega
  · rw [max_eq_left h] at h4; omega

private lemma wd_thin_chain {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ) :
    ∀ (M : ℕ) (v : ℕ → G), 1 ≤ M →
      ∀ p : G, wd f (v 0) p + wd f p (v M) = wd f (v 0) (v M) →
      ∃ j < M, ∃ q : G, wd f p q ≤ 4 * δ * (M - 1) ∧
        wd f (v j) q + wd f q (v (j + 1)) = wd f (v j) (v (j + 1)) := by
  intro M
  induction M with
  | zero => intro _ h; omega
  | succ M ih =>
    intro v _ p hp
    by_cases hM : M = 0
    · subst hM
      exact ⟨0, Nat.zero_lt_one, p, by simp [wd_self], hp⟩
    · obtain ⟨r, hpr, hr⟩ := wd_thin_triangle f hsurj hδ (v 0) (v (M + 1)) (v M) p hp
      rcases hr with hr1 | hr2
      · obtain ⟨j, hj, q, hrq, hqg⟩ := ih v (by omega) r hr1
        have htri := wd_triangle f hsurj p r q
        have hmul : 4 * δ + 4 * δ * (M - 1) = 4 * δ * M := by
          have : M = (M - 1) + 1 := by omega
          conv_rhs => rw [this]
          ring
        exact ⟨j, by omega, q, by simp only [Nat.add_sub_cancel]; omega, hqg⟩
      · refine ⟨M, Nat.lt_succ_self M, r, ?_, hr2⟩
        have hle : 4 * δ * 1 ≤ 4 * δ * M := Nat.mul_le_mul_left _ (by omega)
        simp only [Nat.add_sub_cancel]
        omega

private lemma cyclic_qc1 {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    {g : G} (hg : g ≠ 1) :
    ∃ K : ℕ, ∀ (k : ℤ) (p : G), wd f 1 p + wd f p (g ^ k) = wd f 1 (g ^ k) →
      ∃ j : ℤ, wd f p (g ^ j) ≤ K := by
  obtain ⟨r, hrpos, hr⟩ := exists_good_power f hsurj hδ hTF hg
  let U : G := g ^ r
  let A : ℕ := gp f 1 U⁻¹ U + 4 * δ
  have hchain : ∀ i q : ℕ, i ≤ q → gp f (U ^ i) 1 (U ^ q) ≤ A :=
    pow_chain_gp_interior f hsurj hδ hr
  have hU_qc : ∀ (q : ℕ) (p : G), wd f 1 p + wd f p (U ^ q) = wd f 1 (U ^ q) →
      ∃ j : ℕ, wd f p (U ^ j) ≤ wd f 1 U + A + 2 * δ := by
    intro q p hp
    have hstep : ∀ j < q, wd f (U ^ j) (U ^ (j + 1)) ≤ wd f 1 U := by
      intro j _
      rw [← wd_mul_left f (U ^ j)⁻¹ (U ^ j) (U ^ (j + 1)), inv_mul_cancel]
      have : (U ^ j)⁻¹ * U ^ (j + 1) = U := by rw [pow_succ, inv_mul_cancel_left]
      rw [this]
    obtain ⟨j, hjq, hj_ge, hj_le⟩ := exists_ge_dist f hsurj (fun m => U ^ m) (wd f 1 U) q
      (wd f 1 p) hstep (by simpa [pow_zero] using (by omega : wd f 1 p ≤ wd f 1 (U ^ q)))
    simp only [pow_zero] at hj_ge hj_le
    have hgp_pq : gp f 1 p (U ^ q) = 2 * wd f 1 p := by
      have h1 := gp_add_dist f hsurj 1 p (U ^ q)
      have hs1 := wd_symm f hsurj p 1
      have hs2 := wd_symm f hsurj (U ^ q) 1
      omega
    have hgp_jq : 2 * wd f 1 (U ^ j) ≤ gp f 1 (U ^ j) (U ^ q) + A := by
      have hps := gp_pair_sum f hsurj 1 (U ^ j) (U ^ q)
      have hc := hchain j q hjq
      omega
    have hu := gp_ultrametric f hsurj hδ 1 p (U ^ q) (U ^ j)
    have hsym := gp_symm f hsurj 1 (U ^ q) (U ^ j)
    have hgp_pj : 2 * wd f 1 p ≤ gp f 1 p (U ^ j) + A + 2 * δ := by
      rcases le_total (gp f 1 p (U ^ q)) (gp f 1 (U ^ q) (U ^ j)) with h | h
      · rw [min_eq_left h] at hu; omega
      · rw [min_eq_right h] at hu; omega
    have hadd := gp_add_dist f hsurj 1 p (U ^ j)
    have hs1 := wd_symm f hsurj p 1
    have hs2 := wd_symm f hsurj (U ^ j) 1
    exact ⟨j, by omega⟩
  have hnat_qc : ∀ (m : ℕ) (p : G), wd f 1 p + wd f p (g ^ m) = wd f 1 (g ^ m) →
      ∃ j : ℕ, wd f p (g ^ j) ≤ wd f 1 U + A + 6 * δ + r * wd f 1 g := by
    intro m p hp
    let q : ℕ := m / r
    let rem : ℕ := m % r
    have hmq : m = r * q + rem := (Nat.div_add_mod m r).symm
    have hrem : rem < r := Nat.mod_lt m hrpos
    have hdist_end : wd f (U ^ q) (g ^ m) ≤ r * wd f 1 g := by
      have heq : (U ^ q)⁻¹ * g ^ m = g ^ rem := by
        simp only [U, ← pow_mul]
        rw [hmq, pow_add, inv_mul_cancel_left]
      rw [← wd_mul_left f (U ^ q)⁻¹ (U ^ q) (g ^ m), inv_mul_cancel, heq]
      exact (wd_pow_le f hsurj g rem).trans (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨w, hpw, hw⟩ := wd_thin_triangle f hsurj hδ 1 (g ^ m) (U ^ q) p hp
    rcases hw with hw1 | hw2
    · obtain ⟨j, hj⟩ := hU_qc q w hw1
      have htri := wd_triangle f hsurj p w (U ^ j)
      refine ⟨r * j, ?_⟩
      have hUj : U ^ j = g ^ (r * j) := by simp [U, ← pow_mul]
      rw [← hUj]; omega
    · have htri := wd_triangle f hsurj p w (g ^ m)
      refine ⟨m, ?_⟩
      omega
  refine ⟨wd f 1 U + A + 6 * δ + r * wd f 1 g, fun k p hp => ?_⟩
  cases Int.natAbs_eq k with
  | inl hk =>
    have hk' : (k.natAbs : ℤ) = k := hk.symm
    rw [← hk', zpow_natCast] at hp
    obtain ⟨j, hj⟩ := hnat_qc k.natAbs p hp
    exact ⟨(j : ℤ), by simpa [zpow_natCast] using hj⟩
  | inr hk =>
    have hk' : k = -(k.natAbs : ℤ) := by omega
    rw [hk', zpow_neg, zpow_natCast] at hp
    let p' : G := g ^ k.natAbs * p
    have hp' : wd f 1 p' + wd f p' (g ^ k.natAbs) = wd f 1 (g ^ k.natAbs) := by
      have h1 : wd f 1 p' = wd f p (g ^ k.natAbs)⁻¹ := by
        calc
          wd f 1 p' = wd f (g ^ k.natAbs * (g ^ k.natAbs)⁻¹) (g ^ k.natAbs * p) := by
            rw [mul_inv_cancel]
          _ = wd f (g ^ k.natAbs)⁻¹ p := wd_mul_left f (g ^ k.natAbs) (g ^ k.natAbs)⁻¹ p
          _ = wd f p (g ^ k.natAbs)⁻¹ := wd_symm f hsurj _ _
      have h2 : wd f p' (g ^ k.natAbs) = wd f 1 p := by
        rw [wd_symm f hsurj, ← wd_mul_left f (g ^ k.natAbs)⁻¹ (g ^ k.natAbs) p',
          inv_mul_cancel, show (g ^ k.natAbs)⁻¹ * p' = p by simp [p']]
      have h3 : wd f 1 (g ^ k.natAbs)⁻¹ = wd f 1 (g ^ k.natAbs) := wd_one_inv f hsurj _
      omega
    obtain ⟨j, hj⟩ := hnat_qc k.natAbs p' hp'
    refine ⟨(j : ℤ) - (k.natAbs : ℤ), ?_⟩
    have heq : wd f p (g ^ ((j : ℤ) - (k.natAbs : ℤ))) = wd f p' (g ^ j) := by
      rw [← wd_mul_left f (g ^ k.natAbs) p (g ^ ((j : ℤ) - (k.natAbs : ℤ)))]
      have hmul : g ^ k.natAbs * g ^ ((j : ℤ) - (k.natAbs : ℤ)) = g ^ j := by
        rw [← zpow_natCast, ← zpow_add]
        have : (k.natAbs : ℤ) + ((j : ℤ) - (k.natAbs : ℤ)) = (j : ℤ) := by ring
        rw [this, zpow_natCast]
      rw [hmul]
    rw [heq]; exact hj

private lemma cyclic_qc2 {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    {g : G} (hg : g ≠ 1) :
    ∃ K : ℕ, ∀ (k j : ℕ), j ≤ k →
      ∃ p : G, wd f 1 p + wd f p (g ^ k) = wd f 1 (g ^ k) ∧ wd f (g ^ j) p ≤ K := by
  obtain ⟨r, hrpos, hr⟩ := exists_good_power f hsurj hδ hTF hg
  let U : G := g ^ r
  let A : ℕ := gp f 1 U⁻¹ U + 4 * δ
  have hchain : ∀ i q : ℕ, i ≤ q → gp f (U ^ i) 1 (U ^ q) ≤ A :=
    pow_chain_gp_interior f hsurj hδ hr
  refine ⟨2 * r * wd f 1 g + 2 * A + 6 * δ, fun k j hjk => ?_⟩
  let q : ℕ := k / r
  let i : ℕ := j / r
  have hiq : i ≤ q := Nat.div_le_div_right hjk
  have hrem_j : j % r < r := Nat.mod_lt j hrpos
  have hrem_k : k % r < r := Nat.mod_lt k hrpos
  have hgj : wd f (g ^ j) (U ^ i) ≤ r * wd f 1 g := by
    rw [wd_symm f hsurj, ← wd_mul_left f (U ^ i)⁻¹ (U ^ i) (g ^ j), inv_mul_cancel]
    have heq : (U ^ i)⁻¹ * g ^ j = g ^ (j % r) := by
      simp only [U, ← pow_mul]
      conv_lhs => rw [show j = r * i + j % r from (Nat.div_add_mod j r).symm]
      rw [pow_add, inv_mul_cancel_left]
    rw [heq]
    exact (wd_pow_le f hsurj g (j % r)).trans (Nat.mul_le_mul_right _ (by omega))
  have hgk : wd f (U ^ q) (g ^ k) ≤ r * wd f 1 g := by
    rw [← wd_mul_left f (U ^ q)⁻¹ (U ^ q) (g ^ k), inv_mul_cancel]
    have heq : (U ^ q)⁻¹ * g ^ k = g ^ (k % r) := by
      simp only [U, ← pow_mul]
      conv_lhs => rw [show k = r * q + k % r from (Nat.div_add_mod k r).symm]
      rw [pow_add, inv_mul_cancel_left]
    rw [heq]
    exact (wd_pow_le f hsurj g (k % r)).trans (Nat.mul_le_mul_right _ (by omega))
  let t : ℕ := min (wd f 1 (U ^ i)) (wd f 1 (U ^ q))
  obtain ⟨p', hp'1, hp'2⟩ := wd_geodesic_point f hsurj 1 (U ^ q) t (min_le_right _ _)
  have hc := hchain i q hiq
  have hadd_iq := gp_add_dist f hsurj (U ^ i) 1 (U ^ q)
  have hs_Ui : wd f 1 (U ^ i) = wd f (U ^ i) 1 := wd_symm f hsurj _ _
  have hUi_le : wd f 1 (U ^ i) ≤ t + A := by
    rcases le_total (wd f 1 (U ^ i)) (wd f 1 (U ^ q)) with h | h
    · have : t = wd f 1 (U ^ i) := min_eq_left h; omega
    · have : t = wd f 1 (U ^ q) := min_eq_right h; omega
  have hgp_iq : 2 * t ≤ gp f 1 (U ^ i) (U ^ q) + A := by
    have hps := gp_pair_sum f hsurj 1 (U ^ i) (U ^ q)
    have : t ≤ wd f 1 (U ^ i) := min_le_left _ _
    omega
  have hgp_p'q : gp f 1 (U ^ q) p' = 2 * t := by
    rw [gp_symm f hsurj]
    have h1 := gp_add_dist f hsurj 1 p' (U ^ q)
    have hs1 := wd_symm f hsurj p' 1
    have hs2 := wd_symm f hsurj (U ^ q) 1
    omega
  have hu := gp_ultrametric f hsurj hδ 1 (U ^ i) (U ^ q) p'
  have hgp_ip' : 2 * t ≤ gp f 1 (U ^ i) p' + A + 2 * δ := by
    rcases le_total (gp f 1 (U ^ i) (U ^ q)) (gp f 1 (U ^ q) p') with h | h
    · rw [min_eq_left h] at hu; omega
    · rw [min_eq_right h] at hu; omega
  have hadd_ip' := gp_add_dist f hsurj 1 (U ^ i) p'
  have hs_p'1 := wd_symm f hsurj p' 1
  have hUi_p' : wd f (U ^ i) p' ≤ 2 * A + 2 * δ := by omega
  have h2r : 2 * r * wd f 1 g = 2 * (r * wd f 1 g) := by ring
  obtain ⟨w, hp'w, hw⟩ := wd_thin_triangle f hsurj hδ 1 (U ^ q) (g ^ k) p' (by omega)
  rcases hw with hw1 | hw2
  · have ht1 := wd_triangle f hsurj (g ^ j) (U ^ i) p'
    have ht2 := wd_triangle f hsurj (g ^ j) p' w
    exact ⟨w, hw1, by omega⟩
  · refine ⟨g ^ k, by simp [wd_self], ?_⟩
    have ht1 := wd_triangle f hsurj (g ^ j) (U ^ i) p'
    have ht2 := wd_triangle f hsurj (g ^ j) p' w
    have ht3 := wd_triangle f hsurj (g ^ j) w (g ^ k)
    have hs_wk := wd_symm f hsurj (g ^ k) w
    have hs_qk := wd_symm f hsurj (g ^ k) (U ^ q)
    omega

/- Part 3: Relative Cayley graph, Guessing Geodesics Lemma, and relative hyperbolicity -/

private abbrev Alpha (G : Type) [Group G] (a c : G) :=
  ((Fin 2 ⊕ Subgroup.zpowers a) ⊕ Subgroup.zpowers c) × Bool

private abbrev WProd (G : Type) [Group G] (a c : G) :=
  Monoid.Coprod (Monoid.Coprod (FreeGroup (Fin 2)) (Subgroup.zpowers a)) (Subgroup.zpowers c)

private noncomputable def pW {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (a c : G) :
    WProd G a c →* G :=
  Monoid.Coprod.lift
    (Monoid.Coprod.lift (FreeGroup.lift fun i => f (FreeGroup.of i)) (Subgroup.zpowers a).subtype)
    (Subgroup.zpowers c).subtype

private lemma pW_inl_inl {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (a c : G)
    (s : FreeGroup (Fin 2)) :
    pW f a c (Monoid.Coprod.inl (Monoid.Coprod.inl s)) = f s := by
  have hlift : FreeGroup.lift (fun i : Fin 2 => f (FreeGroup.of i)) = f := by
    apply FreeGroup.ext_hom; intro i; simp
  change Monoid.Coprod.lift (FreeGroup.lift fun i => f (FreeGroup.of i))
    (Subgroup.zpowers a).subtype (Monoid.Coprod.inl s) = f s
  rw [Monoid.Coprod.lift_apply_inl, hlift]

private def evalLet {G : Type} [Group G] (a c : G) : Alpha G a c → WProd G a c :=
  fun (s, b) =>
    let x : WProd G a c :=
      s.elim (fun t => t.elim (fun i => .inl (.inl (.of i))) (fun y => .inl (.inr y))) .inr
    cond b x x⁻¹

private def evalW {G : Type} [Group G] (a c : G) (l : List (Alpha G a c)) : WProd G a c :=
  (l.map (evalLet a c)).prod

private def invList {G : Type} [Group G] {a c : G} (l : List (Alpha G a c)) :
    List (Alpha G a c) :=
  l.reverse.map fun (s, b) => (s, !b)

private lemma invList_length {G : Type} [Group G] {a c : G} (l : List (Alpha G a c)) :
    (invList l).length = l.length := by
  simp [invList]

private lemma evalW_append {G : Type} [Group G] (a c : G) (l₁ l₂ : List (Alpha G a c)) :
    evalW a c (l₁ ++ l₂) = evalW a c l₁ * evalW a c l₂ := by
  simp [evalW]

private lemma evalW_singleton {G : Type} [Group G] (a c : G) (x : Alpha G a c) :
    evalW a c [x] = evalLet a c x := by
  simp [evalW]

private lemma evalW_invList {G : Type} [Group G] (a c : G) (l : List (Alpha G a c)) :
    evalW a c (invList l) = (evalW a c l)⁻¹ := by
  induction l with
  | nil => simp [invList, evalW]
  | cons x l ih =>
    rcases x with ⟨s, b⟩
    simp only [invList, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      evalW, List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev] at ih ⊢
    rw [ih]
    congr 1
    cases b <;> simp [evalLet]

private lemma freeGroup_mk_map {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (a c : G)
    (L : List (Fin 2 × Bool)) :
    pW f a c (evalW a c (L.map fun (i, b) => (.inl (.inl i), b))) = f (FreeGroup.mk L) := by
  induction L with
  | nil =>
    simp only [List.map_nil, evalW, List.prod_nil, map_one]
    rw [show FreeGroup.mk ([] : List (Fin 2 × Bool)) = 1 from rfl, map_one]
  | cons x L ih =>
    rcases x with ⟨i, b⟩
    have hcons : FreeGroup.mk ((i, b) :: L) =
        (cond b (FreeGroup.of i) (FreeGroup.of i)⁻¹) * FreeGroup.mk L := by
      cases b <;> rfl
    rw [hcons, map_mul, ← ih]
    simp only [List.map_cons, evalW, List.prod_cons, map_mul]
    congr 1
    cases b
    · simp only [evalLet, Sum.elim_inl, cond_false, map_inv]
      rw [pW_inl_inl]
    · simp only [evalLet, Sum.elim_inl, cond_true]
      rw [pW_inl_inl]

private noncomputable def drel {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (a c : G)
    (u v : G) : ℕ :=
  sInf {k : ℕ | ∃ l : List (Alpha G a c), l.length = k ∧ pW f a c (evalW a c l) = u⁻¹ * v}

private lemma drel_le_list {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (a c : G)
    {u v : G} {l : List (Alpha G a c)} (hl : pW f a c (evalW a c l) = u⁻¹ * v) :
    drel f a c u v ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, hl⟩

private lemma drel_le_wd {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (a c : G) (u v : G) :
    drel f a c u v ≤ wd f u v := by
  obtain ⟨s, hslen, hsf⟩ := wd_spec f hsurj u v
  let l : List (Alpha G a c) := s.toWord.map fun (i, b) => (.inl (.inl i), b)
  have hl : pW f a c (evalW a c l) = u⁻¹ * v := by
    rw [freeGroup_mk_map, FreeGroup.mk_toWord, hsf]
  exact (drel_le_list f a c hl).trans (by simp [l, hslen])

private lemma drel_nonempty {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (a c : G) (u v : G) :
    {k : ℕ | ∃ l : List (Alpha G a c), l.length = k ∧ pW f a c (evalW a c l) = u⁻¹ * v}.Nonempty := by
  obtain ⟨s, _, hsf⟩ := wd_spec f hsurj u v
  let l : List (Alpha G a c) := s.toWord.map fun (i, b) => (.inl (.inl i), b)
  exact ⟨l.length, l, rfl, by rw [freeGroup_mk_map, FreeGroup.mk_toWord, hsf]⟩

private lemma drel_spec {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (a c : G) (u v : G) :
    ∃ l : List (Alpha G a c), l.length = drel f a c u v ∧ pW f a c (evalW a c l) = u⁻¹ * v :=
  Nat.sInf_mem (drel_nonempty f hsurj a c u v)

private lemma drel_self {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (a c : G) (u : G) :
    drel f a c u u = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa using drel_le_list f a c (u := u) (v := u) (l := []) (by simp [evalW])

private lemma drel_mul_left {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (a c : G)
    (x u v : G) :
    drel f a c (x * u) (x * v) = drel f a c u v := by
  unfold drel
  congr 1; ext k; simp [mul_inv_rev, mul_assoc]

private lemma drel_symm {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (a c : G) (u v : G) :
    drel f a c u v = drel f a c v u := by
  have hle : ∀ x y : G, drel f a c y x ≤ drel f a c x y := by
    intro x y
    obtain ⟨l, hlen, hl⟩ := drel_spec f hsurj a c x y
    have hinv : pW f a c (evalW a c (invList l)) = y⁻¹ * x := by
      rw [evalW_invList, map_inv, hl]; group
    exact (drel_le_list f a c hinv).trans (by rw [invList_length, hlen])
  exact le_antisymm (hle v u) (hle u v)

private lemma drel_triangle {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (a c : G) (u v w : G) :
    drel f a c u w ≤ drel f a c u v + drel f a c v w := by
  obtain ⟨l₁, hl₁, hp₁⟩ := drel_spec f hsurj a c u v
  obtain ⟨l₂, hl₂, hp₂⟩ := drel_spec f hsurj a c v w
  have happ : pW f a c (evalW a c (l₁ ++ l₂)) = u⁻¹ * w := by
    rw [evalW_append, map_mul, hp₁, hp₂]; group
  exact (drel_le_list f a c happ).trans (by simp [hl₁, hl₂])

private lemma drel_zpowers_a_le {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (a c : G)
    (x : G) (k : ℤ) :
    drel f a c x (x * a ^ k) ≤ 1 := by
  let y : Subgroup.zpowers a := ⟨a ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩
  have hl : pW f a c (evalW a c [(.inl (.inr y), true)]) = x⁻¹ * (x * a ^ k) := by
    simp only [evalW, evalLet, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, Sum.elim_inl, Sum.elim_inr, cond_true, inv_mul_cancel_left]
    change Monoid.Coprod.lift (FreeGroup.lift fun i => f (FreeGroup.of i))
      (Subgroup.zpowers a).subtype (Monoid.Coprod.inr y) = a ^ k
    rw [Monoid.Coprod.lift_apply_inr]; rfl
  exact (drel_le_list f a c hl).trans (by simp)

private lemma drel_zpowers_c_le {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (a c : G)
    (x : G) (k : ℤ) :
    drel f a c x (x * c ^ k) ≤ 1 := by
  let y : Subgroup.zpowers c := ⟨c ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩
  have hl : pW f a c (evalW a c [(.inr y, true)]) = x⁻¹ * (x * c ^ k) := by
    simp only [evalW, evalLet, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, Sum.elim_inr, cond_true, inv_mul_cancel_left]
    exact Monoid.Coprod.lift_apply_inr _ (Subgroup.zpowers c).subtype y
  exact (drel_le_list f a c hl).trans (by simp)

private lemma drel_geod_exists {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (a c : G) (x y : G) :
    ∃ γ : ℕ → G, γ 0 = x ∧ γ (drel f a c x y) = y ∧
      ∀ i j, i ≤ j → j ≤ drel f a c x y → drel f a c (γ i) (γ j) = j - i := by
  obtain ⟨l, hlen, hl⟩ := drel_spec f hsurj a c x y
  let γ : ℕ → G := fun k => x * pW f a c (evalW a c (l.take k))
  refine ⟨γ, by simp [γ, evalW], by simp [γ, ← hlen, hl], fun i j hij hjn => ?_⟩
  have hle : ∀ u v, u ≤ v → v ≤ l.length → drel f a c (γ u) (γ v) ≤ v - u := by
    intro u v huv hvl
    let seg := (l.drop u).take (v - u)
    have hsplit : l.take v = l.take u ++ seg := by
      have h1 : l.take v = (l.take u ++ l.drop u).take v := by rw [List.take_append_drop]
      rw [h1, List.take_append]
      have hlu : (l.take u).length = u := List.length_take_of_le (by omega)
      rw [List.take_of_length_le (by omega), hlu]
    have hpseg : pW f a c (evalW a c seg) = (γ u)⁻¹ * γ v := by
      dsimp only [γ]
      rw [hsplit, evalW_append, map_mul]
      group
    exact (drel_le_list f a c hpseg).trans (by simp [seg])
  have h1 := hle 0 i (Nat.zero_le i) (by omega)
  have h2 := hle i j hij (by omega)
  have h3 := hle j (drel f a c x y) hjn (by omega)
  have ht1 := drel_triangle f hsurj a c (γ 0) (γ i) (γ j)
  have ht2 := drel_triangle f hsurj a c (γ 0) (γ j) (γ (drel f a c x y))
  have h0 : γ 0 = x := by simp [γ, evalW]
  have hn : γ (drel f a c x y) = y := by simp [γ, ← hlen, hl]
  rw [h0] at ht1 h1
  rw [h0, hn] at ht2
  rw [hn] at h3
  omega

/-- Chosen `G`-geodesic path `eta` from `x` to `y` of length `wd f x y`. -/
private noncomputable def eta {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (x y : G) : ℕ → G :=
  let s := Classical.choose (wd_spec f hsurj x y)
  fun k => x * f (FreeGroup.mk (s.toWord.take k))

private lemma eta_props {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (x y : G) :
    eta f hsurj x y 0 = x ∧
    eta f hsurj x y (wd f x y) = y ∧
    ∀ i j, i ≤ j → j ≤ wd f x y → wd f (eta f hsurj x y i) (eta f hsurj x y j) = j - i := by
  let s := Classical.choose (wd_spec f hsurj x y)
  have hspec := Classical.choose_spec (wd_spec f hsurj x y)
  have hlen : s.toWord.length = wd f x y := hspec.1
  have hsf : f s = x⁻¹ * y := hspec.2
  have h0 : eta f hsurj x y 0 = x := by
    change x * f (FreeGroup.mk []) = x
    rw [show FreeGroup.mk ([] : List (Fin 2 × Bool)) = 1 from rfl, map_one, mul_one]
  have hN : eta f hsurj x y (wd f x y) = y := by
    change x * f (FreeGroup.mk (s.toWord.take (wd f x y))) = y
    rw [← hlen, List.take_length, FreeGroup.mk_toWord, hsf]; group
  refine ⟨h0, hN, fun i j hij hjn => ?_⟩
  have hle : ∀ u v, u ≤ v → v ≤ wd f x y →
      wd f (eta f hsurj x y u) (eta f hsurj x y v) ≤ v - u := by
    intro u v huv hvl
    let seg := (s.toWord.drop u).take (v - u)
    have hsplit : s.toWord.take v = s.toWord.take u ++ seg := by
      have h1 : s.toWord.take v = (s.toWord.take u ++ s.toWord.drop u).take v := by
        rw [List.take_append_drop]
      rw [h1, List.take_append]
      have hlu : (s.toWord.take u).length = u := List.length_take_of_le (by omega)
      rw [List.take_of_length_le (by omega), hlu]
    have hseg : f (FreeGroup.mk seg) = (eta f hsurj x y u)⁻¹ * eta f hsurj x y v := by
      change f (FreeGroup.mk seg) =
        (x * f (FreeGroup.mk (s.toWord.take u)))⁻¹ * (x * f (FreeGroup.mk (s.toWord.take v)))
      rw [hsplit, ← FreeGroup.mul_mk, map_mul]; group
    exact (wd_le_list f hseg).trans (by simp [seg])
  have h1 := hle 0 i (Nat.zero_le i) (by omega)
  have h2 := hle i j hij (by omega)
  have h3 := hle j (wd f x y) hjn le_rfl
  have ht1 := wd_triangle f hsurj (eta f hsurj x y 0) (eta f hsurj x y i) (eta f hsurj x y j)
  have ht2 := wd_triangle f hsurj (eta f hsurj x y 0) (eta f hsurj x y j)
    (eta f hsurj x y (wd f x y))
  rw [h0] at ht1 h1
  rw [h0, hN] at ht2
  rw [hN] at h3
  omega

private lemma eta_adj_bound {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (a c : G) {K_a K_c : ℕ}
    (hQa : ∀ (k : ℤ) (p : G), wd f 1 p + wd f p (a ^ k) = wd f 1 (a ^ k) →
      ∃ j : ℤ, wd f p (a ^ j) ≤ K_a)
    (hQc : ∀ (k : ℤ) (p : G), wd f 1 p + wd f p (c ^ k) = wd f 1 (c ^ k) →
      ∃ j : ℤ, wd f p (c ^ j) ≤ K_c)
    (x y : G) (hxy : drel f a c x y ≤ 1) :
    ∀ t ≤ wd f x y, drel f a c x (eta f hsurj x y t) ≤ 1 + max K_a K_c := by
  intro t ht
  obtain ⟨h0, hN, hdist⟩ := eta_props f hsurj x y
  let p := eta f hsurj x y t
  have hp_geod : wd f x p + wd f p y = wd f x y := by
    have h1 := hdist 0 t (Nat.zero_le t) ht
    have h2 := hdist t (wd f x y) ht le_rfl
    rw [h0] at h1; rw [hN] at h2; dsimp only [p]; omega
  obtain ⟨l, hlen, hl⟩ := drel_spec f hsurj a c x y
  rcases l with _ | ⟨⟨s, b⟩, l'⟩
  · simp only [evalW, List.map_nil, List.prod_nil, map_one] at hl
    have hxy_eq : x = y := by
      have : x⁻¹ * y = 1 := hl.symm
      exact inv_mul_eq_one.mp this
    subst hxy_eq
    rw [wd_self] at ht
    have : t = 0 := by omega
    subst this
    simp only [h0, drel_self]; omega
  · have hl'_nil : l' = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
    subst hl'_nil
    simp only [evalW, evalLet, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one] at hl
    rcases s with s' | y_c
    · rcases s' with i | y_a
      · -- Generator edge in `Fin 2`
        have hwd1 : wd f x y ≤ 1 := by
          have hs : f (cond b (FreeGroup.of i) (FreeGroup.of i)⁻¹) = x⁻¹ * y := by
            cases b
            · simp only [Sum.elim_inl, cond_false, map_inv] at hl ⊢
              rw [← hl, pW_inl_inl]
            · simp only [Sum.elim_inl, cond_true] at hl ⊢
              rw [← hl, pW_inl_inl]
          have hle := wd_le_of_eq f hs
          cases b <;> simp at hle <;> exact hle
        have h1 : drel f a c x p ≤ wd f x p := drel_le_wd f hsurj a c x p
        change drel f a c x p ≤ 1 + max K_a K_c
        omega
      · -- `⟨a⟩` coset edge
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp y_a.2
        have hxy_a : x⁻¹ * y = a ^ (if b then k else -k) := by
          cases b
          · simp only [Sum.elim_inl, Sum.elim_inr, cond_false, map_inv, Bool.false_eq_true,
              ↓reduceIte, zpow_neg] at hl ⊢
            rw [← hl]
            change (Monoid.Coprod.lift (FreeGroup.lift fun i => f (FreeGroup.of i))
              (Subgroup.zpowers a).subtype (Monoid.Coprod.inr y_a))⁻¹ = (a ^ k)⁻¹
            rw [Monoid.Coprod.lift_apply_inr]; exact congrArg Inv.inv hk.symm
          · simp only [Sum.elim_inl, Sum.elim_inr, cond_true, ↓reduceIte] at hl ⊢
            rw [← hl]
            change Monoid.Coprod.lift (FreeGroup.lift fun i => f (FreeGroup.of i))
              (Subgroup.zpowers a).subtype (Monoid.Coprod.inr y_a) = a ^ k
            rw [Monoid.Coprod.lift_apply_inr]; exact hk.symm
        let k' : ℤ := if b then k else -k
        have hp' : wd f 1 (x⁻¹ * p) + wd f (x⁻¹ * p) (a ^ k') = wd f 1 (a ^ k') := by
          rw [← hxy_a]
          have h1 : wd f 1 (x⁻¹ * p) = wd f x p := by
            rw [← wd_mul_left f x 1 (x⁻¹ * p), mul_one, mul_inv_cancel_left]
          have h2 : wd f (x⁻¹ * p) (x⁻¹ * y) = wd f p y := wd_mul_left f x⁻¹ p y
          have h3 : wd f 1 (x⁻¹ * y) = wd f x y := by
            rw [← wd_mul_left f x 1 (x⁻¹ * y), mul_one, mul_inv_cancel_left]
          omega
        obtain ⟨j, hj⟩ := hQa k' (x⁻¹ * p) hp'
        have htri := drel_triangle f hsurj a c x (x * a ^ j) p
        have h1 := drel_zpowers_a_le f a c x j
        have h2 : drel f a c (x * a ^ j) p ≤ K_a := by
          calc
            drel f a c (x * a ^ j) p ≤ wd f (x * a ^ j) p := drel_le_wd f hsurj a c _ _
            _ = wd f (a ^ j) (x⁻¹ * p) := by
              rw [← wd_mul_left f x⁻¹ (x * a ^ j) p, inv_mul_cancel_left]
            _ = wd f (x⁻¹ * p) (a ^ j) := wd_symm f hsurj _ _
            _ ≤ K_a := hj
        have hmax : K_a ≤ max K_a K_c := le_max_left _ _
        change drel f a c x p ≤ 1 + max K_a K_c
        omega
    · -- `⟨c⟩` coset edge
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp y_c.2
      have hxy_c : x⁻¹ * y = c ^ (if b then k else -k) := by
        cases b
        · simp only [Sum.elim_inr, cond_false, map_inv, Bool.false_eq_true, ↓reduceIte,
            zpow_neg] at hl ⊢
          rw [← hl]
          change (pW f a c (Monoid.Coprod.inr y_c))⁻¹ = (c ^ k)⁻¹
          rw [show pW f a c (Monoid.Coprod.inr y_c) = y_c.1 from
            Monoid.Coprod.lift_apply_inr _ (Subgroup.zpowers c).subtype y_c]
          exact congrArg Inv.inv hk.symm
        · simp only [Sum.elim_inr, cond_true, ↓reduceIte] at hl ⊢
          rw [← hl]
          rw [show pW f a c (Monoid.Coprod.inr y_c) = y_c.1 from
            Monoid.Coprod.lift_apply_inr _ (Subgroup.zpowers c).subtype y_c]
          exact hk.symm
      let k' : ℤ := if b then k else -k
      have hp' : wd f 1 (x⁻¹ * p) + wd f (x⁻¹ * p) (c ^ k') = wd f 1 (c ^ k') := by
        rw [← hxy_c]
        have h1 : wd f 1 (x⁻¹ * p) = wd f x p := by
          rw [← wd_mul_left f x 1 (x⁻¹ * p), mul_one, mul_inv_cancel_left]
        have h2 : wd f (x⁻¹ * p) (x⁻¹ * y) = wd f p y := wd_mul_left f x⁻¹ p y
        have h3 : wd f 1 (x⁻¹ * y) = wd f x y := by
          rw [← wd_mul_left f x 1 (x⁻¹ * y), mul_one, mul_inv_cancel_left]
        omega
      obtain ⟨j, hj⟩ := hQc k' (x⁻¹ * p) hp'
      have htri := drel_triangle f hsurj a c x (x * c ^ j) p
      have h1 := drel_zpowers_c_le f a c x j
      have h2 : drel f a c (x * c ^ j) p ≤ K_c := by
        calc
          drel f a c (x * c ^ j) p ≤ wd f (x * c ^ j) p := drel_le_wd f hsurj a c _ _
          _ = wd f (c ^ j) (x⁻¹ * p) := by
            rw [← wd_mul_left f x⁻¹ (x * c ^ j) p, inv_mul_cancel_left]
          _ = wd f (x⁻¹ * p) (c ^ j) := wd_symm f hsurj _ _
          _ ≤ K_c := hj
      have hmax : K_c ≤ max K_a K_c := le_max_right _ _
      change drel f a c x p ≤ 1 + max K_a K_c
      omega

private lemma eta_thin_triangle {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (a c : G) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (x y z : G) (t : ℕ) (ht : t ≤ wd f x y) :
    (∃ s ≤ wd f x z, drel f a c (eta f hsurj x y t) (eta f hsurj x z s) ≤ 6 * δ) ∨
    (∃ s ≤ wd f z y, drel f a c (eta f hsurj x y t) (eta f hsurj z y s) ≤ 6 * δ) := by
  obtain ⟨h0, hN, hdist⟩ := eta_props f hsurj x y
  let p := eta f hsurj x y t
  have hp : wd f x p + wd f p y = wd f x y := by
    have h1 := hdist 0 t (Nat.zero_le t) ht
    have h2 := hdist t (wd f x y) ht le_rfl
    rw [h0] at h1; rw [hN] at h2; dsimp only [p]; omega
  obtain ⟨q, hpq, hq⟩ := wd_thin_triangle f hsurj hδ x y z p hp
  rcases hq with hq1 | hq2
  · obtain ⟨h0', hN', hdist'⟩ := eta_props f hsurj x z
    let s := wd f x q
    have hs : s ≤ wd f x z := by omega
    have hq' : wd f x (eta f hsurj x z s) + wd f (eta f hsurj x z s) z = wd f x z := by
      have h1 := hdist' 0 s (Nat.zero_le s) hs
      have h2 := hdist' s (wd f x z) hs le_rfl
      rw [h0'] at h1; rw [hN'] at h2; omega
    have h2d : wd f q (eta f hsurj x z s) ≤ 2 * δ := by
      apply wd_geod_two_delta f hsurj hδ x z q (eta f hsurj x z s) hq1 hq'
      have h1 := hdist' 0 s (Nat.zero_le s) hs
      rw [h0'] at h1; omega
    have htri := wd_triangle f hsurj p q (eta f hsurj x z s)
    dsimp only [p] at htri hpq
    exact Or.inl ⟨s, hs, (drel_le_wd f hsurj a c _ _).trans (by omega)⟩
  · obtain ⟨h0', hN', hdist'⟩ := eta_props f hsurj z y
    let s := wd f z q
    have hs : s ≤ wd f z y := by omega
    have hq' : wd f z (eta f hsurj z y s) + wd f (eta f hsurj z y s) y = wd f z y := by
      have h1 := hdist' 0 s (Nat.zero_le s) hs
      have h2 := hdist' s (wd f z y) hs le_rfl
      rw [h0'] at h1; rw [hN'] at h2; omega
    have h2d : wd f q (eta f hsurj z y s) ≤ 2 * δ := by
      apply wd_geod_two_delta f hsurj hδ z y q (eta f hsurj z y s) hq2 hq'
      have h1 := hdist' 0 s (Nat.zero_le s) hs
      rw [h0'] at h1; omega
    have htri := wd_triangle f hsurj p q (eta f hsurj z y s)
    dsimp only [p] at htri hpq
    exact Or.inr ⟨s, hs, (drel_le_wd f hsurj a c _ _).trans (by omega)⟩

private lemma eta_subpath {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (a c : G) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (x y : G) (i j : ℕ) (hi : i ≤ wd f x y) (hj : j ≤ wd f x y)
    (k : ℕ) (hk : k ≤ wd f (eta f hsurj x y i) (eta f hsurj x y j)) :
    ∃ t ≤ wd f x y,
      drel f a c (eta f hsurj (eta f hsurj x y i) (eta f hsurj x y j) k)
        (eta f hsurj x y t) ≤ 2 * δ := by
  obtain ⟨_, _, hdist⟩ := eta_props f hsurj x y
  let u := eta f hsurj x y i
  let v := eta f hsurj x y j
  obtain ⟨hu0, hvN, hdist_uv⟩ := eta_props f hsurj u v
  let p := eta f hsurj u v k
  have hk' : k ≤ wd f u v := hk
  have hp : wd f u p + wd f p v = wd f u v := by
    have h1 := hdist_uv 0 k (Nat.zero_le k) hk'
    have h2 := hdist_uv k (wd f u v) hk' le_rfl
    rw [hu0] at h1; rw [hvN] at h2; dsimp only [p]; omega
  have hp_k : wd f u p = k := by
    have h1 := hdist_uv 0 k (Nat.zero_le k) hk'
    rw [hu0] at h1; dsimp only [p]; omega
  rcases le_total i j with hij | hji
  · have huv : wd f u v = j - i := hdist i j hij hj
    let t := i + k
    have ht_le : t ≤ j := by omega
    have hq_u : wd f u (eta f hsurj x y t) = k := by
      have := hdist i t (by omega) (by omega); dsimp only [u, t] at this ⊢; omega
    have hq_v : wd f (eta f hsurj x y t) v = wd f u v - k := by
      have := hdist t j ht_le hj; rw [huv]; dsimp only [v, t] at this ⊢; omega
    have h2d := wd_geod_two_delta f hsurj hδ u v p (eta f hsurj x y t) hp (by omega) (by omega)
    exact ⟨t, by omega, (drel_le_wd f hsurj a c _ _).trans h2d⟩
  · have huv : wd f u v = i - j := by
      rw [wd_symm f hsurj]; exact hdist j i hji hi
    let t := i - k
    have hj_t : j ≤ t := by omega
    have hq_u : wd f u (eta f hsurj x y t) = k := by
      rw [wd_symm f hsurj]; have := hdist t i (by omega) hi; dsimp only [u, t] at this ⊢; omega
    have hq_v : wd f (eta f hsurj x y t) v = wd f u v - k := by
      rw [wd_symm f hsurj]; have := hdist j t hj_t (by omega); rw [huv]; dsimp only [v, t] at this ⊢; omega
    have h2d := wd_geod_two_delta f hsurj hδ u v p (eta f hsurj x y t) hp (by omega) (by omega)
    exact ⟨t, by omega, (drel_le_wd f hsurj a c _ _).trans h2d⟩

private lemma log_lemma {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (a c : G) {δ M : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (hadj : ∀ x y : G, drel f a c x y ≤ 1 → ∀ t ≤ wd f x y, drel f a c x (eta f hsurj x y t) ≤ M) :
    ∀ (k n : ℕ) (γ : ℕ → G), n ≤ 2 ^ k →
      (∀ i < n, drel f a c (γ i) (γ (i + 1)) ≤ 1) →
      ∀ t ≤ wd f (γ 0) (γ n),
        ∃ i ≤ n, drel f a c (eta f hsurj (γ 0) (γ n) t) (γ i) ≤ k * (6 * δ) + M := by
  intro k
  induction k with
  | zero =>
    intro n γ hn hstep t ht
    by_cases hn0 : n = 0
    · subst hn0
      rw [wd_self] at ht
      have ht0 : t = 0 := by omega
      subst ht0
      obtain ⟨h0, _, _⟩ := eta_props f hsurj (γ 0) (γ 0)
      exact ⟨0, le_rfl, by rw [h0, drel_self]; omega⟩
    · have hn1 : n = 1 := by simp at hn; omega
      subst hn1
      have h1 := hadj (γ 0) (γ 1) (hstep 0 Nat.zero_lt_one) t ht
      rw [drel_symm f hsurj] at h1
      exact ⟨0, Nat.zero_le 1, by simpa using h1⟩
  | succ k ih =>
    intro n γ hn hstep t ht
    let m : ℕ := n / 2
    have hm_le : m ≤ 2 ^ k := by rw [pow_succ, mul_two] at hn; omega
    have hnm_le : n - m ≤ 2 ^ k := by rw [pow_succ, mul_two] at hn; omega
    rcases eta_thin_triangle f hsurj a c hδ (γ 0) (γ n) (γ m) t ht with
      ⟨s, hs, hdist⟩ | ⟨s, hs, hdist⟩
    · obtain ⟨i, hi, hi_d⟩ := ih m γ hm_le (fun j hj => hstep j (by omega)) s hs
      have htri := drel_triangle f hsurj a c (eta f hsurj (γ 0) (γ n) t)
        (eta f hsurj (γ 0) (γ m) s) (γ i)
      refine ⟨i, by omega, ?_⟩
      have : (k + 1) * (6 * δ) = k * (6 * δ) + 6 * δ := by ring
      omega
    · obtain ⟨i, hi, hi_d⟩ := ih (n - m) (fun j => γ (m + j)) hnm_le
        (fun j hj => by
          have : m + (j + 1) = (m + j) + 1 := by omega
          rw [this]; exact hstep (m + j) (by omega))
        s (by rw [add_zero, Nat.add_sub_of_le (Nat.div_le_self n 2)]; exact hs)
      have hmn : m + (n - m) = n := Nat.add_sub_of_le (Nat.div_le_self n 2)
      rw [hmn, add_zero] at hi_d
      have htri := drel_triangle f hsurj a c (eta f hsurj (γ 0) (γ n) t)
        (eta f hsurj (γ m) (γ n) s) (γ (m + i))
      refine ⟨m + i, by omega, ?_⟩
      have : (k + 1) * (6 * δ) = k * (6 * δ) + 6 * δ := by ring
      omega

private lemma drel_geod_near_eta {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (a c : G) {δ M : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (hadj : ∀ x y : G, drel f a c x y ≤ 1 → ∀ t ≤ wd f x y, drel f a c x (eta f hsurj x y t) ≤ M) :
    ∃ R₀ : ℕ, ∀ (x y : G) (γ : ℕ → G) (n : ℕ),
      γ 0 = x → γ n = y →
      (∀ i j, i ≤ j → j ≤ n → drel f a c (γ i) (γ j) = j - i) →
      ∀ i ≤ n, ∃ t ≤ wd f x y, drel f a c (γ i) (eta f hsurj x y t) ≤ R₀ := by
  classical
  let D : ℕ := 6 * δ
  obtain ⟨K₀, hK₀⟩ := exists_forall_lin_le_two_pow (24 * D) (24 * D + 24 * M + 48 * D)
  let R₀ : ℕ := 3 * ((K₀ + 1) * D + M) + 2 * D
  refine ⟨R₀, fun x y γ n hγ0 hγn hgeod => ?_⟩
  let N : ℕ := wd f x y
  let distEta (z : G) : ℕ :=
    sInf {d : ℕ | ∃ t ≤ N, drel f a c z (eta f hsurj x y t) = d}
  have hdistEta_mem : ∀ z : G, ∃ t ≤ N, drel f a c z (eta f hsurj x y t) = distEta z := fun z =>
    Nat.sInf_mem (s := {d : ℕ | ∃ t ≤ N, drel f a c z (eta f hsurj x y t) = d})
      ⟨drel f a c z (eta f hsurj x y 0), 0, Nat.zero_le N, rfl⟩
  have hdistEta_le : ∀ (z : G) (t : ℕ), t ≤ N → distEta z ≤ drel f a c z (eta f hsurj x y t) :=
    fun z t ht => Nat.sInf_le ⟨t, ht, rfl⟩
  -- Pick `m ≤ n` maximizing `distEta (γ i)`
  have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_mem_eq_sup (Finset.range (n + 1)) hne
    (fun i => distEta (γ i))
  have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
  let R : ℕ := distEta (γ m)
  have hR_max : ∀ i ≤ n, distEta (γ i) ≤ R := fun i hi => by
    have h1 : distEta (γ i) ≤ (Finset.range (n + 1)).sup (fun j => distEta (γ j)) :=
      Finset.le_sup (f := fun j => distEta (γ j)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    omega
  suffices hR_le : R ≤ R₀ by
    intro i hi
    obtain ⟨t, ht, heq⟩ := hdistEta_mem (γ i)
    exact ⟨t, ht, by have := hR_max i hi; omega⟩
  by_cases hR0 : R = 0
  · omega
  -- Choose minimal `k` with `4 * R ≤ 2 ^ k`
  have hex_k : ∃ k : ℕ, 4 * R ≤ 2 ^ k := by
    obtain ⟨k, hk⟩ := exists_lin_le_two_pow 0 (4 * R)
    exact ⟨k, by simpa using hk⟩
  let k : ℕ := Nat.find hex_k
  have hk_ge : 4 * R ≤ 2 ^ k := Nat.find_spec hex_k
  have hk_min : ∀ k' < k, 2 ^ k' < 4 * R := fun k' hk' => lt_of_not_ge (Nat.find_min hex_k hk')
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this] at hk_ge
    simp at hk_ge; omega
  let L : ℕ := k * D + M
  let aIdx : ℕ := m - 2 * R
  let bIdx : ℕ := min n (m + 2 * R)
  have ha_le : aIdx ≤ m := Nat.sub_le m (2 * R)
  have hb_ge : m ≤ bIdx := le_min hm_le (Nat.le_add_right m (2 * R))
  have hb_le : bIdx ≤ n := min_le_left n (m + 2 * R)
  have hba_le : bIdx - aIdx ≤ 4 * R := by dsimp only [aIdx, bIdx]; omega
  -- Pick `tu, tv ≤ N` with `u = eta x y tu` near `γ aIdx` and `v = eta x y tv` near `γ bIdx`
  have hu_ex : ∃ tu ≤ N, drel f a c (γ aIdx) (eta f hsurj x y tu) ≤ R ∧
      (aIdx = 0 → tu = 0) := by
    by_cases ha0 : aIdx = 0
    · refine ⟨0, Nat.zero_le N, ?_, fun _ => rfl⟩
      obtain ⟨h0, _, _⟩ := eta_props f hsurj x y
      rw [ha0, hγ0, h0, drel_self]; exact Nat.zero_le R
    · obtain ⟨tu, htu, heq⟩ := hdistEta_mem (γ aIdx)
      exact ⟨tu, htu, by have := hR_max aIdx (by omega); omega, fun h => absurd h ha0⟩
  have hv_ex : ∃ tv ≤ N, drel f a c (γ bIdx) (eta f hsurj x y tv) ≤ R ∧
      (bIdx = n → tv = N) := by
    by_cases hbn : bIdx = n
    · refine ⟨N, le_rfl, ?_, fun _ => rfl⟩
      obtain ⟨_, hN, _⟩ := eta_props f hsurj x y
      rw [hbn, hγn, hN, drel_self]; exact Nat.zero_le R
    · obtain ⟨tv, htv, heq⟩ := hdistEta_mem (γ bIdx)
      exact ⟨tv, htv, by have := hR_max bIdx hb_le; omega, fun h => absurd h hbn⟩
  obtain ⟨tu, htu, hdu, hu0⟩ := hu_ex
  obtain ⟨tv, htv, hdv, hvn⟩ := hv_ex
  let u := eta f hsurj x y tu
  let v := eta f hsurj x y tv
  -- Step 1: find `p*` on `eta (γ aIdx) (γ bIdx)` with `drel (γ m) p* ≤ 2 * L`
  let T_ab : ℕ := wd f (γ aIdx) (γ bIdx)
  have hnear_ab : ∀ t ≤ T_ab, ∃ i, aIdx ≤ i ∧ i ≤ bIdx ∧
      drel f a c (eta f hsurj (γ aIdx) (γ bIdx) t) (γ i) ≤ L := by
    intro t ht
    obtain ⟨j, hj, hjd⟩ := log_lemma f hsurj a c hδ hadj k (bIdx - aIdx)
      (fun r => γ (aIdx + r)) (hba_le.trans hk_ge)
      (fun r hr => by
        have := hgeod (aIdx + r) (aIdx + (r + 1)) (by omega) (by omega)
        have heq : aIdx + (r + 1) - (aIdx + r) = 1 := by omega
        omega)
      t (by rw [add_zero, Nat.add_sub_of_le (by omega : aIdx ≤ bIdx)]; exact ht)
    have hba : aIdx + (bIdx - aIdx) = bIdx := Nat.add_sub_of_le (by omega)
    rw [hba, add_zero] at hjd
    exact ⟨aIdx + j, by omega, by omega, hjd⟩
  have hex_i : ∀ t : ℕ, ∃ i, (t ≤ T_ab → aIdx ≤ i ∧ i ≤ bIdx ∧
      drel f a c (eta f hsurj (γ aIdx) (γ bIdx) t) (γ i) ≤ L) ∧
      (t = 0 → i = aIdx) ∧ (t = T_ab → i = bIdx) := by
    intro t
    by_cases ht0 : t = 0
    · refine ⟨aIdx, fun _ => ⟨le_rfl, by omega, ?_⟩, fun _ => rfl, fun hT0 => ?_⟩
      · obtain ⟨h0, _, _⟩ := eta_props f hsurj (γ aIdx) (γ bIdx)
        rw [ht0, h0, drel_self]; exact Nat.zero_le L
      · have hT : wd f (γ aIdx) (γ bIdx) = 0 := by dsimp only [T_ab] at hT0; omega
        have heq_ab : drel f a c (γ aIdx) (γ bIdx) = 0 :=
          Nat.eq_zero_of_le_zero ((drel_le_wd f hsurj a c _ _).trans (by omega))
        have hge := hgeod aIdx bIdx (by omega) hb_le
        omega
    · by_cases htT : t = T_ab
      · refine ⟨bIdx, fun _ => ⟨by omega, le_rfl, ?_⟩, fun h => absurd h ht0, fun _ => rfl⟩
        obtain ⟨_, hN, _⟩ := eta_props f hsurj (γ aIdx) (γ bIdx)
        rw [htT, hN, drel_self]; exact Nat.zero_le L
      · by_cases hle : t ≤ T_ab
        · obtain ⟨i, h1, h2, h3⟩ := hnear_ab t hle
          exact ⟨i, fun _ => ⟨h1, h2, h3⟩, fun h => absurd h ht0, fun h => absurd h htT⟩
        · exact ⟨aIdx, fun h => absurd h hle, fun h => absurd h ht0, fun h => absurd h htT⟩
  choose iOf hiOf hiOf0 hiOfT using hex_i
  -- Discrete IVT on `t ∈ {0, ..., T_ab}`: take largest `t₀ ≤ T_ab` with `iOf t₀ ≤ m`
  let goodT : Finset ℕ := (Finset.range (T_ab + 1)).filter (fun t => iOf t ≤ m)
  have hgoodT_ne : goodT.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos T_ab), by rw [hiOf0 0 rfl]; exact ha_le⟩⟩
  let t₀ : ℕ := goodT.max' hgoodT_ne
  have ht₀_mem : t₀ ∈ goodT := Finset.max'_mem goodT hgoodT_ne
  have ht₀_le : t₀ ≤ T_ab := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht₀_mem).1)
  have hit₀_le : iOf t₀ ≤ m := (Finset.mem_filter.mp ht₀_mem).2
  have hpstar : ∃ tstar ≤ T_ab, drel f a c (γ m) (eta f hsurj (γ aIdx) (γ bIdx) tstar) ≤ 2 * L := by
    by_cases ht₀T : t₀ = T_ab
    · have him : iOf t₀ = m := by
        have := hiOfT t₀ ht₀T; omega
      have h3 := (hiOf t₀ ht₀_le).2.2
      rw [him, drel_symm f hsurj] at h3
      exact ⟨t₀, ht₀_le, by omega⟩
    · have ht1_le : t₀ + 1 ≤ T_ab := by omega
      have hit1_gt : m < iOf (t₀ + 1) := by
        by_contra hle
        push Not at hle
        have hmem1 : t₀ + 1 ∈ goodT := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht1_le), hle⟩
        have hlemax : t₀ + 1 ≤ t₀ := Finset.le_max' goodT (t₀ + 1) hmem1
        omega
      have ⟨ha0, hb0, hd0⟩ := hiOf t₀ ht₀_le
      have ⟨ha1, hb1, hd1⟩ := hiOf (t₀ + 1) ht1_le
      have hstep_eta : drel f a c (eta f hsurj (γ aIdx) (γ bIdx) t₀)
          (eta f hsurj (γ aIdx) (γ bIdx) (t₀ + 1)) ≤ 1 := by
        have hwd1 : wd f (eta f hsurj (γ aIdx) (γ bIdx) t₀)
            (eta f hsurj (γ aIdx) (γ bIdx) (t₀ + 1)) = 1 := by
          obtain ⟨_, _, hdist⟩ := eta_props f hsurj (γ aIdx) (γ bIdx)
          have := hdist t₀ (t₀ + 1) (Nat.le_succ t₀) ht1_le; omega
        exact (drel_le_wd f hsurj a c _ _).trans (by omega)
      have hdiff : iOf (t₀ + 1) - iOf t₀ ≤ 2 * L + 1 := by
        have hgd := hgeod (iOf t₀) (iOf (t₀ + 1)) (by omega) (by omega)
        have ht1 := drel_triangle f hsurj a c (γ (iOf t₀))
          (eta f hsurj (γ aIdx) (γ bIdx) t₀) (eta f hsurj (γ aIdx) (γ bIdx) (t₀ + 1))
        have ht2 := drel_triangle f hsurj a c (γ (iOf t₀))
          (eta f hsurj (γ aIdx) (γ bIdx) (t₀ + 1)) (γ (iOf (t₀ + 1)))
        have hs0 := drel_symm f hsurj a c (γ (iOf t₀)) (eta f hsurj (γ aIdx) (γ bIdx) t₀)
        omega
      rcases le_or_gt (m - iOf t₀) L with hleft | hright
      · refine ⟨t₀, ht₀_le, ?_⟩
        have hgd := hgeod (iOf t₀) m hit₀_le hm_le
        have htri := drel_triangle f hsurj a c (γ m) (γ (iOf t₀))
          (eta f hsurj (γ aIdx) (γ bIdx) t₀)
        have hs1 := drel_symm f hsurj a c (γ m) (γ (iOf t₀))
        have hs2 := drel_symm f hsurj a c (γ (iOf t₀)) (eta f hsurj (γ aIdx) (γ bIdx) t₀)
        omega
      · refine ⟨t₀ + 1, ht1_le, ?_⟩
        have hgd := hgeod m (iOf (t₀ + 1)) (by omega) (by omega)
        have htri := drel_triangle f hsurj a c (γ m) (γ (iOf (t₀ + 1)))
          (eta f hsurj (γ aIdx) (γ bIdx) (t₀ + 1))
        have hs2 := drel_symm f hsurj a c (γ (iOf (t₀ + 1)))
          (eta f hsurj (γ aIdx) (γ bIdx) (t₀ + 1))
        omega
  obtain ⟨tstar, htstar, hpstar_d⟩ := hpstar
  let pstar := eta f hsurj (γ aIdx) (γ bIdx) tstar
  -- Step 2: lower bound `drel (γ m) pstar ≥ R - L - 2 * D`
  have hlower_au : ∀ s ≤ wd f (γ aIdx) u, R ≤ drel f a c (γ m) (eta f hsurj (γ aIdx) u s) + L := by
    intro s hs
    have hdu' : drel f a c (γ aIdx) u ≤ R := hdu
    obtain ⟨σ, hσ0, hσN, hσg⟩ := drel_geod_exists f hsurj a c (γ aIdx) u
    obtain ⟨j, hj, hjd⟩ := log_lemma f hsurj a c hδ hadj k (drel f a c (γ aIdx) u) σ
      (by omega)
      (fun r hr => by have := hσg r (r + 1) (Nat.le_succ r) (by omega); omega)
      s (by rw [hσ0, hσN]; exact hs)
    rw [hσ0, hσN] at hjd
    have hσ_far : R ≤ drel f a c (γ m) (σ j) := by
      by_cases ha0 : aIdx = 0
      · have htu0 : tu = 0 := hu0 ha0
        have hu_eq : u = γ aIdx := by
          obtain ⟨h0, _, _⟩ := eta_props f hsurj x y
          simp only [u, htu0, h0, ha0, hγ0]
        have hd0 : drel f a c (γ aIdx) u = 0 := by rw [hu_eq, drel_self]
        have hj0 : j = 0 := by omega
        rw [hj0, hσ0, ← hu_eq]
        exact hdistEta_le (γ m) tu htu
      · have h2R : 2 * R ≤ m := by dsimp only [aIdx] at ha0; omega
        have ha_eq : aIdx = m - 2 * R := rfl
        have hgd := hgeod aIdx m ha_le hm_le
        have hσj : drel f a c (γ aIdx) (σ j) ≤ R := by
          have := hσg 0 j (Nat.zero_le j) hj
          rw [hσ0] at this; omega
        have htri := drel_triangle f hsurj a c (γ aIdx) (σ j) (γ m)
        have hs1 := drel_symm f hsurj a c (σ j) (γ m)
        omega
    have htri := drel_triangle f hsurj a c (γ m) (eta f hsurj (γ aIdx) u s) (σ j)
    dsimp only [L, D]
    omega
  have hlower_vb : ∀ s ≤ wd f v (γ bIdx), R ≤ drel f a c (γ m) (eta f hsurj v (γ bIdx) s) + L := by
    intro s hs
    obtain ⟨σ, hσ0, hσN, hσg⟩ := drel_geod_exists f hsurj a c v (γ bIdx)
    have hdv' : drel f a c v (γ bIdx) ≤ R := by rw [drel_symm f hsurj]; exact hdv
    obtain ⟨j, hj, hjd⟩ := log_lemma f hsurj a c hδ hadj k (drel f a c v (γ bIdx)) σ
      (by omega)
      (fun r hr => by have := hσg r (r + 1) (Nat.le_succ r) (by omega); omega)
      s (by rw [hσ0, hσN]; exact hs)
    rw [hσ0, hσN] at hjd
    have hσ_far : R ≤ drel f a c (γ m) (σ j) := by
      by_cases hbn : bIdx = n
      · have htvN : tv = N := hvn hbn
        have hv_eq : v = γ bIdx := by
          obtain ⟨_, hN, _⟩ := eta_props f hsurj x y
          dsimp only [v]
          rw [htvN, hbn, hγn]
          exact hN
        have hd0 : drel f a c v (γ bIdx) = 0 := by rw [hv_eq, drel_self]
        have hj0 : j = 0 := by omega
        rw [hj0, hσ0]
        exact hdistEta_le (γ m) tv htv
      · have hb_eq : bIdx = m + 2 * R := by dsimp only [bIdx] at hbn ⊢; omega
        have hgd := hgeod m bIdx hb_ge hb_le
        have hσj : drel f a c (σ j) (γ bIdx) ≤ R := by
          have := hσg j (drel f a c v (γ bIdx)) hj le_rfl
          rw [hσN] at this; omega
        have htri := drel_triangle f hsurj a c (γ m) (σ j) (γ bIdx)
        omega
    have htri := drel_triangle f hsurj a c (γ m) (eta f hsurj v (γ bIdx) s) (σ j)
    dsimp only [L, D]
    omega
  have hlower_uv : ∀ s ≤ wd f u v, R ≤ drel f a c (γ m) (eta f hsurj u v s) + 2 * δ := by
    intro s hs
    obtain ⟨t, ht, hsub⟩ := eta_subpath f hsurj a c hδ x y tu tv htu htv s hs
    have hsub' : drel f a c (eta f hsurj u v s) (eta f hsurj x y t) ≤ 2 * δ := hsub
    have h1 := hdistEta_le (γ m) t ht
    have htri := drel_triangle f hsurj a c (γ m) (eta f hsurj u v s) (eta f hsurj x y t)
    omega
  -- Apply thin triangles twice on `(γ aIdx, γ bIdx, u)` and `(u, γ bIdx, v)`
  have hD_le_L : 6 * δ ≤ L := by dsimp only [L, D]; nlinarith [hk_pos]
  have hR_bound : R ≤ 3 * L + 2 * D := by
    rcases eta_thin_triangle f hsurj a c hδ (γ aIdx) (γ bIdx) u tstar htstar with
      ⟨s, hs, hds⟩ | ⟨s, hs, hds⟩
    · have h1 := hlower_au s hs
      have htri := drel_triangle f hsurj a c (γ m) pstar (eta f hsurj (γ aIdx) u s)
      dsimp only [pstar, D] at htri ⊢
      omega
    · rcases eta_thin_triangle f hsurj a c hδ u (γ bIdx) v s hs with
        ⟨s', hs', hds'⟩ | ⟨s', hs', hds'⟩
      · have h1 := hlower_uv s' hs'
        have ht1 := drel_triangle f hsurj a c (γ m) pstar (eta f hsurj u (γ bIdx) s)
        have ht2 := drel_triangle f hsurj a c (γ m) (eta f hsurj u (γ bIdx) s) (eta f hsurj u v s')
        dsimp only [pstar, D] at ht1 ⊢
        omega
      · have h1 := hlower_vb s' hs'
        have ht1 := drel_triangle f hsurj a c (γ m) pstar (eta f hsurj u (γ bIdx) s)
        have ht2 := drel_triangle f hsurj a c (γ m) (eta f hsurj u (γ bIdx) s)
          (eta f hsurj v (γ bIdx) s')
        dsimp only [pstar, D] at ht1 ⊢
        omega
  -- Conclude `k ≤ K₀ + 1`, hence `R ≤ R₀`
  have hk_le : k ≤ K₀ + 1 := by
    by_contra hgt
    push Not at hgt
    have hk1_ge : K₀ ≤ k - 1 := by omega
    have hpow := hK₀ (k - 1) hk1_ge
    have hlt := hk_min (k - 1) (by omega)
    have hlin_k : 4 * (3 * (k * D + M) + 2 * D) ≤ 24 * D * (k - 1) + (24 * D + 24 * M + 48 * D) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq]
      nlinarith
    omega
  have : L ≤ (K₀ + 1) * D + M := Nat.add_le_add_right (Nat.mul_le_mul_right D hk_le) M
  dsimp only [R₀]
  omega

private lemma eta_near_drel_geod {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (a c : G) {δ M R₀ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (hadj : ∀ x y : G, drel f a c x y ≤ 1 → ∀ t ≤ wd f x y, drel f a c x (eta f hsurj x y t) ≤ M)
    (hgeod_near : ∀ (x y : G) (γ : ℕ → G) (n : ℕ),
      γ 0 = x → γ n = y →
      (∀ i j, i ≤ j → j ≤ n → drel f a c (γ i) (γ j) = j - i) →
      ∀ i ≤ n, ∃ t ≤ wd f x y, drel f a c (γ i) (eta f hsurj x y t) ≤ R₀) :
    ∃ R₁ : ℕ, ∀ (x y : G) (γ : ℕ → G) (n : ℕ),
      γ 0 = x → γ n = y →
      (∀ i j, i ≤ j → j ≤ n → drel f a c (γ i) (γ j) = j - i) →
      ∀ t ≤ wd f x y, ∃ i ≤ n, drel f a c (eta f hsurj x y t) (γ i) ≤ R₁ := by
  classical
  obtain ⟨k₁, hk₁⟩ := exists_lin_le_two_pow 0 (2 * R₀ + 1)
  have hk₁' : 2 * R₀ + 1 ≤ 2 ^ k₁ := by simpa using hk₁
  let R₁ : ℕ := 2 * δ + k₁ * (6 * δ) + M + 3 * R₀ + 1
  refine ⟨R₁, fun x y γ n hγ0 hγn hgeod t ht => ?_⟩
  let N : ℕ := wd f x y
  obtain ⟨h0, hN, hdist⟩ := eta_props f hsurj x y
  have hex_t : ∀ i : ℕ, ∃ ti, (i ≤ n → ti ≤ N ∧ drel f a c (γ i) (eta f hsurj x y ti) ≤ R₀) ∧
      (i = 0 → ti = 0) ∧ (i = n → ti = N) := by
    intro i
    by_cases hi0 : i = 0
    · refine ⟨0, fun _ => ⟨Nat.zero_le N, ?_⟩, fun _ => rfl, fun hn0 => ?_⟩
      · rw [hi0, hγ0, h0, drel_self]; exact Nat.zero_le R₀
      · have hxy : x = y := by rw [← hγ0, ← hγn, ← hi0, hn0]
        subst hxy; simp [N, wd_self]
    · by_cases hin : i = n
      · refine ⟨N, fun _ => ⟨le_rfl, ?_⟩, fun h => absurd h hi0, fun _ => rfl⟩
        rw [hin, hγn, hN, drel_self]; exact Nat.zero_le R₀
      · by_cases hle : i ≤ n
        · obtain ⟨ti, hti, hd⟩ := hgeod_near x y γ n hγ0 hγn hgeod i hle
          exact ⟨ti, fun _ => ⟨hti, hd⟩, fun h => absurd h hi0, fun h => absurd h hin⟩
        · exact ⟨0, fun h => absurd h hle, fun h => absurd h hi0, fun h => absurd h hin⟩
  choose tOf htOf htOf0 htOfn using hex_t
  let goodI : Finset ℕ := (Finset.range (n + 1)).filter (fun i => tOf i ≤ t)
  have hgoodI_ne : goodI.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos n), by rw [htOf0 0 rfl]; exact Nat.zero_le t⟩⟩
  let i₀ : ℕ := goodI.max' hgoodI_ne
  have hi₀_mem : i₀ ∈ goodI := Finset.max'_mem goodI hgoodI_ne
  have hi₀_le : i₀ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₀_mem).1)
  have hti₀_le : tOf i₀ ≤ t := (Finset.mem_filter.mp hi₀_mem).2
  by_cases hi₀n : i₀ = n
  · have ht_eq : t = N := by have := htOfn i₀ hi₀n; omega
    exact ⟨n, le_rfl, by rw [ht_eq, hN, hγn, drel_self]; exact Nat.zero_le R₁⟩
  · have hi1_le : i₀ + 1 ≤ n := by omega
    have hti1_gt : t < tOf (i₀ + 1) := by
      by_contra hle
      push Not at hle
      have hmem1 : i₀ + 1 ∈ goodI := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi1_le), hle⟩
      have hlemax := Finset.le_max' goodI (i₀ + 1) hmem1
      omega
    have ⟨hti0_N, hd0⟩ := htOf i₀ hi₀_le
    have ⟨hti1_N, hd1⟩ := htOf (i₀ + 1) hi1_le
    let u := eta f hsurj x y (tOf i₀)
    let v := eta f hsurj x y (tOf (i₀ + 1))
    let p := eta f hsurj x y t
    have huv_wd : wd f u v = tOf (i₀ + 1) - tOf i₀ := hdist (tOf i₀) (tOf (i₀ + 1)) (by omega) hti1_N
    have hup_wd : wd f u p = t - tOf i₀ := hdist (tOf i₀) t hti₀_le ht
    have hpv_wd : wd f p v = tOf (i₀ + 1) - t := hdist t (tOf (i₀ + 1)) (by omega) hti1_N
    let k : ℕ := t - tOf i₀
    have hk_le : k ≤ wd f u v := by omega
    let q := eta f hsurj u v k
    obtain ⟨hq0, hqN, hqdist⟩ := eta_props f hsurj u v
    have hq_geod : wd f u q + wd f q v = wd f u v := by
      have h1 := hqdist 0 k (Nat.zero_le k) hk_le
      have h2 := hqdist k (wd f u v) hk_le le_rfl
      rw [hq0] at h1; rw [hqN] at h2; dsimp only [q]; omega
    have huq_eq : wd f u q = k := by
      have h1 := hqdist 0 k (Nat.zero_le k) hk_le; rw [hq0] at h1; dsimp only [q]; omega
    have hpq_2d : wd f p q ≤ 2 * δ :=
      wd_geod_two_delta f hsurj hδ u v p q (by omega) hq_geod (by omega)
    have hduv : drel f a c u v ≤ 2 * R₀ + 1 := by
      have hstep := hgeod i₀ (i₀ + 1) (Nat.le_succ i₀) hi1_le
      have ht1 := drel_triangle f hsurj a c u (γ i₀) (γ (i₀ + 1))
      have ht2 := drel_triangle f hsurj a c u (γ (i₀ + 1)) v
      have hs0 := drel_symm f hsurj a c u (γ i₀)
      dsimp only [u, v] at ht1 ht2 hs0 ⊢
      omega
    obtain ⟨σ, hσ0, hσN, hσg⟩ := drel_geod_exists f hsurj a c u v
    obtain ⟨j, hj, hjd⟩ := log_lemma f hsurj a c hδ hadj k₁ (drel f a c u v) σ
      (hduv.trans hk₁')
      (fun r hr => by have := hσg r (r + 1) (Nat.le_succ r) (by omega); omega)
      k (by rw [hσ0, hσN]; exact hk_le)
    rw [hσ0, hσN] at hjd
    have hσ_u : drel f a c (σ j) u ≤ 2 * R₀ + 1 := by
      rw [drel_symm f hsurj]
      have := hσg 0 j (Nat.zero_le j) hj
      rw [hσ0] at this; omega
    have hpq_rel : drel f a c p q ≤ 2 * δ := (drel_le_wd f hsurj a c p q).trans hpq_2d
    have ht1 := drel_triangle f hsurj a c p q (σ j)
    have ht2 := drel_triangle f hsurj a c p (σ j) u
    have ht3 := drel_triangle f hsurj a c p u (γ i₀)
    have hs0 := drel_symm f hsurj a c u (γ i₀)
    have hjd' : drel f a c q (σ j) ≤ k₁ * (6 * δ) + M := hjd
    have hd0' : drel f a c (γ i₀) u ≤ R₀ := hd0
    refine ⟨i₀, hi₀_le, ?_⟩
    change drel f a c p (γ i₀) ≤ R₁
    dsimp only [R₁]
    omega

private lemma drel_four_point {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (a c : G) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    (ha : a ≠ 1) (hc : c ≠ 1) :
    ∃ δ_rel : ℕ, ∀ x y z w : G,
      drel f a c x y + drel f a c z w ≤
        max (drel f a c x z + drel f a c y w) (drel f a c x w + drel f a c y z) + 2 * δ_rel := by
  classical
  obtain ⟨K_a, hQa⟩ := cyclic_qc1 f hsurj hδ hTF ha
  obtain ⟨K_c, hQc⟩ := cyclic_qc1 f hsurj hδ hTF hc
  let M : ℕ := 1 + max K_a K_c
  have hadj : ∀ x y : G, drel f a c x y ≤ 1 →
      ∀ t ≤ wd f x y, drel f a c x (eta f hsurj x y t) ≤ M :=
    fun x y hxy t ht => eta_adj_bound f hsurj a c hQa hQc x y hxy t ht
  obtain ⟨R₀, hR₀⟩ := drel_geod_near_eta f hsurj a c hδ hadj
  obtain ⟨R₁, hR₁⟩ := eta_near_drel_geod f hsurj a c hδ hadj hR₀
  let Δ : ℕ := R₀ + 6 * δ + R₁
  have hthin : ∀ (x y z : G) (γxy γxz γyz : ℕ → G),
      γxy 0 = x → γxy (drel f a c x y) = y →
      (∀ i j, i ≤ j → j ≤ drel f a c x y → drel f a c (γxy i) (γxy j) = j - i) →
      γxz 0 = x → γxz (drel f a c x z) = z →
      (∀ i j, i ≤ j → j ≤ drel f a c x z → drel f a c (γxz i) (γxz j) = j - i) →
      γyz 0 = z → γyz (drel f a c z y) = y →
      (∀ i j, i ≤ j → j ≤ drel f a c z y → drel f a c (γyz i) (γyz j) = j - i) →
      ∀ i ≤ drel f a c x y,
        (∃ j ≤ drel f a c x z, drel f a c (γxy i) (γxz j) ≤ Δ) ∨
        (∃ j ≤ drel f a c z y, drel f a c (γxy i) (γyz j) ≤ Δ) := by
    intro x y z γxy γxz γyz hxy0 hxyN hxyg hxz0 hxzN hxzg hyz0 hyzN hyzg i hi
    obtain ⟨t, ht, hdt⟩ := hR₀ x y γxy (drel f a c x y) hxy0 hxyN hxyg i hi
    rcases eta_thin_triangle f hsurj a c hδ x y z t ht with ⟨s, hs, hds⟩ | ⟨s, hs, hds⟩
    · obtain ⟨j, hj, hdj⟩ := hR₁ x z γxz (drel f a c x z) hxz0 hxzN hxzg s hs
      have ht1 := drel_triangle f hsurj a c (γxy i) (eta f hsurj x y t) (eta f hsurj x z s)
      have ht2 := drel_triangle f hsurj a c (γxy i) (eta f hsurj x z s) (γxz j)
      exact Or.inl ⟨j, hj, by dsimp only [Δ]; omega⟩
    · obtain ⟨j, hj, hdj⟩ := hR₁ z y γyz (drel f a c z y) hyz0 hyzN hyzg s hs
      have ht1 := drel_triangle f hsurj a c (γxy i) (eta f hsurj x y t) (eta f hsurj z y s)
      have ht2 := drel_triangle f hsurj a c (γxy i) (eta f hsurj z y s) (γyz j)
      exact Or.inr ⟨j, hj, by dsimp only [Δ]; omega⟩
  refine ⟨2 * Δ + 1, fun x y z w => ?_⟩
  obtain ⟨γxy, hxy0, hxyN, hxyg⟩ := drel_geod_exists f hsurj a c x y
  obtain ⟨γxz, hxz0, hxzN, hxzg⟩ := drel_geod_exists f hsurj a c x z
  obtain ⟨γzy, hzy0, hzyN, hzyg⟩ := drel_geod_exists f hsurj a c z y
  obtain ⟨γxw, hxw0, hxwN, hxwg⟩ := drel_geod_exists f hsurj a c x w
  obtain ⟨γwy, hwy0, hwyN, hwyg⟩ := drel_geod_exists f hsurj a c w y
  let n := drel f a c x y
  let isRed (i : ℕ) : Prop := ∃ j ≤ drel f a c x z, drel f a c (γxy i) (γxz j) ≤ Δ
  let redSet : Finset ℕ := (Finset.range (n + 1)).filter isRed
  have hred_ne : redSet.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos n),
      0, Nat.zero_le _, by rw [hxy0, hxz0, drel_self]; exact Nat.zero_le Δ⟩⟩
  let m : ℕ := redSet.max' hred_ne
  have hm_mem : m ∈ redSet := Finset.max'_mem redSet hred_ne
  have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
  obtain ⟨j₁, hj₁, hq₁⟩ := (Finset.mem_filter.mp hm_mem).2
  have hq₂_ex : ∃ j₂ ≤ drel f a c z y, drel f a c (γxy m) (γzy j₂) ≤ Δ + 1 := by
    by_cases hmn : m = n
    · exact ⟨drel f a c z y, le_rfl, by rw [hmn, hxyN, hzyN, drel_self]; omega⟩
    · have hm1_le : m + 1 ≤ n := by omega
      have hnotRed : ¬ isRed (m + 1) := by
        intro hred
        have hmem1 : m + 1 ∈ redSet := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm1_le), hred⟩
        have := Finset.le_max' redSet (m + 1) hmem1
        omega
      rcases hthin x y z γxy γxz γzy hxy0 hxyN hxyg hxz0 hxzN hxzg hzy0 hzyN hzyg (m + 1) hm1_le with
        hr | hb
      · exact absurd hr hnotRed
      · obtain ⟨j₂, hj₂, hdj₂⟩ := hb
        have hstep := hxyg m (m + 1) (Nat.le_succ m) hm1_le
        have htri := drel_triangle f hsurj a c (γxy m) (γxy (m + 1)) (γzy j₂)
        exact ⟨j₂, hj₂, by omega⟩
  obtain ⟨j₂, hj₂, hq₂⟩ := hq₂_ex
  let p := γxy m
  let q₁ := γxz j₁
  let q₂ := γzy j₂
  have hxp : drel f a c x p + drel f a c p y = drel f a c x y := by
    have h1 := hxyg 0 m (Nat.zero_le m) hm_le
    have h2 := hxyg m n hm_le le_rfl
    rw [hxy0] at h1; rw [hxyN] at h2; dsimp only [p, n] at h1 h2 ⊢; omega
  have hxq₁ : drel f a c x q₁ + drel f a c q₁ z = drel f a c x z := by
    have h1 := hxzg 0 j₁ (Nat.zero_le j₁) hj₁
    have h2 := hxzg j₁ (drel f a c x z) hj₁ le_rfl
    rw [hxz0] at h1; rw [hxzN] at h2; dsimp only [q₁] at h1 h2 ⊢; omega
  have hzq₂ : drel f a c z q₂ + drel f a c q₂ y = drel f a c z y := by
    have h1 := hzyg 0 j₂ (Nat.zero_le j₂) hj₂
    have h2 := hzyg j₂ (drel f a c z y) hj₂ le_rfl
    rw [hzy0] at h1; rw [hzyN] at h2; dsimp only [q₂] at h1 h2 ⊢; omega
  rcases hthin x y w γxy γxw γwy hxy0 hxyN hxyg hxw0 hxwN hxwg hwy0 hwyN hwyg m hm_le with
    ⟨r, hr, hpr⟩ | ⟨r, hr, hpr⟩
  · let pt := γxw r
    have hxr : drel f a c x pt + drel f a c pt w = drel f a c x w := by
      have h1 := hxwg 0 r (Nat.zero_le r) hr
      have h2 := hxwg r (drel f a c x w) hr le_rfl
      rw [hxw0] at h1; rw [hxwN] at h2; dsimp only [pt] at h1 h2 ⊢; omega
    have hq₂' : drel f a c p q₂ ≤ Δ + 1 := hq₂
    have hpr' : drel f a c p pt ≤ Δ := hpr
    have h1 := drel_triangle f hsurj a c x pt p
    have h2 := drel_triangle f hsurj a c p q₂ y
    have h3 := drel_triangle f hsurj a c z q₂ p
    have h4 := drel_triangle f hsurj a c z p pt
    have h5 := drel_triangle f hsurj a c z pt w
    have hs1 := drel_symm f hsurj a c p pt
    have hs2 := drel_symm f hsurj a c q₂ p
    have hs3 := drel_symm f hsurj a c z y
    have hle_max : drel f a c x w + drel f a c y z ≤
        max (drel f a c x z + drel f a c y w) (drel f a c x w + drel f a c y z) := le_max_right _ _
    omega
  · let pt := γwy r
    have hwr : drel f a c w pt + drel f a c pt y = drel f a c w y := by
      have h1 := hwyg 0 r (Nat.zero_le r) hr
      have h2 := hwyg r (drel f a c w y) hr le_rfl
      rw [hwy0] at h1; rw [hwyN] at h2; dsimp only [pt] at h1 h2 ⊢; omega
    have hq₁' : drel f a c p q₁ ≤ Δ := hq₁
    have hpr' : drel f a c p pt ≤ Δ := hpr
    have h1 := drel_triangle f hsurj a c x q₁ p
    have h2 := drel_triangle f hsurj a c p pt y
    have h3 := drel_triangle f hsurj a c z q₁ p
    have h4 := drel_triangle f hsurj a c z p pt
    have h5 := drel_triangle f hsurj a c z pt w
    have hs1 := drel_symm f hsurj a c q₁ p
    have hs2 := drel_symm f hsurj a c w pt
    have hs3 := drel_symm f hsurj a c w y
    have hs4 := drel_symm f hsurj a c z q₁
    have hle_max : drel f a c x z + drel f a c y w ≤
        max (drel f a c x z + drel f a c y w) (drel f a c x w + drel f a c y z) := le_max_left _ _
    omega

/- Part 4: Dehn shortcut induction in the relative Cayley graph -/

private def IsRelProd {W : Type} [Group W] (R : Set W) (w : W) (k : ℕ) : Prop :=
  ∃ L : List (W × W), L.length ≤ k ∧ (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧
    w = (L.map fun (u, r) => u * r * u⁻¹).prod

private lemma IsRelProd.one {W : Type} [Group W] (R : Set W) : IsRelProd R 1 0 :=
  ⟨[], le_rfl, fun _ h => absurd h (List.not_mem_nil), by simp⟩

private lemma IsRelProd.mono {W : Type} [Group W] {R : Set W} {w : W} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : IsRelProd R w k₁) : IsRelProd R w k₂ := by
  obtain ⟨L, hl, hm, hp⟩ := h
  exact ⟨L, hl.trans hk, hm, hp⟩

private lemma IsRelProd.single {W : Type} [Group W] {R : Set W} {r : W} (hr : r ∈ R) :
    IsRelProd R r 1 :=
  ⟨[(1, r)], le_rfl, fun q hq => by simp at hq; subst hq; exact Or.inl hr, by simp⟩

private lemma IsRelProd.mul {W : Type} [Group W] {R : Set W} {w₁ w₂ : W} {k₁ k₂ : ℕ}
    (h₁ : IsRelProd R w₁ k₁) (h₂ : IsRelProd R w₂ k₂) : IsRelProd R (w₁ * w₂) (k₁ + k₂) := by
  obtain ⟨L₁, hl₁, hm₁, hp₁⟩ := h₁
  obtain ⟨L₂, hl₂, hm₂, hp₂⟩ := h₂
  refine ⟨L₁ ++ L₂, by simp; omega, ?_, by simp [hp₁, hp₂]⟩
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact hm₁ q hq
  · exact hm₂ q hq

private lemma list_prod_conj_rel {W : Type} [Group W] (g : W) (L : List (W × W)) :
    g * (L.map fun (u, r) => u * r * u⁻¹).prod * g⁻¹ =
      ((L.map fun (u, r) => (g * u, r)).map fun (u, r) => u * r * u⁻¹).prod := by
  induction L with
  | nil => simp
  | cons q L ih =>
    rcases q with ⟨u, r⟩
    simp only [List.map_cons, List.prod_cons]
    calc
      g * (u * r * u⁻¹ * (L.map fun (u, r) => u * r * u⁻¹).prod) * g⁻¹
        = (g * u * r * (g * u)⁻¹) * (g * (L.map fun (u, r) => u * r * u⁻¹).prod * g⁻¹) := by group
      _ = _ := by rw [ih]

private lemma IsRelProd.conj {W : Type} [Group W] {R : Set W} (g : W) {w : W} {k : ℕ}
    (h : IsRelProd R w k) : IsRelProd R (g * w * g⁻¹) k := by
  obtain ⟨L, hl, hm, hp⟩ := h
  refine ⟨L.map fun (u, r) => (g * u, r), by simpa using hl, ?_, by rw [hp, list_prod_conj_rel]⟩
  intro q hq
  obtain ⟨⟨u, r⟩, hqr, rfl⟩ := List.mem_map.mp hq
  exact hm (u, r) hqr

private lemma list_prod_inv_rel {W : Type} [Group W] (L : List (W × W)) :
    ((L.map fun (u, r) => u * r * u⁻¹).prod)⁻¹ =
      ((L.reverse.map fun (u, r) => (u, r⁻¹)).map fun (u, r) => u * r * u⁻¹).prod := by
  induction L with
  | nil => simp
  | cons q L ih =>
    rcases q with ⟨u, r⟩
    simp only [List.map_cons, List.prod_cons, mul_inv_rev, List.reverse_cons,
      List.map_append, List.map_nil, List.prod_append, List.prod_nil, mul_one] at ih ⊢
    rw [ih]
    congr 1
    group

private lemma IsRelProd.inv {W : Type} [Group W] {R : Set W} {w : W} {k : ℕ}
    (h : IsRelProd R w k) : IsRelProd R w⁻¹ k := by
  obtain ⟨L, hl, hm, hp⟩ := h
  refine ⟨L.reverse.map fun (u, r) => (u, r⁻¹), by simpa using hl, ?_, by rw [hp, list_prod_inv_rel]⟩
  intro q hq
  obtain ⟨⟨u, r⟩, hqr, rfl⟩ := List.mem_map.mp hq
  have hmem := hm (u, r) (List.mem_reverse.mp hqr)
  rcases hmem with hr | hr
  · exact Or.inr (by simpa using hr)
  · exact Or.inl hr

private lemma IsRelProd.expand {W : Type} [Group W] {R₁ R₂ : Set W} {C₀ : ℕ}
    (hR : ∀ r ∈ R₁, IsRelProd R₂ r C₀) {w : W} {k : ℕ}
    (h : IsRelProd R₁ w k) : IsRelProd R₂ w (C₀ * k) := by
  obtain ⟨L, hl, hm, hp⟩ := h
  suffices hL : ∀ M : List (W × W), (∀ q ∈ M, q.2 ∈ R₁ ∨ q.2⁻¹ ∈ R₁) →
      IsRelProd R₂ (M.map fun (u, r) => u * r * u⁻¹).prod (C₀ * M.length) by
    rw [hp]
    exact (hL L hm).mono (Nat.mul_le_mul_left C₀ hl)
  intro M
  induction M with
  | nil => intro _; simp; exact IsRelProd.one R₂
  | cons q M ih =>
    intro hM
    rcases q with ⟨u, r⟩
    have hq : IsRelProd R₂ r C₀ := by
      rcases hM (u, r) (List.mem_cons_self ..) with hr | hr
      · exact hR r hr
      · simpa using (hR r⁻¹ hr).inv
    have hrest := ih (fun x hx => hM x (List.mem_cons_of_mem _ hx))
    have hmul := (hq.conj u).mul hrest
    simpa [Nat.mul_succ, add_comm] using hmul

private lemma IsRelProd.rotate {G : Type} [Group G] {a c : G} {R : Set (WProd G a c)}
    (l₁ l₂ : List (Alpha G a c)) {k : ℕ}
    (h : IsRelProd R (evalW a c (l₂ ++ l₁)) k) :
    IsRelProd R (evalW a c (l₁ ++ l₂)) k := by
  have heq : evalW a c (l₁ ++ l₂) =
      evalW a c l₁ * evalW a c (l₂ ++ l₁) * (evalW a c l₁)⁻¹ := by
    simp only [evalW_append]; group
  rw [heq]
  exact h.conj (evalW a c l₁)

private def RShort {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (a c : G) (L₀ : ℕ) :
    Set (WProd G a c) :=
  { w | ∃ l : List (Alpha G a c), l.length ≤ L₀ ∧ pW f a c (evalW a c l) = 1 ∧ w = evalW a c l }

private lemma dehn_reduce {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) (a c : G) {δ_rel : ℕ}
    (hδ : ∀ x y z w : G,
      drel f a c x y + drel f a c z w ≤
        max (drel f a c x z + drel f a c y w) (drel f a c x w + drel f a c y z) + 2 * δ_rel) :
    ∀ (n : ℕ) (l : List (Alpha G a c)), l.length = n → pW f a c (evalW a c l) = 1 →
      IsRelProd (RShort f a c (8 * δ_rel + 3)) (evalW a c l) n := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hlen hp1
    by_cases hn0 : n = 0
    · subst hn0
      have hnil : l = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simpa [evalW] using IsRelProd.one (RShort f a c (8 * δ_rel + 3))
    by_cases hsmall : n ≤ 4 * δ_rel + 2
    · have hmem : evalW a c l ∈ RShort f a c (8 * δ_rel + 3) :=
        ⟨l, by omega, hp1, rfl⟩
      exact (IsRelProd.single hmem).mono (by omega)
    -- `n > 4 * δ_rel + 2`
    let k : ℕ := 2 * δ_rel + 1
    let v (i : ℕ) : G := pW f a c (evalW a c (l.take i))
    have hne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_mem_eq_sup (Finset.range n) hne
      (fun i => drel f a c 1 (v i))
    have hm_lt : m < n := Finset.mem_range.mp hm_mem
    let M : ℕ := drel f a c 1 (v m)
    have hM_max : ∀ i < n, drel f a c 1 (v i) ≤ M := fun i hi => by
      have h1 : drel f a c 1 (v i) ≤ (Finset.range n).sup (fun j => drel f a c 1 (v j)) :=
        Finset.le_sup (f := fun j => drel f a c 1 (v j)) (Finset.mem_range.mpr hi)
      omega
    let shift : ℕ := (m + n - k) % n
    have hshift_lt : shift < n := Nat.mod_lt _ (by omega)
    let l₁ := l.take shift
    let l₂ := l.drop shift
    let l' := l₂ ++ l₁
    have hl_eq : l = l₁ ++ l₂ := (List.take_append_drop shift l).symm
    have hl₁_len : l₁.length = shift := List.length_take_of_le (by omega)
    have hl₂_len : l₂.length = n - shift := by simp [l₂, hlen]
    have hl'_len : l'.length = n := by simp [l', hl₁_len, hl₂_len]; omega
    have hpl' : pW f a c (evalW a c l') = 1 := by
      have h1 : pW f a c (evalW a c l₁) * pW f a c (evalW a c l₂) = 1 := by
        rw [← map_mul, ← evalW_append, ← hl_eq, hp1]
      have h2 : pW f a c (evalW a c l₂) * pW f a c (evalW a c l₁) = 1 :=
        mul_eq_one_iff_inv_eq.mpr (mul_eq_one_iff_eq_inv.mp h1).symm
      simpa [l', evalW_append, map_mul] using h2
    rw [hl_eq]
    apply IsRelProd.rotate l₁ l₂
    change IsRelProd (RShort f a c (8 * δ_rel + 3)) (evalW a c l') n
    let v' (j : ℕ) : G := pW f a c (evalW a c (l'.take j))
    let u : G := v shift
    have hv'_shift : ∀ j ≤ n, u * v' j = v ((shift + j) % n) := by
      intro j hj
      by_cases hle : shift + j ≤ n
      · have hj_le : j ≤ l₂.length := by omega
        have htake : l'.take j = l₂.take j := by
          simp only [l', List.take_append, Nat.sub_eq_zero_of_le hj_le, List.take_zero,
            List.append_nil]
        have happ : l₁ ++ l'.take j = l.take (shift + j) := by
          rw [htake]
          symm
          calc
            l.take (shift + j) = (l₁ ++ l₂).take (shift + j) := by rw [← hl_eq]
            _ = l₁.take (shift + j) ++ l₂.take (shift + j - l₁.length) := List.take_append
            _ = l₁ ++ l₂.take (shift + j - shift) := by
              rw [hl₁_len, List.take_of_length_le (by omega)]
            _ = l₁ ++ l₂.take j := by rw [Nat.add_sub_cancel_left]
        have hmul : u * v' j = v (shift + j) := by
          dsimp only [u, v, v']
          rw [← map_mul, ← evalW_append, happ]
        rw [hmul]
        by_cases hlt : shift + j < n
        · rw [Nat.mod_eq_of_lt hlt]
        · have heq : shift + j = n := by omega
          rw [heq, Nat.mod_self]
          change pW f a c (evalW a c (l.take n)) = pW f a c (evalW a c (l.take 0))
          rw [← hlen, List.take_length, hp1]
          simp [evalW]
      · have hj_gt : l₂.length ≤ j := by omega
        have htake : l'.take j = l₂ ++ l₁.take (j - (n - shift)) := by
          simp only [l', List.take_append, hl₂_len, List.take_of_length_le (by omega)]
        have hl₁_take : l₁.take (j - (n - shift)) = l.take (shift + j - n) := by
          simp only [l₁, List.take_take]
          congr 1; omega
        have hmul : u * v' j = v (shift + j - n) := by
          dsimp only [u, v, v']
          rw [htake, hl₁_take, evalW_append, map_mul, ← mul_assoc, ← map_mul, ← evalW_append,
            ← hl_eq, hp1, one_mul]
        have hmod : (shift + j) % n = shift + j - n := by
          have : shift + j = (shift + j - n) + n := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmul, hmod]
    have hbase_le : ∀ j ≤ n, drel f a c u⁻¹ (v' j) ≤ M := by
      intro j hj
      rw [← drel_mul_left f a c u u⁻¹ (v' j), mul_inv_cancel, hv'_shift j hj]
      exact hM_max _ (Nat.mod_lt _ (by omega))
    have hbase_k : drel f a c u⁻¹ (v' k) = M := by
      rw [← drel_mul_left f a c u u⁻¹ (v' k), mul_inv_cancel, hv'_shift k (by omega)]
      have hmod : (shift + k) % n = m := by
        dsimp only [shift]
        rw [Nat.mod_add_mod]
        have : m + n - k + k = m + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hm_lt]
      rw [hmod]
    have hv'0 : v' 0 = 1 := by simp [v', evalW]
    have h0k : drel f a c (v' 0) (v' k) ≤ k := by
      rw [hv'0]
      exact (drel_le_list f a c (u := 1) (v := v' k) (l := l'.take k) (by simp [v'])).trans
        (by simp)
    have hk2k : drel f a c (v' k) (v' (2 * k)) ≤ k := by
      let seg := (l'.drop k).take k
      have hsplit : l'.take (2 * k) = l'.take k ++ seg := by
        have h1 : l'.take (2 * k) = (l'.take k ++ l'.drop k).take (2 * k) := by
          rw [List.take_append_drop]
        rw [h1, List.take_append]
        have hlk : (l'.take k).length = k := List.length_take_of_le (by omega)
        rw [List.take_of_length_le (by omega), hlk]
        have : 2 * k - k = k := by omega
        rw [this]
      have hseg : pW f a c (evalW a c seg) = (v' k)⁻¹ * v' (2 * k) := by
        dsimp only [v']
        rw [hsplit, evalW_append, map_mul]; group
      exact (drel_le_list f a c hseg).trans (by simp [seg])
    have h4 := hδ u⁻¹ (v' k) (v' 0) (v' (2 * k))
    have hb0 := hbase_le 0 (Nat.zero_le n)
    have hb2k := hbase_le (2 * k) (by omega)
    have hs1 := drel_symm f hsurj a c (v' k) (v' 0)
    have hsub_dist : drel f a c 1 (v' (2 * k)) ≤ 4 * δ_rel + 1 := by
      rw [hv'0] at h4 hb0 h0k hs1
      have hk_def : k = 2 * δ_rel + 1 := rfl
      rcases le_total (drel f a c u⁻¹ 1 + drel f a c (v' k) (v' (2 * k)))
          (drel f a c u⁻¹ (v' (2 * k)) + drel f a c (v' k) 1) with h | h
      · rw [max_eq_right h] at h4; omega
      · rw [max_eq_left h] at h4; omega
    let sub := l'.take (2 * k)
    let rest := l'.drop (2 * k)
    obtain ⟨geo, hgeo_len, hgeo_val⟩ := drel_spec f hsurj a c 1 (v' (2 * k))
    simp only [inv_one, one_mul] at hgeo_val
    let rList := sub ++ invList geo
    let l'' := geo ++ rest
    have hr_mem : evalW a c rList ∈ RShort f a c (8 * δ_rel + 3) := by
      refine ⟨rList, ?_, ?_, rfl⟩
      · simp only [rList, sub, List.length_append, invList_length, List.length_take]
        omega
      · simp only [rList, evalW_append, evalW_invList, map_mul, map_inv, hgeo_val]
        change v' (2 * k) * (v' (2 * k))⁻¹ = 1
        exact mul_inv_cancel _
    have hl''_len : l''.length ≤ n - 1 := by
      simp only [l'', rest, List.length_append, List.length_drop, hl'_len]
      omega
    have hl''_p : pW f a c (evalW a c l'') = 1 := by
      simp only [l'', evalW_append, map_mul, hgeo_val]
      change pW f a c (evalW a c sub) * pW f a c (evalW a c rest) = 1
      rw [← map_mul, ← evalW_append, List.take_append_drop]
      exact hpl'
    have hih := (ih l''.length (by omega) l'' rfl hl''_p).mono hl''_len
    have heq_l' : evalW a c l' = evalW a c rList * evalW a c l'' := by
      have hsplit : l' = sub ++ rest := (List.take_append_drop (2 * k) l').symm
      conv_lhs => rw [hsplit]
      simp only [rList, l'', evalW_append, evalW_invList]
      group
    rw [heq_l']
    have hcomb := (IsRelProd.single hr_mem).mul hih
    exact hcomb.mono (by omega)

/- Part 5: Malnormality, bounded fellow-traveling, and finite-relator filling -/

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
    have : B * (L₀ + 4 * j₀ * δ + B * L₀ + 1) = B * (4 * δ) * j₀ + B * (L₀ + B * L₀ + 1) := by ring
    omega
  let Rmax : ℕ := L₀ + 4 * j₀ * δ
  have hcoset_bound : ∀ u : G, u * g = g * u → ∃ k : ℤ, wd f 1 (u * g ^ k) ≤ Rmax := by
    intro u hu
    let S : Set ℕ := {r | ∃ k : ℤ, wd f 1 (u * g ^ k) = r}
    obtain ⟨k, hk⟩ := Nat.sInf_mem (⟨wd f 1 u, 0, by simp⟩ : S.Nonempty)
    refine ⟨k, ?_⟩
    let w : G := u * g ^ k
    have hwcomm : w * g = g * w := by
      simp only [w, mul_assoc]
      have hgcomm : g ^ k * g = g * g ^ k := (Commute.zpow_left (Commute.refl g) k).eq
      rw [hgcomm, ← mul_assoc, hu, mul_assoc]
    have hwmin : ∀ m : ℤ, wd f 1 w ≤ wd f 1 (w * g ^ m) := fun m => by
      rw [hk]; exact Nat.sInf_le ⟨k + m, by simp [w, mul_assoc, ← zpow_add]⟩
    by_contra hgt
    push Not at hgt
    have hind : ∀ j : ℕ, j ≤ j₀ → wd f 1 (g ^ (2 ^ j)) ≤ L₀ + 4 * j * δ := by
      intro j hj
      induction j with
      | zero => simp [L₀]
      | succ j ih =>
        have hprev := ih (by omega)
        have hleR : wd f 1 (g ^ (2 ^ j)) ≤ wd f 1 w := by
          have h1 : 4 * j * δ ≤ 4 * j₀ * δ := by nlinarith
          have hgt' : Rmax < wd f 1 w := hgt
          dsimp only [L₀, Rmax] at hprev hgt' ⊢; omega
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
    rw [Set.mem_singleton_iff] at hm; subst hm; rfl
  let g₀ : H := ⟨g, hgH⟩
  let Z : Subgroup H := Subgroup.zpowers g₀
  have hH_comm : ∀ x : H, x.1 * g = g * x.1 := fun x =>
    (Subgroup.mem_centralizer_iff.mp x.2 g rfl).symm
  have hZ_central : ∀ (x : H) (z : Z), x * z.1 = z.1 * x := by
    intro x z
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp z.2
    apply Subtype.ext
    have hzk : z.1.1 = g ^ k := by have := congrArg Subtype.val hk; simpa [g₀] using this.symm
    change x.1 * z.1.1 = z.1.1 * x.1
    rw [hzk]; exact (Commute.zpow_right (hH_comm x) k).eq
  have hZ_norm : Z.Normal := ⟨fun z hz x => by
    have := hZ_central x ⟨z, hz⟩; rw [this, mul_inv_cancel_right]; exact hz⟩
  have : Z.Normal := hZ_norm
  let Q := H ⧸ Z
  have hQ_fin : Finite Q := by
    let SH : Set H := {w : H | wd f 1 w.1 ≤ Rmax}
    have hSH_fin : SH.Finite :=
      (finite_ball f hsurj Rmax).preimage Subtype.val_injective.injOn
    have hsurjQ : (Set.univ : Set Q) ⊆ QuotientGroup.mk '' SH := by
      intro q _
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨k, hk⟩ := hcoset_bound u.1 (hH_comm u)
      refine ⟨u * g₀ ^ k, hk, ?_⟩
      change QuotientGroup.mk (u * g₀ ^ k) = QuotientGroup.mk u
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩),
        mul_one]
    exact Set.finite_univ_iff.mp ((hSH_fin.image _).subset hsurjQ)
  let _ : Fintype Q := Fintype.ofFinite Q
  have hzpow_inj : Function.Injective (fun k : ℤ => g ^ k) := by
    rw [injective_zpow_iff_not_isOfFinOrder, isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, hpow⟩
    exact hg (hTF g n hn.ne' hpow)
  let expZ (z : Z) : ℤ := Classical.choose (Subgroup.mem_zpowers_iff.mp z.2)
  have hexpZ : ∀ z : Z, g ^ expZ z = z.1.1 := fun z => by
    have hval := congrArg Subtype.val (Classical.choose_spec (Subgroup.mem_zpowers_iff.mp z.2))
    simpa [g₀, expZ] using hval
  have hexpZ_eq : ∀ (z : Z) (k : ℤ), g ^ k = z.1.1 → expZ z = k := fun z k hk =>
    hzpow_inj ((hexpZ z).trans hk.symm)
  have hexpZ_one : expZ 1 = 0 := hexpZ_eq 1 0 (by simp)
  have hexpZ_mul : ∀ a b : Z, expZ (a * b) = expZ a + expZ b := fun a b =>
    hexpZ_eq (a * b) (expZ a + expZ b) (by rw [zpow_add, hexpZ a, hexpZ b]; rfl)
  choose sec hsec using QuotientGroup.mk_surjective (s := Z)
  have hcoc_mem : ∀ (x : H) (q : Q), sec q * x * (sec (q * QuotientGroup.mk x))⁻¹ ∈ Z := fun x q => by
    rw [← QuotientGroup.eq_one_iff]; simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hsec]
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
          rw [← hexpZ_mul]; congr 1; apply Subtype.ext
          change sec q * (x * y) * (sec (q * QuotientGroup.mk (x * y)))⁻¹ =
            (sec q * x * (sec (q * QuotientGroup.mk x))⁻¹) *
              (sec (q * QuotientGroup.mk x) * y *
                (sec (q * QuotientGroup.mk x * QuotientGroup.mk y))⁻¹)
          rw [QuotientGroup.mk_mul, mul_assoc q]; group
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
    have hconst : ∀ q : Q, coc z.1 q = z := fun q => Subtype.ext (by
      have hq : QuotientGroup.mk z.1 = (1 : Q) := (QuotientGroup.eq_one_iff _).mpr z.2
      change sec q * z.1 * (sec (q * QuotientGroup.mk z.1))⁻¹ = z.1
      rw [hq, mul_one, hZ_central (sec q) z, mul_inv_cancel_right])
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
      have : V z.1 = 1 := by change V (x ^ k) = 1; rw [map_pow, hx, one_pow]
      rw [this]; rfl
    have hexp0 : expZ z = 0 := by
      rcases mul_eq_zero.mp ((hVz z).symm.trans hVk) with hcard0 | hz0
      · exact absurd (Int.natCast_eq_zero.mp hcard0) hcard_pos.ne'
      · exact hz0
    have hxpow : x.1 ^ k = 1 := by
      have h1 := hexpZ z; rw [hexp0, zpow_zero] at h1; simpa [z] using h1.symm
    exact Subtype.ext (hTF x.1 k hk_pos.ne' hxpow)
  have hZcyc : IsCyclic V.range := inferInstance
  obtain ⟨⟨d₀, dH, hdH⟩, hd₀_gen⟩ := hZcyc
  refine ⟨dH.1, fun u hu => ?_⟩
  let uH : H := ⟨u, Subgroup.mem_centralizer_iff.mpr fun m hm => by
    rw [Set.mem_singleton_iff] at hm; subst hm; exact hu.symm⟩
  obtain ⟨k, hk⟩ := hd₀_gen ⟨V uH, uH, rfl⟩
  have hVk : V (dH ^ k) = V uH := by
    have h1 := congrArg Subtype.val hk; simpa [← hdH, map_zpow] using h1
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, by
    have := congrArg Subtype.val (hV_inj hVk); simpa [uH] using this⟩

private lemma elementary_closure_cyclic_of {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    {g : G} (hg : g ≠ 1) :
    ∃ d : G, ∀ u : G,
      (∃ n : ℕ, n ≠ 0 ∧ (u * g ^ n * u⁻¹ = g ^ n ∨ u * g ^ n * u⁻¹ = (g ^ n)⁻¹)) →
      u ∈ Subgroup.zpowers d := by
  obtain ⟨d, hd⟩ := centralizer_isCyclic f hsurj hδ hTF hg
  refine ⟨d, fun u ⟨n, hn, hcases⟩ => ?_⟩
  have hgn_ne : g ^ n ≠ 1 := fun h => hg (hTF g n hn h)
  obtain ⟨dn, hdn⟩ := centralizer_isCyclic f hsurj hδ hTF hgn_ne
  rcases hcases with hpos | hneg
  · have hu_comm : u * g ^ n = g ^ n * u := by
      calc u * g ^ n = (u * g ^ n * u⁻¹) * u := by group
      _ = g ^ n * u := by rw [hpos]
    have hg_comm : g * g ^ n = g ^ n * g := by rw [← pow_succ', ← pow_succ]
    obtain ⟨ku, hku⟩ := Subgroup.mem_zpowers_iff.mp (hdn u hu_comm)
    obtain ⟨kg, hkg⟩ := Subgroup.mem_zpowers_iff.mp (hdn g hg_comm)
    exact hd u (by rw [← hku, ← hkg, ← zpow_add, ← zpow_add, add_comm])
  · exfalso
    have hu_ne : u ≠ 1 := by
      rintro rfl
      simp only [one_mul, inv_one, mul_one] at hneg
      have h2 : g ^ (2 * n) = 1 := by
        rw [two_mul, pow_add]; nth_rw 2 [hneg]; exact mul_inv_cancel _
      exact hg (hTF g (2 * n) (by omega) h2)
    have hu2_ne : u ^ 2 ≠ 1 := fun h => hu_ne (hTF u 2 (by omega) h)
    have hu2_comm : u ^ 2 * g ^ n = g ^ n * u ^ 2 := by
      have h1 : u * (u * g ^ n * u⁻¹) * u⁻¹ = g ^ n := by
        rw [hneg]
        calc u * (g ^ n)⁻¹ * u⁻¹ = (u * g ^ n * u⁻¹)⁻¹ := by group
        _ = ((g ^ n)⁻¹)⁻¹ := by rw [hneg]
        _ = g ^ n := inv_inv _
      calc u ^ 2 * g ^ n = (u * (u * g ^ n * u⁻¹) * u⁻¹) * u ^ 2 := by rw [pow_two]; group
      _ = g ^ n * u ^ 2 := by rw [h1]
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hdn (g ^ n) rfl)
    obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp (hdn (u ^ 2) hu2_comm)
    have hr_ne : r ≠ 0 := by rintro rfl; exact hgn_ne (by simpa using hr.symm)
    have hpow_eq : (u ^ 2) ^ r = (g ^ n) ^ s := by
      rw [← hs, ← hr, ← zpow_mul, ← zpow_mul, mul_comm]
    have hconj_eq : u * (u ^ 2) ^ r * u⁻¹ = ((u ^ 2) ^ r)⁻¹ := by
      rw [hpow_eq, ← conj_zpow, hneg, inv_zpow]
    have hconj_self : u * (u ^ 2) ^ r * u⁻¹ = (u ^ 2) ^ r := by
      have hcomm : Commute u ((u ^ 2) ^ r) := ((Commute.refl u).pow_right 2).zpow_right r
      rw [hcomm.eq, mul_inv_cancel_right]
    have hsq : ((u ^ 2) ^ r) ^ (2 : ℤ) = 1 := by
      have h1 : (u ^ 2) ^ r = ((u ^ 2) ^ r)⁻¹ := hconj_self.symm.trans hconj_eq
      calc ((u ^ 2) ^ r) ^ (2 : ℤ) = (u ^ 2) ^ r * (u ^ 2) ^ r := by
            rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, pow_two]
        _ = (u ^ 2) ^ r * ((u ^ 2) ^ r)⁻¹ := by nth_rw 2 [h1]
        _ = 1 := mul_inv_cancel _
    have hu_pow : u ^ (4 * r) = 1 := by
      calc u ^ (4 * r) = ((u ^ (2 : ℤ)) ^ r) ^ (2 : ℤ) := by rw [← zpow_mul, ← zpow_mul]; ring_nf
        _ = ((u ^ 2) ^ r) ^ (2 : ℤ) := by norm_cast
        _ = 1 := hsq
    have hnat : u ^ (4 * r).natAbs = 1 := by
      cases Int.natAbs_eq (4 * r) with
      | inl h => rw [← zpow_natCast, h.symm]; exact hu_pow
      | inr h =>
        have : ((4 * r).natAbs : ℤ) = -(4 * r) := by omega
        rw [← zpow_natCast, this, zpow_neg, hu_pow, inv_one]
    exact hu_ne (hTF u (4 * r).natAbs (Int.natAbs_ne_zero.mpr (by omega)) hnat)

private lemma zpow_ne_one_tf {G : Type} [Group G]
    (hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1) {g : G} (hg : g ≠ 1) {k : ℤ}
    (hk : k ≠ 0) : g ^ k ≠ 1 := by
  intro hgk
  have hnat : g ^ k.natAbs = 1 := by
    cases Int.natAbs_eq k with
    | inl h => rw [← zpow_natCast, h.symm]; exact hgk
    | inr h =>
      have : (k.natAbs : ℤ) = -k := by omega
      rw [← zpow_natCast, this, zpow_neg, hgk, inv_one]
  exact hg (hTF g k.natAbs (Int.natAbs_ne_zero.mpr hk) hnat)

private lemma bernoulli_nat (a n : ℕ) (hn : 1 ≤ n) :
    a ^ n + n * a ^ (n - 1) ≤ (a + 1) ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hih := ih (by omega)
      have hpow : (a + 1) ^ (n + 1) = (a + 1) ^ n * (a + 1) := pow_succ (a + 1) n
      have h1 : (a ^ n + n * a ^ (n - 1)) * (a + 1) ≤ (a + 1) ^ (n + 1) := by
        rw [hpow]; exact Nat.mul_le_mul_right (a + 1) hih
      have ha_pow : a ^ n = a ^ (n - 1) * a := by
        have : n = (n - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      have h2 : a ^ (n + 1) + (n + 1) * a ^ n ≤ (a ^ n + n * a ^ (n - 1)) * (a + 1) := by
        have hmul : (a ^ n + n * a ^ (n - 1)) * (a + 1) =
            a ^ (n + 1) + (n + 1) * a ^ n + n * a ^ (n - 1) := by
          calc
            (a ^ n + n * a ^ (n - 1)) * (a + 1)
              = a ^ n * a + a ^ n + n * (a ^ (n - 1) * a) + n * a ^ (n - 1) := by ring
            _ = a ^ n * a + a ^ n + n * a ^ n + n * a ^ (n - 1) := by rw [← ha_pow]
            _ = a ^ (n + 1) + (n + 1) * a ^ n + n * a ^ (n - 1) := by rw [pow_succ]; ring
        omega
      simpa only [Nat.add_sub_cancel] using h2.trans h1

private lemma zpow_conj_abs_eq {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    {s g : G} (hs : s ≠ 1) {p q : ℤ} (hp : p ≠ 0) (hconj : g * s ^ p * g⁻¹ = s ^ q) :
    p.natAbs = q.natAbs := by
  have hq : q ≠ 0 := by
    rintro rfl
    rw [zpow_zero] at hconj
    have : s ^ p = 1 := by
      calc s ^ p = g⁻¹ * (g * s ^ p * g⁻¹) * g := by group
      _ = g⁻¹ * 1 * g := by rw [hconj]
      _ = 1 := by group
    exact zpow_ne_one_tf hTF hs hp this
  suffices hle : ∀ (g' : G) (p' q' : ℤ), p' ≠ 0 → q' ≠ 0 →
      g' * s ^ p' * g'⁻¹ = s ^ q' → q'.natAbs ≤ p'.natAbs by
    refine le_antisymm ?_ (hle g p q hp hq hconj)
    have hinv : g⁻¹ * s ^ q * (g⁻¹)⁻¹ = s ^ p := by
      rw [inv_inv, ← hconj]; group
    exact hle g⁻¹ q p hq hp hinv
  intro g' p' q' hp' hq' hconj'
  by_contra hlt
  push Not at hlt
  let a₀ : ℕ := p'.natAbs
  let b₀ : ℕ := q'.natAbs
  have ha₀_pos : 1 ≤ a₀ := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hp')
  have hab : a₀ + 1 ≤ b₀ := by omega
  have hiter : ∀ k : ℕ, g' ^ k * s ^ (p' ^ k) * (g' ^ k)⁻¹ = s ^ (q' ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        g' ^ (k + 1) * s ^ (p' ^ (k + 1)) * (g' ^ (k + 1))⁻¹
          = g' * (g' ^ k * (s ^ (p' ^ k)) ^ p' * (g' ^ k)⁻¹) * g'⁻¹ := by
            rw [pow_succ', pow_succ, zpow_mul]; group
        _ = g' * (g' ^ k * s ^ (p' ^ k) * (g' ^ k)⁻¹) ^ p' * g'⁻¹ := by rw [conj_zpow]
        _ = g' * (s ^ (q' ^ k)) ^ p' * g'⁻¹ := by rw [ih]
        _ = (g' * s ^ p' * g'⁻¹) ^ (q' ^ k) := by
            rw [← zpow_mul, mul_comm (q' ^ k) p', zpow_mul, ← conj_zpow]
        _ = (s ^ q') ^ (q' ^ k) := by rw [hconj']
        _ = s ^ (q' ^ (k + 1)) := by rw [← zpow_mul, pow_succ']
  obtain ⟨B, hBpos, hlin⟩ := linear_growth f hsurj hδ hTF hs
  have hbound : ∀ k : ℕ, b₀ ^ k ≤ B * (2 * k * wd f 1 g' + a₀ ^ k * wd f 1 s + B * wd f 1 s + 1) := by
    intro k
    have hlo := hlin (b₀ ^ k)
    have hwd_q : wd f 1 (s ^ (b₀ ^ k)) = wd f 1 (s ^ (q' ^ k)) := by
      rw [wd_zpow_natAbs f hsurj, Int.natAbs_pow]
    have hwd_p : wd f 1 (s ^ (p' ^ k)) ≤ a₀ ^ k * wd f 1 s := by
      rw [wd_zpow_natAbs f hsurj, Int.natAbs_pow]
      exact wd_pow_le f hsurj s (a₀ ^ k)
    have hwd_conj : wd f 1 (s ^ (q' ^ k)) ≤ 2 * k * wd f 1 g' + wd f 1 (s ^ (p' ^ k)) := by
      rw [← hiter k]
      have ht1 := wd_triangle f hsurj 1 (g' ^ k) (g' ^ k * s ^ (p' ^ k))
      have ht2 := wd_triangle f hsurj 1 (g' ^ k * s ^ (p' ^ k)) (g' ^ k * s ^ (p' ^ k) * (g' ^ k)⁻¹)
      have h1 : wd f (g' ^ k) (g' ^ k * s ^ (p' ^ k)) = wd f 1 (s ^ (p' ^ k)) := by
        rw [← wd_mul_left f (g' ^ k) 1 (s ^ (p' ^ k)), mul_one]
      have h2 : wd f (g' ^ k * s ^ (p' ^ k)) (g' ^ k * s ^ (p' ^ k) * (g' ^ k)⁻¹) = wd f 1 (g' ^ k) := by
        calc
          wd f (g' ^ k * s ^ (p' ^ k)) (g' ^ k * s ^ (p' ^ k) * (g' ^ k)⁻¹)
            = wd f (g' ^ k * s ^ (p' ^ k) * 1) (g' ^ k * s ^ (p' ^ k) * (g' ^ k)⁻¹) := by rw [mul_one]
          _ = wd f 1 (g' ^ k)⁻¹ := wd_mul_left f _ 1 (g' ^ k)⁻¹
          _ = wd f 1 (g' ^ k) := wd_one_inv f hsurj _
      have h3 := wd_pow_le f hsurj g' k
      have h2k : 2 * k * wd f 1 g' = 2 * (k * wd f 1 g') := by ring
      omega
    have hdiv : b₀ ^ k ≤ B * (b₀ ^ k / B + 1) := by
      have := Nat.div_add_mod (b₀ ^ k) B
      have := Nat.mod_lt (b₀ ^ k) hBpos
      nlinarith
    nlinarith
  let C : ℕ := B * (2 * wd f 1 g' + wd f 1 s + B * wd f 1 s + 1)
  obtain ⟨m, hm⟩ := exists_lin_le_two_pow (C * a₀) (2 * C + 1)
  let k : ℕ := a₀ * m
  have h1 : 2 * a₀ ^ a₀ ≤ (a₀ + 1) ^ a₀ := by
    have hb := bernoulli_nat a₀ a₀ ha₀_pos
    have ha_pow : a₀ ^ a₀ = a₀ * a₀ ^ (a₀ - 1) := by
      nth_rw 2 [show a₀ = (a₀ - 1) + 1 by omega]
      rw [pow_succ']
    omega
  have h2 : 2 ^ m * a₀ ^ k ≤ b₀ ^ k := by
    calc
      2 ^ m * a₀ ^ k = (2 * a₀ ^ a₀) ^ m := by rw [mul_pow, ← pow_mul]
      _ ≤ ((a₀ + 1) ^ a₀) ^ m := Nat.pow_le_pow_left h1 m
      _ = (a₀ + 1) ^ k := by rw [← pow_mul]
      _ ≤ b₀ ^ k := Nat.pow_le_pow_left hab k
  have ha_ge1 : 1 ≤ a₀ ^ k := Nat.one_le_pow k a₀ ha₀_pos
  have hup := hbound k
  have h3 : B * (2 * k * wd f 1 g' + a₀ ^ k * wd f 1 s + B * wd f 1 s + 1) ≤
      (C * a₀ * m + 2 * C) * a₀ ^ k := by
    have hC1 : B * (2 * wd f 1 g') ≤ C := Nat.mul_le_mul_left B (by omega)
    have hC2 : B * wd f 1 s ≤ C := Nat.mul_le_mul_left B (by omega)
    have hC3 : B * (B * wd f 1 s + 1) ≤ C := Nat.mul_le_mul_left B (by omega)
    have ht1 : B * (2 * k * wd f 1 g') ≤ C * k * a₀ ^ k := by
      calc B * (2 * k * wd f 1 g') = B * (2 * wd f 1 g') * k := by ring
        _ ≤ C * k := Nat.mul_le_mul_right k hC1
        _ ≤ C * k * a₀ ^ k := Nat.le_mul_of_pos_right _ ha_ge1
    have ht2 : B * (a₀ ^ k * wd f 1 s) ≤ C * a₀ ^ k := by
      calc B * (a₀ ^ k * wd f 1 s) = B * wd f 1 s * a₀ ^ k := by ring
        _ ≤ C * a₀ ^ k := Nat.mul_le_mul_right _ hC2
    have ht3 : B * (B * wd f 1 s + 1) ≤ C * a₀ ^ k := hC3.trans (Nat.le_mul_of_pos_right _ ha_ge1)
    have hsum : B * (2 * k * wd f 1 g' + a₀ ^ k * wd f 1 s + B * wd f 1 s + 1) =
        B * (2 * k * wd f 1 g') + B * (a₀ ^ k * wd f 1 s) + B * (B * wd f 1 s + 1) := by ring
    have hrhs : (C * a₀ * m + 2 * C) * a₀ ^ k = C * k * a₀ ^ k + C * a₀ ^ k + C * a₀ ^ k := by
      dsimp only [k]; ring
    omega
  have h4 : (C * a₀ * m + 2 * C) * a₀ ^ k < 2 ^ m * a₀ ^ k :=
    Nat.mul_lt_mul_of_pos_right (by omega) ha_ge1
  omega

private lemma prim_ne_one {G : Type} [Group G] {s : G}
    (hP : ∀ h : G, ∀ n : ℤ, h ^ n = s → n = 1 ∨ n = -1) : s ≠ 1 := by
  rintro rfl
  have := hP 1 0 (by simp)
  omega

private lemma malnormal_of_prim {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    {s g : G} (hP : ∀ h : G, ∀ n : ℤ, h ^ n = s → n = 1 ∨ n = -1)
    {p q : ℤ} (hp : p ≠ 0) (hconj : g * s ^ p * g⁻¹ = s ^ q) :
    g ∈ Subgroup.zpowers s := by
  have hs : s ≠ 1 := prim_ne_one hP
  have habs := zpow_conj_abs_eq f hsurj hδ hTF hs hp hconj
  have hpm : q = p ∨ q = -p := Int.natAbs_eq_natAbs_iff.mp habs.symm
  let n : ℕ := p.natAbs
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hp
  have hE : g * s ^ n * g⁻¹ = s ^ n ∨ g * s ^ n * g⁻¹ = (s ^ n)⁻¹ := by
    cases Int.natAbs_eq p with
    | inl h =>
      have hp' : (n : ℤ) = p := h.symm
      rw [← zpow_natCast, hp']
      rcases hpm with rfl | rfl
      · exact Or.inl hconj
      · exact Or.inr (by simpa [zpow_neg] using hconj)
    | inr h =>
      have hp' : p = -(n : ℤ) := by omega
      rw [hp', zpow_neg, zpow_natCast] at hconj
      have hconj_inv : g * s ^ n * g⁻¹ = (s ^ q)⁻¹ := by
        calc g * s ^ n * g⁻¹ = (g * (s ^ n)⁻¹ * g⁻¹)⁻¹ := by group
        _ = (s ^ q)⁻¹ := by rw [hconj]
      rcases hpm with rfl | rfl
      · rw [hp', zpow_neg, zpow_natCast, inv_inv] at hconj_inv
        exact Or.inl hconj_inv
      · rw [hp', neg_neg, zpow_natCast] at hconj_inv
        exact Or.inr hconj_inv
  obtain ⟨d, hd⟩ := elementary_closure_cyclic_of f hsurj hδ hTF hs
  have hs_mem : s ∈ Subgroup.zpowers d := hd s ⟨1, one_ne_zero, Or.inl (by simp)⟩
  have hg_mem : g ∈ Subgroup.zpowers d := hd g ⟨n, hn, hE⟩
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hs_mem
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg_mem
  rcases hP d r hr with rfl | rfl
  · rw [zpow_one] at hr; subst hr
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, hk⟩
  · rw [zpow_neg_one] at hr
    have hd_eq : d = s⁻¹ := by rw [← hr, inv_inv]
    exact Subgroup.mem_zpowers_iff.mpr ⟨-k, by rw [← hk, hd_eq, inv_zpow, zpow_neg]⟩

private lemma not_conj_zpow_ac {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    {a c : G}
    (hPa : ∀ h : G, ∀ n : ℤ, h ^ n = a → n = 1 ∨ n = -1)
    (hPc : ∀ h : G, ∀ n : ℤ, h ^ n = c → n = 1 ∨ n = -1)
    (hca : ¬ IsConj c a) (hcaInv : ¬ IsConj c a⁻¹)
    (g : G) (p q : ℤ) (hp : p ≠ 0) :
    g * a ^ p * g⁻¹ ≠ c ^ q := by
  intro heq
  have ha : a ≠ 1 := prim_ne_one hPa
  have hcq_ne : c ^ q ≠ 1 := by
    rw [← heq]
    intro h1
    apply zpow_ne_one_tf hTF ha hp
    calc a ^ p = g⁻¹ * (g * a ^ p * g⁻¹) * g := by group
    _ = g⁻¹ * 1 * g := by rw [h1]
    _ = 1 := by group
  obtain ⟨d, hd⟩ := centralizer_isCyclic f hsurj hδ hTF hcq_ne
  have hc_mem : c ∈ Subgroup.zpowers d := hd c (Commute.zpow_right (Commute.refl c) q).eq
  have hgag_comm : (g * a * g⁻¹) * c ^ q = c ^ q * (g * a * g⁻¹) := by
    rw [← heq]
    have hcomm : a * a ^ p = a ^ p * a := (Commute.zpow_right (Commute.refl a) p).eq
    calc (g * a * g⁻¹) * (g * a ^ p * g⁻¹) = g * (a * a ^ p) * g⁻¹ := by group
    _ = g * (a ^ p * a) * g⁻¹ := by rw [hcomm]
    _ = (g * a ^ p * g⁻¹) * (g * a * g⁻¹) := by group
  have hgag_mem : g * a * g⁻¹ ∈ Subgroup.zpowers d := hd (g * a * g⁻¹) hgag_comm
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hc_mem
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hgag_mem
  have hgag_c : ∃ s : ℤ, c ^ s = g * a * g⁻¹ := by
    rcases hPc d r hr with rfl | rfl
    · rw [zpow_one] at hr; exact ⟨k, by rw [← hr, hk]⟩
    · rw [zpow_neg_one] at hr
      exact ⟨-k, by rw [← hk, show d = c⁻¹ by rw [← hr, inv_inv], inv_zpow, zpow_neg]⟩
  obtain ⟨s, hs⟩ := hgag_c
  have ha_pow : (g⁻¹ * c * g) ^ s = a := by
    calc (g⁻¹ * c * g) ^ s = (g⁻¹ * c * (g⁻¹)⁻¹) ^ s := by rw [inv_inv]
      _ = g⁻¹ * c ^ s * (g⁻¹)⁻¹ := conj_zpow
      _ = g⁻¹ * (g * a * g⁻¹) * g := by rw [hs, inv_inv]
      _ = a := by group
  rcases hPa (g⁻¹ * c * g) s ha_pow with rfl | rfl
  · rw [zpow_one] at ha_pow
    exact hca (isConj_iff.mpr ⟨g⁻¹, by simpa [inv_inv] using ha_pow⟩)
  · rw [zpow_neg_one] at ha_pow
    have hinv : g⁻¹ * c * g = a⁻¹ := by rw [← ha_pow, inv_inv]
    exact hcaInv (isConj_iff.mpr ⟨g⁻¹, by simpa [inv_inv] using hinv⟩)

private def genAC {G : Type} (a c : G) (isA : Bool) : G := if isA then a else c

private lemma uniform_malnormal {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    {a c : G}
    (hPa : ∀ h : G, ∀ n : ℤ, h ^ n = a → n = 1 ∨ n = -1)
    (hPc : ∀ h : G, ∀ n : ℤ, h ^ n = c → n = 1 ∨ n = -1)
    (hca : ¬ IsConj c a) (hcaInv : ¬ IsConj c a⁻¹)
    {isA₁ isA₂ : Bool} {g : G} {p q : ℤ} (hp : p ≠ 0)
    (hconj : g * genAC a c isA₁ ^ p * g⁻¹ = genAC a c isA₂ ^ q) :
    isA₁ = isA₂ ∧ g ∈ Subgroup.zpowers (genAC a c isA₁) := by
  cases isA₁ <;> cases isA₂
  · exact ⟨rfl, malnormal_of_prim f hsurj hδ hTF hPc hp hconj⟩
  · exfalso
    simp only [genAC, Bool.false_eq_true, ↓reduceIte] at hconj
    have hq : q ≠ 0 := by
      rintro rfl
      rw [zpow_zero] at hconj
      apply zpow_ne_one_tf hTF (prim_ne_one hPc) hp
      calc c ^ p = g⁻¹ * (g * c ^ p * g⁻¹) * g := by group
      _ = g⁻¹ * 1 * g := by rw [hconj]
      _ = 1 := by group
    have hinv : g⁻¹ * a ^ q * (g⁻¹)⁻¹ = c ^ p := by rw [inv_inv, ← hconj]; group
    exact not_conj_zpow_ac f hsurj hδ hTF hPa hPc hca hcaInv g⁻¹ q p hq hinv
  · exact absurd hconj (not_conj_zpow_ac f hsurj hδ hTF hPa hPc hca hcaInv g p q hp)
  · exact ⟨rfl, malnormal_of_prim f hsurj hδ hTF hPa hp hconj⟩

private lemma bounded_fellow_travel {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    {a c : G}
    (hPa : ∀ h : G, ∀ n : ℤ, h ^ n = a → n = 1 ∨ n = -1)
    (hPc : ∀ h : G, ∀ n : ℤ, h ^ n = c → n = 1 ∨ n = -1)
    (hca : ¬ IsConj c a) (hcaInv : ¬ IsConj c a⁻¹) (D : ℕ) :
    ∃ N₀ : ℕ, ∀ (isA₁ isA₂ : Bool) (g₁ g₂ : G) (k₁ k₂ m₁ m₂ : ℤ),
      wd f (g₁ * genAC a c isA₁ ^ k₁) (g₂ * genAC a c isA₂ ^ m₁) ≤ D →
      wd f (g₁ * genAC a c isA₁ ^ k₂) (g₂ * genAC a c isA₂ ^ m₂) ≤ D →
      N₀ < (k₂ - k₁).natAbs →
      isA₁ = isA₂ ∧ g₁⁻¹ * g₂ ∈ Subgroup.zpowers (genAC a c isA₁) := by
  classical
  have ha : a ≠ 1 := prim_ne_one hPa
  have hc : c ≠ 1 := prim_ne_one hPc
  obtain ⟨K₁a, hK₁a⟩ := cyclic_qc1 f hsurj hδ hTF ha
  obtain ⟨K₁c, hK₁c⟩ := cyclic_qc1 f hsurj hδ hTF hc
  obtain ⟨K₂a, hK₂a⟩ := cyclic_qc2 f hsurj hδ hTF ha
  obtain ⟨K₂c, hK₂c⟩ := cyclic_qc2 f hsurj hδ hTF hc
  let K₁ : ℕ := max K₁a K₁c
  let K₂ : ℕ := max K₂a K₂c
  let R : ℕ := K₂ + D + 8 * δ + K₁
  let ballR : Finset G := (finite_ball f hsurj R).toFinset
  let N₀ : ℕ := ballR.card
  refine ⟨N₀, fun isA₁ isA₂ g₁ g₂ k₁ k₂ m₁ m₂ hd₁ hd₂ hgap => ?_⟩
  wlog hle : k₁ ≤ k₂ generalizing k₁ k₂ m₁ m₂
  · have hgap' : N₀ < (k₁ - k₂).natAbs := by
      have : (k₁ - k₂).natAbs = (k₂ - k₁).natAbs := by rw [← Int.natAbs_neg]; ring_nf
      omega
    exact this k₂ k₁ m₂ m₁ hd₂ hd₁ hgap' (by omega)
  let s₁ : G := genAC a c isA₁
  let s₂ : G := genAC a c isA₂
  let K : ℕ := (k₂ - k₁).toNat
  have hK_eq : (K : ℤ) = k₂ - k₁ := Int.toNat_of_nonneg (by omega)
  have hN₀_lt : N₀ < K := by
    have : (k₂ - k₁).natAbs = K := by omega
    omega
  let u₁ : G := g₁ * s₁ ^ k₁
  let u₂ : G := g₁ * s₁ ^ k₂
  let v₁ : G := g₂ * s₂ ^ m₁
  let v₂ : G := g₂ * s₂ ^ m₂
  have hstep : ∀ j : Fin (N₀ + 1), ∃ m : ℤ,
      (g₁ * s₁ ^ (k₁ + (j.1 : ℤ)))⁻¹ * (g₂ * s₂ ^ m) ∈ ballR := by
    intro j
    have hjK : j.1 ≤ K := by omega
    have hqc2 : ∃ p : G, wd f 1 p + wd f p (s₁ ^ K) = wd f 1 (s₁ ^ K) ∧ wd f (s₁ ^ j.1) p ≤ K₂ := by
      cases isA₁
      · obtain ⟨p, hp1, hp2⟩ := hK₂c K j.1 hjK
        exact ⟨p, hp1, hp2.trans (le_max_right _ _)⟩
      · obtain ⟨p, hp1, hp2⟩ := hK₂a K j.1 hjK
        exact ⟨p, hp1, hp2.trans (le_max_left _ _)⟩
    obtain ⟨p₀, hp₀_geod, hp₀_dist⟩ := hqc2
    let p : G := u₁ * p₀
    have hu₂_eq : u₁ * s₁ ^ K = u₂ := by
      dsimp only [u₁, u₂]; rw [mul_assoc, ← zpow_natCast, hK_eq, ← zpow_add]; ring_nf
    have hp_geod : wd f u₁ p + wd f p u₂ = wd f u₁ u₂ := by
      rw [← hu₂_eq]
      have h1 : wd f u₁ (u₁ * p₀) = wd f 1 p₀ := by rw [← wd_mul_left f u₁ 1 p₀, mul_one]
      have h2 : wd f (u₁ * p₀) (u₁ * s₁ ^ K) = wd f p₀ (s₁ ^ K) := wd_mul_left f u₁ p₀ (s₁ ^ K)
      have h3 : wd f u₁ (u₁ * s₁ ^ K) = wd f 1 (s₁ ^ K) := by rw [← wd_mul_left f u₁ 1 (s₁ ^ K), mul_one]
      dsimp only [p]; omega
    have hd₁' : wd f u₁ v₁ ≤ D := hd₁
    have hd₂' : wd f u₂ v₂ ≤ D := hd₂
    have hnear_q : ∃ q : G, wd f v₁ q + wd f q v₂ = wd f v₁ v₂ ∧ wd f p q ≤ D + 8 * δ := by
      obtain ⟨r, hpr, hr⟩ := wd_thin_triangle f hsurj hδ u₁ u₂ v₁ p hp_geod
      rcases hr with hr1 | hr2
      · refine ⟨v₁, by simp [wd_self], ?_⟩
        have ht := wd_triangle f hsurj p r v₁
        omega
      · obtain ⟨q, hrq, hq⟩ := wd_thin_triangle f hsurj hδ v₁ u₂ v₂ r hr2
        rcases hq with hq1 | hq2
        · have ht := wd_triangle f hsurj p r q
          exact ⟨q, hq1, by omega⟩
        · refine ⟨v₂, by simp [wd_self], ?_⟩
          have ht1 := wd_triangle f hsurj p r q
          have ht2 := wd_triangle f hsurj p q v₂
          have hs_q := wd_symm f hsurj v₂ q
          have hs_u2 := wd_symm f hsurj v₂ u₂
          omega
    obtain ⟨q, hq_geod, hpq⟩ := hnear_q
    have hv₂_eq : v₁ * s₂ ^ (m₂ - m₁) = v₂ := by
      dsimp only [v₁, v₂]; rw [mul_assoc, ← zpow_add]; ring_nf
    have hq'_geod : wd f 1 (v₁⁻¹ * q) + wd f (v₁⁻¹ * q) (s₂ ^ (m₂ - m₁)) =
        wd f 1 (s₂ ^ (m₂ - m₁)) := by
      have h1 : wd f 1 (v₁⁻¹ * q) = wd f v₁ q := by
        rw [← wd_mul_left f v₁ 1 (v₁⁻¹ * q), mul_one, mul_inv_cancel_left]
      have h2 : wd f (v₁⁻¹ * q) (s₂ ^ (m₂ - m₁)) = wd f q v₂ := by
        rw [← wd_mul_left f v₁ (v₁⁻¹ * q) (s₂ ^ (m₂ - m₁)), mul_inv_cancel_left, hv₂_eq]
      have h3 : wd f 1 (s₂ ^ (m₂ - m₁)) = wd f v₁ v₂ := by
        rw [← wd_mul_left f v₁ 1 (s₂ ^ (m₂ - m₁)), mul_one, hv₂_eq]
      omega
    have hqc1 : ∃ r : ℤ, wd f (v₁⁻¹ * q) (s₂ ^ r) ≤ K₁ := by
      cases isA₂
      · obtain ⟨r, hr⟩ := hK₁c (m₂ - m₁) (v₁⁻¹ * q) hq'_geod
        exact ⟨r, hr.trans (le_max_right _ _)⟩
      · obtain ⟨r, hr⟩ := hK₁a (m₂ - m₁) (v₁⁻¹ * q) hq'_geod
        exact ⟨r, hr.trans (le_max_left _ _)⟩
    obtain ⟨r, hr⟩ := hqc1
    refine ⟨m₁ + r, ?_⟩
    have hpt1 : g₁ * s₁ ^ (k₁ + (j.1 : ℤ)) = u₁ * s₁ ^ j.1 := by
      dsimp only [u₁]; rw [mul_assoc, zpow_add, zpow_natCast]
    have hpt2 : g₂ * s₂ ^ (m₁ + r) = v₁ * s₂ ^ r := by
      dsimp only [v₁]; rw [mul_assoc, zpow_add]
    have hd_j_p : wd f (u₁ * s₁ ^ j.1) p ≤ K₂ := by
      dsimp only [p]; rw [wd_mul_left]; exact hp₀_dist
    have hd_q_r : wd f q (v₁ * s₂ ^ r) ≤ K₁ := by
      rw [← wd_mul_left f v₁⁻¹ q (v₁ * s₂ ^ r), inv_mul_cancel_left]; exact hr
    have ht1 := wd_triangle f hsurj (u₁ * s₁ ^ j.1) p q
    have ht2 := wd_triangle f hsurj (u₁ * s₁ ^ j.1) q (v₁ * s₂ ^ r)
    have hfinal : wd f 1 ((g₁ * s₁ ^ (k₁ + (j.1 : ℤ)))⁻¹ * (g₂ * s₂ ^ (m₁ + r))) ≤ R := by
      rw [hpt1, hpt2]
      rw [← wd_mul_left f (u₁ * s₁ ^ j.1) 1 ((u₁ * s₁ ^ j.1)⁻¹ * (v₁ * s₂ ^ r)),
        mul_one, mul_inv_cancel_left]
      dsimp only [R]; omega
    simpa [ballR] using hfinal
  choose mOf hmOf using hstep
  let mapF : Fin (N₀ + 1) → {x : G // x ∈ ballR} :=
    fun j => ⟨(g₁ * s₁ ^ (k₁ + (j.1 : ℤ)))⁻¹ * (g₂ * s₂ ^ (mOf j)), hmOf j⟩
  have hcard : Fintype.card {x : G // x ∈ ballR} < Fintype.card (Fin (N₀ + 1)) := by
    simp [N₀]
  obtain ⟨j₁, j₂, hjne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt mapF hcard
  have hval : (g₁ * s₁ ^ (k₁ + (j₁.1 : ℤ)))⁻¹ * (g₂ * s₂ ^ (mOf j₁)) =
      (g₁ * s₁ ^ (k₁ + (j₂.1 : ℤ)))⁻¹ * (g₂ * s₂ ^ (mOf j₂)) := congrArg Subtype.val heq
  have hconj : (g₁⁻¹ * g₂)⁻¹ * s₁ ^ ((j₂.1 : ℤ) - (j₁.1 : ℤ)) * (g₁⁻¹ * g₂) =
      s₂ ^ (mOf j₂ - mOf j₁) := by
    have h1 : s₁ ^ (k₁ + (j₂.1 : ℤ)) * (s₁ ^ (k₁ + (j₁.1 : ℤ)))⁻¹ * (g₁⁻¹ * g₂) =
        (g₁⁻¹ * g₂) * (s₂ ^ (mOf j₂) * (s₂ ^ (mOf j₁))⁻¹) := by
      have hmul : (g₁ * s₁ ^ (k₁ + (j₂.1 : ℤ))) *
          ((g₁ * s₁ ^ (k₁ + (j₁.1 : ℤ)))⁻¹ * (g₂ * s₂ ^ (mOf j₁))) =
          (g₁ * s₁ ^ (k₁ + (j₂.1 : ℤ))) *
          ((g₁ * s₁ ^ (k₁ + (j₂.1 : ℤ)))⁻¹ * (g₂ * s₂ ^ (mOf j₂))) := congrArg _ hval
      rw [mul_inv_cancel_left] at hmul
      calc
        s₁ ^ (k₁ + (j₂.1 : ℤ)) * (s₁ ^ (k₁ + (j₁.1 : ℤ)))⁻¹ * (g₁⁻¹ * g₂)
          = g₁⁻¹ * ((g₁ * s₁ ^ (k₁ + (j₂.1 : ℤ))) *
              ((g₁ * s₁ ^ (k₁ + (j₁.1 : ℤ)))⁻¹ * (g₂ * s₂ ^ (mOf j₁)))) * (s₂ ^ (mOf j₁))⁻¹ := by
              group
        _ = g₁⁻¹ * (g₂ * s₂ ^ (mOf j₂)) * (s₂ ^ (mOf j₁))⁻¹ := by rw [hmul]
        _ = (g₁⁻¹ * g₂) * (s₂ ^ (mOf j₂) * (s₂ ^ (mOf j₁))⁻¹) := by group
    have hs1 : s₁ ^ (k₁ + (j₂.1 : ℤ)) * (s₁ ^ (k₁ + (j₁.1 : ℤ)))⁻¹ =
        s₁ ^ ((j₂.1 : ℤ) - (j₁.1 : ℤ)) := by
      rw [← zpow_sub]; congr 1; ring
    have hs2 : s₂ ^ (mOf j₂) * (s₂ ^ (mOf j₁))⁻¹ = s₂ ^ (mOf j₂ - mOf j₁) := by
      rw [← zpow_sub]
    rw [hs1, hs2] at h1
    calc
      (g₁⁻¹ * g₂)⁻¹ * s₁ ^ ((j₂.1 : ℤ) - (j₁.1 : ℤ)) * (g₁⁻¹ * g₂)
        = (g₁⁻¹ * g₂)⁻¹ * (s₁ ^ ((j₂.1 : ℤ) - (j₁.1 : ℤ)) * (g₁⁻¹ * g₂)) := by group
      _ = (g₁⁻¹ * g₂)⁻¹ * ((g₁⁻¹ * g₂) * s₂ ^ (mOf j₂ - mOf j₁)) := by rw [h1]
      _ = s₂ ^ (mOf j₂ - mOf j₁) := by group
  have hp_ne : (j₂.1 : ℤ) - (j₁.1 : ℤ) ≠ 0 := fun h => hjne (Fin.ext (by omega))
  have hconj' : (g₁⁻¹ * g₂)⁻¹ * genAC a c isA₁ ^ ((j₂.1 : ℤ) - (j₁.1 : ℤ)) * ((g₁⁻¹ * g₂)⁻¹)⁻¹ =
      genAC a c isA₂ ^ (mOf j₂ - mOf j₁) := by
    simpa [s₁, s₂, inv_inv] using hconj
  obtain ⟨hisA, hmem_inv⟩ := uniform_malnormal f hsurj hδ hTF hPa hPc hca hcaInv hp_ne hconj'
  exact ⟨hisA, by simpa using inv_mem hmem_inv⟩

private def embAC {G : Type} [Group G] (a c : G) (isA : Bool) :
    Subgroup.zpowers (genAC a c isA) →* WProd G a c :=
  match isA with
  | true => Monoid.Coprod.inl.comp Monoid.Coprod.inr
  | false => Monoid.Coprod.inr

private lemma pW_embAC {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (a c : G)
    (isA : Bool) (y : Subgroup.zpowers (genAC a c isA)) :
    pW f a c (embAC a c isA y) = y.1 := by
  cases isA
  · exact Monoid.Coprod.lift_apply_inr _ (Subgroup.zpowers c).subtype y
  · let y' : Subgroup.zpowers a := ⟨y.1, y.2⟩
    change pW f a c (Monoid.Coprod.inl (Monoid.Coprod.inr y')) = y'.1
    simp only [pW, Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inr]
    rfl

private def mkCosetLet {G : Type} [Group G] (a c : G) (isA : Bool)
    (y : Subgroup.zpowers (genAC a c isA)) : Alpha G a c :=
  match isA with
  | true => (.inl (.inr y), true)
  | false => (.inr y, true)

private lemma evalLet_mkCosetLet {G : Type} [Group G] (a c : G) (isA : Bool)
    (y : Subgroup.zpowers (genAC a c isA)) :
    evalLet a c (mkCosetLet a c isA y) = embAC a c isA y := by
  cases isA <;> rfl

private lemma evalLet_mkCosetLet_inv {G : Type} [Group G] (a c : G) (isA : Bool)
    (y : Subgroup.zpowers (genAC a c isA)) :
    evalLet a c (mkCosetLet a c isA y⁻¹) = (embAC a c isA y)⁻¹ := by
  rw [evalLet_mkCosetLet, map_inv]

private noncomputable def expZPow {G : Type} [Group G] {s : G} (y : Subgroup.zpowers s) : ℤ :=
  Classical.choose (Subgroup.mem_zpowers_iff.mp y.2)

private lemma expZPow_spec {G : Type} [Group G] {s : G} (y : Subgroup.zpowers s) :
    s ^ expZPow y = y.1 :=
  Classical.choose_spec (Subgroup.mem_zpowers_iff.mp y.2)

private noncomputable def letMag {G : Type} [Group G] {a c : G} : Alpha G a c → ℕ
  | (.inl (.inl _), _) => 0
  | (.inl (.inr y), _) => (expZPow y).natAbs
  | (.inr y, _) => (expZPow y).natAbs

private def RFin {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (a c : G)
    (L₀ K_max : ℕ) : Set (WProd G a c) :=
  { w | ∃ l : List (Alpha G a c), l.length ≤ L₀ ∧ (∀ x ∈ l, letMag x ≤ K_max) ∧
    pW f a c (evalW a c l) = 1 ∧ w = evalW a c l }

private lemma RFin_finite {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G) (a c : G)
    (_hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1) (_ha : a ≠ 1) (_hc : c ≠ 1)
    (L₀ K_max : ℕ) : (RFin f a c L₀ K_max).Finite := by
  classical
  let SA : Set (Subgroup.zpowers a) := {y | (expZPow y).natAbs ≤ K_max}
  have hSA : SA.Finite := by
    let φ : ℤ → Subgroup.zpowers a := fun k => ⟨a ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩
    have hsub : SA ⊆ φ '' (Finset.Icc (-(K_max : ℤ)) (K_max : ℤ) : Set ℤ) := by
      intro y hy
      refine ⟨expZPow y, ?_, Subtype.ext (expZPow_spec y)⟩
      simp only [Finset.coe_Icc, Set.mem_Icc]
      have : (expZPow y).natAbs ≤ K_max := hy
      omega
    exact ((Finset.finite_toSet _).image φ).subset hsub
  let SC : Set (Subgroup.zpowers c) := {y | (expZPow y).natAbs ≤ K_max}
  have hSC : SC.Finite := by
    let φ : ℤ → Subgroup.zpowers c := fun k => ⟨c ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩
    have hsub : SC ⊆ φ '' (Finset.Icc (-(K_max : ℤ)) (K_max : ℤ) : Set ℤ) := by
      intro y hy
      refine ⟨expZPow y, ?_, Subtype.ext (expZPow_spec y)⟩
      simp only [Finset.coe_Icc, Set.mem_Icc]
      have : (expZPow y).natAbs ≤ K_max := hy
      omega
    exact ((Finset.finite_toSet _).image φ).subset hsub
  let A_fin : Set (Alpha G a c) := {x | letMag x ≤ K_max}
  have hAfin : A_fin.Finite := by
    have hsub : A_fin ⊆
        ((Set.univ : Set (Fin 2)) ×ˢ (Set.univ : Set Bool)).image (fun p => (.inl (.inl p.1), p.2)) ∪
        ((SA ×ˢ (Set.univ : Set Bool)).image (fun p => (.inl (.inr p.1), p.2)) ∪
        (SC ×ˢ (Set.univ : Set Bool)).image (fun p => (.inr p.1, p.2))) := by
      intro x hx
      rcases x with ⟨s, b⟩
      rcases s with s' | yc
      · rcases s' with i | ya
        · exact Or.inl ⟨(i, b), ⟨trivial, trivial⟩, rfl⟩
        · exact Or.inr (Or.inl ⟨(ya, b), ⟨hx, trivial⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨(yc, b), ⟨hx, trivial⟩, rfl⟩)
    exact (((Set.finite_univ.prod Set.finite_univ).image _).union
      (((hSA.prod Set.finite_univ).image _).union ((hSC.prod Set.finite_univ).image _))).subset hsub
  have _ : Finite A_fin := hAfin.to_subtype
  let L_fin : Set (List (Alpha G a c)) := {l | l.length ≤ L₀ ∧ ∀ x ∈ l, x ∈ A_fin}
  have hLfin : L_fin.Finite := by
    let ψ : (Σ k : Fin (L₀ + 1), Fin k.1 → A_fin) → List (Alpha G a c) :=
      fun ⟨_, g⟩ => List.ofFn (fun i => (g i).1)
    have hsub : L_fin ⊆ Set.range ψ := by
      intro l ⟨hlen, hmem⟩
      refine ⟨⟨⟨l.length, Nat.lt_succ_of_le hlen⟩, fun i => ⟨l.get i, hmem _ (List.get_mem l i)⟩⟩, ?_⟩
      simp [ψ]
    exact (Set.finite_range ψ).subset hsub
  have hRsub : RFin f a c L₀ K_max ⊆ evalW a c '' L_fin := by
    rintro _ ⟨l, hlen, hmag, _, rfl⟩
    exact ⟨l, ⟨hlen, hmag⟩, rfl⟩
  exact (hLfin.image (evalW a c)).subset hRsub

private lemma match_same_coset {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {a c : G}
    {K₁a K₁c K₂ D_poly N₀ Ba Bc : ℕ}
    (hBa_pos : 0 < Ba) (hBc_pos : 0 < Bc)
    (hlin_a : ∀ m : ℕ, m / Ba ≤ wd f 1 (a ^ m) + Ba * wd f 1 a)
    (hlin_c : ∀ m : ℕ, m / Bc ≤ wd f 1 (c ^ m) + Bc * wd f 1 c)
    (hK₁a : ∀ (k : ℤ) (p : G), wd f 1 p + wd f p (a ^ k) = wd f 1 (a ^ k) →
      ∃ j : ℤ, wd f p (a ^ j) ≤ K₁a)
    (hK₁c : ∀ (k : ℤ) (p : G), wd f 1 p + wd f p (c ^ k) = wd f 1 (c ^ k) →
      ∃ j : ℤ, wd f p (c ^ j) ≤ K₁c)
    (hBFT : ∀ (isA₁ isA₂ : Bool) (g₁ g₂ : G) (k₁ k₂ m₁ m₂ : ℤ),
      wd f (g₁ * genAC a c isA₁ ^ k₁) (g₂ * genAC a c isA₂ ^ m₁) ≤ K₂ + D_poly + max K₁a K₁c + 1 →
      wd f (g₁ * genAC a c isA₁ ^ k₂) (g₂ * genAC a c isA₂ ^ m₂) ≤ K₂ + D_poly + max K₁a K₁c + 1 →
      N₀ < (k₂ - k₁).natAbs →
      isA₁ = isA₂ ∧ g₁⁻¹ * g₂ ∈ Subgroup.zpowers (genAC a c isA₁))
    (isA : Bool) (v₁ v₂ : G) (x_j : Alpha G a c)
    (hv_step : v₂ = v₁ * pW f a c (evalLet a c x_j))
    (kt₁ kt₂ : ℤ) (q₁ q₂ : G)
    (hq₁_geod : wd f v₁ q₁ + wd f q₁ v₂ = wd f v₁ v₂)
    (hq₂_geod : wd f v₁ q₂ + wd f q₂ v₂ = wd f v₁ v₂)
    (hq₁_dist : wd f (genAC a c isA ^ kt₁) q₁ ≤ K₂ + D_poly)
    (hq₂_dist : wd f (genAC a c isA ^ kt₂) q₂ ≤ K₂ + D_poly)
    (hgap : max (max (Ba * (2 * (K₂ + D_poly + max K₁a K₁c + 1) + Ba * wd f 1 a + 1))
        (Bc * (2 * (K₂ + D_poly + max K₁a K₁c + 1) + Bc * wd f 1 c + 1))) N₀ <
      (kt₂ - kt₁).natAbs) :
    ∃ y_j : Subgroup.zpowers (genAC a c isA),
      evalLet a c x_j = embAC a c isA y_j ∧ v₁ ∈ Subgroup.zpowers (genAC a c isA) := by
  let K₁ : ℕ := max K₁a K₁c
  let D_side : ℕ := K₂ + D_poly + K₁ + 1
  let M_gen : ℕ := max (Ba * (2 * D_side + Ba * wd f 1 a + 1))
    (Bc * (2 * D_side + Bc * wd f 1 c + 1))
  let s : G := genAC a c isA
  rcases hx_j : x_j with ⟨sj, bj⟩
  rcases sj with sj' | yjc
  · rcases sj' with ij | yja
    · exfalso
      have hshift : wd f v₁ (v₁ * pW f a c (evalLet a c x_j)) =
          wd f 1 (pW f a c (evalLet a c x_j)) := by
        rw [← wd_mul_left f v₁ 1 (pW f a c (evalLet a c x_j)), mul_one]
      have hwd1 : wd f v₁ v₂ ≤ 1 := by
        rw [hv_step, hshift, hx_j]
        have hpe : f (cond bj (FreeGroup.of ij) (FreeGroup.of ij)⁻¹) =
            pW f a c (evalLet a c (.inl (.inl ij), bj)) := by
          cases bj
          · simp only [evalLet, Sum.elim_inl, cond_false, map_inv]; rw [pW_inl_inl]
          · simp only [evalLet, Sum.elim_inl, cond_true]; rw [pW_inl_inl]
        have hle := wd_le_of_eq f (u := 1) (v := pW f a c (evalLet a c (.inl (.inl ij), bj)))
          (by simpa using hpe)
        cases bj <;> simp at hle <;> exact hle
      have h1 : wd f (s ^ kt₁) v₁ ≤ D_side := by
        have ht := wd_triangle f hsurj (s ^ kt₁) q₁ v₁
        have hs1 := wd_symm f hsurj q₁ v₁
        dsimp only [D_side, s] at ht ⊢; omega
      have h2 : wd f (s ^ kt₂) v₁ ≤ D_side := by
        have ht := wd_triangle f hsurj (s ^ kt₂) q₂ v₁
        have hs1 := wd_symm f hsurj q₂ v₁
        dsimp only [D_side, s] at ht ⊢; omega
      have hdiff : wd f 1 (s ^ (kt₂ - kt₁).natAbs) ≤ 2 * D_side := by
        have ht := wd_triangle f hsurj (s ^ kt₁) v₁ (s ^ kt₂)
        have hs2 := wd_symm f hsurj v₁ (s ^ kt₂)
        have heq : wd f (s ^ kt₁) (s ^ kt₂) = wd f 1 (s ^ (kt₂ - kt₁).natAbs) := by
          rw [← wd_mul_left f (s ^ kt₁)⁻¹ (s ^ kt₁) (s ^ kt₂), inv_mul_cancel,
            ← zpow_neg, ← zpow_add, add_comm, ← sub_eq_add_neg, wd_zpow_natAbs f hsurj]
        omega
      let gap : ℕ := (kt₂ - kt₁).natAbs
      cases isA
      · have hlo := hlin_c gap
        have hdiv : gap ≤ Bc * (gap / Bc + 1) := by
          have h1 := Nat.div_add_mod gap Bc
          have h2 := Nat.mod_lt gap hBc_pos
          have h3 : Bc * (gap / Bc + 1) = Bc * (gap / Bc) + Bc := by ring
          omega
        have hstep1 : gap / Bc + 1 ≤ 2 * D_side + Bc * wd f 1 c + 1 := by
          simp only [s, genAC, Bool.false_eq_true, ↓reduceIte, gap] at hdiff hlo ⊢; omega
        have hstep2 : Bc * (gap / Bc + 1) ≤ Bc * (2 * D_side + Bc * wd f 1 c + 1) :=
          Nat.mul_le_mul_left Bc hstep1
        have hM : Bc * (2 * D_side + Bc * wd f 1 c + 1) ≤ M_gen := le_max_right _ _
        have hle_mg : M_gen ≤ max M_gen N₀ := le_max_left _ _
        dsimp only [M_gen, D_side, K₁, gap] at hgap hM hle_mg hstep2 hdiv
        omega
      · have hlo := hlin_a gap
        have hdiv : gap ≤ Ba * (gap / Ba + 1) := by
          have h1 := Nat.div_add_mod gap Ba
          have h2 := Nat.mod_lt gap hBa_pos
          have h3 : Ba * (gap / Ba + 1) = Ba * (gap / Ba) + Ba := by ring
          omega
        have hstep1 : gap / Ba + 1 ≤ 2 * D_side + Ba * wd f 1 a + 1 := by
          simp only [s, genAC, ↓reduceIte, gap] at hdiff hlo ⊢; omega
        have hstep2 : Ba * (gap / Ba + 1) ≤ Ba * (2 * D_side + Ba * wd f 1 a + 1) :=
          Nat.mul_le_mul_left Ba hstep1
        have hM : Ba * (2 * D_side + Ba * wd f 1 a + 1) ≤ M_gen := le_max_left _ _
        have hle_mg : M_gen ≤ max M_gen N₀ := le_max_left _ _
        dsimp only [M_gen, D_side, K₁, gap] at hgap hM hle_mg hstep2 hdiv
        omega
    · let yj : Subgroup.zpowers (genAC a c true) := if bj then yja else yja⁻¹
      have hyj_eval : evalLet a c x_j = embAC a c true yj := by
        rw [hx_j]; cases bj
        · exact (map_inv (embAC a c true) yja).symm
        · rfl
      obtain ⟨kj, hkj⟩ := Subgroup.mem_zpowers_iff.mp yj.2
      have hv2_eq : v₂ = v₁ * a ^ kj := by
        rw [hv_step, hyj_eval, pW_embAC]; exact congrArg (v₁ * ·) hkj.symm
      have hnear_a : ∀ (kt : ℤ) (q : G),
          wd f v₁ q + wd f q v₂ = wd f v₁ v₂ →
          wd f (s ^ kt) q ≤ K₂ + D_poly →
          ∃ m : ℤ, wd f (1 * s ^ kt) (v₁ * a ^ m) ≤ D_side := by
        intro kt q hqg hqd
        have hqg' : wd f 1 (v₁⁻¹ * q) + wd f (v₁⁻¹ * q) (a ^ kj) = wd f 1 (a ^ kj) := by
          rw [hv2_eq] at hqg
          have h1 : wd f 1 (v₁⁻¹ * q) = wd f v₁ q := by
            rw [← wd_mul_left f v₁ 1 _, mul_one, mul_inv_cancel_left]
          have h2 : wd f (v₁⁻¹ * q) (a ^ kj) = wd f q (v₁ * a ^ kj) := by
            rw [← wd_mul_left f v₁ _ (a ^ kj), mul_inv_cancel_left]
          have h3 : wd f 1 (a ^ kj) = wd f v₁ (v₁ * a ^ kj) := by
            rw [← wd_mul_left f v₁ 1 (a ^ kj), mul_one]
          omega
        obtain ⟨m, hm⟩ := hK₁a kj _ hqg'
        refine ⟨m, ?_⟩
        rw [one_mul]
        have ht := wd_triangle f hsurj (s ^ kt) q (v₁ * a ^ m)
        have hqm : wd f q (v₁ * a ^ m) ≤ K₁ := by
          rw [← wd_mul_left f v₁⁻¹ _ _, inv_mul_cancel_left]
          exact hm.trans (le_max_left _ _)
        dsimp only [D_side]; omega
      obtain ⟨m₁, hm₁⟩ := hnear_a kt₁ q₁ hq₁_geod hq₁_dist
      obtain ⟨m₂, hm₂⟩ := hnear_a kt₂ q₂ hq₂_geod hq₂_dist
      have hgap_N₀ : N₀ < (kt₂ - kt₁).natAbs := by
        have := le_max_right M_gen N₀
        dsimp only [M_gen, D_side, K₁] at this hgap; omega
      obtain ⟨hisA_eq, hv_mem⟩ := hBFT isA true 1 v₁ kt₁ kt₂ m₁ m₂ hm₁ hm₂ hgap_N₀
      subst hisA_eq
      exact ⟨yj, hx_j ▸ hyj_eval, by simpa using hv_mem⟩
  · let yj : Subgroup.zpowers (genAC a c false) := if bj then yjc else yjc⁻¹
    have hyj_eval : evalLet a c x_j = embAC a c false yj := by
      rw [hx_j]; cases bj
      · exact (map_inv (embAC a c false) yjc).symm
      · rfl
    obtain ⟨kj, hkj⟩ := Subgroup.mem_zpowers_iff.mp yj.2
    have hv2_eq : v₂ = v₁ * c ^ kj := by
      rw [hv_step, hyj_eval, pW_embAC]; exact congrArg (v₁ * ·) hkj.symm
    have hnear_c : ∀ (kt : ℤ) (q : G),
        wd f v₁ q + wd f q v₂ = wd f v₁ v₂ →
        wd f (s ^ kt) q ≤ K₂ + D_poly →
        ∃ m : ℤ, wd f (1 * s ^ kt) (v₁ * c ^ m) ≤ D_side := by
      intro kt q hqg hqd
      have hqg' : wd f 1 (v₁⁻¹ * q) + wd f (v₁⁻¹ * q) (c ^ kj) = wd f 1 (c ^ kj) := by
        rw [hv2_eq] at hqg
        have h1 : wd f 1 (v₁⁻¹ * q) = wd f v₁ q := by
          rw [← wd_mul_left f v₁ 1 _, mul_one, mul_inv_cancel_left]
        have h2 : wd f (v₁⁻¹ * q) (c ^ kj) = wd f q (v₁ * c ^ kj) := by
          rw [← wd_mul_left f v₁ _ (c ^ kj), mul_inv_cancel_left]
        have h3 : wd f 1 (c ^ kj) = wd f v₁ (v₁ * c ^ kj) := by
          rw [← wd_mul_left f v₁ 1 (c ^ kj), mul_one]
        omega
      obtain ⟨m, hm⟩ := hK₁c kj _ hqg'
      refine ⟨m, ?_⟩
      rw [one_mul]
      have ht := wd_triangle f hsurj (s ^ kt) q (v₁ * c ^ m)
      have hqm : wd f q (v₁ * c ^ m) ≤ K₁ := by
        rw [← wd_mul_left f v₁⁻¹ _ _, inv_mul_cancel_left]
        exact hm.trans (le_max_right _ _)
      dsimp only [D_side]; omega
    obtain ⟨m₁, hm₁⟩ := hnear_c kt₁ q₁ hq₁_geod hq₁_dist
    obtain ⟨m₂, hm₂⟩ := hnear_c kt₂ q₂ hq₂_geod hq₂_dist
    have hgap_N₀ : N₀ < (kt₂ - kt₁).natAbs := by
      have := le_max_right M_gen N₀
      dsimp only [M_gen, D_side, K₁] at this hgap; omega
    obtain ⟨hisA_eq, hv_mem⟩ := hBFT isA false 1 v₁ kt₁ kt₂ m₁ m₂ hm₁ hm₂ hgap_N₀
    subst hisA_eq
    exact ⟨yj, hx_j ▸ hyj_eval, by simpa using hv_mem⟩

private lemma small_loop_fill {G : Type} [Group G] (f : FreeGroup (Fin 2) →* G)
    (hsurj : Function.Surjective f) {δ : ℕ}
    (hδ : ∀ x y z w : G,
      wd f x y + wd f z w ≤ max (wd f x z + wd f y w) (wd f x w + wd f y z) + 2 * δ)
    (hTF : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    {a c : G}
    (hPa : ∀ h : G, ∀ n : ℤ, h ^ n = a → n = 1 ∨ n = -1)
    (hPc : ∀ h : G, ∀ n : ℤ, h ^ n = c → n = 1 ∨ n = -1)
    (hca : ¬ IsConj c a) (hcaInv : ¬ IsConj c a⁻¹) (L₀ : ℕ) :
    ∃ K_max : ℕ, ∀ (L : ℕ), L ≤ L₀ → ∀ l : List (Alpha G a c),
      l.length = L → pW f a c (evalW a c l) = 1 →
      IsRelProd (RFin f a c L₀ K_max) (evalW a c l) L := by
  classical
  have ha : a ≠ 1 := prim_ne_one hPa
  have hc : c ≠ 1 := prim_ne_one hPc
  obtain ⟨K₁a, hK₁a⟩ := cyclic_qc1 f hsurj hδ hTF ha
  obtain ⟨K₁c, hK₁c⟩ := cyclic_qc1 f hsurj hδ hTF hc
  obtain ⟨K₂a, hK₂a⟩ := cyclic_qc2 f hsurj hδ hTF ha
  obtain ⟨K₂c, hK₂c⟩ := cyclic_qc2 f hsurj hδ hTF hc
  let K₁ : ℕ := max K₁a K₁c
  let K₂ : ℕ := max K₂a K₂c
  let D_poly : ℕ := 4 * δ * L₀
  let D_side : ℕ := K₂ + D_poly + K₁ + 1
  obtain ⟨N₀, hBFT⟩ := bounded_fellow_travel f hsurj hδ hTF hPa hPc hca hcaInv D_side
  obtain ⟨Ba, hBa_pos, hlin_a⟩ := linear_growth f hsurj hδ hTF ha
  obtain ⟨Bc, hBc_pos, hlin_c⟩ := linear_growth f hsurj hδ hTF hc
  let M_gen : ℕ := max (Ba * (2 * D_side + Ba * wd f 1 a + 1))
    (Bc * (2 * D_side + Bc * wd f 1 c + 1))
  let K_max : ℕ := L₀ * (max M_gen N₀ + 2)
  refine ⟨K_max, ?_⟩
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro hLL₀ l hlen hp1
    by_cases hL0 : L = 0
    · subst hL0
      have hnil : l = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil; simpa [evalW] using IsRelProd.one (RFin f a c L₀ K_max)
    by_cases hall : ∀ x ∈ l, letMag x ≤ K_max
    · have hmem : evalW a c l ∈ RFin f a c L₀ K_max := ⟨l, by omega, hall, hp1, rfl⟩
      exact (IsRelProd.single hmem).mono (by omega)
    push Not at hall
    obtain ⟨x_big, hx_mem, hx_gt⟩ := hall
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hx_mem
    -- Rotate `l` so that `x_big` sits at the head
    let l₁ := l.take idx
    let l₂ := l.drop idx
    let l' := l₂ ++ l₁
    have hl_eq : l = l₁ ++ l₂ := (List.take_append_drop idx l).symm
    have hpl' : pW f a c (evalW a c l') = 1 := by
      have h1 : pW f a c (evalW a c l₁) * pW f a c (evalW a c l₂) = 1 := by
        rw [← map_mul, ← evalW_append, ← hl_eq, hp1]
      have h2 : pW f a c (evalW a c l₂) * pW f a c (evalW a c l₁) = 1 :=
        mul_eq_one_iff_inv_eq.mpr (mul_eq_one_iff_eq_inv.mp h1).symm
      simpa [l', evalW_append, map_mul] using h2
    rw [hl_eq]
    apply IsRelProd.rotate l₁ l₂
    change IsRelProd (RFin f a c L₀ K_max) (evalW a c l') L
    have hl'_head : ∃ tail : List (Alpha G a c), l' = x_big :: tail := by
      have hdrop : l₂ = l[idx] :: l.drop (idx + 1) := List.drop_eq_getElem_cons hidx_lt
      exact ⟨l.drop (idx + 1) ++ l₁, by simp [l', hdrop, hidx_eq]⟩
    obtain ⟨tail, hl'_eq⟩ := hl'_head
    have htail_len : tail.length = L - 1 := by
      have h1 : l'.length = L := by simp [l', l₁, l₂, hlen]; omega
      rw [hl'_eq] at h1; simp at h1; omega
    -- Extract the coset type `isA` and signed exponent `k` of `x_big`
    have hx_coset : ∃ (isA : Bool) (y₀ : Subgroup.zpowers (genAC a c isA)) (k : ℤ),
        evalLet a c x_big = embAC a c isA y₀ ∧ y₀.1 = genAC a c isA ^ k ∧ K_max < k.natAbs := by
      rcases x_big with ⟨s, b⟩
      rcases s with s' | yc
      · rcases s' with i | ya
        · simp [letMag] at hx_gt
        · let y₀ : Subgroup.zpowers (genAC a c true) := if b then ya else ya⁻¹
          let k : ℤ := if b then expZPow ya else -expZPow ya
          refine ⟨true, y₀, k, ?_, ?_, ?_⟩
          · cases b
            · exact (map_inv (embAC a c true) ya).symm
            · rfl
          · cases b
            · simp only [y₀, k, genAC, Bool.false_eq_true, ↓reduceIte, zpow_neg, expZPow_spec]; rfl
            · simp only [y₀, k, genAC, ↓reduceIte, expZPow_spec]
          · cases b <;> simpa [k, letMag] using hx_gt
      · let y₀ : Subgroup.zpowers (genAC a c false) := if b then yc else yc⁻¹
        let k : ℤ := if b then expZPow yc else -expZPow yc
        refine ⟨false, y₀, k, ?_, ?_, ?_⟩
        · cases b
          · exact (map_inv (embAC a c false) yc).symm
          · rfl
        · cases b
          · simp only [y₀, k, genAC, Bool.false_eq_true, ↓reduceIte, zpow_neg, expZPow_spec]; rfl
          · simp only [y₀, k, genAC, ↓reduceIte, expZPow_spec]
        · cases b <;> simpa [k, letMag] using hx_gt
    obtain ⟨isA, y₀, k, hy₀_eval, hy₀_pow, hk_gt⟩ := hx_coset
    let s : G := genAC a c isA
    have hs_ne : s ≠ 1 := by cases isA <;> [exact hc; exact ha]
    have hL_ge2 : 2 ≤ L := by
      by_contra hlt
      have hL1 : L = 1 := by omega
      have htail_nil : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hl'_eq, htail_nil] at hpl'
      simp only [evalW, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        hy₀_eval, pW_embAC, hy₀_pow] at hpl'
      exact zpow_ne_one_tf hTF hs_ne (by omega) hpl'
    -- Vertices along `l'`: `v j = pW (evalW (l'.take j))`
    let v (j : ℕ) : G := pW f a c (evalW a c (l'.take j))
    have hv0 : v 0 = 1 := by simp [v, evalW]
    have hv1 : v 1 = s ^ k := by
      simp [v, hl'_eq, evalW, hy₀_eval, pW_embAC, hy₀_pow, s]
    have hvL : v L = 1 := by
      have hl'_len : l'.length = L := by rw [hl'_eq]; simp [htail_len]; omega
      simp [v, ← hl'_len, hpl']
    -- Every `s ^ kt` (`0 ≤ t ≤ k.natAbs`) is within `K₂ + D_poly` of some side `r < L - 1` of `tail`
    let kt (t : ℕ) : ℤ := if 0 ≤ k then (t : ℤ) else -(t : ℤ)
    have hmatch : ∀ t : Fin (k.natAbs + 1), ∃ r : Fin (L - 1),
        ∃ q : G, wd f (v (r.1 + 1)) q + wd f q (v (r.1 + 2)) = wd f (v (r.1 + 1)) (v (r.1 + 2)) ∧
          wd f (s ^ kt t.1) q ≤ K₂ + D_poly := by
      intro t
      have ht_le : t.1 ≤ k.natAbs := Nat.lt_succ_iff.mp t.2
      have hnear_seg : ∃ p : G, wd f (s ^ k) p + wd f p 1 = wd f (s ^ k) 1 ∧
          wd f (s ^ kt t.1) p ≤ K₂ := by
        by_cases hk0 : 0 ≤ k
        · have hk_eq : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk0
          have hqc2 : ∃ p : G, wd f 1 p + wd f p (s ^ k.natAbs) = wd f 1 (s ^ k.natAbs) ∧
              wd f (s ^ t.1) p ≤ K₂ := by
            cases isA
            · obtain ⟨p, hp1, hp2⟩ := hK₂c k.natAbs t.1 ht_le
              exact ⟨p, hp1, hp2.trans (le_max_right _ _)⟩
            · obtain ⟨p, hp1, hp2⟩ := hK₂a k.natAbs t.1 ht_le
              exact ⟨p, hp1, hp2.trans (le_max_left _ _)⟩
          obtain ⟨p, hp1, hp2⟩ := hqc2
          refine ⟨p, ?_, ?_⟩
          · rw [← zpow_natCast, hk_eq] at hp1
            have hs1 := wd_symm f hsurj (s ^ k) p
            have hs2 := wd_symm f hsurj p 1
            have hs3 := wd_symm f hsurj (s ^ k) 1
            omega
          · simpa [kt, hk0, zpow_natCast] using hp2
        · have hk_eq : k = -(k.natAbs : ℤ) := by omega
          have hqc2 : ∃ p : G, wd f 1 p + wd f p (s ^ k.natAbs) = wd f 1 (s ^ k.natAbs) ∧
              wd f (s ^ (k.natAbs - t.1)) p ≤ K₂ := by
            cases isA
            · obtain ⟨p, hp1, hp2⟩ := hK₂c k.natAbs (k.natAbs - t.1) (Nat.sub_le _ _)
              exact ⟨p, hp1, hp2.trans (le_max_right _ _)⟩
            · obtain ⟨p, hp1, hp2⟩ := hK₂a k.natAbs (k.natAbs - t.1) (Nat.sub_le _ _)
              exact ⟨p, hp1, hp2.trans (le_max_left _ _)⟩
          obtain ⟨p₀, hp1, hp2⟩ := hqc2
          let p : G := s ^ k * p₀
          have hsk_mul : s ^ k * s ^ k.natAbs = 1 := by
            rw [← zpow_natCast, ← zpow_add]
            have h0 : k + (k.natAbs : ℤ) = 0 := by omega
            rw [h0, zpow_zero]
          have hsk_t : s ^ k * s ^ (k.natAbs - t.1) = s ^ kt t.1 := by
            simp only [kt, hk0, ↓reduceIte]
            rw [← zpow_natCast s (k.natAbs - t.1), ← zpow_add]
            congr 1; omega
          refine ⟨p, ?_, ?_⟩
          · have h1 : wd f (s ^ k) p = wd f 1 p₀ := by
              dsimp only [p]; rw [← wd_mul_left f (s ^ k) 1 p₀, mul_one]
            have h2 : wd f p 1 = wd f p₀ (s ^ k.natAbs) := by
              dsimp only [p]; rw [← hsk_mul, wd_mul_left]
            have h3 : wd f (s ^ k) 1 = wd f 1 (s ^ k.natAbs) := by
              calc
                wd f (s ^ k) 1 = wd f (s ^ k * 1) (s ^ k * s ^ k.natAbs) := by
                  rw [mul_one, hsk_mul]
                _ = wd f 1 (s ^ k.natAbs) := wd_mul_left f (s ^ k) 1 (s ^ k.natAbs)
            omega
          · rw [← hsk_t]; dsimp only [p]; rw [wd_mul_left]; exact hp2
      obtain ⟨p, hp_geod, hsp⟩ := hnear_seg
      let wChain (r : ℕ) : G := v (r + 1)
      have hw0 : wChain 0 = s ^ k := hv1
      have hwM : wChain (L - 1) = 1 := by
        dsimp only [wChain]
        have : L - 1 + 1 = L := by omega
        rw [this, hvL]
      obtain ⟨r, hr_lt, q, hpq, hqg⟩ := wd_thin_chain f hsurj hδ (L - 1) wChain (by omega) p
        (by rw [hw0, hwM]; exact hp_geod)
      have htri := wd_triangle f hsurj (s ^ kt t.1) p q
      have hD : 4 * δ * (L - 1 - 1) ≤ D_poly := Nat.mul_le_mul_left (4 * δ) (by omega)
      exact ⟨⟨r, hr_lt⟩, q, hqg, by omega⟩
    choose rOf qOf hqOf_geod hqOf_dist using hmatch
    -- Pigeonhole on `rOf : Fin (k.natAbs + 1) → Fin (L - 1)`
    have hpig : ∃ r₀ : Fin (L - 1),
        max M_gen N₀ + 2 ≤ (Finset.univ.filter fun t : Fin (k.natAbs + 1) => rOf t = r₀).card := by
      by_contra hnone
      push Not at hnone
      have hsum : ∑ r₀ : Fin (L - 1),
          (Finset.univ.filter fun t : Fin (k.natAbs + 1) => rOf t = r₀).card = k.natAbs + 1 := by
        have h1 := Finset.card_eq_sum_card_fiberwise (f := rOf)
          (s := (Finset.univ : Finset (Fin (k.natAbs + 1))))
          (t := (Finset.univ : Finset (Fin (L - 1)))) (fun _ _ => Finset.mem_univ _)
        simpa using h1.symm
      have hle_sum : ∑ r₀ : Fin (L - 1),
          (Finset.univ.filter fun t : Fin (k.natAbs + 1) => rOf t = r₀).card ≤
          (L - 1) * (max M_gen N₀ + 1) := by
        calc
          _ ≤ ∑ _r₀ : Fin (L - 1), (max M_gen N₀ + 1) :=
            Finset.sum_le_sum fun r₀ _ => by have := hnone r₀; omega
          _ = (L - 1) * (max M_gen N₀ + 1) := by simp
      have hL_le : (L - 1) * (max M_gen N₀ + 1) ≤ L₀ * (max M_gen N₀ + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    obtain ⟨r₀, hr₀_card⟩ := hpig
    let F : Finset (Fin (k.natAbs + 1)) := Finset.univ.filter fun t => rOf t = r₀
    have hF_card : max M_gen N₀ + 2 ≤ F.card := hr₀_card
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
    let t₁ : Fin (k.natAbs + 1) := F.min' hF_ne
    let t₂ : Fin (k.natAbs + 1) := F.max' hF_ne
    have ht₁_mem : t₁ ∈ F := Finset.min'_mem F hF_ne
    have ht₂_mem : t₂ ∈ F := Finset.max'_mem F hF_ne
    have ht_gap : max M_gen N₀ < t₂.1 - t₁.1 := by
      have hsub : F.image Fin.val ⊆ Finset.Icc t₁.1 t₂.1 := by
        intro n hn
        obtain ⟨t, htF, rfl⟩ := Finset.mem_image.mp hn
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le F t htF, Finset.le_max' F t htF⟩
      have hcard_img : F.card = (F.image Fin.val).card :=
        (Finset.card_image_of_injective F Fin.val_injective).symm
      have hcard_icc : (Finset.Icc t₁.1 t₂.1).card = t₂.1 + 1 - t₁.1 := Nat.card_Icc t₁.1 t₂.1
      have hle := Finset.card_le_card hsub
      have ht12 : t₁.1 ≤ t₂.1 := Finset.min'_le F t₂ ht₂_mem
      omega
    have hr₁ : rOf t₁ = r₀ := (Finset.mem_filter.mp ht₁_mem).2
    have hr₂ : rOf t₂ = r₀ := (Finset.mem_filter.mp ht₂_mem).2
    have hq₁_geod := hr₁ ▸ hqOf_geod t₁
    have hq₂_geod := hr₂ ▸ hqOf_geod t₂
    have hq₁_dist := hqOf_dist t₁
    have hq₂_dist := hqOf_dist t₂
    -- Look at `x_j = tail[r₀.1]`
    have hr₀_tail : r₀.1 < tail.length := by omega
    let x_j : Alpha G a c := tail[r₀.1]'hr₀_tail
    have hv_step : v (r₀.1 + 2) = v (r₀.1 + 1) * pW f a c (evalLet a c x_j) := by
      have htake : l'.take (r₀.1 + 2) = l'.take (r₀.1 + 1) ++ [x_j] := by
        rw [hl'_eq, List.take_succ_cons, List.take_succ_cons,
          List.take_succ_eq_append_getElem hr₀_tail]
        simp [x_j]
      dsimp only [v]
      rw [htake, evalW_append, map_mul]
      simp [evalW]
    -- Show `x_j` MUST be a coset letter of the SAME type `isA` with `v (r₀.1 + 1) ∈ ⟨s⟩`
    have hkt_abs : (kt t₂.1 - kt t₁.1).natAbs = t₂.1 - t₁.1 := by
      have ht12 : t₁.1 ≤ t₂.1 := Finset.min'_le F t₂ ht₂_mem
      by_cases hk0 : 0 ≤ k <;> simp only [kt, hk0, ↓reduceIte] <;> omega
    have hsame : ∃ y_j : Subgroup.zpowers (genAC a c isA),
        evalLet a c x_j = embAC a c isA y_j ∧ v (r₀.1 + 1) ∈ Subgroup.zpowers s :=
      match_same_coset f hsurj hBa_pos hBc_pos hlin_a hlin_c hK₁a hK₁c hBFT
        isA (v (r₀.1 + 1)) (v (r₀.1 + 2)) x_j hv_step (kt t₁.1) (kt t₂.1) (qOf t₁) (qOf t₂)
        hq₁_geod hq₂_geod hq₁_dist hq₂_dist (by rw [hkt_abs]; exact ht_gap)
    obtain ⟨y_j, hyj_eval, hv_mem⟩ := hsame
    -- Decompose `l' = [x_big] ++ u ++ [x_j] ++ v_rest`
    let u := tail.take r₀.1
    let v_rest := tail.drop (r₀.1 + 1)
    have htail_split : tail = u ++ [x_j] ++ v_rest := by
      have h1 : tail = tail.take r₀.1 ++ tail.drop r₀.1 := (List.take_append_drop r₀.1 tail).symm
      rw [h1, List.drop_eq_getElem_cons hr₀_tail]
      simp [u, v_rest, x_j]
    have hl'_split : l' = [x_big] ++ u ++ [x_j] ++ v_rest := by
      rw [hl'_eq, htail_split]; simp [List.append_assoc]
    have hlen_uv : u.length + v_rest.length + 2 = L := by
      have h1 := congrArg List.length htail_split
      simp only [List.length_append, List.length_cons, List.length_nil] at h1
      omega
    have hu_mem : pW f a c (evalW a c u) ∈ Subgroup.zpowers (genAC a c isA) := by
      have hv_eq : v (r₀.1 + 1) = y₀.1 * pW f a c (evalW a c u) := by
        dsimp only [v]
        rw [hl'_eq, List.take_succ_cons]
        simp only [evalW, List.map_cons, List.prod_cons, map_mul, hy₀_eval, pW_embAC]
        rfl
      have hmul : y₀.1⁻¹ * v (r₀.1 + 1) = pW f a c (evalW a c u) := by
        rw [hv_eq, inv_mul_cancel_left]
      rw [← hmul]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ y₀.2) hv_mem
    let y_u : Subgroup.zpowers (genAC a c isA) := ⟨pW f a c (evalW a c u), hu_mem⟩
    by_cases hu0 : u = []
    · -- Case 1: `u = []`, merge `x_big` and `x_j` into a single coset letter
      let l_new := [mkCosetLet a c isA (y₀ * y_j)] ++ v_rest
      have heval_eq : evalW a c l' = evalW a c l_new := by
        rw [hl'_split, hu0]
        simp [l_new, evalW, hy₀_eval, hyj_eval, evalLet_mkCosetLet, map_mul, mul_assoc]
      rw [heval_eq]
      have hl_new_p : pW f a c (evalW a c l_new) = 1 := by rw [← heval_eq]; exact hpl'
      have hl_new_len : l_new.length = L - 1 := by
        simp only [l_new, List.length_append, List.length_cons, List.length_nil]
        simp [hu0] at hlen_uv; omega
      exact (ih (L - 1) (by omega) (by omega) l_new hl_new_len hl_new_p).mono (by omega)
    · by_cases hv0' : v_rest = []
      · -- Case 2: `v_rest = []`, rotate `[x_j]` to front and merge `x_j` and `x_big`
        have hl'_rot : l' = ([x_big] ++ u) ++ [x_j] := by rw [hl'_split, hv0']; simp
        rw [hl'_rot]
        apply IsRelProd.rotate ([x_big] ++ u) [x_j]
        let l_new := [mkCosetLet a c isA (y_j * y₀)] ++ u
        have heval_eq : evalW a c ([x_j] ++ ([x_big] ++ u)) = evalW a c l_new := by
          simp only [l_new, evalW_append, evalW_singleton, hy₀_eval, hyj_eval,
            evalLet_mkCosetLet, map_mul]
          group
        rw [heval_eq]
        have hl_new_p : pW f a c (evalW a c l_new) = 1 := by
          rw [← heval_eq]
          have h1 : pW f a c (evalW a c ([x_big] ++ u)) * pW f a c (evalW a c [x_j]) = 1 := by
            rw [← map_mul, ← evalW_append, ← hl'_rot, hpl']
          have h2 : pW f a c (evalW a c [x_j]) * pW f a c (evalW a c ([x_big] ++ u)) = 1 :=
            mul_eq_one_iff_inv_eq.mpr (mul_eq_one_iff_eq_inv.mp h1).symm
          rw [evalW_append, map_mul]
          exact h2
        have hl_new_len : l_new.length = L - 1 := by
          simp only [l_new, List.length_append, List.length_cons, List.length_nil]
          simp [hv0'] at hlen_uv; omega
        exact (ih (L - 1) (by omega) (by omega) l_new hl_new_len hl_new_p).mono (by omega)
      · -- Case 3: both `u ≠ []` and `v_rest ≠ []`, split into two strictly shorter loops
        have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu0
        have hv_pos : 0 < v_rest.length := List.length_pos_of_ne_nil hv0'
        let l_A := u ++ [mkCosetLet a c isA y_u⁻¹]
        let l_B := [mkCosetLet a c isA (y₀ * y_u * y_j)] ++ v_rest
        have hlA_len : l_A.length = u.length + 1 := by simp [l_A]
        have hlB_len : l_B.length = v_rest.length + 1 := by simp [l_B]
        have hlA_p : pW f a c (evalW a c l_A) = 1 := by
          simp only [l_A, evalW_append, evalW_singleton, map_mul, evalLet_mkCosetLet_inv,
            map_inv, pW_embAC]
          exact mul_inv_cancel _
        have heval_decomp : evalW a c l' =
            (embAC a c isA y₀ * evalW a c l_A * (embAC a c isA y₀)⁻¹) * evalW a c l_B := by
          rw [hl'_split]
          simp only [l_A, l_B, evalW_append, evalW_singleton, hy₀_eval, hyj_eval,
            evalLet_mkCosetLet, map_mul, map_inv]
          group
        have hlB_p : pW f a c (evalW a c l_B) = 1 := by
          have h1 := congrArg (pW f a c) heval_decomp
          rw [hpl', map_mul, map_mul, map_mul, map_inv, hlA_p] at h1
          simpa using h1.symm
        have hihA := ih l_A.length (by omega) (by omega) l_A rfl hlA_p
        have hihB := ih l_B.length (by omega) (by omega) l_B rfl hlB_p
        rw [heval_decomp]
        exact ((hihA.conj (embAC a c isA y₀)).mul hihB).mono (by omega)

private theorem rh2_of_hyperbolic :
    OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1.H3]
  intro G _ f hsurj hFP hTF _ c hPa hPc hca hcaInv
  obtain ⟨δ, hδ⟩ := hFP
  let a : G := f (FreeGroup.of 0)
  have ha : a ≠ 1 := prim_ne_one hPa
  have hc : c ≠ 1 := prim_ne_one hPc
  obtain ⟨δ_rel, hδ_rel⟩ := drel_four_point f hsurj a c hδ hTF ha hc
  let L₀ : ℕ := 8 * δ_rel + 3
  obtain ⟨K_max, hfill⟩ := small_loop_fill f hsurj hδ hTF hPa hPc hca hcaInv L₀
  let R : Set (WProd G a c) := RFin f a c L₀ K_max
  refine ⟨2, fun i => f (FreeGroup.of i), R, L₀, ?_, ?_, ?_, ?_⟩
  · -- Surjectivity of `pW f a c`
    intro g
    obtain ⟨s, hs⟩ := hsurj g
    exact ⟨Monoid.Coprod.inl (Monoid.Coprod.inl s), (pW_inl_inl f a c s).trans hs⟩
  · -- Finiteness of `R`
    exact RFin_finite f a c hTF ha hc L₀ K_max
  · -- `∀ r ∈ R, p r = 1`
    rintro _ ⟨l, _, _, hp1, rfl⟩
    exact hp1
  · -- Linear relative Dehn function
    intro l hpw
    have hshort : IsRelProd (RShort f a c L₀) (evalW a c l) l.length :=
      dehn_reduce f hsurj a c hδ_rel l.length l rfl hpw
    have hexpand : ∀ r ∈ RShort f a c L₀, IsRelProd R r L₀ := by
      rintro _ ⟨l₀, hl₀_len, hl₀_p, rfl⟩
      exact (hfill l₀.length hl₀_len l₀ rfl hl₀_p).mono hl₀_len
    exact hshort.expand hexpand

end OMA.P_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1.H3 :=
  OMA.P_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H1_R1_H3.rh2_of_hyperbolic
