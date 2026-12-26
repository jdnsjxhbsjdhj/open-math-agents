import OMAReductions.R_mo_458772_R1_H3_R1
import Mathlib

/-!
Sub-reduction of `mo-458772.R1.H3.R1.H1` (every finite simple group of `ℂ`-automorphisms of a
first Weyl division algebra `D` stabilizes a Weyl rational subfield `ℂ(t)`) into four structured
hypotheses splitting the abelian (prime-order cyclic) and non-abelian finite simple cases:

- `H1`: every prime-order `ℂ`-automorphism of `D` preserves a generating first Weyl subalgebra
  `ℂ⟨x, d⟩ ⊆ D`.
- `H2`: every prime-order `ℂ`-automorphism preserving a generating first Weyl subalgebra stabilizes
  a Weyl rational subfield `ℂ(t)` (the Dixmier / Makar-Limanov / Alev-Dumas theorem).
- `H3`: every non-abelian finite simple subgroup `G ≤ Aut_ℂ(D)` preserves a generating
  3-dimensional `sl_2(ℂ)`-Lie subalgebra `span_ℂ {e, h, f} ⊆ D`.
- `H4`: every subgroup `G ≤ Aut_ℂ(D)` preserving a generating 3-dimensional `sl_2(ℂ)`-Lie
  subalgebra stabilizes a Weyl rational subfield `ℂ(t)` (via the Casimir element and Möbius action
  of `Aut(sl_2(ℂ)) ≅ PSL_2(ℂ)` on `u = (1/2) e⁻¹ (h - c)`).

Inside `main`, we classify finite abelian simple groups as cyclic of prime order and prove closure
of the rational subfield `ℂ(t)` under positive powers of any `ℂ`-automorphism stabilizing `t`,
reducing `OMA.R_mo_458772_R1_H3_R1.H1` cleanly to `H1 → H2 → H3 → H4`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_458772_R1_H3_R1_H1_R1
open OMA.S_mo_458772

/-- Every prime-order `ℂ`-automorphism of a first Weyl division algebra preserves a generating
first Weyl subalgebra `ℂ⟨x, d⟩`. -/
def H1 : Prop :=
  ∀ (D : Type) [DivisionRing D] [Algebra ℂ D], IsFirstWeylDivisionAlgebra D →
  ∀ (g : D ≃ₐ[ℂ] D) (p : ℕ), Nat.Prime p → g ^ p = 1 → g ≠ 1 →
    ∃ x d : D, d * x - x * d = 1 ∧
      (∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({x, d} : Set D),
        ∃ b ∈ Algebra.adjoin ℂ ({x, d} : Set D), b ≠ 0 ∧ z = a * b⁻¹) ∧
      g x ∈ Algebra.adjoin ℂ ({x, d} : Set D) ∧
      g d ∈ Algebra.adjoin ℂ ({x, d} : Set D)

/-- Every prime-order `ℂ`-automorphism of a first Weyl division algebra preserving a generating
first Weyl subalgebra stabilizes a Weyl rational subfield `ℂ(t)`. -/
def H2 : Prop :=
  ∀ (D : Type) [DivisionRing D] [Algebra ℂ D],
  ∀ (g : D ≃ₐ[ℂ] D) (p : ℕ), Nat.Prime p → g ^ p = 1 → g ≠ 1 →
  ∀ (x d : D), d * x - x * d = 1 →
    (∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({x, d} : Set D),
      ∃ b ∈ Algebra.adjoin ℂ ({x, d} : Set D), b ≠ 0 ∧ z = a * b⁻¹) →
    g x ∈ Algebra.adjoin ℂ ({x, d} : Set D) →
    g d ∈ Algebra.adjoin ℂ ({x, d} : Set D) →
    ∃ t s : D, s * t - t * s = 1 ∧
      (∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({t, s} : Set D),
        ∃ b ∈ Algebra.adjoin ℂ ({t, s} : Set D), b ≠ 0 ∧ z = a * b⁻¹) ∧
      ∃ u v : Polynomial ℂ, Polynomial.aeval t v ≠ 0 ∧
        g t = Polynomial.aeval t u * (Polynomial.aeval t v)⁻¹

/-- Every non-abelian finite simple group of `ℂ`-automorphisms of a first Weyl division algebra
preserves a generating 3-dimensional `sl_2(ℂ)`-Lie subalgebra `span_ℂ {e, h, f}`. -/
def H3 : Prop :=
  ∀ (D : Type) [DivisionRing D] [Algebra ℂ D], IsFirstWeylDivisionAlgebra D →
  ∀ (G : Subgroup (D ≃ₐ[ℂ] D)) [Finite G], IsSimpleGroup G →
    (∃ a b : G, a * b ≠ b * a) →
    ∃ e h f : D,
      h * e - e * h = 2 * e ∧
      h * f - f * h = -(2 * f) ∧
      e * f - f * e = h ∧
      (∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({e, h, f} : Set D),
        ∃ b ∈ Algebra.adjoin ℂ ({e, h, f} : Set D), b ≠ 0 ∧ z = a * b⁻¹) ∧
      ∀ g : G,
        (∃ c₁ c₂ c₃ : ℂ, (g : D ≃ₐ[ℂ] D) e =
          algebraMap ℂ D c₁ * e + algebraMap ℂ D c₂ * h + algebraMap ℂ D c₃ * f) ∧
        (∃ c₁ c₂ c₃ : ℂ, (g : D ≃ₐ[ℂ] D) h =
          algebraMap ℂ D c₁ * e + algebraMap ℂ D c₂ * h + algebraMap ℂ D c₃ * f) ∧
        (∃ c₁ c₂ c₃ : ℂ, (g : D ≃ₐ[ℂ] D) f =
          algebraMap ℂ D c₁ * e + algebraMap ℂ D c₂ * h + algebraMap ℂ D c₃ * f)

/-- Every subgroup of `ℂ`-automorphisms of a first Weyl division algebra preserving a generating
3-dimensional `sl_2(ℂ)`-Lie subalgebra stabilizes a Weyl rational subfield `ℂ(t)`. -/
def H4 : Prop :=
  ∀ (D : Type) [DivisionRing D] [Algebra ℂ D], IsFirstWeylDivisionAlgebra D →
  ∀ (G : Subgroup (D ≃ₐ[ℂ] D)),
  ∀ (e h f : D),
    h * e - e * h = 2 * e →
    h * f - f * h = -(2 * f) →
    e * f - f * e = h →
    (∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({e, h, f} : Set D),
      ∃ b ∈ Algebra.adjoin ℂ ({e, h, f} : Set D), b ≠ 0 ∧ z = a * b⁻¹) →
    (∀ g : G,
      (∃ c₁ c₂ c₃ : ℂ, (g : D ≃ₐ[ℂ] D) e =
        algebraMap ℂ D c₁ * e + algebraMap ℂ D c₂ * h + algebraMap ℂ D c₃ * f) ∧
      (∃ c₁ c₂ c₃ : ℂ, (g : D ≃ₐ[ℂ] D) h =
        algebraMap ℂ D c₁ * e + algebraMap ℂ D c₂ * h + algebraMap ℂ D c₃ * f) ∧
      (∃ c₁ c₂ c₃ : ℂ, (g : D ≃ₐ[ℂ] D) f =
        algebraMap ℂ D c₁ * e + algebraMap ℂ D c₂ * h + algebraMap ℂ D c₃ * f)) →
    ∃ t s : D, s * t - t * s = 1 ∧
      (∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({t, s} : Set D),
        ∃ b ∈ Algebra.adjoin ℂ ({t, s} : Set D), b ≠ 0 ∧ z = a * b⁻¹) ∧
      ∀ g : G, ∃ p q : Polynomial ℂ, Polynomial.aeval t q ≠ 0 ∧
        (g : D ≃ₐ[ℂ] D) t = Polynomial.aeval t p * (Polynomial.aeval t q)⁻¹

section Helpers

private def ratSet {D : Type*} [DivisionRing D] [Algebra ℂ D] (t : D) : Set D :=
  {z | ∃ p q : Polynomial ℂ, Polynomial.aeval t q ≠ 0 ∧
    z = Polynomial.aeval t p * (Polynomial.aeval t q)⁻¹}

private lemma aeval_comm {D : Type*} [Ring D] [Algebra ℂ D] (t : D) (p q : Polynomial ℂ) :
    Polynomial.aeval t p * Polynomial.aeval t q = Polynomial.aeval t q * Polynomial.aeval t p := by
  rw [← map_mul, mul_comm, map_mul]

private lemma aeval_comm_inv {D : Type*} [DivisionRing D] [Algebra ℂ D] (t : D)
    (p q : Polynomial ℂ) :
    Polynomial.aeval t p * (Polynomial.aeval t q)⁻¹ =
      (Polynomial.aeval t q)⁻¹ * Polynomial.aeval t p := by
  by_cases hq : Polynomial.aeval t q = 0
  · simp [hq]
  · have h1 : Polynomial.aeval t q * Polynomial.aeval t p =
        Polynomial.aeval t p * Polynomial.aeval t q := aeval_comm t q p
    calc Polynomial.aeval t p * (Polynomial.aeval t q)⁻¹
        = (Polynomial.aeval t q)⁻¹ * (Polynomial.aeval t q * Polynomial.aeval t p) *
            (Polynomial.aeval t q)⁻¹ := by
          rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
      _ = (Polynomial.aeval t q)⁻¹ * (Polynomial.aeval t p * Polynomial.aeval t q) *
            (Polynomial.aeval t q)⁻¹ := by rw [h1]
      _ = (Polynomial.aeval t q)⁻¹ * Polynomial.aeval t p := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hq, mul_one]

private lemma ratSet_aeval {D : Type*} [DivisionRing D] [Algebra ℂ D] (t : D) (p : Polynomial ℂ) :
    Polynomial.aeval t p ∈ ratSet t :=
  ⟨p, 1, by simp, by simp⟩

private lemma ratSet_zero {D : Type*} [DivisionRing D] [Algebra ℂ D] (t : D) :
    (0 : D) ∈ ratSet t := by
  simpa using ratSet_aeval t 0

private lemma ratSet_one {D : Type*} [DivisionRing D] [Algebra ℂ D] (t : D) :
    (1 : D) ∈ ratSet t := by
  simpa using ratSet_aeval t 1

private lemma ratSet_algebraMap {D : Type*} [DivisionRing D] [Algebra ℂ D] (t : D) (c : ℂ) :
    algebraMap ℂ D c ∈ ratSet t := by
  simpa using ratSet_aeval t (Polynomial.C c)

private lemma ratSet_t {D : Type*} [DivisionRing D] [Algebra ℂ D] (t : D) :
    t ∈ ratSet t := by
  simpa using ratSet_aeval t Polynomial.X

private lemma ratSet_add {D : Type*} [DivisionRing D] [Algebra ℂ D] {t a b : D}
    (ha : a ∈ ratSet t) (hb : b ∈ ratSet t) : a + b ∈ ratSet t := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := ha
  obtain ⟨p₂, q₂, hq₂, rfl⟩ := hb
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
  rw [map_add, map_mul, map_mul, map_mul, mul_inv_rev, add_mul]
  congr 1
  · rw [← mul_assoc, mul_assoc (Polynomial.aeval t p₁), mul_inv_cancel₀ hq₂, mul_one]
  · calc Polynomial.aeval t p₂ * (Polynomial.aeval t q₂)⁻¹
        = Polynomial.aeval t p₂ * (Polynomial.aeval t q₂)⁻¹ *
            (Polynomial.aeval t q₁ * (Polynomial.aeval t q₁)⁻¹) := by
          rw [mul_inv_cancel₀ hq₁, mul_one]
      _ = Polynomial.aeval t p₂ * Polynomial.aeval t q₁ *
            ((Polynomial.aeval t q₂)⁻¹ * (Polynomial.aeval t q₁)⁻¹) := by
          rw [← mul_assoc, mul_assoc (Polynomial.aeval t p₂),
            ← aeval_comm_inv t q₁ q₂, ← mul_assoc, mul_assoc]

private lemma ratSet_mul {D : Type*} [DivisionRing D] [Algebra ℂ D] {t a b : D}
    (ha : a ∈ ratSet t) (hb : b ∈ ratSet t) : a * b ∈ ratSet t := by
  obtain ⟨p₁, q₁, hq₁, rfl⟩ := ha
  obtain ⟨p₂, q₂, hq₂, rfl⟩ := hb
  refine ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
  rw [map_mul, map_mul, mul_inv_rev]
  calc Polynomial.aeval t p₁ * (Polynomial.aeval t q₁)⁻¹ *
          (Polynomial.aeval t p₂ * (Polynomial.aeval t q₂)⁻¹)
      = Polynomial.aeval t p₁ * ((Polynomial.aeval t q₁)⁻¹ * Polynomial.aeval t p₂) *
          (Polynomial.aeval t q₂)⁻¹ := by simp only [mul_assoc]
    _ = Polynomial.aeval t p₁ * (Polynomial.aeval t p₂ * (Polynomial.aeval t q₁)⁻¹) *
          (Polynomial.aeval t q₂)⁻¹ := by rw [← aeval_comm_inv t p₂ q₁]
    _ = Polynomial.aeval t p₁ * Polynomial.aeval t p₂ *
          ((Polynomial.aeval t q₂)⁻¹ * (Polynomial.aeval t q₁)⁻¹) := by
          have hinv : (Polynomial.aeval t q₁)⁻¹ * (Polynomial.aeval t q₂)⁻¹ =
              (Polynomial.aeval t q₂)⁻¹ * (Polynomial.aeval t q₁)⁻¹ := by
            rw [← mul_inv_rev, ← mul_inv_rev, aeval_comm t q₂ q₁]
          rw [mul_assoc, mul_assoc, hinv, ← mul_assoc]

private lemma ratSet_pow {D : Type*} [DivisionRing D] [Algebra ℂ D] {t a : D}
    (ha : a ∈ ratSet t) : ∀ n : ℕ, a ^ n ∈ ratSet t
  | 0 => by simpa using ratSet_one t
  | n + 1 => by
    rw [pow_succ]
    exact ratSet_mul (ratSet_pow ha n) ha

private lemma ratSet_inv {D : Type*} [DivisionRing D] [Algebra ℂ D] {t a : D}
    (ha : a ∈ ratSet t) : a⁻¹ ∈ ratSet t := by
  by_cases ha0 : a = 0
  · rw [ha0, inv_zero]; exact ratSet_zero t
  · obtain ⟨p, q, hq, rfl⟩ := ha
    have hp : Polynomial.aeval t p ≠ 0 := by
      intro hp0; exact ha0 (by simp [hp0])
    refine ⟨q, p, hp, ?_⟩
    rw [mul_inv_rev, inv_inv]

private lemma ratSet_aeval_mem {D : Type*} [DivisionRing D] [Algebra ℂ D] {t y : D}
    (hy : y ∈ ratSet t) (p : Polynomial ℂ) : Polynomial.aeval y p ∈ ratSet t := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add]
    exact ratSet_add ihp ihq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact ratSet_mul (ratSet_algebraMap t a) (ratSet_pow hy n)

private lemma algEquiv_map_aeval {D : Type*} [DivisionRing D] [Algebra ℂ D]
    (g : D ≃ₐ[ℂ] D) (t : D) (p : Polynomial ℂ) :
    g (Polynomial.aeval t p) = Polynomial.aeval (g t) p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow, AlgEquiv.commutes]

private lemma ratSet_map_mem {D : Type*} [DivisionRing D] [Algebra ℂ D]
    (g : D ≃ₐ[ℂ] D) {t z : D} (hgt : g t ∈ ratSet t) (hz : z ∈ ratSet t) :
    g z ∈ ratSet t := by
  obtain ⟨p, q, _, rfl⟩ := hz
  rw [map_mul, map_inv₀, algEquiv_map_aeval, algEquiv_map_aeval]
  exact ratSet_mul (ratSet_aeval_mem hgt p) (ratSet_inv (ratSet_aeval_mem hgt q))

private lemma ratSet_pow_apply_t {D : Type*} [DivisionRing D] [Algebra ℂ D]
    (g : D ≃ₐ[ℂ] D) {t : D} (hgt : g t ∈ ratSet t) :
    ∀ k : ℕ, (g ^ k) t ∈ ratSet t
  | 0 => by simpa using ratSet_t t
  | k + 1 => by
    have hstep : (g ^ (k + 1)) t = g ((g ^ k) t) := by
      rw [pow_succ', AlgEquiv.mul_apply]
    rw [hstep]
    exact ratSet_map_mem g hgt (ratSet_pow_apply_t g hgt k)

private lemma exists_prime_order_generator {G : Type*} [Group G] [Finite G]
    (hG : IsSimpleGroup G) (hab : ∀ a b : G, a * b = b * a) :
    ∃ (g₀ : G) (p : ℕ), Nat.Prime p ∧ g₀ ^ p = 1 ∧ g₀ ≠ 1 ∧
      ∀ x : G, ∃ k : ℕ, x = g₀ ^ k := by
  have : IsSimpleGroup G := hG
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  have hnorm : ∀ H : Subgroup G, H.Normal := fun H =>
    ⟨fun n hn g => by rw [hab g n, mul_inv_cancel_right]; exact hn⟩
  have htop : Subgroup.zpowers g₀ = ⊤ := by
    have hne : Subgroup.zpowers g₀ ≠ ⊥ := by
      intro hbot
      have hmem : g₀ ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_zpowers g₀
      exact hg₀ (Subgroup.mem_bot.mp hmem)
    exact (hG.eq_bot_or_eq_top_of_normal _ (hnorm _)).resolve_left hne
  let p : ℕ := orderOf g₀
  have hfin : IsOfFinOrder g₀ := isOfFinOrder_of_finite g₀
  have hp_pos : 0 < p := hfin.orderOf_pos
  have hp_pow : g₀ ^ p = 1 := pow_orderOf_eq_one g₀
  have hp_ne1 : p ≠ 1 := by
    intro h1
    have : g₀ ^ 1 = 1 := h1 ▸ hp_pow
    simpa using hg₀ (by simpa using this)
  have hp_ge2 : 2 ≤ p := by omega
  have hp_prime : Nat.Prime p := by
    rw [Nat.prime_def_lt']
    refine ⟨hp_ge2, ?_⟩
    intro m hm2 hmlt hdvd
    obtain ⟨k, hpk⟩ := hdvd
    have hk_pos : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      rw [this, mul_zero] at hpk
      omega
    have hk_lt : k < p := by nlinarith
    let K : Subgroup G := Subgroup.zpowers (g₀ ^ m)
    have hK_ne_bot : K ≠ ⊥ := by
      intro hbot
      have hmem : g₀ ^ m ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_zpowers (g₀ ^ m)
      have h1 : g₀ ^ m = 1 := Subgroup.mem_bot.mp hmem
      have hpdvd : p ∣ m := orderOf_dvd_iff_pow_eq_one.mpr h1
      have hle : p ≤ m := Nat.le_of_dvd (by omega) hpdvd
      omega
    have hK_top : K = ⊤ :=
      (hG.eq_bot_or_eq_top_of_normal K (hnorm K)).resolve_left hK_ne_bot
    have hg₀_mem : g₀ ∈ K := hK_top ▸ Subgroup.mem_top g₀
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hg₀_mem
    have hmk : (g₀ ^ m) ^ k = 1 := by
      rw [← pow_mul, ← hpk, hp_pow]
    have hg₀k : g₀ ^ k = 1 := by
      calc g₀ ^ k = ((g₀ ^ m) ^ j) ^ k := by rw [hj]
        _ = (g₀ ^ m) ^ (j * (k : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
        _ = (g₀ ^ m) ^ ((k : ℤ) * j) := by rw [mul_comm]
        _ = ((g₀ ^ m) ^ (k : ℤ)) ^ j := by rw [zpow_mul]
        _ = ((g₀ ^ m) ^ k) ^ j := by rw [zpow_natCast]
        _ = (1 : G) ^ j := by rw [hmk]
        _ = 1 := one_zpow j
    have hpdvd : p ∣ k := orderOf_dvd_iff_pow_eq_one.mpr hg₀k
    have hle : p ≤ k := Nat.le_of_dvd hk_pos hpdvd
    omega
  refine ⟨g₀, p, hp_prime, hp_pow, hg₀, ?_⟩
  intro x
  have hx : x ∈ Subgroup.zpowers g₀ := htop ▸ Subgroup.mem_top x
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hp_zpos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp_pos
  have hmod_nonneg : 0 ≤ j % (p : ℤ) := Int.emod_nonneg j (ne_of_gt hp_zpos)
  let r : ℕ := (j % (p : ℤ)).toNat
  have hr_eq : (r : ℤ) = j % (p : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  refine ⟨r, ?_⟩
  have hdiv : (p : ℤ) * (j / (p : ℤ)) + (r : ℤ) = j := by
    rw [hr_eq]
    exact Int.mul_ediv_add_emod j (p : ℤ)
  calc g₀ ^ j = g₀ ^ ((p : ℤ) * (j / (p : ℤ)) + (r : ℤ)) := by rw [hdiv]
    _ = g₀ ^ ((p : ℤ) * (j / (p : ℤ))) * g₀ ^ (r : ℤ) := zpow_add g₀ _ _
    _ = (g₀ ^ p) ^ (j / (p : ℤ)) * g₀ ^ r := by rw [zpow_mul, zpow_natCast, zpow_natCast]
    _ = 1 ^ (j / (p : ℤ)) * g₀ ^ r := by rw [hp_pow]
    _ = g₀ ^ r := by rw [one_zpow, one_mul]

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_458772_R1_H3_R1.H1 := by
  intro hH1 hH2 hH3 hH4 D _ _ hD G _ hG
  by_cases hab : ∀ a b : G, a * b = b * a
  · obtain ⟨g₀, p, hp, hpow, hne, hgen⟩ := exists_prime_order_generator hG hab
    have hpow' : (g₀ : D ≃ₐ[ℂ] D) ^ p = 1 := by
      exact_mod_cast congrArg Subtype.val hpow
    have hne' : (g₀ : D ≃ₐ[ℂ] D) ≠ 1 := fun h => hne (Subtype.ext h)
    obtain ⟨x, d, hdx, hfrac, hgx, hgd⟩ := hH1 D hD (g₀ : D ≃ₐ[ℂ] D) p hp hpow' hne'
    obtain ⟨t, s, hst, hfrac_t, u, v, hvne, hgt⟩ :=
      hH2 D (g₀ : D ≃ₐ[ℂ] D) p hp hpow' hne' x d hdx hfrac hgx hgd
    refine ⟨t, s, hst, hfrac_t, ?_⟩
    intro g
    obtain ⟨k, rfl⟩ := hgen g
    have hpow_coe : ((g₀ ^ k : G) : D ≃ₐ[ℂ] D) = (g₀ : D ≃ₐ[ℂ] D) ^ k := by simp
    rw [hpow_coe]
    exact ratSet_pow_apply_t (g₀ : D ≃ₐ[ℂ] D) ⟨u, v, hvne, hgt⟩ k
  · push Not at hab
    obtain ⟨e, h, f, hhe, hhf, hef, hfrac, hstab⟩ := hH3 D hD G hG hab
    exact hH4 D hD G e h f hhe hhf hef hfrac hstab

end OMA.R_mo_458772_R1_H3_R1_H1_R1
