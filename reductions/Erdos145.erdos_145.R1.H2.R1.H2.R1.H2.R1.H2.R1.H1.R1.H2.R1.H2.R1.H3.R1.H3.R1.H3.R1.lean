import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-! Split the lower range ((2^n)^k) <= x, x^25 < ((2^n)^k)^63 at the exact scale
x^2 = ((2^n)^k)^5 (exponent 5/2 = 2.5). Above this scale, decompose bad x k
by whether a start has at least (n*k/1000)/10 distinct primes in the band
(2^(3*n*k/4), 2^(n*k)] square-dividing shifts in Icc 1 (n*k/1000).
The complement H1 is closed by the Chebyshev and refined geometric level sieve
at exact exponent 5/2; the high-prime band reduces via inline congruence and
Pell-box bounds to the critical-strip diagonal quadratic count bound with
exponent 299/500, split at U*V = X^(640/1000) into the upper strip H2 (closed
by the 4x4 determinant method) and the lower strip H3 (6x6 determinant method);
H4 is the remaining lower range x^2 < ((2^n)^k)^5. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
open Finset Filter
open scoped Topology BigOperators

private lemma linear_le_two_pow (q : ℕ) (hq : 18 ≤ q) : 6000 * (q + 1) ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

private lemma pow_6000_le_two_pow (M : ℕ) (hM : 108000 ≤ M) : M ^ 6000 ≤ 2 ^ M := by
  set q := M / 6000
  have hq : 18 ≤ q := by omega
  have hMlt : M ≤ 6000 * (q + 1) := by omega
  have hlin : M ≤ 2 ^ q := le_trans hMlt (linear_le_two_pow q hq)
  calc
    M ^ 6000 ≤ (2 ^ q) ^ 6000 := Nat.pow_le_pow_left hlin 6000
    _ = 2 ^ (q * 6000) := by rw [← pow_mul]
    _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self M 6000)

private lemma prime_lt_two_pow {p M : ℕ} (hp : p.Prime) (hM : 2 ≤ M) (hle : p ≤ 2 ^ M) :
    p < 2 ^ M := by
  refine lt_of_le_of_ne hle ?_
  intro heq
  have h2dvd : 2 ∣ p := by
    rw [heq]
    exact dvd_pow_self 2 (by omega)
  have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd).symm
  have h4 : 4 ≤ 2 ^ M := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM
  omega

private lemma card_congr_Icc_le {A m : ℕ} (hm : 1 ≤ m) {S : Finset ℕ}
    (hsub : S ⊆ Icc 1 A)
    (hdvd : ∀ a₁ ∈ S, ∀ a₂ ∈ S, a₁ ≤ a₂ → m ∣ a₂ - a₁) :
    S.card ≤ A / m + 1 := by
  by_cases hne : S.Nonempty
  · set a₀ := S.min' hne
    have ha₀_mem : a₀ ∈ S := Finset.min'_mem S hne
    let f : ℕ → ℕ := fun a => (a - a₀) / m
    have hinj : Set.InjOn f S := by
      intro a₁ ha₁ a₂ ha₂ heq
      have hle₁ : a₀ ≤ a₁ := Finset.min'_le S a₁ ha₁
      have hle₂ : a₀ ≤ a₂ := Finset.min'_le S a₂ ha₂
      have hd₁ : m ∣ a₁ - a₀ := hdvd a₀ ha₀_mem a₁ ha₁ hle₁
      have hd₂ : m ∣ a₂ - a₀ := hdvd a₀ ha₀_mem a₂ ha₂ hle₂
      have h1 : a₁ - a₀ = m * f a₁ := (Nat.mul_div_cancel' hd₁).symm
      have h2 : a₂ - a₀ = m * f a₂ := (Nat.mul_div_cancel' hd₂).symm
      rw [heq] at h1
      omega
    have himg : S.image f ⊆ Icc 0 (A / m) := by
      intro y hy
      rcases mem_image.mp hy with ⟨a, ha, rfl⟩
      have ha_le : a ≤ A := (mem_Icc.mp (hsub ha)).2
      exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (by omega)⟩
    calc
      S.card = (S.image f).card := (card_image_iff.mpr hinj).symm
      _ ≤ (Icc 0 (A / m)).card := card_le_card himg
      _ = A / m + 1 := by rw [Nat.card_Icc, Nat.sub_zero]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, card_empty]
    exact Nat.zero_le _

private lemma diagQuadCount_congr_bound (X U V h : ℕ)
    (hX : 1 ≤ X) (hU : 1 ≤ U) (hV : 1 ≤ V) (hh : 1 ≤ h) :
    (((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
      ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
        Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h).card : ℝ) ≤
      (U : ℝ) * V + (X : ℝ) / ((U : ℝ) * V) := by
  classical
  set UVbox := (Ico U (2 * U)) ×ˢ (Ico V (2 * V))
  set S := (((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ UVbox).filter fun t =>
    Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h
  have hpart : S.card = ∑ p ∈ UVbox, (S.filter fun t => t.2 = p).card := by
    rw [← card_biUnion]
    · congr 1
      ext t
      simp only [mem_biUnion, mem_filter]
      constructor
      · intro ht
        have hmem := (mem_product.mp (mem_filter.mp ht).1).2
        exact ⟨t.2, hmem, ht, rfl⟩
      · rintro ⟨_, _, ht, _⟩
        exact ht
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t h₁ h₂
      exact hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  have hfib : ∀ p ∈ UVbox,
      ((S.filter fun t => t.2 = p).card : ℝ) ≤ 1 + (X : ℝ) / ((U : ℝ) ^ 2 * (V : ℝ) ^ 2) := by
    intro p hp
    set F := S.filter fun t => t.2 = p
    set Aset := F.image fun t => t.1.1
    have hp_u : U ≤ p.1 := (mem_Ico.mp (mem_product.mp hp).1).1
    have hp_v : V ≤ p.2 := (mem_Ico.mp (mem_product.mp hp).2).1
    have hv_pos : 1 ≤ p.2 := le_trans hV hp_v
    have hv2_pos : 1 ≤ p.2 ^ 2 := by nlinarith
    have hinj : Set.InjOn (fun t : (ℕ × ℕ) × (ℕ × ℕ) => t.1.1) F := by
      intro t₁ ht₁ t₂ ht₂ haeq
      have hf₁ := mem_filter.mp ht₁
      have hf₂ := mem_filter.mp ht₂
      have hs₁ := (mem_filter.mp hf₁.1).2
      have hs₂ := (mem_filter.mp hf₂.1).2
      have h2eq : t₁.2 = t₂.2 := hf₁.2.trans hf₂.2.symm
      have heq₁ : t₁.1.1 * p.1 ^ 2 = t₁.1.2 * p.2 ^ 2 + h := by
        have := hs₁.2; rwa [hf₁.2] at this
      have heq₂ : t₂.1.1 * p.1 ^ 2 = t₂.1.2 * p.2 ^ 2 + h := by
        have := hs₂.2; rwa [hf₂.2] at this
      have hb_mul : t₁.1.2 * p.2 ^ 2 = t₂.1.2 * p.2 ^ 2 := by
        dsimp only at haeq
        rw [haeq] at heq₁; omega
      have hbeq : t₁.1.2 = t₂.1.2 := Nat.eq_of_mul_eq_mul_right (by omega) hb_mul
      rcases t₁ with ⟨⟨a₁, b₁⟩, q₁⟩
      rcases t₂ with ⟨⟨a₂, b₂⟩, q₂⟩
      simp only [Prod.mk.injEq] at haeq hbeq h2eq ⊢
      exact ⟨⟨haeq, hbeq⟩, h2eq⟩
    have hAsub : Aset ⊆ Icc 1 (X / U ^ 2) := by
      intro a ha
      rcases mem_image.mp ha with ⟨t, ht, rfl⟩
      have hmem := (mem_filter.mp (mem_filter.mp ht).1).1
      exact (mem_product.mp (mem_product.mp hmem).1).1
    have hAdvd : ∀ a₁ ∈ Aset, ∀ a₂ ∈ Aset, a₁ ≤ a₂ → p.2 ^ 2 ∣ a₂ - a₁ := by
      intro a₁ ha₁ a₂ ha₂ hle
      rcases mem_image.mp ha₁ with ⟨t₁, ht₁, rfl⟩
      rcases mem_image.mp ha₂ with ⟨t₂, ht₂, rfl⟩
      have hf₁ := mem_filter.mp ht₁
      have hf₂ := mem_filter.mp ht₂
      have hs₁ := (mem_filter.mp hf₁.1).2
      have hs₂ := (mem_filter.mp hf₂.1).2
      have hcop : Nat.Coprime p.1 p.2 := by have := hs₁.1; rwa [hf₁.2] at this
      have heq₁ : t₁.1.1 * p.1 ^ 2 = t₁.1.2 * p.2 ^ 2 + h := by
        have := hs₁.2; rwa [hf₁.2] at this
      have heq₂ : t₂.1.1 * p.1 ^ 2 = t₂.1.2 * p.2 ^ 2 + h := by
        have := hs₂.2; rwa [hf₂.2] at this
      have hsub_mul : (t₂.1.1 - t₁.1.1) * p.1 ^ 2 = (t₂.1.2 - t₁.1.2) * p.2 ^ 2 := by
        have h1 : t₁.1.1 * p.1 ^ 2 ≤ t₂.1.1 * p.1 ^ 2 := Nat.mul_le_mul_right _ hle
        have h2 : t₁.1.2 * p.2 ^ 2 ≤ t₂.1.2 * p.2 ^ 2 := by omega
        have h3 : t₁.1.2 ≤ t₂.1.2 := Nat.le_of_mul_le_mul_right h2 (by omega)
        rw [Nat.sub_mul, Nat.sub_mul]
        omega
      have hdvd_mul : p.2 ^ 2 ∣ (t₂.1.1 - t₁.1.1) * p.1 ^ 2 := by
        rw [hsub_mul]; exact dvd_mul_left _ _
      exact (hcop.symm.pow 2 2).dvd_of_dvd_mul_right hdvd_mul
    have hcard_nat : F.card ≤ (X / U ^ 2) / p.2 ^ 2 + 1 := by
      rw [← card_image_iff.mpr hinj]
      exact card_congr_Icc_le hv2_pos hAsub hAdvd
    have hdiv_nat : ((X / U ^ 2) / p.2 ^ 2) * (U ^ 2 * V ^ 2) ≤ X := by
      calc
        ((X / U ^ 2) / p.2 ^ 2) * (U ^ 2 * V ^ 2)
          ≤ ((X / U ^ 2) / p.2 ^ 2) * (U ^ 2 * p.2 ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp_v 2))
        _ = (((X / U ^ 2) / p.2 ^ 2) * p.2 ^ 2) * U ^ 2 := by ring
        _ ≤ (X / U ^ 2) * U ^ 2 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ ≤ X := Nat.div_mul_le_self X (U ^ 2)
    have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
    have hVpos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
    have hdiv_real : (((X / U ^ 2) / p.2 ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((U : ℝ) ^ 2 * (V : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hdiv_nat
    have hcast : (F.card : ℝ) ≤ (((X / U ^ 2) / p.2 ^ 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hcard_nat
    linarith
  have hUVcard : (UVbox.card : ℝ) = (U : ℝ) * V := by
    have hnat : UVbox.card = U * V := by
      dsimp [UVbox]
      rw [card_product, Nat.card_Ico, Nat.card_Ico,
        show 2 * U - U = U by omega, show 2 * V - V = V by omega]
    exact_mod_cast hnat
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hVpos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  calc
    (S.card : ℝ) = ∑ p ∈ UVbox, ((S.filter fun t => t.2 = p).card : ℝ) := by
      rw [hpart, Nat.cast_sum]
    _ ≤ ∑ _p ∈ UVbox, (1 + (X : ℝ) / ((U : ℝ) ^ 2 * (V : ℝ) ^ 2)) := sum_le_sum hfib
    _ = (UVbox.card : ℝ) * (1 + (X : ℝ) / ((U : ℝ) ^ 2 * (V : ℝ) ^ 2)) := by
      rw [sum_const, nsmul_eq_mul]
    _ = (U : ℝ) * V * (1 + (X : ℝ) / ((U : ℝ) ^ 2 * (V : ℝ) ^ 2)) := by rw [hUVcard]
    _ = (U : ℝ) * V + (X : ℝ) / ((U : ℝ) * V) := by
      field_simp [hUpos.ne', hVpos.ne']

private lemma pell_box_no_pair {a b U V h u₁ v₁ u₂ v₂ : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hh : 1 ≤ h)
    (hu₁_lo : U ≤ u₁) (hu₂_hi : u₂ < 2 * U)
    (hv₁_lo : V ≤ v₁) (hv₂_hi : v₂ < 2 * V)
    (heq₁ : a * u₁ ^ 2 = b * v₁ ^ 2 + h)
    (heq₂ : a * u₂ ^ 2 = b * v₂ ^ 2 + h)
    (hlt : u₁ < u₂)
    (hmod_u : u₁ % h = u₂ % h)
    (hmod_v : v₁ % h = v₂ % h) : False := by
  have hv_lt : v₁ < v₂ := by
    have hsq : b * v₁ ^ 2 < b * v₂ ^ 2 := by
      have : u₁ ^ 2 < u₂ ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
      have hmul : a * u₁ ^ 2 < a * u₂ ^ 2 := Nat.mul_lt_mul_of_pos_left this (by omega)
      omega
    have hvsq : v₁ ^ 2 < v₂ ^ 2 := lt_of_mul_lt_mul_left hsq (Nat.zero_le b)
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp hvsq
  have hcross_lt : u₂ * v₁ < u₁ * v₂ := by
    have hdiff : a * (u₂ * v₁) ^ 2 < a * (u₁ * v₂) ^ 2 := by
      have h1 : a * (u₁ * v₂) ^ 2 = (a * u₁ ^ 2) * v₂ ^ 2 := by ring
      have h2 : a * (u₂ * v₁) ^ 2 = (a * u₂ ^ 2) * v₁ ^ 2 := by ring
      rw [h1, h2, heq₁, heq₂]
      have hvsq : v₁ ^ 2 < v₂ ^ 2 := Nat.pow_lt_pow_left hv_lt (by norm_num)
      have hmul : h * v₁ ^ 2 < h * v₂ ^ 2 := Nat.mul_lt_mul_of_pos_left hvsq (by omega)
      have hring1 : (b * v₁ ^ 2 + h) * v₂ ^ 2 = b * v₁ ^ 2 * v₂ ^ 2 + h * v₂ ^ 2 := by ring
      have hring2 : (b * v₂ ^ 2 + h) * v₁ ^ 2 = b * v₁ ^ 2 * v₂ ^ 2 + h * v₁ ^ 2 := by ring
      omega
    have hsq : (u₂ * v₁) ^ 2 < (u₁ * v₂) ^ 2 := lt_of_mul_lt_mul_left hdiff (Nat.zero_le a)
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq
  have hdiag_lt : b * v₁ * v₂ < a * u₁ * u₂ := by
    have hsq : (b * v₁ * v₂) ^ 2 < (a * u₁ * u₂) ^ 2 := by
      have h1 : (a * u₁ * u₂) ^ 2 = (a * u₁ ^ 2) * (a * u₂ ^ 2) := by ring
      have h2 : (b * v₁ * v₂) ^ 2 = (b * v₁ ^ 2) * (b * v₂ ^ 2) := by ring
      rw [h1, h2, heq₁, heq₂]
      exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq
  have hdu : h ∣ u₂ - u₁ := by
    refine ⟨u₂ / h - u₁ / h, ?_⟩
    have h1 := Nat.div_add_mod u₁ h
    have h2 := Nat.div_add_mod u₂ h
    have hle : u₁ / h ≤ u₂ / h := Nat.div_le_div_right (le_of_lt hlt)
    rw [Nat.mul_sub_left_distrib]
    omega
  have hdv : h ∣ v₂ - v₁ := by
    refine ⟨v₂ / h - v₁ / h, ?_⟩
    have h1 := Nat.div_add_mod v₁ h
    have h2 := Nat.div_add_mod v₂ h
    have hle : v₁ / h ≤ v₂ / h := Nat.div_le_div_right (le_of_lt hv_lt)
    rw [Nat.mul_sub_left_distrib]
    omega
  have hY_dvd : (h : ℤ) ∣ (u₁ : ℤ) * v₂ - (u₂ : ℤ) * v₁ := by
    have hrew : (u₁ : ℤ) * v₂ - (u₂ : ℤ) * v₁ =
        (u₁ : ℤ) * ((v₂ - v₁ : ℕ) : ℤ) - ((u₂ - u₁ : ℕ) : ℤ) * v₁ := by
      have hv : ((v₂ - v₁ : ℕ) : ℤ) = (v₂ : ℤ) - (v₁ : ℤ) := by omega
      have hu : ((u₂ - u₁ : ℕ) : ℤ) = (u₂ : ℤ) - (u₁ : ℤ) := by omega
      rw [hv, hu]; ring
    rw [hrew]
    have hduZ : (h : ℤ) ∣ ((u₂ - u₁ : ℕ) : ℤ) := by exact_mod_cast hdu
    have hdvZ : (h : ℤ) ∣ ((v₂ - v₁ : ℕ) : ℤ) := by exact_mod_cast hdv
    exact dvd_sub (dvd_mul_of_dvd_right hdvZ _) (dvd_mul_of_dvd_left hduZ _)
  have hX_dvd : (h : ℤ) ∣ (a : ℤ) * u₁ * u₂ - (b : ℤ) * v₁ * v₂ := by
    have hrew : (a : ℤ) * u₁ * u₂ - (b : ℤ) * v₁ * v₂ =
        (a : ℤ) * u₁ * ((u₂ - u₁ : ℕ) : ℤ) + (h : ℤ) - (b : ℤ) * v₁ * ((v₂ - v₁ : ℕ) : ℤ) := by
      have hv : ((v₂ - v₁ : ℕ) : ℤ) = (v₂ : ℤ) - (v₁ : ℤ) := by omega
      have hu : ((u₂ - u₁ : ℕ) : ℤ) = (u₂ : ℤ) - (u₁ : ℤ) := by omega
      have he1 : (a : ℤ) * (u₁ : ℤ) ^ 2 = (b : ℤ) * (v₁ : ℤ) ^ 2 + (h : ℤ) := by exact_mod_cast heq₁
      rw [hv, hu]; linarith [he1]
    rw [hrew]
    have hduZ : (h : ℤ) ∣ ((u₂ - u₁ : ℕ) : ℤ) := by exact_mod_cast hdu
    have hdvZ : (h : ℤ) ∣ ((v₂ - v₁ : ℕ) : ℤ) := by exact_mod_cast hdv
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hduZ _) (dvd_refl _)) (dvd_mul_of_dvd_right hdvZ _)
  rcases hX_dvd with ⟨X₀, hX₀⟩
  rcases hY_dvd with ⟨Y₀, hY₀⟩
  have hX₀_pos : 1 ≤ X₀ := by
    have hpos : (0 : ℤ) < (a : ℤ) * u₁ * u₂ - (b : ℤ) * v₁ * v₂ := by
      have : (b : ℤ) * v₁ * v₂ < (a : ℤ) * u₁ * u₂ := by exact_mod_cast hdiag_lt
      linarith only [this]
    have hh_pos : (0 : ℤ) < (h : ℤ) := by exact_mod_cast (show 0 < h by omega)
    have hgt : (0 : ℤ) < X₀ := by nlinarith only [hpos, hh_pos, hX₀]
    omega
  have hY₀_pos : 1 ≤ Y₀ := by
    have hpos : (0 : ℤ) < (u₁ : ℤ) * v₂ - (u₂ : ℤ) * v₁ := by
      have : (u₂ : ℤ) * v₁ < (u₁ : ℤ) * v₂ := by exact_mod_cast hcross_lt
      linarith only [this]
    have hh_pos : (0 : ℤ) < (h : ℤ) := by exact_mod_cast (show 0 < h by omega)
    have hgt : (0 : ℤ) < Y₀ := by nlinarith only [hpos, hh_pos, hY₀]
    omega
  set sa : ℝ := Real.sqrt (a : ℝ)
  set sb : ℝ := Real.sqrt (b : ℝ)
  have hsa_sq : sa ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
  have hsb_sq : sb ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
  have hsa_ge1 : (1 : ℝ) ≤ sa := by
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    simpa [sa] using Real.sqrt_le_sqrt haR
  have hsb_ge1 : (1 : ℝ) ≤ sb := by
    have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    simpa [sb] using Real.sqrt_le_sqrt hbR
  have hX₀R : (a : ℝ) * (u₁ : ℝ) * (u₂ : ℝ) - (b : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) = (h : ℝ) * (X₀ : ℝ) := by
    exact_mod_cast hX₀
  have hY₀R : (u₁ : ℝ) * (v₂ : ℝ) - (u₂ : ℝ) * (v₁ : ℝ) = (h : ℝ) * (Y₀ : ℝ) := by
    exact_mod_cast hY₀
  have heq₁R : (a : ℝ) * (u₁ : ℝ) ^ 2 - (b : ℝ) * (v₁ : ℝ) ^ 2 = (h : ℝ) := by
    have : (a : ℝ) * (u₁ : ℝ) ^ 2 = (b : ℝ) * (v₁ : ℝ) ^ 2 + (h : ℝ) := by exact_mod_cast heq₁
    linarith
  have hid :
      (h : ℝ) * (((X₀ : ℝ) + (Y₀ : ℝ) * (sa * sb)) * ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb)) =
        (h : ℝ) * ((u₂ : ℝ) * sa + (v₂ : ℝ) * sb) := by
    calc
      (h : ℝ) * (((X₀ : ℝ) + (Y₀ : ℝ) * (sa * sb)) * ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb))
        = ((h : ℝ) * (X₀ : ℝ) + ((h : ℝ) * (Y₀ : ℝ)) * (sa * sb)) * ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb) := by
          ring
      _ = ((a : ℝ) * (u₁ : ℝ) * (u₂ : ℝ) - (b : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) +
            ((u₁ : ℝ) * (v₂ : ℝ) - (u₂ : ℝ) * (v₁ : ℝ)) * (sa * sb)) *
            ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb) := by
          rw [← hX₀R, ← hY₀R]
      _ = ((a : ℝ) * (u₁ : ℝ) ^ 2 - (b : ℝ) * (v₁ : ℝ) ^ 2) * ((u₂ : ℝ) * sa + (v₂ : ℝ) * sb) := by
          linear_combination
            ((u₁ : ℝ) * (v₂ : ℝ) - (u₂ : ℝ) * (v₁ : ℝ)) * (u₁ : ℝ) * sb * hsa_sq +
            ((u₁ : ℝ) * (v₂ : ℝ) - (u₂ : ℝ) * (v₁ : ℝ)) * (v₁ : ℝ) * sa * hsb_sq
      _ = (h : ℝ) * ((u₂ : ℝ) * sa + (v₂ : ℝ) * sb) := by rw [heq₁R]
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  have hmul : ((X₀ : ℝ) + (Y₀ : ℝ) * (sa * sb)) * ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb) =
      (u₂ : ℝ) * sa + (v₂ : ℝ) * sb := mul_left_cancel₀ hhR hid
  have hunit_ge2 : (2 : ℝ) ≤ (X₀ : ℝ) + (Y₀ : ℝ) * (sa * sb) := by
    have hX1 : (1 : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast hX₀_pos
    have hY1 : (1 : ℝ) ≤ (Y₀ : ℝ) := by exact_mod_cast hY₀_pos
    have hsab : (1 : ℝ) ≤ sa * sb := by nlinarith only [hsa_ge1, hsb_ge1]
    nlinarith only [hX1, hY1, hsab]
  have hsum_nn : (0 : ℝ) ≤ (u₁ : ℝ) * sa + (v₁ : ℝ) * sb := by positivity
  have hge : 2 * ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb) ≤ (u₂ : ℝ) * sa + (v₂ : ℝ) * sb := by
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right hunit_ge2 hsum_nn
  have hu_lt : (u₂ : ℝ) < 2 * (u₁ : ℝ) := by exact_mod_cast (show u₂ < 2 * u₁ by omega)
  have hv_lt2 : (v₂ : ℝ) < 2 * (v₁ : ℝ) := by exact_mod_cast (show v₂ < 2 * v₁ by omega)
  have hsa_pos : (0 : ℝ) < sa := by linarith only [hsa_ge1]
  have hsb_pos : (0 : ℝ) < sb := by linarith only [hsb_ge1]
  nlinarith only [hge, hu_lt, hv_lt2, hsa_pos, hsb_pos]

private lemma diagQuadCount_pell_bound (X U V h : ℕ)
    (hX : 1 ≤ X) (hU : 1 ≤ U) (hV : 1 ≤ V) (hh : 1 ≤ h) :
    (((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
      ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
        Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h).card : ℝ) ≤
      (h : ℝ) ^ 2 * (X : ℝ) ^ 2 / ((U : ℝ) * V) ^ 2 := by
  classical
  set ABbox := (Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))
  set S := (ABbox ×ˢ ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
    Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h
  have hpart : S.card = ∑ ab ∈ ABbox, (S.filter fun t => t.1 = ab).card := by
    rw [← card_biUnion]
    · congr 1
      ext t
      simp only [mem_biUnion, mem_filter]
      constructor
      · intro ht
        have hmem := (mem_product.mp (mem_filter.mp ht).1).1
        exact ⟨t.1, hmem, ht, rfl⟩
      · rintro ⟨_, _, ht, _⟩
        exact ht
    · intro ab₁ _ ab₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t h₁ h₂
      exact hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  have hfib : ∀ ab ∈ ABbox, (S.filter fun t => t.1 = ab).card ≤ h ^ 2 := by
    intro ab hab
    set F := S.filter fun t => t.1 = ab
    have ha_pos : 1 ≤ ab.1 := (mem_Icc.mp (mem_product.mp hab).1).1
    have hb_pos : 1 ≤ ab.2 := (mem_Icc.mp (mem_product.mp hab).2).1
    let modMap : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ := fun t => (t.2.1 % h, t.2.2 % h)
    have hinj : Set.InjOn modMap F := by
      intro t₁ ht₁ t₂ ht₂ hmod
      by_contra hne
      have hf₁ := mem_filter.mp ht₁
      have hf₂ := mem_filter.mp ht₂
      have hs₁ := mem_filter.mp hf₁.1
      have hs₂ := mem_filter.mp hf₂.1
      have h1eq : t₁.1 = t₂.1 := hf₁.2.trans hf₂.2.symm
      have heq₁ : ab.1 * t₁.2.1 ^ 2 = ab.2 * t₁.2.2 ^ 2 + h := by
        have := hs₁.2.2; rwa [hf₁.2] at this
      have heq₂ : ab.1 * t₂.2.1 ^ 2 = ab.2 * t₂.2.2 ^ 2 + h := by
        have := hs₂.2.2; rwa [hf₂.2] at this
      have hbox₁ := mem_product.mp (mem_product.mp hs₁.1).2
      have hbox₂ := mem_product.mp (mem_product.mp hs₂.1).2
      have hu₁_ico := mem_Ico.mp hbox₁.1
      have hv₁_ico := mem_Ico.mp hbox₁.2
      have hu₂_ico := mem_Ico.mp hbox₂.1
      have hv₂_ico := mem_Ico.mp hbox₂.2
      have hu_ne : t₁.2.1 ≠ t₂.2.1 := by
        intro hueq
        have hvsq : ab.2 * t₁.2.2 ^ 2 = ab.2 * t₂.2.2 ^ 2 := by
          rw [hueq] at heq₁; omega
        have hveq : t₁.2.2 = t₂.2.2 := by
          have : t₁.2.2 ^ 2 = t₂.2.2 ^ 2 := Nat.eq_of_mul_eq_mul_left (by omega) hvsq
          exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp this
        rcases t₁ with ⟨p₁, ⟨u₁, v₁⟩⟩
        rcases t₂ with ⟨p₂, ⟨u₂, v₂⟩⟩
        simp only at h1eq hueq hveq
        exact hne (by simp [h1eq, hueq, hveq])
      have hmod' := Prod.mk.inj hmod
      rcases lt_or_gt_of_ne hu_ne with hlt | hgt
      · exact pell_box_no_pair ha_pos hb_pos hh hu₁_ico.1 hu₂_ico.2 hv₁_ico.1 hv₂_ico.2
          heq₁ heq₂ hlt hmod'.1 hmod'.2
      · exact pell_box_no_pair ha_pos hb_pos hh hu₂_ico.1 hu₁_ico.2 hv₂_ico.1 hv₁_ico.2
          heq₂ heq₁ hgt hmod'.1.symm hmod'.2.symm
    have himg : F.image modMap ⊆ (range h) ×ˢ (range h) := by
      intro p hp
      rcases mem_image.mp hp with ⟨t, _, rfl⟩
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),
        mem_range.mpr (Nat.mod_lt _ (by omega))⟩
    calc
      F.card = (F.image modMap).card := (card_image_iff.mpr hinj).symm
      _ ≤ ((range h) ×ˢ (range h)).card := card_le_card himg
      _ = h ^ 2 := by rw [card_product, card_range]; ring
  have hcard_nat : S.card ≤ ABbox.card * h ^ 2 := by
    calc
      S.card = ∑ ab ∈ ABbox, (S.filter fun t => t.1 = ab).card := hpart
      _ ≤ ∑ _ab ∈ ABbox, h ^ 2 := sum_le_sum hfib
      _ = ABbox.card * h ^ 2 := by rw [sum_const, smul_eq_mul]
  have hAB_nat : ABbox.card * (U * V) ^ 2 ≤ X ^ 2 := by
    have hAB : ABbox.card = (X / U ^ 2) * (X / V ^ 2) := by
      dsimp [ABbox]
      rw [card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel]
    rw [hAB]
    calc
      (X / U ^ 2) * (X / V ^ 2) * (U * V) ^ 2
        = ((X / U ^ 2) * U ^ 2) * ((X / V ^ 2) * V ^ 2) := by ring
      _ ≤ X * X := Nat.mul_le_mul (Nat.div_mul_le_self X (U ^ 2)) (Nat.div_mul_le_self X (V ^ 2))
      _ = X ^ 2 := by ring
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hVpos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  have hS_mul : (S.card : ℝ) * ((U : ℝ) * V) ^ 2 ≤ (h : ℝ) ^ 2 * (X : ℝ) ^ 2 := by
    have hnat : S.card * (U * V) ^ 2 ≤ h ^ 2 * X ^ 2 := by
      calc
        S.card * (U * V) ^ 2 ≤ (ABbox.card * h ^ 2) * (U * V) ^ 2 :=
          Nat.mul_le_mul_right _ hcard_nat
        _ = h ^ 2 * (ABbox.card * (U * V) ^ 2) := by ring
        _ ≤ h ^ 2 * X ^ 2 := Nat.mul_le_mul_left _ hAB_nat
    exact_mod_cast hnat
  rwa [le_div_iff₀ (by positivity)]


private lemma card_filter_highCount_le (n k : ℕ) (x : ℝ)
    (hx100 : 100 ≤ x) (hM : 108000 ≤ n * k)
    (hx_hi : x ^ 25 < (((2 : ℝ) ^ n) ^ k) ^ 63) :
    let M := n * k
    let L := M / 1000
    let X := 2 * ⌊x⌋₊ + 5 + L
    let bad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2 : ℕ), ¬ Squarefree (v + j)
    let highCount (v : ℕ) : ℕ :=
      ((Ioc (2 ^ (3 * M / 4)) (2 ^ M)).filter fun p =>
        p.Prime ∧ ∃ j ∈ Icc 1 L, p ^ 2 ∣ v + j).card
    let diagQuadCount (X U V h : ℕ) : ℕ :=
      ((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
        ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
          Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h).card
    (bad.filter fun v => L / 10 ≤ highCount v).card ≤
      L * ∑ r ∈ Ico (3 * M / 4) M, ∑ s ∈ Ico (3 * M / 4) M, ∑ h ∈ Icc 1 L,
        diagQuadCount X (2 ^ r) (2 ^ s) h := by
  classical
  intro M L X bad highCount diagQuadCount
  set S := bad.filter fun v => L / 10 ≤ highCount v
  let diagSet (r s h : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((((Icc 1 (X / (2 ^ r) ^ 2)) ×ˢ (Icc 1 (X / (2 ^ s) ^ 2))) ×ˢ
      ((Ico (2 ^ r) (2 * 2 ^ r)) ×ˢ (Ico (2 ^ s) (2 * 2 ^ s)))).filter fun t =>
        Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h)
  let cover : Finset ℕ :=
    (Ico (3 * M / 4) M).biUnion fun r =>
      (Ico (3 * M / 4) M).biUnion fun s =>
        (Icc 1 L).biUnion fun h =>
          (Icc 1 L).biUnion fun j =>
            (diagSet r s h).image fun t => t.1.1 * t.2.1 ^ 2 - j
  have h2pow : ((2 : ℝ) ^ n) ^ k = (2 : ℝ) ^ M := by
    rw [← pow_mul]
  have hx_lt_E : x < (2 : ℝ) ^ (11 * M / 4) := by
    have hpow25 : x ^ 25 < ((2 : ℝ) ^ (11 * M / 4)) ^ 25 := by
      calc
        x ^ 25 < (((2 : ℝ) ^ n) ^ k) ^ 63 := hx_hi
        _ = (2 : ℝ) ^ (63 * M) := by rw [h2pow, ← pow_mul, mul_comm M 63]
        _ ≤ (2 : ℝ) ^ (25 * (11 * M / 4)) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = ((2 : ℝ) ^ (11 * M / 4)) ^ 25 := by rw [← pow_mul]; congr 1; ring
    exact (pow_lt_pow_iff_left₀ (by linarith) (by positivity) (by norm_num : 25 ≠ 0)).mp hpow25
  have hX_lt : (X : ℝ) < 16 * (2 : ℝ) ^ (11 * M / 4) := by
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hL_le : (L : ℝ) ≤ (2 : ℝ) ^ (11 * M / 4) := by
      have hnat : L ≤ 2 ^ (11 * M / 4) := by
        have h1 : L ≤ M := Nat.div_le_self M 1000
        have h2 : M < 2 ^ M := Nat.lt_two_pow_self
        have h3 : 2 ^ M ≤ 2 ^ (11 * M / 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact_mod_cast hnat
    have hXcast : (X : ℝ) = 2 * (⌊x⌋₊ : ℝ) + 5 + (L : ℝ) := by
      dsimp [X]; push_cast; ring
    have h2M_big : (5 : ℝ) ≤ (2 : ℝ) ^ (11 * M / 4) := by
      have hnat : 5 ≤ 2 ^ (11 * M / 4) := by
        calc
          5 ≤ 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (11 * M / 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast hnat
    linarith
  have hX_lt_nat : X < 16 * 2 ^ (11 * M / 4) := by
    exact_mod_cast hX_lt
  have hsub : S ⊆ cover := by
    intro v hv
    have hv_mem := mem_filter.mp hv
    have hv_range : v < 2 * ⌊x⌋₊ + 5 := mem_range.mp (mem_filter.mp hv_mem.1).1
    have hL10 : 2 ≤ L / 10 := by dsimp [L]; omega
    have hcard2 : 1 < highCount v := by omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp hcard2
    rcases mem_filter.mp hp₁ with ⟨hp₁_ioc, hp₁_pr, j₁, hj₁_icc, hdvd₁⟩
    rcases mem_filter.mp hp₂ with ⟨hp₂_ioc, hp₂_pr, j₂, hj₂_icc, hdvd₂⟩
    have hp₁_lo : 2 ^ (3 * M / 4) < p₁ := (mem_Ioc.mp hp₁_ioc).1
    have hp₁_hi : p₁ ≤ 2 ^ M := (mem_Ioc.mp hp₁_ioc).2
    have hp₂_lo : 2 ^ (3 * M / 4) < p₂ := (mem_Ioc.mp hp₂_ioc).1
    have hp₂_hi : p₂ ≤ 2 ^ M := (mem_Ioc.mp hp₂_ioc).2
    have hj_ne : j₁ ≠ j₂ := by
      intro hjeq
      rw [hjeq] at hdvd₁
      have hcop : Nat.Coprime (p₁ ^ 2) (p₂ ^ 2) :=
        ((Nat.coprime_primes hp₁_pr hp₂_pr).mpr hpne).pow 2 2
      have hprod_dvd : p₁ ^ 2 * p₂ ^ 2 ∣ v + j₂ := hcop.mul_dvd_of_dvd_of_dvd hdvd₁ hdvd₂
      have hj₂_pos : 1 ≤ j₂ := (mem_Icc.mp hj₂_icc).1
      have hle : p₁ ^ 2 * p₂ ^ 2 ≤ v + j₂ := Nat.le_of_dvd (by omega) hprod_dvd
      have hprod_big : 16 * 2 ^ (11 * M / 4) ≤ p₁ ^ 2 * p₂ ^ 2 := by
        have h1 : 2 ^ (3 * M / 4) ≤ p₁ := le_of_lt hp₁_lo
        have h2 : 2 ^ (3 * M / 4) ≤ p₂ := le_of_lt hp₂_lo
        have hpow_ge : 11 * M / 4 + 4 ≤ 4 * (3 * M / 4) := by omega
        calc
          16 * 2 ^ (11 * M / 4) = 2 ^ (11 * M / 4 + 4) := by rw [pow_add]; ring
          _ ≤ 2 ^ (4 * (3 * M / 4)) := Nat.pow_le_pow_right (by norm_num) hpow_ge
          _ = (2 ^ (3 * M / 4)) ^ 2 * (2 ^ (3 * M / 4)) ^ 2 := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
          _ ≤ p₁ ^ 2 * p₂ ^ 2 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) (Nat.pow_le_pow_left h2 2)
      have hvj_le : v + j₂ ≤ X := by
        have hj₂_le : j₂ ≤ L := (mem_Icc.mp hj₂_icc).2
        dsimp [X]; omega
      omega
    have hpack :
        ∀ {q₁ q₂ i₁ i₂ : ℕ},
          q₁.Prime → q₂.Prime → q₁ ≠ q₂ →
          2 ^ (3 * M / 4) < q₁ → q₁ ≤ 2 ^ M →
          2 ^ (3 * M / 4) < q₂ → q₂ ≤ 2 ^ M →
          i₁ ∈ Icc 1 L → i₂ ∈ Icc 1 L → i₂ < i₁ →
          q₁ ^ 2 ∣ v + i₁ → q₂ ^ 2 ∣ v + i₂ → v ∈ cover := by
      intro q₁ q₂ i₁ i₂ hq₁ hq₂ hqne hq₁_lo hq₁_hi hq₂_lo hq₂_hi hi₁ hi₂ hilt hd₁ hd₂
      rcases hd₁ with ⟨a, ha⟩
      rcases hd₂ with ⟨b, hb⟩
      set r := Nat.log 2 q₁
      set s := Nat.log 2 q₂
      set h := i₁ - i₂
      have hq₁_lt : q₁ < 2 ^ M := prime_lt_two_pow hq₁ (by omega) hq₁_hi
      have hq₂_lt : q₂ < 2 ^ M := prime_lt_two_pow hq₂ (by omega) hq₂_hi
      have hr_lo : 3 * M / 4 ≤ r := by
        have := Nat.log_mono_right (b := 2) (le_of_lt hq₁_lo)
        rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
      have hr_hi : r < M := Nat.log_lt_of_lt_pow hq₁.ne_zero hq₁_lt
      have hs_lo : 3 * M / 4 ≤ s := by
        have := Nat.log_mono_right (b := 2) (le_of_lt hq₂_lo)
        rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
      have hs_hi : s < M := Nat.log_lt_of_lt_pow hq₂.ne_zero hq₂_lt
      have hq₁_ico : q₁ ∈ Ico (2 ^ r) (2 * 2 ^ r) := by
        refine mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hq₁.ne_zero, ?_⟩
        simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q₁
      have hq₂_ico : q₂ ∈ Ico (2 ^ s) (2 * 2 ^ s) := by
        refine mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hq₂.ne_zero, ?_⟩
        simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q₂
      have hi₁_bounds := mem_Icc.mp hi₁
      have hi₂_bounds := mem_Icc.mp hi₂
      have hh_icc : h ∈ Icc 1 L := mem_Icc.mpr ⟨by omega, by omega⟩
      have ha_pos : 1 ≤ a := by
        by_contra ha0
        have : a = 0 := by omega
        rw [this, mul_zero] at ha
        omega
      have hb_pos : 1 ≤ b := by
        by_contra hb0
        have : b = 0 := by omega
        rw [this, mul_zero] at hb
        omega
      have ha_le : a ≤ X / (2 ^ r) ^ 2 := by
        apply (Nat.le_div_iff_mul_le (by positivity)).mpr
        have h1 : (2 ^ r) ^ 2 ≤ q₁ ^ 2 := Nat.pow_le_pow_left (mem_Ico.mp hq₁_ico).1 2
        have h2 : a * (2 ^ r) ^ 2 ≤ q₁ ^ 2 * a := by
          calc
            a * (2 ^ r) ^ 2 ≤ a * q₁ ^ 2 := Nat.mul_le_mul_left a h1
            _ = q₁ ^ 2 * a := mul_comm _ _
        have h3 : v + i₁ ≤ X := by dsimp [X]; omega
        omega
      have hb_le : b ≤ X / (2 ^ s) ^ 2 := by
        apply (Nat.le_div_iff_mul_le (by positivity)).mpr
        have h1 : (2 ^ s) ^ 2 ≤ q₂ ^ 2 := Nat.pow_le_pow_left (mem_Ico.mp hq₂_ico).1 2
        have h2 : b * (2 ^ s) ^ 2 ≤ q₂ ^ 2 * b := by
          calc
            b * (2 ^ s) ^ 2 ≤ b * q₂ ^ 2 := Nat.mul_le_mul_left b h1
            _ = q₂ ^ 2 * b := mul_comm _ _
        have h3 : v + i₂ ≤ X := by dsimp [X]; omega
        omega
      have heq : a * q₁ ^ 2 = b * q₂ ^ 2 + h := by
        have h1 : a * q₁ ^ 2 = v + i₁ := by rw [mul_comm, ← ha]
        have h2 : b * q₂ ^ 2 = v + i₂ := by rw [mul_comm, ← hb]
        omega
      have ht_mem : ((a, b), (q₁, q₂)) ∈ diagSet r s h := by
        refine mem_filter.mpr ⟨?_, (Nat.coprime_primes hq₁ hq₂).mpr hqne, heq⟩
        exact mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha_pos, ha_le⟩,
          mem_Icc.mpr ⟨hb_pos, hb_le⟩⟩, mem_product.mpr ⟨hq₁_ico, hq₂_ico⟩⟩
      have hv_eq : a * q₁ ^ 2 - i₁ = v := by
        have h1 : a * q₁ ^ 2 = v + i₁ := by rw [mul_comm, ← ha]
        omega
      refine mem_biUnion.mpr ⟨r, mem_Ico.mpr ⟨hr_lo, hr_hi⟩,
        mem_biUnion.mpr ⟨s, mem_Ico.mpr ⟨hs_lo, hs_hi⟩,
          mem_biUnion.mpr ⟨h, hh_icc,
            mem_biUnion.mpr ⟨i₁, hi₁, mem_image.mpr ⟨((a, b), (q₁, q₂)), ht_mem, hv_eq⟩⟩⟩⟩⟩
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · exact hpack hp₂_pr hp₁_pr hpne.symm hp₂_lo hp₂_hi hp₁_lo hp₁_hi hj₂_icc hj₁_icc hlt hdvd₂ hdvd₁
    · exact hpack hp₁_pr hp₂_pr hpne hp₁_lo hp₁_hi hp₂_lo hp₂_hi hj₁_icc hj₂_icc hgt hdvd₁ hdvd₂
  calc
    S.card ≤ cover.card := card_le_card hsub
    _ ≤ ∑ r ∈ Ico (3 * M / 4) M,
          ((Ico (3 * M / 4) M).biUnion fun s =>
            (Icc 1 L).biUnion fun h =>
              (Icc 1 L).biUnion fun j =>
                (diagSet r s h).image fun t => t.1.1 * t.2.1 ^ 2 - j).card := card_biUnion_le
    _ ≤ ∑ r ∈ Ico (3 * M / 4) M, ∑ s ∈ Ico (3 * M / 4) M, ∑ h ∈ Icc 1 L,
          L * diagQuadCount X (2 ^ r) (2 ^ s) h := by
      apply sum_le_sum
      intro r _
      refine card_biUnion_le.trans (sum_le_sum fun s _ => ?_)
      refine card_biUnion_le.trans (sum_le_sum fun h _ => ?_)
      calc
        ((Icc 1 L).biUnion fun j =>
            (diagSet r s h).image fun t => t.1.1 * t.2.1 ^ 2 - j).card
          ≤ ∑ j ∈ Icc 1 L, ((diagSet r s h).image fun t => t.1.1 * t.2.1 ^ 2 - j).card :=
            card_biUnion_le
        _ ≤ ∑ _j ∈ Icc 1 L, (diagSet r s h).card :=
            sum_le_sum fun j _ => card_image_le
        _ = L * diagQuadCount X (2 ^ r) (2 ^ s) h := by
            rw [sum_const, Nat.card_Icc, smul_eq_mul]
            simp [diagSet, diagQuadCount]
    _ = L * ∑ r ∈ Ico (3 * M / 4) M, ∑ s ∈ Ico (3 * M / 4) M, ∑ h ∈ Icc 1 L,
          diagQuadCount X (2 ^ r) (2 ^ s) h := by
      simp_rw [mul_sum]


private lemma high_prime_bound_term {X M L r s h : ℕ} {x C2 C3 K0 : ℝ}
    (hx_pos : 0 < x) (hX_ge_2x : 2 * x ≤ (X : ℝ)) (hX100 : 100 ≤ X)
    (hM : 108000 ≤ M) (hL_le_M : L ≤ M) (hL_le_logX : L ≤ Nat.log 2 X)
    (hlowM : ((2 : ℝ) ^ M) ^ 5 ≤ x ^ 2) (hX25_le : X ^ 25 ≤ 2 ^ (63 * M + 40))
    (hK0_pos : 0 < K0) (hK0_ge1 : 1 ≤ K0) (hC2_le_K0 : C2 ≤ K0) (hC3_le_K0 : C3 ≤ K0)
    (h2_500_le_K0 : (2 : ℝ) ^ 500 ≤ K0)
    (hb2 : ∀ X U V h : ℕ, 100 ≤ X → 1 ≤ U → 1 ≤ V → 1 ≤ h →
      X ^ 29 ≤ U ^ 100 → U ^ 100 ≤ X ^ 40 →
      X ^ 29 ≤ V ^ 100 → V ^ 100 ≤ X ^ 40 →
      X ^ 640 ≤ (U * V) ^ 1000 → (U * V) ^ 1000 ≤ X ^ 701 →
      h ≤ Nat.log 2 X →
      ((((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
        ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
          Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h).card : ℕ) : ℝ) ^ 500 ≤
        C2 * (X : ℝ) ^ 299)
    (hb3 : ∀ X U V h : ℕ, 100 ≤ X → 1 ≤ U → 1 ≤ V → 1 ≤ h →
      X ^ 29 ≤ U ^ 100 → U ^ 100 ≤ X ^ 40 →
      X ^ 29 ≤ V ^ 100 → V ^ 100 ≤ X ^ 40 →
      X ^ 299 ≤ (U * V) ^ 500 → (U * V) ^ 1000 ≤ X ^ 640 →
      h ≤ Nat.log 2 X →
      ((((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
        ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
          Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h).card : ℕ) : ℝ) ^ 500 ≤
        C3 * (X : ℝ) ^ 299)
    (hr : r ∈ Ico (3 * M / 4) M) (hs : s ∈ Ico (3 * M / 4) M) (hh : h ∈ Icc 1 L) :
    ((((((Icc 1 (X / (2 ^ r) ^ 2)) ×ˢ (Icc 1 (X / (2 ^ s) ^ 2))) ×ˢ
      ((Ico (2 ^ r) (2 * 2 ^ r)) ×ˢ (Ico (2 ^ s) (2 * 2 ^ s)))).filter fun t =>
        Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h).card : ℕ) : ℝ) ^ 500 ≤
      K0 * (M : ℝ) ^ 1000 * (X : ℝ) ^ 299 := by
  set U := 2 ^ r
  set V := 2 ^ s
  have hU1 : 1 ≤ U := Nat.one_le_pow _ _ (by norm_num)
  have hV1 : 1 ≤ V := Nat.one_le_pow _ _ (by norm_num)
  have hh1 : 1 ≤ h := (mem_Icc.mp hh).1
  have hhL : h ≤ L := (mem_Icc.mp hh).2
  have hX_ge_1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hU_lo : X ^ 29 ≤ U ^ 100 := by
    have h25 : (X ^ 29) ^ 25 ≤ (U ^ 100) ^ 25 := by
      have hrlo := (mem_Ico.mp hr).1
      have hexp : 1827 * M + 1160 ≤ 2500 * r := by omega
      calc
        (X ^ 29) ^ 25 = (X ^ 25) ^ 29 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (2 ^ (63 * M + 40)) ^ 29 := Nat.pow_le_pow_left hX25_le 29
        _ = 2 ^ (1827 * M + 1160) := by rw [← pow_mul]; congr 1; ring
        _ ≤ 2 ^ (2500 * r) := Nat.pow_le_pow_right (by norm_num) hexp
        _ = (U ^ 100) ^ 25 := by dsimp [U]; rw [← pow_mul, ← pow_mul]; congr 1; ring
    exact (Nat.pow_le_pow_iff_left (by norm_num : 25 ≠ 0)).mp h25
  have hV_lo : X ^ 29 ≤ V ^ 100 := by
    have h25 : (X ^ 29) ^ 25 ≤ (V ^ 100) ^ 25 := by
      have hslo := (mem_Ico.mp hs).1
      have hexp : 1827 * M + 1160 ≤ 2500 * s := by omega
      calc
        (X ^ 29) ^ 25 = (X ^ 25) ^ 29 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (2 ^ (63 * M + 40)) ^ 29 := Nat.pow_le_pow_left hX25_le 29
        _ = 2 ^ (1827 * M + 1160) := by rw [← pow_mul]; congr 1; ring
        _ ≤ 2 ^ (2500 * s) := Nat.pow_le_pow_right (by norm_num) hexp
        _ = (V ^ 100) ^ 25 := by dsimp [V]; rw [← pow_mul, ← pow_mul]; congr 1; ring
    exact (Nat.pow_le_pow_iff_left (by norm_num : 25 ≠ 0)).mp h25
  have hU_hi : U ^ 100 ≤ X ^ 40 := by
    have h2 : ((U : ℝ) ^ 100) ^ 2 ≤ ((X : ℝ) ^ 40) ^ 2 := by
      have hrhi : r ≤ M := le_of_lt (mem_Ico.mp hr).2
      have hUle : (U : ℝ) ≤ (2 : ℝ) ^ M := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hrhi
      have hU100 : (U : ℝ) ^ 100 ≤ ((2 : ℝ) ^ M) ^ 100 := pow_le_pow_left₀ (Nat.cast_nonneg _) hUle 100
      have hxX40 : x ^ 40 ≤ (X : ℝ) ^ 40 := pow_le_pow_left₀ hx_pos.le (by linarith) 40
      calc
        ((U : ℝ) ^ 100) ^ 2 ≤ (((2 : ℝ) ^ M) ^ 100) ^ 2 := pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg _) _) hU100 2
        _ = (((2 : ℝ) ^ M) ^ 5) ^ 40 := by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        _ ≤ (x ^ 2) ^ 40 := pow_le_pow_left₀ (pow_nonneg (pow_nonneg (by norm_num) _) _) hlowM 40
        _ = (x ^ 40) ^ 2 := by rw [← pow_mul, ← pow_mul]
        _ ≤ ((X : ℝ) ^ 40) ^ 2 := pow_le_pow_left₀ (pow_nonneg hx_pos.le _) hxX40 2
    have hR : (U : ℝ) ^ 100 ≤ (X : ℝ) ^ 40 :=
      (pow_le_pow_iff_left₀ (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _) (by norm_num : 2 ≠ 0)).mp h2
    exact_mod_cast hR
  have hV_hi : V ^ 100 ≤ X ^ 40 := by
    have h2 : ((V : ℝ) ^ 100) ^ 2 ≤ ((X : ℝ) ^ 40) ^ 2 := by
      have hshi : s ≤ M := le_of_lt (mem_Ico.mp hs).2
      have hVle : (V : ℝ) ≤ (2 : ℝ) ^ M := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hshi
      have hV100 : (V : ℝ) ^ 100 ≤ ((2 : ℝ) ^ M) ^ 100 := pow_le_pow_left₀ (Nat.cast_nonneg _) hVle 100
      have hxX40 : x ^ 40 ≤ (X : ℝ) ^ 40 := pow_le_pow_left₀ hx_pos.le (by linarith) 40
      calc
        ((V : ℝ) ^ 100) ^ 2 ≤ (((2 : ℝ) ^ M) ^ 100) ^ 2 := pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg _) _) hV100 2
        _ = (((2 : ℝ) ^ M) ^ 5) ^ 40 := by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        _ ≤ (x ^ 2) ^ 40 := pow_le_pow_left₀ (pow_nonneg (pow_nonneg (by norm_num) _) _) hlowM 40
        _ = (x ^ 40) ^ 2 := by rw [← pow_mul, ← pow_mul]
        _ ≤ ((X : ℝ) ^ 40) ^ 2 := pow_le_pow_left₀ (pow_nonneg hx_pos.le _) hxX40 2
    have hR : (V : ℝ) ^ 100 ≤ (X : ℝ) ^ 40 :=
      (pow_le_pow_iff_left₀ (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _) (by norm_num : 2 ≠ 0)).mp h2
    exact_mod_cast hR
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hM1000_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ 1000 := one_le_pow₀ hMge1
  by_cases hlo : X ^ 299 ≤ (U * V) ^ 500
  · by_cases hhi : (U * V) ^ 1000 ≤ X ^ 701
    · by_cases hmid : (U * V) ^ 1000 ≤ X ^ 640
      · have hb := hb3 X U V h hX100 hU1 hV1 hh1 hU_lo hU_hi hV_lo hV_hi hlo hmid (le_trans hhL hL_le_logX)
        have h1 : C3 ≤ K0 * (M : ℝ) ^ 1000 :=
          le_trans hC3_le_K0 (le_mul_of_one_le_right hK0_pos.le hM1000_ge1)
        exact hb.trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg (Nat.cast_nonneg _) _))
      · have hmid_ge : X ^ 640 ≤ (U * V) ^ 1000 := le_of_lt (Nat.lt_of_not_ge hmid)
        have hb := hb2 X U V h hX100 hU1 hV1 hh1 hU_lo hU_hi hV_lo hV_hi hmid_ge hhi (le_trans hhL hL_le_logX)
        have h1 : C2 ≤ K0 * (M : ℝ) ^ 1000 :=
          le_trans hC2_le_K0 (le_mul_of_one_le_right hK0_pos.le hM1000_ge1)
        exact hb.trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg (Nat.cast_nonneg _) _))
    · have hgt : X ^ 701 ≤ (U * V) ^ 1000 := le_of_lt (Nat.lt_of_not_ge hhi)
      have hgtR : (X : ℝ) ^ 701 ≤ ((U : ℝ) * V) ^ 1000 := by exact_mod_cast hgt
      have hb := diagQuadCount_pell_bound X U V h (by omega) hU1 hV1 hh1
      have hUV_pos : (0 : ℝ) < (U : ℝ) * (V : ℝ) := by positivity
      have hdiv : ((X : ℝ) ^ 2 / ((U : ℝ) * V) ^ 2) ^ 500 ≤ (X : ℝ) ^ 299 := by
        rw [div_pow, ← pow_mul, ← pow_mul, div_le_iff₀ (pow_pos hUV_pos 1000)]
        calc
          (X : ℝ) ^ 1000 = (X : ℝ) ^ 299 * (X : ℝ) ^ 701 := by rw [← pow_add]
          _ ≤ (X : ℝ) ^ 299 * ((U : ℝ) * V) ^ 1000 :=
            mul_le_mul_of_nonneg_left hgtR (pow_nonneg (Nat.cast_nonneg _) _)
      have hhM : (h : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans hhL hL_le_M
      calc
        ((((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
          ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
            Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h).card : ℕ) : ℝ) ^ 500
          ≤ ((h : ℝ) ^ 2 * (X : ℝ) ^ 2 / ((U : ℝ) * V) ^ 2) ^ 500 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hb 500
        _ = (h : ℝ) ^ 1000 * ((X : ℝ) ^ 2 / ((U : ℝ) * V) ^ 2) ^ 500 := by
            rw [mul_div_assoc, mul_pow, ← pow_mul]
        _ ≤ (M : ℝ) ^ 1000 * (X : ℝ) ^ 299 :=
            mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hhM 1000) hdiv
              (pow_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hUV_pos.le _)) _)
              (pow_nonneg (Nat.cast_nonneg _) _)
        _ ≤ K0 * (M : ℝ) ^ 1000 * (X : ℝ) ^ 299 := by
            have h1 : (M : ℝ) ^ 1000 ≤ K0 * (M : ℝ) ^ 1000 :=
              le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg _) _) hK0_ge1
            exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (Nat.cast_nonneg _) _)
  · have hlt : (U * V) ^ 500 ≤ X ^ 299 := le_of_lt (Nat.lt_of_not_ge hlo)
    have hUV500 : ((U : ℝ) * V) ^ 500 ≤ (X : ℝ) ^ 299 := by exact_mod_cast hlt
    have hUV290 : (X : ℝ) ^ 290 ≤ ((U : ℝ) * V) ^ 500 := by
      have hnat : X ^ 290 ≤ (U * V) ^ 500 := by
        have h58 : X ^ 58 ≤ (U * V) ^ 100 := by
          calc
            X ^ 58 = X ^ 29 * X ^ 29 := by rw [← pow_add]
            _ ≤ U ^ 100 * V ^ 100 := Nat.mul_le_mul hU_lo hV_lo
            _ = (U * V) ^ 100 := by rw [mul_pow]
        calc
          X ^ 290 = (X ^ 58) ^ 5 := by rw [← pow_mul]
          _ ≤ ((U * V) ^ 100) ^ 5 := Nat.pow_le_pow_left h58 5
          _ = (U * V) ^ 500 := by rw [← pow_mul]
      exact_mod_cast hnat
    have hUV_pos : (0 : ℝ) < (U : ℝ) * (V : ℝ) := by positivity
    have hXUV500 : ((X : ℝ) / ((U : ℝ) * V)) ^ 500 ≤ (X : ℝ) ^ 299 := by
      rw [div_pow, div_le_iff₀ (pow_pos hUV_pos 500)]
      calc
        (X : ℝ) ^ 500 = (X : ℝ) ^ 210 * (X : ℝ) ^ 290 := by rw [← pow_add]
        _ ≤ (X : ℝ) ^ 299 * ((U : ℝ) * V) ^ 500 :=
          mul_le_mul (pow_le_pow_right₀ hX_ge_1 (by norm_num)) hUV290
            (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _)
    have hb := diagQuadCount_congr_bound X U V h (by omega) hU1 hV1 hh1
    set m := max ((U : ℝ) * V) ((X : ℝ) / ((U : ℝ) * V))
    have hm_le : (U : ℝ) * V + (X : ℝ) / ((U : ℝ) * V) ≤ 2 * m := by
      linarith [le_max_left ((U : ℝ) * V) ((X : ℝ) / ((U : ℝ) * V)),
        le_max_right ((U : ℝ) * V) ((X : ℝ) / ((U : ℝ) * V))]
    have hm500 : m ^ 500 ≤ (X : ℝ) ^ 299 := by
      rcases max_choice ((U : ℝ) * V) ((X : ℝ) / ((U : ℝ) * V)) with hm | hm
      · dsimp [m]; rw [hm]; exact hUV500
      · dsimp [m]; rw [hm]; exact hXUV500
    calc
      ((((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
        ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
          Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h).card : ℕ) : ℝ) ^ 500
        ≤ (2 * m) ^ 500 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hb.trans hm_le) 500
      _ = (2 : ℝ) ^ 500 * m ^ 500 := by rw [mul_pow]
      _ ≤ (2 : ℝ) ^ 500 * (X : ℝ) ^ 299 := mul_le_mul_of_nonneg_left hm500 (pow_nonneg (by norm_num) _)
      _ ≤ K0 * (M : ℝ) ^ 1000 * (X : ℝ) ^ 299 := by
        have h1 : (2 : ℝ) ^ 500 ≤ K0 * (M : ℝ) ^ 1000 :=
          le_trans h2_500_le_K0 (le_mul_of_one_le_right hK0_pos.le hM1000_ge1)
        exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (Nat.cast_nonneg _) _)

private lemma high_prime_range_aux
    (crit_upper :
      let diagQuadCount (X U V h : ℕ) : ℕ :=
        ((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
          ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
            Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h).card
      ∃ C : ℝ, 0 < C ∧ ∀ X U V h : ℕ, 100 ≤ X → 1 ≤ U → 1 ≤ V → 1 ≤ h →
        X ^ 29 ≤ U ^ 100 → U ^ 100 ≤ X ^ 40 →
        X ^ 29 ≤ V ^ 100 → V ^ 100 ≤ X ^ 40 →
        X ^ 640 ≤ (U * V) ^ 1000 → (U * V) ^ 1000 ≤ X ^ 701 →
        h ≤ Nat.log 2 X →
        (diagQuadCount X U V h : ℝ) ^ 500 ≤ C * (X : ℝ) ^ 299)
    (crit_lower :
      let diagQuadCount (X U V h : ℕ) : ℕ :=
        ((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
          ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
            Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h).card
      ∃ C : ℝ, 0 < C ∧ ∀ X U V h : ℕ, 100 ≤ X → 1 ≤ U → 1 ≤ V → 1 ≤ h →
        X ^ 29 ≤ U ^ 100 → U ^ 100 ≤ X ^ 40 →
        X ^ 29 ≤ V ^ 100 → V ^ 100 ≤ X ^ 40 →
        X ^ 299 ≤ (U * V) ^ 500 → (U * V) ^ 1000 ≤ X ^ 640 →
        h ≤ Nat.log 2 X →
        (diagQuadCount X U V h : ℝ) ^ 500 ≤ C * (X : ℝ) ^ 299) :
    let bad (x : ℝ) (k : ℕ) := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)
    let highCount (n k v : ℕ) : ℕ :=
      ((Ioc (2 ^ (3 * (n * k) / 4)) (2 ^ (n * k))).filter fun p =>
        p.Prime ∧ ∃ j ∈ Icc 1 (n * k / 1000), p ^ 2 ∣ v + j).card
    ∀ n : ℕ, 4 ≤ n → ∃ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, K ≤ k →
      (((2:ℝ)^n)^k)^5 ≤ x^2 → x^25 < (((2:ℝ)^n)^k)^63 →
      ((2:ℝ)^n)^k * (((bad x k).filter fun v => (n * k / 1000) / 10 ≤ highCount n k v).card : ℝ) ≤ C*x := by
  classical
  let diagQuadCount (X U V h : ℕ) : ℕ :=
    ((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
      ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
        Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h).card
  obtain ⟨C2, hC2, hb2⟩ := crit_upper
  obtain ⟨C3, hC3, hb3⟩ := crit_lower
  obtain ⟨K0, hK0_def⟩ : ∃ K0 : ℝ, K0 = (2 : ℝ) ^ 500 + C2 + C3 + 1 := ⟨_, rfl⟩
  have h2_500_nn : (0 : ℝ) ≤ (2 : ℝ) ^ 500 := pow_nonneg (by norm_num) 500
  have hK0_ge1 : (1 : ℝ) ≤ K0 := by
    rw [hK0_def]
    exact le_add_of_nonneg_left (add_nonneg (add_nonneg h2_500_nn hC2.le) hC3.le)
  have hK0_pos : (0 : ℝ) < K0 := lt_of_lt_of_le zero_lt_one hK0_ge1
  have hC2_le_K0 : C2 ≤ K0 := by
    rw [hK0_def]
    exact le_trans (le_trans (le_add_of_nonneg_left h2_500_nn) (le_add_of_nonneg_right hC3.le))
      (le_add_of_nonneg_right zero_le_one)
  have hC3_le_K0 : C3 ≤ K0 := by
    rw [hK0_def]
    exact le_trans (le_add_of_nonneg_left (add_nonneg h2_500_nn hC2.le))
      (le_add_of_nonneg_right zero_le_one)
  have h2_500_le_K0 : (2 : ℝ) ^ 500 ≤ K0 := by
    rw [hK0_def]
    exact le_trans (le_trans (le_add_of_nonneg_right hC2.le) (le_add_of_nonneg_right hC3.le))
      (le_add_of_nonneg_right zero_le_one)
  clear hK0_def
  intro bad highCount n hn
  refine ⟨27000, K0 + 3, by linarith only [hK0_pos], ?_⟩
  filter_upwards [eventually_ge_atTop (100 : ℝ)] with x hx100
  intro k hk hlow hhigh
  set M := n * k
  set L := M / 1000
  set X := 2 * ⌊x⌋₊ + 5 + L
  have hM : 108000 ≤ M := by dsimp [M]; nlinarith
  have h2pow : ((2 : ℝ) ^ n) ^ k = (2 : ℝ) ^ M := by rw [← pow_mul]
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hx_pos : (0 : ℝ) < x := by linarith
  have hlowM : ((2 : ℝ) ^ M) ^ 5 ≤ x ^ 2 := by rwa [← h2pow]
  have hhighM : x ^ 25 < ((2 : ℝ) ^ M) ^ 63 := by rwa [← h2pow]
  have hx_ge_2pow2M : (2 : ℝ) ^ (2 * M) ≤ x := by
    have hpow2 : ((2 : ℝ) ^ (2 * M)) ^ 2 ≤ x ^ 2 := by
      calc
        ((2 : ℝ) ^ (2 * M)) ^ 2 = (2 : ℝ) ^ (4 * M) := by rw [← pow_mul]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (5 * M) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = ((2 : ℝ) ^ M) ^ 5 := by rw [← pow_mul, mul_comm M 5]
        _ ≤ x ^ 2 := hlowM
    exact (pow_le_pow_iff_left₀ (pow_nonneg (by norm_num) _) hx_pos.le (by norm_num : 2 ≠ 0)).mp hpow2
  have hX_ge_2x : 2 * x ≤ (X : ℝ) := by
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hXcast : (X : ℝ) = 2 * (⌊x⌋₊ : ℝ) + 5 + (L : ℝ) := by dsimp [X]; push_cast; ring
    have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    linarith
  have hX_le_3x : (X : ℝ) ≤ 3 * x := by
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hL_le : (L : ℝ) ≤ x - 5 := by
      have h1 : (L : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.div_le_self M 1000
      have h2 : (M : ℝ) + 5 ≤ (2 : ℝ) ^ (2 * M) := by
        have hnat : M + 5 ≤ 2 ^ (2 * M) := by
          have := Nat.lt_two_pow_self (n := M)
          have hpow : 2 ^ M * 2 ≤ 2 ^ (2 * M) := by
            calc
              2 ^ M * 2 = 2 ^ (M + 1) := by rw [pow_succ]
              _ ≤ 2 ^ (2 * M) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        exact_mod_cast hnat
      linarith
    have hXcast : (X : ℝ) = 2 * (⌊x⌋₊ : ℝ) + 5 + (L : ℝ) := by dsimp [X]; push_cast; ring
    linarith
  have hX100 : 100 ≤ X := by
    have : (100 : ℝ) ≤ (X : ℝ) := by linarith
    exact_mod_cast this
  have hL_le_logX : L ≤ Nat.log 2 X := by
    have h2M_le_X : 2 ^ (2 * M) ≤ X := by
      have : ((2 ^ (2 * M) : ℕ) : ℝ) ≤ (X : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hlog := Nat.log_mono_right (b := 2) h2M_le_X
    rw [Nat.log_pow (by norm_num : 1 < 2)] at hlog
    have : L ≤ 2 * M := by dsimp [L]; omega
    omega
  have hX25_le : X ^ 25 ≤ 2 ^ (63 * M + 40) := by
    have hR : (X : ℝ) ^ 25 ≤ ((2 ^ (63 * M + 40) : ℕ) : ℝ) := by
      calc
        (X : ℝ) ^ 25 ≤ (3 * x) ^ 25 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX_le_3x 25
        _ = (3 : ℝ) ^ 25 * x ^ 25 := by rw [mul_pow]
        _ ≤ (3 : ℝ) ^ 25 * ((2 : ℝ) ^ M) ^ 63 := mul_le_mul_of_nonneg_left hhighM.le (by positivity)
        _ = (3 : ℝ) ^ 25 * (2 : ℝ) ^ (63 * M) := by rw [← pow_mul, mul_comm M 63]
        _ ≤ (2 : ℝ) ^ 40 * (2 : ℝ) ^ (63 * M) :=
          mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (63 * M + 40) := by rw [← pow_add, add_comm]
        _ = ((2 ^ (63 * M + 40) : ℕ) : ℝ) := by push_cast; rfl
    exact_mod_cast hR
  set S := (bad x k).filter fun v => (n * k / 1000) / 10 ≤ highCount n k v
  have hS_nat := card_filter_highCount_le n k x hx100 hM hhigh
  set T := (Ico (3 * M / 4) M) ×ˢ ((Ico (3 * M / 4) M) ×ˢ (Icc 1 L))
  have hT_card : (T.card : ℝ) ≤ (M : ℝ) ^ 3 := by
    have hnat : T.card ≤ M ^ 3 := by
      rw [card_product, card_product, Nat.card_Ico, Nat.card_Icc]
      have h1 : M - 3 * M / 4 ≤ M := Nat.sub_le M _
      have h2 : L + 1 - 1 ≤ M := by dsimp [L]; omega
      calc
        (M - 3 * M / 4) * ((M - 3 * M / 4) * (L + 1 - 1))
          ≤ M * (M * M) := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h2)
        _ = M ^ 3 := by ring
    exact_mod_cast hnat
  have hS_sum : (S.card : ℝ) ≤ (L : ℝ) * ∑ t ∈ T, (diagQuadCount X (2 ^ t.1) (2 ^ t.2.1) t.2.2 : ℝ) := by
    have hsum_eq :
        ∑ t ∈ T, diagQuadCount X (2 ^ t.1) (2 ^ t.2.1) t.2.2 =
          ∑ r ∈ Ico (3 * M / 4) M, ∑ s ∈ Ico (3 * M / 4) M, ∑ h ∈ Icc 1 L,
            diagQuadCount X (2 ^ r) (2 ^ s) h := by
      dsimp [T]
      rw [sum_product]
      apply sum_congr rfl
      intro r _
      rw [sum_product]
    have hnat : S.card ≤ L * ∑ t ∈ T, diagQuadCount X (2 ^ t.1) (2 ^ t.2.1) t.2.2 := by
      rw [hsum_eq]; exact hS_nat
    exact_mod_cast hnat
  have hS500 : (S.card : ℝ) ^ 500 ≤ K0 * (M : ℝ) ^ 3000 * (X : ℝ) ^ 299 := by
    by_cases hTne : T.Nonempty
    · obtain ⟨t0, ht0_mem, ht0_max⟩ :=
        T.exists_max_image (fun t => (diagQuadCount X (2 ^ t.1) (2 ^ t.2.1) t.2.2 : ℝ)) hTne
      have hsum_le :
          ∑ t ∈ T, (diagQuadCount X (2 ^ t.1) (2 ^ t.2.1) t.2.2 : ℝ) ≤
            (T.card : ℝ) * (diagQuadCount X (2 ^ t0.1) (2 ^ t0.2.1) t0.2.2 : ℝ) := by
        calc
          _ ≤ ∑ _t ∈ T, (diagQuadCount X (2 ^ t0.1) (2 ^ t0.2.1) t0.2.2 : ℝ) :=
            sum_le_sum fun t ht => ht0_max t ht
          _ = (T.card : ℝ) * (diagQuadCount X (2 ^ t0.1) (2 ^ t0.2.1) t0.2.2 : ℝ) := by
            rw [sum_const, nsmul_eq_mul]
      have hL_le_M : (L : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.div_le_self M 1000
      have hS_le : (S.card : ℝ) ≤ (M : ℝ) ^ 4 * (diagQuadCount X (2 ^ t0.1) (2 ^ t0.2.1) t0.2.2 : ℝ) := by
        calc
          (S.card : ℝ) ≤ (L : ℝ) * ((T.card : ℝ) * (diagQuadCount X (2 ^ t0.1) (2 ^ t0.2.1) t0.2.2 : ℝ)) :=
            hS_sum.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
          _ = ((L : ℝ) * (T.card : ℝ)) * (diagQuadCount X (2 ^ t0.1) (2 ^ t0.2.1) t0.2.2 : ℝ) := by ring
          _ ≤ ((M : ℝ) * (M : ℝ) ^ 3) * (diagQuadCount X (2 ^ t0.1) (2 ^ t0.2.1) t0.2.2 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hL_le_M hT_card (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
          _ = (M : ℝ) ^ 4 * (diagQuadCount X (2 ^ t0.1) (2 ^ t0.2.1) t0.2.2 : ℝ) := by ring
      rcases mem_product.mp ht0_mem with ⟨hr0, hsh0⟩
      rcases mem_product.mp hsh0 with ⟨hs0, hh0⟩
      have hmax500 := high_prime_bound_term hx_pos hX_ge_2x hX100 hM (Nat.div_le_self M 1000)
        hL_le_logX hlowM hX25_le hK0_pos hK0_ge1 hC2_le_K0 hC3_le_K0 h2_500_le_K0 hb2 hb3 hr0 hs0 hh0
      calc
        (S.card : ℝ) ^ 500
          ≤ ((M : ℝ) ^ 4 * (diagQuadCount X (2 ^ t0.1) (2 ^ t0.2.1) t0.2.2 : ℝ)) ^ 500 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hS_le 500
        _ = (M : ℝ) ^ 2000 * (diagQuadCount X (2 ^ t0.1) (2 ^ t0.2.1) t0.2.2 : ℝ) ^ 500 := by
            rw [mul_pow, ← pow_mul]
        _ ≤ (M : ℝ) ^ 2000 * (K0 * (M : ℝ) ^ 1000 * (X : ℝ) ^ 299) :=
            mul_le_mul_of_nonneg_left hmax500 (pow_nonneg (Nat.cast_nonneg _) _)
        _ = K0 * (M : ℝ) ^ 3000 * (X : ℝ) ^ 299 := by
            have hM3000 : (M : ℝ) ^ 2000 * (M : ℝ) ^ 1000 = (M : ℝ) ^ 3000 := by rw [← pow_add]
            calc
              (M : ℝ) ^ 2000 * (K0 * (M : ℝ) ^ 1000 * (X : ℝ) ^ 299)
                = K0 * ((M : ℝ) ^ 2000 * (M : ℝ) ^ 1000) * (X : ℝ) ^ 299 := by ac_rfl
              _ = K0 * (M : ℝ) ^ 3000 * (X : ℝ) ^ 299 := by rw [hM3000]
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      rw [hTne, sum_empty, mul_zero] at hS_sum
      have hS0 : (S.card : ℝ) = 0 := le_antisymm hS_sum (Nat.cast_nonneg _)
      rw [hS0, zero_pow (by norm_num)]
      exact mul_nonneg (mul_nonneg hK0_pos.le (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg (Nat.cast_nonneg _) _)
  have hM6000_x2 : (M : ℝ) ^ 6000 ≤ x ^ 2 := by
    have hM6000 : (M : ℝ) ^ 6000 ≤ x := by
      have h1 : (M : ℝ) ^ 6000 ≤ (2 : ℝ) ^ M := by exact_mod_cast pow_6000_le_two_pow M hM
      have h2 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (2 * M) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [h1, h2, hx_ge_2pow2M]
    have hx_ge1 : (1 : ℝ) ≤ x := by linarith
    calc
      (M : ℝ) ^ 6000 ≤ x := hM6000
      _ ≤ x ^ 2 := by nlinarith only [hx_ge1]
  have h1000 : (((2 : ℝ) ^ n) ^ k * (S.card : ℝ)) ^ 1000 ≤ ((K0 + 3) * x) ^ 1000 := by
    have hK0_nn : (0 : ℝ) ≤ K0 := hK0_pos.le
    have hK3_ge1 : (1 : ℝ) ≤ K0 + 3 := by linarith only [hK0_ge1]
    have hK0_le_K3 : K0 ≤ K0 + 3 := by linarith only [hK0_ge1]
    have h3_le_K3 : (3 : ℝ) ≤ K0 + 3 := by linarith only [hK0_ge1]
    have hS_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg _
    have hstep1 : (((2 : ℝ) ^ n) ^ k * (S.card : ℝ)) ^ 1000 =
        ((((2 : ℝ) ^ n) ^ k) ^ 5) ^ 200 * ((S.card : ℝ) ^ 500) ^ 2 := by
      rw [mul_pow, ← pow_mul (((2 : ℝ) ^ n) ^ k) 5 200, ← pow_mul (S.card : ℝ) 500 2]
    have hstep2 : (x ^ 2) ^ 200 * (K0 * (M : ℝ) ^ 3000 * (X : ℝ) ^ 299) ^ 2 =
        x ^ 400 * K0 ^ 2 * (M : ℝ) ^ 6000 * (X : ℝ) ^ 598 := by
      rw [mul_pow, mul_pow, ← pow_mul x 2 200, ← pow_mul (M : ℝ) 3000 2, ← pow_mul (X : ℝ) 299 2]
      rw [show 2 * 200 = 400 by rfl, show 3000 * 2 = 6000 by rfl, show 299 * 2 = 598 by rfl]
      simp only [mul_assoc]
    have hstep3 : x ^ 400 * K0 ^ 2 * x ^ 2 * (3 * x) ^ 598 =
        (K0 ^ 2 * (3 : ℝ) ^ 598) * x ^ 1000 := by
      rw [mul_pow]
      have hx_exp : x ^ 400 * x ^ 2 * x ^ 598 = x ^ 1000 := by
        rw [← pow_add, ← pow_add]
      calc
        x ^ 400 * K0 ^ 2 * x ^ 2 * ((3 : ℝ) ^ 598 * x ^ 598)
          = (K0 ^ 2 * (3 : ℝ) ^ 598) * (x ^ 400 * x ^ 2 * x ^ 598) := by ac_rfl
        _ = (K0 ^ 2 * (3 : ℝ) ^ 598) * x ^ 1000 := by rw [hx_exp]
    have hconst : K0 ^ 2 * (3 : ℝ) ^ 598 ≤ (K0 + 3) ^ 1000 := by
      have h2 : K0 ^ 2 ≤ (K0 + 3) ^ 2 := pow_le_pow_left₀ hK0_nn hK0_le_K3 2
      have h598 : (3 : ℝ) ^ 598 ≤ (K0 + 3) ^ 598 := pow_le_pow_left₀ (by norm_num) h3_le_K3 598
      have h600 : (K0 + 3) ^ 600 ≤ (K0 + 3) ^ 1000 := pow_le_pow_right₀ hK3_ge1 (by norm_num)
      calc
        K0 ^ 2 * (3 : ℝ) ^ 598 ≤ (K0 + 3) ^ 2 * (K0 + 3) ^ 598 :=
          mul_le_mul h2 h598 (pow_nonneg (by norm_num) _) (pow_nonneg (by linarith only [hK3_ge1]) _)
        _ = (K0 + 3) ^ 600 := by rw [← pow_add]
        _ ≤ (K0 + 3) ^ 1000 := h600
    calc
      (((2 : ℝ) ^ n) ^ k * (S.card : ℝ)) ^ 1000
        = ((((2 : ℝ) ^ n) ^ k) ^ 5) ^ 200 * ((S.card : ℝ) ^ 500) ^ 2 := hstep1
      _ ≤ (x ^ 2) ^ 200 * (K0 * (M : ℝ) ^ 3000 * (X : ℝ) ^ 299) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (pow_nonneg (by rw [h2pow]; exact h2M_pos.le) 5) hlow 200)
            (pow_le_pow_left₀ (pow_nonneg hS_nn 500) hS500 2)
            (pow_nonneg (pow_nonneg hS_nn 500) 2)
            (pow_nonneg (pow_nonneg hx_pos.le 2) 200)
      _ = x ^ 400 * K0 ^ 2 * (M : ℝ) ^ 6000 * (X : ℝ) ^ 598 := hstep2
      _ ≤ x ^ 400 * K0 ^ 2 * x ^ 2 * (3 * x) ^ 598 := by
          have h1 : x ^ 400 * K0 ^ 2 * (M : ℝ) ^ 6000 ≤ x ^ 400 * K0 ^ 2 * x ^ 2 :=
            mul_le_mul_of_nonneg_left hM6000_x2
              (mul_nonneg (pow_nonneg hx_pos.le 400) (pow_nonneg hK0_nn 2))
          exact mul_le_mul h1 (pow_le_pow_left₀ hX_nn hX_le_3x 598)
            (pow_nonneg hX_nn 598)
            (mul_nonneg (mul_nonneg (pow_nonneg hx_pos.le 400) (pow_nonneg hK0_nn 2))
              (pow_nonneg hx_pos.le 2))
      _ = (K0 ^ 2 * (3 : ℝ) ^ 598) * x ^ 1000 := hstep3
      _ ≤ (K0 + 3) ^ 1000 * x ^ 1000 :=
          mul_le_mul_of_nonneg_right hconst (pow_nonneg hx_pos.le 1000)
      _ = ((K0 + 3) * x) ^ 1000 := by rw [mul_pow]
  exact (pow_le_pow_iff_left₀ (mul_nonneg (by rw [h2pow]; exact h2M_pos.le) (Nat.cast_nonneg _))
    (mul_nonneg (by linarith only [hK0_ge1]) hx_pos.le) (by norm_num : 1000 ≠ 0)).mp h1000

/-- Exponent 5/2 to 63/25, low-and-huge-prime runs: fewer than (n*k/1000)/10 primes
in (2^(3*n*k/4), 2^(n*k)] square-dividing some v+j for j in Icc 1 (n*k/1000). -/
def H1 : Prop :=
  let bad (x : ℝ) (k : ℕ) := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)
  let highCount (n k v : ℕ) : ℕ :=
    ((Ioc (2 ^ (3 * (n * k) / 4)) (2 ^ (n * k))).filter fun p =>
      p.Prime ∧ ∃ j ∈ Icc 1 (n * k / 1000), p ^ 2 ∣ v + j).card
  ∀ n : ℕ, 4 ≤ n → ∃ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, K ≤ k →
    (((2:ℝ)^n)^k)^5 ≤ x^2 → x^25 < (((2:ℝ)^n)^k)^63 →
    ((2:ℝ)^n)^k * (((bad x k).filter fun v => ¬ (n * k / 1000) / 10 ≤ highCount n k v).card : ℝ) ≤ C*x

/-- Upper critical strip: U, V in [X^(29/100), X^(40/100)] and
X^(640/1000) <= U * V <= X^(701/1000), exponent 299/500 (4x4 determinant regime). -/
def H2 : Prop :=
  let diagQuadCount (X U V h : ℕ) : ℕ :=
    ((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
      ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
        Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h).card
  ∃ C : ℝ, 0 < C ∧ ∀ X U V h : ℕ, 100 ≤ X → 1 ≤ U → 1 ≤ V → 1 ≤ h →
    X ^ 29 ≤ U ^ 100 → U ^ 100 ≤ X ^ 40 →
    X ^ 29 ≤ V ^ 100 → V ^ 100 ≤ X ^ 40 →
    X ^ 640 ≤ (U * V) ^ 1000 → (U * V) ^ 1000 ≤ X ^ 701 →
    h ≤ Nat.log 2 X →
    (diagQuadCount X U V h : ℝ) ^ 500 ≤ C * (X : ℝ) ^ 299

/-- Lower critical strip: U, V in [X^(29/100), X^(40/100)] and
X^(299/500) <= U * V <= X^(640/1000), exponent 299/500 (6x6 determinant regime). -/
def H3 : Prop :=
  let diagQuadCount (X U V h : ℕ) : ℕ :=
    ((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
      ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
        Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h).card
  ∃ C : ℝ, 0 < C ∧ ∀ X U V h : ℕ, 100 ≤ X → 1 ≤ U → 1 ≤ V → 1 ≤ h →
    X ^ 29 ≤ U ^ 100 → U ^ 100 ≤ X ^ 40 →
    X ^ 29 ≤ V ^ 100 → V ^ 100 ≤ X ^ 40 →
    X ^ 299 ≤ (U * V) ^ 500 → (U * V) ^ 1000 ≤ X ^ 640 →
    h ≤ Nat.log 2 X →
    (diagQuadCount X U V h : ℝ) ^ 500 ≤ C * (X : ℝ) ^ 299

/-- Lower range: ((2^n)^k) at most x, with x^2 below ((2^n)^k)^5 (exponent below 5/2). -/
def H4 : Prop :=
  let bad (x : ℝ) (k : ℕ) := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)
  ∀ n : ℕ, 4 ≤ n → ∃ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, K ≤ k →
    ((2:ℝ)^n)^k ≤ x → x^2 < (((2:ℝ)^n)^k)^5 → ((2:ℝ)^n)^k * ((bad x k).card : ℝ) ≤ C*x


theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro low crit_upper crit_lower lower
  have high_prime_range := high_prime_range_aux crit_upper crit_lower
  intro n hn
  obtain ⟨K1, C1, hC1, hb1⟩ := low n hn
  obtain ⟨K2, C2, hC2, hb2⟩ := high_prime_range n hn
  obtain ⟨K4, C4, hC4, hb4⟩ := lower n hn
  refine ⟨max (max K1 K2) K4, max (C1 + C2) C4, lt_max_of_lt_left (add_pos hC1 hC2), ?_⟩
  filter_upwards [hb1, hb2, hb4, eventually_ge_atTop (0:ℝ)] with x h1 h2 h4 x0
  intro k hk hkx hkx63
  by_cases h : (((2:ℝ)^n)^k)^5 ≤ x^2
  · have hk1 : K1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
    have hk2 : K2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
    have b1 := h1 k hk1 h hkx63
    have b2 := h2 k hk2 h hkx63
    have hsplit : (((range (2 * ⌊x⌋₊ + 5)).filter fun v =>
        ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)).card : ℝ) =
      ((((range (2 * ⌊x⌋₊ + 5)).filter fun v =>
        ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)).filter fun v =>
          (n * k / 1000) / 10 ≤ ((Ioc (2 ^ (3 * (n * k) / 4)) (2 ^ (n * k))).filter fun p =>
            p.Prime ∧ ∃ j ∈ Icc 1 (n * k / 1000), p ^ 2 ∣ v + j).card).card : ℝ) +
      ((((range (2 * ⌊x⌋₊ + 5)).filter fun v =>
        ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)).filter fun v =>
          ¬ (n * k / 1000) / 10 ≤ ((Ioc (2 ^ (3 * (n * k) / 4)) (2 ^ (n * k))).filter fun p =>
            p.Prime ∧ ∃ j ∈ Icc 1 (n * k / 1000), p ^ 2 ∣ v + j).card).card : ℝ) := by
      exact_mod_cast (card_filter_add_card_filter_not _).symm
    have hsum : ((2:ℝ)^n)^k * (((range (2 * ⌊x⌋₊ + 5)).filter fun v =>
        ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)).card : ℝ) ≤ (C1 + C2) * x := by
      rw [hsplit, mul_add]
      linarith
    exact le_trans hsum (mul_le_mul_of_nonneg_right (le_max_left _ _) x0)
  · have hk4 : K4 ≤ k := le_trans (le_max_right _ _) hk
    exact le_trans (h4 k hk4 hkx (lt_of_not_ge h))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) x0)

end OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
