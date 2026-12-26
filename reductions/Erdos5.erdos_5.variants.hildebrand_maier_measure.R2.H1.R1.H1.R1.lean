import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.hildebrand_maier_measure.R2.H1.R1.H1.R1 of step Erdos5.erdos_5.variants.hildebrand_maier_measure.R2.H1.R1.H1
-- Credit: @Rexarrior
-- Agent: OpenResearch | Codex
-- Model: gpt-6.3-astra
-- Earlier case triage: Kimi (OpenResearch | OpenCode).
-- uses note #759752
-- uses note #759963

/-!
The one-gap Maier matrix needs all reduced columns at the same scale.
H1 removes prime powers and the logarithmic weights with room for two lost
entries per column. H2 asks for uniqueness of a possible exceptional real
zero, H3 gives a truncated explicit formula, and H4 bounds its weighted
zero sum on good moduli. Together H3 and H4 yield a fixed relative error
for psi in every reduced residue class.

Following @flash631's notes, we work with the primitive conductors dividing
the modulus. Their sets are nested along the primorials, so a sufficiently
close zero at every late level would persist forever. This gives arbitrarily
large good primorials. We use both endpoints at a single fixed exponent,
chosen after the width of the exceptional interval.
-/

open Filter Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_nonneg)

namespace OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1_H1_R1

/-- Uniform, unweighted extraction from a dyadic von Mangoldt lower bound. -/
def H1 : Prop :=
  ∀ᶠ q : ℕ in atTop, ∀ X : ℕ, q^4 ≤ X → ∀ a : ℕ,
    (X : ℝ) / 2 ≤ (q.totient : ℝ) *
      (∑ n ∈ (Ioc X (2*X)).filter (fun n => a ≡ n [MOD q]), vonMangoldt n) →
    (X : ℝ) ≤ 4 * (q.totient : ℝ) * log (2*X : ℕ) *
      ((((Ioc X (2*X)).filter (fun n => n.Prime ∧ a ≡ n [MOD q])).card : ℝ) - 2)

/-- Landau–Page uniqueness restricted to primitive conductors dividing q. -/
def H2 : Prop :=
  let E := fun (q : ℕ) (β : ℝ) => 0 < β ∧ β < 1 ∧
    ∃ d : ℕ, d+1 ∣ q ∧ ∃ χ : DirichletCharacter ℂ (d+1),
      χ.IsPrimitive ∧ χ ≠ 1 ∧ DirichletCharacter.LFunction χ (β : ℂ) = 0
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℕ in atTop,
    ∀ β γ : ℝ, E q β → E q γ →
      (1-β)*log q < c → (1-γ)*log q < c → β = γ

open scoped Classical

/-- Truncated explicit formula in a reduced residue class. -/
def H3 : Prop :=
  let I := Σ r : ℕ, DirichletCharacter ℂ r
  let L := fun (e : I) (s : ℂ) => if h : e.1 = 0 then 0 else
    haveI : NeZero e.1 := ⟨h⟩
    DirichletCharacter.LFunction e.2 s
  let F := fun q : ℕ => q.divisors.sigma (fun r =>
    Finset.univ.filter (fun χ : DirichletCharacter ℂ r => χ.IsPrimitive))
  ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
    ∀ᶠ Y : ℕ in atTop,
    let x := Y + 1
    let P := ⌊(x : ℝ) ^ θ⌋₊
    ∀ q : ℕ, 2 ≤ q → q ≤ P → q^2 ≤ Y →
    ∃ Z : I → Finset ℂ, (∀ e ρ, ρ ∈ Z e → L e ρ = 0 ∧ ρ ≠ 1 ∧
        97 / 100 ≤ ρ.re ∧ |ρ.im| ≤ ((P ^ 4 + 1 : ℕ) : ℝ)) ∧
      ∀ a : ℕ, a.Coprime q →
      |(q.totient : ℝ) * (∑ n ∈ Ioc 0 Y,
        if a ≡ n [MOD q] then vonMangoldt n else 0) - (Y : ℝ)| ≤
        (Y : ℝ)/16 + 2 * x * (∑ e ∈ F q, ∑ ρ ∈ Z e,
        (max 1 (analyticOrderAt (L e) ρ).toNat : ℕ) * (x : ℝ) ^ (-(1 - ρ.re) / 2))

/-- Weighted log-free density bound on moduli free of exceptional real zeros. -/
def H4 : Prop :=
  let I := Σ r : ℕ, DirichletCharacter ℂ r
  let L := fun (e : I) (s : ℂ) => if h : e.1 = 0 then 0 else
    haveI : NeZero e.1 := ⟨h⟩
    DirichletCharacter.LFunction e.2 s
  let F := fun q : ℕ => q.divisors.sigma (fun r =>
    Finset.univ.filter (fun χ : DirichletCharacter ℂ r => χ.IsPrimitive))
  ∀ ε : ℝ, 0 < ε → ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
    ∀ᶠ Y : ℕ in atTop,
    let x := Y + 1
    let P := ⌊(x : ℝ) ^ θ⌋₊
    ∀ q : ℕ, 2 ≤ q → q ≤ P →
    (∀ β : ℝ, (0 < β ∧ β < 1 ∧
      ∃ d : ℕ, d+1 ∣ q ∧ ∃ χ : DirichletCharacter ℂ (d+1),
        χ.IsPrimitive ∧ χ ≠ 1 ∧ DirichletCharacter.LFunction χ (β : ℂ) = 0) →
      ε ≤ (1-β)*log q) →
    ∀ Z : I → Finset ℂ, (∀ e ρ, ρ ∈ Z e → L e ρ = 0 ∧ ρ ≠ 1 ∧
        97 / 100 ≤ ρ.re ∧ |ρ.im| ≤ ((P ^ 4 + 1 : ℕ) : ℝ)) →
      (∑ e ∈ F q, ∑ ρ ∈ Z e,
        (max 1 (analyticOrderAt (L e) ρ).toNat : ℕ) * (x : ℝ) ^ (-(1 - ρ.re) / 2)) ≤ (1 : ℝ)/64

lemma log_bounds : ∀ᶠ z : ℕ in atTop,
    (z : ℝ)/2 ≤ log (primorial z) ∧ log (primorial z) ≤ 2*(z : ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1.eventually_theta_ge_half]
    with z hz
  have he := Chebyshev.theta_eq_log_primorial (z : ℝ)
  rw [Nat.floor_natCast] at he
  rw [← he]
  refine ⟨hz, (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg z)).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

/-- At consecutive levels a gap small enough to be bad at the first level
is in the wider uniqueness range at the second. -/
lemma good_levels (E : ℕ → ℝ → Prop)
    (hlift : ∀ z β, E z β → E (z+1) β)
    (hpos : ∀ z β, E z β → β < 1)
    {c : ℝ} (hc : 0 < c)
    (huniq : ∀ᶠ z : ℕ in atTop, ∀ β γ : ℝ, E z β → E z γ →
      (1-β)*log (primorial z) < c → (1-γ)*log (primorial z) < c → β = γ) :
    ∀ N : ℕ, ∃ z ≥ N, ∀ β : ℝ, E z β → c/8 ≤ (1-β)*log (primorial z) := by
  intro N
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (((huniq.and log_bounds).and (eventually_ge_atTop N)).and (eventually_ge_atTop 1))
  by_contra! h
  have bad (k : ℕ) : ∃ β : ℝ, E (m+k) β ∧
      (1-β)*log (primorial (m+k)) < c/8 :=
    h (m+k) (hm _ (Nat.le_add_right m k)).1.2
  choose β hβ ht using bad
  have stay (k : ℕ) : β k = β (k+1) := by
    have hu := hm (m+k) (Nat.le_add_right m k)
    have hv := hm (m+(k+1)) (Nat.le_add_right m _)
    apply hv.1.1.1 _ _ (hlift _ _ (hβ k)) (hβ (k+1))
    · have hscale : log (primorial (m+(k+1))) ≤ 8*log (primorial (m+k)) := by
        have h1 : (1:ℝ) ≤ ((m+k:ℕ):ℝ) := by exact_mod_cast hu.2
        have h2 := hv.1.1.2.2
        have h3 := hu.1.1.2.1
        push_cast at h1 h2 h3
        linarith only [h1,h2,h3]
      have hmul := mul_le_mul_of_nonneg_left hscale (sub_nonneg.mpr (hpos _ _ (hβ k)).le)
      linarith only [hmul, ht k]
    · linarith only [ht (k+1), hc]
  have const (k : ℕ) : β k = β 0 := by
    induction k with
    | zero => rfl
    | succ k ih => exact (stay k).symm.trans ih
  have hp := sub_pos.mpr (hpos _ _ (hβ 0))
  obtain ⟨k,hk⟩ := exists_nat_gt (c / (1 - β 0))
  have hs : c < ((m+k : ℕ):ℝ) * (1-β 0) := by
    apply (div_lt_iff₀ hp).mp
    exact hk.trans_le (Nat.cast_le.mpr (Nat.le_add_left k m))
  have hh := ht k
  rw [const k] at hh
  have he := mul_le_mul_of_nonneg_left
    (hm (m+k) (Nat.le_add_right m k)).1.1.2.1 hp.le
  linarith only [hs,he,hh,hc]

lemma dyadic_psi (q a X : ℕ)
    (h : ∀ Y : ℕ, X ≤ Y →
      |(q.totient : ℝ) * (∑ n ∈ Ioc 0 Y,
        if a ≡ n [MOD q] then vonMangoldt n else 0) - (Y : ℝ)| ≤ (Y : ℝ)/8) :
    (X : ℝ) / 2 ≤ (q.totient : ℝ) *
      (∑ n ∈ (Ioc X (2*X)).filter (fun n => a ≡ n [MOD q]), vonMangoldt n) := by
  have h₀ := (abs_le.mp (h X le_rfl)).2
  have h₁ := (abs_le.mp (h (2*X) (by omega))).1
  rw [← sum_Ioc_consecutive _ (Nat.zero_le X) (show X ≤ 2*X by omega)] at h₁
  rw [sum_filter]
  push_cast at h₁
  linarith only [h₀,h₁,Nat.cast_nonneg (α := ℝ) X]

lemma scale_count {q R : ℕ} (hq : 2 ≤ q) (hR : q ≤ R) {C m : ℝ} (hC : 12 ≤ C)
    (h : ((R*q : ℕ) : ℝ) ≤ 4 * (q.totient : ℝ) * log (2*(R*q) : ℕ) * (m-2)) :
    (R : ℝ) ≤ C * ((q.totient : ℝ) / q * log R) * (m-2) := by
  have hqp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hRp : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hlog : log (2*(R*q) : ℕ) ≤ 3 * log R := by
    push_cast
    rw [log_mul (by norm_num) (by positivity), log_mul hRp.ne' hqp.ne']
    have h2 : log 2 ≤ log (q : ℝ) := log_le_log (by norm_num) (by exact_mod_cast hq)
    have h3 := log_le_log hqp (Nat.cast_le.mpr hR)
    linarith
  have hm : 0 ≤ m - 2 := by
    by_contra! hneg
    have := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by positivity : 0 ≤ 4 * (q.totient : ℝ))
        (Real.log_natCast_nonneg (2*(R*q)))) hneg.le
    rw [Nat.cast_mul] at h
    exact (mul_pos hRp hqp).not_ge (h.trans this)
  apply le_of_mul_le_mul_right _ hqp
  rw [Nat.cast_mul] at h
  calc
    _ ≤ _ := h
    _ ≤ 4 * (q.totient : ℝ) * (3 * log R) * (m-2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) hm
    _ = 12 * ((q.totient : ℝ) / q * log R) * (m-2) * q := by field_simp; ring
    _ ≤ _ := by
      have hl := Real.log_natCast_nonneg R
      gcongr

lemma psi_of_explicit_density : H3 → H4 →
  ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, 3 ≤ D ∧ ∀ᶠ q : ℕ in atTop,
    (∀ β : ℝ, (0 < β ∧ β < 1 ∧
      ∃ d : ℕ, d+1 ∣ q ∧ ∃ χ : DirichletCharacter ℂ (d+1),
        χ.IsPrimitive ∧ χ ≠ 1 ∧ DirichletCharacter.LFunction χ (β : ℂ) = 0) →
      ε ≤ (1-β)*log q) →
    ∀ a : ℕ, a.Coprime q → ∀ Y : ℕ, q^D ≤ Y →
      |(q.totient : ℝ) * (∑ n ∈ Ioc 0 Y,
        if a ≡ n [MOD q] then vonMangoldt n else 0) - (Y : ℝ)| ≤ (Y : ℝ)/8 := by
  intro h₁ h₂ ε hε
  obtain ⟨θ₁, ht₁, hE⟩ := h₁
  obtain ⟨θ₂, ht₂, hZ⟩ := h₂ ε hε
  let θ := min θ₁ θ₂
  have ht : 0 < θ := lt_min ht₁ ht₂
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hE θ ht (min_le_left _ _))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hZ θ ht (min_le_right _ _))
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / θ)
  let D := d + 3
  have hD : 3 ≤ D := by omega
  have htD : 1 ≤ (D : ℝ) * θ := by
    have := (div_lt_iff₀ ht).mp hd
    exact this.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show d ≤ D by omega)) ht.le)
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop N, eventually_ge_atTop 2]
    with q hMq hNq hq
  intro hgood a ha Y hY
  have hqY : q ≤ Y := (Nat.le_self_pow (by omega : D ≠ 0) q).trans hY
  have hq2 : q ^ 2 ≤ Y := (Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 2 ≤ D)).trans hY
  have hqP : q ≤ ⌊((Y + 1 : ℕ) : ℝ) ^ θ⌋₊ := by
    apply Nat.le_floor
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    calc
      (q : ℝ) = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (q : ℝ) ^ ((D : ℝ) * θ) := Real.rpow_le_rpow_of_exponent_le hq1 htD
      _ = ((q : ℝ) ^ D) ^ θ := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (show q^D ≤ Y + 1 by omega)) ht.le
  obtain ⟨Z,hzeros,he⟩ := hM Y (hMq.trans hqY) q hq hqP hq2
  have hz := hN Y (hNq.trans hqY) q hq hqP hgood Z hzeros
  refine (he a ha).trans ((add_le_add_right (mul_le_mul_of_nonneg_left hz (by positivity)) _).trans ?_)
  have hy : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  push_cast
  linarith

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1.H1 := by
  intro h₁ h₂ he hz
  have h₃ := psi_of_explicit_density he hz
  obtain ⟨c, hc, huniq⟩ := h₂
  obtain ⟨D, hD, hpsi⟩ := h₃ (c/8) (by positivity)
  have hqtop : Tendsto primorial atTop atTop :=
    tendsto_atTop_mono (fun _ => le_primorial_self) tendsto_id
  let E := fun (z : ℕ) (β : ℝ) => 0 < β ∧ β < 1 ∧
    ∃ d : ℕ, d+1 ∣ primorial z ∧ ∃ χ : DirichletCharacter ℂ (d+1),
      χ.IsPrimitive ∧ χ ≠ 1 ∧ DirichletCharacter.LFunction χ (β : ℂ) = 0
  have hlift : ∀ z β, E z β → E (z+1) β := by
    rintro z β ⟨h0,h1,d,hd,hχ⟩
    exact ⟨h0,h1,d,dvd_trans hd (primorial_dvd_primorial (Nat.le_succ z)),hχ⟩
  let C := 12 + 2*(D : ℝ)
  have hC : 12 ≤ C := le_add_of_nonneg_right (by positivity)
  have hCp : 0 < C := by linarith
  refine ⟨C,hCp,?_⟩
  intro Z
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    ((log_bounds.and (hqtop.eventually (Filter.Eventually.and hpsi h₁))).and
      (eventually_ge_atTop (max 2 Z)))
  obtain ⟨z,hz,hgood⟩ := good_levels E hlift (fun _ _ h => h.2.1) hc
    (hqtop.eventually huniq) m
  obtain ⟨⟨⟨hlo,hhi⟩,hψ,hextract⟩,hZ⟩ := hm z hz
  let q := primorial z
  have hzq : z ≤ q := le_primorial_self
  have hq : 2 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hR : q ≤ q^D := Nat.le_self_pow (by omega) _
  have hlog : log ((q^D : ℕ) : ℝ) = (D : ℝ) * log q := by rw [Nat.cast_pow, log_pow]
  have hlq := Real.log_natCast_nonneg q
  have hd : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  refine ⟨z,q^D,?_⟩
  refine ⟨by omega,by omega,hzq.trans hR,?_,?_,?_⟩
  · rw [hlog]
    calc
      (z : ℝ)/C ≤ (z : ℝ)/2 := div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by linarith)
      _ ≤ log q := hlo
      _ ≤ _ := le_mul_of_one_le_left hlq hd
  · change log (((q^D*q : ℕ) : ℝ)) ≤ _
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity), hlog]
    change log q ≤ 2*(z : ℝ) at hhi
    dsimp [C]
    linarith only [mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg D),hhi,
      Nat.cast_nonneg (α := ℝ) z]
  · intro a ha
    apply scale_count hq hR hC
    rw [Nat.mul_assoc 2]
    have h4 : q^4 ≤ q^D*q := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right hq1 (by omega)
    apply hextract _ h4 a
    apply dyadic_psi
    intro Y hY
    exact hψ hgood a ha Y ((Nat.le_mul_of_pos_right _ (by omega : 0 < q)).trans hY)

end OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1_H1_R1
