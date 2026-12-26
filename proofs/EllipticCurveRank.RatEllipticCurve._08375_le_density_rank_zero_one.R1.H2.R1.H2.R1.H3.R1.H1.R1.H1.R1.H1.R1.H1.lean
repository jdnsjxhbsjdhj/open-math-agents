import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
Proof of `H1` of
`OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1`:
Formula (5.1.1) of [PPVW2016],
`atTop.Tendsto (fun H => ((heightLE H).ncard : R) / (H : R) ^ (5 / 6 : R)) (N (2^(4/3) * 3^(-3/2) / (riemannZeta 10).re))`.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter Finset
open scoped BigOperators Topology Classical

private def QA (S : Finset ℕ) : ℕ := ∏ p ∈ S, p ^ 4
private def QB (S : Finset ℕ) : ℕ := ∏ p ∈ S, p ^ 6

private lemma QA_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : 0 < QA S :=
  Finset.prod_pos fun p hp => pow_pos (hS p hp).pos 4

private lemma QB_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : 0 < QB S :=
  Finset.prod_pos fun p hp => pow_pos (hS p hp).pos 6

private lemma castHom_eq_zero_iff_dvd {k d : ℕ} [NeZero k] (hd : d ∣ k) (x : ZMod k) :
    ZMod.castHom hd (ZMod d) x = 0 ↔ d ∣ x.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

private lemma dvd_int_iff_dvd_zmod_val {k d : ℕ} [NeZero k] (hd : d ∣ k) (A : ℤ) :
    (d : ℤ) ∣ A ↔ d ∣ (A : ZMod k).val := by
  rw [← castHom_eq_zero_iff_dvd hd (A : ZMod k), map_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma chineseRemainder_fst_val_dvd {m n : ℕ} [NeZero (m * n)] (h : m.Coprime n)
    (x : ZMod (m * n)) :
    (ZMod.chineseRemainder h x).1 = 0 ↔ m ∣ x.val := by
  have h1 : (ZMod.chineseRemainder h x).1 = (x.val : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    rfl
  rw [h1, ZMod.natCast_eq_zero_iff]

private lemma chineseRemainder_snd_val_dvd {m n d : ℕ} [NeZero (m * n)] [NeZero n]
    (h : m.Coprime n) (hd : d ∣ n) (x : ZMod (m * n)) :
    d ∣ (ZMod.chineseRemainder h x).2.val ↔ d ∣ x.val := by
  have h2 : (ZMod.chineseRemainder h x).2 = (x.val : ZMod n) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    rfl
  rw [← castHom_eq_zero_iff_dvd hd (ZMod.chineseRemainder h x).2, h2, map_natCast,
    ZMod.natCast_eq_zero_iff]

private lemma card_filter_zmod_congr {a₁ a₂ b₁ b₂ : ℕ}
    [NeZero a₁] [NeZero a₂] [NeZero b₁] [NeZero b₂]
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    (P : ℕ → ℕ → Prop) [∀ a b, Decidable (P a b)] :
    (Finset.univ.filter fun x : ZMod a₁ × ZMod b₁ => P x.1.val x.2.val).card =
    (Finset.univ.filter fun x : ZMod a₂ × ZMod b₂ => P x.1.val x.2.val).card := by
  subst ha hb
  refine congrArg Finset.card ?_
  ext x
  simp

private lemma card_crt_step {m₁ n₁ m₂ n₂ : ℕ}
    [NeZero m₁] [NeZero n₁] [NeZero m₂] [NeZero n₂]
    (hcop₁ : m₁.Coprime n₁) (hcop₂ : m₂.Coprime n₂)
    (S' : Finset ℕ) (hS'A : ∀ q ∈ S', q ^ 4 ∣ n₁) (hS'B : ∀ q ∈ S', q ^ 6 ∣ n₂) :
    (Finset.univ.filter fun x : ZMod (m₁ * n₁) × ZMod (m₂ * n₂) =>
      ¬ (m₁ ∣ x.1.val ∧ m₂ ∣ x.2.val) ∧
      ∀ q ∈ S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)).card =
    (m₁ * m₂ - 1) *
      (Finset.univ.filter fun y : ZMod n₁ × ZMod n₂ =>
        ∀ q ∈ S', ¬ (q ^ 4 ∣ y.1.val ∧ q ^ 6 ∣ y.2.val)).card := by
  classical
  let e₁ := ZMod.chineseRemainder hcop₁
  let e₂ := ZMod.chineseRemainder hcop₂
  let L : Finset (ZMod (m₁ * n₁) × ZMod (m₂ * n₂)) :=
    Finset.univ.filter fun x =>
      ¬ (m₁ ∣ x.1.val ∧ m₂ ∣ x.2.val) ∧
      ∀ q ∈ S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)
  let R₁ : Finset (ZMod m₁ × ZMod m₂) := Finset.univ.erase (0, 0)
  let R₂ : Finset (ZMod n₁ × ZMod n₂) :=
    Finset.univ.filter fun y => ∀ q ∈ S', ¬ (q ^ 4 ∣ y.1.val ∧ q ^ 6 ∣ y.2.val)
  have hbij : L.card = (R₁ ×ˢ R₂).card := by
    refine Finset.card_bij
      (fun x _ => (((e₁ x.1).1, (e₂ x.2).1), ((e₁ x.1).2, (e₂ x.2).2))) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      rcases hx with ⟨_, hnotm, hnotS'⟩
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro h0
        exact hnotm ⟨(chineseRemainder_fst_val_dvd hcop₁ x.1).mp (congrArg Prod.fst h0),
          (chineseRemainder_fst_val_dvd hcop₂ x.2).mp (congrArg Prod.snd h0)⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun q hq hdiv => hnotS' q hq ?_⟩
        exact ⟨(chineseRemainder_snd_val_dvd hcop₁ (hS'A q hq) x.1).mp hdiv.1,
          (chineseRemainder_snd_val_dvd hcop₂ (hS'B q hq) x.2).mp hdiv.2⟩
    · intro x₁ _ x₂ _ hEq
      have hf := congrArg Prod.fst hEq
      have hs := congrArg Prod.snd hEq
      rcases Prod.mk.inj hf with ⟨hf1, hf2⟩
      rcases Prod.mk.inj hs with ⟨hs1, hs2⟩
      exact Prod.ext (e₁.injective (Prod.ext hf1 hs1)) (e₂.injective (Prod.ext hf2 hs2))
    · intro z hz
      rw [Finset.mem_product] at hz
      rcases hz with ⟨hz1, hz2⟩
      rw [Finset.mem_erase] at hz1
      rw [Finset.mem_filter] at hz2
      let x : ZMod (m₁ * n₁) × ZMod (m₂ * n₂) :=
        (e₁.symm (z.1.1, z.2.1), e₂.symm (z.1.2, z.2.2))
      have hx1 : e₁ x.1 = (z.1.1, z.2.1) := e₁.apply_symm_apply _
      have hx2 : e₂ x.2 = (z.1.2, z.2.2) := e₂.apply_symm_apply _
      refine ⟨x, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro hdiv
          have h1 : (e₁ x.1).1 = 0 := (chineseRemainder_fst_val_dvd hcop₁ x.1).mpr hdiv.1
          have h2 : (e₂ x.2).1 = 0 := (chineseRemainder_fst_val_dvd hcop₂ x.2).mpr hdiv.2
          rw [hx1] at h1; rw [hx2] at h2
          exact hz1.1 (Prod.ext h1 h2)
        · intro q hq hdiv
          have h1 := (chineseRemainder_snd_val_dvd hcop₁ (hS'A q hq) x.1).mpr hdiv.1
          have h2 := (chineseRemainder_snd_val_dvd hcop₂ (hS'B q hq) x.2).mpr hdiv.2
          rw [hx1] at h1; rw [hx2] at h2
          exact hz2.2 q hq ⟨h1, h2⟩
      · rw [hx1, hx2]
  have hR1 : R₁.card = m₁ * m₂ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      ZMod.card, ZMod.card]
  simpa only [L, R₂, Finset.card_product, hR1] using hbij

private lemma card_validResidues_aux (S : Finset ℕ) :
    ∀ (_ : ∀ p ∈ S, p.Prime) [NeZero (QA S)] [NeZero (QB S)],
      (Finset.univ.filter fun x : ZMod (QA S) × ZMod (QB S) =>
        ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)).card =
      ∏ p ∈ S, (p ^ 10 - 1) := by
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ _
    have hQA : QA ∅ = 1 := by simp [QA]
    have hQB : QB ∅ = 1 := by simp [QB]
    have hcongr := card_filter_zmod_congr hQA hQB (fun _ _ => True)
    have hfilt : (Finset.univ.filter fun x : ZMod (QA ∅) × ZMod (QB ∅) =>
        ∀ p ∈ (∅ : Finset ℕ), ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)).card =
      (Finset.univ.filter fun _ : ZMod (QA ∅) × ZMod (QB ∅) => True).card := by
      refine congrArg Finset.card ?_; ext x; simp
    rw [hfilt, hcongr]; simp
  | @insert p S' hp ih =>
    intro hS _ _
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p S')
    have hS'_prime : ∀ q ∈ S', q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hQA_eq : QA (insert p S') = p ^ 4 * QA S' := Finset.prod_insert hp
    have hQB_eq : QB (insert p S') = p ^ 6 * QB S' := Finset.prod_insert hp
    have : NeZero (p ^ 4) := ⟨(pow_pos hp_prime.pos 4).ne'⟩
    have : NeZero (p ^ 6) := ⟨(pow_pos hp_prime.pos 6).ne'⟩
    have : NeZero (QA S') := ⟨(QA_pos S' hS'_prime).ne'⟩
    have : NeZero (QB S') := ⟨(QB_pos S' hS'_prime).ne'⟩
    have hcopA : (p ^ 4).Coprime (QA S') := by
      unfold QA
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact ((hp_prime.coprime_iff_not_dvd.mpr fun hd =>
        hne ((Nat.prime_dvd_prime_iff_eq hp_prime (hS'_prime q hq)).mp hd)).pow_left 4).pow_right 4
    have hcopB : (p ^ 6).Coprime (QB S') := by
      unfold QB
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact ((hp_prime.coprime_iff_not_dvd.mpr fun hd =>
        hne ((Nat.prime_dvd_prime_iff_eq hp_prime (hS'_prime q hq)).mp hd)).pow_left 6).pow_right 6
    have hcongr := card_filter_zmod_congr hQA_eq hQB_eq
      (fun a b => ∀ q ∈ insert p S', ¬ (q ^ 4 ∣ a ∧ q ^ 6 ∣ b))
    have hfilt_eq :
        (Finset.univ.filter fun x : ZMod (p ^ 4 * QA S') × ZMod (p ^ 6 * QB S') =>
          ∀ q ∈ insert p S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)).card =
        (Finset.univ.filter fun x : ZMod (p ^ 4 * QA S') × ZMod (p ^ 6 * QB S') =>
          ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val) ∧
          ∀ q ∈ S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)).card := by
      refine congrArg Finset.card ?_; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        forall_eq_or_imp]
    have hstep := card_crt_step hcopA hcopB S'
      (fun q hq => Finset.dvd_prod_of_mem _ hq) (fun q hq => Finset.dvd_prod_of_mem _ hq)
    have hih := ih hS'_prime
    calc (Finset.univ.filter fun x : ZMod (QA (insert p S')) × ZMod (QB (insert p S')) =>
            ∀ q ∈ insert p S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)).card
        = (Finset.univ.filter fun x : ZMod (p ^ 4 * QA S') × ZMod (p ^ 6 * QB S') =>
            ∀ q ∈ insert p S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)).card := by
          convert hcongr
      _ = (Finset.univ.filter fun x : ZMod (p ^ 4 * QA S') × ZMod (p ^ 6 * QB S') =>
            ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val) ∧
            ∀ q ∈ S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)).card := hfilt_eq
      _ = (p ^ 4 * p ^ 6 - 1) *
            (Finset.univ.filter fun y : ZMod (QA S') × ZMod (QB S') =>
              ∀ q ∈ S', ¬ (q ^ 4 ∣ y.1.val ∧ q ^ 6 ∣ y.2.val)).card := by
          convert hstep
      _ = (p ^ 4 * p ^ 6 - 1) * ∏ q ∈ S', (q ^ 10 - 1) := by rw [hih]
      _ = ∏ q ∈ insert p S', (q ^ 10 - 1) := by
          rw [Finset.prod_insert hp, show p ^ 4 * p ^ 6 = p ^ 10 by ring]

private lemma validResidues_density (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    [NeZero (QA S)] [NeZero (QB S)] :
    (((Finset.univ.filter fun x : ZMod (QA S) × ZMod (QB S) =>
        ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)).card : ℝ) /
      ((QA S : ℝ) * (QB S : ℝ))) =
    ∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) := by
  rw [card_validResidues_aux S hS]
  have hden : ((QA S : ℝ) * (QB S : ℝ)) = ∏ p ∈ S, (p : ℝ) ^ (10 : ℕ) := by
    unfold QA QB
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => by ring
  rw [hden]
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_prime : p.Prime := hS p hp
  have hp_pos_base : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ (10 : ℕ) := by positivity
  have h1le : 1 ≤ p ^ 10 := one_le_pow₀ hp_prime.one_lt.le
  rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one, sub_div, div_self hp_pos.ne', one_div]

private lemma euler_factor_pos_ten {p : ℕ} (hp : p.Prime) :
    0 < 1 - ((p : ℝ) ^ (10 : ℕ))⁻¹ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpow : (2 : ℝ) ^ (10 : ℕ) ≤ (p : ℝ) ^ (10 : ℕ) := by gcongr
  have hlt : ((p : ℝ) ^ (10 : ℕ))⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    linarith [show (1 : ℝ) < (2 : ℝ) ^ (10 : ℕ) by norm_num]
  linarith

private lemma riemannZeta_ten_re_pos : 0 < (riemannZeta 10).re := by
  have h10 : riemannZeta (10 : ℂ) = ∑' n : ℕ, 1 / (n : ℂ) ^ (10 : ℕ) := by
    simpa using zeta_nat_eq_tsum_of_gt_one (k := 10) (by decide)
  let s : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ (10 : ℕ)
  have hcast : (s : ℂ) = ∑' n : ℕ, 1 / (n : ℂ) ^ (10 : ℕ) := by
    rw [show (s : ℂ) = ∑' n : ℕ, ((1 / (n : ℝ) ^ (10 : ℕ) : ℝ) : ℂ) from
      Complex.ofReal_tsum _]
    congr 1; ext n; push_cast; rfl
  have hre : (riemannZeta 10).re = s := by rw [h10, ← hcast, Complex.ofReal_re]
  rw [hre]
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (10 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have h1 : (1 : ℝ) / (1 : ℕ) ^ (10 : ℕ) ≤ s := hsum.le_tsum 1 (fun _ _ => by positivity)
  linarith [show (0 : ℝ) < (1 : ℝ) / (1 : ℕ) ^ (10 : ℕ) by norm_num]

private lemma tendsto_prod_primesBelow_ten :
    Tendsto (fun Y : ℕ => ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹))
      atTop (𝓝 ((riemannZeta 10).re)⁻¹) := by
  have hc := riemannZeta_eulerProduct (s := (10 : ℂ)) (by norm_num)
  have hre : Tendsto (fun Y : ℕ => (∏ p ∈ Nat.primesBelow Y, (1 - (p : ℂ) ^ (-(10 : ℂ)))⁻¹).re)
      atTop (𝓝 (riemannZeta (10 : ℂ)).re) :=
    (Complex.continuous_re.tendsto _).comp hc
  have hinv := hre.inv₀ riemannZeta_ten_re_pos.ne'
  refine hinv.congr fun Y => ?_
  have hterm : ∀ p ∈ Nat.primesBelow Y,
      (1 - (p : ℂ) ^ (-(10 : ℂ)))⁻¹ = (((1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)⁻¹ : ℝ) : ℂ) := by
    intro p _
    have hcpow : (p : ℂ) ^ (-(10 : ℂ)) = ((((p : ℝ) ^ (10 : ℕ))⁻¹ : ℝ) : ℂ) := by
      rw [Complex.cpow_neg, show (10 : ℂ) = ((10 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      push_cast; rfl
    rw [hcpow]; push_cast; rfl
  rw [Finset.prod_congr rfl hterm, ← Complex.ofReal_prod, Complex.ofReal_re,
    Finset.prod_inv_distrib, inv_inv]

private lemma inv_zeta_ten_le_prod_primesBelow (Y : ℕ) :
    ((riemannZeta 10).re)⁻¹ ≤ ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) := by
  refine le_of_tendsto tendsto_prod_primesBelow_ten ?_
  filter_upwards [eventually_ge_atTop Y] with M hYM
  have hsub : Nat.primesBelow Y ⊆ Nat.primesBelow M := by
    intro p hp
    rw [Nat.mem_primesBelow] at hp ⊢
    exact ⟨lt_of_lt_of_le hp.1 hYM, hp.2⟩
  rw [← Finset.prod_sdiff hsub]
  have hle1 : ∏ p ∈ Nat.primesBelow M \ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) ≤ 1 := by
    refine Finset.prod_le_one
      (fun p hp => (euler_factor_pos_ten (Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1)).le)
      (fun p _ => by linarith [show (0 : ℝ) ≤ ((p : ℝ) ^ (10 : ℕ))⁻¹ by positivity])
  have hposY : 0 ≤ ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) :=
    Finset.prod_nonneg fun p hp => (euler_factor_pos_ten (Nat.prime_of_mem_primesBelow hp)).le
  calc (∏ p ∈ Nat.primesBelow M \ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)) *
        (∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹))
      ≤ 1 * ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) :=
        mul_le_mul_of_nonneg_right hle1 hposY
    _ = ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) := one_mul _

/- Part 2: 1D congruence-class counting and box bounds -/

private lemma card_Icc_zmod_bounds (K q : ℕ) [NeZero q] (r : ZMod q) :
    (2 * K + 1) / q ≤ ((Finset.Icc (-(K : ℤ)) (K : ℤ)).filter fun a : ℤ => (a : ZMod q) = r).card ∧
    ((Finset.Icc (-(K : ℤ)) (K : ℤ)).filter fun a : ℤ => (a : ZMod q) = r).card ≤ (2 * K + 1) / q + 1 := by
  have hq : 0 < q := NeZero.pos q
  let S := (Finset.Icc (-(K : ℤ)) (K : ℤ)).filter fun a : ℤ => (a : ZMod q) = r
  let c : ℕ := (r + (K : ZMod q)).val
  have hc : c < q := ZMod.val_lt _
  constructor
  · have hinj : Set.InjOn (fun t : ℕ => ((c + q * t : ℕ) : ℤ) - (K : ℤ))
        (Finset.range ((2 * K + 1) / q) : Set ℕ) := by
      intro t₁ _ t₂ _ h
      dsimp only at h
      have h1 : c + q * t₁ = c + q * t₂ := by omega
      have h2 : q * t₁ = q * t₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left hq h2
    have hmaps : Set.MapsTo (fun t : ℕ => ((c + q * t : ℕ) : ℤ) - (K : ℤ))
        (Finset.range ((2 * K + 1) / q) : Set ℕ) (S : Set ℤ) := by
      intro t ht
      rw [Finset.mem_coe, Finset.mem_range] at ht
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      dsimp only
      have hlt : c + q * t < 2 * K + 1 := by
        have h1 : q * (t + 1) ≤ q * ((2 * K + 1) / q) := Nat.mul_le_mul_left q ht
        have h2 : q * ((2 * K + 1) / q) ≤ 2 * K + 1 := Nat.mul_div_le (2 * K + 1) q
        nlinarith
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      push_cast
      have hcz : (c : ZMod q) = r + (K : ZMod q) := ZMod.natCast_zmod_val _
      rw [hcz, ZMod.natCast_self, zero_mul, add_zero, add_sub_cancel_right]
    simpa only [Finset.card_range] using Finset.card_le_card_of_injOn _ hmaps hinj
  · have hinj : Set.InjOn (fun a : ℤ => (a + (K : ℤ)).toNat / q) (S : Set ℤ) := by
      intro a₁ ha₁ a₂ ha₂ hdiv
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
      set n₁ := (a₁ + (K : ℤ)).toNat
      set n₂ := (a₂ + (K : ℤ)).toNat
      have hn₁ : (n₁ : ℤ) = a₁ + (K : ℤ) := Int.toNat_of_nonneg (by omega)
      have hn₂ : (n₂ : ℤ) = a₂ + (K : ℤ) := Int.toNat_of_nonneg (by omega)
      have hmod₁ : n₁ % q = c := by
        have h1 : (n₁ : ZMod q) = r + (K : ZMod q) := by
          have := congrArg (fun z : ℤ => (z : ZMod q)) hn₁
          simpa [ha₁.2] using this
        rw [← ZMod.val_natCast, h1]
      have hmod₂ : n₂ % q = c := by
        have h2 : (n₂ : ZMod q) = r + (K : ZMod q) := by
          have := congrArg (fun z : ℤ => (z : ZMod q)) hn₂
          simpa [ha₂.2] using this
        rw [← ZMod.val_natCast, h2]
      have hne : n₁ = n₂ := by
        change n₁ / q = n₂ / q at hdiv
        rw [← Nat.div_add_mod n₁ q, ← Nat.div_add_mod n₂ q, hdiv, hmod₁, hmod₂]
      omega
    have hmaps : Set.MapsTo (fun a : ℤ => (a + (K : ℤ)).toNat / q)
        (S : Set ℤ) (Finset.range ((2 * K + 1) / q + 1) : Set ℕ) := by
      intro a ha
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only
      have hle : (a + (K : ℤ)).toNat ≤ 2 * K := by omega
      have hdiv_le : (a + (K : ℤ)).toNat / q ≤ (2 * K + 1) / q :=
        Nat.div_le_div_right (by omega)
      omega
    simpa only [Finset.card_range] using Finset.card_le_card_of_injOn _ hmaps hinj

private lemma card_nonzero_dvd_Icc_le (K d : ℕ) (hd : 0 < d) :
    ((Finset.Icc (-(K : ℤ)) (K : ℤ)).filter fun a : ℤ => a ≠ 0 ∧ (d : ℤ) ∣ a).card ≤
      2 * (K / d) := by
  let S := (Finset.Icc (-(K : ℤ)) (K : ℤ)).filter fun a : ℤ => a ≠ 0 ∧ (d : ℤ) ∣ a
  let T : Finset (Bool × ℕ) := Finset.univ ×ˢ Finset.Icc 1 (K / d)
  have hmaps : Set.MapsTo (fun a : ℤ => (decide (0 < a), a.natAbs / d)) (S : Set ℤ) (T : Set (Bool × ℕ)) := by
    intro a ha
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · have hda : d ∣ a.natAbs := Int.natCast_dvd.mp ha.2.2
      have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr ha.2.1
      have hle : d ≤ a.natAbs := Nat.le_of_dvd hpos hda
      exact Nat.div_pos hle hd
    · exact Nat.div_le_div_right (by omega)
  have hinj : Set.InjOn (fun a : ℤ => (decide (0 < a), a.natAbs / d)) (S : Set ℤ) := by
    intro a₁ ha₁ a₂ ha₂ hEq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
    rcases Prod.mk.inj hEq with ⟨hsgn, hq⟩
    have hd₁ : d ∣ a₁.natAbs := Int.natCast_dvd.mp ha₁.2.2
    have hd₂ : d ∣ a₂.natAbs := Int.natCast_dvd.mp ha₂.2.2
    have habs : a₁.natAbs = a₂.natAbs := by
      rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, hq]
    have hiff : (0 < a₁) ↔ (0 < a₂) := by
      simpa using congrArg (· = true) hsgn
    omega
  have hTcard : T.card = 2 * (K / d) := by
    simp [T, Finset.card_product]
  rw [← hTcard]
  exact Finset.card_le_card_of_injOn _ hmaps hinj

private lemma card_disc_zero_le (M N : ℕ) :
    (((Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ (Finset.Icc (-(N : ℤ)) (N : ℤ))).filter
      fun p : ℤ × ℤ => 4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0).card ≤ 2 * (2 * M + 1) := by
  let S := ((Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ (Finset.Icc (-(N : ℤ)) (N : ℤ))).filter
    fun p : ℤ × ℤ => 4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0
  let T : Finset (ℤ × Bool) := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.univ
  have hmaps : Set.MapsTo (fun p : ℤ × ℤ => (p.1, decide (0 ≤ p.2))) (S : Set (ℤ × ℤ)) (T : Set (ℤ × Bool)) := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    rw [Finset.mem_coe, Finset.mem_product]
    exact ⟨hp.1.1, Finset.mem_univ _⟩
  have hinj : Set.InjOn (fun p : ℤ × ℤ => (p.1, decide (0 ≤ p.2))) (S : Set (ℤ × ℤ)) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    rcases Prod.mk.inj hEq with ⟨hA, hsgn⟩
    have hsq : p₁.2 ^ 2 = p₂.2 ^ 2 := by
      have h1 := hp₁.2; have h2 := hp₂.2
      rw [hA] at h1
      linarith
    have hiff : (0 ≤ p₁.2) ↔ (0 ≤ p₂.2) := by simpa using congrArg (· = true) hsgn
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hB | hB
    · exact Prod.ext hA hB
    · exact Prod.ext hA (by omega)
  have hTcard : T.card = 2 * (2 * M + 1) := by
    rw [Finset.card_product, Int.card_Icc, Finset.card_univ, Fintype.card_bool]
    omega
  rw [← hTcard]
  exact Finset.card_le_card_of_injOn _ hmaps hinj

private lemma four_mul_rpow_box (H : ℕ) (hH : 0 < H) :
    4 * (((H : ℝ) / 4) ^ (1 / 3 : ℝ)) * (((H : ℝ) / 27) ^ (1 / 2 : ℝ)) =
      (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * (H : ℝ) ^ (5 / 6 : ℝ) := by
  have hHp : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  rw [Real.div_rpow hHp.le (by norm_num : (0 : ℝ) ≤ 4),
    Real.div_rpow hHp.le (by norm_num : (0 : ℝ) ≤ 27)]
  have h4 : (4 : ℝ) / (4 : ℝ) ^ (1 / 3 : ℝ) = (2 : ℝ) ^ (4 / 3 : ℝ) := by
    have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h27 : ((27 : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (3 : ℝ) ^ (-3 / 2 : ℝ) := by
    have h27eq : (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h27eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hHpow : (H : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ) = (H : ℝ) ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add hHp]
    norm_num
  calc 4 * ((H : ℝ) ^ (1 / 3 : ℝ) / (4 : ℝ) ^ (1 / 3 : ℝ)) *
        ((H : ℝ) ^ (1 / 2 : ℝ) / (27 : ℝ) ^ (1 / 2 : ℝ))
      = ((4 : ℝ) / (4 : ℝ) ^ (1 / 3 : ℝ)) * ((27 : ℝ) ^ (1 / 2 : ℝ))⁻¹ *
        ((H : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ)) := by ring
    _ = (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * (H : ℝ) ^ (5 / 6 : ℝ) := by
        rw [h4, h27, hHpow]

private lemma height_A_iff_floor (H : ℕ) (A : ℤ) :
    4 * A.natAbs ^ 3 ≤ H ↔ A.natAbs ≤ Nat.floor (((H : ℝ) / 4) ^ (1 / 3 : ℝ)) := by
  have hnn : (0 : ℝ) ≤ ((H : ℝ) / 4) ^ (1 / 3 : ℝ) := by positivity
  rw [Nat.le_floor_iff hnn]
  constructor
  · intro h
    have hR : (A.natAbs : ℝ) ^ (3 : ℕ) ≤ (H : ℝ) / 4 := by
      have h' : 4 * (A.natAbs : ℝ) ^ (3 : ℕ) ≤ (H : ℝ) := by exact_mod_cast h
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hR (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast (A.natAbs : ℝ) 3, ← Real.rpow_mul (by positivity)] at hpow
    simpa [show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num] using hpow
  · intro h
    have h3 : (A.natAbs : ℝ) ^ (3 : ℕ) ≤ (((H : ℝ) / 4) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by positivity) h 3
    rw [← Real.rpow_natCast (((H : ℝ) / 4) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity), show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
      Real.rpow_one] at h3
    have h4 : (4 * A.natAbs ^ 3 : ℕ) ≤ H := by
      have : ((4 * A.natAbs ^ 3 : ℕ) : ℝ) ≤ (H : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact h4

private lemma height_B_iff_floor (H : ℕ) (B : ℤ) :
    27 * B.natAbs ^ 2 ≤ H ↔ B.natAbs ≤ Nat.floor (((H : ℝ) / 27) ^ (1 / 2 : ℝ)) := by
  have hnn : (0 : ℝ) ≤ ((H : ℝ) / 27) ^ (1 / 2 : ℝ) := by positivity
  rw [Nat.le_floor_iff hnn]
  constructor
  · intro h
    have hR : (B.natAbs : ℝ) ^ (2 : ℕ) ≤ (H : ℝ) / 27 := by
      have h' : 27 * (B.natAbs : ℝ) ^ (2 : ℕ) ≤ (H : ℝ) := by exact_mod_cast h
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hR (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast (B.natAbs : ℝ) 2, ← Real.rpow_mul (by positivity)] at hpow
    simpa [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] using hpow
  · intro h
    have h2 : (B.natAbs : ℝ) ^ (2 : ℕ) ≤ (((H : ℝ) / 27) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by positivity) h 2
    rw [← Real.rpow_natCast (((H : ℝ) / 27) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
      Real.rpow_one] at h2
    have h27 : (27 * B.natAbs ^ 2 : ℕ) ≤ H := by
      have : ((27 * B.natAbs ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact h27

private lemma heightLE_ncard_eq_box_filter (H : ℕ) :
    (heightLE H).ncard =
      (((Finset.Icc (-(Nat.floor (((H : ℝ) / 4) ^ (1 / 3 : ℝ)) : ℤ))
            (Nat.floor (((H : ℝ) / 4) ^ (1 / 3 : ℝ)) : ℤ)) ×ˢ
        (Finset.Icc (-(Nat.floor (((H : ℝ) / 27) ^ (1 / 2 : ℝ)) : ℤ))
            (Nat.floor (((H : ℝ) / 27) ^ (1 / 2 : ℝ)) : ℤ))).filter
        fun p : ℤ × ℤ =>
          4 * p.1 ^ 3 + 27 * p.2 ^ 2 ≠ 0 ∧
          ∀ q : ℕ, q.Prime → ¬ ((q ^ 4 : ℤ) ∣ p.1 ∧ (q ^ 6 : ℤ) ∣ p.2)).card := by
  let M := Nat.floor (((H : ℝ) / 4) ^ (1 / 3 : ℝ))
  let N := Nat.floor (((H : ℝ) / 27) ^ (1 / 2 : ℝ))
  let Good : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
      fun p : ℤ × ℤ =>
        4 * p.1 ^ 3 + 27 * p.2 ^ 2 ≠ 0 ∧
        ∀ q : ℕ, q.Prime → ¬ ((q ^ 4 : ℤ) ∣ p.1 ∧ (q ^ 6 : ℤ) ∣ p.2)
  have heq : heightLE H = (fun p : Good =>
      ({ A := p.1.1, B := p.1.2, reduced := (Finset.mem_filter.mp p.2).2.2,
         Δ_ne_zero := (Finset.mem_filter.mp p.2).2.1 } : RatEllipticCurve)) '' Set.univ := by
    ext E
    simp only [Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
    constructor
    · intro hE
      have hA : E.A.natAbs ≤ M := (height_A_iff_floor H E.A).mp (le_trans (le_max_left _ _) hE)
      have hB : E.B.natAbs ≤ N := (height_B_iff_floor H E.B).mp (le_trans (le_max_right _ _) hE)
      have hmem : (E.A, E.B) ∈ Good := by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, E.Δ_ne_zero, E.reduced⟩
      refine ⟨(E.A, E.B), hmem, ?_⟩
      cases E; rfl
    · rintro ⟨p, hp, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      have hA : 4 * p.1.natAbs ^ 3 ≤ H := (height_A_iff_floor H p.1).mpr (by omega)
      have hB : 27 * p.2.natAbs ^ 2 ≤ H := (height_B_iff_floor H p.2).mpr (by omega)
      exact max_le hA hB
  rw [heq, Set.ncard_image_of_injective]
  · rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
  · intro p₁ p₂ h
    have hA : p₁.1.1 = p₂.1.1 := congrArg RatEllipticCurve.A h
    have hB : p₁.1.2 = p₂.1.2 := congrArg RatEllipticCurve.B h
    exact Subtype.ext (Prod.ext hA hB)

private lemma tendsto_inv_rpow_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun H : ℕ => ((H : ℝ) ^ α)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)

private lemma heightLE_upper_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop,
      ((heightLE H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ) ≤
        (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) / (riemannZeta 10).re + ε := by
  set V : ℝ := (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)
  set z : ℝ := (riemannZeta 10).re
  set c₀ : ℝ := V / z
  have hV : 0 < V := by positivity
  have hz : 0 < z := riemannZeta_ten_re_pos
  have hPev : ∀ᶠ P : ℕ in atTop,
      V * (∏ p ∈ Nat.primesBelow P, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)) < c₀ + ε / 2 := by
    have h1 := tendsto_const_nhds (x := V).mul tendsto_prod_primesBelow_ten
    rw [show V * z⁻¹ = c₀ by simp [c₀, div_eq_mul_inv]] at h1
    exact h1.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨P, hP⟩ := hPev.exists
  let S := Nat.primesBelow P
  have hS : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primesBelow hp
  have hQA : 0 < QA S := QA_pos S hS
  have hQB : 0 < QB S := QB_pos S hS
  have : NeZero (QA S) := ⟨hQA.ne'⟩
  have : NeZero (QB S) := ⟨hQB.ne'⟩
  let R : Finset (ZMod (QA S) × ZMod (QB S)) :=
    Finset.univ.filter fun x => ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)
  have hdens := validResidues_density S hS
  have hlim_err : Tendsto (fun H : ℕ =>
      (R.card : ℝ) * (((2 * (((H : ℝ) / 4) ^ (1 / 3 : ℝ)) + 1) / (QA S : ℝ) + 1) *
        ((2 * (((H : ℝ) / 27) ^ (1 / 2 : ℝ)) + 1) / (QB S : ℝ) + 1)) / (H : ℝ) ^ (5 / 6 : ℝ))
      atTop (𝓝 (V * ∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹))) := by
    let C₁ : ℝ := ((1 : ℝ) + (QA S : ℝ)) / (2 * (4 : ℝ) ^ (-(1 / 3 : ℝ)))
    let C₂ : ℝ := ((1 : ℝ) + (QB S : ℝ)) / (2 * (27 : ℝ) ^ (-(1 / 2 : ℝ)))
    have hA : Tendsto (fun H : ℕ => (1 : ℝ) + C₁ * ((H : ℝ) ^ (1 / 3 : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_rpow_zero (by norm_num : (0 : ℝ) < 1 / 3)))
    have hB : Tendsto (fun H : ℕ => (1 : ℝ) + C₂ * ((H : ℝ) ^ (1 / 2 : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_rpow_zero (by norm_num : (0 : ℝ) < 1 / 2)))
    have hprod : Tendsto (fun H : ℕ =>
        V * ((R.card : ℝ) / ((QA S : ℝ) * (QB S : ℝ))) *
          ((1 + C₁ * ((H : ℝ) ^ (1 / 3 : ℝ))⁻¹) * (1 + C₂ * ((H : ℝ) ^ (1 / 2 : ℝ))⁻¹)))
        atTop (𝓝 (V * ∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹))) := by
      rw [← hdens]
      simpa only [mul_one] using
        (tendsto_const_nhds (x := V * ((R.card : ℝ) / ((QA S : ℝ) * (QB S : ℝ))))).mul (hA.mul hB)
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with H hH1
    have hHp : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    have hX : 0 < ((H : ℝ) / 4) ^ (1 / 3 : ℝ) := by positivity
    have hY : 0 < ((H : ℝ) / 27) ^ (1 / 2 : ℝ) := by positivity
    have hQA_posR : (0 : ℝ) < (QA S : ℝ) := Nat.cast_pos.mpr hQA
    have hQB_posR : (0 : ℝ) < (QB S : ℝ) := Nat.cast_pos.mpr hQB
    have hD_pos : (0 : ℝ) < (H : ℝ) ^ (5 / 6 : ℝ) := by positivity
    have hXeq : ((H : ℝ) / 4) ^ (1 / 3 : ℝ) = (4 : ℝ) ^ (-(1 / 3 : ℝ)) * (H : ℝ) ^ (1 / 3 : ℝ) := by
      rw [Real.div_rpow hHp.le (by norm_num), Real.rpow_neg (by norm_num), div_eq_inv_mul]
    have hYeq : ((H : ℝ) / 27) ^ (1 / 2 : ℝ) = (27 : ℝ) ^ (-(1 / 2 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.div_rpow hHp.le (by norm_num), Real.rpow_neg (by norm_num), div_eq_inv_mul]
    have h1 : (2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) + 1) / (QA S : ℝ) + 1 =
        (2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) / (QA S : ℝ)) * (1 + C₁ * ((H : ℝ) ^ (1 / 3 : ℝ))⁻¹) := by
      dsimp only [C₁]
      rw [hXeq]
      have h4p : (0 : ℝ) < (4 : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
      have hH3 : (0 : ℝ) < (H : ℝ) ^ (1 / 3 : ℝ) := by positivity
      field_simp [hQA_posR.ne', h4p.ne', hH3.ne']
      ring
    have h2 : (2 * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) + 1) / (QB S : ℝ) + 1 =
        (2 * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) / (QB S : ℝ)) * (1 + C₂ * ((H : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
      dsimp only [C₂]
      rw [hYeq]
      have h27p : (0 : ℝ) < (27 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
      have hH2 : (0 : ℝ) < (H : ℝ) ^ (1 / 2 : ℝ) := by positivity
      field_simp [hQB_posR.ne', h27p.ne', hH2.ne']
      ring
    rw [h1, h2]
    have hbox := four_mul_rpow_box H (by omega)
    have hbox' : 4 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ) = V := by
      rw [hbox, mul_div_cancel_right₀ _ hD_pos.ne']
    calc V * ((R.card : ℝ) / ((QA S : ℝ) * (QB S : ℝ))) *
          ((1 + C₁ * ((H : ℝ) ^ (1 / 3 : ℝ))⁻¹) * (1 + C₂ * ((H : ℝ) ^ (1 / 2 : ℝ))⁻¹))
        = (4 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ)) *
          ((R.card : ℝ) / ((QA S : ℝ) * (QB S : ℝ))) *
          ((1 + C₁ * ((H : ℝ) ^ (1 / 3 : ℝ))⁻¹) * (1 + C₂ * ((H : ℝ) ^ (1 / 2 : ℝ))⁻¹)) := by
            rw [hbox']
      _ = (R.card : ℝ) *
          ((2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) / (QA S : ℝ) * (1 + C₁ * ((H : ℝ) ^ (1 / 3 : ℝ))⁻¹)) *
           (2 * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) / (QB S : ℝ) * (1 + C₂ * ((H : ℝ) ^ (1 / 2 : ℝ))⁻¹))) /
          (H : ℝ) ^ (5 / 6 : ℝ) := by ring
  filter_upwards [hlim_err.eventually (Iio_mem_nhds (by linarith : V * ∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) < c₀ + ε)),
    eventually_ge_atTop 1] with H hHlim hH1
  have hD_pos : (0 : ℝ) < (H : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  let M := Nat.floor (((H : ℝ) / 4) ^ (1 / 3 : ℝ))
  let N := Nat.floor (((H : ℝ) / 27) ^ (1 / 2 : ℝ))
  let Good : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
      fun p : ℤ × ℤ =>
        4 * p.1 ^ 3 + 27 * p.2 ^ 2 ≠ 0 ∧
        ∀ q : ℕ, q.Prime → ¬ ((q ^ 4 : ℤ) ∣ p.1 ∧ (q ^ 6 : ℤ) ∣ p.2)
  have hGood_sub : Good ⊆ R.biUnion fun x =>
      ((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun a : ℤ => (a : ZMod (QA S)) = x.1) ×ˢ
      ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun b : ℤ => (b : ZMod (QB S)) = x.2) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rw [Finset.mem_biUnion]
    refine ⟨((p.1 : ZMod (QA S)), (p.2 : ZMod (QB S))), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun q hq hdiv => hp.2.2 q (hS q hq) ?_⟩
      have hdivA : q ^ 4 ∣ QA S := Finset.dvd_prod_of_mem _ hq
      have hdivB : q ^ 6 ∣ QB S := Finset.dvd_prod_of_mem _ hq
      have hA := (dvd_int_iff_dvd_zmod_val hdivA p.1).mpr hdiv.1
      have hB := (dvd_int_iff_dvd_zmod_val hdivB p.2).mpr hdiv.2
      exact ⟨by simpa using hA, by simpa using hB⟩
    · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨hp.1.1, rfl⟩, ⟨hp.1.2, rfl⟩⟩
  have hcard_le : Good.card ≤ R.card * (((2 * M + 1) / QA S + 1) * ((2 * N + 1) / QB S + 1)) := by
    calc Good.card
        ≤ (R.biUnion fun x =>
            ((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun a : ℤ => (a : ZMod (QA S)) = x.1) ×ˢ
            ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun b : ℤ => (b : ZMod (QB S)) = x.2)).card :=
          Finset.card_le_card hGood_sub
      _ ≤ ∑ x ∈ R, (((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun a : ℤ => (a : ZMod (QA S)) = x.1) ×ˢ
            ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun b : ℤ => (b : ZMod (QB S)) = x.2)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ R, (((2 * M + 1) / QA S + 1) * ((2 * N + 1) / QB S + 1)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [Finset.card_product]
          exact Nat.mul_le_mul (card_Icc_zmod_bounds M (QA S) x.1).2 (card_Icc_zmod_bounds N (QB S) x.2).2
      _ = R.card * (((2 * M + 1) / QA S + 1) * ((2 * N + 1) / QB S + 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hM_le : (M : ℝ) ≤ ((H : ℝ) / 4) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hN_le : (N : ℝ) ≤ ((H : ℝ) / 27) ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
  have hQA_posR : (0 : ℝ) < (QA S : ℝ) := Nat.cast_pos.mpr hQA
  have hQB_posR : (0 : ℝ) < (QB S : ℝ) := Nat.cast_pos.mpr hQB
  have h1R : (((2 * M + 1) / QA S + 1 : ℕ) : ℝ) ≤ (2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) + 1) / (QA S : ℝ) + 1 := by
    have hdiv : (((2 * M + 1) / QA S : ℕ) : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) / (QA S : ℝ) :=
      Nat.cast_div_le
    push_cast at hdiv ⊢
    have hmul : (2 * (M : ℝ) + 1) / (QA S : ℝ) ≤ (2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) + 1) / (QA S : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hQA_posR.le
    linarith
  have h2R : (((2 * N + 1) / QB S + 1 : ℕ) : ℝ) ≤ (2 * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) + 1) / (QB S : ℝ) + 1 := by
    have hdiv : (((2 * N + 1) / QB S : ℕ) : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) / (QB S : ℝ) :=
      Nat.cast_div_le
    push_cast at hdiv ⊢
    have hmul : (2 * (N : ℝ) + 1) / (QB S : ℝ) ≤ (2 * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) + 1) / (QB S : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hQB_posR.le
    linarith
  have hncardR : ((heightLE H).ncard : ℝ) ≤
      (R.card : ℝ) * (((2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) + 1) / (QA S : ℝ) + 1) *
        ((2 * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) + 1) / (QB S : ℝ) + 1)) := by
    rw [heightLE_ncard_eq_box_filter H]
    have hcast : (Good.card : ℝ) ≤
        (R.card : ℝ) * ((((2 * M + 1) / QA S + 1 : ℕ) : ℝ) * (((2 * N + 1) / QB S + 1 : ℕ) : ℝ)) := by
      exact_mod_cast hcard_le
    refine hcast.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact mul_le_mul h1R h2R (by positivity) (by positivity)
  calc ((heightLE H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ)
      ≤ (R.card : ℝ) * (((2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) + 1) / (QA S : ℝ) + 1) *
          ((2 * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) + 1) / (QB S : ℝ) + 1)) / (H : ℝ) ^ (5 / 6 : ℝ) :=
        div_le_div_of_nonneg_right hncardR hD_pos.le
    _ ≤ c₀ + ε := hHlim.le

private lemma heightLE_lower_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop,
      (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) / (riemannZeta 10).re - ε ≤
        ((heightLE H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ) := by
  set V : ℝ := (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)
  set z : ℝ := (riemannZeta 10).re
  set c₀ : ℝ := V / z
  have hV : 0 < V := by positivity
  have hz : 0 < z := riemannZeta_ten_re_pos
  have hsum10 : Summable (fun n : ℕ => ((n : ℝ) ^ (10 : ℕ))⁻¹) := by
    have h := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 10)
    simp only [one_div] at h
    exact h
  have htail_ev : ∀ᶠ P : ℕ in atTop,
      (∑' n : ℕ, ((n : ℝ) ^ (10 : ℕ))⁻¹) - (∑ n ∈ Finset.range P, ((n : ℝ) ^ (10 : ℕ))⁻¹) <
        ε / (3 * V) := by
    have h1 := tendsto_const_nhds (x := ∑' n : ℕ, ((n : ℝ) ^ (10 : ℕ))⁻¹).sub
      (HasSum.tendsto_sum_nat hsum10.hasSum)
    rw [sub_self] at h1
    exact h1.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨P, hP⟩ := (htail_ev.and (eventually_ge_atTop 2)).exists
  rcases hP with ⟨hPtail, hP2⟩
  let S := Nat.primesBelow P
  have hS : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primesBelow hp
  have hQA : 0 < QA S := QA_pos S hS
  have hQB : 0 < QB S := QB_pos S hS
  have : NeZero (QA S) := ⟨hQA.ne'⟩
  have : NeZero (QB S) := ⟨hQB.ne'⟩
  let R : Finset (ZMod (QA S) × ZMod (QB S)) :=
    Finset.univ.filter fun x => ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)
  have hdens := validResidues_density S hS
  have hmain_ge : c₀ ≤ V * ∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) := by
    dsimp only [c₀]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_zeta_ten_le_prod_primesBelow P) hV.le
  have hlim_box : Tendsto (fun H : ℕ =>
      (R.card : ℝ) * (((2 * (((H : ℝ) / 4) ^ (1 / 3 : ℝ)) - 1) / (QA S : ℝ) - 1) *
        ((2 * (((H : ℝ) / 27) ^ (1 / 2 : ℝ)) - 1) / (QB S : ℝ) - 1)) / (H : ℝ) ^ (5 / 6 : ℝ))
      atTop (𝓝 (V * ∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹))) := by
    let C₁ : ℝ := ((1 : ℝ) + (QA S : ℝ)) / (2 * (4 : ℝ) ^ (-(1 / 3 : ℝ)))
    let C₂ : ℝ := ((1 : ℝ) + (QB S : ℝ)) / (2 * (27 : ℝ) ^ (-(1 / 2 : ℝ)))
    have hA : Tendsto (fun H : ℕ => (1 : ℝ) - C₁ * ((H : ℝ) ^ (1 / 3 : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_inv_rpow_zero (by norm_num : (0 : ℝ) < 1 / 3)))
    have hB : Tendsto (fun H : ℕ => (1 : ℝ) - C₂ * ((H : ℝ) ^ (1 / 2 : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_inv_rpow_zero (by norm_num : (0 : ℝ) < 1 / 2)))
    have hprod : Tendsto (fun H : ℕ =>
        V * ((R.card : ℝ) / ((QA S : ℝ) * (QB S : ℝ))) *
          ((1 - C₁ * ((H : ℝ) ^ (1 / 3 : ℝ))⁻¹) * (1 - C₂ * ((H : ℝ) ^ (1 / 2 : ℝ))⁻¹)))
        atTop (𝓝 (V * ∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹))) := by
      rw [← hdens]
      simpa only [mul_one] using
        (tendsto_const_nhds (x := V * ((R.card : ℝ) / ((QA S : ℝ) * (QB S : ℝ))))).mul (hA.mul hB)
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with H hH1
    have hHp : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    have hQA_posR : (0 : ℝ) < (QA S : ℝ) := Nat.cast_pos.mpr hQA
    have hQB_posR : (0 : ℝ) < (QB S : ℝ) := Nat.cast_pos.mpr hQB
    have hD_pos : (0 : ℝ) < (H : ℝ) ^ (5 / 6 : ℝ) := by positivity
    have hXeq : ((H : ℝ) / 4) ^ (1 / 3 : ℝ) = (4 : ℝ) ^ (-(1 / 3 : ℝ)) * (H : ℝ) ^ (1 / 3 : ℝ) := by
      rw [Real.div_rpow hHp.le (by norm_num), Real.rpow_neg (by norm_num), div_eq_inv_mul]
    have hYeq : ((H : ℝ) / 27) ^ (1 / 2 : ℝ) = (27 : ℝ) ^ (-(1 / 2 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.div_rpow hHp.le (by norm_num), Real.rpow_neg (by norm_num), div_eq_inv_mul]
    have h1 : (2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) - 1) / (QA S : ℝ) - 1 =
        (2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) / (QA S : ℝ)) * (1 - C₁ * ((H : ℝ) ^ (1 / 3 : ℝ))⁻¹) := by
      dsimp only [C₁]
      rw [hXeq]
      have h4p : (0 : ℝ) < (4 : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
      have hH3 : (0 : ℝ) < (H : ℝ) ^ (1 / 3 : ℝ) := by positivity
      field_simp [hQA_posR.ne', h4p.ne', hH3.ne']
      ring
    have h2 : (2 * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) - 1) / (QB S : ℝ) - 1 =
        (2 * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) / (QB S : ℝ)) * (1 - C₂ * ((H : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
      dsimp only [C₂]
      rw [hYeq]
      have h27p : (0 : ℝ) < (27 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
      have hH2 : (0 : ℝ) < (H : ℝ) ^ (1 / 2 : ℝ) := by positivity
      field_simp [hQB_posR.ne', h27p.ne', hH2.ne']
      ring
    rw [h1, h2]
    have hbox := four_mul_rpow_box H (by omega)
    have hbox' : 4 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ) = V := by
      rw [hbox, mul_div_cancel_right₀ _ hD_pos.ne']
    calc V * ((R.card : ℝ) / ((QA S : ℝ) * (QB S : ℝ))) *
          ((1 - C₁ * ((H : ℝ) ^ (1 / 3 : ℝ))⁻¹) * (1 - C₂ * ((H : ℝ) ^ (1 / 2 : ℝ))⁻¹))
        = (4 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ)) *
          ((R.card : ℝ) / ((QA S : ℝ) * (QB S : ℝ))) *
          ((1 - C₁ * ((H : ℝ) ^ (1 / 3 : ℝ))⁻¹) * (1 - C₂ * ((H : ℝ) ^ (1 / 2 : ℝ))⁻¹)) := by
            rw [hbox']
      _ = (R.card : ℝ) *
          ((2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) / (QA S : ℝ) * (1 - C₁ * ((H : ℝ) ^ (1 / 3 : ℝ))⁻¹)) *
           (2 * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) / (QB S : ℝ) * (1 - C₂ * ((H : ℝ) ^ (1 / 2 : ℝ))⁻¹))) /
          (H : ℝ) ^ (5 / 6 : ℝ) := by ring
  have hlim_bdry : Tendsto (fun H : ℕ =>
      ((2 * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) + 1) + 3 * (2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) + 1)) /
        (H : ℝ) ^ (5 / 6 : ℝ)) atTop (𝓝 0) := by
    have hA : Tendsto (fun H : ℕ => 2 * (27 : ℝ) ^ (-(1 / 2 : ℝ)) * ((H : ℝ) ^ (1 / 3 : ℝ))⁻¹ +
        6 * (4 : ℝ) ^ (-(1 / 3 : ℝ)) * ((H : ℝ) ^ (1 / 2 : ℝ))⁻¹ +
        4 * ((H : ℝ) ^ (5 / 6 : ℝ))⁻¹) atTop (𝓝 0) := by
      have t1 := tendsto_const_nhds (x := 2 * (27 : ℝ) ^ (-(1 / 2 : ℝ))).mul
        (tendsto_inv_rpow_zero (by norm_num : (0 : ℝ) < 1 / 3))
      have t2 := tendsto_const_nhds (x := 6 * (4 : ℝ) ^ (-(1 / 3 : ℝ))).mul
        (tendsto_inv_rpow_zero (by norm_num : (0 : ℝ) < 1 / 2))
      have t3 := tendsto_const_nhds (x := (4 : ℝ)).mul
        (tendsto_inv_rpow_zero (by norm_num : (0 : ℝ) < 5 / 6))
      simpa using (t1.add t2).add t3
    refine hA.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with H hH1
    have hHp : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    have hXeq : ((H : ℝ) / 4) ^ (1 / 3 : ℝ) = (4 : ℝ) ^ (-(1 / 3 : ℝ)) * (H : ℝ) ^ (1 / 3 : ℝ) := by
      rw [Real.div_rpow hHp.le (by norm_num), Real.rpow_neg (by norm_num), div_eq_inv_mul]
    have hYeq : ((H : ℝ) / 27) ^ (1 / 2 : ℝ) = (27 : ℝ) ^ (-(1 / 2 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.div_rpow hHp.le (by norm_num), Real.rpow_neg (by norm_num), div_eq_inv_mul]
    have h56 : (H : ℝ) ^ (5 / 6 : ℝ) = (H : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hHp]; norm_num
    rw [hXeq, hYeq, h56]
    have hH3 : (0 : ℝ) < (H : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have hH2 : (0 : ℝ) < (H : ℝ) ^ (1 / 2 : ℝ) := by positivity
    field_simp [hH3.ne', hH2.ne']
    ring
  have hXbig : ∀ᶠ H : ℕ in atTop, (QA S : ℝ) + 1 ≤ 2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) := by
    have ht : Tendsto (fun H : ℕ => 2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 4))
        |>.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    exact ht.eventually_ge_atTop _
  have hYbig : ∀ᶠ H : ℕ in atTop, (QB S : ℝ) + 1 ≤ 2 * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) := by
    have ht : Tendsto (fun H : ℕ => 2 * ((H : ℝ) / 27) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 27))
        |>.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    exact ht.eventually_ge_atTop _
  filter_upwards [
    hlim_box.eventually (Ioi_mem_nhds (by linarith : V * ∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) - ε / 3 < V * ∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹))),
    hlim_bdry.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 3)),
    hXbig, hYbig, eventually_ge_atTop 1] with H hHbox hHbdry hHX hHY hH1
  have hHp : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (H : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hHp _
  let M := Nat.floor (((H : ℝ) / 4) ^ (1 / 3 : ℝ))
  let N := Nat.floor (((H : ℝ) / 27) ^ (1 / 2 : ℝ))
  let Box : Finset (ℤ × ℤ) := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
  let Good : Finset (ℤ × ℤ) :=
    Box.filter fun p : ℤ × ℤ =>
      4 * p.1 ^ 3 + 27 * p.2 ^ 2 ≠ 0 ∧
      ∀ q : ℕ, q.Prime → ¬ ((q ^ 4 : ℤ) ∣ p.1 ∧ (q ^ 6 : ℤ) ∣ p.2)
  let GoodS : Finset (ℤ × ℤ) :=
    R.biUnion fun x =>
      ((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun a : ℤ => (a : ZMod (QA S)) = x.1) ×ˢ
      ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun b : ℤ => (b : ZMod (QB S)) = x.2)
  let BadA0 : Finset (ℤ × ℤ) := Box.filter fun p => p.1 = 0
  let BadB0 : Finset (ℤ × ℤ) := Box.filter fun p => p.2 = 0
  let BadDisc : Finset (ℤ × ℤ) := Box.filter fun p => 4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0
  let BadTail : Finset (ℤ × ℤ) :=
    (Finset.Ico P (N + 1)).biUnion fun q =>
      ((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun a : ℤ => a ≠ 0 ∧ ((q ^ 4 : ℕ) : ℤ) ∣ a) ×ˢ
      ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun b : ℤ => b ≠ 0 ∧ ((q ^ 6 : ℕ) : ℤ) ∣ b)
  have hcover : GoodS ⊆ Good ∪ (BadA0 ∪ BadB0 ∪ BadDisc ∪ BadTail) := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨x, hxR, hpx⟩
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hpx
    have hpBox : p ∈ Box := Finset.mem_product.mpr ⟨hpx.1.1, hpx.2.1⟩
    by_cases hA0 : p.1 = 0
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpBox, hA0⟩))))
    · by_cases hB0 : p.2 = 0
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpBox, hB0⟩))))
      · by_cases hD0 : 4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpBox, hD0⟩)))
        · by_cases hred : ∀ q : ℕ, q.Prime → ¬ ((q ^ 4 : ℤ) ∣ p.1 ∧ (q ^ 6 : ℤ) ∣ p.2)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpBox, hD0, hred⟩)
          · push Not at hred
            rcases hred with ⟨q, hqPrime, hqA, hqB⟩
            have hq_ge_P : P ≤ q := by
              by_contra hlt
              push Not at hlt
              have hqS : q ∈ S := Nat.mem_primesBelow.mpr ⟨hlt, hqPrime⟩
              have hdivA : q ^ 4 ∣ QA S := Finset.dvd_prod_of_mem _ hqS
              have hdivB : q ^ 6 ∣ QB S := Finset.dvd_prod_of_mem _ hqS
              have h1 := (dvd_int_iff_dvd_zmod_val hdivA p.1).mp (by simpa using hqA)
              have h2 := (dvd_int_iff_dvd_zmod_val hdivB p.2).mp (by simpa using hqB)
              rw [hpx.1.2] at h1
              rw [hpx.2.2] at h2
              exact (Finset.mem_filter.mp hxR).2 q hqS ⟨h1, h2⟩
            have hq_le_N : q < N + 1 := by
              have hBpos : 0 < p.2.natAbs := Int.natAbs_pos.mpr hB0
              have hq6dvd : q ^ 6 ∣ p.2.natAbs := Int.natCast_dvd.mp (by simpa using hqB)
              have hq6le : q ^ 6 ≤ p.2.natAbs := Nat.le_of_dvd hBpos hq6dvd
              have hqle6 : q ≤ q ^ 6 := Nat.le_self_pow (by decide) q
              have hp2le : p.2.natAbs ≤ N := by
                have hmem := Finset.mem_Icc.mp hpx.2.1
                omega
              omega
            refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
            rw [Finset.mem_biUnion]
            refine ⟨q, Finset.mem_Ico.mpr ⟨hq_ge_P, hq_le_N⟩, ?_⟩
            rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
            exact ⟨⟨hpx.1.1, hA0, by simpa using hqA⟩, ⟨hpx.2.1, hB0, by simpa using hqB⟩⟩
  have hGoodS_disj : (R : Set (ZMod (QA S) × ZMod (QB S))).PairwiseDisjoint fun x =>
      ((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun a : ℤ => (a : ZMod (QA S)) = x.1) ×ˢ
      ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun b : ℤ => (b : ZMod (QB S)) = x.2) := by
    intro x₁ _ x₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp1 hp2
    exact hne (Prod.ext (hp1.1.2.symm.trans hp2.1.2) (hp1.2.2.symm.trans hp2.2.2))
  have hGoodS_card : R.card * (((2 * M + 1) / QA S) * ((2 * N + 1) / QB S)) ≤ GoodS.card := by
    rw [Finset.card_biUnion hGoodS_disj]
    calc R.card * (((2 * M + 1) / QA S) * ((2 * N + 1) / QB S))
        = ∑ _x ∈ R, (((2 * M + 1) / QA S) * ((2 * N + 1) / QB S)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ R, (((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun a : ℤ => (a : ZMod (QA S)) = x.1) ×ˢ
            ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun b : ℤ => (b : ZMod (QB S)) = x.2)).card := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [Finset.card_product]
          exact Nat.mul_le_mul (card_Icc_zmod_bounds M (QA S) x.1).1 (card_Icc_zmod_bounds N (QB S) x.2).1
  have hBadA0_card : BadA0.card ≤ 2 * N + 1 := by
    have hsub : BadA0 ⊆ ({0} : Finset ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_product, Finset.mem_singleton]
      exact ⟨hp.2, hp.1.2⟩
    calc BadA0.card ≤ (({0} : Finset ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).card := Finset.card_le_card hsub
      _ = 2 * N + 1 := by rw [Finset.card_product, Finset.card_singleton, one_mul, Int.card_Icc]; omega
  have hBadB0_card : BadB0.card ≤ 2 * M + 1 := by
    have hsub : BadB0 ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ ({0} : Finset ℤ) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_product, Finset.mem_singleton]
      exact ⟨hp.1.1, hp.2⟩
    calc BadB0.card ≤ (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ ({0} : Finset ℤ)).card := Finset.card_le_card hsub
      _ = 2 * M + 1 := by rw [Finset.card_product, Finset.card_singleton, mul_one, Int.card_Icc]; omega
  have hBadDisc_card : BadDisc.card ≤ 2 * (2 * M + 1) := card_disc_zero_le M N
  have hBadTail_R : (BadTail.card : ℝ) ≤ (ε / 3) * (H : ℝ) ^ (5 / 6 : ℝ) := by
    have hnat : BadTail.card ≤ ∑ q ∈ Finset.Ico P (N + 1), (2 * (M / q ^ 4)) * (2 * (N / q ^ 6)) := by
      calc BadTail.card
          ≤ ∑ q ∈ Finset.Ico P (N + 1),
              (((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun a : ℤ => a ≠ 0 ∧ ((q ^ 4 : ℕ) : ℤ) ∣ a) ×ˢ
               ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun b : ℤ => b ≠ 0 ∧ ((q ^ 6 : ℕ) : ℤ) ∣ b)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ q ∈ Finset.Ico P (N + 1), (2 * (M / q ^ 4)) * (2 * (N / q ^ 6)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqpos : 0 < q := by have := (Finset.mem_Ico.mp hq).1; omega
            rw [Finset.card_product]
            exact Nat.mul_le_mul (card_nonzero_dvd_Icc_le M (q ^ 4) (pow_pos hqpos 4))
              (card_nonzero_dvd_Icc_le N (q ^ 6) (pow_pos hqpos 6))
    have hM_le : (M : ℝ) ≤ ((H : ℝ) / 4) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hN_le : (N : ℝ) ≤ ((H : ℝ) / 27) ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
    have hsumR : (BadTail.card : ℝ) ≤
        V * (H : ℝ) ^ (5 / 6 : ℝ) * ∑ q ∈ Finset.Ico P (N + 1), ((q : ℝ) ^ (10 : ℕ))⁻¹ := by
      calc (BadTail.card : ℝ)
          ≤ ∑ q ∈ Finset.Ico P (N + 1),
              ((2 * (M / q ^ 4) : ℕ) : ℝ) * ((2 * (N / q ^ 6) : ℕ) : ℝ) := by exact_mod_cast hnat
        _ ≤ ∑ q ∈ Finset.Ico P (N + 1),
              (V * (H : ℝ) ^ (5 / 6 : ℝ)) * ((q : ℝ) ^ (10 : ℕ))⁻¹ := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqpos : 0 < q := by have := (Finset.mem_Ico.mp hq).1; omega
            have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqpos
            have hq4 : (0 : ℝ) < (q : ℝ) ^ (4 : ℕ) := by positivity
            have hq6 : (0 : ℝ) < (q : ℝ) ^ (6 : ℕ) := by positivity
            have h1 : ((2 * (M / q ^ 4) : ℕ) : ℝ) ≤ 2 * (((H : ℝ) / 4) ^ (1 / 3 : ℝ)) / (q : ℝ) ^ (4 : ℕ) := by
              have hd : ((M / q ^ 4 : ℕ) : ℝ) ≤ (M : ℝ) / ((q ^ 4 : ℕ) : ℝ) := Nat.cast_div_le
              push_cast at hd ⊢
              have hm : (M : ℝ) / (q : ℝ) ^ (4 : ℕ) ≤ (((H : ℝ) / 4) ^ (1 / 3 : ℝ)) / (q : ℝ) ^ (4 : ℕ) :=
                div_le_div_of_nonneg_right hM_le hq4.le
              rw [mul_div_assoc]
              exact mul_le_mul_of_nonneg_left (hd.trans hm) (by norm_num)
            have h2 : ((2 * (N / q ^ 6) : ℕ) : ℝ) ≤ 2 * (((H : ℝ) / 27) ^ (1 / 2 : ℝ)) / (q : ℝ) ^ (6 : ℕ) := by
              have hd : ((N / q ^ 6 : ℕ) : ℝ) ≤ (N : ℝ) / ((q ^ 6 : ℕ) : ℝ) := Nat.cast_div_le
              push_cast at hd ⊢
              have hn : (N : ℝ) / (q : ℝ) ^ (6 : ℕ) ≤ (((H : ℝ) / 27) ^ (1 / 2 : ℝ)) / (q : ℝ) ^ (6 : ℕ) :=
                div_le_div_of_nonneg_right hN_le hq6.le
              rw [mul_div_assoc]
              exact mul_le_mul_of_nonneg_left (hd.trans hn) (by norm_num)
            calc ((2 * (M / q ^ 4) : ℕ) : ℝ) * ((2 * (N / q ^ 6) : ℕ) : ℝ)
                ≤ (2 * (((H : ℝ) / 4) ^ (1 / 3 : ℝ)) / (q : ℝ) ^ (4 : ℕ)) *
                  (2 * (((H : ℝ) / 27) ^ (1 / 2 : ℝ)) / (q : ℝ) ^ (6 : ℕ)) :=
                  mul_le_mul h1 h2 (by positivity) (by positivity)
              _ = (4 * (((H : ℝ) / 4) ^ (1 / 3 : ℝ)) * (((H : ℝ) / 27) ^ (1 / 2 : ℝ))) *
                  ((q : ℝ) ^ (10 : ℕ))⁻¹ := by
                  field_simp [hqR.ne']; ring
              _ = (V * (H : ℝ) ^ (5 / 6 : ℝ)) * ((q : ℝ) ^ (10 : ℕ))⁻¹ := by
                  rw [four_mul_rpow_box H (by omega)]
        _ = V * (H : ℝ) ^ (5 / 6 : ℝ) * ∑ q ∈ Finset.Ico P (N + 1), ((q : ℝ) ^ (10 : ℕ))⁻¹ := by
            rw [← Finset.mul_sum]
    have hIco_le : ∑ q ∈ Finset.Ico P (N + 1), ((q : ℝ) ^ (10 : ℕ))⁻¹ ≤
        (∑' n : ℕ, ((n : ℝ) ^ (10 : ℕ))⁻¹) - (∑ n ∈ Finset.range P, ((n : ℝ) ^ (10 : ℕ))⁻¹) := by
      by_cases hPN : P ≤ N + 1
      · have hsplit : ∑ n ∈ Finset.range (N + 1), ((n : ℝ) ^ (10 : ℕ))⁻¹ =
            (∑ n ∈ Finset.range P, ((n : ℝ) ^ (10 : ℕ))⁻¹) +
            ∑ q ∈ Finset.Ico P (N + 1), ((q : ℝ) ^ (10 : ℕ))⁻¹ :=
          (Finset.sum_range_add_sum_Ico _ hPN).symm
        have hle_tsum : ∑ n ∈ Finset.range (N + 1), ((n : ℝ) ^ (10 : ℕ))⁻¹ ≤
            ∑' n : ℕ, ((n : ℝ) ^ (10 : ℕ))⁻¹ :=
          hsum10.sum_le_tsum _ (fun _ _ => by positivity)
        linarith
      · have hemp : Finset.Ico P (N + 1) = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        have hle_tsum : ∑ n ∈ Finset.range P, ((n : ℝ) ^ (10 : ℕ))⁻¹ ≤
            ∑' n : ℕ, ((n : ℝ) ^ (10 : ℕ))⁻¹ :=
          hsum10.sum_le_tsum _ (fun _ _ => by positivity)
        linarith
    have hVtail : V * ∑ q ∈ Finset.Ico P (N + 1), ((q : ℝ) ^ (10 : ℕ))⁻¹ ≤ ε / 3 := by
      calc V * ∑ q ∈ Finset.Ico P (N + 1), ((q : ℝ) ^ (10 : ℕ))⁻¹
          ≤ V * ((∑' n : ℕ, ((n : ℝ) ^ (10 : ℕ))⁻¹) - (∑ n ∈ Finset.range P, ((n : ℝ) ^ (10 : ℕ))⁻¹)) :=
            mul_le_mul_of_nonneg_left hIco_le hV.le
        _ ≤ V * (ε / (3 * V)) := mul_le_mul_of_nonneg_left hPtail.le hV.le
        _ = ε / 3 := by field_simp [hV.ne']
    calc (BadTail.card : ℝ)
        ≤ (V * ∑ q ∈ Finset.Ico P (N + 1), ((q : ℝ) ^ (10 : ℕ))⁻¹) * (H : ℝ) ^ (5 / 6 : ℝ) := by
          linarith [hsumR]
      _ ≤ (ε / 3) * (H : ℝ) ^ (5 / 6 : ℝ) := mul_le_mul_of_nonneg_right hVtail hD_pos.le
  have hGoodS_lo_R :
      (R.card : ℝ) * (((2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) - 1) / (QA S : ℝ) - 1) *
        ((2 * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) - 1) / (QB S : ℝ) - 1)) ≤ (GoodS.card : ℝ) := by
    have hQA_posR : (0 : ℝ) < (QA S : ℝ) := Nat.cast_pos.mpr hQA
    have hQB_posR : (0 : ℝ) < (QB S : ℝ) := Nat.cast_pos.mpr hQB
    have hM_gt : ((H : ℝ) / 4) ^ (1 / 3 : ℝ) - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hN_gt : ((H : ℝ) / 27) ^ (1 / 2 : ℝ) - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
    have h1R : (2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) - 1) / (QA S : ℝ) - 1 ≤ (((2 * M + 1) / QA S : ℕ) : ℝ) := by
      have hdiv : ((2 * M + 1 : ℕ) : ℝ) - (QA S : ℝ) < ((QA S : ℝ)) * (((2 * M + 1) / QA S : ℕ) : ℝ) := by
        have hlt := Nat.lt_mul_div_succ (2 * M + 1) hQA
        have hltR : ((2 * M + 1 : ℕ) : ℝ) < (QA S : ℝ) * (((2 * M + 1) / QA S : ℕ) + 1) := by
          exact_mod_cast hlt
        linarith
      have hdiv' : ((2 * M + 1 : ℕ) : ℝ) / (QA S : ℝ) - 1 < (((2 * M + 1) / QA S : ℕ) : ℝ) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hQA_posR]
        linarith
      have hm2 : (2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) - 1) / (QA S : ℝ) ≤
          ((2 * M + 1 : ℕ) : ℝ) / (QA S : ℝ) := by
        apply div_le_div_of_nonneg_right _ hQA_posR.le
        push_cast; linarith
      linarith
    have h2R : (2 * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) - 1) / (QB S : ℝ) - 1 ≤ (((2 * N + 1) / QB S : ℕ) : ℝ) := by
      have hdiv : ((2 * N + 1 : ℕ) : ℝ) - (QB S : ℝ) < ((QB S : ℝ)) * (((2 * N + 1) / QB S : ℕ) : ℝ) := by
        have hlt := Nat.lt_mul_div_succ (2 * N + 1) hQB
        have hltR : ((2 * N + 1 : ℕ) : ℝ) < (QB S : ℝ) * (((2 * N + 1) / QB S : ℕ) + 1) := by
          exact_mod_cast hlt
        linarith
      have hdiv' : ((2 * N + 1 : ℕ) : ℝ) / (QB S : ℝ) - 1 < (((2 * N + 1) / QB S : ℕ) : ℝ) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hQB_posR]
        linarith
      have hn2 : (2 * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) - 1) / (QB S : ℝ) ≤
          ((2 * N + 1 : ℕ) : ℝ) / (QB S : ℝ) := by
        apply div_le_div_of_nonneg_right _ hQB_posR.le
        push_cast; linarith
      linarith
    have hnn1 : 0 ≤ (2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) - 1) / (QA S : ℝ) - 1 := by
      rw [sub_nonneg, one_le_div hQA_posR]; linarith
    have hnn2 : 0 ≤ (2 * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) - 1) / (QB S : ℝ) - 1 := by
      rw [sub_nonneg, one_le_div hQB_posR]; linarith
    have hcast : (R.card : ℝ) * ((((2 * M + 1) / QA S : ℕ) : ℝ) * (((2 * N + 1) / QB S : ℕ) : ℝ)) ≤
        (GoodS.card : ℝ) := by exact_mod_cast hGoodS_card
    refine (mul_le_mul_of_nonneg_left (mul_le_mul h1R h2R hnn2 (by positivity)) (Nat.cast_nonneg _)).trans hcast
  have hcover_card : GoodS.card ≤ Good.card + BadA0.card + BadB0.card + BadDisc.card + BadTail.card := by
    calc GoodS.card
        ≤ (Good ∪ (BadA0 ∪ BadB0 ∪ BadDisc ∪ BadTail)).card := Finset.card_le_card hcover
      _ ≤ Good.card + (BadA0 ∪ BadB0 ∪ BadDisc ∪ BadTail).card := Finset.card_union_le _ _
      _ ≤ Good.card + ((BadA0 ∪ BadB0 ∪ BadDisc).card + BadTail.card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ Good.card + (((BadA0 ∪ BadB0).card + BadDisc.card) + BadTail.card) :=
          Nat.add_le_add_left (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ ≤ Good.card + (((BadA0.card + BadB0.card) + BadDisc.card) + BadTail.card) :=
          Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
      _ = Good.card + BadA0.card + BadB0.card + BadDisc.card + BadTail.card := by omega
  have hbdry_R : ((BadA0.card : ℝ) + (BadB0.card : ℝ) + (BadDisc.card : ℝ)) / (H : ℝ) ^ (5 / 6 : ℝ) ≤ ε / 3 := by
    have hM_le : (M : ℝ) ≤ ((H : ℝ) / 4) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hN_le : (N : ℝ) ≤ ((H : ℝ) / 27) ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
    have hA0R : (BadA0.card : ℝ) ≤ 2 * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) + 1 := by
      have h1 : (BadA0.card : ℝ) ≤ 2 * (N : ℝ) + 1 := by exact_mod_cast hBadA0_card
      linarith only [h1, hN_le]
    have hB0R : (BadB0.card : ℝ) ≤ 2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) + 1 := by
      have h1 : (BadB0.card : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast hBadB0_card
      linarith only [h1, hM_le]
    have hDR : (BadDisc.card : ℝ) ≤ 2 * (2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) + 1) := by
      have h1 : (BadDisc.card : ℝ) ≤ 2 * (2 * (M : ℝ) + 1) := by exact_mod_cast hBadDisc_card
      linarith only [h1, hM_le]
    have hsum_bdry : (BadA0.card : ℝ) + (BadB0.card : ℝ) + (BadDisc.card : ℝ) ≤
        (2 * ((H : ℝ) / 27) ^ (1 / 2 : ℝ) + 1) + 3 * (2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ) + 1) := by
      linarith only [hA0R, hB0R, hDR]
    exact (div_le_div_of_nonneg_right hsum_bdry hD_pos.le).trans hHbdry.le
  have hcoverR : (GoodS.card : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ) ≤
      (Good.card : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ) +
      ((BadA0.card : ℝ) + (BadB0.card : ℝ) + (BadDisc.card : ℝ)) / (H : ℝ) ^ (5 / 6 : ℝ) +
      (BadTail.card : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ) := by
    have h1 : (GoodS.card : ℝ) ≤ (Good.card : ℝ) + ((BadA0.card : ℝ) + (BadB0.card : ℝ) + (BadDisc.card : ℝ)) +
        (BadTail.card : ℝ) := by
      have hcast : (GoodS.card : ℝ) ≤
          ((Good.card + BadA0.card + BadB0.card + BadDisc.card + BadTail.card : ℕ) : ℝ) :=
        Nat.cast_le.mpr hcover_card
      simp only [Nat.cast_add] at hcast
      linarith only [hcast]
    have h2 := div_le_div_of_nonneg_right h1 hD_pos.le
    rw [add_div, add_div] at h2
    exact h2
  have hGoodS_div : c₀ - ε / 3 ≤ (GoodS.card : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hGoodS_lo_R hD_pos.le
    linarith only [hmain_ge, hHbox, h1]
  have hTail_div : (BadTail.card : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ) ≤ ε / 3 :=
    (div_le_iff₀ hD_pos).mpr hBadTail_R
  have hGood_goal : c₀ - ε ≤ (Good.card : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ) := by
    linarith only [hcoverR, hGoodS_div, hbdry_R, hTail_div]
  rw [heightLE_ncard_eq_box_filter H]
  exact hGood_goal

end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hup := OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1.heightLE_upper_eventually (ε / 2) (by linarith)
  have hlo := OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1.heightLE_lower_eventually (ε / 2) (by linarith)
  have hev : ∀ᶠ H : ℕ in Filter.atTop,
      dist (((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ))
        ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) / (riemannZeta 10).re) < ε := by
    filter_upwards [hup, hlo] with H h1 h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact Filter.eventually_atTop.mp hev
