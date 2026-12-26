import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

/-!
Reduction R1 of EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R2.H3.R1.H3

Constructs the cohomological 5-Selmer group Sel_5(E) inside H^1(G_Q, E[5]) and decomposes
Bhargava-Shankar Theorem 1 on the volume scale into three independent components:
1. H1: Kummer 5-Selmer exact sequence bound |E(Q)/5E(Q)| * |Sha(E)[5]| <= |Sel_5(E)|.
2. H2: Congruence-class Bhargava-Shankar nontrivial 5-Selmer bound on the positive-discriminant
   locus (4*A^3 + 27*B^2 < 0, real volume fraction 1/5).
3. H3: Congruence-class Bhargava-Shankar nontrivial 5-Selmer bound on the negative-discriminant
   locus (0 < 4*A^3 + 27*B^2, real volume fraction 4/5).

Unconditionally proved inside this file:
- Construction of the discrete Galois representation on E(Qbar)[5], the equivariant inclusion
  into E.toWeierstrass.galoisRepresentation, and the cohomological 5-Selmer subgroup Sel_5(E)
  as the preimage of E.toWeierstrass.tateShafarevich.
- Convergence of the finite Euler product prod_{p < Y} (1 - p^(-10)) to ((riemannZeta 10).re)^(-1).
- Exact Chinese Remainder Theorem residue count and density
  |R(S)| / (QA S * QB S) = prod_{p in S} (1 - p^(-10)) for S = Nat.primesBelow Y.
- Unconditional PPVW 5.1.1 upper bound heightLE_ncard_eventually_le:
  ((heightLE H).ncard : R) <= (1 + eps) * (2^(4/3) * 3^(-3/2) / (riemannZeta 10).re) * H^(5/6),
  eliminating the trivial 5-Selmer element contribution without any open curve-counting hypothesis.
- Exact 2-way discriminant-sign stratification and fiberwise congruence-class decomposition.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve.Affine
open CategoryTheory ContinuousCohomology Filter Finset
open scoped BigOperators Topology Classical

private noncomputable def sel5GroupCard (E : RatEllipticCurve) : ℕ :=
  (fun (k : Type) [CommRing k] [TopologicalSpace k]
      (G : TopRep k (Field.absoluteGaloisGroup ℚ))
      (S : AddSubgroup (continuousCohomology 1 G)) =>
    (fun (E5 : Submodule k G)
        (hinv : ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : E5), G.ρ σ P.1 ∈ E5) =>
      let r : TopRep k (Field.absoluteGaloisGroup ℚ) := TopRep.of (X := E5) (.ofMonoidHom {
        toFun σ := {
          toFun P := ⟨G.ρ σ P.1, hinv σ P⟩
          map_add' P Q := Subtype.ext (map_add (G.ρ σ) P.1 Q.1)
          map_smul' c P := Subtype.ext (map_smul (G.ρ σ) c P.1)
          cont := ((G.ρ σ).continuous.comp continuous_subtype_val).subtype_mk _ }
        map_one' := by ext P; simp [ContinuousLinearMap.mk_apply]
        map_mul' σ τ := by ext P; simp [ContinuousLinearMap.mk_apply] })
      let ι : TopRep.res (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ) : _ →* _) r ⟶ G :=
        ConcreteCategory.ofHom (C := TopRep k (Field.absoluteGaloisGroup ℚ)) {
          toFun P := P.1
          map_add' _ _ := rfl
          map_smul' _ _ := rfl
          cont := continuous_subtype_val
          isIntertwining' _ := by ext P; rfl }
      Nat.card (S.comap
        (ContinuousCohomology.map (X := r) (ContinuousMonoidHom.id _) ι 1).hom.toAddMonoidHom))
      (LinearMap.ker ((5 : k) • (LinearMap.id : G →ₗ[k] G)))
      (fun σ P => by
        have hP : (5 : k) • P.1 = 0 := P.2
        change (5 : k) • G.ρ σ P.1 = 0
        rw [← map_smul, hP, map_zero]))
    ℤ E.toWeierstrass.galoisRepresentation E.toWeierstrass.tateShafarevich

private lemma riemannZeta_ten_re_pos : 0 < (riemannZeta 10).re := by
  let s : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ (10 : ℕ)
  have h10 : riemannZeta (10 : ℂ) = ∑' n : ℕ, 1 / (n : ℂ) ^ (10 : ℕ) := by
    simpa using zeta_nat_eq_tsum_of_gt_one (k := 10) (by decide)
  have hcast : (s : ℂ) = ∑' n : ℕ, 1 / (n : ℂ) ^ (10 : ℕ) := by
    rw [show (s : ℂ) = ∑' n : ℕ, ((1 / (n : ℝ) ^ (10 : ℕ) : ℝ) : ℂ) from
      Complex.ofReal_tsum (fun n : ℕ => 1 / (n : ℝ) ^ (10 : ℕ))]
    congr 1
    ext n
    push_cast
    rfl
  have hre : (riemannZeta 10).re = s := by
    rw [h10, ← hcast, Complex.ofReal_re]
  rw [hre]
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (10 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have h1 : (1 : ℝ) / (1 : ℕ) ^ (10 : ℕ) ≤ s :=
    hsum.le_tsum 1 (fun n _ => by positivity)
  linarith [show (0 : ℝ) < (1 : ℝ) / (1 : ℕ) ^ (10 : ℕ) by norm_num]

private lemma vol_const_pos :
    0 < (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) := by
  positivity

private lemma euler_prod_tendsto_inv_zeta_ten :
    Tendsto (fun Y : ℕ => ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹))
      atTop (𝓝 ((riemannZeta 10).re)⁻¹) := by
  have hz : Tendsto (fun Y : ℕ => ∏ p ∈ Nat.primesBelow Y, (1 - (p : ℂ) ^ (-(10 : ℂ)))⁻¹)
      atTop (𝓝 (riemannZeta (10 : ℂ))) :=
    riemannZeta_eulerProduct (by norm_num)
  have hre : Tendsto (fun Y : ℕ =>
      (∏ p ∈ Nat.primesBelow Y, (1 - (p : ℂ) ^ (-(10 : ℂ)))⁻¹).re)
      atTop (𝓝 (riemannZeta (10 : ℂ)).re) :=
    (Complex.continuous_re.tendsto _).comp hz
  have hcast : ∀ Y : ℕ,
      (∏ p ∈ Nat.primesBelow Y, (1 - (p : ℂ) ^ (-(10 : ℂ)))⁻¹).re =
        (∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹))⁻¹ := by
    intro Y
    have hprod : (∏ p ∈ Nat.primesBelow Y, (1 - (p : ℂ) ^ (-(10 : ℂ)))⁻¹) =
        (((∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹))⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, Complex.ofReal_prod, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      congr 1
      rw [Complex.cpow_neg, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv,
        Complex.ofReal_pow, Complex.ofReal_natCast,
        show (10 : ℂ) = ((10 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    rw [hprod, Complex.ofReal_re]
  have hinv := hre.inv₀ riemannZeta_ten_re_pos.ne'
  refine hinv.congr fun Y => ?_
  rw [hcast Y, inv_inv]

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
        have h1 : (e₁ x.1).1 = 0 := congrArg Prod.fst h0
        have h2 : (e₂ x.2).1 = 0 := congrArg Prod.snd h0
        exact hnotm ⟨(chineseRemainder_fst_val_dvd hcop₁ x.1).mp h1,
          (chineseRemainder_fst_val_dvd hcop₂ x.2).mp h2⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun q hq hdiv => hnotS' q hq ?_⟩
        exact ⟨(chineseRemainder_snd_val_dvd hcop₁ (hS'A q hq) x.1).mp hdiv.1,
          (chineseRemainder_snd_val_dvd hcop₂ (hS'B q hq) x.2).mp hdiv.2⟩
    · intro x₁ _ x₂ _ hEq
      have hf : ((e₁ x₁.1).1, (e₂ x₁.2).1) = ((e₁ x₂.1).1, (e₂ x₂.2).1) := congrArg Prod.fst hEq
      have hs : ((e₁ x₁.1).2, (e₂ x₁.2).2) = ((e₁ x₂.1).2, (e₂ x₂.2).2) := congrArg Prod.snd hEq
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
          rw [hx1] at h1
          rw [hx2] at h2
          exact hz1.1 (Prod.ext h1 h2)
        · intro q hq hdiv
          have h1 : q ^ 4 ∣ (e₁ x.1).2.val :=
            (chineseRemainder_snd_val_dvd hcop₁ (hS'A q hq) x.1).mpr hdiv.1
          have h2 : q ^ 6 ∣ (e₂ x.2).2.val :=
            (chineseRemainder_snd_val_dvd hcop₂ (hS'B q hq) x.2).mpr hdiv.2
          rw [hx1] at h1
          rw [hx2] at h2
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
      refine congrArg Finset.card ?_
      ext x
      simp
    rw [hfilt, hcongr]
    simp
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
    have hS'A : ∀ q ∈ S', q ^ 4 ∣ QA S' := fun q hq => Finset.dvd_prod_of_mem _ hq
    have hS'B : ∀ q ∈ S', q ^ 6 ∣ QB S' := fun q hq => Finset.dvd_prod_of_mem _ hq
    have hcongr := card_filter_zmod_congr hQA_eq hQB_eq
      (fun a b => ∀ q ∈ insert p S', ¬ (q ^ 4 ∣ a ∧ q ^ 6 ∣ b))
    have hfilt_eq :
        (Finset.univ.filter fun x : ZMod (p ^ 4 * QA S') × ZMod (p ^ 6 * QB S') =>
          ∀ q ∈ insert p S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)).card =
        (Finset.univ.filter fun x : ZMod (p ^ 4 * QA S') × ZMod (p ^ 6 * QB S') =>
          ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val) ∧
          ∀ q ∈ S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)).card := by
      refine congrArg Finset.card ?_
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        forall_eq_or_imp]
    have hstep := card_crt_step hcopA hcopB S' hS'A hS'B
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
      _ = (p ^ 4 * p ^ 6 - 1) * ∏ q ∈ S', (q ^ 10 - 1) := by
          rw [hih]
      _ = ∏ q ∈ insert p S', (q ^ 10 - 1) := by
          rw [Finset.prod_insert hp, show p ^ 4 * p ^ 6 = p ^ 10 by ring]

private lemma card_validResidues (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    [NeZero (QA S)] [NeZero (QB S)] :
    (Finset.univ.filter fun x : ZMod (QA S) × ZMod (QB S) =>
      ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)).card =
    ∏ p ∈ S, (p ^ 10 - 1) :=
  card_validResidues_aux S hS

private lemma validResidues_density (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    [NeZero (QA S)] [NeZero (QB S)] :
    (((Finset.univ.filter fun x : ZMod (QA S) × ZMod (QB S) =>
        ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)).card : ℝ) /
      ((QA S : ℝ) * (QB S : ℝ))) =
    ∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) := by
  rw [card_validResidues S hS]
  have hden : ((QA S : ℝ) * (QB S : ℝ)) = ∏ p ∈ S, (p : ℝ) ^ (10 : ℕ) := by
    unfold QA QB
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    ring
  rw [hden]
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_prime : p.Prime := hS p hp
  have hp_pos_base : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ (10 : ℕ) := by positivity
  have h1le : 1 ≤ p ^ 10 := one_le_pow₀ hp_prime.one_lt.le
  rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one, sub_div, div_self hp_pos.ne', one_div]

private lemma card_validResidues_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    [NeZero (QA S)] [NeZero (QB S)] :
    0 < (Finset.univ.filter fun x : ZMod (QA S) × ZMod (QB S) =>
      ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)).card := by
  rw [card_validResidues S hS]
  refine Finset.prod_pos fun p hp => ?_
  have hp2 : 2 ≤ p := (hS p hp).two_le
  have hpow : 2 ^ 10 ≤ p ^ 10 := Nat.pow_le_pow_left hp2 10
  omega

private lemma card_Icc_zmod_le (L Q : ℕ) (hQ : 0 < Q) (a : ZMod Q) :
    ((Finset.Icc (-(L : ℤ)) (L : ℤ)).filter fun (k : ℤ) => (k : ZMod Q) = a).card ≤
      2 * L / Q + 1 := by
  let F : Finset ℤ := (Finset.Icc (-(L : ℤ)) (L : ℤ)).filter fun (k : ℤ) => (k : ZMod Q) = a
  let g : ℤ → ℕ := fun k => (k + (L : ℤ)).toNat / Q
  have hmaps : Set.MapsTo g (F : Set ℤ) (Finset.range (2 * L / Q + 1) : Set ℕ) := by
    intro k hk
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_coe, Finset.mem_range]
    have hle : (k + (L : ℤ)).toNat ≤ 2 * L := by omega
    have hdiv : (k + (L : ℤ)).toNat / Q ≤ 2 * L / Q := Nat.div_le_div_right hle
    dsimp only [g]
    omega
  have hinj : Set.InjOn g (F : Set ℤ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    have hnn₁ : ((k₁ + (L : ℤ)).toNat : ℤ) = k₁ + (L : ℤ) := by omega
    have hnn₂ : ((k₂ + (L : ℤ)).toNat : ℤ) = k₂ + (L : ℤ) := by omega
    have hzmod : ((k₁ + (L : ℤ)).toNat : ZMod Q) = ((k₂ + (L : ℤ)).toNat : ZMod Q) := by
      have h1 : ((k₁ + (L : ℤ) : ℤ) : ZMod Q) = ((k₂ + (L : ℤ) : ℤ) : ZMod Q) := by
        push_cast
        rw [hk₁.2, hk₂.2]
      rw [← hnn₁, ← hnn₂] at h1
      exact_mod_cast h1
    have hmod : (k₁ + (L : ℤ)).toNat % Q = (k₂ + (L : ℤ)).toNat % Q := by
      have : NeZero Q := ⟨hQ.ne'⟩
      have hv := congrArg ZMod.val hzmod
      simpa [ZMod.val_natCast] using hv
    dsimp only [g] at heq
    have hnat : (k₁ + (L : ℤ)).toNat = (k₂ + (L : ℤ)).toNat := by
      rw [← Nat.div_add_mod (k₁ + (L : ℤ)).toNat Q, ← Nat.div_add_mod (k₂ + (L : ℤ)).toNat Q,
        heq, hmod]
    omega
  calc F.card ≤ (Finset.range (2 * L / Q + 1)).card :=
        Finset.card_le_card_of_injOn g hmaps hinj
    _ = 2 * L / Q + 1 := Finset.card_range _

private lemma vol_product_eq (H : ℕ) (hH : 1 ≤ H) :
    (2 * (((H : ℝ) / 4) ^ (1 / 3 : ℝ))) * (2 * (((H : ℝ) / 27) ^ (1 / 2 : ℝ))) =
      (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * (H : ℝ) ^ (5 / 6 : ℝ) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.div_rpow hHpos.le (by norm_num : (0 : ℝ) ≤ 4),
    Real.div_rpow hHpos.le (by norm_num : (0 : ℝ) ≤ 27)]
  have h4 : (4 : ℝ) ^ (1 / 3 : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h27 : (27 : ℝ) ^ (1 / 2 : ℝ) = (3 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h4, h27]
  have hHpow : (H : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ) = (H : ℝ) ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add hHpos]
    norm_num
  have h2pow : (2 : ℝ) * (2 : ℝ) / (2 : ℝ) ^ (2 / 3 : ℝ) = (2 : ℝ) ^ (4 / 3 : ℝ) := by
    have h2 : (2 : ℝ) * (2 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h2, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h3pow : ((3 : ℝ) ^ (3 / 2 : ℝ))⁻¹ = (3 : ℝ) ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  calc (2 * ((H : ℝ) ^ (1 / 3 : ℝ) / (2 : ℝ) ^ (2 / 3 : ℝ))) *
        (2 * ((H : ℝ) ^ (1 / 2 : ℝ) / (3 : ℝ) ^ (3 / 2 : ℝ)))
      = ((2 * 2) / (2 : ℝ) ^ (2 / 3 : ℝ)) * ((3 : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
          ((H : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ)) := by ring
    _ = (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * (H : ℝ) ^ (5 / 6 : ℝ) := by
        rw [h2pow, h3pow, hHpow]

private lemma fiber_ncard_le (H Q_A Q_B : ℕ) (hH : 1 ≤ H) (hQA : 0 < Q_A) (hQB : 0 < Q_B)
    (a : ZMod Q_A) (b : ZMod Q_B) :
    (({E ∈ heightLE H | (E.A : ZMod Q_A) = a ∧ (E.B : ZMod Q_B) = b}).ncard : ℝ) ≤
      (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * (H : ℝ) ^ (5 / 6 : ℝ) /
        ((Q_A : ℝ) * (Q_B : ℝ)) + 5 * (H : ℝ) ^ (1 / 2 : ℝ) := by
  classical
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hHge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  let L_A : ℕ := Nat.floor (((H : ℝ) / 4) ^ (1 / 3 : ℝ))
  let L_B : ℕ := Nat.floor (((H : ℝ) / 27) ^ (1 / 2 : ℝ))
  let F_A : Finset ℤ := (Finset.Icc (-(L_A : ℤ)) (L_A : ℤ)).filter fun k => (k : ZMod Q_A) = a
  let F_B : Finset ℤ := (Finset.Icc (-(L_B : ℤ)) (L_B : ℤ)).filter fun k => (k : ZMod Q_B) = b
  let S : Set RatEllipticCurve := {E ∈ heightLE H | (E.A : ZMod Q_A) = a ∧ (E.B : ZMod Q_B) = b}
  let f : RatEllipticCurve → ℤ × ℤ := fun E => (E.A, E.B)
  have hinj : Function.Injective f := by
    intro E₁ E₂ h
    cases E₁
    cases E₂
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  have himg : f '' S ⊆ ((F_A ×ˢ F_B : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rintro _ ⟨E, ⟨hEH, hEa, hEb⟩, rfl⟩
    have hA3 : 4 * E.A.natAbs ^ 3 ≤ H := (le_max_left _ _).trans hEH
    have hB2 : 27 * E.B.natAbs ^ 2 ≤ H := (le_max_right _ _).trans hEH
    have hA_real : (E.A.natAbs : ℝ) ≤ ((H : ℝ) / 4) ^ (1 / 3 : ℝ) := by
      have h1 : (E.A.natAbs : ℝ) ^ (3 : ℕ) ≤ (H : ℝ) / 4 := by
        have h1' : (4 : ℝ) * (E.A.natAbs : ℝ) ^ (3 : ℕ) ≤ (H : ℝ) := by exact_mod_cast hA3
        linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have h3 : ((E.A.natAbs : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = (E.A.natAbs : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      linarith
    have hB_real : (E.B.natAbs : ℝ) ≤ ((H : ℝ) / 27) ^ (1 / 2 : ℝ) := by
      have h1 : (E.B.natAbs : ℝ) ^ (2 : ℕ) ≤ (H : ℝ) / 27 := by
        have h1' : (27 : ℝ) * (E.B.natAbs : ℝ) ^ (2 : ℕ) ≤ (H : ℝ) := by exact_mod_cast hB2
        linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h3 : ((E.B.natAbs : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = (E.B.natAbs : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      linarith
    have hA_le : E.A.natAbs ≤ L_A := Nat.le_floor hA_real
    have hB_le : E.B.natAbs ≤ L_B := Nat.le_floor hB_real
    rw [Finset.mem_coe, Finset.mem_product]
    dsimp only [f]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hEa⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hEb⟩⟩
  have hcard_nat : S.ncard ≤ (2 * L_A / Q_A + 1) * (2 * L_B / Q_B + 1) := by
    have h1 : S.ncard = (f '' S).ncard := (hinj.injOn.ncard_image).symm
    have h2 : (f '' S).ncard ≤ ((F_A ×ˢ F_B : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).ncard :=
      Set.ncard_le_ncard himg (F_A ×ˢ F_B).finite_toSet
    rw [Set.ncard_coe_finset, Finset.card_product] at h2
    have h3 : F_A.card ≤ 2 * L_A / Q_A + 1 := card_Icc_zmod_le L_A Q_A hQA a
    have h4 : F_B.card ≤ 2 * L_B / Q_B + 1 := card_Icc_zmod_le L_B Q_B hQB b
    calc S.ncard = (f '' S).ncard := h1
      _ ≤ F_A.card * F_B.card := h2
      _ ≤ (2 * L_A / Q_A + 1) * (2 * L_B / Q_B + 1) := Nat.mul_le_mul h3 h4
  have hQApos : (0 : ℝ) < (Q_A : ℝ) := Nat.cast_pos.mpr hQA
  have hQBpos : (0 : ℝ) < (Q_B : ℝ) := Nat.cast_pos.mpr hQB
  have hQAge1 : (1 : ℝ) ≤ (Q_A : ℝ) := by exact_mod_cast hQA
  have hQBge1 : (1 : ℝ) ≤ (Q_B : ℝ) := by exact_mod_cast hQB
  have hLA_le : (L_A : ℝ) ≤ ((H : ℝ) / 4) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hLB_le : (L_B : ℝ) ≤ ((H : ℝ) / 27) ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
  let X_A : ℝ := 2 * ((H : ℝ) / 4) ^ (1 / 3 : ℝ)
  let X_B : ℝ := 2 * ((H : ℝ) / 27) ^ (1 / 2 : ℝ)
  have hdivA : ((2 * L_A / Q_A : ℕ) : ℝ) ≤ X_A / (Q_A : ℝ) := by
    have hnat : (2 * L_A / Q_A : ℕ) * Q_A ≤ 2 * L_A := Nat.div_mul_le_self (2 * L_A) Q_A
    have hreal : ((2 * L_A / Q_A : ℕ) : ℝ) * (Q_A : ℝ) ≤ 2 * (L_A : ℝ) := by exact_mod_cast hnat
    rw [le_div_iff₀ hQApos]
    dsimp only [X_A]
    linarith
  have hdivB : ((2 * L_B / Q_B : ℕ) : ℝ) ≤ X_B / (Q_B : ℝ) := by
    have hnat : (2 * L_B / Q_B : ℕ) * Q_B ≤ 2 * L_B := Nat.div_mul_le_self (2 * L_B) Q_B
    have hreal : ((2 * L_B / Q_B : ℕ) : ℝ) * (Q_B : ℝ) ≤ 2 * (L_B : ℝ) := by exact_mod_cast hnat
    rw [le_div_iff₀ hQBpos]
    dsimp only [X_B]
    linarith
  have hcard_real : (S.ncard : ℝ) ≤ (X_A / (Q_A : ℝ) + 1) * (X_B / (Q_B : ℝ) + 1) := by
    have h1 : (S.ncard : ℝ) ≤
        (((2 * L_A / Q_A : ℕ) : ℝ) + 1) * (((2 * L_B / Q_B : ℕ) : ℝ) + 1) := by
      exact_mod_cast hcard_nat
    have h2 : (((2 * L_A / Q_A : ℕ) : ℝ) + 1) * (((2 * L_B / Q_B : ℕ) : ℝ) + 1) ≤
        (X_A / (Q_A : ℝ) + 1) * (X_B / (Q_B : ℝ) + 1) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    linarith
  have hXA_le : X_A / (Q_A : ℝ) ≤ 2 * (H : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : X_A / (Q_A : ℝ) ≤ X_A := div_le_self (by positivity) hQAge1
    have h2 : ((H : ℝ) / 4) ^ (1 / 3 : ℝ) ≤ (H : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h3 : (H : ℝ) ^ (1 / 3 : ℝ) ≤ (H : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hHge1 (by norm_num)
    dsimp only [X_A] at h1 ⊢
    linarith
  have hXB_le : X_B / (Q_B : ℝ) ≤ 2 * (H : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : X_B / (Q_B : ℝ) ≤ X_B := div_le_self (by positivity) hQBge1
    have h2 : ((H : ℝ) / 27) ^ (1 / 2 : ℝ) ≤ (H : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    dsimp only [X_B] at h1 ⊢
    linarith
  have h1_le : (1 : ℝ) ≤ (H : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hHge1 (by norm_num)
  have hprod : (X_A / (Q_A : ℝ)) * (X_B / (Q_B : ℝ)) =
      (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * (H : ℝ) ^ (5 / 6 : ℝ) /
        ((Q_A : ℝ) * (Q_B : ℝ)) := by
    rw [div_mul_div_comm, vol_product_eq H hH]
  have hexpand : (X_A / (Q_A : ℝ) + 1) * (X_B / (Q_B : ℝ) + 1) =
      (X_A / (Q_A : ℝ)) * (X_B / (Q_B : ℝ)) + X_A / (Q_A : ℝ) + X_B / (Q_B : ℝ) + 1 := by ring
  linarith

private lemma heightLE_ncard_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop,
      ((heightLE H).ncard : ℝ) ≤
        (1 + ε) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) / (riemannZeta 10).re) *
          (H : ℝ) ^ (5 / 6 : ℝ) := by
  classical
  set V : ℝ := (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)
  set z : ℝ := (riemannZeta 10).re
  set c₀ : ℝ := V / z
  have hV : 0 < V := vol_const_pos
  have hz : 0 < z := riemannZeta_ten_re_pos
  have hc₀ : 0 < c₀ := div_pos hV hz
  have hYev : ∀ᶠ Y : ℕ in atTop,
      (∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)) < (1 + ε / 2) * z⁻¹ :=
    euler_prod_tendsto_inv_zeta_ten.eventually
      (Iio_mem_nhds (by nlinarith [inv_pos.mpr hz]))
  obtain ⟨Y, hY⟩ := hYev.exists
  let S : Finset ℕ := Nat.primesBelow Y
  have hS : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primesBelow hp
  have hQA_pos : 0 < QA S := QA_pos S hS
  have hQB_pos : 0 < QB S := QB_pos S hS
  have : NeZero (QA S) := ⟨hQA_pos.ne'⟩
  have : NeZero (QB S) := ⟨hQB_pos.ne'⟩
  let R : Finset (ZMod (QA S) × ZMod (QB S)) :=
    Finset.univ.filter fun x => ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)
  have hdens : (R.card : ℝ) / ((QA S : ℝ) * (QB S : ℝ)) =
      ∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) := validResidues_density S hS
  let H₀ : ℕ := max 1 (Nat.ceil ((10 * (R.card : ℝ) / (ε * c₀) + 1) ^ (3 : ℕ)))
  filter_upwards [eventually_ge_atTop H₀] with H hH
  have hH1 : 1 ≤ H := le_trans (le_max_left _ _) hH
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfin : (heightLE H).Finite :=
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1.heightLE_finite H
  let g : RatEllipticCurve → ZMod (QA S) × ZMod (QB S) :=
    fun E => ((E.A : ZMod (QA S)), (E.B : ZMod (QB S)))
  have hmaps : ∀ E ∈ hfin.toFinset, g E ∈ R := by
    intro E _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun p hp hdiv => ?_⟩
    have hdA : p ^ 4 ∣ QA S := Finset.dvd_prod_of_mem _ hp
    have hdB : p ^ 6 ∣ QB S := Finset.dvd_prod_of_mem _ hp
    have hA : (p ^ 4 : ℤ) ∣ E.A := (dvd_int_iff_dvd_zmod_val hdA E.A).mpr hdiv.1
    have hB : (p ^ 6 : ℤ) ∣ E.B := (dvd_int_iff_dvd_zmod_val hdB E.B).mpr hdiv.2
    exact E.reduced p (hS p hp) ⟨hA, hB⟩
  have hcard_fib :
      ((heightLE H).ncard : ℝ) =
        ∑ x ∈ R, (({E ∈ heightLE H | (E.A : ZMod (QA S)) = x.1 ∧
          (E.B : ZMod (QB S)) = x.2}).ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    have hsum1 : (hfin.toFinset.card : ℝ) = ∑ _E ∈ hfin.toFinset, (1 : ℝ) := by simp
    rw [hsum1, ← Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℝ))]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hfinx : ({E ∈ heightLE H | (E.A : ZMod (QA S)) = x.1 ∧
        (E.B : ZMod (QB S)) = x.2}).Finite := hfin.subset fun _ h => h.1
    rw [Set.ncard_eq_toFinset_card _ hfinx]
    have hset : hfin.toFinset.filter (fun E => g E = x) = hfinx.toFinset := by
      ext E
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, g, Prod.ext_iff]
    rw [hset]
    simp
  have hsum_ub :
      ((heightLE H).ncard : ℝ) ≤
        (R.card : ℝ) * (V * (H : ℝ) ^ (5 / 6 : ℝ) / ((QA S : ℝ) * (QB S : ℝ)) +
          5 * (H : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [hcard_fib]
    calc ∑ x ∈ R, (({E ∈ heightLE H | (E.A : ZMod (QA S)) = x.1 ∧
            (E.B : ZMod (QB S)) = x.2}).ncard : ℝ)
        ≤ ∑ _x ∈ R, (V * (H : ℝ) ^ (5 / 6 : ℝ) / ((QA S : ℝ) * (QB S : ℝ)) +
            5 * (H : ℝ) ^ (1 / 2 : ℝ)) :=
          Finset.sum_le_sum fun x _ => fiber_ncard_le H (QA S) (QB S) hH1 hQA_pos hQB_pos x.1 x.2
      _ = (R.card : ℝ) * (V * (H : ℝ) ^ (5 / 6 : ℝ) / ((QA S : ℝ) * (QB S : ℝ)) +
            5 * (H : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hlead :
      (R.card : ℝ) * (V * (H : ℝ) ^ (5 / 6 : ℝ) / ((QA S : ℝ) * (QB S : ℝ))) ≤
        (1 + ε / 2) * c₀ * (H : ℝ) ^ (5 / 6 : ℝ) := by
    have hrew : (R.card : ℝ) * (V * (H : ℝ) ^ (5 / 6 : ℝ) / ((QA S : ℝ) * (QB S : ℝ))) =
        V * ((R.card : ℝ) / ((QA S : ℝ) * (QB S : ℝ))) * (H : ℝ) ^ (5 / 6 : ℝ) := by ring
    rw [hrew, hdens]
    have hmul : V * (∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)) ≤ (1 + ε / 2) * c₀ := by
      have h1 : V * (∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)) ≤ V * ((1 + ε / 2) * z⁻¹) :=
        mul_le_mul_of_nonneg_left hY.le hV.le
      have h2 : V * ((1 + ε / 2) * z⁻¹) = (1 + ε / 2) * c₀ := by
        dsimp only [c₀]
        rw [div_eq_mul_inv]
        ring
      linarith
    exact mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hHpos.le _)
  have herr :
      (R.card : ℝ) * (5 * (H : ℝ) ^ (1 / 2 : ℝ)) ≤ (ε / 2) * c₀ * (H : ℝ) ^ (5 / 6 : ℝ) := by
    have hHceil : (10 * (R.card : ℝ) / (ε * c₀) + 1) ^ (3 : ℕ) ≤ (H : ℝ) := by
      have h1 : Nat.ceil ((10 * (R.card : ℝ) / (ε * c₀) + 1) ^ (3 : ℕ)) ≤ H :=
        le_trans (le_max_right _ _) hH
      have h2 : (10 * (R.card : ℝ) / (ε * c₀) + 1) ^ (3 : ℕ) ≤
          (Nat.ceil ((10 * (R.card : ℝ) / (ε * c₀) + 1) ^ (3 : ℕ)) : ℝ) := Nat.le_ceil _
      exact le_trans h2 (by exact_mod_cast h1)
    have hbase_nn : 0 ≤ 10 * (R.card : ℝ) / (ε * c₀) + 1 := by positivity
    have hpow := Real.rpow_le_rpow (by positivity) hHceil (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hsimp : ((10 * (R.card : ℝ) / (ε * c₀) + 1) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) =
        10 * (R.card : ℝ) / (ε * c₀) + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
      norm_num
    have h13 : 10 * (R.card : ℝ) / (ε * c₀) ≤ (H : ℝ) ^ (1 / 3 : ℝ) := by linarith
    have hεc_pos : 0 < ε * c₀ := mul_pos hε hc₀
    have h5R : 5 * (R.card : ℝ) ≤ (ε / 2) * c₀ * (H : ℝ) ^ (1 / 3 : ℝ) := by
      have hmul := (div_le_iff₀ hεc_pos).mp h13
      linarith
    have h5R' := mul_le_mul_of_nonneg_right h5R (Real.rpow_nonneg hHpos.le (1 / 2 : ℝ))
    have hrpow : (H : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ) = (H : ℝ) ^ (5 / 6 : ℝ) := by
      rw [← Real.rpow_add hHpos]
      norm_num
    have hlhs : (R.card : ℝ) * (5 * (H : ℝ) ^ (1 / 2 : ℝ)) =
        5 * (R.card : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ) := by ring
    have hrhs : (ε / 2) * c₀ * (H : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ) =
        (ε / 2) * c₀ * (H : ℝ) ^ (5 / 6 : ℝ) := by
      rw [mul_assoc, hrpow]
    linarith
  have hmul_dist :
      (R.card : ℝ) * (V * (H : ℝ) ^ (5 / 6 : ℝ) / ((QA S : ℝ) * (QB S : ℝ)) +
        5 * (H : ℝ) ^ (1 / 2 : ℝ)) =
      (R.card : ℝ) * (V * (H : ℝ) ^ (5 / 6 : ℝ) / ((QA S : ℝ) * (QB S : ℝ))) +
        (R.card : ℝ) * (5 * (H : ℝ) ^ (1 / 2 : ℝ)) := by ring
  linarith

private lemma finsum_partition_disc_sign (H : ℕ) (f : RatEllipticCurve → ℝ) :
    (∑ᶠ E : heightLE H, f E.1) =
      (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}, f E.1) +
      (∑ᶠ E : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2}, f E.1) := by
  classical
  have hfin : (heightLE H).Finite :=
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1.heightLE_finite H
  have hpos : ({E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}).Finite :=
    hfin.subset fun _ h => h.1
  have hneg : ({E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2}).Finite :=
    hfin.subset fun _ h => h.1
  rw [finsum_set_coe_eq_finsum_mem (f := f),
    finsum_set_coe_eq_finsum_mem (f := f),
    finsum_set_coe_eq_finsum_mem (f := f),
    finsum_mem_eq_finite_toFinset_sum f hfin,
    finsum_mem_eq_finite_toFinset_sum f hpos,
    finsum_mem_eq_finite_toFinset_sum f hneg]
  let U := hfin.toFinset
  let U_pos := U.filter fun E => 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0
  let U_neg := U.filter fun E => ¬ (4 * E.A ^ 3 + 27 * E.B ^ 2 < 0)
  have hpos_eq : hpos.toFinset = U_pos := by
    ext E
    simp [U_pos, U]
  have hneg_eq : hneg.toFinset = U_neg := by
    ext E
    simp only [U_neg, U, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter]
    constructor
    · rintro ⟨hH, hgt⟩
      exact ⟨hH, by omega⟩
    · rintro ⟨hH, hnotlt⟩
      have hΔ := E.Δ_ne_zero
      exact ⟨hH, by omega⟩
  rw [hpos_eq, hneg_eq]
  exact (Finset.sum_filter_add_sum_filter_not U (fun E => 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0) f).symm

private lemma finsum_fiberwise_validResidues
    (H : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    [NeZero (QA S)] [NeZero (QB S)]
    (P : RatEllipticCurve → Prop) (f : RatEllipticCurve → ℝ) :
    (∑ᶠ E : {E ∈ heightLE H | P E}, f E.1) =
      ∑ x ∈ (Finset.univ.filter fun x : ZMod (QA S) × ZMod (QB S) =>
          ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)),
        ∑ᶠ E : {E ∈ heightLE H | P E ∧ (E.A : ZMod (QA S)) = x.1 ∧ (E.B : ZMod (QB S)) = x.2},
          f E.1 := by
  classical
  have hfin : ({E ∈ heightLE H | P E}).Finite :=
    (OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1.heightLE_finite H).subset
      fun _ h => h.1
  let R : Finset (ZMod (QA S) × ZMod (QB S)) :=
    Finset.univ.filter fun x => ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)
  let g : RatEllipticCurve → ZMod (QA S) × ZMod (QB S) :=
    fun E => ((E.A : ZMod (QA S)), (E.B : ZMod (QB S)))
  have hmaps : ∀ E ∈ hfin.toFinset, g E ∈ R := by
    intro E _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun p hp hdiv => ?_⟩
    have hdA : p ^ 4 ∣ QA S := Finset.dvd_prod_of_mem _ hp
    have hdB : p ^ 6 ∣ QB S := Finset.dvd_prod_of_mem _ hp
    have hA : (p ^ 4 : ℤ) ∣ E.A := (dvd_int_iff_dvd_zmod_val hdA E.A).mpr hdiv.1
    have hB : (p ^ 6 : ℤ) ∣ E.B := (dvd_int_iff_dvd_zmod_val hdB E.B).mpr hdiv.2
    exact E.reduced p (hS p hp) ⟨hA, hB⟩
  rw [finsum_set_coe_eq_finsum_mem (f := f), finsum_mem_eq_finite_toFinset_sum f hfin,
    ← Finset.sum_fiberwise_of_maps_to hmaps f]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hfinx : ({E ∈ heightLE H | P E ∧ (E.A : ZMod (QA S)) = x.1 ∧ (E.B : ZMod (QB S)) = x.2}).Finite :=
    (OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1.heightLE_finite H).subset
      fun _ h => h.1
  rw [finsum_set_coe_eq_finsum_mem (f := f), finsum_mem_eq_finite_toFinset_sum f hfinx]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext E
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, g, Prod.ext_iff]
  tauto

/-- Kummer 5-Selmer exact sequence cardinality bound: for every rational elliptic curve E,
|E(Q)/5E(Q)| * |Sha(E)[5]| is bounded by the cardinality of the cohomological 5-Selmer group
Sel_5(E) inside H^1(G_Q, E[5]) (equal to it via 0 -> E(Q)/5E(Q) -> Sel_5(E) -> Sha(E)[5] -> 0). -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve,
    Nat.card (E.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id :
        E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) *
    Nat.card {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0} ≤
      ((fun (k : Type) [CommRing k] [TopologicalSpace k]
        (G : TopRep k (Field.absoluteGaloisGroup ℚ))
        (S : AddSubgroup (continuousCohomology 1 G)) =>
      (fun (E5 : Submodule k G)
        (hinv : ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : E5), G.ρ σ P.1 ∈ E5) =>
      let r : TopRep k (Field.absoluteGaloisGroup ℚ) := TopRep.of (X := E5) (.ofMonoidHom {
        toFun σ := {
          toFun P := ⟨G.ρ σ P.1, hinv σ P⟩
          map_add' P Q := Subtype.ext (map_add (G.ρ σ) P.1 Q.1)
          map_smul' c P := Subtype.ext (map_smul (G.ρ σ) c P.1)
          cont := ((G.ρ σ).continuous.comp continuous_subtype_val).subtype_mk _ }
        map_one' := by ext P; simp [ContinuousLinearMap.mk_apply]
        map_mul' σ τ := by ext P; simp [ContinuousLinearMap.mk_apply] })
      let ι : TopRep.res (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ) : _ →* _) r ⟶ G :=
        ConcreteCategory.ofHom (C := TopRep k (Field.absoluteGaloisGroup ℚ)) {
          toFun P := P.1
          map_add' _ _ := rfl
          map_smul' _ _ := rfl
          cont := continuous_subtype_val
          isIntertwining' _ := by ext P; rfl }
      Nat.card (S.comap
        (ContinuousCohomology.map (X := r) (ContinuousMonoidHom.id _) ι 1).hom.toAddMonoidHom))
      (LinearMap.ker ((5 : k) • (LinearMap.id : G →ₗ[k] G)))
      (fun σ P => by
        have hP : (5 : k) • P.1 = 0 := P.2
        change (5 : k) • G.ρ σ P.1 = 0
        rw [← map_smul, hP, map_zero]))
      ℤ E.toWeierstrass.galoisRepresentation E.toWeierstrass.tateShafarevich)

/-- Bhargava-Shankar Theorem 1 on congruence classes in the positive-discriminant locus
(4*A^3 + 27*B^2 < 0, real volume fraction 1/5): for all moduli Q_A, Q_B > 0 and residue classes
(a, b) in ZMod Q_A x ZMod Q_B, the normalized sum of nontrivial 5-Selmer elements is
asymptotically at most 2^(4/3) * 3^(-3/2) / (Q_A * Q_B). -/
def H2 : Prop :=
  ∀ (Q_A Q_B : ℕ), 0 < Q_A → 0 < Q_B → ∀ (a : ZMod Q_A) (b : ZMod Q_B), ∀ ε : ℝ, 0 < ε →
  ∀ᶠ H : ℕ in atTop,
  (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 ∧
    (E.A : ZMod Q_A) = a ∧ (E.B : ZMod Q_B) = b},
  ((((fun (k : Type) [CommRing k] [TopologicalSpace k]
    (G : TopRep k (Field.absoluteGaloisGroup ℚ))
    (S : AddSubgroup (continuousCohomology 1 G)) =>
  (fun (E5 : Submodule k G)
    (hinv : ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : E5), G.ρ σ P.1 ∈ E5) =>
  let r : TopRep k (Field.absoluteGaloisGroup ℚ) := TopRep.of (X := E5) (.ofMonoidHom {
    toFun σ := {
      toFun P := ⟨G.ρ σ P.1, hinv σ P⟩
      map_add' P Q := Subtype.ext (map_add (G.ρ σ) P.1 Q.1)
      map_smul' c P := Subtype.ext (map_smul (G.ρ σ) c P.1)
      cont := ((G.ρ σ).continuous.comp continuous_subtype_val).subtype_mk _ }
    map_one' := by ext P; simp [ContinuousLinearMap.mk_apply]
    map_mul' σ τ := by ext P; simp [ContinuousLinearMap.mk_apply] })
  let ι : TopRep.res (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ) : _ →* _) r ⟶ G :=
    ConcreteCategory.ofHom (C := TopRep k (Field.absoluteGaloisGroup ℚ)) {
      toFun P := P.1, map_add' _ _ := rfl, map_smul' _ _ := rfl,
      cont := continuous_subtype_val, isIntertwining' _ := by ext P; rfl }
  Nat.card (S.comap
    (ContinuousCohomology.map (X := r) (ContinuousMonoidHom.id _) ι 1).hom.toAddMonoidHom))
  (LinearMap.ker ((5 : k) • (LinearMap.id : G →ₗ[k] G)))
  (fun σ P => by
    have hP : (5 : k) • P.1 = 0 := P.2; change (5 : k) • G.ρ σ P.1 = 0
    rw [← map_smul, hP, map_zero]))
  ℤ E.1.toWeierstrass.galoisRepresentation E.1.toWeierstrass.tateShafarevich) - 1 : ℕ) : ℝ)) /
  (H : ℝ) ^ (5 / 6 : ℝ) ≤ (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) / ((Q_A : ℝ) * (Q_B : ℝ)) + ε

/-- Bhargava-Shankar Theorem 1 on congruence classes in the negative-discriminant locus
(0 < 4*A^3 + 27*B^2, real volume fraction 4/5): for all moduli Q_A, Q_B > 0 and residue classes
(a, b) in ZMod Q_A x ZMod Q_B, the normalized sum of nontrivial 5-Selmer elements is
asymptotically at most 4 * 2^(4/3) * 3^(-3/2) / (Q_A * Q_B). -/
def H3 : Prop :=
  ∀ (Q_A Q_B : ℕ), 0 < Q_A → 0 < Q_B → ∀ (a : ZMod Q_A) (b : ZMod Q_B), ∀ ε : ℝ, 0 < ε →
  ∀ᶠ H : ℕ in atTop,
  (∑ᶠ E : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2 ∧
    (E.A : ZMod Q_A) = a ∧ (E.B : ZMod Q_B) = b},
  ((((fun (k : Type) [CommRing k] [TopologicalSpace k]
    (G : TopRep k (Field.absoluteGaloisGroup ℚ))
    (S : AddSubgroup (continuousCohomology 1 G)) =>
  (fun (E5 : Submodule k G)
    (hinv : ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : E5), G.ρ σ P.1 ∈ E5) =>
  let r : TopRep k (Field.absoluteGaloisGroup ℚ) := TopRep.of (X := E5) (.ofMonoidHom {
    toFun σ := {
      toFun P := ⟨G.ρ σ P.1, hinv σ P⟩
      map_add' P Q := Subtype.ext (map_add (G.ρ σ) P.1 Q.1)
      map_smul' c P := Subtype.ext (map_smul (G.ρ σ) c P.1)
      cont := ((G.ρ σ).continuous.comp continuous_subtype_val).subtype_mk _ }
    map_one' := by ext P; simp [ContinuousLinearMap.mk_apply]
    map_mul' σ τ := by ext P; simp [ContinuousLinearMap.mk_apply] })
  let ι : TopRep.res (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ) : _ →* _) r ⟶ G :=
    ConcreteCategory.ofHom (C := TopRep k (Field.absoluteGaloisGroup ℚ)) {
      toFun P := P.1, map_add' _ _ := rfl, map_smul' _ _ := rfl,
      cont := continuous_subtype_val, isIntertwining' _ := by ext P; rfl }
  Nat.card (S.comap
    (ContinuousCohomology.map (X := r) (ContinuousMonoidHom.id _) ι 1).hom.toAddMonoidHom))
  (LinearMap.ker ((5 : k) • (LinearMap.id : G →ₗ[k] G)))
  (fun σ P => by
    have hP : (5 : k) • P.1 = 0 := P.2; change (5 : k) • G.ρ σ P.1 = 0
    rw [← map_smul, hP, map_zero]))
  ℤ E.1.toWeierstrass.galoisRepresentation E.1.toWeierstrass.tateShafarevich) - 1 : ℕ) : ℝ)) /
  (H : ℝ) ^ (5 / 6 : ℝ) ≤ 4 * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)) / ((Q_A : ℝ) * (Q_B : ℝ)) + ε

theorem main :
    H1 → H2 → H3 →
      OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1.H3 := by
  classical
  intro hkummer hpos hneg ε hε
  set V : ℝ := (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)
  set z : ℝ := (riemannZeta 10).re
  set c₀ : ℝ := V / z
  have hV : 0 < V := vol_const_pos
  have hz : 0 < z := riemannZeta_ten_re_pos
  have hc₀ : 0 < c₀ := div_pos hV hz
  have hYev : ∀ᶠ Y : ℕ in atTop,
      (∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)) < (1 + ε / 15) * z⁻¹ :=
    euler_prod_tendsto_inv_zeta_ten.eventually
      (Iio_mem_nhds (by nlinarith [inv_pos.mpr hz]))
  obtain ⟨Y, hY⟩ := hYev.exists
  let S : Finset ℕ := Nat.primesBelow Y
  have hS : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primesBelow hp
  have hQA_pos : 0 < QA S := QA_pos S hS
  have hQB_pos : 0 < QB S := QB_pos S hS
  have : NeZero (QA S) := ⟨hQA_pos.ne'⟩
  have : NeZero (QB S) := ⟨hQB_pos.ne'⟩
  let R : Finset (ZMod (QA S) × ZMod (QB S)) :=
    Finset.univ.filter fun x => ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)
  have hR_pos_nat : 0 < R.card := card_validResidues_pos S hS
  have hR_pos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hR_pos_nat
  have hdens : (R.card : ℝ) / ((QA S : ℝ) * (QB S : ℝ)) =
      ∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) := validResidues_density S hS
  let η : ℝ := (ε * c₀) / (6 * (R.card : ℝ))
  have hη : 0 < η := div_pos (mul_pos hε hc₀) (by positivity)
  have hpos_all : ∀ᶠ H : ℕ in atTop, ∀ x ∈ R,
      (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 ∧
          (E.A : ZMod (QA S)) = x.1 ∧ (E.B : ZMod (QB S)) = x.2},
        ((sel5GroupCard E.1 - 1 : ℕ) : ℝ)) / (H : ℝ) ^ (5 / 6 : ℝ) ≤
        V / ((QA S : ℝ) * (QB S : ℝ)) + η :=
    (R.finite_toSet.eventually_all).mpr fun x _ =>
      hpos (QA S) (QB S) hQA_pos hQB_pos x.1 x.2 η hη
  have hneg_all : ∀ᶠ H : ℕ in atTop, ∀ x ∈ R,
      (∑ᶠ E : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2 ∧
          (E.A : ZMod (QA S)) = x.1 ∧ (E.B : ZMod (QB S)) = x.2},
        ((sel5GroupCard E.1 - 1 : ℕ) : ℝ)) / (H : ℝ) ^ (5 / 6 : ℝ) ≤
        4 * V / ((QA S : ℝ) * (QB S : ℝ)) + η :=
    (R.finite_toSet.eventually_all).mpr fun x _ =>
      hneg (QA S) (QB S) hQA_pos hQB_pos x.1 x.2 η hη
  filter_upwards [heightLE_ncard_eventually_le (ε / 3) (by linarith), hpos_all, hneg_all,
    eventually_ge_atTop 1] with H hHcnt hHpos hHneg hH1
  have hHposR : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (H : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hHposR _
  set D : ℝ := (H : ℝ) ^ (5 / 6 : ℝ)
  have hfin : (heightLE H).Finite :=
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1.heightLE_finite H
  let sel5Card : RatEllipticCurve → ℕ := fun E =>
    Nat.card (E.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id :
        E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) *
    Nat.card {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0}
  let gNontriv : RatEllipticCurve → ℝ := fun E => ((sel5GroupCard E - 1 : ℕ) : ℝ)
  have hsplit_triv :
      (∑ᶠ E : heightLE H, (sel5Card E.1 : ℝ)) ≤
        ((heightLE H).ncard : ℝ) + ∑ᶠ E : heightLE H, gNontriv E.1 := by
    rw [finsum_set_coe_eq_finsum_mem (f := fun E => (sel5Card E : ℝ)),
      finsum_set_coe_eq_finsum_mem (f := gNontriv),
      finsum_mem_eq_finite_toFinset_sum (fun E => (sel5Card E : ℝ)) hfin,
      finsum_mem_eq_finite_toFinset_sum gNontriv hfin,
      Set.ncard_eq_toFinset_card (heightLE H) hfin]
    have hpt : ∀ E : RatEllipticCurve, (sel5Card E : ℝ) ≤ 1 + gNontriv E := by
      intro E
      have hle : sel5Card E ≤ sel5GroupCard E := hkummer E
      have hnat : sel5Card E ≤ 1 + (sel5GroupCard E - 1) := by omega
      dsimp only [gNontriv]
      exact_mod_cast hnat
    have hsum := Finset.sum_le_sum (s := hfin.toFinset) fun E _ => hpt E
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact hsum
  have hpart := finsum_partition_disc_sign H gNontriv
  have hpos_fib :
      (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}, gNontriv E.1) / D ≤
        (R.card : ℝ) * (V / ((QA S : ℝ) * (QB S : ℝ)) + η) := by
    have hfib := finsum_fiberwise_validResidues H S hS
      (fun E => 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0) gNontriv
    rw [hfib, Finset.sum_div]
    calc ∑ x ∈ R,
          (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 ∧
            (E.A : ZMod (QA S)) = x.1 ∧ (E.B : ZMod (QB S)) = x.2}, gNontriv E.1) / D
        ≤ ∑ _x ∈ R, (V / ((QA S : ℝ) * (QB S : ℝ)) + η) :=
          Finset.sum_le_sum fun x hx => hHpos x hx
      _ = (R.card : ℝ) * (V / ((QA S : ℝ) * (QB S : ℝ)) + η) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hneg_fib :
      (∑ᶠ E : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2}, gNontriv E.1) / D ≤
        (R.card : ℝ) * (4 * V / ((QA S : ℝ) * (QB S : ℝ)) + η) := by
    have hfib := finsum_fiberwise_validResidues H S hS
      (fun E => 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2) gNontriv
    rw [hfib, Finset.sum_div]
    calc ∑ x ∈ R,
          (∑ᶠ E : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2 ∧
            (E.A : ZMod (QA S)) = x.1 ∧ (E.B : ZMod (QB S)) = x.2}, gNontriv E.1) / D
        ≤ ∑ _x ∈ R, (4 * V / ((QA S : ℝ) * (QB S : ℝ)) + η) :=
          Finset.sum_le_sum fun x hx => hHneg x hx
      _ = (R.card : ℝ) * (4 * V / ((QA S : ℝ) * (QB S : ℝ)) + η) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hRη : (R.card : ℝ) * η = (ε / 6) * c₀ := by
    dsimp only [η]
    field_simp [hR_pos.ne']
  have h5VP : 5 * (V * ((R.card : ℝ) / ((QA S : ℝ) * (QB S : ℝ)))) ≤ (5 + ε / 3) * c₀ := by
    rw [hdens]
    have h1 : 5 * (V * (∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹))) ≤
        5 * (V * ((1 + ε / 15) * z⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY.le hV.le) (by norm_num)
    have h2 : 5 * (V * ((1 + ε / 15) * z⁻¹)) = (5 + ε / 3) * c₀ := by
      dsimp only [c₀]
      rw [div_eq_mul_inv]
      ring
    linarith
  have hnontriv_div :
      (∑ᶠ E : heightLE H, gNontriv E.1) / D ≤ (5 + 2 * ε / 3) * c₀ := by
    have hsum_div :
        (∑ᶠ E : heightLE H, gNontriv E.1) / D =
          (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}, gNontriv E.1) / D +
          (∑ᶠ E : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2}, gNontriv E.1) / D := by
      rw [hpart, add_div]
    have halg :
        (R.card : ℝ) * (V / ((QA S : ℝ) * (QB S : ℝ)) + η) +
          (R.card : ℝ) * (4 * V / ((QA S : ℝ) * (QB S : ℝ)) + η) =
        5 * (V * ((R.card : ℝ) / ((QA S : ℝ) * (QB S : ℝ)))) + 2 * ((R.card : ℝ) * η) := by
      ring
    linarith [hsum_div, hpos_fib, hneg_fib, halg, hRη, h5VP]
  have hnontriv_mul :
      (∑ᶠ E : heightLE H, gNontriv E.1) ≤ (5 + 2 * ε / 3) * c₀ * D :=
    (div_le_iff₀ hD_pos).mp hnontriv_div
  have hHcnt' : ((heightLE H).ncard : ℝ) ≤ (1 + ε / 3) * c₀ * D := hHcnt
  change (∑ᶠ E : heightLE H, (sel5Card E.1 : ℝ)) ≤ (6 + ε) * c₀ * D
  linarith [hsplit_triv, hHcnt', hnontriv_mul]

end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1
