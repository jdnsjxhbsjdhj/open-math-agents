import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1
import Mathlib.Algebra.Module.PID
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic

/-!
Reduction R1 of EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R2.H3.R1.H2.R1.H2

Reduces Mordell-Weil finite generation and the 3-isogeny descent rank bound on the j = 0 family
E : y^2 = x^3 + B (E.A = 0) to two independent components:
1. H1: Mordell-Weil finite generation on the j = 0 family (E.A = 0).
2. H2: Explicit curve-level 3-isogeny descent injection for y^2 = x^3 + B into the quadratic
   and rational 3-Selmer quotients unramified outside 6*B.

Unconditionally proved inside this file:
- Dirichlet unit theorem bound |(O_K)^x / ((O_K)^x)^3| <= 27 for every quadratic number field K.
- Prime-splitting bound |{v | 6*B in v}| <= 2 * omega(6|B|) via Ideal.absNorm in O_K.
- Full Dedekind-domain and ideal-class-group bound on the unramified-outside-6B 3-Selmer
  quotient: |H_S / cubes| <= 27 * 3^(2 * omega(6|B|)) * |Cl(O_K)[3]| (quadratic case) and
  |H_Q / cubes| <= 3^(omega(6|B|)) (rational case).
- Exact-sequence cardinality bound |E(Q)/3E(Q)| <= |E_B(Q)/phiHat(E_{-27B}(Q))| *
  |E_{-27B}(Q)/phi(E_B(Q))| and rank bound 3^(rank E) <= |E(Q)/3E(Q)|.
- main: combines H1 and H2 with C = 729 and c = 4.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H2_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors Classical

private lemma finite_quot_three_of_finite (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
    Finite (G ⧸ LinearMap.range ((3 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)) := by
  let N : Submodule ℤ G := LinearMap.range ((3 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)
  let Q := G ⧸ N
  have h3 : ∀ y : Q, (3 : ℤ) • y = 0 := by
    intro y
    obtain ⟨g, rfl⟩ := N.mkQ_surjective y
    rw [← N.mkQ.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨g, rfl⟩
  obtain ⟨s, hs⟩ := Module.finite_def.mp (inferInstance : Module.Finite ℤ Q)
  let f : (s → Fin 3) → Q := fun c => ∑ x : s, (c x : ℤ) • x.1
  refine Finite.of_surjective f ?_
  intro y
  have hy : y ∈ Submodule.span ℤ (s : Set Q) := by rw [hs]; trivial
  obtain ⟨g, _, hg⟩ := Submodule.mem_span_finset.mp hy
  let c : s → Fin 3 := fun x => ⟨(g x.1 % 3).toNat, by omega⟩
  refine ⟨c, ?_⟩
  dsimp [f]
  have hterm : ∀ x : s, (c x : ℤ) • x.1 = g x.1 • x.1 := by
    intro x
    have hrem : (c x : ℤ) = g x.1 % 3 := by
      change (((g x.1 % 3).toNat : ℕ) : ℤ) = g x.1 % 3
      omega
    have hdiv : g x.1 = 3 * (g x.1 / 3) + g x.1 % 3 := by omega
    calc (c x : ℤ) • x.1
        = (g x.1 % 3) • x.1 := by rw [hrem]
      _ = (3 * (g x.1 / 3) + g x.1 % 3) • x.1 := by
          rw [add_smul, mul_smul, smul_comm, h3 x.1, smul_zero, zero_add]
      _ = g x.1 • x.1 := by rw [← hdiv]
  calc ∑ x : s, (c x : ℤ) • x.1
      = ∑ x : s, g x.1 • x.1 := Finset.sum_congr rfl fun x _ => hterm x
    _ = ∑ x ∈ s, g x • x := Finset.sum_coe_sort s (fun x => g x • x)
    _ = y := hg

private lemma finite_torsion_of_finite (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
    Finite (Submodule.torsion ℤ G) := by
  let T : Submodule ℤ G := Submodule.torsion ℤ G
  have hfg : T.FG := IsNoetherian.noetherian T
  have : Module.Finite ℤ T := Module.Finite.iff_fg.mpr hfg
  obtain ⟨s, hs⟩ := Module.finite_def.mp (inferInstance : Module.Finite ℤ T)
  have hkill : ∀ x : T, ∃ m : ℕ, 0 < m ∧ (m : ℤ) • x = 0 := by
    intro x
    obtain ⟨a, ha⟩ := x.2
    have ha_ne : (a : ℤ) ≠ 0 := nonZeroDivisors.ne_zero a.2
    refine ⟨(a : ℤ).natAbs, Int.natAbs_pos.mpr ha_ne, ?_⟩
    apply Subtype.ext
    change ((a : ℤ).natAbs : ℤ) • x.1 = 0
    have ha' : (a : ℤ) • x.1 = 0 := ha
    rcases Int.natAbs_eq (a : ℤ) with hpos | hneg
    · rw [← hpos]; exact ha'
    · have hneg' : ((a : ℤ).natAbs : ℤ) = -(a : ℤ) := by linarith
      rw [hneg', neg_smul, ha', neg_zero]
  choose m hm_pos hm_kill using hkill
  let M : ℕ := ∏ x ∈ s, m x
  have hM_pos : 0 < M := Finset.prod_pos fun x _ => hm_pos x
  have hM_kill : ∀ x ∈ s, (M : ℤ) • x = 0 := by
    intro x hx
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem m hx
    have hdZ : (M : ℤ) = (d : ℤ) * (m x : ℤ) := by
      have : M = d * m x := by dsimp only [M]; rw [hd, mul_comm]
      exact_mod_cast this
    rw [hdZ, mul_smul, hm_kill x, smul_zero]
  let f : (s → Fin M) → T := fun c => ∑ x : s, (c x : ℤ) • x.1
  refine Finite.of_surjective f ?_
  intro y
  have hy : y ∈ Submodule.span ℤ (s : Set T) := by rw [hs]; trivial
  obtain ⟨g, _, hg⟩ := Submodule.mem_span_finset.mp hy
  let c : s → Fin M := fun x => ⟨(g x.1 % (M : ℤ)).toNat, by
    have hM_z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
    have h1 : 0 ≤ g x.1 % (M : ℤ) := Int.emod_nonneg _ hM_z.ne'
    have h2 : g x.1 % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ hM_z
    omega⟩
  refine ⟨c, ?_⟩
  dsimp only [f]
  have hterm : ∀ x : s, (c x : ℤ) • x.1 = g x.1 • x.1 := by
    intro x
    have hM_z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
    have hrem : (c x : ℤ) = g x.1 % (M : ℤ) := by
      change (((g x.1 % (M : ℤ)).toNat : ℕ) : ℤ) = g x.1 % (M : ℤ)
      have h1 : 0 ≤ g x.1 % (M : ℤ) := Int.emod_nonneg _ hM_z.ne'
      omega
    have hdiv : g x.1 = (M : ℤ) * (g x.1 / (M : ℤ)) + g x.1 % (M : ℤ) :=
      (Int.mul_ediv_add_emod (g x.1) (M : ℤ)).symm
    calc (c x : ℤ) • x.1
        = (g x.1 % (M : ℤ)) • x.1 := by rw [hrem]
      _ = ((M : ℤ) * (g x.1 / (M : ℤ)) + g x.1 % (M : ℤ)) • x.1 := by
          rw [add_smul, mul_smul, smul_comm, hM_kill x.1 x.2, smul_zero, zero_add]
      _ = g x.1 • x.1 := by rw [← hdiv]
  calc ∑ x : s, (c x : ℤ) • x.1
      = ∑ x : s, g x.1 • x.1 := Finset.sum_congr rfl fun x _ => hterm x
    _ = ∑ x ∈ s, g x • x := Finset.sum_coe_sort s (fun x => g x • x)
    _ = y := hg

private lemma card_quot_three_le_of_finite (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
    Finite (G ⧸ LinearMap.range ((3 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)) ∧
    Nat.card (G ⧸ LinearMap.range ((3 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)) ≤
      3 ^ Module.finrank ℤ G * Nat.card {g : G // (3 : ℤ) • g = 0} := by
  let N : Submodule ℤ G := LinearMap.range ((3 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)
  let T : Submodule ℤ G := Submodule.torsion ℤ G
  have hT_fin : Finite T := finite_torsion_of_finite G
  have hG_fin : Finite (G ⧸ N) := finite_quot_three_of_finite G
  let F := G ⧸ T
  have : Module.Finite ℤ F := inferInstance
  have : Module.IsTorsionFree ℤ F := Submodule.QuotientTorsion.instIsTorsionFree
  have : Module.Free ℤ F := Module.free_of_finite_type_torsion_free'
  let r : ℕ := Module.finrank ℤ F
  have hr : r = Module.finrank ℤ G := finrank_quotient_eq_of_le_torsion le_rfl
  let b : Module.Basis (Fin r) ℤ F := Module.finBasis ℤ F
  let φ : G →ₗ[ℤ] (Fin r → ZMod 3) :=
    { toFun := fun g i => (b.equivFun (T.mkQ g) i : ZMod 3)
      map_add' := fun g₁ g₂ => by ext i; simp
      map_smul' := fun c g => by ext i; simp [zsmul_eq_mul] }
  have h3z : (3 : ZMod 3) = 0 := by decide
  have hker : N ≤ LinearMap.ker φ := by
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker]
    ext i
    change (φ ((3 : ℤ) • g)) i = 0
    rw [φ.map_smul]
    simp [zsmul_eq_mul, h3z]
  let ψ : (G ⧸ N) →ₗ[ℤ] (Fin r → ZMod 3) := N.liftQ φ hker
  let m3T : T →ₗ[ℤ] T := (3 : ℤ) • LinearMap.id
  let QT := T ⧸ LinearMap.range m3T
  let ι : QT →ₗ[ℤ] (G ⧸ N) :=
    (LinearMap.range m3T).liftQ (N.mkQ.comp T.subtype) (by
      rintro _ ⟨t, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨t.1, rfl⟩)
  have hker_sub : LinearMap.ker ψ ≤ LinearMap.range ι := by
    intro x hx
    obtain ⟨g, rfl⟩ := N.mkQ_surjective x
    rw [LinearMap.mem_ker] at hx
    have hφg : φ g = 0 := hx
    have hdvd : ∀ i : Fin r, (3 : ℤ) ∣ b.equivFun (T.mkQ g) i := by
      intro i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (congrFun hφg i)
    choose c hc using hdvd
    let y : F := b.equivFun.symm c
    have hTg : T.mkQ g = (3 : ℤ) • y := by
      apply b.equivFun.injective
      ext i
      rw [map_smul, Pi.smul_apply, b.equivFun.apply_symm_apply, smul_eq_mul]
      exact hc i
    obtain ⟨g', hg'⟩ := T.mkQ_surjective y
    have hsubT : g - (3 : ℤ) • g' ∈ T := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change T.mkQ (g - (3 : ℤ) • g') = 0
      rw [map_sub, map_smul, hg', hTg, sub_self]
    refine ⟨(LinearMap.range m3T).mkQ ⟨g - (3 : ℤ) • g', hsubT⟩, ?_⟩
    change N.mkQ (g - (3 : ℤ) • g') = N.mkQ g
    rw [map_sub]
    have hzero : N.mkQ ((3 : ℤ) • g') = 0 :=
      (Submodule.Quotient.mk_eq_zero N).mpr ⟨g', rfl⟩
    rw [hzero, sub_zero]
  have hQT_fin : Finite QT := Finite.of_surjective _ (LinearMap.range m3T).mkQ_surjective
  have hι_surj : Function.Surjective ι.rangeRestrict := fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  have hcard_prod : Nat.card (G ⧸ N) = Nat.card (LinearMap.ker ψ) * Nat.card (LinearMap.range ψ) := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (LinearMap.ker ψ).toAddSubgroup
    have h2 : Nat.card ((G ⧸ N) ⧸ (LinearMap.ker ψ).toAddSubgroup) = Nat.card (LinearMap.range ψ) :=
      Nat.card_congr (LinearMap.quotKerEquivRange ψ).toEquiv
    rw [mul_comm, ← h2]
    exact h1
  have hker_le_QT : Nat.card (LinearMap.ker ψ) ≤ Nat.card QT := by
    have hsub : Finite (LinearMap.range ι) := Finite.of_surjective ι.rangeRestrict hι_surj
    calc Nat.card (LinearMap.ker ψ)
        ≤ Nat.card (LinearMap.range ι) :=
          Nat.card_le_card_of_injective (Submodule.inclusion hker_sub) (Submodule.inclusion_injective hker_sub)
      _ ≤ Nat.card QT :=
          Nat.card_le_card_of_surjective ι.rangeRestrict hι_surj
  have hQT_eq : Nat.card QT = Nat.card (LinearMap.ker m3T) := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (LinearMap.range m3T).toAddSubgroup
    have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (LinearMap.ker m3T).toAddSubgroup
    have h3 : Nat.card (T ⧸ (LinearMap.ker m3T).toAddSubgroup) = Nat.card (LinearMap.range m3T) :=
      Nat.card_congr (LinearMap.quotKerEquivRange m3T).toEquiv
    have hpos : 0 < Nat.card (LinearMap.range m3T) := Nat.card_pos
    have heq : Nat.card QT * Nat.card (LinearMap.range m3T) =
        Nat.card (LinearMap.ker m3T) * Nat.card (LinearMap.range m3T) := by
      calc Nat.card QT * Nat.card (LinearMap.range m3T)
          = Nat.card T := h1.symm
        _ = Nat.card (T ⧸ (LinearMap.ker m3T).toAddSubgroup) * Nat.card (LinearMap.ker m3T) := h2
        _ = Nat.card (LinearMap.range m3T) * Nat.card (LinearMap.ker m3T) := by rw [h3]
        _ = Nat.card (LinearMap.ker m3T) * Nat.card (LinearMap.range m3T) := mul_comm _ _
    exact Nat.eq_of_mul_eq_mul_right hpos heq
  have hker3_le : Nat.card (LinearMap.ker m3T) ≤ Nat.card {g : G // (3 : ℤ) • g = 0} := by
    let f : LinearMap.ker m3T → {g : G // (3 : ℤ) • g = 0} :=
      fun x => ⟨x.1.1, congrArg (fun t : T => t.1) x.2⟩
    have hf_inj : Function.Injective f := by
      intro x y h
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun z : {g : G // (3 : ℤ) • g = 0} => z.1) h
    have h3fin : Finite {g : G // (3 : ℤ) • g = 0} := by
      let j : {g : G // (3 : ℤ) • g = 0} → T :=
        fun x => ⟨x.1, ⟨⟨3, mem_nonZeroDivisors_of_ne_zero (by norm_num)⟩, x.2⟩⟩
      exact Finite.of_injective j fun x y h =>
        Subtype.ext (congrArg (fun t : T => t.1) h)
    exact Nat.card_le_card_of_injective f hf_inj
  have hrange_le : Nat.card (LinearMap.range ψ) ≤ 3 ^ Module.finrank ℤ G := by
    calc Nat.card (LinearMap.range ψ)
        ≤ Nat.card (Fin r → ZMod 3) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = 3 ^ r := by rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      _ = 3 ^ Module.finrank ℤ G := by rw [hr]
  refine ⟨hG_fin, ?_⟩
  rw [hcard_prod, mul_comm]
  exact Nat.mul_le_mul hrange_le (hker_le_QT.trans (hQT_eq.trans_le hker3_le))

private lemma card_units_mod_cubes_le (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) :
    Finite ((NumberField.RingOfIntegers K)ˣ ⧸
      (powMonoidHom 3 : (NumberField.RingOfIntegers K)ˣ →* (NumberField.RingOfIntegers K)ˣ).range) ∧
    Nat.card ((NumberField.RingOfIntegers K)ˣ ⧸
      (powMonoidHom 3 : (NumberField.RingOfIntegers K)ˣ →* (NumberField.RingOfIntegers K)ˣ).range) ≤ 27 := by
  let R := NumberField.RingOfIntegers K
  let G := Additive Rˣ
  have hG_fin : Module.Finite ℤ G := inferInstance
  have hrank : Module.finrank ℤ G ≤ 2 := by
    rw [NumberField.Units.finrank_eq]
    dsimp only [NumberField.Units.rank]
    have h1 := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := K)
    have h2 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
    omega
  obtain ⟨hfinG, hcardG⟩ := card_quot_three_le_of_finite G
  have h3tors : Nat.card {g : G // (3 : ℤ) • g = 0} ≤ 3 := by
    let p : Polynomial K := Polynomial.X ^ 3 - 1
    have hp_ne : p ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval (0 : K)) h0
      simp [p] at this
    have hp_deg : p.natDegree ≤ 3 := by
      dsimp only [p]
      compute_degree!
    let f : {g : G // (3 : ℤ) • g = 0} → p.roots.toFinset :=
      fun x => ⟨((Additive.toMul x.1 : Rˣ) : K), by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
        dsimp only [p]
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        have hx3 : (Additive.toMul x.1 : Rˣ) ^ (3 : ℕ) = 1 := by
          have hx : (3 : ℤ) • x.1 = 0 := x.2
          have h1 : (Additive.toMul x.1 : Rˣ) ^ (3 : ℤ) = 1 := hx
          simpa using h1
        have hx3' : (((Additive.toMul x.1 : Rˣ) : R) : K) ^ 3 = 1 := by
          have : (((Additive.toMul x.1 : Rˣ) ^ 3 : Rˣ) : K) = 1 := by rw [hx3]; rfl
          simpa using this
        rw [hx3', sub_self]⟩
    have hf_inj : Function.Injective f := by
      intro x y h
      have hv : (((Additive.toMul x.1 : Rˣ) : R) : K) = (((Additive.toMul y.1 : Rˣ) : R) : K) :=
        congrArg (fun z : p.roots.toFinset => z.1) h
      apply Subtype.ext
      apply Additive.toMul.injective
      apply Units.ext
      exact Subtype.ext hv
    calc Nat.card {g : G // (3 : ℤ) • g = 0}
        ≤ Nat.card p.roots.toFinset := Nat.card_le_card_of_injective f hf_inj
      _ = p.roots.toFinset.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe p.roots.toFinset)
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ ≤ 3 := hp_deg
  let N : Submodule ℤ G := LinearMap.range ((3 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)
  let M : Subgroup Rˣ := (powMonoidHom 3 : Rˣ →* Rˣ).range
  have heq_sub : ∀ u : Rˣ, u ∈ M ↔ Additive.ofMul u ∈ N := by
    intro u
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨Additive.ofMul v, by change (3 : ℤ) • Additive.ofMul v = Additive.ofMul (v ^ 3); rfl⟩
    · rintro ⟨v, hv⟩
      refine ⟨Additive.toMul v, ?_⟩
      change (Additive.toMul v) ^ 3 = u
      have hv' : (Additive.toMul v) ^ (3 : ℤ) = u := hv
      simpa using hv'
  let e : (Rˣ ⧸ M) ≃ (G ⧸ N) :=
    Quotient.congr Additive.ofMul fun a b => by
      rw [QuotientGroup.leftRel_apply, Submodule.quotientRel_def]
      change a⁻¹ * b ∈ M ↔ Additive.ofMul a - Additive.ofMul b ∈ N
      rw [heq_sub]
      have hsub : Additive.ofMul (a⁻¹ * b) = -(Additive.ofMul a - Additive.ofMul b) := by
        rw [ofMul_mul, ofMul_inv, neg_sub, sub_eq_add_neg, add_comm]
      rw [hsub, N.neg_mem_iff]
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e]
  calc Nat.card (G ⧸ N)
      ≤ 3 ^ Module.finrank ℤ G * Nat.card {g : G // (3 : ℤ) • g = 0} := hcardG
    _ ≤ 3 ^ 2 * 3 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hrank) h3tors
    _ = 27 := by decide

private lemma natCard_subtype_eq_toFinset_card {α : Type*} {p : α → Prop} (hs : {x | p x}.Finite) :
    Nat.card {x // p x} = hs.toFinset.card := by
  let e : {x // p x} ≃ hs.toFinset :=
    Equiv.subtypeEquivRight fun x => (Set.Finite.mem_toFinset hs).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma spanSingleton_eq_one_iff_unit {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (z : Kˣ) :
    spanSingleton R⁰ (z : K) = 1 ↔ ∃ u : Rˣ, algebraMap R K (u : R) = z := by
  constructor
  · intro h
    have hz1 : (z : K) ∈ spanSingleton R⁰ (1 : K) := by
      rw [spanSingleton_one, ← h]; exact FractionalIdeal.mem_spanSingleton_self R⁰ (z : K)
    have hzinv1 : (z⁻¹ : K) ∈ spanSingleton R⁰ (1 : K) := by
      have hinv : spanSingleton R⁰ (z⁻¹ : K) = 1 := by
        rw [← inv_one, ← h, FractionalIdeal.spanSingleton_inv]
      rw [spanSingleton_one, ← hinv]; exact FractionalIdeal.mem_spanSingleton_self R⁰ (z⁻¹ : K)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      (show (z : K) ∈ Submodule.span R {(1 : K)} by rw [← FractionalIdeal.coe_spanSingleton R⁰]; exact hz1)
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp
      (show (z⁻¹ : K) ∈ Submodule.span R {(1 : K)} by rw [← FractionalIdeal.coe_spanSingleton R⁰]; exact hzinv1)
    rw [Algebra.smul_def, mul_one] at ha hb
    have hab : a * b = 1 := IsFractionRing.injective R K (by rw [map_mul, map_one, ha, hb]; simp)
    have hba : b * a = 1 := by rw [mul_comm]; exact hab
    exact ⟨⟨a, b, hab, hba⟩, ha⟩
  · rintro ⟨u, hu⟩
    apply le_antisymm
    · rw [FractionalIdeal.spanSingleton_le_iff_mem, ← spanSingleton_one]
      change (z : K) ∈ (spanSingleton R⁰ (1 : K) : Submodule R K)
      rw [FractionalIdeal.coe_spanSingleton, Submodule.mem_span_singleton]
      exact ⟨u, by rw [Algebra.smul_def, mul_one, hu]⟩
    · rw [FractionalIdeal.one_le]
      change (1 : K) ∈ (spanSingleton R⁰ (z : K) : Submodule R K)
      rw [FractionalIdeal.coe_spanSingleton, Submodule.mem_span_singleton]
      refine ⟨(u⁻¹ : Rˣ), ?_⟩
      rw [Algebra.smul_def, ← hu, ← map_mul]
      simp

private lemma card_primes_over_le (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (B : ℤ) (hB : B ≠ 0) :
    let R := NumberField.RingOfIntegers K
    {v : HeightOneSpectrum R | ((6 * B : ℤ) : R) ∈ v.asIdeal}.Finite ∧
    Nat.card {v : HeightOneSpectrum R // ((6 * B : ℤ) : R) ∈ v.asIdeal} ≤
      2 * (6 * B.natAbs).primeFactors.card := by
  let R := NumberField.RingOfIntegers K
  have h6B_ne : ((6 * B : ℤ) : R) ≠ 0 := by
    intro h0
    have hK : ((6 * B : ℤ) : K) = 0 := by
      have := congrArg (algebraMap R K) h0
      simpa using this
    have : (6 * B : ℤ) = 0 := Int.cast_eq_zero.mp hK
    omega
  have hspan_ne : Ideal.span {((6 * B : ℤ) : R)} ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mp h6B_ne
  have hfin : {v : HeightOneSpectrum R | ((6 * B : ℤ) : R) ∈ v.asIdeal}.Finite := by
    refine (Ideal.finite_factors hspan_ne).subset fun v hv => ?_
    change v.asIdeal ∣ Ideal.span {((6 * B : ℤ) : R)}
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hv
  refine ⟨hfin, ?_⟩
  have hprime_over : ∀ p : ℕ, p.Prime →
      {v : HeightOneSpectrum R | (p : R) ∈ v.asIdeal}.Finite ∧
      Nat.card {v : HeightOneSpectrum R // (p : R) ∈ v.asIdeal} ≤ 2 := by
    intro p hp
    have hp_ne : (p : R) ≠ 0 := by
      intro h0
      have hK : (p : K) = 0 := by
        have := congrArg (algebraMap R K) h0
        simpa using this
      exact hp.ne_zero (Nat.cast_eq_zero.mp hK)
    have hpspan_ne : Ideal.span {(p : R)} ≠ 0 :=
      mt Ideal.span_singleton_eq_bot.mp hp_ne
    have hpfin : {v : HeightOneSpectrum R | (p : R) ∈ v.asIdeal}.Finite := by
      refine (Ideal.finite_factors hpspan_ne).subset fun v hv => ?_
      change v.asIdeal ∣ Ideal.span {(p : R)}
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hv
    refine ⟨hpfin, ?_⟩
    set S := hpfin.toFinset
    rw [natCard_subtype_eq_toFinset_card hpfin]
    have hprod_dvd : (∏ v ∈ S, v.asIdeal) ∣ Ideal.span {(p : R)} := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ hne
        exact Ideal.isCoprime_iff_sup_eq.mpr
          (v₁.isMaximal.coprime_of_ne v₂.isMaximal fun h => hne (HeightOneSpectrum.ext h))
      · intro v hv
        rw [Set.Finite.mem_toFinset] at hv
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
        exact hv
    have habs_p : Ideal.absNorm (Ideal.span {(p : R)}) = p ^ 2 := by
      rw [Ideal.absNorm_span_singleton]
      have hnorm : Algebra.norm ℤ (p : R) = (p : ℤ) ^ Module.finrank ℤ R := by
        simpa using Algebra.norm_algebraMap (R := ℤ) (S := R) (p : ℤ)
      rw [hnorm, NumberField.RingOfIntegers.rank, hdeg, Int.natAbs_pow, Int.natAbs_natCast]
    have habs_dvd : (∏ v ∈ S, Ideal.absNorm v.asIdeal) ∣ p ^ 2 := by
      rw [← map_prod, ← habs_p]
      exact map_dvd Ideal.absNorm hprod_dvd
    have hge_p : ∀ v ∈ S, p ≤ Ideal.absNorm v.asIdeal := by
      intro v hv
      rw [Set.Finite.mem_toFinset] at hv
      have hvdvd : Ideal.absNorm v.asIdeal ∣ p ^ 2 := by
        rw [← habs_p]
        have hle : Ideal.span {(p : R)} ≤ v.asIdeal := (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hv
        exact map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr hle)
      have hv_ne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
        intro h1
        exact v.isMaximal.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
      have hpdvd : p ∣ Ideal.absNorm v.asIdeal := by
        rcases (Nat.dvd_prime_pow hp).mp hvdvd with ⟨k, hk2, hkeq⟩
        rw [hkeq] at hv_ne1 ⊢
        have hkpos : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · simp at hv_ne1
          · exact hpos
        exact dvd_pow_self p (by omega)
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero (fun h0 => by
        rw [h0] at hvdvd; exact pow_ne_zero 2 hp.ne_zero (zero_dvd_iff.mp hvdvd))) hpdvd
    have hpow_le : p ^ S.card ≤ p ^ 2 := by
      calc p ^ S.card
          = ∏ _v ∈ S, p := by simp
        _ ≤ ∏ v ∈ S, Ideal.absNorm v.asIdeal := Finset.prod_le_prod' hge_p
        _ ≤ p ^ 2 := Nat.le_of_dvd (pow_pos hp.pos 2) habs_dvd
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le
  have hsub : hfin.toFinset ⊆
      (6 * B.natAbs).primeFactors.biUnion (fun p =>
        if hp : p.Prime then (hprime_over p hp).1.toFinset else ∅) := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv
    have habs_mem : ((6 * B.natAbs : ℕ) : R) ∈ v.asIdeal := by
      have h1 : ((6 * B : ℤ) : R) ∈ v.asIdeal := hv
      rcases Int.natAbs_eq (6 * B) with hpos | hneg
      · have heq : ((6 * B.natAbs : ℕ) : ℤ) = 6 * B := by
          have : (6 * B).natAbs = 6 * B.natAbs := by rw [Int.natAbs_mul]; rfl
          omega
        have heqR : ((6 * B.natAbs : ℕ) : R) = ((6 * B : ℤ) : R) := by
          rw [← Int.cast_natCast (R := R), heq]
        rw [heqR]
        exact h1
      · have heq : ((6 * B.natAbs : ℕ) : ℤ) = -(6 * B) := by
          have : (6 * B).natAbs = 6 * B.natAbs := by rw [Int.natAbs_mul]; rfl
          omega
        have heqR : ((6 * B.natAbs : ℕ) : R) = -((6 * B : ℤ) : R) := by
          rw [← Int.cast_natCast (R := R), heq, Int.cast_neg]
        rw [heqR]
        exact v.asIdeal.neg_mem h1
    have h6B_pos : 6 * B.natAbs ≠ 0 := by
      have := Int.natAbs_ne_zero.mpr hB; omega
    have hprod_mem : (∏ p ∈ (6 * B.natAbs).primeFactors, (p : R) ^ (6 * B.natAbs).factorization p) ∈ v.asIdeal := by
      have heq : ∏ p ∈ (6 * B.natAbs).primeFactors, p ^ (6 * B.natAbs).factorization p = 6 * B.natAbs :=
        (Nat.prod_primeFactors_pow_factorization h6B_pos).symm
      have heqR : (∏ p ∈ (6 * B.natAbs).primeFactors, (p : R) ^ (6 * B.natAbs).factorization p) =
          ((6 * B.natAbs : ℕ) : R) := by
        conv_rhs => rw [← heq]
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun p _ => (Nat.cast_pow p _).symm
      rw [heqR]
      exact habs_mem
    obtain ⟨p, hp_mem, hp_pow⟩ := (v.isPrime.prod_mem_iff).mp hprod_mem
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_in : (p : R) ∈ v.asIdeal := v.isPrime.mem_of_pow_mem _ hp_pow
    rw [Finset.mem_biUnion]
    refine ⟨p, hp_mem, ?_⟩
    rw [dif_pos hp_prime, Set.Finite.mem_toFinset]
    exact hp_in
  rw [natCard_subtype_eq_toFinset_card hfin]
  calc hfin.toFinset.card
      ≤ ((6 * B.natAbs).primeFactors.biUnion (fun p =>
          if hp : p.Prime then (hprime_over p hp).1.toFinset else ∅)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ (6 * B.natAbs).primeFactors,
          (if hp : p.Prime then (hprime_over p hp).1.toFinset else ∅).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ (6 * B.natAbs).primeFactors, 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        rw [dif_pos hp_prime, ← natCard_subtype_eq_toFinset_card (hprime_over p hp_prime).1]
        exact (hprime_over p hp_prime).2
    _ = 2 * (6 * B.natAbs).primeFactors.card := by simp [mul_comm]

private lemma card_unramOutside_mod_cubes_le (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (B : ℤ) (hB : B ≠ 0) :
    let R := NumberField.RingOfIntegers K
    let H_S : Subgroup Kˣ :=
      { carrier := {x : Kˣ | ∀ v : HeightOneSpectrum R,
          ((6 * B : ℤ) : R) ∉ v.asIdeal →
          (3 : ℤ) ∣ FractionalIdeal.count K v (toPrincipalIdeal R K x : FractionalIdeal R⁰ K)}
        one_mem' := fun v _ => by
          rw [map_one, Units.val_one, FractionalIdeal.count_one]
          exact dvd_zero 3
        mul_mem' := fun {x y} hx hy v hv => by
          rw [map_mul, Units.val_mul,
            FractionalIdeal.count_mul K v (toPrincipalIdeal R K x).ne_zero (toPrincipalIdeal R K y).ne_zero]
          exact dvd_add (hx v hv) (hy v hv)
        inv_mem' := fun {x} hx v hv => by
          rw [map_inv, Units.val_inv_eq_inv_val, FractionalIdeal.count_inv]
          exact dvd_neg.mpr (hx v hv) }
    let cubes : Subgroup H_S := (powMonoidHom 3 : Kˣ →* Kˣ).range.subgroupOf H_S
    Finite (H_S ⧸ cubes) ∧
    Nat.card (H_S ⧸ cubes) ≤
      27 * 3 ^ (2 * (6 * B.natAbs).primeFactors.card) *
        Nat.card {c : ClassGroup R // c ^ 3 = 1} := by
  let R := NumberField.RingOfIntegers K
  let H_S : Subgroup Kˣ :=
    { carrier := {x : Kˣ | ∀ v : HeightOneSpectrum R,
        ((6 * B : ℤ) : R) ∉ v.asIdeal →
        (3 : ℤ) ∣ FractionalIdeal.count K v (toPrincipalIdeal R K x : FractionalIdeal R⁰ K)}
      one_mem' := fun v _ => by
        rw [map_one, Units.val_one, FractionalIdeal.count_one]
        exact dvd_zero 3
      mul_mem' := fun {x y} hx hy v hv => by
        rw [map_mul, Units.val_mul,
          FractionalIdeal.count_mul K v (toPrincipalIdeal R K x).ne_zero (toPrincipalIdeal R K y).ne_zero]
        exact dvd_add (hx v hv) (hy v hv)
      inv_mem' := fun {x} hx v hv => by
        rw [map_inv, Units.val_inv_eq_inv_val, FractionalIdeal.count_inv]
        exact dvd_neg.mpr (hx v hv) }
  let cubes : Subgroup H_S := (powMonoidHom 3 : Kˣ →* Kˣ).range.subgroupOf H_S
  obtain ⟨hS_fin, hS_card⟩ := card_primes_over_le K hdeg B hB
  let S := {v : HeightOneSpectrum R // ((6 * B : ℤ) : R) ∈ v.asIdeal}
  have _ : Finite S := hS_fin.to_subtype
  let resS_raw : H_S →* Multiplicative (S → ZMod 3) :=
    { toFun := fun x => Multiplicative.ofAdd fun v =>
        (FractionalIdeal.count K v.1 (toPrincipalIdeal R K x.1 : FractionalIdeal R⁰ K) : ZMod 3)
      map_one' := by
        apply Multiplicative.toAdd.injective
        ext v
        simp [FractionalIdeal.count_one]
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        ext v
        simp only [Subgroup.coe_mul, map_mul, Units.val_mul, toAdd_mul, toAdd_ofAdd, Pi.add_apply,
          FractionalIdeal.count_mul K v.1 (toPrincipalIdeal R K x.1).ne_zero (toPrincipalIdeal R K y.1).ne_zero,
          Int.cast_add] }
  have hresS_cubes : cubes ≤ resS_raw.ker := by
    rintro x ⟨y, hy⟩
    rw [MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    ext v
    change (FractionalIdeal.count K v.1 (toPrincipalIdeal R K x.1 : FractionalIdeal R⁰ K) : ZMod 3) = 0
    have hx_eq : x.1 = y ^ 3 := hy.symm
    rw [hx_eq, map_pow, Units.val_pow_eq_pow_val, FractionalIdeal.count_pow]
    simp [show (3 : ZMod 3) = 0 by decide]
  let resS : (H_S ⧸ cubes) →* Multiplicative (S → ZMod 3) :=
    QuotientGroup.lift cubes resS_raw hresS_cubes
  have h3dvd_of_ker : ∀ (q : resS.ker) (v : HeightOneSpectrum R),
      (3 : ℤ) ∣ FractionalIdeal.count K v (toPrincipalIdeal R K (Quotient.out q.1 : H_S).1 : FractionalIdeal R⁰ K) := by
    intro q v
    by_cases hv : ((6 * B : ℤ) : R) ∈ v.asIdeal
    · have hq0 : resS q.1 = 1 := q.2
      rw [← Quotient.out_eq q.1] at hq0
      have hv0 : (FractionalIdeal.count K v (toPrincipalIdeal R K (Quotient.out q.1 : H_S).1 : FractionalIdeal R⁰ K) : ZMod 3) = 0 :=
        congrArg (fun z : Multiplicative (S → ZMod 3) => Multiplicative.toAdd z ⟨v, hv⟩) hq0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hv0
    · exact (Quotient.out q.1 : H_S).2 v hv
  let mkIdeal : resS.ker → (FractionalIdeal R⁰ K)ˣ := fun q =>
    let x : H_S := Quotient.out q.1
    let exps : HeightOneSpectrum R → ℤ := fun v =>
      FractionalIdeal.count K v (toPrincipalIdeal R K x.1 : FractionalIdeal R⁰ K) / 3
    have hfin : {v : HeightOneSpectrum R | exps v ≠ 0}.Finite := by
      have hf := FractionalIdeal.finite_factors (toPrincipalIdeal R K x.1 : FractionalIdeal R⁰ K)
      rw [Filter.eventually_cofinite] at hf
      exact hf.subset fun v hv h0 => hv (by dsimp only [exps]; rw [h0]; rfl)
    let Jval : FractionalIdeal R⁰ K :=
      ∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ exps v
    have hJ_ne : Jval ≠ 0 := by
      dsimp only [Jval]
      rw [finprod_eq_finsetProd_of_mulSupport_subset (s := hfin.toFinset)]
      · exact Finset.prod_ne_zero_iff.mpr fun v _ => zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot)
      · intro v hv
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        intro h0
        rw [Function.mem_mulSupport, h0, zpow_zero] at hv
        exact hv rfl
    Units.mk0 Jval hJ_ne
  have hmkIdeal_cube : ∀ q : resS.ker,
      (mkIdeal q) ^ 3 = toPrincipalIdeal R K (Quotient.out q.1 : H_S).1 := by
    intro q
    set x : H_S := Quotient.out q.1
    set exps : HeightOneSpectrum R → ℤ := fun v =>
      FractionalIdeal.count K v (toPrincipalIdeal R K x.1 : FractionalIdeal R⁰ K) / 3
    have hfin : {v : HeightOneSpectrum R | exps v ≠ 0}.Finite := by
      have hf := FractionalIdeal.finite_factors (toPrincipalIdeal R K x.1 : FractionalIdeal R⁰ K)
      rw [Filter.eventually_cofinite] at hf
      exact hf.subset fun v hv h0 => hv (by dsimp only [exps]; rw [h0]; rfl)
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    change (∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ exps v) ^ 3 =
      (toPrincipalIdeal R K x.1 : FractionalIdeal R⁰ K)
    rw [finprod_eq_finsetProd_of_mulSupport_subset (s := hfin.toFinset)]
    · rw [← Finset.prod_pow]
      have hpow :
          (∏ v ∈ hfin.toFinset, ((v.asIdeal : FractionalIdeal R⁰ K) ^ exps v) ^ 3) =
          ∏ v ∈ hfin.toFinset, (v.asIdeal : FractionalIdeal R⁰ K) ^
            FractionalIdeal.count K v (toPrincipalIdeal R K x.1 : FractionalIdeal R⁰ K) := by
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [← zpow_natCast, ← zpow_mul]
        congr 1
        dsimp only [exps]
        exact_mod_cast Int.ediv_mul_cancel (h3dvd_of_ker q v)
      rw [hpow, ← finprod_eq_finsetProd_of_mulSupport_subset (s := hfin.toFinset)]
      · exact FractionalIdeal.finprod_heightOneSpectrum_factorization' K (toPrincipalIdeal R K x.1).ne_zero
      · intro v hv
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        intro h0
        have hc0 : FractionalIdeal.count K v (toPrincipalIdeal R K x.1 : FractionalIdeal R⁰ K) = 0 := by
          have := Int.ediv_mul_cancel (h3dvd_of_ker q v)
          dsimp only [exps] at h0
          rw [h0, zero_mul] at this
          exact this.symm
        rw [Function.mem_mulSupport, hc0, zpow_zero] at hv
        exact hv rfl
    · intro v hv
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      intro h0
      rw [Function.mem_mulSupport, h0, zpow_zero] at hv
      exact hv rfl
  let mkCl3 : resS.ker → {c : ClassGroup R // c ^ 3 = 1} := fun q =>
    ⟨ClassGroup.mk K (mkIdeal q), by
      rw [← map_pow, hmkIdeal_cube q, ClassGroup.mk_eq_one_iff]
      exact ⟨((Quotient.out q.1 : H_S).1 : K), by
        rw [coe_toPrincipalIdeal, FractionalIdeal.coe_spanSingleton]⟩⟩
  obtain ⟨hU_fin, hU_card⟩ := card_units_mod_cubes_le K hdeg
  let MU : Subgroup Rˣ := (powMonoidHom 3 : Rˣ →* Rˣ).range
  have hfiber : ∀ c : {c : ClassGroup R // c ^ 3 = 1},
      Finite {q : resS.ker // mkCl3 q = c} ∧ Nat.card {q : resS.ker // mkCl3 q = c} ≤ 27 := by
    intro c
    by_cases hne : Nonempty {q : resS.ker // mkCl3 q = c}
    · rcases hne with ⟨⟨q₀, hq₀⟩⟩
      have hex_u : ∀ q : {q : resS.ker // mkCl3 q = c},
          ∃ u : Rˣ, q.1.1 * q₀.1⁻¹ = QuotientGroup.mk ⟨Units.map (algebraMap R K).toMonoidHom u, by
            intro v _
            have hu_eq : toPrincipalIdeal R K (Units.map (algebraMap R K).toMonoidHom u) = 1 := by
              apply Units.ext
              rw [coe_toPrincipalIdeal, Units.val_one]
              exact (spanSingleton_eq_one_iff_unit _).mpr ⟨u, rfl⟩
            rw [hu_eq, Units.val_one, FractionalIdeal.count_one]
            exact dvd_zero 3⟩ := by
        rintro ⟨q, hqc⟩
        set x : H_S := Quotient.out q.1
        set x₀ : H_S := Quotient.out q₀.1
        have hcl_eq : ClassGroup.mk K (mkIdeal q) = ClassGroup.mk K (mkIdeal q₀) :=
          congrArg (fun z : {c : ClassGroup R // c ^ 3 = 1} => z.1) (hqc.trans hq₀.symm)
        have hcl_one : ClassGroup.mk K (mkIdeal q * (mkIdeal q₀)⁻¹) = 1 := by
          rw [map_mul, map_inv, hcl_eq, mul_inv_cancel]
        obtain ⟨y₀, hy₀⟩ := (ClassGroup.mk_eq_one_iff (K := K)).mp hcl_one
        have hy₀_ne : y₀ ≠ 0 := by
          intro h0
          rw [h0, Submodule.span_singleton_eq_bot.mpr rfl] at hy₀
          have hbot : (mkIdeal q * (mkIdeal q₀)⁻¹ : FractionalIdeal R⁰ K) = 0 :=
            FractionalIdeal.coeToSubmodule_injective (by simpa using hy₀)
          exact (mkIdeal q * (mkIdeal q₀)⁻¹).ne_zero hbot
        let y : Kˣ := Units.mk0 y₀ hy₀_ne
        have hy : toPrincipalIdeal R K y = mkIdeal q * (mkIdeal q₀)⁻¹ := by
          apply Units.ext
          apply FractionalIdeal.coeToSubmodule_injective
          rw [coe_toPrincipalIdeal]
          dsimp only
          rw [FractionalIdeal.coe_spanSingleton]
          exact hy₀.symm
        have hJ_eq : toPrincipalIdeal R K (x.1 * x₀.1⁻¹) = toPrincipalIdeal R K (y ^ 3) := by
          rw [map_pow, hy, mul_pow, inv_pow, hmkIdeal_cube q, hmkIdeal_cube q₀, map_mul, map_inv]
        have hunit_ideal : toPrincipalIdeal R K (x.1 * x₀.1⁻¹ * (y ^ 3)⁻¹) = 1 := by
          rw [map_mul, map_inv, hJ_eq, mul_inv_cancel]
        have hspan1 : spanSingleton R⁰ ((x.1 * x₀.1⁻¹ * (y ^ 3)⁻¹ : Kˣ) : K) = 1 := by
          have := congrArg Units.val hunit_ideal
          simpa [coe_toPrincipalIdeal] using this
        obtain ⟨u, hu⟩ := (spanSingleton_eq_one_iff_unit _).mp hspan1
        refine ⟨u, ?_⟩
        have hq_out : q.1 = QuotientGroup.mk x := (Quotient.out_eq q.1).symm
        have hq₀_out : q₀.1 = QuotientGroup.mk x₀ := (Quotient.out_eq q₀.1).symm
        rw [hq_out, hq₀_out, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        refine ⟨y⁻¹, ?_⟩
        change y⁻¹ ^ 3 = (x.1 * x₀.1⁻¹)⁻¹ * Units.map (algebraMap R K).toMonoidHom u
        apply Units.ext
        have huK : (u : K) = (x.1 * x₀.1⁻¹ * (y ^ 3)⁻¹ : Kˣ) := hu
        simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map,
          inv_pow, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
        rw [huK]
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
        field_simp [x.1.ne_zero, x₀.1.ne_zero, y.ne_zero]
      choose u hu using hex_u
      let g : {q : resS.ker // mkCl3 q = c} → (Rˣ ⧸ MU) := fun q => QuotientGroup.mk (u q)
      have hg_inj : Function.Injective g := by
        intro q₁ q₂ hEq
        have hdiff : (u q₁)⁻¹ * u q₂ ∈ MU := QuotientGroup.eq.mp hEq
        rcases hdiff with ⟨w, hw⟩
        have hq_eq : q₁.1.1 = q₂.1.1 := by
          have h1 := hu q₁
          have h2 := hu q₂
          have h : q₁.1.1 * q₀.1⁻¹ = q₂.1.1 * q₀.1⁻¹ := by
            rw [h1, h2, QuotientGroup.eq]
            refine ⟨Units.map (algebraMap R K).toMonoidHom w, ?_⟩
            change (Units.map (algebraMap R K).toMonoidHom w) ^ 3 =
              (Units.map (algebraMap R K).toMonoidHom (u q₁))⁻¹ *
                Units.map (algebraMap R K).toMonoidHom (u q₂)
            have hw' : w ^ 3 = (u q₁)⁻¹ * u q₂ := hw
            rw [← map_pow, ← map_inv, ← map_mul, hw']
          calc q₁.1.1 = (q₁.1.1 * q₀.1⁻¹) * q₀.1 := by simp
            _ = (q₂.1.1 * q₀.1⁻¹) * q₀.1 := by rw [h]
            _ = q₂.1.1 := by simp
        exact Subtype.ext (Subtype.ext hq_eq)
      exact ⟨Finite.of_injective g hg_inj, (Nat.card_le_card_of_injective g hg_inj).trans hU_card⟩
    · rw [not_nonempty_iff] at hne
      exact ⟨inferInstance, by simp⟩
  have hCl3_fin : Finite {c : ClassGroup R // c ^ 3 = 1} := inferInstance
  let _ : Fintype {c : ClassGroup R // c ^ 3 = 1} := Fintype.ofFinite _
  have hfib_fin : ∀ c : {c : ClassGroup R // c ^ 3 = 1}, Finite {q : resS.ker // mkCl3 q = c} :=
    fun c => (hfiber c).1
  have hker_fin : Finite resS.ker :=
    Finite.of_equiv _ (Equiv.sigmaFiberEquiv mkCl3)
  have hker_card : Nat.card resS.ker ≤ 27 * Nat.card {c : ClassGroup R // c ^ 3 = 1} := by
    let _ : Fintype resS.ker := Fintype.ofFinite _
    let _ : ∀ c, Fintype {q : resS.ker // mkCl3 q = c} := fun c => Fintype.ofFinite _
    have hsigma : Nat.card resS.ker = ∑ c : {c : ClassGroup R // c ^ 3 = 1},
        Nat.card {q : resS.ker // mkCl3 q = c} := by
      rw [← Nat.card_congr (Equiv.sigmaFiberEquiv mkCl3), Nat.card_eq_fintype_card, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun c _ => (Nat.card_eq_fintype_card).symm
    rw [hsigma]
    calc (∑ c : {c : ClassGroup R // c ^ 3 = 1}, Nat.card {q : resS.ker // mkCl3 q = c})
        ≤ ∑ _c : {c : ClassGroup R // c ^ 3 = 1}, 27 := Finset.sum_le_sum fun c _ => (hfiber c).2
      _ = 27 * Fintype.card {c : ClassGroup R // c ^ 3 = 1} := by simp [mul_comm]
      _ = 27 * Nat.card {c : ClassGroup R // c ^ 3 = 1} := by rw [Nat.card_eq_fintype_card]
  have hrange_fin : Finite resS.range := inferInstance
  have hQ_fin : Finite (H_S ⧸ cubes) := by
    have hq_fin : Finite ((H_S ⧸ cubes) ⧸ resS.ker) :=
      Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange resS).toEquiv.symm
    have heq := Subgroup.card_eq_card_quotient_mul_card_subgroup resS.ker
    have hpos : 0 < Nat.card (H_S ⧸ cubes) := by
      rw [heq]
      exact Nat.mul_pos Nat.card_pos Nat.card_pos
    exact Nat.finite_of_card_ne_zero hpos.ne'
  refine ⟨hQ_fin, ?_⟩
  have hcard_prod : Nat.card (H_S ⧸ cubes) = Nat.card resS.range * Nat.card resS.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup resS.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange resS).toEquiv]
  have hrange_le : Nat.card resS.range ≤ 3 ^ (2 * (6 * B.natAbs).primeFactors.card) := by
    let _ : Fintype S := Fintype.ofFinite S
    calc Nat.card resS.range
        ≤ Nat.card (Multiplicative (S → ZMod 3)) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = Nat.card (S → ZMod 3) := Nat.card_congr Multiplicative.toAdd
      _ = 3 ^ Nat.card S := by
          rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Nat.card_eq_fintype_card]
      _ ≤ 3 ^ (2 * (6 * B.natAbs).primeFactors.card) :=
          Nat.pow_le_pow_right (by decide) hS_card
  rw [hcard_prod]
  calc Nat.card resS.range * Nat.card resS.ker
      ≤ 3 ^ (2 * (6 * B.natAbs).primeFactors.card) *
          (27 * Nat.card {c : ClassGroup R // c ^ 3 = 1}) :=
        Nat.mul_le_mul hrange_le hker_card
    _ = 27 * 3 ^ (2 * (6 * B.natAbs).primeFactors.card) *
          Nat.card {c : ClassGroup R // c ^ 3 = 1} := by ring

private lemma exists_cube_nat_of_dvd_padicValNat {n : ℕ} (hn : n ≠ 0)
    (h3 : ∀ p : ℕ, p.Prime → 3 ∣ padicValNat p n) : ∃ m : ℕ, m ^ 3 = n := by
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 3), ?_⟩
  rw [← Finset.prod_pow]
  have hcomb :
      (∏ p ∈ n.primeFactors, (p ^ (n.factorization p / 3)) ^ 3) =
      ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_mul]
    congr 1
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have _ : Fact p.Prime := ⟨hp_prime⟩
    have hfac : n.factorization p = padicValNat p n :=
      Nat.factorization_def n hp_prime
    rw [hfac]
    exact Nat.div_mul_cancel (h3 p hp_prime)
  rw [hcomb]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

private lemma card_rat_unramOutside_mod_cubes_le (B : ℤ) (hB : B ≠ 0) :
    let H_Q : Subgroup ℚˣ :=
      { carrier := {x : ℚˣ | ∀ p : ℕ, p.Prime → ¬ p ∣ 6 * B.natAbs → (3 : ℤ) ∣ padicValRat p (x : ℚ)}
        one_mem' := fun p _ _ => by simp
        mul_mem' := fun {x y} hx hy p hp hnd => by
          have _ : Fact p.Prime := ⟨hp⟩
          rw [Units.val_mul, padicValRat.mul x.ne_zero y.ne_zero]
          exact dvd_add (hx p hp hnd) (hy p hp hnd)
        inv_mem' := fun {x} hx p hp hnd => by
          have _ : Fact p.Prime := ⟨hp⟩
          rw [Units.val_inv_eq_inv_val, padicValRat.inv]
          exact dvd_neg.mpr (hx p hp hnd) }
    let cubes : Subgroup H_Q := (powMonoidHom 3 : ℚˣ →* ℚˣ).range.subgroupOf H_Q
    Finite (H_Q ⧸ cubes) ∧
    Nat.card (H_Q ⧸ cubes) ≤ 3 ^ (6 * B.natAbs).primeFactors.card := by
  let H_Q : Subgroup ℚˣ :=
    { carrier := {x : ℚˣ | ∀ p : ℕ, p.Prime → ¬ p ∣ 6 * B.natAbs → (3 : ℤ) ∣ padicValRat p (x : ℚ)}
      one_mem' := fun p _ _ => by simp
      mul_mem' := fun {x y} hx hy p hp hnd => by
        have _ : Fact p.Prime := ⟨hp⟩
        rw [Units.val_mul, padicValRat.mul x.ne_zero y.ne_zero]
        exact dvd_add (hx p hp hnd) (hy p hp hnd)
      inv_mem' := fun {x} hx p hp hnd => by
        have _ : Fact p.Prime := ⟨hp⟩
        rw [Units.val_inv_eq_inv_val, padicValRat.inv]
        exact dvd_neg.mpr (hx p hp hnd) }
  let cubes : Subgroup H_Q := (powMonoidHom 3 : ℚˣ →* ℚˣ).range.subgroupOf H_Q
  let S := (6 * B.natAbs).primeFactors
  let φ_raw : H_Q →* Multiplicative (S → ZMod 3) :=
    { toFun := fun x => Multiplicative.ofAdd fun p => (padicValRat p.1 (x.1 : ℚ) : ZMod 3)
      map_one' := by apply Multiplicative.toAdd.injective; ext p; simp
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        ext p
        have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
        have _ : Fact p.1.Prime := ⟨hp⟩
        simp [padicValRat.mul x.1.ne_zero y.1.ne_zero] }
  have hcubes : cubes ≤ φ_raw.ker := by
    rintro x ⟨y, hy⟩
    rw [MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    ext p
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have _ : Fact p.1.Prime := ⟨hp⟩
    have hx : x.1 = y ^ 3 := hy.symm
    change (padicValRat p.1 (x.1 : ℚ) : ZMod 3) = 0
    rw [hx, Units.val_pow_eq_pow_val, padicValRat.pow (q := (y : ℚ))]
    simp [show (3 : ZMod 3) = 0 by decide]
  let φ : (H_Q ⧸ cubes) →* Multiplicative (S → ZMod 3) := QuotientGroup.lift cubes φ_raw hcubes
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [QuotientGroup.eq_one_iff]
    have hall : ∀ p : ℕ, p.Prime → (3 : ℤ) ∣ padicValRat p (x.1 : ℚ) := by
      intro p hp
      by_cases hd : p ∣ 6 * B.natAbs
      · have h6B : 6 * B.natAbs ≠ 0 := by have := Int.natAbs_ne_zero.mpr hB; omega
        have hpS : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp, hd, h6B⟩
        have h0 : (padicValRat p (x.1 : ℚ) : ZMod 3) = 0 :=
          congrArg (fun z : Multiplicative (S → ZMod 3) => Multiplicative.toAdd z ⟨p, hpS⟩) hq
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
      · exact x.2 p hp hd
    set r : ℚ := (x.1 : ℚ)
    have hr_ne : r ≠ 0 := x.1.ne_zero
    have hnum_ne : r.num.natAbs ≠ 0 := by
      intro h0; exact hr_ne (Rat.num_eq_zero.mp (Int.natAbs_eq_zero.mp h0))
    have hden_ne : r.den ≠ 0 := r.den_ne_zero
    have h3num : ∀ p : ℕ, p.Prime → 3 ∣ padicValNat p r.num.natAbs := by
      intro p hp
      have _ : Fact p.Prime := ⟨hp⟩
      have hval := hall p hp
      rw [← r.num_div_den, padicValRat.div (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hr_ne))
        (Nat.cast_ne_zero.mpr hden_ne), padicValRat.of_int, padicValRat.of_nat] at hval
      by_cases hd : p ∣ r.num.natAbs
      · have hnd : ¬ p ∣ r.den := fun hdd =>
          hp.not_dvd_one (r.reduced.gcd_eq_one ▸ Nat.dvd_gcd hd hdd)
        rw [padicValNat.eq_zero_of_not_dvd hnd, Nat.cast_zero, sub_zero] at hval
        change (3 : ℤ) ∣ (padicValNat p r.num.natAbs : ℤ) at hval
        exact Int.ofNat_dvd.mp hval
      · rw [padicValNat.eq_zero_of_not_dvd hd]; exact dvd_zero 3
    have h3den : ∀ p : ℕ, p.Prime → 3 ∣ padicValNat p r.den := by
      intro p hp
      have _ : Fact p.Prime := ⟨hp⟩
      have hval := hall p hp
      rw [← r.num_div_den, padicValRat.div (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hr_ne))
        (Nat.cast_ne_zero.mpr hden_ne), padicValRat.of_int, padicValRat.of_nat] at hval
      by_cases hd : p ∣ r.den
      · have hnd : ¬ p ∣ r.num.natAbs := fun hdn =>
          hp.not_dvd_one (r.reduced.gcd_eq_one ▸ Nat.dvd_gcd hdn hd)
        have hnum0 : padicValInt p r.num = 0 := by
          change padicValNat p r.num.natAbs = 0
          exact padicValNat.eq_zero_of_not_dvd hnd
        rw [hnum0, Nat.cast_zero, zero_sub, dvd_neg] at hval
        exact Int.ofNat_dvd.mp hval
      · rw [padicValNat.eq_zero_of_not_dvd hd]; exact dvd_zero 3
    obtain ⟨a, ha⟩ := exists_cube_nat_of_dvd_padicValNat hnum_ne h3num
    obtain ⟨b, hb⟩ := exists_cube_nat_of_dvd_padicValNat hden_ne h3den
    have ha_ne : a ≠ 0 := fun h0 => hnum_ne (by rw [← ha, h0]; decide)
    have hb_ne : b ≠ 0 := fun h0 => hden_ne (by rw [← hb, h0]; decide)
    let y0 : ℚ := (Int.sign r.num : ℚ) * (a : ℚ) / (b : ℚ)
    have hsign_ne : (Int.sign r.num : ℚ) ≠ 0 := by
      have hrnum : r.num ≠ 0 := Rat.num_ne_zero.mpr hr_ne
      rcases lt_trichotomy r.num 0 with hlt | h0 | hgt
      · rw [Int.sign_eq_neg_one_of_neg hlt]; norm_num
      · exact absurd h0 hrnum
      · rw [Int.sign_eq_one_of_pos hgt]; norm_num
    have hy0_ne : y0 ≠ 0 := div_ne_zero (mul_ne_zero hsign_ne (Nat.cast_ne_zero.mpr ha_ne))
      (Nat.cast_ne_zero.mpr hb_ne)
    refine ⟨Units.mk0 y0 hy0_ne, ?_⟩
    apply Units.ext
    change y0 ^ 3 = r
    dsimp only [y0]
    have hsign3 : (Int.sign r.num : ℚ) ^ 3 = (Int.sign r.num : ℚ) := by
      have hrnum : r.num ≠ 0 := Rat.num_ne_zero.mpr hr_ne
      rcases lt_trichotomy r.num 0 with hlt | h0 | hgt
      · rw [Int.sign_eq_neg_one_of_neg hlt]; norm_num
      · exact absurd h0 hrnum
      · rw [Int.sign_eq_one_of_pos hgt]; norm_num
    have ha3 : (a : ℚ) ^ 3 = (r.num.natAbs : ℚ) := by exact_mod_cast ha
    have hb3 : (b : ℚ) ^ 3 = (r.den : ℚ) := by exact_mod_cast hb
    rw [div_pow, mul_pow, hsign3, ha3, hb3]
    have hnum_eq : (Int.sign r.num : ℚ) * (r.num.natAbs : ℚ) = (r.num : ℚ) := by
      rw [← Int.cast_natCast, ← Int.cast_mul, Int.sign_mul_natAbs]
    rw [hnum_eq]
    exact r.num_div_den
  refine ⟨Finite.of_injective φ hinj, ?_⟩
  calc Nat.card (H_Q ⧸ cubes)
      ≤ Nat.card (Multiplicative (S → ZMod 3)) := Nat.card_le_card_of_injective φ hinj
    _ = Nat.card (S → ZMod 3) := Nat.card_congr Multiplicative.toAdd
    _ = 3 ^ S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_coe]


private lemma adjoinRoot_quad_finrank (d : ℤ) :
    Module.finrank ℚ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) = 2 := by
  have hmon : (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)).Monic :=
    Polynomial.monic_X_pow_sub_C (d : ℚ) (by decide : 2 ≠ 0)
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)).natDegree = 2 := by
    compute_degree!
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux' hmon), Fintype.card_fin, hdeg]

private lemma three_pow_finrank_le_card_quot (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
    3 ^ Module.finrank ℤ G ≤
      Nat.card (G ⧸ LinearMap.range ((3 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)) := by
  let N : Submodule ℤ G := LinearMap.range ((3 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)
  have _ : Finite (G ⧸ N) := finite_quot_three_of_finite G
  let T : Submodule ℤ G := Submodule.torsion ℤ G
  let F := G ⧸ T
  have _ : Module.Finite ℤ F := inferInstance
  have _ : Module.IsTorsionFree ℤ F := Submodule.QuotientTorsion.instIsTorsionFree
  have _ : Module.Free ℤ F := Module.free_of_finite_type_torsion_free'
  let r : ℕ := Module.finrank ℤ F
  have hr : r = Module.finrank ℤ G := finrank_quotient_eq_of_le_torsion le_rfl
  let b : Module.Basis (Fin r) ℤ F := Module.finBasis ℤ F
  let φ : G →ₗ[ℤ] (Fin r → ZMod 3) :=
    { toFun := fun g i => (b.equivFun (T.mkQ g) i : ZMod 3)
      map_add' := fun g₁ g₂ => by ext i; simp
      map_smul' := fun c g => by ext i; simp [zsmul_eq_mul] }
  have h3z : (3 : ZMod 3) = 0 := by decide
  have hker : N ≤ LinearMap.ker φ := by
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker]
    ext i
    change (φ ((3 : ℤ) • g)) i = 0
    rw [φ.map_smul]
    simp [zsmul_eq_mul, h3z]
  let ψ : (G ⧸ N) →ₗ[ℤ] (Fin r → ZMod 3) := N.liftQ φ hker
  have hsurj : Function.Surjective ψ := by
    intro v
    obtain ⟨g, hg⟩ := T.mkQ_surjective (b.equivFun.symm (fun i => ((v i).val : ℤ)))
    refine ⟨N.mkQ g, ?_⟩
    change φ g = v
    ext i
    change (b.equivFun (T.mkQ g) i : ZMod 3) = v i
    rw [hg, b.equivFun.apply_symm_apply]
    exact ZMod.natCast_zmod_val (v i)
  calc 3 ^ Module.finrank ℤ G
      = 3 ^ r := by rw [hr]
    _ = Nat.card (Fin r → ZMod 3) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    _ ≤ Nat.card (G ⧸ N) := Nat.card_le_card_of_surjective ψ hsurj

private lemma card_quot_three_le_mul_of_isogeny {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (φhat : B →+ A) (hcomp : ∀ a, φhat (φ a) = (3 : ℤ) • a)
    (_h1 : Finite (A ⧸ φhat.range)) (_h2 : Finite (B ⧸ φ.range)) :
    Nat.card (A ⧸ LinearMap.range ((3 : ℤ) • LinearMap.id : A →ₗ[ℤ] A)) ≤
      Nat.card (A ⧸ φhat.range) * Nat.card (B ⧸ φ.range) := by
  let N : AddSubgroup A := (LinearMap.range ((3 : ℤ) • LinearMap.id : A →ₗ[ℤ] A)).toAddSubgroup
  have hle : N ≤ φhat.range := by
    rintro _ ⟨a, rfl⟩
    exact ⟨φ a, hcomp a⟩
  let π : (A ⧸ N) →+ (A ⧸ φhat.range) := QuotientAddGroup.map N φhat.range (AddMonoidHom.id A) hle
  have hπ_surj : Function.Surjective π := by
    intro y
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨QuotientAddGroup.mk a, rfl⟩
  let ψ_raw : B →+ π.ker :=
    { toFun := fun b => ⟨QuotientAddGroup.mk (φhat b), by
        rw [AddMonoidHom.mem_ker]
        change QuotientAddGroup.mk (φhat b) = (0 : A ⧸ φhat.range)
        rw [QuotientAddGroup.eq_zero_iff]
        exact ⟨b, rfl⟩⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun b₁ b₂ => by apply Subtype.ext; simp }
  have hψ_ker : φ.range ≤ ψ_raw.ker := by
    rintro _ ⟨a, rfl⟩
    rw [AddMonoidHom.mem_ker]
    apply Subtype.ext
    change QuotientAddGroup.mk (φhat (φ a)) = (0 : A ⧸ N)
    rw [QuotientAddGroup.eq_zero_iff, hcomp a]
    exact ⟨a, rfl⟩
  let ψ : (B ⧸ φ.range) →+ π.ker := QuotientAddGroup.lift φ.range ψ_raw hψ_ker
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [AddMonoidHom.mem_ker] at hx
    change QuotientAddGroup.mk a = (0 : A ⧸ φhat.range) at hx
    rw [QuotientAddGroup.eq_zero_iff] at hx
    obtain ⟨b, hb⟩ := hx
    refine ⟨QuotientAddGroup.mk b, ?_⟩
    apply Subtype.ext
    change QuotientAddGroup.mk (φhat b) = QuotientAddGroup.mk a
    rw [hb]
  have hker_fin : Finite π.ker := Finite.of_surjective ψ hψ_surj
  have hker_le : Nat.card π.ker ≤ Nat.card (B ⧸ φ.range) :=
    Nat.card_le_card_of_surjective ψ hψ_surj
  have hquot_eq : Nat.card ((A ⧸ N) ⧸ π.ker) = Nat.card (A ⧸ φhat.range) := by
    let e := (QuotientAddGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv
    exact Nat.card_congr e
  have hcard_eq : Nat.card (A ⧸ N) = Nat.card ((A ⧸ N) ⧸ π.ker) * Nat.card π.ker :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker
  have hN_equiv : (A ⧸ LinearMap.range ((3 : ℤ) • LinearMap.id : A →ₗ[ℤ] A)) ≃ (A ⧸ N) :=
    Equiv.refl _
  rw [Nat.card_congr hN_equiv, hcard_eq, hquot_eq]
  exact Nat.mul_le_mul_left _ hker_le

private lemma card_of_inj_unramQuad {Q : Type*} (d B : ℤ) (hB : B ≠ 0)
    (hIrr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))
    (f : Q → (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))ˣ ⧸
      (powMonoidHom 3 : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))ˣ →*
        (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))ˣ).range)
    (hf_inj : Function.Injective f)
    (hf_unram : ∀ q : Q,
      have _ : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨hIrr⟩
      let K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
      let R := NumberField.RingOfIntegers K
      ∃ x : Kˣ, f q = QuotientGroup.mk x ∧
        ∀ v : HeightOneSpectrum R, ((6 * B : ℤ) : R) ∉ v.asIdeal →
          (3 : ℤ) ∣ FractionalIdeal.count K v (toPrincipalIdeal R K x : FractionalIdeal R⁰ K)) :
    have _ : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨hIrr⟩
    let K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
    let R := NumberField.RingOfIntegers K
    Finite Q ∧
    Nat.card Q ≤ 27 * 3 ^ (2 * (6 * B.natAbs).primeFactors.card) *
      Nat.card {c : ClassGroup R // c ^ 3 = 1} := by
  have _ : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨hIrr⟩
  let K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))
  let R := NumberField.RingOfIntegers K
  have hdeg : Module.finrank ℚ K = 2 := adjoinRoot_quad_finrank d
  obtain ⟨hH_fin, hH_card⟩ := card_unramOutside_mod_cubes_le K hdeg B hB
  let H_S : Subgroup Kˣ :=
    { carrier := {x : Kˣ | ∀ v : HeightOneSpectrum R,
        ((6 * B : ℤ) : R) ∉ v.asIdeal →
        (3 : ℤ) ∣ FractionalIdeal.count K v (toPrincipalIdeal R K x : FractionalIdeal R⁰ K)}
      one_mem' := fun v _ => by
        rw [map_one, Units.val_one, FractionalIdeal.count_one]; exact dvd_zero 3
      mul_mem' := fun {x y} hx hy v hv => by
        rw [map_mul, Units.val_mul,
          FractionalIdeal.count_mul K v (toPrincipalIdeal R K x).ne_zero (toPrincipalIdeal R K y).ne_zero]
        exact dvd_add (hx v hv) (hy v hv)
      inv_mem' := fun {x} hx v hv => by
        rw [map_inv, Units.val_inv_eq_inv_val, FractionalIdeal.count_inv]
        exact dvd_neg.mpr (hx v hv) }
  let cubes : Subgroup H_S := (powMonoidHom 3 : Kˣ →* Kˣ).range.subgroupOf H_S
  choose x hx_eq hx_mem using hf_unram
  let g : Q → (H_S ⧸ cubes) := fun q => QuotientGroup.mk ⟨x q, hx_mem q⟩
  have hg_inj : Function.Injective g := by
    intro q₁ q₂ hEq
    apply hf_inj
    rw [hx_eq q₁, hx_eq q₂, QuotientGroup.eq]
    have hdiff := QuotientGroup.eq.mp hEq
    exact hdiff
  exact ⟨Finite.of_injective g hg_inj, (Nat.card_le_card_of_injective g hg_inj).trans hH_card⟩

private lemma card_of_inj_unramRat {Q : Type*} (B : ℤ) (hB : B ≠ 0)
    (f : Q → ℚˣ ⧸ (powMonoidHom 3 : ℚˣ →* ℚˣ).range)
    (hf_inj : Function.Injective f)
    (hf_unram : ∀ q : Q, ∃ x : ℚˣ, f q = QuotientGroup.mk x ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ 6 * B.natAbs → (3 : ℤ) ∣ padicValRat p (x : ℚ)) :
    Finite Q ∧ Nat.card Q ≤ 3 ^ (6 * B.natAbs).primeFactors.card := by
  obtain ⟨hH_fin, hH_card⟩ := card_rat_unramOutside_mod_cubes_le B hB
  let H_Q : Subgroup ℚˣ :=
    { carrier := {x : ℚˣ | ∀ p : ℕ, p.Prime → ¬ p ∣ 6 * B.natAbs → (3 : ℤ) ∣ padicValRat p (x : ℚ)}
      one_mem' := fun p _ _ => by simp
      mul_mem' := fun {x y} hx hy p hp hnd => by
        have _ : Fact p.Prime := ⟨hp⟩
        rw [Units.val_mul, padicValRat.mul x.ne_zero y.ne_zero]
        exact dvd_add (hx p hp hnd) (hy p hp hnd)
      inv_mem' := fun {x} hx p hp hnd => by
        have _ : Fact p.Prime := ⟨hp⟩
        rw [Units.val_inv_eq_inv_val, padicValRat.inv]
        exact dvd_neg.mpr (hx p hp hnd) }
  let cubes : Subgroup H_Q := (powMonoidHom 3 : ℚˣ →* ℚˣ).range.subgroupOf H_Q
  choose x hx_eq hx_mem using hf_unram
  let g : Q → (H_Q ⧸ cubes) := fun q => QuotientGroup.mk ⟨x q, hx_mem q⟩
  have hg_inj : Function.Injective g := by
    intro q₁ q₂ hEq
    apply hf_inj
    rw [hx_eq q₁, hx_eq q₂, QuotientGroup.eq]
    have hdiff := QuotientGroup.eq.mp hEq
    exact hdiff
  exact ⟨Finite.of_injective g hg_inj, (Nat.card_le_card_of_injective g hg_inj).trans hH_card⟩

/-- Mordell-Weil finite generation on the j = 0 CM family E : y^2 = x^3 + B (E.A = 0). -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve, E.A = 0 → Module.Finite ℤ E.toWeierstrass.Point

/-- Explicit 3-isogeny descent injection on y^2 = x^3 + B: for every nonzero B = d_1 * m_1^2
with -3 * B = d_2 * m_2^2 (d_1, d_2 squarefree), there exist 3-isogenies phi : E_B ->+ E_{-27B}
and phiHat : E_{-27B} ->+ E_B with phiHat (phi P) = 3 * P, together with injections of
E_B(Q)/phiHat(E_{-27B}(Q)) and E_{-27B}(Q)/phi(E_B(Q)) into the respective 3-Selmer quotients
unramified outside 6*B. -/
def H2 : Prop :=
  ∀ (B d₁ d₂ : ℤ) (m₁ m₂ : ℕ), B ≠ 0 → Squarefree d₁ → Squarefree d₂ →
    B = d₁ * (m₁ : ℤ) ^ 2 → -3 * B = d₂ * (m₂ : ℤ) ^ 2 →
    let W₁ : WeierstrassCurve.Affine ℚ := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := (B : ℚ) }
    let W₂ : WeierstrassCurve.Affine ℚ := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := ((-27 * B : ℤ) : ℚ) }
    let Sel (Q : Type) (d : ℤ) : Prop :=
      (∀ h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)),
        letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨h⟩
        ∃ f : Q → (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))ˣ ⧸
            (powMonoidHom 3 : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))ˣ →*
              (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))ˣ).range,
          Function.Injective f ∧
          ∀ q, ∃ x : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))ˣ,
            f q = QuotientGroup.mk x ∧
            ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))),
              ((6 * B : ℤ) : NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) ∉ v.asIdeal →
              (3 : ℤ) ∣ FractionalIdeal.count (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) v
                (toPrincipalIdeal (NumberField.RingOfIntegers (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))))
                  (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) x).1) ∧
      (¬ Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) →
        ∃ f : Q → ℚˣ ⧸ (powMonoidHom 3 : ℚˣ →* ℚˣ).range, Function.Injective f ∧
          ∀ q, ∃ x : ℚˣ, f q = QuotientGroup.mk x ∧
            ∀ p : ℕ, p.Prime → ¬ p ∣ 6 * B.natAbs → (3 : ℤ) ∣ padicValRat p (x : ℚ))
    ∃ (φ : W₁.Point →+ W₂.Point) (φhat : W₂.Point →+ W₁.Point),
      (∀ P, φhat (φ P) = (3 : ℤ) • P) ∧ Sel (W₁.Point ⧸ φhat.range) d₁ ∧ Sel (W₂.Point ⧸ φ.range) d₂

theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1.H2 := by
  intro hmw hdesc
  refine ⟨729, 4, fun E hA => ⟨hmw E hA, fun d₁ d₂ m₁ m₂ hd₁ hd₂ hB₁ hB₂ => ?_⟩⟩
  have hBne : E.B ≠ 0 := by
    intro hB0
    have hΔ := E.Δ_ne_zero
    rw [hA, hB0] at hΔ
    exact hΔ (by norm_num)
  have _ : Module.Finite ℤ E.toWeierstrass.Point := hmw E hA
  let W₁ : WeierstrassCurve.Affine ℚ := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := (E.B : ℚ) }
  let W₂ : WeierstrassCurve.Affine ℚ :=
    { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := ((-27 * E.B : ℤ) : ℚ) }
  have hW : E.toWeierstrass = W₁ := by
    simp [W₁, RatEllipticCurve.toWeierstrass, hA]
  obtain ⟨φ, φhat, hcomp, hf₁, hf₂⟩ := hdesc E.B d₁ d₂ m₁ m₂ hBne hd₁ hd₂ hB₁ hB₂
  set ω : ℕ := (6 * E.B.natAbs).primeFactors.card
  set cl₁ : ℕ :=
    if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₁ : ℚ)) then
      letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₁ : ℚ))) := ⟨h⟩
      Nat.card {x : ClassGroup (NumberField.RingOfIntegers
        (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d₁ : ℚ)))) // x ^ 3 = 1}
    else 1
  set cl₂ : ℕ :=
    if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ)) then
      letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ))) := ⟨h⟩
      Nat.card {x : ClassGroup (NumberField.RingOfIntegers
        (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ)))) // x ^ 3 = 1}
    else 1
  have hbound₁ :
      Finite (W₁.Point ⧸ φhat.range) ∧
      Nat.card (W₁.Point ⧸ φhat.range) ≤ 27 * 3 ^ (2 * ω) * cl₁ := by
    by_cases h₁ : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₁ : ℚ))
    · rcases hf₁.1 h₁ with ⟨f₁, hf₁_inj, hf₁_unram⟩
      obtain ⟨hfin, hcard⟩ := card_of_inj_unramQuad d₁ E.B hBne h₁ f₁ hf₁_inj hf₁_unram
      refine ⟨hfin, ?_⟩
      simpa only [cl₁, ω, dif_pos h₁] using hcard
    · rcases hf₁.2 h₁ with ⟨f₁, hf₁_inj, hf₁_unram⟩
      obtain ⟨hfin, hcard⟩ := card_of_inj_unramRat E.B hBne f₁ hf₁_inj hf₁_unram
      refine ⟨hfin, ?_⟩
      have hcl1 : cl₁ = 1 := by dsimp only [cl₁]; rw [dif_neg h₁]
      rw [hcl1, mul_one]
      have hpow : 3 ^ ω ≤ 3 ^ (2 * ω) := Nat.pow_le_pow_right (by decide) (by omega)
      calc Nat.card _ ≤ 3 ^ ω := hcard
        _ ≤ 3 ^ (2 * ω) := hpow
        _ ≤ 27 * 3 ^ (2 * ω) := by omega
  have hbound₂ :
      Finite (W₂.Point ⧸ φ.range) ∧
      Nat.card (W₂.Point ⧸ φ.range) ≤ 27 * 3 ^ (2 * ω) * cl₂ := by
    by_cases h₂ : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ))
    · rcases hf₂.1 h₂ with ⟨f₂, hf₂_inj, hf₂_unram⟩
      obtain ⟨hfin, hcard⟩ := card_of_inj_unramQuad d₂ E.B hBne h₂ f₂ hf₂_inj hf₂_unram
      refine ⟨hfin, ?_⟩
      simpa only [cl₂, ω, dif_pos h₂] using hcard
    · rcases hf₂.2 h₂ with ⟨f₂, hf₂_inj, hf₂_unram⟩
      obtain ⟨hfin, hcard⟩ := card_of_inj_unramRat E.B hBne f₂ hf₂_inj hf₂_unram
      refine ⟨hfin, ?_⟩
      have hcl2 : cl₂ = 1 := by dsimp only [cl₂]; rw [dif_neg h₂]
      rw [hcl2, mul_one]
      have hpow : 3 ^ ω ≤ 3 ^ (2 * ω) := Nat.pow_le_pow_right (by decide) (by omega)
      calc Nat.card _ ≤ 3 ^ ω := hcard
        _ ≤ 3 ^ (2 * ω) := hpow
        _ ≤ 27 * 3 ^ (2 * ω) := by omega
  have hq3_le :
      Nat.card (W₁.Point ⧸ LinearMap.range ((3 : ℤ) • LinearMap.id : W₁.Point →ₗ[ℤ] W₁.Point)) ≤
        729 * 3 ^ (4 * ω) * cl₁ * cl₂ := by
    have h1 := card_quot_three_le_mul_of_isogeny φ φhat hcomp hbound₁.1 hbound₂.1
    calc Nat.card _
        ≤ Nat.card _ * Nat.card _ := h1
      _ ≤ (27 * 3 ^ (2 * ω) * cl₁) * (27 * 3 ^ (2 * ω) * cl₂) :=
          Nat.mul_le_mul hbound₁.2 hbound₂.2
      _ = 729 * (3 ^ (2 * ω) * 3 ^ (2 * ω)) * cl₁ * cl₂ := by ring
      _ = 729 * 3 ^ (4 * ω) * cl₁ * cl₂ := by
          rw [← pow_add, show 2 * ω + 2 * ω = 4 * ω by omega]
  have hrank_le : 3 ^ E.rank ≤ 729 * 3 ^ (4 * ω) * cl₁ * cl₂ := by
    have h3r : 3 ^ E.rank ≤
        Nat.card (E.toWeierstrass.Point ⧸
          LinearMap.range ((3 : ℤ) • LinearMap.id :
            E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) :=
      three_pow_finrank_le_card_quot E.toWeierstrass.Point
    have hq3_E :
        Nat.card (E.toWeierstrass.Point ⧸
          LinearMap.range ((3 : ℤ) • LinearMap.id :
            E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) ≤
          729 * 3 ^ (4 * ω) * cl₁ * cl₂ := by
      have : ∀ (W : WeierstrassCurve.Affine ℚ), E.toWeierstrass = W →
          Nat.card (W.Point ⧸ LinearMap.range ((3 : ℤ) • LinearMap.id : W.Point →ₗ[ℤ] W.Point)) ≤
            729 * 3 ^ (4 * ω) * cl₁ * cl₂ →
          Nat.card (E.toWeierstrass.Point ⧸ LinearMap.range ((3 : ℤ) • LinearMap.id :
            E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) ≤
            729 * 3 ^ (4 * ω) * cl₁ * cl₂ := by
        rintro W rfl h; exact h
      exact this _ hW hq3_le
    exact h3r.trans hq3_E
  exact_mod_cast hrank_le

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H2_R1
