import OMAStatements.S_mo_421639
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Perm.Sign

/-!
# Disproof of MathOverflow 421639: Moving Subvarieties to Avoid a Certain Point

Reference: https://mathoverflow.net/questions/421639

We construct a smooth, connected, Zariski-irreducible complex projective surface `X ⊂ ℙ⁸(ℂ)` and a
smooth, connected, Zariski-irreducible hyperplane section `Y = X ∩ {h_Y = 0}` (hence a very ample
codimension-1 complete intersection curve in `X`) containing a point `p₀` such that NO continuous
family `F : Y × [0, 1] → X` of regular projective morphisms starting at the inclusion `Y ↪ X` can
avoid `p₀` at `t = 1`. In fact, every such family is constant in `t`.

## Counterexample & Proof Outline
1. Take the smooth genus-3 Fermat quartic `C = {x₀⁴ + x₁⁴ + x₂⁴ = 0} ⊂ ℙ²(ℂ)` and its Segre square
   `X = Segre(C × C) ⊂ ℙ⁸(ℂ)`, cut out by `2 × 2` minors (degree 2) and row/column Fermat quartics
   (degree 4).
2. Intersect `X` with the hyperplane `h_Y = s₀₀ + s₁₁ + s₂₀ + 40 s₂₂ = 0`. A short complex norm
   estimate (`bilinL_smooth`) verifies smoothness of `Y` directly.
3. Explicit `log/exp` charts on `C` together with the inverse function theorem on `Y` give `Y` a
   compact holomorphic curve atlas. Connectedness of `Y` follows without monodromy: every
   connected component projects to a clopen subset of connected `C` (open by the open mapping
   theorem since fibers are finite), so it meets the unique fiber `{p₀}` over `[1 : ζ : 0]`, where
   `ζ = exp(iπ/4)` and `p₀ = ([1 : ζ : 0], [ζ : -1 : 0])`.
4. The three canonical holomorphic 1-forms `ω_j = sgn(σ) x_j (x_{σ0} x'_{σ1} - x_{σ1} x'_{σ0}) /
   x_{σ2}³` on `C` yield locally defined primitives whose differences `h_j(y) = G_j(f(y, t)) -
   G_j(f(y, t₀))` are globally holomorphic on compact connected `Y`, hence constant by the maximum
   modulus principle. Differentiating gives `f_t^* ω_j = f_{t₀}^* ω_j`; taking ratios recovers
   `f_t = f_{t₀}` where `df_{t₀} ≠ 0`, and the identity theorem extends equality to all of `Y`.
   Applying this to both projections `π₁ ∘ F` and `π₂ ∘ F` forces `F(p₀, 1) = p₀`.
-/

section ProofBody

open OMA.S_mo_421639
open Filter Metric Set Topology

/-! ### Section 1: Topology and basic algebra of `CP n` -/

private lemma cpMk_eq_iff {n : ℕ} {v w : Fin (n + 1) → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    cpMk v hv = cpMk w hw ↔ ∃ c : ℂ, c ≠ 0 ∧ c • w = v := by
  change Quotient.mk'' (⟨v, hv⟩ : {u : Fin (n + 1) → ℂ // u ≠ 0}) = Quotient.mk'' ⟨w, hw⟩ ↔ _
  rw [Quotient.eq'']
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨(u : ℂ), u.ne_zero, hu⟩
  · rintro ⟨c, hc, hcw⟩
    exact ⟨Units.mk0 c hc, hcw⟩

private lemma cpMk_smul {n : ℕ} {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    cpMk (c • v) (smul_ne_zero hc hv) = cpMk v hv :=
  (cpMk_eq_iff (smul_ne_zero hc hv) hv).mpr ⟨c, hc, rfl⟩

private lemma cpMk_surjective (n : ℕ) :
    ∀ x : CP n, ∃ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0), cpMk v hv = x := fun x =>
  Quotient.inductionOn' x fun ⟨v, hv⟩ => ⟨v, hv, rfl⟩

private lemma isQuotientMap_cpMk (n : ℕ) :
    Topology.IsQuotientMap (fun p : {v : Fin (n + 1) → ℂ // v ≠ 0} => cpMk p.1 p.2) :=
  ⟨⟨rfl⟩, Quotient.mk''_surjective⟩

private lemma continuous_cpMk (n : ℕ) :
    Continuous (fun p : {v : Fin (n + 1) → ℂ // v ≠ 0} => cpMk p.1 p.2) :=
  (isQuotientMap_cpMk n).continuous

private lemma continuous_cpMk_of {α : Type*} [TopologicalSpace α] {n : ℕ}
    (g : α → Fin (n + 1) → ℂ) (hg : Continuous g) (hne : ∀ a, g a ≠ 0) :
    Continuous (fun a => cpMk (g a) (hne a)) :=
  (continuous_cpMk n).comp (hg.subtype_mk hne)

private lemma compactSpace_CP (n : ℕ) : CompactSpace (CP n) := by
  have hs : IsCompact (sphere (0 : Fin (n + 1) → ℂ) 1) := isCompact_sphere 0 1
  have hsub : ∀ v ∈ sphere (0 : Fin (n + 1) → ℂ) 1, v ≠ 0 := by
    intro v hv h0
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hv
    exact zero_ne_one hv
  let f : sphere (0 : Fin (n + 1) → ℂ) 1 → CP n := fun v => cpMk v.1 (hsub v.1 v.2)
  have hf_cont : Continuous f :=
    continuous_cpMk_of (fun v : sphere (0 : Fin (n + 1) → ℂ) 1 => v.1)
      continuous_subtype_val (fun v => hsub v.1 v.2)
  have hf_surj : Function.Surjective f := fun x => by
    obtain ⟨v, hv, rfl⟩ := cpMk_surjective n x
    have hn : (‖v‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hv
    let c : ℂ := ((‖v‖ : ℝ)⁻¹ : ℝ)
    have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hn)
    have hmem : c • v ∈ sphere (0 : Fin (n + 1) → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hn]
    exact ⟨⟨c • v, hmem⟩, cpMk_smul hv hc⟩
  rw [← isCompact_univ_iff, ← hf_surj.range_eq]
  have : CompactSpace (sphere (0 : Fin (n + 1) → ℂ) 1) := isCompact_iff_compactSpace.mp hs
  exact isCompact_range hf_cont

private lemma exists_det_ne_zero_of_cpMk_ne {n : ℕ} {v w : Fin (n + 1) → ℂ}
    (hv : v ≠ 0) (hw : w ≠ 0) (hne : cpMk v hv ≠ cpMk w hw) :
    ∃ i j : Fin (n + 1), v i * w j - v j * w i ≠ 0 := by
  have ⟨i, hi⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw
  by_contra hall
  have heq : ∀ j, v i * w j = v j * w i := fun j => by
    by_contra h
    exact hall ⟨i, j, sub_ne_zero.mpr h⟩
  have hvi : v i ≠ 0 := fun h0 => by
    apply hv; ext j
    have := heq j; rw [h0, zero_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hi
  apply hne
  rw [cpMk_eq_iff]
  refine ⟨v i / w i, div_ne_zero hvi hi, ?_⟩
  ext j
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, heq j, mul_div_cancel_right₀ _ hi]

private lemma t2Space_CP (n : ℕ) : T2Space (CP n) := by
  constructor
  intro x y hxy
  obtain ⟨v, hv, rfl⟩ := cpMk_surjective n x
  obtain ⟨w, hw, rfl⟩ := cpMk_surjective n y
  obtain ⟨i, j, hij⟩ := exists_det_ne_zero_of_cpMk_ne hv hw hxy
  let gRaw : {u : Fin (n + 1) → ℂ // u ≠ 0} → ℝ :=
    fun u => ‖u.1 i * w j - u.1 j * w i‖ / ‖u.1‖
  have hg_inv : ∀ a b : {u : Fin (n + 1) → ℂ // u ≠ 0},
      projectivizationSetoid ℂ (Fin (n + 1) → ℂ) a b → gRaw a = gRaw b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, rfl⟩
    dsimp only [gRaw]
    have hlin : (c : ℂ) * b i * w j - (c : ℂ) * b j * w i =
        (c : ℂ) * (b i * w j - b j * w i) := by ring
    change ‖(c : ℂ) * b i * w j - (c : ℂ) * b j * w i‖ / ‖(c : ℂ) • b‖ = _
    rw [hlin, norm_mul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr c.ne_zero)]
  let g : CP n → ℝ := Quotient.lift gRaw hg_inv
  have hg_cont : Continuous g := by
    refine Continuous.quotient_lift ?_ hg_inv
    refine Continuous.div ?_ continuous_subtype_val.norm (fun u => norm_ne_zero_iff.mpr u.2)
    have hi_c : Continuous (fun u : {u : Fin (n + 1) → ℂ // u ≠ 0} => u.1 i) :=
      (continuous_apply i).comp continuous_subtype_val
    have hj_c : Continuous (fun u : {u : Fin (n + 1) → ℂ // u ≠ 0} => u.1 j) :=
      (continuous_apply j).comp continuous_subtype_val
    exact ((hi_c.mul continuous_const).sub (hj_c.mul continuous_const)).norm
  have hgv : 0 < g (cpMk v hv) :=
    div_pos (norm_pos_iff.mpr hij) (norm_pos_iff.mpr hv)
  have hgw : g (cpMk w hw) = 0 := by
    change ‖w i * w j - w j * w i‖ / ‖w‖ = 0
    rw [mul_comm (w j) (w i), sub_self, norm_zero, zero_div]
  let r := g (cpMk v hv) / 2
  refine ⟨g ⁻¹' Ioi r, g ⁻¹' Iio r, isOpen_Ioi.preimage hg_cont, isOpen_Iio.preimage hg_cont,
    by show r < g (cpMk v hv); dsimp only [r]; linarith,
    by show g (cpMk w hw) < r; dsimp only [r]; linarith, ?_⟩
  rw [Set.disjoint_left]
  intro z hz1 hz2
  linarith [show r < g z from hz1, show g z < r from hz2]

private lemma eval_homog_smul {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hf : f.IsHomogeneous d) (c : ℂ) (v : Fin (n + 1) → ℂ) :
    MvPolynomial.eval (c • v) f = c ^ d * MvPolynomial.eval v f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg : ∑ i : Fin (n + 1), α i = d := by
    have := hf (MvPolynomial.mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  have hprod : (α.prod fun i e => (c • v) i ^ e) = c ^ d * (α.prod fun i e => v i ^ e) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]; ring

private lemma mem_homogZeroLocus_iff {n : ℕ} {P : Finset (MvPolynomial (Fin (n + 1)) ℂ)}
    (hP : ∀ f ∈ P, ∃ d : ℕ, f.IsHomogeneous d) {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    cpMk v hv ∈ homogZeroLocus P ↔ ∀ f ∈ P, MvPolynomial.eval v f = 0 := by
  constructor
  · intro h f hf; exact h v hv rfl f hf
  · intro h w hw hmk f hf
    obtain ⟨c, _, rfl⟩ := (cpMk_eq_iff hw hv).mp hmk
    obtain ⟨d, hd⟩ := hP f hf
    rw [eval_homog_smul hd, h f hf, mul_zero]

private lemma continuous_mvPoly_eval {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ) :
    Continuous (fun v : Fin (n + 1) → ℂ => MvPolynomial.eval v f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.eval_C]; exact continuous_const
  | add p q hp hq =>
      have : (fun v : Fin (n + 1) → ℂ => MvPolynomial.eval v (p + q)) =
          fun v => MvPolynomial.eval v p + MvPolynomial.eval v q := funext fun v => map_add _ _ _
      rw [this]; exact hp.add hq
  | mul_X p i hp =>
      have : (fun v : Fin (n + 1) → ℂ => MvPolynomial.eval v (p * MvPolynomial.X i)) =
          fun v => MvPolynomial.eval v p * v i :=
        funext fun v => by rw [map_mul, MvPolynomial.eval_X]
      rw [this]; exact hp.mul (continuous_apply i)

private lemma isClosed_homogZeroLocus {n : ℕ} {P : Finset (MvPolynomial (Fin (n + 1)) ℂ)}
    (hP : ∀ f ∈ P, ∃ d : ℕ, f.IsHomogeneous d) :
    IsClosed (homogZeroLocus P) := by
  rw [← (isQuotientMap_cpMk n).isClosed_preimage]
  have heq : (fun p : {v : Fin (n + 1) → ℂ // v ≠ 0} => cpMk p.1 p.2) ⁻¹' homogZeroLocus P =
      ⋂ f ∈ P, {p : {v : Fin (n + 1) → ℂ // v ≠ 0} | MvPolynomial.eval p.1 f = 0} := by
    ext ⟨v, hv⟩
    simp [mem_homogZeroLocus_iff hP hv]
  rw [heq]
  exact isClosed_biInter fun f _ =>
    isClosed_eq ((continuous_mvPoly_eval f).comp continuous_subtype_val) continuous_const

private def chartOpen {n : ℕ} (k : Fin (n + 1)) : Set (CP n) :=
  {x | ∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0), cpMk v hv = x → v k ≠ 0}

private lemma mem_chartOpen_iff {n : ℕ} (k : Fin (n + 1)) {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    cpMk v hv ∈ chartOpen k ↔ v k ≠ 0 := by
  constructor
  · intro h; exact h v hv rfl
  · intro h w hw hmk
    obtain ⟨c, hc, rfl⟩ := (cpMk_eq_iff hw hv).mp hmk
    exact mul_ne_zero hc h

private lemma isOpen_chartOpen {n : ℕ} (k : Fin (n + 1)) : IsOpen (chartOpen k) := by
  rw [← (isQuotientMap_cpMk n).isOpen_preimage]
  have heq : (fun p : {v : Fin (n + 1) → ℂ // v ≠ 0} => cpMk p.1 p.2) ⁻¹' chartOpen k =
      {p | p.1 k ≠ 0} := by
    ext ⟨v, hv⟩; exact mem_chartOpen_iff k hv
  rw [heq]
  exact isOpen_ne_fun ((continuous_apply k).comp continuous_subtype_val) continuous_const

private noncomputable def chartCoord {n : ℕ} (k : Fin (n + 1)) (x : CP n) : Fin (n + 1) → ℂ :=
  Quotient.lift
    (fun p : {v : Fin (n + 1) → ℂ // v ≠ 0} => (p.1 k)⁻¹ • p.1)
    (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, rfl⟩
      ext j
      change ((c : ℂ) * b k)⁻¹ * ((c : ℂ) * b j) = (b k)⁻¹ * b j
      rw [mul_inv_rev]
      have hc : (c : ℂ) ≠ 0 := c.ne_zero
      field_simp [hc])
    x

private lemma chartCoord_mk {n : ℕ} (k : Fin (n + 1)) {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    chartCoord k (cpMk v hv) = (v k)⁻¹ • v := rfl

private lemma chartCoord_self {n : ℕ} (k : Fin (n + 1)) {x : CP n} (hx : x ∈ chartOpen k) :
    chartCoord k x k = 1 := by
  obtain ⟨v, hv, rfl⟩ := cpMk_surjective n x
  have hvk : v k ≠ 0 := (mem_chartOpen_iff k hv).mp hx
  change (v k)⁻¹ * v k = 1
  exact inv_mul_cancel₀ hvk

private lemma cpMk_chartCoord {n : ℕ} (k : Fin (n + 1)) {x : CP n} (hx : x ∈ chartOpen k) :
    ∃ hne : chartCoord k x ≠ 0, cpMk (chartCoord k x) hne = x := by
  obtain ⟨v, hv, rfl⟩ := cpMk_surjective n x
  have hvk : v k ≠ 0 := (mem_chartOpen_iff k hv).mp hx
  exact ⟨smul_ne_zero (inv_ne_zero hvk) hv, cpMk_smul hv (inv_ne_zero hvk)⟩

private lemma continuousOn_chartCoord {n : ℕ} (k : Fin (n + 1)) :
    ContinuousOn (chartCoord k) (chartOpen k) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hq : Topology.IsQuotientMap
      (fun p : {v : {v : Fin (n + 1) → ℂ // v ≠ 0} // v.1 k ≠ 0} =>
        (⟨cpMk p.1.1 p.1.2, (mem_chartOpen_iff k p.1.2).mpr p.2⟩ : chartOpen k)) := by
    have hpre : (fun p : {v : Fin (n + 1) → ℂ // v ≠ 0} => cpMk p.1 p.2) ⁻¹' chartOpen k =
        {p | p.1 k ≠ 0} := by ext ⟨v, hv⟩; exact mem_chartOpen_iff k hv
    have h1 := (isQuotientMap_cpMk n).restrictPreimage_isOpen (isOpen_chartOpen k)
    exact h1.comp (Homeomorph.setCongr hpre.symm).isQuotientMap
  rw [hq.continuous_iff]
  let f : {v : {v : Fin (n + 1) → ℂ // v ≠ 0} // v.1 k ≠ 0} → Fin (n + 1) → ℂ := fun p => p.1.1
  have hf : Continuous f := continuous_subtype_val.comp continuous_subtype_val
  show Continuous (fun p : {v : {v : Fin (n + 1) → ℂ // v ≠ 0} // v.1 k ≠ 0} =>
    (f p k)⁻¹ • f p)
  exact (((continuous_apply k).comp hf).inv₀ (fun p => p.2)).smul hf

/-! ### Section 2: The Fermat quartic `C`, explicit holomorphic charts, and path-connectedness -/

private def fermat (v : Fin 3 → ℂ) : ℂ :=
  v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4

private lemma fermat_smul (c : ℂ) (v : Fin 3 → ℂ) :
    fermat (c • v) = c ^ 4 * fermat v := by
  simp only [fermat, Pi.smul_apply, smul_eq_mul, mul_pow]; ring

private def fermatSet : Set (CP 2) :=
  {x | ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0), cpMk v hv = x → fermat v = 0}

private lemma mem_fermatSet_iff {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    cpMk v hv ∈ fermatSet ↔ fermat v = 0 := by
  constructor
  · intro h; exact h v hv rfl
  · intro h w hw hmk
    obtain ⟨c, _, rfl⟩ := (cpMk_eq_iff hw hv).mp hmk
    rw [fermat_smul, h, mul_zero]

private lemma isClosed_fermatSet : IsClosed fermatSet := by
  rw [← (isQuotientMap_cpMk 2).isClosed_preimage]
  have heq : (fun p : {v : Fin 3 → ℂ // v ≠ 0} => cpMk p.1 p.2) ⁻¹' fermatSet =
      {p | fermat p.1 = 0} := by ext ⟨v, hv⟩; exact mem_fermatSet_iff hv
  rw [heq]
  have hc : Continuous (fun p : {v : Fin 3 → ℂ // v ≠ 0} => fermat p.1) := by
    refine (((continuous_apply 0).comp continuous_subtype_val).pow 4 |>.add
      (((continuous_apply 1).comp continuous_subtype_val).pow 4)).add
      (((continuous_apply 2).comp continuous_subtype_val).pow 4)
  exact isClosed_eq hc continuous_const

private lemma fermat_perm (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℂ) :
    fermat (v ∘ σ) = fermat v := by
  have h1 : fermat v = ∑ i : Fin 3, v i ^ 4 := by
    simp only [fermat, Fin.sum_univ_three]
  have h2 : fermat (v ∘ σ) = ∑ i : Fin 3, v (σ i) ^ 4 := by
    simp only [fermat, Fin.sum_univ_three, Function.comp_apply]
  rw [h1, h2]
  exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

private lemma fermat_two_ne_zero {v : Fin 3 → ℂ} (hv : v ≠ 0) (hf : fermat v = 0) :
    ∃ σ : Equiv.Perm (Fin 3), v (σ 0) ≠ 0 ∧ v (σ 2) ≠ 0 := by
  by_cases h0 : v 0 = 0
  · by_cases h1 : v 1 = 0
    · exfalso; apply hv; ext i; fin_cases i
      · exact h0
      · exact h1
      · have : v 2 ^ 4 = 0 := by simpa [fermat, h0, h1] using hf
        exact eq_zero_of_pow_eq_zero this
    · by_cases h2 : v 2 = 0
      · exfalso; have : v 1 ^ 4 = 0 := by simpa [fermat, h0, h2] using hf
        exact h1 (eq_zero_of_pow_eq_zero this)
      · exact ⟨Equiv.swap (0 : Fin 3) 1, by simp [h1], by simp [h2, Equiv.swap_apply_of_ne_of_ne]⟩
  · by_cases h2 : v 2 = 0
    · by_cases h1 : v 1 = 0
      · exfalso; have : v 0 ^ 4 = 0 := by simpa [fermat, h1, h2] using hf
        exact h0 (eq_zero_of_pow_eq_zero this)
      · exact ⟨Equiv.swap (1 : Fin 3) 2, by simp [h0, Equiv.swap_apply_of_ne_of_ne], by simp [h1]⟩
    · exact ⟨1, by simp [h0], by simp [h2]⟩

private def fermatVec (σ : Equiv.Perm (Fin 3)) (u v : ℂ) : Fin 3 → ℂ :=
  (![1, u, v] : Fin 3 → ℂ) ∘ σ.symm

private lemma fermatVec_apply_0 (σ : Equiv.Perm (Fin 3)) (u v : ℂ) :
    fermatVec σ u v (σ 0) = 1 := by simp [fermatVec]

private lemma fermatVec_apply_1 (σ : Equiv.Perm (Fin 3)) (u v : ℂ) :
    fermatVec σ u v (σ 1) = u := by simp [fermatVec]

private lemma fermatVec_apply_2 (σ : Equiv.Perm (Fin 3)) (u v : ℂ) :
    fermatVec σ u v (σ 2) = v := by simp [fermatVec]

private lemma fermatVec_ne_zero (σ : Equiv.Perm (Fin 3)) (u v : ℂ) :
    fermatVec σ u v ≠ 0 := fun h => by
  have := congrFun h (σ 0); simp [fermatVec] at this

private lemma fermat_fermatVec (σ : Equiv.Perm (Fin 3)) (u v : ℂ) :
    fermat (fermatVec σ u v) = 1 + u ^ 4 + v ^ 4 := by
  have h := fermat_perm σ (fermatVec σ u v)
  rw [← h]
  simp [fermat, fermatVec]

private noncomputable def quarticRoot (v₀ u : ℂ) : ℂ :=
  v₀ * Complex.exp (Complex.log (-(1 + u ^ 4) / v₀ ^ 4) / 4)

private lemma mem_slitPlane_of_norm_sub_one_lt {z : ℂ} (hz : ‖z - 1‖ < 1) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : |z.re - 1| ≤ ‖z - 1‖ := by
    simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (z - 1)
  linarith [(abs_lt.mp (lt_of_le_of_lt hre hz)).1]

private lemma quarticRoot_pow_four {v₀ u : ℂ} (hv₀ : v₀ ≠ 0)
    (hmem : -(1 + u ^ 4) / v₀ ^ 4 ≠ 0) :
    quarticRoot v₀ u ^ 4 = -(1 + u ^ 4) := by
  unfold quarticRoot
  rw [mul_pow, ← Complex.exp_nat_mul]
  have hmul : (4 : ℕ) * (Complex.log (-(1 + u ^ 4) / v₀ ^ 4) / 4) =
      Complex.log (-(1 + u ^ 4) / v₀ ^ 4) := by push_cast; ring
  rw [hmul, Complex.exp_log hmem, mul_div_cancel₀ _ (pow_ne_zero 4 hv₀)]

private lemma quarticRoot_self {v₀ u₀ : ℂ} (hv₀ : v₀ ≠ 0)
    (h0 : 1 + u₀ ^ 4 + v₀ ^ 4 = 0) : quarticRoot v₀ u₀ = v₀ := by
  have heq : -(1 + u₀ ^ 4) / v₀ ^ 4 = 1 := by
    rw [div_eq_one_iff_eq (pow_ne_zero 4 hv₀)]
    linear_combination -h0
  unfold quarticRoot; rw [heq, Complex.log_one, zero_div, Complex.exp_zero, mul_one]

private lemma quarticRoot_ne_zero {v₀ u : ℂ} (hv₀ : v₀ ≠ 0) : quarticRoot v₀ u ≠ 0 :=
  mul_ne_zero hv₀ (Complex.exp_ne_zero _)

private lemma hasStrictDerivAt_quarticRoot {v₀ u : ℂ} (hv₀ : v₀ ≠ 0)
    (hslit : -(1 + u ^ 4) / v₀ ^ 4 ∈ Complex.slitPlane) :
    HasStrictDerivAt (quarticRoot v₀) (-(u ^ 3 / quarticRoot v₀ u ^ 3)) u := by
  have hne : -(1 + u ^ 4) / v₀ ^ 4 ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hg : HasStrictDerivAt (fun z : ℂ => -(1 + z ^ 4) / v₀ ^ 4)
      (-(4 * u ^ 3) / v₀ ^ 4) u := by
    have hp : HasStrictDerivAt (fun z : ℂ => z ^ 4) (4 * u ^ 3) u := by
      simpa using hasStrictDerivAt_pow 4 u
    exact ((hp.const_add 1).neg).div_const (v₀ ^ 4)
  have hlog0 : HasStrictDerivAt Complex.log (-(1 + u ^ 4) / v₀ ^ 4)⁻¹ (-(1 + u ^ 4) / v₀ ^ 4) :=
    Complex.hasStrictDerivAt_log hslit
  have hlog : HasStrictDerivAt (fun z : ℂ => Complex.log (-(1 + z ^ 4) / v₀ ^ 4))
      ((-(1 + u ^ 4) / v₀ ^ 4)⁻¹ * (-(4 * u ^ 3) / v₀ ^ 4)) u := by
    simpa only [Function.comp_def] using hlog0.comp u hg
  have hexp : HasStrictDerivAt (quarticRoot v₀)
      (v₀ * (Complex.exp (Complex.log (-(1 + u ^ 4) / v₀ ^ 4) / 4) *
        (((-(1 + u ^ 4) / v₀ ^ 4)⁻¹ * (-(4 * u ^ 3) / v₀ ^ 4)) / 4))) u :=
    ((hlog.div_const 4).cexp).const_mul v₀
  convert hexp using 1
  have hq4 : quarticRoot v₀ u ^ 4 = -(1 + u ^ 4) := quarticRoot_pow_four hv₀ hne
  have hqne : quarticRoot v₀ u ≠ 0 := quarticRoot_ne_zero hv₀
  have h1ne : -(1 + u ^ 4) ≠ 0 := by rw [← hq4]; exact pow_ne_zero 4 hqne
  have hv4 : v₀ ^ 4 ≠ 0 := pow_ne_zero 4 hv₀
  have hqr_def : v₀ * Complex.exp (Complex.log (-(1 + u ^ 4) / v₀ ^ 4) / 4) =
      quarticRoot v₀ u := rfl
  rw [← mul_assoc, hqr_def]
  have hmul : (-(1 + u ^ 4) / v₀ ^ 4)⁻¹ * (-(4 * u ^ 3) / v₀ ^ 4) / 4 =
      -(u ^ 3 / quarticRoot v₀ u ^ 4) := by
    rw [hq4]; field_simp [h1ne, hv4]
  rw [hmul, show quarticRoot v₀ u ^ 4 = quarticRoot v₀ u * quarticRoot v₀ u ^ 3 by ring]
  field_simp [hqne]

private lemma eq_of_pow_four_eq_of_norm_sub_lt {w z : ℂ} (hz : z ≠ 0)
    (hpow : w ^ 4 = z ^ 4) (hlt : ‖w - z‖ < ‖z‖) : w = z := by
  have hfac : (w - z) * (w + z) * ((w - Complex.I * z) * (w + Complex.I * z)) = 0 := by
    have h1 : (w - z) * (w + z) * ((w - Complex.I * z) * (w + Complex.I * z)) =
        (w ^ 2 - z ^ 2) * (w ^ 2 - Complex.I ^ 2 * z ^ 2) := by ring
    rw [h1, Complex.I_sq]; linear_combination hpow
  rcases mul_eq_zero.mp hfac with h1 | h23
  · rcases mul_eq_zero.mp h1 with h1a | h1b
    · exact sub_eq_zero.mp h1a
    · exfalso
      have hw : w = -z := eq_neg_of_add_eq_zero_left h1b
      rw [hw, show -z - z = (-2 : ℂ) * z by ring, norm_mul] at hlt
      have h2n : ‖(-2 : ℂ)‖ = 2 := by norm_num
      rw [h2n] at hlt
      linarith [norm_pos_iff.mpr hz]
  · rcases mul_eq_zero.mp h23 with h2 | h3
    · exfalso
      have hw : w = Complex.I * z := sub_eq_zero.mp h2
      rw [hw, show Complex.I * z - z = (Complex.I - 1) * z by ring, norm_mul] at hlt
      have hIn : ‖(Complex.I - 1 : ℂ)‖ ^ 2 = 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
      have hI1 : 1 ≤ ‖(Complex.I - 1 : ℂ)‖ := by nlinarith [norm_nonneg (Complex.I - 1 : ℂ)]
      nlinarith [norm_pos_iff.mpr hz]
    · exfalso
      have hw : w = -(Complex.I * z) := eq_neg_of_add_eq_zero_left h3
      rw [hw, show -(Complex.I * z) - z = (-Complex.I - 1) * z by ring, norm_mul] at hlt
      have hIn : ‖(-Complex.I - 1 : ℂ)‖ ^ 2 = 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
      have hI1 : 1 ≤ ‖(-Complex.I - 1 : ℂ)‖ := by nlinarith [norm_nonneg (-Complex.I - 1 : ℂ)]
      nlinarith [norm_pos_iff.mpr hz]

private structure FermatChartData (q : fermatSet) where
  σ : Equiv.Perm (Fin 3)
  u₀ : ℂ
  v₀ : ℂ
  hv₀ : v₀ ≠ 0
  hq_eq : q.1 = cpMk (fermatVec σ u₀ v₀) (fermatVec_ne_zero σ u₀ v₀)
  hferm : 1 + u₀ ^ 4 + v₀ ^ 4 = 0
  r : ℝ
  hr : 0 < r
  hslit : ∀ u ∈ ball u₀ r, ‖-(1 + u ^ 4) / v₀ ^ 4 - 1‖ < (1 / 2 : ℝ)
  ε : ℝ
  hε : 0 < ε
  hroot_close : ∀ u ∈ ball u₀ r, ‖quarticRoot v₀ u - v₀‖ < ε / 2
  hroot_norm : ∀ u ∈ ball u₀ r, 2 * ε ≤ ‖quarticRoot v₀ u‖

private lemma exists_fermatChart (q : fermatSet) : Nonempty (FermatChartData q) := by
  obtain ⟨v, hv, hqv⟩ := cpMk_surjective 2 q.1
  have hfv : fermat v = 0 := (mem_fermatSet_iff hv).mp (hqv ▸ q.2)
  obtain ⟨σ, hσ0, hσ2⟩ := fermat_two_ne_zero hv hfv
  let w : Fin 3 → ℂ := (v (σ 0))⁻¹ • v
  let u₀ : ℂ := w (σ 1)
  let v₀ : ℂ := w (σ 2)
  have hw0 : w (σ 0) = 1 := inv_mul_cancel₀ hσ0
  have hv₀ : v₀ ≠ 0 := mul_ne_zero (inv_ne_zero hσ0) hσ2
  have hwf : fermat w = 0 := by rw [fermat_smul, hfv, mul_zero]
  have hferm : 1 + u₀ ^ 4 + v₀ ^ 4 = 0 := by
    have := fermat_perm σ w; rw [hwf] at this
    simpa [fermat, hw0, u₀, v₀] using this
  have hvec : fermatVec σ u₀ v₀ = w := by
    ext i
    have hi : i = σ (σ.symm i) := (σ.apply_symm_apply i).symm
    rw [hi]; generalize σ.symm i = j; fin_cases j <;> simp [fermatVec, hw0, u₀, v₀]
  have hq_eq : q.1 = cpMk (fermatVec σ u₀ v₀) (fermatVec_ne_zero σ u₀ v₀) := by
    rw [← hqv]; simp only [hvec, w]; exact (cpMk_smul hv (inv_ne_zero hσ0)).symm
  have hcont_rat : Continuous (fun u : ℂ => -(1 + u ^ 4) / v₀ ^ 4) :=
    ((continuous_const.add (continuous_id.pow 4)).neg).div_const _
  have hrat0 : -(1 + u₀ ^ 4) / v₀ ^ 4 = 1 := by
    rw [div_eq_one_iff_eq (pow_ne_zero 4 hv₀)]; linear_combination -hferm
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.continuousAt_iff.mp hcont_rat.continuousAt (1 / 2)
    (by norm_num)
  let ε : ℝ := ‖v₀‖ / 4
  have hε : 0 < ε := by positivity [norm_pos_iff.mpr hv₀]
  have hcont_q : ContinuousAt (quarticRoot v₀) u₀ := by
    refine ContinuousAt.mul continuousAt_const ?_
    refine Complex.continuous_exp.continuousAt.comp ?_
    have hlogc : ContinuousAt Complex.log (-(1 + u₀ ^ 4) / v₀ ^ 4) :=
      (Complex.hasStrictDerivAt_log
        (by rw [hrat0]; exact Complex.one_mem_slitPlane)).hasDerivAt.continuousAt
    exact (ContinuousAt.comp (g := Complex.log)
      (f := fun u : ℂ => -(1 + u ^ 4) / v₀ ^ 4) hlogc hcont_rat.continuousAt).div_const 4
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp hcont_q (ε / 2) (by positivity)
  let r := min r₁ r₂
  refine ⟨⟨σ, u₀, v₀, hv₀, hq_eq, hferm, r, lt_min hr₁ hr₂, ?_, ε, hε, ?_, ?_⟩⟩
  · intro u hu
    have := hball₁ (lt_of_lt_of_le (mem_ball.mp hu) (min_le_left _ _))
    rw [dist_eq_norm, hrat0] at this; exact this
  · intro u hu
    have := hball₂ (lt_of_lt_of_le (mem_ball.mp hu) (min_le_right _ _))
    rw [dist_eq_norm, quarticRoot_self hv₀ hferm] at this; exact this
  · intro u hu
    have hc := hball₂ (lt_of_lt_of_le (mem_ball.mp hu) (min_le_right _ _))
    rw [dist_eq_norm, quarticRoot_self hv₀ hferm] at hc
    have htri : ‖v₀‖ - ‖quarticRoot v₀ u‖ ≤ ‖quarticRoot v₀ u - v₀‖ := by
      have := norm_sub_norm_le v₀ (quarticRoot v₀ u)
      rwa [norm_sub_rev] at this
    have hεdef : ε = ‖v₀‖ / 4 := rfl
    linarith [htri, hc, hεdef]

private def FermatChartData.openSet {q : fermatSet} (cd : FermatChartData q) : Set fermatSet :=
  {x | x.1 ∈ chartOpen (cd.σ 0) ∧
    chartCoord (cd.σ 0) x.1 (cd.σ 1) ∈ ball cd.u₀ cd.r ∧
    ‖chartCoord (cd.σ 0) x.1 (cd.σ 2) - cd.v₀‖ < cd.ε}

private lemma FermatChartData.mem_openSet_self {q : fermatSet} (cd : FermatChartData q) :
    q ∈ cd.openSet := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cd.hq_eq, mem_chartOpen_iff, fermatVec_apply_0]; exact one_ne_zero
  · rw [cd.hq_eq, chartCoord_mk]
    change (fermatVec cd.σ cd.u₀ cd.v₀ (cd.σ 0))⁻¹ * fermatVec cd.σ cd.u₀ cd.v₀ (cd.σ 1) ∈ _
    simp [fermatVec, mem_ball_self cd.hr]
  · rw [cd.hq_eq, chartCoord_mk]
    change ‖(fermatVec cd.σ cd.u₀ cd.v₀ (cd.σ 0))⁻¹ * fermatVec cd.σ cd.u₀ cd.v₀ (cd.σ 2) -
      cd.v₀‖ < cd.ε
    simp [fermatVec, cd.hε]

private lemma FermatChartData.isOpen_openSet {q : fermatSet} (cd : FermatChartData q) :
    IsOpen cd.openSet := by
  let U0 : Set fermatSet := Subtype.val ⁻¹' chartOpen (cd.σ 0)
  have hU0 : IsOpen U0 := (isOpen_chartOpen (cd.σ 0)).preimage continuous_subtype_val
  have hcc : ContinuousOn (fun x : fermatSet => chartCoord (cd.σ 0) x.1) U0 :=
    (continuousOn_chartCoord (cd.σ 0)).comp continuous_subtype_val.continuousOn (fun _ h => h)
  have h1 : ContinuousOn (fun x : fermatSet => chartCoord (cd.σ 0) x.1 (cd.σ 1)) U0 :=
    (continuous_apply (cd.σ 1)).continuousOn.comp hcc (mapsTo_univ _ _)
  have h2 : ContinuousOn (fun x : fermatSet => ‖chartCoord (cd.σ 0) x.1 (cd.σ 2) - cd.v₀‖) U0 :=
    (((continuous_apply (cd.σ 2)).continuousOn.comp hcc (mapsTo_univ _ _)).sub
      continuousOn_const).norm
  have heq : cd.openSet =
      (U0 ∩ (fun x : fermatSet => chartCoord (cd.σ 0) x.1 (cd.σ 1)) ⁻¹' ball cd.u₀ cd.r) ∩
      (U0 ∩ (fun x : fermatSet => ‖chartCoord (cd.σ 0) x.1 (cd.σ 2) - cd.v₀‖) ⁻¹' Iio cd.ε) := by
    ext x; simp [FermatChartData.openSet, U0]; tauto
  rw [heq]
  exact (h1.isOpen_inter_preimage hU0 isOpen_ball).inter
    (h2.isOpen_inter_preimage hU0 isOpen_Iio)

private lemma FermatChartData.coord2_eq {q : fermatSet} (cd : FermatChartData q)
    {x : fermatSet} (hx : x ∈ cd.openSet) :
    chartCoord (cd.σ 0) x.1 (cd.σ 2) =
      quarticRoot cd.v₀ (chartCoord (cd.σ 0) x.1 (cd.σ 1)) := by
  obtain ⟨h0, hu, hv⟩ := hx
  set u := chartCoord (cd.σ 0) x.1 (cd.σ 1)
  set v := chartCoord (cd.σ 0) x.1 (cd.σ 2)
  have hslit : -(1 + u ^ 4) / cd.v₀ ^ 4 ∈ Complex.slitPlane :=
    mem_slitPlane_of_norm_sub_one_lt (lt_trans (cd.hslit u hu) (by norm_num))
  have hq4 : quarticRoot cd.v₀ u ^ 4 = -(1 + u ^ 4) :=
    quarticRoot_pow_four cd.hv₀ (Complex.slitPlane_ne_zero hslit)
  obtain ⟨hne, hmk⟩ := cpMk_chartCoord (cd.σ 0) h0
  have hf : fermat (chartCoord (cd.σ 0) x.1) = 0 := (mem_fermatSet_iff hne).mp (hmk.symm ▸ x.2)
  have hfp : 1 + u ^ 4 + v ^ 4 = 0 := by
    have := fermat_perm cd.σ (chartCoord (cd.σ 0) x.1)
    rw [hf] at this
    simpa [fermat, chartCoord_self (cd.σ 0) h0, u, v] using this
  have hpow : v ^ 4 = quarticRoot cd.v₀ u ^ 4 := by linear_combination hfp - hq4
  have hdist : ‖v - quarticRoot cd.v₀ u‖ < ‖quarticRoot cd.v₀ u‖ := by
    calc ‖v - quarticRoot cd.v₀ u‖
        = ‖(v - cd.v₀) - (quarticRoot cd.v₀ u - cd.v₀)‖ := by ring_nf
      _ ≤ ‖v - cd.v₀‖ + ‖quarticRoot cd.v₀ u - cd.v₀‖ := norm_sub_le _ _
      _ < cd.ε + cd.ε / 2 := add_lt_add hv (cd.hroot_close u hu)
      _ < 2 * cd.ε := by linarith [cd.hε]
      _ ≤ ‖quarticRoot cd.v₀ u‖ := cd.hroot_norm u hu
  exact eq_of_pow_four_eq_of_norm_sub_lt (quarticRoot_ne_zero cd.hv₀) hpow hdist

private noncomputable def FermatChartData.param {q : fermatSet} (cd : FermatChartData q)
    (u : ℂ) : CP 2 :=
  cpMk (fermatVec cd.σ u (quarticRoot cd.v₀ u)) (fermatVec_ne_zero cd.σ u _)

private lemma FermatChartData.param_mem {q : fermatSet} (cd : FermatChartData q)
    {u : ℂ} (hu : u ∈ ball cd.u₀ cd.r) : cd.param u ∈ fermatSet := by
  rw [FermatChartData.param, mem_fermatSet_iff, fermat_fermatVec]
  have hslit : -(1 + u ^ 4) / cd.v₀ ^ 4 ∈ Complex.slitPlane :=
    mem_slitPlane_of_norm_sub_one_lt (lt_trans (cd.hslit u hu) (by norm_num))
  rw [quarticRoot_pow_four cd.hv₀ (Complex.slitPlane_ne_zero hslit)]; ring

private lemma FermatChartData.param_mem_openSet {q : fermatSet} (cd : FermatChartData q)
    {u : ℂ} (hu : u ∈ ball cd.u₀ cd.r) :
    (⟨cd.param u, cd.param_mem hu⟩ : fermatSet) ∈ cd.openSet := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [FermatChartData.param]; rw [mem_chartOpen_iff, fermatVec_apply_0]; exact one_ne_zero
  · dsimp only [FermatChartData.param]; rw [chartCoord_mk]
    change (fermatVec cd.σ u _ (cd.σ 0))⁻¹ * fermatVec cd.σ u _ (cd.σ 1) ∈ _
    simp [fermatVec, hu]
  · dsimp only [FermatChartData.param]; rw [chartCoord_mk]
    change ‖(fermatVec cd.σ u _ (cd.σ 0))⁻¹ * fermatVec cd.σ u _ (cd.σ 2) - cd.v₀‖ < cd.ε
    simp only [fermatVec_apply_0, inv_one, one_mul, fermatVec_apply_2]
    linarith [cd.hroot_close u hu, cd.hε]

private lemma FermatChartData.param_coord_eq {q : fermatSet} (cd : FermatChartData q)
    {x : fermatSet} (hx : x ∈ cd.openSet) :
    cd.param (chartCoord (cd.σ 0) x.1 (cd.σ 1)) = x.1 := by
  obtain ⟨hne, hmk⟩ := cpMk_chartCoord (cd.σ 0) hx.1
  have hvec : fermatVec cd.σ (chartCoord (cd.σ 0) x.1 (cd.σ 1))
      (quarticRoot cd.v₀ (chartCoord (cd.σ 0) x.1 (cd.σ 1))) = chartCoord (cd.σ 0) x.1 := by
    ext i
    have hi : i = cd.σ (cd.σ.symm i) := (cd.σ.apply_symm_apply i).symm
    rw [hi]; generalize cd.σ.symm i = j; fin_cases j <;> dsimp only
    · change fermatVec cd.σ _ _ (cd.σ 0) = chartCoord (cd.σ 0) x.1 (cd.σ 0)
      rw [fermatVec_apply_0, chartCoord_self (cd.σ 0) hx.1]
    · exact fermatVec_apply_1 _ _ _
    · change fermatVec cd.σ _ _ (cd.σ 2) = chartCoord (cd.σ 0) x.1 (cd.σ 2)
      rw [fermatVec_apply_2, cd.coord2_eq hx]
  dsimp only [FermatChartData.param]
  calc cpMk (fermatVec cd.σ _ _) _ = cpMk (chartCoord (cd.σ 0) x.1) hne := by congr 1
    _ = x.1 := hmk

private lemma FermatChartData.coord_param {q : fermatSet} (cd : FermatChartData q) (u : ℂ) :
    chartCoord (cd.σ 0) (cd.param u) (cd.σ 1) = u := by
  rw [FermatChartData.param, chartCoord_mk]
  change (fermatVec cd.σ u _ (cd.σ 0))⁻¹ * fermatVec cd.σ u _ (cd.σ 1) = u
  simp [fermatVec]

private lemma FermatChartData.continuousOn_param {q : fermatSet} (cd : FermatChartData q) :
    ContinuousOn cd.param (ball cd.u₀ cd.r) := by
  have hq : ContinuousOn (quarticRoot cd.v₀) (ball cd.u₀ cd.r) := fun u hu =>
    (hasStrictDerivAt_quarticRoot cd.hv₀
      (mem_slitPlane_of_norm_sub_one_lt
        (lt_trans (cd.hslit u hu) (by norm_num)))).hasDerivAt.continuousAt.continuousWithinAt
  have hv : ContinuousOn (fun u => fermatVec cd.σ u (quarticRoot cd.v₀ u)) (ball cd.u₀ cd.r) := by
    rw [continuousOn_pi]; intro i
    have hi : i = cd.σ (cd.σ.symm i) := (cd.σ.apply_symm_apply i).symm
    rw [hi]; generalize cd.σ.symm i = j; fin_cases j
    · refine (continuousOn_const (c := (1 : ℂ))).congr fun u _ => ?_
      exact fermatVec_apply_0 _ _ _
    · refine continuousOn_id.congr fun u _ => ?_; exact fermatVec_apply_1 _ _ _
    · refine hq.congr fun u _ => ?_; exact fermatVec_apply_2 _ _ _
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_cpMk_of _ (continuousOn_iff_continuous_domRestrict.mp hv)
    (fun u => fermatVec_ne_zero cd.σ u.1 _)

private noncomputable def zeta4 : ℂ := Complex.exp (Real.pi * Complex.I / 4)

private lemma zeta4_pow_four : zeta4 ^ 4 = -1 := by
  unfold zeta4
  rw [← Complex.exp_nat_mul]
  have : (4 : ℕ) * (Real.pi * Complex.I / 4) = Real.pi * Complex.I := by push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

private lemma ofReal_rpow_quarter_pow_four {r : ℝ} (hr : 0 ≤ r) :
    ((r ^ (1 / 4 : ℝ) : ℝ) : ℂ) ^ 4 = (r : ℂ) := by
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr]
  norm_num

private lemma joined_fermat_axis {α β : ℂ} (hα : α ^ 4 = -1) (hβ : β ^ 4 = -1) :
    let p : fermatSet := ⟨cpMk ![α, 1, 0] (fun h => by have := congrFun h 1; simp at this),
      by rw [mem_fermatSet_iff]; simp [fermat, hα]⟩
    let q : fermatSet := ⟨cpMk ![0, 1, β] (fun h => by have := congrFun h 1; simp at this),
      by rw [mem_fermatSet_iff]; simp [fermat, hβ]⟩
    Joined p q := by
  intro p q
  let γv : unitInterval → Fin 3 → ℂ := fun t =>
    ![(((1 - (t : ℝ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * α, 1,
      (((t : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * β]
  have hne : ∀ t : unitInterval, γv t ≠ 0 := fun t h => by
    have := congrFun h 1; simp [γv] at this
  have hmem : ∀ t : unitInterval, cpMk (γv t) (hne t) ∈ fermatSet := fun t => by
    rw [mem_fermatSet_iff]
    change ((((1 - (t : ℝ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * α) ^ 4 + (1 : ℂ) ^ 4 +
      ((((t : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * β) ^ 4 = 0
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    rw [mul_pow, mul_pow, hα, hβ, one_pow, ofReal_rpow_quarter_pow_four ht1,
      ofReal_rpow_quarter_pow_four ht0]
    push_cast; ring
  have hcont : Continuous
      (fun t : unitInterval => (⟨cpMk (γv t) (hne t), hmem t⟩ : fermatSet)) := by
    refine (continuous_cpMk_of γv ?_ hne).subtype_mk hmem
    rw [continuous_pi_iff]; intro i; fin_cases i
    · exact (Complex.continuous_ofReal.comp
        ((continuous_const.sub continuous_subtype_val).rpow_const
          (fun _ => Or.inr (by norm_num)))).mul
        continuous_const
    · exact continuous_const
    · exact (Complex.continuous_ofReal.comp
        (continuous_subtype_val.rpow_const (fun _ => Or.inr (by norm_num)))).mul
        continuous_const
  refine ⟨⟨⟨_, hcont⟩, ?_, ?_⟩⟩
  · apply Subtype.ext; change cpMk (γv 0) (hne 0) = cpMk ![α, 1, 0] _
    congr 1; ext i; fin_cases i <;> simp [γv]
  · apply Subtype.ext; change cpMk (γv 1) (hne 1) = cpMk ![0, 1, β] _
    congr 1; ext i; fin_cases i <;> simp [γv]

private lemma joined_fermat_of_not_nonneg {x₀ x₂ : ℂ} (hf : x₀ ^ 4 + 1 + x₂ ^ 4 = 0)
    (hnn : ¬ (0 ≤ (x₀ ^ 4).re ∧ (x₀ ^ 4).im = 0)) :
    let p : fermatSet := ⟨cpMk ![x₀, 1, x₂] (fun h => by have := congrFun h 1; simp at this),
      by rw [mem_fermatSet_iff]; simpa [fermat] using hf⟩
    let q₀ : fermatSet := ⟨cpMk ![zeta4, 1, 0] (fun h => by have := congrFun h 1; simp at this),
      by rw [mem_fermatSet_iff]; simp [fermat, zeta4_pow_four]⟩
    Joined p q₀ := by
  intro p q₀
  have hx0_ne : x₀ ≠ 0 := fun h0 => hnn (by simp [h0])
  let w : ℝ → ℂ := fun s => (1 - s : ℝ) * x₀ ^ 4 - (s : ℝ)
  have hslit : ∀ s ∈ Icc (0 : ℝ) 1, -w s ∈ Complex.slitPlane := fun s hs => by
    rw [Complex.mem_slitPlane_iff]
    by_cases him : (x₀ ^ 4).im = 0
    · left
      have hre : (x₀ ^ 4).re < 0 := by
        by_contra hge; exact hnn ⟨not_lt.mp hge, him⟩
      have h1 : (-w s).re = -(1 - s) * (x₀ ^ 4).re + s := by
        simp [w, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [h1]
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · linarith
      · nlinarith [hs.1]
    · rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · left; simp [w]
      · right
        have h2 : (-w s).im = -(1 - s) * (x₀ ^ 4).im := by
          simp [w, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
        rw [h2]; exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt hlt))) him
  have hw0 : -w 0 = -(x₀ ^ 4) := by simp [w]
  let α : ℝ → ℂ := fun s => x₀ * Complex.exp ((Complex.log (-w s) - Complex.log (-(x₀ ^ 4))) / 4)
  have hα_pow : ∀ s ∈ Icc (0 : ℝ) 1, α s ^ 4 = w s := fun s hs => by
    unfold α; rw [mul_pow, ← Complex.exp_nat_mul]
    have h4 : (4 : ℕ) * ((Complex.log (-w s) - Complex.log (-(x₀ ^ 4))) / 4) =
        Complex.log (-w s) - Complex.log (-(x₀ ^ 4)) := by push_cast; ring
    rw [h4, Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (hslit s hs)),
      Complex.exp_log (neg_ne_zero.mpr (pow_ne_zero 4 hx0_ne))]
    field_simp [pow_ne_zero 4 hx0_ne]
  let γv : unitInterval → Fin 3 → ℂ := fun t =>
    ![α t, 1, (((1 - (t : ℝ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * x₂]
  have hne : ∀ t : unitInterval, γv t ≠ 0 := fun t h => by
    have := congrFun h 1; simp [γv] at this
  have hmem : ∀ t : unitInterval, cpMk (γv t) (hne t) ∈ fermatSet := fun t => by
    rw [mem_fermatSet_iff]
    change α t ^ 4 + (1 : ℂ) ^ 4 +
      ((((1 - (t : ℝ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * x₂) ^ 4 = 0
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    rw [hα_pow t t.2, one_pow, mul_pow, ofReal_rpow_quarter_pow_four ht1]
    dsimp only [w]; push_cast; linear_combination (1 - ((t : ℝ) : ℂ)) * hf
  have hcont_α : Continuous (fun t : unitInterval => α t) := by
    refine continuous_const.mul (Complex.continuous_exp.comp ?_)
    refine (Continuous.sub ?_ continuous_const).div_const 4
    rw [continuous_iff_continuousAt]; intro t
    have hwc : ContinuousAt (fun s : unitInterval => -w s) t := by
      have h1 : Continuous (fun s : unitInterval => ((1 - (s : ℝ) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)
      have h2 : Continuous (fun s : unitInterval => ((s : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp continuous_subtype_val
      exact ((h1.mul continuous_const).sub h2).neg.continuousAt
    have hlc : ContinuousAt Complex.log (-w t) :=
      (Complex.hasStrictDerivAt_log (hslit t t.2)).hasDerivAt.continuousAt
    exact ContinuousAt.comp (g := Complex.log) (f := fun s : unitInterval => -w s) hlc hwc
  have hcont : Continuous
      (fun t : unitInterval => (⟨cpMk (γv t) (hne t), hmem t⟩ : fermatSet)) := by
    refine (continuous_cpMk_of γv ?_ hne).subtype_mk hmem
    rw [continuous_pi_iff]; intro i; fin_cases i
    · exact hcont_α
    · exact continuous_const
    · exact (Complex.continuous_ofReal.comp
        ((continuous_const.sub continuous_subtype_val).rpow_const
          (fun _ => Or.inr (by norm_num)))).mul
        continuous_const
  let p1 : fermatSet := ⟨cpMk ![α 1, 1, 0] (fun h => by have := congrFun h 1; simp at this),
    by rw [mem_fermatSet_iff]; simp [fermat, hα_pow 1 (right_mem_Icc.mpr zero_le_one), w]⟩
  have hj1 : Joined p p1 := ⟨⟨⟨_, hcont⟩, by
    apply Subtype.ext; change cpMk (γv 0) (hne 0) = cpMk ![x₀, 1, x₂] _
    congr 1; ext i; fin_cases i
    · simp [γv, α, hw0]
    · simp [γv]
    · simp [γv], by
    apply Subtype.ext; change cpMk (γv 1) (hne 1) = cpMk ![α 1, 1, 0] _
    congr 1; ext i; fin_cases i <;> simp [γv]⟩⟩
  have hα1 : α 1 ^ 4 = -1 := by
    rw [hα_pow 1 (right_mem_Icc.mpr zero_le_one)]; simp [w]
  exact hj1.trans ((joined_fermat_axis hα1 zeta4_pow_four).trans
    (joined_fermat_axis zeta4_pow_four zeta4_pow_four).symm)

private lemma isConnected_fermatSet : IsConnected fermatSet := by
  let q₀ : fermatSet := ⟨cpMk ![zeta4, 1, 0] (fun h => by have := congrFun h 1; simp at this),
    by rw [mem_fermatSet_iff]; simp [fermat, zeta4_pow_four]⟩
  have hpc : IsPathConnected fermatSet := by
    refine ⟨q₀.1, q₀.2, ?_⟩
    intro x hx
    suffices h : Joined (⟨x, hx⟩ : fermatSet) q₀ by
      obtain ⟨γ⟩ := h
      exact ⟨γ.symm.map continuous_subtype_val, fun t => (γ.symm t).2⟩
    have hj_y1 : ∀ (x₀ x₂ : ℂ) (hf : x₀ ^ 4 + 1 + x₂ ^ 4 = 0),
        Joined (⟨cpMk ![x₀, 1, x₂] (fun h => by have := congrFun h 1; simp at this),
          by rw [mem_fermatSet_iff]; simpa [fermat] using hf⟩ : fermatSet) q₀ := by
      intro x₀ x₂ hf
      by_cases hnn : 0 ≤ (x₀ ^ 4).re ∧ (x₀ ^ 4).im = 0
      · by_cases hx0 : x₀ = 0
        · subst hx0
          have hx2 : x₂ ^ 4 = -1 := by linear_combination hf
          exact (joined_fermat_axis zeta4_pow_four hx2).symm
        · let r0 : ℝ := (x₀ ^ 4).re
          have hr0 : 0 < r0 := by
            rcases eq_or_lt_of_le hnn.1 with heq | hlt
            · exfalso; apply hx0; apply eq_zero_of_pow_eq_zero (n := 4)
              exact Complex.ext heq.symm hnn.2
            · exact hlt
          have hx04 : x₀ ^ 4 = (r0 : ℂ) := Complex.ext rfl hnn.2
          let rot : ℝ → ℂ := fun s => Complex.exp (s * (Real.pi / 8) * Complex.I)
          let denom : ℝ → ℂ := fun s => 1 + (r0 : ℂ) * Complex.exp (s * (Real.pi / 2) * Complex.I)
          have hdenom_slit : ∀ s ∈ Icc (0 : ℝ) 1, denom s ∈ Complex.slitPlane := fun s hs => by
            rw [Complex.mem_slitPlane_iff]; left
            have hre : (denom s).re = 1 + r0 * Real.cos (s * (Real.pi / 2)) := by
              have he : Complex.exp ((s : ℂ) * (Real.pi / 2) * Complex.I) =
                  Complex.exp (((s * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
              dsimp only [denom]; rw [he, Complex.exp_mul_I]
              rw [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.cos_ofReal_re,
                Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
                Complex.I_re, Complex.I_im]
              ring
            rw [hre]
            have hcos : 0 ≤ Real.cos (s * (Real.pi / 2)) :=
              Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hs.1, Real.pi_pos],
                by nlinarith [hs.2, Real.pi_pos]⟩
            nlinarith
          let β : ℝ → ℂ := fun s =>
            x₂ * Complex.exp ((Complex.log (denom s) - Complex.log (1 + (r0 : ℂ))) / 4)
          have hrot4 : ∀ s : ℝ, (rot s * x₀) ^ 4 =
              (r0 : ℂ) * Complex.exp (s * (Real.pi / 2) * Complex.I) := fun s => by
            rw [mul_pow, hx04, mul_comm]; congr 1
            unfold rot; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
          have hβ4 : ∀ s ∈ Icc (0 : ℝ) 1, β s ^ 4 = -denom s := fun s hs => by
            unfold β; rw [mul_pow, ← Complex.exp_nat_mul]
            have h4 : (4 : ℕ) * ((Complex.log (denom s) - Complex.log (1 + (r0 : ℂ))) / 4) =
                Complex.log (denom s) - Complex.log (1 + (r0 : ℂ)) := by push_cast; ring
            have hx24 : x₂ ^ 4 = -(1 + (r0 : ℂ)) := by linear_combination hf - hx04
            have h1r : (1 + (r0 : ℂ)) ≠ 0 := by
              intro h0
              have := congrArg Complex.re h0; simp at this; linarith
            rw [h4, Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (hdenom_slit s hs)),
              Complex.exp_log h1r, hx24]
            field_simp [h1r]
          let γv : unitInterval → Fin 3 → ℂ := fun t => ![rot t * x₀, 1, β t]
          have hne : ∀ t : unitInterval, γv t ≠ 0 := fun t h => by
            have := congrFun h 1; simp [γv] at this
          have hmem : ∀ t : unitInterval, cpMk (γv t) (hne t) ∈ fermatSet := fun t => by
            rw [mem_fermatSet_iff]
            change (rot t * x₀) ^ 4 + (1 : ℂ) ^ 4 + β t ^ 4 = 0
            rw [one_pow, hrot4 t, hβ4 t t.2]; dsimp only [denom]; ring
          have hcont_β : Continuous (fun t : unitInterval => β t) := by
            refine continuous_const.mul (Complex.continuous_exp.comp ?_)
            refine (Continuous.sub ?_ continuous_const).div_const 4
            rw [continuous_iff_continuousAt]; intro t
            have hdc : ContinuousAt (fun s : unitInterval => denom s) t :=
              (continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
                (((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const).mul
                  continuous_const)))).continuousAt
            have hlc : ContinuousAt Complex.log (denom t) :=
              (Complex.hasStrictDerivAt_log (hdenom_slit t t.2)).hasDerivAt.continuousAt
            exact ContinuousAt.comp (g := Complex.log)
              (f := fun s : unitInterval => denom s) hlc hdc
          have hcont : Continuous
              (fun t : unitInterval => (⟨cpMk (γv t) (hne t), hmem t⟩ : fermatSet)) := by
            refine (continuous_cpMk_of γv ?_ hne).subtype_mk hmem
            rw [continuous_pi_iff]; intro i; fin_cases i
            · exact (Complex.continuous_exp.comp
                (((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const).mul
                  continuous_const)).mul continuous_const
            · exact continuous_const
            · exact hcont_β
          have hf1 : (rot 1 * x₀) ^ 4 + 1 + β 1 ^ 4 = 0 := by
            rw [hrot4 1, hβ4 1 (right_mem_Icc.mpr zero_le_one)]; dsimp [denom]; ring
          have hnn1 : ¬ (0 ≤ ((rot 1 * x₀) ^ 4).re ∧ ((rot 1 * x₀) ^ 4).im = 0) := by
            intro h
            have he : (rot 1 * x₀) ^ 4 = (r0 : ℂ) * Complex.I := by
              rw [hrot4 1]
              have harg : ((1 : ℝ) : ℂ) * ((Real.pi : ℂ) / 2) * Complex.I =
                  ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [harg, Complex.exp_mul_I]
              rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
                Real.sin_pi_div_two]
              simp
            rw [he] at h; simp at h; linarith
          let pm : fermatSet :=
            ⟨cpMk ![rot 1 * x₀, 1, β 1] (fun h => by have := congrFun h 1; simp at this),
              by rw [mem_fermatSet_iff]; simpa [fermat] using hf1⟩
          let hne0' : (![x₀, 1, x₂] : Fin 3 → ℂ) ≠ 0 := fun h => by
            have := congrFun h 1; simp at this
          have hjm : Joined
              (⟨cpMk ![x₀, 1, x₂] hne0',
                by rw [mem_fermatSet_iff]; simpa [fermat] using hf⟩ : fermatSet) pm :=
            ⟨⟨⟨_, hcont⟩, by
              apply Subtype.ext; change cpMk (γv 0) (hne 0) = cpMk ![x₀, 1, x₂] hne0'
              refine (cpMk_eq_iff (hne 0) hne0').mpr ⟨1, one_ne_zero, ?_⟩
              ext i; match i with
              | 0 => change 1 * x₀ = rot 0 * x₀; simp [rot]
              | 1 => simp [γv]
              | 2 => change 1 * x₂ = β 0; simp [β, denom], by
              apply Subtype.ext; change cpMk (γv 1) (hne 1) = cpMk ![rot 1 * x₀, 1, β 1] _
              rfl⟩⟩
          exact hjm.trans (joined_fermat_of_not_nonneg hf1 hnn1)
      · exact joined_fermat_of_not_nonneg hf hnn
    obtain ⟨v, hv, hxv⟩ := cpMk_surjective 2 x
    have hfv : fermat v = 0 := (mem_fermatSet_iff hv).mp (hxv ▸ hx)
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h0 => by
        have hv2 : v 2 = 0 :=
          eq_zero_of_pow_eq_zero (by simpa [fermat, h0, hv1] using hfv : v 2 ^ 4 = 0)
        exact hv (by ext i; fin_cases i <;> assumption)
      let x₂ : ℂ := v 2 / v 0
      have hx24 : x₂ ^ 4 = -1 := by
        have h : 1 + x₂ ^ 4 = 0 := by
          dsimp only [x₂]; field_simp [pow_ne_zero 4 hv0]
          simpa [fermat, hv1] using hfv
        linear_combination h
      have hxeq : x = cpMk ![1, 0, x₂] (fun h => by have := congrFun h 0; simp at this) := by
        rw [← hxv, ← cpMk_smul hv (inv_ne_zero hv0)]
        congr 1; ext i; fin_cases i
        · simp [inv_mul_cancel₀ hv0]
        · simp [hv1]
        · simp [x₂, div_eq_inv_mul]
      let γv : unitInterval → Fin 3 → ℂ := fun t =>
        ![1, (((t : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * zeta4,
          (((1 - (t : ℝ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * x₂]
      have hne : ∀ t : unitInterval, γv t ≠ 0 := fun t h => by
        have := congrFun h 0; simp [γv] at this
      have hmem : ∀ t : unitInterval, cpMk (γv t) (hne t) ∈ fermatSet := fun t => by
        rw [mem_fermatSet_iff]
        change (1 : ℂ) ^ 4 + ((((t : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * zeta4) ^ 4 +
          ((((1 - (t : ℝ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * x₂) ^ 4 = 0
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
        rw [one_pow, mul_pow, mul_pow, zeta4_pow_four, hx24,
          ofReal_rpow_quarter_pow_four ht0, ofReal_rpow_quarter_pow_four ht1]
        push_cast; ring
      have hcont : Continuous
          (fun t : unitInterval => (⟨cpMk (γv t) (hne t), hmem t⟩ : fermatSet)) := by
        refine (continuous_cpMk_of γv ?_ hne).subtype_mk hmem
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact continuous_const
        · exact (Complex.continuous_ofReal.comp
            (continuous_subtype_val.rpow_const (fun _ => Or.inr (by norm_num)))).mul
            continuous_const
        · exact (Complex.continuous_ofReal.comp
            ((continuous_const.sub continuous_subtype_val).rpow_const
              (fun _ => Or.inr (by norm_num)))).mul continuous_const
      have hζne : zeta4 ≠ 0 := Complex.exp_ne_zero _
      have hf_end : (zeta4⁻¹) ^ 4 + 1 + 0 ^ 4 = 0 := by
        rw [inv_pow, zeta4_pow_four]; norm_num
      let pend : fermatSet :=
        ⟨cpMk ![zeta4⁻¹, 1, 0] (fun h => by have := congrFun h 1; simp at this),
          by rw [mem_fermatSet_iff]; simpa [fermat] using hf_end⟩
      have hj_end : Joined (⟨x, hx⟩ : fermatSet) pend := ⟨⟨⟨_, hcont⟩, by
        apply Subtype.ext; change cpMk (γv 0) (hne 0) = x
        rw [hxeq]; congr 1; ext i; fin_cases i <;> simp [γv], by
        apply Subtype.ext; change cpMk (γv 1) (hne 1) = cpMk ![zeta4⁻¹, 1, 0] _
        rw [cpMk_eq_iff]; refine ⟨zeta4, hζne, ?_⟩
        ext i; fin_cases i <;> simp [γv, mul_inv_cancel₀ hζne]⟩⟩
      exact hj_end.trans (hj_y1 zeta4⁻¹ 0 hf_end)
    · have hf1 : (v 0 / v 1) ^ 4 + 1 + (v 2 / v 1) ^ 4 = 0 := by
        field_simp [pow_ne_zero 4 hv1]
        simpa [fermat] using hfv
      have hxeq : x = cpMk ![v 0 / v 1, 1, v 2 / v 1]
          (fun h => by have := congrFun h 1; simp at this) := by
        rw [← hxv, ← cpMk_smul hv (inv_ne_zero hv1)]
        congr 1; ext i; fin_cases i <;> simp [div_eq_inv_mul, inv_mul_cancel₀ hv1]
      have hsub_eq : (⟨x, hx⟩ : fermatSet) =
          ⟨cpMk ![v 0 / v 1, 1, v 2 / v 1] (fun h => by have := congrFun h 1; simp at this),
            by rw [mem_fermatSet_iff]; simpa [fermat] using hf1⟩ := Subtype.ext hxeq
      rw [hsub_eq]; exact hj_y1 (v 0 / v 1) (v 2 / v 1) hf1
  exact hpc.isConnected

/-! ### Section 3: Canonical 1-forms and rigidity of holomorphic families into `C` -/

private noncomputable def fermatOmega (σ : Equiv.Perm (Fin 3)) (j : Fin 3) (u v : ℂ) : ℂ :=
  ((σ.sign : ℤ) : ℂ) * fermatVec σ u v j / v ^ 3

private lemma perm_omega_eq_id (σ : Equiv.Perm (Fin 3)) (x x' : Fin 3 → ℂ)
    (hf : x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 = 0)
    (hf' : x 0 ^ 3 * x' 0 + x 1 ^ 3 * x' 1 + x 2 ^ 3 * x' 2 = 0)
    (h2 : x 2 ≠ 0) (hσ2 : x (σ 2) ≠ 0) :
    ((σ.sign : ℤ) : ℂ) * (x (σ 0) * x' (σ 1) - x (σ 1) * x' (σ 0)) / x (σ 2) ^ 3 =
      (x 0 * x' 1 - x 1 * x' 0) / x 2 ^ 3 := by
  have hbase : (x 1 * x' 2 - x 2 * x' 1) * x 2 ^ 3 = (x 0 * x' 1 - x 1 * x' 0) * x 0 ^ 3 := by
    linear_combination x 1 * hf' - x' 1 * hf
  have hbase2 : (x 2 * x' 0 - x 0 * x' 2) * x 0 ^ 3 = (x 1 * x' 2 - x 2 * x' 1) * x 1 ^ 3 := by
    linear_combination x 2 * hf' - x' 2 * hf
  have hbase3 : (x 2 * x' 0 - x 0 * x' 2) * x 2 ^ 3 = (x 0 * x' 1 - x 1 * x' 0) * x 1 ^ 3 := by
    linear_combination -x 0 * hf' + x' 0 * hf
  have hne01 : (0 : Fin 3) ≠ 1 := Fin.zero_ne_one
  have hne02 : (0 : Fin 3) ≠ 2 := by intro h; cases h
  have hne12 : (1 : Fin 3) ≠ 2 := by intro h; cases h
  have hcases : σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne hne01
    have h02 : σ 0 ≠ σ 2 := σ.injective.ne hne02
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne hne12
    have hm : ∀ (τ : Equiv.Perm (Fin 3)), σ 0 = τ 0 → σ 1 = τ 1 → σ 2 = τ 2 → σ = τ := by
      intro τ e0 e1 e2
      apply Equiv.ext; intro k
      match k with | 0 => exact e0 | 1 => exact e1 | 2 => exact e2
    have hfin : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a => by
      match a with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr rfl)
    rcases hfin (σ 0) with h0 | h0 | h0 <;>
    rcases hfin (σ 1) with h1 | h1 | h1 <;>
    rcases hfin (σ 2) with h2' | h2' | h2' <;>
    first
    | exact (h01 (h0.trans h1.symm)).elim
    | exact (h02 (h0.trans h2'.symm)).elim
    | exact (h12 (h1.trans h2'.symm)).elim
    | exact Or.inl (hm _ h0 h1 h2')
    | exact Or.inr (Or.inl (hm _ h0 h1 h2'))
    | exact Or.inr (Or.inr (Or.inl (hm _ h0 h1 h2')))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (hm _ h0 h1 h2'))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hm _ h0 h1 h2')))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hm _ h0 h1 h2')))))
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · rw [Equiv.Perm.sign_swap hne01]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne02.symm hne12.symm]
    field_simp [h2]; ring
  · rw [Equiv.Perm.sign_swap hne02]
    have hx0 : x 0 ≠ 0 := by simpa [Equiv.swap_apply_right] using hσ2
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne01.symm hne12]
    field_simp [h2, hx0]; linear_combination hbase
  · rw [Equiv.Perm.sign_swap hne12]
    have hx1 : x 1 ≠ 0 := by simpa [Equiv.swap_apply_right] using hσ2
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne01 hne02]
    field_simp [h2, hx1]; linear_combination hbase3
  · rw [map_mul, Equiv.Perm.sign_swap hne01, Equiv.Perm.sign_swap hne12]
    have hx0 : x 0 ≠ 0 := by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using hσ2
    simp only [mul_neg, neg_mul, neg_neg, one_mul, Units.val_one, Int.cast_one,
      Equiv.Perm.mul_apply, Equiv.swap_apply_def, hne01, hne02, hne12, hne01.symm,
      hne02.symm, hne12.symm, ite_true, ite_false]
    field_simp [h2, hx0]; linear_combination hbase
  · rw [map_mul, Equiv.Perm.sign_swap hne12, Equiv.Perm.sign_swap hne01]
    have hx1 : x 1 ≠ 0 := by simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using hσ2
    simp only [mul_neg, neg_mul, neg_neg, one_mul, Units.val_one, Int.cast_one,
      Equiv.Perm.mul_apply, Equiv.swap_apply_def, hne01, hne02, hne12, hne01.symm,
      hne02.symm, hne12.symm, ite_true, ite_false]
    field_simp [h2, hx1]; linear_combination hbase3

private lemma fermatOmega_transition (σ τ : Equiv.Perm (Fin 3)) (j : Fin 3)
    {x x' : Fin 3 → ℂ} (hf : fermat x = 0)
    (hf' : x 0 ^ 3 * x' 0 + x 1 ^ 3 * x' 1 + x 2 ^ 3 * x' 2 = 0)
    (hσ0 : x (σ 0) ≠ 0) (hσ2 : x (σ 2) ≠ 0) (hτ0 : x (τ 0) ≠ 0) (hτ2 : x (τ 2) ≠ 0) :
    fermatOmega σ j (x (σ 1) / x (σ 0)) (x (σ 2) / x (σ 0)) *
        ((x' (σ 1) * x (σ 0) - x (σ 1) * x' (σ 0)) / x (σ 0) ^ 2) =
      fermatOmega τ j (x (τ 1) / x (τ 0)) (x (τ 2) / x (τ 0)) *
        ((x' (τ 1) * x (τ 0) - x (τ 1) * x' (τ 0)) / x (τ 0) ^ 2) := by
  have hred : ∀ (ρ : Equiv.Perm (Fin 3)), x (ρ 0) ≠ 0 → x (ρ 2) ≠ 0 →
      fermatOmega ρ j (x (ρ 1) / x (ρ 0)) (x (ρ 2) / x (ρ 0)) *
        ((x' (ρ 1) * x (ρ 0) - x (ρ 1) * x' (ρ 0)) / x (ρ 0) ^ 2) =
      x j * (((ρ.sign : ℤ) : ℂ) * (x (ρ 0) * x' (ρ 1) - x (ρ 1) * x' (ρ 0)) /
        x (ρ 2) ^ 3) := by
    intro ρ h0 h2
    have hfv : fermatVec ρ (x (ρ 1) / x (ρ 0)) (x (ρ 2) / x (ρ 0)) j = x j / x (ρ 0) := by
      have hj : j = ρ (ρ.symm j) := (ρ.apply_symm_apply j).symm
      rw [hj]; generalize ρ.symm j = l; fin_cases l
      · simp [fermatVec, div_self h0]
      · simp [fermatVec]
      · simp [fermatVec]
    unfold fermatOmega; rw [hfv]
    field_simp [h0, h2]
  rw [hred σ hσ0 hσ2, hred τ hτ0 hτ2]
  congr 1
  by_cases hx2 : x 2 = 0
  · have hσ' : (x ∘ σ) 2 ≠ 0 := hσ2
    let y := x ∘ σ; let y' := x' ∘ σ
    have hyf : y 0 ^ 4 + y 1 ^ 4 + y 2 ^ 4 = 0 := by
      simpa [fermat, y] using (fermat_perm σ x).trans hf
    have hyf' : y 0 ^ 3 * y' 0 + y 1 ^ 3 * y' 1 + y 2 ^ 3 * y' 2 = 0 := by
      have hsum : ∑ i : Fin 3, x (σ i) ^ 3 * x' (σ i) = ∑ i : Fin 3, x i ^ 3 * x' i :=
        Fintype.sum_equiv σ _ _ (fun _ => rfl)
      simp only [Fin.sum_univ_three] at hsum
      simpa [y, y'] using hsum.trans hf'
    have h := perm_omega_eq_id (σ⁻¹ * τ) y y' hyf hyf' hσ' (by simpa [y] using hτ2)
    have hsg : (((σ⁻¹ * τ).sign : ℤ) : ℂ) = ((σ.sign : ℤ) : ℂ) * ((τ.sign : ℤ) : ℂ) := by
      rw [map_mul, map_inv, Units.val_mul, Int.units_inv_eq_self]; push_cast; ring
    have hinv : ((σ.sign : ℤ) : ℂ) * ((σ.sign : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or σ.sign with hs | hs <;> simp [hs]
    rw [hsg] at h
    simp only [y, y', Equiv.Perm.mul_apply, Function.comp_apply,
      Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
    rw [mul_div_assoc]
    calc ((σ.sign : ℤ) : ℂ) * ((x (σ 0) * x' (σ 1) - x (σ 1) * x' (σ 0)) / x (σ 2) ^ 3)
        = ((σ.sign : ℤ) : ℂ) * ((((σ.sign : ℤ) : ℂ) * ((τ.sign : ℤ) : ℂ)) *
            (x (τ 0) * x' (τ 1) - x (τ 1) * x' (τ 0)) / x (τ 2) ^ 3) := congrArg _ h.symm
      _ = ((σ.sign : ℤ) : ℂ) * ((σ.sign : ℤ) : ℂ) *
            (((τ.sign : ℤ) : ℂ) * (x (τ 0) * x' (τ 1) - x (τ 1) * x' (τ 0)) / x (τ 2) ^ 3) := by
            ring
      _ = _ := by rw [hinv, one_mul]
  · rw [perm_omega_eq_id σ x x' hf hf' hx2 hσ2, perm_omega_eq_id τ x x' hf hf' hx2 hτ2]

private lemma fermatChart_exists_primitive {q : fermatSet} (cd : FermatChartData q) (j : Fin 3) :
    ∃ G : ℂ → ℂ, ∀ u ∈ ball cd.u₀ cd.r,
      HasDerivAt G (fermatOmega cd.σ j u (quarticRoot cd.v₀ u)) u := by
  have hd : DifferentiableOn ℂ (fun u => fermatOmega cd.σ j u (quarticRoot cd.v₀ u))
      (ball cd.u₀ cd.r) := fun u hu => by
    have hqr : HasStrictDerivAt (quarticRoot cd.v₀) _ u :=
      hasStrictDerivAt_quarticRoot cd.hv₀
        (mem_slitPlane_of_norm_sub_one_lt (lt_trans (cd.hslit u hu) (by norm_num)))
    have hnum : DifferentiableAt ℂ (fun z => fermatVec cd.σ z (quarticRoot cd.v₀ z) j) u := by
      have hj : j = cd.σ (cd.σ.symm j) := (cd.σ.apply_symm_apply j).symm
      rw [hj]; generalize cd.σ.symm j = l; fin_cases l
      · simp [fermatVec]
      · simp [fermatVec]
      · simpa [fermatVec] using hqr.hasDerivAt.differentiableAt
    exact (((differentiableAt_const _).mul hnum).div (hqr.hasDerivAt.differentiableAt.pow 3)
      (pow_ne_zero 3 (quarticRoot_ne_zero (u := u) cd.hv₀))).differentiableWithinAt
  exact hd.isExactOn_ball

private lemma locallyConstant_primitive_diff {q₁ q₂ : fermatSet}
    (c₁ : FermatChartData q₁) (c₂ : FermatChartData q₂) (j : Fin 3)
    {G₁ G₂ : ℂ → ℂ}
    (hG₁ : ∀ u ∈ ball c₁.u₀ c₁.r, HasDerivAt G₁ (fermatOmega c₁.σ j u (quarticRoot c₁.v₀ u)) u)
    (hG₂ : ∀ u ∈ ball c₂.u₀ c₂.r, HasDerivAt G₂ (fermatOmega c₂.σ j u (quarticRoot c₂.v₀ u)) u)
    (x₀ : fermatSet) (hx₀ : x₀ ∈ c₁.openSet ∩ c₂.openSet) :
    ∃ W : Set fermatSet, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ c₁.openSet ∩ c₂.openSet ∧
      ∀ x ∈ W,
        G₁ (chartCoord (c₁.σ 0) x.1 (c₁.σ 1)) - G₂ (chartCoord (c₂.σ 0) x.1 (c₂.σ 1)) =
        G₁ (chartCoord (c₁.σ 0) x₀.1 (c₁.σ 1)) - G₂ (chartCoord (c₂.σ 0) x₀.1 (c₂.σ 1)) := by
  let u₁₀ := chartCoord (c₁.σ 0) x₀.1 (c₁.σ 1)
  have hu₁₀ : u₁₀ ∈ ball c₁.u₀ c₁.r := hx₀.1.2.1
  let par : ℂ → CP 2 := c₁.param
  have hopen_pre : IsOpen {u ∈ ball c₁.u₀ c₁.r |
      ∃ h : par u ∈ fermatSet, (⟨par u, h⟩ : fermatSet) ∈ c₂.openSet} := by
    have hsub : ContinuousOn (fun u : ball c₁.u₀ c₁.r =>
        (⟨c₁.param u.1, c₁.param_mem u.2⟩ : fermatSet)) univ :=
      (c₁.continuousOn_param.comp_continuous continuous_subtype_val (fun u => u.2)).subtype_mk _
        |>.continuousOn
    have ho : IsOpen ((fun u : ball c₁.u₀ c₁.r =>
        (⟨c₁.param u.1, c₁.param_mem u.2⟩ : fermatSet)) ⁻¹' c₂.openSet) :=
      c₂.isOpen_openSet.preimage (continuousOn_univ.mp hsub)
    have him := isOpen_ball.isOpenMap_subtype_val _ ho
    convert him using 1
    ext u; constructor
    · rintro ⟨hu, _, h2⟩; exact ⟨⟨u, hu⟩, h2, rfl⟩
    · rintro ⟨⟨u, hu⟩, h2, rfl⟩; exact ⟨hu, c₁.param_mem hu, h2⟩
  have hu₁₀_mem : u₁₀ ∈ {u ∈ ball c₁.u₀ c₁.r |
      ∃ h : par u ∈ fermatSet, (⟨par u, h⟩ : fermatSet) ∈ c₂.openSet} :=
    ⟨hu₁₀, c₁.param_mem hu₁₀, by
      have : (⟨par u₁₀, c₁.param_mem hu₁₀⟩ : fermatSet) = x₀ :=
        Subtype.ext (c₁.param_coord_eq hx₀.1)
      rw [this]; exact hx₀.2⟩
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_pre u₁₀ hu₁₀_mem
  let φ : ℂ → ℂ := fun u =>
    G₁ u - G₂ (fermatVec c₁.σ u (quarticRoot c₁.v₀ u) (c₂.σ 1) /
      fermatVec c₁.σ u (quarticRoot c₁.v₀ u) (c₂.σ 0))
  have hφ_deriv : ∀ u ∈ ball u₁₀ δ, HasDerivAt φ 0 u := fun u hu => by
    obtain ⟨hu1, hpm, hp2⟩ := hδ_sub hu
    set xv : ℂ → Fin 3 → ℂ := fun z => fermatVec c₁.σ z (quarticRoot c₁.v₀ z)
    have hqr := hasStrictDerivAt_quarticRoot c₁.hv₀
      (mem_slitPlane_of_norm_sub_one_lt (lt_trans (c₁.hslit u hu1) (by norm_num)))
    let v' : ℂ := -(u ^ 3 / quarticRoot c₁.v₀ u ^ 3)
    let x' : Fin 3 → ℂ := (![0, 1, v'] : Fin 3 → ℂ) ∘ c₁.σ.symm
    have hxd : ∀ i : Fin 3, HasDerivAt (fun z => xv z i) (x' i) u := fun i => by
      have hi : i = c₁.σ (c₁.σ.symm i) := (c₁.σ.apply_symm_apply i).symm
      rw [hi]; generalize c₁.σ.symm i = l
      match l with
      | 0 =>
        have hf0 : (fun z => xv z (c₁.σ 0)) = fun _ => 1 :=
          funext fun _ => fermatVec_apply_0 _ _ _
        have hd0 : x' (c₁.σ 0) = 0 := by simp [x']
        rw [hf0, hd0]; exact hasDerivAt_const u (1 : ℂ)
      | 1 =>
        have hf1 : (fun z => xv z (c₁.σ 1)) = fun z => z :=
          funext fun _ => fermatVec_apply_1 _ _ _
        have hd1 : x' (c₁.σ 1) = 1 := by simp [x']
        rw [hf1, hd1]; exact hasDerivAt_id u
      | 2 =>
        have hf2 : (fun z => xv z (c₁.σ 2)) = quarticRoot c₁.v₀ :=
          funext fun _ => fermatVec_apply_2 _ _ _
        have hd2 : x' (c₁.σ 2) = v' := by simp [x']
        rw [hf2, hd2]; exact hqr.hasDerivAt
    have hσ0 : xv u (c₁.σ 0) ≠ 0 := by simp [xv, fermatVec]
    have hσ2 : xv u (c₁.σ 2) ≠ 0 := by
      simp only [xv, fermatVec_apply_2]; exact quarticRoot_ne_zero c₁.hv₀
    have hτ0 : xv u (c₂.σ 0) ≠ 0 := (mem_chartOpen_iff (c₂.σ 0) _).mp hp2.1
    have hτ2 : xv u (c₂.σ 2) ≠ 0 := by
      have hc2 := c₂.coord2_eq hp2
      change (xv u (c₂.σ 0))⁻¹ * xv u (c₂.σ 2) = _ at hc2
      intro h0; rw [h0, mul_zero] at hc2
      exact quarticRoot_ne_zero c₂.hv₀ hc2.symm
    have hu2_eq : chartCoord (c₂.σ 0) (par u) (c₂.σ 1) = xv u (c₂.σ 1) / xv u (c₂.σ 0) := by
      change (xv u (c₂.σ 0))⁻¹ * xv u (c₂.σ 1) = _; ring
    have hv2_eq : quarticRoot c₂.v₀ (xv u (c₂.σ 1) / xv u (c₂.σ 0)) =
        xv u (c₂.σ 2) / xv u (c₂.σ 0) := by
      rw [← hu2_eq, ← c₂.coord2_eq hp2]
      change (xv u (c₂.σ 0))⁻¹ * xv u (c₂.σ 2) = _; ring
    have hu2_mem : xv u (c₂.σ 1) / xv u (c₂.σ 0) ∈ ball c₂.u₀ c₂.r := by
      rw [← hu2_eq]; exact hp2.2.1
    have hq_div : HasDerivAt (fun z => xv z (c₂.σ 1) / xv z (c₂.σ 0))
        ((x' (c₂.σ 1) * xv u (c₂.σ 0) - xv u (c₂.σ 1) * x' (c₂.σ 0)) / xv u (c₂.σ 0) ^ 2) u :=
      (hxd (c₂.σ 1)).div (hxd (c₂.σ 0)) hτ0
    have hG2' := (hG₂ _ hu2_mem).comp u hq_div
    rw [hv2_eq] at hG2'
    have hG1' := hG₁ u hu1
    have hdiff : HasDerivAt φ
        (fermatOmega c₁.σ j u (quarticRoot c₁.v₀ u) -
          fermatOmega c₂.σ j (xv u (c₂.σ 1) / xv u (c₂.σ 0)) (xv u (c₂.σ 2) / xv u (c₂.σ 0)) *
            ((x' (c₂.σ 1) * xv u (c₂.σ 0) - xv u (c₂.σ 1) * x' (c₂.σ 0)) / xv u (c₂.σ 0) ^ 2))
        u := hG1'.sub hG2'
    have hf : fermat (xv u) = 0 := (mem_fermatSet_iff (fermatVec_ne_zero _ _ _)).mp hpm
    have hf' : xv u 0 ^ 3 * x' 0 + xv u 1 ^ 3 * x' 1 + xv u 2 ^ 3 * x' 2 = 0 := by
      have hsum : ∑ i : Fin 3, (xv u (c₁.σ i) ^ 3 * x' (c₁.σ i) : ℂ) =
          ∑ i : Fin 3, (xv u i ^ 3 * x' i : ℂ) := Fintype.sum_equiv c₁.σ _ _ (fun _ => rfl)
      simp only [Fin.sum_univ_three] at hsum
      rw [← hsum]
      have hx'0 : x' (c₁.σ 0) = 0 := by simp [x']
      have hx'1 : x' (c₁.σ 1) = 1 := by simp [x']
      have hx'2 : x' (c₁.σ 2) = v' := by simp [x']
      rw [hx'0, hx'1, hx'2]
      simp only [xv, fermatVec_apply_0, fermatVec_apply_1, fermatVec_apply_2,
        mul_zero, zero_add, mul_one, v']
      have hqne := quarticRoot_ne_zero (u := u) c₁.hv₀
      field_simp [hqne]; ring
    have htr := fermatOmega_transition c₁.σ c₂.σ j hf hf' hσ0 hσ2 hτ0 hτ2
    have h1u : xv u (c₁.σ 1) / xv u (c₁.σ 0) = u := by simp [xv, fermatVec]
    have h1v : xv u (c₁.σ 2) / xv u (c₁.σ 0) = quarticRoot c₁.v₀ u := by simp [xv, fermatVec]
    have h1d : (x' (c₁.σ 1) * xv u (c₁.σ 0) - xv u (c₁.σ 1) * x' (c₁.σ 0)) /
        xv u (c₁.σ 0) ^ 2 = 1 := by simp [xv, x', fermatVec]
    rw [h1u, h1v, h1d, mul_one] at htr
    rwa [htr, sub_self] at hdiff
  have hφ_const : ∀ u ∈ ball u₁₀ δ, φ u = φ u₁₀ := fun u hu =>
    (convex_ball u₁₀ δ).is_const_of_fderivWithin_eq_zero
      (fun z hz =>
        ((hφ_deriv z hz).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen isOpen_ball hz,
          ((hφ_deriv z hz).hasFDerivAt.restrictScalars ℝ).fderiv]
        ext; simp)
      hu (mem_ball_self hδ)
  let W : Set fermatSet :=
    (c₁.openSet ∩ c₂.openSet) ∩
      (fun x : fermatSet => chartCoord (c₁.σ 0) x.1 (c₁.σ 1)) ⁻¹' ball u₁₀ δ
  have hW_open : IsOpen W := by
    have hcc : ContinuousOn (fun x : fermatSet => chartCoord (c₁.σ 0) x.1 (c₁.σ 1))
        (c₁.openSet ∩ c₂.openSet) :=
      (continuous_apply (c₁.σ 1)).continuousOn.comp
        ((continuousOn_chartCoord (c₁.σ 0)).comp continuous_subtype_val.continuousOn
          (fun _ h => h.1.1)) (mapsTo_univ _ _)
    exact hcc.isOpen_inter_preimage (c₁.isOpen_openSet.inter c₂.isOpen_openSet) isOpen_ball
  refine ⟨W, hW_open, ⟨hx₀, mem_ball_self hδ⟩, inter_subset_left, fun x hx => ?_⟩
  have heq_u : ∀ y : fermatSet, y ∈ c₁.openSet ∩ c₂.openSet →
      chartCoord (c₂.σ 0) y.1 (c₂.σ 1) =
        fermatVec c₁.σ (chartCoord (c₁.σ 0) y.1 (c₁.σ 1))
          (quarticRoot c₁.v₀ (chartCoord (c₁.σ 0) y.1 (c₁.σ 1))) (c₂.σ 1) /
        fermatVec c₁.σ (chartCoord (c₁.σ 0) y.1 (c₁.σ 1))
          (quarticRoot c₁.v₀ (chartCoord (c₁.σ 0) y.1 (c₁.σ 1))) (c₂.σ 0) := by
    intro y hy
    have hpy := c₁.param_coord_eq hy.1
    conv_lhs => rw [← hpy]; dsimp only [FermatChartData.param]
    rw [chartCoord_mk]
    change (fermatVec c₁.σ _ _ (c₂.σ 0))⁻¹ * fermatVec c₁.σ _ _ (c₂.σ 1) = _
    rw [div_eq_inv_mul]
  rw [heq_u x hx.1, heq_u x₀ hx₀]
  exact hφ_const _ hx.2

private lemma locallyConstant_eq_of_isConnected {α β : Type*} [TopologicalSpace α]
    {S : Set α} (hS : IsConnected S) {f : α → β}
    (hloc : ∀ x ∈ S, ∃ W : Set α, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W ∩ S, f y = f x)
    {a b : α} (ha : a ∈ S) (hb : b ∈ S) : f a = f b := by
  let A : Set α := {x ∈ S | f x = f a}
  have hsub : S ⊆ A := by
    have hopen : ∀ x ∈ A, ∃ W, IsOpen W ∧ x ∈ W ∧ W ∩ S ⊆ A := fun x hx => by
      obtain ⟨W, hWo, hxW, hW⟩ := hloc x hx.1
      exact ⟨W, hWo, hxW, fun y hy => ⟨hy.2, (hW y hy).trans hx.2⟩⟩
    have hopenC : ∀ x ∈ S \ A, ∃ W, IsOpen W ∧ x ∈ W ∧ W ∩ S ⊆ S \ A := fun x hx => by
      obtain ⟨W, hWo, hxW, hW⟩ := hloc x hx.1
      exact ⟨W, hWo, hxW, fun y hy => ⟨hy.2, fun hya => hx.2 ⟨hx.1, (hW y hy).symm.trans hya.2⟩⟩⟩
    choose W1 hW1o hW1m hW1s using hopen
    choose W2 hW2o hW2m hW2s using hopenC
    let U1 := ⋃ (x) (hx : x ∈ A), W1 x hx
    let U2 := ⋃ (x) (hx : x ∈ S \ A), W2 x hx
    have hU1o : IsOpen U1 := isOpen_iUnion fun x => isOpen_iUnion fun hx => hW1o x hx
    have hU2o : IsOpen U2 := isOpen_iUnion fun x => isOpen_iUnion fun hx => hW2o x hx
    have hcov : S ⊆ U1 ∪ U2 := fun x hx => by
      by_cases hxa : x ∈ A
      · exact Or.inl (mem_iUnion₂.mpr ⟨x, hxa, hW1m x hxa⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨x, ⟨hx, hxa⟩, hW2m x ⟨hx, hxa⟩⟩)
    intro b' hb'
    by_contra hb'A
    have hne1 : (S ∩ U1).Nonempty := ⟨a, ha, mem_iUnion₂.mpr ⟨a, ⟨ha, rfl⟩, hW1m a ⟨ha, rfl⟩⟩⟩
    have hne2 : (S ∩ U2).Nonempty :=
      ⟨b', hb', mem_iUnion₂.mpr ⟨b', ⟨hb', hb'A⟩, hW2m b' ⟨hb', hb'A⟩⟩⟩
    obtain ⟨x, hxS, hx1, hx2⟩ := hS.2 U1 U2 hU1o hU2o hcov hne1 hne2
    rcases mem_iUnion₂.mp hx1 with ⟨a1, ha1, hxa1⟩
    rcases mem_iUnion₂.mp hx2 with ⟨a2, ha2, hxa2⟩
    exact (hW2s a2 ha2 ⟨hxa2, hxS⟩).2 (hW1s a1 ha1 ⟨hxa1, hxS⟩)
  exact (hsub hb).2.symm

private structure HolCurveChart (Y : Type*) [TopologicalSpace Y] (y : Y) where
  u₀ : ℂ
  r : ℝ
  hr : 0 < r
  U : Set Y
  hUo : IsOpen U
  hyU : y ∈ U
  γ : ℂ → Y
  hγ0 : γ u₀ = y
  hγ_maps : MapsTo γ (ball u₀ r) U
  hγ_cont : ContinuousOn γ (ball u₀ r)
  hγ_open : ∀ V ⊆ ball u₀ r, IsOpen V → IsOpen (γ '' V)

private structure CompactHolCurve (Y : Type*) [TopologicalSpace Y] where
  compact : CompactSpace Y
  t2 : T2Space Y
  connected : IsConnected (univ : Set Y)
  chart : ∀ y : Y, HolCurveChart Y y

private def IsHolToFermat {Y : Type*} [TopologicalSpace Y] (hc : CompactHolCurve Y)
    (g : Y → fermatSet) : Prop :=
  Continuous g ∧
  ∀ (y : Y) (k : Fin 3), (g y).1 ∈ chartOpen k →
    ∃ δ > 0, δ ≤ (hc.chart y).r ∧
      ∀ z ∈ ball (hc.chart y).u₀ δ,
        (g ((hc.chart y).γ z)).1 ∈ chartOpen k ∧
        DifferentiableAt ℂ (fun w => chartCoord k (g ((hc.chart y).γ w)).1) z

private lemma eq_univ_of_clopen {α : Type*} [TopologicalSpace α] {A : Set α}
    (hc : IsPreconnected (univ : Set α)) (hne : A.Nonempty) (ho : IsOpen A) (hcl : IsClosed A) :
    A = univ := by
  rw [eq_univ_iff_forall]; intro x
  by_contra hx
  obtain ⟨a, ha⟩ := hne
  obtain ⟨y, _, hy1, hy2⟩ := hc A Aᶜ ho hcl.isOpen_compl (fun z _ => em (z ∈ A))
    ⟨a, mem_univ a, ha⟩ ⟨x, mem_univ x, hx⟩
  exact hy2 hy1

private lemma holomorphic_const_of_compactHolCurve {Y : Type*} [TopologicalSpace Y]
    (hc : CompactHolCurve Y) (h : Y → ℂ) (hcont : Continuous h)
    (hhol : ∀ y : Y, ∃ δ > 0, δ ≤ (hc.chart y).r ∧
      DifferentiableOn ℂ (fun z => h ((hc.chart y).γ z)) (ball (hc.chart y).u₀ δ)) :
    ∀ y₁ y₂ : Y, h y₁ = h y₂ := by
  have : CompactSpace Y := hc.compact
  have : T2Space Y := hc.t2
  obtain ⟨y₀, _⟩ := hc.connected.1
  obtain ⟨yₘ, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨y₀, mem_univ _⟩ hcont.norm.continuousOn
  let A : Set Y := {y | h y = h yₘ}
  have hAc : IsClosed A := isClosed_eq hcont continuous_const
  have hAo : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨δ, hδ, hδr, hdiff⟩ := hhol y
    have heq : EqOn (fun z => h ((hc.chart y).γ z)) (Function.const ℂ (h ((hc.chart y).γ
        (hc.chart y).u₀))) (ball (hc.chart y).u₀ δ) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball _ _).isPreconnected
        isOpen_ball hdiff (mem_ball_self hδ) fun z _ => by
          show ‖h ((hc.chart y).γ z)‖ ≤ ‖h ((hc.chart y).γ (hc.chart y).u₀)‖
          rw [(hc.chart y).hγ0, hy]
          exact hmax (mem_univ _)
    refine ⟨(hc.chart y).γ '' ball (hc.chart y).u₀ δ, ?_,
      (hc.chart y).hγ_open _ (ball_subset_ball hδr) isOpen_ball,
      ⟨(hc.chart y).u₀, mem_ball_self hδ, (hc.chart y).hγ0⟩⟩
    rintro _ ⟨z, hz, rfl⟩
    show h ((hc.chart y).γ z) = h yₘ
    exact (heq hz).trans (by dsimp only [Function.const_apply]; rw [(hc.chart y).hγ0, hy])
  have hAu : A = univ :=
    eq_univ_of_clopen hc.connected.isPreconnected ⟨yₘ, rfl⟩ hAo hAc
  intro y₁ y₂
  have h1 : y₁ ∈ A := hAu ▸ mem_univ y₁
  have h2 : y₂ ∈ A := hAu ▸ mem_univ y₂
  exact h1.trans h2.symm

private lemma fermat_family_rigid {Y : Type*} [TopologicalSpace Y]
    (hc : CompactHolCurve Y) (f : Y × unitInterval → fermatSet)
    (hf_cont : Continuous f)
    (hf_hol : ∀ t : unitInterval, IsHolToFermat hc (fun y => f (y, t)))
    (hf_nc : ∃ y₁ y₂ : Y, f (y₁, 0) ≠ f (y₂, 0)) :
    ∀ (y : Y) (t : unitInterval), f (y, t) = f (y, 0) := by
  have : CompactSpace Y := hc.compact
  have : T2Space Y := hc.t2
  have : T2Space (CP 2) := t2Space_CP 2
  let _ : ∀ q : fermatSet, FermatChartData q := fun q => (exists_fermatChart q).some
  let cd (q : fermatSet) : FermatChartData q := (exists_fermatChart q).some
  let prim (q : fermatSet) (j : Fin 3) : ℂ → ℂ :=
    (fermatChart_exists_primitive (cd q) j).choose
  have hprim : ∀ q j u, u ∈ ball (cd q).u₀ (cd q).r →
      HasDerivAt (prim q j) (fermatOmega (cd q).σ j u (quarticRoot (cd q).v₀ u)) u :=
    fun q j => (fermatChart_exists_primitive (cd q) j).choose_spec
  let A : Set unitInterval := {t | ∀ y : Y, f (y, t) = f (y, 0)}
  have hAc : IsClosed A := by
    have heq : A = ⋂ y : Y, {t : unitInterval | f (y, t) = f (y, 0)} := by ext t; simp [A]
    rw [heq]
    exact isClosed_iInter fun y =>
      isClosed_eq (hf_cont.comp (continuous_const.prodMk continuous_id)) continuous_const
  have hAo : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    intro t₀ ht₀
    -- Tube lemma around Y × {t₀} using the open cover {(cd q).openSet}
    have hcover : ∀ y : Y, ∃ (Vy : Set Y) (Ty : Set unitInterval) (q : fermatSet),
        IsOpen Vy ∧ y ∈ Vy ∧ IsOpen Ty ∧ t₀ ∈ Ty ∧
        ∀ y' ∈ Vy, ∀ t' ∈ Ty, f (y', t') ∈ (cd q).openSet := fun y => by
      let q := f (y, t₀)
      have ho : IsOpen (f ⁻¹' (cd q).openSet) := (cd q).isOpen_openSet.preimage hf_cont
      obtain ⟨Vy, Ty, hVyo, hTyo, hyVy, htTy, hsub⟩ :=
        isOpen_prod_iff.mp ho y t₀ (cd q).mem_openSet_self
      exact ⟨Vy, Ty, q, hVyo, hyVy, hTyo, htTy, fun y' hy' t' ht' => hsub (mk_mem_prod hy' ht')⟩
    choose Vy Ty qy hVyo hVym hTyo hTym hVyTy using hcover
    obtain ⟨s, hs⟩ :=
      isCompact_univ.elim_finite_subcover Vy hVyo (fun y _ => mem_iUnion.mpr ⟨y, hVym y⟩)
    let T0 : Set unitInterval := ⋂ y ∈ s, Ty y
    have hT0o : IsOpen T0 := isOpen_biInter_finset fun y _ => hTyo y
    have hT0m : t₀ ∈ T0 := mem_biInter fun y _ => hTym y
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hT0o t₀ hT0m
    refine ⟨ball t₀ δ, ?_, isOpen_ball, mem_ball_self hδ⟩
    intro t ht y_arg
    have hseg_in : ∀ y : Y, ∃ q : fermatSet, ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧
        ∀ y' ∈ W, ∀ τ : unitInterval, τ ∈ ball t₀ δ → f (y', τ) ∈ (cd q).openSet := fun y => by
      obtain ⟨yi, hyi, hyV⟩ := mem_iUnion₂.mp (hs (mem_univ y))
      exact ⟨qy yi, Vy yi, hVyo yi, hyV, fun y' hy' τ hτ =>
        hVyTy yi y' hy' τ (Set.mem_iInter₂.mp (hδ_sub hτ) yi hyi)⟩
    let qOf (y : Y) : fermatSet := (hseg_in y).choose
    let seg : Set unitInterval := {τ | min (t₀ : ℝ) t ≤ τ ∧ (τ : ℝ) ≤ max (t₀ : ℝ) t}
    have hseg_conn : IsConnected seg := by
      have hsub_u : Icc (min (t₀ : ℝ) t) (max (t₀ : ℝ) t) ⊆ Icc 0 1 := by
        intro r hr
        exact ⟨le_trans (le_min t₀.2.1 t.2.1) hr.1, le_trans hr.2 (max_le t₀.2.2 t.2.2)⟩
      let emb : ℝ → unitInterval := fun r =>
        ⟨max 0 (min 1 r), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hemb_cont : Continuous emb :=
        (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
      have heq : seg = emb '' Icc (min (t₀ : ℝ) t) (max (t₀ : ℝ) t) := by
        ext τ; constructor
        · intro hτ
          refine ⟨τ.1, hτ, Subtype.ext ?_⟩
          simp [emb, min_eq_right τ.2.2, max_eq_right τ.2.1]
        · rintro ⟨r, hr, rfl⟩
          have hru := hsub_u hr
          change min (t₀ : ℝ) t ≤ max 0 (min 1 r) ∧ max 0 (min 1 r) ≤ max (t₀ : ℝ) t
          rwa [min_eq_right hru.2, max_eq_right hru.1]
      rw [heq]
      exact (isConnected_Icc (min_le_max : min (t₀ : ℝ) t ≤ max (t₀ : ℝ) t)).image emb
        hemb_cont.continuousOn
    have hseg_ball : seg ⊆ ball t₀ δ := fun τ hτ => by
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
      have ht_d : |(t : ℝ) - t₀| < δ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using mem_ball.mp ht
      rw [abs_lt] at ht_d ⊢
      dsimp only [seg] at hτ
      rcases le_total (t₀ : ℝ) t with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hτ
        constructor <;> linarith [ht_d.1, ht_d.2, hτ.1, hτ.2]
      · rw [min_eq_right hle, max_eq_left hle] at hτ
        constructor <;> linarith [ht_d.1, ht_d.2, hτ.1, hτ.2]
    have ht0_seg : t₀ ∈ seg := ⟨min_le_left _ _, le_max_left _ _⟩
    have ht_seg : t ∈ seg := ⟨min_le_right _ _, le_max_right _ _⟩
    have hwell : ∀ (y : Y) (q₁ q₂ : fermatSet) (j : Fin 3),
        (∀ τ ∈ seg, f (y, τ) ∈ (cd q₁).openSet) →
        (∀ τ ∈ seg, f (y, τ) ∈ (cd q₂).openSet) →
        prim q₁ j (chartCoord ((cd q₁).σ 0) (f (y, t)).1 ((cd q₁).σ 1)) -
          prim q₁ j (chartCoord ((cd q₁).σ 0) (f (y, t₀)).1 ((cd q₁).σ 1)) =
        prim q₂ j (chartCoord ((cd q₂).σ 0) (f (y, t)).1 ((cd q₂).σ 1)) -
          prim q₂ j (chartCoord ((cd q₂).σ 0) (f (y, t₀)).1 ((cd q₂).σ 1)) := by
      intro y q₁ q₂ j h1 h2
      let img := (fun τ : unitInterval => f (y, τ)) '' seg
      have himg_conn : IsConnected img :=
        hseg_conn.image _ (hf_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
      have hloc : ∀ x ∈ img, ∃ W : Set fermatSet, IsOpen W ∧ x ∈ W ∧
          ∀ z ∈ W ∩ img,
            prim q₁ j (chartCoord ((cd q₁).σ 0) z.1 ((cd q₁).σ 1)) -
              prim q₂ j (chartCoord ((cd q₂).σ 0) z.1 ((cd q₂).σ 1)) =
            prim q₁ j (chartCoord ((cd q₁).σ 0) x.1 ((cd q₁).σ 1)) -
              prim q₂ j (chartCoord ((cd q₂).σ 0) x.1 ((cd q₂).σ 1)) := by
        rintro _ ⟨τ, hτ, rfl⟩
        obtain ⟨W, hWo, hxW, _, hWeq⟩ :=
          locallyConstant_primitive_diff (cd q₁) (cd q₂) j (hprim q₁ j) (hprim q₂ j)
            (f (y, τ)) ⟨h1 τ hτ, h2 τ hτ⟩
        exact ⟨W, hWo, hxW, fun z hz => hWeq z hz.1⟩
      have heq := locallyConstant_eq_of_isConnected himg_conn hloc
        ⟨t, ht_seg, rfl⟩ ⟨t₀, ht0_seg, rfl⟩
      linear_combination heq
    -- Define the 3 global holomorphic difference functions h j : Y → ℂ
    let h (j : Fin 3) (y : Y) : ℂ :=
      prim (qOf y) j (chartCoord ((cd (qOf y)).σ 0) (f (y, t)).1 ((cd (qOf y)).σ 1)) -
      prim (qOf y) j (chartCoord ((cd (qOf y)).σ 0) (f (y, t₀)).1 ((cd (qOf y)).σ 1))
    have hh_loc : ∀ (j : Fin 3) (y : Y), ∃ (q : fermatSet) (W : Set Y),
        IsOpen W ∧ y ∈ W ∧
        (∀ y' ∈ W, f (y', t) ∈ (cd q).openSet ∧ f (y', t₀) ∈ (cd q).openSet) ∧
        ∀ y' ∈ W, h j y' =
          prim q j (chartCoord ((cd q).σ 0) (f (y', t)).1 ((cd q).σ 1)) -
          prim q j (chartCoord ((cd q).σ 0) (f (y', t₀)).1 ((cd q).σ 1)) := by
      intro j y
      obtain ⟨q, W, hWo, hyW, hWq⟩ := hseg_in y
      refine ⟨q, W, hWo, hyW, fun y' hy' => ⟨hWq y' hy' t ht, hWq y' hy' t₀ (mem_ball_self hδ)⟩,
        fun y' hy' => ?_⟩
      obtain ⟨W', _, hy'W', hW'q⟩ := (hseg_in y').choose_spec
      exact hwell y' (qOf y') q j
        (fun τ hτ => hW'q y' hy'W' τ (hseg_ball hτ))
        (fun τ hτ => hWq y' hy' τ (hseg_ball hτ))
    have hh_const : ∀ (j : Fin 3) (y₁ y₂ : Y), h j y₁ = h j y₂ := fun j => by
      apply holomorphic_const_of_compactHolCurve hc (h j)
      · rw [continuous_iff_continuousAt]; intro y
        obtain ⟨q, W, hWo, hyW, hWin, hWeq⟩ := hh_loc j y
        have hct : ContinuousAt (fun y' =>
            prim q j (chartCoord ((cd q).σ 0) (f (y', t)).1 ((cd q).σ 1))) y := by
          have hf1 : ContinuousAt (fun y' => (f (y', t)).1) y :=
            (continuous_subtype_val.comp
              (hf_cont.comp (continuous_id.prodMk continuous_const))).continuousAt
          have hc1 : ContinuousAt (chartCoord ((cd q).σ 0)) (f (y, t)).1 :=
            (continuousOn_chartCoord ((cd q).σ 0)).continuousAt
              ((isOpen_chartOpen _).mem_nhds (hWin y hyW).1.1)
          have h1 : ContinuousAt (fun y' => chartCoord ((cd q).σ 0) (f (y', t)).1 ((cd q).σ 1)) y :=
            ContinuousAt.comp (continuous_apply ((cd q).σ 1)).continuousAt
              (ContinuousAt.comp hc1 hf1)
          exact ContinuousAt.comp (hprim q j _ (hWin y hyW).1.2.1).continuousAt h1
        have hct0 : ContinuousAt (fun y' =>
            prim q j (chartCoord ((cd q).σ 0) (f (y', t₀)).1 ((cd q).σ 1))) y := by
          have hf1 : ContinuousAt (fun y' => (f (y', t₀)).1) y :=
            (continuous_subtype_val.comp
              (hf_cont.comp (continuous_id.prodMk continuous_const))).continuousAt
          have hc1 : ContinuousAt (chartCoord ((cd q).σ 0)) (f (y, t₀)).1 :=
            (continuousOn_chartCoord ((cd q).σ 0)).continuousAt
              ((isOpen_chartOpen _).mem_nhds (hWin y hyW).2.1)
          have h1 : ContinuousAt
              (fun y' => chartCoord ((cd q).σ 0) (f (y', t₀)).1 ((cd q).σ 1)) y :=
            ContinuousAt.comp (continuous_apply ((cd q).σ 1)).continuousAt
              (ContinuousAt.comp hc1 hf1)
          exact ContinuousAt.comp (hprim q j _ (hWin y hyW).2.2.1).continuousAt h1
        exact (hct.sub hct0).congr (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨W, hWo.mem_nhds hyW, fun y' hy' => (hWeq y' hy').symm⟩)
      · intro y
        obtain ⟨q, W, hWo, hyW, hWin, hWeq⟩ := hh_loc j y
        obtain ⟨δ₁, hδ₁, hδ₁r, hhol₁⟩ := (hf_hol t).2 y ((cd q).σ 0) (hWin y hyW).1.1
        obtain ⟨δ₂, hδ₂, hδ₂r, hhol₂⟩ := (hf_hol t₀).2 y ((cd q).σ 0) (hWin y hyW).2.1
        have hpre : IsOpen {z ∈ ball (hc.chart y).u₀ (hc.chart y).r | (hc.chart y).γ z ∈ W} := by
          have ho : IsOpen ((fun z : ball (hc.chart y).u₀ (hc.chart y).r =>
              (hc.chart y).γ z.1) ⁻¹' W) :=
            hWo.preimage (continuousOn_univ.mp
              ((hc.chart y).hγ_cont.comp_continuous continuous_subtype_val (fun z => z.2)
                |>.continuousOn))
          convert isOpen_ball.isOpenMap_subtype_val _ ho using 1
          ext z; constructor
          · rintro ⟨hz, hzw⟩; exact ⟨⟨z, hz⟩, hzw, rfl⟩
          · rintro ⟨⟨z, hz⟩, hzw, rfl⟩; exact ⟨hz, hzw⟩
        obtain ⟨δ₃, hδ₃, hδ₃sub⟩ := Metric.isOpen_iff.mp hpre (hc.chart y).u₀
          ⟨mem_ball_self (hc.chart y).hr, by rw [(hc.chart y).hγ0]; exact hyW⟩
        let δm := min δ₁ (min δ₂ δ₃)
        refine ⟨δm, lt_min hδ₁ (lt_min hδ₂ hδ₃), le_trans (min_le_left _ _) hδ₁r, fun z hz => ?_⟩
        have hz1 : z ∈ ball (hc.chart y).u₀ δ₁ :=
          ball_subset_ball (min_le_left _ _) hz
        have hz2 : z ∈ ball (hc.chart y).u₀ δ₂ :=
          ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hz
        have hz3 : z ∈ ball (hc.chart y).u₀ δ₃ :=
          ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hz
        have hγW : ∀ w ∈ ball (hc.chart y).u₀ δm, (hc.chart y).γ w ∈ W := fun w hw =>
          (hδ₃sub (ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hw)).2
        have hd1 : DifferentiableAt ℂ (fun w =>
            prim q j (chartCoord ((cd q).σ 0) (f ((hc.chart y).γ w, t)).1 ((cd q).σ 1))) z :=
          (hprim q j _ (hWin _ (hγW z hz)).1.2.1).differentiableAt.comp z
            ((differentiableAt_pi.mp (hhol₁ z hz1).2) ((cd q).σ 1))
        have hd2 : DifferentiableAt ℂ (fun w =>
            prim q j (chartCoord ((cd q).σ 0) (f ((hc.chart y).γ w, t₀)).1 ((cd q).σ 1))) z :=
          (hprim q j _ (hWin _ (hγW z hz)).2.2.1).differentiableAt.comp z
            ((differentiableAt_pi.mp (hhol₂ z hz2).2) ((cd q).σ 1))
        have heq_nhds : (fun w => h j ((hc.chart y).γ w)) =ᶠ[𝓝 z]
            fun w => prim q j (chartCoord ((cd q).σ 0) (f ((hc.chart y).γ w, t)).1 ((cd q).σ 1)) -
              prim q j (chartCoord ((cd q).σ 0) (f ((hc.chart y).γ w, t₀)).1 ((cd q).σ 1)) :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨ball (hc.chart y).u₀ δm, isOpen_ball.mem_nhds hz, fun w hw => hWeq _ (hγW w hw)⟩
        exact ((hd1.sub hd2).congr_of_eventuallyEq heq_nhds).differentiableWithinAt
    -- Find a point y₁ where derivative of f(-, t₀) is nonzero (since f(-, 0) is non-constant)
    have hex_reg : ∃ (y₁ : Y) (q : fermatSet) (z₁ : ℂ) (ρ : ℝ), 0 < ρ ∧
        ball z₁ ρ ⊆ ball (hc.chart y₁).u₀ (hc.chart y₁).r ∧
        (∀ z ∈ ball z₁ ρ, f ((hc.chart y₁).γ z, t) ∈ (cd q).openSet ∧
          f ((hc.chart y₁).γ z, t₀) ∈ (cd q).openSet ∧
          f ((hc.chart y₁).γ z, t) = f ((hc.chart y₁).γ z, t₀)) := by
      by_contra hno
      -- If derivative vanishes everywhere, f(-, t₀) is locally constant, contradicting hf_nc
      have hloc_c : ∀ y : Y, ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧
          ∀ y' ∈ W, f (y', t₀) = f (y, t₀) := fun y => by
        obtain ⟨q, W, hWo, hyW, hWq⟩ := hseg_in y
        have hWin : ∀ y' ∈ W, f (y', t) ∈ (cd q).openSet ∧ f (y', t₀) ∈ (cd q).openSet :=
          fun y' hy' => ⟨hWq y' hy' t ht, hWq y' hy' t₀ (mem_ball_self hδ)⟩
        obtain ⟨δ₁, hδ₁, hδ₁r, hhol₁⟩ := (hf_hol t).2 y ((cd q).σ 0) (hWin y hyW).1.1
        obtain ⟨δ₂, hδ₂, hδ₂r, hhol₂⟩ := (hf_hol t₀).2 y ((cd q).σ 0) (hWin y hyW).2.1
        have hpre : IsOpen {z ∈ ball (hc.chart y).u₀ (hc.chart y).r | (hc.chart y).γ z ∈ W} := by
          have ho : IsOpen ((fun z : ball (hc.chart y).u₀ (hc.chart y).r =>
              (hc.chart y).γ z.1) ⁻¹' W) :=
            hWo.preimage (continuousOn_univ.mp
              ((hc.chart y).hγ_cont.comp_continuous continuous_subtype_val (fun z => z.2)
                |>.continuousOn))
          convert isOpen_ball.isOpenMap_subtype_val _ ho using 1
          ext z; constructor
          · rintro ⟨hz, hzw⟩; exact ⟨⟨z, hz⟩, hzw, rfl⟩
          · rintro ⟨⟨z, hz⟩, hzw, rfl⟩; exact ⟨hz, hzw⟩
        obtain ⟨δ₃, hδ₃, hδ₃sub⟩ := Metric.isOpen_iff.mp hpre (hc.chart y).u₀
          ⟨mem_ball_self (hc.chart y).hr, by rw [(hc.chart y).hγ0]; exact hyW⟩
        let δm := min δ₁ (min δ₂ δ₃)
        have hδm : 0 < δm := lt_min hδ₁ (lt_min hδ₂ hδ₃)
        let u_t : ℂ → ℂ := fun z => chartCoord ((cd q).σ 0) (f ((hc.chart y).γ z, t)).1 ((cd q).σ 1)
        let u_0 : ℂ → ℂ := fun z =>
          chartCoord ((cd q).σ 0) (f ((hc.chart y).γ z, t₀)).1 ((cd q).σ 1)
        have hd_zero : ∀ z ∈ ball (hc.chart y).u₀ δm, deriv u_0 z = 0 := fun z hz => by
          by_contra hne
          have hdu0_cont : ContinuousOn (deriv u_0) (ball (hc.chart y).u₀ δm) := by
            have hu0_diff : DifferentiableOn ℂ u_0 (ball (hc.chart y).u₀ δm) := fun w hw =>
              ((differentiableAt_pi.mp (hhol₂ w (ball_subset_ball
                (le_trans (min_le_right _ _) (min_le_left _ _)) hw)).2)
                ((cd q).σ 1)).differentiableWithinAt
            exact (hu0_diff.deriv isOpen_ball).continuousOn
          obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp
            ((isOpen_ne.preimage (continuousOn_univ.mp
              (hdu0_cont.comp_continuous continuous_subtype_val (fun w => w.2) |>.continuousOn)))
              |> fun ho => isOpen_ball.isOpenMap_subtype_val _ ho)
            z ⟨⟨z, hz⟩, hne, rfl⟩
          apply hno
          refine ⟨y, q, z, ρ, hρ, ?_, fun w hw => ?_⟩
          · intro w hw
            rcases hρ_sub hw with ⟨⟨_, hwm⟩, _, rfl⟩
            exact ball_subset_ball (le_trans (min_le_left _ _) hδ₁r) hwm
          · rcases hρ_sub hw with ⟨⟨w, hwm⟩, hdw_ne, rfl⟩
            have hγw : (hc.chart y).γ w ∈ W :=
              (hδ₃sub (ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hwm)).2
            refine ⟨(hWin _ hγw).1, (hWin _ hγw).2, ?_⟩
            have hω_eq : ∀ j : Fin 3,
                fermatOmega (cd q).σ j (u_t w) (quarticRoot (cd q).v₀ (u_t w)) * deriv u_t w =
                fermatOmega (cd q).σ j (u_0 w) (quarticRoot (cd q).v₀ (u_0 w)) * deriv u_0 w := by
              intro j
              have hdt : HasDerivAt u_t (deriv u_t w) w :=
                ((differentiableAt_pi.mp (hhol₁ w (ball_subset_ball (min_le_left _ _) hwm)).2)
                  ((cd q).σ 1)).hasDerivAt
              have hd0 : HasDerivAt u_0 (deriv u_0 w) w :=
                ((differentiableAt_pi.mp (hhol₂ w (ball_subset_ball
                  (le_trans (min_le_right _ _) (min_le_left _ _)) hwm)).2)
                  ((cd q).σ 1)).hasDerivAt
              have hcomp_d := ((hprim q j _ (hWin _ hγw).1.2.1).comp w hdt).sub
                ((hprim q j _ (hWin _ hγw).2.2.1).comp w hd0)
              have hcst : (fun s => prim q j (u_t s) - prim q j (u_0 s)) =ᶠ[𝓝 w]
                  fun _ => h j y := by
                filter_upwards [isOpen_ball.mem_nhds hwm] with s hs
                have hγs : (hc.chart y).γ s ∈ W :=
                  (hδ₃sub (ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hs)).2
                have hseq : h j ((hc.chart y).γ s) = prim q j (u_t s) - prim q j (u_0 s) := by
                  obtain ⟨Ws, _, hγsWs, hWsq⟩ := (hseg_in ((hc.chart y).γ s)).choose_spec
                  exact hwell ((hc.chart y).γ s) (qOf ((hc.chart y).γ s)) q j
                    (fun τ hτ => hWsq _ hγsWs τ (hseg_ball hτ))
                    (fun τ hτ => hWq _ hγs τ (hseg_ball hτ))
                rw [← hseq, hh_const j ((hc.chart y).γ s) y]
              have h0 := (hasDerivAt_const w (h j y)).congr_of_eventuallyEq hcst
              exact sub_eq_zero.mp (hcomp_d.unique h0)
            have h0eq := hω_eq ((cd q).σ 0)
            have h1eq := hω_eq ((cd q).σ 1)
            simp only [fermatOmega, fermatVec_apply_0, fermatVec_apply_1, mul_one] at h0eq h1eq
            have hsg_ne : (((cd q).σ.sign : ℤ) : ℂ) ≠ 0 := by
              rcases Int.units_eq_one_or (cd q).σ.sign with hs | hs <;> simp [hs]
            have hfac_ne : (((cd q).σ.sign : ℤ) : ℂ) /
                quarticRoot (cd q).v₀ (u_0 w) ^ 3 * deriv u_0 w ≠ 0 :=
              mul_ne_zero (div_ne_zero hsg_ne
                (pow_ne_zero 3 (quarticRoot_ne_zero (cd q).hv₀))) hdw_ne
            have hu_eq : u_t w = u_0 w := by
              have hmul : (((cd q).σ.sign : ℤ) : ℂ) /
                  quarticRoot (cd q).v₀ (u_0 w) ^ 3 * deriv u_0 w * u_t w =
                (((cd q).σ.sign : ℤ) : ℂ) /
                  quarticRoot (cd q).v₀ (u_0 w) ^ 3 * deriv u_0 w * u_0 w := by
                calc _ = ((((cd q).σ.sign : ℤ) : ℂ) /
                        quarticRoot (cd q).v₀ (u_t w) ^ 3 * deriv u_t w) * u_t w := by rw [← h0eq]
                  _ = (((cd q).σ.sign : ℤ) : ℂ) * u_t w /
                        quarticRoot (cd q).v₀ (u_t w) ^ 3 * deriv u_t w := by ring
                  _ = (((cd q).σ.sign : ℤ) : ℂ) * u_0 w /
                        quarticRoot (cd q).v₀ (u_0 w) ^ 3 * deriv u_0 w := h1eq
                  _ = _ := by ring
              exact mul_left_cancel₀ hfac_ne hmul
            apply Subtype.ext
            rw [← (cd q).param_coord_eq (hWin _ hγw).1, ← (cd q).param_coord_eq (hWin _ hγw).2]
            exact congrArg (cd q).param hu_eq
        have hu0_const : ∀ z ∈ ball (hc.chart y).u₀ δm, u_0 z = u_0 (hc.chart y).u₀ := fun z hz =>
          (convex_ball _ _).is_const_of_fderivWithin_eq_zero
            (fun w hw => by
              have hdw := (differentiableAt_pi.mp (hhol₂ w (ball_subset_ball
                (le_trans (min_le_right _ _) (min_le_left _ _)) hw)).2) ((cd q).σ 1)
              exact (hdw.hasDerivAt.hasFDerivAt.restrictScalars ℝ
                ).differentiableAt.differentiableWithinAt)
            (fun w hw => by
              rw [fderivWithin_of_isOpen isOpen_ball hw]
              have hd : HasDerivAt u_0 0 w := by
                rw [← hd_zero w hw]
                exact ((differentiableAt_pi.mp (hhol₂ w (ball_subset_ball
                  (le_trans (min_le_right _ _) (min_le_left _ _)) hw)).2)
                  ((cd q).σ 1)).hasDerivAt
              rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]; ext; simp)
            hz (mem_ball_self hδm)
        refine ⟨(hc.chart y).γ '' ball (hc.chart y).u₀ δm,
          (hc.chart y).hγ_open _ (ball_subset_ball (le_trans (min_le_left _ _) hδ₁r)) isOpen_ball,
          ⟨(hc.chart y).u₀, mem_ball_self hδm, (hc.chart y).hγ0⟩, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        have hγz : (hc.chart y).γ z ∈ W :=
          (hδ₃sub (ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hz)).2
        apply Subtype.ext
        rw [← (cd q).param_coord_eq (hWin _ hγz).2, ← (cd q).param_coord_eq (hWin y hyW).2]
        have := hu0_const z hz
        dsimp only [u_0] at this
        rw [(hc.chart y).hγ0] at this
        exact congrArg (cd q).param this
      obtain ⟨y₁, y₂, hne⟩ := hf_nc
      have := locallyConstant_eq_of_isConnected hc.connected
        (fun y _ => by
          obtain ⟨W, hWo, hyW, hW⟩ := hloc_c y
          exact ⟨W, hWo, hyW, fun z hz => hW z hz.1⟩)
        (mem_univ y₁) (mem_univ y₂)
      rw [ht₀ y₁, ht₀ y₂] at this
      exact hne this
    -- Extend equality from nonempty open set to all of connected Y via 1D identity theorem
    let Z : Set Y := {y | f (y, t) = f (y, t₀)}
    have hZc : IsClosed Z := isClosed_eq
      (hf_cont.comp (continuous_id.prodMk continuous_const))
      (hf_cont.comp (continuous_id.prodMk continuous_const))
    have hZi_ne : (interior Z).Nonempty := by
      obtain ⟨y₁, q, z₁, ρ, hρ, hρ_sub, hρ_eq⟩ := hex_reg
      refine ⟨(hc.chart y₁).γ z₁, mem_interior.mpr ⟨(hc.chart y₁).γ '' ball z₁ ρ, ?_,
        (hc.chart y₁).hγ_open _ hρ_sub isOpen_ball, ⟨z₁, mem_ball_self hρ, rfl⟩⟩⟩
      rintro _ ⟨z, hz, rfl⟩; exact (hρ_eq z hz).2.2
    have hZi_cl : IsClosed (interior Z) := by
      rw [← closure_subset_iff_isClosed]
      intro y hy
      have hyZ : y ∈ Z := hZc.closure_subset (closure_mono interior_subset hy)
      let q := f (y, t₀)
      have hyt : f (y, t) ∈ (cd q).openSet := by
        show f (y, t) ∈ _; rw [hyZ]; exact (cd q).mem_openSet_self
      have hyt0 : f (y, t₀) ∈ (cd q).openSet := (cd q).mem_openSet_self
      obtain ⟨δ₁, hδ₁, hδ₁r, hhol₁⟩ := (hf_hol t).2 y ((cd q).σ 0) hyt.1
      obtain ⟨δ₂, hδ₂, hδ₂r, hhol₂⟩ := (hf_hol t₀).2 y ((cd q).σ 0) hyt0.1
      let W0 : Set Y := (fun y' => f (y', t)) ⁻¹' (cd q).openSet ∩
        (fun y' => f (y', t₀)) ⁻¹' (cd q).openSet
      have hW0o : IsOpen W0 :=
        ((cd q).isOpen_openSet.preimage
          (hf_cont.comp (continuous_id.prodMk continuous_const))).inter
        ((cd q).isOpen_openSet.preimage (hf_cont.comp (continuous_id.prodMk continuous_const)))
      have hpre : IsOpen {z ∈ ball (hc.chart y).u₀ (hc.chart y).r | (hc.chart y).γ z ∈ W0} := by
        have ho : IsOpen ((fun z : ball (hc.chart y).u₀ (hc.chart y).r =>
            (hc.chart y).γ z.1) ⁻¹' W0) :=
          hW0o.preimage (continuousOn_univ.mp
            ((hc.chart y).hγ_cont.comp_continuous continuous_subtype_val (fun z => z.2)
              |>.continuousOn))
        convert isOpen_ball.isOpenMap_subtype_val _ ho using 1
        ext z; constructor
        · rintro ⟨hz, hzw⟩; exact ⟨⟨z, hz⟩, hzw, rfl⟩
        · rintro ⟨⟨z, hz⟩, hzw, rfl⟩; exact ⟨hz, hzw⟩
      obtain ⟨δ₃, hδ₃, hδ₃sub⟩ := Metric.isOpen_iff.mp hpre (hc.chart y).u₀
        ⟨mem_ball_self (hc.chart y).hr, by rw [(hc.chart y).hγ0]; exact ⟨hyt, hyt0⟩⟩
      let δm := min δ₁ (min δ₂ δ₃)
      have hδm : 0 < δm := lt_min hδ₁ (lt_min hδ₂ hδ₃)
      let B := ball (hc.chart y).u₀ δm
      have hB_open : IsOpen ((hc.chart y).γ '' B) :=
        (hc.chart y).hγ_open B (ball_subset_ball (le_trans (min_le_left _ _) hδ₁r)) isOpen_ball
      have hy_in_B : y ∈ (hc.chart y).γ '' B :=
        ⟨(hc.chart y).u₀, mem_ball_self hδm, (hc.chart y).hγ0⟩
      obtain ⟨y', hy'B, hy'i⟩ := mem_closure_iff.mp hy ((hc.chart y).γ '' B) hB_open hy_in_B
      rcases hy'B with ⟨z', hz'B, rfl⟩
      let u_t : ℂ → ℂ := fun z => chartCoord ((cd q).σ 0) (f ((hc.chart y).γ z, t)).1 ((cd q).σ 1)
      let u_0 : ℂ → ℂ := fun z => chartCoord ((cd q).σ 0) (f ((hc.chart y).γ z, t₀)).1 ((cd q).σ 1)
      have hd_t : DifferentiableOn ℂ u_t B := fun z hz =>
        ((differentiableAt_pi.mp (hhol₁ z (ball_subset_ball (min_le_left _ _) hz)).2)
          ((cd q).σ 1)).differentiableWithinAt
      have hd_0 : DifferentiableOn ℂ u_0 B := fun z hz =>
        ((differentiableAt_pi.mp (hhol₂ z (ball_subset_ball
          (le_trans (min_le_right _ _) (min_le_left _ _)) hz)).2)
          ((cd q).σ 1)).differentiableWithinAt
      have han_t : AnalyticOnNhd ℂ u_t B := hd_t.analyticOnNhd isOpen_ball
      have han_0 : AnalyticOnNhd ℂ u_0 B := hd_0.analyticOnNhd isOpen_ball
      have hev : u_t =ᶠ[𝓝 z'] u_0 := by
        have hpre_i : IsOpen {z ∈ B | (hc.chart y).γ z ∈ interior Z} := by
          have ho : IsOpen ((fun z : B => (hc.chart y).γ z.1) ⁻¹' interior Z) :=
            isOpen_interior.preimage (continuousOn_univ.mp
              ((hc.chart y).hγ_cont.comp_continuous continuous_subtype_val
                (fun z => ball_subset_ball (le_trans (min_le_left _ _) hδ₁r) z.2) |>.continuousOn))
          convert isOpen_ball.isOpenMap_subtype_val _ ho using 1
          ext z; constructor
          · rintro ⟨hz, hzi⟩; exact ⟨⟨z, hz⟩, hzi, rfl⟩
          · rintro ⟨⟨z, hz⟩, hzi, rfl⟩; exact ⟨hz, hzi⟩
        exact Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨{z ∈ B | (hc.chart y).γ z ∈ interior Z}, hpre_i.mem_nhds ⟨hz'B, hy'i⟩,
            fun z hz => by
              have hfz : f ((hc.chart y).γ z, t) = f ((hc.chart y).γ z, t₀) :=
                show (hc.chart y).γ z ∈ Z from interior_subset hz.2
              dsimp only [u_t, u_0]; rw [hfz]⟩
      have heq_B : EqOn u_t u_0 B :=
        han_t.eqOn_of_preconnected_of_eventuallyEq han_0 (convex_ball _ _).isPreconnected hz'B hev
      refine mem_interior.mpr ⟨(hc.chart y).γ '' B, ?_, hB_open, hy_in_B⟩
      rintro _ ⟨z, hz, rfl⟩
      have hγz : (hc.chart y).γ z ∈ W0 :=
        (hδ₃sub (ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hz)).2
      show f ((hc.chart y).γ z, t) = f ((hc.chart y).γ z, t₀)
      apply Subtype.ext
      rw [← (cd q).param_coord_eq hγz.1, ← (cd q).param_coord_eq hγz.2]
      exact congrArg (cd q).param (heq_B hz)
    have hZ_all : interior Z = univ :=
      eq_univ_of_clopen hc.connected.isPreconnected hZi_ne isOpen_interior hZi_cl
    have hy_in : y_arg ∈ Z := interior_subset (hZ_all ▸ mem_univ y_arg)
    exact hy_in.trans (ht₀ y_arg)
  have hAu : A = univ :=
    eq_univ_of_clopen isPreconnected_univ ⟨0, fun _ => rfl⟩ hAo hAc
  intro y t
  exact (hAu ▸ mem_univ t : t ∈ A) y

/-! ### Section 4: Segre surface `X = C × C ⊂ ℙ⁸(ℂ)` and hyperplane section `Y` -/

private def segreEquiv : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv

private def segreVec (x y : Fin 3 → ℂ) : Fin 9 → ℂ :=
  fun k => x (segreEquiv.symm k).1 * y (segreEquiv.symm k).2

private lemma segreVec_apply (x y : Fin 3 → ℂ) (i j : Fin 3) :
    segreVec x y (segreEquiv (i, j)) = x i * y j := by
  simp [segreVec]

private lemma segreVec_ne_zero {x y : Fin 3 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    segreVec x y ≠ 0 := by
  intro h0
  have hx' : ∃ i, x i ≠ 0 := by
    by_contra h; apply hx; ext i; by_contra hi; exact h ⟨i, hi⟩
  have hy' : ∃ j, y j ≠ 0 := by
    by_contra h; apply hy; ext j; by_contra hj; exact h ⟨j, hj⟩
  rcases hx' with ⟨i, hi⟩
  rcases hy' with ⟨j, hj⟩
  have := congrFun h0 (segreEquiv (i, j))
  rw [segreVec_apply] at this
  exact mul_ne_zero hi hj this

private lemma segreVec_smul_left (c : ℂ) (x y : Fin 3 → ℂ) :
    segreVec (c • x) y = c • segreVec x y := by
  ext k; simp [segreVec, mul_assoc]

private lemma segreVec_smul_right (c : ℂ) (x y : Fin 3 → ℂ) :
    segreVec x (c • y) = c • segreVec x y := by
  ext k; simp [segreVec]; ring

private lemma rank_one_of_minors_zero {v : Fin 9 → ℂ} (hv : v ≠ 0)
    (hmin : ∀ i₁ i₂ j₁ j₂ : Fin 3,
      v (segreEquiv (i₁, j₁)) * v (segreEquiv (i₂, j₂)) =
        v (segreEquiv (i₁, j₂)) * v (segreEquiv (i₂, j₁))) :
    ∃ x y : Fin 3 → ℂ, x ≠ 0 ∧ y ≠ 0 ∧ v = segreVec x y := by
  have hex : ∃ k : Fin 9, v k ≠ 0 := by
    by_contra h; apply hv; ext k; by_contra hk; exact h ⟨k, hk⟩
  rcases hex with ⟨k₀, hk₀⟩
  let i₀ := (segreEquiv.symm k₀).1
  let j₀ := (segreEquiv.symm k₀).2
  have h0 : v (segreEquiv (i₀, j₀)) ≠ 0 := by
    simpa [i₀, j₀, Equiv.apply_symm_apply] using hk₀
  let x : Fin 3 → ℂ := fun i => v (segreEquiv (i, j₀))
  let y : Fin 3 → ℂ := fun j => v (segreEquiv (i₀, j)) / v (segreEquiv (i₀, j₀))
  refine ⟨x, y, ?_, ?_, ?_⟩
  · intro hx; exact h0 (congrFun hx i₀)
  · intro hy; have := congrFun hy j₀; simp [y, div_self h0] at this
  · ext k
    rw [← segreEquiv.apply_symm_apply k]
    generalize segreEquiv.symm k = p; rcases p with ⟨i, j⟩
    rw [segreVec_apply]
    dsimp only [x, y]
    have hm := hmin i i₀ j j₀
    field_simp [h0]
    exact hm

private lemma segreVec_eq_smul_iff {x y x' y' : Fin 3 → ℂ}
    (_hx : x ≠ 0) (_hy : y ≠ 0) (hx' : x' ≠ 0) (hy' : y' ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (heq : c • segreVec x' y' = segreVec x y) :
    (∃ a : ℂ, a ≠ 0 ∧ a • x' = x) ∧ (∃ b : ℂ, b ≠ 0 ∧ b • y' = y) := by
  have hx0 : ∃ i, x' i ≠ 0 := by
    by_contra h; apply hx'; ext i; by_contra hi; exact h ⟨i, hi⟩
  have hy0 : ∃ j, y' j ≠ 0 := by
    by_contra h; apply hy'; ext j; by_contra hj; exact h ⟨j, hj⟩
  rcases hx0 with ⟨i₀, hi₀⟩
  rcases hy0 with ⟨j₀, hj₀⟩
  have hval : ∀ i j, c * (x' i * y' j) = x i * y j := fun i j => by
    have := congrFun heq (segreEquiv (i, j))
    simpa [segreVec_apply] using this
  have hp0 : x i₀ * y j₀ ≠ 0 := by
    rw [← hval i₀ j₀]; exact mul_ne_zero hc (mul_ne_zero hi₀ hj₀)
  have hxi : x i₀ ≠ 0 := left_ne_zero_of_mul hp0
  have hyj : y j₀ ≠ 0 := right_ne_zero_of_mul hp0
  constructor
  · refine ⟨c * y' j₀ / y j₀, div_ne_zero (mul_ne_zero hc hj₀) hyj, ?_⟩
    ext i; change c * y' j₀ / y j₀ * x' i = x i
    have h := hval i j₀; field_simp [hyj]; linear_combination h
  · refine ⟨c * x' i₀ / x i₀, div_ne_zero (mul_ne_zero hc hi₀) hxi, ?_⟩
    ext j; change c * x' i₀ / x i₀ * y' j = y j
    have h := hval i₀ j; field_simp [hxi]; linear_combination h

private noncomputable def sVar (i j : Fin 3) : MvPolynomial (Fin 9) ℂ :=
  MvPolynomial.X (segreEquiv (i, j))

private lemma isHomog_sVar (i j : Fin 3) : (sVar i j).IsHomogeneous 1 :=
  MvPolynomial.isHomogeneous_X ℂ (segreEquiv (i, j))

private noncomputable def minorPoly (p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :
    MvPolynomial (Fin 9) ℂ :=
  sVar p.1.1 p.1.2 * sVar p.2.1 p.2.2 - sVar p.1.1 p.2.2 * sVar p.2.1 p.1.2

private lemma isHomog_minorPoly (p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :
    (minorPoly p).IsHomogeneous 2 :=
  ((isHomog_sVar _ _).mul (isHomog_sVar _ _)).sub
    ((isHomog_sVar _ _).mul (isHomog_sVar _ _))

private noncomputable def fxPoly (j : Fin 3) : MvPolynomial (Fin 9) ℂ :=
  sVar 0 j ^ 4 + sVar 1 j ^ 4 + sVar 2 j ^ 4

private lemma isHomog_fxPoly (j : Fin 3) : (fxPoly j).IsHomogeneous 4 :=
  (((isHomog_sVar 0 j).pow 4).add ((isHomog_sVar 1 j).pow 4)).add
    ((isHomog_sVar 2 j).pow 4)

private noncomputable def fyPoly (i : Fin 3) : MvPolynomial (Fin 9) ℂ :=
  sVar i 0 ^ 4 + sVar i 1 ^ 4 + sVar i 2 ^ 4

private lemma isHomog_fyPoly (i : Fin 3) : (fyPoly i).IsHomogeneous 4 :=
  (((isHomog_sVar i 0).pow 4).add ((isHomog_sVar i 1).pow 4)).add
    ((isHomog_sVar i 2).pow 4)

private noncomputable def P_X : Finset (MvPolynomial (Fin 9) ℂ) :=
  (Finset.univ.image minorPoly ∪ Finset.univ.image fxPoly) ∪ Finset.univ.image fyPoly

private lemma isHomog_P_X : ∀ f ∈ P_X, ∃ d : ℕ, f.IsHomogeneous d := by
  intro f hf
  simp only [P_X, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
  rcases hf with (⟨p, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩
  · exact ⟨2, isHomog_minorPoly p⟩
  · exact ⟨4, isHomog_fxPoly j⟩
  · exact ⟨4, isHomog_fyPoly i⟩

private noncomputable def h_Y : MvPolynomial (Fin 9) ℂ :=
  sVar 0 0 + sVar 1 1 + sVar 2 0 + MvPolynomial.C (40 : ℂ) * sVar 2 2

private lemma isHomog_h_Y : h_Y.IsHomogeneous 1 := by
  refine (((isHomog_sVar 0 0).add (isHomog_sVar 1 1)).add (isHomog_sVar 2 0)).add ?_
  simpa using (MvPolynomial.isHomogeneous_C (Fin 9) (40 : ℂ)).mul (isHomog_sVar 2 2)

private lemma h_Y_ne_zero : h_Y ≠ 0 := by
  intro h0
  have he : MvPolynomial.eval (segreVec ![1, 0, 0] ![1, 0, 0]) h_Y = 0 := by
    rw [h0, map_zero]
  simp [h_Y, sVar, segreVec_apply] at he

private noncomputable def P_Y : Finset (MvPolynomial (Fin 9) ℂ) := insert h_Y P_X

private lemma isHomog_P_Y : ∀ f ∈ P_Y, ∃ d : ℕ, f.IsHomogeneous d := by
  intro f hf
  rcases Finset.mem_insert.mp hf with rfl | hfX
  · exact ⟨1, isHomog_h_Y⟩
  · exact isHomog_P_X f hfX

private def bilinL (x y : Fin 3 → ℂ) : ℂ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 0 + 40 * (x 2 * y 2)

private lemma eval_h_Y_segre (x y : Fin 3 → ℂ) :
    MvPolynomial.eval (segreVec x y) h_Y = bilinL x y := by
  simp [h_Y, sVar, bilinL, segreVec_apply]

private lemma bilinL_smul_left (c : ℂ) (x y : Fin 3 → ℂ) :
    bilinL (c • x) y = c * bilinL x y := by
  simp [bilinL]; ring

private lemma bilinL_smul_right (c : ℂ) (x y : Fin 3 → ℂ) :
    bilinL x (c • y) = c * bilinL x y := by
  simp [bilinL]; ring

private lemma eval_P_X_segre {x y : Fin 3 → ℂ} (hx : fermat x = 0) (hy : fermat y = 0) :
    ∀ f ∈ P_X, MvPolynomial.eval (segreVec x y) f = 0 := by
  intro f hf
  simp only [P_X, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
  rcases hf with (⟨⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩
  · simp [minorPoly, sVar, segreVec_apply]; ring
  · simp only [fxPoly, sVar, map_add, map_pow, MvPolynomial.eval_X, segreVec_apply, mul_pow]
    unfold fermat at hx; linear_combination y j ^ 4 * hx
  · simp only [fyPoly, sVar, map_add, map_pow, MvPolynomial.eval_X, segreVec_apply, mul_pow]
    unfold fermat at hy; linear_combination x i ^ 4 * hy

private lemma segre_mem_X {x y : Fin 3 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hfx : fermat x = 0) (hfy : fermat y = 0) :
    cpMk (segreVec x y) (segreVec_ne_zero hx hy) ∈ homogZeroLocus P_X :=
  (mem_homogZeroLocus_iff isHomog_P_X (segreVec_ne_zero hx hy)).mpr (eval_P_X_segre hfx hfy)

private lemma mem_X_iff_segre {v : Fin 9 → ℂ} (hv : v ≠ 0) :
    cpMk v hv ∈ homogZeroLocus P_X ↔
      ∃ x y : Fin 3 → ℂ, x ≠ 0 ∧ y ≠ 0 ∧ fermat x = 0 ∧ fermat y = 0 ∧ v = segreVec x y := by
  constructor
  · intro hmem
    have hev := (mem_homogZeroLocus_iff isHomog_P_X hv).mp hmem
    have hmin : ∀ i₁ i₂ j₁ j₂ : Fin 3,
        v (segreEquiv (i₁, j₁)) * v (segreEquiv (i₂, j₂)) =
          v (segreEquiv (i₁, j₂)) * v (segreEquiv (i₂, j₁)) := fun i₁ i₂ j₁ j₂ => by
      have hm : minorPoly ((i₁, j₁), (i₂, j₂)) ∈ P_X := by
        simp only [P_X, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl (Or.inl ⟨((i₁, j₁), (i₂, j₂)), rfl⟩)
      have := hev _ hm
      simp only [minorPoly, sVar, map_sub, map_mul, MvPolynomial.eval_X] at this
      exact sub_eq_zero.mp this
    obtain ⟨x, y, hx, hy, rfl⟩ := rank_one_of_minors_zero hv hmin
    have hfx : fermat x = 0 := by
      have hy0 : ∃ j, y j ≠ 0 := by
        by_contra h; apply hy; ext j; by_contra hj; exact h ⟨j, hj⟩
      rcases hy0 with ⟨j, hj⟩
      have hfj : fxPoly j ∈ P_X := by
        simp only [P_X, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl (Or.inr ⟨j, rfl⟩)
      have := hev _ hfj
      simp only [fxPoly, sVar, map_add, map_pow, MvPolynomial.eval_X, segreVec_apply,
        mul_pow] at this
      have hmul : fermat x * y j ^ 4 = 0 := by
        unfold fermat; linear_combination this
      exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 4 hj)
    have hfy : fermat y = 0 := by
      have hx0 : ∃ i, x i ≠ 0 := by
        by_contra h; apply hx; ext i; by_contra hi; exact h ⟨i, hi⟩
      rcases hx0 with ⟨i, hi⟩
      have hfi : fyPoly i ∈ P_X := by
        simp only [P_X, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr ⟨i, rfl⟩
      have := hev _ hfi
      simp only [fyPoly, sVar, map_add, map_pow, MvPolynomial.eval_X, segreVec_apply,
        mul_pow] at this
      have hmul : x i ^ 4 * fermat y = 0 := by
        unfold fermat; linear_combination this
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 hi)
    exact ⟨x, y, hx, hy, hfx, hfy, rfl⟩
  · rintro ⟨x, y, hx, hy, hfx, hfy, rfl⟩
    exact segre_mem_X hx hy hfx hfy

private noncomputable def segreMapRaw (p : CP 2 × CP 2) : CP 8 :=
  Quotient.liftOn₂' p.1 p.2
    (fun a b => cpMk (segreVec a.1 b.1) (segreVec_ne_zero a.2 b.2))
    (by
      rintro ⟨a₁, ha₁⟩ ⟨b₁, hb₁⟩ ⟨a₂, ha₂⟩ ⟨b₂, hb₂⟩ ⟨ca, rfl⟩ ⟨cb, rfl⟩
      have hsc : segreVec ((ca : ℂ) • a₂) ((cb : ℂ) • b₂) =
          ((ca : ℂ) * (cb : ℂ)) • segreVec a₂ b₂ := by
        rw [segreVec_smul_left, segreVec_smul_right, smul_smul]
      exact (cpMk_eq_iff _ _).mpr ⟨(ca : ℂ) * (cb : ℂ), mul_ne_zero ca.ne_zero cb.ne_zero,
        hsc.symm⟩)

private lemma segreMapRaw_mk {x y : Fin 3 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    segreMapRaw (cpMk x hx, cpMk y hy) = cpMk (segreVec x y) (segreVec_ne_zero hx hy) := rfl

private lemma continuous_segreMapRaw : Continuous segreMapRaw := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, b⟩
  obtain ⟨x, hx, rfl⟩ := cpMk_surjective 2 a
  obtain ⟨y, hy, rfl⟩ := cpMk_surjective 2 b
  have hi : ∃ i, x i ≠ 0 := by
    by_contra h; apply hx; ext i; by_contra hi; exact h ⟨i, hi⟩
  have hj : ∃ j, y j ≠ 0 := by
    by_contra h; apply hy; ext j; by_contra hj; exact h ⟨j, hj⟩
  rcases hi with ⟨i, hi⟩
  rcases hj with ⟨j, hj⟩
  let U : Set (CP 2 × CP 2) := chartOpen i ×ˢ chartOpen j
  have hUo : IsOpen U := (isOpen_chartOpen i).prod (isOpen_chartOpen j)
  have hmem : (cpMk x hx, cpMk y hy) ∈ U :=
    ⟨(mem_chartOpen_iff i hx).mpr hi, (mem_chartOpen_iff j hy).mpr hj⟩
  have hcon : ContinuousOn segreMapRaw U := by
    let g : CP 2 × CP 2 → Fin 9 → ℂ := fun p => segreVec (chartCoord i p.1) (chartCoord j p.2)
    have hgc : ContinuousOn g U := by
      rw [continuousOn_pi]; intro k
      have h1 : ContinuousOn (fun p : CP 2 × CP 2 => chartCoord i p.1 (segreEquiv.symm k).1) U :=
        (continuous_apply _).continuousOn.comp
          ((continuousOn_chartCoord i).comp continuous_fst.continuousOn (fun _ h => h.1))
          (mapsTo_univ _ _)
      have h2 : ContinuousOn (fun p : CP 2 × CP 2 => chartCoord j p.2 (segreEquiv.symm k).2) U :=
        (continuous_apply _).continuousOn.comp
          ((continuousOn_chartCoord j).comp continuous_snd.continuousOn (fun _ h => h.2))
          (mapsTo_univ _ _)
      exact h1.mul h2
    have hgne : ∀ p ∈ U, g p ≠ 0 := fun p hp => by
      obtain ⟨h1, _⟩ := cpMk_chartCoord i hp.1
      obtain ⟨h2, _⟩ := cpMk_chartCoord j hp.2
      exact segreVec_ne_zero h1 h2
    classical
    let f' : CP 2 × CP 2 → CP 8 := fun p =>
      if h : g p ≠ 0 then cpMk (g p) h else cpMk (fun _ => 1)
        (fun h0 => one_ne_zero (congrFun h0 0))
    have heq : EqOn segreMapRaw f' U := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      dsimp only [f']; rw [dif_pos (hgne (a, b) ⟨ha, hb⟩)]
      obtain ⟨h1, e1⟩ := cpMk_chartCoord i ha
      obtain ⟨h2, e2⟩ := cpMk_chartCoord j hb
      dsimp only at h1 e1 h2 e2
      conv_lhs => rw [← e1, ← e2]
      exact segreMapRaw_mk h1 h2
    refine ContinuousOn.congr ?_ heq
    rw [continuousOn_iff_continuous_domRestrict]
    have heq2 : U.domRestrict f' = fun p : U => cpMk (g p.1) (hgne p.1 p.2) := by
      ext p; exact dif_pos (hgne p.1 p.2)
    rw [heq2]
    exact continuous_cpMk_of _ (continuousOn_iff_continuous_domRestrict.mp hgc)
      (fun p => hgne p.1 p.2)
  exact hcon.continuousAt (hUo.mem_nhds hmem)

private noncomputable def segreMap (p : fermatSet × fermatSet) : homogZeroLocus P_X :=
  ⟨segreMapRaw (p.1.1, p.2.1), by
    obtain ⟨x, hx, e1⟩ := cpMk_surjective 2 p.1.1
    obtain ⟨y, hy, e2⟩ := cpMk_surjective 2 p.2.1
    rw [← e1, ← e2, segreMapRaw_mk]
    exact segre_mem_X hx hy
      ((mem_fermatSet_iff hx).mp (e1 ▸ p.1.2))
      ((mem_fermatSet_iff hy).mp (e2 ▸ p.2.2))⟩

private lemma segreMap_bijective : Function.Bijective segreMap := by
  constructor
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hraw : segreMapRaw (a₁.1, b₁.1) = segreMapRaw (a₂.1, b₂.1) := congrArg Subtype.val h
    obtain ⟨x₁, hx₁, ea₁⟩ := cpMk_surjective 2 a₁.1
    obtain ⟨y₁, hy₁, eb₁⟩ := cpMk_surjective 2 b₁.1
    obtain ⟨x₂, hx₂, ea₂⟩ := cpMk_surjective 2 a₂.1
    obtain ⟨y₂, hy₂, eb₂⟩ := cpMk_surjective 2 b₂.1
    rw [← ea₁, ← eb₁, ← ea₂, ← eb₂, segreMapRaw_mk, segreMapRaw_mk] at hraw
    obtain ⟨c, hc, hce⟩ := (cpMk_eq_iff _ _).mp hraw
    obtain ⟨ha, hb⟩ := segreVec_eq_smul_iff hx₁ hy₁ hx₂ hy₂ hc hce
    ext : 1
    · apply Subtype.ext; rw [← ea₁, ← ea₂]; exact (cpMk_eq_iff hx₁ hx₂).mpr ha
    · apply Subtype.ext; rw [← eb₁, ← eb₂]; exact (cpMk_eq_iff hy₁ hy₂).mpr hb
  · rintro ⟨z, hz⟩
    obtain ⟨v, hv, rfl⟩ := cpMk_surjective 8 z
    obtain ⟨x, y, hx, hy, hfx, hfy, rfl⟩ := (mem_X_iff_segre hv).mp hz
    refine ⟨(⟨cpMk x hx, (mem_fermatSet_iff hx).mpr hfx⟩,
             ⟨cpMk y hy, (mem_fermatSet_iff hy).mpr hfy⟩), ?_⟩
    apply Subtype.ext; exact segreMapRaw_mk hx hy

private noncomputable def segreHomeo : fermatSet × fermatSet ≃ₜ homogZeroLocus P_X :=
  let _ : CompactSpace (CP 2) := compactSpace_CP 2
  let _ : CompactSpace fermatSet := isClosed_fermatSet.isCompact |> isCompact_iff_compactSpace.mp
  let _ : T2Space (CP 8) := t2Space_CP 8
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective segreMap segreMap_bijective)
    ((continuous_segreMapRaw.comp
      (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk
      _)

private lemma bilinL_smooth {x y : Fin 3 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hfx : fermat x = 0) (hfy : fermat y = 0) (hL : bilinL x y = 0)
    (lam mu : ℂ)
    (hx0 : y 0 = lam * x 0 ^ 3)
    (hx1 : y 1 = lam * x 1 ^ 3)
    (hx2 : y 0 + 40 * y 2 = lam * x 2 ^ 3)
    (hy0 : x 0 + x 2 = mu * y 0 ^ 3)
    (hy1 : x 1 = mu * y 1 ^ 3)
    (hy2 : 40 * x 2 = mu * y 2 ^ 3) : False := by
  by_cases h2 : x 2 = 0
  · have hmu : mu ≠ 0 := by
      intro hm; apply hx; ext i; match i with
      | 0 => simp [hm, h2] at hy0; exact hy0
      | 1 => simp [hm] at hy1; exact hy1
      | 2 => exact h2
    have h40 : mu * y 2 ^ 3 = 0 := by linear_combination -hy2 + 40 * h2
    have hy2z : y 2 = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h40).resolve_left hmu)
    have hy0z : y 0 = 0 := by
      have : y 0 + 40 * 0 = lam * 0 ^ 3 := by simpa [hy2z, h2] using hx2
      simpa using this
    have hy1z : y 1 = 0 := by
      have : y 1 ^ 4 = 0 := by
        unfold fermat at hfy; rw [hy0z, hy2z] at hfy; simpa using hfy
      exact eq_zero_of_pow_eq_zero this
    exact hy (by ext i; match i with | 0 => exact hy0z | 1 => exact hy1z | 2 => exact hy2z)
  · have hlam : lam ≠ 0 := by
      intro hl; apply hy
      have y0z : y 0 = 0 := by rw [hx0, hl, zero_mul]
      have y1z : y 1 = 0 := by rw [hx1, hl, zero_mul]
      have y2z : y 2 = 0 := by
        have : (40 : ℂ) * y 2 = 0 := by rw [y0z, hl] at hx2; simpa using hx2
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      ext i; match i with | 0 => exact y0z | 1 => exact y1z | 2 => exact y2z
    have hmu : mu ≠ 0 := by
      intro hm
      have : (40 : ℂ) * x 2 = 0 := by rw [hy2, hm, zero_mul]
      exact h2 ((mul_eq_zero.mp this).resolve_left (by norm_num))
    let a0 : ℂ := x 0 / x 2
    let a1 : ℂ := x 1 / x 2
    have ha : a0 ^ 4 + a1 ^ 4 + 1 = 0 := by
      dsimp only [a0, a1]; field_simp [h2]
      unfold fermat at hfx; linear_combination hfx
    by_cases ha1 : a1 = 0
    · have hx1z : x 1 = 0 := by
        have := mul_eq_zero_of_left ha1 (x 2); rwa [div_mul_cancel₀ _ h2] at this
      have hy1z : y 1 = 0 := by rw [hx1, hx1z]; ring
      have ha0_pow : a0 ^ 4 = -1 := by rw [ha1] at ha; linear_combination ha
      have hna0 : ‖a0‖ = 1 := by
        have h4 : ‖a0‖ ^ 4 = 1 := by rw [← norm_pow, ha0_pow, norm_neg, norm_one]
        have hn : 0 ≤ ‖a0‖ := norm_nonneg a0
        nlinarith [sq_nonneg (‖a0‖ - 1), sq_nonneg (‖a0‖ ^ 2 - 1)]
      have hy_pow : y 0 ^ 4 = -(y 2 ^ 4) := by
        unfold fermat at hfy; rw [hy1z] at hfy; linear_combination hfy
      have hny : ‖y 0‖ = ‖y 2‖ := by
        have h4 : ‖y 0‖ ^ 4 = ‖y 2‖ ^ 4 := by
          rw [← norm_pow, ← norm_pow, hy_pow, norm_neg]
        have h0n : 0 ≤ ‖y 0‖ := norm_nonneg _
        have h2n : 0 ≤ ‖y 2‖ := norm_nonneg _
        have hsq : ‖y 0‖ ^ 2 = ‖y 2‖ ^ 2 := by
          nlinarith [sq_nonneg (‖y 0‖ ^ 2 - ‖y 2‖ ^ 2)]
        nlinarith [sq_nonneg (‖y 0‖ - ‖y 2‖)]
      have hy2_ne : y 2 ≠ 0 := by
        intro hz; apply hy
        have h0z : y 0 = 0 := norm_eq_zero.mp (by rw [hny, hz, norm_zero])
        ext i; match i with | 0 => exact h0z | 1 => exact hy1z | 2 => exact hz
      have hbil : (a0 + 1) * y 0 = -40 * y 2 := by
        dsimp only [a0]; field_simp [h2]
        unfold bilinL at hL
        have := congrArg (fun z => z) hL
        rw [hx1z, zero_mul, add_zero] at this
        linear_combination this
      have hbn : ‖(a0 + 1) * y 0‖ = ‖(-40 : ℂ) * y 2‖ := congrArg norm hbil
      rw [norm_mul, norm_mul, hny] at hbn
      have h40n : ‖(-40 : ℂ)‖ = 40 := by
        rw [norm_neg]; exact_mod_cast (abs_of_pos (by norm_num : (0 : ℝ) < 40))
      rw [h40n] at hbn
      have htri : ‖a0 + 1‖ ≤ 2 := by
        calc ‖a0 + 1‖ ≤ ‖a0‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = 2 := by rw [hna0, norm_one]; norm_num
      have hpos : 0 < ‖y 2‖ := norm_pos_iff.mpr hy2_ne
      nlinarith
    · let c : ℂ := mu * lam ^ 3 * x 2 ^ 8
      have heq1 : a0 + 1 = c * a0 ^ 9 := by
        have h : x 0 + x 2 = mu * lam ^ 3 * x 0 ^ 9 := by
          rw [hy0, hx0]; ring
        dsimp only [a0, c]; field_simp [h2]
        linear_combination h
      have heq2 : a1 = c * a1 ^ 9 := by
        have h : x 1 = mu * lam ^ 3 * x 1 ^ 9 := by
          calc x 1 = mu * y 1 ^ 3 := hy1
          _ = mu * (lam * x 1 ^ 3) ^ 3 := by rw [hx1]
          _ = mu * lam ^ 3 * x 1 ^ 9 := by ring
        dsimp only [a1, c]; field_simp [h2]
        linear_combination h
      have heq3 : (40 : ℂ) ^ 4 = c * (1 - a0 ^ 3) ^ 3 := by
        have h40y : 40 * y 2 = lam * (x 2 ^ 3 - x 0 ^ 3) := by
          linear_combination hx2 - hx0
        have h : (40 : ℂ) ^ 4 * x 2 = mu * lam ^ 3 * (x 2 ^ 3 - x 0 ^ 3) ^ 3 := by
          have : (40 : ℂ) ^ 4 * x 2 = mu * (40 * y 2) ^ 3 := by
            linear_combination (40 : ℂ) ^ 3 * hy2
          rw [this, h40y]; ring
        dsimp only [a0, c]; field_simp [h2]
        linear_combination h
      have hca : c * a1 ^ 8 = 1 := by
        apply mul_right_cancel₀ ha1
        linear_combination -heq2
      have ha1_8 : a1 ^ 8 = (1 + a0 ^ 4) ^ 2 := by
        have h4 : a1 ^ 4 = -(1 + a0 ^ 4) := by linear_combination ha
        calc a1 ^ 8 = (a1 ^ 4) ^ 2 := by ring
        _ = (-(1 + a0 ^ 4)) ^ 2 := by rw [h4]
        _ = (1 + a0 ^ 4) ^ 2 := by ring
      have hpoly1 : (a0 + 1) * (1 + a0 ^ 4) ^ 2 = a0 ^ 9 := by
        rw [← ha1_8, heq1]; linear_combination a0 ^ 9 * hca
      have hpoly2 : (40 : ℂ) ^ 4 * (1 + a0 ^ 4) ^ 2 = (1 - a0 ^ 3) ^ 3 := by
        rw [← ha1_8, heq3]; linear_combination (1 - a0 ^ 3) ^ 3 * hca
      have ha8 : a0 ^ 8 = -(2 * a0 ^ 5 + 2 * a0 ^ 4 + a0 + 1) := by
        linear_combination hpoly1
      let r : ℝ := ‖a0‖
      have hr0 : 0 ≤ r := norm_nonneg a0
      have hr_lt : r < 2 := by
        by_contra hge
        have h2le : 2 ≤ r := not_lt.mp hge
        have h8 : r ^ 8 ≤ 2 * r ^ 5 + 2 * r ^ 4 + r + 1 := by
          have hn : ‖a0 ^ 8‖ = ‖2 * a0 ^ 5 + 2 * a0 ^ 4 + a0 + 1‖ := by
            rw [ha8, norm_neg]
          rw [norm_pow] at hn
          calc r ^ 8 = ‖2 * a0 ^ 5 + 2 * a0 ^ 4 + a0 + 1‖ := hn
          _ ≤ ‖2 * a0 ^ 5 + 2 * a0 ^ 4 + a0‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ (‖2 * a0 ^ 5 + 2 * a0 ^ 4‖ + ‖a0‖) + 1 := by
              rw [norm_one]; gcongr; exact norm_add_le _ _
          _ ≤ ((‖2 * a0 ^ 5‖ + ‖2 * a0 ^ 4‖) + r) + 1 := by
              gcongr; exact norm_add_le _ _
          _ = 2 * r ^ 5 + 2 * r ^ 4 + r + 1 := by
              simp only [norm_mul, norm_pow, r]
              norm_num
        have hfact : r ^ 8 - 2 * r ^ 5 - 2 * r ^ 4 - r - 1 =
            r ^ 4 * (r - 2) * (r ^ 3 + 2 * r ^ 2 + 4 * r + 6) + (10 * r ^ 4 - r - 1) := by ring
        have hr2 : 4 ≤ r ^ 2 := by nlinarith
        have hr3 : 8 ≤ r ^ 3 := by nlinarith
        have hr4 : 16 ≤ r ^ 4 := by nlinarith
        have hterm1 : 0 ≤ r ^ 4 * (r - 2) * (r ^ 3 + 2 * r ^ 2 + 4 * r + 6) := by positivity
        nlinarith
      have h729 : 2560000 * ‖1 + a0 ^ 4‖ ^ 2 ≤ 729 := by
        have hn := congrArg norm hpoly2
        rw [norm_mul, norm_pow, norm_pow, norm_pow] at hn
        have h40n : ‖(40 : ℂ)‖ = 40 := by norm_num
        rw [h40n] at hn
        have h13 : ‖1 - a0 ^ 3‖ ≤ 9 := by
          calc ‖1 - a0 ^ 3‖ ≤ ‖(1 : ℂ)‖ + ‖a0 ^ 3‖ := norm_sub_le _ _
          _ = 1 + r ^ 3 := by rw [norm_one, norm_pow]
          _ ≤ 9 := by nlinarith [sq_nonneg r]
        have h13_3 : ‖1 - a0 ^ 3‖ ^ 3 ≤ 729 := by
          have : 0 ≤ ‖1 - a0 ^ 3‖ := norm_nonneg _
          nlinarith [sq_nonneg ‖1 - a0 ^ 3‖]
        have h40_4 : (40 : ℝ) ^ 4 = 2560000 := by norm_num
        linarith
      by_cases hhalf : r ≤ 1 / 2
      · have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
        have hr4 : r ^ 4 ≤ 1 / 16 := by nlinarith
        have hlow : 15 / 16 ≤ ‖1 + a0 ^ 4‖ := by
          have ht := norm_sub_norm_le (1 : ℂ) (-(a0 ^ 4))
          rw [sub_neg_eq_add, norm_one, norm_neg, norm_pow] at ht
          linarith
        nlinarith
      · have hgt : 1 / 2 < r := not_le.mp hhalf
        have hn1 := congrArg norm hpoly1
        rw [norm_mul, norm_pow, norm_pow] at hn1
        have hsum : ‖a0 + 1‖ ≤ 3 := by
          calc ‖a0 + 1‖ ≤ ‖a0‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ = r + 1 := by rw [norm_one]
          _ ≤ 3 := by linarith
        have hr9 : 1 / 512 < r ^ 9 := by
          have h2p : (1 / 4 : ℝ) < r ^ 2 := by nlinarith
          have h4p : (1 / 16 : ℝ) < r ^ 4 := by nlinarith
          have h8p : (1 / 256 : ℝ) < r ^ 8 := by nlinarith
          nlinarith
        nlinarith [sq_nonneg ‖1 + a0 ^ 4‖]

private lemma exists_smul_eq_of_ker_le {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f g : V →ₗ[ℂ] ℂ} (hf : f ≠ 0) (hle : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ c : ℂ, g = c • f := by
  have hex : ∃ v₀ : V, f v₀ ≠ 0 := by
    by_contra h; apply hf; ext v; by_contra hv; exact h ⟨v, hv⟩
  rcases hex with ⟨v₀, hv₀⟩
  refine ⟨g v₀ / f v₀, ?_⟩
  ext v
  have hmem : v - (f v / f v₀) • v₀ ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
    field_simp [hv₀]; ring
  have hg := LinearMap.mem_ker.mp (hle hmem)
  rw [map_sub, map_smul, smul_eq_mul] at hg
  change g v = g v₀ / f v₀ * f v
  field_simp [hv₀] at hg ⊢
  linear_combination hg

private lemma finrank_ker_linearForm {n : ℕ} {f : (Fin n → ℂ) →ₗ[ℂ] ℂ} (hf : f ≠ 0) :
    Module.finrank ℂ (LinearMap.ker f) + 1 = n := by
  have hsurj : Function.Surjective f := by
    have hex : ∃ v₀, f v₀ ≠ 0 := by
      by_contra h; apply hf; apply LinearMap.ext; intro v; by_contra hv; exact h ⟨v, hv⟩
    rcases hex with ⟨v₀, hv₀⟩
    intro c
    exact ⟨(c / f v₀) • v₀, by rw [map_smul, smul_eq_mul]; field_simp [hv₀]⟩
  have hrg : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [hrg, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
  omega

private lemma pderiv_sVar_apply (i j : Fin 3) (k : Fin 9) (v : Fin 9 → ℂ) :
    MvPolynomial.eval v (MvPolynomial.pderiv k (sVar i j)) =
      if k = segreEquiv (i, j) then 1 else 0 := by
  unfold sVar
  rw [MvPolynomial.pderiv_X]
  split_ifs with h
  · subst h; simp [Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne (Ne.symm h)]

private lemma sum_pderiv_sVar (i j : Fin 3) (v w : Fin 9 → ℂ) :
    ∑ k : Fin 9, MvPolynomial.eval v (MvPolynomial.pderiv k (sVar i j)) * w k =
      w (segreEquiv (i, j)) := by
  simp [pderiv_sVar_apply]

private lemma sum_pderiv_mul {n : ℕ} (f g : MvPolynomial (Fin n) ℂ) (v w : Fin n → ℂ) :
    ∑ k : Fin n, MvPolynomial.eval v (MvPolynomial.pderiv k (f * g)) * w k =
      MvPolynomial.eval v f *
        (∑ k : Fin n, MvPolynomial.eval v (MvPolynomial.pderiv k g) * w k) +
      MvPolynomial.eval v g *
        (∑ k : Fin n, MvPolynomial.eval v (MvPolynomial.pderiv k f) * w k) := by
  simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring

private lemma sum_pderiv_pow4 (f : MvPolynomial (Fin 9) ℂ) (v w : Fin 9 → ℂ) :
    ∑ k : Fin 9, MvPolynomial.eval v (MvPolynomial.pderiv k (f ^ 4)) * w k =
      4 * MvPolynomial.eval v f ^ 3 *
        (∑ k : Fin 9, MvPolynomial.eval v (MvPolynomial.pderiv k f) * w k) := by
  have h4 : f ^ 4 = f * (f * (f * f)) := by ring
  rw [h4]
  simp only [sum_pderiv_mul, map_mul]
  ring

private lemma jacobian_minor_eval (p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) (v w : Fin 9 → ℂ) :
    ∑ k : Fin 9, MvPolynomial.eval v (MvPolynomial.pderiv k (minorPoly p)) * w k =
      v (segreEquiv p.1) * w (segreEquiv p.2) + v (segreEquiv p.2) * w (segreEquiv p.1) -
      (v (segreEquiv (p.1.1, p.2.2)) * w (segreEquiv (p.2.1, p.1.2)) +
       v (segreEquiv (p.2.1, p.1.2)) * w (segreEquiv (p.1.1, p.2.2))) := by
  unfold minorPoly
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib, sum_pderiv_mul, sum_pderiv_sVar]
  simp only [sVar, MvPolynomial.eval_X]

private lemma jacobian_fx_eval (j : Fin 3) (v w : Fin 9 → ℂ) :
    ∑ k : Fin 9, MvPolynomial.eval v (MvPolynomial.pderiv k (fxPoly j)) * w k =
      4 * (v (segreEquiv (0, j)) ^ 3 * w (segreEquiv (0, j)) +
           v (segreEquiv (1, j)) ^ 3 * w (segreEquiv (1, j)) +
           v (segreEquiv (2, j)) ^ 3 * w (segreEquiv (2, j))) := by
  unfold fxPoly
  simp only [map_add, add_mul, Finset.sum_add_distrib, sum_pderiv_pow4, sum_pderiv_sVar]
  simp only [sVar, MvPolynomial.eval_X]; ring

private lemma jacobian_fy_eval (i : Fin 3) (v w : Fin 9 → ℂ) :
    ∑ k : Fin 9, MvPolynomial.eval v (MvPolynomial.pderiv k (fyPoly i)) * w k =
      4 * (v (segreEquiv (i, 0)) ^ 3 * w (segreEquiv (i, 0)) +
           v (segreEquiv (i, 1)) ^ 3 * w (segreEquiv (i, 1)) +
           v (segreEquiv (i, 2)) ^ 3 * w (segreEquiv (i, 2))) := by
  unfold fyPoly
  simp only [map_add, add_mul, Finset.sum_add_distrib, sum_pderiv_pow4, sum_pderiv_sVar]
  simp only [sVar, MvPolynomial.eval_X]; ring

private lemma jacobian_h_Y_eval (v w : Fin 9 → ℂ) :
    ∑ k : Fin 9, MvPolynomial.eval v (MvPolynomial.pderiv k h_Y) * w k =
      w (segreEquiv (0, 0)) + w (segreEquiv (1, 1)) +
      w (segreEquiv (2, 0)) + 40 * w (segreEquiv (2, 2)) := by
  unfold h_Y
  simp only [map_add, add_mul, Finset.sum_add_distrib, sum_pderiv_mul, sum_pderiv_sVar,
    MvPolynomial.pderiv_C, map_zero, zero_mul, Finset.sum_const_zero, mul_zero, add_zero,
    MvPolynomial.eval_C]

private lemma mem_ker_jacobianMap_iff {n : ℕ} {P : Finset (MvPolynomial (Fin (n + 1)) ℂ)}
    {v w : Fin (n + 1) → ℂ} :
    w ∈ LinearMap.ker (jacobianMap P v) ↔
      ∀ f ∈ P, ∑ k : Fin (n + 1), MvPolynomial.eval v (MvPolynomial.pderiv k f) * w k = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h f hf
    exact congrFun h ⟨f, hf⟩
  · intro h; ext ⟨f, hf⟩
    exact h f hf

private def fermatTanForm (x : Fin 3 → ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] ℂ where
  toFun d := x 0 ^ 3 * d 0 + x 1 ^ 3 * d 1 + x 2 ^ 3 * d 2
  map_add' d₁ d₂ := by simp only [Pi.add_apply]; ring
  map_smul' c d := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma fermatTanForm_apply (x d : Fin 3 → ℂ) :
    fermatTanForm x d = x 0 ^ 3 * d 0 + x 1 ^ 3 * d 1 + x 2 ^ 3 * d 2 := rfl

private lemma fermatTanForm_ne_zero {x : Fin 3 → ℂ} (hx : x ≠ 0) :
    fermatTanForm x ≠ 0 := by
  intro h0; apply hx; ext i
  have hi := congrFun (congrArg DFunLike.coe h0) (Pi.single i 1)
  match i with
  | 0 => exact eq_zero_of_pow_eq_zero (by simpa [fermatTanForm] using hi : x 0 ^ 3 = 0)
  | 1 => exact eq_zero_of_pow_eq_zero (by simpa [fermatTanForm] using hi : x 1 ^ 3 = 0)
  | 2 => exact eq_zero_of_pow_eq_zero (by simpa [fermatTanForm] using hi : x 2 ^ 3 = 0)

private lemma mem_ker_PX_iff {x y : Fin 3 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hfx : fermat x = 0) (hfy : fermat y = 0) (w : Fin 9 → ℂ) :
    w ∈ LinearMap.ker (jacobianMap P_X (segreVec x y)) ↔
      ∃ dx dy : Fin 3 → ℂ,
        dx ∈ LinearMap.ker (fermatTanForm x) ∧
        dy ∈ LinearMap.ker (fermatTanForm y) ∧
        ∀ i j : Fin 3, w (segreEquiv (i, j)) = dx i * y j + x i * dy j := by
  rw [mem_ker_jacobianMap_iff]
  constructor
  · intro hker
    have hx0 : ∃ i, x i ≠ 0 := by
      by_contra h; apply hx; ext i; by_contra hi; exact h ⟨i, hi⟩
    have hy0 : ∃ j, y j ≠ 0 := by
      by_contra h; apply hy; ext j; by_contra hj; exact h ⟨j, hj⟩
    rcases hx0 with ⟨i₀, hi₀⟩
    rcases hy0 with ⟨j₀, hj₀⟩
    let dx : Fin 3 → ℂ := fun i => w (segreEquiv (i, j₀)) / y j₀
    let dy : Fin 3 → ℂ := fun j => (w (segreEquiv (i₀, j)) - dx i₀ * y j) / x i₀
    have hw : ∀ i j : Fin 3, w (segreEquiv (i, j)) = dx i * y j + x i * dy j := fun i j => by
      have hm : minorPoly ((i, j), (i₀, j₀)) ∈ P_X := by
        simp only [P_X, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl (Or.inl ⟨_, rfl⟩)
      have he := hker _ hm
      rw [jacobian_minor_eval] at he
      simp only [segreVec_apply] at he
      dsimp only [dx, dy]
      field_simp [hi₀, hj₀]
      linear_combination he
    have hdx : dx ∈ LinearMap.ker (fermatTanForm x) := by
      rw [LinearMap.mem_ker]
      have hfj : fxPoly j₀ ∈ P_X := by
        simp only [P_X, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl (Or.inr ⟨j₀, rfl⟩)
      have he := hker _ hfj
      rw [jacobian_fx_eval] at he
      simp only [segreVec_apply, hw] at he
      have hmul : 4 * y j₀ ^ 4 * fermatTanForm x dx = 0 := by
        rw [fermatTanForm_apply]; unfold fermat at hfx
        linear_combination he - 4 * y j₀ ^ 3 * dy j₀ * hfx
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 4 hj₀))
    have hdy : dy ∈ LinearMap.ker (fermatTanForm y) := by
      rw [LinearMap.mem_ker]
      have hfi : fyPoly i₀ ∈ P_X := by
        simp only [P_X, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr ⟨i₀, rfl⟩
      have he := hker _ hfi
      rw [jacobian_fy_eval] at he
      simp only [segreVec_apply, hw] at he
      have hmul : 4 * x i₀ ^ 4 * fermatTanForm y dy = 0 := by
        rw [fermatTanForm_apply]; unfold fermat at hfy
        linear_combination he - 4 * x i₀ ^ 3 * dx i₀ * hfy
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 4 hi₀))
    exact ⟨dx, dy, hdx, hdy, hw⟩
  · rintro ⟨dx, dy, hdx, hdy, hw⟩ f hf
    rw [LinearMap.mem_ker] at hdx hdy
    simp only [P_X, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with (⟨⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩
    · rw [jacobian_minor_eval]
      simp only [segreVec_apply, hw]; ring
    · rw [jacobian_fx_eval]
      simp only [segreVec_apply, hw]
      rw [fermatTanForm_apply] at hdx; unfold fermat at hfx
      linear_combination 4 * y j ^ 4 * hdx + 4 * y j ^ 3 * dy j * hfx
    · rw [jacobian_fy_eval]
      simp only [segreVec_apply, hw]
      rw [fermatTanForm_apply] at hdy; unfold fermat at hfy
      linear_combination 4 * x i ^ 4 * hdy + 4 * x i ^ 3 * dx i * hfy

private lemma finrank_ker_PX {x y : Fin 3 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hfx : fermat x = 0) (hfy : fermat y = 0) :
    Module.finrank ℂ (LinearMap.ker (jacobianMap P_X (segreVec x y))) = 3 := by
  let Tx := LinearMap.ker (fermatTanForm x)
  let Ty := LinearMap.ker (fermatTanForm y)
  let Φ : Tx × Ty →ₗ[ℂ] LinearMap.ker (jacobianMap P_X (segreVec x y)) :=
    { toFun := fun p =>
        ⟨fun k => p.1.1 (segreEquiv.symm k).1 * y (segreEquiv.symm k).2 +
                  x (segreEquiv.symm k).1 * p.2.1 (segreEquiv.symm k).2,
         (mem_ker_PX_iff hx hy hfx hfy _).mpr ⟨p.1.1, p.2.1, p.1.2, p.2.2, fun i j => by simp⟩⟩
      map_add' := fun p q => by ext k; simp; ring
      map_smul' := fun c p => by ext k; simp; ring }
  have hsurj : Function.Surjective Φ := by
    rintro ⟨w, hw⟩
    obtain ⟨dx, dy, hdx, hdy, hwe⟩ := (mem_ker_PX_iff hx hy hfx hfy w).mp hw
    refine ⟨(⟨dx, hdx⟩, ⟨dy, hdy⟩), ?_⟩
    ext k
    rw [← segreEquiv.apply_symm_apply k]
    generalize segreEquiv.symm k = p; rcases p with ⟨i, j⟩
    simpa [Φ] using (hwe i j).symm
  have hxT : x ∈ Tx := by
    rw [LinearMap.mem_ker, fermatTanForm_apply]; unfold fermat at hfx; linear_combination hfx
  have hyT : -y ∈ Ty := by
    rw [LinearMap.mem_ker, fermatTanForm_apply]; unfold fermat at hfy
    simp only [Pi.neg_apply]; linear_combination -hfy
  let gen : Tx × Ty := (⟨x, hxT⟩, ⟨-y, hyT⟩)
  have hgen_ne : gen ≠ 0 := by
    intro h0; exact hx (congrArg (fun p : Tx × Ty => p.1.1) h0)
  have hker_eq : LinearMap.ker Φ = Submodule.span ℂ ({gen} : Set (Tx × Ty)) := by
    apply le_antisymm
    · intro p hp
      rw [LinearMap.mem_ker] at hp
      have hij : ∀ i j, p.1.1 i * y j + x i * p.2.1 j = 0 := fun i j => by
        have := congrFun (congrArg Subtype.val hp) (segreEquiv (i, j))
        simpa [Φ] using this
      have hx0 : ∃ i, x i ≠ 0 := by
        by_contra h; apply hx; ext i; by_contra hi; exact h ⟨i, hi⟩
      have hy0 : ∃ j, y j ≠ 0 := by
        by_contra h; apply hy; ext j; by_contra hj; exact h ⟨j, hj⟩
      rcases hx0 with ⟨i₀, hi₀⟩
      rcases hy0 with ⟨j₀, hj₀⟩
      let c : ℂ := p.1.1 i₀ / x i₀
      rw [Submodule.mem_span_singleton]
      refine ⟨c, ?_⟩
      ext i
      · change c * x i = p.1.1 i
        have h1 := hij i j₀
        have h2 := hij i₀ j₀
        dsimp only [c]; field_simp [hi₀]
        have : (p.1.1 i₀ * x i - p.1.1 i * x i₀) * y j₀ = 0 := by
          linear_combination x i * h2 - x i₀ * h1
        linear_combination (mul_eq_zero.mp this).resolve_right hj₀
      · change c * (-y i) = p.2.1 i
        have h1 := hij i₀ i
        dsimp only [c]; field_simp [hi₀]
        linear_combination -h1
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      ext k; simp [Φ, gen]
  have hfx_dim : Module.finrank ℂ Tx = 2 := by
    have h := finrank_ker_linearForm (fermatTanForm_ne_zero hx)
    change Module.finrank ℂ (LinearMap.ker (fermatTanForm x)) = 2; omega
  have hfy_dim : Module.finrank ℂ Ty = 2 := by
    have h := finrank_ker_linearForm (fermatTanForm_ne_zero hy)
    change Module.finrank ℂ (LinearMap.ker (fermatTanForm y)) = 2; omega
  have hdom : Module.finrank ℂ (Tx × Ty) = 4 := by
    rw [Module.finrank_prod, hfx_dim, hfy_dim]
  have hker_dim : Module.finrank ℂ (LinearMap.ker Φ) = 1 := by
    rw [hker_eq, finrank_span_singleton hgen_ne]
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hdom, hker_dim] at hrk
  omega

private lemma d_hY_ne_zero_on_ker_PX {x y : Fin 3 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hfx : fermat x = 0) (hfy : fermat y = 0) (hL : bilinL x y = 0) :
    ∃ (dx dy : Fin 3 → ℂ),
      dx ∈ LinearMap.ker (fermatTanForm x) ∧
      dy ∈ LinearMap.ker (fermatTanForm y) ∧
      bilinL dx y + bilinL x dy ≠ 0 := by
  by_contra hall
  have hzero : ∀ dx dy, dx ∈ LinearMap.ker (fermatTanForm x) →
      dy ∈ LinearMap.ker (fermatTanForm y) → bilinL dx y + bilinL x dy = 0 :=
    fun dx dy hx' hy' => by
    by_contra hne; exact hall ⟨dx, dy, hx', hy', hne⟩
  let gx : (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun dx => bilinL dx y
      map_add' := fun a b => by simp [bilinL]; ring
      map_smul' := fun c a => by simp [bilinL]; ring }
  let gy : (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun dy => bilinL x dy
      map_add' := fun a b => by simp [bilinL]; ring
      map_smul' := fun c a => by simp [bilinL]; ring }
  have hgx : LinearMap.ker (fermatTanForm x) ≤ LinearMap.ker gx := fun dx hdx => by
    rw [LinearMap.mem_ker]
    have := hzero dx 0 hdx (Submodule.zero_mem _)
    simpa [gx, bilinL] using this
  have hgy : LinearMap.ker (fermatTanForm y) ≤ LinearMap.ker gy := fun dy hdy => by
    rw [LinearMap.mem_ker]
    have := hzero 0 dy (Submodule.zero_mem _) hdy
    simpa [gy, bilinL] using this
  obtain ⟨lam, hlam⟩ := exists_smul_eq_of_ker_le (fermatTanForm_ne_zero hx) hgx
  obtain ⟨mu, hmu⟩ := exists_smul_eq_of_ker_le (fermatTanForm_ne_zero hy) hgy
  have ex0 := congrFun (congrArg DFunLike.coe hlam) ![1, 0, 0]
  have ex1 := congrFun (congrArg DFunLike.coe hlam) ![0, 1, 0]
  have ex2 := congrFun (congrArg DFunLike.coe hlam) ![0, 0, 1]
  have ey0 := congrFun (congrArg DFunLike.coe hmu) ![1, 0, 0]
  have ey1 := congrFun (congrArg DFunLike.coe hmu) ![0, 1, 0]
  have ey2 := congrFun (congrArg DFunLike.coe hmu) ![0, 0, 1]
  simp only [gx, gy, fermatTanForm_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.coe_mk,
    AddHom.coe_mk, bilinL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, add_zero, zero_add]
    at ex0 ex1 ex2 ey0 ey1 ey2
  exact bilinL_smooth hx hy hfx hfy hL lam mu
    (by linear_combination ex0) (by linear_combination ex1) (by linear_combination ex2)
    (by linear_combination ey0) (by linear_combination ey1) (by linear_combination ey2)

private lemma finrank_ker_PY {x y : Fin 3 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hfx : fermat x = 0) (hfy : fermat y = 0) (hL : bilinL x y = 0) :
    Module.finrank ℂ (LinearMap.ker (jacobianMap P_Y (segreVec x y))) = 2 := by
  let KX := LinearMap.ker (jacobianMap P_X (segreVec x y))
  let ψ : KX →ₗ[ℂ] ℂ :=
    { toFun := fun w => ∑ k : Fin 9, MvPolynomial.eval (segreVec x y)
        (MvPolynomial.pderiv k h_Y) * w.1 k
      map_add' := fun a b => by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    obtain ⟨dx, dy, hdx, hdy, hne⟩ := d_hY_ne_zero_on_ker_PX hx hy hfx hfy hL
    let w : Fin 9 → ℂ := fun k =>
      dx (segreEquiv.symm k).1 * y (segreEquiv.symm k).2 +
      x (segreEquiv.symm k).1 * dy (segreEquiv.symm k).2
    have hw : w ∈ KX :=
      (mem_ker_PX_iff hx hy hfx hfy w).mpr ⟨dx, dy, hdx, hdy, fun i j => by simp [w]⟩
    have hv := congrFun (congrArg DFunLike.coe h0) ⟨w, hw⟩
    change ψ ⟨w, hw⟩ = 0 at hv
    dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk] at hv
    rw [jacobian_h_Y_eval] at hv
    apply hne
    unfold bilinL
    simp only [w, Equiv.symm_apply_apply] at hv
    linear_combination hv
  have hsurj : Function.Surjective ψ := by
    have hex : ∃ w₀, ψ w₀ ≠ 0 := by
      by_contra h; apply hψ_ne; ext w; by_contra hw; exact h ⟨w, hw⟩
    rcases hex with ⟨w₀, hw₀⟩
    intro c; exact ⟨(c / ψ w₀) • w₀, by rw [map_smul, smul_eq_mul]; field_simp [hw₀]⟩
  have hdim_ker : Module.finrank ℂ (LinearMap.ker ψ) = 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker ψ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      finrank_ker_PX hx hy hfx hfy] at hrk
    omega
  have hle : LinearMap.ker (jacobianMap P_Y (segreVec x y)) ≤ KX := fun w hw =>
    (mem_ker_jacobianMap_iff).mpr fun f hf =>
      (mem_ker_jacobianMap_iff).mp hw f (Finset.mem_insert_of_mem hf)
  have hmap : Submodule.comap KX.subtype (LinearMap.ker (jacobianMap P_Y (segreVec x y))) =
      LinearMap.ker ψ := by
    ext ⟨w, hwX⟩
    simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker]
    constructor
    · intro hwY
      exact (mem_ker_jacobianMap_iff).mp hwY h_Y (Finset.mem_insert_self _ _)
    · intro h0
      exact (mem_ker_jacobianMap_iff).mpr fun f hf => by
        rcases Finset.mem_insert.mp hf with rfl | hfX
        · exact h0
        · exact (mem_ker_jacobianMap_iff).mp hwX f hfX
  have heq_sub : LinearMap.ker (jacobianMap P_Y (segreVec x y)) =
      Submodule.map KX.subtype (LinearMap.ker ψ) := by
    rw [← hmap, Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right hle]
  rw [heq_sub, Submodule.finrank_map_subtype_eq, hdim_ker]

/-! ### Section 4b: Holomorphic charts on `Y` via the inverse function theorem -/

private lemma bilinL_partial_ne_zero {q₁ q₂ : fermatSet}
    (c₁ : FermatChartData q₁) (c₂ : FermatChartData q₂)
    (hL : bilinL (fermatVec c₁.σ c₁.u₀ c₁.v₀) (fermatVec c₂.σ c₂.u₀ c₂.v₀) = 0) :
    let x := fermatVec c₁.σ c₁.u₀ c₁.v₀
    let y := fermatVec c₂.σ c₂.u₀ c₂.v₀
    let dx := fun i => (![(0 : ℂ), 1, -(c₁.u₀ ^ 3 / c₁.v₀ ^ 3)] : Fin 3 → ℂ) (c₁.σ.symm i)
    let dy := fun j => (![(0 : ℂ), 1, -(c₂.u₀ ^ 3 / c₂.v₀ ^ 3)] : Fin 3 → ℂ) (c₂.σ.symm j)
    bilinL dx y ≠ 0 ∨ bilinL x dy ≠ 0 := by
  intro x y dx dy
  by_contra hboth
  have hdx0 : bilinL dx y = 0 := by by_contra h; exact hboth (Or.inl h)
  have hdy0 : bilinL x dy = 0 := by by_contra h; exact hboth (Or.inr h)
  have hfx : fermat x = 0 := by rw [fermat_fermatVec]; exact c₁.hferm
  have hfy : fermat y = 0 := by rw [fermat_fermatVec]; exact c₂.hferm
  have hx_ne : x ≠ 0 := fermatVec_ne_zero _ _ _
  have hy_ne : y ≠ 0 := fermatVec_ne_zero _ _ _
  obtain ⟨ux, uy, hux, huy, hne⟩ := d_hY_ne_zero_on_ker_PX hx_ne hy_ne hfx hfy hL
  have hspan : ∀ (σ : Equiv.Perm (Fin 3)) (u₀ v₀ : ℂ) (hv₀ : v₀ ≠ 0)
      (hf : 1 + u₀ ^ 4 + v₀ ^ 4 = 0) (u : Fin 3 → ℂ),
      u ∈ LinearMap.ker (fermatTanForm (fermatVec σ u₀ v₀)) →
      let xv := fermatVec σ u₀ v₀
      let dv := fun i => (![(0 : ℂ), 1, -(u₀ ^ 3 / v₀ ^ 3)] : Fin 3 → ℂ) (σ.symm i)
      u = u (σ 0) • xv + (u (σ 1) - u (σ 0) * u₀) • dv := by
    intro σ u₀ v₀ hv₀ hf u hu xv dv
    rw [LinearMap.mem_ker] at hu
    have hsum : ∑ i : Fin 3, (xv (σ i) ^ 3 * u (σ i) : ℂ) =
        ∑ i : Fin 3, (xv i ^ 3 * u i : ℂ) := Fintype.sum_equiv σ _ _ (fun _ => rfl)
    simp only [Fin.sum_univ_three] at hsum
    have heq : u (σ 0) + u₀ ^ 3 * u (σ 1) + v₀ ^ 3 * u (σ 2) = 0 := by
      have h1 : fermatTanForm xv u = 0 := hu
      rw [fermatTanForm_apply, ← hsum] at h1
      simpa [xv, fermatVec_apply_0, fermatVec_apply_1, fermatVec_apply_2] using h1
    ext i
    have hi : i = σ (σ.symm i) := (σ.apply_symm_apply i).symm
    rw [hi]; generalize σ.symm i = k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    match k with
    | 0 => simp [xv, dv, fermatVec_apply_0]
    | 1 => simp [xv, dv, fermatVec_apply_1]
    | 2 =>
      have hxv2 : xv (σ 2) = v₀ := fermatVec_apply_2 σ u₀ v₀
      have hdv2 : dv (σ 2) = -(u₀ ^ 3 / v₀ ^ 3) := by simp [dv]
      rw [hxv2, hdv2]
      field_simp [hv₀]
      linear_combination heq - u (σ 0) * hf
  have hux_s := hspan c₁.σ c₁.u₀ c₁.v₀ c₁.hv₀ c₁.hferm ux hux
  have huy_s := hspan c₂.σ c₂.u₀ c₂.v₀ c₂.hv₀ c₂.hferm uy huy
  apply hne
  have hlin_l : ∀ a b : ℂ, bilinL (a • x + b • dx) y = a * bilinL x y + b * bilinL dx y :=
    fun a b => by simp [bilinL]; ring
  have hlin_r : ∀ a b : ℂ, bilinL x (a • y + b • dy) = a * bilinL x y + b * bilinL x dy :=
    fun a b => by simp [bilinL]; ring
  rw [hux_s, huy_s, hlin_l, hlin_r, hL, hdx0, hdy0]; ring

private lemma exists_hol_implicit {H : ℂ × ℂ → ℂ} {p q : ℂ × ℂ → ℂ}
    {a b : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hH0 : H (a, b) = 0)
    (hderiv : ∀ z ∈ ball (a, b) ρ,
      HasStrictFDerivAt H
        (p z • ContinuousLinearMap.fst ℂ ℂ ℂ + q z • ContinuousLinearMap.snd ℂ ℂ ℂ) z)
    (hq_ne : ∀ z ∈ ball (a, b) ρ, q z ≠ 0) :
    ∃ (g : ℂ → ℂ) (r₁ r₂ : ℝ), 0 < r₁ ∧ 0 < r₂ ∧
      ball a r₁ ×ˢ ball b r₂ ⊆ ball (a, b) ρ ∧
      g a = b ∧
      (∀ u ∈ ball a r₁, g u ∈ ball b r₂ ∧ H (u, g u) = 0 ∧ DifferentiableAt ℂ g u) ∧
      (∀ u ∈ ball a r₁, ∀ w ∈ ball b r₂, H (u, w) = 0 → w = g u) := by
  let Φ : ℂ × ℂ → ℂ × ℂ := fun z => (z.1, H z)
  let mkEquiv : ∀ z ∈ ball (a, b) ρ, (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := fun z hz =>
    let qz := q z
    let pz := p z
    let hq := hq_ne z hz
    { toFun := fun d => (d.1, pz * d.1 + qz * d.2)
      map_add' := fun d₁ d₂ => Prod.ext (by simp) (by simp; ring)
      map_smul' := fun c d => Prod.ext (by simp) (by simp; ring)
      invFun := fun d => (d.1, qz⁻¹ * (d.2 - pz * d.1))
      left_inv := fun d => Prod.ext rfl (by
        change qz⁻¹ * (pz * d.1 + qz * d.2 - pz * d.1) = d.2
        have hq' : qz ≠ 0 := hq; field_simp [hq']; ring)
      right_inv := fun d => Prod.ext rfl (by
        change pz * d.1 + qz * (qz⁻¹ * (d.2 - pz * d.1)) = d.2
        have hq' : qz ≠ 0 := hq; field_simp [hq']; ring)
      continuous_toFun := continuous_fst.prodMk
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        (continuous_const.mul (continuous_snd.sub (continuous_const.mul continuous_fst))) }
  have hΦ_deriv : ∀ z (hz : z ∈ ball (a, b) ρ),
      HasStrictFDerivAt Φ (mkEquiv z hz : ℂ × ℂ →L[ℂ] ℂ × ℂ) z := fun z hz => by
    have h1 : HasStrictFDerivAt (Prod.fst : ℂ × ℂ → ℂ) (ContinuousLinearMap.fst ℂ ℂ ℂ) z :=
      hasStrictFDerivAt_fst
    have h2 := hderiv z hz
    have heq : (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
        (p z • ContinuousLinearMap.fst ℂ ℂ ℂ + q z • ContinuousLinearMap.snd ℂ ℂ ℂ) =
        (mkEquiv z hz : ℂ × ℂ →L[ℂ] ℂ × ℂ) := by
      exact ContinuousLinearMap.ext fun d => Prod.ext (by simp [mkEquiv]) (by simp [mkEquiv])
    rw [← heq]
    exact h1.prodMk h2
  have hab : (a, b) ∈ ball (a, b) ρ := mem_ball_self hρ
  let ψ := (hΦ_deriv (a, b) hab).toOpenPartialHomeomorph Φ
  have hψ_src : (a, b) ∈ ψ.source := (hΦ_deriv (a, b) hab).mem_toOpenPartialHomeomorph_source
  have hψ_val : ψ (a, b) = (a, 0) := by
    change Φ (a, b) = (a, 0); simp [Φ, hH0]
  have hψ_tgt : (a, 0) ∈ ψ.target := by
    rw [← hψ_val]; exact ψ.map_source hψ_src
  let g : ℂ → ℂ := fun u => (ψ.symm (u, 0)).2
  have hsrc_open : IsOpen (ψ.source ∩ ball (a, b) ρ) := ψ.open_source.inter isOpen_ball
  obtain ⟨δs, hδs, hδs_sub⟩ := Metric.isOpen_iff.mp hsrc_open (a, b) ⟨hψ_src, hab⟩
  have hga : g a = b := by
    dsimp only [g]; rw [← hψ_val, ψ.left_inv hψ_src]
  have hg_cont : ContinuousAt (fun u : ℂ => ψ.symm (u, (0 : ℂ))) a :=
    ContinuousAt.comp (g := ψ.symm) (f := fun u : ℂ => (u, (0 : ℂ)))
      (ψ.continuousOn_symm.continuousAt (ψ.open_target.mem_nhds hψ_tgt))
      (continuous_id.prodMk continuous_const).continuousAt
  have hmem_tgt_g : ∀ᶠ u in 𝓝 a, (u, 0) ∈ ψ.target ∧ ψ.symm (u, 0) ∈ ball (a, b) δs := by
    have h1 : ∀ᶠ u in 𝓝 a, (u, 0) ∈ ψ.target :=
      ((continuous_id.prodMk continuous_const).continuousAt (x := a)).eventually
        (ψ.open_target.mem_nhds hψ_tgt)
    have h2 : ∀ᶠ u in 𝓝 a, ψ.symm (u, 0) ∈ ball (a, b) δs :=
      hg_cont.eventually (isOpen_ball.mem_nhds (by
        change ψ.symm (a, 0) ∈ ball (a, b) δs
        rw [← hψ_val, ψ.left_inv hψ_src]; exact mem_ball_self hδs))
    exact h1.and h2
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.eventually_nhds_iff_ball.mp hmem_tgt_g
  let r₁' := min r₁ δs
  have hr₁' : 0 < r₁' := lt_min hr₁ hδs
  have hprod_sub : ball a r₁' ×ˢ ball b δs ⊆ ψ.source ∩ ball (a, b) ρ := by
    rintro ⟨u, w⟩ ⟨hu, hw⟩
    apply hδs_sub
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le (mem_ball.mp hu) (min_le_right _ _)) (mem_ball.mp hw)
  refine ⟨g, r₁', δs, hr₁', hδs, hprod_sub.trans inter_subset_right, hga, ?_, ?_⟩
  · intro u hu
    have hu1 : u ∈ ball a r₁ := ball_subset_ball (min_le_left _ _) hu
    obtain ⟨hut, hus⟩ := hr₁_sub u hu1
    have hright : Φ (ψ.symm (u, 0)) = (u, 0) := ψ.right_inv hut
    have hfst : (ψ.symm (u, 0)).1 = u := congrArg Prod.fst hright
    have hHz : H (u, g u) = 0 := by
      have hsnd := congrArg Prod.snd hright
      dsimp only [Φ, g] at hsnd ⊢
      have hpair : (u, (ψ.symm (u, 0)).2) = ψ.symm (u, 0) := Prod.ext hfst.symm rfl
      rw [hpair]; exact hsnd
    have hgb : g u ∈ ball b δs := by
      rw [mem_ball]
      have hd := mem_ball.mp hus
      rw [Prod.dist_eq] at hd
      exact lt_of_le_of_lt (le_max_right _ _) hd
    have hdiff : DifferentiableAt ℂ g u := by
      have hz_mem : (u, g u) ∈ ball (a, b) ρ :=
        (hprod_sub (show (u, g u) ∈ ball a r₁' ×ˢ ball b δs from ⟨hu, hgb⟩)).2
      have hloc := (hΦ_deriv (u, g u) hz_mem).to_localInverse
      have hli := (hΦ_deriv (u, g u) hz_mem).eventually_left_inverse
      have hψ_eq : ψ.symm =ᶠ[𝓝 (u, 0)]
          (hΦ_deriv (u, g u) hz_mem).localInverse Φ (mkEquiv (u, g u) hz_mem) (u, g u) := by
        have hc : ContinuousAt ψ.symm (u, 0) :=
          ψ.continuousOn_symm.continuousAt (ψ.open_target.mem_nhds hut)
        have hval_u : ψ.symm (u, 0) = (u, g u) := Prod.ext hfst rfl
        have h1 : ∀ᶠ y in 𝓝 (u, 0),
            (hΦ_deriv (u, g u) hz_mem).localInverse Φ (mkEquiv (u, g u) hz_mem) (u, g u)
              (Φ (ψ.symm y)) = ψ.symm y := by
          have ht : Tendsto ψ.symm (𝓝 (u, 0)) (𝓝 (u, g u)) := by
            have := hc.tendsto; rwa [hval_u] at this
          exact ht.eventually hli
        have h2 : ∀ᶠ y in 𝓝 (u, 0), y ∈ ψ.target := ψ.open_target.mem_nhds hut
        filter_upwards [h1, h2] with y hy1 hy2
        have hry : Φ (ψ.symm y) = y := ψ.right_inv hy2
        rw [← hy1, hry]
      have hΦ_val : Φ (u, g u) = (u, 0) := Prod.ext rfl hHz
      rw [hΦ_val] at hloc
      have hsym_d : DifferentiableAt ℂ ψ.symm (u, 0) :=
        (hloc.congr_of_eventuallyEq hψ_eq.symm).differentiableAt
      exact differentiableAt_snd.comp u
        (hsym_d.comp u (differentiableAt_id.prodMk (differentiableAt_const 0)))
    exact ⟨hgb, hHz, hdiff⟩
  · intro u hu w hw hHw
    have hms : (u, w) ∈ ψ.source := (hprod_sub ⟨hu, hw⟩).1
    have hΦw : ψ (u, w) = (u, 0) := Prod.ext rfl hHw
    have := ψ.left_inv hms
    rw [hΦw] at this
    exact congrArg Prod.snd this.symm

private def Yset : Set (fermatSet × fermatSet) :=
  {p | (segreMap p).1 ∈ homogZeroLocus P_Y}

private lemma mem_Yset_iff {x y : Fin 3 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hfx : fermat x = 0) (hfy : fermat y = 0) :
    (⟨cpMk x hx, (mem_fermatSet_iff hx).mpr hfx⟩,
     ⟨cpMk y hy, (mem_fermatSet_iff hy).mpr hfy⟩) ∈ Yset ↔ bilinL x y = 0 := by
  change cpMk (segreVec x y) (segreVec_ne_zero hx hy) ∈ homogZeroLocus P_Y ↔ _
  rw [mem_homogZeroLocus_iff isHomog_P_Y]
  constructor
  · intro h; simpa [eval_h_Y_segre] using h h_Y (Finset.mem_insert_self _ _)
  · intro h f hf
    rcases Finset.mem_insert.mp hf with rfl | hfX
    · rw [eval_h_Y_segre]; exact h
    · exact eval_P_X_segre hfx hfy f hfX

private lemma isClosed_Yset : IsClosed Yset :=
  (isClosed_homogZeroLocus isHomog_P_Y).preimage
    (continuous_subtype_val.comp segreHomeo.continuous)

private noncomputable def yHomeo : Yset ≃ₜ homogZeroLocus P_Y :=
  have hsub : homogZeroLocus P_Y ⊆ homogZeroLocus P_X := fun x hx v hv hmk f hf =>
    hx v hv hmk f (Finset.mem_insert_of_mem hf)
  { toFun := fun p => ⟨(segreMap p.1).1, p.2⟩
    invFun := fun z =>
      ⟨segreHomeo.symm ⟨z.1, hsub z.2⟩, by
        show (segreMap (segreHomeo.symm ⟨z.1, hsub z.2⟩)).1 ∈ homogZeroLocus P_Y
        have := segreHomeo.apply_symm_apply ⟨z.1, hsub z.2⟩
        exact (congrArg Subtype.val this).symm ▸ z.2⟩
    left_inv := fun p => by
      apply Subtype.ext
      exact segreHomeo.symm_apply_apply p.1
    right_inv := fun z => by
      apply Subtype.ext
      change (segreHomeo (segreHomeo.symm ⟨z.1, hsub z.2⟩)).1 = z.1
      rw [segreHomeo.apply_symm_apply]
    continuous_toFun := (continuous_subtype_val.comp
      (segreHomeo.continuous.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun := (segreHomeo.symm.continuous.comp
      (continuous_subtype_val.subtype_mk (fun z => hsub z.2))).subtype_mk _ }

private lemma hasStrictFDerivAt_bilinL_chart {q₁ q₂ : fermatSet}
    (c₁ : FermatChartData q₁) (c₂ : FermatChartData q₂)
    {u w : ℂ} (hu : u ∈ ball c₁.u₀ c₁.r) (hw : w ∈ ball c₂.u₀ c₂.r) :
    let H : ℂ × ℂ → ℂ := fun z =>
      bilinL (fermatVec c₁.σ z.1 (quarticRoot c₁.v₀ z.1))
             (fermatVec c₂.σ z.2 (quarticRoot c₂.v₀ z.2))
    let xv := fermatVec c₁.σ u (quarticRoot c₁.v₀ u)
    let yv := fermatVec c₂.σ w (quarticRoot c₂.v₀ w)
    let dx := fun i => (![(0 : ℂ), 1, -(u ^ 3 / quarticRoot c₁.v₀ u ^ 3)] : Fin 3 → ℂ)
      (c₁.σ.symm i)
    let dy := fun j => (![(0 : ℂ), 1, -(w ^ 3 / quarticRoot c₂.v₀ w ^ 3)] : Fin 3 → ℂ)
      (c₂.σ.symm j)
    HasStrictFDerivAt H
      (bilinL dx yv • ContinuousLinearMap.fst ℂ ℂ ℂ +
       bilinL xv dy • ContinuousLinearMap.snd ℂ ℂ ℂ) (u, w) := by
  intro H xv yv dx dy
  have hq1 : HasStrictDerivAt (quarticRoot c₁.v₀) (-(u ^ 3 / quarticRoot c₁.v₀ u ^ 3)) u :=
    hasStrictDerivAt_quarticRoot c₁.hv₀
      (mem_slitPlane_of_norm_sub_one_lt (lt_trans (c₁.hslit u hu) (by norm_num)))
  have hq2 : HasStrictDerivAt (quarticRoot c₂.v₀) (-(w ^ 3 / quarticRoot c₂.v₀ w ^ 3)) w :=
    hasStrictDerivAt_quarticRoot c₂.hv₀
      (mem_slitPlane_of_norm_sub_one_lt (lt_trans (c₂.hslit w hw) (by norm_num)))
  have hx_d : ∀ i : Fin 3,
      HasStrictFDerivAt (fun z : ℂ × ℂ => fermatVec c₁.σ z.1 (quarticRoot c₁.v₀ z.1) i)
        (dx i • ContinuousLinearMap.fst ℂ ℂ ℂ) (u, w) := fun i => by
    have hi : i = c₁.σ (c₁.σ.symm i) := (c₁.σ.apply_symm_apply i).symm
    rw [hi]; generalize c₁.σ.symm i = k
    have hfst : HasStrictFDerivAt (Prod.fst : ℂ × ℂ → ℂ) (ContinuousLinearMap.fst ℂ ℂ ℂ) (u, w) :=
      hasStrictFDerivAt_fst
    match k with
    | 0 =>
      have h0 : dx (c₁.σ 0) • ContinuousLinearMap.fst ℂ ℂ ℂ = 0 :=
        ContinuousLinearMap.ext fun d => by
          have hd0 : dx (c₁.σ 0) = 0 := by simp [dx]
          simp [hd0]
      have hf : (fun z : ℂ × ℂ => fermatVec c₁.σ z.1 (quarticRoot c₁.v₀ z.1) (c₁.σ 0)) =
          fun _ => (1 : ℂ) := funext fun z => fermatVec_apply_0 _ _ _
      rw [h0, hf]; exact hasStrictFDerivAt_const (1 : ℂ) (u, w)
    | 1 =>
      have h1 : dx (c₁.σ 1) = 1 := by simp [dx]
      have hf : (fun z : ℂ × ℂ => fermatVec c₁.σ z.1 (quarticRoot c₁.v₀ z.1) (c₁.σ 1)) =
          Prod.fst := funext fun z => fermatVec_apply_1 _ _ _
      rw [h1, one_smul, hf]; exact hfst
    | 2 =>
      have h2 : dx (c₁.σ 2) = -(u ^ 3 / quarticRoot c₁.v₀ u ^ 3) := by simp [dx]
      have hf : (fun z : ℂ × ℂ => fermatVec c₁.σ z.1 (quarticRoot c₁.v₀ z.1) (c₁.σ 2)) =
          quarticRoot c₁.v₀ ∘ Prod.fst := funext fun z => fermatVec_apply_2 _ _ _
      have hl : dx (c₁.σ 2) • ContinuousLinearMap.fst ℂ ℂ ℂ =
          (ContinuousLinearMap.toSpanSingleton ℂ (-(u ^ 3 / quarticRoot c₁.v₀ u ^ 3))).comp
            (ContinuousLinearMap.fst ℂ ℂ ℂ) :=
        ContinuousLinearMap.ext fun d => by simp [h2]; ring
      rw [hf, hl]; exact hq1.hasStrictFDerivAt.comp (u, w) hfst
  have hy_d : ∀ j : Fin 3,
      HasStrictFDerivAt (fun z : ℂ × ℂ => fermatVec c₂.σ z.2 (quarticRoot c₂.v₀ z.2) j)
        (dy j • ContinuousLinearMap.snd ℂ ℂ ℂ) (u, w) := fun j => by
    have hj : j = c₂.σ (c₂.σ.symm j) := (c₂.σ.apply_symm_apply j).symm
    rw [hj]; generalize c₂.σ.symm j = k
    have hsnd : HasStrictFDerivAt (Prod.snd : ℂ × ℂ → ℂ) (ContinuousLinearMap.snd ℂ ℂ ℂ) (u, w) :=
      hasStrictFDerivAt_snd
    match k with
    | 0 =>
      have h0 : dy (c₂.σ 0) • ContinuousLinearMap.snd ℂ ℂ ℂ = 0 :=
        ContinuousLinearMap.ext fun d => by
          have hd0 : dy (c₂.σ 0) = 0 := by simp [dy]
          simp [hd0]
      have hf : (fun z : ℂ × ℂ => fermatVec c₂.σ z.2 (quarticRoot c₂.v₀ z.2) (c₂.σ 0)) =
          fun _ => (1 : ℂ) := funext fun z => fermatVec_apply_0 _ _ _
      rw [h0, hf]; exact hasStrictFDerivAt_const (1 : ℂ) (u, w)
    | 1 =>
      have h1 : dy (c₂.σ 1) = 1 := by simp [dy]
      have hf : (fun z : ℂ × ℂ => fermatVec c₂.σ z.2 (quarticRoot c₂.v₀ z.2) (c₂.σ 1)) =
          Prod.snd := funext fun z => fermatVec_apply_1 _ _ _
      rw [h1, one_smul, hf]; exact hsnd
    | 2 =>
      have h2 : dy (c₂.σ 2) = -(w ^ 3 / quarticRoot c₂.v₀ w ^ 3) := by simp [dy]
      have hf : (fun z : ℂ × ℂ => fermatVec c₂.σ z.2 (quarticRoot c₂.v₀ z.2) (c₂.σ 2)) =
          quarticRoot c₂.v₀ ∘ Prod.snd := funext fun z => fermatVec_apply_2 _ _ _
      have hl : dy (c₂.σ 2) • ContinuousLinearMap.snd ℂ ℂ ℂ =
          (ContinuousLinearMap.toSpanSingleton ℂ (-(w ^ 3 / quarticRoot c₂.v₀ w ^ 3))).comp
            (ContinuousLinearMap.snd ℂ ℂ ℂ) :=
        ContinuousLinearMap.ext fun d => by simp [h2]; ring
      rw [hf, hl]; exact hq2.hasStrictFDerivAt.comp (u, w) hsnd
  have hmul : ∀ i j : Fin 3,
      HasStrictFDerivAt
        (fun z : ℂ × ℂ =>
          fermatVec c₁.σ z.1 (quarticRoot c₁.v₀ z.1) i *
          fermatVec c₂.σ z.2 (quarticRoot c₂.v₀ z.2) j)
        ((dx i * yv j) • ContinuousLinearMap.fst ℂ ℂ ℂ +
         (xv i * dy j) • ContinuousLinearMap.snd ℂ ℂ ℂ) (u, w) := fun i j => by
    have hm := (hx_d i).mul (hy_d j)
    have hl : fermatVec c₁.σ u (quarticRoot c₁.v₀ u) i • (dy j • ContinuousLinearMap.snd ℂ ℂ ℂ) +
        fermatVec c₂.σ w (quarticRoot c₂.v₀ w) j • (dx i • ContinuousLinearMap.fst ℂ ℂ ℂ) =
        (dx i * yv j) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (xv i * dy j) • ContinuousLinearMap.snd ℂ ℂ ℂ :=
      ContinuousLinearMap.ext fun d => by simp [xv, yv]; ring
    rwa [hl] at hm
  have hsum := (((hmul 0 0).add (hmul 1 1)).add (hmul 2 0)).add ((hmul 2 2).const_mul (40 : ℂ))
  have hl : (((dx 0 * yv 0) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (xv 0 * dy 0) • ContinuousLinearMap.snd ℂ ℂ ℂ) +
      ((dx 1 * yv 1) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (xv 1 * dy 1) • ContinuousLinearMap.snd ℂ ℂ ℂ) +
      ((dx 2 * yv 0) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (xv 2 * dy 0) • ContinuousLinearMap.snd ℂ ℂ ℂ)) +
      (40 : ℂ) • ((dx 2 * yv 2) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (xv 2 * dy 2) • ContinuousLinearMap.snd ℂ ℂ ℂ) =
      bilinL dx yv • ContinuousLinearMap.fst ℂ ℂ ℂ +
      bilinL xv dy • ContinuousLinearMap.snd ℂ ℂ ℂ :=
    ContinuousLinearMap.ext fun d => by simp [bilinL]; ring
  rwa [hl] at hsum

private structure YChartData (p : Yset) where
  u₀ : ℂ
  r : ℝ
  hr : 0 < r
  U : Set Yset
  hUo : IsOpen U
  hpU : p ∈ U
  xv : ℂ → Fin 3 → ℂ
  yv : ℂ → Fin 3 → ℂ
  hxv_ne : ∀ z ∈ ball u₀ r, xv z ≠ 0
  hyv_ne : ∀ z ∈ ball u₀ r, yv z ≠ 0
  hxv_ferm : ∀ z ∈ ball u₀ r, fermat (xv z) = 0
  hyv_ferm : ∀ z ∈ ball u₀ r, fermat (yv z) = 0
  hbil : ∀ z ∈ ball u₀ r, bilinL (xv z) (yv z) = 0
  hxv_diff : ∀ z ∈ ball u₀ r, DifferentiableAt ℂ xv z
  hyv_diff : ∀ z ∈ ball u₀ r, DifferentiableAt ℂ yv z
  γ : ℂ → Yset
  hγ_eq : ∀ z (hz : z ∈ ball u₀ r),
    (γ z).1 = (⟨cpMk (xv z) (hxv_ne z hz), (mem_fermatSet_iff _).mpr (hxv_ferm z hz)⟩,
               ⟨cpMk (yv z) (hyv_ne z hz), (mem_fermatSet_iff _).mpr (hyv_ferm z hz)⟩)
  hγ0 : γ u₀ = p
  hγ_maps : MapsTo γ (ball u₀ r) U
  hγ_cont : ContinuousOn γ (ball u₀ r)
  hγ_inj : InjOn γ (ball u₀ r)
  hγ_open : ∀ V ⊆ ball u₀ r, IsOpen V → IsOpen (γ '' V)

private lemma differentiableAt_fermatVec_chart {q : fermatSet} (cd : FermatChartData q)
    {u : ℂ} (hu : u ∈ ball cd.u₀ cd.r) :
    DifferentiableAt ℂ (fun z => fermatVec cd.σ z (quarticRoot cd.v₀ z)) u := by
  rw [differentiableAt_pi]; intro i
  have hi : i = cd.σ (cd.σ.symm i) := (cd.σ.apply_symm_apply i).symm
  rw [hi]; generalize cd.σ.symm i = k
  match k with
  | 0 =>
    have : (fun z => fermatVec cd.σ z (quarticRoot cd.v₀ z) (cd.σ 0)) = fun _ => 1 :=
      funext fun z => fermatVec_apply_0 _ _ _
    rw [this]; exact differentiableAt_const 1
  | 1 =>
    have : (fun z => fermatVec cd.σ z (quarticRoot cd.v₀ z) (cd.σ 1)) = id :=
      funext fun z => fermatVec_apply_1 _ _ _
    rw [this]; exact differentiableAt_id
  | 2 =>
    have : (fun z => fermatVec cd.σ z (quarticRoot cd.v₀ z) (cd.σ 2)) = quarticRoot cd.v₀ :=
      funext fun z => fermatVec_apply_2 _ _ _
    rw [this]
    exact (hasStrictDerivAt_quarticRoot cd.hv₀
      (mem_slitPlane_of_norm_sub_one_lt
        (lt_trans (cd.hslit u hu) (by norm_num)))).hasDerivAt.differentiableAt

private lemma isOpen_fermat_coord_pre {q : fermatSet} (cd : FermatChartData q)
    {V : Set ℂ} (hVo : IsOpen V) :
    IsOpen {x : fermatSet | x ∈ cd.openSet ∧ chartCoord (cd.σ 0) x.1 (cd.σ 1) ∈ V} := by
  have hc : ContinuousOn (fun x : fermatSet => chartCoord (cd.σ 0) x.1 (cd.σ 1)) cd.openSet :=
    (continuous_apply (cd.σ 1)).continuousOn.comp
      ((continuousOn_chartCoord (cd.σ 0)).comp continuous_subtype_val.continuousOn
        (fun _ h => h.1)) (mapsTo_univ _ _)
  exact hc.isOpen_inter_preimage cd.isOpen_openSet hVo

private lemma fermat_param_mem_ferm {q : fermatSet} (cd : FermatChartData q)
    {u : ℂ} (hu : u ∈ ball cd.u₀ cd.r) :
    fermat (fermatVec cd.σ u (quarticRoot cd.v₀ u)) = 0 := by
  rw [fermat_fermatVec, quarticRoot_pow_four cd.hv₀
    (Complex.slitPlane_ne_zero
      (mem_slitPlane_of_norm_sub_one_lt (lt_trans (cd.hslit u hu) (by norm_num))))]
  ring

private lemma exists_YChartData (p : Yset) : Nonempty (YChartData p) := by
  let c₁ : FermatChartData p.1.1 := (exists_fermatChart p.1.1).some
  let c₂ : FermatChartData p.1.2 := (exists_fermatChart p.1.2).some
  have hqr1_0 : quarticRoot c₁.v₀ c₁.u₀ = c₁.v₀ := quarticRoot_self c₁.hv₀ c₁.hferm
  have hqr2_0 : quarticRoot c₂.v₀ c₂.u₀ = c₂.v₀ := quarticRoot_self c₂.hv₀ c₂.hferm
  have hL0 : bilinL (fermatVec c₁.σ c₁.u₀ c₁.v₀) (fermatVec c₂.σ c₂.u₀ c₂.v₀) = 0 := by
    have he1 : p.1.1 = ⟨cpMk (fermatVec c₁.σ c₁.u₀ c₁.v₀) (fermatVec_ne_zero _ _ _),
      (mem_fermatSet_iff _).mpr (by rw [fermat_fermatVec]; exact c₁.hferm)⟩ := Subtype.ext c₁.hq_eq
    have he2 : p.1.2 = ⟨cpMk (fermatVec c₂.σ c₂.u₀ c₂.v₀) (fermatVec_ne_zero _ _ _),
      (mem_fermatSet_iff _).mpr (by rw [fermat_fermatVec]; exact c₂.hferm)⟩ := Subtype.ext c₂.hq_eq
    have hp := p.2
    exact (mem_Yset_iff (fermatVec_ne_zero _ _ _) (fermatVec_ne_zero _ _ _)
      (by rw [fermat_fermatVec]; exact c₁.hferm)
      (by rw [fermat_fermatVec]; exact c₂.hferm)).mp (by rwa [← he1, ← he2])
  let H : ℂ × ℂ → ℂ := fun z =>
    bilinL (fermatVec c₁.σ z.1 (quarticRoot c₁.v₀ z.1))
           (fermatVec c₂.σ z.2 (quarticRoot c₂.v₀ z.2))
  let px : ℂ × ℂ → ℂ := fun z =>
    bilinL (fun i => (![(0 : ℂ), 1, -(z.1 ^ 3 / quarticRoot c₁.v₀ z.1 ^ 3)] : Fin 3 → ℂ)
      (c₁.σ.symm i)) (fermatVec c₂.σ z.2 (quarticRoot c₂.v₀ z.2))
  let qy : ℂ × ℂ → ℂ := fun z =>
    bilinL (fermatVec c₁.σ z.1 (quarticRoot c₁.v₀ z.1))
      (fun j => (![(0 : ℂ), 1, -(z.2 ^ 3 / quarticRoot c₂.v₀ z.2 ^ 3)] : Fin 3 → ℂ)
        (c₂.σ.symm j))
  have hq1_c : ContinuousOn (quarticRoot c₁.v₀) (ball c₁.u₀ c₁.r) := fun u hu =>
    (hasStrictDerivAt_quarticRoot c₁.hv₀
      (mem_slitPlane_of_norm_sub_one_lt
        (lt_trans (c₁.hslit u hu) (by norm_num)))).hasDerivAt.continuousAt.continuousWithinAt
  have hq2_c : ContinuousOn (quarticRoot c₂.v₀) (ball c₂.u₀ c₂.r) := fun w hw =>
    (hasStrictDerivAt_quarticRoot c₂.hv₀
      (mem_slitPlane_of_norm_sub_one_lt
        (lt_trans (c₂.hslit w hw) (by norm_num)))).hasDerivAt.continuousAt.continuousWithinAt
  have hrm : 0 < min c₁.r c₂.r := lt_min c₁.hr c₂.hr
  have hball_sub : ∀ z ∈ ball (c₁.u₀, c₂.u₀) (min c₁.r c₂.r),
      z.1 ∈ ball c₁.u₀ c₁.r ∧ z.2 ∈ ball c₂.u₀ c₂.r := fun z hz => by
    rw [mem_ball, Prod.dist_eq] at hz
    exact ⟨lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hz) (min_le_left _ _),
           lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hz) (min_le_right _ _)⟩
  have hq1_at : ContinuousAt (fun z : ℂ × ℂ => quarticRoot c₁.v₀ z.1) (c₁.u₀, c₂.u₀) :=
    ContinuousAt.comp (g := quarticRoot c₁.v₀) (f := Prod.fst)
      (hq1_c.continuousAt (isOpen_ball.mem_nhds (mem_ball_self c₁.hr))) continuousAt_fst
  have hq2_at : ContinuousAt (fun z : ℂ × ℂ => quarticRoot c₂.v₀ z.2) (c₁.u₀, c₂.u₀) :=
    ContinuousAt.comp (g := quarticRoot c₂.v₀) (f := Prod.snd)
      (hq2_c.continuousAt (isOpen_ball.mem_nhds (mem_ball_self c₂.hr))) continuousAt_snd
  have hv1_at : ∀ i, ContinuousAt (fun z : ℂ × ℂ =>
      fermatVec c₁.σ z.1 (quarticRoot c₁.v₀ z.1) i) (c₁.u₀, c₂.u₀) := fun i => by
    have hi : i = c₁.σ (c₁.σ.symm i) := (c₁.σ.apply_symm_apply i).symm
    rw [hi]; generalize c₁.σ.symm i = k; match k with
    | 0 => simp only [fermatVec_apply_0]; exact continuousAt_const
    | 1 => simp only [fermatVec_apply_1]; exact continuousAt_fst
    | 2 => simp only [fermatVec_apply_2]; exact hq1_at
  have hv2_at : ∀ j, ContinuousAt (fun z : ℂ × ℂ =>
      fermatVec c₂.σ z.2 (quarticRoot c₂.v₀ z.2) j) (c₁.u₀, c₂.u₀) := fun j => by
    have hj : j = c₂.σ (c₂.σ.symm j) := (c₂.σ.apply_symm_apply j).symm
    rw [hj]; generalize c₂.σ.symm j = k; match k with
    | 0 => simp only [fermatVec_apply_0]; exact continuousAt_const
    | 1 => simp only [fermatVec_apply_1]; exact continuousAt_snd
    | 2 => simp only [fermatVec_apply_2]; exact hq2_at
  have hpx_cont : ContinuousAt px (c₁.u₀, c₂.u₀) := by
    have hd1 : ∀ i, ContinuousAt (fun z : ℂ × ℂ =>
        (![(0 : ℂ), 1, -(z.1 ^ 3 / quarticRoot c₁.v₀ z.1 ^ 3)] : Fin 3 → ℂ) (c₁.σ.symm i))
        (c₁.u₀, c₂.u₀) := fun i => by
      generalize c₁.σ.symm i = k; match k with
      | 0 => exact continuousAt_const
      | 1 => exact continuousAt_const
      | 2 => exact ((continuousAt_fst.pow 3).div (hq1_at.pow 3)
          (pow_ne_zero 3 (by simpa [hqr1_0] using c₁.hv₀))).neg
    exact ((((hd1 0).mul (hv2_at 0)).add ((hd1 1).mul (hv2_at 1))).add
      ((hd1 2).mul (hv2_at 0))).add (continuousAt_const.mul ((hd1 2).mul (hv2_at 2)))
  have hqy_cont : ContinuousAt qy (c₁.u₀, c₂.u₀) := by
    have hd2 : ∀ j, ContinuousAt (fun z : ℂ × ℂ =>
        (![(0 : ℂ), 1, -(z.2 ^ 3 / quarticRoot c₂.v₀ z.2 ^ 3)] : Fin 3 → ℂ) (c₂.σ.symm j))
        (c₁.u₀, c₂.u₀) := fun j => by
      generalize c₂.σ.symm j = k; match k with
      | 0 => exact continuousAt_const
      | 1 => exact continuousAt_const
      | 2 => exact ((continuousAt_snd.pow 3).div (hq2_at.pow 3)
          (pow_ne_zero 3 (by simpa [hqr2_0] using c₂.hv₀))).neg
    exact ((((hv1_at 0).mul (hd2 0)).add ((hv1_at 1).mul (hd2 1))).add
      ((hv1_at 2).mul (hd2 0))).add (continuousAt_const.mul ((hv1_at 2).mul (hd2 2)))
  have hpc1 : chartCoord (c₁.σ 0) p.1.1.1 (c₁.σ 1) = c₁.u₀ := by
    rw [c₁.hq_eq, chartCoord_mk]
    simp [fermatVec_apply_0, fermatVec_apply_1]
  have hpc2 : chartCoord (c₂.σ 0) p.1.2.1 (c₂.σ 1) = c₂.u₀ := by
    rw [c₂.hq_eq, chartCoord_mk]
    simp [fermatVec_apply_0, fermatVec_apply_1]
  classical
  rcases bilinL_partial_ne_zero c₁ c₂ hL0 with hpx_ne0 | hqy_ne0
  · -- Branch 1: `∂H/∂u ≠ 0`, solve `u = g w`
    have hpx_at : px (c₁.u₀, c₂.u₀) ≠ 0 := by simpa [px, hqr1_0, hqr2_0] using hpx_ne0
    obtain ⟨ρ₁, hρ₁, hρ₁_sub⟩ := Metric.eventually_nhds_iff_ball.mp
      (hpx_cont.eventually (isOpen_ne.mem_nhds hpx_at))
    let ρ := min ρ₁ (min c₁.r c₂.r)
    have hρ : 0 < ρ := lt_min hρ₁ hrm
    let Hs : ℂ × ℂ → ℂ := fun z => H (z.2, z.1)
    have hHs_d : ∀ z ∈ ball (c₂.u₀, c₁.u₀) ρ,
        HasStrictFDerivAt Hs
          (qy (z.2, z.1) • ContinuousLinearMap.fst ℂ ℂ ℂ +
           px (z.2, z.1) • ContinuousLinearMap.snd ℂ ℂ ℂ) z := fun z hz => by
      have hsw : (z.2, z.1) ∈ ball (c₁.u₀, c₂.u₀) (min c₁.r c₂.r) := by
        rw [mem_ball, Prod.dist_eq] at hz ⊢
        rw [max_comm]; exact lt_of_lt_of_le hz (min_le_right _ _)
      have h12 := hball_sub _ hsw
      have hd := hasStrictFDerivAt_bilinL_chart c₁ c₂ h12.1 h12.2
      have hsw_d : HasStrictFDerivAt (fun p : ℂ × ℂ => (p.2, p.1))
          ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)) z :=
        (hasStrictFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ)).prodMk
          (hasStrictFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ))
      have hc := hd.comp z hsw_d
      have hl : (px (z.2, z.1) • ContinuousLinearMap.fst ℂ ℂ ℂ +
            qy (z.2, z.1) • ContinuousLinearMap.snd ℂ ℂ ℂ).comp
          ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)) =
          qy (z.2, z.1) • ContinuousLinearMap.fst ℂ ℂ ℂ +
          px (z.2, z.1) • ContinuousLinearMap.snd ℂ ℂ ℂ :=
        ContinuousLinearMap.ext fun d => by simp; ring
      rwa [hl] at hc
    have hpx_b : ∀ z ∈ ball (c₂.u₀, c₁.u₀) ρ, px (z.2, z.1) ≠ 0 := fun z hz => by
      have hsw : (z.2, z.1) ∈ ball (c₁.u₀, c₂.u₀) ρ₁ := by
        rw [mem_ball, Prod.dist_eq] at hz ⊢
        rw [max_comm]; exact lt_of_lt_of_le hz (min_le_left _ _)
      exact hρ₁_sub _ hsw
    have hHs0 : Hs (c₂.u₀, c₁.u₀) = 0 := by simpa [Hs, H, hqr1_0, hqr2_0] using hL0
    obtain ⟨g, r₁, r₂, hr₁, hr₂, hsub, hga, hgood, huniq⟩ :=
      exists_hol_implicit hρ hHs0 hHs_d hpx_b
    have hsub12 : ∀ w ∈ ball c₂.u₀ r₁, ∀ u ∈ ball c₁.u₀ r₂,
        u ∈ ball c₁.u₀ c₁.r ∧ w ∈ ball c₂.u₀ c₂.r := fun w hw u hu => by
      have hm : (w, u) ∈ ball (c₂.u₀, c₁.u₀) ρ := hsub ⟨hw, hu⟩
      rw [mem_ball, Prod.dist_eq] at hm
      have hsw : (u, w) ∈ ball (c₁.u₀, c₂.u₀) (min c₁.r c₂.r) := by
        rw [mem_ball, Prod.dist_eq, max_comm]; exact lt_of_lt_of_le hm (min_le_right _ _)
      exact hball_sub _ hsw
    let U : Set Yset :=
      {q | (q.1.1 ∈ c₁.openSet ∧ chartCoord (c₁.σ 0) q.1.1.1 (c₁.σ 1) ∈ ball c₁.u₀ r₂) ∧
           (q.1.2 ∈ c₂.openSet ∧ chartCoord (c₂.σ 0) q.1.2.1 (c₂.σ 1) ∈ ball c₂.u₀ r₁)}
    have hUo : IsOpen U :=
      ((isOpen_fermat_coord_pre c₁ isOpen_ball).preimage
        (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_fermat_coord_pre c₂ isOpen_ball).preimage
        (continuous_snd.comp continuous_subtype_val))
    have hpU : p ∈ U := ⟨⟨c₁.mem_openSet_self, hpc1 ▸ mem_ball_self hr₂⟩,
                         ⟨c₂.mem_openSet_self, hpc2 ▸ mem_ball_self hr₁⟩⟩
    let xv : ℂ → Fin 3 → ℂ := fun w => fermatVec c₁.σ (g w) (quarticRoot c₁.v₀ (g w))
    let yv : ℂ → Fin 3 → ℂ := fun w => fermatVec c₂.σ w (quarticRoot c₂.v₀ w)
    have hgw_r : ∀ w ∈ ball c₂.u₀ r₁, g w ∈ ball c₁.u₀ c₁.r := fun w hw =>
      (hsub12 w hw (g w) (hgood w hw).1).1
    have hw_r : ∀ w ∈ ball c₂.u₀ r₁, w ∈ ball c₂.u₀ c₂.r := fun w hw =>
      (hsub12 w hw (g w) (hgood w hw).1).2
    let γ : ℂ → Yset := fun w =>
      if hw : w ∈ ball c₂.u₀ r₁ then
        ⟨(⟨cpMk (xv w) (fermatVec_ne_zero _ _ _),
           (mem_fermatSet_iff _).mpr (fermat_param_mem_ferm c₁ (hgw_r w hw))⟩,
          ⟨cpMk (yv w) (fermatVec_ne_zero _ _ _),
           (mem_fermatSet_iff _).mpr (fermat_param_mem_ferm c₂ (hw_r w hw))⟩),
         (mem_Yset_iff (fermatVec_ne_zero _ _ _) (fermatVec_ne_zero _ _ _)
           (fermat_param_mem_ferm c₁ (hgw_r w hw))
           (fermat_param_mem_ferm c₂ (hw_r w hw))).mpr (hgood w hw).2.1⟩
      else p
    have hγ_eq' : ∀ w (hw : w ∈ ball c₂.u₀ r₁),
        (γ w).1 = (⟨cpMk (xv w) (fermatVec_ne_zero _ _ _),
                    (mem_fermatSet_iff _).mpr (fermat_param_mem_ferm c₁ (hgw_r w hw))⟩,
                   ⟨cpMk (yv w) (fermatVec_ne_zero _ _ _),
                    (mem_fermatSet_iff _).mpr (fermat_param_mem_ferm c₂ (hw_r w hw))⟩) :=
      fun w hw => congrArg Subtype.val (dif_pos hw)
    have hγ_coord2 : ∀ w ∈ ball c₂.u₀ r₁,
        chartCoord (c₂.σ 0) (γ w).1.2.1 (c₂.σ 1) = w := fun w hw => by
      rw [hγ_eq' w hw]; simp [yv, chartCoord_mk, fermatVec_apply_0, fermatVec_apply_1]
    have hγ_maps : MapsTo γ (ball c₂.u₀ r₁) U := fun w hw => by
      have h1 : (γ w).1.1 = ⟨c₁.param (g w), c₁.param_mem (hgw_r w hw)⟩ := by
        apply Subtype.ext; rw [hγ_eq' w hw]; rfl
      have h2 : (γ w).1.2 = ⟨c₂.param w, c₂.param_mem (hw_r w hw)⟩ := by
        apply Subtype.ext; rw [hγ_eq' w hw]; rfl
      refine ⟨⟨h1 ▸ c₁.param_mem_openSet (hgw_r w hw), ?_⟩,
              ⟨h2 ▸ c₂.param_mem_openSet (hw_r w hw), ?_⟩⟩
      · rw [h1]; simpa [c₁.coord_param (g w)] using (hgood w hw).1
      · rw [hγ_coord2 w hw]; exact hw
    refine ⟨⟨c₂.u₀, r₁, hr₁, U, hUo, hpU, xv, yv,
      fun w _ => fermatVec_ne_zero _ _ _, fun w _ => fermatVec_ne_zero _ _ _,
      fun w hw => fermat_param_mem_ferm c₁ (hgw_r w hw),
      fun w hw => fermat_param_mem_ferm c₂ (hw_r w hw),
      fun w hw => (hgood w hw).2.1,
      fun w hw => (differentiableAt_fermatVec_chart c₁ (hgw_r w hw)).comp w (hgood w hw).2.2,
      fun w hw => differentiableAt_fermatVec_chart c₂ (hw_r w hw),
      γ, hγ_eq', ?_, hγ_maps, ?_, ?_, ?_⟩⟩
    · apply Subtype.ext; rw [hγ_eq' c₂.u₀ (mem_ball_self hr₁)]
      ext : 1
      · apply Subtype.ext; dsimp only [xv]; rw [hga, hqr1_0]; exact c₁.hq_eq.symm
      · apply Subtype.ext; dsimp only [yv]; rw [hqr2_0]; exact c₂.hq_eq.symm
    · rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous (fun w : ball c₂.u₀ r₁ => (γ w.1).1.1.1) := by
        have hc := continuous_cpMk_of (fun w : ball c₂.u₀ r₁ => xv w.1)
          (continuous_iff_continuousAt.mpr fun w =>
            ContinuousAt.comp (g := xv) (f := Subtype.val)
              ((differentiableAt_fermatVec_chart c₁ (hgw_r w.1 w.2)).comp w.1
                (hgood w.1 w.2).2.2).continuousAt
              continuous_subtype_val.continuousAt)
          (fun w => fermatVec_ne_zero _ _ _)
        exact hc.congr fun w => by rw [hγ_eq' w.1 w.2]
      have h2 : Continuous (fun w : ball c₂.u₀ r₁ => (γ w.1).1.2.1) := by
        have hc := continuous_cpMk_of (fun w : ball c₂.u₀ r₁ => yv w.1)
          (continuous_iff_continuousAt.mpr fun w =>
            ContinuousAt.comp (g := yv) (f := Subtype.val)
              (differentiableAt_fermatVec_chart c₂ (hw_r w.1 w.2)).continuousAt
              continuous_subtype_val.continuousAt)
          (fun w => fermatVec_ne_zero _ _ _)
        exact hc.congr fun w => by rw [hγ_eq' w.1 w.2]
      exact ((h1.subtype_mk _).prodMk (h2.subtype_mk _)).subtype_mk _
    · intro w₁ hw₁ w₂ hw₂ heq
      have h := congrArg (fun q : Yset => chartCoord (c₂.σ 0) q.1.2.1 (c₂.σ 1)) heq
      rw [hγ_coord2 w₁ hw₁, hγ_coord2 w₂ hw₂] at h
      exact h
    · intro V hV hVo
      have heq : γ '' V = {q ∈ U | chartCoord (c₂.σ 0) q.1.2.1 (c₂.σ 1) ∈ V} := by
        ext q; constructor
        · rintro ⟨w, hwV, rfl⟩
          exact ⟨hγ_maps (hV hwV), (hγ_coord2 w (hV hwV)).symm ▸ hwV⟩
        · rintro ⟨hqU, hqV⟩
          let w := chartCoord (c₂.σ 0) q.1.2.1 (c₂.σ 1)
          let u := chartCoord (c₁.σ 0) q.1.1.1 (c₁.σ 1)
          have hw_b : w ∈ ball c₂.u₀ r₁ := hqU.2.2
          have hu_b : u ∈ ball c₁.u₀ r₂ := hqU.1.2
          have h12 := hsub12 w hw_b u hu_b
          have hH : Hs (w, u) = 0 := by
            have e1 : q.1.1 = ⟨cpMk (fermatVec c₁.σ u (quarticRoot c₁.v₀ u))
                (fermatVec_ne_zero _ _ _),
                (mem_fermatSet_iff _).mpr (fermat_param_mem_ferm c₁ h12.1)⟩ :=
              Subtype.ext (c₁.param_coord_eq hqU.1.1).symm
            have e2 : q.1.2 = ⟨cpMk (fermatVec c₂.σ w (quarticRoot c₂.v₀ w))
                (fermatVec_ne_zero _ _ _),
                (mem_fermatSet_iff _).mpr (fermat_param_mem_ferm c₂ h12.2)⟩ :=
              Subtype.ext (c₂.param_coord_eq hqU.2.1).symm
            exact (mem_Yset_iff (fermatVec_ne_zero _ _ _) (fermatVec_ne_zero _ _ _)
              (fermat_param_mem_ferm c₁ h12.1) (fermat_param_mem_ferm c₂ h12.2)).mp
              (by rw [← e1, ← e2]; exact q.2)
          have hug : u = g w := huniq w hw_b u hu_b hH
          refine ⟨w, hqV, ?_⟩
          apply Subtype.ext; rw [hγ_eq' w hw_b]
          ext : 1
          · apply Subtype.ext; dsimp only [xv]; rw [← hug]; exact c₁.param_coord_eq hqU.1.1
          · apply Subtype.ext; exact c₂.param_coord_eq hqU.2.1
      rw [heq]
      have hcc : ContinuousOn (fun q : Yset => chartCoord (c₂.σ 0) q.1.2.1 (c₂.σ 1)) U :=
        (continuous_apply (c₂.σ 1)).continuousOn.comp
          ((continuousOn_chartCoord (c₂.σ 0)).comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).continuousOn
            (fun _ h => h.2.1.1)) (mapsTo_univ _ _)
      exact hcc.isOpen_inter_preimage hUo hVo
  · -- Branch 2: `∂H/∂w ≠ 0`, solve `w = g u`
    have hqy_at : qy (c₁.u₀, c₂.u₀) ≠ 0 := by simpa [qy, hqr1_0, hqr2_0] using hqy_ne0
    obtain ⟨ρ₁, hρ₁, hρ₁_sub⟩ := Metric.eventually_nhds_iff_ball.mp
      (hqy_cont.eventually (isOpen_ne.mem_nhds hqy_at))
    let ρ := min ρ₁ (min c₁.r c₂.r)
    have hρ : 0 < ρ := lt_min hρ₁ hrm
    have hH_d : ∀ z ∈ ball (c₁.u₀, c₂.u₀) ρ,
        HasStrictFDerivAt H
          (px z • ContinuousLinearMap.fst ℂ ℂ ℂ + qy z • ContinuousLinearMap.snd ℂ ℂ ℂ) z :=
      fun z hz => by
        have h12 := hball_sub z (ball_subset_ball (min_le_right _ _) hz)
        exact hasStrictFDerivAt_bilinL_chart c₁ c₂ h12.1 h12.2
    have hqy_b : ∀ z ∈ ball (c₁.u₀, c₂.u₀) ρ, qy z ≠ 0 := fun z hz =>
      hρ₁_sub z (ball_subset_ball (min_le_left _ _) hz)
    have hH0 : H (c₁.u₀, c₂.u₀) = 0 := by simpa [H, hqr1_0, hqr2_0] using hL0
    obtain ⟨g, r₁, r₂, hr₁, hr₂, hsub, hga, hgood, huniq⟩ :=
      exists_hol_implicit hρ hH0 hH_d hqy_b
    have hsub12 : ∀ u ∈ ball c₁.u₀ r₁, ∀ w ∈ ball c₂.u₀ r₂,
        u ∈ ball c₁.u₀ c₁.r ∧ w ∈ ball c₂.u₀ c₂.r := fun u hu w hw =>
      hball_sub (u, w) (ball_subset_ball (min_le_right _ _) (hsub ⟨hu, hw⟩))
    let U : Set Yset :=
      {q | (q.1.1 ∈ c₁.openSet ∧ chartCoord (c₁.σ 0) q.1.1.1 (c₁.σ 1) ∈ ball c₁.u₀ r₁) ∧
           (q.1.2 ∈ c₂.openSet ∧ chartCoord (c₂.σ 0) q.1.2.1 (c₂.σ 1) ∈ ball c₂.u₀ r₂)}
    have hUo : IsOpen U :=
      ((isOpen_fermat_coord_pre c₁ isOpen_ball).preimage
        (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_fermat_coord_pre c₂ isOpen_ball).preimage
        (continuous_snd.comp continuous_subtype_val))
    have hpU : p ∈ U := ⟨⟨c₁.mem_openSet_self, hpc1 ▸ mem_ball_self hr₁⟩,
                         ⟨c₂.mem_openSet_self, hpc2 ▸ mem_ball_self hr₂⟩⟩
    let xv : ℂ → Fin 3 → ℂ := fun u => fermatVec c₁.σ u (quarticRoot c₁.v₀ u)
    let yv : ℂ → Fin 3 → ℂ := fun u => fermatVec c₂.σ (g u) (quarticRoot c₂.v₀ (g u))
    have hu_r : ∀ u ∈ ball c₁.u₀ r₁, u ∈ ball c₁.u₀ c₁.r := fun u hu =>
      (hsub12 u hu (g u) (hgood u hu).1).1
    have hgu_r : ∀ u ∈ ball c₁.u₀ r₁, g u ∈ ball c₂.u₀ c₂.r := fun u hu =>
      (hsub12 u hu (g u) (hgood u hu).1).2
    let γ : ℂ → Yset := fun u =>
      if hu : u ∈ ball c₁.u₀ r₁ then
        ⟨(⟨cpMk (xv u) (fermatVec_ne_zero _ _ _),
           (mem_fermatSet_iff _).mpr (fermat_param_mem_ferm c₁ (hu_r u hu))⟩,
          ⟨cpMk (yv u) (fermatVec_ne_zero _ _ _),
           (mem_fermatSet_iff _).mpr (fermat_param_mem_ferm c₂ (hgu_r u hu))⟩),
         (mem_Yset_iff (fermatVec_ne_zero _ _ _) (fermatVec_ne_zero _ _ _)
           (fermat_param_mem_ferm c₁ (hu_r u hu))
           (fermat_param_mem_ferm c₂ (hgu_r u hu))).mpr (hgood u hu).2.1⟩
      else p
    have hγ_eq' : ∀ u (hu : u ∈ ball c₁.u₀ r₁),
        (γ u).1 = (⟨cpMk (xv u) (fermatVec_ne_zero _ _ _),
                    (mem_fermatSet_iff _).mpr (fermat_param_mem_ferm c₁ (hu_r u hu))⟩,
                   ⟨cpMk (yv u) (fermatVec_ne_zero _ _ _),
                    (mem_fermatSet_iff _).mpr (fermat_param_mem_ferm c₂ (hgu_r u hu))⟩) :=
      fun u hu => congrArg Subtype.val (dif_pos hu)
    have hγ_coord1 : ∀ u ∈ ball c₁.u₀ r₁,
        chartCoord (c₁.σ 0) (γ u).1.1.1 (c₁.σ 1) = u := fun u hu => by
      rw [hγ_eq' u hu]; simp [xv, chartCoord_mk, fermatVec_apply_0, fermatVec_apply_1]
    have hγ_maps : MapsTo γ (ball c₁.u₀ r₁) U := fun u hu => by
      have h1 : (γ u).1.1 = ⟨c₁.param u, c₁.param_mem (hu_r u hu)⟩ := by
        apply Subtype.ext; rw [hγ_eq' u hu]; rfl
      have h2 : (γ u).1.2 = ⟨c₂.param (g u), c₂.param_mem (hgu_r u hu)⟩ := by
        apply Subtype.ext; rw [hγ_eq' u hu]; rfl
      refine ⟨⟨h1 ▸ c₁.param_mem_openSet (hu_r u hu), ?_⟩,
              ⟨h2 ▸ c₂.param_mem_openSet (hgu_r u hu), ?_⟩⟩
      · rw [hγ_coord1 u hu]; exact hu
      · rw [h2]; simpa [c₂.coord_param (g u)] using (hgood u hu).1
    refine ⟨⟨c₁.u₀, r₁, hr₁, U, hUo, hpU, xv, yv,
      fun u _ => fermatVec_ne_zero _ _ _, fun u _ => fermatVec_ne_zero _ _ _,
      fun u hu => fermat_param_mem_ferm c₁ (hu_r u hu),
      fun u hu => fermat_param_mem_ferm c₂ (hgu_r u hu),
      fun u hu => (hgood u hu).2.1,
      fun u hu => differentiableAt_fermatVec_chart c₁ (hu_r u hu),
      fun u hu => (differentiableAt_fermatVec_chart c₂ (hgu_r u hu)).comp u (hgood u hu).2.2,
      γ, hγ_eq', ?_, hγ_maps, ?_, ?_, ?_⟩⟩
    · apply Subtype.ext; rw [hγ_eq' c₁.u₀ (mem_ball_self hr₁)]
      ext : 1
      · apply Subtype.ext; dsimp only [xv]; rw [hqr1_0]; exact c₁.hq_eq.symm
      · apply Subtype.ext; dsimp only [yv]; rw [hga, hqr2_0]; exact c₂.hq_eq.symm
    · rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous (fun u : ball c₁.u₀ r₁ => (γ u.1).1.1.1) := by
        have hc := continuous_cpMk_of (fun u : ball c₁.u₀ r₁ => xv u.1)
          (continuous_iff_continuousAt.mpr fun u =>
            ContinuousAt.comp (g := xv) (f := Subtype.val)
              (differentiableAt_fermatVec_chart c₁ (hu_r u.1 u.2)).continuousAt
              continuous_subtype_val.continuousAt)
          (fun u => fermatVec_ne_zero _ _ _)
        exact hc.congr fun u => by rw [hγ_eq' u.1 u.2]
      have h2 : Continuous (fun u : ball c₁.u₀ r₁ => (γ u.1).1.2.1) := by
        have hc := continuous_cpMk_of (fun u : ball c₁.u₀ r₁ => yv u.1)
          (continuous_iff_continuousAt.mpr fun u =>
            ContinuousAt.comp (g := yv) (f := Subtype.val)
              ((differentiableAt_fermatVec_chart c₂ (hgu_r u.1 u.2)).comp u.1
                (hgood u.1 u.2).2.2).continuousAt
              continuous_subtype_val.continuousAt)
          (fun u => fermatVec_ne_zero _ _ _)
        exact hc.congr fun u => by rw [hγ_eq' u.1 u.2]
      exact ((h1.subtype_mk _).prodMk (h2.subtype_mk _)).subtype_mk _
    · intro u₁ hu₁ u₂ hu₂ heq
      have h := congrArg (fun q : Yset => chartCoord (c₁.σ 0) q.1.1.1 (c₁.σ 1)) heq
      rw [hγ_coord1 u₁ hu₁, hγ_coord1 u₂ hu₂] at h
      exact h
    · intro V hV hVo
      have heq : γ '' V = {q ∈ U | chartCoord (c₁.σ 0) q.1.1.1 (c₁.σ 1) ∈ V} := by
        ext q; constructor
        · rintro ⟨u, huV, rfl⟩
          exact ⟨hγ_maps (hV huV), (hγ_coord1 u (hV huV)).symm ▸ huV⟩
        · rintro ⟨hqU, hqV⟩
          let u := chartCoord (c₁.σ 0) q.1.1.1 (c₁.σ 1)
          let w := chartCoord (c₂.σ 0) q.1.2.1 (c₂.σ 1)
          have hu_b : u ∈ ball c₁.u₀ r₁ := hqU.1.2
          have hw_b : w ∈ ball c₂.u₀ r₂ := hqU.2.2
          have h12 := hsub12 u hu_b w hw_b
          have hH : H (u, w) = 0 := by
            have e1 : q.1.1 = ⟨cpMk (fermatVec c₁.σ u (quarticRoot c₁.v₀ u))
                (fermatVec_ne_zero _ _ _),
                (mem_fermatSet_iff _).mpr (fermat_param_mem_ferm c₁ h12.1)⟩ :=
              Subtype.ext (c₁.param_coord_eq hqU.1.1).symm
            have e2 : q.1.2 = ⟨cpMk (fermatVec c₂.σ w (quarticRoot c₂.v₀ w))
                (fermatVec_ne_zero _ _ _),
                (mem_fermatSet_iff _).mpr (fermat_param_mem_ferm c₂ h12.2)⟩ :=
              Subtype.ext (c₂.param_coord_eq hqU.2.1).symm
            exact (mem_Yset_iff (fermatVec_ne_zero _ _ _) (fermatVec_ne_zero _ _ _)
              (fermat_param_mem_ferm c₁ h12.1) (fermat_param_mem_ferm c₂ h12.2)).mp
              (by rw [← e1, ← e2]; exact q.2)
          have hwg : w = g u := huniq u hu_b w hw_b hH
          refine ⟨u, hqV, ?_⟩
          apply Subtype.ext; rw [hγ_eq' u hu_b]
          ext : 1
          · apply Subtype.ext; exact c₁.param_coord_eq hqU.1.1
          · apply Subtype.ext; dsimp only [yv]; rw [← hwg]; exact c₂.param_coord_eq hqU.2.1
      rw [heq]
      have hcc : ContinuousOn (fun q : Yset => chartCoord (c₁.σ 0) q.1.1.1 (c₁.σ 1)) U :=
        (continuous_apply (c₁.σ 1)).continuousOn.comp
          ((continuousOn_chartCoord (c₁.σ 0)).comp
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).continuousOn
            (fun _ h => h.1.1.1)) (mapsTo_univ _ _)
      exact hcc.isOpen_inter_preimage hUo hVo

/-! ### Section 4c: Connectedness, Zariski irreducibility, and holomorphicity of regular maps -/

private lemma fermat_line_finite {c : Fin 3 → ℂ} (hc : c ≠ 0) :
    {y : fermatSet | ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0), cpMk v hv = y.1 →
      c 0 * v 0 + c 1 * v 1 + c 2 * v 2 = 0}.Finite := by
  have hex : ∃ k : Fin 3, c k ≠ 0 := by
    by_contra h; apply hc; ext k; by_contra hk; exact h ⟨k, hk⟩
  rcases hex with ⟨k, hk⟩
  let σ : Equiv.Perm (Fin 3) := Equiv.swap k 2
  have hc2 : c (σ 2) ≠ 0 := by simpa [σ] using hk
  let a : ℂ := c (σ 0)
  let b : ℂ := c (σ 1)
  let d : ℂ := c (σ 2)
  let poly : Polynomial ℂ :=
    Polynomial.C (d ^ 4) * (1 + Polynomial.X ^ 4) +
    (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ 4
  have hpoly_ne : poly ≠ 0 := by
    intro h0
    have e0 := congrArg (fun p : Polynomial ℂ => p.coeff 0) h0
    have e1 := congrArg (fun p : Polynomial ℂ => p.coeff 1) h0
    have e4 := congrArg (fun p : Polynomial ℂ => p.coeff 4) h0
    have hpow : (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ 4 =
        Polynomial.C (a ^ 4) +
        Polynomial.C (4 * a ^ 3 * b) * Polynomial.X +
        Polynomial.C (6 * a ^ 2 * b ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (4 * a * b ^ 3) * Polynomial.X ^ 3 +
        Polynomial.C (b ^ 4) * Polynomial.X ^ 4 := by
      simp only [map_mul, map_pow, map_ofNat]; ring
    have heq : poly =
        Polynomial.C (d ^ 4 + a ^ 4) +
        Polynomial.C (4 * a ^ 3 * b) * Polynomial.X +
        Polynomial.C (6 * a ^ 2 * b ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (4 * a * b ^ 3) * Polynomial.X ^ 3 +
        Polynomial.C (d ^ 4 + b ^ 4) * Polynomial.X ^ 4 := by
      dsimp only [poly]; rw [hpow]; simp only [map_add]; ring
    rw [heq] at e0 e1 e4
    have he0 : d ^ 4 + a ^ 4 = 0 := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at e0
      norm_num at e0; exact e0
    have he1 : a = 0 ∨ b = 0 := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at e1
      norm_num at e1; exact e1
    have he4 : d ^ 4 + b ^ 4 = 0 := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at e4
      norm_num at e4; exact e4
    have ha_ne : a ≠ 0 := by
      intro ha; rw [ha] at he0
      exact hc2 (eq_zero_of_pow_eq_zero (by simpa using he0 : d ^ 4 = 0))
    have hb_z : b = 0 := he1.resolve_left ha_ne
    rw [hb_z] at he4
    exact hc2 (eq_zero_of_pow_eq_zero (by simpa using he4 : d ^ 4 = 0))

  let pts : Set (CP 2) :=
    insert (cpMk (fun i => (![(0 : ℂ), 1, -(b / d)] : Fin 3 → ℂ) (σ.symm i))
        (fun h => by have := congrFun h (σ 1); simp at this))
      ((fun t : ℂ => cpMk (fermatVec σ t (-(a + b * t) / d))
        (fermatVec_ne_zero _ _ _)) '' (poly.roots.toFinset : Set ℂ))
  have hpts_fin : pts.Finite :=
    ((poly.roots.toFinset.finite_toSet).image _).insert _
  refine (hpts_fin.preimage (Subtype.val_injective.injOn)).subset ?_
  intro y hy
  obtain ⟨v, hv, hyv⟩ := cpMk_surjective 2 y.1
  have hlin : a * v (σ 0) + b * v (σ 1) + d * v (σ 2) = 0 := by
    have hsum : ∑ i : Fin 3, c (σ i) * v (σ i) = ∑ i : Fin 3, c i * v i :=
      Fintype.sum_equiv σ _ _ (fun _ => rfl)
    simp only [Fin.sum_univ_three] at hsum
    rw [hsum]; exact hy v hv hyv
  have hfv : v (σ 0) ^ 4 + v (σ 1) ^ 4 + v (σ 2) ^ 4 = 0 := by
    have := (mem_fermatSet_iff hv).mp (hyv ▸ y.2)
    rw [← fermat_perm σ] at this; exact this
  show y.1 ∈ pts
  rw [← hyv]
  by_cases hv0 : v (σ 0) = 0
  · left
    have hv1 : v (σ 1) ≠ 0 := fun h1 => by
      have hv2 : v (σ 2) = 0 :=
        (mul_eq_zero.mp (by simpa [hv0, h1] using hlin : d * v (σ 2) = 0)).resolve_left hc2
      apply hv; ext i
      have hi : i = σ (σ.symm i) := (σ.apply_symm_apply i).symm
      rw [hi]; generalize σ.symm i = j
      match j with | 0 => exact hv0 | 1 => exact h1 | 2 => exact hv2
    refine (cpMk_eq_iff hv _).mpr ⟨v (σ 1), hv1, ?_⟩
    ext i
    have hi : i = σ (σ.symm i) := (σ.apply_symm_apply i).symm
    rw [hi]; generalize σ.symm i = j
    match j with
    | 0 => simp [hv0]
    | 1 => simp
    | 2 =>
      have hd_ne : d ≠ 0 := hc2
      have hval : (v (σ 1) • fun i => (![(0 : ℂ), 1, -(b / d)] : Fin 3 → ℂ) (σ.symm i)) (σ 2) =
          v (σ 1) * (-(b / d)) := by simp
      rw [hval]; field_simp [hd_ne]; linear_combination -hlin + a * hv0
  · right
    have hd_ne : d ≠ 0 := hc2
    let t : ℂ := v (σ 1) / v (σ 0)
    have hv2 : v (σ 2) / v (σ 0) = -(a + b * t) / d := by
      dsimp only [t]; field_simp [hv0, hd_ne]; linear_combination hlin
    have hrt : t ∈ poly.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot]
      simp only [poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      have h1 : 1 + t ^ 4 + (-(a + b * t) / d) ^ 4 = 0 := by
        rw [← hv2]; dsimp only [t]; field_simp [hv0]; linear_combination hfv
      have hmul : d ^ 4 * (1 + t ^ 4 + (-(a + b * t) / d) ^ 4) = 0 := by rw [h1, mul_zero]
      have hpow4 : d ^ 4 * (-(a + b * t) / d) ^ 4 = (a + b * t) ^ 4 := by
        field_simp [hd_ne]
      linear_combination hmul - hpow4
    refine ⟨t, hrt, ?_⟩
    refine (cpMk_eq_iff _ hv).mpr ⟨(v (σ 0))⁻¹, inv_ne_zero hv0, ?_⟩
    ext i
    have hi : i = σ (σ.symm i) := (σ.apply_symm_apply i).symm
    rw [hi]; generalize σ.symm i = j
    match j with
    | 0 => simp [fermatVec_apply_0, inv_mul_cancel₀ hv0]
    | 1 => simp [fermatVec_apply_1, t, div_eq_inv_mul]
    | 2 =>
      simp only [fermatVec_apply_2, Pi.smul_apply, smul_eq_mul]
      rw [← hv2, div_eq_inv_mul]

private lemma bilinL_coeffs_ne_zero {x : Fin 3 → ℂ} (hx : x ≠ 0) :
    (![x 0 + x 2, x 1, 40 * x 2] : Fin 3 → ℂ) ≠ 0 := by
  intro h0; apply hx
  have e0 := congrFun h0 0
  have e1 := congrFun h0 1
  have e2 := congrFun h0 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Pi.zero_apply] at e0 e1 e2
  have hx2 : x 2 = 0 := (mul_eq_zero.mp e2).resolve_left (by norm_num)
  ext i; match i with
  | 0 => change x 0 = 0; linear_combination e0 - hx2
  | 1 => exact e1
  | 2 => exact hx2

private lemma fiber_fst_Yset_finite (x : fermatSet) :
    {p : Yset | p.1.1 = x}.Finite := by
  obtain ⟨xv, hxv, hxe⟩ := cpMk_surjective 2 x.1
  have hfx : fermat xv = 0 := (mem_fermatSet_iff hxv).mp (hxe ▸ x.2)
  let c : Fin 3 → ℂ := ![xv 0 + xv 2, xv 1, 40 * xv 2]
  have hf := fermat_line_finite (bilinL_coeffs_ne_zero hxv)
  have hinj : InjOn (fun p : Yset => p.1.2) {p : Yset | p.1.1 = x} := by
    intro p₁ hp₁ p₂ hp₂ heq
    apply Subtype.ext; exact Prod.ext (hp₁.trans hp₂.symm) heq
  refine Set.Finite.of_finite_image (hf.subset ?_) hinj
  rintro _ ⟨p, hp, rfl⟩ v hv hvp
  have hfy : fermat v = 0 := (mem_fermatSet_iff hv).mp (hvp ▸ p.1.2.2)
  have hpair : p.1 = (⟨cpMk xv hxv, (mem_fermatSet_iff hxv).mpr hfx⟩,
                      ⟨cpMk v hv, (mem_fermatSet_iff hv).mpr hfy⟩) := by
    ext : 1
    · apply Subtype.ext; rw [hp]; exact hxe.symm
    · apply Subtype.ext; exact hvp.symm
  have hb := (mem_Yset_iff hxv hv hfx hfy).mp (hpair ▸ p.2)
  unfold bilinL at hb
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination hb

private noncomputable def x0_vec : Fin 3 → ℂ := ![1, zeta4, 0]
private noncomputable def y0_vec : Fin 3 → ℂ := ![zeta4, -1, 0]

private lemma x0_ne : x0_vec ≠ 0 := fun h => by
  have := congrFun h 0; simp [x0_vec] at this

private lemma y0_ne : y0_vec ≠ 0 := fun h => by
  have := congrFun h 1; simp [y0_vec] at this

private lemma x0_ferm : fermat x0_vec = 0 := by
  simp [fermat, x0_vec, zeta4_pow_four]

private lemma y0_ferm : fermat y0_vec = 0 := by
  simp [fermat, y0_vec, zeta4_pow_four]; norm_num

private lemma bilinL_x0_y0 : bilinL x0_vec y0_vec = 0 := by
  simp [bilinL, x0_vec, y0_vec]

private noncomputable def p0_Y : Yset :=
  ⟨(⟨cpMk x0_vec x0_ne, (mem_fermatSet_iff x0_ne).mpr x0_ferm⟩,
    ⟨cpMk y0_vec y0_ne, (mem_fermatSet_iff y0_ne).mpr y0_ferm⟩),
   (mem_Yset_iff x0_ne y0_ne x0_ferm y0_ferm).mpr bilinL_x0_y0⟩

private lemma p0_unique_fiber {p : Yset} (hp : p.1.1 = p0_Y.1.1) : p = p0_Y := by
  obtain ⟨yv, hyv, hye⟩ := cpMk_surjective 2 p.1.2.1
  have hfy : fermat yv = 0 := (mem_fermatSet_iff hyv).mp (hye ▸ p.1.2.2)
  have hpair : p.1 = (p0_Y.1.1, ⟨cpMk yv hyv, (mem_fermatSet_iff hyv).mpr hfy⟩) :=
    Prod.ext hp (Subtype.ext hye.symm)
  have hb := (mem_Yset_iff x0_ne hyv x0_ferm hfy).mp (hpair ▸ p.2)
  have hb' : yv 0 + zeta4 * yv 1 = 0 := by simpa [bilinL, x0_vec] using hb
  have hy0 : yv 0 = -zeta4 * yv 1 := by linear_combination hb'
  have hy2_4 : yv 2 ^ 4 = 0 := by
    have hz : (-zeta4) ^ 4 = -1 := by
      calc (-zeta4) ^ 4 = zeta4 ^ 4 := by ring
      _ = -1 := zeta4_pow_four
    unfold fermat at hfy
    rw [hy0, mul_pow, hz] at hfy
    linear_combination hfy
  have hy2 : yv 2 = 0 := eq_zero_of_pow_eq_zero hy2_4
  have hy1 : yv 1 ≠ 0 := fun h1 => hyv (by
    ext i; match i with
    | 0 => change yv 0 = 0; rw [hy0, h1, mul_zero]
    | 1 => exact h1
    | 2 => exact hy2)
  apply Subtype.ext; apply Prod.ext hp
  apply Subtype.ext; rw [← hye]
  exact (cpMk_eq_iff hyv y0_ne).mpr ⟨-yv 1, neg_ne_zero.mpr hy1, by
    ext i; match i with
    | 0 => simp [y0_vec, hy0]; ring
    | 1 => simp [y0_vec]
    | 2 => simp [y0_vec, hy2]⟩

private lemma isConnected_Yset : IsConnected (univ : Set Yset) := by
  have : CompactSpace (CP 2) := compactSpace_CP 2
  have : T2Space (CP 2) := t2Space_CP 2
  have : CompactSpace fermatSet := isCompact_iff_compactSpace.mp isClosed_fermatSet.isCompact
  have : CompactSpace Yset := isCompact_iff_compactSpace.mp isClosed_Yset.isCompact
  have hconn_comp_open : ∀ q : Yset, IsOpen (connectedComponent q) := fun q => by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    let yc : YChartData y := (exists_YChartData y).some
    refine ⟨yc.γ '' ball yc.u₀ yc.r, ?_, yc.hγ_open _ Subset.rfl isOpen_ball,
      ⟨yc.u₀, mem_ball_self yc.hr, yc.hγ0⟩⟩
    have hpc : IsPreconnected (yc.γ '' ball yc.u₀ yc.r) :=
      (convex_ball yc.u₀ yc.r).isPreconnected.image _ yc.hγ_cont
    have hsub := hpc.subset_connectedComponent ⟨yc.u₀, mem_ball_self yc.hr, yc.hγ0⟩
    rw [← connectedComponent_eq hy] at hsub; exact hsub
  have hpi_cont : Continuous (fun p : Yset => p.1.1) := continuous_fst.comp continuous_subtype_val
  have hpi_univ : ∀ q : Yset, (fun p : Yset => p.1.1) '' connectedComponent q = univ := fun q => by
    let K := connectedComponent q
    have hKc : IsCompact K := isClosed_connectedComponent.isCompact
    have him_cl : IsClosed ((fun p : Yset => p.1.1) '' K) :=
      (hKc.image hpi_cont).isClosed
    have him_ne : ((fun p : Yset => p.1.1) '' K).Nonempty :=
      ⟨q.1.1, q, mem_connectedComponent, rfl⟩
    have him_op : IsOpen ((fun p : Yset => p.1.1) '' K) := by
      rw [isOpen_iff_forall_mem_open]
      rintro x ⟨y, hyK, rfl⟩
      let yc : YChartData y := (exists_YChartData y).some
      let cd : FermatChartData y.1.1 := (exists_fermatChart y.1.1).some
      let W : Set Yset := K ∩ (fun p : Yset => p.1.1) ⁻¹' cd.openSet
      have hWo : IsOpen W := (hconn_comp_open q).inter (cd.isOpen_openSet.preimage hpi_cont)
      have hpre : IsOpen {z ∈ ball yc.u₀ yc.r | yc.γ z ∈ W} :=
        yc.hγ_cont.isOpen_inter_preimage isOpen_ball hWo
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hpre yc.u₀
        ⟨mem_ball_self yc.hr, by rw [yc.hγ0]; exact ⟨hyK, cd.mem_openSet_self⟩⟩
      let φ : ℂ → ℂ := fun z => chartCoord (cd.σ 0) (yc.γ z).1.1.1 (cd.σ 1)
      have hφ_diff : DifferentiableOn ℂ φ (ball yc.u₀ δ) := fun z hz => by
        have hzb : z ∈ ball yc.u₀ yc.r := (hδ_sub hz).1
        have hzo : (yc.γ z).1.1 ∈ cd.openSet := (hδ_sub hz).2.2
        have hxv0 : yc.xv z (cd.σ 0) ≠ 0 := by
          have := hzo.1
          rw [yc.hγ_eq z hzb] at this
          exact (mem_chartOpen_iff (cd.σ 0) (yc.hxv_ne z hzb)).mp this
        have hfeq : φ =ᶠ[𝓝 z] fun w => yc.xv w (cd.σ 1) / yc.xv w (cd.σ 0) := by
          filter_upwards [isOpen_ball.mem_nhds hzb] with w hw
          dsimp only [φ]
          rw [yc.hγ_eq w hw, chartCoord_mk]
          simp [div_eq_inv_mul]
        have hd1 := (differentiableAt_pi.mp (yc.hxv_diff z hzb)) (cd.σ 1)
        have hd0 := (differentiableAt_pi.mp (yc.hxv_diff z hzb)) (cd.σ 0)
        exact ((hd1.div hd0 hxv0).congr_of_eventuallyEq hfeq).differentiableWithinAt
      have hφ_an : AnalyticOnNhd ℂ φ (ball yc.u₀ δ) := hφ_diff.analyticOnNhd isOpen_ball
      have hnot_const : ¬ (∀ z ∈ ball yc.u₀ δ, φ z = φ yc.u₀) := by
        intro hconst
        have hsub_fib : yc.γ '' ball yc.u₀ δ ⊆ {p : Yset | p.1.1 = y.1.1} := by
          rintro _ ⟨z, hz, rfl⟩
          show (yc.γ z).1.1 = y.1.1
          have h1 := (hδ_sub hz).2.2
          have h2 : y.1.1 ∈ cd.openSet := cd.mem_openSet_self
          apply Subtype.ext
          rw [← cd.param_coord_eq h1, ← cd.param_coord_eq h2]
          exact congrArg cd.param (by simpa [φ, yc.hγ0] using hconst z hz)
        have hfin_im : (yc.γ '' ball yc.u₀ δ).Finite :=
          (fiber_fst_Yset_finite y.1.1).subset hsub_fib
        have hfin_ball : (ball yc.u₀ δ).Finite :=
          hfin_im.of_finite_image (yc.hγ_inj.mono fun z hz => (hδ_sub hz).1)
        have hinf : (ball yc.u₀ δ).Infinite := by
          have : ((fun n : ℕ => yc.u₀ + ((δ / (n + 2) : ℝ) : ℂ)) '' univ).Infinite := by
            refine Set.infinite_univ.image ?_
            intro m _ n _ hmn
            have h1 : ((δ / (m + 2) : ℝ) : ℂ) = ((δ / (n + 2) : ℝ) : ℂ) :=
              add_left_cancel hmn
            have h2 : δ / ((m : ℝ) + 2) = δ / ((n : ℝ) + 2) := Complex.ofReal_injective h1
            have h3 : (m : ℝ) + 2 = (n : ℝ) + 2 := by
              field_simp [ne_of_gt hδ] at h2; linarith
            exact Nat.cast_injective (by linarith : (m : ℝ) = n)
          refine this.mono ?_
          rintro _ ⟨n, _, rfl⟩
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          exact div_lt_self hδ (by linarith [show (0 : ℝ) ≤ n by positivity])
        exact hinf hfin_ball
      have hopen_im : IsOpen (φ '' ball yc.u₀ δ) := by
        rcases hφ_an.is_constant_or_isOpen (convex_ball yc.u₀ δ).isPreconnected with
          ⟨c, hc⟩ | ho
        · exfalso; apply hnot_const; intro z hz
          rw [hc z hz, hc yc.u₀ (mem_ball_self hδ)]
        · exact ho _ Subset.rfl isOpen_ball
      let V : Set fermatSet :=
        {x' ∈ cd.openSet | chartCoord (cd.σ 0) x'.1 (cd.σ 1) ∈ φ '' ball yc.u₀ δ}
      refine ⟨V, ?_, isOpen_fermat_coord_pre cd hopen_im,
        ⟨cd.mem_openSet_self, ⟨yc.u₀, mem_ball_self hδ, by simp [φ, yc.hγ0]⟩⟩⟩
      rintro x' ⟨hx'o, z, hz, hzx⟩
      refine ⟨yc.γ z, (hδ_sub hz).2.1, ?_⟩
      apply Subtype.ext
      rw [← cd.param_coord_eq (hδ_sub hz).2.2, ← cd.param_coord_eq hx'o]
      exact congrArg cd.param hzx
    have hfc : IsPreconnected (univ : Set fermatSet) := by
      have : ConnectedSpace fermatSet := isConnected_iff_connectedSpace.mp isConnected_fermatSet
      exact isPreconnected_univ
    exact eq_univ_of_clopen hfc him_ne him_op him_cl
  refine ⟨⟨p0_Y, mem_univ _⟩, ?_⟩
  have hall : ∀ q : Yset, p0_Y ∈ connectedComponent q := fun q => by
    have : p0_Y.1.1 ∈ (fun p : Yset => p.1.1) '' connectedComponent q :=
      (hpi_univ q) ▸ mem_univ _
    rcases this with ⟨r, hr, hrp⟩
    exact (p0_unique_fiber hrp) ▸ hr
  intro s t hs ht hst ⟨a, _, ha⟩ ⟨b, _, hb⟩
  have h1 : connectedComponent a = connectedComponent p0_Y := connectedComponent_eq (hall a)
  have h2 : connectedComponent b = connectedComponent p0_Y := connectedComponent_eq (hall b)
  have hab : b ∈ connectedComponent a := by rw [h1, ← h2]; exact mem_connectedComponent
  obtain ⟨x, _, hxs, hxt⟩ :=
    isPreconnected_connectedComponent s t hs ht (fun x _ => hst (mem_univ x))
      ⟨a, mem_connectedComponent, ha⟩ ⟨b, hab, hb⟩
  exact ⟨x, mem_univ x, hxs, hxt⟩

private noncomputable def compactHolCurve_Y : CompactHolCurve Yset :=
  let _ : CompactSpace (CP 2) := compactSpace_CP 2
  let _ : T2Space (CP 2) := t2Space_CP 2
  let _ : CompactSpace fermatSet := isCompact_iff_compactSpace.mp isClosed_fermatSet.isCompact
  { compact := isCompact_iff_compactSpace.mp isClosed_Yset.isCompact
    t2 := inferInstance
    connected := isConnected_Yset
    chart := fun y =>
      let yc := (exists_YChartData y).some
      { u₀ := yc.u₀
        r := yc.r
        hr := yc.hr
        U := yc.U
        hUo := yc.hUo
        hyU := yc.hpU
        γ := yc.γ
        hγ0 := yc.hγ0
        hγ_maps := yc.hγ_maps
        hγ_cont := yc.hγ_cont
        hγ_open := yc.hγ_open } }

private lemma differentiableAt_mvPoly_eval {n : ℕ} (f : MvPolynomial (Fin n) ℂ)
    {v : ℂ → Fin n → ℂ} {z : ℂ} (hv : DifferentiableAt ℂ v z) :
    DifferentiableAt ℂ (fun w => MvPolynomial.eval (v w) f) z := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have : (fun w => MvPolynomial.eval (v w) (MvPolynomial.C c)) = fun _ => c :=
      funext fun _ => MvPolynomial.eval_C c
    rw [this]; exact differentiableAt_const c
  | add p q hp hq =>
    have : (fun w => MvPolynomial.eval (v w) (p + q)) =
        fun w => MvPolynomial.eval (v w) p + MvPolynomial.eval (v w) q :=
      funext fun w => map_add _ _ _
    rw [this]; exact hp.add hq
  | mul_X p i hp =>
    have : (fun w => MvPolynomial.eval (v w) (p * MvPolynomial.X i)) =
        fun w => MvPolynomial.eval (v w) p * v w i :=
      funext fun w => by rw [map_mul, MvPolynomial.eval_X]
    rw [this]; exact hp.mul ((differentiableAt_pi.mp hv) i)

private lemma analytic_zero_locus_univ {Z : Type*} [TopologicalSpace Z] {n : ℕ}
    (hconn : IsConnected (univ : Set Z))
    (g : Z → CP n)
    (hcharts : ∀ y : Z, ∃ (u₀ : ℂ) (r : ℝ) (_ : 0 < r) (γ : ℂ → Z) (v : ℂ → Fin (n + 1) → ℂ),
      γ u₀ = y ∧ ContinuousOn γ (ball u₀ r) ∧ IsOpen (γ '' ball u₀ r) ∧
      (∀ z ∈ ball u₀ r, ∃ hne : v z ≠ 0, g (γ z) = cpMk (v z) hne) ∧
      (∀ z ∈ ball u₀ r, DifferentiableAt ℂ v z))
    (Q : Finset (MvPolynomial (Fin (n + 1)) ℂ))
    (hQ : ∀ f ∈ Q, ∃ d : ℕ, f.IsHomogeneous d)
    (hne : (interior (g ⁻¹' homogZeroLocus Q)).Nonempty) :
    g ⁻¹' homogZeroLocus Q = univ := by
  let S := g ⁻¹' homogZeroLocus Q
  have hi_cl : IsClosed (interior S) := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    obtain ⟨u₀, r, hr, γ, v, hγ0, hγ_cont, hB_open, hv_eq, hv_diff⟩ := hcharts y
    have hyB : y ∈ γ '' ball u₀ r := ⟨u₀, mem_ball_self hr, hγ0⟩
    obtain ⟨y', ⟨z', hz', rfl⟩, hy'i⟩ := mem_closure_iff.mp hy (γ '' ball u₀ r) hB_open hyB
    have hpre : IsOpen {z ∈ ball u₀ r | γ z ∈ interior S} :=
      hγ_cont.isOpen_inter_preimage isOpen_ball isOpen_interior
    refine mem_interior.mpr ⟨γ '' ball u₀ r, ?_, hB_open, hyB⟩
    rintro _ ⟨z, hz, rfl⟩
    show g (γ z) ∈ homogZeroLocus Q
    obtain ⟨hne_z, heq_z⟩ := hv_eq z hz
    rw [heq_z, mem_homogZeroLocus_iff hQ hne_z]
    intro f hf
    have hdiff_f : DifferentiableOn ℂ (fun w => MvPolynomial.eval (v w) f) (ball u₀ r) :=
      fun w hw => (differentiableAt_mvPoly_eval f (hv_diff w hw)).differentiableWithinAt
    have han_f : AnalyticOnNhd ℂ (fun w => MvPolynomial.eval (v w) f) (ball u₀ r) :=
      hdiff_f.analyticOnNhd isOpen_ball
    have han_0 : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) (ball u₀ r) := analyticOnNhd_const
    have hev : (fun w => MvPolynomial.eval (v w) f) =ᶠ[𝓝 z'] fun _ => (0 : ℂ) := by
      filter_upwards [hpre.mem_nhds ⟨hz', hy'i⟩] with w hw
      obtain ⟨hne_w, heq_w⟩ := hv_eq w hw.1
      have hmem_w : g (γ w) ∈ homogZeroLocus Q := @interior_subset _ _ S _ hw.2
      rw [heq_w, mem_homogZeroLocus_iff hQ hne_w] at hmem_w
      exact hmem_w f hf
    exact han_f.eqOn_of_preconnected_of_eventuallyEq han_0
      (convex_ball u₀ r).isPreconnected hz' hev hz
  have hi_u : interior S = univ :=
    eq_univ_of_clopen hconn.isPreconnected hne isOpen_interior hi_cl
  exact eq_univ_of_univ_subset (hi_u ▸ interior_subset)

private lemma fermat_chart_open_img {q : fermatSet} (cd : FermatChartData q)
    [DecidablePred (· ∈ ball cd.u₀ cd.r)] :
    let γ : ℂ → fermatSet := fun u =>
      if hu : u ∈ ball cd.u₀ cd.r then ⟨cd.param u, cd.param_mem hu⟩ else q
    γ '' ball cd.u₀ cd.r = cd.openSet := by
  intro γ; ext x; constructor
  · rintro ⟨u, hu, rfl⟩
    simp only [γ, dif_pos hu]
    exact cd.param_mem_openSet hu
  · intro hx
    let u := chartCoord (cd.σ 0) x.1 (cd.σ 1)
    have hu : u ∈ ball cd.u₀ cd.r := hx.2.1
    refine ⟨u, hu, ?_⟩
    simp only [γ, dif_pos hu]
    exact Subtype.ext (cd.param_coord_eq hx)

private lemma differentiableAt_segreVec {x y : ℂ → Fin 3 → ℂ} {z : ℂ}
    (hx : DifferentiableAt ℂ x z) (hy : DifferentiableAt ℂ y z) :
    DifferentiableAt ℂ (fun w => segreVec (x w) (y w)) z := by
  rw [differentiableAt_pi]; intro k
  exact ((differentiableAt_pi.mp hx) _).mul ((differentiableAt_pi.mp hy) _)

private lemma isSmoothProjVariety_X : IsSmoothProjVariety P_X 2 := by
  have hconn_f : IsConnected (univ : Set fermatSet) := by
    have : ConnectedSpace fermatSet := isConnected_iff_connectedSpace.mp isConnected_fermatSet
    exact isConnected_univ
  refine ⟨isHomog_P_X, ?_, ?_, ?_, ?_⟩
  · exact ⟨(segreMap p0_Y.1).1, (segreMap p0_Y.1).2⟩
  · have hprod : IsConnected (fermatSet ×ˢ fermatSet) :=
      isConnected_fermatSet.prod isConnected_fermatSet
    have him : segreMapRaw '' (fermatSet ×ˢ fermatSet) = homogZeroLocus P_X := by
      ext z; constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        exact (segreMap (⟨a, ha⟩, ⟨b, hb⟩)).2
      · intro hz
        obtain ⟨⟨a, b⟩, hab⟩ := segreMap_bijective.2 ⟨z, hz⟩
        exact ⟨(a.1, b.1), ⟨a.2, b.2⟩, congrArg Subtype.val hab⟩
    rw [← him]
    exact hprod.image segreMapRaw continuous_segreMapRaw.continuousOn
  · intro Q₁ Q₂ hQ₁ hQ₂ hsub
    by_cases h1 : homogZeroLocus P_X ⊆ homogZeroLocus Q₁
    · exact Or.inl h1
    · right
      have hex : ∃ z ∈ homogZeroLocus P_X, z ∉ homogZeroLocus Q₁ := by
        by_contra h; apply h1; intro z hz; by_contra hz1; exact h ⟨z, hz, hz1⟩
      rcases hex with ⟨z₀, hz₀X, hz₀1⟩
      let S₁ : Set (fermatSet × fermatSet) := (fun p => (segreMap p).1) ⁻¹' homogZeroLocus Q₁
      let S₂ : Set (fermatSet × fermatSet) := (fun p => (segreMap p).1) ⁻¹' homogZeroLocus Q₂
      have hS₁c : IsClosed S₁ :=
        (isClosed_homogZeroLocus hQ₁).preimage (continuous_subtype_val.comp segreHomeo.continuous)
      obtain ⟨p₀, hp₀⟩ := segreMap_bijective.2 ⟨z₀, hz₀X⟩
      have hp₀_not : p₀ ∈ S₁ᶜ := by
        change (segreMap p₀).1 ∉ homogZeroLocus Q₁; rw [hp₀]; exact hz₀1
      obtain ⟨U, V, hUo, hVo, hpU, hpV, hUV⟩ :=
        isOpen_prod_iff.mp hS₁c.isOpen_compl p₀.1 p₀.2 hp₀_not
      have hUV2 : U ×ˢ V ⊆ S₂ := fun p hp => by
        have h12 := hsub (segreMap p).2
        exact h12.resolve_left (hUV hp)
      have hslice_y : ∀ x ∈ U, ∀ y : fermatSet, (x, y) ∈ S₂ := fun x hx y => by
        obtain ⟨xv, hxv, hxe⟩ := cpMk_surjective 2 x.1
        let g : fermatSet → CP 8 := fun y' => (segreMap (x, y')).1
        have hcharts : ∀ q : fermatSet, ∃ (u₀ : ℂ) (r : ℝ) (_ : 0 < r) (γ : ℂ → fermatSet)
            (v : ℂ → Fin 9 → ℂ),
            γ u₀ = q ∧ ContinuousOn γ (ball u₀ r) ∧ IsOpen (γ '' ball u₀ r) ∧
            (∀ u ∈ ball u₀ r, ∃ hne : v u ≠ 0, g (γ u) = cpMk (v u) hne) ∧
            (∀ u ∈ ball u₀ r, DifferentiableAt ℂ v u) := fun q => by
          classical
          let cd : FermatChartData q := (exists_fermatChart q).some
          let γ : ℂ → fermatSet := fun u =>
            if hu : u ∈ ball cd.u₀ cd.r then ⟨cd.param u, cd.param_mem hu⟩ else q
          refine ⟨cd.u₀, cd.r, cd.hr, γ,
            fun u => segreVec xv (fermatVec cd.σ u (quarticRoot cd.v₀ u)), ?_, ?_, ?_, ?_, ?_⟩
          · simp only [γ, dif_pos (mem_ball_self cd.hr)]
            apply Subtype.ext; dsimp only [FermatChartData.param]
            rw [cd.hq_eq]
            refine (cpMk_eq_iff _ _).mpr ⟨1, one_ne_zero, ?_⟩
            rw [one_smul, quarticRoot_self cd.hv₀ cd.hferm]
          · rw [continuousOn_iff_continuous_domRestrict]
            have : (ball cd.u₀ cd.r).domRestrict γ =
                fun u : ball cd.u₀ cd.r => ⟨cd.param u.1, cd.param_mem u.2⟩ := by
              ext u; exact congrArg Subtype.val (dif_pos u.2)
            rw [this]
            exact (continuousOn_iff_continuous_domRestrict.mp cd.continuousOn_param).subtype_mk _
          · rw [fermat_chart_open_img cd]; exact cd.isOpen_openSet
          · intro u hu
            refine ⟨segreVec_ne_zero hxv (fermatVec_ne_zero _ _ _), ?_⟩
            simp only [g, γ, dif_pos hu]
            change segreMapRaw (x.1, cd.param u) = _
            rw [← hxe]; exact segreMapRaw_mk hxv (fermatVec_ne_zero _ _ _)
          · intro u hu
            exact differentiableAt_segreVec (differentiableAt_const xv)
              (differentiableAt_fermatVec_chart cd hu)
        have hne_int : (interior (g ⁻¹' homogZeroLocus Q₂)).Nonempty :=
          ⟨p₀.2, mem_interior.mpr ⟨V, fun y' hy' => hUV2 ⟨hx, hy'⟩, hVo, hpV⟩⟩
        have hall := analytic_zero_locus_univ hconn_f g hcharts Q₂ hQ₂ hne_int
        have hy_m : y ∈ g ⁻¹' homogZeroLocus Q₂ := by rw [hall]; exact mem_univ y
        exact hy_m
      have hall_xy : ∀ x y : fermatSet, (x, y) ∈ S₂ := fun x y => by
        obtain ⟨yv, hyv, hye⟩ := cpMk_surjective 2 y.1
        let g : fermatSet → CP 8 := fun x' => (segreMap (x', y)).1
        have hcharts : ∀ q : fermatSet, ∃ (u₀ : ℂ) (r : ℝ) (_ : 0 < r) (γ : ℂ → fermatSet)
            (v : ℂ → Fin 9 → ℂ),
            γ u₀ = q ∧ ContinuousOn γ (ball u₀ r) ∧ IsOpen (γ '' ball u₀ r) ∧
            (∀ u ∈ ball u₀ r, ∃ hne : v u ≠ 0, g (γ u) = cpMk (v u) hne) ∧
            (∀ u ∈ ball u₀ r, DifferentiableAt ℂ v u) := fun q => by
          classical
          let cd : FermatChartData q := (exists_fermatChart q).some
          let γ : ℂ → fermatSet := fun u =>
            if hu : u ∈ ball cd.u₀ cd.r then ⟨cd.param u, cd.param_mem hu⟩ else q
          refine ⟨cd.u₀, cd.r, cd.hr, γ,
            fun u => segreVec (fermatVec cd.σ u (quarticRoot cd.v₀ u)) yv, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [γ, dif_pos (mem_ball_self cd.hr)]
            apply Subtype.ext; dsimp only [FermatChartData.param]
            rw [cd.hq_eq]
            refine (cpMk_eq_iff _ _).mpr ⟨1, one_ne_zero, ?_⟩
            rw [one_smul, quarticRoot_self cd.hv₀ cd.hferm]
          · rw [continuousOn_iff_continuous_domRestrict]
            have : (ball cd.u₀ cd.r).domRestrict γ =
                fun u : ball cd.u₀ cd.r => ⟨cd.param u.1, cd.param_mem u.2⟩ := by
              ext u; exact congrArg Subtype.val (dif_pos u.2)
            rw [this]
            exact (continuousOn_iff_continuous_domRestrict.mp cd.continuousOn_param).subtype_mk _
          · rw [fermat_chart_open_img cd]; exact cd.isOpen_openSet
          · intro u hu
            refine ⟨segreVec_ne_zero (fermatVec_ne_zero _ _ _) hyv, ?_⟩
            simp only [g, γ, dif_pos hu]
            change segreMapRaw (cd.param u, y.1) = _
            rw [← hye]; exact segreMapRaw_mk (fermatVec_ne_zero _ _ _) hyv
          · intro u hu
            exact differentiableAt_segreVec (differentiableAt_fermatVec_chart cd hu)
              (differentiableAt_const yv)
        have hne_int : (interior (g ⁻¹' homogZeroLocus Q₂)).Nonempty :=
          ⟨p₀.1, mem_interior.mpr ⟨U, fun x' hx' => hslice_y x' hx' y, hUo, hpU⟩⟩
        have hall := analytic_zero_locus_univ hconn_f g hcharts Q₂ hQ₂ hne_int
        have hx_m : x ∈ g ⁻¹' homogZeroLocus Q₂ := by rw [hall]; exact mem_univ x
        exact hx_m
      intro z hz
      obtain ⟨⟨x, y⟩, hxy⟩ := segreMap_bijective.2 ⟨z, hz⟩
      have := hall_xy x y
      change (segreMap (x, y)).1 ∈ homogZeroLocus Q₂ at this
      rwa [hxy] at this
  · intro v hv hmem
    obtain ⟨x, y, hx, hy, hfx, hfy, rfl⟩ := (mem_X_iff_segre hv).mp hmem
    exact finrank_ker_PX hx hy hfx hfy

private lemma isSmoothProjVariety_Y : IsSmoothProjVariety P_Y 1 := by
  refine ⟨isHomog_P_Y, ?_, ?_, ?_, ?_⟩
  · exact ⟨(yHomeo p0_Y).1, (yHomeo p0_Y).2⟩
  · have him : (fun p : Yset => (yHomeo p).1) '' univ = homogZeroLocus P_Y := by
      ext z; constructor
      · rintro ⟨p, _, rfl⟩; exact (yHomeo p).2
      · intro hz; refine ⟨yHomeo.symm ⟨z, hz⟩, mem_univ _, ?_⟩
        exact congrArg Subtype.val (yHomeo.apply_symm_apply ⟨z, hz⟩)
    rw [← him]
    exact isConnected_Yset.image _ (continuous_subtype_val.comp yHomeo.continuous).continuousOn
  · intro Q₁ Q₂ hQ₁ hQ₂ hsub
    let g : Yset → CP 8 := fun p => (yHomeo p).1
    have hgc : Continuous g := continuous_subtype_val.comp yHomeo.continuous
    have hcharts : ∀ q : Yset, ∃ (u₀ : ℂ) (r : ℝ) (_ : 0 < r) (γ : ℂ → Yset)
        (v : ℂ → Fin 9 → ℂ),
        γ u₀ = q ∧ ContinuousOn γ (ball u₀ r) ∧ IsOpen (γ '' ball u₀ r) ∧
        (∀ u ∈ ball u₀ r, ∃ hne : v u ≠ 0, g (γ u) = cpMk (v u) hne) ∧
        (∀ u ∈ ball u₀ r, DifferentiableAt ℂ v u) := fun q => by
      let yc : YChartData q := (exists_YChartData q).some
      refine ⟨yc.u₀, yc.r, yc.hr, yc.γ, fun u => segreVec (yc.xv u) (yc.yv u),
        yc.hγ0, yc.hγ_cont, yc.hγ_open _ Subset.rfl isOpen_ball, ?_, ?_⟩
      · intro u hu
        refine ⟨segreVec_ne_zero (yc.hxv_ne u hu) (yc.hyv_ne u hu), ?_⟩
        change segreMapRaw ((yc.γ u).1.1.1, (yc.γ u).1.2.1) = _
        rw [yc.hγ_eq u hu]
        exact segreMapRaw_mk (yc.hxv_ne u hu) (yc.hyv_ne u hu)
      · intro u hu
        exact differentiableAt_segreVec (yc.hxv_diff u hu) (yc.hyv_diff u hu)
    by_cases h1 : homogZeroLocus P_Y ⊆ homogZeroLocus Q₁
    · exact Or.inl h1
    · right
      have hex : ∃ z ∈ homogZeroLocus P_Y, z ∉ homogZeroLocus Q₁ := by
        by_contra h; apply h1; intro z hz; by_contra hz1; exact h ⟨z, hz, hz1⟩
      rcases hex with ⟨z₀, hz₀Y, hz₀1⟩
      let S₁ := g ⁻¹' homogZeroLocus Q₁
      let S₂ := g ⁻¹' homogZeroLocus Q₂
      have hS₁c : IsClosed S₁ := (isClosed_homogZeroLocus hQ₁).preimage hgc
      have hsub12 : S₁ᶜ ⊆ S₂ := fun p hp => (hsub (yHomeo p).2).resolve_left hp
      have hp0_c : yHomeo.symm ⟨z₀, hz₀Y⟩ ∈ S₁ᶜ := by
        show (yHomeo (yHomeo.symm ⟨z₀, hz₀Y⟩)).1 ∉ homogZeroLocus Q₁
        rw [congrArg Subtype.val (yHomeo.apply_symm_apply ⟨z₀, hz₀Y⟩)]
        exact hz₀1
      have hne_int : (interior S₂).Nonempty :=
        ⟨yHomeo.symm ⟨z₀, hz₀Y⟩, mem_interior.mpr ⟨S₁ᶜ, hsub12, hS₁c.isOpen_compl, hp0_c⟩⟩
      have hall := analytic_zero_locus_univ isConnected_Yset g hcharts Q₂ hQ₂ hne_int
      intro z hz
      have hm : yHomeo.symm ⟨z, hz⟩ ∈ g ⁻¹' homogZeroLocus Q₂ := by rw [hall]; exact mem_univ _
      have hval : g (yHomeo.symm ⟨z, hz⟩) = z :=
        congrArg Subtype.val (yHomeo.apply_symm_apply ⟨z, hz⟩)
      rw [← hval]; exact hm
  · intro v hv hmem
    have hmemX : cpMk v hv ∈ homogZeroLocus P_X := fun w hw hmk f hf =>
      hmem w hw hmk f (Finset.mem_insert_of_mem hf)
    obtain ⟨x, y, hx, hy, hfx, hfy, rfl⟩ := (mem_X_iff_segre hv).mp hmemX
    have hL : bilinL x y = 0 := by
      have := (mem_homogZeroLocus_iff isHomog_P_Y hv).mp hmem h_Y (Finset.mem_insert_self _ _)
      rwa [eval_h_Y_segre] at this
    exact finrank_ker_PY hx hy hfx hfy hL

private lemma regular_comp_proj_isHol
    (g : homogZeroLocus P_Y → homogZeroLocus P_X)
    (hg_cont : Continuous g) (hg_reg : IsRegularProjMap g) :
    IsHolToFermat compactHolCurve_Y (fun y => (segreHomeo.symm (g (yHomeo y))).1) ∧
    IsHolToFermat compactHolCurve_Y (fun y => (segreHomeo.symm (g (yHomeo y))).2) := by
  let h : Yset → fermatSet × fermatSet := fun y => segreHomeo.symm (g (yHomeo y))
  have hh_cont : Continuous h := segreHomeo.symm.continuous.comp (hg_cont.comp yHomeo.continuous)
  have hproj : ∀ (y : Yset) (k₁ k₂ : Fin 3),
      (h y).1.1 ∈ chartOpen k₁ → (h y).2.1 ∈ chartOpen k₂ →
      ∃ δ > 0, δ ≤ (compactHolCurve_Y.chart y).r ∧
        ∀ z ∈ ball (compactHolCurve_Y.chart y).u₀ δ,
          (h ((compactHolCurve_Y.chart y).γ z)).1.1 ∈ chartOpen k₁ ∧
          (h ((compactHolCurve_Y.chart y).γ z)).2.1 ∈ chartOpen k₂ ∧
          DifferentiableAt ℂ
            (fun w => chartCoord k₁ (h ((compactHolCurve_Y.chart y).γ w)).1.1) z ∧
          DifferentiableAt ℂ
            (fun w => chartCoord k₂ (h ((compactHolCurve_Y.chart y).γ w)).2.1) z := by
    intro y k₁ k₂ hk₁ hk₂
    let yc : YChartData y := (exists_YChartData y).some
    obtain ⟨ds, d, s, q, hs_hom, hq_hom, hs_ne, hq_eq⟩ := hg_reg (yHomeo y)
    let v : ℂ → Fin 9 → ℂ := fun z => segreVec (yc.xv z) (yc.yv z)
    have hv_diff : ∀ z ∈ ball yc.u₀ yc.r, DifferentiableAt ℂ v z := fun z hz =>
      differentiableAt_segreVec (yc.hxv_diff z hz) (yc.hyv_diff z hz)
    have hv_mk : ∀ z (hz : z ∈ ball yc.u₀ yc.r),
        cpMk (v z) (segreVec_ne_zero (yc.hxv_ne z hz) (yc.hyv_ne z hz)) =
          (yHomeo (yc.γ z)).1 := fun z hz => by
      change cpMk (segreVec (yc.xv z) (yc.yv z)) _ = segreMapRaw ((yc.γ z).1.1.1, (yc.γ z).1.2.1)
      rw [yc.hγ_eq z hz]; rfl
    have hu0 : yc.u₀ ∈ ball yc.u₀ yc.r := mem_ball_self yc.hr
    have hs0 : MvPolynomial.eval (v yc.u₀) s ≠ 0 := by
      apply hs_ne (v yc.u₀) (segreVec_ne_zero (yc.hxv_ne _ hu0) (yc.hyv_ne _ hu0))
      rw [hv_mk yc.u₀ hu0, yc.hγ0]
    have hq0 : MvPolynomial.eval (v yc.u₀) (q (segreEquiv (k₁, k₂))) ≠ 0 := by
      obtain ⟨hq_ne0, hge⟩ := hq_eq (yHomeo y) (v yc.u₀)
        (segreVec_ne_zero (yc.hxv_ne _ hu0) (yc.hyv_ne _ hu0))
        (by rw [hv_mk yc.u₀ hu0, yc.hγ0]) hs0
      have hhy : g (yHomeo y) = segreMap (h y) := (segreHomeo.apply_symm_apply _).symm
      obtain ⟨a, ha, hea⟩ := cpMk_surjective 2 (h y).1.1
      obtain ⟨b, hb, heb⟩ := cpMk_surjective 2 (h y).2.1
      have hse : (g (yHomeo y)).1 = cpMk (segreVec a b) (segreVec_ne_zero ha hb) := by
        rw [hhy]; change segreMapRaw ((h y).1.1, (h y).2.1) = _; rw [← hea, ← heb]; rfl
      rw [hse] at hge
      obtain ⟨c, hc, hce⟩ := (cpMk_eq_iff (segreVec_ne_zero ha hb) hq_ne0).mp hge
      have := congrFun hce (segreEquiv (k₁, k₂))
      simp only [Pi.smul_apply, smul_eq_mul, segreVec_apply] at this
      have hak : a k₁ ≠ 0 := (mem_chartOpen_iff k₁ ha).mp (hea ▸ hk₁)
      have hbk : b k₂ ≠ 0 := (mem_chartOpen_iff k₂ hb).mp (heb ▸ hk₂)
      intro h0; rw [h0, mul_zero] at this
      exact mul_ne_zero hak hbk this.symm
    let W : Set ℂ := {z ∈ ball yc.u₀ yc.r |
      MvPolynomial.eval (v z) s ≠ 0 ∧
      MvPolynomial.eval (v z) (q (segreEquiv (k₁, k₂))) ≠ 0}
    have hWo : IsOpen W := by
      have hs_c : ContinuousOn (fun z => MvPolynomial.eval (v z) s) (ball yc.u₀ yc.r) :=
        fun z hz => (differentiableAt_mvPoly_eval s (hv_diff z hz)).continuousAt.continuousWithinAt
      have hq_c : ContinuousOn (fun z => MvPolynomial.eval (v z) (q (segreEquiv (k₁, k₂))))
          (ball yc.u₀ yc.r) :=
        fun z hz => (differentiableAt_mvPoly_eval _ (hv_diff z hz)).continuousAt.continuousWithinAt
      have h1 := hs_c.isOpen_inter_preimage isOpen_ball (isOpen_ne (x := (0 : ℂ)))
      have h2 := hq_c.isOpen_inter_preimage isOpen_ball (isOpen_ne (x := (0 : ℂ)))
      convert h1.inter h2 using 1
      ext z; simp [W, and_left_comm]
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hWo yc.u₀ ⟨hu0, hs0, hq0⟩
    have hδr : δ ≤ yc.r := by
      by_contra hlt
      have hrl : yc.r < δ := not_le.mp hlt
      let z' : ℂ := yc.u₀ + (yc.r : ℂ)
      have hz' : z' ∈ ball yc.u₀ δ := by
        rw [mem_ball, dist_eq_norm]; simp [z', Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt yc.hr), hrl]
      have hz'r : z' ∈ ball yc.u₀ yc.r := (hδ_sub hz').1
      rw [mem_ball, dist_eq_norm] at hz'r
      simp [z', Complex.norm_real, Real.norm_of_nonneg (le_of_lt yc.hr)] at hz'r
    have hformula : ∀ z ∈ ball yc.u₀ δ,
        (h (yc.γ z)).1.1 ∈ chartOpen k₁ ∧ (h (yc.γ z)).2.1 ∈ chartOpen k₂ ∧
        (∀ j : Fin 3, chartCoord k₁ (h (yc.γ z)).1.1 j =
          MvPolynomial.eval (v z) (q (segreEquiv (j, k₂))) /
          MvPolynomial.eval (v z) (q (segreEquiv (k₁, k₂)))) ∧
        (∀ j : Fin 3, chartCoord k₂ (h (yc.γ z)).2.1 j =
          MvPolynomial.eval (v z) (q (segreEquiv (k₁, j))) /
          MvPolynomial.eval (v z) (q (segreEquiv (k₁, k₂)))) := fun z hz => by
      obtain ⟨hzr, hsz, hqz⟩ := hδ_sub hz
      obtain ⟨hq_ne, hge⟩ := hq_eq (yHomeo (yc.γ z)) (v z)
        (segreVec_ne_zero (yc.hxv_ne z hzr) (yc.hyv_ne z hzr)) (hv_mk z hzr) hsz
      have hhz : g (yHomeo (yc.γ z)) = segreMap (h (yc.γ z)) :=
        (segreHomeo.apply_symm_apply _).symm
      obtain ⟨a, ha, hea⟩ := cpMk_surjective 2 (h (yc.γ z)).1.1
      obtain ⟨b, hb, heb⟩ := cpMk_surjective 2 (h (yc.γ z)).2.1
      have hse : (g (yHomeo (yc.γ z))).1 = cpMk (segreVec a b) (segreVec_ne_zero ha hb) := by
        rw [hhz]; change segreMapRaw ((h (yc.γ z)).1.1, (h (yc.γ z)).2.1) = _
        rw [← hea, ← heb]; rfl
      rw [hse] at hge
      obtain ⟨c, hc, hce⟩ := (cpMk_eq_iff (segreVec_ne_zero ha hb) hq_ne).mp hge
      have hval : ∀ i j, c * MvPolynomial.eval (v z) (q (segreEquiv (i, j))) = a i * b j :=
        fun i j => by
          have := congrFun hce (segreEquiv (i, j))
          simpa [segreVec_apply] using this
      have hab_ne : a k₁ * b k₂ ≠ 0 := by rw [← hval k₁ k₂]; exact mul_ne_zero hc hqz
      have hak : a k₁ ≠ 0 := left_ne_zero_of_mul hab_ne
      have hbk : b k₂ ≠ 0 := right_ne_zero_of_mul hab_ne
      refine ⟨hea ▸ (mem_chartOpen_iff k₁ ha).mpr hak,
              heb ▸ (mem_chartOpen_iff k₂ hb).mpr hbk, ?_, ?_⟩
      · intro j; rw [← hea, chartCoord_mk]
        change (a k₁)⁻¹ * a j = _
        have h1 := hval j k₂; have h2 := hval k₁ k₂
        field_simp [hak, hqz]
        have : (a j * MvPolynomial.eval (v z) (q (segreEquiv (k₁, k₂))) -
                MvPolynomial.eval (v z) (q (segreEquiv (j, k₂))) * a k₁) * (c * b k₂) = 0 := by
          linear_combination b k₂ * (a j * h2 - a k₁ * h1)
        linear_combination (mul_eq_zero.mp this).resolve_right (mul_ne_zero hc hbk)
      · intro j; rw [← heb, chartCoord_mk]
        change (b k₂)⁻¹ * b j = _
        have h1 := hval k₁ j; have h2 := hval k₁ k₂
        field_simp [hbk, hqz]
        have : (b j * MvPolynomial.eval (v z) (q (segreEquiv (k₁, k₂))) -
                MvPolynomial.eval (v z) (q (segreEquiv (k₁, j))) * b k₂) * (c * a k₁) = 0 := by
          linear_combination a k₁ * (b j * h2 - b k₂ * h1)
        linear_combination (mul_eq_zero.mp this).resolve_right (mul_ne_zero hc hak)
    refine ⟨δ, hδ, hδr, fun z hz => ?_⟩
    obtain ⟨h1, h2, _, _⟩ := hformula z hz
    have hqz : MvPolynomial.eval (v z) (q (segreEquiv (k₁, k₂))) ≠ 0 := (hδ_sub hz).2.2
    have hzr : z ∈ ball yc.u₀ yc.r := (hδ_sub hz).1
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [differentiableAt_pi]; intro j
      have hev : (fun w => chartCoord k₁ (h (yc.γ w)).1.1 j) =ᶠ[𝓝 z]
          fun w => MvPolynomial.eval (v w) (q (segreEquiv (j, k₂))) /
                   MvPolynomial.eval (v w) (q (segreEquiv (k₁, k₂))) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact (hformula w hw).2.2.1 j
      exact ((differentiableAt_mvPoly_eval _ (hv_diff z hzr)).div
        (differentiableAt_mvPoly_eval _ (hv_diff z hzr)) hqz).congr_of_eventuallyEq hev
    · rw [differentiableAt_pi]; intro j
      have hev : (fun w => chartCoord k₂ (h (yc.γ w)).2.1 j) =ᶠ[𝓝 z]
          fun w => MvPolynomial.eval (v w) (q (segreEquiv (k₁, j))) /
                   MvPolynomial.eval (v w) (q (segreEquiv (k₁, k₂))) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact (hformula w hw).2.2.2 j
      exact ((differentiableAt_mvPoly_eval _ (hv_diff z hzr)).div
        (differentiableAt_mvPoly_eval _ (hv_diff z hzr)) hqz).congr_of_eventuallyEq hev
  constructor
  · refine ⟨continuous_fst.comp hh_cont, fun y k₁ hk₁ => ?_⟩
    obtain ⟨b, hb, heb⟩ := cpMk_surjective 2 (h y).2.1
    have hex : ∃ k₂, b k₂ ≠ 0 := by
      by_contra hc; apply hb; ext k; by_contra hk; exact hc ⟨k, hk⟩
    rcases hex with ⟨k₂, hk₂⟩
    obtain ⟨δ, hδ, hδr, hall⟩ := hproj y k₁ k₂ hk₁ (heb ▸ (mem_chartOpen_iff k₂ hb).mpr hk₂)
    exact ⟨δ, hδ, hδr, fun z hz => ⟨(hall z hz).1, (hall z hz).2.2.1⟩⟩
  · refine ⟨continuous_snd.comp hh_cont, fun y k₂ hk₂ => ?_⟩
    obtain ⟨a, ha, hea⟩ := cpMk_surjective 2 (h y).1.1
    have hex : ∃ k₁, a k₁ ≠ 0 := by
      by_contra hc; apply ha; ext k; by_contra hk; exact hc ⟨k, hk⟩
    rcases hex with ⟨k₁, hk₁⟩
    obtain ⟨δ, hδ, hδr, hall⟩ := hproj y k₁ k₂ (hea ▸ (mem_chartOpen_iff k₁ ha).mpr hk₁) hk₂
    exact ⟨δ, hδ, hδr, fun z hz => ⟨(hall z hz).2.1, (hall z hz).2.2.2⟩⟩

/-! ### Section 5: Non-constancy witness, non-vacuity baseline, and main disproof -/

private noncomputable def x1_vec : Fin 3 → ℂ :=
  ![(((2559999 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ), -40 * zeta4, 1]

private noncomputable def y1_vec : Fin 3 → ℂ := ![0, 1, zeta4]

private lemma x1_ne : x1_vec ≠ 0 := fun h => by
  have := congrFun h 2; simp [x1_vec] at this

private lemma y1_ne : y1_vec ≠ 0 := fun h => by
  have := congrFun h 1; simp [y1_vec] at this

private lemma x1_ferm : fermat x1_vec = 0 := by
  unfold fermat x1_vec
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  rw [ofReal_rpow_quarter_pow_four (by norm_num : (0 : ℝ) ≤ 2559999), mul_pow]
  have h40 : (-40 : ℂ) ^ 4 = 2560000 := by norm_num
  rw [h40, zeta4_pow_four]
  norm_num

private lemma y1_ferm : fermat y1_vec = 0 := by
  simp [fermat, y1_vec, zeta4_pow_four]

private lemma bilinL_x1_y1 : bilinL x1_vec y1_vec = 0 := by
  simp [bilinL, x1_vec, y1_vec]

private noncomputable def p1_Y : Yset :=
  ⟨(⟨cpMk x1_vec x1_ne, (mem_fermatSet_iff x1_ne).mpr x1_ferm⟩,
    ⟨cpMk y1_vec y1_ne, (mem_fermatSet_iff y1_ne).mpr y1_ferm⟩),
   (mem_Yset_iff x1_ne y1_ne x1_ferm y1_ferm).mpr bilinL_x1_y1⟩

private lemma p1_fst_ne_p0 : p1_Y.1.1 ≠ p0_Y.1.1 := by
  intro heq
  have hmk : cpMk x1_vec x1_ne = cpMk x0_vec x0_ne := congrArg Subtype.val heq
  obtain ⟨c, _, hc⟩ := (cpMk_eq_iff x1_ne x0_ne).mp hmk
  have := congrFun hc 2
  simp [x1_vec, x0_vec] at this

private lemma p1_snd_ne_p0 : p1_Y.1.2 ≠ p0_Y.1.2 := by
  intro heq
  have hmk : cpMk y1_vec y1_ne = cpMk y0_vec y0_ne := congrArg Subtype.val heq
  obtain ⟨c, _, hc⟩ := (cpMk_eq_iff y1_ne y0_ne).mp hmk
  have := congrFun hc 2
  have hz0 : (0 : ℂ) = zeta4 := by simpa [y1_vec, y0_vec] using this
  have : zeta4 ^ 4 = 0 := by rw [← hz0]; norm_num
  rw [zeta4_pow_four] at this
  norm_num at this

/-- Positive non-vacuity sanity check: a hyperplane `ℙ¹ ⊂ ℙ²` can be continuously moved
through regular projective morphisms to avoid a point `[0 : 1 : 0]`. -/
private lemma projPlane_hyperplane_movable :
    let P : Finset (MvPolynomial (Fin 3) ℂ) := ∅
    let h : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0
    let p : homogZeroLocus (insert h P) :=
      ⟨cpMk ![0, 1, 0] (fun h0 => by have := congrFun h0 1; simp at this),
       (mem_homogZeroLocus_iff
         (fun f hf => by
           simp only [P, h, Finset.mem_insert, Finset.notMem_empty, or_false] at hf
           rw [hf]; exact ⟨1, MvPolynomial.isHomogeneous_X ℂ 0⟩)
         _).mpr (fun f hf => by
           simp only [P, h, Finset.mem_insert, Finset.notMem_empty, or_false] at hf
           rw [hf]; simp)⟩
    ∃ F : homogZeroLocus (insert h P) × unitInterval → homogZeroLocus P,
      Continuous F ∧
      (∀ y, (F (y, 0)).1 = y.1) ∧
      (∀ y, (F (y, 1)).1 ≠ p.1) ∧
      (∀ t : unitInterval, IsRegularProjMap (fun y => F (y, t))) := by
  intro P h p
  let mv : unitInterval → (Fin 3 → ℂ) → (Fin 3 → ℂ) :=
    fun t v => ![((t : ℝ) : ℂ) * v 1, v 1, v 2]
  have hmv_ne : ∀ t (v : Fin 3 → ℂ), v ≠ 0 → v 0 = 0 → mv t v ≠ 0 := by
    intro t v hv hv0 h0; apply hv; ext i; match i with
    | 0 => exact hv0
    | 1 => simpa [mv] using congrFun h0 1
    | 2 => simpa [mv] using congrFun h0 2
  have hmv_raw : ∀ (y : CP 2) (t : unitInterval) (hy : y ∈ homogZeroLocus (insert h P)),
      ∃! z : CP 2, ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0) (hmk : cpMk v hv = y),
        z = cpMk (mv t v) (hmv_ne t v hv (by
          have hvz := hy v hv hmk h (Finset.mem_insert_self _ _)
          simpa [h] using hvz)) := by
    intro y t hy
    obtain ⟨v₀, hv₀, rfl⟩ := cpMk_surjective 2 y
    have hv0z : v₀ 0 = 0 := by
      have hvz := hy v₀ hv₀ rfl h (Finset.mem_insert_self _ _)
      simpa [h] using hvz
    refine ⟨cpMk (mv t v₀) (hmv_ne t v₀ hv₀ hv0z), ?_, fun z hz => hz v₀ hv₀ rfl⟩
    intro v hv hmk
    obtain ⟨c, hc, rfl⟩ := (cpMk_eq_iff hv hv₀).mp hmk
    have hsc : mv t (c • v₀) = c • mv t v₀ := by
      ext i; match i with
      | 0 => simp [mv]; ring
      | 1 => simp [mv]
      | 2 => simp [mv]
    exact (cpMk_eq_iff _ _).mpr ⟨c⁻¹, inv_ne_zero hc, by rw [hsc, inv_smul_smul₀ hc]⟩
  let F : homogZeroLocus (insert h P) × unitInterval → homogZeroLocus P := fun pt =>
    ⟨(hmv_raw pt.1.1 pt.2 pt.1.2).choose, fun _ _ _ f hf => (Finset.notMem_empty f hf).elim⟩
  have hF_mk : ∀ (y : homogZeroLocus (insert h P)) (t : unitInterval)
      (v : Fin 3 → ℂ) (hv : v ≠ 0) (hv0 : v 0 = 0), cpMk v hv = y.1 →
      (F (y, t)).1 = cpMk (mv t v) (hmv_ne t v hv hv0) := fun y t v hv _ hmk =>
    (hmv_raw y.1 t y.2).choose_spec.1 v hv hmk
  have hF_cont : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    rintro ⟨y, t⟩
    obtain ⟨v₀, hv₀, hve⟩ := cpMk_surjective 2 y.1
    have hv0z : v₀ 0 = 0 := by
      have := y.2 v₀ hv₀ hve h (Finset.mem_insert_self _ _)
      simpa [h] using this
    have hk : ∃ k : Fin 3, v₀ k ≠ 0 := by
      by_contra hc; apply hv₀; ext i; by_contra hi; exact hc ⟨i, hi⟩
    rcases hk with ⟨k, hk⟩
    let U : Set (homogZeroLocus (insert h P) × unitInterval) :=
      ((Subtype.val ⁻¹' chartOpen k) ×ˢ univ)
    have hUo : IsOpen U := ((isOpen_chartOpen k).preimage continuous_subtype_val).prod isOpen_univ
    have hmem : (y, t) ∈ U := by
      refine ⟨?_, trivial⟩
      show y.1 ∈ chartOpen k
      rw [← hve]; exact (mem_chartOpen_iff k hv₀).mpr hk
    have hcon : ContinuousOn
        (fun pt : homogZeroLocus (insert h P) × unitInterval => (F pt).1) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hch : Continuous (fun pt : U => chartCoord k pt.1.1.1) :=
        (continuousOn_iff_continuous_domRestrict.mp (continuousOn_chartCoord k)).comp
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
            fun pt => pt.2.1)
      have ht_c : Continuous (fun pt : U => ((pt.1.2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
      have hc1 : Continuous (fun pt : U => chartCoord k pt.1.1.1 1) :=
        (continuous_apply 1).comp hch
      have hc2 : Continuous (fun pt : U => chartCoord k pt.1.1.1 2) :=
        (continuous_apply 2).comp hch
      have hcc : Continuous (fun pt : U => mv pt.1.2 (chartCoord k pt.1.1.1)) := by
        rw [continuous_pi_iff]; intro i
        match i with
        | 0 => exact ht_c.mul hc1
        | 1 => exact hc1
        | 2 => exact hc2
      have hne_u : ∀ pt : U, mv pt.1.2 (chartCoord k pt.1.1.1) ≠ 0 := fun pt => by
        obtain ⟨h1, e1⟩ := cpMk_chartCoord k pt.2.1
        have h0 : chartCoord k pt.1.1.1 0 = 0 := by
          have := pt.1.1.2 _ h1 e1 h (Finset.mem_insert_self _ _)
          simpa [h] using this
        exact hmv_ne pt.1.2 _ h1 h0
      have heq : U.domRestrict (fun pt => (F pt).1) =
          fun pt : U => cpMk (mv pt.1.2 (chartCoord k pt.1.1.1)) (hne_u pt) := by
        ext pt; obtain ⟨h1, e1⟩ := cpMk_chartCoord k pt.2.1
        have h0 : chartCoord k pt.1.1.1 0 = 0 := by
          have := pt.1.1.2 _ h1 e1 h (Finset.mem_insert_self _ _)
          simpa [h] using this
        exact hF_mk pt.1.1 pt.1.2 _ h1 h0 e1
      rw [heq]
      exact continuous_cpMk_of _ hcc hne_u
    exact hcon.continuousAt (hUo.mem_nhds hmem)
  refine ⟨F, hF_cont, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨v, hv, hve⟩ := cpMk_surjective 2 y.1
    have hv0 : v 0 = 0 := by
      have := y.2 v hv hve h (Finset.mem_insert_self _ _)
      simpa [h] using this
    rw [hF_mk y 0 v hv hv0 hve, ← hve]
    congr 1; ext i; match i with
    | 0 => simp [mv, hv0]
    | 1 => simp [mv]
    | 2 => simp [mv]
  · intro y heq
    obtain ⟨v, hv, hve⟩ := cpMk_surjective 2 y.1
    have hv0 : v 0 = 0 := by
      have := y.2 v hv hve h (Finset.mem_insert_self _ _)
      simpa [h] using this
    rw [hF_mk y 1 v hv hv0 hve] at heq
    obtain ⟨c, hc, hce⟩ := (cpMk_eq_iff _ _).mp heq
    have e0 := congrFun hce 0
    have e1 := congrFun hce 1
    simp [mv] at e0 e1
    exact hc (e1.trans e0.symm)
  · intro t y
    let q : Fin 3 → MvPolynomial (Fin 3) ℂ :=
      ![MvPolynomial.C ((t : ℝ) : ℂ) * MvPolynomial.X 1, MvPolynomial.X 1, MvPolynomial.X 2]
    refine ⟨0, 1, 1, q, MvPolynomial.isHomogeneous_one (Fin 3) ℂ, ?_, ?_, ?_⟩
    · intro j
      match j with
      | 0 =>
        have hmul := (MvPolynomial.isHomogeneous_C (Fin 3) ((t : ℝ) : ℂ)).mul
          (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3))
        simpa [q] using hmul
      | 1 => exact MvPolynomial.isHomogeneous_X ℂ 1
      | 2 => exact MvPolynomial.isHomogeneous_X ℂ 2
    · intro _ _ _; simp
    · intro y' v hv hve _
      have hv0 : v 0 = 0 := by
        have := y'.2 v hv hve h (Finset.mem_insert_self _ _)
        simpa [h] using this
      have hqv : (fun j => MvPolynomial.eval v (q j)) = mv t v := by
        ext j; match j with
        | 0 => simp [q, mv]
        | 1 => simp [q, mv]
        | 2 => simp [q, mv]
      refine ⟨hqv ▸ hmv_ne t v hv hv0, ?_⟩
      rw [hF_mk y' t v hv hv0 hve]
      congr 1
      exact hqv.symm

end ProofBody

/-- Disproof of MathOverflow 421639: take `X = C × C ⊂ ℙ⁸(ℂ)` (Segre embedding of the smooth
Fermat quartic `C = {x₀⁴ + x₁⁴ + x₂⁴ = 0} ⊂ ℙ²(ℂ)`), the smooth connected very ample hyperplane
section `Y = X ∩ {s₀₀ + s₁₁ + s₂₀ + 40 s₂₂ = 0}`, and `p₀ = ([1 : ζ : 0], [ζ : -1 : 0]) ∈ Y`
(`ζ = exp(iπ/4)`). By canonical 1-form rigidity on the genus-3 Fermat quartic,
every continuous family of regular algebraic maps `Y → X` starting at the inclusion is constant in
`t`, so `F(p₀, 1) = p₀` and `Y` cannot be moved off `p₀`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421639.main) := by
  intro hmain
  have _ := @projPlane_hyperplane_movable
  obtain ⟨F, hF_cont, hF0, hF1, hF_reg⟩ :=
    hmain 8 2 P_X h_Y le_rfl isSmoothProjVariety_X isHomog_h_Y h_Y_ne_zero
      isSmoothProjVariety_Y (yHomeo p0_Y)
  let h : Yset × unitInterval → fermatSet × fermatSet :=
    fun pt => segreHomeo.symm (F (yHomeo pt.1, pt.2))
  have hh_cont : Continuous h :=
    segreHomeo.symm.continuous.comp
      (hF_cont.comp ((yHomeo.continuous.comp continuous_fst).prodMk continuous_snd))
  have hh0 : ∀ y : Yset, h (y, 0) = y.1 := fun y => by
    dsimp only [h]
    have hfe : F (yHomeo y, 0) = segreHomeo y.1 := Subtype.ext (hF0 (yHomeo y))
    rw [hfe, segreHomeo.symm_apply_apply]
  have hrig1 : ∀ (y : Yset) (t : unitInterval), (h (y, t)).1 = (h (y, 0)).1 :=
    fermat_family_rigid compactHolCurve_Y (fun pt => (h pt).1) (continuous_fst.comp hh_cont)
      (fun t => (regular_comp_proj_isHol (fun y => F (y, t))
        (hF_cont.comp (continuous_id.prodMk continuous_const)) (hF_reg t)).1)
      ⟨p1_Y, p0_Y, by rw [hh0, hh0]; exact p1_fst_ne_p0⟩
  have hrig2 : ∀ (y : Yset) (t : unitInterval), (h (y, t)).2 = (h (y, 0)).2 :=
    fermat_family_rigid compactHolCurve_Y (fun pt => (h pt).2) (continuous_snd.comp hh_cont)
      (fun t => (regular_comp_proj_isHol (fun y => F (y, t))
        (hF_cont.comp (continuous_id.prodMk continuous_const)) (hF_reg t)).2)
      ⟨p1_Y, p0_Y, by rw [hh0, hh0]; exact p1_snd_ne_p0⟩
  have heq_h : h (p0_Y, 1) = p0_Y.1 :=
    Prod.ext ((hrig1 p0_Y 1).trans (congrArg Prod.fst (hh0 p0_Y)))
             ((hrig2 p0_Y 1).trans (congrArg Prod.snd (hh0 p0_Y)))
  have heq_F : (F (yHomeo p0_Y, 1)).1 = (yHomeo p0_Y).1 := by
    have := congrArg (fun p => (segreHomeo p).1) heq_h
    have h1 : (F (yHomeo p0_Y, 1)).1 = (segreHomeo p0_Y.1).1 := by
      simpa [h, segreHomeo.apply_symm_apply] using this
    exact h1
  exact hF1 (yHomeo p0_Y) heq_F
