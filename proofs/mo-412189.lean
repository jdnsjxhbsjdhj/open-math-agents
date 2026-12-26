import OMAStatements.S_mo_412189
import Mathlib

/-!
# Disproof of MO 412189: composita of infinite APF extensions need not be APF

For every prime `p`, we construct a countable family of pairwise distinct infinite
arithmetically profinite (APF) extensions `L_k / ℚ_[p]` (`k : ℕ`) inside `PadicAlgCl p`
whose pairwise compositum `L_0 ⊔ L_1` (and hence the infinite compositum `⨆ k, L_k`)
contains the infinite unramified `ℤ_p`-extension `K_∞ = ⋃_n K_n` and therefore fails to
be APF (having `[G_{ℚ_[p]} : G_{ℚ_[p]}^0 · G_L] = ∞`).
-/

namespace MO412189Proof

open OMA.S_mo_412189 Polynomial IntermediateField

section ValuationTheory

variable (p : ℕ) [hp : Fact p.Prime]

private lemma prime_pos_real : (0 : ℝ) < (p : ℝ) :=
  Nat.cast_pos.mpr hp.out.pos

private lemma prime_one_lt_real : (1 : ℝ) < (p : ℝ) :=
  Nat.one_lt_cast.mpr hp.out.one_lt

private lemma norm_prime_padicAlgCl : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  have h : (p : PadicAlgCl p) = ((p : ℚ_[p]) : PadicAlgCl p) := by simp
  rw [h, PadicAlgCl.norm_extends, Padic.norm_p]

private lemma norm_eq_of_minpoly_eq {x y : PadicAlgCl p}
    (h : minpoly ℚ_[p] x = minpoly ℚ_[p] y) : ‖x‖ = ‖y‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq,
    spectralNorm, spectralNorm, h]

private lemma norm_algEquiv_apply {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (σ : F ≃ₐ[ℚ_[p]] F) (x : F) :
    ‖((σ x : F) : PadicAlgCl p)‖ = ‖(x : PadicAlgCl p)‖ := by
  apply norm_eq_of_minpoly_eq
  have h1 : minpoly ℚ_[p] ((σ x : F) : PadicAlgCl p) = minpoly ℚ_[p] (σ x) :=
    minpoly.algHom_eq F.val F.val.injective (σ x)
  have h2 : minpoly ℚ_[p] (x : PadicAlgCl p) = minpoly ℚ_[p] x :=
    minpoly.algHom_eq F.val F.val.injective x
  rw [h1, h2, minpoly.algEquiv_eq]

private lemma norm_multiset_prod_padicAlgCl (s : Multiset (PadicAlgCl p)) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [norm_mul, ih]

private lemma norm_pow_natDegree_minpoly (x : PadicAlgCl p) :
    ‖x‖ ^ (minpoly ℚ_[p] x).natDegree = ‖(minpoly ℚ_[p] x).coeff 0‖ := by
  set P := minpoly ℚ_[p] x
  have hP_int : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have hP_irred : Irreducible P := minpoly.irreducible hP_int
  have hP_monic : P.Monic := minpoly.monic hP_int
  have hsplit : (P.map (algebraMap ℚ_[p] (PadicAlgCl p))).Splits :=
    IsAlgClosed.splits _
  have hprod := hsplit.eq_prod_roots_of_monic (hP_monic.map (algebraMap ℚ_[p] (PadicAlgCl p)))
  have hdeg : (P.map (algebraMap ℚ_[p] (PadicAlgCl p))).roots.card = P.natDegree := by
    rw [← hsplit.natDegree_eq_card_roots, Polynomial.natDegree_map]
  have heval0 :
      (P.coeff 0 : PadicAlgCl p) =
        ((P.map (algebraMap ℚ_[p] (PadicAlgCl p))).roots.map (fun r => -r)).prod := by
    have h0 := congr_arg (Polynomial.eval (0 : PadicAlgCl p)) hprod
    simp only [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.eval_multiset_prod,
      Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, zero_sub] at h0
    exact h0
  have hroots_norm : ∀ r ∈ (P.map (algebraMap ℚ_[p] (PadicAlgCl p))).roots, ‖r‖ = ‖x‖ := by
    intro r hr
    have hne : P.map (algebraMap ℚ_[p] (PadicAlgCl p)) ≠ 0 :=
      (hP_monic.map _).ne_zero
    have hroot : Polynomial.aeval r P = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hne).mp hr
    have hmin : minpoly ℚ_[p] r = P :=
      (minpoly.eq_of_irreducible_of_monic hP_irred hroot hP_monic).symm
    exact norm_eq_of_minpoly_eq p hmin
  have hnorm0 : ‖(P.coeff 0 : PadicAlgCl p)‖ = ‖x‖ ^ P.natDegree := by
    rw [heval0, norm_multiset_prod_padicAlgCl]
    have hmap :
        ((P.map (algebraMap ℚ_[p] (PadicAlgCl p))).roots.map (fun r => -r)).map norm =
          Multiset.replicate (P.map (algebraMap ℚ_[p] (PadicAlgCl p))).roots.card ‖x‖ := by
      rw [Multiset.map_map]
      refine Multiset.eq_replicate.mpr ⟨by simp, ?_⟩
      intro b hb
      rcases Multiset.mem_map.mp hb with ⟨r, hr, rfl⟩
      simp [norm_neg, hroots_norm r hr]
    rw [hmap, Multiset.prod_replicate, hdeg]
  rw [← hnorm0, PadicAlgCl.norm_extends]

private lemma norm_eq_rpow_div_finrank {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥F] (x : F) (hx : x ≠ 0) :
    ∃ m : ℤ, ‖(x : PadicAlgCl p)‖ =
      (p : ℝ) ^ (-(m : ℝ) / (Module.finrank ℚ_[p] ↥F : ℝ)) := by
  set P := minpoly ℚ_[p] (x : PadicAlgCl p)
  have hx' : (x : PadicAlgCl p) ≠ 0 := fun h => hx (Subtype.ext h)
  have hP_int : IsIntegral ℚ_[p] (x : PadicAlgCl p) := Algebra.IsIntegral.isIntegral _
  have hP_irred : Irreducible P := minpoly.irreducible hP_int
  have hP_pos : 0 < P.natDegree := minpoly.natDegree_pos hP_int
  have hcoeff0 : P.coeff 0 ≠ 0 := by
    intro h0
    rcases Polynomial.X_dvd_iff.mpr h0 with ⟨q, hq⟩
    have hX_not_unit : ¬ IsUnit (Polynomial.X : ℚ_[p][X]) := Polynomial.not_isUnit_X
    have hq_unit : IsUnit q := by
      rcases hP_irred.isUnit_or_isUnit hq with h1 | h2
      · exact False.elim (hX_not_unit h1)
      · exact h2
    have hev : Polynomial.aeval (x : PadicAlgCl p) P = 0 := minpoly.aeval ℚ_[p] (x : PadicAlgCl p)
    rw [hq, map_mul, mul_eq_zero] at hev
    rcases hev with h1 | h2
    · simp at h1; exact hx h1
    · exact (hq_unit.map (Polynomial.aeval (x : PadicAlgCl p))).ne_zero h2
  have hpow := norm_pow_natDegree_minpoly p (x : PadicAlgCl p)
  rw [Padic.norm_eq_zpow_neg_valuation hcoeff0] at hpow
  have hdiv : P.natDegree ∣ Module.finrank ℚ_[p] ↥F := by
    have hP_eq : P = minpoly ℚ_[p] x := minpoly.algHom_eq F.val F.val.injective x
    rw [hP_eq, ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x)]
    exact ⟨Module.finrank ↥(IntermediateField.adjoin ℚ_[p] ({x} : Set ↥F)) ↥F,
      (Module.finrank_mul_finrank ℚ_[p] ↥(IntermediateField.adjoin ℚ_[p] ({x} : Set ↥F)) ↥F).symm⟩
  rcases hdiv with ⟨q, hq⟩
  have hq_pos : 0 < q := by
    have hd_pos : 0 < Module.finrank ℚ_[p] ↥F := Module.finrank_pos
    rcases Nat.eq_zero_or_pos q with rfl | hqp
    · simp at hq; omega
    · exact hqp
  refine ⟨(P.coeff 0).valuation * (q : ℤ), ?_⟩
  have hx_pos : 0 < ‖(x : PadicAlgCl p)‖ := norm_pos_iff.mpr hx'
  have hp_pos : (0 : ℝ) < (p : ℝ) := prime_pos_real p
  have hpow_r : ‖(x : PadicAlgCl p)‖ ^ (P.natDegree : ℝ) =
      (p : ℝ) ^ (-((P.coeff 0).valuation : ℝ)) := by
    rw [Real.rpow_natCast, hpow, ← Real.rpow_intCast, Int.cast_neg]
  have h1 : ‖(x : PadicAlgCl p)‖ =
      ((p : ℝ) ^ (-((P.coeff 0).valuation : ℝ))) ^ ((P.natDegree : ℝ)⁻¹) := by
    rw [← hpow_r, ← Real.rpow_mul hx_pos.le, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hP_pos.ne'),
      Real.rpow_one]
  rw [h1, ← Real.rpow_mul hp_pos.le]
  congr 1
  rw [hq]
  push_cast
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hP_ne : (P.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP_pos.ne'
  field_simp [hq_ne, hP_ne]

/-- The additive subgroup of `ℤ` indexing the value group of `F` inside `(1 / [F:ℚ_p]) ℤ`. -/
private def valIndexGroup (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] : AddSubgroup ℤ where
  carrier := {m : ℤ | ∃ x : F, x ≠ 0 ∧
    ‖(x : PadicAlgCl p)‖ = (p : ℝ) ^ (-(m : ℝ) / (Module.finrank ℚ_[p] ↥F : ℝ))}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro a b ⟨x, hx, hxa⟩ ⟨y, hy, hyb⟩
    refine ⟨x * y, mul_ne_zero hx hy, ?_⟩
    rw [IntermediateField.coe_mul, norm_mul, hxa, hyb, ← Real.rpow_add (prime_pos_real p)]
    congr 1; push_cast; ring
  neg_mem' := by
    rintro a ⟨x, hx, hxa⟩
    refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
    rw [IntermediateField.coe_inv, norm_inv, hxa, ← Real.rpow_neg (prime_pos_real p).le]
    congr 1; push_cast; ring

private lemma finrank_mem_valIndexGroup (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] :
    (Module.finrank ℚ_[p] ↥F : ℤ) ∈ valIndexGroup p F := by
  refine ⟨(p : F), Nat.cast_ne_zero.mpr hp.out.ne_zero, ?_⟩
  have hd : (Module.finrank ℚ_[p] ↥F : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hcoe : ((p : F) : PadicAlgCl p) = (p : PadicAlgCl p) := map_natCast F.val p
  rw [hcoe, norm_prime_padicAlgCl, Int.cast_natCast,
    show -(Module.finrank ℚ_[p] ↥F : ℝ) / (Module.finrank ℚ_[p] ↥F : ℝ) = -1 by field_simp [hd],
    Real.rpow_neg_one]

private lemma exists_ramIdx_spec (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] :
    0 < ramIdx p F ∧
    ramIdx p F ∣ Module.finrank ℚ_[p] ↥F ∧
    (∀ x : F, x ≠ 0 → ∃ k : ℤ,
      ‖(x : PadicAlgCl p)‖ = (p : ℝ) ^ (-(k : ℝ) / (ramIdx p F : ℝ))) ∧
    (∀ k : ℤ, ∃ x : F, x ≠ 0 ∧
      ‖(x : PadicAlgCl p)‖ = (p : ℝ) ^ (-(k : ℝ) / (ramIdx p F : ℝ))) := by
  set d := Module.finrank ℚ_[p] ↥F
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_mem : (d : ℤ) ∈ valIndexGroup p F := finrank_mem_valIndexGroup p F
  rcases Int.subgroup_cyclic (valIndexGroup p F) with ⟨g, hg⟩
  rw [← AddSubgroup.zmultiples_eq_closure] at hg
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, AddSubgroup.zmultiples_zero_eq_bot] at hg
    rw [hg] at hd_mem
    have : (d : ℤ) = 0 := AddSubgroup.mem_bot.mp hd_mem
    omega
  set g0 : ℕ := g.natAbs
  have hg0_pos : 0 < g0 := Int.natAbs_pos.mpr hg_ne
  have hg_eq : valIndexGroup p F = AddSubgroup.zmultiples (g0 : ℤ) := by
    rw [hg]
    rcases Int.natAbs_eq g with h | h
    · rw [← h]
    · have hneg : (g0 : ℤ) = -g := by omega
      rw [hneg, AddSubgroup.zmultiples_neg]
  have hg0_dvd : g0 ∣ d := by
    have hd_z : (d : ℤ) ∈ AddSubgroup.zmultiples (g0 : ℤ) := by rwa [← hg_eq]
    rcases AddSubgroup.mem_zmultiples_iff.mp hd_z with ⟨c, hc⟩
    have hc' : c * (g0 : ℤ) = (d : ℤ) := by simpa [zsmul_eq_mul] using hc
    have h1 : (g0 : ℤ) ∣ (d : ℤ) := ⟨c, by rw [mul_comm]; exact hc'.symm⟩
    exact Int.ofNat_dvd.mp h1
  set e : ℕ := d / g0
  have he_pos : 0 < e := Nat.div_pos (Nat.le_of_dvd hd_pos hg0_dvd) hg0_pos
  have hge : g0 * e = d := Nat.mul_div_cancel' hg0_dvd
  have hchar1 : ∀ x : F, x ≠ 0 → ∃ k : ℤ,
      ‖(x : PadicAlgCl p)‖ = (p : ℝ) ^ (-(k : ℝ) / (e : ℝ)) := by
    intro x hx
    rcases norm_eq_rpow_div_finrank p x hx with ⟨m, hm⟩
    have hm_mem : m ∈ AddSubgroup.zmultiples (g0 : ℤ) := by
      rw [← hg_eq]; exact ⟨x, hx, hm⟩
    rcases AddSubgroup.mem_zmultiples_iff.mp hm_mem with ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [hm]
    congr 1
    have hd_r : (Module.finrank ℚ_[p] ↥F : ℝ) = (g0 : ℝ) * (e : ℝ) := by
      exact_mod_cast hge.symm
    have hg0_r : (g0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg0_pos.ne'
    have he_r : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
    rw [show (k • (g0 : ℤ)) = k * (g0 : ℤ) from zsmul_eq_mul _ _]
    push_cast
    rw [hd_r]
    field_simp [hg0_r, he_r]
  have hchar2 : ∀ k : ℤ, ∃ x : F, x ≠ 0 ∧
      ‖(x : PadicAlgCl p)‖ = (p : ℝ) ^ (-(k : ℝ) / (e : ℝ)) := by
    intro k
    have hk_mem : k • (g0 : ℤ) ∈ valIndexGroup p F := by
      rw [hg_eq]; exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩
    rcases hk_mem with ⟨x, hx, hxm⟩
    refine ⟨x, hx, ?_⟩
    rw [hxm]
    congr 1
    have hd_r : (Module.finrank ℚ_[p] ↥F : ℝ) = (g0 : ℝ) * (e : ℝ) := by
      exact_mod_cast hge.symm
    have hg0_r : (g0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg0_pos.ne'
    have he_r : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
    rw [show (k • (g0 : ℤ)) = k * (g0 : ℤ) from zsmul_eq_mul _ _]
    push_cast
    rw [hd_r]
    field_simp [hg0_r, he_r]
  have hram : ramIdx p F = e := by
    unfold ramIdx
    set S := {r : ℝ | (p : ℝ)⁻¹ < r ∧ r ≤ 1 ∧ ∃ x : F, ‖(x : PadicAlgCl p)‖ = r}
    have hS : S = ((Finset.range e : Finset ℕ) : Set ℕ).image
        (fun j : ℕ => (p : ℝ) ^ (-(j : ℝ) / (e : ℝ))) := by
      ext r
      simp only [S, Set.mem_image, Finset.mem_coe, Finset.mem_range]
      constructor
      · rintro ⟨hr1, hr2, x, rfl⟩
        have hx : x ≠ 0 := by
          intro h0
          rw [h0, ZeroMemClass.coe_zero, norm_zero] at hr1
          linarith [inv_pos.mpr (prime_pos_real p)]
        rcases hchar1 x hx with ⟨k, hk⟩
        rw [hk] at hr1 hr2 ⊢
        have hlt : (-1 : ℝ) < -(k : ℝ) / (e : ℝ) := by
          rw [← Real.rpow_neg_one] at hr1
          exact (Real.rpow_lt_rpow_left_iff (prime_one_lt_real p)).mp hr1
        have hle : -(k : ℝ) / (e : ℝ) ≤ 0 := by
          rw [← Real.rpow_zero (p : ℝ)] at hr2
          exact (Real.rpow_le_rpow_left_iff (prime_one_lt_real p)).mp hr2
        have he_r : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
        have hk_nonneg : (0 : ℤ) ≤ k := by
          have : (0 : ℝ) ≤ (k : ℝ) := by
            have := mul_le_mul_of_nonneg_right hle he_r.le
            rw [div_mul_cancel₀ _ he_r.ne', zero_mul] at this
            linarith
          exact_mod_cast this
        have hk_lt : k < (e : ℤ) := by
          have : (k : ℝ) < (e : ℝ) := by
            have := mul_lt_mul_of_pos_right hlt he_r
            rw [div_mul_cancel₀ _ he_r.ne'] at this
            linarith
          exact_mod_cast this
        refine ⟨k.toNat, by omega, ?_⟩
        have : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nonneg
        rw [this]
      · rintro ⟨j, hj, rfl⟩
        have he_r : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
        refine ⟨?_, ?_, ?_⟩
        · rw [← Real.rpow_neg_one]
          refine (Real.rpow_lt_rpow_left_iff (prime_one_lt_real p)).mpr ?_
          rw [lt_div_iff₀ he_r]
          have : (j : ℝ) < (e : ℝ) := Nat.cast_lt.mpr hj
          linarith
        · rw [← Real.rpow_zero (p : ℝ)]
          refine (Real.rpow_le_rpow_left_iff (prime_one_lt_real p)).mpr ?_
          exact div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]) he_r.le
        · rcases hchar2 (j : ℤ) with ⟨x, _, hx⟩
          exact ⟨x, by simpa using hx⟩
    rw [hS, Set.ncard_image_of_injective]
    · rw [Set.ncard_coe_finset, Finset.card_range]
    · intro j₁ j₂ h
      have h1 := (Real.rpow_right_inj (prime_pos_real p) (prime_one_lt_real p).ne').mp h
      have he_r : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
      have h2 : (j₁ : ℝ) = (j₂ : ℝ) := by
        have := congr_arg (fun t => -(t * (e : ℝ))) h1
        simpa [div_mul_cancel₀ _ he_r] using this
      exact Nat.cast_injective h2
  rw [hram]
  exact ⟨he_pos, ⟨g0, by rw [mul_comm]; exact hge.symm⟩, hchar1, hchar2⟩

private lemma ramIdx_pos (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] : 0 < ramIdx p F :=
  (exists_ramIdx_spec p F).1

private lemma ramIdx_dvd_finrank (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] : ramIdx p F ∣ Module.finrank ℚ_[p] ↥F :=
  (exists_ramIdx_spec p F).2.1

/-- Discrete valuation `v_F : F → ℤ` normalized so `v_F(π_F) = 1` (and `v_F(0) = 0`). -/
private noncomputable def valF (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] (x : F) : ℤ :=
  open Classical in
  if hx : x = 0 then 0 else ((exists_ramIdx_spec p F).2.2.1 x hx).choose

private lemma valF_zero (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] : valF p F 0 = 0 := by
  unfold valF; simp

private lemma norm_eq_rpow_valF (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] {x : F} (hx : x ≠ 0) :
    ‖(x : PadicAlgCl p)‖ = (p : ℝ) ^ (-(valF p F x : ℝ) / (ramIdx p F : ℝ)) := by
  unfold valF
  simp only [dif_neg hx]
  exact ((exists_ramIdx_spec p F).2.2.1 x hx).choose_spec

private lemma valF_eq_of_norm_eq (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] {x : F} (hx : x ≠ 0) {k : ℤ}
    (hk : ‖(x : PadicAlgCl p)‖ = (p : ℝ) ^ (-(k : ℝ) / (ramIdx p F : ℝ))) :
    valF p F x = k := by
  rw [norm_eq_rpow_valF p F hx] at hk
  have h1 := (Real.rpow_right_inj (prime_pos_real p) (prime_one_lt_real p).ne').mp hk
  have he : (ramIdx p F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ramIdx_pos p F).ne'
  have h2 : (valF p F x : ℝ) = (k : ℝ) := by
    have := congr_arg (fun t => -(t * (ramIdx p F : ℝ))) h1
    simpa [div_mul_cancel₀ _ he] using this
  exact Int.cast_injective h2

private lemma exists_uniformizer (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] :
    ∃ π : F, π ≠ 0 ∧ valF p F π = 1 ∧
      ‖(π : PadicAlgCl p)‖ = (p : ℝ) ^ (-(1 : ℝ) / (ramIdx p F : ℝ)) := by
  rcases (exists_ramIdx_spec p F).2.2.2 1 with ⟨π, hπ, hnorm⟩
  simp only [Int.cast_one] at hnorm
  exact ⟨π, hπ, valF_eq_of_norm_eq p F hπ (by simpa using hnorm), hnorm⟩

private lemma valF_mul (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valF p F (x * y) = valF p F x + valF p F y := by
  apply valF_eq_of_norm_eq p F (mul_ne_zero hx hy)
  rw [IntermediateField.coe_mul, norm_mul, norm_eq_rpow_valF p F hx, norm_eq_rpow_valF p F hy,
    ← Real.rpow_add (prime_pos_real p)]
  congr 1; push_cast; ring

private lemma valF_pow (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] {x : F} (hx : x ≠ 0) (n : ℕ) :
    valF p F (x ^ n) = (n : ℤ) * valF p F x := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact valF_eq_of_norm_eq p F one_ne_zero (by simp)
  | succ k ih =>
    rw [pow_succ, valF_mul p F (pow_ne_zero k hx) hx, ih]
    push_cast; ring

private lemma valF_add_ge_min (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (valF p F x) (valF p F y) ≤ valF p F (x + y) := by
  have hna := PadicAlgCl.isNonarchimedean p (x : PadicAlgCl p) (y : PadicAlgCl p)
  rw [← IntermediateField.coe_add, norm_eq_rpow_valF p F hxy, norm_eq_rpow_valF p F hx,
    norm_eq_rpow_valF p F hy] at hna
  have he : (0 : ℝ) < (ramIdx p F : ℝ) := Nat.cast_pos.mpr (ramIdx_pos p F)
  rcases le_max_iff.mp hna with h | h
  · have h1 := (Real.rpow_le_rpow_left_iff (prime_one_lt_real p)).mp h
    have h2 : (valF p F x : ℝ) ≤ (valF p F (x + y) : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1 he.le
      rw [div_mul_cancel₀ _ he.ne', div_mul_cancel₀ _ he.ne'] at this; linarith
    exact le_trans (min_le_left _ _) (Int.cast_le.mp h2)
  · have h1 := (Real.rpow_le_rpow_left_iff (prime_one_lt_real p)).mp h
    have h2 : (valF p F y : ℝ) ≤ (valF p F (x + y) : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1 he.le
      rw [div_mul_cancel₀ _ he.ne', div_mul_cancel₀ _ he.ne'] at this; linarith
    exact le_trans (min_le_right _ _) (Int.cast_le.mp h2)

private lemma valF_add_eq_left (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : valF p F x < valF p F y) :
    x + y ≠ 0 ∧ valF p F (x + y) = valF p F x := by
  have he : (0 : ℝ) < (ramIdx p F : ℝ) := Nat.cast_pos.mpr (ramIdx_pos p F)
  have hnorm_lt : ‖(y : PadicAlgCl p)‖ < ‖(x : PadicAlgCl p)‖ := by
    rw [norm_eq_rpow_valF p F hx, norm_eq_rpow_valF p F hy]
    refine (Real.rpow_lt_rpow_left_iff (prime_one_lt_real p)).mpr ?_
    rw [div_lt_div_iff_of_pos_right he]
    have : (valF p F x : ℝ) < (valF p F y : ℝ) := Int.cast_lt.mpr hlt
    linarith
  have hnorm_eq : ‖((x + y : F) : PadicAlgCl p)‖ = ‖(x : PadicAlgCl p)‖ := by
    rw [IntermediateField.coe_add]
    exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hnorm_lt.ne').trans
      (max_eq_left hnorm_lt.le)
  have hne : x + y ≠ 0 := by
    intro h0
    rw [h0, ZeroMemClass.coe_zero, norm_zero] at hnorm_eq
    have hx' : (x : PadicAlgCl p) ≠ 0 := fun h => hx (Subtype.ext h)
    exact (norm_pos_iff.mpr hx').ne' hnorm_eq.symm
  exact ⟨hne, valF_eq_of_norm_eq p F hne (hnorm_eq.trans (norm_eq_rpow_valF p F hx))⟩

private lemma norm_le_one_iff_valF (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] (x : F) :
    ‖(x : PadicAlgCl p)‖ ≤ 1 ↔ x = 0 ∨ 0 ≤ valF p F x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    rw [norm_eq_rpow_valF p F hx, ← Real.rpow_zero (p : ℝ),
      Real.rpow_le_rpow_left_iff (prime_one_lt_real p)]
    have he : (0 : ℝ) < (ramIdx p F : ℝ) := Nat.cast_pos.mpr (ramIdx_pos p F)
    rw [div_le_iff₀ he, zero_mul]
    constructor
    · intro h
      have : (0 : ℝ) ≤ (valF p F x : ℝ) := by linarith
      exact_mod_cast this
    · intro h
      have : (0 : ℝ) ≤ (valF p F x : ℝ) := by exact_mod_cast h
      linarith

private lemma norm_lt_one_iff_valF (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] (x : F) :
    ‖(x : PadicAlgCl p)‖ < 1 ↔ x = 0 ∨ 1 ≤ valF p F x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    rw [norm_eq_rpow_valF p F hx, ← Real.rpow_zero (p : ℝ),
      Real.rpow_lt_rpow_left_iff (prime_one_lt_real p)]
    have he : (0 : ℝ) < (ramIdx p F : ℝ) := Nat.cast_pos.mpr (ramIdx_pos p F)
    rw [div_lt_iff₀ he, zero_mul]
    constructor
    · intro h
      have hpos : (0 : ℝ) < (valF p F x : ℝ) := by linarith
      have : (0 : ℤ) < valF p F x := by exact_mod_cast hpos
      omega
    · intro h
      have : (1 : ℝ) ≤ (valF p F x : ℝ) := by exact_mod_cast h
      linarith

private lemma norm_le_rpow_iff_valF (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] (x : F) (u : ℝ) :
    ‖(x : PadicAlgCl p)‖ ≤ (p : ℝ) ^ (-(u + 1) / (ramIdx p F : ℝ)) ↔
      x = 0 ∨ u + 1 ≤ (valF p F x : ℝ) := by
  by_cases hx : x = 0
  · simp [hx, (Real.rpow_pos_of_pos (prime_pos_real p) _).le]
  · simp only [hx, false_or]
    rw [norm_eq_rpow_valF p F hx, Real.rpow_le_rpow_left_iff (prime_one_lt_real p)]
    have he : (0 : ℝ) < (ramIdx p F : ℝ) := Nat.cast_pos.mpr (ramIdx_pos p F)
    rw [div_le_div_iff_of_pos_right he]
    constructor <;> intro h <;> linarith

private lemma ramIdx_dvd_of_le {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥E] [FiniteDimensional ℚ_[p] ↥F] (hEF : E ≤ F) :
    ramIdx p E ∣ ramIdx p F := by
  rcases exists_uniformizer p E with ⟨πE, hπE, _, hnormE⟩
  let πF : F := ⟨πE.1, hEF πE.2⟩
  have hπF : πF ≠ 0 := by
    intro h
    have h0 : (πE : PadicAlgCl p) = 0 := congr_arg Subtype.val h
    exact hπE (Subtype.ext h0)
  have hnormF := norm_eq_rpow_valF p F hπF
  have hEq : (p : ℝ) ^ (-(1 : ℝ) / (ramIdx p E : ℝ)) =
      (p : ℝ) ^ (-(valF p F πF : ℝ) / (ramIdx p F : ℝ)) :=
    hnormE.symm.trans hnormF
  have h1 := (Real.rpow_right_inj (prime_pos_real p) (prime_one_lt_real p).ne').mp hEq
  have heE : (ramIdx p E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ramIdx_pos p E).ne'
  have heF : (ramIdx p F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ramIdx_pos p F).ne'
  have h2 : (ramIdx p F : ℝ) = (ramIdx p E : ℝ) * (valF p F πF : ℝ) := by
    field_simp [heE, heF] at h1
    linarith
  have hpos : 0 < valF p F πF := by
    have hpos_r : (0 : ℝ) < (valF p F πF : ℝ) := by
      nlinarith [(Nat.cast_pos (α := ℝ)).mpr (ramIdx_pos p E),
        (Nat.cast_pos (α := ℝ)).mpr (ramIdx_pos p F)]
    exact (Int.cast_pos (R := ℝ)).mp hpos_r
  refine ⟨(valF p F πF).toNat, ?_⟩
  have h3 : (ramIdx p F : ℤ) = (ramIdx p E : ℤ) * valF p F πF := by exact_mod_cast h2
  have h4 : ((valF p F πF).toNat : ℤ) = valF p F πF := Int.toNat_of_nonneg hpos.le
  have h5 : (ramIdx p F : ℤ) = ((ramIdx p E * (valF p F πF).toNat : ℕ) : ℤ) := by
    push_cast; rw [h4]; exact h3
  exact Nat.cast_injective (R := ℤ) h5

private lemma valF_of_le {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥E] [FiniteDimensional ℚ_[p] ↥F] (hEF : E ≤ F) (x : E) :
    valF p F ⟨x.1, hEF x.2⟩ = ((ramIdx p F / ramIdx p E : ℕ) : ℤ) * valF p E x := by
  by_cases hx : x = 0
  · subst hx
    change valF p F 0 = _
    simp [valF_zero]
  · have hxF : (⟨x.1, hEF x.2⟩ : F) ≠ 0 := by
      intro h
      have h0 : (x : PadicAlgCl p) = 0 := congr_arg Subtype.val h
      exact hx (Subtype.ext h0)
    apply valF_eq_of_norm_eq p F hxF
    change ‖(x : PadicAlgCl p)‖ = _
    rw [norm_eq_rpow_valF p E hx]
    congr 1
    have hdvd := ramIdx_dvd_of_le p hEF
    have hmul : (ramIdx p E : ℝ) * ((ramIdx p F / ramIdx p E : ℕ) : ℝ) = (ramIdx p F : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have heE : (ramIdx p E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ramIdx_pos p E).ne'
    have hq_pos : 0 < ramIdx p F / ramIdx p E :=
      Nat.div_pos (Nat.le_of_dvd (ramIdx_pos p F) hdvd) (ramIdx_pos p E)
    have hq_ne : ((ramIdx p F / ramIdx p E : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    rw [Int.cast_mul, Int.cast_natCast, ← hmul]
    field_simp [heE, hq_ne]

/-- Ring of integers `O_F = {x ∈ F | ‖x‖ ≤ 1}`. -/
private def OF (F : IntermediateField ℚ_[p] (PadicAlgCl p)) : Subring F where
  carrier := {x : F | ‖(x : PadicAlgCl p)‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    change ‖((a * b : F) : PadicAlgCl p)‖ ≤ 1
    rw [IntermediateField.coe_mul, norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by change ‖((1 : F) : PadicAlgCl p)‖ ≤ 1; simp
  add_mem' {a b} ha hb := by
    change ‖((a + b : F) : PadicAlgCl p)‖ ≤ 1
    rw [IntermediateField.coe_add]
    exact (PadicAlgCl.isNonarchimedean p _ _).trans (max_le ha hb)
  zero_mem' := by change ‖((0 : F) : PadicAlgCl p)‖ ≤ 1; simp
  neg_mem' {a} ha := by
    change ‖((-a : F) : PadicAlgCl p)‖ ≤ 1
    rw [IntermediateField.coe_neg, norm_neg]; exact ha

/-- Maximal ideal `m_F = {x ∈ O_F | ‖x‖ < 1}`. -/
private def mF (F : IntermediateField ℚ_[p] (PadicAlgCl p)) : Ideal (OF p F) where
  carrier := {x : OF p F | ‖((x : F) : PadicAlgCl p)‖ < 1}
  add_mem' {a b} ha hb := by
    change ‖(((a + b : OF p F) : F) : PadicAlgCl p)‖ < 1
    rw [Subring.coe_add, IntermediateField.coe_add]
    exact (PadicAlgCl.isNonarchimedean p _ _).trans_lt (max_lt ha hb)
  zero_mem' := by change ‖(((0 : OF p F) : F) : PadicAlgCl p)‖ < 1; simp
  smul_mem' c {x} hx := by
    change ‖(((c * x : OF p F) : F) : PadicAlgCl p)‖ < 1
    rw [Subring.coe_mul, IntermediateField.coe_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right c.2 (norm_nonneg _) hx

private instance mF_isMaximal (F : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    (mF p F).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    change ‖(((1 : OF p F) : F) : PadicAlgCl p)‖ < 1 at h1
    simp at h1
  · intro J x _ hx hxJ
    have hnorm : ‖((x : F) : PadicAlgCl p)‖ = 1 :=
      le_antisymm x.2 (not_lt.mp hx)
    have hne : (x : F) ≠ 0 := by
      intro h0
      rw [h0, ZeroMemClass.coe_zero, norm_zero] at hnorm
      norm_num at hnorm
    let xinv : OF p F := ⟨(x : F)⁻¹, by
      change ‖(((x : F)⁻¹ : F) : PadicAlgCl p)‖ ≤ 1
      rw [IntermediateField.coe_inv, norm_inv, hnorm, inv_one]⟩
    have hmul : xinv * x = 1 := Subtype.ext (inv_mul_cancel₀ hne)
    rw [← hmul]
    exact J.mul_mem_left xinv hxJ

/-- Residue field `k_F = O_F / m_F` wrapped as a structure to guarantee a unique `Field`
instance with zero quotient `CommRing` diamond. -/
private structure kF (F : IntermediateField ℚ_[p] (PadicAlgCl p)) where
  toQuot : (OF p F) ⧸ (mF p F)

private noncomputable instance kF_field (F : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Field (kF p F) :=
  @Equiv.field (kF p F) ((OF p F) ⧸ (mF p F))
    ⟨kF.toQuot, kF.mk, fun _ => rfl, fun _ => rfl⟩ (Ideal.Quotient.field (mF p F))

private noncomputable def kFQuotEquiv (F : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    ((OF p F) ⧸ (mF p F)) ≃+* kF p F :=
  { toFun := kF.mk
    invFun := kF.toQuot
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }

private noncomputable def kFMk (F : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    OF p F →+* kF p F :=
  (kFQuotEquiv p F).toRingHom.comp (Ideal.Quotient.mk (mF p F))

private lemma kFMk_surjective (F : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Function.Surjective (kFMk p F) :=
  (kFQuotEquiv p F).surjective.comp Ideal.Quotient.mk_surjective

private lemma kFMk_eq_zero_iff (F : IntermediateField ℚ_[p] (PadicAlgCl p)) (x : OF p F) :
    kFMk p F x = 0 ↔ x ∈ mF p F := by
  change kFQuotEquiv p F (Ideal.Quotient.mk (mF p F) x) = 0 ↔ _
  rw [map_eq_zero_iff _ (kFQuotEquiv p F).injective, Ideal.Quotient.eq_zero_iff_mem]

/-- Inclusion `O_E →+* O_F` for `E ≤ F`. -/
private def OFMap {E F : IntermediateField ℚ_[p] (PadicAlgCl p)} (hEF : E ≤ F) :
    OF p E →+* OF p F where
  toFun x := ⟨⟨x.1.1, hEF x.1.2⟩, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Induced residue field embedding `k_E →+* k_F` for `E ≤ F`. -/
private noncomputable def kFMap {E F : IntermediateField ℚ_[p] (PadicAlgCl p)} (hEF : E ≤ F) :
    kF p E →+* kF p F :=
  (Ideal.Quotient.lift (mF p E) ((kFMk p F).comp (OFMap p hEF)) (fun _ ha =>
    (kFMk_eq_zero_iff p F _).mpr ha)).comp (kFQuotEquiv p E).symm.toRingHom

private lemma kFMap_mk {E F : IntermediateField ℚ_[p] (PadicAlgCl p)} (hEF : E ≤ F)
    (a : OF p E) :
    kFMap p hEF (kFMk p E a) = kFMk p F (OFMap p hEF a) :=
  rfl

/-- `k_⊥ ≃+* ZMod p`. -/
private noncomputable def kFBotEquiv : kF p ⊥ ≃+* ZMod p := by
  let toPadicInt : OF p ⊥ →+* ℤ_[p] :=
    { toFun := fun x => ⟨IntermediateField.botEquiv ℚ_[p] (PadicAlgCl p) x.1, by
        have h : ‖(x.1 : PadicAlgCl p)‖ ≤ 1 := x.2
        have heq : (x.1 : PadicAlgCl p) =
            ((IntermediateField.botEquiv ℚ_[p] (PadicAlgCl p) x.1 : ℚ_[p]) : PadicAlgCl p) := by
          have := (IntermediateField.botEquiv ℚ_[p] (PadicAlgCl p)).symm_apply_apply x.1
          exact (congr_arg Subtype.val this).symm
        rw [heq, PadicAlgCl.norm_extends] at h
        exact h⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a.1 b.1) }
  let φ : OF p ⊥ →+* ZMod p := PadicInt.toZMod.comp toPadicInt
  have hker : RingHom.ker φ = mF p ⊥ := by
    ext x
    simp only [RingHom.mem_ker, φ, RingHom.coe_comp, Function.comp_apply]
    change toPadicInt x ∈ RingHom.ker PadicInt.toZMod ↔ _
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff]
    change ‖toPadicInt x‖ ≠ 1 ↔ ‖(x.1 : PadicAlgCl p)‖ < 1
    have hnorm : ‖toPadicInt x‖ = ‖(x.1 : PadicAlgCl p)‖ := by
      have heq : (x.1 : PadicAlgCl p) =
          ((IntermediateField.botEquiv ℚ_[p] (PadicAlgCl p) x.1 : ℚ_[p]) : PadicAlgCl p) := by
        have := (IntermediateField.botEquiv ℚ_[p] (PadicAlgCl p)).symm_apply_apply x.1
        exact (congr_arg Subtype.val this).symm
      rw [heq, PadicAlgCl.norm_extends]
      rfl
    rw [hnorm]
    exact ⟨fun h => lt_of_le_of_ne x.2 h, fun h => h.ne⟩
  have hsurj : Function.Surjective φ := by
    intro z
    let n : ℕ := z.val
    refine ⟨(n : OF p ⊥), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  exact (kFQuotEquiv p ⊥).symm.trans
    ((Ideal.quotientEquivAlgOfEq ℤ hker.symm).toRingEquiv.trans
      (RingHom.quotientKerEquivOfSurjective hsurj))

private noncomputable instance kFAlgebra {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [hEF : Fact (E ≤ F)] : Algebra (kF p E) (kF p F) :=
  (kFMap p hEF.out).toAlgebra

private noncomputable instance fieldAlgebra {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [hEF : Fact (E ≤ F)] : Algebra ↥E ↥F :=
  (IntermediateField.inclusion hEF.out).toRingHom.toAlgebra

private instance fieldScalarTower {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [hEF : Fact (E ≤ F)] : IsScalarTower ℚ_[p] ↥E ↥F :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- Relative degree `[F : E]` for `E ≤ F`. -/
private noncomputable def relDeg {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (hEF : E ≤ F) : ℕ :=
  have : Fact (E ≤ F) := ⟨hEF⟩
  Module.finrank ↥E ↥F

/-- Inertia degree `f(F / E) = [k_F : k_E]` for `E ≤ F`. -/
private noncomputable def inertiaDeg {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (hEF : E ≤ F) : ℕ :=
  have : Fact (E ≤ F) := ⟨hEF⟩
  Module.finrank (kF p E) (kF p F)

/-- Fundamental linear independence: `k_E`-linearly independent residues in `k_F` times
`π_F^0, ..., π_F^{e-1}` are `E`-linearly independent in `F`. -/
private lemma mul_piPow_linearIndependent
    {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥E] [FiniteDimensional ℚ_[p] ↥F] (hEF : E ≤ F)
    {ι : Type*} [Fintype ι] (u : ι → OF p F)
    (hu : ∀ a : ι → kF p E,
      (∑ i : ι, kFMap p hEF (a i) * kFMk p F (u i) = 0) → ∀ i, a i = 0)
    (πF : F) (hπF : πF ≠ 0) (hπF_val : valF p F πF = 1) :
    ∀ c : ι × Fin (ramIdx p F / ramIdx p E) → E,
      (∑ ir : ι × Fin (ramIdx p F / ramIdx p E),
        IntermediateField.inclusion hEF (c ir) * ((u ir.1 : F) * πF ^ (ir.2 : ℕ)) = 0) →
      ∀ ir, c ir = 0 := by
  classical
  set e := ramIdx p F / ramIdx p E
  have he_pos : 0 < e :=
    Nat.div_pos (Nat.le_of_dvd (ramIdx_pos p F) (ramIdx_dvd_of_le p hEF)) (ramIdx_pos p E)
  intro c hc
  by_contra hne
  have hex : ∃ r : Fin e, ∃ i : ι, c (i, r) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (fun ⟨i, r⟩ => hall r i)
  let B : Fin e → F := fun r => ∑ i : ι, (IntermediateField.inclusion hEF (c (i, r))) * (u i : F)
  have hsum : ∑ r : Fin e, B r * πF ^ (r : ℕ) = 0 := by
    rw [Fintype.sum_prod_type_right] at hc
    convert hc using 2 with r
    simp only [B, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hB_spec : ∀ r : Fin e, (∃ i : ι, c (i, r) ≠ 0) →
      B r ≠ 0 ∧ (e : ℤ) ∣ valF p F (B r) := by
    intro r ⟨i0, hi0⟩
    let S := Finset.univ.filter (fun i : ι => c (i, r) ≠ 0)
    have hS : S.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
    obtain ⟨im, him_mem, him_min⟩ := S.exists_min_image (fun i => valF p E (c (i, r))) hS
    have him : c (im, r) ≠ 0 := (Finset.mem_filter.mp him_mem).2
    let a0 : E := c (im, r)
    have hratio_mem : ∀ i : ι, c (i, r) / a0 ∈ OF p E := by
      intro i
      change ‖((c (i, r) / a0 : E) : PadicAlgCl p)‖ ≤ 1
      by_cases hi : c (i, r) = 0
      · simp [hi]
      · rw [norm_le_one_iff_valF p E]
        right
        have hle : valF p E a0 ≤ valF p E (c (i, r)) :=
          him_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        have hmul : valF p E (c (i, r) / a0) + valF p E a0 = valF p E (c (i, r)) := by
          rw [← valF_mul p E (div_ne_zero hi him) him, div_mul_cancel₀ _ him]
        omega
    let coeff : ι → OF p E := fun i => ⟨c (i, r) / a0, hratio_mem i⟩
    have hcoeff_im : kFMk p E (coeff im) = 1 := by
      have : coeff im = 1 := Subtype.ext (div_self him)
      rw [this, map_one]
    let ratio : OF p F := ∑ i : ι, OFMap p hEF (coeff i) * u i
    have hratio_not_mem : ratio ∉ mF p F := by
      intro hmem
      have hq : kFMk p F ratio = 0 := (kFMk_eq_zero_iff p F ratio).mpr hmem
      have hlin : ∑ i : ι, kFMap p hEF (kFMk p E (coeff i)) * kFMk p F (u i) = 0 := by
        convert hq using 1
        simp only [ratio, map_sum, map_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [kFMap_mk]
      have hzero := hu (fun i => kFMk p E (coeff i)) hlin im
      rw [hcoeff_im] at hzero
      exact one_ne_zero hzero
    have hratio_norm : ‖((ratio : F) : PadicAlgCl p)‖ = 1 :=
      le_antisymm ratio.2 (not_lt.mp hratio_not_mem)
    have hratio_ne : (ratio : F) ≠ 0 := by
      intro h0
      rw [h0, ZeroMemClass.coe_zero, norm_zero] at hratio_norm
      norm_num at hratio_norm
    have hratio_val : valF p F (ratio : F) = 0 :=
      valF_eq_of_norm_eq p F hratio_ne (by simpa using hratio_norm)
    have hB_eq : B r = IntermediateField.inclusion hEF a0 * (ratio : F) := by
      simp only [B, ratio, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change IntermediateField.inclusion hEF (c (i, r)) * (u i : F) =
        IntermediateField.inclusion hEF a0 *
          (IntermediateField.inclusion hEF (c (i, r) / a0) * (u i : F))
      rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ him]
    have ha0F : IntermediateField.inclusion hEF a0 ≠ 0 := by
      intro h0; exact him ((IntermediateField.inclusion hEF).injective (by simpa using h0))
    refine ⟨by rw [hB_eq]; exact mul_ne_zero ha0F hratio_ne, ?_⟩
    rw [hB_eq, valF_mul p F ha0F hratio_ne, hratio_val, add_zero]
    exact ⟨valF p E a0, valF_of_le p hEF a0⟩
  let R := Finset.univ.filter (fun r : Fin e => B r ≠ 0)
  rcases hex with ⟨r0, i0, hi0⟩
  have hR : R.Nonempty := ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hB_spec r0 ⟨i0, hi0⟩).1⟩⟩
  obtain ⟨rm, hrm_mem, hrm_min⟩ := R.exists_min_image (fun r => valF p F (B r * πF ^ (r : ℕ))) hR
  have hrm_ne : B rm ≠ 0 := (Finset.mem_filter.mp hrm_mem).2
  have hstrict : ∀ r ∈ R, r ≠ rm →
      valF p F (B rm * πF ^ (rm : ℕ)) < valF p F (B r * πF ^ (r : ℕ)) := by
    intro r hr hne_r
    have hle := hrm_min r hr
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hBr_ne : B r ≠ 0 := (Finset.mem_filter.mp hr).2
    have hr_ex : ∃ i, c (i, r) ≠ 0 := by
      by_contra hall; push Not at hall
      apply hBr_ne; simp [B, hall]
    have hrm_ex : ∃ i, c (i, rm) ≠ 0 := by
      by_contra hall; push Not at hall
      apply hrm_ne; simp [B, hall]
    rcases (hB_spec r hr_ex).2 with ⟨kr, hkr⟩
    rcases (hB_spec rm hrm_ex).2 with ⟨krm, hkrm⟩
    rw [valF_mul p F hrm_ne (pow_ne_zero _ hπF), valF_mul p F hBr_ne (pow_ne_zero _ hπF),
      valF_pow p F hπF, valF_pow p F hπF, hπF_val, mul_one, mul_one, hkrm, hkr] at heq
    have hmod : ((rm : ℕ) : ℤ) % (e : ℤ) = ((r : ℕ) : ℤ) % (e : ℤ) := by
      have h1 := congr_arg (· % (e : ℤ)) heq
      simpa [Int.mul_add_emod_self_left] using h1
    have hmodN : (rm : ℕ) % e = (r : ℕ) % e := by
      have h1 : (((rm : ℕ) % e : ℕ) : ℤ) = (((r : ℕ) % e : ℕ) : ℤ) := by
        simpa [Int.natCast_emod] using hmod
      exact Nat.cast_injective (R := ℤ) h1
    rw [Nat.mod_eq_of_lt rm.isLt, Nat.mod_eq_of_lt r.isLt] at hmodN
    exact hne_r (Fin.ext hmodN.symm)
  have hterm_ne : B rm * πF ^ (rm : ℕ) ≠ 0 := mul_ne_zero hrm_ne (pow_ne_zero _ hπF)
  have hrest_norm : ‖((∑ r ∈ R.erase rm, B r * πF ^ (r : ℕ) : F) : PadicAlgCl p)‖ <
      ‖((B rm * πF ^ (rm : ℕ) : F) : PadicAlgCl p)‖ := by
    have hbound : ∀ r ∈ R.erase rm,
        ‖((B r * πF ^ (r : ℕ) : F) : PadicAlgCl p)‖ <
          ‖((B rm * πF ^ (rm : ℕ) : F) : PadicAlgCl p)‖ := by
      intro r hr
      have hr_mem : r ∈ R := Finset.mem_of_mem_erase hr
      have hr_ne : r ≠ rm := Finset.ne_of_mem_erase hr
      have hBr_ne : B r ≠ 0 := (Finset.mem_filter.mp hr_mem).2
      have htr_ne : B r * πF ^ (r : ℕ) ≠ 0 := mul_ne_zero hBr_ne (pow_ne_zero _ hπF)
      rw [norm_eq_rpow_valF p F htr_ne, norm_eq_rpow_valF p F hterm_ne,
        Real.rpow_lt_rpow_left_iff (prime_one_lt_real p)]
      have heF : (0 : ℝ) < (ramIdx p F : ℝ) := Nat.cast_pos.mpr (ramIdx_pos p F)
      rw [div_lt_div_iff_of_pos_right heF]
      have : (valF p F (B rm * πF ^ (rm : ℕ)) : ℝ) < (valF p F (B r * πF ^ (r : ℕ)) : ℝ) :=
        Int.cast_lt.mpr (hstrict r hr_mem hr_ne)
      linarith
    have hpos_m : 0 < ‖((B rm * πF ^ (rm : ℕ) : F) : PadicAlgCl p)‖ :=
      norm_pos_iff.mpr (fun h => hterm_ne (Subtype.ext h))
    have hgen : ∀ S : Finset (Fin e),
        (∀ r ∈ S, ‖((B r * πF ^ (r : ℕ) : F) : PadicAlgCl p)‖ <
          ‖((B rm * πF ^ (rm : ℕ) : F) : PadicAlgCl p)‖) →
        ‖((∑ r ∈ S, B r * πF ^ (r : ℕ) : F) : PadicAlgCl p)‖ <
          ‖((B rm * πF ^ (rm : ℕ) : F) : PadicAlgCl p)‖ := by
      intro S hS_bnd
      induction S using Finset.induction_on with
      | empty => simpa using hpos_m
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, IntermediateField.coe_add]
        refine (PadicAlgCl.isNonarchimedean p _ _).trans_lt (max_lt ?_ ?_)
        · exact hS_bnd a (Finset.mem_insert_self a s)
        · exact ih (fun r hr => hS_bnd r (Finset.mem_insert_of_mem hr))
    exact hgen (R.erase rm) hbound
  have hsumR : ∑ r ∈ R, B r * πF ^ (r : ℕ) = 0 := by
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
    have hBr : B r = 0 := by
      by_contra hne0
      exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩)
    simp [hBr]
  rw [← Finset.add_sum_erase _ _ hrm_mem] at hsumR
  have heq_neg : ∑ r ∈ R.erase rm, B r * πF ^ (r : ℕ) = -(B rm * πF ^ (rm : ℕ)) :=
    eq_neg_of_add_eq_zero_right hsumR
  rw [heq_neg, IntermediateField.coe_neg, norm_neg] at hrest_norm
  exact lt_irrefl _ hrest_norm

private lemma kF_finiteDimensional_and_le
    (E F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥E] [FiniteDimensional ℚ_[p] ↥F] [hEF : Fact (E ≤ F)] :
    FiniteDimensional (kF p E) (kF p F) ∧
    (ramIdx p F / ramIdx p E) * inertiaDeg p hEF.out ≤ relDeg p hEF.out := by
  have _ : FiniteDimensional ↥E ↥F := Module.Finite.of_restrictScalars_finite ℚ_[p] ↥E ↥F
  set e := ramIdx p F / ramIdx p E
  have he_pos : 0 < e :=
    Nat.div_pos (Nat.le_of_dvd (ramIdx_pos p F) (ramIdx_dvd_of_le p hEF.out)) (ramIdx_pos p E)
  rcases exists_uniformizer p F with ⟨πF, hπF, hπF_val, _⟩
  have hbound : ∀ (n : ℕ) (v : Fin n → kF p F), LinearIndependent (kF p E) v →
      e * n ≤ Module.finrank ↥E ↥F := by
    intro n v hv
    choose u hu using fun i => kFMk_surjective p F (v i)
    have hu' : ∀ a : Fin n → kF p E,
        (∑ i : Fin n, kFMap p hEF.out (a i) * kFMk p F (u i) = 0) → ∀ i, a i = 0 := by
      intro a ha
      refine Fintype.linearIndependent_iff.mp hv a ?_
      convert ha using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hu i]; rfl
    have hli_fn := mul_piPow_linearIndependent p hEF.out u hu' πF hπF hπF_val
    have hli : LinearIndependent ↥E
        (fun ir : Fin n × Fin e => (u ir.1 : F) * πF ^ (ir.2 : ℕ)) :=
      Fintype.linearIndependent_iff.mpr hli_fn
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_prod, Fintype.card_fin] at hcard
    linarith
  have hfd : FiniteDimensional (kF p E) (kF p F) := by
    by_contra hinf
    have hrank_lt : ∀ n : ℕ, ∃ v : Fin n → kF p F, LinearIndependent (kF p E) v := by
      intro n
      have hcard_ge : (n : Cardinal) ≤ Module.rank (kF p E) (kF p F) := by
        by_contra hlt
        push Not at hlt
        have hlt_aleph : Module.rank (kF p E) (kF p F) < Cardinal.aleph0 :=
          lt_of_lt_of_le hlt (Cardinal.natCast_lt_aleph0 (n := n)).le
        exact hinf (Module.finite_of_rank_eq_nat (Cardinal.lt_aleph0.mp hlt_aleph |>.choose_spec))
      obtain ⟨I, ⟨B⟩⟩ := Module.Basis.exists_basis (kF p E) (kF p F)
      have hB_card : (n : Cardinal) ≤ Cardinal.mk I := by rwa [B.mk_eq_rank'']
      have hle_emb : Nonempty (Fin n ↪ I) := by
        rw [← Cardinal.le_def, Cardinal.mk_fin]; exact hB_card
      rcases hle_emb with ⟨f⟩
      exact ⟨B ∘ f, B.linearIndependent.comp f f.injective⟩
    obtain ⟨v, hv⟩ := hrank_lt (Module.finrank ↥E ↥F + 1)
    have hle := hbound (Module.finrank ↥E ↥F + 1) v hv
    nlinarith
  refine ⟨hfd, ?_⟩
  let B := Module.finBasis (kF p E) (kF p F)
  exact hbound (Module.finrank (kF p E) (kF p F)) B B.linearIndependent

private lemma kF_finite (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] : Finite (kF p F) := by
  have : Fact ((⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) ≤ F) := ⟨bot_le⟩
  have _ : FiniteDimensional (kF p ⊥) (kF p F) := (kF_finiteDimensional_and_le p ⊥ F).1
  have _ : Finite (kF p ⊥) := Finite.of_equiv (ZMod p) (kFBotEquiv p).symm.toEquiv
  exact Module.finite_of_finite (kF p ⊥)

/-- Completeness spanning: `O_F` is spanned over `O_E` by `{ u_j * π_F^r }`. -/
private lemma OF_span_basis
    {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥E] [FiniteDimensional ℚ_[p] ↥F] (hEF : E ≤ F)
    {f : ℕ} (u : Fin f → OF p F)
    (hu_span : ∀ z : kF p F, ∃ a : Fin f → kF p E,
      z = ∑ j : Fin f, kFMap p hEF (a j) * kFMk p F (u j))
    (πF : F) (hπF : πF ≠ 0) (hπF_val : valF p F πF = 1) :
    ∀ x : OF p F, ∃ c : Fin f → Fin (ramIdx p F / ramIdx p E) → OF p E,
      (x : F) = ∑ j : Fin f, ∑ r : Fin (ramIdx p F / ramIdx p E),
        IntermediateField.inclusion hEF (c j r : E) * (u j : F) * πF ^ (r : ℕ) := by
  set e := ramIdx p F / ramIdx p E
  have he_pos : 0 < e :=
    Nat.div_pos (Nat.le_of_dvd (ramIdx_pos p F) (ramIdx_dvd_of_le p hEF)) (ramIdx_pos p E)
  rcases exists_uniformizer p E with ⟨πE, hπE, hπE_val, _⟩
  have hπE_lt : ‖(πE : PadicAlgCl p)‖ < 1 := by
    rw [norm_lt_one_iff_valF p E]; right; omega
  have hpeel : ∀ y : OF p F, ∃ (c : Fin f → Fin e → OF p E) (y' : OF p F),
      (y : F) = (∑ j : Fin f, ∑ r : Fin e,
        IntermediateField.inclusion hEF (c j r : E) * (u j : F) * πF ^ (r : ℕ)) +
        IntermediateField.inclusion hEF πE * (y' : F) := by
    intro y
    have hind : ∀ m : ℕ, m ≤ e →
        ∃ (c : Fin f → Fin e → OF p E) (rem : F),
          (rem = 0 ∨ (m : ℤ) ≤ valF p F rem) ∧
          (y : F) = (∑ r : Fin e, if (r : ℕ) < m then
            (∑ j : Fin f, IntermediateField.inclusion hEF (c j r : E) * (u j : F)) *
              πF ^ (r : ℕ) else 0) + rem := by
      intro m hm
      induction m with
      | zero =>
        refine ⟨fun _ _ => 0, (y : F), ?_, by simp⟩
        exact (norm_le_one_iff_valF p F y.1).mp y.2
      | succ k ih =>
        obtain ⟨c0, rem0, hrem0, hy0⟩ := ih (Nat.le_of_succ_le hm)
        have hz_mem : rem0 / πF ^ k ∈ OF p F := by
          change ‖((rem0 / πF ^ k : F) : PadicAlgCl p)‖ ≤ 1
          rw [norm_le_one_iff_valF p F]
          rcases hrem0 with rfl | hval
          · left; simp
          · by_cases hr0 : rem0 = 0
            · left; simp [hr0]
            · right
              have hmul : valF p F (rem0 / πF ^ k) + valF p F (πF ^ k) = valF p F rem0 := by
                rw [← valF_mul p F (div_ne_zero hr0 (pow_ne_zero k hπF)) (pow_ne_zero k hπF),
                  div_mul_cancel₀ _ (pow_ne_zero k hπF)]
              rw [valF_pow p F hπF, hπF_val, mul_one] at hmul
              omega
        let z : OF p F := ⟨rem0 / πF ^ k, hz_mem⟩
        obtain ⟨a_bar, ha_bar⟩ := hu_span (kFMk p F z)
        choose a ha using fun j => kFMk_surjective p E (a_bar j)
        let diff : OF p F := z - ∑ j : Fin f, OFMap p hEF (a j) * u j
        have hdiff_mem : diff ∈ mF p F := by
          rw [← kFMk_eq_zero_iff p F]
          simp only [diff, map_sub, map_sum, map_mul]
          rw [ha_bar]
          have : ∑ j : Fin f, kFMap p hEF (a_bar j) * kFMk p F (u j) =
              ∑ j : Fin f, kFMk p F (OFMap p hEF (a j)) * kFMk p F (u j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← ha j, kFMap_mk]
          rw [this, sub_self]
        let r_k : Fin e := ⟨k, hm⟩
        let c1 : Fin f → Fin e → OF p E := fun j r => if r = r_k then a j else c0 j r
        let rem1 : F := (diff : F) * πF ^ k
        refine ⟨c1, rem1, ?_, ?_⟩
        · by_cases hd0 : (diff : F) = 0
          · left; simp [rem1, hd0]
          · right
            have hd_val : 1 ≤ valF p F (diff : F) := by
              have := (norm_lt_one_iff_valF p F (diff : F)).mp hdiff_mem
              exact this.resolve_left hd0
            rw [valF_mul p F hd0 (pow_ne_zero k hπF), valF_pow p F hπF, hπF_val, mul_one]
            omega
        · have hrem_eq : rem0 =
              (∑ j : Fin f, IntermediateField.inclusion hEF (a j : E) * (u j : F)) * πF ^ k +
                rem1 := by
            have hd_def : (diff : F) =
                rem0 / πF ^ k -
                  ∑ j : Fin f, IntermediateField.inclusion hEF (a j : E) * (u j : F) := by
              change ((z - ∑ j : Fin f, OFMap p hEF (a j) * u j : OF p F) : F) = _
              rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum]
              rfl
            simp only [rem1, hd_def, sub_mul, div_mul_cancel₀ _ (pow_ne_zero k hπF)]
            ring
          rw [hy0, hrem_eq, ← add_assoc]
          congr 1
          have hsplit :
              (∑ r : Fin e, if (r : ℕ) < k + 1 then
                (∑ j : Fin f, IntermediateField.inclusion hEF (c1 j r : E) * (u j : F)) *
                  πF ^ (r : ℕ) else 0) =
              (∑ r : Fin e, if (r : ℕ) < k then
                (∑ j : Fin f, IntermediateField.inclusion hEF (c0 j r : E) * (u j : F)) *
                  πF ^ (r : ℕ) else 0) +
              (∑ j : Fin f, IntermediateField.inclusion hEF (a j : E) * (u j : F)) * πF ^ k := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r_k)]
            congr 1
            · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r_k)]
              have hrk_zero : (if (r_k : ℕ) < k then
                  (∑ j : Fin f, IntermediateField.inclusion hEF (c0 j r_k : E) * (u j : F)) *
                    πF ^ (r_k : ℕ) else 0) = 0 := if_neg (by simp [r_k])
              rw [hrk_zero, add_zero]
              refine Finset.sum_congr rfl fun r hr => ?_
              have hr_ne : r ≠ r_k := Finset.ne_of_mem_erase hr
              have hr_ne_val : (r : ℕ) ≠ k := fun h => hr_ne (Fin.ext h)
              have hiff : ((r : ℕ) < k + 1) ↔ ((r : ℕ) < k) := by omega
              by_cases hlt : (r : ℕ) < k
              · simp [hiff.mpr hlt, hlt, c1, hr_ne]
              · simp [mt hiff.mp hlt, hlt]
            · simp [r_k, c1]
          exact hsplit.symm
    obtain ⟨c, rem, hrem, hy⟩ := hind e le_rfl
    have hπEF_ne : IntermediateField.inclusion hEF πE ≠ 0 := by
      intro h0; exact hπE ((IntermediateField.inclusion hEF).injective (by simpa using h0))
    have hy'_mem : rem / IntermediateField.inclusion hEF πE ∈ OF p F := by
      change ‖((rem / IntermediateField.inclusion hEF πE : F) : PadicAlgCl p)‖ ≤ 1
      rw [norm_le_one_iff_valF p F]
      rcases hrem with rfl | hval
      · left; simp
      · by_cases hr0 : rem = 0
        · left; simp [hr0]
        · right
          have hmul : valF p F (rem / IntermediateField.inclusion hEF πE) +
              valF p F (IntermediateField.inclusion hEF πE) = valF p F rem := by
            rw [← valF_mul p F (div_ne_zero hr0 hπEF_ne) hπEF_ne, div_mul_cancel₀ _ hπEF_ne]
          have hval_πE : valF p F (IntermediateField.inclusion hEF πE) = (e : ℤ) := by
            have := valF_of_le p hEF πE
            rw [hπE_val, mul_one] at this
            exact this
          omega
    refine ⟨c, ⟨rem / IntermediateField.inclusion hEF πE, hy'_mem⟩, ?_⟩
    rw [hy]
    have hsum_eq :
        (∑ r : Fin e, if (r : ℕ) < e then
          (∑ j : Fin f, IntermediateField.inclusion hEF (c j r : E) * (u j : F)) *
            πF ^ (r : ℕ) else 0) =
        ∑ j : Fin f, ∑ r : Fin e,
          IntermediateField.inclusion hEF (c j r : E) * (u j : F) * πF ^ (r : ℕ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [r.isLt, Finset.sum_mul]
    rw [hsum_eq, mul_div_cancel₀ _ hπEF_ne]
  intro x
  let step : OF p F → (Fin f → Fin e → OF p E) × OF p F :=
    fun y => ((hpeel y).choose, (hpeel y).choose_spec.choose)
  have hstep : ∀ y : OF p F,
      (y : F) = (∑ j : Fin f, ∑ r : Fin e,
        IntermediateField.inclusion hEF ((step y).1 j r : E) * (u j : F) * πF ^ (r : ℕ)) +
        IntermediateField.inclusion hEF πE * ((step y).2 : F) :=
    fun y => (hpeel y).choose_spec.choose_spec
  let remSeq : ℕ → OF p F := fun n => Nat.rec x (fun _ y => (step y).2) n
  let cSeq : ℕ → Fin f → Fin e → OF p E := fun n => (step (remSeq n)).1
  have hpartial : ∀ N : ℕ,
      (x : PadicAlgCl p) =
        (∑ j : Fin f, ∑ r : Fin e,
          (∑ m ∈ Finset.range N, ((cSeq m j r : E) : PadicAlgCl p) * (πE : PadicAlgCl p) ^ m) *
            ((u j : F) : PadicAlgCl p) * (πF : PadicAlgCl p) ^ (r : ℕ)) +
        (πE : PadicAlgCl p) ^ N * ((remSeq N).1 : PadicAlgCl p) := by
    intro N
    induction N with
    | zero => simp [remSeq]
    | succ k ih =>
      rw [ih]
      have hsk := congr_arg (fun t : F => (t : PadicAlgCl p)) (hstep (remSeq k))
      simp only [IntermediateField.coe_add, IntermediateField.coe_mul,
        IntermediateField.coe_sum, IntermediateField.coe_pow] at hsk
      have hrem_succ : remSeq (k + 1) = (step (remSeq k)).2 := rfl
      rw [hsk, mul_add, ← add_assoc, ← hrem_succ]
      congr 1
      · simp_rw [Finset.sum_range_succ, add_mul, Finset.sum_add_distrib]
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        change (πE : PadicAlgCl p) ^ k *
          (((cSeq k j r : E) : PadicAlgCl p) * ((u j : F) : PadicAlgCl p) *
            (πF : PadicAlgCl p) ^ (r : ℕ)) = _
        ring
      · rw [pow_succ']
        change (πE : PadicAlgCl p) ^ k *
            ((πE : PadicAlgCl p) * ((remSeq (k + 1)).1 : PadicAlgCl p)) =
          (πE : PadicAlgCl p) * (πE : PadicAlgCl p) ^ k * ((remSeq (k + 1)).1 : PadicAlgCl p)
        ring
  have _ : CompleteSpace ↥E.toSubmodule := FiniteDimensional.complete ℚ_[p] ↥E.toSubmodule
  let termE : Fin f → Fin e → ℕ → ↥E.toSubmodule := fun j r m =>
    ⟨((cSeq m j r : E) : PadicAlgCl p) * (πE : PadicAlgCl p) ^ m,
      E.mul_mem (cSeq m j r).1.2 (pow_mem πE.2 m)⟩
  have hsummable : ∀ j r, Summable (termE j r) := by
    intro j r
    refine Summable.of_norm_bounded (g := fun m => ‖(πE : PadicAlgCl p)‖ ^ m)
      (summable_geometric_of_lt_one (norm_nonneg _) hπE_lt) fun m => ?_
    change ‖((cSeq m j r : E) : PadicAlgCl p) * (πE : PadicAlgCl p) ^ m‖ ≤ _
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) m) (cSeq m j r).2
  have htsum_norm : ∀ j r, ‖((∑' m, termE j r m : ↥E.toSubmodule) : PadicAlgCl p)‖ ≤ 1 := by
    intro j r
    have htend : Filter.Tendsto
        (fun N => ‖((∑ m ∈ Finset.range N, termE j r m : ↥E.toSubmodule) : PadicAlgCl p)‖)
        Filter.atTop
        (nhds ‖((∑' m, termE j r m : ↥E.toSubmodule) : PadicAlgCl p)‖) :=
      ((hsummable j r).hasSum.tendsto_sum_nat).norm
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun N => ?_)
    induction N with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, Submodule.coe_add]
      refine (PadicAlgCl.isNonarchimedean p _ _).trans (max_le ihk ?_)
      change ‖((cSeq k j r : E) : PadicAlgCl p) * (πE : PadicAlgCl p) ^ k‖ ≤ 1
      rw [norm_mul, norm_pow]
      exact mul_le_one₀ (cSeq k j r).2 (pow_nonneg (norm_nonneg _) k)
        (pow_le_one₀ (norm_nonneg _) hπE_lt.le)
  let c : Fin f → Fin e → OF p E := fun j r =>
    ⟨⟨((∑' m, termE j r m : ↥E.toSubmodule) : PadicAlgCl p), (∑' m, termE j r m).2⟩,
      htsum_norm j r⟩
  refine ⟨c, ?_⟩
  apply Subtype.ext
  have hlimit : Filter.Tendsto
      (fun N => (∑ j : Fin f, ∑ r : Fin e,
          (∑ m ∈ Finset.range N, ((cSeq m j r : E) : PadicAlgCl p) * (πE : PadicAlgCl p) ^ m) *
            ((u j : F) : PadicAlgCl p) * (πF : PadicAlgCl p) ^ (r : ℕ)) +
        (πE : PadicAlgCl p) ^ N * ((remSeq N).1 : PadicAlgCl p))
      Filter.atTop
      (nhds ((∑ j : Fin f, ∑ r : Fin e,
          (((c j r : E) : PadicAlgCl p)) * ((u j : F) : PadicAlgCl p) *
            (πF : PadicAlgCl p) ^ (r : ℕ)) + 0)) := by
    refine Filter.Tendsto.add ?_ ?_
    · refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun r _ => ?_
      have ht : Filter.Tendsto
          (fun N => ∑ m ∈ Finset.range N, ((cSeq m j r : E) : PadicAlgCl p) *
            (πE : PadicAlgCl p) ^ m)
          Filter.atTop (nhds ((c j r : E) : PadicAlgCl p)) := by
        have h1 := ((hsummable j r).hasSum.tendsto_sum_nat)
        have h2 := continuous_subtype_val.continuousAt.tendsto.comp h1
        simpa [Function.comp_def, termE, c] using h2
      exact (ht.mul_const _).mul_const _
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hπE_lt)
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) N) (remSeq N).2
  have hconst : Filter.Tendsto
      (fun N => (∑ j : Fin f, ∑ r : Fin e,
          (∑ m ∈ Finset.range N, ((cSeq m j r : E) : PadicAlgCl p) * (πE : PadicAlgCl p) ^ m) *
            ((u j : F) : PadicAlgCl p) * (πF : PadicAlgCl p) ^ (r : ℕ)) +
        (πE : PadicAlgCl p) ^ N * ((remSeq N).1 : PadicAlgCl p))
      Filter.atTop (nhds (x : PadicAlgCl p)) := by
    simp_rw [← hpartial]
    exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hconst hlimit
  rw [add_zero] at heq
  simpa [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_pow] using heq

/-- Fundamental identity `e(F/E) * f(F/E) = [F : E]` for finite extensions of `ℚ_[p]`. -/
private lemma ramIdx_mul_inertiaDeg_eq_relDeg
    {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥E] [FiniteDimensional ℚ_[p] ↥F] (hEF : E ≤ F) :
    (ramIdx p F / ramIdx p E) * inertiaDeg p hEF = relDeg p hEF := by
  classical
  have : Fact (E ≤ F) := ⟨hEF⟩
  have _ : FiniteDimensional (kF p E) (kF p F) := (kF_finiteDimensional_and_le p E F).1
  have _ : FiniteDimensional ↥E ↥F := Module.Finite.of_restrictScalars_finite ℚ_[p] ↥E ↥F
  refine le_antisymm (kF_finiteDimensional_and_le p E F).2 ?_
  set e := ramIdx p F / ramIdx p E
  set f := Module.finrank (kF p E) (kF p F)
  let B := Module.finBasis (kF p E) (kF p F)
  choose u hu using fun j : Fin f => kFMk_surjective p F (B j)
  have hu_span : ∀ z : kF p F, ∃ a : Fin f → kF p E,
      z = ∑ j : Fin f, kFMap p hEF (a j) * kFMk p F (u j) := by
    intro z
    refine ⟨fun j => B.repr z j, ?_⟩
    have := (B.sum_repr z).symm
    convert this using 2 with j
    rw [hu j]; rfl
  rcases exists_uniformizer p F with ⟨πF, hπF, hπF_val, _⟩
  rcases exists_uniformizer p E with ⟨πE, hπE, hπE_val, _⟩
  have hspan_top : Submodule.span ↥E
      (Set.range (fun ir : Fin f × Fin e => (u ir.1 : F) * πF ^ (ir.2 : ℕ))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hscale : ∃ m : ℕ, IntermediateField.inclusion hEF (πE ^ m) * x ∈ OF p F := by
      by_cases hx : x = 0
      · exact ⟨0, by simp [hx]⟩
      · let m : ℕ := (-valF p F x).toNat
        refine ⟨m, ?_⟩
        change ‖((IntermediateField.inclusion hEF (πE ^ m) * x : F) : PadicAlgCl p)‖ ≤ 1
        rw [norm_le_one_iff_valF p F]
        right
        have hπEF : IntermediateField.inclusion hEF (πE ^ m) ≠ 0 := by
          intro h0
          exact pow_ne_zero m hπE ((IntermediateField.inclusion hEF).injective (by simpa using h0))
        rw [valF_mul p F hπEF hx]
        have hval_m : valF p F (IntermediateField.inclusion hEF (πE ^ m)) =
            (e : ℤ) * (m : ℤ) := by
          have := valF_of_le p hEF (πE ^ m)
          rw [valF_pow p E hπE, hπE_val, mul_one] at this
          exact this
        have he_pos : 0 < e :=
          Nat.div_pos (Nat.le_of_dvd (ramIdx_pos p F) (ramIdx_dvd_of_le p hEF)) (ramIdx_pos p E)
        rw [hval_m]
        have hm_ge : -valF p F x ≤ (m : ℤ) := by omega
        nlinarith
    rcases hscale with ⟨m, hm⟩
    obtain ⟨c, hc⟩ := OF_span_basis p hEF u hu_span πF hπF hπF_val ⟨_, hm⟩
    have hx_eq : x = ∑ ir : Fin f × Fin e,
        ((c ir.1 ir.2 : E) / πE ^ m) • ((u ir.1 : F) * πF ^ (ir.2 : ℕ)) := by
      have hπEF : IntermediateField.inclusion hEF (πE ^ m) ≠ 0 := by
        intro h0
        exact pow_ne_zero m hπE ((IntermediateField.inclusion hEF).injective (by simpa using h0))
      apply mul_left_cancel₀ hπEF
      have hc' : IntermediateField.inclusion hEF (πE ^ m) * x =
          ∑ j : Fin f, ∑ r : Fin e,
            IntermediateField.inclusion hEF (c j r : E) * (u j : F) * πF ^ (r : ℕ) := hc
      rw [hc', Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      change IntermediateField.inclusion hEF (c j r : E) * (u j : F) * πF ^ (r : ℕ) =
        IntermediateField.inclusion hEF (πE ^ m) *
          (IntermediateField.inclusion hEF ((c j r : E) / πE ^ m) *
            ((u j : F) * πF ^ (r : ℕ)))
      rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ (pow_ne_zero m hπE)]
    rw [hx_eq]
    refine Submodule.sum_mem _ fun ir _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ir, rfl⟩)
  have hle := finrank_span_le_card (R := ↥E)
    (Set.range (fun ir : Fin f × Fin e => (u ir.1 : F) * πF ^ (ir.2 : ℕ)))
  rw [hspan_top, finrank_top] at hle
  have hcard_le :
      (Set.range (fun ir : Fin f × Fin e => (u ir.1 : F) * πF ^ (ir.2 : ℕ))).toFinset.card
      ≤ f * e := by
    calc (Set.range (fun ir : Fin f × Fin e => (u ir.1 : F) * πF ^ (ir.2 : ℕ))).toFinset.card
        ≤ Fintype.card (Fin f × Fin e) := by
          simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin f × Fin e)))
            (f := fun ir : Fin f × Fin e => (u ir.1 : F) * πF ^ (ir.2 : ℕ))
      _ = f * e := by simp
  have h1 : Module.finrank ↥E ↥F ≤ f * e :=
    le_trans hle (by simpa [Set.toFinset_card] using hcard_le)
  have hrel : relDeg p hEF = Module.finrank ↥E ↥F := rfl
  have hinert : inertiaDeg p hEF = f := rfl
  rw [hrel, hinert]
  linarith

/-- When `f(F/E) = 1` (totally ramified), every `x ∈ O_F` is a polynomial in `π_F` over `O_E`. -/
private lemma OF_eq_adjoin_pi_of_inertiaDeg_one
    {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥E] [FiniteDimensional ℚ_[p] ↥F] (hEF : E ≤ F)
    (hf1 : inertiaDeg p hEF = 1)
    (πF : F) (hπF : πF ≠ 0) (hπF_val : valF p F πF = 1) :
    ∀ x : OF p F, ∃ c : Fin (ramIdx p F / ramIdx p E) → OF p E,
      (x : F) = ∑ r : Fin (ramIdx p F / ramIdx p E),
        IntermediateField.inclusion hEF (c r : E) * πF ^ (r : ℕ) := by
  have : Fact (E ≤ F) := ⟨hEF⟩
  have _ : FiniteDimensional (kF p E) (kF p F) := (kF_finiteDimensional_and_le p E F).1
  have hsurj : Function.Surjective (kFMap p hEF) := by
    have hli : LinearIndependent (kF p E) (fun _ : Fin 1 => (1 : kF p F)) :=
      Fintype.linearIndependent_iff.mpr fun g hg i => by
        have h0 : g 0 • (1 : kF p F) = 0 := by simpa using hg
        have h1 : kFMap p hEF (g 0) = 0 := by
          simpa [Algebra.smul_def] using h0
        have hsub : i = 0 := Subsingleton.elim i 0
        rw [hsub]
        exact (kFMap p hEF).injective (h1.trans (map_zero _).symm)
    have hB : Submodule.span (kF p E) (Set.range (fun _ : Fin 1 => (1 : kF p F))) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Fintype.card_fin]
      exact hf1.symm
    intro z
    have hrange : Set.range (fun _ : Fin 1 => (1 : kF p F)) = {(1 : kF p F)} := by
      ext y; simp
    have hz : z ∈ Submodule.span (kF p E) ({(1 : kF p F)} : Set (kF p F)) := by
      rw [← hrange, hB]; trivial
    rcases Submodule.mem_span_singleton.mp hz with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have hsmul : a • (1 : kF p F) = kFMap p hEF a := by
      rw [Algebra.smul_def, mul_one]; rfl
    exact hsmul.symm.trans ha
  have hu_span : ∀ z : kF p F, ∃ a : Fin 1 → kF p E,
      z = ∑ j : Fin 1, kFMap p hEF (a j) * kFMk p F (1 : OF p F) := by
    intro z
    rcases hsurj z with ⟨a, rfl⟩
    exact ⟨fun _ => a, by simp⟩
  intro x
  obtain ⟨c, hc⟩ := OF_span_basis p hEF (fun _ : Fin 1 => (1 : OF p F)) hu_span πF hπF hπF_val x
  refine ⟨fun r => c 0 r, ?_⟩
  simpa using hc

end ValuationTheory


section RamificationAndHerbrand

variable (p : ℕ) [hp : Fact p.Prime]

private lemma fd_of_le {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥F] (hEF : E ≤ F) : FiniteDimensional ℚ_[p] ↥E :=
  Module.Finite.of_injective (IntermediateField.inclusion hEF).toLinearMap
    (IntermediateField.inclusion hEF).injective

/-- Induced ring automorphism of `O_F` from `σ : F ≃ₐ[ℚ_[p]] F`. -/
private noncomputable def OFAut (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (σ : F ≃ₐ[ℚ_[p]] F) : OF p F ≃+* OF p F where
  toFun x := ⟨σ x.1, by
    change ‖((σ x.1 : F) : PadicAlgCl p)‖ ≤ 1
    rw [norm_algEquiv_apply]; exact x.2⟩
  invFun x := ⟨σ.symm x.1, by
    change ‖((σ.symm x.1 : F) : PadicAlgCl p)‖ ≤ 1
    rw [norm_algEquiv_apply]; exact x.2⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (σ.apply_symm_apply x.1)
  map_mul' a b := Subtype.ext (map_mul σ a.1 b.1)
  map_add' a b := Subtype.ext (map_add σ a.1 b.1)

/-- Induced ring automorphism of the residue field `k_F` from `σ : F ≃ₐ[ℚ_[p]] F`. -/
private noncomputable def resAutF (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (σ : F ≃ₐ[ℚ_[p]] F) : kF p F ≃+* kF p F :=
  let toF : kF p F →+* kF p F :=
    (Ideal.Quotient.lift (mF p F) ((kFMk p F).comp (OFAut p F σ).toRingHom) fun x hx => by
      rw [RingHom.coe_comp, Function.comp_apply, kFMk_eq_zero_iff]
      change ‖((σ x.1 : F) : PadicAlgCl p)‖ < 1
      rw [norm_algEquiv_apply]; exact hx).comp (kFQuotEquiv p F).symm.toRingHom
  let invF : kF p F →+* kF p F :=
    (Ideal.Quotient.lift (mF p F) ((kFMk p F).comp (OFAut p F σ.symm).toRingHom) fun x hx => by
      rw [RingHom.coe_comp, Function.comp_apply, kFMk_eq_zero_iff]
      change ‖((σ.symm x.1 : F) : PadicAlgCl p)‖ < 1
      rw [norm_algEquiv_apply]; exact hx).comp (kFQuotEquiv p F).symm.toRingHom
  { toFun := toF
    invFun := invF
    left_inv := fun z => by
      rcases kFMk_surjective p F z with ⟨x, rfl⟩
      change kFMk p F (OFAut p F σ.symm (OFAut p F σ x)) = kFMk p F x
      congr 1; exact Subtype.ext (σ.symm_apply_apply x.1)
    right_inv := fun z => by
      rcases kFMk_surjective p F z with ⟨x, rfl⟩
      change kFMk p F (OFAut p F σ (OFAut p F σ.symm x)) = kFMk p F x
      congr 1; exact Subtype.ext (σ.apply_symm_apply x.1)
    map_mul' := toF.map_mul
    map_add' := toF.map_add }

private lemma resAutF_mk (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (σ : F ≃ₐ[ℚ_[p]] F) (x : OF p F) :
    resAutF p F σ (kFMk p F x) = kFMk p F (OFAut p F σ x) :=
  rfl

/-- `lowerRamSet p F u` is a normal subgroup of `F ≃ₐ[ℚ_[p]] F` for every `u`. -/
private def lowerRamGroup (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] (u : ℝ) : Subgroup (F ≃ₐ[ℚ_[p]] F) where
  carrier := lowerRamSet p F u
  one_mem' := by
    intro x _
    simp only [AlgEquiv.one_apply, sub_self, norm_zero]
    exact (Real.rpow_pos_of_pos (prime_pos_real p) _).le
  mul_mem' {σ τ} hσ hτ := by
    intro x hx
    have hτx : ‖((τ x : F) : PadicAlgCl p)‖ ≤ 1 := by
      rw [norm_algEquiv_apply]; exact hx
    have h1 := hσ (τ x) hτx
    have h2 := hτ x hx
    have hsplit : (((σ * τ) x : F) : PadicAlgCl p) - (x : PadicAlgCl p) =
        (((σ (τ x) : F) : PadicAlgCl p) - ((τ x : F) : PadicAlgCl p)) +
          (((τ x : F) : PadicAlgCl p) - (x : PadicAlgCl p)) := by
      change ((σ (τ x) : F) : PadicAlgCl p) - _ = _; ring
    rw [hsplit]
    exact (PadicAlgCl.isNonarchimedean p _ _).trans (max_le h1 h2)
  inv_mem' {σ} hσ := by
    intro x hx
    have hix : ‖((σ⁻¹ x : F) : PadicAlgCl p)‖ ≤ 1 := by
      rw [norm_algEquiv_apply]; exact hx
    have h1 := hσ (σ⁻¹ x) hix
    have h2 : (((σ (σ⁻¹ x) : F) : PadicAlgCl p) - ((σ⁻¹ x : F) : PadicAlgCl p)) =
        -(((σ⁻¹ x : F) : PadicAlgCl p) - (x : PadicAlgCl p)) := by
      have : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
      rw [this]; ring
    rw [h2, norm_neg] at h1
    exact h1

private lemma lowerRamGroup_normal (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] (u : ℝ) : (lowerRamGroup p F u).Normal := by
  constructor
  intro σ hσ ρ x hx
  have hrx : ‖((ρ⁻¹ x : F) : PadicAlgCl p)‖ ≤ 1 := by
    rw [norm_algEquiv_apply]; exact hx
  have h1 := hσ (ρ⁻¹ x) hrx
  have hdiff : ((ρ * σ * ρ⁻¹) x - x : F) = ρ (σ (ρ⁻¹ x) - ρ⁻¹ x) := by
    rw [map_sub]
    have : ρ (ρ⁻¹ x) = x := ρ.apply_symm_apply x
    rw [this]; rfl
  have hnorm : ‖(((ρ * σ * ρ⁻¹) x : F) : PadicAlgCl p) - (x : PadicAlgCl p)‖ =
      ‖((σ (ρ⁻¹ x) : F) : PadicAlgCl p) - ((ρ⁻¹ x : F) : PadicAlgCl p)‖ := by
    rw [← AddSubgroupClass.coe_sub, hdiff, norm_algEquiv_apply, AddSubgroupClass.coe_sub]
  rw [hnorm]
  exact h1

private lemma lowerRamSet_zero_iff_resAutF (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] (σ : F ≃ₐ[ℚ_[p]] F) :
    σ ∈ lowerRamSet p F 0 ↔ resAutF p F σ = RingEquiv.refl (kF p F) := by
  constructor
  · intro hσ
    ext z
    rcases kFMk_surjective p F z with ⟨x, rfl⟩
    rw [resAutF_mk, RingEquiv.refl_apply, ← sub_eq_zero, ← map_sub, kFMk_eq_zero_iff]
    change ‖((σ x.1 - x.1 : F) : PadicAlgCl p)‖ < 1
    rw [norm_lt_one_iff_valF p F]
    have h1 := hσ x.1 x.2
    rw [← AddSubgroupClass.coe_sub, norm_le_rpow_iff_valF p F] at h1
    rcases h1 with h0 | hle
    · left; exact h0
    · right
      have : (1 : ℝ) ≤ (valF p F (σ x.1 - x.1) : ℝ) := by linarith
      exact_mod_cast this
  · intro hres x hx
    let xO : OF p F := ⟨x, hx⟩
    have heq : resAutF p F σ (kFMk p F xO) = kFMk p F xO := by
      rw [hres, RingEquiv.refl_apply]
    rw [resAutF_mk, ← sub_eq_zero, ← map_sub, kFMk_eq_zero_iff] at heq
    have hlt : ‖((σ x - x : F) : PadicAlgCl p)‖ < 1 := heq
    rw [← AddSubgroupClass.coe_sub, norm_le_rpow_iff_valF p F]
    rcases (norm_lt_one_iff_valF p F _).mp hlt with h0 | h1
    · left; exact h0
    · right
      have : (1 : ℝ) ≤ (valF p F (σ x - x) : ℝ) := by exact_mod_cast h1
      linarith

private lemma lowerRamSet_neg_one (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] :
    lowerRamSet p F (-1) = Set.univ := by
  ext σ
  simp only [Set.mem_univ, iff_true]
  intro x hx
  have h0 : -((-1 : ℝ) + 1) / (ramIdx p F : ℝ) = 0 := by ring
  rw [h0, Real.rpow_zero]
  have hσx : ‖((σ x : F) : PadicAlgCl p)‖ ≤ 1 := by rw [norm_algEquiv_apply]; exact hx
  have hsub : ((σ x : F) : PadicAlgCl p) - (x : PadicAlgCl p) =
      ((σ x : F) : PadicAlgCl p) + -(x : PadicAlgCl p) := sub_eq_add_neg _ _
  rw [hsub]
  exact (PadicAlgCl.isNonarchimedean p _ _).trans (max_le hσx (by rwa [norm_neg]))

private lemma lowerRamSet_antitone (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] {u₁ u₂ : ℝ} (h : u₁ ≤ u₂) :
    lowerRamSet p F u₂ ⊆ lowerRamSet p F u₁ := by
  intro σ hσ x hx
  refine (hσ x hx).trans ?_
  refine (Real.rpow_le_rpow_left_iff (prime_one_lt_real p)).mpr ?_
  have he : (0 : ℝ) < (ramIdx p F : ℝ) := Nat.cast_pos.mpr (ramIdx_pos p F)
  rw [div_le_div_iff_of_pos_right he]
  linarith

private lemma lowerRamSet_eq_ceil (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] {u : ℝ} {k : ℕ}
    (hk1 : (k : ℝ) - 1 < u) (hk2 : u ≤ (k : ℝ)) :
    lowerRamSet p F u = lowerRamSet p F (k : ℝ) := by
  ext σ
  constructor
  · intro hσ x hx
    have h1 := hσ x hx
    rw [← AddSubgroupClass.coe_sub, norm_le_rpow_iff_valF p F] at h1 ⊢
    rcases h1 with h0 | hle
    · left; exact h0
    · right
      have hgt : ((k : ℤ) : ℝ) < (valF p F (σ x - x) : ℝ) := by push_cast; linarith
      have hgtZ : (k : ℤ) < valF p F (σ x - x) := (Int.cast_lt (R := ℝ)).mp hgt
      have hgeZ : (k : ℤ) + 1 ≤ valF p F (σ x - x) := by omega
      exact_mod_cast hgeZ
  · exact fun h => lowerRamSet_antitone p F hk2 h

/-- Subgroup of `Gal(F/ℚ_[p])` fixing `E ≤ F` pointwise. -/
private def relGalSubgroup {E F : IntermediateField ℚ_[p] (PadicAlgCl p)} (hEF : E ≤ F) :
    Subgroup (F ≃ₐ[ℚ_[p]] F) where
  carrier := {σ | ∀ x : E, σ (IntermediateField.inclusion hEF x) =
    IntermediateField.inclusion hEF x}
  one_mem' _ := rfl
  mul_mem' {σ τ} hσ hτ x := by change σ (τ _) = _; rw [hτ x, hσ x]
  inv_mem' {σ} hσ x := by
    have := congr_arg σ.symm (hσ x)
    rw [σ.symm_apply_apply] at this
    exact this.symm

private noncomputable def relGalEquiv {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [hEF : Fact (E ≤ F)] :
    relGalSubgroup p hEF.out ≃* (F ≃ₐ[↥E] F) where
  toFun σ :=
    { σ.1.toRingEquiv with
      commutes' := fun x => σ.2 x }
  invFun τ :=
    ⟨{ τ.toRingEquiv with
       commutes' := fun c => τ.commutes (algebraMap ℚ_[p] ↥E c) },
     fun x => τ.commutes x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma relGalSubgroup_card {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥E] [FiniteDimensional ℚ_[p] ↥F] [IsGalois ℚ_[p] ↥F]
    (hEF : E ≤ F) :
    Nat.card (relGalSubgroup p hEF) = relDeg p hEF := by
  have : Fact (E ≤ F) := ⟨hEF⟩
  have _ : FiniteDimensional ↥E ↥F := Module.Finite.of_restrictScalars_finite ℚ_[p] ↥E ↥F
  have _ : IsGalois ↥E ↥F := IsGalois.tower_top_of_isGalois ℚ_[p] ↥E ↥F
  rw [Nat.card_congr (relGalEquiv p).toEquiv, IsGalois.card_aut_eq_finrank]
  rfl

/-- Homomorphism `Gal(F/E) →* Gal(k_F / k_E)` induced by `resAutF`. -/
private noncomputable def resAutRelHom {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [hEF : Fact (E ≤ F)] :
    relGalSubgroup p hEF.out →* (kF p F ≃ₐ[kF p E] kF p F) where
  toFun σ :=
    { resAutF p F σ.1 with
      commutes' := fun a => by
        rcases kFMk_surjective p E a with ⟨x, rfl⟩
        change resAutF p F σ.1 (kFMap p hEF.out (kFMk p E x)) = kFMap p hEF.out (kFMk p E x)
        rw [kFMap_mk, resAutF_mk]
        congr 1
        exact Subtype.ext (σ.2 x.1) }
  map_one' := by
    ext z; rcases kFMk_surjective p F z with ⟨x, rfl⟩; rfl
  map_mul' σ τ := by
    ext z; rcases kFMk_surjective p F z with ⟨x, rfl⟩; rfl

/-- Surjectivity of `Gal(F/E) →* Gal(k_F / k_E)` for finite Galois `F / ℚ_[p]` and `E ≤ F`. -/
private lemma resAutRelHom_surjective {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥E] [FiniteDimensional ℚ_[p] ↥F] [IsGalois ℚ_[p] ↥F]
    [hEF : Fact (E ≤ F)] :
    Function.Surjective (resAutRelHom p (hEF := hEF)) := by
  have _ : FiniteDimensional ↥E ↥F := Module.Finite.of_restrictScalars_finite ℚ_[p] ↥E ↥F
  have _ : IsGalois ↥E ↥F := IsGalois.tower_top_of_isGalois ℚ_[p] ↥E ↥F
  have _ : Finite (kF p F) := kF_finite p F
  obtain ⟨αBar, hαBar⟩ := Field.exists_primitive_element_of_finite_top (kF p E) (kF p F)
  obtain ⟨α, hα⟩ := kFMk_surjective p F αBar
  set P : (↥E)[X] := minpoly ↥E (α : F)
  have hP_int : IsIntegral ↥E (α : F) := Algebra.IsIntegral.isIntegral _
  have hP_monic : P.Monic := minpoly.monic hP_int
  have hP_splits : (P.map (algebraMap ↥E ↥F)).Splits :=
    Normal.splits (inferInstance : Normal ↥E ↥F) (α : F)
  have hP_prod := hP_splits.eq_prod_roots_of_monic (hP_monic.map (algebraMap ↥E ↥F))
  have hroot_gal : ∀ r ∈ (P.map (algebraMap ↥E ↥F)).roots,
      ∃ σ : relGalSubgroup p hEF.out, σ.1 (α : F) = r := by
    intro r hr
    have hne : P.map (algebraMap ↥E ↥F) ≠ 0 := (hP_monic.map _).ne_zero
    have hev : Polynomial.aeval r P = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hne).mp hr
    obtain ⟨τ, hτ⟩ :=
      minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (α : F)) hev
    exact ⟨(relGalEquiv p).symm τ, hτ⟩
  have hroot_mem : ∀ r ∈ (P.map (algebraMap ↥E ↥F)).roots, r ∈ OF p F := by
    intro r hr
    obtain ⟨σ, hσ⟩ := hroot_gal r hr
    change ‖(r : PadicAlgCl p)‖ ≤ 1
    rw [← hσ, norm_algEquiv_apply]
    exact α.2
  let rootsOF : Multiset (OF p F) :=
    (P.map (algebraMap ↥E ↥F)).roots.pmap (fun r hr => (⟨r, hr⟩ : OF p F)) hroot_mem
  have hP_OF_eq :
      (rootsOF.map (fun r => Polynomial.X - Polynomial.C r)).prod.map (OF p F).subtype =
        P.map (algebraMap ↥E ↥F) := by
    rw [hP_prod, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    simp only [rootsOF, Multiset.map_pmap, Function.comp_def, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    exact Multiset.pmap_eq_map (p := (· ∈ OF p F))
      (f := fun a : F => Polynomial.X - Polynomial.C a) _ hroot_mem
  have hP_coeff_OF : ∀ j : ℕ, P.coeff j ∈ OF p E := by
    intro j
    have hj := congr_arg (fun q : F[X] => q.coeff j) hP_OF_eq
    rw [Polynomial.coeff_map, Polynomial.coeff_map] at hj
    change ‖((P.coeff j : E) : PadicAlgCl p)‖ ≤ 1
    have hcoe : ((P.coeff j : E) : PadicAlgCl p) =
        ((algebraMap ↥E ↥F (P.coeff j) : F) : PadicAlgCl p) := rfl
    rw [hcoe, ← hj]
    exact ((rootsOF.map (fun r => Polynomial.X - Polynomial.C r)).prod.coeff j).2
  let P_OF : (OF p E)[X] :=
    ∑ j ∈ P.support, Polynomial.monomial j (⟨P.coeff j, hP_coeff_OF j⟩ : OF p E)
  have hP_OF_map : P_OF.map (OFMap p hEF.out) =
      (rootsOF.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
    apply Polynomial.map_injective (OF p F).subtype Subtype.val_injective
    rw [hP_OF_eq, Polynomial.map_map]
    ext j
    simp only [P_OF, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Polynomial.coeff_map]
    by_cases hj : j ∈ P.support
    · rw [Finset.sum_eq_single j (fun i _ hi => if_neg hi) (fun h => False.elim (h hj)),
        if_pos rfl]
      rfl
    · rw [Finset.sum_eq_zero (fun i hi => if_neg (fun (h : i = j) => hj (h ▸ hi)))]
      rw [Polynomial.notMem_support_iff.mp hj, map_zero]
  let PBar : (kF p E)[X] := P_OF.map (kFMk p E)
  have hPBar_map : PBar.map (kFMap p hEF.out) =
      (rootsOF.map (fun r => Polynomial.X - Polynomial.C (kFMk p F r))).prod := by
    have hcomp : (kFMap p hEF.out).comp (kFMk p E) = (kFMk p F).comp (OFMap p hEF.out) := by
      ext x; rfl
    rw [show PBar = P_OF.map (kFMk p E) from rfl, Polynomial.map_map, hcomp, ← Polynomial.map_map,
      hP_OF_map, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r _ => ?_
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hPBar_αBar : Polynomial.aeval αBar PBar = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map,
      show algebraMap (kF p E) (kF p F) = kFMap p hEF.out from rfl, hPBar_map,
      Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
    have hα_root : (α : F) ∈ (P.map (algebraMap ↥E ↥F)).roots := by
      rw [Polynomial.mem_roots (hP_monic.map _).ne_zero, Polynomial.IsRoot.def,
        Polynomial.eval_map, ← Polynomial.aeval_def]
      exact minpoly.aeval ↥E (α : F)
    refine Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C (kFMk p F α), ?_, by simp [hα]⟩
    refine Multiset.mem_map.mpr ⟨α, ?_, rfl⟩
    exact Multiset.mem_pmap.mpr ⟨(α : F), hα_root, rfl⟩
  intro τ
  have hτ_root : Polynomial.aeval (τ αBar) PBar = 0 := by
    have h1 := Polynomial.aeval_algHom_apply τ.toAlgHom αBar PBar
    change Polynomial.aeval (τ.toAlgHom αBar) PBar = 0
    rw [h1, hPBar_αBar, map_zero]
  rw [Polynomial.aeval_def, ← Polynomial.eval_map,
    show algebraMap (kF p E) (kF p F) = kFMap p hEF.out from rfl, hPBar_map,
    Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hτ_root
  rcases Multiset.mem_map.mp hτ_root with ⟨q, hq, hq0⟩
  rcases Multiset.mem_map.mp hq with ⟨rOF, hrOF, rfl⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
  rcases Multiset.mem_pmap.mp hrOF with ⟨r, hr, hr_eq⟩
  obtain ⟨σ, hσ⟩ := hroot_gal r hr
  refine ⟨σ, ?_⟩
  have hagree : resAutRelHom p (hEF := hEF) σ αBar = τ αBar := by
    rw [← hα]
    change resAutF p F σ.1 (kFMk p F α) = τ (kFMk p F α)
    rw [resAutF_mk, hα, hq0]
    congr 1
    rw [← hr_eq]
    exact Subtype.ext hσ
  have hsub_top : Algebra.adjoin (kF p E) ({αBar} : Set (kF p F)) = ⊤ := by
    have h_alg : IsAlgebraic (kF p E) αBar := Algebra.IsAlgebraic.isAlgebraic αBar
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_alg, hαBar]
    rfl
  ext z
  have hz : z ∈ Algebra.adjoin (kF p E) ({αBar} : Set (kF p F)) := by rw [hsub_top]; trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · rintro y hy; rw [Set.mem_singleton_iff.mp hy]; exact hagree
  · intro c; rw [AlgEquiv.commutes, AlgEquiv.commutes]
  · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
  · intro x y _ _ hx hy; rw [map_mul, map_mul, hx, hy]

private lemma card_relInertia_eq {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥E] [FiniteDimensional ℚ_[p] ↥F] [IsGalois ℚ_[p] ↥F]
    (hEF : E ≤ F) :
    Nat.card ↥(relGalSubgroup p hEF ⊓ lowerRamGroup p F 0) = ramIdx p F / ramIdx p E := by
  have hFact : Fact (E ≤ F) := ⟨hEF⟩
  have _ : Finite (kF p F) := kF_finite p F
  have _ : FiniteDimensional (kF p E) (kF p F) := (kF_finiteDimensional_and_le p E F).1
  have hsurj : Function.Surjective (resAutRelHom p (hEF := hFact)) :=
    resAutRelHom_surjective p (hEF := hFact)
  have hker : (resAutRelHom p (hEF := hFact)).ker.map (relGalSubgroup p hEF).subtype =
      relGalSubgroup p hEF ⊓ lowerRamGroup p F 0 := by
    ext σ
    simp only [Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.mem_inf]
    constructor
    · rintro ⟨⟨τ, hτ⟩, hkerτ, rfl⟩
      refine ⟨hτ, ?_⟩
      change τ ∈ lowerRamSet p F 0
      rw [lowerRamSet_zero_iff_resAutF]
      ext z
      exact AlgEquiv.congr_fun hkerτ z
    · rintro ⟨h1, h2⟩
      refine ⟨⟨σ, h1⟩, ?_, rfl⟩
      ext z
      have hres := (lowerRamSet_zero_iff_resAutF p F σ).mp h2
      exact RingEquiv.congr_fun hres z
  have hcard_ker : Nat.card ↥(relGalSubgroup p hEF ⊓ lowerRamGroup p F 0) =
      Nat.card ↥(resAutRelHom p (hEF := hFact)).ker := by
    rw [← hker]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun x : ↥(resAutRelHom p (hEF := hFact)).ker =>
        (⟨x.1.1, Subgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩ :
          ↥((resAutRelHom p (hEF := hFact)).ker.map (relGalSubgroup p hEF).subtype)))
      ⟨fun a b h => by
        have h1 : a.1.1 = b.1.1 := by simpa using congr_arg Subtype.val h
        exact Subtype.ext (Subtype.ext h1),
       fun ⟨y, hy⟩ => by
         rcases Subgroup.mem_map.mp hy with ⟨x, hx, rfl⟩
         exact ⟨⟨x, hx⟩, rfl⟩⟩)).symm
  have hquot := Subgroup.card_eq_card_quotient_mul_card_subgroup (resAutRelHom p (hEF := hFact)).ker
  have hq_iso : Nat.card (relGalSubgroup p hEF ⧸ (resAutRelHom p (hEF := hFact)).ker) =
      Nat.card (kF p F ≃ₐ[kF p E] kF p F) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv
  have hgal_kF : Nat.card (kF p F ≃ₐ[kF p E] kF p F) = inertiaDeg p hEF := by
    rw [IsGalois.card_aut_eq_finrank]; rfl
  have hgal_F : Nat.card (relGalSubgroup p hEF) = relDeg p hEF := relGalSubgroup_card p hEF
  have hef := ramIdx_mul_inertiaDeg_eq_relDeg p hEF
  have hf_pos : 0 < inertiaDeg p hEF := Module.finrank_pos
  rw [hcard_ker]
  rw [hq_iso, hgal_kF, hgal_F] at hquot
  nlinarith

/-- Fixed field inside `PadicAlgCl p` of a subgroup `H ≤ Gal(F / ℚ_[p])`. -/
private noncomputable def fixedSubfield (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (H : Subgroup (F ≃ₐ[ℚ_[p]] F)) : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.map F.val (IntermediateField.fixedField H)

private lemma fixedSubfield_le (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (H : Subgroup (F ≃ₐ[ℚ_[p]] F)) : fixedSubfield p F H ≤ F := by
  intro x hx
  rcases hx with ⟨y, _, rfl⟩
  exact y.2

private lemma mem_fixedSubfield_iff (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (H : Subgroup (F ≃ₐ[ℚ_[p]] F)) (x : F) :
    (x : PadicAlgCl p) ∈ fixedSubfield p F H ↔ ∀ σ ∈ H, σ x = x := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    subst this
    exact fun σ hσ => hy ⟨σ, hσ⟩
  · intro h
    exact ⟨x, fun ⟨σ, hσ⟩ => h σ hσ, rfl⟩

private lemma relGalSubgroup_fixedSubfield (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] [IsGalois ℚ_[p] ↥F] (H : Subgroup (F ≃ₐ[ℚ_[p]] F)) :
    relGalSubgroup p (fixedSubfield_le p F H) = H := by
  have hfix : (IntermediateField.fixedField H).fixingSubgroup = H :=
    IntermediateField.fixingSubgroup_fixedField H
  ext σ
  have hmemH : σ ∈ H ↔ ∀ x : F, x ∈ IntermediateField.fixedField H → σ x = x := by
    conv_lhs => rw [← hfix]
    exact IntermediateField.mem_fixingSubgroup_iff _ _
  rw [hmemH]
  simp only [relGalSubgroup, Subgroup.mem_mk]
  constructor
  · intro h x hx
    exact h ⟨(x : PadicAlgCl p), ⟨x, hx, rfl⟩⟩
  · intro h x
    rcases x.2 with ⟨y, hy, hyx⟩
    have hxy : IntermediateField.inclusion (fixedSubfield_le p F H) x = y := Subtype.ext hyx.symm
    rw [hxy]
    exact h y hy

private lemma relDeg_fixedSubfield (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] [IsGalois ℚ_[p] ↥F] (H : Subgroup (F ≃ₐ[ℚ_[p]] F)) :
    relDeg p (fixedSubfield_le p F H) = Nat.card H := by
  have _ : FiniteDimensional ℚ_[p] ↥(fixedSubfield p F H) := fd_of_le p (fixedSubfield_le p F H)
  rw [← relGalSubgroup_card p (fixedSubfield_le p F H), relGalSubgroup_fixedSubfield]

private lemma isGalois_fixedSubfield_of_normal (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] [IsGalois ℚ_[p] ↥F] (H : Subgroup (F ≃ₐ[ℚ_[p]] F))
    [H.Normal] :
    IsGalois ℚ_[p] ↥(fixedSubfield p F H) := by
  have _ : IsGalois ℚ_[p] ↥(IntermediateField.fixedField H) :=
    IsGalois.of_fixedField_normal_subgroup H
  let e : ↥(IntermediateField.fixedField H) ≃ₐ[ℚ_[p]] ↥(fixedSubfield p F H) :=
    (IntermediateField.fixedField H).equivMap F.val
  exact IsGalois.of_algEquiv e

/-- Properties of `F0 = fixedSubfield p F (H ⊓ G_0)`: `E ≤ F0 ≤ F`, `ramIdx F0 = ramIdx E`,
and `inertiaDeg (F0 ≤ F) = 1`. -/
private lemma inertiaFixedField_spec {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥E] [FiniteDimensional ℚ_[p] ↥F] [IsGalois ℚ_[p] ↥F]
    (hEF : E ≤ F) :
    let H0 := relGalSubgroup p hEF ⊓ lowerRamGroup p F 0
    let F0 := fixedSubfield p F H0
    E ≤ F0 ∧ F0 ≤ F ∧ ramIdx p F0 = ramIdx p E ∧
      inertiaDeg p (fixedSubfield_le p F H0) = 1 := by
  intro H0 F0
  have hF0F : F0 ≤ F := fixedSubfield_le p F H0
  have _ : FiniteDimensional ℚ_[p] ↥F0 := fd_of_le p hF0F
  have hEF0 : E ≤ F0 := by
    intro x hx
    exact (mem_fixedSubfield_iff p F H0 ⟨x, hEF hx⟩).mpr fun σ hσ => hσ.1 ⟨x, hx⟩
  have hFact : Fact (F0 ≤ F) := ⟨hF0F⟩
  have _ : Finite (kF p F) := kF_finite p F
  have _ : FiniteDimensional (kF p F0) (kF p F) := (kF_finiteDimensional_and_le p F0 F).1
  have hsurj : Function.Surjective (resAutRelHom p (hEF := hFact)) :=
    resAutRelHom_surjective p (hEF := hFact)
  have htriv : ∀ τ : kF p F ≃ₐ[kF p F0] kF p F, τ = 1 := by
    intro τ
    rcases hsurj τ with ⟨σ, rfl⟩
    have hσH0 : σ.1 ∈ H0 := by
      rw [← relGalSubgroup_fixedSubfield p F H0]
      exact σ.2
    have hres1 := (lowerRamSet_zero_iff_resAutF p F σ.1).mp hσH0.2
    ext z
    exact RingEquiv.congr_fun hres1 z
  have hf1 : inertiaDeg p hF0F = 1 := by
    have hcard : Nat.card (kF p F ≃ₐ[kF p F0] kF p F) = 1 := by
      have _ : Unique (kF p F ≃ₐ[kF p F0] kF p F) := ⟨⟨1⟩, htriv⟩
      exact Nat.card_unique
    change Module.finrank (kF p F0) (kF p F) = 1
    rw [← IsGalois.card_aut_eq_finrank]
    exact hcard
  have hram_eq : ramIdx p F0 = ramIdx p E := by
    have hef := ramIdx_mul_inertiaDeg_eq_relDeg p hF0F
    rw [hf1, mul_one, relDeg_fixedSubfield, card_relInertia_eq p hEF] at hef
    have hd1 := ramIdx_dvd_of_le p hF0F
    have hd2 := ramIdx_dvd_of_le p hEF
    have h1 := Nat.mul_div_cancel' hd1
    have h2 := Nat.mul_div_cancel' hd2
    rw [hef] at h1
    have hq_pos : 0 < ramIdx p F / ramIdx p E :=
      Nat.div_pos (Nat.le_of_dvd (ramIdx_pos p F) hd2) (ramIdx_pos p E)
    have : ramIdx p F0 * (ramIdx p F / ramIdx p E) = ramIdx p E * (ramIdx p F / ramIdx p E) :=
      h1.trans h2.symm
    exact Nat.eq_of_mul_eq_mul_right hq_pos this
  exact ⟨hEF0, hF0F, hram_eq, hf1⟩

/-- Single-element characterization of `lowerRamSet` on the inertia group `G_0`. -/
private lemma inertia_norm_sub_le_uniformizer
    (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] [IsGalois ℚ_[p] ↥F]
    {πF : F} (hπF : πF ≠ 0) (hπF_val : valF p F πF = 1)
    {σ : F ≃ₐ[ℚ_[p]] F} (hσ : σ ∈ lowerRamSet p F 0) :
    (σ πF = πF → σ = 1) ∧
    ∀ x : F, ‖(x : PadicAlgCl p)‖ ≤ 1 →
      ‖((σ x : F) : PadicAlgCl p) - (x : PadicAlgCl p)‖ ≤
        ‖((σ πF : F) : PadicAlgCl p) - (πF : PadicAlgCl p)‖ := by
  have hspec := inertiaFixedField_spec p (E := ⊥) (F := F) bot_le
  set H0 := relGalSubgroup p (bot_le : (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) ≤ F) ⊓
    lowerRamGroup p F 0
  set Fnr := fixedSubfield p F H0
  have hFnrF : Fnr ≤ F := hspec.2.1
  have _ : FiniteDimensional ℚ_[p] ↥Fnr := fd_of_le p hFnrF
  have hf1 : inertiaDeg p hFnrF = 1 := hspec.2.2.2
  have hσ_mem_H0 : σ ∈ H0 := by
    refine ⟨?_, hσ⟩
    intro x
    rcases IntermediateField.mem_bot.mp x.2 with ⟨c, hc⟩
    have hxF : IntermediateField.inclusion bot_le x = algebraMap ℚ_[p] F c :=
      Subtype.ext hc.symm
    rw [hxF, σ.commutes]
  have hσ_fix_Fnr : ∀ a : Fnr, σ (IntermediateField.inclusion hFnrF a) =
      IntermediateField.inclusion hFnrF a := fun a =>
    (mem_fixedSubfield_iff p F H0 (IntermediateField.inclusion hFnrF a)).mp a.2 σ hσ_mem_H0
  have hbound : ∀ x : F, ‖(x : PadicAlgCl p)‖ ≤ 1 →
      ‖((σ x : F) : PadicAlgCl p) - (x : PadicAlgCl p)‖ ≤
        ‖((σ πF : F) : PadicAlgCl p) - (πF : PadicAlgCl p)‖ := by
    intro x hx
    obtain ⟨c, hc⟩ := OF_eq_adjoin_pi_of_inertiaDeg_one p hFnrF hf1 πF hπF hπF_val ⟨x, hx⟩
    have hdiff : σ x - x = ∑ r : Fin (ramIdx p F / ramIdx p Fnr),
        IntermediateField.inclusion hFnrF (c r : Fnr) * ((σ πF) ^ (r : ℕ) - πF ^ (r : ℕ)) := by
      have hc' : x = ∑ r : Fin (ramIdx p F / ramIdx p Fnr),
          IntermediateField.inclusion hFnrF (c r : Fnr) * πF ^ (r : ℕ) := hc
      conv_lhs => rw [hc']
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, map_pow, hσ_fix_Fnr (c r : Fnr), mul_sub]
    have hterm_le : ∀ r : Fin (ramIdx p F / ramIdx p Fnr),
        ‖((IntermediateField.inclusion hFnrF (c r : Fnr) *
            ((σ πF) ^ (r : ℕ) - πF ^ (r : ℕ)) : F) : PadicAlgCl p)‖ ≤
          ‖((σ πF : F) : PadicAlgCl p) - (πF : PadicAlgCl p)‖ := by
      intro r
      have hpow_fac : (σ πF) ^ (r : ℕ) - πF ^ (r : ℕ) =
          (σ πF - πF) *
            (∑ j ∈ Finset.range (r : ℕ), (σ πF) ^ j * πF ^ ((r : ℕ) - 1 - j)) := by
        rw [mul_comm, geom_sum₂_mul]
      rw [hpow_fac, IntermediateField.coe_mul, IntermediateField.coe_mul, norm_mul, norm_mul]
      have hπ_le : ‖(πF : PadicAlgCl p)‖ ≤ 1 := by
        rw [norm_le_one_iff_valF p F]; right; omega
      have hσπ_le : ‖((σ πF : F) : PadicAlgCl p)‖ ≤ 1 := by
        rw [norm_algEquiv_apply]; exact hπ_le
      have hgeom_le : ‖((∑ j ∈ Finset.range (r : ℕ),
          (σ πF) ^ j * πF ^ ((r : ℕ) - 1 - j) : F) : PadicAlgCl p)‖ ≤ 1 := by
        have hgen : ∀ S : Finset ℕ,
            (∀ j ∈ S, ‖(((σ πF) ^ j * πF ^ ((r : ℕ) - 1 - j) : F) : PadicAlgCl p)‖ ≤ 1) →
            ‖((∑ j ∈ S, (σ πF) ^ j * πF ^ ((r : ℕ) - 1 - j) : F) : PadicAlgCl p)‖ ≤ 1 := by
          intro S hS
          induction S using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, IntermediateField.coe_add]
            exact (PadicAlgCl.isNonarchimedean p _ _).trans
              (max_le (hS a (Finset.mem_insert_self a s))
                (ih fun j hj => hS j (Finset.mem_insert_of_mem hj)))
        refine hgen _ fun j _ => ?_
        rw [IntermediateField.coe_mul, IntermediateField.coe_pow, IntermediateField.coe_pow,
          norm_mul, norm_pow, norm_pow]
        exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hσπ_le) (pow_nonneg (norm_nonneg _) _)
          (pow_le_one₀ (norm_nonneg _) hπ_le)
      have hc_le : ‖((IntermediateField.inclusion hFnrF (c r : Fnr) : F) : PadicAlgCl p)‖ ≤ 1 :=
        (c r).2
      have hsub_eq : ‖((σ πF - πF : F) : PadicAlgCl p)‖ =
          ‖((σ πF : F) : PadicAlgCl p) - (πF : PadicAlgCl p)‖ := by
        rw [AddSubgroupClass.coe_sub]
      rw [hsub_eq]
      calc ‖((IntermediateField.inclusion hFnrF (c r : Fnr) : F) : PadicAlgCl p)‖ *
              (‖((σ πF : F) : PadicAlgCl p) - (πF : PadicAlgCl p)‖ *
                ‖((∑ j ∈ Finset.range (r : ℕ),
                  (σ πF) ^ j * πF ^ ((r : ℕ) - 1 - j) : F) : PadicAlgCl p)‖)
          ≤ 1 * (‖((σ πF : F) : PadicAlgCl p) - (πF : PadicAlgCl p)‖ * 1) := by
            refine mul_le_mul hc_le ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
            exact mul_le_mul_of_nonneg_left hgeom_le (norm_nonneg _)
        _ = ‖((σ πF : F) : PadicAlgCl p) - (πF : PadicAlgCl p)‖ := by ring
    rw [← AddSubgroupClass.coe_sub, hdiff]
    have hgen : ∀ S : Finset (Fin (ramIdx p F / ramIdx p Fnr)),
        ‖((∑ r ∈ S, IntermediateField.inclusion hFnrF (c r : Fnr) *
            ((σ πF) ^ (r : ℕ) - πF ^ (r : ℕ)) : F) : PadicAlgCl p)‖ ≤
          ‖((σ πF : F) : PadicAlgCl p) - (πF : PadicAlgCl p)‖ := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [norm_nonneg]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, IntermediateField.coe_add]
        exact (PadicAlgCl.isNonarchimedean p _ _).trans (max_le (hterm_le a) ih)
    exact hgen Finset.univ
  refine ⟨?_, hbound⟩
  intro hfix
  ext x
  by_cases hx : x = 0
  · simp [hx]
  · let m : ℕ := (-valF p F x).toNat
    have hmx_le : ‖((πF ^ m * x : F) : PadicAlgCl p)‖ ≤ 1 := by
      rw [norm_le_one_iff_valF p F]
      right
      rw [valF_mul p F (pow_ne_zero m hπF) hx, valF_pow p F hπF, hπF_val, mul_one]
      omega
    have h0 := hbound (πF ^ m * x) hmx_le
    rw [hfix, sub_self, norm_zero] at h0
    have hsub0 : ((σ (πF ^ m * x) : F) : PadicAlgCl p) -
        ((πF ^ m * x : F) : PadicAlgCl p) = 0 := norm_le_zero_iff.mp h0
    have heq : σ (πF ^ m * x) = πF ^ m * x := Subtype.ext (sub_eq_zero.mp hsub0)
    rw [map_mul, map_pow, hfix] at heq
    exact congr_arg Subtype.val (mul_left_cancel₀ (pow_ne_zero m hπF) heq)

private lemma mem_lowerRamSet_iff_valF_uniformizer
    (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] [IsGalois ℚ_[p] ↥F]
    {πF : F} (hπF : πF ≠ 0) (hπF_val : valF p F πF = 1)
    {σ : F ≃ₐ[ℚ_[p]] F} (hσ0 : σ ∈ lowerRamSet p F 0) (u : ℝ) :
    σ ∈ lowerRamSet p F u ↔
      σ = 1 ∨ u + 1 ≤ (valF p F (σ πF - πF) : ℝ) := by
  have hchar := inertia_norm_sub_le_uniformizer p F hπF hπF_val hσ0
  constructor
  · intro hσu
    have hπ_le : ‖(πF : PadicAlgCl p)‖ ≤ 1 := by
      rw [norm_le_one_iff_valF p F]; right; omega
    have h1 := hσu πF hπ_le
    rw [← AddSubgroupClass.coe_sub, norm_le_rpow_iff_valF p F] at h1
    rcases h1 with h0 | hle
    · left; exact hchar.1 (sub_eq_zero.mp h0)
    · right; exact hle
  · intro h x hx
    rcases h with rfl | hle
    · simp only [AlgEquiv.one_apply, sub_self, norm_zero]
      exact (Real.rpow_pos_of_pos (prime_pos_real p) _).le
    · refine (hchar.2 x hx).trans ?_
      rw [← AddSubgroupClass.coe_sub, norm_le_rpow_iff_valF p F]
      right; exact hle

/-- Unified piecewise-linear positive-slope function for `herbrandPhi` and `relPhi`. -/
private noncomputable def plFun (c : ℕ → ℝ) (u : ℝ) : ℝ :=
  if u ≤ 0 then u
  else (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) + (u - (⌊u⌋₊ : ℝ)) * c (⌊u⌋₊ + 1)

private lemma plFun_props (c : ℕ → ℝ) {cmin : ℝ} (hcmin : 0 < cmin)
    (hc : ∀ k, cmin ≤ c k) :
    (∀ m : ℕ, plFun c (m : ℝ) = ∑ k ∈ Finset.Icc 1 m, c k) ∧
    (∀ (m : ℕ) (u : ℝ), (m : ℝ) ≤ u → u ≤ (m + 1 : ℕ) →
      plFun c u = plFun c (m : ℝ) + (u - (m : ℝ)) * c (m + 1)) ∧
    Continuous (plFun c) ∧
    StrictMonoOn (plFun c) (Set.Ici (-1 : ℝ)) ∧
    (∀ v : ℝ, -1 ≤ v → ∃ u : ℝ, -1 ≤ u ∧ plFun c u = v) := by
  have hc_pos : ∀ k, 0 < c k := fun k => lt_of_lt_of_le hcmin (hc k)
  have hnonneg : ∀ u : ℝ, 0 ≤ u →
      plFun c u = (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) + (u - (⌊u⌋₊ : ℝ)) * c (⌊u⌋₊ + 1) := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; simp [plFun]
    · simp [plFun, not_le.mpr (lt_of_le_of_ne hu (Ne.symm hu0))]
  have hnat : ∀ m : ℕ, plFun c (m : ℝ) = ∑ k ∈ Finset.Icc 1 m, c k := fun m => by
    rw [hnonneg (m : ℝ) (Nat.cast_nonneg m), Nat.floor_natCast, sub_self, zero_mul, add_zero]
  have hunit : ∀ (m : ℕ) (u : ℝ), (m : ℝ) ≤ u → u ≤ (m + 1 : ℕ) →
      plFun c u = plFun c (m : ℝ) + (u - (m : ℝ)) * c (m + 1) := by
    intro m u hm1 hm2
    rcases eq_or_lt_of_le hm2 with rfl | hlt
    · rw [hnat (m + 1), hnat m]
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]; push_cast; ring
    · have hfl : ⌊u⌋₊ = m :=
        (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) hm1)).mpr ⟨hm1, by exact_mod_cast hlt⟩
      rw [hnonneg u (le_trans (Nat.cast_nonneg m) hm1), hfl, hnat m]
  have hcont : Continuous (plFun c) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x < 0
    · refine ContinuousAt.congr continuousAt_id ?_
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [plFun, (Set.mem_Iio.mp hy).le]
    · push Not at hx
      by_cases hx0 : x = 0
      · subst hx0
        refine Metric.continuousAt_iff.mpr fun ε hε => ?_
        let M := max 1 (c 1) + 1
        have hM : 0 < M := by linarith [le_max_left 1 (c 1)]
        let δ := min 1 (ε / M)
        refine ⟨δ, lt_min zero_lt_one (div_pos hε hM), fun y hy => ?_⟩
        rw [Real.dist_eq, sub_zero] at hy
        rw [Real.dist_eq, show plFun c 0 = 0 by simp [plFun], sub_zero]
        by_cases hy0 : y ≤ 0
        · simp only [plFun, if_pos hy0]
          have h1 : δ ≤ ε := le_trans (min_le_right _ _)
            (by rw [div_le_iff₀ hM]; nlinarith [le_max_left 1 (c 1)])
          linarith
        · push Not at hy0
          have hy1 : y ≤ (0 + 1 : ℕ) := by
            have := lt_of_lt_of_le hy (min_le_left _ _)
            rw [abs_of_pos hy0] at this; push_cast; linarith
          rw [hunit 0 y (by simpa using hy0.le) hy1, hnat 0]
          simp only [Finset.Icc_eq_empty (by norm_num : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty,
            Nat.cast_zero, zero_add, sub_zero, abs_of_pos (mul_pos hy0 (hc_pos 1))]
          have hy_lt : y < ε / M := by
            rw [abs_of_pos hy0] at hy; exact lt_of_lt_of_le hy (min_le_right _ _)
          refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hy_lt (hc_pos 1)) ?_
          rw [div_mul_eq_mul_div, div_le_iff₀ hM]; nlinarith [le_max_right 1 (c 1)]
      · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        set m := ⌊x⌋₊
        by_cases hxm : x = (m : ℝ)
        · have hm_pos : 1 ≤ m := by
            have : (0 : ℝ) < (m : ℝ) := by rwa [← hxm]
            exact_mod_cast this
          set m0 := m - 1
          have hm0 : m0 + 1 = m := Nat.sub_add_cancel hm_pos
          refine Metric.continuousAt_iff.mpr fun ε hε => ?_
          let M := max (c m) (c (m + 1)) + 1
          have hM : 0 < M := by linarith [le_max_left (c m) (c (m + 1)), hc_pos m]
          let δ := min (1 / 2 : ℝ) (ε / M)
          refine ⟨δ, lt_min (by norm_num) (div_pos hε hM), fun y hy => ?_⟩
          rw [Real.dist_eq] at hy ⊢
          have hy_abs : |y - (m : ℝ)| < δ := by rwa [← hxm]
          have hy_sub : |y - (m : ℝ)| < ε / M := lt_of_lt_of_le hy_abs (min_le_right _ _)
          have hy_half : |y - (m : ℝ)| < 1 / 2 := lt_of_lt_of_le hy_abs (min_le_left _ _)
          rw [hxm]
          by_cases hym : (m : ℝ) ≤ y
          · have hy_hi : y ≤ (m + 1 : ℕ) := by
              rw [abs_of_nonneg (sub_nonneg.mpr hym)] at hy_half; push_cast; linarith
            rw [hunit m y hym hy_hi, add_sub_cancel_left, abs_mul, abs_of_pos (hc_pos (m + 1))]
            refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hy_sub (hc_pos (m + 1))) ?_
            rw [div_mul_eq_mul_div, div_le_iff₀ hM]; nlinarith [le_max_right (c m) (c (m + 1))]
          · push Not at hym
            have hy_lo : (m0 : ℝ) ≤ y := by
              rw [abs_of_neg (sub_neg.mpr hym)] at hy_half
              have : (m : ℝ) = (m0 : ℝ) + 1 := by exact_mod_cast hm0.symm
              linarith
            rw [hunit m0 y hy_lo (by rw [hm0]; exact hym.le),
              hunit m0 (m : ℝ) (by exact_mod_cast (by omega : m0 ≤ m)) (by rw [hm0])]
            have hdiff : plFun c (m0 : ℝ) + (y - (m0 : ℝ)) * c (m0 + 1) -
                (plFun c (m0 : ℝ) + ((m : ℝ) - (m0 : ℝ)) * c (m0 + 1)) =
                (y - (m : ℝ)) * c m := by rw [hm0]; ring
            rw [hdiff, abs_mul, abs_of_pos (hc_pos m)]
            refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hy_sub (hc_pos m)) ?_
            rw [div_mul_eq_mul_div, div_le_iff₀ hM]; nlinarith [le_max_left (c m) (c (m + 1))]
        · have hlo : (m : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx_pos.le) (Ne.symm hxm)
          have hhi : x < (m + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one x
          have hca : ContinuousAt (fun y : ℝ => plFun c (m : ℝ) + (y - (m : ℝ)) * c (m + 1)) x :=
            continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul continuousAt_const)
          refine hca.congr ?_
          filter_upwards [Ioo_mem_nhds hlo hhi] with y hy
          exact (hunit m y hy.1.le hy.2.le).symm
  have hmono_nat : StrictMono (fun m : ℕ => plFun c (m : ℝ)) := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    rw [hunit m (m + 1 : ℕ) (by exact_mod_cast Nat.le_succ m) le_rfl]
    push_cast; linarith [hc_pos (m + 1)]
  have hmono_nonneg : StrictMonoOn (plFun c) (Set.Ici (0 : ℝ)) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := Set.mem_Ici.mp ha
    have hb0 : 0 ≤ b := Set.mem_Ici.mp hb
    set ma := ⌊a⌋₊
    set mb := ⌊b⌋₊
    rcases eq_or_lt_of_le (Nat.floor_mono hab.le) with heq | hlt
    · have hma_eq : ma = mb := heq
      rw [hunit ma a (Nat.floor_le ha0) (by exact_mod_cast (Nat.lt_floor_add_one a).le),
        hunit ma b (by rw [hma_eq]; exact Nat.floor_le hb0)
          (by rw [hma_eq]; exact_mod_cast (Nat.lt_floor_add_one b).le)]
      nlinarith [hc_pos (ma + 1)]
    · have ha_lt : plFun c a < plFun c ((ma + 1 : ℕ) : ℝ) := by
        rw [hunit ma a (Nat.floor_le ha0) (by exact_mod_cast (Nat.lt_floor_add_one a).le),
          hunit ma (ma + 1 : ℕ) (by exact_mod_cast Nat.le_succ ma) le_rfl]
        have : a < (ma + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one a
        nlinarith [hc_pos (ma + 1)]
      have hmid : plFun c ((ma + 1 : ℕ) : ℝ) ≤ plFun c (mb : ℝ) :=
        hmono_nat.monotone (by omega)
      have hb_le : plFun c (mb : ℝ) ≤ plFun c b := by
        rw [hunit mb b (Nat.floor_le hb0) (by exact_mod_cast (Nat.lt_floor_add_one b).le)]
        nlinarith [hc_pos (mb + 1), Nat.floor_le hb0]
      linarith
  have hmono : StrictMonoOn (plFun c) (Set.Ici (-1 : ℝ)) := by
    intro a _ b _ hab
    by_cases hb : b ≤ 0
    · simp [plFun, le_trans hab.le hb, hb, hab]
    · push Not at hb
      by_cases ha : a ≤ 0
      · have h0 : plFun c 0 < plFun c b :=
          hmono_nonneg (le_refl (0 : ℝ)) hb.le hb
        have ha_eq : plFun c a = a := by simp [plFun, ha]
        have h0_eq : plFun c 0 = 0 := by simp [plFun]
        linarith
      · push Not at ha
        exact hmono_nonneg ha.le hb.le hab
  have hsurj : ∀ v : ℝ, -1 ≤ v → ∃ u : ℝ, -1 ≤ u ∧ plFun c u = v := by
    intro v hv
    by_cases hv0 : v ≤ 0
    · exact ⟨v, hv, by simp [plFun, hv0]⟩
    · push Not at hv0
      let N : ℕ := ⌈v / cmin⌉₊
      have hphiN : v ≤ plFun c (N : ℝ) := by
        rw [hnat N]
        have hsum_ge : ∑ _k ∈ Finset.Icc 1 N, cmin ≤ ∑ k ∈ Finset.Icc 1 N, c k :=
          Finset.sum_le_sum fun k _ => hc k
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum_ge
        refine le_trans ?_ hsum_ge
        have hceil : v / cmin ≤ (N : ℝ) := Nat.le_ceil _
        rwa [div_le_iff₀ hcmin] at hceil
      have h0_eq : plFun c 0 = 0 := by simp [plFun]
      rcases intermediate_value_Icc (Nat.cast_nonneg N) hcont.continuousOn
        ⟨by linarith, hphiN⟩ with ⟨u, hu, huv⟩
      exact ⟨u, by linarith [hu.1], huv⟩
  exact ⟨hnat, hunit, hcont, hmono, hsurj⟩

private lemma herbrandPhi_eq_plFun (F : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    herbrandPhi p F = plFun (fun k =>
      ((lowerRamSet p F (k : ℝ)).ncard : ℝ) / ((lowerRamSet p F 0).ncard : ℝ)) := by
  ext u
  unfold herbrandPhi plFun
  by_cases hu : u ≤ 0
  · simp [hu]
  · simp only [if_neg hu, add_div, Finset.sum_div, mul_div_assoc]

private lemma herbrandPhi_spec (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] :
    Continuous (herbrandPhi p F) ∧
    StrictMonoOn (herbrandPhi p F) (Set.Ici (-1 : ℝ)) ∧
    ∀ v : ℝ, -1 ≤ v → ∃ u : ℝ, -1 ≤ u ∧ herbrandPhi p F u = v := by
  rw [herbrandPhi_eq_plFun]
  have hG0_pos : (0 : ℝ) < ((lowerRamSet p F 0).ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨1, (lowerRamGroup p F 0).one_mem⟩)
  have hprops := plFun_props
    (fun k => ((lowerRamSet p F (k : ℝ)).ncard : ℝ) / ((lowerRamSet p F 0).ncard : ℝ))
    (div_pos zero_lt_one hG0_pos) fun k => by
      refine div_le_div_of_nonneg_right ?_ hG0_pos.le
      have h1 : 1 ≤ (lowerRamSet p F (k : ℝ)).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨1, (lowerRamGroup p F (k : ℝ)).one_mem⟩
      exact_mod_cast h1
  exact ⟨hprops.2.2.1, hprops.2.2.2.1, hprops.2.2.2.2⟩

/-- Restriction of `F ≃ₐ[ℚ_[p]] F` to a normal subfield `E ≤ F`. -/
private noncomputable def resGalHom {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [IsGalois ℚ_[p] ↥E] (hEF : E ≤ F) : (F ≃ₐ[ℚ_[p]] F) →* (E ≃ₐ[ℚ_[p]] E) :=
  have : Fact (E ≤ F) := ⟨hEF⟩
  AlgEquiv.restrictNormalHom ↥E

private lemma resGalHom_apply {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [IsGalois ℚ_[p] ↥E] (hEF : E ≤ F) (σ : F ≃ₐ[ℚ_[p]] F) (x : E) :
    ((resGalHom p hEF σ x : E) : PadicAlgCl p) =
      ((σ (IntermediateField.inclusion hEF x) : F) : PadicAlgCl p) := by
  have : Fact (E ≤ F) := ⟨hEF⟩
  exact congr_arg Subtype.val (AlgEquiv.restrictNormal_commutes σ ↥E x)

private lemma resGalHom_ker {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [IsGalois ℚ_[p] ↥E] (hEF : E ≤ F) :
    (resGalHom p hEF).ker = relGalSubgroup p hEF := by
  ext σ
  simp only [MonoidHom.mem_ker, relGalSubgroup, Subgroup.mem_mk]
  constructor
  · intro h x
    apply Subtype.ext
    rw [← resGalHom_apply p hEF σ x, h]
    rfl
  · intro h
    ext x
    rw [resGalHom_apply p hEF σ x, h x]
    rfl

private lemma resGalHom_eq_one_of_mem {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [IsGalois ℚ_[p] ↥E] (hEF : E ≤ F) {h : F ≃ₐ[ℚ_[p]] F} (hh : h ∈ relGalSubgroup p hEF) :
    resGalHom p hEF h = 1 := by
  rw [← MonoidHom.mem_ker, resGalHom_ker]; exact hh

private lemma resGalHom_surjective {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [IsGalois ℚ_[p] ↥E] [IsGalois ℚ_[p] ↥F] (hEF : E ≤ F) :
    Function.Surjective (resGalHom p hEF) := by
  have : Fact (E ≤ F) := ⟨hEF⟩
  exact AlgEquiv.restrictNormalHom_surjective ↥F

/-- Step A of Herbrand: `resGalHom` maps `G_0(F)` surjectively onto `G_0(E)`. -/
private lemma resGalHom_image_lowerRamSet_zero {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥E] [FiniteDimensional ℚ_[p] ↥F]
    [IsGalois ℚ_[p] ↥E] [IsGalois ℚ_[p] ↥F] (hEF : E ≤ F) :
    resGalHom p hEF '' lowerRamSet p F 0 = lowerRamSet p E 0 := by
  ext τ
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [lowerRamSet_zero_iff_resAutF] at hσ ⊢
    ext z
    rcases kFMk_surjective p E z with ⟨x, rfl⟩
    apply (kFMap p hEF).injective
    rw [RingEquiv.refl_apply, resAutF_mk, kFMap_mk, kFMap_mk]
    have h1 : resAutF p F σ (kFMk p F (OFMap p hEF x)) = kFMk p F (OFMap p hEF x) := by
      rw [hσ, RingEquiv.refl_apply]
    rw [resAutF_mk] at h1
    have h2 : OFMap p hEF (OFAut p E (resGalHom p hEF σ) x) = OFAut p F σ (OFMap p hEF x) := by
      apply Subtype.ext; apply Subtype.ext
      exact resGalHom_apply p hEF σ x.1
    rw [h2, h1]
  · intro hτ
    rcases resGalHom_surjective p hEF τ with ⟨σ0, hσ0⟩
    have hFact : Fact (E ≤ F) := ⟨hEF⟩
    let τBar : kF p F ≃ₐ[kF p E] kF p F :=
      { resAutF p F σ0 with
        commutes' := fun a => by
          rcases kFMk_surjective p E a with ⟨x, rfl⟩
          change resAutF p F σ0 (kFMap p hEF (kFMk p E x)) = kFMap p hEF (kFMk p E x)
          rw [kFMap_mk, resAutF_mk]
          have h1 : OFAut p F σ0 (OFMap p hEF x) = OFMap p hEF (OFAut p E τ x) := by
            apply Subtype.ext; apply Subtype.ext
            change ((σ0 (IntermediateField.inclusion hEF x.1) : F) : PadicAlgCl p) =
              ((τ x.1 : E) : PadicAlgCl p)
            rw [← hσ0, resGalHom_apply p hEF σ0 x.1]
          rw [h1, ← kFMap_mk, ← resAutF_mk]
          have hres := (lowerRamSet_zero_iff_resAutF p E τ).mp hτ
          rw [hres, RingEquiv.refl_apply, kFMap_mk] }
    rcases resAutRelHom_surjective p (hEF := hFact) τBar with ⟨h, hh⟩
    refine ⟨h.1⁻¹ * σ0, ?_, ?_⟩
    · rw [lowerRamSet_zero_iff_resAutF]
      ext z
      rcases kFMk_surjective p F z with ⟨x, rfl⟩
      have hagree : resAutF p F h.1 (kFMk p F (OFAut p F (h.1⁻¹ * σ0) x)) =
          resAutF p F σ0 (kFMk p F x) := by
        rw [resAutF_mk, resAutF_mk]
        congr 1; apply Subtype.ext
        change h.1 (h.1⁻¹ (σ0 x.1)) = σ0 x.1
        exact h.1.apply_symm_apply _
      have hhh : resAutF p F h.1 (kFMk p F x) = resAutF p F σ0 (kFMk p F x) :=
        AlgEquiv.congr_fun hh (kFMk p F x)
      rw [resAutF_mk, RingEquiv.refl_apply]
      apply (resAutF p F h.1).injective
      exact hagree.trans hhh.symm
    · rw [map_mul, map_inv, resGalHom_eq_one_of_mem p hEF h.2, inv_one, one_mul, hσ0]

private lemma finset_card_eq_nat_card_subgroup {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (S : Finset G) (hS : ∀ g, g ∈ S ↔ g ∈ H) :
    S.card = Nat.card ↥H := by
  have _ : Fintype ↥H := Fintype.ofFinite ↥H
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact Finset.card_bij (fun g hg => (⟨g, (hS g).mp hg⟩ : ↥H))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ heq => congr_arg Subtype.val heq)
    (fun ⟨g, hg⟩ _ => ⟨g, (hS g).mpr hg, rfl⟩)

/-- Cardinality of `Gal(F/E) ∩ G_u(F)` as a natural number. -/
private noncomputable def relRamCard {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥F] (hEF : E ≤ F) (u : ℝ) : ℕ :=
  ((relGalSubgroup p hEF ⊓ lowerRamGroup p F u : Subgroup (F ≃ₐ[ℚ_[p]] F)) :
    Set (F ≃ₐ[ℚ_[p]] F)).ncard

/-- Step B of Herbrand (Serre Ch. IV §1 Prop. 3). -/
private lemma herbrand_val_sum {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥E] [FiniteDimensional ℚ_[p] ↥F]
    [IsGalois ℚ_[p] ↥E] [IsGalois ℚ_[p] ↥F] (hEF : E ≤ F)
    {πE : E} (hπE : πE ≠ 0) (hπE_val : valF p E πE = 1)
    {πF : F} (hπF : πF ≠ 0) (hπF_val : valF p F πF = 1)
    {σ : F ≃ₐ[ℚ_[p]] F} (hσ0 : σ ∈ lowerRamSet p F 0) (hres_ne : resGalHom p hEF σ ≠ 1) :
    ((ramIdx p F / ramIdx p E : ℕ) : ℤ) * valF p E (resGalHom p hEF σ πE - πE) =
      ∑ h ∈ (Set.toFinite ((relGalSubgroup p hEF ⊓ lowerRamGroup p F 0 : Subgroup _) :
        Set (F ≃ₐ[ℚ_[p]] F))).toFinset,
        valF p F ((σ * h) πF - πF) := by
  classical
  set H0 := relGalSubgroup p hEF ⊓ lowerRamGroup p F 0
  set H0_fin : Finset (F ≃ₐ[ℚ_[p]] F) := (Set.toFinite (H0 : Set (F ≃ₐ[ℚ_[p]] F))).toFinset
  have hmem_H0 : ∀ h, h ∈ H0_fin ↔ h ∈ H0 := fun h => Set.Finite.mem_toFinset _
  set F0 := fixedSubfield p F H0
  have hspec := inertiaFixedField_spec p hEF
  have hEF0 : E ≤ F0 := hspec.1
  have hF0F : F0 ≤ F := hspec.2.1
  have hramF0 : ramIdx p F0 = ramIdx p E := hspec.2.2.1
  have _ : FiniteDimensional ℚ_[p] ↥F0 := fd_of_le p hF0F
  have _ : H0.Normal := by
    have _ : (relGalSubgroup p hEF).Normal := by rw [← resGalHom_ker p hEF]; infer_instance
    have _ : (lowerRamGroup p F 0).Normal := lowerRamGroup_normal p F 0
    exact Subgroup.normal_inf_normal _ _
  have _ : IsGalois ℚ_[p] ↥F0 := isGalois_fixedSubfield_of_normal p F H0
  set e := ramIdx p F / ramIdx p E
  have he_card : H0_fin.card = e :=
    (finset_card_eq_nat_card_subgroup H0 H0_fin hmem_H0).trans (card_relInertia_eq p hEF)
  have he_pos : 0 < e :=
    Nat.div_pos (Nat.le_of_dvd (ramIdx_pos p F) (ramIdx_dvd_of_le p hEF)) (ramIdx_pos p E)
  let P : F[X] := ∏ h ∈ H0_fin, (Polynomial.X - Polynomial.C (h πF))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = e := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp [he_card]
  have hP_eval_πF : P.eval πF = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero ((hmem_H0 1).mpr H0.one_mem) (by simp)
  have hP_fixed : ∀ h' ∈ H0, P.map h'.toRingHom = P := by
    intro h' hh'
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_bij (fun h _ => h' * h)
      (fun h hh => (hmem_H0 _).mpr (H0.mul_mem hh' ((hmem_H0 h).mp hh)))
      (fun _ _ _ _ heq => mul_left_cancel heq)
      (fun h hh => ⟨h'⁻¹ * h, (hmem_H0 _).mpr (H0.mul_mem (H0.inv_mem hh') ((hmem_H0 h).mp hh)),
        mul_inv_cancel_left h' h⟩)
      (fun _ _ => rfl)
  have hP_coeff_F0 : ∀ j : ℕ, (P.coeff j : PadicAlgCl p) ∈ F0 := by
    intro j
    rw [mem_fixedSubfield_iff p F H0]
    intro h hh
    have := congr_arg (fun q : F[X] => q.coeff j) (hP_fixed h hh)
    rwa [Polynomial.coeff_map] at this
  have hπF_le : ‖(πF : PadicAlgCl p)‖ ≤ 1 := by
    rw [norm_le_one_iff_valF p F]; right; omega
  have hP_coeff_le : ∀ j : ℕ, ‖(P.coeff j : PadicAlgCl p)‖ ≤ 1 := by
    let P_OF : (OF p F)[X] :=
      ∏ h ∈ H0_fin, (Polynomial.X - Polynomial.C (OFAut p F h ⟨πF, hπF_le⟩))
    have hmap : P_OF.map (OF p F).subtype = P := by
      simp only [P_OF, P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C]
      rfl
    intro j
    have := congr_arg (fun q : F[X] => q.coeff j) hmap
    rw [Polynomial.coeff_map] at this
    rw [← this]
    exact (P_OF.coeff j).2
  let a0 : F0 := ⟨(P.coeff 0 : PadicAlgCl p), hP_coeff_F0 0⟩
  have ha0_eq : P.coeff 0 = (-1 : F) ^ e * ∏ h ∈ H0_fin, h πF := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub, Finset.prod_neg, he_card]
  have hprod_ne : ∏ h ∈ H0_fin, h πF ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun h _ => (map_ne_zero_iff h (AlgEquiv.injective _)).mpr hπF
  have ha0F_ne : P.coeff 0 ≠ 0 := by
    rw [ha0_eq]; exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hprod_ne
  have ha0_ne : a0 ≠ 0 := fun h =>
    ha0F_ne (Subtype.ext (show ((P.coeff 0 : F) : PadicAlgCl p) = 0 from congr_arg Subtype.val h))
  have ha0_valF : valF p F (P.coeff 0) = (e : ℤ) := by
    apply valF_eq_of_norm_eq p F ha0F_ne
    rw [ha0_eq, IntermediateField.coe_mul, IntermediateField.coe_pow, norm_mul, norm_pow]
    have hneg1 : ‖((-1 : F) : PadicAlgCl p)‖ = 1 := by simp
    rw [hneg1, one_pow, one_mul,
      show ((∏ h ∈ H0_fin, h πF : F) : PadicAlgCl p) = F.val (∏ h ∈ H0_fin, h πF) from rfl,
      map_prod, norm_prod]
    have hfac : ∀ h ∈ H0_fin, ‖F.val (h πF)‖ =
        (p : ℝ) ^ (-(1 : ℝ) / (ramIdx p F : ℝ)) := fun h _ => by
      change ‖((h πF : F) : PadicAlgCl p)‖ = _
      rw [norm_algEquiv_apply, norm_eq_rpow_valF p F hπF, hπF_val, Int.cast_one]
    rw [Finset.prod_congr rfl hfac, Finset.prod_const, he_card,
      ← Real.rpow_natCast, ← Real.rpow_mul (prime_pos_real p).le]
    congr 1; push_cast; ring
  have ha0_valF0 : valF p F0 a0 = 1 := by
    have h1 := valF_of_le p hF0F a0
    change valF p F (P.coeff 0) = ((ramIdx p F / ramIdx p F0 : ℕ) : ℤ) * valF p F0 a0 at h1
    rw [ha0_valF, hramF0] at h1
    have he_z : (e : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
    have : (e : ℤ) * 1 = (e : ℤ) * valF p F0 a0 := by linarith
    exact (mul_left_cancel₀ he_z this).symm
  let σ0 : F0 ≃ₐ[ℚ_[p]] F0 := resGalHom p hF0F σ
  have hσ0_mem : σ0 ∈ lowerRamSet p F0 0 := by
    rw [← resGalHom_image_lowerRamSet_zero p hF0F]
    exact ⟨σ, hσ0, rfl⟩
  let πE0 : F0 := IntermediateField.inclusion hEF0 πE
  have hπE0_ne : πE0 ≠ 0 := fun h =>
    hπE ((IntermediateField.inclusion hEF0).injective (h.trans (map_zero _).symm))
  have hπE0_val : valF p F0 πE0 = 1 := by
    have h1 := valF_of_le p hEF0 πE
    change valF p F0 πE0 = ((ramIdx p F0 / ramIdx p E : ℕ) : ℤ) * valF p E πE at h1
    rw [hramF0, Nat.div_self (ramIdx_pos p E), hπE_val] at h1
    simpa using h1
  have hσ0_ne : σ0 ≠ 1 := by
    intro h1
    apply hres_ne
    have hE_eq : resGalHom p hEF σ = resGalHom p hEF0 σ0 := by
      ext x
      rw [resGalHom_apply p hEF σ x, resGalHom_apply p hEF0 σ0 x, resGalHom_apply p hF0F σ]
      rfl
    rw [hE_eq, h1, map_one]
  have hnorm_a0_πE : ‖((σ0 a0 : F0) : PadicAlgCl p) - (a0 : PadicAlgCl p)‖ =
      ‖((σ0 πE0 : F0) : PadicAlgCl p) - (πE0 : PadicAlgCl p)‖ := by
    have h1 := (inertia_norm_sub_le_uniformizer p F0 hπE0_ne hπE0_val hσ0_mem).2 a0
      (by rw [norm_le_one_iff_valF p F0]; right; omega)
    have h2 := (inertia_norm_sub_le_uniformizer p F0 ha0_ne ha0_valF0 hσ0_mem).2 πE0
      (by rw [norm_le_one_iff_valF p F0]; right; omega)
    exact le_antisymm h1 h2
  have hσ0_a0_ne : σ0 a0 - a0 ≠ 0 := fun h =>
    hσ0_ne ((inertia_norm_sub_le_uniformizer p F0 ha0_ne ha0_valF0 hσ0_mem).1 (sub_eq_zero.mp h))
  have hσ0_πE_ne : resGalHom p hEF σ πE - πE ≠ 0 := by
    intro h
    have h0 : σ0 πE0 - πE0 = 0 := by
      apply Subtype.ext
      have := congr_arg Subtype.val h
      rw [AddSubgroupClass.coe_sub] at this ⊢
      rw [resGalHom_apply p hF0F σ πE0]
      change ((σ (IntermediateField.inclusion hEF πE) : F) : PadicAlgCl p) - (πE : PadicAlgCl p) = 0
      rw [← resGalHom_apply p hEF σ πE]
      exact this
    exact hσ0_ne ((inertia_norm_sub_le_uniformizer p F0 hπE0_ne hπE0_val hσ0_mem).1
      (sub_eq_zero.mp h0))
  have hval_a0_eq : valF p F0 (σ0 a0 - a0) = valF p E (resGalHom p hEF σ πE - πE) := by
    apply valF_eq_of_norm_eq p F0 hσ0_a0_ne
    rw [AddSubgroupClass.coe_sub, hnorm_a0_πE, hramF0]
    have hEq : ((σ0 πE0 : F0) : PadicAlgCl p) - (πE0 : PadicAlgCl p) =
        ((resGalHom p hEF σ πE - πE : E) : PadicAlgCl p) := by
      rw [AddSubgroupClass.coe_sub, resGalHom_apply p hF0F σ πE0, resGalHom_apply p hEF σ πE]
      rfl
    rw [hEq, norm_eq_rpow_valF p E hσ0_πE_ne]
  let Q : F[X] := P.map σ.toRingHom
  have hQ_prod : Q.eval πF = ∏ h ∈ H0_fin, (πF - (σ * h) πF) := by
    simp only [Q, P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rfl
  have hQ_sub : Q.eval πF = ∑ j ∈ Finset.range e, (σ (P.coeff j) - P.coeff j) * πF ^ j := by
    have hdiff : Q.eval πF = (Q - P).eval πF := by
      rw [Polynomial.eval_sub, hP_eval_πF, sub_zero]
    rw [hdiff, Polynomial.eval_eq_sum_range' (n := e)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.coeff_sub, Polynomial.coeff_map]; rfl
    · have hQ_deg : Q.natDegree = e := by
        rw [Polynomial.natDegree_map_eq_of_injective σ.injective, hP_deg]
      have hQ_lead : Q.coeff e = 1 := by
        rw [Polynomial.coeff_map, ← hP_deg, hP_monic.coeff_natDegree, map_one]
      have hP_lead : P.coeff e = 1 := by rw [← hP_deg, hP_monic.coeff_natDegree]
      by_cases hQP : Q - P = 0
      · rw [hQP, Polynomial.natDegree_zero]; exact he_pos
      · refine lt_of_le_of_ne
          ((Polynomial.natDegree_sub_le Q P).trans (by simp [hP_deg, hQ_deg])) ?_
        intro heq
        have hlead := Polynomial.leadingCoeff_ne_zero.mpr hQP
        rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub, hQ_lead, hP_lead, sub_self] at hlead
        exact hlead rfl
  have h0_term : σ (P.coeff 0) - P.coeff 0 =
      IntermediateField.inclusion hF0F (σ0 a0 - a0) := by
    apply Subtype.ext
    rw [AddSubgroupClass.coe_sub]
    change ((σ (P.coeff 0) : F) : PadicAlgCl p) - _ =
      ((σ0 a0 : F0) : PadicAlgCl p) - (a0 : PadicAlgCl p)
    rw [resGalHom_apply p hF0F σ a0]; rfl
  have h0_ne : σ (P.coeff 0) - P.coeff 0 ≠ 0 := by
    rw [h0_term]
    intro h0; exact hσ0_a0_ne ((IntermediateField.inclusion hF0F).injective (by simpa using h0))
  have h0_val : valF p F (σ (P.coeff 0) - P.coeff 0) =
      (e : ℤ) * valF p E (resGalHom p hEF σ πE - πE) := by
    rw [h0_term]
    have h1 := valF_of_le p hF0F (σ0 a0 - a0)
    change valF p F (IntermediateField.inclusion hF0F (σ0 a0 - a0)) =
      ((ramIdx p F / ramIdx p F0 : ℕ) : ℤ) * valF p F0 (σ0 a0 - a0) at h1
    rw [h1, hramF0, hval_a0_eq]
  have hrest_norm :
      ‖((∑ j ∈ (Finset.range e).erase 0, (σ (P.coeff j) - P.coeff j) * πF ^ j : F) :
        PadicAlgCl p)‖ <
      ‖((σ (P.coeff 0) - P.coeff 0 : F) : PadicAlgCl p)‖ := by
    have hpos0 : 0 < ‖((σ (P.coeff 0) - P.coeff 0 : F) : PadicAlgCl p)‖ :=
      norm_pos_iff.mpr (fun h => h0_ne (Subtype.ext h))
    have hterm_lt : ∀ j ∈ (Finset.range e).erase 0,
        ‖(((σ (P.coeff j) - P.coeff j) * πF ^ j : F) : PadicAlgCl p)‖ <
          ‖((σ (P.coeff 0) - P.coeff 0 : F) : PadicAlgCl p)‖ := by
      intro j hj
      have hj_pos : 0 < j := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hj)
      let aj : F0 := ⟨(P.coeff j : PadicAlgCl p), hP_coeff_F0 j⟩
      have hdiff_le : ‖((σ (P.coeff j) - P.coeff j : F) : PadicAlgCl p)‖ ≤
          ‖((σ (P.coeff 0) - P.coeff 0 : F) : PadicAlgCl p)‖ := by
        have h1 :=
          (inertia_norm_sub_le_uniformizer p F0 ha0_ne ha0_valF0 hσ0_mem).2 aj (hP_coeff_le j)
        have hl : ((σ0 aj : F0) : PadicAlgCl p) - (aj : PadicAlgCl p) =
            ((σ (P.coeff j) - P.coeff j : F) : PadicAlgCl p) := by
          rw [AddSubgroupClass.coe_sub, resGalHom_apply p hF0F σ aj]; rfl
        have hr : ((σ0 a0 : F0) : PadicAlgCl p) - (a0 : PadicAlgCl p) =
            ((σ (P.coeff 0) - P.coeff 0 : F) : PadicAlgCl p) := by
          rw [AddSubgroupClass.coe_sub, resGalHom_apply p hF0F σ a0]; rfl
        rw [hl, hr] at h1
        exact h1
      have hπ_lt : ‖((πF ^ j : F) : PadicAlgCl p)‖ < 1 := by
        rw [norm_lt_one_iff_valF p F]; right
        rw [valF_pow p F hπF, hπF_val, mul_one]; omega
      rw [IntermediateField.coe_mul, norm_mul]
      calc ‖((σ (P.coeff j) - P.coeff j : F) : PadicAlgCl p)‖ *
              ‖((πF ^ j : F) : PadicAlgCl p)‖
          ≤ ‖((σ (P.coeff 0) - P.coeff 0 : F) : PadicAlgCl p)‖ *
              ‖((πF ^ j : F) : PadicAlgCl p)‖ :=
            mul_le_mul_of_nonneg_right hdiff_le (norm_nonneg _)
        _ < ‖((σ (P.coeff 0) - P.coeff 0 : F) : PadicAlgCl p)‖ * 1 :=
            mul_lt_mul_of_pos_left hπ_lt hpos0
        _ = ‖((σ (P.coeff 0) - P.coeff 0 : F) : PadicAlgCl p)‖ := mul_one _
    have hgen : ∀ S : Finset ℕ,
        (∀ j ∈ S, ‖(((σ (P.coeff j) - P.coeff j) * πF ^ j : F) : PadicAlgCl p)‖ <
          ‖((σ (P.coeff 0) - P.coeff 0 : F) : PadicAlgCl p)‖) →
        ‖((∑ j ∈ S, (σ (P.coeff j) - P.coeff j) * πF ^ j : F) : PadicAlgCl p)‖ <
          ‖((σ (P.coeff 0) - P.coeff 0 : F) : PadicAlgCl p)‖ := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simpa using hpos0
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, IntermediateField.coe_add]
        exact (PadicAlgCl.isNonarchimedean p _ _).trans_lt
          (max_lt (hS a (Finset.mem_insert_self a s))
            (ih fun j hj => hS j (Finset.mem_insert_of_mem hj)))
    exact hgen _ hterm_lt
  have hQ_norm : ‖((Q.eval πF : F) : PadicAlgCl p)‖ =
      ‖((σ (P.coeff 0) - P.coeff 0 : F) : PadicAlgCl p)‖ := by
    rw [hQ_sub, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr he_pos)]
    simp only [pow_zero, mul_one, IntermediateField.coe_add]
    exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrest_norm.ne').trans
      (max_eq_left hrest_norm.le)
  have hQ_ne : Q.eval πF ≠ 0 := by
    intro h0
    rw [h0, ZeroMemClass.coe_zero, norm_zero] at hQ_norm
    exact (norm_pos_iff.mpr (fun h => h0_ne (Subtype.ext h))).ne' hQ_norm.symm
  have hQ_val_lhs : valF p F (Q.eval πF) =
      (e : ℤ) * valF p E (resGalHom p hEF σ πE - πE) := by
    rw [← h0_val]
    exact valF_eq_of_norm_eq p F hQ_ne (hQ_norm.trans (norm_eq_rpow_valF p F h0_ne))
  have hfac_ne : ∀ h ∈ H0_fin, (σ * h) πF - πF ≠ 0 := by
    intro h hh h0
    have hH := (hmem_H0 h).mp hh
    have hσh_mem : σ * h ∈ lowerRamSet p F 0 := (lowerRamGroup p F 0).mul_mem hσ0 hH.2
    have hσh_one : σ * h = 1 :=
      (inertia_norm_sub_le_uniformizer p F hπF hπF_val hσh_mem).1 (sub_eq_zero.mp h0)
    apply hres_ne
    have := congr_arg (resGalHom p hEF) hσh_one
    rw [map_mul, map_one, resGalHom_eq_one_of_mem p hEF hH.1, mul_one] at this
    exact this
  have hQ_val_rhs : valF p F (Q.eval πF) = ∑ h ∈ H0_fin, valF p F ((σ * h) πF - πF) := by
    apply valF_eq_of_norm_eq p F hQ_ne
    rw [hQ_prod,
      show ((∏ h ∈ H0_fin, (πF - (σ * h) πF) : F) : PadicAlgCl p) =
        F.val (∏ h ∈ H0_fin, (πF - (σ * h) πF)) from rfl,
      map_prod, norm_prod]
    have hfac_norm : ∀ h ∈ H0_fin, ‖F.val (πF - (σ * h) πF)‖ =
        (p : ℝ) ^ (-(valF p F ((σ * h) πF - πF) : ℝ) / (ramIdx p F : ℝ)) := fun h hh => by
      change ‖((πF - (σ * h) πF : F) : PadicAlgCl p)‖ = _
      rw [show (πF - (σ * h) πF : F) = -((σ * h) πF - πF) by ring,
        IntermediateField.coe_neg, norm_neg, norm_eq_rpow_valF p F (hfac_ne h hh)]
    rw [Finset.prod_congr rfl hfac_norm, ← Real.rpow_sum_of_pos (prime_pos_real p)]
    congr 1
    rw [← Finset.sum_div, Finset.sum_neg_distrib, Int.cast_sum]
  exact hQ_val_lhs.symm.trans hQ_val_rhs

/-- Relative Herbrand function `φ_{F/E}(u)` for `E ≤ F`. -/
private noncomputable def relPhi {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥F] (hEF : E ≤ F) (u : ℝ) : ℝ :=
  plFun (fun k => (relRamCard p hEF (k : ℝ) : ℝ) / (relRamCard p hEF 0 : ℝ)) u

private lemma relPhi_spec {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥F] (hEF : E ≤ F) :
    (∀ m : ℕ, relPhi p hEF (m : ℝ) =
      (∑ k ∈ Finset.Icc 1 m, (relRamCard p hEF (k : ℝ) : ℝ)) /
      (relRamCard p hEF 0 : ℝ)) ∧
    StrictMonoOn (relPhi p hEF) (Set.Ici (-1 : ℝ)) ∧
    Continuous (relPhi p hEF) := by
  set H : ℕ → ℝ := fun k => (relRamCard p hEF (k : ℝ) : ℝ)
  have hH0_eq : H 0 = (relRamCard p hEF 0 : ℝ) := by simp [H]
  have hrel_eq : relPhi p hEF = plFun (fun k => H k / H 0) := by
    unfold relPhi
    ext k; simp [H]
  have hH0_pos : 0 < H 0 := Nat.cast_pos.mpr
    ((Set.ncard_pos (Set.toFinite _)).mpr ⟨1, (relGalSubgroup p hEF ⊓ _).one_mem⟩)
  have hprops := plFun_props (fun k => H k / H 0) (div_pos zero_lt_one hH0_pos) fun k => by
    refine div_le_div_of_nonneg_right ?_ hH0_pos.le
    have h1 : 1 ≤ relRamCard p hEF (k : ℝ) :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨1, (relGalSubgroup p hEF ⊓ _).one_mem⟩
    change (1 : ℝ) ≤ (relRamCard p hEF (k : ℝ) : ℝ)
    exact_mod_cast h1
  rw [hrel_eq]
  refine ⟨fun m => ?_, hprops.2.2.2.1, hprops.2.2.1⟩
  rw [hprops.1 m, ← Finset.sum_div, hH0_eq]

/-- Core double-counting lemma for Step C of Herbrand. -/
private lemma herbrand_max_relPhi {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥E] [FiniteDimensional ℚ_[p] ↥F]
    [IsGalois ℚ_[p] ↥E] [IsGalois ℚ_[p] ↥F] (hEF : E ≤ F)
    {πE : E} (hπE : πE ≠ 0) (hπE_val : valF p E πE = 1)
    {πF : F} (hπF : πF ≠ 0) (hπF_val : valF p F πF = 1)
    {σ : F ≃ₐ[ℚ_[p]] F} (hσ0 : σ ∈ lowerRamSet p F 0) (hres_ne : resGalHom p hEF σ ≠ 1) :
    ∃ (σm : F ≃ₐ[ℚ_[p]] F) (t : ℕ),
      σm ∈ lowerRamSet p F 0 ∧
      resGalHom p hEF σm = resGalHom p hEF σ ∧
      valF p F (σ πF - πF) ≤ (t : ℤ) + 1 ∧
      valF p F (σm πF - πF) = (t : ℤ) + 1 ∧
      (valF p E (resGalHom p hEF σ πE - πE) : ℝ) - 1 = relPhi p hEF (t : ℝ) := by
  classical
  set H0 := relGalSubgroup p hEF ⊓ lowerRamGroup p F 0
  set H0_fin : Finset (F ≃ₐ[ℚ_[p]] F) := (Set.toFinite (H0 : Set (F ≃ₐ[ℚ_[p]] F))).toFinset
  have hmem_H0 : ∀ h, h ∈ H0_fin ↔ h ∈ H0 := fun h => Set.Finite.mem_toFinset _
  set e := ramIdx p F / ramIdx p E
  have he_card : H0_fin.card = e :=
    (finset_card_eq_nat_card_subgroup H0 H0_fin hmem_H0).trans (card_relInertia_eq p hEF)
  have hH0_ncard : (relRamCard p hEF 0 : ℝ) = (e : ℝ) := by
    have h1 : relRamCard p hEF 0 = H0_fin.card := by
      unfold relRamCard
      rw [← Set.ncard_coe_finset]
      congr 1; ext x; exact (hmem_H0 x).symm
    rw [h1, he_card]
  have hne : H0_fin.Nonempty := ⟨1, (hmem_H0 1).mpr H0.one_mem⟩
  obtain ⟨hm, hhm_fin, hm_max⟩ :=
    H0_fin.exists_max_image (fun h => valF p F ((σ * h) πF - πF)) hne
  have hhm : hm ∈ H0 := (hmem_H0 hm).mp hhm_fin
  set σm := σ * hm
  have hσm0 : σm ∈ lowerRamSet p F 0 := (lowerRamGroup p F 0).mul_mem hσ0 hhm.2
  have hσm_res : resGalHom p hEF σm = resGalHom p hEF σ := by
    rw [map_mul, resGalHom_eq_one_of_mem p hEF hhm.1, mul_one]
  have hσm_ne : σm ≠ 1 := fun h0 => hres_ne (by rw [← hσm_res, h0, map_one])
  have hσm_val_ge1 : 1 ≤ valF p F (σm πF - πF) := by
    have hlt := (mem_lowerRamSet_iff_valF_uniformizer p F hπF hπF_val hσm0 0).mp hσm0
    have : (1 : ℝ) ≤ (valF p F (σm πF - πF) : ℝ) := by linarith [hlt.resolve_left hσm_ne]
    exact_mod_cast this
  set M : ℕ := (valF p F (σm πF - πF)).toNat
  have hM_eq : (M : ℤ) = valF p F (σm πF - πF) := Int.toNat_of_nonneg (by omega)
  have hM_pos : 1 ≤ M := by omega
  set t : ℕ := M - 1
  have ht_eq : t + 1 = M := Nat.sub_add_cancel hM_pos
  have hpoint : ∀ h' ∈ H0_fin,
      valF p F ((σm * h') πF - πF) =
        1 + ∑ k ∈ Finset.Icc 1 t, if h' ∈ lowerRamSet p F (k : ℝ) then (1 : ℤ) else 0 := by
    intro h' hh'_fin
    have hh' : h' ∈ H0 := (hmem_H0 h').mp hh'_fin
    have hle_M : valF p F ((σm * h') πF - πF) ≤ (M : ℤ) := by
      have := hm_max (hm * h') ((hmem_H0 _).mpr (H0.mul_mem hhm hh'))
      rw [← hM_eq] at this
      simpa [σm, mul_assoc] using this
    by_cases hh1 : h' = 1
    · have hmem : ∀ k ∈ Finset.Icc 1 t, h' ∈ lowerRamSet p F (k : ℝ) := fun k _ => by
        rw [hh1]; exact (lowerRamGroup p F (k : ℝ)).one_mem
      rw [Finset.sum_congr rfl fun k hk => if_pos (hmem k hk), hh1, mul_one, ← hM_eq]
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      omega
    · have hh'_ne : h' πF - πF ≠ 0 := fun h0 =>
        hh1 ((inertia_norm_sub_le_uniformizer p F hπF hπF_val hh'.2).1 (sub_eq_zero.mp h0))
      have hσm_diff_ne : σm πF - πF ≠ 0 := fun h0 =>
        hσm_ne ((inertia_norm_sub_le_uniformizer p F hπF hπF_val hσm0).1 (sub_eq_zero.mp h0))
      have hsplit : (σm * h') πF - πF = σm (h' πF - πF) + (σm πF - πF) := by
        change σm (h' πF) - πF = _; rw [map_sub]; ring
      have hσm_h'_ne : σm (h' πF - πF) ≠ 0 := (map_ne_zero_iff σm σm.injective).mpr hh'_ne
      have hσm_h'_val : valF p F (σm (h' πF - πF)) = valF p F (h' πF - πF) := by
        apply valF_eq_of_norm_eq p F hσm_h'_ne
        rw [norm_algEquiv_apply, norm_eq_rpow_valF p F hh'_ne]
      have htot_ne : (σm * h') πF - πF ≠ 0 := by
        intro h0
        have hmul0 : σm * h' ∈ lowerRamSet p F 0 := (lowerRamGroup p F 0).mul_mem hσm0 hh'.2
        have hmul1 : σm * h' = 1 :=
          (inertia_norm_sub_le_uniformizer p F hπF hπF_val hmul0).1 (sub_eq_zero.mp h0)
        apply hres_ne
        have := congr_arg (resGalHom p hEF) hmul1
        rw [map_mul, map_one, hσm_res, resGalHom_eq_one_of_mem p hEF hh'.1, mul_one] at this
        exact this
      have hh'_val_ge1 : 1 ≤ valF p F (h' πF - πF) := by
        have hlt := (mem_lowerRamSet_iff_valF_uniformizer p F hπF hπF_val hh'.2 0).mp hh'.2
        have : (1 : ℝ) ≤ (valF p F (h' πF - πF) : ℝ) := by linarith [hlt.resolve_left hh1]
        exact_mod_cast this
      by_cases hcmp : (M : ℤ) ≤ valF p F (h' πF - πF)
      · have hge_M : (M : ℤ) ≤ valF p F ((σm * h') πF - πF) := by
          rw [hsplit]
          have hmin := valF_add_ge_min p F hσm_h'_ne hσm_diff_ne (by rwa [← hsplit])
          rw [hσm_h'_val, ← hM_eq] at hmin
          exact le_trans (le_min hcmp le_rfl) hmin
        have heq_M : valF p F ((σm * h') πF - πF) = (M : ℤ) := le_antisymm hle_M hge_M
        have hmem : ∀ k ∈ Finset.Icc 1 t, h' ∈ lowerRamSet p F (k : ℝ) := by
          intro k hk
          rw [mem_lowerRamSet_iff_valF_uniformizer p F hπF hπF_val hh'.2]
          right
          have hk_le : (k : ℤ) + 1 ≤ (M : ℤ) := by have := (Finset.mem_Icc.mp hk).2; omega
          exact_mod_cast le_trans hk_le hcmp
        rw [heq_M, Finset.sum_congr rfl fun k hk => if_pos (hmem k hk)]
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        omega
      · push Not at hcmp
        have heq_v : valF p F ((σm * h') πF - πF) = valF p F (h' πF - πF) := by
          rw [hsplit]
          have hlt_v : valF p F (σm (h' πF - πF)) < valF p F (σm πF - πF) := by
            rw [hσm_h'_val, ← hM_eq]; exact hcmp
          exact (valF_add_eq_left p F hσm_h'_ne hσm_diff_ne hlt_v).2.trans hσm_h'_val
        set v : ℕ := (valF p F (h' πF - πF)).toNat
        have hv_eq : (v : ℤ) = valF p F (h' πF - πF) := Int.toNat_of_nonneg (by omega)
        have hiff : ∀ k ∈ Finset.Icc 1 t, (h' ∈ lowerRamSet p F (k : ℝ)) ↔ k ≤ v - 1 := by
          intro k hk
          rw [mem_lowerRamSet_iff_valF_uniformizer p F hπF hπF_val hh'.2]
          simp only [hh1, false_or]
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [← hv_eq]
          constructor
          · intro hle
            have h1 : (k : ℤ) + 1 ≤ (v : ℤ) := by exact_mod_cast hle
            omega
          · intro hle
            have h1 : (k : ℤ) + 1 ≤ (v : ℤ) := by omega
            exact_mod_cast h1
        rw [heq_v, ← hv_eq]
        have hsum_eq : (∑ k ∈ Finset.Icc 1 t,
              if h' ∈ lowerRamSet p F (k : ℝ) then (1 : ℤ) else 0) =
            ∑ k ∈ Finset.Icc 1 (v - 1), (1 : ℤ) := by
          rw [Finset.sum_congr rfl fun k hk => if_congr (hiff k hk) rfl rfl, ← Finset.sum_filter]
          have hfilt : (Finset.Icc 1 t).filter (fun k => k ≤ v - 1) = Finset.Icc 1 (v - 1) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hfilt]
        rw [hsum_eq, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel]
        have hsmul : (v - 1) • (1 : ℤ) = ((v - 1 : ℕ) : ℤ) := by simp
        rw [hsmul]
        omega
  have hsum_eq : (e : ℤ) * valF p E (resGalHom p hEF σ πE - πE) =
      (e : ℤ) + ∑ k ∈ Finset.Icc 1 t, (relRamCard p hEF (k : ℝ) : ℤ) := by
    rw [herbrand_val_sum p hEF hπE hπE_val hπF hπF_val hσ0 hres_ne]
    have hreindex : ∑ h ∈ H0_fin, valF p F ((σ * h) πF - πF) =
        ∑ h' ∈ H0_fin, valF p F ((σm * h') πF - πF) :=
      Finset.sum_bij (fun h _ => hm⁻¹ * h)
        (fun h hh => (hmem_H0 _).mpr (H0.mul_mem (H0.inv_mem hhm) ((hmem_H0 h).mp hh)))
        (fun _ _ _ _ heq => mul_left_cancel heq)
        (fun h' hh' => ⟨hm * h', (hmem_H0 _).mpr (H0.mul_mem hhm ((hmem_H0 h').mp hh')),
          inv_mul_cancel_left hm h'⟩)
        (fun h _ => by simp [σm, mul_assoc])
    rw [hreindex, Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_const, he_card]
    have hsmul : e • (1 : ℤ) = (e : ℤ) := by simp
    rw [hsmul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcard_k :
        ((H0_fin.filter (fun h' => h' ∈ lowerRamSet p F (k : ℝ))).card : ℤ) =
        (relRamCard p hEF (k : ℝ) : ℤ) := by
      congr 1
      unfold relRamCard
      have hset : ((relGalSubgroup p hEF ⊓ lowerRamGroup p F (k : ℝ) :
            Subgroup (F ≃ₐ[ℚ_[p]] F)) : Set (F ≃ₐ[ℚ_[p]] F)) =
          ((H0_fin.filter (fun h' => h' ∈ lowerRamSet p F (k : ℝ)) : Finset _) : Set _) := by
        ext x
        simp only [Finset.mem_filter, hmem_H0, SetLike.mem_coe, Subgroup.mem_inf]
        constructor
        · intro ⟨hxH, hxk⟩
          exact ⟨⟨hxH, lowerRamSet_antitone p F (Nat.cast_nonneg k) hxk⟩, hxk⟩
        · rintro ⟨⟨hxH, _⟩, hxk⟩
          exact ⟨hxH, hxk⟩
      rw [hset, Set.ncard_coe_finset]
    rw [← hcard_k, Finset.sum_boole]
  have hrel_t : (valF p E (resGalHom p hEF σ πE - πE) : ℝ) - 1 = relPhi p hEF (t : ℝ) := by
    rw [(relPhi_spec p hEF).1 t, hH0_ncard]
    have he_pos_r : (0 : ℝ) < (e : ℝ) :=
      Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd (ramIdx_pos p F)
        (ramIdx_dvd_of_le p hEF)) (ramIdx_pos p E))
    rw [eq_div_iff he_pos_r.ne']
    have hcast : (e : ℝ) * (valF p E (resGalHom p hEF σ πE - πE) : ℝ) =
        (e : ℝ) + ∑ k ∈ Finset.Icc 1 t, (relRamCard p hEF (k : ℝ) : ℝ) := by
      exact_mod_cast hsum_eq
    linarith
  have hσ_le : valF p F (σ πF - πF) ≤ (t : ℤ) + 1 := by
    have := hm_max 1 ((hmem_H0 1).mpr H0.one_mem)
    rw [mul_one, ← hM_eq] at this
    omega
  refine ⟨σm, t, hσm0, hσm_res, hσ_le, by omega, hrel_t⟩

/-- Step C of Herbrand: `res '' G_u(F) = G_{φ_{F/E}(u)}(E)` for all `u ≥ -1`. -/
private lemma resGalHom_image_lowerRamSet {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥E] [FiniteDimensional ℚ_[p] ↥F]
    [IsGalois ℚ_[p] ↥E] [IsGalois ℚ_[p] ↥F] (hEF : E ≤ F)
    {u : ℝ} (hu : -1 ≤ u) :
    resGalHom p hEF '' lowerRamSet p F u = lowerRamSet p E (relPhi p hEF u) := by
  by_cases hu0 : u ≤ 0
  · have hrel : relPhi p hEF u = u := by simp [relPhi, plFun, hu0]
    rw [hrel]
    by_cases hu_eq : u = -1
    · subst hu_eq
      rw [lowerRamSet_neg_one, lowerRamSet_neg_one, Set.image_univ,
        Set.range_eq_univ.mpr (resGalHom_surjective p hEF)]
    · have hu_gt : (-1 : ℝ) < u := lt_of_le_of_ne hu (Ne.symm hu_eq)
      rw [lowerRamSet_eq_ceil p F (k := 0) (by simpa using hu_gt) (by simpa using hu0),
        lowerRamSet_eq_ceil p E (k := 0) (by simpa using hu_gt) (by simpa using hu0)]
      simpa using resGalHom_image_lowerRamSet_zero p hEF
  · push Not at hu0
    rcases exists_uniformizer p E with ⟨πE, hπE, hπE_val, _⟩
    rcases exists_uniformizer p F with ⟨πF, hπF, hπF_val, _⟩
    ext τ
    constructor
    · rintro ⟨σ, hσu, rfl⟩
      by_cases h1 : resGalHom p hEF σ = 1
      · rw [h1]; exact (lowerRamGroup p E _).one_mem
      · have hσ0 : σ ∈ lowerRamSet p F 0 := lowerRamSet_antitone p F hu0.le hσu
        have hτ0 : resGalHom p hEF σ ∈ lowerRamSet p E 0 := by
          rw [← resGalHom_image_lowerRamSet_zero p hEF]; exact ⟨σ, hσ0, rfl⟩
        rcases herbrand_max_relPhi p hEF hπE hπE_val hπF hπF_val hσ0 h1 with
          ⟨σm, t, _, _, hσ_le, _, hrel_t⟩
        rw [mem_lowerRamSet_iff_valF_uniformizer p E hπE hπE_val hτ0]
        right
        have hσ_ne : σ ≠ 1 := fun h0 => h1 (by rw [h0, map_one])
        have hu_le_v :=
          ((mem_lowerRamSet_iff_valF_uniformizer p F hπF hπF_val hσ0 u).mp hσu).resolve_left hσ_ne
        have hv_le_t : (valF p F (σ πF - πF) : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hσ_le
        have hu_le_t : u ≤ (t : ℝ) := by linarith
        have hphi_le : relPhi p hEF u ≤ relPhi p hEF (t : ℝ) :=
          (relPhi_spec p hEF).2.1.monotoneOn (Set.mem_Ici.mpr (by linarith))
            (Set.mem_Ici.mpr (by linarith [Nat.cast_nonneg (α := ℝ) t])) hu_le_t
        linarith
    · intro hτu
      by_cases h1 : τ = 1
      · subst h1; exact ⟨1, (lowerRamGroup p F u).one_mem, map_one _⟩
      · have hrel_pos : 0 < relPhi p hEF u := by
          have h0 : relPhi p hEF 0 = 0 := by simp [relPhi, plFun]
          rw [← h0]
          exact (relPhi_spec p hEF).2.1 (Set.mem_Ici.mpr (by norm_num))
            (Set.mem_Ici.mpr (by linarith)) hu0
        have hτ0 : τ ∈ lowerRamSet p E 0 := lowerRamSet_antitone p E hrel_pos.le hτu
        have hlift0 : τ ∈ resGalHom p hEF '' lowerRamSet p F 0 := by
          rw [resGalHom_image_lowerRamSet_zero p hEF]; exact hτ0
        rcases hlift0 with ⟨σ, hσ0, rfl⟩
        rcases herbrand_max_relPhi p hEF hπE hπE_val hπF hπF_val hσ0 h1 with
          ⟨σm, t, hσm0, hσm_res, _, hσm_val, hrel_t⟩
        have hve :=
          ((mem_lowerRamSet_iff_valF_uniformizer p E hπE hπE_val hτ0 _).mp hτu).resolve_left h1
        have hphi_le : relPhi p hEF u ≤ relPhi p hEF (t : ℝ) := by linarith
        have hu_le_t : u ≤ (t : ℝ) := by
          by_contra hlt
          push Not at hlt
          have := (relPhi_spec p hEF).2.1
            (Set.mem_Ici.mpr (by linarith [Nat.cast_nonneg (α := ℝ) t]))
            (Set.mem_Ici.mpr (by linarith)) hlt
          linarith
        refine ⟨σm, ?_, hσm_res⟩
        rw [mem_lowerRamSet_iff_valF_uniformizer p F hπF hπF_val hσm0]
        right
        have hMr : (valF p F (σm πF - πF) : ℝ) = (t : ℝ) + 1 := by exact_mod_cast hσm_val
        linarith

/-- Helper: if `lowerRamSet p E` is constant (equal to `C`) on `(a, b)` with `0 ≤ a ≤ b`,
then `herbrandPhi p E b - herbrandPhi p E a = (b - a) * |C| / |G_0(E)|`. -/
private lemma herbrandPhi_sub_of_const_on_Ioo
    (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] ↥E]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {C : Set (E ≃ₐ[ℚ_[p]] E)}
    (hC : ∀ s : ℝ, a < s → s < b → lowerRamSet p E s = C) :
    herbrandPhi p E b - herbrandPhi p E a =
      (b - a) * (C.ncard : ℝ) / ((lowerRamSet p E 0).ncard : ℝ) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · set c : ℕ → ℝ := fun k =>
      ((lowerRamSet p E (k : ℝ)).ncard : ℝ) / ((lowerRamSet p E 0).ncard : ℝ)
    set c0 : ℝ := (C.ncard : ℝ) / ((lowerRamSet p E 0).ncard : ℝ)
    have hphi_nonneg : ∀ u : ℝ, 0 ≤ u →
        herbrandPhi p E u = (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, c k) + (u - (⌊u⌋₊ : ℝ)) * c (⌊u⌋₊ + 1) := by
      intro u hu
      by_cases hu0 : u = 0
      · subst hu0; simp [herbrandPhi]
      · simp only [herbrandPhi, if_neg (not_le.mpr (lt_of_le_of_ne hu (Ne.symm hu0))),
          c, add_div, Finset.sum_div, mul_div_assoc]
    have hc_eq : ∀ k : ℕ, 1 ≤ k → a < (k : ℝ) → ((k : ℝ) - 1) < b → c k = c0 := by
      intro k _ hk1 hk2
      let s := (max a ((k : ℝ) - 1) + min b (k : ℝ)) / 2
      have hs_lo : max a ((k : ℝ) - 1) < min b (k : ℝ) :=
        lt_min (max_lt hlt hk2) (max_lt hk1 (by linarith))
      have hs1 : max a ((k : ℝ) - 1) < s := by dsimp only [s]; linarith
      have hs2 : s < min b (k : ℝ) := by dsimp only [s]; linarith
      have hsa : a < s := lt_of_le_of_lt (le_max_left a ((k : ℝ) - 1)) hs1
      have hsb : s < b := lt_of_lt_of_le hs2 (min_le_left b (k : ℝ))
      have hsk1 : (k : ℝ) - 1 < s := lt_of_le_of_lt (le_max_right a ((k : ℝ) - 1)) hs1
      have hsk2 : s ≤ (k : ℝ) := (lt_of_lt_of_le hs2 (min_le_right b (k : ℝ))).le
      have hset : lowerRamSet p E (k : ℝ) = C := by
        rw [← lowerRamSet_eq_ceil p E hsk1 hsk2, hC s hsa hsb]
      simp [c, c0, hset]
    rw [hphi_nonneg b (le_trans ha hab), hphi_nonneg a ha]
    set ma := ⌊a⌋₊
    set mb := ⌊b⌋₊
    have hma_le : ma ≤ mb := Nat.floor_mono hab
    rcases eq_or_lt_of_le hma_le with heq | hlt_m
    · rw [heq]
      have hck : c (mb + 1) = c0 := by
        refine hc_eq (mb + 1) (by omega) ?_ ?_
        · have : a < (ma + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one a
          rw [heq] at this; exact this
        · have : (ma : ℝ) ≤ a := Nat.floor_le ha
          rw [heq] at this; push_cast; linarith
      rw [hck]; simp [c0]; ring
    · have hsplit_sum : ∑ k ∈ Finset.Icc 1 mb, c k - ∑ k ∈ Finset.Icc 1 ma, c k =
          ∑ k ∈ Finset.Icc (ma + 1) mb, c k := by
        have hsub : Finset.Icc 1 ma ⊆ Finset.Icc 1 mb := Finset.Icc_subset_Icc_right hma_le
        have hdisj : Finset.Icc 1 mb \ Finset.Icc 1 ma = Finset.Icc (ma + 1) mb := by
          ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
        rw [← Finset.sum_sdiff hsub, hdisj, add_sub_cancel_right]
      have hmid_eq : ∀ k ∈ Finset.Icc (ma + 1) mb, c k = c0 := by
        intro k hk
        have hk1 : ma + 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk2 : k ≤ mb := (Finset.mem_Icc.mp hk).2
        refine hc_eq k (by omega) ?_ ?_
        · have : a < (ma + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one a
          have : ((ma + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        · have : (mb : ℝ) ≤ b := Nat.floor_le (le_trans ha hab)
          have : (k : ℝ) ≤ (mb : ℝ) := by exact_mod_cast hk2
          linarith
      have hca : c (ma + 1) = c0 := hmid_eq (ma + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hlt_m⟩)
      have hcb_term : (b - (mb : ℝ)) * c (mb + 1) = (b - (mb : ℝ)) * c0 := by
        by_cases hbm : b = (mb : ℝ)
        · simp [hbm]
        · have hbm_lt : (mb : ℝ) < b :=
            lt_of_le_of_ne (Nat.floor_le (le_trans ha hab)) (Ne.symm hbm)
          have hcb : c (mb + 1) = c0 := by
            refine hc_eq (mb + 1) (by omega) ?_ (by push_cast; linarith)
            have : a < (ma + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one a
            have : ((ma + 1 : ℕ) : ℝ) ≤ ((mb + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : ma + 1 ≤ mb + 1)
            linarith
          rw [hcb]
      have hsum_c0 : ∑ k ∈ Finset.Icc (ma + 1) mb, c k = ((mb - ma : ℕ) : ℝ) * c0 := by
        rw [Finset.sum_congr rfl hmid_eq, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        congr 1
        have : mb + 1 - (ma + 1) = mb - ma := by omega
        rw [this]
      have hsub_cast : ((mb - ma : ℕ) : ℝ) = (mb : ℝ) - (ma : ℝ) := Nat.cast_sub hma_le
      calc (∑ k ∈ Finset.Icc 1 mb, c k) + (b - (mb : ℝ)) * c (mb + 1) -
            ((∑ k ∈ Finset.Icc 1 ma, c k) + (a - (ma : ℝ)) * c (ma + 1))
          = (∑ k ∈ Finset.Icc 1 mb, c k - ∑ k ∈ Finset.Icc 1 ma, c k) +
              (b - (mb : ℝ)) * c (mb + 1) - (a - (ma : ℝ)) * c (ma + 1) := by ring
        _ = ((mb : ℝ) - (ma : ℝ)) * c0 + (b - (mb : ℝ)) * c0 - (a - (ma : ℝ)) * c0 := by
            rw [hsplit_sum, hsum_c0, hsub_cast, hcb_term, hca]
        _ = (b - a) * c0 := by ring
        _ = (b - a) * (C.ncard : ℝ) / ((lowerRamSet p E 0).ncard : ℝ) := by simp [c0]; ring

/-- Step D of Herbrand: transitivity `herbrandPhi p F u = herbrandPhi p E (relPhi p hEF u)`. -/
private lemma herbrandPhi_comp {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥E] [FiniteDimensional ℚ_[p] ↥F]
    [IsGalois ℚ_[p] ↥E] [IsGalois ℚ_[p] ↥F] (hEF : E ≤ F)
    {u : ℝ} (_hu : -1 ≤ u) :
    herbrandPhi p F u = herbrandPhi p E (relPhi p hEF u) := by
  classical
  by_cases hu0 : u ≤ 0
  · simp [herbrandPhi, relPhi, plFun, hu0]
  · push Not at hu0
    have hcard_ratio : ∀ k : ℕ,
        (((resGalHom p hEF '' lowerRamSet p F (k : ℝ)).ncard : ℝ)) *
          (relRamCard p hEF (k : ℝ) : ℝ) =
        ((lowerRamSet p F (k : ℝ)).ncard : ℝ) := by
      intro k
      let f : ↥(lowerRamGroup p F (k : ℝ)) →* (E ≃ₐ[ℚ_[p]] E) :=
        (resGalHom p hEF).comp (lowerRamGroup p F (k : ℝ)).subtype
      have hncard_sub : ∀ (K : Subgroup (F ≃ₐ[ℚ_[p]] F)),
          Nat.card ↥K = (K : Set (F ≃ₐ[ℚ_[p]] F)).ncard := by
        intro K
        set Kf := (Set.toFinite (K : Set (F ≃ₐ[ℚ_[p]] F))).toFinset
        have hmemK : ∀ g, g ∈ Kf ↔ g ∈ K := fun g => Set.Finite.mem_toFinset _
        have hset : (K : Set (F ≃ₐ[ℚ_[p]] F)) = ((Kf : Finset _) : Set _) := by
          ext g; exact (hmemK g).symm
        rw [hset, Set.ncard_coe_finset]
        exact (finset_card_eq_nat_card_subgroup K Kf hmemK).symm
      have hcard_dom : Nat.card ↥(lowerRamGroup p F (k : ℝ)) = (lowerRamSet p F (k : ℝ)).ncard :=
        hncard_sub (lowerRamGroup p F (k : ℝ))
      have hcard_ker : Nat.card ↥f.ker = relRamCard p hEF (k : ℝ) := by
        have hker_eq : (f.ker.map (lowerRamGroup p F (k : ℝ)).subtype : Subgroup _) =
            relGalSubgroup p hEF ⊓ lowerRamGroup p F (k : ℝ) := by
          ext x
          simp only [Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.mem_inf]
          constructor
          · rintro ⟨⟨y, hy⟩, hfy, rfl⟩
            exact ⟨by rw [← resGalHom_ker p hEF]; exact hfy, hy⟩
          · intro ⟨hxH, hxk⟩
            exact ⟨⟨x, hxk⟩, resGalHom_eq_one_of_mem p hEF hxH, rfl⟩
        unfold relRamCard
        rw [← hncard_sub, ← hker_eq]
        exact Nat.card_congr (Equiv.ofBijective
          (fun x : ↥f.ker => (⟨x.1.1, Subgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩ :
            ↥(f.ker.map (lowerRamGroup p F (k : ℝ)).subtype)))
          ⟨fun a b h => Subtype.ext (Subtype.ext (by simpa using congr_arg Subtype.val h)),
           fun ⟨y, hy⟩ => by
             rcases Subgroup.mem_map.mp hy with ⟨x, hx, rfl⟩
             exact ⟨⟨x, hx⟩, rfl⟩⟩)
      have hcard_range : Nat.card ↥f.range =
          (resGalHom p hEF '' lowerRamSet p F (k : ℝ)).ncard := by
        have hrg : (f.range : Set _) = resGalHom p hEF '' lowerRamSet p F (k : ℝ) := by
          ext y
          simp only [SetLike.mem_coe, MonoidHom.mem_range, Set.mem_image]
          constructor
          · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
          · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
        set Rf := (Set.toFinite (f.range : Set (E ≃ₐ[ℚ_[p]] E))).toFinset
        have hmemR : ∀ g, g ∈ Rf ↔ g ∈ f.range := fun g => Set.Finite.mem_toFinset _
        have hset : (f.range : Set (E ≃ₐ[ℚ_[p]] E)) = ((Rf : Finset _) : Set _) := by
          ext g; exact (hmemR g).symm
        rw [← hrg, hset, Set.ncard_coe_finset]
        exact (finset_card_eq_nat_card_subgroup f.range Rf hmemR).symm
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
      have hq : Nat.card (↥(lowerRamGroup p F (k : ℝ)) ⧸ f.ker) = Nat.card ↥f.range :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
      rw [hq, hcard_range, hcard_ker, hcard_dom] at hlag
      exact_mod_cast hlag.symm
    have hstep : ∀ (m : ℕ) (x : ℝ), (m : ℝ) ≤ x → x ≤ (m + 1 : ℕ) →
        herbrandPhi p E (relPhi p hEF x) - herbrandPhi p E (relPhi p hEF (m : ℝ)) =
        herbrandPhi p F x - herbrandPhi p F (m : ℝ) := by
      intro m x hmx1 hmx2
      have hrel_m_nonneg : 0 ≤ relPhi p hEF (m : ℝ) := by
        have h0 : relPhi p hEF 0 = 0 := by simp [relPhi, plFun]
        rw [← h0]
        exact (relPhi_spec p hEF).2.1.monotoneOn (Set.mem_Ici.mpr (by norm_num))
          (Set.mem_Ici.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])) (Nat.cast_nonneg m)
      have hrel_le : relPhi p hEF (m : ℝ) ≤ relPhi p hEF x :=
        (relPhi_spec p hEF).2.1.monotoneOn
          (Set.mem_Ici.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m]))
          (Set.mem_Ici.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])) hmx1
      have hconst : ∀ s : ℝ, relPhi p hEF (m : ℝ) < s → s < relPhi p hEF x →
          lowerRamSet p E s = resGalHom p hEF '' lowerRamSet p F ((m + 1 : ℕ) : ℝ) := by
        intro s hs1 hs2
        rcases intermediate_value_Icc hmx1 (relPhi_spec p hEF).2.2.continuousOn ⟨hs1.le, hs2.le⟩
          with ⟨t, ht, rfl⟩
        have htm : (m : ℝ) < t :=
          lt_of_le_of_ne ht.1 fun heq => by rw [heq] at hs1; exact lt_irrefl _ hs1
        have htx : t ≤ ((m + 1 : ℕ) : ℝ) := le_trans ht.2 hmx2
        rw [← resGalHom_image_lowerRamSet p hEF (by linarith [Nat.cast_nonneg (α := ℝ) m]),
          lowerRamSet_eq_ceil p F (k := m + 1) (by push_cast; linarith) htx]
      rw [herbrandPhi_sub_of_const_on_Ioo p E hrel_m_nonneg hrel_le hconst]
      have hH0_pos : (0 : ℝ) < (relRamCard p hEF 0 : ℝ) :=
        Nat.cast_pos.mpr
          ((Set.ncard_pos (Set.toFinite _)).mpr ⟨1, (relGalSubgroup p hEF ⊓ _).one_mem⟩)
      have hG0F_pos : (0 : ℝ) < ((lowerRamSet p F 0).ncard : ℝ) :=
        Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨1, (lowerRamGroup p F 0).one_mem⟩)
      have hr_diff : relPhi p hEF x - relPhi p hEF (m : ℝ) =
          (x - (m : ℝ)) * (relRamCard p hEF ((m + 1 : ℕ) : ℝ) : ℝ) /
            (relRamCard p hEF 0 : ℝ) := by
        have hpl := (plFun_props
          (fun k => (relRamCard p hEF (k : ℝ) : ℝ) / (relRamCard p hEF 0 : ℝ))
          (div_pos zero_lt_one hH0_pos) fun k => by
            refine div_le_div_of_nonneg_right ?_ hH0_pos.le
            have h1 : 1 ≤ relRamCard p hEF (k : ℝ) :=
              (Set.ncard_pos (Set.toFinite _)).mpr ⟨1, (relGalSubgroup p hEF ⊓ _).one_mem⟩
            exact_mod_cast h1).2.1 m x hmx1 hmx2
        change relPhi p hEF x = relPhi p hEF (m : ℝ) + _ at hpl
        rw [hpl]; ring
      have hF_diff : herbrandPhi p F x - herbrandPhi p F (m : ℝ) =
          (x - (m : ℝ)) * ((lowerRamSet p F ((m + 1 : ℕ) : ℝ)).ncard : ℝ) /
            ((lowerRamSet p F 0).ncard : ℝ) := by
        have hpl := (plFun_props
          (fun k => ((lowerRamSet p F (k : ℝ)).ncard : ℝ) / ((lowerRamSet p F 0).ncard : ℝ))
          (div_pos zero_lt_one hG0F_pos) fun k => by
            refine div_le_div_of_nonneg_right ?_ hG0F_pos.le
            have h1 : 1 ≤ (lowerRamSet p F (k : ℝ)).ncard :=
              (Set.ncard_pos (Set.toFinite _)).mpr ⟨1, (lowerRamGroup p F (k : ℝ)).one_mem⟩
            exact_mod_cast h1).2.1 m x hmx1 hmx2
        rw [herbrandPhi_eq_plFun p F, hpl]; ring
      rw [hr_diff, hF_diff]
      have h0 := hcard_ratio 0
      have hm1 := hcard_ratio (m + 1)
      have hE0 : resGalHom p hEF '' lowerRamSet p F 0 = lowerRamSet p E 0 :=
        resGalHom_image_lowerRamSet_zero p hEF
      simp only [Nat.cast_zero] at h0
      rw [hE0] at h0
      have hG0E_ne : ((lowerRamSet p E 0).ncard : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr
          ((Set.ncard_pos (Set.toFinite _)).mpr ⟨1, (lowerRamGroup p E 0).one_mem⟩).ne'
      rw [← h0, ← hm1]
      field_simp [hG0E_ne, hH0_pos.ne']
    have hind : ∀ m : ℕ, herbrandPhi p E (relPhi p hEF (m : ℝ)) = herbrandPhi p F (m : ℝ) := by
      intro m
      induction m with
      | zero => simp [herbrandPhi, relPhi, plFun]
      | succ k ih =>
        have hs := hstep k (k + 1 : ℕ) (by exact_mod_cast Nat.le_succ k) le_rfl
        linarith
    set m := ⌊u⌋₊
    have hs := hstep m u (Nat.floor_le hu0.le) (by exact_mod_cast (Nat.lt_floor_add_one u).le)
    have hm := hind m
    linarith

/-- Step E of Herbrand's Theorem: `res '' G^v(F) = G^v(E)` for ALL `v ≥ -1`! -/
private lemma resGalHom_image_upperRamSet {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥E] [FiniteDimensional ℚ_[p] ↥F]
    [IsGalois ℚ_[p] ↥E] [IsGalois ℚ_[p] ↥F] (hEF : E ≤ F)
    {v : ℝ} (hv : -1 ≤ v) :
    resGalHom p hEF '' upperRamSet p F v = upperRamSet p E v := by
  rcases (herbrandPhi_spec p F).2.2 v hv with ⟨uF, huF, hphiF⟩
  have hphiE : herbrandPhi p E (relPhi p hEF uF) = v := by
    rw [← herbrandPhi_comp p hEF huF, hphiF]
  have hrel_ge : -1 ≤ relPhi p hEF uF := by
    have hneg1 : relPhi p hEF (-1) = -1 := by simp [relPhi, plFun]
    rw [← hneg1]
    exact (relPhi_spec p hEF).2.1.monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr huF) huF
  have hupF : upperRamSet p F v = lowerRamSet p F uF := by
    ext σ
    constructor
    · rintro ⟨u, hu, hphi, hmem⟩
      have heq : u = uF :=
        (herbrandPhi_spec p F).2.1.injOn hu huF (hphi.trans hphiF.symm)
      rwa [heq] at hmem
    · exact fun hmem => ⟨uF, huF, hphiF, hmem⟩
  have hupE : upperRamSet p E v = lowerRamSet p E (relPhi p hEF uF) := by
    ext τ
    constructor
    · rintro ⟨u, hu, hphi, hmem⟩
      have heq : u = relPhi p hEF uF :=
        (herbrandPhi_spec p E).2.1.injOn hu hrel_ge (hphi.trans hphiE.symm)
      rwa [heq] at hmem
    · exact fun hmem => ⟨relPhi p hEF uF, hrel_ge, hphiE, hmem⟩
  rw [hupF, hupE]
  exact resGalHom_image_lowerRamSet p hEF huF

/-- Membership in the `iSup` of a monotone sequence of intermediate fields. -/
private lemma mem_iSup_of_monotone (L_seq : ℕ → IntermediateField ℚ_[p] (PadicAlgCl p))
    (hmono : Monotone L_seq) (x : PadicAlgCl p) :
    x ∈ (⨆ n, L_seq n) ↔ ∃ n, x ∈ L_seq n := by
  constructor
  · intro hx
    let U : IntermediateField ℚ_[p] (PadicAlgCl p) :=
      { carrier := ⋃ n, (L_seq n : Set (PadicAlgCl p))
        add_mem' := by
          rintro a b ⟨_, ⟨n, rfl⟩, ha⟩ ⟨_, ⟨m, rfl⟩, hb⟩
          exact Set.mem_iUnion.mpr ⟨max n m, (L_seq (max n m)).add_mem
            (hmono (le_max_left n m) ha) (hmono (le_max_right n m) hb)⟩
        zero_mem' := Set.mem_iUnion.mpr ⟨0, (L_seq 0).zero_mem⟩
        mul_mem' := by
          rintro a b ⟨_, ⟨n, rfl⟩, ha⟩ ⟨_, ⟨m, rfl⟩, hb⟩
          exact Set.mem_iUnion.mpr ⟨max n m, (L_seq (max n m)).mul_mem
            (hmono (le_max_left n m) ha) (hmono (le_max_right n m) hb)⟩
        one_mem' := Set.mem_iUnion.mpr ⟨0, (L_seq 0).one_mem⟩
        inv_mem' := by
          rintro a ⟨_, ⟨n, rfl⟩, ha⟩
          exact Set.mem_iUnion.mpr ⟨n, (L_seq n).inv_mem ha⟩
        algebraMap_mem' := fun c => Set.mem_iUnion.mpr ⟨0, (L_seq 0).algebraMap_mem c⟩ }
    have hle : (⨆ n, L_seq n) ≤ U :=
      iSup_le fun n y hy => Set.mem_iUnion.mpr ⟨n, hy⟩
    exact Set.mem_iUnion.mp (hle hx)
  · rintro ⟨n, hxn⟩
    exact le_iSup L_seq n hxn

/-- Step F (Tychonoff compactness lifting in Krull topology). -/
private lemma mem_absUpperRam_sup_fixingSubgroup_of_tower
    {v : ℝ} (hv : -1 ≤ v)
    (M L_seq : ℕ → IntermediateField ℚ_[p] (PadicAlgCl p))
    [∀ n, FiniteDimensional ℚ_[p] ↥(M n)] [∀ n, IsGalois ℚ_[p] ↥(M n)]
    (hL_mono : Monotone L_seq)
    (hLM : ∀ n, L_seq n ≤ M n)
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (happrox : ∀ n, ∃ τn ∈ upperRamSet p (M n) v,
      ∀ x : PadicAlgCl p, ∀ hx : x ∈ L_seq n,
        ((τn ⟨x, hLM n hx⟩ : M n) : PadicAlgCl p) = σ x) :
    σ ∈ Subgroup.closure (absUpperRamSet p v) ⊔ (⨆ n, L_seq n).fixingSubgroup := by
  let I := FiniteGaloisIntermediateField ℚ_[p] (PadicAlgCl p)
  let L := ⨆ n, L_seq n
  let S : I → Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) := fun F =>
    {τ | τ.restrictNormal ↥F.toIntermediateField ∈ upperRamSet p F.toIntermediateField v ∧
      ∀ x : PadicAlgCl p, x ∈ F.toIntermediateField → x ∈ L → τ x = σ x}
  have hFL_bdd : ∀ F : I, ∃ N : ℕ, F.toIntermediateField ⊓ L ≤ L_seq N := by
    intro F
    have _ : FiniteDimensional ℚ_[p] ↥(F.toIntermediateField ⊓ L) := fd_of_le p inf_le_left
    let B := Module.finBasis ℚ_[p] ↥(F.toIntermediateField ⊓ L)
    have hmem_L : ∀ i, ∃ n, (B i : PadicAlgCl p) ∈ L_seq n := fun i =>
      (mem_iSup_of_monotone p L_seq hL_mono _).mp (B i).2.2
    choose fN hfN using hmem_L
    let N : ℕ := Finset.univ.sup fN
    refine ⟨N, ?_⟩
    intro x hx
    have hx_sub : (⟨x, hx⟩ : ↥(F.toIntermediateField ⊓ L)) =
        ∑ i, B.repr ⟨x, hx⟩ i • B i := (B.sum_repr ⟨x, hx⟩).symm
    have hx_val : x = ∑ i, (B.repr ⟨x, hx⟩ i) • (B i : PadicAlgCl p) := by
      have h1 := congr_arg Subtype.val hx_sub
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      exact h1
    rw [hx_val]
    refine Submodule.sum_mem (L_seq N).toSubmodule fun i _ => ?_
    refine Submodule.smul_mem (L_seq N).toSubmodule _ ?_
    exact hL_mono (Finset.le_sup (Finset.mem_univ i)) (hfN i)
  have hS_closed : ∀ F : I, IsClosed (S F) := by
    intro F
    have hcont : Continuous (AlgEquiv.restrictNormalHom (F := ℚ_[p]) (K₁ := PadicAlgCl p)
        ↥F.toIntermediateField) :=
      InfiniteGalois.restrictNormalHom_continuous F.toIntermediateField
    have _ : DiscreteTopology (↥F.toIntermediateField ≃ₐ[ℚ_[p]] ↥F.toIntermediateField) :=
      krullTopology_discreteTopology_of_finiteDimensional ℚ_[p] ↥F.toIntermediateField
    let T : Set (↥F.toIntermediateField ≃ₐ[ℚ_[p]] ↥F.toIntermediateField) :=
      {ρ | ρ ∈ upperRamSet p F.toIntermediateField v ∧
        ∀ x : F.toIntermediateField, (x : PadicAlgCl p) ∈ L →
          ((ρ x : F.toIntermediateField) : PadicAlgCl p) = σ x}
    have hpre : S F = (AlgEquiv.restrictNormalHom ↥F.toIntermediateField) ⁻¹' T := by
      ext τ
      simp only [S, T, Set.mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun x hxL => ?_⟩
        have hc : ((τ.restrictNormal ↥F.toIntermediateField x : F.toIntermediateField) :
            PadicAlgCl p) = τ (x : PadicAlgCl p) :=
          AlgEquiv.restrictNormal_commutes τ ↥F.toIntermediateField x
        exact hc.trans (h2 x.1 x.2 hxL)
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun x hxF hxL => ?_⟩
        have hc : ((τ.restrictNormal ↥F.toIntermediateField ⟨x, hxF⟩ : F.toIntermediateField) :
            PadicAlgCl p) = τ x :=
          AlgEquiv.restrictNormal_commutes τ ↥F.toIntermediateField ⟨x, hxF⟩
        exact hc.symm.trans (h2 ⟨x, hxF⟩ hxL)
    rw [hpre]
    exact (isClosed_discrete T).preimage hcont
  have hS_nonempty : ∀ F : I, (S F).Nonempty := by
    intro F
    rcases hFL_bdd F with ⟨N, hN⟩
    let F' : IntermediateField ℚ_[p] (PadicAlgCl p) := F.toIntermediateField ⊔ M N
    have _ : FiniteDimensional ℚ_[p] ↥F' := IntermediateField.finiteDimensional_sup _ _
    have _ : IsGalois ℚ_[p] ↥F' := inferInstance
    rcases happrox N with ⟨τN, hτN, hτN_eq⟩
    have hMF' : M N ≤ F' := le_sup_right
    have hFF' : F.toIntermediateField ≤ F' := le_sup_left
    have hmem_im : τN ∈ resGalHom p hMF' '' upperRamSet p F' v := by
      rw [resGalHom_image_upperRamSet p hMF' hv]; exact hτN
    rcases hmem_im with ⟨τ', hτ', hτ'_res⟩
    let τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p := τ'.liftNormal (PadicAlgCl p)
    refine ⟨τ, ?_, ?_⟩
    · have hresF : τ.restrictNormal ↥F.toIntermediateField = resGalHom p hFF' τ' := by
        ext x
        have hc1 : ((τ.restrictNormal ↥F.toIntermediateField x : F.toIntermediateField) :
            PadicAlgCl p) = τ (x : PadicAlgCl p) :=
          AlgEquiv.restrictNormal_commutes τ ↥F.toIntermediateField x
        have hc2 : τ (x : PadicAlgCl p) =
            ((τ' (IntermediateField.inclusion hFF' x) : F') : PadicAlgCl p) :=
          τ'.liftNormal_commutes (PadicAlgCl p) (IntermediateField.inclusion hFF' x)
        have hc3 := resGalHom_apply p hFF' τ' x
        exact hc1.trans (hc2.trans hc3.symm)
      rw [hresF, ← resGalHom_image_upperRamSet p hFF' hv]
      exact ⟨τ', hτ', rfl⟩
    · intro x hxF hxL
      have hxLN : x ∈ L_seq N := hN ⟨hxF, hxL⟩
      have hxMN : x ∈ M N := hLM N hxLN
      have hc2 : τ x = ((τ' (⟨x, hMF' hxMN⟩ : F') : F') : PadicAlgCl p) :=
        τ'.liftNormal_commutes (PadicAlgCl p) (⟨x, hMF' hxMN⟩ : F')
      have hc3 := resGalHom_apply p hMF' τ' ⟨x, hxMN⟩
      rw [hτ'_res] at hc3
      exact hc2.trans (hc3.symm.trans (hτN_eq x hxLN))
  have hS_dir : Directed (· ⊇ ·) S := by
    intro F₁ F₂
    let F₃ : I := F₁ ⊔ F₂
    have h13 : F₁.toIntermediateField ≤ F₃.toIntermediateField := le_sup_left
    have h23 : F₂.toIntermediateField ≤ F₃.toIntermediateField := le_sup_right
    refine ⟨F₃, ?_, ?_⟩
    · intro τ ⟨hτ3, hτeq⟩
      refine ⟨?_, fun x hx1 hxL => hτeq x (h13 hx1) hxL⟩
      have hres : τ.restrictNormal ↥F₁.toIntermediateField =
          resGalHom p h13 (τ.restrictNormal ↥F₃.toIntermediateField) := by
        ext x
        have hc1 : ((τ.restrictNormal ↥F₁.toIntermediateField x : F₁.toIntermediateField) :
            PadicAlgCl p) = τ (x : PadicAlgCl p) :=
          AlgEquiv.restrictNormal_commutes τ ↥F₁.toIntermediateField x
        have hc2 := resGalHom_apply p h13 (τ.restrictNormal ↥F₃.toIntermediateField) x
        have hc3 : ((τ.restrictNormal ↥F₃.toIntermediateField
            (IntermediateField.inclusion h13 x) : F₃.toIntermediateField) : PadicAlgCl p) =
            τ (x : PadicAlgCl p) :=
          AlgEquiv.restrictNormal_commutes τ ↥F₃.toIntermediateField
            (IntermediateField.inclusion h13 x)
        exact hc1.trans (hc3.symm.trans hc2.symm)
      rw [hres, ← resGalHom_image_upperRamSet p h13 hv]
      exact ⟨_, hτ3, rfl⟩
    · intro τ ⟨hτ3, hτeq⟩
      refine ⟨?_, fun x hx2 hxL => hτeq x (h23 hx2) hxL⟩
      have hres : τ.restrictNormal ↥F₂.toIntermediateField =
          resGalHom p h23 (τ.restrictNormal ↥F₃.toIntermediateField) := by
        ext x
        have hc1 : ((τ.restrictNormal ↥F₂.toIntermediateField x : F₂.toIntermediateField) :
            PadicAlgCl p) = τ (x : PadicAlgCl p) :=
          AlgEquiv.restrictNormal_commutes τ ↥F₂.toIntermediateField x
        have hc2 := resGalHom_apply p h23 (τ.restrictNormal ↥F₃.toIntermediateField) x
        have hc3 : ((τ.restrictNormal ↥F₃.toIntermediateField
            (IntermediateField.inclusion h23 x) : F₃.toIntermediateField) : PadicAlgCl p) =
            τ (x : PadicAlgCl p) :=
          AlgEquiv.restrictNormal_commutes τ ↥F₃.toIntermediateField
            (IntermediateField.inclusion h23 x)
        exact hc1.trans (hc3.symm.trans hc2.symm)
      rw [hres, ← resGalHom_image_upperRamSet p h23 hv]
      exact ⟨_, hτ3, rfl⟩
  have _ : Nonempty I := ⟨⊥⟩
  obtain ⟨τ, hτ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hS_dir hS_nonempty (fun F => (hS_closed F).isCompact) hS_closed
  rw [Set.mem_iInter] at hτ
  have hτ_mem : τ ∈ absUpperRamSet p v := by
    intro F _ _
    let FI : I := ⟨F⟩
    exact (hτ FI).1
  have hfix : τ⁻¹ * σ ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hxL
    rcases (mem_iSup_of_monotone p L_seq hL_mono _).mp hxL with ⟨n, hxn⟩
    let MI : I := ⟨M n⟩
    have hτx : τ x = σ x := (hτ MI).2 x (hLM n hxn) hxL
    change τ⁻¹ (σ x) = x
    rw [← hτx]
    exact τ.symm_apply_apply x
  have hprod : σ = τ * (τ⁻¹ * σ) := by group
  rw [hprod]
  exact Subgroup.mul_mem _
    (Subgroup.mem_sup_left (Subgroup.subset_closure hτ_mem))
    (Subgroup.mem_sup_right hfix)

end RamificationAndHerbrand

section Counterexample

variable (p : ℕ) [hp : Fact p.Prime]

private instance fact_bot_le (F : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Fact ((⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) ≤ F) := ⟨bot_le⟩

private instance kF_finite_inst (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] : Finite (kF p F) := kF_finite p F

private lemma ramIdx_bot : ramIdx p ⊥ = 1 := by
  have hdvd := ramIdx_dvd_finrank p ⊥
  rw [IntermediateField.finrank_bot] at hdvd
  exact Nat.dvd_one.mp hdvd

private lemma finrank_mul_relDeg {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥E] [FiniteDimensional ℚ_[p] ↥F] (hEF : E ≤ F) :
    Module.finrank ℚ_[p] ↥E * relDeg p hEF = Module.finrank ℚ_[p] ↥F := by
  have : Fact (E ≤ F) := ⟨hEF⟩
  exact Module.finrank_mul_finrank ℚ_[p] ↥E ↥F

private lemma relDeg_bot (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] ↥F] :
    relDeg p (bot_le : (⊥ : IntermediateField _ _) ≤ F) = Module.finrank ℚ_[p] ↥F := by
  have hmul := finrank_mul_relDeg p (bot_le : (⊥ : IntermediateField _ _) ≤ F)
  rwa [IntermediateField.finrank_bot, one_mul] at hmul

private lemma primRoot_pow_mod {R : Type*} [CommMonoid R] {ζ : R} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (k : ℕ) : ζ ^ (k % m) = ζ ^ k := by
  have hdiv : m * (k / m) + k % m = k := Nat.div_add_mod k m
  conv_rhs => rw [← hdiv, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

private lemma zmod_val_cast_of_dvd {m n : ℕ} [NeZero m] [NeZero n] (hdvd : m ∣ n) (x : ZMod n) :
    (x.cast : ZMod m).val = x.val % m := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ZMod.cast_natCast hdvd, ZMod.val_natCast]

/-! ### 4.1 Primitive roots of unity and cyclotomic splitting fields -/

private lemma exists_primitiveRoot_padicAlgCl (m : ℕ) (hm : 0 < m) :
    ∃ ζ : PadicAlgCl p, IsPrimitiveRoot ζ m := by
  have hdeg : (Polynomial.cyclotomic m (PadicAlgCl p)).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic]
    have hpos : 0 < m.totient := Nat.totient_pos.mpr hm
    exact_mod_cast hpos.ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic m (PadicAlgCl p)) hdeg
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff_charZero hm).mp hζ⟩

private lemma norm_eq_one_of_pow_eq_one {z : PadicAlgCl p} {m : ℕ} (hm : 0 < m)
    (hz : z ^ m = 1) : ‖z‖ = 1 := by
  have hpow : ‖z‖ ^ m = 1 := by rw [← norm_pow, hz, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖z‖ ^ m < 1 := by
      rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
      · rw [← h0, zero_pow hm.ne']; exact zero_lt_one
      · exact pow_lt_one₀ (norm_nonneg z) hlt hm.ne'
    linarith
  · have : 1 < ‖z‖ ^ m := one_lt_pow₀ hgt hm.ne'
    linarith

private lemma norm_pow_sub_one_le {z : PadicAlgCl p} (hz : ‖z‖ ≤ 1) (k : ℕ) :
    ‖z ^ k - 1‖ ≤ ‖z - 1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : z ^ (k + 1) - 1 = z * (z ^ k - 1) + (z - 1) := by ring
    rw [hsplit]
    refine (PadicAlgCl.isNonarchimedean p _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans (by simpa using ih)

private lemma norm_primitiveRoot_prime_pow_sub_one {m : ℕ} {ζ : PadicAlgCl p}
    (hζ : IsPrimitiveRoot ζ (p ^ (m + 1))) :
    ‖ζ - 1‖ = (p : ℝ) ^ (-(1 : ℝ) / (((p - 1) * p ^ m : ℕ) : ℝ)) := by
  have hpm_pos : 0 < p ^ (m + 1) := pow_pos hp.out.pos _
  have hζ_norm : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one p hpm_pos hζ.pow_eq_one
  have hsame : ∀ r ∈ primitiveRoots (p ^ (m + 1)) (PadicAlgCl p), ‖1 - r‖ = ‖ζ - 1‖ := by
    intro r hr
    have hr_prim : IsPrimitiveRoot r (p ^ (m + 1)) :=
      (mem_primitiveRoots hpm_pos).mp hr
    have hr_norm : ‖r‖ = 1 := norm_eq_one_of_pow_eq_one p hpm_pos hr_prim.pow_eq_one
    obtain ⟨a, _, ha⟩ := hζ.eq_pow_of_pow_eq_one hr_prim.pow_eq_one
    obtain ⟨b, _, hb⟩ := hr_prim.eq_pow_of_pow_eq_one hζ.pow_eq_one
    have h1 : ‖r - 1‖ ≤ ‖ζ - 1‖ := by
      rw [← ha]; exact norm_pow_sub_one_le p hζ_norm.le a
    have h2 : ‖ζ - 1‖ ≤ ‖r - 1‖ := by
      rw [← hb]; exact norm_pow_sub_one_le p hr_norm.le b
    rw [show (1 - r : PadicAlgCl p) = -(r - 1) by ring, norm_neg]
    exact le_antisymm h1 h2
  have hprod : ∏ r ∈ primitiveRoots (p ^ (m + 1)) (PadicAlgCl p), (1 - r) =
      (p : PadicAlgCl p) := by
    have h1 := congr_arg (Polynomial.eval (1 : PadicAlgCl p))
      (Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      at h1
    rw [← h1, Polynomial.cyclotomic_prime_pow_eq_geom_sum hp.out, Polynomial.eval_finsetSum]
    simp
  have hnorm_p : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := norm_prime_padicAlgCl p
  have hcard : (primitiveRoots (p ^ (m + 1)) (PadicAlgCl p)).card = (p - 1) * p ^ m := by
    rw [hζ.card_primitiveRoots, Nat.totient_prime_pow hp.out (Nat.succ_pos m), Nat.succ_sub_one]
    ring
  have hd_pos : 0 < (p - 1) * p ^ m :=
    mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) (pow_pos hp.out.pos _)
  have hpow_eq : ‖ζ - 1‖ ^ ((p - 1) * p ^ m) = (p : ℝ)⁻¹ := by
    rw [← hnorm_p, ← hprod, norm_prod, Finset.prod_congr rfl hsame, Finset.prod_const, hcard]
  have hrhs_pow : ((p : ℝ) ^ (-(1 : ℝ) / (((p - 1) * p ^ m : ℕ) : ℝ))) ^ ((p - 1) * p ^ m) =
      (p : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (prime_pos_real p).le]
    have hd_ne : (((p - 1) * p ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    rw [div_mul_cancel₀ _ hd_ne, Real.rpow_neg_one]
  have hnonneg : 0 ≤ (p : ℝ) ^ (-(1 : ℝ) / (((p - 1) * p ^ m : ℕ) : ℝ)) :=
    Real.rpow_nonneg (prime_pos_real p).le _
  exact (pow_left_inj₀ (norm_nonneg _) hnonneg hd_pos.ne').mp (hpow_eq.trans hrhs_pow.symm)

private lemma isSplittingField_adjoin_primitiveRoot {m : ℕ} (hm : 0 < m) {ω : PadicAlgCl p}
    (hω : IsPrimitiveRoot ω m) :
    Polynomial.IsSplittingField ℚ_[p] ↥(ℚ_[p]⟮ω⟯) (Polynomial.X ^ m - 1) := by
  let F := ℚ_[p]⟮ω⟯
  let ωF : F := ⟨ω, IntermediateField.mem_adjoin_simple_self ℚ_[p] ω⟩
  have hωF_prim : IsPrimitiveRoot ωF m := by
    rw [IsPrimitiveRoot.iff_def] at hω ⊢
    refine ⟨Subtype.ext (by simpa [ωF] using hω.1), fun l hl => hω.2 l ?_⟩
    simpa [ωF] using congr_arg Subtype.val hl
  have hpoly : (Polynomial.X ^ m - 1 : ℚ_[p][X]).map (algebraMap ℚ_[p] ↥F) =
      ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (ωF ^ j)) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    have hmonL : (Polynomial.X ^ m - 1 : F[X]).Monic :=
      Polynomial.monic_X_pow_sub_C 1 hm.ne'
    have hmonR : (∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (ωF ^ j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hdegL : (Polynomial.X ^ m - 1 : F[X]).natDegree = m :=
      Polynomial.natDegree_X_pow_sub_C
    have hdegR : (∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (ωF ^ j))).natDegree = m := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one]
    have hdvd : (∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (ωF ^ j))) ∣
        (Polynomial.X ^ m - 1 : F[X]) := by
      have hpw : Pairwise fun a b : ℕ => a ∈ Finset.range m → b ∈ Finset.range m →
          IsCoprime (Polynomial.X - Polynomial.C (ωF ^ a))
            (Polynomial.X - Polynomial.C (ωF ^ b)) := by
        intro a b hab ha hb
        refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
        refine IsUnit.mk0 _ (sub_ne_zero.mpr fun heq => hab ?_)
        exact hωF_prim.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) heq
      have hprod_dvd : ∀ s : Finset ℕ, s ⊆ Finset.range m →
          (∏ j ∈ s, (Polynomial.X - Polynomial.C (ωF ^ j))) ∣ (Polynomial.X ^ m - 1 : F[X]) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s' ha ih =>
          rw [Finset.prod_insert ha]
          have ha_mem : a ∈ Finset.range m := hs (Finset.mem_insert_self a s')
          have ha_dvd : (Polynomial.X - Polynomial.C (ωF ^ a)) ∣ (Polynomial.X ^ m - 1 : F[X]) := by
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm,
              pow_mul, hωF_prim.pow_eq_one, one_pow, sub_self]
          have hcop : IsCoprime (Polynomial.X - Polynomial.C (ωF ^ a))
              (∏ j ∈ s', (Polynomial.X - Polynomial.C (ωF ^ j))) :=
            IsCoprime.prod_right fun j hj =>
              hpw (fun h => ha (h ▸ hj)) ha_mem (hs (Finset.mem_insert_of_mem hj))
          exact hcop.mul_dvd ha_dvd (ih fun x hx => hs (Finset.mem_insert_of_mem hx))
      exact hprod_dvd (Finset.range m) (Finset.Subset.refl _)
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonR hmonL hdvd (by rw [hdegL, hdegR])
  refine ⟨?_, ?_⟩
  · rw [hpoly]
    exact Polynomial.Splits.prod fun _ _ => Polynomial.Splits.X_sub_C _
  · rw [eq_top_iff]
    intro x _
    have hx_sub : x ∈ Algebra.adjoin ℚ_[p] ({ωF} : Set F) := by
      have h_int : IsIntegral ℚ_[p] ω := by
        refine ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm.ne', ?_⟩
        simp [hω.pow_eq_one]
      have h_alg : IsAlgebraic ℚ_[p] ω := h_int.isAlgebraic
      have htop : (ℚ_[p]⟮ω⟯).toSubalgebra = Algebra.adjoin ℚ_[p] ({ω} : Set (PadicAlgCl p)) :=
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_alg
      have hx_mem : (x : PadicAlgCl p) ∈ Algebra.adjoin ℚ_[p] ({ω} : Set (PadicAlgCl p)) := by
        rw [← htop]; exact x.2
      have hmap : (Algebra.adjoin ℚ_[p] ({ωF} : Set F)).map F.val =
          Algebra.adjoin ℚ_[p] ({ω} : Set (PadicAlgCl p)) := by
        rw [AlgHom.map_adjoin, Set.image_singleton]; rfl
      rw [← hmap] at hx_mem
      rcases hx_mem with ⟨y, hy, hyx⟩
      have : y = x := Subtype.ext hyx
      rwa [← this]
    refine Algebra.adjoin_mono ?_ hx_sub
    rw [Set.singleton_subset_iff, Polynomial.mem_rootSet_of_ne]
    · simp [ωF, hωF_prim.pow_eq_one]
    · exact (Polynomial.monic_X_pow_sub_C (R := ℚ_[p]) 1 hm.ne').ne_zero

private lemma fd_and_galois_adjoin_primitiveRoot {m : ℕ} (hm : 0 < m) {ω : PadicAlgCl p}
    (hω : IsPrimitiveRoot ω m) :
    FiniteDimensional ℚ_[p] ↥(ℚ_[p]⟮ω⟯) ∧ IsGalois ℚ_[p] ↥(ℚ_[p]⟮ω⟯) := by
  have _ : Polynomial.IsSplittingField ℚ_[p] ↥(ℚ_[p]⟮ω⟯) (Polynomial.X ^ m - 1) :=
    isSplittingField_adjoin_primitiveRoot p hm hω
  have _ : FiniteDimensional ℚ_[p] ↥(ℚ_[p]⟮ω⟯) :=
    Polynomial.IsSplittingField.finiteDimensional ↥(ℚ_[p]⟮ω⟯) (Polynomial.X ^ m - 1 : ℚ_[p][X])
  have _ : Normal ℚ_[p] ↥(ℚ_[p]⟮ω⟯) :=
    Normal.of_isSplittingField (Polynomial.X ^ m - 1 : ℚ_[p][X])
  exact ⟨inferInstance, IsGalois.mk⟩

/-! ### 4.2 Cyclotomic tower `cycF p n` and exact Herbrand values -/

private def cycExp (n : ℕ) : ℕ := if p = 2 then n + 2 else n + 1
private def cycQ : ℕ := if p = 2 then 4 else p
private def cycG : ℕ := 1 + cycQ p
private def cycE : ℕ := if p = 2 then 2 else p - 1

omit hp in
private lemma cycExp_succ (n : ℕ) : cycExp p (n + 1) = cycExp p n + 1 := by
  unfold cycExp; split_ifs <;> omega

omit hp in
private lemma cycExp_pos (n : ℕ) : 0 < cycExp p n := by
  unfold cycExp; split_ifs <;> omega

omit hp in
private lemma cycQ_mul_pow (n : ℕ) : cycQ p * p ^ n = p ^ cycExp p n := by
  unfold cycQ cycExp
  split_ifs with h
  · subst h; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, add_comm]
  · rw [pow_succ']

omit hp in
private lemma cycE_mul_pow (n : ℕ) : cycE p * p ^ n = (p - 1) * p ^ (cycExp p n - 1) := by
  unfold cycE cycExp
  split_ifs with h
  · subst h; simp; ring
  · simp

private lemma neZero_cycQ : NeZero (cycQ p) := by
  unfold cycQ
  split_ifs
  · exact ⟨by norm_num⟩
  · exact ⟨hp.out.ne_zero⟩

private lemma cycE_pos : 0 < cycE p := by
  unfold cycE
  split_ifs
  · norm_num
  · exact Nat.sub_pos_of_lt hp.out.one_lt

private lemma totient_cycExp (n : ℕ) : (p ^ cycExp p n).totient = cycE p * p ^ n := by
  rw [Nat.totient_prime_pow hp.out (cycExp_pos p n), cycE_mul_pow, mul_comm]

private lemma neZero_pow_cycExp (n : ℕ) : NeZero (p ^ cycExp p n) :=
  ⟨(pow_pos hp.out.pos _).ne'⟩

private lemma neZero_pow_n (n : ℕ) : NeZero (p ^ n) :=
  ⟨(pow_pos hp.out.pos _).ne'⟩

private lemma cycRoot_step (n : ℕ) (ζ : PadicAlgCl p)
    (hζ : IsPrimitiveRoot ζ (p ^ cycExp p n)) :
    ∃ z : PadicAlgCl p, IsPrimitiveRoot z (p ^ cycExp p (n + 1)) ∧ z ^ p = ζ := by
  have hdeg : (Polynomial.X ^ p - Polynomial.C ζ).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C hp.out.pos]
    exact_mod_cast hp.out.ne_zero
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - Polynomial.C ζ) hdeg
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hz
  refine ⟨z, ?_, hz⟩
  rw [IsPrimitiveRoot.iff_def, cycExp_succ]
  refine ⟨?_, ?_⟩
  · rw [pow_succ', pow_mul, hz, hζ.pow_eq_one]
  · intro l hl
    have h1 : ζ ^ l = 1 := by rw [← hz, ← pow_mul, mul_comm, pow_mul, hl, one_pow]
    have hdvd1 : p ^ cycExp p n ∣ l := hζ.dvd_of_pow_eq_one l h1
    have hp_dvd : p ∣ l := dvd_trans (dvd_pow_self p (cycExp_pos p n).ne') hdvd1
    rcases hp_dvd with ⟨q, rfl⟩
    have h2 : ζ ^ q = 1 := by rw [← hz, ← pow_mul, hl]
    have hdvd2 : p ^ cycExp p n ∣ q := hζ.dvd_of_pow_eq_one q h2
    rw [pow_succ']
    exact mul_dvd_mul_left p hdvd2

private noncomputable def cycRootPair :
    ∀ n : ℕ, { ζ : PadicAlgCl p // IsPrimitiveRoot ζ (p ^ cycExp p n) }
  | 0 =>
    let h := exists_primitiveRoot_padicAlgCl p (p ^ cycExp p 0) (pow_pos hp.out.pos _)
    ⟨Classical.choose h, Classical.choose_spec h⟩
  | n + 1 =>
    let prev := cycRootPair n
    let h := cycRoot_step p n prev.1 prev.2
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩

private noncomputable def cycRoot (n : ℕ) : PadicAlgCl p := (cycRootPair p n).1

private lemma cycRoot_prim (n : ℕ) : IsPrimitiveRoot (cycRoot p n) (p ^ cycExp p n) :=
  (cycRootPair p n).2

private lemma cycRoot_pow_p (n : ℕ) : (cycRoot p (n + 1)) ^ p = cycRoot p n :=
  (Classical.choose_spec (cycRoot_step p n (cycRootPair p n).1 (cycRootPair p n).2)).2

private noncomputable def cycF (n : ℕ) : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  ℚ_[p]⟮cycRoot p n⟯

private instance cycF_fd (n : ℕ) : FiniteDimensional ℚ_[p] ↥(cycF p n) :=
  (fd_and_galois_adjoin_primitiveRoot p (pow_pos hp.out.pos _) (cycRoot_prim p n)).1

private instance cycF_galois (n : ℕ) : IsGalois ℚ_[p] ↥(cycF p n) :=
  (fd_and_galois_adjoin_primitiveRoot p (pow_pos hp.out.pos _) (cycRoot_prim p n)).2

private lemma cycF_le_succ (n : ℕ) : cycF p n ≤ cycF p (n + 1) := by
  rw [cycF, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  rw [← cycRoot_pow_p p n]
  exact (cycF p (n + 1)).toSubalgebra.pow_mem (IntermediateField.mem_adjoin_simple_self ℚ_[p] _) p

private lemma cycF_mono : Monotone (cycF p) :=
  monotone_nat_of_le_succ (cycF_le_succ p)

private noncomputable def cycPi (n : ℕ) : cycF p n :=
  ⟨cycRoot p n - 1, (cycF p n).sub_mem (IntermediateField.mem_adjoin_simple_self ℚ_[p] _)
    (cycF p n).one_mem⟩

private lemma cycPi_ne_zero (n : ℕ) : cycPi p n ≠ 0 := by
  intro h
  have h1 : cycRoot p n = 1 := sub_eq_zero.mp (congr_arg Subtype.val h)
  have hdvd : p ^ cycExp p n ∣ 1 := (cycRoot_prim p n).dvd_of_pow_eq_one 1 (by simp [h1])
  have hge : 2 ≤ p ^ cycExp p n :=
    le_trans hp.out.two_le (Nat.le_self_pow (cycExp_pos p n).ne' p)
  exact absurd (Nat.le_of_dvd one_pos hdvd) (by omega)

private lemma cycF_spec (n : ℕ) :
    ramIdx p (cycF p n) = cycE p * p ^ n ∧
    Module.finrank ℚ_[p] ↥(cycF p n) = cycE p * p ^ n ∧
    valF p (cycF p n) (cycPi p n) = 1 ∧
    lowerRamSet p (cycF p n) 0 = Set.univ := by
  have hdeg_le : Module.finrank ℚ_[p] ↥(cycF p n) ≤ cycE p * p ^ n := by
    have h_int : IsIntegral ℚ_[p] (cycRoot p n) :=
      Algebra.IsIntegral.isIntegral (cycRoot p n)
    have hroot : Polynomial.aeval (cycRoot p n)
        (Polynomial.cyclotomic (p ^ cycExp p n) ℚ_[p]) = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
      exact (cycRoot_prim p n).isRoot_cyclotomic (pow_pos hp.out.pos _)
    have hdvd := minpoly.dvd ℚ_[p] (cycRoot p n) hroot
    have hle := Polynomial.natDegree_le_of_dvd hdvd
      (Polynomial.cyclotomic_ne_zero (p ^ cycExp p n) ℚ_[p])
    rw [Polynomial.natDegree_cyclotomic, totient_cycExp p n] at hle
    rw [cycF, IntermediateField.adjoin.finrank h_int]
    exact hle
  have hpi_norm : ‖((cycPi p n : cycF p n) : PadicAlgCl p)‖ =
      (p : ℝ) ^ (-(1 : ℝ) / ((cycE p * p ^ n : ℕ) : ℝ)) := by
    have hprim : IsPrimitiveRoot (cycRoot p n) (p ^ ((cycExp p n - 1) + 1)) := by
      have : cycExp p n - 1 + 1 = cycExp p n := Nat.sub_add_cancel (cycExp_pos p n)
      rw [this]; exact cycRoot_prim p n
    have h1 := norm_primitiveRoot_prime_pow_sub_one p hprim
    rwa [← cycE_mul_pow p n] at h1
  have hpi_val_eq := norm_eq_rpow_valF p (cycF p n) (cycPi_ne_zero p n)
  rw [hpi_norm] at hpi_val_eq
  have hexp_eq : -(1 : ℝ) / ((cycE p * p ^ n : ℕ) : ℝ) =
      -(valF p (cycF p n) (cycPi p n) : ℝ) / (ramIdx p (cycF p n) : ℝ) :=
    (Real.rpow_right_inj (prime_pos_real p) (prime_one_lt_real p).ne').mp hpi_val_eq
  have hd_pos : 0 < cycE p * p ^ n := by
    rw [cycE_mul_pow]; exact mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) (pow_pos hp.out.pos _)
  have he_pos : 0 < ramIdx p (cycF p n) := ramIdx_pos p (cycF p n)
  have hmul_r : (ramIdx p (cycF p n) : ℝ) =
      (valF p (cycF p n) (cycPi p n) : ℝ) * ((cycE p * p ^ n : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) < ((cycE p * p ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr hd_pos
    have h2 : (0 : ℝ) < (ramIdx p (cycF p n) : ℝ) := Nat.cast_pos.mpr he_pos
    field_simp [h1.ne', h2.ne'] at hexp_eq
    linarith
  have hmul_z : (ramIdx p (cycF p n) : ℤ) =
      valF p (cycF p n) (cycPi p n) * ((cycE p * p ^ n : ℕ) : ℤ) := by
    exact_mod_cast hmul_r
  have hval_pos : 1 ≤ valF p (cycF p n) (cycPi p n) := by nlinarith
  have hram_ge : cycE p * p ^ n ≤ ramIdx p (cycF p n) := by
    have hz : ((cycE p * p ^ n : ℕ) : ℤ) ≤ (ramIdx p (cycF p n) : ℤ) := by nlinarith
    exact_mod_cast hz
  have hef := ramIdx_mul_inertiaDeg_eq_relDeg p (bot_le : (⊥ : IntermediateField _ _) ≤ cycF p n)
  rw [ramIdx_bot p, Nat.div_one, relDeg_bot p] at hef
  have hf_pos : 0 < inertiaDeg p (bot_le : (⊥ : IntermediateField _ _) ≤ cycF p n) := by
    have : Fact ((⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) ≤ cycF p n) := ⟨bot_le⟩
    exact Module.finrank_pos
  have hram_le : ramIdx p (cycF p n) ≤ Module.finrank ℚ_[p] ↥(cycF p n) := by nlinarith
  have hram_eq : ramIdx p (cycF p n) = cycE p * p ^ n := le_antisymm (hram_le.trans hdeg_le) hram_ge
  have hfin_eq : Module.finrank ℚ_[p] ↥(cycF p n) = cycE p * p ^ n :=
    le_antisymm hdeg_le (hram_eq ▸ hram_le)
  have hval_eq : valF p (cycF p n) (cycPi p n) = 1 := by
    have hd_z : (0 : ℤ) < ((cycE p * p ^ n : ℕ) : ℤ) := Nat.cast_pos.mpr hd_pos
    rw [hram_eq] at hmul_z; nlinarith
  have hG0_univ : lowerRamSet p (cycF p n) 0 = Set.univ := by
    have hcard_G0 := card_relInertia_eq p (bot_le : (⊥ : IntermediateField _ _) ≤ cycF p n)
    have hrel_top : relGalSubgroup p (bot_le : (⊥ : IntermediateField _ _) ≤ cycF p n) = ⊤ := by
      ext σ; simp only [Subgroup.mem_top, iff_true, relGalSubgroup, Subgroup.mem_mk]
      intro x
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp x.2
      apply Subtype.ext
      have hx : IntermediateField.inclusion (bot_le : (⊥ : IntermediateField _ _) ≤ cycF p n) x =
          algebraMap ℚ_[p] ↥(cycF p n) c := Subtype.ext hc.symm
      rw [hx, σ.commutes]
    rw [hrel_top, top_inf_eq, ramIdx_bot, Nat.div_one, hram_eq] at hcard_G0
    have hcard_all : Nat.card (cycF p n ≃ₐ[ℚ_[p]] cycF p n) = cycE p * p ^ n := by
      rw [IsGalois.card_aut_eq_finrank, hfin_eq]
    have htop : lowerRamGroup p (cycF p n) 0 = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [hcard_G0, hcard_all]
    ext σ
    simp only [Set.mem_univ, iff_true]
    have : σ ∈ lowerRamGroup p (cycF p n) 0 := by rw [htop]; trivial
    exact this
  exact ⟨hram_eq, hfin_eq, hval_eq, hG0_univ⟩

private lemma cycF_gal_exists_unit (n : ℕ) (σ : cycF p n ≃ₐ[ℚ_[p]] cycF p n) :
    ∃! u : (ZMod (p ^ cycExp p n))ˣ,
      ((σ ⟨cycRoot p n, IntermediateField.mem_adjoin_simple_self ℚ_[p] _⟩ : cycF p n) :
        PadicAlgCl p) = (cycRoot p n) ^ (u : ZMod (p ^ cycExp p n)).val := by
  have _ : NeZero (p ^ cycExp p n) := neZero_pow_cycExp p n
  set ζ := cycRoot p n
  have hζ := cycRoot_prim p n
  set ζF : cycF p n := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ_[p] _⟩
  have hσ_prim : IsPrimitiveRoot ((σ ζF : cycF p n) : PadicAlgCl p) (p ^ cycExp p n) := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun l hl => ?_⟩
    · have h1 : σ (ζF ^ (p ^ cycExp p n)) = σ 1 := by
        congr 1; apply Subtype.ext; simpa [ζF] using hζ.pow_eq_one
      rw [map_pow, map_one] at h1
      simpa using congr_arg Subtype.val h1
    · have h1 : σ (ζF ^ l) = σ 1 := by
        rw [map_pow, map_one]; apply Subtype.ext; simpa using hl
      have h2 : ζF ^ l = 1 := σ.injective h1
      exact hζ.dvd_of_pow_eq_one l (by simpa [ζF] using congr_arg Subtype.val h2)
  obtain ⟨a, ha_lt, ha_eq⟩ := hζ.eq_pow_of_pow_eq_one hσ_prim.pow_eq_one
  have hcop : Nat.Coprime a (p ^ cycExp p n) := by
    rw [← ha_eq] at hσ_prim
    exact (hζ.pow_iff_coprime (pow_pos hp.out.pos _) a).mp hσ_prim
  let u : (ZMod (p ^ cycExp p n))ˣ := ZMod.unitOfCoprime a hcop
  have hu_val : (u : ZMod (p ^ cycExp p n)).val = a := by
    change ((a : ZMod (p ^ cycExp p n))).val = a
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt]
  refine ⟨u, ?_, ?_⟩
  · dsimp only; rw [hu_val, ha_eq]
  · intro v hv
    apply Units.ext
    have hv_lt : (v : ZMod (p ^ cycExp p n)).val < p ^ cycExp p n := ZMod.val_lt _
    have hpow : ζ ^ (v : ZMod (p ^ cycExp p n)).val = ζ ^ a := by rw [← hv, ← ha_eq]
    have hval_eq : (v : ZMod (p ^ cycExp p n)).val = a := hζ.pow_inj hv_lt ha_lt hpow
    rw [← ZMod.natCast_zmod_val (v : ZMod (p ^ cycExp p n)), hval_eq,
      ← hu_val, ZMod.natCast_zmod_val]

private noncomputable def cycGalHom (n : ℕ) :
    (cycF p n ≃ₐ[ℚ_[p]] cycF p n) →* (ZMod (p ^ cycExp p n))ˣ where
  toFun σ := Classical.choose (cycF_gal_exists_unit p n σ)
  map_one' := by
    have _ : NeZero (p ^ cycExp p n) := neZero_pow_cycExp p n
    have hspec := Classical.choose_spec (cycF_gal_exists_unit p n 1)
    symm
    refine hspec.2 1 ?_
    have hlt : 1 < p ^ cycExp p n :=
      lt_of_lt_of_le hp.out.one_lt (Nat.le_self_pow (cycExp_pos p n).ne' p)
    have _ : Fact (1 < p ^ cycExp p n) := ⟨hlt⟩
    have hv : ((1 : (ZMod (p ^ cycExp p n))ˣ) : ZMod (p ^ cycExp p n)).val = 1 := by
      rw [Units.val_one, ZMod.val_one]
    dsimp only
    rw [hv, pow_one]; rfl
  map_mul' σ τ := by
    have _ : NeZero (p ^ cycExp p n) := neZero_pow_cycExp p n
    have hσ := (Classical.choose_spec (cycF_gal_exists_unit p n σ)).1
    have hτ := (Classical.choose_spec (cycF_gal_exists_unit p n τ)).1
    have hστ := Classical.choose_spec (cycF_gal_exists_unit p n (σ * τ))
    symm
    refine hστ.2 (Classical.choose (cycF_gal_exists_unit p n σ) *
        Classical.choose (cycF_gal_exists_unit p n τ)) ?_
    set u := Classical.choose (cycF_gal_exists_unit p n σ)
    set v := Classical.choose (cycF_gal_exists_unit p n τ)
    set ζF : cycF p n := ⟨cycRoot p n, IntermediateField.mem_adjoin_simple_self ℚ_[p] _⟩
    have hτF : τ ζF = ζF ^ (v : ZMod (p ^ cycExp p n)).val := by
      apply Subtype.ext; simpa [ζF] using hτ
    have hmul_app : (((σ * τ) ζF : cycF p n) : PadicAlgCl p) =
        (cycRoot p n) ^ ((u : ZMod (p ^ cycExp p n)).val * (v : ZMod (p ^ cycExp p n)).val) := by
      change ((σ (τ ζF) : cycF p n) : PadicAlgCl p) = _
      rw [hτF, map_pow, IntermediateField.coe_pow, hσ, ← pow_mul]
    rw [hmul_app]
    have hmod : ((u * v : (ZMod (p ^ cycExp p n))ˣ) : ZMod (p ^ cycExp p n)).val =
        ((u : ZMod (p ^ cycExp p n)).val * (v : ZMod (p ^ cycExp p n)).val) % p ^ cycExp p n := by
      rw [Units.val_mul, ZMod.val_mul]
    rw [hmod, primRoot_pow_mod (cycRoot_prim p n)]

private lemma cycGalHom_apply_root (n : ℕ) (σ : cycF p n ≃ₐ[ℚ_[p]] cycF p n) :
    ((σ ⟨cycRoot p n, IntermediateField.mem_adjoin_simple_self ℚ_[p] _⟩ : cycF p n) :
      PadicAlgCl p) = (cycRoot p n) ^ (cycGalHom p n σ : ZMod (p ^ cycExp p n)).val :=
  (Classical.choose_spec (cycF_gal_exists_unit p n σ)).1

private lemma cycGalHom_bijective (n : ℕ) : Function.Bijective (cycGalHom p n) := by
  have _ : NeZero (p ^ cycExp p n) := neZero_pow_cycExp p n
  have hinj : Function.Injective (cycGalHom p n) := by
    intro σ τ hst
    set ζF : cycF p n := ⟨cycRoot p n, IntermediateField.mem_adjoin_simple_self ℚ_[p] _⟩
    have hagree : σ ζF = τ ζF := by
      apply Subtype.ext
      rw [cycGalHom_apply_root p n σ, cycGalHom_apply_root p n τ, hst]
    have h_alg : IsAlgebraic ℚ_[p] (cycRoot p n) := Algebra.IsAlgebraic.isAlgebraic _
    have hsub_top : Algebra.adjoin ℚ_[p] ({ζF} : Set (cycF p n)) = ⊤ := by
      rw [eq_top_iff]; intro x _
      have htop : (cycF p n).toSubalgebra =
          Algebra.adjoin ℚ_[p] ({cycRoot p n} : Set (PadicAlgCl p)) :=
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_alg
      have hx : (x : PadicAlgCl p) ∈ Algebra.adjoin ℚ_[p] ({cycRoot p n} : Set (PadicAlgCl p)) := by
        rw [← htop]; exact x.2
      have hmap : (Algebra.adjoin ℚ_[p] ({ζF} : Set (cycF p n))).map (cycF p n).val =
          Algebra.adjoin ℚ_[p] ({cycRoot p n} : Set (PadicAlgCl p)) := by
        rw [AlgHom.map_adjoin, Set.image_singleton]; rfl
      rw [← hmap] at hx
      rcases hx with ⟨y, hy, hyx⟩
      rwa [show x = y from Subtype.ext hyx.symm]
    refine AlgEquiv.ext fun x => ?_
    have hx : x ∈ Algebra.adjoin ℚ_[p] ({ζF} : Set (cycF p n)) := by rw [hsub_top]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro y hy; rw [Set.mem_singleton_iff.mp hy]; exact hagree
    · intro c; rw [σ.commutes, τ.commutes]
    · intro a b _ _ ha hb; rw [map_add, map_add, ha, hb]
    · intro a b _ _ ha hb; rw [map_mul, map_mul, ha, hb]
  have hcard : Nat.card (cycF p n ≃ₐ[ℚ_[p]] cycF p n) = Nat.card (ZMod (p ^ cycExp p n))ˣ := by
    rw [IsGalois.card_aut_eq_finrank, (cycF_spec p n).2.1, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, totient_cycExp p n]
  exact hinj.bijective_of_nat_card_le hcard.ge

private noncomputable def cycGalEquiv (n : ℕ) :
    (cycF p n ≃ₐ[ℚ_[p]] cycF p n) ≃* (ZMod (p ^ cycExp p n))ˣ :=
  MulEquiv.ofBijective (cycGalHom p n) (cycGalHom_bijective p n)

private lemma cycGalEquiv_apply_root (n : ℕ) (σ : cycF p n ≃ₐ[ℚ_[p]] cycF p n) :
    ((σ ⟨cycRoot p n, IntermediateField.mem_adjoin_simple_self ℚ_[p] _⟩ : cycF p n) :
      PadicAlgCl p) = (cycRoot p n) ^ (cycGalEquiv p n σ : ZMod (p ^ cycExp p n)).val :=
  cycGalHom_apply_root p n σ

private lemma cycGalEquiv_res (n : ℕ) (σ : cycF p (n + 1) ≃ₐ[ℚ_[p]] cycF p (n + 1)) :
    cycGalEquiv p n (resGalHom p (cycF_le_succ p n) σ) =
      ZMod.unitsMap (pow_dvd_pow p (by rw [cycExp_succ]; omega)) (cycGalEquiv p (n + 1) σ) := by
  have _ : NeZero (p ^ cycExp p n) := neZero_pow_cycExp p n
  have _ : NeZero (p ^ cycExp p (n + 1)) := neZero_pow_cycExp p (n + 1)
  have hspec := Classical.choose_spec (cycF_gal_exists_unit p n (resGalHom p (cycF_le_succ p n) σ))
  change Classical.choose _ = _
  symm
  refine hspec.2 _ ?_
  set ζn : cycF p n := ⟨cycRoot p n, IntermediateField.mem_adjoin_simple_self ℚ_[p] _⟩
  set ζn1 : cycF p (n + 1) := ⟨cycRoot p (n + 1), IntermediateField.mem_adjoin_simple_self ℚ_[p] _⟩
  rw [resGalHom_apply p (cycF_le_succ p n) σ ζn]
  have hinc : IntermediateField.inclusion (cycF_le_succ p n) ζn = ζn1 ^ p := by
    apply Subtype.ext; simpa [ζn, ζn1] using (cycRoot_pow_p p n).symm
  rw [hinc, map_pow, IntermediateField.coe_pow, cycGalEquiv_apply_root p (n + 1) σ,
    ← pow_mul, mul_comm, pow_mul, cycRoot_pow_p p n]
  have hdvd : p ^ cycExp p n ∣ p ^ cycExp p (n + 1) :=
    pow_dvd_pow p (by rw [cycExp_succ]; omega)
  have hval_mod : ((ZMod.unitsMap hdvd (cycGalEquiv p (n + 1) σ) :
      (ZMod (p ^ cycExp p n))ˣ) : ZMod (p ^ cycExp p n)).val =
      (cycGalEquiv p (n + 1) σ : ZMod (p ^ cycExp p (n + 1))).val % p ^ cycExp p n := by
    rw [ZMod.unitsMap_val, zmod_val_cast_of_dvd hdvd]
  rw [hval_mod, primRoot_pow_mod (cycRoot_prim p n)]

private lemma cycF_lowerRamSet_eq_ker (n j k : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ cycExp p n - 1)
    (hk1 : p ^ (j - 1) ≤ k) (hk2 : k < p ^ j) :
    lowerRamSet p (cycF p n) (k : ℝ) =
      {σ | ZMod.unitsMap (pow_dvd_pow p (by omega : j ≤ cycExp p n))
        (cycGalEquiv p n σ) = 1} := by
  have _ : NeZero (p ^ cycExp p n) := neZero_pow_cycExp p n
  have _ : NeZero (p ^ j) := ⟨(pow_pos hp.out.pos _).ne'⟩
  have hspec := cycF_spec p n
  have hdvd_j : p ^ j ∣ p ^ cycExp p n := pow_dvd_pow p (by omega : j ≤ cycExp p n)
  ext σ
  have hσ0 : σ ∈ lowerRamSet p (cycF p n) 0 := by rw [hspec.2.2.2]; trivial
  rw [mem_lowerRamSet_iff_valF_uniformizer p (cycF p n) (cycPi_ne_zero p n) hspec.2.2.1 hσ0]
  by_cases hσ1 : σ = 1
  · subst hσ1; simp
  · simp only [hσ1, false_or]
    set u := cycGalEquiv p n σ
    set a := (u : ZMod (p ^ cycExp p n)).val
    have ha_lt : a < p ^ cycExp p n := ZMod.val_lt _
    have hu_ne1 : u ≠ 1 := fun h => hσ1 ((cycGalEquiv p n).injective (h.trans (map_one _).symm))
    have ha_ne1 : a ≠ 1 := by
      intro h1
      apply hu_ne1; apply Units.ext
      rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ cycExp p n))]
      change (a : ZMod (p ^ cycExp p n)) = 1
      rw [h1, Nat.cast_one]
    have ha_pos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      have hzu : (u : ZMod (p ^ cycExp p n)) = 0 := by
        rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ cycExp p n))]
        change (a : ZMod (p ^ cycExp p n)) = 0
        rw [ha0, Nat.cast_zero]
      have h10 : (1 : ZMod (p ^ cycExp p n)) = 0 := by
        have := u.mul_inv; rw [hzu, zero_mul] at this; exact this.symm
      have hgt1 : 1 < p ^ cycExp p n :=
        lt_of_lt_of_le hp.out.one_lt (Nat.le_self_pow (cycExp_pos p n).ne' p)
      have _ : Nontrivial (ZMod (p ^ cycExp p n)) := ZMod.nontrivial_iff.mpr hgt1.ne'
      exact one_ne_zero h10
    have ha_sub_pos : 0 < a - 1 := by omega
    have ha_sub_lt : a - 1 < p ^ cycExp p n := by omega
    set r := (a - 1).factorization p
    have hr_le : r ≤ cycExp p n - 1 := by
      have hdvd_r : p ^ r ∣ a - 1 := Nat.ordProj_dvd (a - 1) p
      have hle_r : p ^ r ≤ a - 1 := Nat.le_of_dvd ha_sub_pos hdvd_r
      have hlt_pow : p ^ r < p ^ cycExp p n := lt_of_le_of_lt hle_r ha_sub_lt
      have : r < cycExp p n := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp hlt_pow
      omega
    have hval_σ : valF p (cycF p n) (σ (cycPi p n) - cycPi p n) = (p ^ r : ℤ) := by
      have hdiff_ne : σ (cycPi p n) - cycPi p n ≠ 0 := fun h0 =>
        hσ1 ((inertia_norm_sub_le_uniformizer p (cycF p n) (cycPi_ne_zero p n)
          hspec.2.2.1 hσ0).1 (sub_eq_zero.mp h0))
      apply valF_eq_of_norm_eq p (cycF p n) hdiff_ne
      have hcoe_diff : ((σ (cycPi p n) - cycPi p n : cycF p n) : PadicAlgCl p) =
          cycRoot p n * ((cycRoot p n) ^ (a - 1) - 1) := by
        rw [AddSubgroupClass.coe_sub]
        have hpi_eq : cycPi p n =
            ⟨cycRoot p n, IntermediateField.mem_adjoin_simple_self ℚ_[p] _⟩ - 1 := rfl
        rw [hpi_eq, map_sub, map_one, AddSubgroupClass.coe_sub, cycGalEquiv_apply_root p n σ]
        have h1 : (cycRoot p n) ^ a = cycRoot p n * (cycRoot p n) ^ (a - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel ha_pos]
        change (cycRoot p n) ^ a - 1 - (cycRoot p n - 1) = _
        rw [h1]; ring
      rw [hcoe_diff, norm_mul,
        norm_eq_one_of_pow_eq_one p (pow_pos hp.out.pos _) (cycRoot_prim p n).pow_eq_one, one_mul]
      have hdvd_r : p ^ r ∣ a - 1 := Nat.ordProj_dvd (a - 1) p
      rcases hdvd_r with ⟨b, hb⟩
      have hb_not_dvd : ¬ p ∣ b := by
        intro hpb
        have hpow_dvd : p ^ (r + 1) ∣ a - 1 := by
          rw [hb, pow_succ]; rcases hpb with ⟨c, rfl⟩; exact ⟨c, by ring⟩
        have hle := (hp.out.pow_dvd_iff_le_factorization ha_sub_pos.ne').mp hpow_dvd
        omega
      have hcop_b : Nat.Coprime b (p ^ (cycExp p n - r)) :=
        (hp.out.coprime_iff_not_dvd.mpr hb_not_dvd).symm.pow_right _
      have hprim_r : IsPrimitiveRoot ((cycRoot p n) ^ (p ^ r)) (p ^ (cycExp p n - r)) := by
        have h1 := (cycRoot_prim p n).pow_of_dvd (pow_ne_zero r hp.out.ne_zero)
          (pow_dvd_pow p (by omega : r ≤ cycExp p n))
        rwa [Nat.pow_div (by omega : r ≤ cycExp p n) hp.out.pos] at h1
      have hprim_ab : IsPrimitiveRoot ((cycRoot p n) ^ (a - 1))
          (p ^ ((cycExp p n - r - 1) + 1)) := by
        have heq : cycExp p n - r - 1 + 1 = cycExp p n - r := by omega
        rw [heq, hb, pow_mul]
        exact hprim_r.pow_of_coprime b hcop_b
      rw [norm_primitiveRoot_prime_pow_sub_one p hprim_ab, hspec.1, cycE_mul_pow p n]
      congr 1
      have hpow_mul : p ^ r * p ^ (cycExp p n - r - 1) = p ^ (cycExp p n - 1) := by
        rw [← pow_add]; congr 1; omega
      have hd1 : (((p - 1) * p ^ (cycExp p n - r - 1) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) (pow_pos hp.out.pos _)).ne'
      have hd2 : (((p - 1) * p ^ (cycExp p n - 1) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) (pow_pos hp.out.pos _)).ne'
      rw [div_eq_div_iff hd1 hd2]
      push_cast
      have hmul_r : ((p : ℝ) ^ r) * ((p : ℝ) ^ (cycExp p n - r - 1)) =
          (p : ℝ) ^ (cycExp p n - 1) := by exact_mod_cast hpow_mul
      nlinarith
    rw [hval_σ]
    have hiff_u : ZMod.unitsMap hdvd_j u = 1 ↔ p ^ j ∣ a - 1 := by
      constructor
      · intro h1
        have hval1 : ((ZMod.unitsMap hdvd_j u : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) = 1 :=
          congr_arg Units.val h1
        rw [ZMod.unitsMap_val] at hval1
        have hcast : ((a : ℕ) : ZMod (p ^ j)) = (1 : ZMod (p ^ j)) := by
          have : ((u : ZMod (p ^ cycExp p n)).cast : ZMod (p ^ j)) = (a : ZMod (p ^ j)) := by
            rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ cycExp p n)), ZMod.cast_natCast hdvd_j]
          rwa [this] at hval1
        have hsub0 : (((a - 1 : ℕ) : ZMod (p ^ j))) = 0 := by
          rw [Nat.cast_sub ha_pos, hcast, Nat.cast_one, sub_self]
        exact (ZMod.natCast_eq_zero_iff (a - 1) (p ^ j)).mp hsub0
      · intro hdvd
        apply Units.ext
        rw [ZMod.unitsMap_val, Units.val_one]
        have hcast : ((u : ZMod (p ^ cycExp p n)).cast : ZMod (p ^ j)) = (a : ZMod (p ^ j)) := by
          rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ cycExp p n)), ZMod.cast_natCast hdvd_j]
        rw [hcast]
        have hsub0 : ((a - 1 : ℕ) : ZMod (p ^ j)) = 0 :=
          (ZMod.natCast_eq_zero_iff (a - 1) (p ^ j)).mpr hdvd
        rw [Nat.cast_sub ha_pos, Nat.cast_one, sub_eq_zero] at hsub0
        exact hsub0
    change _ ↔ ZMod.unitsMap hdvd_j u = 1
    rw [hiff_u, hp.out.pow_dvd_iff_le_factorization ha_sub_pos.ne']
    constructor
    · intro hle
      have hle_n : k + 1 ≤ p ^ r := by exact_mod_cast hle
      by_contra hlt
      have hr_le_j : r ≤ j - 1 := by omega
      have hpr_le : p ^ r ≤ p ^ (j - 1) := Nat.pow_le_pow_right hp.out.pos hr_le_j
      omega
    · intro hjr
      have hpj_le : p ^ j ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos hjr
      have hle_n : k + 1 ≤ p ^ r := by omega
      exact_mod_cast hle_n

private lemma cycF_lowerRamSet_ncard (n j k : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ cycExp p n - 1)
    (hk1 : p ^ (j - 1) ≤ k) (hk2 : k < p ^ j) :
    (lowerRamSet p (cycF p n) (k : ℝ)).ncard = p ^ (cycExp p n - j) := by
  have _ : NeZero (p ^ cycExp p n) := neZero_pow_cycExp p n
  have _ : NeZero (p ^ j) := ⟨(pow_pos hp.out.pos _).ne'⟩
  have hdvd_j : p ^ j ∣ p ^ cycExp p n := pow_dvd_pow p (by omega : j ≤ cycExp p n)
  rw [cycF_lowerRamSet_eq_ker p n j k hj1 hj2 hk1 hk2]
  let f : (cycF p n ≃ₐ[ℚ_[p]] cycF p n) →* (ZMod (p ^ j))ˣ :=
    (ZMod.unitsMap hdvd_j).comp (cycGalEquiv p n).toMonoidHom
  have hsurj : Function.Surjective f :=
    (ZMod.unitsMap_surjective hdvd_j).comp (cycGalEquiv p n).surjective
  have hset : {σ | ZMod.unitsMap hdvd_j (cycGalEquiv p n σ) = 1} =
      (f.ker : Set (cycF p n ≃ₐ[ℚ_[p]] cycF p n)) := rfl
  rw [hset]
  have hcard_ker : (f.ker : Set (cycF p n ≃ₐ[ℚ_[p]] cycF p n)).ncard = Nat.card ↥f.ker := by
    set Kf := (Set.toFinite (f.ker : Set (cycF p n ≃ₐ[ℚ_[p]] cycF p n))).toFinset
    have hmem : ∀ x, x ∈ Kf ↔ x ∈ f.ker := fun x => Set.Finite.mem_toFinset _
    rw [show (f.ker : Set (cycF p n ≃ₐ[ℚ_[p]] cycF p n)) = ((Kf : Finset _) : Set _)
      by ext x; exact (hmem x).symm, Set.ncard_coe_finset]
    exact finset_card_eq_nat_card_subgroup f.ker Kf hmem
  rw [hcard_ker]
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  have hq : Nat.card ((cycF p n ≃ₐ[ℚ_[p]] cycF p n) ⧸ f.ker) = Nat.card (ZMod (p ^ j))ˣ :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv
  rw [hq, IsGalois.card_aut_eq_finrank, (cycF_spec p n).2.1, cycE_mul_pow p n,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp.out (by omega : 0 < j)] at hlag
  have hpow : p ^ (j - 1) * p ^ (cycExp p n - j) = p ^ (cycExp p n - 1) := by
    rw [← pow_add]; congr 1; omega
  have hprod : p ^ (j - 1) * (p - 1) * p ^ (cycExp p n - j) =
      (p - 1) * p ^ (cycExp p n - 1) := by
    rw [mul_assoc, mul_comm (p - 1), ← mul_assoc, hpow, mul_comm]
  have hpos : 0 < p ^ (j - 1) * (p - 1) :=
    mul_pos (pow_pos hp.out.pos _) (Nat.sub_pos_of_lt hp.out.one_lt)
  nlinarith

private lemma cycF_herbrandPhi_pow_sub_one (n m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ cycExp p n - 1) :
    herbrandPhi p (cycF p n) ((p ^ m - 1 : ℕ) : ℝ) = (m : ℝ) := by
  have hpm_ge : 2 ≤ p ^ m := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  have hG0_card : (lowerRamSet p (cycF p n) 0).ncard = (p - 1) * p ^ (cycExp p n - 1) := by
    rw [(cycF_spec p n).2.2.2, Set.ncard_univ, IsGalois.card_aut_eq_finrank,
      (cycF_spec p n).2.1, cycE_mul_pow p n]
  have hphi_nat : herbrandPhi p (cycF p n) ((p ^ m - 1 : ℕ) : ℝ) =
      (∑ k ∈ Finset.Icc 1 (p ^ m - 1), ((lowerRamSet p (cycF p n) (k : ℝ)).ncard : ℝ)) /
      ((lowerRamSet p (cycF p n) 0).ncard : ℝ) := by
    have hpos : 0 < ((p ^ m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p ^ m - 1)
    unfold herbrandPhi
    rw [if_neg (not_le.mpr hpos), Nat.floor_natCast, sub_self, zero_mul, add_zero]
  rw [hphi_nat, hG0_card]
  have hsum_nat : ∑ k ∈ Finset.Icc 1 (p ^ m - 1), (lowerRamSet p (cycF p n) (k : ℝ)).ncard =
      m * ((p - 1) * p ^ (cycExp p n - 1)) := by
    clear hphi_nat hG0_card hpm_ge
    induction m with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0
        simp only [zero_add, pow_one, one_mul]
        have hcongr : ∀ k ∈ Finset.Icc 1 (p - 1),
            (lowerRamSet p (cycF p n) (k : ℝ)).ncard = p ^ (cycExp p n - 1) := by
          intro k hk
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hk2 := (Finset.mem_Icc.mp hk).2
          exact cycF_lowerRamSet_ncard p n 1 k le_rfl hm2 (by simpa using hk1)
            (by rw [pow_one]; omega)
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        have : p - 1 + 1 - 1 = p - 1 := by omega
        rw [this]
      · have hr1 : 1 ≤ r := by omega
        have hpr_lt : p ^ r - 1 < p ^ (r + 1) - 1 := by
          have h1 : p ^ r < p ^ (r + 1) :=
            Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self r)
          have h2 : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.out.pos
          omega
        have hsub : Finset.Icc 1 (p ^ r - 1) ⊆ Finset.Icc 1 (p ^ (r + 1) - 1) :=
          Finset.Icc_subset_Icc_right hpr_lt.le
        have hdiff : Finset.Icc 1 (p ^ (r + 1) - 1) \ Finset.Icc 1 (p ^ r - 1) =
            Finset.Icc (p ^ r) (p ^ (r + 1) - 1) := by
          ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc]
          have : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.out.pos
          omega
        rw [← Finset.sum_sdiff hsub, hdiff, ih hr1 (by omega)]
        have hcongr : ∀ k ∈ Finset.Icc (p ^ r) (p ^ (r + 1) - 1),
            (lowerRamSet p (cycF p n) (k : ℝ)).ncard = p ^ (cycExp p n - (r + 1)) := by
          intro k hk
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hk2 := (Finset.mem_Icc.mp hk).2
          have h1 : 1 ≤ p ^ (r + 1) := Nat.one_le_pow _ _ hp.out.pos
          exact cycF_lowerRamSet_ncard p n (r + 1) k (by omega) hm2
            (by simpa using hk1) (by omega)
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        have hlen : p ^ (r + 1) - 1 + 1 - p ^ r = (p - 1) * p ^ r := by
          have h1 : 1 ≤ p ^ (r + 1) := Nat.one_le_pow _ _ hp.out.pos
          have h2 : p ^ (r + 1) = p * p ^ r := pow_succ' p r
          have h3 : (p - 1) * p ^ r + p ^ r = p * p ^ r := by
            rw [← add_one_mul, Nat.sub_add_cancel hp.out.one_lt.le]
          omega
        rw [hlen, mul_assoc, ← pow_add,
          show r + (cycExp p n - (r + 1)) = cycExp p n - 1 by omega]
        ring
  have hsum_r : ∑ k ∈ Finset.Icc 1 (p ^ m - 1), ((lowerRamSet p (cycF p n) (k : ℝ)).ncard : ℝ) =
      (m : ℝ) * (((p - 1) * p ^ (cycExp p n - 1) : ℕ) : ℝ) := by
    exact_mod_cast hsum_nat
  have hd_ne : (((p - 1) * p ^ (cycExp p n - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) (pow_pos hp.out.pos _)).ne'
  rw [hsum_r, mul_div_cancel_right₀ _ hd_ne]

private lemma cycF_mem_upperRamSet_of_mod (n m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ cycExp p n - 1)
    {v : ℝ} (hv_lo : -1 ≤ v) (hv_hi : v ≤ (m : ℝ))
    {σ : cycF p n ≃ₐ[ℚ_[p]] cycF p n}
    (hmod : ZMod.unitsMap (pow_dvd_pow p (by omega : m ≤ cycExp p n))
      (cycGalEquiv p n σ) = 1) :
    σ ∈ upperRamSet p (cycF p n) v := by
  rcases (herbrandPhi_spec p (cycF p n)).2.2 v hv_lo with ⟨uv, huv, hphi_uv⟩
  refine ⟨uv, huv, hphi_uv, ?_⟩
  have hpm_ge : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.out.pos
  have hphi_m := cycF_herbrandPhi_pow_sub_one p n m hm1 hm2
  have huv_le : uv ≤ ((p ^ m - 1 : ℕ) : ℝ) := by
    by_contra hlt
    push Not at hlt
    have := (herbrandPhi_spec p (cycF p n)).2.1
      (Set.mem_Ici.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (p ^ m - 1)]))
      (Set.mem_Ici.mpr huv) hlt
    linarith
  have hmem_m : σ ∈ lowerRamSet p (cycF p n) ((p ^ m - 1 : ℕ) : ℝ) := by
    have hk1 : p ^ (m - 1) ≤ p ^ m - 1 := by
      have h1 : p ^ (m - 1) < p ^ m :=
        Nat.pow_lt_pow_right hp.out.one_lt (by omega : m - 1 < m)
      omega
    rw [cycF_lowerRamSet_eq_ker p n m (p ^ m - 1) hm1 hm2 hk1 (by omega)]
    exact hmod
  exact lowerRamSet_antitone p (cycF p n) huv_le hmem_m

/-! ### 4.3 Elementary LTE and compatible projection `cycProj` -/

private lemma cycG_lte (k : ℕ) :
    ∃ c : ℕ, ¬ p ∣ c ∧ cycG p ^ (p ^ k) = 1 + c * (cycQ p * p ^ k) := by
  induction k with
  | zero =>
    refine ⟨1, fun h => absurd (Nat.le_of_dvd one_pos h) (by have := hp.out.two_le; omega), ?_⟩
    simp [cycG]
  | succ k ih =>
    rcases ih with ⟨c, hc_ndvd, hpow⟩
    set d := cycQ p * p ^ k
    have hstep : cycG p ^ (p ^ (k + 1)) = (1 + c * d) ^ p := by
      rw [pow_succ, pow_mul, hpow]
    rw [hstep, add_comm, add_pow]
    simp only [Nat.cast_id]
    have hsplit : ∑ i ∈ Finset.range (p + 1), (c * d) ^ i * 1 ^ (p - i) * p.choose i =
        1 + c * d * p + ∑ i ∈ (Finset.range (p + 1)).filter (fun i => 2 ≤ i),
          (c * d) ^ i * p.choose i := by
      have h0 : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.succ_pos p)
      have h1 : 1 ∈ (Finset.range (p + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_range.mpr (by have := hp.out.two_le; omega)⟩
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
      have hfilt : ((Finset.range (p + 1)).erase 0).erase 1 =
          (Finset.range (p + 1)).filter (fun i => 2 ≤ i) := by
        ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]; omega
      rw [hfilt]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, pow_one, Nat.choose_one_right,
        add_assoc]
    rw [hsplit]
    have hdvd_tail : ∀ i ∈ (Finset.range (p + 1)).filter (fun i => 2 ≤ i),
        (p * (cycQ p * p ^ (k + 1))) ∣ (c * d) ^ i * p.choose i := by
      intro i hi
      have hi_lt : i < p + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hi_ge : 2 ≤ i := (Finset.mem_filter.mp hi).2
      have hdp : p ∣ cycQ p := by
        unfold cycQ; split_ifs with h
        · subst h; decide
        · exact dvd_refl p
      by_cases hip : i = p
      · subst i
        rw [Nat.choose_self, mul_one, mul_pow]
        refine dvd_mul_of_dvd_right ?_ (c ^ p)
        unfold d cycQ
        split_ifs with h
        · subst h
          have hL : 2 * (4 * 2 ^ (k + 1)) = 2 ^ (k + 4) := by ring
          have hR : (4 * 2 ^ k) ^ 2 = 2 ^ (2 * k + 4) := by ring
          rw [hL, hR]
          exact pow_dvd_pow 2 (by omega)
        · have hp3 : 3 ≤ p := by
            have := hp.out.two_le; omega
          have hL : p * (p * p ^ (k + 1)) = p ^ (k + 3) := by ring
          have hR : (p * p ^ k) ^ p = p ^ (p * (k + 1)) := by
            rw [← pow_succ', ← pow_mul]; ring
          rw [hL, hR]
          exact pow_dvd_pow p (by nlinarith)
      · have hi_strict : i < p := by omega
        have hp_choose : p ∣ p.choose i := hp.out.dvd_choose_self (by omega) hi_strict
        have hd2_dvd : d ^ 2 ∣ (c * d) ^ i := by
          refine dvd_trans (pow_dvd_pow d hi_ge) ?_
          rw [mul_pow c d i]
          exact dvd_mul_left (d ^ i) (c ^ i)
        have hstep_dvd : (p * (cycQ p * p ^ (k + 1))) ∣ d ^ 2 * p := by
          rcases hdp with ⟨t, ht⟩
          have h1 : d ^ 2 * p = (p * (cycQ p * p ^ (k + 1))) * (t * p ^ k) := by
            dsimp only [d]; rw [ht]; ring
          rw [h1]
          exact dvd_mul_right _ _
        exact dvd_trans hstep_dvd (mul_dvd_mul hd2_dvd hp_choose)
    have hsum_dvd : (p * (cycQ p * p ^ (k + 1))) ∣
        ∑ i ∈ (Finset.range (p + 1)).filter (fun i => 2 ≤ i), (c * d) ^ i * p.choose i :=
      Finset.dvd_sum hdvd_tail
    rcases hsum_dvd with ⟨r, hr⟩
    refine ⟨c + p * r, ?_, ?_⟩
    · intro hd
      have : p ∣ c := (Nat.dvd_add_left (dvd_mul_right p r)).mp hd
      exact hc_ndvd this
    · rw [hr]
      dsimp only [d]
      rw [pow_succ p k]
      ring

private noncomputable def cycGUnit (n : ℕ) : (ZMod (p ^ cycExp p n))ˣ :=
  have _ : NeZero (p ^ cycExp p n) := neZero_pow_cycExp p n
  have hcop : Nat.Coprime (cycG p) (p ^ cycExp p n) := by
    refine (hp.out.coprime_iff_not_dvd.mpr ?_).symm.pow_right _
    intro hdvd
    have hq : p ∣ cycQ p := by
      unfold cycQ; split_ifs with h
      · subst h; decide
      · exact dvd_refl p
    have : p ∣ 1 := (Nat.dvd_add_left hq).mp hdvd
    exact absurd (Nat.le_of_dvd one_pos this) (by have := hp.out.two_le; omega)
  ZMod.unitOfCoprime (cycG p) hcop

private lemma cycGUnit_val (n : ℕ) :
    ((cycGUnit p n : (ZMod (p ^ cycExp p n))ˣ) : ZMod (p ^ cycExp p n)) = (cycG p : _) := rfl

private lemma cycGUnit_unitsMap (n : ℕ) :
    ZMod.unitsMap (pow_dvd_pow p (by rw [cycExp_succ]; omega)) (cycGUnit p (n + 1)) =
      cycGUnit p n := by
  have _ : NeZero (p ^ cycExp p n) := neZero_pow_cycExp p n
  have _ : NeZero (p ^ cycExp p (n + 1)) := neZero_pow_cycExp p (n + 1)
  apply Units.ext
  rw [ZMod.unitsMap_val, cycGUnit_val, cycGUnit_val,
    ZMod.cast_natCast (pow_dvd_pow p (by rw [cycExp_succ]; omega))]

private lemma orderOf_cycGUnit (n : ℕ) : orderOf (cycGUnit p n) = p ^ n := by
  have _ : NeZero (p ^ cycExp p n) := neZero_pow_cycExp p n
  have hpow_one : (cycGUnit p n) ^ (p ^ n) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, cycGUnit_val, Units.val_one, ← Nat.cast_pow]
    rcases cycG_lte p n with ⟨c, _, hc⟩
    rw [hc, cycQ_mul_pow p n, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      ZMod.natCast_self, mul_zero, add_zero]
  have hdvd : orderOf (cycGUnit p n) ∣ p ^ n := orderOf_dvd_of_pow_eq_one hpow_one
  rcases (Nat.dvd_prime_pow hp.out).mp hdvd with ⟨k, hkn, hord⟩
  rw [hord]
  by_contra hne
  have hk_lt : k < n := lt_of_le_of_ne hkn (fun h => hne (by rw [h]))
  have hpow_k : (cycGUnit p n) ^ (p ^ k) = 1 := by
    rw [← hord]; exact pow_orderOf_eq_one _
  have hval := congr_arg Units.val hpow_k
  rw [Units.val_pow_eq_pow_val, cycGUnit_val, Units.val_one, ← Nat.cast_pow] at hval
  rcases cycG_lte p k with ⟨c, hc_ndvd, hc⟩
  rw [hc, cycQ_mul_pow p k, Nat.cast_add, Nat.cast_one, add_eq_left] at hval
  have hdvd_c : p ^ cycExp p n ∣ c * p ^ cycExp p k :=
    (ZMod.natCast_eq_zero_iff _ _).mp hval
  have hge_exp : cycExp p k + 1 ≤ cycExp p n := by
    unfold cycExp; split_ifs <;> omega
  have hdvd_step : p * p ^ cycExp p k ∣ c * p ^ cycExp p k := by
    rw [← pow_succ']
    exact dvd_trans (pow_dvd_pow p hge_exp) hdvd_c
  have : p ∣ c := (Nat.mul_dvd_mul_iff_right (pow_pos hp.out.pos _)).mp hdvd_step
  exact hc_ndvd this

private lemma cycGUnit_pow_mem_ker_mod (n m : ℕ) (hm : m ≤ cycExp p n) :
    ZMod.unitsMap (pow_dvd_pow p hm) ((cycGUnit p n) ^ (p ^ m)) = 1 := by
  have _ : NeZero (p ^ cycExp p n) := neZero_pow_cycExp p n
  have _ : NeZero (p ^ m) := ⟨(pow_pos hp.out.pos _).ne'⟩
  apply Units.ext
  rw [ZMod.unitsMap_val, Units.val_pow_eq_pow_val, cycGUnit_val, Units.val_one,
    ← Nat.cast_pow, ZMod.cast_natCast (pow_dvd_pow p hm)]
  rcases cycG_lte p m with ⟨c, _, hc⟩
  rw [hc, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self,
    mul_zero, mul_zero, add_zero]

omit hp in
private lemma cycQ_dvd_pow_cycExp (n : ℕ) : cycQ p ∣ p ^ cycExp p n :=
  ⟨p ^ n, (cycQ_mul_pow p n).symm⟩

private lemma cycGUnit_mem_kerQ (n : ℕ) :
    cycGUnit p n ∈ (ZMod.unitsMap (cycQ_dvd_pow_cycExp p n)).ker := by
  have _ : NeZero (p ^ cycExp p n) := neZero_pow_cycExp p n
  have _ : NeZero (cycQ p) := neZero_cycQ p
  rw [MonoidHom.mem_ker]
  apply Units.ext
  rw [ZMod.unitsMap_val, cycGUnit_val, Units.val_one,
    ZMod.cast_natCast (cycQ_dvd_pow_cycExp p n)]
  simp [cycG]

private noncomputable def cycGPowHom (n : ℕ) :
    Multiplicative (ZMod (p ^ n)) →* (ZMod.unitsMap (cycQ_dvd_pow_cycExp p n)).ker where
  toFun z := ⟨(cycGUnit p n) ^ (Multiplicative.toAdd z).val,
    (ZMod.unitsMap (cycQ_dvd_pow_cycExp p n)).ker.pow_mem (cycGUnit_mem_kerQ p n) _⟩
  map_one' := by
    have _ : NeZero (p ^ n) := neZero_pow_n p n
    apply Subtype.ext; simp
  map_mul' a b := by
    have _ : NeZero (p ^ n) := neZero_pow_n p n
    apply Subtype.ext
    change (cycGUnit p n) ^ (Multiplicative.toAdd (a * b)).val =
      (cycGUnit p n) ^ (Multiplicative.toAdd a).val *
        (cycGUnit p n) ^ (Multiplicative.toAdd b).val
    rw [← pow_add, toAdd_mul, ZMod.val_add]
    have hpow_mod : ∀ t : ℕ, (cycGUnit p n) ^ (t % p ^ n) = (cycGUnit p n) ^ t := fun t => by
      rw [← orderOf_cycGUnit p n]; exact pow_mod_orderOf (cycGUnit p n) t
    exact hpow_mod _

private lemma cycGPowHom_bijective (n : ℕ) : Function.Bijective (cycGPowHom p n) := by
  have _ : NeZero (p ^ cycExp p n) := neZero_pow_cycExp p n
  have _ : NeZero (p ^ n) := neZero_pow_n p n
  have _ : NeZero (cycQ p) := neZero_cycQ p
  have hinj : Function.Injective (cycGPowHom p n) := by
    intro a b hab
    apply Multiplicative.toAdd.injective
    have ha : (Multiplicative.toAdd a).val < p ^ n := ZMod.val_lt _
    have hb : (Multiplicative.toAdd b).val < p ^ n := ZMod.val_lt _
    have h1 : (cycGUnit p n) ^ (Multiplicative.toAdd a).val =
        (cycGUnit p n) ^ (Multiplicative.toAdd b).val := congr_arg Subtype.val hab
    have h2 := pow_inj_mod (x := cycGUnit p n) (n := (Multiplicative.toAdd a).val)
      (m := (Multiplicative.toAdd b).val)
    rw [orderOf_cycGUnit p n, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
    rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd a), h2.mp h1, ZMod.natCast_zmod_val]
  have hcard : Nat.card (Multiplicative (ZMod (p ^ n))) =
      Nat.card (ZMod.unitsMap (cycQ_dvd_pow_cycExp p n)).ker := by
    have hsurj : Function.Surjective (ZMod.unitsMap (cycQ_dvd_pow_cycExp p n)) :=
      ZMod.unitsMap_surjective _
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (ZMod.unitsMap (cycQ_dvd_pow_cycExp p n)).ker
    have hq : Nat.card ((ZMod (p ^ cycExp p n))ˣ ⧸
        (ZMod.unitsMap (cycQ_dvd_pow_cycExp p n)).ker) = Nat.card (ZMod (cycQ p))ˣ :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv
    rw [hq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, totient_cycExp p n] at hlag
    have htotQ : (cycQ p).totient = cycE p := by
      unfold cycQ cycE; split_ifs with h
      · decide
      · exact Nat.totient_prime hp.out
    rw [htotQ] at hlag
    have he_pos : 0 < cycE p := cycE_pos p
    have hker_eq : Nat.card (ZMod.unitsMap (cycQ_dvd_pow_cycExp p n)).ker = p ^ n := by nlinarith
    rw [hker_eq, Nat.card_eq_fintype_card, Fintype.card_eq.mpr ⟨Multiplicative.toAdd⟩,
      ZMod.card]
  exact hinj.bijective_of_nat_card_le hcard.ge

private noncomputable def cycGPowEquiv (n : ℕ) :
    Multiplicative (ZMod (p ^ n)) ≃* (ZMod.unitsMap (cycQ_dvd_pow_cycExp p n)).ker :=
  MulEquiv.ofBijective (cycGPowHom p n) (cycGPowHom_bijective p n)

private lemma cycGPowEquiv_apply (n : ℕ) (z : Multiplicative (ZMod (p ^ n))) :
    (cycGPowEquiv p n z : (ZMod (p ^ cycExp p n))ˣ) =
      (cycGUnit p n) ^ (Multiplicative.toAdd z).val := rfl

private noncomputable def cycProjToKerTwo (h2 : p = 2) (n : ℕ) :
    (ZMod (p ^ cycExp p n))ˣ →* (ZMod.unitsMap (cycQ_dvd_pow_cycExp p n)).ker :=
  have _ : NeZero (p ^ cycExp p n) := neZero_pow_cycExp p n
  have _ : NeZero (cycQ p) := neZero_cycQ p
  let sgn : (ZMod (p ^ cycExp p n))ˣ →* (ZMod (p ^ cycExp p n))ˣ :=
    { toFun := fun u =>
        if ZMod.unitsMap (cycQ_dvd_pow_cycExp p n) u = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun u v => by
        have htwo : ∀ w : (ZMod (cycQ p))ˣ, w = 1 ∨ w = -1 := by
          intro w
          have hq4 : cycQ p = 4 := by simp [cycQ, h2]
          have hw_lt : (w : ZMod (cycQ p)).val < 4 := by rw [← hq4]; exact ZMod.val_lt _
          have hcop : Nat.Coprime (w : ZMod (cycQ p)).val 4 := by
            have h1 := (ZMod.isUnit_iff_coprime (w : ZMod (cycQ p)).val (cycQ p)).mp
              (by rw [ZMod.natCast_zmod_val]; exact w.isUnit)
            convert h1; exact hq4.symm
          have hcases : (w : ZMod (cycQ p)).val = 1 ∨ (w : ZMod (cycQ p)).val = 3 := by
            have : (w : ZMod (cycQ p)).val ≠ 0 := fun h => by rw [h] at hcop; norm_num at hcop
            have : (w : ZMod (cycQ p)).val ≠ 2 := fun h => by rw [h] at hcop; norm_num at hcop
            omega
          rcases hcases with h1 | h3
          · left; apply Units.ext
            rw [← ZMod.natCast_zmod_val (w : ZMod (cycQ p)), h1]; simp
          · right; apply Units.ext
            rw [← ZMod.natCast_zmod_val (w : ZMod (cycQ p)), h3, Units.val_neg, Units.val_one]
            refine eq_neg_iff_add_eq_zero.mpr ?_
            have : ((3 : ℕ) : ZMod (cycQ p)) + 1 = ((4 : ℕ) : ZMod (cycQ p)) := by norm_num
            rw [this, ← hq4, ZMod.natCast_self]
        have hneg1 : (-1 : (ZMod (cycQ p))ˣ) ≠ 1 := by
          intro h
          have hval := congr_arg Units.val h
          rw [Units.val_neg, Units.val_one] at hval
          have h20 : (2 : ZMod (cycQ p)) = 0 := by
            calc (2 : ZMod (cycQ p)) = 1 + 1 := by norm_num
              _ = (-1) + 1 := by rw [hval]
              _ = 0 := neg_add_cancel 1
          have hdvd : cycQ p ∣ 2 :=
            (ZMod.natCast_eq_zero_iff 2 (cycQ p)).mp (by simpa using h20)
          have hq4 : cycQ p = 4 := by simp [cycQ, h2]
          rw [hq4] at hdvd; norm_num at hdvd
        rw [map_mul]
        rcases htwo (ZMod.unitsMap (cycQ_dvd_pow_cycExp p n) u) with hu | hu <;>
          rcases htwo (ZMod.unitsMap (cycQ_dvd_pow_cycExp p n) v) with hv | hv <;>
          simp [hu, hv, hneg1] }
  { toFun := fun u =>
      ⟨u * sgn u, by
        rw [MonoidHom.mem_ker, map_mul]
        change ZMod.unitsMap (cycQ_dvd_pow_cycExp p n) u *
            ZMod.unitsMap (cycQ_dvd_pow_cycExp p n)
              (if ZMod.unitsMap (cycQ_dvd_pow_cycExp p n) u = 1 then 1 else -1) = 1
        by_cases hu : ZMod.unitsMap (cycQ_dvd_pow_cycExp p n) u = 1
        · simp [hu]
        · simp only [if_neg hu]
          have hmap_neg : ZMod.unitsMap (cycQ_dvd_pow_cycExp p n) (-1) = -1 := by
            apply Units.ext
            rw [ZMod.unitsMap_val, Units.val_neg, Units.val_one, Units.val_neg, Units.val_one]
            change ZMod.castHom (cycQ_dvd_pow_cycExp p n) (ZMod (cycQ p)) (-1) = -1
            rw [map_neg, map_one]
          rw [hmap_neg]
          set w : (ZMod (cycQ p))ˣ := ZMod.unitsMap (cycQ_dvd_pow_cycExp p n) u
          have hq4 : cycQ p = 4 := by simp [cycQ, h2]
          have hw_lt : (w : ZMod (cycQ p)).val < 4 := by
            rw [← hq4]; exact ZMod.val_lt _
          have hcop : Nat.Coprime (w : ZMod (cycQ p)).val 4 := by
            have h1 := (ZMod.isUnit_iff_coprime (w : ZMod (cycQ p)).val (cycQ p)).mp
              (by rw [ZMod.natCast_zmod_val]; exact Units.isUnit w)
            convert h1; exact hq4.symm
          have hv3 : (w : ZMod (cycQ p)).val = 3 := by
            have hne0 : (w : ZMod (cycQ p)).val ≠ 0 :=
              fun h => by rw [h] at hcop; norm_num at hcop
            have hne2 : (w : ZMod (cycQ p)).val ≠ 2 :=
              fun h => by rw [h] at hcop; norm_num at hcop
            have hne1 : (w : ZMod (cycQ p)).val ≠ 1 := fun h => hu (Units.ext (by
              change (w : ZMod (cycQ p)) = 1
              rw [← ZMod.natCast_zmod_val (w : ZMod (cycQ p)), h]; simp))
            omega
          apply Units.ext
          rw [Units.val_mul, Units.val_neg, Units.val_one, mul_neg, mul_one,
            ← ZMod.natCast_zmod_val (w : ZMod (cycQ p)), hv3]
          have h4 : ((3 : ℕ) : ZMod (cycQ p)) + 1 = 0 := by
            have : ((3 : ℕ) : ZMod (cycQ p)) + 1 = ((4 : ℕ) : ZMod (cycQ p)) := by norm_num
            rw [this, ← hq4, ZMod.natCast_self]
          exact neg_eq_iff_add_eq_zero.mpr h4⟩
    map_one' := by apply Subtype.ext; simp
    map_mul' := fun u v => by
      apply Subtype.ext
      change (u * v) * sgn (u * v) = (u * sgn u) * (v * sgn v)
      rw [map_mul]; exact mul_mul_mul_comm u v (sgn u) (sgn v) }

private lemma cycProjToKerTwo_val (h2 : p = 2) (n : ℕ) (u : (ZMod (p ^ cycExp p n))ˣ) :
    (cycProjToKerTwo p h2 n u : (ZMod (p ^ cycExp p n))ˣ) =
      u * if ZMod.unitsMap (cycQ_dvd_pow_cycExp p n) u = 1 then 1 else -1 := rfl

private noncomputable def cycProjToKerOdd (h2 : p ≠ 2) (n : ℕ) :
    (ZMod (p ^ cycExp p n))ˣ →* (ZMod.unitsMap (cycQ_dvd_pow_cycExp p n)).ker :=
  have _ : NeZero (p ^ cycExp p n) := neZero_pow_cycExp p n
  have _ : NeZero (cycQ p) := neZero_cycQ p
  { toFun := fun u =>
      ⟨u ^ (p - 1), by
        rw [MonoidHom.mem_ker, map_pow]
        have hqp : cycQ p = p := by simp [cycQ, h2]
        have hcard : Fintype.card (ZMod (cycQ p))ˣ = p - 1 := by
          rw [ZMod.card_units_eq_totient, hqp, Nat.totient_prime hp.out]
        rw [← hcard]; exact pow_card_eq_one⟩
    map_one' := by apply Subtype.ext; simp
    map_mul' := fun u v => by apply Subtype.ext; exact mul_pow u v (p - 1) }

private lemma cycProjToKerOdd_val (h2 : p ≠ 2) (n : ℕ) (u : (ZMod (p ^ cycExp p n))ˣ) :
    (cycProjToKerOdd p h2 n u : (ZMod (p ^ cycExp p n))ˣ) = u ^ (p - 1) := rfl

private noncomputable def cycProjToKer (n : ℕ) :
    (ZMod (p ^ cycExp p n))ˣ →* (ZMod.unitsMap (cycQ_dvd_pow_cycExp p n)).ker :=
  if h2 : p = 2 then cycProjToKerTwo p h2 n else cycProjToKerOdd p h2 n

private lemma cycProjToKer_of_two (h2 : p = 2) (n : ℕ) :
    cycProjToKer p n = cycProjToKerTwo p h2 n := dif_pos h2

private lemma cycProjToKer_of_ne_two (h2 : p ≠ 2) (n : ℕ) :
    cycProjToKer p n = cycProjToKerOdd p h2 n := dif_neg h2

private noncomputable def cycProj (n : ℕ) :
    (ZMod (p ^ cycExp p n))ˣ →* Multiplicative (ZMod (p ^ n)) :=
  if h2 : p = 2 then
    (cycGPowEquiv p n).symm.toMonoidHom.comp (cycProjToKerTwo p h2 n)
  else
    have _ : NeZero (p ^ n) := neZero_pow_n p n
    have hcop : Nat.Coprime (p - 1) (p ^ n) := by
      refine (hp.out.coprime_iff_not_dvd.mpr ?_).symm.pow_right _
      intro hdvd
      have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
      have := hp.out.one_lt
      exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
    let invPm1 : ZMod (p ^ n) := ((ZMod.unitOfCoprime (p - 1) hcop)⁻¹ : (ZMod (p ^ n))ˣ)
    let scaleHom : Multiplicative (ZMod (p ^ n)) →* Multiplicative (ZMod (p ^ n)) :=
      { toFun := fun z => Multiplicative.ofAdd (invPm1 * Multiplicative.toAdd z)
        map_one' := by simp
        map_mul' := fun a b => by
          apply Multiplicative.toAdd.injective
          simp [mul_add] }
    scaleHom.comp ((cycGPowEquiv p n).symm.toMonoidHom.comp (cycProjToKerOdd p h2 n))

private lemma cycProj_cycGUnit (n : ℕ) :
    cycProj p n (cycGUnit p n) = Multiplicative.ofAdd (1 : ZMod (p ^ n)) := by
  have _ : NeZero (p ^ cycExp p n) := neZero_pow_cycExp p n
  have _ : NeZero (p ^ n) := neZero_pow_n p n
  have hg1 : (cycGPowEquiv p n) (Multiplicative.ofAdd (1 : ZMod (p ^ n))) =
      ⟨cycGUnit p n, cycGUnit_mem_kerQ p n⟩ := by
    apply Subtype.ext
    rw [cycGPowEquiv_apply]
    by_cases hn0 : n = 0
    · subst hn0
      have h1 : (1 : ZMod (p ^ 0)) = 0 := by rw [pow_zero]; exact Subsingleton.elim _ _
      have hord1 : cycGUnit p 0 = 1 := by
        have := pow_orderOf_eq_one (cycGUnit p 0)
        rwa [orderOf_cycGUnit p 0, pow_zero, pow_one] at this
      simp [h1, hord1]
    · have hgt : 1 < p ^ n := lt_of_lt_of_le hp.out.one_lt (Nat.le_self_pow hn0 p)
      have _ : Fact (1 < p ^ n) := ⟨hgt⟩
      have hv : (1 : ZMod (p ^ n)).val = 1 := ZMod.val_one _
      simp [hv]
  by_cases h2 : p = 2
  · dsimp only [cycProj]
    rw [dif_pos h2]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have harg : cycProjToKerTwo p h2 n (cycGUnit p n) =
        ⟨cycGUnit p n, cycGUnit_mem_kerQ p n⟩ := by
      apply Subtype.ext
      rw [cycProjToKerTwo_val p h2 n, cycGUnit_mem_kerQ p n, if_pos rfl, mul_one]
    rw [harg, ← hg1, MulEquiv.symm_apply_apply]
  · dsimp only [cycProj]
    rw [dif_neg h2]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have hpow : cycProjToKerOdd p h2 n (cycGUnit p n) =
        (cycGPowEquiv p n) (Multiplicative.ofAdd ((p - 1 : ℕ) : ZMod (p ^ n))) := by
      apply Subtype.ext
      rw [cycProjToKerOdd_val p h2 n]
      have h1 : (cycGPowEquiv p n) (Multiplicative.ofAdd (1 : ZMod (p ^ n)) ^ (p - 1)) =
          (cycGPowEquiv p n (Multiplicative.ofAdd (1 : ZMod (p ^ n)))) ^ (p - 1) :=
        map_pow _ _ _
      have h2' : (Multiplicative.ofAdd (1 : ZMod (p ^ n))) ^ (p - 1) =
          Multiplicative.ofAdd ((p - 1 : ℕ) : ZMod (p ^ n)) := by
        apply Multiplicative.toAdd.injective; simp
      rw [← h2', h1, hg1, Subgroup.coe_pow]
    change Multiplicative.ofAdd (_ * Multiplicative.toAdd ((cycGPowEquiv p n).symm _)) = _
    rw [hpow, MulEquiv.symm_apply_apply]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd]
    exact Units.inv_mul _

private lemma cycProj_unitsMap (n : ℕ) (u : (ZMod (p ^ cycExp p (n + 1)))ˣ) :
    cycProj p n (ZMod.unitsMap (pow_dvd_pow p (by rw [cycExp_succ]; omega)) u) =
      Multiplicative.ofAdd
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
          (Multiplicative.toAdd (cycProj p (n + 1) u))) := by
  have _ : NeZero (p ^ cycExp p n) := neZero_pow_cycExp p n
  have _ : NeZero (p ^ cycExp p (n + 1)) := neZero_pow_cycExp p (n + 1)
  have _ : NeZero (p ^ n) := neZero_pow_n p n
  have _ : NeZero (p ^ (n + 1)) := neZero_pow_n p (n + 1)
  have _ : NeZero (cycQ p) := neZero_cycQ p
  have hdvd_exp : p ^ cycExp p n ∣ p ^ cycExp p (n + 1) :=
    pow_dvd_pow p (by rw [cycExp_succ]; omega)
  have hdvd_n : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  have hker_compat : ∀ x : (ZMod.unitsMap (cycQ_dvd_pow_cycExp p (n + 1))).ker,
      ∃ hx : ZMod.unitsMap hdvd_exp x.1 ∈ (ZMod.unitsMap (cycQ_dvd_pow_cycExp p n)).ker,
        (cycGPowEquiv p n).symm ⟨ZMod.unitsMap hdvd_exp x.1, hx⟩ =
          Multiplicative.ofAdd (ZMod.castHom hdvd_n (ZMod (p ^ n))
            (Multiplicative.toAdd ((cycGPowEquiv p (n + 1)).symm x))) := by
    intro x
    have hx : ZMod.unitsMap hdvd_exp x.1 ∈ (ZMod.unitsMap (cycQ_dvd_pow_cycExp p n)).ker := by
      rw [MonoidHom.mem_ker]
      have hcomp := ZMod.unitsMap_comp (cycQ_dvd_pow_cycExp p n) hdvd_exp
      have : ZMod.unitsMap (cycQ_dvd_pow_cycExp p n) (ZMod.unitsMap hdvd_exp x.1) =
          ZMod.unitsMap (cycQ_dvd_pow_cycExp p (n + 1)) x.1 := by
        change ((ZMod.unitsMap (cycQ_dvd_pow_cycExp p n)).comp (ZMod.unitsMap hdvd_exp)) x.1 = _
        rw [hcomp]
      rw [this]; exact x.2
    refine ⟨hx, ?_⟩
    set z := (cycGPowEquiv p (n + 1)).symm x
    have hxz : x = cycGPowEquiv p (n + 1) z := ((cycGPowEquiv p (n + 1)).apply_symm_apply x).symm
    apply (cycGPowEquiv p n).injective
    rw [MulEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [cycGPowEquiv_apply, toAdd_ofAdd]
    change ZMod.unitsMap hdvd_exp x.1 = _
    rw [hxz, cycGPowEquiv_apply, map_pow, cycGUnit_unitsMap p n, ZMod.castHom_apply,
      zmod_val_cast_of_dvd hdvd_n]
    have hpow_mod : ∀ t : ℕ, (cycGUnit p n) ^ (t % p ^ n) = (cycGUnit p n) ^ t := fun t => by
      rw [← orderOf_cycGUnit p n]; exact pow_mod_orderOf (cycGUnit p n) t
    exact (hpow_mod _).symm
  by_cases h2 : p = 2
  · dsimp only [cycProj]
    rw [dif_pos h2, dif_pos h2]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rcases hker_compat (cycProjToKerTwo p h2 (n + 1) u) with ⟨hx, hcompat⟩
    have hsub_eq : cycProjToKerTwo p h2 n (ZMod.unitsMap hdvd_exp u) =
        ⟨ZMod.unitsMap hdvd_exp (cycProjToKerTwo p h2 (n + 1) u).1, hx⟩ := by
      apply Subtype.ext
      change (cycProjToKerTwo p h2 n (ZMod.unitsMap hdvd_exp u) : (ZMod (p ^ cycExp p n))ˣ) =
        ZMod.unitsMap hdvd_exp (cycProjToKerTwo p h2 (n + 1) u).1
      rw [cycProjToKerTwo_val p h2 n, cycProjToKerTwo_val p h2 (n + 1), map_mul]
      have hcomp := ZMod.unitsMap_comp (cycQ_dvd_pow_cycExp p n) hdvd_exp
      have heq_q : ZMod.unitsMap (cycQ_dvd_pow_cycExp p n) (ZMod.unitsMap hdvd_exp u) =
          ZMod.unitsMap (cycQ_dvd_pow_cycExp p (n + 1)) u := by
        change ((ZMod.unitsMap (cycQ_dvd_pow_cycExp p n)).comp (ZMod.unitsMap hdvd_exp)) u = _
        rw [hcomp]
      rw [heq_q]
      by_cases hu : ZMod.unitsMap (cycQ_dvd_pow_cycExp p (n + 1)) u = 1
      · simp [hu]
      · simp only [if_neg hu]
        congr 1
        apply Units.ext
        rw [ZMod.unitsMap_val, Units.val_neg, Units.val_one, Units.val_neg, Units.val_one]
        change -1 = ZMod.castHom hdvd_exp (ZMod (p ^ cycExp p n)) (-1)
        rw [map_neg, map_one]
    rw [hsub_eq, hcompat]
  · dsimp only [cycProj]
    rw [dif_neg h2, dif_neg h2]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rcases hker_compat (cycProjToKerOdd p h2 (n + 1) u) with ⟨hx, hcompat⟩
    have hsub_eq : cycProjToKerOdd p h2 n (ZMod.unitsMap hdvd_exp u) =
        ⟨ZMod.unitsMap hdvd_exp (cycProjToKerOdd p h2 (n + 1) u).1, hx⟩ := by
      apply Subtype.ext
      change (cycProjToKerOdd p h2 n (ZMod.unitsMap hdvd_exp u) : (ZMod (p ^ cycExp p n))ˣ) =
        ZMod.unitsMap hdvd_exp (cycProjToKerOdd p h2 (n + 1) u).1
      rw [cycProjToKerOdd_val p h2 n, cycProjToKerOdd_val p h2 (n + 1), map_pow]
    rw [hsub_eq, hcompat]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, map_mul]
    congr 1
    have hp1 := hp.out.one_lt
    have hcop1 : Nat.Coprime (p - 1) (p ^ n) :=
      (hp.out.coprime_iff_not_dvd.mpr fun hd =>
        absurd (Nat.le_of_dvd (Nat.sub_pos_of_lt hp1) hd) (by omega)).symm.pow_right _
    have hcop2 : Nat.Coprime (p - 1) (p ^ (n + 1)) :=
      (hp.out.coprime_iff_not_dvd.mpr fun hd =>
        absurd (Nat.le_of_dvd (Nat.sub_pos_of_lt hp1) hd) (by omega)).symm.pow_right _
    have hmul : ((p - 1 : ℕ) : ZMod (p ^ n)) *
        ZMod.castHom hdvd_n (ZMod (p ^ n)) (((ZMod.unitOfCoprime (p - 1) hcop2)⁻¹ :
          (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) = 1 := by
      have h1 : ZMod.castHom hdvd_n (ZMod (p ^ n)) (((p - 1 : ℕ) : ZMod (p ^ (n + 1))) *
          (((ZMod.unitOfCoprime (p - 1) hcop2)⁻¹ : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1)))) =
          1 := by
        rw [show ((p - 1 : ℕ) : ZMod (p ^ (n + 1))) = (ZMod.unitOfCoprime (p - 1) hcop2 : _)
          from rfl, Units.mul_inv, map_one]
      rw [map_mul, map_natCast] at h1
      exact h1
    have hunit_mul := congr_arg
      (fun t : ZMod (p ^ n) => (((ZMod.unitOfCoprime (p - 1) hcop1)⁻¹ : (ZMod (p ^ n))ˣ) :
        ZMod (p ^ n)) * t) hmul
    rw [mul_one, ← mul_assoc,
      show ((p - 1 : ℕ) : ZMod (p ^ n)) = (ZMod.unitOfCoprime (p - 1) hcop1 : _) from rfl,
      Units.inv_mul, one_mul] at hunit_mul
    exact hunit_mul.symm

/-! ### 4.4 Unramified `ℤ_p`-tower `unramK p n` and Frobenius `frobPhi p n` -/

private def unramR (n : ℕ) : ℕ := p ^ (p ^ n) - 1

private lemma unramR_pos (n : ℕ) : 0 < unramR p n := by
  unfold unramR
  have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.out.pos
  have h2 : 2 ≤ p ^ (p ^ n) := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  omega

private lemma unramR_dvd_succ (n : ℕ) : unramR p n ∣ unramR p (n + 1) := by
  unfold unramR
  have hpow : p ^ (p ^ (n + 1)) = (p ^ (p ^ n)) ^ p := by rw [← pow_mul, pow_succ]
  rw [hpow]
  have hgeom : (p ^ (p ^ n) - 1) * (∑ j ∈ Finset.range p, (p ^ (p ^ n)) ^ j) =
      (p ^ (p ^ n)) ^ p - 1 := by
    have h1 : 1 ≤ p ^ (p ^ n) := Nat.one_le_pow _ _ hp.out.pos
    have h2 : 1 ≤ (p ^ (p ^ n)) ^ p := Nat.one_le_pow _ _ (pow_pos hp.out.pos _)
    have hz : (((p ^ (p ^ n) : ℤ) - 1) * ∑ j ∈ Finset.range p, (p ^ (p ^ n) : ℤ) ^ j) =
        (p ^ (p ^ n) : ℤ) ^ p - 1 := by
      rw [mul_comm]; exact geom_sum_mul _ p
    have hcast : ((p ^ (p ^ n) - 1 : ℕ) : ℤ) = (p ^ (p ^ n) : ℤ) - 1 := Nat.cast_sub h1
    have hcast2 : (((p ^ (p ^ n)) ^ p - 1 : ℕ) : ℤ) = (p ^ (p ^ n) : ℤ) ^ p - 1 :=
      Nat.cast_sub h2
    exact_mod_cast (by
      push_cast; rw [hcast, hcast2]; simpa using hz :
      (((p ^ (p ^ n) - 1) * ∑ j ∈ Finset.range p, (p ^ (p ^ n)) ^ j : ℕ) : ℤ) =
      (((p ^ (p ^ n)) ^ p - 1 : ℕ) : ℤ))
  exact ⟨∑ j ∈ Finset.range p, (p ^ (p ^ n)) ^ j, hgeom.symm⟩

private lemma unramR_coprime_p (n : ℕ) : Nat.Coprime (unramR p n) p := by
  refine (hp.out.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
  have h1 : 1 ≤ p ^ (p ^ n) := Nat.one_le_pow _ _ hp.out.pos
  have hp_dvd : p ∣ p ^ (p ^ n) := dvd_pow_self p (pow_pos hp.out.pos n).ne'
  have hsub : unramR p n + 1 = p ^ (p ^ n) := Nat.sub_add_cancel h1
  have : p ∣ 1 := (Nat.dvd_add_right hdvd).mp (hsub ▸ hp_dvd)
  exact absurd (Nat.le_of_dvd one_pos this) (by have := hp.out.two_le; omega)

private noncomputable def unramK (n : ℕ) : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.adjoin ℚ_[p] {z : PadicAlgCl p | z ^ unramR p n = 1}

private lemma unramK_le_succ (n : ℕ) : unramK p n ≤ unramK p (n + 1) := by
  rw [unramK, IntermediateField.adjoin_le_iff]
  intro z hz
  refine IntermediateField.subset_adjoin ℚ_[p] _ ?_
  rcases unramR_dvd_succ p n with ⟨q, hq⟩
  change z ^ unramR p (n + 1) = 1
  rw [hq, pow_mul, hz, one_pow]

private lemma unramK_mono : Monotone (unramK p) :=
  monotone_nat_of_le_succ (unramK_le_succ p)

private lemma unramK_eq_adjoin_prim (n : ℕ) {ω : PadicAlgCl p}
    (hω : IsPrimitiveRoot ω (unramR p n)) :
    unramK p n = ℚ_[p]⟮ω⟯ := by
  have _ : NeZero (unramR p n) := ⟨(unramR_pos p n).ne'⟩
  apply le_antisymm
  · rw [unramK, IntermediateField.adjoin_le_iff]
    intro z hz
    obtain ⟨j, _, rfl⟩ := hω.eq_pow_of_pow_eq_one hz
    exact (ℚ_[p]⟮ω⟯).toSubalgebra.pow_mem (IntermediateField.mem_adjoin_simple_self ℚ_[p] ω) j
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.subset_adjoin ℚ_[p] _ hω.pow_eq_one

private instance unramK_fd (n : ℕ) : FiniteDimensional ℚ_[p] ↥(unramK p n) := by
  obtain ⟨ω, hω⟩ := exists_primitiveRoot_padicAlgCl p (unramR p n) (unramR_pos p n)
  rw [unramK_eq_adjoin_prim p n hω]
  exact (fd_and_galois_adjoin_primitiveRoot p (unramR_pos p n) hω).1

private instance unramK_galois (n : ℕ) : IsGalois ℚ_[p] ↥(unramK p n) := by
  obtain ⟨ω, hω⟩ := exists_primitiveRoot_padicAlgCl p (unramR p n) (unramR_pos p n)
  rw [unramK_eq_adjoin_prim p n hω]
  exact (fd_and_galois_adjoin_primitiveRoot p (unramR_pos p n) hω).2

private lemma norm_nat_eq_one_of_coprime {r : ℕ} (hcop : Nat.Coprime r p) :
    ‖(r : PadicAlgCl p)‖ = 1 := by
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0] at hcop; simp [hp.out.ne_one] at hcop
  have hndvd : ¬ p ∣ r := hp.out.coprime_iff_not_dvd.mp hcop.symm
  have hcoe : (r : PadicAlgCl p) = ((r : ℚ_[p]) : PadicAlgCl p) := by simp
  rw [hcoe, PadicAlgCl.norm_extends]
  have hq : (r : ℚ_[p]) = ((r : ℚ) : ℚ_[p]) := by simp
  rw [hq, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hr_ne : ((r : ℚ) : ℚ_[p]) ≠ 0)]
  have hval : ((r : ℚ) : ℚ_[p]).valuation = 0 := by
    rw [Padic.valuation_ratCast (r : ℚ), padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd hndvd, Nat.cast_zero]
  rw [hval, neg_zero, zpow_zero]

private lemma norm_sub_eq_one_of_unramRoot (n : ℕ) {z₁ z₂ : PadicAlgCl p}
    (hz₁ : z₁ ^ unramR p n = 1) (hz₂ : z₂ ^ unramR p n = 1) (hne : z₁ ≠ z₂) :
    ‖z₁ - z₂‖ = 1 := by
  set r := unramR p n
  have hr_pos : 0 < r := unramR_pos p n
  have hz₂_norm : ‖z₂‖ = 1 := norm_eq_one_of_pow_eq_one p hr_pos hz₂
  have hz₂_ne : z₂ ≠ 0 := fun h => by rw [h, norm_zero] at hz₂_norm; norm_num at hz₂_norm
  set z := z₁ / z₂
  have hz_pow : z ^ r = 1 := by rw [div_pow, hz₁, hz₂, div_one]
  have hz_ne1 : z ≠ 1 := fun h => hne (by rw [div_eq_one_iff_eq hz₂_ne] at h; exact h)
  have hnorm_eq : ‖z₁ - z₂‖ = ‖1 - z‖ := by
    have : z₁ - z₂ = -(z₂ * (1 - z)) := by dsimp only [z]; field_simp [hz₂_ne]; ring
    rw [this, norm_neg, norm_mul, hz₂_norm, one_mul]
  rw [hnorm_eq]
  obtain ⟨ω, hω⟩ := exists_primitiveRoot_padicAlgCl p r hr_pos
  have hpoly : (Polynomial.X ^ r - 1 : (PadicAlgCl p)[X]) =
      ∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (ω ^ j)) := by
    have hmonL : (Polynomial.X ^ r - 1 : (PadicAlgCl p)[X]).Monic :=
      Polynomial.monic_X_pow_sub_C 1 hr_pos.ne'
    have hmonR : (∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (ω ^ j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hdegL : (Polynomial.X ^ r - 1 : (PadicAlgCl p)[X]).natDegree = r :=
      Polynomial.natDegree_X_pow_sub_C
    have hdegR : (∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (ω ^ j))).natDegree = r := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one]
    have hpw : Pairwise fun a b : ℕ => a ∈ Finset.range r → b ∈ Finset.range r →
        IsCoprime (Polynomial.X - Polynomial.C (ω ^ a))
          (Polynomial.X - Polynomial.C (ω ^ b)) := by
      intro a b hab ha hb
      refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
      exact IsUnit.mk0 _ (sub_ne_zero.mpr fun heq =>
        hab (hω.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) heq))
    have hdvd : ∀ s : Finset ℕ, s ⊆ Finset.range r →
        (∏ j ∈ s, (Polynomial.X - Polynomial.C (ω ^ j))) ∣
          (Polynomial.X ^ r - 1 : (PadicAlgCl p)[X]) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih =>
        rw [Finset.prod_insert ha]
        have ha_mem : a ∈ Finset.range r := hs (Finset.mem_insert_self a s')
        have ha_dvd : (Polynomial.X - Polynomial.C (ω ^ a)) ∣
            (Polynomial.X ^ r - 1 : (PadicAlgCl p)[X]) := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm,
            pow_mul, hω.pow_eq_one, one_pow, sub_self]
        have hcop : IsCoprime (Polynomial.X - Polynomial.C (ω ^ a))
            (∏ j ∈ s', (Polynomial.X - Polynomial.C (ω ^ j))) :=
          IsCoprime.prod_right fun j hj =>
            hpw (fun h => ha (h ▸ hj)) ha_mem (hs (Finset.mem_insert_of_mem hj))
        exact hcop.mul_dvd ha_dvd (ih fun x hx => hs (Finset.mem_insert_of_mem hx))
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonR hmonL (hdvd _ (Finset.Subset.refl _))
      (by rw [hdegL, hdegR])
  have hgeom : (Polynomial.X - 1 : (PadicAlgCl p)[X]) * (∑ j ∈ Finset.range r, Polynomial.X ^ j) =
      Polynomial.X ^ r - 1 := by
    rw [mul_comm]; exact geom_sum_mul _ r
  have hsplit : (Polynomial.X - 1 : (PadicAlgCl p)[X]) *
      ∏ j ∈ (Finset.range r).erase 0, (Polynomial.X - Polynomial.C (ω ^ j)) =
      Polynomial.X ^ r - 1 := by
    rw [hpoly, ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hr_pos)]
    simp
  have hX1_ne : (Polynomial.X - 1 : (PadicAlgCl p)[X]) ≠ 0 :=
    (Polynomial.monic_X_sub_C (1 : PadicAlgCl p)).ne_zero
  have hquot : ∑ j ∈ Finset.range r, Polynomial.X ^ j =
      ∏ j ∈ (Finset.range r).erase 0, (Polynomial.X - Polynomial.C (ω ^ j)) :=
    mul_left_cancel₀ hX1_ne (hgeom.trans hsplit.symm)
  have hev := congr_arg (Polynomial.eval (1 : PadicAlgCl p)) hquot
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_C] at hev
  have hprod_norm : ∏ j ∈ (Finset.range r).erase 0, ‖1 - ω ^ j‖ = 1 := by
    rw [← norm_prod, ← hev]
    exact norm_nat_eq_one_of_coprime p (unramR_coprime_p p n)
  have hfac_le : ∀ j ∈ (Finset.range r).erase 0, ‖1 - ω ^ j‖ ≤ 1 := by
    intro j _
    have hpow1 : (ω ^ j) ^ r = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    have hnj : ‖ω ^ j‖ = 1 := norm_eq_one_of_pow_eq_one p hr_pos hpow1
    rw [sub_eq_add_neg]
    exact (PadicAlgCl.isNonarchimedean p _ _).trans (by simp [hnj])
  have _ : NeZero r := ⟨hr_pos.ne'⟩
  obtain ⟨j0, hj0_lt, hj0_eq⟩ := hω.eq_pow_of_pow_eq_one hz_pow
  have hj0_ne : j0 ≠ 0 := fun h0 => hz_ne1 (by rw [← hj0_eq, h0, pow_zero])
  have hj0_mem : j0 ∈ (Finset.range r).erase 0 :=
    Finset.mem_erase.mpr ⟨hj0_ne, Finset.mem_range.mpr hj0_lt⟩
  have hrest_le : ∏ j ∈ ((Finset.range r).erase 0).erase j0, ‖1 - ω ^ j‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _)
      (fun j hj => hfac_le j (Finset.mem_of_mem_erase hj))
  have hmul1 : ‖1 - z‖ * ∏ j ∈ ((Finset.range r).erase 0).erase j0, ‖1 - ω ^ j‖ = 1 := by
    rw [← hj0_eq]
    exact (Finset.mul_prod_erase ((Finset.range r).erase 0) (fun j => ‖1 - ω ^ j‖) hj0_mem).trans
      hprod_norm
  have hge1 : 1 ≤ ‖1 - z‖ := by
    nlinarith [norm_nonneg (1 - z), hrest_le]
  exact le_antisymm (hj0_eq ▸ hfac_le j0 hj0_mem) hge1

private lemma unramK_resAut_injective (n : ℕ) :
    Function.Injective (resAutRelHom p (hEF := (⟨bot_le⟩ :
      Fact ((⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) ≤ unramK p n)))) := by
  have hFact : Fact ((⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) ≤ unramK p n) := ⟨bot_le⟩
  intro σ τ hst
  apply Subtype.ext
  have hroot_eq : ∀ z : unramK p n, (z : PadicAlgCl p) ^ unramR p n = 1 → σ.1 z = τ.1 z := by
    intro z hz
    have hnorm_z : ‖(z : PadicAlgCl p)‖ ≤ 1 :=
      (norm_eq_one_of_pow_eq_one p (unramR_pos p n) hz).le
    have hres_eq : kFMk p (unramK p n) (OFAut p (unramK p n) σ.1 ⟨z, hnorm_z⟩) =
        kFMk p (unramK p n) (OFAut p (unramK p n) τ.1 ⟨z, hnorm_z⟩) := by
      have := AlgEquiv.congr_fun hst (kFMk p (unramK p n) ⟨z, hnorm_z⟩)
      exact this
    have hsub_mem : OFAut p (unramK p n) σ.1 ⟨z, hnorm_z⟩ -
        OFAut p (unramK p n) τ.1 ⟨z, hnorm_z⟩ ∈ mF p (unramK p n) := by
      rw [← kFMk_eq_zero_iff, map_sub, sub_eq_zero]; exact hres_eq
    have hlt1 : ‖((σ.1 z : unramK p n) : PadicAlgCl p) - ((τ.1 z : unramK p n) : PadicAlgCl p)‖ <
        1 := by
      change ‖((OFAut p (unramK p n) σ.1 ⟨z, hnorm_z⟩ -
        OFAut p (unramK p n) τ.1 ⟨z, hnorm_z⟩ : unramK p n) : PadicAlgCl p)‖ < 1 at hsub_mem
      simpa [OFAut, AddSubgroupClass.coe_sub] using hsub_mem
    have hσz : ((σ.1 z : unramK p n) : PadicAlgCl p) ^ unramR p n = 1 := by
      have h1 : σ.1 (z ^ unramR p n) = σ.1 1 := by
        congr 1; apply Subtype.ext; simpa using hz
      rw [map_pow, map_one] at h1
      simpa using congr_arg Subtype.val h1
    have hτz : ((τ.1 z : unramK p n) : PadicAlgCl p) ^ unramR p n = 1 := by
      have h1 : τ.1 (z ^ unramR p n) = τ.1 1 := by
        congr 1; apply Subtype.ext; simpa using hz
      rw [map_pow, map_one] at h1
      simpa using congr_arg Subtype.val h1
    by_contra hne
    have hne_val : ((σ.1 z : unramK p n) : PadicAlgCl p) ≠
        ((τ.1 z : unramK p n) : PadicAlgCl p) := fun h => hne (Subtype.ext h)
    have heq1 := norm_sub_eq_one_of_unramRoot p n hσz hτz hne_val
    linarith
  obtain ⟨ω, hω⟩ := exists_primitiveRoot_padicAlgCl p (unramR p n) (unramR_pos p n)
  have hKeq : unramK p n = ℚ_[p]⟮ω⟯ := unramK_eq_adjoin_prim p n hω
  let ωK : unramK p n := ⟨ω, IntermediateField.subset_adjoin ℚ_[p] _ hω.pow_eq_one⟩
  have hagree : σ.1 ωK = τ.1 ωK := hroot_eq ωK hω.pow_eq_one
  have h_alg : IsAlgebraic ℚ_[p] ω := Algebra.IsAlgebraic.isAlgebraic ω
  have hsub_top : Algebra.adjoin ℚ_[p] ({ωK} : Set (unramK p n)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have htop : (unramK p n).toSubalgebra =
        Algebra.adjoin ℚ_[p] ({ω} : Set (PadicAlgCl p)) := by
      rw [hKeq]; exact IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_alg
    have hx : (x : PadicAlgCl p) ∈ Algebra.adjoin ℚ_[p] ({ω} : Set (PadicAlgCl p)) := by
      rw [← htop]; exact x.2
    have hmap : (Algebra.adjoin ℚ_[p] ({ωK} : Set (unramK p n))).map (unramK p n).val =
        Algebra.adjoin ℚ_[p] ({ω} : Set (PadicAlgCl p)) := by
      rw [AlgHom.map_adjoin, Set.image_singleton]; rfl
    rw [← hmap] at hx
    rcases hx with ⟨y, hy, hyx⟩
    rwa [show x = y from Subtype.ext hyx.symm]
  refine AlgEquiv.ext fun x => ?_
  have hx : x ∈ Algebra.adjoin ℚ_[p] ({ωK} : Set (unramK p n)) := by rw [hsub_top]; trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · rintro y hy; rw [Set.mem_singleton_iff.mp hy]; exact hagree
  · intro c; rw [σ.1.commutes, τ.1.commutes]
  · intro a b _ _ ha hb; rw [map_add, map_add, ha, hb]
  · intro a b _ _ ha hb; rw [map_mul, map_mul, ha, hb]

private lemma unramK_lowerRam_zero (n : ℕ) :
    lowerRamSet p (unramK p n) 0 = {1} := by
  have hFact : Fact ((⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) ≤ unramK p n) := ⟨bot_le⟩
  ext σ
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hσ
    have hmem_bot : σ ∈ relGalSubgroup p (bot_le : (⊥ : IntermediateField _ _) ≤ unramK p n) := by
      intro x
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp x.2
      apply Subtype.ext
      have hx : IntermediateField.inclusion (bot_le : (⊥ : IntermediateField _ _) ≤ unramK p n) x =
          algebraMap ℚ_[p] ↥(unramK p n) c := Subtype.ext hc.symm
      rw [hx, σ.commutes]
    have hres1 : resAutRelHom p (hEF := hFact) ⟨σ, hmem_bot⟩ = 1 := by
      ext z
      exact RingEquiv.congr_fun ((lowerRamSet_zero_iff_resAutF p (unramK p n) σ).mp hσ) z
    have heq : (⟨σ, hmem_bot⟩ : relGalSubgroup p _) = 1 :=
      unramK_resAut_injective p n (hres1.trans (map_one _).symm)
    exact congr_arg Subtype.val heq
  · rintro rfl; exact (lowerRamGroup p (unramK p n) 0).one_mem

private lemma unramK_upperRam_zero (n : ℕ) :
    upperRamSet p (unramK p n) 0 = {1} := by
  ext σ
  simp only [upperRamSet, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, hphi, hmem⟩
    have hu0 : u = 0 :=
      (herbrandPhi_spec p (unramK p n)).2.1.injOn (Set.mem_Ici.mpr hu)
        (Set.mem_Ici.mpr (by norm_num)) (hphi.trans (by simp [herbrandPhi]))
    subst hu0
    rw [unramK_lowerRam_zero p n] at hmem
    exact hmem
  · rintro rfl
    exact ⟨0, by norm_num, by simp [herbrandPhi], (lowerRamGroup p (unramK p n) 0).one_mem⟩

private lemma unramK_ramIdx_eq_one (n : ℕ) : ramIdx p (unramK p n) = 1 := by
  have hcard := card_relInertia_eq p (bot_le : (⊥ : IntermediateField _ _) ≤ unramK p n)
  have hrel_top : relGalSubgroup p (bot_le : (⊥ : IntermediateField _ _) ≤ unramK p n) = ⊤ := by
    ext σ; simp only [Subgroup.mem_top, iff_true, relGalSubgroup, Subgroup.mem_mk]
    intro x
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp x.2
    apply Subtype.ext
    have hx : IntermediateField.inclusion (bot_le : (⊥ : IntermediateField _ _) ≤ unramK p n) x =
        algebraMap ℚ_[p] ↥(unramK p n) c := Subtype.ext hc.symm
    rw [hx, σ.commutes]
  rw [hrel_top, top_inf_eq, ramIdx_bot p, Nat.div_one] at hcard
  have hbot : lowerRamGroup p (unramK p n) 0 = ⊥ := by
    ext σ
    change σ ∈ lowerRamSet p (unramK p n) 0 ↔ σ = 1
    rw [unramK_lowerRam_zero p n, Set.mem_singleton_iff]
  rw [hbot, Subgroup.card_bot] at hcard
  exact hcard.symm

private noncomputable def unramResEquiv (n : ℕ) :
    (unramK p n ≃ₐ[ℚ_[p]] unramK p n) ≃*
      (kF p (unramK p n) ≃ₐ[kF p ⊥] kF p (unramK p n)) :=
  have hFact : Fact ((⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) ≤ unramK p n) := ⟨bot_le⟩
  let e1 : (unramK p n ≃ₐ[ℚ_[p]] unramK p n) ≃*
      relGalSubgroup p (bot_le : (⊥ : IntermediateField _ _) ≤ unramK p n) :=
    { toFun := fun σ => ⟨σ, fun x => by
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp x.2
        apply Subtype.ext
        have hx :
            IntermediateField.inclusion (bot_le : (⊥ : IntermediateField _ _) ≤ unramK p n) x =
            algebraMap ℚ_[p] ↥(unramK p n) c := Subtype.ext hc.symm
        rw [hx, σ.commutes]⟩
      invFun := fun σ => σ.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  e1.trans (MulEquiv.ofBijective (resAutRelHom p (hEF := hFact))
    ⟨unramK_resAut_injective p n, resAutRelHom_surjective p (hEF := hFact)⟩)

private lemma kF_bot_card_eq_p :
    @Fintype.card (kF p ⊥) (Fintype.ofFinite (kF p ⊥)) = p := by
  have _ : Finite (kF p ⊥) := kF_finite p ⊥
  let _ : Fintype (kF p ⊥) := Fintype.ofFinite (kF p ⊥)
  rw [Fintype.card_congr (kFBotEquiv p).toEquiv, ZMod.card]

private noncomputable def frobBar (n : ℕ) :
    kF p (unramK p n) ≃ₐ[kF p ⊥] kF p (unramK p n) :=
  let _ : Fintype (kF p ⊥) := Fintype.ofFinite (kF p ⊥)
  have _ : FiniteDimensional (kF p ⊥) (kF p (unramK p n)) :=
    (kF_finiteDimensional_and_le p ⊥ (unramK p n)).1
  have _ : Algebra.IsAlgebraic (kF p ⊥) (kF p (unramK p n)) :=
    Algebra.IsAlgebraic.of_finite (kF p ⊥) (kF p (unramK p n))
  FiniteField.frobeniusAlgEquivOfAlgebraic (kF p ⊥) (kF p (unramK p n))

private lemma frobBar_apply (n : ℕ) (z : kF p (unramK p n)) :
    frobBar p n z = z ^ p := by
  let _ : Fintype (kF p ⊥) := Fintype.ofFinite (kF p ⊥)
  have _ : FiniteDimensional (kF p ⊥) (kF p (unramK p n)) :=
    (kF_finiteDimensional_and_le p ⊥ (unramK p n)).1
  have _ : Algebra.IsAlgebraic (kF p ⊥) (kF p (unramK p n)) :=
    Algebra.IsAlgebraic.of_finite (kF p ⊥) (kF p (unramK p n))
  change FiniteField.frobeniusAlgEquivOfAlgebraic (kF p ⊥) (kF p (unramK p n)) z = z ^ p
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, kF_bot_card_eq_p p]

private noncomputable def frobPhi (n : ℕ) : unramK p n ≃ₐ[ℚ_[p]] unramK p n :=
  (unramResEquiv p n).symm (frobBar p n)

private lemma frobPhi_apply_root (n : ℕ) (z : unramK p n)
    (hz : (z : PadicAlgCl p) ^ unramR p n = 1) :
    frobPhi p n z = z ^ p := by
  have hnorm_z : ‖(z : PadicAlgCl p)‖ ≤ 1 :=
    (norm_eq_one_of_pow_eq_one p (unramR_pos p n) hz).le
  have hres : unramResEquiv p n (frobPhi p n) = frobBar p n :=
    MulEquiv.apply_symm_apply _ _
  have hmk : kFMk p (unramK p n) (OFAut p (unramK p n) (frobPhi p n) ⟨z, hnorm_z⟩) =
      kFMk p (unramK p n) (⟨z, hnorm_z⟩ ^ p) := by
    have h1 := AlgEquiv.congr_fun hres (kFMk p (unramK p n) ⟨z, hnorm_z⟩)
    rw [frobBar_apply p n, ← map_pow] at h1
    exact h1
  have hsub : OFAut p (unramK p n) (frobPhi p n) ⟨z, hnorm_z⟩ - ⟨z, hnorm_z⟩ ^ p ∈
      mF p (unramK p n) := by
    rw [← kFMk_eq_zero_iff, map_sub, sub_eq_zero]; exact hmk
  have hlt1 : ‖((frobPhi p n z : unramK p n) : PadicAlgCl p) -
      ((z ^ p : unramK p n) : PadicAlgCl p)‖ < 1 := by
    have hmem : ‖(((OFAut p (unramK p n) (frobPhi p n) ⟨z, hnorm_z⟩ -
      (⟨z, hnorm_z⟩ : OF p (unramK p n)) ^ p : OF p (unramK p n)) : unramK p n) :
      PadicAlgCl p)‖ < 1 := hsub
    simpa [OFAut, AddSubgroupClass.coe_sub] using hmem
  have h1 : ((frobPhi p n z : unramK p n) : PadicAlgCl p) ^ unramR p n = 1 := by
    have h := congr_arg (frobPhi p n) (Subtype.ext (by simpa using hz) : z ^ unramR p n = 1)
    rw [map_pow, map_one] at h
    simpa using congr_arg Subtype.val h
  have h2 : ((z ^ p : unramK p n) : PadicAlgCl p) ^ unramR p n = 1 := by
    rw [IntermediateField.coe_pow, ← pow_mul, mul_comm, pow_mul, hz, one_pow]
  by_contra hne
  have hne_val : ((frobPhi p n z : unramK p n) : PadicAlgCl p) ≠
      ((z ^ p : unramK p n) : PadicAlgCl p) := fun h => hne (Subtype.ext h)
  have heq1 := norm_sub_eq_one_of_unramRoot p n h1 h2 hne_val
  linarith

private lemma frobPhi_pow_apply_root (n j : ℕ) (z : unramK p n)
    (hz : (z : PadicAlgCl p) ^ unramR p n = 1) :
    ((frobPhi p n) ^ j) z = z ^ (p ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih]
    have hzj : ((z ^ (p ^ j) : unramK p n) : PadicAlgCl p) ^ unramR p n = 1 := by
      rw [IntermediateField.coe_pow, ← pow_mul, mul_comm, pow_mul, hz, one_pow]
    rw [frobPhi_apply_root p n _ hzj, ← pow_mul, ← pow_succ]

private lemma orderOf_frobPhi (n : ℕ) : orderOf (frobPhi p n) = p ^ n := by
  obtain ⟨ω, hω⟩ := exists_primitiveRoot_padicAlgCl p (unramR p n) (unramR_pos p n)
  let ωK : unramK p n := ⟨ω, IntermediateField.subset_adjoin ℚ_[p] _ hω.pow_eq_one⟩
  have hKeq : unramK p n = ℚ_[p]⟮ω⟯ := unramK_eq_adjoin_prim p n hω
  have hsub_top : Algebra.adjoin ℚ_[p] ({ωK} : Set (unramK p n)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have h_alg : IsAlgebraic ℚ_[p] ω := Algebra.IsAlgebraic.isAlgebraic ω
    have htop : (unramK p n).toSubalgebra =
        Algebra.adjoin ℚ_[p] ({ω} : Set (PadicAlgCl p)) := by
      rw [hKeq]; exact IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_alg
    have hx : (x : PadicAlgCl p) ∈ Algebra.adjoin ℚ_[p] ({ω} : Set (PadicAlgCl p)) := by
      rw [← htop]; exact x.2
    have hmap : (Algebra.adjoin ℚ_[p] ({ωK} : Set (unramK p n))).map (unramK p n).val =
        Algebra.adjoin ℚ_[p] ({ω} : Set (PadicAlgCl p)) := by
      rw [AlgHom.map_adjoin, Set.image_singleton]; rfl
    rw [← hmap] at hx
    rcases hx with ⟨y, hy, hyx⟩
    rwa [show x = y from Subtype.ext hyx.symm]
  rw [orderOf_eq_iff (pow_pos hp.out.pos n)]
  refine ⟨?_, fun j hj_lt hj_pos hj_eq => ?_⟩
  · refine AlgEquiv.ext fun x => ?_
    have hx : x ∈ Algebra.adjoin ℚ_[p] ({ωK} : Set (unramK p n)) := by rw [hsub_top]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro y hy
      rw [Set.mem_singleton_iff.mp hy, frobPhi_pow_apply_root p n (p ^ n) ωK hω.pow_eq_one]
      apply Subtype.ext
      change ω ^ (p ^ (p ^ n)) = ω
      have h1 : p ^ (p ^ n) = unramR p n + 1 :=
        (Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)).symm
      rw [h1, pow_succ, hω.pow_eq_one, one_mul]
    · intro c; rw [AlgEquiv.commutes, AlgEquiv.commutes]
    · intro a b _ _ ha hb; rw [map_add, map_add, ha, hb]
    · intro a b _ _ ha hb; rw [map_mul, map_mul, ha, hb]
  · have hω_fix : ((frobPhi p n) ^ j) ωK = ωK := by rw [hj_eq]; rfl
    rw [frobPhi_pow_apply_root p n j ωK hω.pow_eq_one] at hω_fix
    have hω_pow : ω ^ (p ^ j) = ω := congr_arg Subtype.val hω_fix
    have h1 : ω ^ (p ^ j - 1) = 1 := by
      have hpj : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.out.pos
      have hne0 : ω ≠ 0 := hω.ne_zero (unramR_pos p n).ne'
      have hmul : ω ^ (p ^ j - 1) * ω = 1 * ω := by
        rw [← pow_succ, Nat.sub_add_cancel hpj, one_mul, hω_pow]
      exact mul_right_cancel₀ hne0 hmul
    have hdvd : unramR p n ∣ p ^ j - 1 := hω.dvd_of_pow_eq_one _ h1
    have hpos : 0 < p ^ j - 1 := by
      have : 2 ≤ p ^ j := le_trans hp.out.two_le (Nat.le_self_pow hj_pos.ne' p)
      omega
    have hle := Nat.le_of_dvd hpos hdvd
    have hlt : p ^ j < p ^ (p ^ n) := Nat.pow_lt_pow_right hp.out.one_lt hj_lt
    unfold unramR at hle
    omega

private lemma unramK_finrank (n : ℕ) : Module.finrank ℚ_[p] ↥(unramK p n) = p ^ n := by
  have _ : Fact ((⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) ≤ unramK p n) := ⟨bot_le⟩
  have _ : Finite (kF p ⊥) := kF_finite p ⊥
  let _ : Fintype (kF p ⊥) := Fintype.ofFinite (kF p ⊥)
  have _ : Finite (kF p (unramK p n)) := kF_finite p (unramK p n)
  have _ : FiniteDimensional (kF p ⊥) (kF p (unramK p n)) :=
    (kF_finiteDimensional_and_le p ⊥ (unramK p n)).1
  have _ : Algebra.IsAlgebraic (kF p ⊥) (kF p (unramK p n)) :=
    Algebra.IsAlgebraic.of_finite (kF p ⊥) (kF p (unramK p n))
  have h1 : Module.finrank ℚ_[p] ↥(unramK p n) = Nat.card (unramK p n ≃ₐ[ℚ_[p]] unramK p n) :=
    (IsGalois.card_aut_eq_finrank ℚ_[p] ↥(unramK p n)).symm
  have h2 : Nat.card (unramK p n ≃ₐ[ℚ_[p]] unramK p n) =
      Nat.card (kF p (unramK p n) ≃ₐ[kF p ⊥] kF p (unramK p n)) :=
    Nat.card_congr (unramResEquiv p n).toEquiv
  have h3 : Nat.card (kF p (unramK p n) ≃ₐ[kF p ⊥] kF p (unramK p n)) =
      Module.finrank (kF p ⊥) (kF p (unramK p n)) := IsGalois.card_aut_eq_finrank _ _
  have h4 : orderOf (frobBar p n) = Module.finrank (kF p ⊥) (kF p (unramK p n)) :=
    FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (kF p ⊥) (kF p (unramK p n))
  have h5 : orderOf (frobBar p n) = orderOf (frobPhi p n) := by
    rw [← (unramResEquiv p n).orderOf_eq (frobPhi p n), frobPhi, MulEquiv.apply_symm_apply]
  rw [h1, h2, h3, ← h4, h5, orderOf_frobPhi p n]

private noncomputable def unramGalPowHom (n : ℕ) :
    Multiplicative (ZMod (p ^ n)) →* (unramK p n ≃ₐ[ℚ_[p]] unramK p n) where
  toFun z := (frobPhi p n) ^ (Multiplicative.toAdd z).val
  map_one' := by
    have _ : NeZero (p ^ n) := neZero_pow_n p n
    simp
  map_mul' a b := by
    have _ : NeZero (p ^ n) := neZero_pow_n p n
    rw [← pow_add, toAdd_mul, ZMod.val_add]
    have hpow_mod : ∀ t : ℕ, (frobPhi p n) ^ (t % p ^ n) = (frobPhi p n) ^ t := fun t => by
      rw [← orderOf_frobPhi p n]; exact pow_mod_orderOf (frobPhi p n) t
    exact hpow_mod _

private lemma unramGalPowHom_bijective (n : ℕ) : Function.Bijective (unramGalPowHom p n) := by
  have _ : NeZero (p ^ n) := neZero_pow_n p n
  have hinj : Function.Injective (unramGalPowHom p n) := by
    intro a b hab
    apply Multiplicative.toAdd.injective
    have ha : (Multiplicative.toAdd a).val < p ^ n := ZMod.val_lt _
    have hb : (Multiplicative.toAdd b).val < p ^ n := ZMod.val_lt _
    have h2 := pow_inj_mod (x := frobPhi p n) (n := (Multiplicative.toAdd a).val)
      (m := (Multiplicative.toAdd b).val)
    rw [orderOf_frobPhi p n, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
    rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd a), h2.mp hab, ZMod.natCast_zmod_val]
  have hcard : Nat.card (Multiplicative (ZMod (p ^ n))) =
      Nat.card (unramK p n ≃ₐ[ℚ_[p]] unramK p n) := by
    rw [IsGalois.card_aut_eq_finrank, unramK_finrank p n, Nat.card_eq_fintype_card,
      Fintype.card_eq.mpr ⟨Multiplicative.toAdd⟩, ZMod.card]
  exact hinj.bijective_of_nat_card_le hcard.ge

private noncomputable def unramGalEquiv (n : ℕ) :
    (unramK p n ≃ₐ[ℚ_[p]] unramK p n) ≃* Multiplicative (ZMod (p ^ n)) :=
  (MulEquiv.ofBijective (unramGalPowHom p n) (unramGalPowHom_bijective p n)).symm

private lemma unramGalEquiv_symm_apply (n : ℕ) (z : Multiplicative (ZMod (p ^ n))) :
    (unramGalEquiv p n).symm z = (frobPhi p n) ^ (Multiplicative.toAdd z).val := rfl

private lemma unramGalEquiv_frobPhi (n : ℕ) :
    unramGalEquiv p n (frobPhi p n) = Multiplicative.ofAdd (1 : ZMod (p ^ n)) := by
  have _ : NeZero (p ^ n) := neZero_pow_n p n
  apply (unramGalEquiv p n).symm.injective
  rw [MulEquiv.symm_apply_apply, unramGalEquiv_symm_apply, toAdd_ofAdd]
  by_cases hn0 : n = 0
  · subst hn0
    have h1 : (1 : ZMod (p ^ 0)) = 0 := by rw [pow_zero]; exact Subsingleton.elim _ _
    have hord1 : frobPhi p 0 = 1 := by
      have := pow_orderOf_eq_one (frobPhi p 0)
      rwa [orderOf_frobPhi p 0, pow_zero, pow_one] at this
    simp [h1, hord1]
  · have hgt : 1 < p ^ n := lt_of_lt_of_le hp.out.one_lt (Nat.le_self_pow hn0 p)
    have _ : Fact (1 < p ^ n) := ⟨hgt⟩
    have hv : (1 : ZMod (p ^ n)).val = 1 := ZMod.val_one _
    simp [hv]

private lemma frobPhi_res (n : ℕ) :
    resGalHom p (unramK_le_succ p n) (frobPhi p (n + 1)) = frobPhi p n := by
  obtain ⟨ω, hω⟩ := exists_primitiveRoot_padicAlgCl p (unramR p n) (unramR_pos p n)
  let ωK : unramK p n := ⟨ω, IntermediateField.subset_adjoin ℚ_[p] _ hω.pow_eq_one⟩
  have hKeq : unramK p n = ℚ_[p]⟮ω⟯ := unramK_eq_adjoin_prim p n hω
  have hagree : resGalHom p (unramK_le_succ p n) (frobPhi p (n + 1)) ωK = frobPhi p n ωK := by
    apply Subtype.ext
    rw [resGalHom_apply p (unramK_le_succ p n) (frobPhi p (n + 1)) ωK,
      frobPhi_apply_root p n ωK hω.pow_eq_one]
    have hpow_succ : ((IntermediateField.inclusion (unramK_le_succ p n) ωK : unramK p (n + 1)) :
        PadicAlgCl p) ^ unramR p (n + 1) = 1 := by
      rcases unramR_dvd_succ p n with ⟨q, hq⟩
      change ω ^ unramR p (n + 1) = 1
      rw [hq, pow_mul, hω.pow_eq_one, one_pow]
    rw [frobPhi_apply_root p (n + 1) _ hpow_succ, IntermediateField.coe_pow,
      IntermediateField.coe_pow]
    rfl
  have hsub_top : Algebra.adjoin ℚ_[p] ({ωK} : Set (unramK p n)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have h_alg : IsAlgebraic ℚ_[p] ω := Algebra.IsAlgebraic.isAlgebraic ω
    have htop : (unramK p n).toSubalgebra =
        Algebra.adjoin ℚ_[p] ({ω} : Set (PadicAlgCl p)) := by
      rw [hKeq]; exact IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_alg
    have hx : (x : PadicAlgCl p) ∈ Algebra.adjoin ℚ_[p] ({ω} : Set (PadicAlgCl p)) := by
      rw [← htop]; exact x.2
    have hmap : (Algebra.adjoin ℚ_[p] ({ωK} : Set (unramK p n))).map (unramK p n).val =
        Algebra.adjoin ℚ_[p] ({ω} : Set (PadicAlgCl p)) := by
      rw [AlgHom.map_adjoin, Set.image_singleton]; rfl
    rw [← hmap] at hx
    rcases hx with ⟨y, hy, hyx⟩
    rwa [show x = y from Subtype.ext hyx.symm]
  refine AlgEquiv.ext fun x => ?_
  have hx : x ∈ Algebra.adjoin ℚ_[p] ({ωK} : Set (unramK p n)) := by rw [hsub_top]; trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · rintro y hy; rw [Set.mem_singleton_iff.mp hy]; exact hagree
  · intro c; rw [AlgEquiv.commutes, AlgEquiv.commutes]
  · intro a b _ _ ha hb; rw [map_add, map_add, ha, hb]
  · intro a b _ _ ha hb; rw [map_mul, map_mul, ha, hb]

private lemma unramGalEquiv_res (n : ℕ) (σ : unramK p (n + 1) ≃ₐ[ℚ_[p]] unramK p (n + 1)) :
    unramGalEquiv p n (resGalHom p (unramK_le_succ p n) σ) =
      Multiplicative.ofAdd (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
        (Multiplicative.toAdd (unramGalEquiv p (n + 1) σ))) := by
  have _ : NeZero (p ^ n) := neZero_pow_n p n
  have _ : NeZero (p ^ (n + 1)) := neZero_pow_n p (n + 1)
  set z := unramGalEquiv p (n + 1) σ
  have hσ : σ = (frobPhi p (n + 1)) ^ (Multiplicative.toAdd z).val := by
    rw [← unramGalEquiv_symm_apply p (n + 1) z]
    exact ((unramGalEquiv p (n + 1)).symm_apply_apply σ).symm
  have hdvd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  apply (unramGalEquiv p n).symm.injective
  rw [MulEquiv.symm_apply_apply, unramGalEquiv_symm_apply, toAdd_ofAdd, hσ, map_pow,
    frobPhi_res p n, ZMod.castHom_apply, zmod_val_cast_of_dvd hdvd]
  have hpow_mod : ∀ t : ℕ, (frobPhi p n) ^ (t % p ^ n) = (frobPhi p n) ^ t := fun t => by
    rw [← orderOf_frobPhi p n]; exact pow_mod_orderOf (frobPhi p n) t
  exact (hpow_mod _).symm

/-! ### 4.5 Compositum `compM p n = cycF p n ⊔ unramK p n` and its upper ramification -/

private noncomputable def compM (n : ℕ) : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  cycF p n ⊔ unramK p n

private instance compM_fd (n : ℕ) : FiniteDimensional ℚ_[p] ↥(compM p n) :=
  IntermediateField.finiteDimensional_sup (cycF p n) (unramK p n)

private instance compM_galois (n : ℕ) : IsGalois ℚ_[p] ↥(compM p n) := by
  unfold compM; infer_instance

private lemma compM_le_succ (n : ℕ) : compM p n ≤ compM p (n + 1) :=
  sup_le_sup (cycF_le_succ p n) (unramK_le_succ p n)

private lemma compM_mono : Monotone (compM p) :=
  monotone_nat_of_le_succ (compM_le_succ p)

private lemma cycF_inf_unramK_eq_bot (n : ℕ) : cycF p n ⊓ unramK p n = ⊥ := by
  set E := cycF p n ⊓ unramK p n
  have _ : FiniteDimensional ℚ_[p] ↥E := fd_of_le p inf_le_left
  have hramE : ramIdx p E = 1 := by
    have hdvd := ramIdx_dvd_of_le p (inf_le_right : E ≤ unramK p n)
    rw [unramK_ramIdx_eq_one p n] at hdvd
    exact Nat.dvd_one.mp hdvd
  have hef := ramIdx_mul_inertiaDeg_eq_relDeg p (inf_le_left : E ≤ cycF p n)
  rw [hramE, Nat.div_one] at hef
  have hf_pos : 0 < inertiaDeg p (inf_le_left : E ≤ cycF p n) := by
    have : Fact (E ≤ cycF p n) := ⟨inf_le_left⟩
    exact Module.finrank_pos
  have hmul : Module.finrank ℚ_[p] ↥E * relDeg p (inf_le_left : E ≤ cycF p n) =
      Module.finrank ℚ_[p] ↥(cycF p n) := by
    have : Fact (E ≤ cycF p n) := ⟨inf_le_left⟩
    exact Module.finrank_mul_finrank ℚ_[p] ↥E ↥(cycF p n)
  have hramF : ramIdx p (cycF p n) = Module.finrank ℚ_[p] ↥(cycF p n) :=
    (cycF_spec p n).1.trans (cycF_spec p n).2.1.symm
  have hdegE : Module.finrank ℚ_[p] ↥E = 1 := by
    have hE_pos : 0 < Module.finrank ℚ_[p] ↥E := Module.finrank_pos
    have hF_pos : 0 < Module.finrank ℚ_[p] ↥(cycF p n) := Module.finrank_pos
    nlinarith
  rw [eq_bot_iff]
  intro x hx
  have hsub : (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) ≤ E := bot_le
  have h1 : Module.finrank ℚ_[p] ↥(⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) =
      Module.finrank ℚ_[p] ↥E := by
    rw [hdegE, IntermediateField.finrank_bot]
  have htop : ((⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)).toSubmodule :
      Submodule ℚ_[p] (PadicAlgCl p)) = E.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq (fun y hy => hsub hy) h1
  change x ∈ (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)).toSubmodule
  rw [htop]; exact hx

private lemma resGalHom_comp {E₁ E₂ E₃ : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [IsGalois ℚ_[p] ↥E₁] [IsGalois ℚ_[p] ↥E₂]
    (h12 : E₁ ≤ E₂) (h23 : E₂ ≤ E₃) (σ : E₃ ≃ₐ[ℚ_[p]] E₃) :
    resGalHom p h12 (resGalHom p h23 σ) = resGalHom p (le_trans h12 h23) σ := by
  apply AlgEquiv.ext; intro x; apply Subtype.ext
  rw [resGalHom_apply p h12, resGalHom_apply p h23, resGalHom_apply p (le_trans h12 h23)]
  rfl

private lemma resGalHom_restrictNormal {E F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [IsGalois ℚ_[p] ↥E] [IsGalois ℚ_[p] ↥F] (hEF : E ≤ F)
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    resGalHom p hEF (σ.restrictNormal ↥F) = σ.restrictNormal ↥E := by
  apply AlgEquiv.ext; intro x; apply Subtype.ext
  have hc1 := resGalHom_apply p hEF (σ.restrictNormal ↥F) x
  have hc2 : ((σ.restrictNormal ↥F (IntermediateField.inclusion hEF x) : F) :
      PadicAlgCl p) = σ (x : PadicAlgCl p) :=
    AlgEquiv.restrictNormal_commutes σ ↥F _
  have hc3 : ((σ.restrictNormal ↥E x : E) : PadicAlgCl p) = σ (x : PadicAlgCl p) :=
    AlgEquiv.restrictNormal_commutes σ ↥E x
  exact hc1.trans (hc2.trans hc3.symm)

private noncomputable def supGalHom {F K M : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [IsGalois ℚ_[p] ↥F] [IsGalois ℚ_[p] ↥K] (hFM : F ≤ M) (hKM : K ≤ M) :
    (M ≃ₐ[ℚ_[p]] M) →* (F ≃ₐ[ℚ_[p]] F) × (K ≃ₐ[ℚ_[p]] K) :=
  (resGalHom p hFM).prod (resGalHom p hKM)

private lemma supGalHom_bijective {F K M : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] ↥F] [FiniteDimensional ℚ_[p] ↥K] [FiniteDimensional ℚ_[p] ↥M]
    [IsGalois ℚ_[p] ↥F] [IsGalois ℚ_[p] ↥K] [IsGalois ℚ_[p] ↥M]
    (hFM : F ≤ M) (hKM : K ≤ M) (hM_le : M ≤ F ⊔ K) (hFK : F ⊓ K = ⊥) :
    Function.Bijective (supGalHom p hFM hKM) := by
  have hinj : Function.Injective (supGalHom p hFM hKM) := by
    intro σ τ hst
    have hF_eq : resGalHom p hFM σ = resGalHom p hFM τ := congr_arg Prod.fst hst
    have hK_eq : resGalHom p hKM σ = resGalHom p hKM τ := congr_arg Prod.snd hst
    set E := fixedSubfield p M (Subgroup.closure {σ⁻¹ * τ})
    have hFE : F ≤ E := by
      intro x hx
      rw [mem_fixedSubfield_iff p M _ ⟨x, hFM hx⟩]
      intro g hg
      have hgen : (σ⁻¹ * τ) ⟨x, hFM hx⟩ = ⟨x, hFM hx⟩ := by
        apply Subtype.ext
        have h1 := resGalHom_apply p hFM σ ⟨x, hx⟩
        have h2 := resGalHom_apply p hFM τ ⟨x, hx⟩
        rw [hF_eq] at h1
        have h3 : σ ⟨x, hFM hx⟩ = τ ⟨x, hFM hx⟩ := Subtype.ext (h1.symm.trans h2)
        change ((σ.symm (τ ⟨x, hFM hx⟩) : M) : PadicAlgCl p) = x
        rw [← h3, σ.symm_apply_apply]
      refine Subgroup.closure_induction (p := fun g _ => g ⟨x, hFM hx⟩ = ⟨x, hFM hx⟩)
        (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hgen)
        rfl
        (fun a b _ _ ha hb => by change a (b _) = _; rw [hb, ha])
        (fun a _ ha => by
          have := congr_arg a.symm ha; rw [a.symm_apply_apply] at this; exact this.symm)
        hg
    have hKE : K ≤ E := by
      intro x hx
      rw [mem_fixedSubfield_iff p M _ ⟨x, hKM hx⟩]
      intro g hg
      have hgen : (σ⁻¹ * τ) ⟨x, hKM hx⟩ = ⟨x, hKM hx⟩ := by
        apply Subtype.ext
        have h1 := resGalHom_apply p hKM σ ⟨x, hx⟩
        have h2 := resGalHom_apply p hKM τ ⟨x, hx⟩
        rw [hK_eq] at h1
        have h3 : σ ⟨x, hKM hx⟩ = τ ⟨x, hKM hx⟩ := Subtype.ext (h1.symm.trans h2)
        change ((σ.symm (τ ⟨x, hKM hx⟩) : M) : PadicAlgCl p) = x
        rw [← h3, σ.symm_apply_apply]
      refine Subgroup.closure_induction (p := fun g _ => g ⟨x, hKM hx⟩ = ⟨x, hKM hx⟩)
        (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hgen)
        rfl
        (fun a b _ _ ha hb => by change a (b _) = _; rw [hb, ha])
        (fun a _ ha => by
          have := congr_arg a.symm ha; rw [a.symm_apply_apply] at this; exact this.symm)
        hg
    have hME : M ≤ E := le_trans hM_le (sup_le hFE hKE)
    have hinv1 : σ⁻¹ * τ = 1 := by
      apply AlgEquiv.ext; intro x
      have hxE : (x : PadicAlgCl p) ∈ E := hME x.2
      exact (mem_fixedSubfield_iff p M _ x).mp hxE
        (σ⁻¹ * τ) (Subgroup.subset_closure (Set.mem_singleton _))
    exact inv_mul_eq_one.mp hinv1
  have hsurj : Function.Surjective (supGalHom p hFM hKM) := by
    let HF : Subgroup (F ≃ₐ[ℚ_[p]] F) :=
      (relGalSubgroup p hKM).map (resGalHom p hFM)
    have hfix_F : fixedSubfield p F HF = ⊥ := by
      rw [eq_bot_iff, ← hFK]
      intro x hx
      have hxF : x ∈ F := fixedSubfield_le p F HF hx
      refine ⟨hxF, ?_⟩
      have hx_fix : ∀ g ∈ relGalSubgroup p hKM, g ⟨x, hFM hxF⟩ = ⟨x, hFM hxF⟩ := by
        intro g hg
        apply Subtype.ext
        have h1 := (mem_fixedSubfield_iff p F HF ⟨x, hxF⟩).mp hx
          (resGalHom p hFM g) (Subgroup.mem_map.mpr ⟨g, hg, rfl⟩)
        have h2 := resGalHom_apply p hFM g ⟨x, hxF⟩
        change ((g (IntermediateField.inclusion hFM ⟨x, hxF⟩) : M) : PadicAlgCl p) = x
        rw [← h2, h1]
      let K_in_M : IntermediateField ℚ_[p] ↥M :=
        IntermediateField.restrict hKM
      have hfix_KM : K_in_M.fixingSubgroup = relGalSubgroup p hKM := by
        ext g
        simp only [IntermediateField.mem_fixingSubgroup_iff, relGalSubgroup, Subgroup.mem_mk]
        constructor
        · intro h y
          exact h (IntermediateField.inclusion hKM y)
            ((IntermediateField.mem_restrict hKM _).mpr y.2)
        · intro h y hy
          exact h ⟨(y : PadicAlgCl p), (IntermediateField.mem_restrict hKM y).mp hy⟩
      have hx_in_fixed : (⟨x, hFM hxF⟩ : M) ∈
          IntermediateField.fixedField K_in_M.fixingSubgroup := by
        rintro ⟨g, hg⟩
        rw [hfix_KM] at hg
        exact hx_fix g hg
      rw [IsGalois.fixedField_fixingSubgroup K_in_M] at hx_in_fixed
      exact (IntermediateField.mem_restrict hKM _).mp hx_in_fixed
    have hHF_top : HF = ⊤ := by
      rw [← relGalSubgroup_fixedSubfield p F HF]
      ext g
      simp only [Subgroup.mem_top, iff_true, relGalSubgroup, Subgroup.mem_mk]
      intro x
      have hx_bot : (x : PadicAlgCl p) ∈ (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) := by
        rw [← hfix_F]; exact x.2
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hx_bot
      apply Subtype.ext
      have hx : IntermediateField.inclusion (fixedSubfield_le p F HF) x =
          algebraMap ℚ_[p] ↥F c := Subtype.ext hc.symm
      rw [hx, g.commutes]
    rintro ⟨σF, σK⟩
    rcases resGalHom_surjective p hKM σK with ⟨τ, hτK⟩
    have hmemHF : σF * (resGalHom p hFM τ)⁻¹ ∈ HF := by rw [hHF_top]; trivial
    rcases Subgroup.mem_map.mp hmemHF with ⟨h, hhK, hhF⟩
    refine ⟨h * τ, Prod.ext ?_ ?_⟩
    · change resGalHom p hFM (h * τ) = σF
      rw [map_mul, hhF, inv_mul_cancel_right]
    · change resGalHom p hKM (h * τ) = σK
      rw [map_mul, resGalHom_eq_one_of_mem p hKM hhK, one_mul, hτK]
  exact ⟨hinj, hsurj⟩

private lemma cycF_le_compM (n : ℕ) : cycF p n ≤ compM p n := le_sup_left

private lemma unramK_le_compM (n : ℕ) : unramK p n ≤ compM p n := le_sup_right

private noncomputable def compGalHom (n : ℕ) :
    (compM p n ≃ₐ[ℚ_[p]] compM p n) →*
      (cycF p n ≃ₐ[ℚ_[p]] cycF p n) × (unramK p n ≃ₐ[ℚ_[p]] unramK p n) :=
  supGalHom p (cycF_le_compM p n) (unramK_le_compM p n)

private lemma compGalHom_bijective (n : ℕ) : Function.Bijective (compGalHom p n) :=
  supGalHom_bijective p (cycF_le_compM p n) (unramK_le_compM p n) le_rfl
    (cycF_inf_unramK_eq_bot p n)

private noncomputable def compGalEquiv (n : ℕ) :
    (compM p n ≃ₐ[ℚ_[p]] compM p n) ≃*
      (cycF p n ≃ₐ[ℚ_[p]] cycF p n) × (unramK p n ≃ₐ[ℚ_[p]] unramK p n) :=
  MulEquiv.ofBijective (compGalHom p n) (compGalHom_bijective p n)

private lemma compM_finrank (n : ℕ) :
    Module.finrank ℚ_[p] ↥(compM p n) = (cycE p * p ^ n) * p ^ n := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr (compGalEquiv p n).toEquiv, Nat.card_prod,
    IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, (cycF_spec p n).2.1,
    unramK_finrank p n]

private lemma compM_ramIdx_eq (n : ℕ) : ramIdx p (compM p n) = ramIdx p (cycF p n) := by
  have hFM : cycF p n ≤ compM p n := le_sup_left
  have hKM : unramK p n ≤ compM p n := le_sup_right
  have hdvd : ramIdx p (cycF p n) ∣ ramIdx p (compM p n) := ramIdx_dvd_of_le p hFM
  have hle_e : ramIdx p (cycF p n) ≤ ramIdx p (compM p n) :=
    Nat.le_of_dvd (ramIdx_pos p (compM p n)) hdvd
  have hfK : inertiaDeg p (bot_le : (⊥ : IntermediateField _ _) ≤ unramK p n) = p ^ n := by
    have hef := ramIdx_mul_inertiaDeg_eq_relDeg p
      (bot_le : (⊥ : IntermediateField _ _) ≤ unramK p n)
    rw [unramK_ramIdx_eq_one p n, ramIdx_bot p, Nat.div_one, one_mul, relDeg_bot p,
      unramK_finrank p n] at hef
    exact hef
  have hle_f : p ^ n ≤ inertiaDeg p (bot_le : (⊥ : IntermediateField _ _) ≤ compM p n) := by
    have _ : Fact ((⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) ≤ unramK p n) := ⟨bot_le⟩
    have _ : Fact (unramK p n ≤ compM p n) := ⟨hKM⟩
    have _ : Fact ((⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) ≤ compM p n) := ⟨bot_le⟩
    have _ : IsScalarTower (kF p ⊥) (kF p (unramK p n)) (kF p (compM p n)) :=
      ⟨fun a b c => by
        rcases kFMk_surjective p ⊥ a with ⟨x, rfl⟩
        rcases kFMk_surjective p (unramK p n) b with ⟨y, rfl⟩
        rcases kFMk_surjective p (compM p n) c with ⟨z, rfl⟩
        change kFMap p hKM (kFMap p bot_le (kFMk p ⊥ x) * kFMk p (unramK p n) y) *
            kFMk p (compM p n) z =
          kFMap p bot_le (kFMk p ⊥ x) * (kFMap p hKM (kFMk p (unramK p n) y) *
            kFMk p (compM p n) z)
        rw [map_mul, mul_assoc]; rfl⟩
    have _ : FiniteDimensional (kF p ⊥) (kF p (unramK p n)) :=
      (kF_finiteDimensional_and_le p ⊥ (unramK p n)).1
    have _ : FiniteDimensional (kF p (unramK p n)) (kF p (compM p n)) :=
      (kF_finiteDimensional_and_le p (unramK p n) (compM p n)).1
    have hmul := Module.finrank_mul_finrank (kF p ⊥) (kF p (unramK p n)) (kF p (compM p n))
    have hpos : 0 < Module.finrank (kF p (unramK p n)) (kF p (compM p n)) := Module.finrank_pos
    change Module.finrank (kF p ⊥) (kF p (unramK p n)) = p ^ n at hfK
    change p ^ n ≤ Module.finrank (kF p ⊥) (kF p (compM p n))
    rw [← hmul, hfK]
    exact Nat.le_mul_of_pos_right _ hpos
  have hefM := ramIdx_mul_inertiaDeg_eq_relDeg p
    (bot_le : (⊥ : IntermediateField _ _) ≤ compM p n)
  rw [ramIdx_bot p, Nat.div_one, relDeg_bot p, compM_finrank p n, ← (cycF_spec p n).1] at hefM
  have he_pos : 0 < ramIdx p (cycF p n) := ramIdx_pos p (cycF p n)
  have hp_pos : 0 < p ^ n := pow_pos hp.out.pos n
  nlinarith

private lemma compM_lowerRamSet_zero (n : ℕ) :
    lowerRamSet p (compM p n) 0 = {σ | (compGalEquiv p n σ).2 = 1} := by
  let hKM : unramK p n ≤ compM p n := le_sup_right
  have hsub : lowerRamGroup p (compM p n) 0 ≤ relGalSubgroup p hKM := by
    intro σ hσ
    have hres : resGalHom p hKM σ ∈ lowerRamSet p (unramK p n) 0 := by
      rw [← resGalHom_image_lowerRamSet_zero p hKM]; exact ⟨σ, hσ, rfl⟩
    rw [unramK_lowerRam_zero p n, Set.mem_singleton_iff] at hres
    rw [← resGalHom_ker p hKM]; exact hres
  have hcard1 : Nat.card ↥(lowerRamGroup p (compM p n) 0) = ramIdx p (cycF p n) := by
    have h := card_relInertia_eq p (bot_le : (⊥ : IntermediateField _ _) ≤ compM p n)
    have hrel_top : relGalSubgroup p (bot_le : (⊥ : IntermediateField _ _) ≤ compM p n) = ⊤ := by
      ext σ; simp only [Subgroup.mem_top, iff_true, relGalSubgroup, Subgroup.mem_mk]
      intro x
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp x.2
      apply Subtype.ext
      have hx : IntermediateField.inclusion (bot_le : (⊥ : IntermediateField _ _) ≤ compM p n) x =
          algebraMap ℚ_[p] ↥(compM p n) c := Subtype.ext hc.symm
      rw [hx, σ.commutes]
    rw [hrel_top, top_inf_eq, ramIdx_bot p, Nat.div_one, compM_ramIdx_eq p n] at h
    exact h
  have hcard2 : Nat.card ↥(relGalSubgroup p hKM) = ramIdx p (cycF p n) := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (resGalHom p hKM).ker
    have hq : Nat.card ((compM p n ≃ₐ[ℚ_[p]] compM p n) ⧸ (resGalHom p hKM).ker) =
        Nat.card (unramK p n ≃ₐ[ℚ_[p]] unramK p n) :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
        (resGalHom_surjective p hKM)).toEquiv
    rw [hq, resGalHom_ker p hKM, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
      compM_finrank p n, unramK_finrank p n, ← (cycF_spec p n).1] at hlag
    have hp_pos : 0 < p ^ n := pow_pos hp.out.pos n
    nlinarith
  have heq_sub : lowerRamGroup p (compM p n) 0 = relGalSubgroup p hKM := by
    apply Subgroup.eq_of_le_of_card_ge hsub
    rw [hcard1, hcard2]
  ext σ
  change σ ∈ lowerRamGroup p (compM p n) 0 ↔ _
  rw [heq_sub, ← resGalHom_ker p hKM, MonoidHom.mem_ker]
  rfl

private lemma compM_lowerRamSet_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    lowerRamSet p (compM p n) u =
      {σ | (compGalEquiv p n σ).1 ∈ lowerRamSet p (cycF p n) u ∧
        (compGalEquiv p n σ).2 = 1} := by
  let hFM : cycF p n ≤ compM p n := le_sup_left
  let πM : compM p n := IntermediateField.inclusion hFM (cycPi p n)
  have hπM_ne : πM ≠ 0 := fun h =>
    cycPi_ne_zero p n ((IntermediateField.inclusion hFM).injective (h.trans (map_zero _).symm))
  have hπM_val : valF p (compM p n) πM = 1 := by
    have h1 := valF_of_le p hFM (cycPi p n)
    change valF p (compM p n) πM =
      ((ramIdx p (compM p n) / ramIdx p (cycF p n) : ℕ) : ℤ) * valF p (cycF p n) (cycPi p n) at h1
    rw [compM_ramIdx_eq p n, Nat.div_self (ramIdx_pos p (cycF p n)), (cycF_spec p n).2.2.1] at h1
    simpa using h1
  ext σ
  by_cases hK1 : (compGalEquiv p n σ).2 = 1
  · have hσ0 : σ ∈ lowerRamSet p (compM p n) 0 := by rw [compM_lowerRamSet_zero p n]; exact hK1
    have hF0 : (compGalEquiv p n σ).1 ∈ lowerRamSet p (cycF p n) 0 := by
      rw [(cycF_spec p n).2.2.2]; trivial
    change _ ↔ (compGalEquiv p n σ).1 ∈ lowerRamSet p (cycF p n) u ∧ (compGalEquiv p n σ).2 = 1
    rw [mem_lowerRamSet_iff_valF_uniformizer p (compM p n) hπM_ne hπM_val hσ0,
      mem_lowerRamSet_iff_valF_uniformizer p (cycF p n) (cycPi_ne_zero p n)
        (cycF_spec p n).2.2.1 hF0]
    have h1_iff : σ = 1 ↔ (compGalEquiv p n σ).1 = 1 := by
      constructor
      · rintro rfl; simp
      · intro hF1
        apply (compGalEquiv p n).injective
        rw [map_one]
        exact Prod.ext hF1 hK1
    have hval_eq : valF p (compM p n) (σ πM - πM) =
        valF p (cycF p n) ((compGalEquiv p n σ).1 (cycPi p n) - cycPi p n) := by
      have hinc : σ πM - πM = IntermediateField.inclusion hFM
          ((compGalEquiv p n σ).1 (cycPi p n) - cycPi p n) := by
        apply Subtype.ext
        rw [AddSubgroupClass.coe_sub]
        change ((σ (IntermediateField.inclusion hFM (cycPi p n)) : compM p n) : PadicAlgCl p) - _ =
          (((compGalEquiv p n σ).1 (cycPi p n) : cycF p n) : PadicAlgCl p) - _
        rw [← resGalHom_apply p hFM σ (cycPi p n)]; rfl
      rw [hinc]
      have h1 := valF_of_le p hFM ((compGalEquiv p n σ).1 (cycPi p n) - cycPi p n)
      change valF p (compM p n) (IntermediateField.inclusion hFM _) =
        ((ramIdx p (compM p n) / ramIdx p (cycF p n) : ℕ) : ℤ) * _ at h1
      rw [compM_ramIdx_eq p n, Nat.div_self (ramIdx_pos p (cycF p n)), Nat.cast_one, one_mul] at h1
      exact h1
    rw [h1_iff, hval_eq]
    simp [hK1]
  · change _ ↔ (compGalEquiv p n σ).1 ∈ lowerRamSet p (cycF p n) u ∧ (compGalEquiv p n σ).2 = 1
    simp only [hK1, and_false, iff_false]
    intro hσu
    have hσ0 : σ ∈ lowerRamSet p (compM p n) 0 := lowerRamSet_antitone p (compM p n) hu hσu
    rw [compM_lowerRamSet_zero p n] at hσ0
    exact hK1 hσ0

private lemma compM_herbrandPhi (n : ℕ) (u : ℝ) :
    herbrandPhi p (compM p n) u = herbrandPhi p (cycF p n) u := by
  have hncard : ∀ k : ℕ, (lowerRamSet p (compM p n) (k : ℝ)).ncard =
      (lowerRamSet p (cycF p n) (k : ℝ)).ncard := by
    intro k
    rw [compM_lowerRamSet_nonneg p n (Nat.cast_nonneg k)]
    have hbij : Set.BijOn (fun σ => (compGalEquiv p n σ).1)
        {σ | (compGalEquiv p n σ).1 ∈ lowerRamSet p (cycF p n) (k : ℝ) ∧
          (compGalEquiv p n σ).2 = 1}
        (lowerRamSet p (cycF p n) (k : ℝ)) := by
      refine ⟨fun σ hσ => hσ.1, fun σ₁ hσ₁ σ₂ hσ₂ heq => ?_, fun τ hτ => ?_⟩
      · apply (compGalEquiv p n).injective
        exact Prod.ext heq (hσ₁.2.trans hσ₂.2.symm)
      · refine ⟨(compGalEquiv p n).symm (τ, 1), ?_, ?_⟩
        · simp [hτ]
        · simp
    exact (Set.ncard_congr (fun σ _ => (compGalEquiv p n σ).1)
      (fun σ hσ => hσ.1)
      (fun σ₁ σ₂ hσ₁ hσ₂ heq => hbij.2.1 hσ₁ hσ₂ heq)
      (fun τ hτ => by rcases hbij.2.2 hτ with ⟨σ, hσ, rfl⟩; exact ⟨σ, hσ, rfl⟩))
  unfold herbrandPhi
  by_cases hu : u ≤ 0
  · simp [hu]
  · simp only [if_neg hu]
    have h0 := hncard 0
    simp only [Nat.cast_zero] at h0
    rw [h0, hncard (⌊u⌋₊ + 1)]
    congr 2
    exact Finset.sum_congr rfl fun k _ => by rw [hncard k]

private lemma compM_mem_upperRamSet_of_cycF (n : ℕ) {v : ℝ} (_hv : -1 ≤ v)
    {σF : cycF p n ≃ₐ[ℚ_[p]] cycF p n} (hσF : σF ∈ upperRamSet p (cycF p n) v) :
    (compGalEquiv p n).symm (σF, 1) ∈ upperRamSet p (compM p n) v := by
  rcases hσF with ⟨u, hu, hphi, hmem⟩
  refine ⟨u, hu, by rw [compM_herbrandPhi p n u, hphi], ?_⟩
  by_cases hu0 : 0 ≤ u
  · rw [compM_lowerRamSet_nonneg p n hu0]
    simp [hmem]
  · push Not at hu0
    have hmem0 : (compGalEquiv p n).symm (σF, 1) ∈ lowerRamSet p (compM p n) 0 := by
      rw [compM_lowerRamSet_zero p n]; simp
    exact lowerRamSet_antitone p (compM p n) hu0.le hmem0

/-! ### 4.6 Diagonal APF family `diagL p k` and final counterexample -/

private noncomputable def diagHom (k n : ℕ) :
    (compM p n ≃ₐ[ℚ_[p]] compM p n) →* Multiplicative (ZMod (p ^ n)) :=
  have _ : NeZero (p ^ n) := neZero_pow_n p n
  { toFun := fun σ =>
      cycProj p n (cycGalEquiv p n (compGalEquiv p n σ).1) *
        ((unramGalEquiv p n (compGalEquiv p n σ).2)⁻¹) ^ k
    map_one' := by simp
    map_mul' := fun σ τ => by
      simp only [map_mul, Prod.fst_mul, Prod.snd_mul, mul_inv_rev, mul_pow]
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_pow, toAdd_inv]
      ring }

private lemma diagHom_apply_cycG (k n : ℕ) (z : Multiplicative (ZMod (p ^ n))) :
    diagHom p k n ((compGalEquiv p n).symm
      ((cycGalEquiv p n).symm ((cycGUnit p n) ^ (Multiplicative.toAdd z).val), 1)) = z := by
  have _ : NeZero (p ^ n) := neZero_pow_n p n
  change cycProj p n (cycGalEquiv p n ((compGalEquiv p n ((compGalEquiv p n).symm _)).1)) *
    ((unramGalEquiv p n ((compGalEquiv p n ((compGalEquiv p n).symm _)).2))⁻¹) ^ k = z
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, map_one, inv_one, one_pow, mul_one,
    map_pow, cycProj_cycGUnit p n]
  apply Multiplicative.toAdd.injective
  simp

private lemma diagHom_surjective (k n : ℕ) : Function.Surjective (diagHom p k n) :=
  fun z => ⟨_, diagHom_apply_cycG p k n z⟩

private lemma compGalEquiv_fst (n : ℕ) (σ : compM p n ≃ₐ[ℚ_[p]] compM p n) :
    (compGalEquiv p n σ).1 = resGalHom p (cycF_le_compM p n) σ := rfl

private lemma compGalEquiv_snd (n : ℕ) (σ : compM p n ≃ₐ[ℚ_[p]] compM p n) :
    (compGalEquiv p n σ).2 = resGalHom p (unramK_le_compM p n) σ := rfl

private lemma compGalEquiv_fst_res (n : ℕ)
    (σ : compM p (n + 1) ≃ₐ[ℚ_[p]] compM p (n + 1)) :
    (compGalEquiv p n (resGalHom p (compM_le_succ p n) σ)).1 =
      resGalHom p (cycF_le_succ p n) (compGalEquiv p (n + 1) σ).1 := by
  rw [compGalEquiv_fst, compGalEquiv_fst, resGalHom_comp, resGalHom_comp]

private lemma compGalEquiv_snd_res (n : ℕ)
    (σ : compM p (n + 1) ≃ₐ[ℚ_[p]] compM p (n + 1)) :
    (compGalEquiv p n (resGalHom p (compM_le_succ p n) σ)).2 =
      resGalHom p (unramK_le_succ p n) (compGalEquiv p (n + 1) σ).2 := by
  rw [compGalEquiv_snd, compGalEquiv_snd, resGalHom_comp, resGalHom_comp]

private lemma diagHom_res (k n : ℕ) (σ : compM p (n + 1) ≃ₐ[ℚ_[p]] compM p (n + 1)) :
    diagHom p k n (resGalHom p (compM_le_succ p n) σ) =
      Multiplicative.ofAdd (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
        (Multiplicative.toAdd (diagHom p k (n + 1) σ))) := by
  have _ : NeZero (p ^ n) := neZero_pow_n p n
  have _ : NeZero (p ^ (n + 1)) := neZero_pow_n p (n + 1)
  change cycProj p n (cycGalEquiv p n (compGalEquiv p n _).1) *
      ((unramGalEquiv p n (compGalEquiv p n _).2)⁻¹) ^ k = _
  rw [compGalEquiv_fst_res p n, compGalEquiv_snd_res p n, cycGalEquiv_res p n,
    cycProj_unitsMap p n, unramGalEquiv_res p n]
  apply Multiplicative.toAdd.injective
  simp only [diagHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_mul, toAdd_pow, toAdd_inv,
    toAdd_ofAdd, map_add, map_nsmul, map_neg]

private noncomputable def diagLn (k n : ℕ) : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  fixedSubfield p (compM p n) (diagHom p k n).ker

private lemma diagLn_le_compM (k n : ℕ) : diagLn p k n ≤ compM p n :=
  fixedSubfield_le p (compM p n) (diagHom p k n).ker

private instance diagLn_fd (k n : ℕ) : FiniteDimensional ℚ_[p] ↥(diagLn p k n) :=
  fd_of_le p (diagLn_le_compM p k n)

private lemma diagLn_le_succ (k n : ℕ) : diagLn p k n ≤ diagLn p k (n + 1) := by
  intro x hx
  have hxM : x ∈ compM p n := diagLn_le_compM p k n hx
  rw [diagLn, mem_fixedSubfield_iff p (compM p (n + 1)) _ ⟨x, compM_le_succ p n hxM⟩]
  intro σ hσ
  have hres_ker : resGalHom p (compM_le_succ p n) σ ∈ (diagHom p k n).ker := by
    rw [MonoidHom.mem_ker, diagHom_res p k n σ]
    rw [MonoidHom.mem_ker] at hσ
    rw [hσ, toAdd_one, map_zero, ofAdd_zero]
  have hfix := (mem_fixedSubfield_iff p (compM p n) _ ⟨x, hxM⟩).mp hx
    (resGalHom p (compM_le_succ p n) σ) hres_ker
  apply Subtype.ext
  have hc := resGalHom_apply p (compM_le_succ p n) σ ⟨x, hxM⟩
  change ((σ (IntermediateField.inclusion (compM_le_succ p n) ⟨x, hxM⟩) : compM p (n + 1)) :
    PadicAlgCl p) = x
  rw [← hc, hfix]

private lemma diagLn_mono (k : ℕ) : Monotone (diagLn p k) :=
  monotone_nat_of_le_succ (diagLn_le_succ p k)

private lemma diagLn_finrank (k n : ℕ) : Module.finrank ℚ_[p] ↥(diagLn p k n) = p ^ n := by
  have _ : NeZero (p ^ n) := neZero_pow_n p n
  have hmul : Module.finrank ℚ_[p] ↥(diagLn p k n) * relDeg p (diagLn_le_compM p k n) =
      Module.finrank ℚ_[p] ↥(compM p n) := by
    have : Fact (diagLn p k n ≤ compM p n) := ⟨diagLn_le_compM p k n⟩
    exact Module.finrank_mul_finrank ℚ_[p] ↥(diagLn p k n) ↥(compM p n)
  have hrel : relDeg p (diagLn_le_compM p k n) = Nat.card ↥(diagHom p k n).ker :=
    relDeg_fixedSubfield p (compM p n) (diagHom p k n).ker
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (diagHom p k n).ker
  have hq : Nat.card ((compM p n ≃ₐ[ℚ_[p]] compM p n) ⧸ (diagHom p k n).ker) =
      Nat.card (Multiplicative (ZMod (p ^ n))) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ (diagHom_surjective p k n)).toEquiv
  rw [hq, IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card,
    Fintype.card_eq.mpr ⟨Multiplicative.toAdd⟩, ZMod.card] at hlag
  rw [hrel] at hmul
  have hker_pos : 0 < Nat.card ↥(diagHom p k n).ker := Nat.card_pos
  nlinarith

private noncomputable def diagL (k : ℕ) : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  ⨆ n, diagLn p k n

private lemma diagL_not_fd (k : ℕ) : ¬ FiniteDimensional ℚ_[p] ↥(diagL p k) := by
  intro hfd
  set d := Module.finrank ℚ_[p] ↥(diagL p k)
  have hle : diagLn p k d ≤ diagL p k := le_iSup (diagLn p k) d
  have hfin_le : Module.finrank ℚ_[p] ↥(diagLn p k d) ≤ d := by
    have hsub : (diagLn p k d).toSubmodule ≤ (diagL p k).toSubmodule := fun x hx => hle hx
    exact Submodule.finrank_mono hsub
  rw [diagLn_finrank p k d] at hfin_le
  have hlt : d < p ^ d := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp.out.two_le d)
  omega

private lemma diagHom_ker_res_surjective (k n : ℕ) :
    ∀ σ ∈ (diagHom p k n).ker, ∃ σ' ∈ (diagHom p k (n + 1)).ker,
      resGalHom p (compM_le_succ p n) σ' = σ := by
  intro σ hσ
  have _ : NeZero (p ^ n) := neZero_pow_n p n
  have _ : NeZero (p ^ (n + 1)) := neZero_pow_n p (n + 1)
  rcases resGalHom_surjective p (compM_le_succ p n) σ with ⟨σ0, hσ0⟩
  set z : Multiplicative (ZMod (p ^ (n + 1))) := diagHom p k (n + 1) σ0
  have hz_cast : ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
      (Multiplicative.toAdd z) = 0 := by
    have h1 := diagHom_res p k n σ0
    rw [hσ0, MonoidHom.mem_ker.mp hσ] at h1
    have h2 := congr_arg Multiplicative.toAdd h1
    simpa using h2.symm
  have hdvd_z : p ^ n ∣ (Multiplicative.toAdd z).val := by
    have h1 : (((Multiplicative.toAdd z).val : ℕ) : ZMod (p ^ n)) = 0 := by
      have hc : ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
          ((Multiplicative.toAdd z).val : ZMod (p ^ (n + 1))) =
          ((Multiplicative.toAdd z).val : ZMod (p ^ n)) := map_natCast _ _
      rw [ZMod.natCast_zmod_val] at hc
      rw [← hc, hz_cast]
    exact (ZMod.natCast_eq_zero_iff _ _).mp h1
  let δ : compM p (n + 1) ≃ₐ[ℚ_[p]] compM p (n + 1) :=
    (compGalEquiv p (n + 1)).symm
      ((cycGalEquiv p (n + 1)).symm ((cycGUnit p (n + 1)) ^ (Multiplicative.toAdd z).val), 1)
  have hδ_diag : diagHom p k (n + 1) δ = z := diagHom_apply_cycG p k (n + 1) z
  have hδ_res : resGalHom p (compM_le_succ p n) δ = 1 := by
    apply (compGalEquiv p n).injective
    rw [map_one]
    apply Prod.ext
    · rw [compGalEquiv_fst_res p n]
      apply (cycGalEquiv p n).injective
      rw [cycGalEquiv_res p n, Prod.fst_one, map_one]
      have hfst : (compGalEquiv p (n + 1) δ).1 =
          (cycGalEquiv p (n + 1)).symm ((cycGUnit p (n + 1)) ^ (Multiplicative.toAdd z).val) := by
        simp [δ]
      rw [hfst, MulEquiv.apply_symm_apply, map_pow, cycGUnit_unitsMap p n]
      rcases hdvd_z with ⟨q, hq⟩
      rw [hq, pow_mul, ← orderOf_cycGUnit p n, pow_orderOf_eq_one, one_pow]
    · rw [compGalEquiv_snd_res p n]
      have hsnd : (compGalEquiv p (n + 1) δ).2 = 1 := by simp [δ]
      rw [hsnd, map_one, Prod.snd_one]
  refine ⟨δ⁻¹ * σ0, ?_, ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_inv, hδ_diag, inv_mul_cancel]
  · rw [map_mul, map_inv, hδ_res, inv_one, one_mul, hσ0]

private lemma diagL_inf_compM (k n : ℕ) : diagL p k ⊓ compM p n = diagLn p k n := by
  apply le_antisymm
  · intro x ⟨hxL, hxM⟩
    rcases (mem_iSup_of_monotone p (diagLn p k) (diagLn_mono p k) x).mp hxL with ⟨N, hxN⟩
    have hx_le : ∀ d : ℕ, x ∈ diagLn p k (n + d) → x ∈ diagLn p k n := by
      intro d
      induction d with
      | zero => exact id
      | succ d ih =>
        intro hxd
        apply ih
        rw [diagLn, mem_fixedSubfield_iff p (compM p (n + d)) _
          ⟨x, compM_mono p (Nat.le_add_right n d) hxM⟩]
        intro σ hσ
        rcases diagHom_ker_res_surjective p k (n + d) σ hσ with ⟨σ', hσ', hres⟩
        have hfix := (mem_fixedSubfield_iff p (compM p (n + d + 1)) _
          ⟨x, compM_mono p (Nat.le_add_right n (d + 1)) hxM⟩).mp hxd σ' hσ'
        apply Subtype.ext
        rw [← hres, resGalHom_apply p (compM_le_succ p (n + d)) σ']
        exact congr_arg Subtype.val hfix
    by_cases hle : N ≤ n
    · exact diagLn_mono p k hle hxN
    · have hEq : n + (N - n) = N := by omega
      exact hx_le (N - n) (by rwa [hEq])
  · exact le_inf (le_iSup (diagLn p k) n) (diagLn_le_compM p k n)

private lemma diagL_injective : Function.Injective (diagL p) := by
  intro k₁ k₂ heq
  set n := k₁ + k₂ + 1
  have _ : NeZero (p ^ n) := neZero_pow_n p n
  have hlt1 : k₁ < p ^ n := lt_of_lt_of_le (by omega : k₁ < n)
    (le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left hp.out.two_le n))
  have hlt2 : k₂ < p ^ n := lt_of_lt_of_le (by omega : k₂ < n)
    (le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left hp.out.two_le n))
  have hLn_eq : diagLn p k₁ n = diagLn p k₂ n := by
    rw [← diagL_inf_compM p k₁ n, ← diagL_inf_compM p k₂ n, heq]
  have hker_eq : (diagHom p k₁ n).ker = (diagHom p k₂ n).ker := by
    rw [← relGalSubgroup_fixedSubfield p (compM p n) (diagHom p k₁ n).ker,
      ← relGalSubgroup_fixedSubfield p (compM p n) (diagHom p k₂ n).ker]
    change relGalSubgroup p (diagLn_le_compM p k₁ n) = relGalSubgroup p (diagLn_le_compM p k₂ n)
    ext σ
    simp only [relGalSubgroup, Subgroup.mem_mk]
    constructor
    · intro h x
      exact h ⟨x.1, (Set.ext_iff.mp (congr_arg SetLike.coe hLn_eq) x.1).mpr x.2⟩
    · intro h x
      exact h ⟨x.1, (Set.ext_iff.mp (congr_arg SetLike.coe hLn_eq) x.1).mp x.2⟩
  let σ : compM p n ≃ₐ[ℚ_[p]] compM p n :=
    (compGalEquiv p n).symm ((cycGalEquiv p n).symm ((cycGUnit p n) ^ k₁), frobPhi p n)
  have hdiag : ∀ k, diagHom p k n σ =
      Multiplicative.ofAdd ((k₁ : ZMod (p ^ n)) - (k : ZMod (p ^ n))) := by
    intro k
    change cycProj p n (cycGalEquiv p n (compGalEquiv p n σ).1) *
        ((unramGalEquiv p n (compGalEquiv p n σ).2)⁻¹) ^ k = _
    have h1 : (compGalEquiv p n σ).1 = (cycGalEquiv p n).symm ((cycGUnit p n) ^ k₁) := by
      simp [σ]
    have h2 : (compGalEquiv p n σ).2 = frobPhi p n := by simp [σ]
    rw [h1, h2, MulEquiv.apply_symm_apply, map_pow, cycProj_cycGUnit p n,
      unramGalEquiv_frobPhi p n]
    apply Multiplicative.toAdd.injective
    simp [sub_eq_add_neg]
  have hmem1 : σ ∈ (diagHom p k₁ n).ker := by
    rw [MonoidHom.mem_ker, hdiag k₁, sub_self, ofAdd_zero]
  have hmem2 : σ ∈ (diagHom p k₂ n).ker := hker_eq ▸ hmem1
  rw [MonoidHom.mem_ker, hdiag k₂] at hmem2
  have hmod : (k₁ : ZMod (p ^ n)) = (k₂ : ZMod (p ^ n)) := by
    have := congr_arg Multiplicative.toAdd hmem2
    simp only [toAdd_ofAdd, toAdd_one, sub_eq_zero] at this
    exact this
  have hv := congr_arg ZMod.val hmod
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
  exact hv

private lemma diagL_isAPF (k : ℕ) : IsAPF p (diagL p k) := by
  intro v hv
  by_cases hv0 : v ≤ 0
  · have htop : Subgroup.closure (absUpperRamSet p v) ⊔ (diagL p k).fixingSubgroup = ⊤ := by
      rw [eq_top_iff]
      intro σ _
      refine mem_absUpperRam_sup_fixingSubgroup_of_tower p hv (compM p) (diagLn p k)
        (diagLn_mono p k) (diagLn_le_compM p k) σ fun n => ?_
      set σn := σ.restrictNormal ↥(compM p n)
      set z := diagHom p k n σn
      let τF : cycF p n ≃ₐ[ℚ_[p]] cycF p n :=
        (cycGalEquiv p n).symm ((cycGUnit p n) ^ (Multiplicative.toAdd z).val)
      let τn : compM p n ≃ₐ[ℚ_[p]] compM p n := (compGalEquiv p n).symm (τF, 1)
      have hτF_up : τF ∈ upperRamSet p (cycF p n) v :=
        ⟨v, hv, by simp [herbrandPhi, hv0],
          lowerRamSet_antitone p (cycF p n) hv0 (by rw [(cycF_spec p n).2.2.2]; trivial)⟩
      refine ⟨τn, compM_mem_upperRamSet_of_cycF p n hv hτF_up, fun x hx => ?_⟩
      have hker : τn⁻¹ * σn ∈ (diagHom p k n).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, diagHom_apply_cycG p k n z, inv_mul_cancel]
      have hfix := (mem_fixedSubfield_iff p (compM p n) _ ⟨x, diagLn_le_compM p k n hx⟩).mp hx
        (τn⁻¹ * σn) hker
      have hτσ : τn ⟨x, diagLn_le_compM p k n hx⟩ = σn ⟨x, diagLn_le_compM p k n hx⟩ := by
        have h1 := congr_arg τn hfix
        change τn (τn.symm (σn _)) = τn _ at h1
        rw [τn.apply_symm_apply] at h1
        exact h1.symm
      have hc : ((σn ⟨x, diagLn_le_compM p k n hx⟩ : compM p n) : PadicAlgCl p) = σ x :=
        AlgEquiv.restrictNormal_commutes σ ↥(compM p n) ⟨x, diagLn_le_compM p k n hx⟩
      exact (congr_arg Subtype.val hτσ).trans hc
    rw [htop]; infer_instance
  · push Not at hv0
    set m : ℕ := max 1 ⌈v⌉₊
    have hm1 : 1 ≤ m := le_max_left _ _
    have hvm : v ≤ (m : ℝ) := le_trans (Nat.le_ceil v) (by exact_mod_cast le_max_right 1 ⌈v⌉₊)
    have hL_shift : (⨆ j, diagLn p k (m + j)) = diagL p k := by
      apply le_antisymm
      · exact iSup_le fun j => le_iSup (diagLn p k) (m + j)
      · exact iSup_le fun n => le_trans (diagLn_mono p k (Nat.le_add_left n m))
          (le_iSup (fun j => diagLn p k (m + j)) n)
    have hsub : (diagLn p k m).fixingSubgroup ≤
        Subgroup.closure (absUpperRamSet p v) ⊔ (diagL p k).fixingSubgroup := by
      intro σ hσm
      rw [← hL_shift]
      refine mem_absUpperRam_sup_fixingSubgroup_of_tower p hv
        (fun j => compM p (m + j)) (fun j => diagLn p k (m + j))
        (fun a b hab => diagLn_mono p k (Nat.add_le_add_left hab m))
        (fun j => diagLn_le_compM p k (m + j)) σ fun j => ?_
      set n := m + j
      have hmn : m ≤ n := Nat.le_add_right m j
      have _ : NeZero (p ^ n) := neZero_pow_n p n
      have _ : NeZero (p ^ m) := neZero_pow_n p m
      have _ : NeZero (p ^ cycExp p n) := neZero_pow_cycExp p n
      set σn := σ.restrictNormal ↥(compM p n)
      set z := diagHom p k n σn
      have hz_mod : p ^ m ∣ (Multiplicative.toAdd z).val := by
        have hres_ker : ∀ r : ℕ,
            Multiplicative.toAdd (diagHom p k m (σ.restrictNormal ↥(compM p m))) =
            ZMod.castHom (pow_dvd_pow p (Nat.le_add_right m r)) (ZMod (p ^ m))
              (Multiplicative.toAdd
                (diagHom p k (m + r) (σ.restrictNormal ↥(compM p (m + r))))) := by
          intro r
          induction r with
          | zero =>
            change Multiplicative.toAdd (diagHom p k m (σ.restrictNormal ↥(compM p m))) =
              ZMod.castHom dvd_rfl (ZMod (p ^ m))
                (Multiplicative.toAdd (diagHom p k m (σ.restrictNormal ↥(compM p m))))
            rw [ZMod.castHom_self]; rfl
          | succ r ih =>
            have hstep : resGalHom p (compM_le_succ p (m + r))
                (σ.restrictNormal ↥(compM p (m + (r + 1)))) =
                σ.restrictNormal ↥(compM p (m + r)) :=
              resGalHom_restrictNormal p (compM_le_succ p (m + r)) σ
            rw [ih, ← hstep, diagHom_res p k (m + r), toAdd_ofAdd]
            have hcomp := ZMod.castHom_comp (pow_dvd_pow p (Nat.le_add_right m r))
              (pow_dvd_pow p (Nat.le_succ (m + r)))
            exact congr_fun (congr_arg DFunLike.coe hcomp) _
        have hσm_ker : diagHom p k m (σ.restrictNormal ↥(compM p m)) = 1 := by
          have hrel_mem : σ.restrictNormal ↥(compM p m) ∈
              relGalSubgroup p (diagLn_le_compM p k m) := by
            intro x
            apply Subtype.ext
            have hc : ((σ.restrictNormal ↥(compM p m)
                (IntermediateField.inclusion (diagLn_le_compM p k m) x) : compM p m) :
                PadicAlgCl p) = σ (x : PadicAlgCl p) :=
              AlgEquiv.restrictNormal_commutes σ ↥(compM p m) _
            exact hc.trans ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσm x.1 x.2)
          change σ.restrictNormal ↥(compM p m) ∈
            relGalSubgroup p (fixedSubfield_le p (compM p m) (diagHom p k m).ker) at hrel_mem
          rw [relGalSubgroup_fixedSubfield p (compM p m) (diagHom p k m).ker] at hrel_mem
          exact MonoidHom.mem_ker.mp hrel_mem
        have hcast0 : ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))
            (Multiplicative.toAdd z) = 0 := by
          have := hres_ker j
          rw [hσm_ker, toAdd_one] at this
          exact this.symm
        have hnat0 : (((Multiplicative.toAdd z).val : ℕ) : ZMod (p ^ m)) = 0 := by
          have hc : ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))
              ((Multiplicative.toAdd z).val : ZMod (p ^ n)) =
              ((Multiplicative.toAdd z).val : ZMod (p ^ m)) := map_natCast _ _
          rw [ZMod.natCast_zmod_val] at hc
          rw [← hc, hcast0]
        exact (ZMod.natCast_eq_zero_iff _ _).mp hnat0
      let τF : cycF p n ≃ₐ[ℚ_[p]] cycF p n :=
        (cycGalEquiv p n).symm ((cycGUnit p n) ^ (Multiplicative.toAdd z).val)
      let τn : compM p n ≃ₐ[ℚ_[p]] compM p n := (compGalEquiv p n).symm (τF, 1)
      have hm_le_exp : m ≤ cycExp p n - 1 := by
        unfold cycExp; split_ifs <;> omega
      have hτF_up : τF ∈ upperRamSet p (cycF p n) v := by
        refine cycF_mem_upperRamSet_of_mod p n m hm1 hm_le_exp hv hvm ?_
        rw [show cycGalEquiv p n τF = (cycGUnit p n) ^ (Multiplicative.toAdd z).val from
          MulEquiv.apply_symm_apply _ _]
        rcases hz_mod with ⟨q, hq⟩
        rw [hq, pow_mul, map_pow, cycGUnit_pow_mem_ker_mod p n m (by omega), one_pow]
      refine ⟨τn, compM_mem_upperRamSet_of_cycF p n hv hτF_up, fun x hx => ?_⟩
      have hker : τn⁻¹ * σn ∈ (diagHom p k n).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, diagHom_apply_cycG p k n z, inv_mul_cancel]
      have hfix := (mem_fixedSubfield_iff p (compM p n) _ ⟨x, diagLn_le_compM p k n hx⟩).mp hx
        (τn⁻¹ * σn) hker
      have hτσ : τn ⟨x, diagLn_le_compM p k n hx⟩ = σn ⟨x, diagLn_le_compM p k n hx⟩ := by
        have h1 := congr_arg τn hfix
        change τn (τn.symm (σn _)) = τn _ at h1
        rw [τn.apply_symm_apply] at h1
        exact h1.symm
      have hc : ((σn ⟨x, diagLn_le_compM p k n hx⟩ : compM p n) : PadicAlgCl p) = σ x :=
        AlgEquiv.restrictNormal_commutes σ ↥(compM p n) ⟨x, diagLn_le_compM p k n hx⟩
      exact (congr_arg Subtype.val hτσ).trans hc
    have hfin_idx : (diagLn p k m).fixingSubgroup.FiniteIndex := by
      refine ⟨?_⟩
      rw [← IntermediateField.finrank_eq_fixingSubgroup_index, diagLn_finrank p k m]
      exact (pow_pos hp.out.pos m).ne'
    exact Subgroup.finiteIndex_of_le hsub

private lemma unramK_le_diagL0_sup_diagL1 (n : ℕ) :
    unramK p n ≤ diagL p 0 ⊔ diagL p 1 := by
  have hle_Mn : unramK p n ≤ diagLn p 0 n ⊔ diagLn p 1 n := by
    have hDM : diagLn p 0 n ⊔ diagLn p 1 n ≤ compM p n :=
      sup_le (diagLn_le_compM p 0 n) (diagLn_le_compM p 1 n)
    have hKM : unramK p n ≤ compM p n := le_sup_right
    let D : IntermediateField ℚ_[p] ↥(compM p n) := IntermediateField.restrict hDM
    intro x hxK
    have hxM : x ∈ compM p n := hKM hxK
    have hxD : (⟨x, hxM⟩ : compM p n) ∈ IntermediateField.fixedField D.fixingSubgroup := by
      rintro ⟨σ, hσ⟩
      have hσ0 : σ ∈ (diagHom p 0 n).ker := by
        rw [← relGalSubgroup_fixedSubfield p (compM p n) (diagHom p 0 n).ker]
        intro y
        have hyD : IntermediateField.inclusion (diagLn_le_compM p 0 n) y ∈ D :=
          (IntermediateField.mem_restrict hDM _).mpr
            ((le_sup_left : diagLn p 0 n ≤ diagLn p 0 n ⊔ diagLn p 1 n) y.2)
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _ hyD
      have hσ1 : σ ∈ (diagHom p 1 n).ker := by
        rw [← relGalSubgroup_fixedSubfield p (compM p n) (diagHom p 1 n).ker]
        intro y
        have hyD : IntermediateField.inclusion (diagLn_le_compM p 1 n) y ∈ D :=
          (IntermediateField.mem_restrict hDM _).mpr
            ((le_sup_right : diagLn p 1 n ≤ diagLn p 0 n ⊔ diagLn p 1 n) y.2)
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _ hyD
      have h0 := MonoidHom.mem_ker.mp hσ0
      have h1 := MonoidHom.mem_ker.mp hσ1
      change cycProj p n (cycGalEquiv p n (compGalEquiv p n σ).1) *
        ((unramGalEquiv p n (compGalEquiv p n σ).2)⁻¹) ^ 0 = 1 at h0
      change cycProj p n (cycGalEquiv p n (compGalEquiv p n σ).1) *
        ((unramGalEquiv p n (compGalEquiv p n σ).2)⁻¹) ^ 1 = 1 at h1
      rw [pow_zero, mul_one] at h0
      rw [h0, one_mul, pow_one, inv_eq_one] at h1
      have hK1 : (compGalEquiv p n σ).2 = 1 :=
        (unramGalEquiv p n).injective (h1.trans (map_one _).symm)
      apply Subtype.ext
      have hc := resGalHom_apply p hKM σ ⟨x, hxK⟩
      change ((σ (IntermediateField.inclusion hKM ⟨x, hxK⟩) : compM p n) : PadicAlgCl p) = x
      rw [← hc]
      change (((compGalEquiv p n σ).2 ⟨x, hxK⟩ : unramK p n) : PadicAlgCl p) = x
      rw [hK1]; rfl
    rw [IsGalois.fixedField_fixingSubgroup D] at hxD
    exact (IntermediateField.mem_restrict hDM _).mp hxD
  exact hle_Mn.trans (sup_le_sup (le_iSup (diagLn p 0) n) (le_iSup (diagLn p 1) n))

private lemma not_isAPF_of_unramK_le (L : IntermediateField ℚ_[p] (PadicAlgCl p))
    (hK : ∀ n, unramK p n ≤ L) : ¬ IsAPF p L := by
  intro hAPF
  have hfin : (Subgroup.closure (absUpperRamSet p 0) ⊔ L.fixingSubgroup).FiniteIndex :=
    hAPF 0 (by norm_num)
  set H := Subgroup.closure (absUpperRamSet p 0) ⊔ L.fixingSubgroup
  have hH_ne : H.index ≠ 0 := hfin.index_ne_zero
  have hle_Kn : ∀ n, H ≤ (unramK p n).fixingSubgroup := by
    intro n
    refine sup_le ?_ (IntermediateField.fixingSubgroup_le (hK n))
    rw [Subgroup.closure_le]
    intro σ hσ
    change σ ∈ (unramK p n).fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hres : σ.restrictNormal ↥(unramK p n) ∈ upperRamSet p (unramK p n) 0 :=
      hσ (unramK p n)
    rw [unramK_upperRam_zero p n, Set.mem_singleton_iff] at hres
    have hc : ((σ.restrictNormal ↥(unramK p n) ⟨x, hx⟩ : unramK p n) : PadicAlgCl p) = σ x :=
      AlgEquiv.restrictNormal_commutes σ ↥(unramK p n) ⟨x, hx⟩
    rw [← hc, hres]; rfl
  have hbound : ∀ n, p ^ n ≤ H.index := by
    intro n
    have h1 : (unramK p n).fixingSubgroup.index = p ^ n := by
      rw [← IntermediateField.finrank_eq_fixingSubgroup_index, unramK_finrank p n]
    rw [← h1]
    exact Subgroup.index_antitone (hle_Kn n)
  have hbad := hbound H.index
  have hlt : H.index < p ^ H.index :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.out.two_le H.index)
  omega

end Counterexample

end MO412189Proof

/-- Disproof of both Question 1 and Question 2 of MO 412189 for every prime `p`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412189.main) := by
  rintro ⟨p, hp, hQ1 | hQ2⟩
  · have hne : MO412189Proof.diagL p 0 ≠ MO412189Proof.diagL p 1 :=
      fun h => by have := MO412189Proof.diagL_injective p h; omega
    have hAPF : OMA.S_mo_412189.IsAPF p (MO412189Proof.diagL p 0 ⊔ MO412189Proof.diagL p 1) :=
      hQ1 (MO412189Proof.diagL p 0) (MO412189Proof.diagL p 1) hne
        (MO412189Proof.diagL_not_fd p 0) (MO412189Proof.diagL_not_fd p 1)
        (MO412189Proof.diagL_isAPF p 0) (MO412189Proof.diagL_isAPF p 1)
    exact MO412189Proof.not_isAPF_of_unramK_le p _
      (MO412189Proof.unramK_le_diagL0_sup_diagL1 p) hAPF
  · have hAPF : OMA.S_mo_412189.IsAPF p (⨆ k, MO412189Proof.diagL p k) :=
      hQ2 (MO412189Proof.diagL p) (MO412189Proof.diagL_injective p)
        (fun k => ⟨MO412189Proof.diagL_not_fd p k, MO412189Proof.diagL_isAPF p k⟩)
    exact MO412189Proof.not_isAPF_of_unramK_le p _
      (fun n => (MO412189Proof.unramK_le_diagL0_sup_diagL1 p n).trans
        (sup_le (le_iSup (MO412189Proof.diagL p) 0) (le_iSup (MO412189Proof.diagL p) 1))) hAPF
