import OMAStatements.S_mo_324307
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_324307 Matrix
open scoped ComplexOrder

lemma rn {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) (W : Submodule ℂ V) :
    Module.finrank ℂ (W.map T) + Module.finrank ℂ (LinearMap.ker T ⊓ W : Submodule ℂ V)
      = Module.finrank ℂ W := by
  have h := LinearMap.finrank_range_add_finrank_ker (T.domRestrict W)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h, inf_comm, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

lemma le_aux {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) (A B : Submodule ℂ V) (hk : ∀ x, T (T x) = 0 → T x = 0)
    (hAB : A.map T ≤ B) :
    Module.finrank ℂ (A.map T) ≤ Module.finrank ℂ (B.map T) := by
  have h := rn T (A.map T)
  have h0 : LinearMap.ker T ⊓ A.map T = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨hy, x, hx, rfl⟩
    exact hk x hy
  rw [h0, finrank_bot] at h
  have := Submodule.finrank_mono (Submodule.map_mono (f := T) hAB)
  omega

lemma mem_ch {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) (x : Fin n → ℂ) :
    x ∈ chiral G s ↔ G *ᵥ x = s • x := by
  simp [chiral, sub_mulVec, sub_eq_zero, smul_mulVec]

lemma tr_ch {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (h2 : G * G = 1) (s : ℂ) (hs : s * s = 1) :
    (Module.finrank ℂ (chiral G s) : ℂ) = (n + s * G.trace) / 2 := by
  have hp : LinearMap.IsProj (chiral G s) (Matrix.toLin' ((1/2 : ℂ) • (1 + s • G))) := by
    constructor
    · intro x
      rw [mem_ch]
      simp only [toLin'_apply, smul_mulVec, add_mulVec, one_mulVec, mulVec_smul, mulVec_add,
        mulVec_mulVec, h2]
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination (-(1/2 : ℂ) * (G *ᵥ x) i) * hs
    · intro x hx
      rw [mem_ch] at hx
      simp only [toLin'_apply, smul_mulVec, add_mulVec, one_mulVec, hx, smul_smul, hs]
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
  rw [← hp.trace, Matrix.trace_toLin'_eq]
  simp [trace_smul, trace_add]
  ring

lemma two {n : ℕ} (D G : Matrix (Fin n) (Fin n) ℂ) (hD : D.IsHermitian)
    (h2 : G * G = 1) (h : G * D = -(D * G)) :
    numZero D = Module.finrank ℂ (zeroModes D ⊓ chiral G 1 : Submodule ℂ (Fin n → ℂ)) +
      Module.finrank ℂ (zeroModes D ⊓ chiral G (-1) : Submodule ℂ (Fin n → ℂ)) ∧
    (index D G : ℂ) = G.trace := by
  have hk : ∀ x, D.mulVecLin (D.mulVecLin x) = 0 → D.mulVecLin x = 0 := by
    intro x hx
    have := Matrix.ker_mulVecLin_conjTranspose_mul_self D
    rw [hD.eq] at this
    have h3 : x ∈ LinearMap.ker (D * D).mulVecLin := by simpa using hx
    rw [this] at h3
    exact h3
  have hm : ∀ s : ℂ, (chiral G s).map D.mulVecLin ≤ chiral G (-s) := by
    rintro s _ ⟨x, hx, rfl⟩
    have hx' := (mem_ch _ _ _).1 hx
    rw [mem_ch, mulVecLin_apply, mulVec_mulVec, h, neg_mulVec, ← mulVec_mulVec, hx', mulVec_smul,
      neg_smul]
  have a1 := le_aux _ _ _ hk (hm 1)
  have a2 := le_aux _ _ _ hk (hm (-1))
  rw [neg_neg] at a2
  have b1 := rn D.mulVecLin (chiral G 1)
  have b2 := rn D.mulVecLin (chiral G (-1))
  have t1 := tr_ch G h2 1 (by norm_num)
  have t2 := tr_ch G h2 (-1) (by norm_num)
  constructor
  · have hs := Submodule.finrank_sup_add_finrank_inf_eq (zeroModes D ⊓ chiral G 1)
      (zeroModes D ⊓ chiral G (-1))
    have e1 : (zeroModes D ⊓ chiral G 1) ⊓ (zeroModes D ⊓ chiral G (-1)) = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨⟨_, hx⟩, _, hy⟩
      have hx := (mem_ch _ _ _).1 hx
      have hy := (mem_ch _ _ _).1 hy
      rw [hx] at hy
      simpa [self_eq_neg] using hy
    have e2 : (zeroModes D ⊓ chiral G 1) ⊔ (zeroModes D ⊓ chiral G (-1)) = zeroModes D := by
      apply le_antisymm (sup_le inf_le_left inf_le_left)
      intro x hx
      have hx0 : D *ᵥ x = 0 := hx
      have hg : D *ᵥ (G *ᵥ x) = 0 := by
        have : D * G = -(G * D) := by rw [h, neg_neg]
        rw [mulVec_mulVec, this, neg_mulVec, ← mulVec_mulVec, hx0]; simp
      rw [Submodule.mem_sup]
      refine ⟨(1/2 : ℂ) • (x + G *ᵥ x), ⟨?_, ?_⟩, (1/2 : ℂ) • (x - G *ᵥ x), ⟨?_, ?_⟩, ?_⟩
      · change D *ᵥ _ = 0
        rw [mulVec_smul, mulVec_add, hg, hx0]; simp
      · refine (mem_ch _ _ _).2 ?_
        rw [mulVec_smul, mulVec_add, mulVec_mulVec, h2, one_mulVec, one_smul, add_comm]
      · change D *ᵥ _ = 0
        rw [mulVec_smul, mulVec_sub, hg, hx0]; simp
      · refine (mem_ch _ _ _).2 ?_
        rw [mulVec_smul, mulVec_sub, mulVec_mulVec, h2, one_mulVec]
        ext i
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      · ext i
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
        ring
    rw [e1, e2, finrank_bot] at hs
    exact hs
  · have : index D G = (Module.finrank ℂ (chiral G 1) : ℤ) - Module.finrank ℂ (chiral G (-1)) := by
      unfold index zeroModes
      omega
    rw [this]
    push_cast
    rw [t1, t2]
    ring

lemma sgn {n : ℕ} (D G : Matrix (Fin n) (Fin n) ℂ) (hD : D.IsHermitian)
    (h2 : G * G = 1) (h : G * D = -(D * G)) :
    ∑ i, (SignType.sign (hD.eigenvalues i) : ℝ) = 0 := by
  have hc : D.charpoly = (-D).charpoly := by
    have : -D = G * D * G := by rw [h, neg_mul, mul_assoc, h2, mul_one]
    rw [this, Matrix.charpoly_mul_comm, ← mul_assoc, h2, one_mul]
  have hn : (-D).charpoly = Polynomial.C ((-1 : ℂ) ^ n) * D.charpoly.comp (-Polynomial.X) := by
    apply Polynomial.funext
    intro t
    have e : scalar (Fin n) t - -D = -(scalar (Fin n) (-t) - D) := by
      rw [map_neg]; abel
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Matrix.eval_charpoly,
      Matrix.eval_charpoly, Polynomial.eval_neg, Polynomial.eval_X, e, det_neg, Fintype.card_fin]
  have hr : (Finset.univ.val.map fun i => (hD.eigenvalues i : ℂ)) =
      Finset.univ.val.map fun i => (-(hD.eigenvalues i) : ℂ) := by
    have h1 := hD.roots_charpoly_eq_eigenvalues
    have h3 : (-D).charpoly.roots = D.charpoly.roots.map (fun x => -x) := by
      rw [hn, Polynomial.roots_C_mul _ (by simp), Polynomial.roots_comp_neg_X]
    rw [← hc, h1, Multiset.map_map] at h3
    exact h3
  have := congrArg (fun m : Multiset ℂ => (m.map fun z => (SignType.sign z.re : ℝ)).sum) hr
  simp only [Multiset.map_map, Function.comp_def, Complex.neg_re, Complex.ofReal_re,
    Left.sign_neg, SignType.coe_neg] at this
  change ∑ i, (SignType.sign (hD.eigenvalues i) : ℝ) =
    ∑ i, -(SignType.sign (hD.eigenvalues i) : ℝ) at this
  rw [Finset.sum_neg_distrib] at this
  linarith

lemma part1 (n : ℕ) (D G : Matrix (Fin n) (Fin n) ℂ) (hD : D.IsHermitian)
    (h2 : G * G = 1) (h : G * D = -(D * G)) :
    Complex.exp (2 * Real.pi * Complex.I * (eta hD : ℂ)) = (-1) ^ numZero D ∧
    (-1 : ℂ) ^ numZero D = Complex.exp (Complex.I * Real.pi * (index D G : ℂ)) ∧
    (index D G : ℂ) = G.trace := by
  obtain ⟨hz, ht⟩ := two D G hD h2 h
  refine ⟨?_, ?_, ht⟩
  · rw [eta, sgn D G hD h2 h, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · rw [hz, index]
    set a := Module.finrank ℂ (zeroModes D ⊓ chiral G 1 : Submodule ℂ (Fin n → ℂ))
    set b := Module.finrank ℂ (zeroModes D ⊓ chiral G (-1) : Submodule ℂ (Fin n → ℂ))
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨b, by push_cast; ring⟩

lemma part2 (R : Type) [CommRing R] [Algebra ℂ R] (F : Matrix (Fin 2) (Fin 2) R)
    (hF : F.trace = 0) :
    c2 F = (1 / (8 * Real.pi ^ 2) : ℂ) • (F * F).trace ∧
      (1 + (Complex.I / (2 * Real.pi) : ℂ) • F).det = 1 + c2 F := by
  have h1 : F 1 1 = - F 0 0 := by
    rw [trace_fin_two] at hF
    linear_combination hF
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  constructor
  · have hc : (1 / (8 * Real.pi ^ 2) : ℂ) * 2 = -(Complex.I / (2 * Real.pi))^2 := by
      rw [div_pow, Complex.I_sq]; field_simp; norm_num
    have hc' := congrArg (algebraMap ℂ R) hc
    rw [map_mul, map_neg, map_pow, map_ofNat] at hc'
    simp only [c2, det_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two, Matrix.smul_apply, h1]
    simp only [Algebra.smul_def]
    linear_combination (-(F 0 0 * F 0 0 + F 0 1 * F 1 0)) * hc'
  · simp only [c2, det_fin_two, Matrix.add_apply, Matrix.smul_apply, h1]
    generalize (Complex.I / (2 * Real.pi) : ℂ) = c
    simp only [Algebra.smul_def, Matrix.one_apply_eq, Matrix.one_apply_ne (zero_ne_one' (Fin 2)),
      Matrix.one_apply_ne (one_ne_zero' (Fin 2))]
    ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_324307.main := by
  refine ⟨fun n D G hD _ h2 h => OMA_Helpers.part1 n D G hD h2 h,
    fun R _ _ F hF => OMA_Helpers.part2 R F hF, ?_⟩
  intro n D G hD _ h2 h R _ _ F integral hF hi
  obtain ⟨p1, p2, _⟩ := OMA_Helpers.part1 n D G hD h2 h
  have key : (-1 : ℂ) ^ OMA.S_mo_324307.numZero D =
      Complex.exp (Complex.I * Real.pi / (8 * Real.pi ^ 2) * integral (F * F).trace) := by
    rw [p2, hi, (OMA_Helpers.part2 R F hF).1, map_smul, smul_eq_mul]
    congr 1
    ring
  exact ⟨p1.trans key, key⟩
