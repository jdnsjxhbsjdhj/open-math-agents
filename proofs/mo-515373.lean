import OMAStatements.S_mo_515373
import Mathlib

namespace OMA_Helpers
open Complex Topology OMA.S_mo_515373

lemma perm6 (z w : Fin 3 → ℂ) (h1 : z 0 + z 1 + z 2 = w 0 + w 1 + w 2)
    (h2 : z 0 * z 1 + z 0 * z 2 + z 1 * z 2 = w 0 * w 1 + w 0 * w 2 + w 1 * w 2)
    (h3 : z 0 * z 1 * z 2 = w 0 * w 1 * w 2) : ∃ σ : Equiv.Perm (Fin 3), z = w ∘ σ := by
  have e0 : (z 0 - w 0) * ((z 0 - w 1) * (z 0 - w 2)) = 0 := by
    linear_combination (z 0)^2 * h1 - z 0 * h2 + h3
  have key : (z 0 = w 0 ∧ z 1 = w 1 ∧ z 2 = w 2) ∨ (z 0 = w 0 ∧ z 1 = w 2 ∧ z 2 = w 1) ∨
      (z 0 = w 1 ∧ z 1 = w 0 ∧ z 2 = w 2) ∨ (z 0 = w 1 ∧ z 1 = w 2 ∧ z 2 = w 0) ∨
      (z 0 = w 2 ∧ z 1 = w 0 ∧ z 2 = w 1) ∨ (z 0 = w 2 ∧ z 1 = w 1 ∧ z 2 = w 0) := by
    have quad : ∀ a b c d : ℂ, a + b = c + d → a * b = c * d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
      intro a b c d hs hp
      have : (a - c) * (a - d) = 0 := by linear_combination a * hs - hp
      rcases mul_eq_zero.1 this with h | h
      · left; exact ⟨by linear_combination h, by linear_combination hs - h⟩
      · right; exact ⟨by linear_combination h, by linear_combination hs - h⟩
    rcases mul_eq_zero.1 e0 with h | h
    · have h := sub_eq_zero.1 h
      have := quad (z 1) (z 2) (w 1) (w 2) (by linear_combination h1 - h)
        (by linear_combination h2 - z 0 * h1 + (z 0 - w 1 - w 2) * h)
      tauto
    rcases mul_eq_zero.1 h with h | h
    · have h := sub_eq_zero.1 h
      have := quad (z 1) (z 2) (w 0) (w 2) (by linear_combination h1 - h)
        (by linear_combination h2 - z 0 * h1 + (z 0 - w 0 - w 2) * h)
      tauto
    · have h := sub_eq_zero.1 h
      have := quad (z 1) (z 2) (w 0) (w 1) (by linear_combination h1 - h)
        (by linear_combination h2 - z 0 * h1 + (z 0 - w 0 - w 1) * h)
      tauto
  rcases key with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact ⟨⟨![0,1,2], ![0,1,2], by decide, by decide⟩, by funext j; fin_cases j <;> simp [a, b, c]⟩
  · exact ⟨⟨![0,2,1], ![0,2,1], by decide, by decide⟩, by funext j; fin_cases j <;> simp [a, b, c]⟩
  · exact ⟨⟨![1,0,2], ![1,0,2], by decide, by decide⟩, by funext j; fin_cases j <;> simp [a, b, c]⟩
  · exact ⟨⟨![1,2,0], ![2,0,1], by decide, by decide⟩, by funext j; fin_cases j <;> simp [a, b, c]⟩
  · exact ⟨⟨![2,0,1], ![1,2,0], by decide, by decide⟩, by funext j; fin_cases j <;> simp [a, b, c]⟩
  · exact ⟨⟨![2,1,0], ![2,1,0], by decide, by decide⟩, by funext j; fin_cases j <;> simp [a, b, c]⟩

lemma sym (z : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) (w : Fin 3 → ℂ) (h : z ∘ σ = w) :
    z 0 + z 1 + z 2 = w 0 + w 1 + w 2 ∧
    z 0 * z 1 + z 0 * z 2 + z 1 * z 2 = w 0 * w 1 + w 0 * w 2 + w 1 * w 2 ∧
    z 0 * z 1 * z 2 = w 0 * w 1 * w 2 := by
  subst h
  have a := Equiv.sum_comp σ z
  have b := Equiv.sum_comp σ (fun i => z i ^ 2)
  have c := Equiv.prod_comp σ z
  simp only [Fin.sum_univ_three, Fin.prod_univ_three] at a b c
  simp only [Function.comp]
  refine ⟨a.symm, ?_, c.symm⟩
  linear_combination (-(1:ℂ)/2) * (z (σ 0) + z (σ 1) + z (σ 2) + z 0 + z 1 + z 2) * a + (1/2 : ℂ) * b

/-- Good z p q: the parameters z have Casimirs p, q. -/
def Good (z : Fin 3 → ℂ) (p q : ℝ) : Prop := z 0 + z 1 + z 2 = 0 ∧
  z 0 * z 1 + z 0 * z 2 + z 1 * z 2 = (p : ℂ) ∧ -(z 0 * z 1 * z 2) = (q : ℂ)

lemma Good.cas {z : Fin 3 → ℂ} {p q : ℝ} (h : Good z p q) : casimirs z = (p, q) := by
  unfold casimirs; rw [h.2.1, h.2.2]; simp

lemma Good.root {z : Fin 3 → ℂ} {p q : ℝ} (h : Good z p q) (j : Fin 3) :
    (z j)^3 + p * z j + q = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [← h2, ← h3]
  have : ∀ j, (z j)^3 + (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) * z j + -(z 0 * z 1 * z 2) = 0 := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (z 0)^2 * h1
    · show (z 1)^3 + (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) * z 1 + -(z 0 * z 1 * z 2) = 0
      linear_combination (z 1)^2 * h1
    · show (z 2)^3 + (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) * z 2 + -(z 0 * z 1 * z 2) = 0
      linear_combination (z 2)^2 * h1
  exact this j

lemma good_pair {s x : ℝ} {z : Fin 3 → ℂ} {σ : Equiv.Perm (Fin 3)}
    (h : z ∘ σ = ![x + s * I, x - s * I, -2 * x]) :
    Good z (s^2 - 3 * x^2) (2 * x * (x^2 + s^2)) := by
  obtain ⟨a, b, c⟩ := sym z σ _ h
  simp at a b c
  refine ⟨by rw [a]; ring, ?_, ?_⟩
  · rw [b]; push_cast; linear_combination (-(s:ℂ)^2) * I_sq
  · rw [c]; push_cast; linear_combination (-2 * (x:ℂ) * (s:ℂ)^2) * I_sq

lemma good_triv {z : Fin 3 → ℂ} (h : IsTrivial z) : Good z 1 0 := by
  obtain ⟨σ, h⟩ := h
  obtain ⟨a, b, c⟩ := sym z σ _ h
  refine ⟨by rw [a]; simp, by rw [b]; simp, by rw [c]; simp⟩

lemma good_temp {z : Fin 3 → ℂ} (h : IsTempered z) :
    ∃ p q, Good z p q ∧ p ≤ 0 ∧ 4 * p^3 + 27 * q^2 ≤ 0 := by
  obtain ⟨h, hr⟩ := h
  have e : ∀ j, ∃ a : ℝ, z j = (a : ℂ) :=
    fun j => ⟨(z j).re, Complex.ext (by simp) (by simp [hr j])⟩
  obtain ⟨a, e0⟩ := e 0
  obtain ⟨b, e1⟩ := e 1
  obtain ⟨c, e2⟩ := e 2
  rw [e0, e1, e2] at h
  have h' : a + b + c = 0 := by exact_mod_cast h
  have hc : c = -a - b := by linarith
  refine ⟨a*b+a*c+b*c, -(a*b*c), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [e0, e1, e2]; exact h
  · rw [e0, e1, e2]; push_cast; ring
  · rw [e0, e1, e2]; push_cast; ring
  · rw [hc]; nlinarith [sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]
  · rw [hc]; nlinarith [sq_nonneg ((a-b)*(2*a+b)*(a+2*b))]

lemma key {z : Fin 3 → ℂ} {p q : ℝ} (h : Good z p q) : IsTempered z ∨
    ∃ x s : ℝ, 0 < s ∧ p = s^2 - 3 * x^2 ∧ q = 2 * x * (x^2 + s^2) ∧
      ∃ σ : Equiv.Perm (Fin 3), z ∘ σ = ![x + s * I, x - s * I, -2 * x] := by
  by_cases hr : ∀ j, (z j).im = 0
  · exact Or.inl ⟨h.1, hr⟩
  right
  push Not at hr
  obtain ⟨j, hj⟩ := hr
  have hroot := h.root j
  obtain ⟨h1, h2, h3⟩ := h
  have hre := congrArg Complex.re hroot
  have him := congrArg Complex.im hroot
  simp [pow_succ] at hre him
  set x := (z j).re
  set s := (z j).im
  have hp : p = s^2 - 3 * x^2 := by
    apply mul_left_cancel₀ hj
    linear_combination him
  have hq : q = 2 * x * (x^2 + s^2) := by
    rw [hp] at hre
    linear_combination hre
  refine ⟨x, |s|, abs_pos.2 hj, by rw [sq_abs]; exact hp, by rw [sq_abs]; exact hq, ?_⟩
  have hs : ((|s| : ℝ) : ℂ)^2 = (s:ℂ)^2 := by exact_mod_cast sq_abs s
  obtain ⟨σ, hσ⟩ := perm6 ![(x:ℂ) + (|s| : ℝ) * I, x - (|s| : ℝ) * I, -2 * x] z
    (by simp; rw [h1]; ring)
    (by
      rw [h2, hp]; simp
      linear_combination (-((|s| : ℝ):ℂ)^2) * I_sq + hs)
    (by
      have : z 0 * z 1 * z 2 = -(q:ℂ) := by rw [← h3]; ring
      rw [this, hq]; simp
      linear_combination (-2 * (x:ℂ) * ((|s| : ℝ):ℂ)^2) * I_sq + 2 * (x:ℂ) * hs)
  exact ⟨σ, hσ.symm⟩

lemma ident (x s : ℝ) : (1 - 4 * (s^2 - 3 * x^2)) * (1 - (s^2 - 3 * x^2))^2
    - 27 * (2 * x * (x^2 + s^2))^2 = (1 - 4 * s^2) * (((1+s)^2 + 9*x^2) * ((1-s)^2 + 9*x^2)) := by
  ring

/-- Classification of parameters with their Casimirs. -/
lemma cls {z : Fin 3 → ℂ} (h : z ∈ Params) : ∃ p q, Good z p q ∧
    ((IsTempered z ∧ p ≤ 0 ∧ 4 * p^3 + 27 * q^2 ≤ 0 ∧ 27 * q^2 < (1 - 4 * p) * (1 - p)^2) ∨
     (IsComplementary z ∧ p ≤ 1/4 ∧ 0 < 4 * p^3 + 27 * q^2 ∧ 27 * q^2 < (1 - 4 * p) * (1 - p)^2) ∨
     (IsDegenerate z ∧ p ≤ 1/4 ∧ 0 < 4 * p^3 + 27 * q^2 ∧ 27 * q^2 = (1 - 4 * p) * (1 - p)^2) ∨
     (IsTrivial z ∧ p = 1 ∧ q = 0)) := by
  have disc : ∀ x s : ℝ, 0 < s → 0 < 4 * (s^2 - 3 * x^2)^3 + 27 * (2 * x * (x^2 + s^2))^2 := by
    intro x s hs
    have : 4 * (s^2 - 3 * x^2)^3 + 27 * (2 * x * (x^2 + s^2))^2 = 4 * s^2 * (9*x^2+s^2)^2 := by ring
    rw [this]; positivity
  rcases h with h | h | h | h
  · obtain ⟨p, q, hg, hp, hd⟩ := good_temp h
    refine ⟨p, q, hg, Or.inl ⟨h, hp, hd, ?_⟩⟩
    nlinarith [sq_nonneg p]
  · obtain ⟨s, h0, h1, x, σ, hσ⟩ := h
    refine ⟨_, _, good_pair hσ, Or.inr (Or.inl ⟨⟨s, h0, h1, x, σ, hσ⟩, ?_, disc x s h0, ?_⟩)⟩
    · nlinarith [sq_nonneg x]
    · have := ident x s
      have h3 : 0 < 1 - 4 * s^2 := by nlinarith
      have h4 : 0 < 1 - s := by linarith
      have : 0 < (1 - 4 * s^2) * (((1+s)^2 + 9*x^2) * ((1-s)^2 + 9*x^2)) := by positivity
      linarith
  · obtain ⟨x, σ, hσ⟩ := h
    refine ⟨_, _, good_pair hσ, Or.inr (Or.inr (Or.inl ⟨⟨x, σ, hσ⟩, ?_, disc x _ (by norm_num), ?_⟩))⟩
    · nlinarith [sq_nonneg x]
    · ring
  · exact ⟨1, 0, good_triv h, Or.inr (Or.inr (Or.inr ⟨h, rfl, rfl⟩))⟩

lemma mem_of_good {z : Fin 3 → ℂ} {p q : ℝ} (h : Good z p q)
    (hr : 27 * q^2 ≤ (1 - 4 * p) * (1 - p)^2) : z ∈ Params := by
  rcases key h with h | ⟨x, s, hs, rfl, rfl, σ, hσ⟩
  · exact Or.inl h
  have hi := ident x s
  rcases lt_trichotomy s (1/2) with h2 | h2 | h2
  · exact Or.inr (Or.inl ⟨s, hs, h2, x, σ, hσ⟩)
  · subst h2; exact Or.inr (Or.inr (Or.inl ⟨x, σ, hσ⟩))
  · right; right; right
    have h3 : 0 < 4 * s^2 - 1 := by nlinarith
    have h5 : 0 < (1+s)^2 + 9*x^2 := by positivity
    have h4 : (1-s)^2 + 9*x^2 ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos h3 (mul_pos h5 hc)
      linarith
    have hx : x = 0 := by
      have : x^2 = 0 := by nlinarith [sq_nonneg (1-s), sq_nonneg x]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hs1 : 1 - s = 0 := by
      have : (1-s)^2 = 0 := by nlinarith [sq_nonneg (1-s), sq_nonneg x]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hs1 : s = 1 := by linarith
    rw [hx, hs1] at hσ
    exact ⟨σ, by rw [hσ]; simp⟩

lemma mem_iff (z : Fin 3 → ℂ) : z ∈ Params ↔ z 0 + z 1 + z 2 = 0 ∧
    (z 0 * z 1 + z 0 * z 2 + z 1 * z 2).im = 0 ∧ (-(z 0 * z 1 * z 2)).im = 0 ∧
    27 * (casimirs z).2^2 ≤ (1 - 4 * (casimirs z).1) * (1 - (casimirs z).1)^2 := by
  constructor
  · intro h
    obtain ⟨p, q, hg, hc⟩ := cls h
    rw [hg.cas]
    refine ⟨hg.1, by rw [hg.2.1]; exact ofReal_im p, by rw [hg.2.2]; exact ofReal_im q, ?_⟩
    rcases hc with h | h | h | ⟨_, rfl, rfl⟩
    · exact h.2.2.2.le
    · exact h.2.2.2.le
    · exact h.2.2.2.le
    · norm_num
  · rintro ⟨h1, h2, h3, h4⟩
    exact mem_of_good ⟨h1, Complex.ext (ofReal_re _).symm (h2.trans (ofReal_im _).symm),
      Complex.ext (ofReal_re _).symm (h3.trans (ofReal_im _).symm)⟩ h4

lemma cont_cas : Continuous casimirs := by
  unfold casimirs; fun_prop

lemma closed_params : IsClosed Params := by
  have : Params = {z | z 0 + z 1 + z 2 = 0} ∩ ({z |
    (z 0 * z 1 + z 0 * z 2 + z 1 * z 2).im = 0} ∩ ({z | (-(z 0 * z 1 * z 2)).im = 0} ∩
    {z | 27 * (casimirs z).2^2 ≤ (1 - 4 * (casimirs z).1) * (1 - (casimirs z).1)^2})) := by
    ext z; exact mem_iff z
  rw [this]
  have := cont_cas
  refine (isClosed_eq (by fun_prop) (by fun_prop)).inter ((isClosed_eq (by fun_prop) (by fun_prop)).inter
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))))

lemma bound {z : Fin 3 → ℂ} {p q : ℝ} (h : Good z p q) (j : Fin 3) : ‖z j‖ ≤ 1 + |p| + |q| := by
  have hroot : (z j)^3 = -(p * z j + q) := by linear_combination h.root j
  have hn : ‖z j‖^3 ≤ |p| * ‖z j‖ + |q| := by
    rw [← norm_pow, hroot, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  by_contra hc
  push Not at hc
  have a := abs_nonneg p
  have b := abs_nonneg q
  generalize ‖z j‖ = t at *
  have ht : 1 < t := by linarith
  have h6 : t * (1 + |p| + |q|) < t * t := mul_lt_mul_of_pos_left hc (by linarith)
  have h5 : t * t ≤ t^3 := by nlinarith [mul_pos (by linarith : 0 < t) (by linarith : 0 < t)]
  nlinarith

lemma proper_cas : IsProperMap (fun z : Params => casimirs z.1) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨cont_cas.comp continuous_subtype_val, fun K hK => ?_⟩
  rw [Subtype.isCompact_iff]
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  refine (isCompact_closedBall (0 : Fin 3 → ℂ) (1 + |M| + |M|)).of_isClosed_subset ?_ ?_
  · exact closed_params.isClosedEmbedding_subtypeVal.isClosedMap _
      (hK.isClosed.preimage (cont_cas.comp continuous_subtype_val))
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, q, hg, -⟩ := cls z.2
    have hz' := hM _ hz
    simp only [hg.cas] at hz'
    rw [Prod.norm_def, max_le_iff] at hz'
    simp only [Real.norm_eq_abs] at hz'
    have := le_abs_self M
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    linarith [bound hg j]

lemma exists_good (p q : ℝ) : ∃ z, Good z p q := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root
    (Polynomial.X^3 + Polynomial.C (p:ℂ) * Polynomial.X + Polynomial.C (q:ℂ)) (by
      have : (Polynomial.X^3 + Polynomial.C (p:ℂ) * Polynomial.X + Polynomial.C (q:ℂ)).degree = 3 := by
        compute_degree!
      rw [this]; norm_num)
  simp [Polynomial.IsRoot] at ha
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (-3 * a^2 - 4 * (p:ℂ)) (n := 2) (by norm_num)
  refine ⟨![a, (-a + d)/2, (-a - d)/2], ?_, ?_, ?_⟩
  · simp; ring
  · simp; linear_combination (-1/4 : ℂ) * hd
  · simp; linear_combination (a/4 : ℂ) * hd - ha

lemma curve {cas : SphericalDual → ℝ × ℝ} (hi : IsInducing cas)
    (hR : Set.range cas = {c | 27 * c.2 ^ 2 ≤ (1 - 4 * c.1) * (1 - c.1) ^ 2})
    (S : Set (ℝ × ℝ)) (hS : IsOpen (cas ⁻¹' S)) (c : ℝ → ℝ) (hc : Continuous c)
    (hcR : ∀ t, 0 ≤ t → t < 1/8 → c t ≤ 1/4) (h0 : (c 0, (0:ℝ)) ∈ S) :
    ∃ t, 0 < t ∧ t < 1/8 ∧ (c t, (0:ℝ)) ∈ S := by
  have hr : ∀ t, 0 ≤ t → t < 1/8 → ∃ π, cas π = (c t, 0) := by
    intro t h1 h2
    have : (c t, (0:ℝ)) ∈ Set.range cas := by
      rw [hR]
      have h3 : 0 ≤ 1 - 4 * c t := by linarith [hcR t h1 h2]
      have h4 : 0 ≤ (1 - 4 * c t) * (1 - c t)^2 := by positivity
      show 27 * (0:ℝ)^2 ≤ (1 - 4 * c t) * (1 - c t)^2
      linarith
    exact this
  obtain ⟨U, hU, hUS⟩ := hi.isOpen_iff.1 hS
  have hUS' : ∀ π, cas π ∈ U ↔ cas π ∈ S := fun π => Set.ext_iff.1 hUS π
  have h0U : (c 0, (0:ℝ)) ∈ U := by
    obtain ⟨π, hπ⟩ := hr 0 le_rfl (by norm_num)
    rw [← hπ] at h0 ⊢
    exact (hUS' π).2 h0
  have ho : IsOpen ((fun t : ℝ => (c t, (0:ℝ))) ⁻¹' U) := hU.preimage (by fun_prop)
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.1 ho 0 h0U
  have hm : 0 < min (ε/2) (1/16) := by positivity
  have hm1 := min_le_left (ε/2) (1/16)
  have hm2 := min_le_right (ε/2) (1/16)
  refine ⟨min (ε/2) (1/16), hm, by linarith, ?_⟩
  have h1 := hb (show min (ε/2) (1/16) ∈ Metric.ball 0 ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hm]; linarith)
  have h1 : (c (min (ε/2) (1/16)), (0:ℝ)) ∈ U := h1
  obtain ⟨π, hπ⟩ := hr _ hm.le (by linarith)
  rw [← hπ] at h1 ⊢
  exact (hUS' π).1 h1

end OMA_Helpers

open Complex Topology OMA.S_mo_515373 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_515373.main := by
  have hwell : ∀ z w : Params, weyl.r z w → casimirs z.1 = casimirs w.1 := by
    rintro z w ⟨σ, h⟩
    obtain ⟨-, b, c⟩ := sym w.1 σ z.1 h.symm
    unfold casimirs; rw [b, c]
  let cas : SphericalDual → ℝ × ℝ := Quotient.lift (fun z : Params => casimirs z.1) hwell
  have hcas : ∀ z : Params, cas (Quotient.mk weyl z) = casimirs z.1 := fun z => rfl
  have hcont : Continuous cas := Continuous.quotient_lift (cont_cas.comp continuous_subtype_val) hwell
  have hinj : Function.Injective cas := by
    intro a b
    refine Quotient.inductionOn₂ a b fun z w h => ?_
    have h : casimirs z.1 = casimirs w.1 := h
    obtain ⟨p, q, hg, -⟩ := cls z.2
    obtain ⟨p', q', hg', -⟩ := cls w.2
    rw [hg.cas, hg'.cas, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Quotient.sound (perm6 z.1 w.1 (hg.1.trans hg'.1.symm) (hg.2.1.trans hg'.2.1.symm)
      (neg_injective (hg.2.2.trans hg'.2.2.symm)))
  have hclosed : IsClosedMap cas := by
    intro F hF
    have h1 : IsClosed ((Quotient.mk weyl) ⁻¹' F) := hF.preimage continuous_quotient_mk'
    have h2 := proper_cas.isClosedMap _ h1
    convert h2 using 1
    ext c
    constructor
    · rintro ⟨π, hπ, rfl⟩
      obtain ⟨z, rfl⟩ := Quotient.exists_rep π
      exact ⟨z, hπ, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hz, rfl⟩
  have hemb : IsClosedEmbedding cas :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap hcont hinj hclosed
  have hR : Set.range cas = {c | 27 * c.2 ^ 2 ≤ (1 - 4 * c.1) * (1 - c.1) ^ 2} := by
    ext c
    constructor
    · rintro ⟨π, rfl⟩
      obtain ⟨z, rfl⟩ := Quotient.exists_rep π
      exact ((mem_iff z.1).1 z.2).2.2.2
    · intro hc
      obtain ⟨z, hz⟩ := exists_good c.1 c.2
      exact ⟨Quotient.mk weyl ⟨z, mem_of_good hz hc⟩, hz.cas⟩
  have hstr : ∀ (P : (Fin 3 → ℂ) → Prop) (S : Set (ℝ × ℝ)),
      (∀ z ∈ Params, P z → casimirs z ∈ S) → (∀ z ∈ Params, casimirs z ∈ S → P z) →
      stratum P = cas ⁻¹' S := by
    intro P S h1 h2
    ext π
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact h1 z.1 z.2 hz
    · intro h
      obtain ⟨z, rfl⟩ := Quotient.exists_rep π
      exact ⟨z, h2 z.1 z.2 h, rfl⟩
  have sT : stratum IsTempered = cas ⁻¹' {c | 4 * c.1 ^ 3 + 27 * c.2 ^ 2 ≤ 0} := by
    apply hstr
    · intro z _ h
      obtain ⟨p, q, hg, _, hd⟩ := good_temp h
      rw [hg.cas]; exact hd
    · intro z hz h
      obtain ⟨p, q, hg, hc⟩ := cls hz
      rw [hg.cas] at h
      simp only [Set.mem_setOf_eq] at h
      rcases hc with hc | hc | hc | ⟨_, rfl, rfl⟩
      · exact hc.1
      · linarith [hc.2.2.1]
      · linarith [hc.2.2.1]
      · norm_num at h
  have pairC : ∀ z, IsComplementary z → casimirs z ∈ {c : ℝ × ℝ | 0 < 4 * c.1 ^ 3 + 27 * c.2 ^ 2 ∧ 27 * c.2 ^ 2 < (1 - 4 * c.1) * (1 - c.1) ^ 2} := by
    rintro z ⟨s, h0, h1, x, σ, hσ⟩
    rw [(good_pair hσ).cas]
    have h3 : 0 < 1 - 4 * s^2 := by nlinarith
    have h4 : 0 < 1 - s := by linarith
    have h5 : 0 < (1 - 4 * s^2) * (((1+s)^2 + 9*x^2) * ((1-s)^2 + 9*x^2)) := by positivity
    have h6 : 0 < 4 * s^2 * (9*x^2+s^2)^2 := by positivity
    constructor
    · dsimp only; linarith
    · dsimp only; linarith [ident x s]
  have sC : stratum IsComplementary = cas ⁻¹' {c | 0 < 4 * c.1 ^ 3 + 27 * c.2 ^ 2 ∧ 27 * c.2 ^ 2 < (1 - 4 * c.1) * (1 - c.1) ^ 2} := by
    apply hstr _ _ (fun z _ h => pairC z h)
    intro z hz h
    obtain ⟨p, q, hg, hc⟩ := cls hz
    rw [hg.cas] at h
    simp only [Set.mem_setOf_eq] at h
    rcases hc with hc | hc | hc | ⟨_, rfl, rfl⟩
    · linarith [hc.2.2.1]
    · exact hc.1
    · linarith [hc.2.2.2]
    · norm_num at h
  have sD : stratum IsDegenerate = cas ⁻¹' {c | c.1 ≤ 1 / 4 ∧ 27 * c.2 ^ 2 = (1 - 4 * c.1) * (1 - c.1) ^ 2} := by
    apply hstr
    · rintro z _ ⟨x, σ, hσ⟩
      rw [(good_pair hσ).cas]
      constructor
      · dsimp only; nlinarith [sq_nonneg x]
      · dsimp only; ring
    · intro z hz h
      obtain ⟨p, q, hg, hc⟩ := cls hz
      rw [hg.cas] at h
      simp only [Set.mem_setOf_eq] at h
      rcases hc with hc | hc | hc | ⟨_, rfl, rfl⟩
      · linarith [hc.2.2.2]
      · linarith [hc.2.2.2]
      · exact hc.1
      · norm_num at h
  have sI : stratum IsTrivial = cas ⁻¹' {(1, 0)} := by
    apply hstr
    · intro z _ h
      rw [(good_triv h).cas]; rfl
    · intro z hz h
      obtain ⟨p, q, hg, hc⟩ := cls hz
      rw [hg.cas] at h
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases hc with hc | hc | hc | hc
      · linarith [hc.2.1]
      · linarith [hc.2.1]
      · linarith [hc.2.1]
      · exact hc.1
  have sI' : cas ⁻¹' {((1:ℝ), (0:ℝ))} = cas ⁻¹' {c | 1/4 < c.1} := by
    ext π
    obtain ⟨z, rfl⟩ := Quotient.exists_rep π
    obtain ⟨p, q, hg, hc⟩ := cls z.2
    show casimirs z.1 = (1, 0) ↔ 1/4 < (casimirs z.1).1
    rw [hg.cas, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; norm_num
    · intro h
      dsimp only at h
      rcases hc with hc | hc | hc | hc
      · linarith [hc.2.1]
      · linarith [hc.2.1]
      · linarith [hc.2.1]
      · exact hc.2
  refine ⟨cas, hcas, ?_, hemb, hR, sT, sC, sD, sI, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨p, q, hg, -⟩ := cls hz
    rw [hg.cas]; exact hg.2
  · rw [sT]; exact (isClosed_le (by fun_prop) (by fun_prop)).preimage hcont
  · rw [sT]; intro h
    obtain ⟨t, h0, h1, h2⟩ := curve hemb.isInducing hR _ h (fun t => t) (by fun_prop)
      (fun t _ _ => by linarith) (by simp)
    simp only [Set.mem_setOf_eq] at h2
    have : 0 < t^3 := by positivity
    linarith
  · rw [sC]
    have o1 : IsOpen {c : ℝ × ℝ | 0 < 4 * c.1 ^ 3 + 27 * c.2 ^ 2} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    have o2 : IsOpen {c : ℝ × ℝ | 27 * c.2 ^ 2 < (1 - 4 * c.1) * (1 - c.1) ^ 2} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    exact (o1.inter o2).preimage hcont
  · rw [sC]; intro h
    have h := h.isOpen_compl
    rw [← Set.preimage_compl] at h
    obtain ⟨t, h0, h1, h2⟩ := curve hemb.isInducing hR _ h (fun t => t) (by fun_prop)
      (fun t _ _ => by linarith) (by simp)
    apply h2
    have h3 : 0 < 1 - 4 * t := by linarith
    have h4 : 0 < 1 - t := by linarith
    constructor
    · dsimp only; positivity
    · dsimp only
      have : 0 < (1 - 4 * t) * (1 - t)^2 := by positivity
      linarith
  · rw [sD]
    have o1 : IsClosed {c : ℝ × ℝ | c.1 ≤ 1 / 4} := isClosed_le (by fun_prop) (by fun_prop)
    have o2 : IsClosed {c : ℝ × ℝ | 27 * c.2 ^ 2 = (1 - 4 * c.1) * (1 - c.1) ^ 2} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact (o1.inter o2).preimage hcont
  · rw [sD]; intro h
    obtain ⟨t, h0, h1, h2⟩ := curve hemb.isInducing hR _ h (fun t => 1/4 - t) (by fun_prop)
      (fun t _ _ => by linarith) (by norm_num)
    have h2 := h2.2
    dsimp only at h2
    have : 0 < 4 * t * (3/4 + t)^2 := by positivity
    linarith
  · have ht : IsTrivial ![I, -I, 0] := ⟨1, rfl⟩
    refine ⟨Quotient.mk weyl ⟨![I, -I, 0], Or.inr (Or.inr (Or.inr ht))⟩, ?_⟩
    rw [sI]
    ext π
    have h1 : cas (Quotient.mk weyl ⟨![I, -I, 0], Or.inr (Or.inr (Or.inr ht))⟩) = (1, 0) :=
      (good_triv ht).cas
    constructor
    · intro h
      exact hinj (Eq.trans h h1.symm)
    · intro h
      exact (congrArg cas h).trans h1
  · rw [sI]; exact isClosed_singleton.preimage hcont
  · rw [sI, sI']; exact (isOpen_lt (by fun_prop) (by fun_prop)).preimage hcont
