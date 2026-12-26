import OMAStatements.S_mo_311255
import Mathlib

namespace OMA_Helpers
open MvPolynomial OMA.S_mo_311255

lemma d_X (p : ℕ × ℕ) : d (X p) = dh p := by
  simp [d, mkDerivation_X]

lemma d_h (i j : ℕ) : d (h i j) = dh (i, j) := d_X _

lemma two_R (a : R) : a + a = 0 := CharTwo.add_self_eq_zero a

lemma hom_d {A : Type} [CommRing A] [Algebra (ZMod 2) A] (φ : R →ₐ[ZMod 2] A)
    (H : ∀ q, φ (dh q) = 0) (f : R) : φ (d f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have : d (C a) = 0 := by
      simpa [algebraMap_eq] using d.map_algebraMap a
    rw [this, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p n hp =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp, d_X, H]
    simp

lemma dd_dh (p : ℕ × ℕ) : d (dh p) = 0 := by
  obtain ⟨n, j⟩ := p
  have e : d (dh (n, j)) =
      (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range k,
        h (n - 1 - k) (j + k + 1) * (h (k - 1 - l) (j + l + 1) * h l j)) +
      (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (n - 1 - k),
        h k j * (h (n - 1 - k - 1 - l) (j + k + 1 + l + 1) * h l (j + k + 1))) := by
    conv_lhs => rw [dh]
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, d_h, d_h, smul_eq_mul, smul_eq_mul, dh, dh, Finset.mul_sum,
      Finset.mul_sum]
  rw [e, Finset.sum_sigma', Finset.sum_sigma']
  convert two_R _ using 2
  refine Finset.sum_nbij' (fun x => ⟨x.1 + 1 + x.2, x.1⟩) (fun x => ⟨x.2, x.1 - 1 - x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    omega
  · rintro ⟨a, b⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    omega
  · rintro ⟨a, b⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    congr 1
    omega
  · rintro ⟨a, b⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    congr 1
    omega
  · rintro ⟨a, b⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    rw [show n - 1 - (a + 1 + b) = n - 1 - a - 1 - b by omega,
      show j + (a + 1 + b) + 1 = j + a + 1 + b + 1 by omega,
      show a + 1 + b - 1 - a = b by omega]
    ring

lemma dd (f : R) : d (d f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have : d (C a) = 0 := by
      simpa [algebraMap_eq] using d.map_algebraMap a
    rw [this, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p n hp =>
    simp only [Derivation.leibniz, map_add, smul_eq_mul, hp, d_X, dd_dh]
    linear_combination two_R (d p * dh n)

/-- evaluation at the indicator of a set -/
noncomputable def ev (P : ℕ × ℕ → Prop) [DecidablePred P] : R →ₐ[ZMod 2] ZMod 2 :=
  aeval (fun q => if P q then 1 else 0)

lemma ev_h (P : ℕ × ℕ → Prop) [DecidablePred P] (i j : ℕ) :
    ev P (h i j) = if P (i, j) then 1 else 0 := by simp [ev, h]

lemma ev_dh (P : ℕ × ℕ → Prop) [DecidablePred P]
    (H : ∀ a b j, P (a, j + b + 1) → P (b, j) → False) (q : ℕ × ℕ) : ev P (dh q) = 0 := by
  rw [dh, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_mul, ev_h, ev_h]
  by_cases h1 : P (q.1 - 1 - k, q.2 + k + 1)
  · by_cases h2 : P (k, q.2)
    · exact (H _ _ _ h1 h2).elim
    · simp [h2]
  · simp [h1]

lemma ev_lin (i j : ℕ) (q : ℕ × ℕ) :
    ev (fun q => q = (i, j + 1) ∨ q = (0, j)) (dh q) = if q = (i + 1, j) then 1 else 0 := by
  obtain ⟨a, b⟩ := q
  rw [dh, map_sum]
  split_ifs with hq
  · simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    rw [Finset.sum_eq_single 0]
    · simp [ev_h]
    · intro k _ hk
      rw [map_mul, ev_h, ev_h, if_neg (c := _ ∨ _) (by simp only [Prod.mk.injEq]; omega), zero_mul]
    · simp
  · refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Prod.mk.injEq, Finset.mem_range] at hq hk
    rw [map_mul, ev_h, ev_h]
    by_cases h2 : (k, b) = (i, j + 1) ∨ (k, b) = (0, j)
    · rw [if_neg (c := _ ∨ _) (by simp only [Prod.mk.injEq] at h2 ⊢; omega), zero_mul]
    · rw [if_neg h2, mul_zero]

lemma lin_repr (f : R) (hf : f.IsHomogeneous 1) :
    ∃ c : (ℕ × ℕ) →₀ ZMod 2, (c.sum fun i a => a • (X i : R)) = f := by
  rw [← Finsupp.mem_span_range_iff_exists_finsupp]
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have h1 : m.degree = 1 := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.1 hm)
  obtain ⟨p, rfl⟩ := (Finsupp.sum_eq_one_iff m).1 h1
  have : (monomial (Finsupp.single p 1)) (coeff (Finsupp.single p 1) f)
      = coeff (Finsupp.single p 1) f • (X p : R) := by
    rw [X, smul_monomial, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

lemma lin_cycle (f : R) (hf : f.IsHomogeneous 1) (h0 : d f = 0) :
    f ∈ Submodule.span (ZMod 2) (Set.range fun j => h 0 j) := by
  obtain ⟨c, rfl⟩ := lin_repr f hf
  have key : ∀ i j, c (i + 1, j) = 0 := by
    intro i j
    have := congrArg (ev (fun q => q = (i, j + 1) ∨ q = (0, j))) h0
    rw [Finsupp.sum, map_sum, map_sum, map_zero] at this
    simp only [Derivation.map_smul, map_smul, d_X, ev_lin] at this
    simpa using this
  refine Submodule.sum_mem _ fun p _ => ?_
  obtain ⟨a, b⟩ := p
  cases a with
  | zero => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  | succ a => simp [key]

lemma low (f : R) (n : ℕ) (hn : n ≤ 1) (hf : (d f).IsHomogeneous n) : d f = 0 := by
  have hθ : ∀ p : ℕ × ℕ, (aeval (fun q => if q = p then DualNumber.eps else 0) :
      R →ₐ[ZMod 2] DualNumber (ZMod 2)) (d f) = 0 := by
    intro p
    refine hom_d _ (fun q => ?_) f
    rw [dh, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_mul, h, h, aeval_X, aeval_X]
    split_ifs <;> simp
  generalize d f = g at *
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · obtain ⟨c, rfl⟩ : ∃ c, g = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by
      simpa using hf.totalDegree_le)⟩
    have := congrArg TrivSqZeroExt.fst (hθ (0, 0))
    rw [aeval_C] at this
    have h2 : c = 0 := by simpa [TrivSqZeroExt.algebraMap_eq_inl] using this
    rw [h2, C_0]
  · obtain ⟨c, rfl⟩ := lin_repr g hf
    have : c = 0 := by
      ext p
      have := congrArg TrivSqZeroExt.snd (hθ p)
      rw [Finsupp.sum, map_sum] at this
      simp only [map_smul, aeval_X, smul_ite, smul_zero, Finset.sum_ite_eq'] at this
      split_ifs at this with h1
      · simpa using this
      · simpa using h1
    simp [this]

lemma dS_eq (f : S) : dS f = X 0 * X 1 * pderiv 2 f := by
  have : dS = (X 0 * X 1 : S) • (pderiv 2 : Derivation (ZMod 2) S S) := by
    refine MvPolynomial.derivation_ext fun i => ?_
    rw [dS, mkDerivation_X, Derivation.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [pderiv_X]
  rw [this]; rfl

lemma two_S (a : S) : a + a = 0 := CharTwo.add_self_eq_zero a

lemma pZ (f : S) (hf : f ∈ Z) : pderiv 2 f = 0 := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl
    · simp [pderiv_X]
    · simp [pderiv_X]
    · rw [pow_two, Derivation.leibniz]; exact two_S _
  | algebraMap r => exact Derivation.map_algebraMap _ _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy]; simp

lemma decomp (f : S) : ∃ a ∈ Z, ∃ b ∈ Z, f = a + X 2 * b := by
  have x0 : (X 0 : S) ∈ Z := Algebra.subset_adjoin (by simp)
  have x1 : (X 1 : S) ∈ Z := Algebra.subset_adjoin (by simp)
  have x2 : (X 2 ^ 2 : S) ∈ Z := Algebra.subset_adjoin (by simp)
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨C a, Z.algebraMap_mem a, 0, Z.zero_mem, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hp
    obtain ⟨a', ha', b', hb', rfl⟩ := hq
    exact ⟨a + a', Z.add_mem ha ha', b + b', Z.add_mem hb hb', by ring⟩
  | mul_X p n hp =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hp
    fin_cases n
    · exact ⟨a * X 0, Z.mul_mem ha x0, b * X 0, Z.mul_mem hb x0, by simp; ring⟩
    · exact ⟨a * X 1, Z.mul_mem ha x1, b * X 1, Z.mul_mem hb x1, by simp; ring⟩
    · exact ⟨b * X 2 ^ 2, Z.mul_mem hb x2, a, ha, by simp; ring⟩

lemma pXb (a b : S) (ha : a ∈ Z) (hb : b ∈ Z) : pderiv 2 (a + X 2 * b) = b := by
  rw [map_add, pZ a ha, Derivation.leibniz, pZ b hb]; simp

lemma inc_d (f : S) : inc (dS f) = d (inc f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h1 : dS (C a) = 0 := dS.map_algebraMap a
    have h2 : d (C a) = 0 := d.map_algebraMap a
    rw [h1, inc, rename_C, h2, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have : inc (dS (X n)) = d (inc (X n)) := by
      rw [dS, mkDerivation_X, inc, rename_X, d_X]
      fin_cases n <;> simp [dh, h, mul_comm]
    simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, hp, this]

end OMA_Helpers

open MvPolynomial OMA.S_mo_311255 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_311255.main := by
  refine ⟨dd, ⟨fun f n hn hf => low f n hn hf, fun f hf => ⟨lin_cycle f hf, fun hm => ?_⟩⟩,
    ⟨fun i j => ⟨?_, ?_⟩, fun i j => ⟨?_, ?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩, ?_, inc_d, ?_, ?_⟩
  · clear hf
    induction hm using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; simp [d_h, dh]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [Derivation.map_smul, hx, smul_zero]
  · rw [pow_two, Derivation.leibniz]; exact two_R _
  · rintro ⟨g, hg⟩
    have := hom_d (ev (fun q => q = (i, j))) (ev_dh _ (by
      intro a b j; simp only [Prod.mk.injEq]; omega)) g
    rw [hg, map_pow, ev_h] at this
    simp at this
  · simp [d_h, dh]
  · rintro ⟨g, hg⟩
    by_contra hne
    have := hom_d (ev (fun q => q = (0, i) ∨ q = (0, j))) (ev_dh _ (by
      intro a b j; simp only [Prod.mk.injEq]; omega)) g
    rw [hg, map_mul, ev_h, ev_h] at this
    simp at this
  · rintro (rfl | rfl)
    · exact ⟨h 1 i, by simp [d_h, dh, mul_comm]⟩
    · exact ⟨h 1 j, by simp [d_h, dh]⟩
  · simp only [map_add, Derivation.leibniz, d_h, dh, Finset.sum_range_succ, Finset.sum_range_zero,
      smul_eq_mul]
    simp only [zero_add, add_zero, Nat.sub_zero, Nat.sub_self, mul_zero, Nat.add_sub_cancel]
    norm_num
    rw [show i + 1 + 1 = i + 2 from rfl]
    linear_combination two_R (h 1 i * h 0 (i + 2) * h 0 (i + 1)) +
      two_R (h 1 (i + 1) * h 0 (i + 1) * h 0 i)
  · rintro ⟨g, hg⟩
    have := hom_d (ev (fun q => q = (1, i) ∨ q = (1, i + 1))) (ev_dh _ (by
      intro a b j; simp only [Prod.mk.injEq]; omega)) g
    rw [hg, map_add, map_mul, map_mul, ev_h, ev_h, ev_h, ev_h] at this
    simp at this
  · refine rename_injective _ ?_
    decide
  · intro f
    constructor
    · intro hf
      obtain ⟨a, ha, b, hb, rfl⟩ := decomp f
      rw [dS_eq, pXb a b ha hb] at hf
      have : b = 0 := by simpa [X_ne_zero] using hf
      simpa [this] using ha
    · intro hf
      rw [dS_eq, pZ f hf, mul_zero]
  · intro f
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := decomp g
      exact ⟨b, hb, by rw [dS_eq, pXb a b ha hb]⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨0 + X 2 * c, by rw [dS_eq, pXb 0 c Z.zero_mem hc]⟩
