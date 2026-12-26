import OMAStatements.S_mo_234356
import Mathlib

namespace OMA_Helpers

open Complex OMA.S_mo_234356

lemma li3gen {V : Type*} [AddCommGroup V] [Module ℝ V] (A B C : V) :
    LinearIndependent ℝ ![A, B, C] ↔
      ∀ x y z : ℝ, x • A + y • B + z • C = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h x y z hx
    have := h ![x, y, z] (by rw [Fin.sum_univ_three]; simpa using hx)
    exact ⟨this 0, this 1, this 2⟩
  · intro h g hg
    rw [Fin.sum_univ_three] at hg
    obtain ⟨h0, h1, h2⟩ := h (g 0) (g 1) (g 2) hg
    intro i
    fin_cases i <;> assumption

lemma li3 (A B C : Form) :
    LinearIndependent ℝ ![A, B, C] ↔
      ∀ x y z : ℝ, x • A + y • B + z • C = 0 → x = 0 ∧ y = 0 ∧ z = 0 :=
  li3gen A B C

lemma cancel_form (E : Form) : E + (-1 : ℝ) • E = 0 := by
  refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
  change E v w + (-1) * E v w = 0
  ring

noncomputable def G (c : ℝ) (f : (ℂ × ℂ) →ₗ[ℂ] ℂ) : Form :=
  LinearMap.mk₂ ℝ (fun v w => c * ((starRingEnd ℂ) (f v) * f w).im)
    (by intro a b w; simp only [map_add, add_mul, add_im]; ring)
    (by
      intro r a w
      have h : f (r • a) = (r : ℂ) * f a := by
        have : r • a = (r : ℂ) • a := by ext <;> simp
        rw [this, map_smul, smul_eq_mul]
      rw [h]; simp; ring)
    (by intro a b w; simp only [map_add, mul_add, add_im])
    (by
      intro r a w
      have h : f (r • w) = (r : ℂ) * f w := by
        have : r • w = (r : ℂ) • w := by ext <;> simp
        rw [this, map_smul, smul_eq_mul]
      rw [h]; simp; ring)

lemma G_apply (c : ℝ) (f : (ℂ × ℂ) →ₗ[ℂ] ℂ) (v w : ℂ × ℂ) :
    G c f v w = c * ((starRingEnd ℂ) (f v) * f w).im := rfl

lemma G_self (c : ℝ) (f : (ℂ × ℂ) →ₗ[ℂ] ℂ) (v : ℂ × ℂ) : G c f v v = 0 := by
  rw [G_apply]; simp; right; ring

lemma G_I (c : ℝ) (f : (ℂ × ℂ) →ₗ[ℂ] ℂ) (v w : ℂ × ℂ) :
    G c f (I • v) (I • w) = G c f v w := by
  simp only [G_apply, map_smul, smul_eq_mul]
  simp

lemma im_D (τ : ℂ) (x y x' y' : ℝ) :
    ((starRingEnd ℂ) ((x : ℂ) + y * τ) * ((x' : ℂ) + y' * τ)).im = (x * y' - y * x') * τ.im := by
  simp; ring

lemma mem_latt {τ z : ℂ} : z ∈ latt τ ↔ ∃ a b : ℤ, z = (a : ℂ) + b * τ := by
  unfold latt
  rw [AddSubgroup.mem_closure_pair]
  constructor
  · rintro ⟨a, b, h⟩; exact ⟨a, b, by rw [← h]; simp⟩
  · rintro ⟨a, b, h⟩; exact ⟨a, b, by rw [h]; simp⟩

lemma mem_Lam {n : ℕ} {τ σ : ℂ} {p q r s : ℤ} {v : ℂ × ℂ} (h : v ∈ Lam n τ σ p q r s) :
    ∃ k a b c d : ℤ, v.1 = k * tors n τ p q + a + b * τ ∧ v.2 = k * tors n σ r s + c + d * σ := by
  unfold Lam at h
  induction h using AddSubgroup.closure_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 0, 0, 0, 0, by simp, by simp⟩
    · exact ⟨0, 1, 0, 0, 0, by simp, by simp⟩
    · exact ⟨0, 0, 1, 0, 0, by simp, by simp⟩
    · exact ⟨0, 0, 0, 1, 0, by simp, by simp⟩
    · exact ⟨0, 0, 0, 0, 1, by simp, by simp⟩
  | zero => exact ⟨0, 0, 0, 0, 0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, a, b, c, d, h1, h2⟩ := hx
    obtain ⟨k', a', b', c', d', h1', h2'⟩ := hy
    refine ⟨k + k', a + a', b + b', c + c', d + d', ?_, ?_⟩
    · rw [Prod.fst_add, h1, h1']; push_cast; ring
    · rw [Prod.snd_add, h2, h2']; push_cast; ring
  | neg x _ hx =>
    obtain ⟨k, a, b, c, d, h1, h2⟩ := hx
    refine ⟨-k, -a, -b, -c, -d, ?_, ?_⟩
    · rw [Prod.fst_neg, h1]; push_cast; ring
    · rw [Prod.snd_neg, h2]; push_cast; ring

lemma int_tors {n : ℕ} (hn : 0 < n) {τ : ℂ} (hτ : 0 < τ.im) (p q k a b k' a' b' : ℤ) :
    ∃ K : ℤ, (n / τ.im : ℝ) * ((starRingEnd ℂ) (k * tors n τ p q + a + b * τ) *
      (k' * tors n τ p q + a' + b' * τ)).im = K := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have key : ∀ k a b : ℤ, (k : ℂ) * tors n τ p q + a + b * τ
      = ((k * p / n + a : ℝ) : ℂ) + ((k * q / n + b : ℝ) : ℂ) * τ := by
    intro k a b; unfold tors; push_cast; ring
  rw [key, key, im_D]
  refine ⟨k * p * b' + a * k' * q - k * q * a' - b * k' * p + n * (a * b' - b * a'), ?_⟩
  push_cast
  field_simp
  ring

lemma n_mem {n : ℕ} (hn : 0 < n) {τ : ℂ} (p q k a b : ℤ) :
    (n : ℂ) * (k * tors n τ p q + a + b * τ) ∈ latt τ := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine mem_latt.2 ⟨k * p + n * a, k * q + n * b, ?_⟩
  unfold tors; push_cast; field_simp; ring

lemma form_expand (E : Form) (h1 : ∀ v, E v v = 0) (h2 : ∀ v w, E (I • v) (I • w) = E v w) :
    ∃ x y a b : ℝ, ∀ v w : ℂ × ℂ, E v w =
      x * (v.1.re * w.1.im - v.1.im * w.1.re) + y * (v.2.re * w.2.im - v.2.im * w.2.re)
      + a * (v.1.re * w.2.re + v.1.im * w.2.im) + b * (v.1.re * w.2.im - v.1.im * w.2.re)
      - a * (w.1.re * v.2.re + w.1.im * v.2.im) - b * (w.1.re * v.2.im - w.1.im * v.2.re) := by
  have anti : ∀ v w, E v w = - E w v := by
    intro v w
    have h := h1 (v + w)
    simp only [map_add, LinearMap.add_apply, h1] at h
    linarith
  have e1 : E (I, 0) (0, I) = E (1, 0) (0, 1) := by
    have := h2 (1, 0) (0, 1); simpa using this
  have e2 : E (I, 0) (0, 1) = - E (1, 0) (0, I) := by
    have := h2 (1, 0) (0, I)
    have h3 : (I • ((0 : ℂ), I)) = -((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    have h4 : (I • ((1 : ℂ), (0 : ℂ))) = (I, 0) := by ext <;> simp
    rw [h3, h4, map_neg] at this
    linarith
  refine ⟨E (1, 0) (I, 0), E (0, 1) (0, I), E (1, 0) (0, 1), E (1, 0) (0, I), ?_⟩
  have dec : ∀ v : ℂ × ℂ, v = v.1.re • ((1 : ℂ), (0 : ℂ)) + v.1.im • (I, (0 : ℂ))
      + v.2.re • ((0 : ℂ), (1 : ℂ)) + v.2.im • ((0 : ℂ), I) := by
    intro v; ext <;> simp
  intro v w
  conv_lhs => rw [dec v, dec w]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1]
  rw [anti (I, 0) (1, 0), anti (0, I) (0, 1), anti (0, 1) (1, 0), anti (0, 1) (I, 0),
    anti (0, I) (1, 0), anti (0, I) (I, 0), e1, e2]
  ring

lemma re_zero {τ : ℂ} (hτ : 0 < τ.im) {x y : ℝ} (h : (x : ℂ) + y * τ = 0) : x = 0 ∧ y = 0 := by
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp at h1 h2
  have hy : y = 0 := by
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd h1 hτ.ne'
  subst hy
  simpa using h2

noncomputable def bas (n : ℕ) (τ σ : ℂ) (p q r s a b c d : ℤ) : Fin 4 → ℂ × ℂ :=
  ![(tors n τ p q, tors n σ r s), (-b + a * τ, 0), (0, r + s * σ), (0, -d + c * σ)]

lemma gens (n : ℕ) (τ σ : ℂ) (p q r s : ℤ) :
    (tors n τ p q, tors n σ r s) ∈ Lam n τ σ p q r s ∧
    (∀ x y : ℤ, ((x : ℂ) + y * τ, (0 : ℂ)) ∈ Lam n τ σ p q r s) ∧
    (∀ x y : ℤ, ((0 : ℂ), (x : ℂ) + y * σ) ∈ Lam n τ σ p q r s) := by
  have h : ∀ v ∈ (insert (tors n τ p q, tors n σ r s)
    {((1 : ℂ), (0 : ℂ)), (τ, 0), (0, 1), (0, σ)} : Set (ℂ × ℂ)), v ∈ Lam n τ σ p q r s :=
    fun v hv => AddSubgroup.subset_closure hv
  refine ⟨h _ (by simp), fun x y => ?_, fun x y => ?_⟩
  · have := add_mem (zsmul_mem (h (1, 0) (by simp)) x) (zsmul_mem (h (τ, 0) (by simp)) y)
    simpa using this
  · have := add_mem (zsmul_mem (h (0, 1) (by simp)) x) (zsmul_mem (h (0, σ) (by simp)) y)
    simpa using this

lemma bas_closure {n : ℕ} (hn : 0 < n) (τ σ : ℂ) (p q r s a b c d : ℤ)
    (h1 : a * p + b * q = 1) (h2 : c * r + d * s = 1) :
    AddSubgroup.closure (Set.range (bas n τ σ p q r s a b c d)) = Lam n τ σ p q r s := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1' : (a : ℂ) * p + b * q = 1 := by exact_mod_cast h1
  have h2' : (c : ℂ) * r + d * s = 1 := by exact_mod_cast h2
  obtain ⟨g0, g1, g2⟩ := gens n τ σ p q r s
  have t1 : (n : ℂ) * tors n τ p q = p + q * τ := by unfold tors; field_simp
  have t2 : (n : ℂ) * tors n σ r s = r + s * σ := by unfold tors; field_simp
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact g0
    · have := g1 (-b) a
      simpa [bas] using this
    · exact g2 r s
    · have := g2 (-d) c
      simpa [bas] using this
  · have m : ∀ i, bas n τ σ p q r s a b c d i ∈
      AddSubgroup.closure (Set.range (bas n τ σ p q r s a b c d)) :=
      fun i => AddSubgroup.subset_closure ⟨i, rfl⟩
    have m0 := m 0
    have m1 := m 1
    have m2 := m 2
    have m3 := m 3
    have m4 := sub_mem (zsmul_mem m0 n) m2
    have e4 : ((n : ℤ) • bas n τ σ p q r s a b c d 0 - bas n τ σ p q r s a b c d 2)
        = ((p : ℂ) + q * τ, (0 : ℂ)) := by
      apply Prod.ext
      · simp [bas, t1]
      · simp [bas, t2]
    rw [e4] at m4
    unfold Lam
    rw [AddSubgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [SetLike.mem_coe]
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact m0
    · have e := sub_mem (zsmul_mem m4 a) (zsmul_mem m1 q)
      have e' : a • ((p : ℂ) + q * τ, (0 : ℂ)) - q • bas n τ σ p q r s a b c d 1 = (1, 0) := by
        apply Prod.ext
        · simp [bas]; linear_combination h1'
        · simp [bas]
      rwa [e'] at e
    · have e := add_mem (zsmul_mem m4 b) (zsmul_mem m1 p)
      have e' : b • ((p : ℂ) + q * τ, (0 : ℂ)) + p • bas n τ σ p q r s a b c d 1 = (τ, 0) := by
        apply Prod.ext
        · simp [bas]; linear_combination τ * h1'
        · simp [bas]
      rwa [e'] at e
    · have e := sub_mem (zsmul_mem m2 c) (zsmul_mem m3 s)
      have e' : c • bas n τ σ p q r s a b c d 2 - s • bas n τ σ p q r s a b c d 3 = (0, 1) := by
        apply Prod.ext
        · simp [bas]
        · simp [bas]; linear_combination h2'
      rwa [e'] at e
    · have e := add_mem (zsmul_mem m2 d) (zsmul_mem m3 r)
      have e' : d • bas n τ σ p q r s a b c d 2 + r • bas n τ σ p q r s a b c d 3 = (0, σ) := by
        apply Prod.ext
        · simp [bas]
        · simp [bas]; linear_combination σ * h2'
      rwa [e'] at e

lemma bas_li {n : ℕ} (hn : 0 < n) {τ σ : ℂ} (hτ : 0 < τ.im) (hσ : 0 < σ.im)
    (p q r s a b c d : ℤ)
    (h1 : a * p + b * q = 1) (h2 : c * r + d * s = 1) :
    LinearIndependent ℝ (bas n τ σ p q r s a b c d) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h1' : (a : ℝ) * p + b * q = 1 := by exact_mod_cast h1
  have h2' : (c : ℝ) * r + d * s = 1 := by exact_mod_cast h2
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_four] at hg
  have e1 := congrArg Prod.fst hg
  have e2 := congrArg Prod.snd hg
  simp [bas, tors] at e1 e2
  have f1 := re_zero hτ (x := g 0 / n * p - g 1 * b) (y := g 0 / n * q + g 1 * a)
    (by push_cast; rw [← e1]; ring)
  have f2 := re_zero hσ (x := g 0 / n * r + g 2 * r - g 3 * d) (y := g 0 / n * s + g 2 * s + g 3 * c)
    (by push_cast; rw [← e2]; ring)
  have k0 : g 0 / n = 0 := by linear_combination a * f1.1 + b * f1.2 - g 0 / n * h1'
  have k1 : g 1 = 0 := by linear_combination p * f1.2 - q * f1.1 - g 1 * h1'
  rw [k0] at f2
  have k2 : g 2 = 0 := by linear_combination c * f2.1 + d * f2.2 - g 2 * h2'
  have k3 : g 3 = 0 := by linear_combination r * f2.2 - s * f2.1 - g 3 * h2'
  have k0' : g 0 = 0 := by
    rcases div_eq_zero_iff.1 k0 with h | h
    · exact h
    · exact absurd h hn'
  intro i
  fin_cases i <;> assumption

/-- Values of the forms on the basis. -/
lemma det_vals {n : ℕ} (hn : 0 < n) {τ : ℂ} (hτ : 0 < τ.im) (p q a b : ℤ)
    (h1 : a * p + b * q = 1) :
    (n / τ.im : ℝ) * ((starRingEnd ℂ) (tors n τ p q) * (-b + a * τ)).im = 1 ∧
    (n / τ.im : ℝ) * ((starRingEnd ℂ) (tors n τ p q) * (p + q * τ)).im = 0 ∧
    (n / τ.im : ℝ) * ((starRingEnd ℂ) ((p : ℂ) + q * τ) * (-b + a * τ)).im = n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h1' : (a : ℝ) * p + b * q = 1 := by exact_mod_cast h1
  have t : tors n τ p q = ((p / n : ℝ) : ℂ) + ((q / n : ℝ) : ℂ) * τ := by
    unfold tors; push_cast; ring
  have t1 : (-b + a * τ : ℂ) = ((-b : ℝ) : ℂ) + ((a : ℝ) : ℂ) * τ := by push_cast; ring
  have t2 : (p + q * τ : ℂ) = ((p : ℝ) : ℂ) + ((q : ℝ) : ℂ) * τ := by push_cast; ring
  rw [t, t1, t2, im_D, im_D, im_D]
  refine ⟨?_, ?_, ?_⟩
  · field_simp; linear_combination h1'
  · field_simp; ring
  · field_simp; linear_combination h1'

end OMA_Helpers

open OMA_Helpers OMA.S_mo_234356 Complex in
theorem OMA.solution : type_of% @OMA.S_mo_234356.main := by
  intro n τ σ p q r s hn hτ hσ hpq hrs
  obtain ⟨a, b, h1⟩ := hpq
  obtain ⟨c, d, h2⟩ := hrs
  have hn' : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨g0, g1, g2⟩ := gens n τ σ p q r s
  obtain ⟨d1, d2, d3⟩ := det_vals hn hτ p q a b h1
  obtain ⟨d1', d2', d3'⟩ := det_vals hn hσ r s c d h2
  have hB : ∀ v w, G (n / τ.im) (LinearMap.fst ℂ ℂ ℂ) v w
      = (n / τ.im : ℝ) * ((starRingEnd ℂ) v.1 * w.1).im := fun v w => rfl
  have hA : ∀ v w, G (n / σ.im) (LinearMap.snd ℂ ℂ ℂ) v w
      = (n / σ.im : ℝ) * ((starRingEnd ℂ) v.2 * w.2).im := fun v w => rfl
  have iso : Isogenous τ σ → ∃ E, IsNS (Lam n τ σ p q r s) E ∧
      LinearIndependent ℝ ![G (n / τ.im) (LinearMap.fst ℂ ℂ ℂ),
        G (n / σ.im) (LinearMap.snd ℂ ℂ ℂ), E] := by
    rintro ⟨l, hl, hl2⟩
    refine ⟨G (n ^ 2 / σ.im) (l • LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ),
      ⟨G_self _ _, G_I _ _, ?_⟩, ?_⟩
    · have key : ∀ v ∈ Lam n τ σ p q r s, ∃ x y : ℤ, (n : ℂ) * (l * v.1 + v.2) = x + y * σ := by
        intro v hv
        obtain ⟨k, a, b, c, d, e1, e2⟩ := mem_Lam hv
        have m1 := hl2 _ (n_mem hn (τ := τ) p q k a b)
        have m2 := n_mem hn (τ := σ) r s k c d
        rw [← e1] at m1
        rw [← e2] at m2
        obtain ⟨x, y, h⟩ := mem_latt.1 (add_mem m1 m2)
        exact ⟨x, y, by rw [← h]; ring⟩
      intro v hv w hw
      obtain ⟨x, y, h⟩ := key v hv
      obtain ⟨x', y', h'⟩ := key w hw
      refine ⟨x * y' - y * x', ?_⟩
      have := im_D σ x y x' y'
      push_cast at this
      rw [← h, ← h'] at this
      have e : ((starRingEnd ℂ) ((n : ℂ) * (l * v.1 + v.2)) * ((n : ℂ) * (l * w.1 + w.2))).im
          = n ^ 2 * ((starRingEnd ℂ) (l * v.1 + v.2) * (l * w.1 + w.2)).im := by
        rw [show (starRingEnd ℂ) ((n : ℂ) * (l * v.1 + v.2)) * ((n : ℂ) * (l * w.1 + w.2))
          = ((n ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) (l * v.1 + v.2) * (l * w.1 + w.2)) by
            rw [map_mul, Complex.conj_natCast]; push_cast; ring, Complex.im_ofReal_mul]
      rw [e] at this
      rw [G_apply]
      change (n ^ 2 / σ.im : ℝ) * ((starRingEnd ℂ) (l * v.1 + v.2) * (l * w.1 + w.2)).im = _
      push_cast
      rw [div_mul_eq_mul_div, this]
      field_simp
    · rw [li3]
      intro x y z hg
      have ev : ∀ v w : ℂ × ℂ, x * ((n / τ.im : ℝ) * ((starRingEnd ℂ) v.1 * w.1).im)
          + y * ((n / σ.im : ℝ) * ((starRingEnd ℂ) v.2 * w.2).im)
          + z * ((n ^ 2 / σ.im : ℝ) *
            ((starRingEnd ℂ) (l * v.1 + v.2) * (l * w.1 + w.2)).im) = 0 := by
        intro v w
        exact congrArg (fun F : Form => F v w) hg
      have k2 : z = 0 := by
        have := ev (1, 0) (0, I * l)
        have hl' : 0 < Complex.normSq l := Complex.normSq_pos.2 hl
        rw [Complex.normSq_apply] at hl'
        have e : ((starRingEnd ℂ) (l * 1 + 0) * (l * 0 + I * l)).im = l.re * l.re + l.im * l.im := by
          simp
        simp only [e] at this
        have hp : (n ^ 2 / σ.im : ℝ) * (l.re * l.re + l.im * l.im) ≠ 0 := by positivity
        simp only [mul_zero, zero_mul, map_zero, Complex.zero_im, zero_add] at this
        exact (mul_eq_zero.1 this).resolve_right hp
      have k0 : x = 0 := by
        have := ev (1, 0) (I, 0)
        simpa [k2, hn.ne', hτ.ne'] using this
      have k1 : y = 0 := by
        have := ev (0, 1) (0, I)
        simpa [k2, hn.ne', hσ.ne'] using this
      exact ⟨k0, k1, k2⟩
  refine ⟨G (n / τ.im) (LinearMap.fst ℂ ℂ ℂ), G (n / σ.im) (LinearMap.snd ℂ ℂ ℂ),
    fun v w => by rw [hB]; ring, fun v w => by rw [hA]; ring,
    ⟨G_self _ _, G_I _ _, ?_⟩, ⟨G_self _ _, G_I _ _, ?_⟩,
    ⟨bas n τ σ p q r s a b c d, bas_closure hn τ σ p q r s a b c d h1 h2,
      bas_li hn hτ hσ p q r s a b c d h1 h2, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, iso⟩
  · intro v hv w hw
    obtain ⟨k, a, b, c, d, e1, e2⟩ := mem_Lam hv
    obtain ⟨k', a', b', c', d', e1', e2'⟩ := mem_Lam hw
    rw [hB, e1, e1']
    exact int_tors hn hτ _ _ _ _ _ _ _ _
  · intro v hv w hw
    obtain ⟨k, a, b, c, d, e1, e2⟩ := mem_Lam hv
    obtain ⟨k', a', b', c', d', e1', e2'⟩ := mem_Lam hw
    rw [hA, e2, e2']
    exact int_tors hn hσ _ _ _ _ _ _ _ _
  · simp [pair, hB, bas]
  · simp only [pair, hA, bas, Matrix.cons_val, d2']
    simp
  · simp only [pair, hA, hB, bas, Matrix.cons_val, d2', d1, d3']
    simp
  · intro h hi
    obtain ⟨E, hE, hli⟩ := iso hi
    obtain ⟨x, y, hxy⟩ := h E hE
    rw [li3] at hli
    have := (hli x y (-1) (by rw [← hxy]; exact cancel_form E)).2.2
    norm_num at this
  · rintro hni E ⟨E1, E2, E3⟩
    obtain ⟨x, y, u, v, hE⟩ := form_expand E E1 E2
    have huv : (σ.im : ℂ) * (v - u * I) = 0 := by
      by_contra hne
      refine hni ⟨_, hne, ?_⟩
      intro z hz
      obtain ⟨i, j, hij⟩ := mem_latt.1 hz
      have hz' := g1 i j
      rw [← hij] at hz'
      have o1 := g2 1 0
      have o2 := g2 0 1
      obtain ⟨k1, hk1⟩ := E3 _ hz' _ o1
      obtain ⟨k2, hk2⟩ := E3 _ hz' _ o2
      rw [hE] at hk1 hk2
      simp at hk1 hk2
      refine mem_latt.2 ⟨k2, -k1, ?_⟩
      apply Complex.ext
      · simp
        linear_combination hk2 - σ.re * hk1
      · simp
        linear_combination -σ.im * hk1
    have huv' : (v : ℂ) - u * I = 0 := by
      rcases mul_eq_zero.1 huv with h | h
      · exact absurd (by exact_mod_cast h) hσ.ne'
      · exact h
    have hv : v = 0 := by simpa using congrArg Complex.re huv'
    have hu : u = 0 := by simpa using congrArg Complex.im huv'
    subst hv hu
    have hE' : ∀ v w, E v w = (x * τ.im / n) * ((n / τ.im : ℝ) * ((starRingEnd ℂ) v.1 * w.1).im)
        + (y * σ.im / n) * ((n / σ.im : ℝ) * ((starRingEnd ℂ) v.2 * w.2).im) := by
      intro v w
      rw [hE]
      simp only [mul_im, conj_re, conj_im]
      field_simp
      ring
    have m1 := g1 (-b) a
    have m2 := g2 (-d) c
    push_cast at m1 m2
    obtain ⟨X, hX⟩ := E3 _ g0 _ m1
    obtain ⟨Y, hY⟩ := E3 _ g0 _ m2
    rw [hE'] at hX hY
    simp only [d1, d1'] at hX hY
    simp at hX hY
    refine ⟨X, Y, ?_⟩
    refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
    rw [hE', hX, hY]
    rfl
