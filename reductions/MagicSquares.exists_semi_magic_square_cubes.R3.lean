import FormalConjectures.Wikipedia.MagicSquares

/-
Reduction MagicSquares.exists_semi_magic_square_cubes.R3
Credit: @archuleta-codebase

Count positive projective points on B y³ = (B-A) x³ + A z³ by the
prime exponents of z³-x³ modulo three. Each class can be rescaled
to a single span. The two intermediate gaps then agree as well.
The second input, on a fixed rational curve, prevents cell collisions.
The converse lemma shows that this count loses no common-gap triple.

The use of progression rigidity to handle collisions is also present in
PRs #273118 and #291808 (common starts). Here the search data are
projective points with independently varying spans.
-/

namespace OMA.R_MagicSquares_exists_semi_magic_square_cubes_R3

/-- More than two points per class on average for some slope A/B.
The ratio x³/d distinguishes projective points, so scaling a point
cannot inflate the count. The positive end gap d need not be fixed. -/
def H1 : Prop :=
  ∃ (A B n k : ℕ) (x y z d : Fin n → ℕ) (label : Fin n → Fin k),
    0 < A ∧ A < B ∧ k * 2 < n ∧
    (∀ i, 0 < x i ∧ 0 < d i ∧
      (z i)^3 = (x i)^3 + d i ∧
      B * (y i)^3 = B * (x i)^3 + A * d i) ∧
    (∀ i j, (x i)^3 * d j = (x j)^3 * d i → i = j) ∧
    ∀ i j, label i = label j → ∀ p : ℕ,
      (d i).factorization p % 3 = (d j).factorization p % 3

/-- Rational points on the fixed Mordell curve arising from a repeated entry. -/
def H2 : Prop := ∀ X Y : ℚ, Y^2 = X^3 - 1728 → Y = 0

/-- Conversely, any three distinct starts with the same two gaps
give the counting input, using one label. No distinctness of the
other six entries is needed. -/
lemma of_common_gaps (A B : ℕ) (hA : 0 < A) (hAB : A < B)
    (x y z : Fin 3 → ℕ) (hx : Function.Injective x)
    (hp : ∀ i, 0 < x i)
    (hy : ∀ i, (y i)^3 = (x i)^3 + A)
    (hz : ∀ i, (z i)^3 = (x i)^3 + B) : H1 := by
  refine ⟨A, B, 3, 1, x, y, z, fun _ => B, fun _ => 0, hA, hAB, by decide,
    fun i => ⟨hp i, hA.trans hAB, hz i, ?_⟩, ?_, fun _ _ _ _ => rfl⟩
  · rw [hy, mul_add, mul_comm B A]
  · intro i j eq
    exact hx (Nat.pow_left_injective (by decide : 3 ≠ 0)
      (Nat.mul_right_cancel (hA.trans hAB) eq))

lemma same_class (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ p : ℕ, a.factorization p % 3 = b.factorization p % 3) :
    ∃ r : ℕ, 0 < r ∧ a^2 * b = r^3 := by
  let w := a^2 * b
  have hw : 0 < w := by unfold w; positivity
  have hex (p : ℕ) : w.factorization p = w.factorization p / 3 * 3 := by
    unfold w
    rw [Nat.factorization_mul (by positivity) hb.ne', Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have hp := h p
    omega
  let r := ∏ p ∈ w.primeFactors, p ^ (w.factorization p / 3)
  have he : w = r^3 := by
    unfold r
    rw [← Finset.prod_pow]
    refine (Nat.prod_primeFactors_pow_factorization hw.ne').trans ?_
    exact Finset.prod_congr rfl fun p _ => by rw [← pow_mul, ← hex]
  exact ⟨r, Nat.pos_of_ne_zero fun hr => by simp [hr] at he; omega, he⟩

/-- Use complementary multipliers to clear all three scales at once. -/
lemma common_span (d : Fin 3 → ℕ) (hd : ∀ i, 0 < d i)
    (hc : ∀ i p, (d i).factorization p % 3 = (d 0).factorization p % 3) :
    ∃ (s : Fin 3 → ℕ) (D : ℕ), 0 < D ∧ ∀ i, 0 < s i ∧ (s i)^3 * d i = D := by
  choose r hr he using fun i => same_class (d i) (d 0) (hd i) (hd 0) (hc i)
  let P := ∏ i, d i
  have hP : 0 < P := Finset.prod_pos fun i _ => hd i
  have dv (i : Fin 3) : d i ∣ P := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  choose q hq using dv
  refine ⟨fun i => r i * q i, P^3 * d 0, by have := hd 0; positivity, fun i => ?_⟩
  have hqi : 0 < q i := Nat.pos_of_ne_zero fun e => by
    have h := hq i
    rw [e, mul_zero] at h
    omega
  constructor
  · exact Nat.mul_pos (hr i) hqi
  · rw [mul_pow, ← he i, hq i]
    ring

lemma progression (rigid : H2) (a b c : ℕ) (ha : 0 < a) (hc : 0 < c)
    (h : a^3 + c^3 = b^3 + b^3) : a = b := by
  have eq : (a : ℚ)^3 + (c : ℚ)^3 = (b : ℚ)^3 + (b : ℚ)^3 := by exact_mod_cast h
  have pos : (0 : ℚ) < a + (c : ℚ) := by positivity
  have hz := rigid (24 * b / (a + (c : ℚ))) (72 * ((a : ℚ) - c) / (a + (c : ℚ))) (by
    field_simp
    linarith only [eq])
  have hac : (a : ℚ) = c := by
    have hnum := (div_eq_zero_iff.mp hz).resolve_right pos.ne'
    linarith
  have ac : a = c := by exact_mod_cast hac
  subst c
  exact Nat.pow_left_injective (by decide : 3 ≠ 0) (show a^3 = b^3 by omega)

/-- The integer version after rescaling. -/
lemma assemble (rigid : H2) (r t : Fin 3 → ℕ)
    (hr : Function.Injective r) (ht : Function.Injective t)
    (cube : ∀ i j, ∃ a : ℕ, 0 < a ∧ r i + t j = a^3) :
    type_of% @MagicSquares.exists_semi_magic_square_cubes := by
  have distinct (i j k l : Fin 3) (eq : r i + t j = r k + t l) : i = k ∧ j = l := by
    obtain ⟨a, ha, ea⟩ := cube i l
    obtain ⟨b, _, eb⟩ := cube i j
    obtain ⟨c, hc, ec⟩ := cube k j
    have ab := progression rigid a b c ha hc (by omega)
    subst a
    exact ⟨hr (by omega), ht (by omega)⟩
  have latin : ∀ i k j l : Fin 3, i + j = k + l → i - j = k - l →
      i = k ∧ j = l := by decide
  refine ⟨fun i j => r (i+j) + t (i-j), (∑ i, r i) + ∑ i, t i, ?_, ?_, ?_, ?_⟩
  · intro i k j l eq
    have h := distinct (i+j) (i-j) (k+l) (k-l) eq
    exact latin i k j l h.1 h.2
  · intro i j
    exact cube (i+j) (i-j)
  · intro i
    rw [Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (Equiv.sum_comp (Equiv.addLeft i) r)
      (Equiv.sum_comp (Equiv.subLeft i) t)
  · intro j
    rw [Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (Equiv.sum_comp (Equiv.addRight j) r)
      (Equiv.sum_comp (Equiv.subRight j) t)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → type_of% @MagicSquares.exists_semi_magic_square_cubes := by
  rintro ⟨A, B, n, k, x, y, z, d, label, hA, hAB, hn, hpts, hsep, hclass⟩ rigid
  have hB : 0 < B := hA.trans hAB
  obtain ⟨v, hv⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card label
    (n := 2) (by simpa only [Fintype.card_fin] using hn)
  obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := Finset.two_lt_card.mp hv
  let f : Fin 3 → Fin n := ![a, b, c]
  have hf : Function.Injective f := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [f, ab, ac, bc, Ne.symm ab, Ne.symm ac, Ne.symm bc] at *
  have hvf (i : Fin 3) : label (f i) = v := by
    fin_cases i
    · exact (Finset.mem_filter.mp ha).2
    · exact (Finset.mem_filter.mp hb).2
    · exact (Finset.mem_filter.mp hc).2
  obtain ⟨s, D, hD, hs⟩ := common_span (fun i => d (f i)) (fun i => (hpts (f i)).2.1)
    (fun i => hclass _ _ ((hvf i).trans (hvf 0).symm))
  let r := fun i => (s i * x (f i))^3
  have endpt (i : Fin 3) : (s i * z (f i))^3 = r i + D := by
    unfold r
    rw [mul_pow, (hpts (f i)).2.2.1, mul_add, (hs i).2, mul_pow]
  have mid (i : Fin 3) : B * (s i * y (f i))^3 = B * r i + A * D := by
    unfold r
    rw [mul_pow, mul_pow, ← (hs i).2]
    linear_combination (s i)^3 * (hpts (f i)).2.2.2
  let E := (s 0 * y (f 0))^3 - r 0
  have hE : B * E = A * D := by
    unfold E
    rw [Nat.mul_sub, mid]
    omega
  have e0 : 0 < E := Nat.pos_of_ne_zero fun e => by
    rw [e, mul_zero] at hE
    exact (Nat.mul_pos hA hD).ne' hE.symm
  have eD : E < D := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le B)
    rw [hE]
    exact Nat.mul_lt_mul_of_pos_right hAB hD
  have middle (i : Fin 3) : (s i * y (f i))^3 = r i + E := by
    apply Nat.mul_left_cancel hB
    rw [mid, mul_add, hE]
  have inj : Function.Injective r := by
    intro i j eq
    apply hf
    apply hsep
    apply Nat.mul_left_cancel hD
    calc
      _ = r i * (d (f i) * d (f j)) := by
        unfold r
        rw [← (hs i).2]
        ring
      _ = r j * (d (f i) * d (f j)) := by rw [eq]
      _ = _ := by
        unfold r
        rw [← (hs j).2]
        ring
  let t : Fin 3 → ℕ := ![0, E, D]
  have it : Function.Injective t := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [t] at eq ⊢ <;> omega
  apply assemble rigid r t inj it
  intro i j
  have hi := Nat.mul_pos (hs i).1 (hpts (f i)).1
  have ri : 0 < r i := pow_pos hi _
  fin_cases j
  · exact ⟨_, hi, Nat.add_zero _⟩
  · refine ⟨s i * y (f i), ?_, (middle i).symm⟩
    have hm := middle i
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hm
    norm_num at hm
    omega
  · refine ⟨s i * z (f i), ?_, (endpt i).symm⟩
    have hm := endpt i
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hm
    norm_num at hm
    omega

end OMA.R_MagicSquares_exists_semi_magic_square_cubes_R3
