import OMAReductions.R_Erdos357_erdos_357_variants_monotone_parts_i_R3

-- Credit: @longvvy

/-!
# Proof of `Erdos357.erdos_357.variants.monotone.parts.i.R3.H1`

Finite Fourier fourth-moment orthogonality identity under the no-wrap condition `0 ≤ p i` and
`2 * p i < q`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R3.H1 := by
  intro L q hq p hp
  let e : ℕ → ℤ → ℂ := fun r k =>
    Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (q : ℂ))
  have hnorm4 (z : ℂ) :
      ((‖z‖ : ℂ) ^ 4) = (z * z) * (starRingEnd ℂ z * starRingEnd ℂ z) := by
    have h2 : ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    calc
      ((‖z‖ : ℂ) ^ 4) = ((‖z‖ : ℂ) ^ 2) ^ 2 := by ring
      _ = (z * starRingEnd ℂ z) ^ 2 := by rw [h2]
      _ = (z * z) * (starRingEnd ℂ z * starRingEnd ℂ z) := by ring
  have hconj (r : ℕ) (k : ℤ) : starRingEnd ℂ (e r k) = e r (-k) := by
    simp only [e, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_natCast, map_intCast, Int.cast_neg]
    ring
  have hmul (r : ℕ) (a b : ℤ) : e r a * e r b = e r (a + b) := by
    simp only [e, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexpand (r : ℕ) :
      ((‖∑ i : Fin L, e r (p i)‖ : ℂ) ^ 4) =
        ∑ i : Fin L, ∑ j : Fin L, ∑ u : Fin L, ∑ v : Fin L,
          e r (p i + p j - p u - p v) := by
    rw [hnorm4]
    have hS : starRingEnd ℂ (∑ i : Fin L, e r (p i)) = ∑ i : Fin L, e r (-p i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => hconj r (p i)
    rw [hS]
    calc
      (∑ i : Fin L, e r (p i)) * (∑ j : Fin L, e r (p j)) *
          ((∑ u : Fin L, e r (-p u)) * (∑ v : Fin L, e r (-p v)))
          = ∑ i : Fin L, e r (p i) * (∑ j : Fin L, e r (p j)) *
              ((∑ u : Fin L, e r (-p u)) * (∑ v : Fin L, e r (-p v))) := by
        rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ i : Fin L, ∑ j : Fin L, e r (p i) * e r (p j) *
            ((∑ u : Fin L, e r (-p u)) * (∑ v : Fin L, e r (-p v))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i : Fin L, ∑ j : Fin L, ∑ u : Fin L, ∑ v : Fin L,
            (e r (p i) * e r (p j)) * (e r (-p u) * e r (-p v)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ i : Fin L, ∑ j : Fin L, ∑ u : Fin L, ∑ v : Fin L,
            e r (p i + p j - p u - p v) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [hmul, hmul, hmul]
        congr 1
        ring
  have horth (d : ℤ) (hlo : -(q : ℤ) < d) (hhi : d < (q : ℤ)) :
      (∑ r ∈ Finset.range q, e r d) = if d = 0 then (q : ℂ) else 0 := by
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (q : ℂ))
    have hpow (r : ℕ) : e r d = ζ ^ r := by
      simp only [e, ζ, ← Complex.exp_nat_mul]
      congr 1
      ring
    simp_rw [hpow]
    by_cases hd0 : d = 0
    · subst hd0
      have hζ1 : ζ = 1 := by simp [ζ]
      simp [hζ1]
    · rw [if_neg hd0]
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
      have hζq : ζ ^ q = 1 := by
        rw [← Complex.exp_nat_mul]
        have harg : (q : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (q : ℂ)) =
            (d : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hq0]
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I d
      have hζ1 : ζ ≠ 1 := by
        intro h1
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
        have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hmul_eq : (2 * Real.pi * Complex.I : ℂ) * (d : ℂ) =
            (2 * Real.pi * Complex.I : ℂ) * ((n : ℂ) * (q : ℂ)) := by
          have hn' := congrArg (fun x : ℂ => x * (q : ℂ)) hn
          simp only [div_mul_cancel₀ _ hq0] at hn'
          calc
            (2 * Real.pi * Complex.I : ℂ) * (d : ℂ) =
                (n : ℂ) * (2 * Real.pi * Complex.I) * (q : ℂ) := hn'
            _ = (2 * Real.pi * Complex.I : ℂ) * ((n : ℂ) * (q : ℂ)) := by ring
        have hd_eq_c : (d : ℂ) = ((n * (q : ℤ) : ℤ) : ℂ) := by
          have := mul_left_cancel₀ h2piI hmul_eq
          simpa using this
        have hd_eq : d = n * (q : ℤ) := Int.cast_injective hd_eq_c
        have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
        rcases lt_trichotomy n 0 with hnneg | rfl | hnpos
        · nlinarith
        · simp at hd_eq
          exact hd0 hd_eq
        · nlinarith
      rw [geom_sum_eq hζ1, hζq, sub_self, zero_div]
  apply Complex.ofReal_injective
  push_cast
  change (∑ r ∈ Finset.range q, ((‖∑ i : Fin L, e r (p i)‖ : ℂ) ^ 4)) =
    (q : ℂ) * ∑ i : Fin L, ∑ j : Fin L, ∑ u : Fin L, ∑ v : Fin L,
      ((if p i + p j = p u + p v then (1 : ℝ) else 0 : ℝ) : ℂ)
  simp_rw [hexpand]
  have hswap :
      (∑ r ∈ Finset.range q, ∑ i : Fin L, ∑ j : Fin L, ∑ u : Fin L, ∑ v : Fin L,
          e r (p i + p j - p u - p v)) =
        ∑ i : Fin L, ∑ j : Fin L, ∑ u : Fin L, ∑ v : Fin L,
          ∑ r ∈ Finset.range q, e r (p i + p j - p u - p v) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
  rw [hswap]
  have hinner (i j u v : Fin L) :
      (∑ r ∈ Finset.range q, e r (p i + p j - p u - p v)) =
        (q : ℂ) * ((if p i + p j = p u + p v then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    have hlo : -(q : ℤ) < p i + p j - p u - p v := by
      have := hp i; have := hp j; have := hp u; have := hp v; omega
    have hhi : p i + p j - p u - p v < (q : ℤ) := by
      have := hp i; have := hp j; have := hp u; have := hp v; omega
    rw [horth (p i + p j - p u - p v) hlo hhi]
    by_cases heq : p i + p j = p u + p v
    · have hd0 : p i + p j - p u - p v = 0 := by omega
      rw [if_pos hd0, if_pos heq]
      simp
    · have hd0 : p i + p j - p u - p v ≠ 0 := by omega
      rw [if_neg hd0, if_neg heq]
      simp
  simp_rw [hinner, ← Finset.mul_sum]
