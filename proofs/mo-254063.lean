import OMAStatements.S_mo_254063
import Mathlib

open Filter Topology OMA.S_mo_254063

namespace OMA_Helpers

lemma normSq_nonneg (k : Mode) : 0 ≤ normSq k :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

lemma normSq_single (j : Fin 4) (z : ℤ) : normSq (Pi.single j z) = (z : ℝ) ^ 2 := by
  unfold normSq
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma braid_single (Θ : Matrix (Fin 4) (Fin 4) ℝ) (k : Mode) (j : Fin 4) (z : ℤ) :
    braid Θ k (Pi.single j z) = z * (2 * Real.pi * ∑ i, (k i : ℝ) * Θ i j) := by
  unfold braid
  have h : ∀ i, ∑ l, (k i : ℝ) * Θ i l * ((Pi.single j z : Mode) l : ℝ)
      = (k i : ℝ) * Θ i j * z := by
    intro i
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  simp_rw [h]
  rw [← Finset.sum_mul]
  ring

/-- Logarithmic-type divergence on the lattice. -/
lemma not_summable_lattice (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ¬ Summable (fun k : Mode => c / (2 * normSq k + C)) := by
  intro h
  let φ : (Σ n : ℕ, Fin (n + 1)) → Mode := fun x => ![(x.1 : ℤ), ((x.2 : ℕ) : ℤ), 0, 0]
  have hφ : Function.Injective φ := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    simp [φ] at h0 h1
    subst h0
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    exact Fin.ext h1
  have h2 := (h.comp_injective hφ).sigma
  have h3 : Summable (fun n : ℕ => (c / (4 + C)) * (1 / ((n + 1 : ℕ) : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h2
    rw [tsum_fintype]
    have h4 : ∀ i : Fin (n + 1), c / ((4 + C) * ((n : ℝ) + 1) ^ 2) ≤
        ((fun k : Mode => c / (2 * normSq k + C)) ∘ φ) ⟨n, i⟩ := by
      intro i
      have hi : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp i.2
      have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have e : normSq (φ ⟨n, i⟩) = (n : ℝ) ^ 2 + ((i : ℕ) : ℝ) ^ 2 := by
        simp [normSq, φ, Fin.sum_univ_four]
      simp only [Function.comp]
      rw [e]
      apply div_le_div_of_nonneg_left hc.le (by positivity)
      have : ((i : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
      nlinarith [mul_nonneg hC.le hn, mul_nonneg hC.le (sq_nonneg (n : ℝ))]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => h4 i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have h5 := (summable_mul_left_iff (by positivity : c / (4 + C) ≠ 0)).mp h3
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).mp h5)

lemma trig (a b : ℝ) :
    (1 - Real.cos b) ^ 2 / 8 ≤ (1 - Real.cos a) ^ 2 + (1 - Real.cos (a + b)) ^ 2 := by
  have h1 : 1 - Real.cos b ≤ 2 * (1 - Real.cos a) + 2 * (1 - Real.cos (a + b)) := by
    have hb : Real.cos b = Real.cos (a + b) * Real.cos a + Real.sin (a + b) * Real.sin a := by
      rw [← Real.cos_sub]; congr 1; ring
    rw [hb]
    nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq (a + b),
      sq_nonneg (Real.sin a + Real.sin (a + b)), sq_nonneg (Real.cos a + Real.cos (a + b) - 2)]
  have h0 := Real.cos_le_one b
  nlinarith [sq_nonneg ((1 - Real.cos a) - (1 - Real.cos (a + b)))]

lemma not_summable_main (m : ℝ) (hm : 0 < m) (v : Fin 4 → ℝ) (i : Fin 4)
    (hv : ¬ ∃ z : ℤ, v i = z) :
    ¬ Summable (fun k : Mode =>
      (1 - Real.cos (2 * Real.pi * ∑ l, (k l : ℝ) * v l)) ^ 2 / (normSq k + m ^ 2)) := by
  intro h
  set f := (fun k : Mode =>
      (1 - Real.cos (2 * Real.pi * ∑ l, (k l : ℝ) * v l)) ^ 2 / (normSq k + m ^ 2)) with hf
  have h' : Summable (fun k : Mode => f (k + Pi.single i 1)) :=
    h.comp_injective (add_left_injective (Pi.single i 1 : Mode))
  have hb : Real.cos (2 * Real.pi * v i) ≠ 1 := by
    intro hc
    obtain ⟨z, hz⟩ := (Real.cos_eq_one_iff _).mp hc
    refine hv ⟨z, ?_⟩
    have := Real.pi_pos
    have h2 : 2 * Real.pi * (v i - z) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  have hpos : 0 < (1 - Real.cos (2 * Real.pi * v i)) ^ 2 / 8 := by
    have : 1 - Real.cos (2 * Real.pi * v i) ≠ 0 := fun h => hb (by linarith)
    positivity
  refine not_summable_lattice _ (2 + m ^ 2) hpos (by positivity)
    (Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (h.add h'))
  · have := normSq_nonneg k
    positivity
  · have hk := normSq_nonneg k
    have hk' := normSq_nonneg (k + Pi.single i 1)
    have hle : normSq (k + Pi.single i 1) ≤ 2 * normSq k + 2 := by
      have e1 : normSq (k + Pi.single i 1) ≤ 2 * normSq k + 2 * normSq (Pi.single i 1) := by
        unfold normSq
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun l _ => ?_
        simp only [Pi.add_apply]
        push_cast
        nlinarith [sq_nonneg ((k l : ℝ) - ((Pi.single i 1 : Mode) l : ℝ))]
      rw [normSq_single] at e1
      simpa using e1
    have ha : 2 * Real.pi * ∑ l, ((k + Pi.single i 1 : Mode) l : ℝ) * v l
        = 2 * Real.pi * ∑ l, (k l : ℝ) * v l + 2 * Real.pi * v i := by
      have : ∑ l, ((Pi.single i 1 : Mode) l : ℝ) * v l = v i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb
          simp [hb]
        · simp
      simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
      rw [this]; ring
    simp only [hf]
    rw [ha]
    have ht := trig (2 * Real.pi * ∑ l, (k l : ℝ) * v l) (2 * Real.pi * v i)
    have hm2 : 0 < m ^ 2 := by positivity
    refine (div_le_div_of_nonneg_right ht (by positivity)).trans ?_
    rw [add_div]
    refine add_le_add ?_ ?_
    · exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    · exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

lemma summable_term (Θ : Matrix (Fin 4) (Fin 4) ℝ) (m : ℝ) (hm : 0 < m) (w : Mode → ℝ)
    (h0 : ∀ k, 0 ≤ w k) (hw : Summable w) (p : Mode) :
    Summable (fun k => w k * ((2 + Real.cos (braid Θ k p)) / (normSq k + m ^ 2))) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hw.mul_right (3 / m ^ 2))
  · have := normSq_nonneg k
    have h1 := Real.neg_one_le_cos (braid Θ k p)
    exact mul_nonneg (h0 k) (div_nonneg (by linarith) (by positivity))
  · have := normSq_nonneg k
    have h1 := Real.cos_le_one (braid Θ k p)
    refine mul_le_mul_of_nonneg_left ?_ (h0 k)
    exact div_le_div₀ (by norm_num) (by linarith) (by positivity) (by linarith)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_254063.main := by
  intro Θ _ m g hm hg w hw
  constructor
  · rintro ⟨δm, δZ, H⟩ i j
    by_contra hz
    obtain ⟨Γ0, H0⟩ := H (Pi.single j 0)
    obtain ⟨Γ1, H1⟩ := H (Pi.single j 1)
    obtain ⟨Γ2, H2⟩ := H (Pi.single j 2)
    set f := (fun k : Mode =>
      (1 - Real.cos (2 * Real.pi * ∑ l, (k l : ℝ) * Θ l j)) ^ 2 / (normSq k + m ^ 2)) with hf
    have hf0 : ∀ k, 0 ≤ f k := fun k => by
      have := normSq_nonneg k
      simp only [hf]
      positivity
    have key : ∀ n, HasSum (fun k => w n k * f k)
        (3 / 2 * (∑' k, w n k * ((2 + Real.cos (braid Θ k (Pi.single j 0))) / (normSq k + m ^ 2)))
        - 2 * (∑' k, w n k * ((2 + Real.cos (braid Θ k (Pi.single j 1))) / (normSq k + m ^ 2)))
        + 1 / 2 * (∑' k, w n k *
          ((2 + Real.cos (braid Θ k (Pi.single j 2))) / (normSq k + m ^ 2)))) := by
      intro n
      have s := fun p => (summable_term Θ m hm (w n) (hw.nonneg n) (hw.summable n) p).hasSum
      have t := (((s (Pi.single j 0)).mul_left (3 / 2)).sub
        ((s (Pi.single j 1)).mul_left 2)).add ((s (Pi.single j 2)).mul_left (1 / 2))
      have e : (fun k => w n k * f k) = fun k =>
          3 / 2 * (w n k * ((2 + Real.cos (braid Θ k (Pi.single j 0))) / (normSq k + m ^ 2)))
          - 2 * (w n k * ((2 + Real.cos (braid Θ k (Pi.single j 1))) / (normSq k + m ^ 2)))
          + 1 / 2 * (w n k *
            ((2 + Real.cos (braid Θ k (Pi.single j 2))) / (normSq k + m ^ 2))) := by
        funext k
        simp only [hf, braid_single]
        push_cast
        rw [zero_mul, one_mul, Real.cos_zero, Real.cos_two_mul]
        ring
      rw [e]
      exact t
    have lim := ((H0.const_mul (3 / 2)).sub (H1.const_mul 2)).add (H2.const_mul (1 / 2))
    have lim2 : Tendsto (fun n => g * ∑' k, w n k * f k) atTop
        (𝓝 (3 / 2 * Γ0 - 2 * Γ1 + 1 / 2 * Γ2)) := by
      refine lim.congr fun n => ?_
      rw [(key n).tsum_eq]
      simp only [normSq_single, selfEnergy]
      push_cast
      ring
    refine not_summable_main m hm (fun l => Θ l j) i hz ?_
    refine summable_of_sum_le (c := (3 / 2 * Γ0 - 2 * Γ1 + 1 / 2 * Γ2) / g) hf0 fun u => ?_
    rw [le_div_iff₀ hg, mul_comm]
    have l3 : Tendsto (fun n => g * ∑ k ∈ u, w n k * f k) atTop (𝓝 (g * ∑ k ∈ u, f k)) := by
      refine Tendsto.const_mul g (tendsto_finset_sum _ fun k _ => ?_)
      simpa using (hw.tendsto_one k).mul_const (f k)
    refine le_of_tendsto_of_tendsto' l3 lim2 fun n => ?_
    refine mul_le_mul_of_nonneg_left ?_ hg.le
    exact (key n).summable.sum_le_tsum u fun k _ => mul_nonneg (hw.nonneg n k) (hf0 k)
  · intro hz
    choose z hz using hz
    refine ⟨fun n => - selfEnergy Θ m g w n 0, fun _ => 0, fun p => ⟨normSq p + m ^ 2, ?_⟩⟩
    have hc : ∀ k q, Real.cos (braid Θ k q) = 1 := by
      intro k q
      rw [Real.cos_eq_one_iff]
      refine ⟨∑ i, ∑ j, k i * z i j * q j, ?_⟩
      unfold braid
      simp only [hz]
      push_cast
      ring
    have e : ∀ n, selfEnergy Θ m g w n p = selfEnergy Θ m g w n 0 := by
      intro n
      simp only [selfEnergy, hc]
    simp [e]
