import OMAStatements.S_mo_61901
import Mathlib

open scoped RealInnerProductSpace
open OMA.S_mo_61901

namespace OMA_Helpers

theorem ident {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) -
      ((1 / (n : ℝ)) * (∑ i : Fin n, A i i) ^ 2 +
        (1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, (A i j - A j i) ^ 2)) =
    (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      (A i j + A j i - if i = j then (2 / (n : ℝ)) * (∑ m : Fin n, A m m) else 0) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  set t := ∑ m : Fin n, A m m with ht
  set r := (2 / (n : ℝ)) * t with hr
  have h1 : ∀ i j : Fin n, (A i j + A j i - if i = j then r else 0) ^ 2 =
      2 * (A i j) ^ 2 + 2 * (A j i) ^ 2 - (A i j - A j i) ^ 2 +
        (if i = j then (-4 * r * A i i + r ^ 2) else 0) := by
    intro i j
    split_ifs with h
    · subst h; ring
    · ring
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (A j i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 :=
    Finset.sum_comm
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, h2]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ht, hr]
  field_simp
  ring

theorem le_max {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ) (j : Fin n) : L j ≤ torusMaxSide hn L := by
  unfold torusMaxSide
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem ex_max {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ) : ∃ j, L j = torusMaxSide hn L := by
  unfold torusMaxSide
  have h := Finset.max'_mem (Finset.univ.image L)
    (Finset.image_nonempty.mpr ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
  exact ⟨j, by convert hj⟩

theorem diam_sq {n : ℕ} (L : Fin n → ℝ) : (torusDiam L) ^ 2 = (∑ j, L j ^ 2) / 4 := by
  unfold torusDiam
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  ring

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_61901.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn A
    have h := ident hn A
    have h0 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      (A i j + A j i - if i = j then (2 / (n : ℝ)) * (∑ m : Fin n, A m m) else 0) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨by linarith, fun he => ?_, fun he => ?_⟩
    · have hz : ∑ i : Fin n, ∑ j : Fin n,
        (A i j + A j i - if i = j then (2 / (n : ℝ)) * (∑ m : Fin n, A m m) else 0) ^ 2 = 0 := by
        linarith
      intro i j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hz i (Finset.mem_univ _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => sq_nonneg _)).mp h1 j (Finset.mem_univ _)
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
    · simp only [he, sub_self] at h
      simp at h
      simp only [one_div] at h ⊢
      linarith
  · intro n hn κ lam N Ed Es En Er hN hd hs h1 h2 h3 h4
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (0 : ℝ) < n := by linarith
    constructor
    · have h5 : (n : ℝ) * ((1 / (n : ℝ)) * Es) = Es := by field_simp
      have h6 : (n : ℝ) * (lam * N) ≥ Es + n / 2 * Ed + n * ((n - 1) * κ * N) := by
        have := mul_le_mul_of_nonneg_left (show (1 / (n : ℝ)) * Es + (1 / 2 : ℝ) * Ed +
          ((n : ℝ) - 1) * κ * N ≤ lam * N by linarith) hp.le
        linarith
      have h7 : 0 ≤ ((n : ℝ) / 2 - 1) * Ed := mul_nonneg (by linarith) hd
      have h8 : ((n : ℝ) - 1) * N * (n * κ) ≤ ((n : ℝ) - 1) * N * lam := by linarith
      exact le_of_mul_le_mul_left h8 (mul_pos (by linarith) hN)
    · intro h0
      subst h0
      refine le_of_mul_le_mul_right ?_ hN
      linarith
  · intro n hn L hL
    obtain ⟨m, hm⟩ := ex_max hn L
    have hle := le_max hn L
    have hpi := Real.pi_pos
    have hsum1 : (L m) ^ 2 ≤ ∑ j, L j ^ 2 :=
      Finset.single_le_sum (f := fun j => L j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
    have hsum2 : ∑ j, L j ^ 2 ≤ n * (L m) ^ 2 := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun j => L j ^ 2) ((L m) ^ 2)
        (fun j _ => pow_le_pow_left₀ (hL j).le (hm ▸ hle j) 2)
      simpa using this
    have hm0 : 0 < (L m) ^ 2 := pow_pos (hL m) 2
    have hS : 0 < ∑ j, L j ^ 2 := lt_of_lt_of_le hm0 hsum1
    rw [diam_sq]
    unfold torusFirstEig torusEig
    rw [← hm]
    refine ⟨fun k hk => ?_, ⟨Pi.single m 1, ?_, ?_⟩, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun j => (k j : ℝ) ^ 2 / (L j) ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j))
      have h1 : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ (k j) ^ 2 :=
          Int.add_one_le_iff.mpr (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj)))
        exact_mod_cast this
      rw [inv_eq_one_div]
      exact div_le_div₀ (by positivity) h1 (pow_pos (hL j) 2)
        (pow_le_pow_left₀ (hL j).le (hm ▸ hle j) 2)
    · intro h
      have := congrFun h m
      simp at this
    · rw [Finset.sum_eq_single m]
      · simp [div_eq_mul_inv]
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    · rw [div_le_div_iff₀ (by positivity) hm0]
      nlinarith [mul_le_mul_of_nonneg_left hsum1 (sq_nonneg Real.pi)]
    · rw [div_le_div_iff₀ hm0 (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hsum2 (sq_nonneg Real.pi)]
  · intro n hn c hc
    obtain ⟨m, hm⟩ := ex_max hn (fun _ => c)
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [diam_sq]
    unfold torusFirstEig
    rw [← hm]
    simp
    field_simp
  · intro n hn ε h0 h1 L
    have hm : torusMaxSide (by omega : 0 < n) L = 1 := by
      apply le_antisymm
      · obtain ⟨m, hm⟩ := ex_max (by omega : 0 < n) L
        rw [← hm]
        simp only [L]
        split_ifs <;> linarith
      · simpa [L] using le_max (by omega : 0 < n) L ⟨0, by omega⟩
    constructor
    · unfold torusFirstEig
      rw [hm]; simp
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [Fin.prod_univ_succ]
      simp [L]
  · intro C₀ C₁ C₂ _ _ _ _ _ _ _ _ _ d₀ d₁ hd Δ₀ Δ₁
    have hdd : ∀ f, d₁ (d₀ f) = 0 := fun f => by
      simpa using LinearMap.congr_fun hd f
    have hq : ∀ ω : C₁, ⟪Δ₁ ω, ω⟫ = ‖LinearMap.adjoint d₀ ω‖ ^ 2 + ‖d₁ ω‖ ^ 2 := by
      intro ω
      simp only [Δ₁, LinearMap.add_apply, LinearMap.comp_apply, inner_add_left]
      rw [LinearMap.adjoint_inner_left, ← LinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    refine ⟨hq, fun ω => ⟨fun h => ?_, fun h => ?_⟩, fun f g => ?_, ?_⟩
    · have := hq ω
      rw [h, inner_zero_left] at this
      constructor
      · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
          (by nlinarith [sq_nonneg ‖LinearMap.adjoint d₀ ω‖, sq_nonneg ‖d₁ ω‖]))
      · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
          (by nlinarith [sq_nonneg ‖LinearMap.adjoint d₀ ω‖, sq_nonneg ‖d₁ ω‖]))
    · simp [Δ₁, h.1, h.2]
    · rw [LinearMap.adjoint_inner_right, hdd, inner_zero_left]
    · rintro lam hl ⟨f, hf, he⟩
      have he' : LinearMap.adjoint d₀ (d₀ f) = lam • f := he
      refine ⟨d₀ f, fun h => ?_, ?_, hdd f⟩
      · rw [h, map_zero] at he'
        exact (smul_ne_zero hl.ne' hf) he'.symm
      · simp [Δ₁, he', hdd]
