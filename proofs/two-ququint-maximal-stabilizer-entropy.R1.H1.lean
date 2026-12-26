import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1
import Mathlib

-- Step two-ququint-maximal-stabilizer-entropy.R1.H1: sparse states (2 ≤ |supp ψ| ≤ 5)
-- Credit: @longvvy

/-!
Proof of `two-ququint-maximal-stabilizer-entropy.R1.H1`.

For any normalized state `ψ : (ZMod 5)² → ℂ` with support size at most `5`, let
`p x = ‖ψ x‖²`, `S = ∑ x, p x²`, `c u = ∑ x, p (x + u) * p x`, and
`a u v = ‖∑ x, conj(ψ (x + u)) * ω^(v · x) * ψ x‖²`.

1. By character orthogonality on `(ZMod 5)²`, Parseval gives
   `∑ v, a u v = 25 * c u` for every `u`.
2. In particular, `a 0 0 = 1`, `∑ v ≠ 0, a 0 v = 25 * S - 1`, and
   `∑ u ≠ 0, c u = 1 - S`.
3. By Cauchy-Schwarz on the support of size at most `5`, `S ≥ 1 / 5`.
4. Applying Cauchy-Schwarz to `a 0 v` (`v ≠ 0`), to `a u v` (`v ∈ F²`), and
   to `c u` (`u ≠ 0`) gives
   `24 * 25 * purity ψ ≥ 24 + (25 * S - 1)² + 25 * (1 - S)² ≥ 56 > 24 * 25 * (49 / 625)`
   for all `S ≥ 1 / 5`.
-/

namespace OMA.TwoQuquintR1H1

open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators

private lemma omega_pow_five : ω ^ 5 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 5) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma omega_ne_one : ω ≠ 1 := by
  intro h
  unfold ω at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hq : (1 / 5 : ℂ) = (n : ℂ) := by
    apply mul_right_cancel₀ h2piI
    calc (1 / 5 : ℂ) * (2 * Real.pi * Complex.I)
        = 2 * Real.pi * Complex.I / 5 := by ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
  have h5 : (5 : ℂ) * (n : ℂ) = 1 := by
    rw [← hq]; norm_num
  have h5z : (5 : ℤ) * n = 1 := by exact_mod_cast h5
  omega

private lemma omega_norm : ‖ω‖ = 1 := by
  unfold ω
  have h : 2 * (Real.pi : ℂ) * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma omega_pow_mod (n : ℕ) : ω ^ (n % 5) = ω ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 5]
  rw [pow_add, pow_mul, omega_pow_five, one_pow, one_mul]

private lemma omega_pow_val_add (a b : ZMod 5) : ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
  rw [← pow_add, ZMod.val_add, omega_pow_mod]

private lemma omega_pow_val_neg (a : ZMod 5) : star (ω ^ a.val) = ω ^ (-a).val := by
  have h1 : ω ^ a.val * star (ω ^ a.val) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, omega_norm]
    norm_num
  have h2 : ω ^ (-a).val * ω ^ a.val = 1 := by
    rw [← omega_pow_val_add, neg_add_cancel, ZMod.val_zero, pow_zero]
  calc star (ω ^ a.val)
      = 1 * star (ω ^ a.val) := (one_mul _).symm
    _ = (ω ^ (-a).val * ω ^ a.val) * star (ω ^ a.val) := by rw [h2]
    _ = ω ^ (-a).val * (ω ^ a.val * star (ω ^ a.val)) := by ring
    _ = ω ^ (-a).val := by rw [h1, mul_one]

private lemma sum_omega_zmod5_one : (∑ s : ZMod 5, ω ^ s.val) = 0 := by
  have hbij : (∑ s : ZMod 5, ω ^ s.val) = ∑ i ∈ Finset.range 5, ω ^ i := by
    refine Finset.sum_bij (fun s _ => s.val) ?_ ?_ ?_ ?_
    · intro s _
      exact Finset.mem_range.mpr s.val_lt
    · intro s₁ _ s₂ _ h
      exact ZMod.val_injective 5 h
    · intro i hi
      refine ⟨(i : ZMod 5), Finset.mem_univ _, ?_⟩
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)
    · intro _ _
      rfl
  rw [hbij]
  have hmul : (∑ i ∈ Finset.range 5, ω ^ i) * (ω - 1) = 0 := by
    rw [geom_sum_mul, omega_pow_five, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr omega_ne_one)

private lemma sum_omega_zmod5 (c : ZMod 5) :
    (∑ t : ZMod 5, ω ^ (c * t).val) = if c = 0 then 5 else 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_cases hc : c = 0
  · simp [hc, ZMod.val_zero]
  · rw [if_neg hc]
    have hre : (∑ t : ZMod 5, ω ^ (c * t).val) = ∑ s : ZMod 5, ω ^ s.val :=
      Fintype.sum_equiv (Equiv.mulLeft₀ c hc) (fun t => ω ^ (c * t).val)
        (fun s => ω ^ s.val) (fun _ => rfl)
    rw [hre, sum_omega_zmod5_one]

private lemma sum_omega_dot (z : F2) :
    (∑ v : F2, ω ^ (dot v z).val) = if z = 0 then 25 else 0 := by
  let e : ZMod 5 × ZMod 5 ≃ F2 :=
    { toFun := fun p i => if i = 0 then p.1 else p.2
      invFun := fun v => (v 0, v 1)
      left_inv := fun p => by simp
      right_inv := fun v => by funext i; fin_cases i <;> rfl }
  have hre : (∑ v : F2, ω ^ (dot v z).val) =
      ∑ p : ZMod 5 × ZMod 5, ω ^ (dot (e p) z).val :=
    (Fintype.sum_equiv e (fun p => ω ^ (dot (e p) z).val)
      (fun v => ω ^ (dot v z).val) (fun _ => rfl)).symm
  rw [hre]
  have hterm : ∀ p : ZMod 5 × ZMod 5,
      ω ^ (dot (e p) z).val = ω ^ (z 0 * p.1).val * ω ^ (z 1 * p.2).val := by
    intro p
    have hd : dot (e p) z = z 0 * p.1 + z 1 * p.2 := by
      simp [dot, e, Fin.sum_univ_two]
      ring
    rw [hd, omega_pow_val_add]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, sum_omega_zmod5 (z 0), sum_omega_zmod5 (z 1)]
  by_cases h0 : z 0 = 0 <;> by_cases h1 : z 1 = 0
  · have hz : z = 0 := by
      funext i; fin_cases i
      · exact h0
      · exact h1
    simp [hz]
    norm_num
  · have hz : z ≠ 0 := fun h => h1 (by simp [h])
    simp [h0, h1, hz]
  · have hz : z ≠ 0 := fun h => h0 (by simp [h])
    simp [h0, h1, hz]
  · have hz : z ≠ 0 := fun h => h0 (by simp [h])
    simp [h0, h1, hz]

private lemma star_omega_mul_omega (v x y : F2) :
    star (ω ^ (dot v y).val) * ω ^ (dot v x).val = ω ^ (dot v (x - y)).val := by
  rw [omega_pow_val_neg, ← omega_pow_val_add]
  congr 2
  simp [dot, Fin.sum_univ_two]
  ring

private lemma parseval (ψ : F2 → ℂ) (u : F2) :
    (∑ v : F2, ‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2) =
      25 * ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 := by
  have hc :
      (∑ v : F2, ((‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2 : ℝ) : ℂ)) =
        ((25 * ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
      intro z
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm_symm : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      intro z
      rw [mul_comm, hnorm]
    simp_rw [hnorm]
    have hexpand : ∀ v : F2,
        (∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x) *
            star (∑ y : F2, star (ψ (y + u)) * ω ^ (dot v y).val * ψ y) =
          ∑ x : F2, ∑ y : F2,
            (star (ψ (x + u)) * ψ x * ψ (y + u) * star (ψ y)) *
              ω ^ (dot v (x - y)).val := by
      intro v
      rw [star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hst : star (star (ψ (y + u)) * ω ^ (dot v y).val * ψ y) =
          star (ψ y) * star (ω ^ (dot v y).val) * ψ (y + u) := by
        simp [star_mul, mul_assoc]
      rw [hst, ← star_omega_mul_omega v x y]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hswap :
        (∑ x : F2, ∑ v : F2, ∑ y : F2,
            (star (ψ (x + u)) * ψ x * ψ (y + u) * star (ψ y)) *
              ω ^ (dot v (x - y)).val) =
          ∑ x : F2, ∑ y : F2,
            (star (ψ (x + u)) * ψ x * ψ (y + u) * star (ψ y)) *
              ∑ v : F2, ω ^ (dot v (x - y)).val := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
    rw [hswap]
    simp_rw [sum_omega_dot, sub_eq_zero]
    have hcollapse : ∀ x : F2,
        (∑ y : F2,
            (star (ψ (x + u)) * ψ x * ψ (y + u) * star (ψ y)) *
              (if x = y then (25 : ℂ) else 0)) =
          25 * (((‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ)) := by
      intro x
      have hsum_ite :
          (∑ y : F2,
              (star (ψ (x + u)) * ψ x * ψ (y + u) * star (ψ y)) *
                (if x = y then (25 : ℂ) else 0)) =
            (star (ψ (x + u)) * ψ x * ψ (x + u) * star (ψ x)) * 25 := by
        refine (Finset.sum_eq_single x ?_ ?_).trans ?_
        · intro y _ hy
          simp [Ne.symm hy]
        · intro h
          exact absurd (Finset.mem_univ x) h
        · simp
      rw [hsum_ite]
      calc (star (ψ (x + u)) * ψ x * ψ (x + u) * star (ψ x)) * 25
          = 25 * ((star (ψ (x + u)) * ψ (x + u)) * (star (ψ x) * ψ x)) := by ring
        _ = 25 * (((‖ψ (x + u)‖ ^ 2 : ℝ) : ℂ) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ)) := by
            rw [hnorm_symm, hnorm_symm]
        _ = 25 * (((‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ)) := by push_cast; ring
    simp_rw [hcollapse]
    rw [← Finset.mul_sum]
    push_cast
    rfl
  exact_mod_cast hc

private lemma a_zero_zero (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    ‖∑ x : F2, star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x‖ ^ 2 = 1 := by
  have hd : ∀ x : F2, dot 0 x = 0 := fun x => by simp [dot]
  have hsum : (∑ x : F2, star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x) = 1 := by
    have hterm : ∀ x : F2,
        star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [add_zero, hd x, ZMod.val_zero, pow_zero, mul_one, mul_comm,
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm]
    exact_mod_cast hψ
  rw [hsum]
  norm_num

private lemma sum_corr (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    (∑ u : F2, ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) = 1 := by
  rw [Finset.sum_comm]
  have hinner : ∀ x : F2, (∑ u : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) = ‖ψ x‖ ^ 2 := by
    intro x
    rw [← Finset.sum_mul]
    have hshift : (∑ u : F2, ‖ψ (x + u)‖ ^ 2) = ∑ y : F2, ‖ψ y‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.addLeft x) (fun u => ‖ψ (x + u)‖ ^ 2)
        (fun y => ‖ψ y‖ ^ 2) (fun _ => rfl)
    rw [hshift, show (∑ y : F2, ‖ψ y‖ ^ 2) = 1 from hψ, one_mul]
  simp_rw [hinner]
  exact hψ

private lemma cs_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
        2 * (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i j : α, (f i - f j) ^ 2 = f i ^ 2 + f j ^ 2 - 2 * (f i * f j) := fun _ _ => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private lemma main : OMA.R_two_ququint_maximal_stabilizer_entropy_R1.H1 := by
  classical
  intro ψ hψ _ hsupp_le
  let p : F2 → ℝ := fun x => ‖ψ x‖ ^ 2
  let S : ℝ := ∑ x : F2, p x ^ 2
  let c : F2 → ℝ := fun u => ∑ x : F2, p (x + u) * p x
  let a : F2 → F2 → ℝ := fun u v =>
    ‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2
  have hc0 : c 0 = S := by
    simp [c, S, sq]
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun x _ => sq_nonneg (p x)
  have hS_lb : 1 ≤ 5 * S := by
    let supp : Finset F2 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
    have hsum_p : (∑ x ∈ supp, p x) = 1 := by
      have heq : (∑ x ∈ supp, p x) = ∑ x : F2, p x := by
        refine Finset.sum_subset (Finset.subset_univ supp) ?_
        intro x _ hx
        have hzero : ψ x = 0 := by
          simpa [supp] using hx
        simp [p, hzero]
      rw [heq]
      exact hψ
    have hsum_p2 : (∑ x ∈ supp, p x ^ 2) ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ supp)
        (fun x _ _ => sq_nonneg (p x))
    have hcs : (∑ x ∈ supp, p x) ^ 2 ≤ (supp.card : ℝ) * ∑ x ∈ supp, p x ^ 2 :=
      cs_sum_sq supp p
    have hcard_le : (supp.card : ℝ) ≤ 5 := by exact_mod_cast hsupp_le
    rw [hsum_p] at hcs
    nlinarith
  have hcard_univ : (Finset.univ : Finset F2).card = 25 := by
    simp [F2]
  have hcard_erase : (Finset.univ.erase (0 : F2)).card = 24 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F2)), hcard_univ]
  have ha00 : a 0 0 = 1 := a_zero_zero ψ hψ
  have ha_sum : ∀ u : F2, (∑ v : F2, a u v) = 25 * c u := fun u => parseval ψ u
  have ha0_erase : (∑ v ∈ Finset.univ.erase (0 : F2), a 0 v) = 25 * S - 1 := by
    have h := Finset.add_sum_erase Finset.univ (a 0) (Finset.mem_univ (0 : F2))
    rw [ha00, ha_sum 0, hc0] at h
    linarith
  have hc_erase : (∑ u ∈ Finset.univ.erase (0 : F2), c u) = 1 - S := by
    have h := Finset.add_sum_erase Finset.univ c (Finset.mem_univ (0 : F2))
    rw [hc0, show (∑ u : F2, c u) = 1 from sum_corr ψ hψ] at h
    linarith
  have hcs_u0 : (25 * S - 1) ^ 2 ≤ 24 * ∑ v ∈ Finset.univ.erase (0 : F2), a 0 v ^ 2 := by
    have h := cs_sum_sq (Finset.univ.erase (0 : F2)) (a 0)
    rw [ha0_erase, hcard_erase] at h
    exact_mod_cast h
  have hcs_u : ∀ u : F2, 25 * c u ^ 2 ≤ ∑ v : F2, a u v ^ 2 := by
    intro u
    have h := cs_sum_sq Finset.univ (a u)
    rw [ha_sum u, hcard_univ] at h
    push_cast at h
    linarith
  have hcs_c : (1 - S) ^ 2 ≤ 24 * ∑ u ∈ Finset.univ.erase (0 : F2), c u ^ 2 := by
    have h := cs_sum_sq (Finset.univ.erase (0 : F2)) c
    rw [hc_erase, hcard_erase] at h
    exact_mod_cast h
  have hsum_u_ne :
      25 * ∑ u ∈ Finset.univ.erase (0 : F2), c u ^ 2 ≤
        ∑ u ∈ Finset.univ.erase (0 : F2), ∑ v : F2, a u v ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => hcs_u u
  have hsplit_u0 :
      (∑ v : F2, a 0 v ^ 2) = 1 + ∑ v ∈ Finset.univ.erase (0 : F2), a 0 v ^ 2 := by
    have h := Finset.add_sum_erase Finset.univ (fun v => a 0 v ^ 2) (Finset.mem_univ (0 : F2))
    rw [ha00, one_pow] at h
    exact h.symm
  have hsplit_u :
      (∑ u : F2, ∑ v : F2, a u v ^ 2) =
        (∑ v : F2, a 0 v ^ 2) + ∑ u ∈ Finset.univ.erase (0 : F2), ∑ v : F2, a u v ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun u => ∑ v : F2, a u v ^ 2)
      (Finset.mem_univ (0 : F2))).symm
  have hpurity : purity ψ = (1 / 25 : ℝ) * ∑ u : F2, ∑ v : F2, a u v ^ 2 := by
    unfold purity
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp [a]
    ring
  rw [hpurity]
  nlinarith

end OMA.TwoQuquintR1H1

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1.H1 :=
  OMA.TwoQuquintR1H1.main
