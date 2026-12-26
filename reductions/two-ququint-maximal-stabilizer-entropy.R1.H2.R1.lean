import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1

-- Credit: @justinehler
-- Substantive reduction of two-ququint-maximal-stabilizer-entropy.R1.H2:
-- 1. Proves the 2D discrete Fourier Parseval identity on F2 = (ZMod 5)^2 and the
--    exact participation-ratio bound (13 * P2(psi)^2 - 2 * P2(psi) + 1) / 12 <= purity psi,
--    completely discharging all states with P2(psi) >= 37/325 (including every state with
--    support size 6, 7, or 8).
-- 2. Proves unitarity of the 2D quantum Fourier transform qft and Clifford invariance
--    purity (qft psi) = purity psi, discharging all states with P2(qft psi) >= 37/325.
-- 3. Proves the bipartite partial-trace Schmidt purity identity
--    sum_{u0,v0} |W((u0,0),(v0,0))|^2 = sum_{u1,v1} |W((0,u1),(0,v1))|^2 = 5 * subPurity psi
--    and the disjoint-slice Cauchy-Schwarz lower bound
--    (1 + (5*R - 1)^2 / 12 + (26 - 10*R)^2 / 576) / 25 <= purity psi,
--    completely discharging both strongly entangled states (R <= 32/125) and weakly entangled
--    states (R >= 13/25).
-- 4. Splits the remaining tightly constrained intermediate core (9 <= |supp psi| <= 15,
--    P2(psi) < 37/325, P2(qft psi) < 37/325, 32/125 < subPurity psi < 13/25) into
--    H1 (9 <= |supp psi| <= 11) and H2 (12 <= |supp psi| <= 15).

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1

open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators

private def pair (a b : ZMod 5) : F2 := fun i => if i = 0 then a else b

private noncomputable def P2 (ψ : F2 → ℂ) : ℝ := ∑ x : F2, (‖ψ x‖ ^ 2) ^ 2

private noncomputable def qft (ψ : F2 → ℂ) : F2 → ℂ :=
  fun k => (1 / 5 : ℂ) * ∑ x : F2, ψ x * ω ^ (dot k x).val

private noncomputable def subPurity (ψ : F2 → ℂ) : ℝ :=
  ∑ a : ZMod 5, ∑ a' : ZMod 5,
    ‖∑ b : ZMod 5, star (ψ (pair a' b)) * ψ (pair a b)‖ ^ 2

private lemma pair_zero : pair 0 0 = (0 : F2) := by
  funext i; fin_cases i <;> rfl

private lemma pair_add (a b c d : ZMod 5) :
    pair a b + pair c d = pair (a + c) (b + d) := by
  funext i; fin_cases i <;> rfl

private lemma pair_eta (x : F2) : pair (x 0) (x 1) = x := by
  funext i; fin_cases i <;> rfl

private lemma pair_inj {a b c d : ZMod 5} (h : pair a b = pair c d) : a = c ∧ b = d :=
  ⟨congrFun h 0, congrFun h 1⟩

private def f2Equiv : F2 ≃ ZMod 5 × ZMod 5 where
  toFun v := (v 0, v 1)
  invFun p := pair p.1 p.2
  left_inv v := pair_eta v
  right_inv p := by cases p; rfl

private lemma norm_omega : ‖ω‖ = 1 := by
  unfold ω
  have h : 2 * (Real.pi : ℂ) * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma omega_pow_five : ω ^ 5 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 5) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma omega_ne_one : ω ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  unfold ω at him
  have h1 : 2 * (Real.pi : ℂ) * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_mul_I] at him
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, add_zero,
    zero_add, Complex.one_im] at him
  have hpos : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

private lemma omega_pow_mod (n : ℕ) : ω ^ (n % 5) = ω ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 5]
  rw [pow_add, pow_mul, omega_pow_five, one_pow, one_mul]

private lemma omega_pow_add (a b : ZMod 5) : ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
  rw [ZMod.val_add, omega_pow_mod, pow_add]

private lemma star_omega_pow (a : ZMod 5) : star (ω ^ a.val) = ω ^ (-a).val := by
  have hstar_mul : star ω * ω = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_omega]
    norm_num
  have h1 : star (ω ^ a.val) * ω ^ a.val = 1 := by
    rw [star_pow, ← mul_pow, hstar_mul, one_pow]
  have h2 : ω ^ a.val * ω ^ (-a).val = 1 := by
    rw [← omega_pow_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  calc star (ω ^ a.val)
      = star (ω ^ a.val) * (ω ^ a.val * ω ^ (-a).val) := by rw [h2, mul_one]
    _ = (star (ω ^ a.val) * ω ^ a.val) * ω ^ (-a).val := by ring
    _ = ω ^ (-a).val := by rw [h1, one_mul]

private lemma sum_omega_zmod (a : ZMod 5) :
    (∑ c : ZMod 5, ω ^ (c * a).val) = if a = 0 then (5 : ℂ) else 0 := by
  have hgeom : (1 : ℂ) + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0 := by
    have hfac : (ω - 1) * (1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4) = 0 := by
      linear_combination omega_pow_five
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr omega_ne_one)
  by_cases ha : a = 0
  · subst ha; simp
  · simp only [ha, ↓reduceIte]
    have hbij : (∑ c : ZMod 5, ω ^ (c * a).val) = ∑ d : ZMod 5, ω ^ d.val := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact Fintype.sum_equiv (Equiv.mulRight₀ a ha)
        (fun c => ω ^ (c * a).val) (fun d => ω ^ d.val) fun _ => rfl
    rw [hbij]
    change (∑ d : Fin 5, ω ^ d.val) = 0
    rw [Fin.sum_univ_five]
    change ω ^ (0 : ℕ) + ω ^ (1 : ℕ) + ω ^ (2 : ℕ) + ω ^ (3 : ℕ) + ω ^ (4 : ℕ) = 0
    simp only [pow_zero, pow_one]
    exact hgeom

private lemma sum_omega_F2 (z : F2) :
    (∑ v : F2, ω ^ (dot v z).val) = if z = 0 then (25 : ℂ) else 0 := by
  have hsplit :
      (∑ v : F2, ω ^ (dot v z).val) =
        (∑ a : ZMod 5, ω ^ (a * z 0).val) * (∑ b : ZMod 5, ω ^ (b * z 1).val) := by
    rw [Fintype.sum_equiv f2Equiv
      (fun v => ω ^ (dot v z).val)
      (fun p : ZMod 5 × ZMod 5 => ω ^ (p.1 * z 0).val * ω ^ (p.2 * z 1).val)]
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    · intro v
      simp only [f2Equiv, Equiv.coe_fn_mk, dot, Fin.sum_univ_two, omega_pow_add]
  rw [hsplit, sum_omega_zmod, sum_omega_zmod]
  by_cases hz : z = 0
  · subst hz; norm_num
  · simp only [hz, ↓reduceIte]
    have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hz
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · simp [h0]
    · simp [h1]

private lemma dot_sub (v x y : F2) : dot v x + (-dot v y) = dot v (x - y) := by
  simp only [dot, Fin.sum_univ_two, Pi.sub_apply]
  ring

private lemma parseval_zmod (h : ZMod 5 → ℂ) :
    (∑ v : ZMod 5, ‖∑ a : ZMod 5, h a * ω ^ (v * a).val‖ ^ 2) = 5 * ∑ a : ZMod 5, ‖h a‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hnorm : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * star w := fun w => by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  simp_rw [hnorm]
  calc (∑ v : ZMod 5, (∑ a : ZMod 5, h a * ω ^ (v * a).val) *
          star (∑ b : ZMod 5, h b * ω ^ (v * b).val))
      = ∑ v : ZMod 5, ∑ a : ZMod 5, ∑ b : ZMod 5,
          h a * star (h b) * ω ^ (v * (a - b)).val := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [star_mul]
        have hsub : v * a + -(v * b) = v * (a - b) := by ring
        calc h a * ω ^ (v * a).val * (star (ω ^ (v * b).val) * star (h b))
            = h a * star (h b) * (ω ^ (v * a).val * ω ^ (-(v * b)).val) := by
              rw [star_omega_pow]; ring
          _ = h a * star (h b) * ω ^ (v * (a - b)).val := by
              rw [← omega_pow_add, hsub]
    _ = ∑ a : ZMod 5, ∑ b : ZMod 5, h a * star (h b) * (∑ v : ZMod 5, ω ^ (v * (a - b)).val) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ a : ZMod 5, ∑ b : ZMod 5, h a * star (h b) * (if a - b = 0 then (5 : ℂ) else 0) := by
        simp_rw [sum_omega_zmod]
    _ = 5 * ∑ a : ZMod 5, h a * star (h a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp [mul_comm]
        · intro b _ hne
          have hsub : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
          simp [hsub]
        · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma parseval_F2 (g : F2 → ℂ) :
    (∑ v : F2, ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2) = 25 * ∑ x : F2, ‖g x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hnorm : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * star w := fun w => by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  simp_rw [hnorm]
  calc (∑ v : F2, (∑ x : F2, g x * ω ^ (dot v x).val) *
          star (∑ y : F2, g y * ω ^ (dot v y).val))
      = ∑ v : F2, ∑ x : F2, ∑ y : F2,
          g x * star (g y) * ω ^ (dot v (x - y)).val := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [star_mul]
        calc g x * ω ^ (dot v x).val * (star (ω ^ (dot v y).val) * star (g y))
            = g x * star (g y) * (ω ^ (dot v x).val * ω ^ (-dot v y).val) := by
              rw [star_omega_pow]; ring
          _ = g x * star (g y) * ω ^ (dot v (x - y)).val := by
              rw [← omega_pow_add, dot_sub]
    _ = ∑ x : F2, ∑ y : F2, g x * star (g y) * (∑ v : F2, ω ^ (dot v (x - y)).val) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ x : F2, ∑ y : F2, g x * star (g y) * (if x - y = 0 then (25 : ℂ) else 0) := by
        simp_rw [sum_omega_F2]
    _ = 25 * ∑ x : F2, g x * star (g x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · simp [mul_comm]
        · intro y _ hne
          have hsub : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
          simp [hsub]
        · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma card_F2 : Fintype.card F2 = 25 := by
  simp [F2]

private lemma card_univ_erase_zero : (Finset.univ.erase (0 : F2)).card = 24 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F2)), Finset.card_univ, card_F2]

private noncomputable def W (ψ : F2 → ℂ) (u v : F2) : ℂ :=
  ∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x

private lemma W_zero_zero (ψ : F2 → ℂ) (hψ : IsNormalized ψ) : ‖W ψ 0 0‖ = 1 := by
  have hsum : W ψ 0 0 = 1 := by
    have hterm : ∀ x : F2,
        star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      have hd : dot 0 x = 0 := by simp [dot]
      rw [add_zero, hd, ZMod.val_zero, pow_zero, mul_one, mul_comm,
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [W]
    simp_rw [hterm]
    exact_mod_cast hψ
  rw [hsum, norm_one]

private lemma parseval_W (ψ : F2 → ℂ) (u : F2) :
    (∑ v : F2, ‖W ψ u v‖ ^ 2) = 25 * ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 := by
  have hrew : ∀ v : F2,
      W ψ u v = ∑ x : F2, (star (ψ (x + u)) * ψ x) * ω ^ (dot v x).val := by
    intro v
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  simp_rw [hrew]
  rw [parseval_F2]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [norm_mul, norm_star]
  ring

private lemma sum_W_sq_total (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    (∑ u : F2, ∑ v : F2, ‖W ψ u v‖ ^ 2) = 25 := by
  simp_rw [parseval_W]
  rw [← Finset.mul_sum]
  have hq_sum : (∑ u : F2, ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) = 1 := by
    calc ∑ u : F2, ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
        = ∑ x : F2, ∑ u : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 := Finset.sum_comm
      _ = ∑ x : F2, (∑ u : F2, ‖ψ (x + u)‖ ^ 2) * ‖ψ x‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
      _ = ∑ x : F2, 1 * ‖ψ x‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 1
          rw [← hψ]
          exact Fintype.sum_equiv (Equiv.addLeft x)
            (fun u => ‖ψ (x + u)‖ ^ 2) (fun y => ‖ψ y‖ ^ 2) fun _ => rfl
      _ = 1 := by simp_rw [one_mul]; exact hψ
  rw [hq_sum, mul_one]

/-- Theorem 1: Sharp 2D Parseval participation-ratio bound on stabilizer purity. -/
private lemma purity_ge_of_P2 (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    (13 * P2 ψ ^ 2 - 2 * P2 ψ + 1) / 12 ≤ purity ψ := by
  let p : F2 → ℝ := fun x => ‖ψ x‖ ^ 2
  let q : F2 → ℝ := fun u => ∑ x : F2, p (x + u) * p x
  have hq0 : q 0 = P2 ψ := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [p, add_zero]
    ring
  have hq_sum : ∑ u : F2, q u = 1 := by
    have htot := sum_W_sq_total ψ hψ
    simp_rw [parseval_W] at htot
    rw [← Finset.mul_sum] at htot
    linarith
  have hq_erase : ∑ u ∈ Finset.univ.erase (0 : F2), q u = 1 - P2 ψ := by
    have h := Finset.add_sum_erase Finset.univ q (Finset.mem_univ (0 : F2))
    linarith
  have hW00 := W_zero_zero ψ hψ
  have hu0_lb : 1 + (25 * P2 ψ - 1) ^ 2 / 24 ≤ ∑ v : F2, ‖W ψ 0 v‖ ^ 4 := by
    have hsum2_erase :
        ∑ v ∈ Finset.univ.erase (0 : F2), ‖W ψ 0 v‖ ^ 2 = 25 * P2 ψ - 1 := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun v => ‖W ψ 0 v‖ ^ 2) (Finset.mem_univ (0 : F2))
      rw [parseval_W, hW00, one_pow] at hsplit
      have : (∑ x : F2, ‖ψ (x + 0)‖ ^ 2 * ‖ψ x‖ ^ 2) = P2 ψ := hq0
      linarith
    have hcs :
        (∑ v ∈ Finset.univ.erase (0 : F2), ‖W ψ 0 v‖ ^ 2) ^ 2 ≤
          ((Finset.univ.erase (0 : F2)).card : ℝ) *
            ∑ v ∈ Finset.univ.erase (0 : F2), (‖W ψ 0 v‖ ^ 2) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [hsum2_erase, card_univ_erase_zero] at hcs
    have hpow4 : ∀ v : F2, (‖W ψ 0 v‖ ^ 2) ^ 2 = ‖W ψ 0 v‖ ^ 4 := fun v => by ring
    simp_rw [hpow4] at hcs
    have hsplit4 := Finset.add_sum_erase Finset.univ
      (fun v => ‖W ψ 0 v‖ ^ 4) (Finset.mem_univ (0 : F2))
    rw [hW00, one_pow] at hsplit4
    have h24 : ((24 : ℕ) : ℝ) = 24 := by norm_num
    rw [h24] at hcs
    linarith
  have hu_ne_lb : 25 * (1 - P2 ψ) ^ 2 / 24 ≤
      ∑ u ∈ Finset.univ.erase (0 : F2), ∑ v : F2, ‖W ψ u v‖ ^ 4 := by
    have hper_u : ∀ u : F2, 25 * q u ^ 2 ≤ ∑ v : F2, ‖W ψ u v‖ ^ 4 := by
      intro u
      have hcs : (∑ v : F2, ‖W ψ u v‖ ^ 2) ^ 2 ≤
          ((Finset.univ : Finset F2).card : ℝ) * ∑ v : F2, (‖W ψ u v‖ ^ 2) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      rw [parseval_W, Finset.card_univ, card_F2] at hcs
      have hpow4 : ∀ v : F2, (‖W ψ u v‖ ^ 2) ^ 2 = ‖W ψ u v‖ ^ 4 := fun v => by ring
      simp_rw [hpow4] at hcs
      have h25 : ((25 : ℕ) : ℝ) = 25 := by norm_num
      rw [h25] at hcs
      nlinarith
    have hsum_q2 : 25 * ∑ u ∈ Finset.univ.erase (0 : F2), q u ^ 2 ≤
        ∑ u ∈ Finset.univ.erase (0 : F2), ∑ v : F2, ‖W ψ u v‖ ^ 4 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun u _ => hper_u u
    have hcs_q : (∑ u ∈ Finset.univ.erase (0 : F2), q u) ^ 2 ≤
        ((Finset.univ.erase (0 : F2)).card : ℝ) *
          ∑ u ∈ Finset.univ.erase (0 : F2), q u ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [hq_erase, card_univ_erase_zero] at hcs_q
    have h24 : ((24 : ℕ) : ℝ) = 24 := by norm_num
    rw [h24] at hcs_q
    linarith
  have hpurity_eq :
      purity ψ = (1 / 25 : ℝ) *
        ((∑ v : F2, ‖W ψ 0 v‖ ^ 4) +
          ∑ u ∈ Finset.univ.erase (0 : F2), ∑ v : F2, ‖W ψ u v‖ ^ 4) := by
    unfold purity
    congr 1
    exact (Finset.add_sum_erase Finset.univ
      (fun u => ∑ v : F2, ‖W ψ u v‖ ^ 4) (Finset.mem_univ (0 : F2))).symm
  rw [hpurity_eq]
  have halg : (13 * P2 ψ ^ 2 - 2 * P2 ψ + 1) / 12 =
      (1 / 25 : ℝ) * (1 + (25 * P2 ψ - 1) ^ 2 / 24 + 25 * (1 - P2 ψ) ^ 2 / 24) := by ring
  linarith

private lemma purity_of_P2_ge (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hP2 : (37 / 325 : ℝ) ≤ P2 ψ) : (49 / 625 : ℝ) ≤ purity ψ := by
  have hlb := purity_ge_of_P2 ψ hψ
  have halg : (13 * P2 ψ ^ 2 - 2 * P2 ψ + 1) / 12 - 49 / 625 =
      ((P2 ψ - 37 / 325) * (13 * P2 ψ - 13 / 25)) / 12 := by ring
  have hnn : 0 ≤ (P2 ψ - 37 / 325) * (13 * P2 ψ - 13 / 25) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

private lemma P2_ge_inv_card (ψ : F2 → ℂ) (hψ : IsNormalized ψ) (m : ℕ) (hm : 0 < m)
    (hcard : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ m) :
    (1 / (m : ℝ)) ≤ P2 ψ := by
  classical
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hsumS : ∑ x ∈ S, ‖ψ x‖ ^ 2 = 1 := by
    rw [← hψ]
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
    have h0 : ψ x = 0 := by
      by_contra hne
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
    simp [h0]
  have hcs : (∑ x ∈ S, ‖ψ x‖ ^ 2) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (‖ψ x‖ ^ 2) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hle : ∑ x ∈ S, (‖ψ x‖ ^ 2) ^ 2 ≤ P2 ψ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
  have hcardR : (S.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hP2_nn : 0 ≤ P2 ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hsumS, one_pow] at hcs
  have hmul : (1 : ℝ) ≤ P2 ψ * (m : ℝ) := by nlinarith
  exact (div_le_iff₀ hm_pos).mpr hmul

/-- Theorem 2a: Unitarity of the 2D quantum Fourier transform. -/
private lemma isNormalized_qft (ψ : F2 → ℂ) (hψ : IsNormalized ψ) : IsNormalized (qft ψ) := by
  unfold IsNormalized qft
  have hterm : ∀ k : F2,
      ‖(1 / 5 : ℂ) * ∑ x : F2, ψ x * ω ^ (dot k x).val‖ ^ 2 =
        (1 / 25 : ℝ) * ‖∑ x : F2, ψ x * ω ^ (dot k x).val‖ ^ 2 := by
    intro k
    rw [norm_mul, mul_pow]
    have h15 : ‖(1 / 5 : ℂ)‖ ^ 2 = (1 / 25 : ℝ) := by norm_num
    rw [h15]
  simp_rw [hterm, ← Finset.mul_sum, parseval_F2]
  unfold IsNormalized at hψ
  rw [hψ]
  norm_num

/-- Theorem 2b: Invariance of stabilizer purity under the 2D quantum Fourier transform. -/
private lemma purity_qft (ψ : F2 → ℂ) : purity (qft ψ) = purity ψ := by
  have hW_qft : ∀ u v : F2,
      W (qft ψ) u v = ω ^ (-(dot u v)).val * W ψ v (-u) := by
    intro u v
    unfold W qft
    have hcoeff : ∀ k : F2,
        star ((1 / 5 : ℂ) * ∑ x : F2, ψ x * ω ^ (dot (k + u) x).val) *
          ω ^ (dot v k).val * ((1 / 5 : ℂ) * ∑ y : F2, ψ y * ω ^ (dot k y).val) =
        (1 / 25 : ℂ) * ∑ x : F2, ∑ y : F2,
          star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val := by
      intro k
      have hstar15 : star (1 / 5 : ℂ) = (1 / 5 : ℂ) := by norm_num
      rw [star_mul, hstar15, star_sum]
      calc (∑ x : F2, star (ψ x * ω ^ (dot (k + u) x).val)) * (1 / 5 : ℂ) *
            ω ^ (dot v k).val * ((1 / 5 : ℂ) * ∑ y : F2, ψ y * ω ^ (dot k y).val)
          = (1 / 25 : ℂ) * (((∑ x : F2, star (ψ x * ω ^ (dot (k + u) x).val)) * ω ^ (dot v k).val) *
              (∑ y : F2, ψ y * ω ^ (dot k y).val)) := by ring
        _ = (1 / 25 : ℂ) * ((∑ x : F2, star (ψ x * ω ^ (dot (k + u) x).val) * ω ^ (dot v k).val) *
              (∑ y : F2, ψ y * ω ^ (dot k y).val)) := by rw [Finset.sum_mul]
        _ = (1 / 25 : ℂ) * ∑ x : F2, ∑ y : F2,
              star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val := by
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [star_mul]
            have hexp : -(dot (k + u) x) + dot v k + dot k y =
                -(dot u x) + dot k (y - x + v) := by
              simp only [dot, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply]
              ring
            calc star (ω ^ (dot (k + u) x).val) * star (ψ x) * ω ^ (dot v k).val *
                  (ψ y * ω ^ (dot k y).val)
                = star (ψ x) * ψ y *
                    (ω ^ (-(dot (k + u) x)).val * ω ^ (dot v k).val * ω ^ (dot k y).val) := by
                  rw [star_omega_pow]; ring
              _ = star (ψ x) * ψ y * ω ^ (-(dot (k + u) x) + dot v k + dot k y).val := by
                  rw [← omega_pow_add, ← omega_pow_add]
              _ = star (ψ x) * ψ y * ω ^ (-(dot u x) + dot k (y - x + v)).val := by
                  rw [hexp]
              _ = star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val := by
                  rw [omega_pow_add]; ring
    simp_rw [hcoeff]
    rw [← Finset.mul_sum]
    have hswap :
        (∑ k : F2, ∑ x : F2, ∑ y : F2,
            star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val) =
          ∑ y : F2, ∑ x : F2,
            star (ψ x) * ψ y * ω ^ (-(dot u x)).val * (∑ k : F2, ω ^ (dot k (y - x + v)).val) := by
      rw [Finset.sum_comm]
      calc (∑ x : F2, ∑ k : F2, ∑ y : F2,
              star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val)
          = ∑ x : F2, ∑ y : F2, ∑ k : F2,
              star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ y : F2, ∑ x : F2, ∑ k : F2,
              star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val :=
            Finset.sum_comm
        _ = ∑ y : F2, ∑ x : F2,
              star (ψ x) * ψ y * ω ^ (-(dot u x)).val *
                (∑ k : F2, ω ^ (dot k (y - x + v)).val) := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
    rw [hswap]
    simp_rw [sum_omega_F2]
    have hcollapse :
        (∑ y : F2, ∑ x : F2,
            star (ψ x) * ψ y * ω ^ (-(dot u x)).val *
              (if y - x + v = 0 then (25 : ℂ) else 0)) =
          25 * (ω ^ (-(dot u v)).val * ∑ y : F2, star (ψ (y + v)) * ω ^ (dot (-u) y).val * ψ y) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (y + v)]
      · have hzero : y - (y + v) + v = 0 := by abel
        simp only [hzero, ↓reduceIte]
        have hexp : -(dot u (y + v)) = -(dot u v) + dot (-u) y := by
          simp only [dot, Fin.sum_univ_two, Pi.add_apply, Pi.neg_apply]
          ring
        rw [hexp, omega_pow_add]
        ring
      · intro x _ hne
        have hnz : y - x + v ≠ 0 := by
          intro h0
          apply hne
          calc x = x + (y - x + v) := by rw [h0, add_zero]
            _ = y + v := by abel
        simp [hnz]
      · intro hy; exact absurd (Finset.mem_univ (y + v)) hy
    rw [hcollapse]
    ring
  unfold purity
  congr 1
  have hnorm_eq : ∀ u v : F2, ‖W (qft ψ) u v‖ ^ 4 = ‖W ψ v (-u)‖ ^ 4 := by
    intro u v
    rw [hW_qft u v, norm_mul, norm_pow, norm_omega, one_pow, one_mul]
  change (∑ u : F2, ∑ v : F2, ‖W (qft ψ) u v‖ ^ 4) = ∑ u : F2, ∑ v : F2, ‖W ψ u v‖ ^ 4
  simp_rw [hnorm_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact Fintype.sum_equiv (Equiv.neg F2) (fun u => ‖W ψ v (-u)‖ ^ 4) (fun u => ‖W ψ v u‖ ^ 4)
    fun _ => rfl

/-- Theorem 3a: First-ququint Pauli slice equals `5 * subPurity ψ`. -/
private lemma sum_W_slice1 (ψ : F2 → ℂ) :
    (∑ u0 : ZMod 5, ∑ v0 : ZMod 5, ‖W ψ (pair u0 0) (pair v0 0)‖ ^ 2) = 5 * subPurity ψ := by
  have hinner : ∀ u0 : ZMod 5,
      (∑ v0 : ZMod 5, ‖W ψ (pair u0 0) (pair v0 0)‖ ^ 2) =
        5 * ∑ a : ZMod 5, ‖∑ b : ZMod 5, star (ψ (pair (a + u0) b)) * ψ (pair a b)‖ ^ 2 := by
    intro u0
    have hrew : ∀ v0 : ZMod 5,
        W ψ (pair u0 0) (pair v0 0) =
          ∑ a : ZMod 5, (∑ b : ZMod 5, star (ψ (pair (a + u0) b)) * ψ (pair a b)) *
            ω ^ (v0 * a).val := by
      intro v0
      unfold W
      rw [Fintype.sum_equiv f2Equiv
        (fun x => star (ψ (x + pair u0 0)) * ω ^ (dot (pair v0 0) x).val * ψ x)
        (fun p : ZMod 5 × ZMod 5 =>
          star (ψ (pair (p.1 + u0) p.2)) * ω ^ (v0 * p.1).val * ψ (pair p.1 p.2))]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      · intro x
        have hx : pair (x 0) (x 1) = x := pair_eta x
        have hadd : x + pair u0 0 = pair (x 0 + u0) (x 1) := by
          conv_lhs => rw [← hx]
          rw [pair_add, add_zero]
        have hdot : dot (pair v0 0) x = v0 * x 0 := by
          simp [dot, pair]
        simp only [f2Equiv, Equiv.coe_fn_mk, hadd, hdot, hx]
    simp_rw [hrew]
    exact parseval_zmod _
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Fintype.sum_equiv (Equiv.addLeft a)
    (fun u0 => ‖∑ b : ZMod 5, star (ψ (pair (a + u0) b)) * ψ (pair a b)‖ ^ 2)
    (fun a' => ‖∑ b : ZMod 5, star (ψ (pair a' b)) * ψ (pair a b)‖ ^ 2)
    fun _ => rfl

/-- Theorem 3b: Second-ququint Pauli slice also equals `5 * subPurity ψ` (Schmidt symmetry). -/
private lemma sum_W_slice2 (ψ : F2 → ℂ) :
    (∑ u1 : ZMod 5, ∑ v1 : ZMod 5, ‖W ψ (pair 0 u1) (pair 0 v1)‖ ^ 2) = 5 * subPurity ψ := by
  have hinner : ∀ u1 : ZMod 5,
      (∑ v1 : ZMod 5, ‖W ψ (pair 0 u1) (pair 0 v1)‖ ^ 2) =
        5 * ∑ b : ZMod 5, ‖∑ a : ZMod 5, star (ψ (pair a (b + u1))) * ψ (pair a b)‖ ^ 2 := by
    intro u1
    have hrew : ∀ v1 : ZMod 5,
        W ψ (pair 0 u1) (pair 0 v1) =
          ∑ b : ZMod 5, (∑ a : ZMod 5, star (ψ (pair a (b + u1))) * ψ (pair a b)) *
            ω ^ (v1 * b).val := by
      intro v1
      unfold W
      rw [Fintype.sum_equiv f2Equiv
        (fun x => star (ψ (x + pair 0 u1)) * ω ^ (dot (pair 0 v1) x).val * ψ x)
        (fun p : ZMod 5 × ZMod 5 =>
          star (ψ (pair p.1 (p.2 + u1))) * ω ^ (v1 * p.2).val * ψ (pair p.1 p.2))]
      · rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
      · intro x
        have hx : pair (x 0) (x 1) = x := pair_eta x
        have hadd : x + pair 0 u1 = pair (x 0) (x 1 + u1) := by
          conv_lhs => rw [← hx]
          rw [pair_add, add_zero]
        have hdot : dot (pair 0 v1) x = v1 * x 1 := by
          simp [dot, Fin.sum_univ_two, pair]
        simp only [f2Equiv, Equiv.coe_fn_mk, hadd, hdot, hx]
    simp_rw [hrew]
    exact parseval_zmod _
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  congr 1
  have hreindex :
      (∑ u1 : ZMod 5, ∑ b : ZMod 5,
          ‖∑ a : ZMod 5, star (ψ (pair a (b + u1))) * ψ (pair a b)‖ ^ 2) =
        ∑ b : ZMod 5, ∑ b' : ZMod 5,
          ‖∑ a : ZMod 5, star (ψ (pair a b')) * ψ (pair a b)‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact Fintype.sum_equiv (Equiv.addLeft b)
      (fun u1 => ‖∑ a : ZMod 5, star (ψ (pair a (b + u1))) * ψ (pair a b)‖ ^ 2)
      (fun b' => ‖∑ a : ZMod 5, star (ψ (pair a b')) * ψ (pair a b)‖ ^ 2)
      fun _ => rfl
  rw [hreindex]
  apply Complex.ofReal_injective
  have hnorm : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * star w := fun w => by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold subPurity
  push_cast
  simp_rw [hnorm]
  have hexpL :
      (∑ b : ZMod 5, ∑ b' : ZMod 5,
          (∑ a : ZMod 5, star (ψ (pair a b')) * ψ (pair a b)) *
            star (∑ a' : ZMod 5, star (ψ (pair a' b')) * ψ (pair a' b))) =
        ∑ b : ZMod 5, ∑ b' : ZMod 5, ∑ a : ZMod 5, ∑ a' : ZMod 5,
          star (ψ (pair a b')) * ψ (pair a b) * ψ (pair a' b') * star (ψ (pair a' b)) := by
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [star_mul, star_star]
    ring
  have hexpR :
      (∑ a : ZMod 5, ∑ a' : ZMod 5,
          (∑ b : ZMod 5, star (ψ (pair a' b)) * ψ (pair a b)) *
            star (∑ b' : ZMod 5, star (ψ (pair a' b')) * ψ (pair a b'))) =
        ∑ a : ZMod 5, ∑ a' : ZMod 5, ∑ b : ZMod 5, ∑ b' : ZMod 5,
          star (ψ (pair a b')) * ψ (pair a b) * ψ (pair a' b') * star (ψ (pair a' b)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [star_mul, star_star]
    ring
  rw [hexpL, hexpR]
  calc (∑ b : ZMod 5, ∑ b' : ZMod 5, ∑ a : ZMod 5, ∑ a' : ZMod 5,
          star (ψ (pair a b')) * ψ (pair a b) * ψ (pair a' b') * star (ψ (pair a' b)))
      = ∑ b : ZMod 5, ∑ a : ZMod 5, ∑ b' : ZMod 5, ∑ a' : ZMod 5,
          star (ψ (pair a b')) * ψ (pair a b) * ψ (pair a' b') * star (ψ (pair a' b)) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a : ZMod 5, ∑ b : ZMod 5, ∑ b' : ZMod 5, ∑ a' : ZMod 5,
          star (ψ (pair a b')) * ψ (pair a b) * ψ (pair a' b') * star (ψ (pair a' b)) :=
        Finset.sum_comm
    _ = ∑ a : ZMod 5, ∑ b : ZMod 5, ∑ a' : ZMod 5, ∑ b' : ZMod 5,
          star (ψ (pair a b')) * ψ (pair a b) * ψ (pair a' b') * star (ψ (pair a' b)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a : ZMod 5, ∑ a' : ZMod 5, ∑ b : ZMod 5, ∑ b' : ZMod 5,
          star (ψ (pair a b')) * ψ (pair a b) * ψ (pair a' b') * star (ψ (pair a' b)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm

private def emb1 : ZMod 5 × ZMod 5 ↪ F2 × F2 where
  toFun p := (pair p.1 0, pair p.2 0)
  inj' p q h := by
    have h1 := (pair_inj (congrArg Prod.fst h)).1
    have h2 := (pair_inj (congrArg Prod.snd h)).1
    ext <;> assumption

private def emb2 : ZMod 5 × ZMod 5 ↪ F2 × F2 where
  toFun p := (pair 0 p.1, pair 0 p.2)
  inj' p q h := by
    have h1 := (pair_inj (congrArg Prod.fst h)).2
    have h2 := (pair_inj (congrArg Prod.snd h)).2
    ext <;> assumption

private lemma emb1_apply (p : ZMod 5 × ZMod 5) : emb1 p = (pair p.1 0, pair p.2 0) := rfl

private lemma emb2_apply (p : ZMod 5 × ZMod 5) : emb2 p = (pair 0 p.1, pair 0 p.2) := rfl

/-- Theorem 3c: Bipartite entanglement purity lower bound on stabilizer purity. -/
private lemma purity_ge_of_subPurity (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    (1 / 25 : ℝ) * (1 + (5 * subPurity ψ - 1) ^ 2 / 12 +
      (26 - 10 * subPurity ψ) ^ 2 / 576) ≤ purity ψ := by
  let E0 : Finset (ZMod 5 × ZMod 5) := Finset.univ.erase (0, 0)
  let S0 : Finset (F2 × F2) := {(0, 0)}
  let S1 : Finset (F2 × F2) := E0.map emb1
  let S2 : Finset (F2 × F2) := E0.map emb2
  let S12 : Finset (F2 × F2) := S0 ∪ S1 ∪ S2
  let Srest : Finset (F2 × F2) := Finset.univ \ S12
  have hE0_card : E0.card = 24 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    decide
  have hS1_card : S1.card = 24 := by rw [Finset.card_map, hE0_card]
  have hS2_card : S2.card = 24 := by rw [Finset.card_map, hE0_card]
  have h0_not_S1 : (0, 0) ∉ S1 := by
    simp only [S1, E0, Finset.mem_map, Finset.mem_erase, emb1_apply]
    rintro ⟨⟨a, b⟩, ⟨hne, _⟩, h⟩
    apply hne
    have h1 : a = 0 := by have := congrFun (congrArg Prod.fst h) 0; simpa [pair] using this
    have h2 : b = 0 := by have := congrFun (congrArg Prod.snd h) 0; simpa [pair] using this
    ext <;> assumption
  have h0_not_S2 : (0, 0) ∉ S2 := by
    simp only [S2, E0, Finset.mem_map, Finset.mem_erase, emb2_apply]
    rintro ⟨⟨a, b⟩, ⟨hne, _⟩, h⟩
    apply hne
    have h1 : a = 0 := by have := congrFun (congrArg Prod.fst h) 1; simpa [pair] using this
    have h2 : b = 0 := by have := congrFun (congrArg Prod.snd h) 1; simpa [pair] using this
    ext <;> assumption
  have hdisj_S1_S2 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S1, S2, E0, Finset.mem_map, Finset.mem_erase, emb1_apply, emb2_apply] at hx1 hx2
    rcases hx1 with ⟨⟨a, b⟩, ⟨hne, _⟩, rfl⟩
    rcases hx2 with ⟨⟨c, d⟩, _, h⟩
    apply hne
    have h1 : a = 0 := by have := congrFun (congrArg Prod.fst h) 0; simpa [pair] using this.symm
    have h2 : b = 0 := by have := congrFun (congrArg Prod.snd h) 0; simpa [pair] using this.symm
    ext <;> assumption
  have hdisj_0_1 : Disjoint S0 S1 := Finset.disjoint_singleton_left.mpr h0_not_S1
  have hdisj_01_2 : Disjoint (S0 ∪ S1) S2 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr h0_not_S2, hdisj_S1_S2⟩
  have hS12_card : S12.card = 49 := by
    simp only [S12]
    rw [Finset.card_union_of_disjoint hdisj_01_2, Finset.card_union_of_disjoint hdisj_0_1,
      Finset.card_singleton, hS1_card, hS2_card]
  have hSrest_card : Srest.card = 576 := by
    simp only [Srest]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
      card_F2, hS12_card]
  have hsplit_sum : ∀ f : F2 × F2 → ℝ,
      (∑ p : F2 × F2, f p) =
        f (0, 0) + (∑ p ∈ S1, f p) + (∑ p ∈ S2, f p) + ∑ p ∈ Srest, f p := by
    intro f
    have h1 := Finset.sum_sdiff (f := f) (Finset.subset_univ S12)
    have h2 : ∑ p ∈ S12, f p = f (0, 0) + (∑ p ∈ S1, f p) + ∑ p ∈ S2, f p := by
      simp only [S12]
      rw [Finset.sum_union hdisj_01_2, Finset.sum_union hdisj_0_1, Finset.sum_singleton]
    linarith
  let f2 : F2 × F2 → ℝ := fun p => ‖W ψ p.1 p.2‖ ^ 2
  let f4 : F2 × F2 → ℝ := fun p => ‖W ψ p.1 p.2‖ ^ 4
  have hf00_2 : f2 (0, 0) = 1 := by simp only [f2, W_zero_zero ψ hψ, one_pow]
  have hf00_4 : f4 (0, 0) = 1 := by simp only [f4, W_zero_zero ψ hψ, one_pow]
  have hS1_sum2 : ∑ p ∈ S1, f2 p = 5 * subPurity ψ - 1 := by
    rw [Finset.sum_map]
    have hadd := Finset.add_sum_erase Finset.univ (fun q : ZMod 5 × ZMod 5 => f2 (emb1 q))
      (Finset.mem_univ (0, 0))
    have h0 : f2 (emb1 (0, 0)) = 1 := by
      rw [emb1_apply, pair_zero]
      exact hf00_2
    have htot : ∑ q : ZMod 5 × ZMod 5, f2 (emb1 q) = 5 * subPurity ψ := by
      rw [Fintype.sum_prod_type]
      exact sum_W_slice1 ψ
    linarith
  have hS2_sum2 : ∑ p ∈ S2, f2 p = 5 * subPurity ψ - 1 := by
    rw [Finset.sum_map]
    have hadd := Finset.add_sum_erase Finset.univ (fun q : ZMod 5 × ZMod 5 => f2 (emb2 q))
      (Finset.mem_univ (0, 0))
    have h0 : f2 (emb2 (0, 0)) = 1 := by
      rw [emb2_apply, pair_zero]
      exact hf00_2
    have htot : ∑ q : ZMod 5 × ZMod 5, f2 (emb2 q) = 5 * subPurity ψ := by
      rw [Fintype.sum_prod_type]
      exact sum_W_slice2 ψ
    linarith
  have htot2 : ∑ p : F2 × F2, f2 p = 25 := by
    rw [Fintype.sum_prod_type]
    exact sum_W_sq_total ψ hψ
  have hSrest_sum2 : ∑ p ∈ Srest, f2 p = 26 - 10 * subPurity ψ := by
    have hs := hsplit_sum f2
    linarith
  have hpow4 : ∀ p : F2 × F2, f2 p ^ 2 = f4 p := fun p => by simp only [f2, f4]; ring
  have hcs1 : (5 * subPurity ψ - 1) ^ 2 ≤ 24 * ∑ p ∈ S1, f4 p := by
    have hcs : (∑ p ∈ S1, f2 p) ^ 2 ≤ (S1.card : ℝ) * ∑ p ∈ S1, f2 p ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    simp_rw [hpow4] at hcs
    rw [hS1_sum2, hS1_card] at hcs
    have h24 : ((24 : ℕ) : ℝ) = 24 := by norm_num
    rw [h24] at hcs
    exact hcs
  have hcs2 : (5 * subPurity ψ - 1) ^ 2 ≤ 24 * ∑ p ∈ S2, f4 p := by
    have hcs : (∑ p ∈ S2, f2 p) ^ 2 ≤ (S2.card : ℝ) * ∑ p ∈ S2, f2 p ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    simp_rw [hpow4] at hcs
    rw [hS2_sum2, hS2_card] at hcs
    have h24 : ((24 : ℕ) : ℝ) = 24 := by norm_num
    rw [h24] at hcs
    exact hcs
  have hcsR : (26 - 10 * subPurity ψ) ^ 2 ≤ 576 * ∑ p ∈ Srest, f4 p := by
    have hcs : (∑ p ∈ Srest, f2 p) ^ 2 ≤ (Srest.card : ℝ) * ∑ p ∈ Srest, f2 p ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    simp_rw [hpow4] at hcs
    rw [hSrest_sum2, hSrest_card] at hcs
    have h576 : ((576 : ℕ) : ℝ) = 576 := by norm_num
    rw [h576] at hcs
    exact hcs
  have hpurity_eq : purity ψ = (1 / 25 : ℝ) * ∑ p : F2 × F2, f4 p := by
    rw [purity, Fintype.sum_prod_type]
    exact congrArg ((1 / 25 : ℝ) * ·)
      (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by simp only [f4, W])
  rw [hpurity_eq, hsplit_sum f4, hf00_4]
  linarith

private lemma purity_of_subPurity_le (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hR : subPurity ψ ≤ (32 / 125 : ℝ)) : (49 / 625 : ℝ) ≤ purity ψ := by
  have hlb := purity_ge_of_subPurity ψ hψ
  have halg : (1 / 25 : ℝ) * (1 + (5 * subPurity ψ - 1) ^ 2 / 12 +
      (26 - 10 * subPurity ψ) ^ 2 / 576) - 49 / 625 =
      (325 * (5 * subPurity ψ - 1 - 7 / 25) ^ 2 - 418 * (5 * subPurity ψ - 1 - 7 / 25) + 37 / 25) /
        (625 * 144) := by ring
  have hsq : 0 ≤ (5 * subPurity ψ - 1 - 7 / 25) ^ 2 := sq_nonneg _
  linarith

private lemma purity_of_subPurity_ge (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hR : (13 / 25 : ℝ) ≤ subPurity ψ) : (49 / 625 : ℝ) ≤ purity ψ := by
  have hlb := purity_ge_of_subPurity ψ hψ
  have halg : (1 / 25 : ℝ) * (1 + (5 * subPurity ψ - 1) ^ 2 / 12 +
      (26 - 10 * subPurity ψ) ^ 2 / 576) - 49 / 625 =
      (325 * (5 * subPurity ψ - 1 - 8 / 5) ^ 2 + 440 * (5 * subPurity ψ - 1 - 8 / 5) + 16) /
        (625 * 144) := by ring
  have hsq : 0 ≤ (5 * subPurity ψ - 1 - 8 / 5) ^ 2 := sq_nonneg _
  linarith

open Classical in
/-- Lower-intermediate core: support size 9 to 11, flat in both Z and X bases, intermediate entanglement. -/
def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    9 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 11 →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) < (37 / 325 : ℝ) →
    (∑ k : F2, (‖(1 / 5 : ℂ) * ∑ x : F2, ψ x * ω ^ (dot k x).val‖ ^ 2) ^ 2) < (37 / 325 : ℝ) →
    (32 / 125 : ℝ) <
      (∑ a : ZMod 5, ∑ a' : ZMod 5,
        ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
          ψ (fun i => if i = 0 then a else b)‖ ^ 2) →
    (∑ a : ZMod 5, ∑ a' : ZMod 5,
      ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
        ψ (fun i => if i = 0 then a else b)‖ ^ 2) < (13 / 25 : ℝ) →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Upper-intermediate core: support size 12 to 15, flat in both Z and X bases, intermediate entanglement. -/
def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    12 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 15 →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) < (37 / 325 : ℝ) →
    (∑ k : F2, (‖(1 / 5 : ℂ) * ∑ x : F2, ψ x * ω ^ (dot k x).val‖ ^ 2) ^ 2) < (37 / 325 : ℝ) →
    (32 / 125 : ℝ) <
      (∑ a : ZMod 5, ∑ a' : ZMod 5,
        ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
          ψ (fun i => if i = 0 then a else b)‖ ^ 2) →
    (∑ a : ZMod 5, ∑ a' : ZMod 5,
      ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
        ψ (fun i => if i = 0 then a else b)‖ ^ 2) < (13 / 25 : ℝ) →
    (49 / 625 : ℝ) ≤ purity ψ

theorem main : H1 → H2 → OMA.R_two_ququint_maximal_stabilizer_entropy_R1.H2 := by
  classical
  intro h1 h2 ψ hψ _ hcard15
  by_cases hcard8 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 8
  · have hP2 : (1 / (8 : ℝ)) ≤ P2 ψ := P2_ge_inv_card ψ hψ 8 (by norm_num) hcard8
    exact purity_of_P2_ge ψ hψ (by linarith)
  by_cases hP2 : (37 / 325 : ℝ) ≤ P2 ψ
  · exact purity_of_P2_ge ψ hψ hP2
  by_cases hQ2 : (37 / 325 : ℝ) ≤ P2 (qft ψ)
  · rw [← purity_qft ψ]
    exact purity_of_P2_ge (qft ψ) (isNormalized_qft ψ hψ) hQ2
  by_cases hRlo : subPurity ψ ≤ (32 / 125 : ℝ)
  · exact purity_of_subPurity_le ψ hψ hRlo
  by_cases hRhi : (13 / 25 : ℝ) ≤ subPurity ψ
  · exact purity_of_subPurity_ge ψ hψ hRhi
  push Not at hcard8 hP2 hQ2 hRlo hRhi
  by_cases hcard11 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 11
  · exact h1 ψ hψ (by omega) hcard11 hP2 hQ2 hRlo hRhi
  · exact h2 ψ hψ (by omega) hcard15 hP2 hQ2 hRlo hRhi

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1
