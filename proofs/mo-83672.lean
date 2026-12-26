import OMAStatements.S_mo_83672
import Mathlib
-- ID: mo-83672
-- UTC: 2026-12-25T17:08:21Z
-- SHA: f6f560546c5acbc42518d27a34999c4a86354bef
-- Model: GPT-6
open OMA.S_mo_83672
open Polynomial TrivSqZeroExt DualNumber
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_83672.main := by
  have general :
    (∀ (A : Type) [CommRing A] (r : ℕ) (H lam : A), 1 ≤ r → H ^ (r + 1) = 0 → lam ^ 2 = 0 →
      (∃! P : A[X], IsObstructionChern r H lam P) ∧
      ∀ P : A[X], IsObstructionChern r H lam P →
        P.Monic ∧ (Nontrivial A → P.natDegree = r) ∧
        P.eval 0 = ((r + 1 : ℕ) : A) * H ^ r - (((r + 1).choose 2 : ℕ) : A) * (H ^ (r - 1) * lam)) := by
    intro A _ r H l hr hH hl
    have aux (n : ℕ) : ∃ P : A[X],
        P * (X - C l) + C (H^(n+2)) = (X + C (H-l))^(n+2) ∧
        P.eval 0 = ((n+2 : ℕ) : A) * H^(n+1) - (((n+2).choose 2 : ℕ) : A) * (H^n*l) := by
      induction n with
      | zero =>
        refine ⟨X + C (2*H-l), ?_, ?_⟩
        · simp only [map_sub, map_mul, map_ofNat, map_pow]; ring
        · norm_num
      | succ n ih =>
        obtain ⟨P,hP,he⟩ := ih
        refine ⟨P * (X + C (H-l)) + C (H^(n+2)), ?_, ?_⟩
        · rw [show n.succ+2 = (n+2)+1 by omega, pow_succ H, pow_succ (X + _), ← hP,
            map_mul, map_sub]
          simp only [map_pow]
          ring
        · simp only [eval_add, eval_mul, eval_X, eval_C, he, zero_add]
          rw [show n.succ+2 = (n+2)+1 by omega, Nat.choose_succ_succ (n+2) 1, Nat.choose_one_right]
          push_cast
          linear_combination ((↑((n+2).choose 2) : A) * H^n) * hl
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    obtain ⟨Q,hQ,he⟩ := aux n
    rw [hH, map_zero, add_zero] at hQ
    have uniq (P : A[X]) (h : IsObstructionChern (n+1) H l P) : P = Q := by
      apply sub_eq_zero.mp
      apply (monic_X_sub_C l).mul_left_eq_zero_iff.mp
      rw [sub_mul, hQ, show P * _ = _ from h, sub_self]
    refine ⟨⟨Q,hQ,uniq⟩, ?_⟩
    intro P h
    unfold IsObstructionChern at h
    have hm := (monic_X_sub_C l).of_mul_monic_right
      (show (P * (X - C l)).Monic by rw [h]; exact (monic_X_add_C _).pow _)
    refine ⟨hm, ?_, by rw [uniq P h]; exact he⟩
    intro hnt
    have hd := congrArg natDegree h
    rw [hm.natDegree_mul (monic_X_sub_C l), natDegree_X_sub_C, natDegree_pow_X_add_C] at hd
    omega
  refine ⟨general, ?_, ?_, ?_, ?_⟩
  · intro A _ _ r H l I P hr hH hl hi hp
    rw [((general A r H l hr hH hl).2 P hp).2.2]
    have eq : H * (((r+1 : ℕ) : A) * H^r - (((r+1).choose 2 : ℕ) : A) * (H^(r-1)*l)) =
        - ((r+1).choose 2 • (H^r*l)) := by
      rw [mul_sub, mul_left_comm, ← pow_succ', hH, mul_zero, zero_sub, nsmul_eq_mul,
        mul_left_comm H, ← mul_assoc H, ← pow_succ', Nat.sub_add_cancel hr]
    rw [eq, map_neg, map_nsmul, hi, nsmul_eq_mul, Nat.cast_choose_two]
    push_cast
    ring
  · intro r
    let p : ℚ[X] := X^(r+1)
    let B := AdjoinRoot p
    let x := AdjoinRoot.mk p X
    let F : B →ₗ[ℚ] ℚ := (lcoeff ℚ r).comp (AdjoinRoot.modByMonicHom (monic_X_pow (r+1)))
    let G : DualNumber B →ₗ[ℚ] B := (sndHom B B).restrictScalars ℚ
    refine ⟨DualNumber B, inferInstance, inferInstance, (inlHom B B) x, ε,
      (1/24 : ℚ) • (F.comp G), ?_, eps_pow_two, ?_⟩
    · unfold x
      rw [← map_pow, ← map_pow, show (X : ℚ[X])^(r+1) = p from rfl, AdjoinRoot.mk_self, map_zero]
    · have hx : F (x^r) = 1 := by
        unfold x
        rw [← map_pow]
        change ((AdjoinRoot.modByMonicHom (monic_X_pow (r+1))) (AdjoinRoot.mk p (X^r))).coeff r = 1
        rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff (monic_X_pow _)).mpr (by rw [degree_X_pow, degree_X_pow]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self r))]
        simp
      rw [← map_pow, LinearMap.smul_apply, LinearMap.comp_apply]
      change (1/24 : ℚ) • F (snd ((inlHom B B) (x^r) * ε)) = _
      rw [DualNumber.snd_mul]
      simp [hx]
  · intro r k e
    simp [dimGhost, virtualDim, dimRational, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    ring
  · intro A _ _ H l s P hH hl hp
    have result : obstruction P l s = 6 * H^2 + 4*H*s + s^2 - l*(4*H+s) := by
      rcases subsingleton_or_nontrivial A with h | h
      · exact Subsingleton.elim _ _
      let a := 4*H-3*l
      let b := 6*H^2-8*H*l
      let c := 4*H^3-6*H^2*l
      let t := l+s
      have ep : P = X^3 + C a * X^2 + C b * X + C c := by
        apply sub_eq_zero.mp
        apply (monic_X_sub_C l).mul_left_eq_zero_iff.mp
        unfold IsObstructionChern at hp
        rw [sub_mul, hp]
        dsimp [a,b,c]
        simp only [map_sub, map_mul, map_pow, map_ofNat]
        have h1 : (C H)^4 = 0 := by rw [← map_pow,hH,map_zero]
        have h2 : (C l)^2 = 0 := by rw [← map_pow,hl,map_zero]
        linear_combination h1 + (3*X^2 + 4*C H*X - 4*(X+C H)*C l + (C l)^2) * h2
      let Q := X^2 + C (a+t) * X + C (b+(a+t)*t)
      have hd : P /ₘ (X - C t) = Q := by
        apply (div_modByMonic_unique Q (C (c+(b+(a+t)*t)*t)) (monic_X_sub_C t) ?_).1
        constructor
        · rw [ep]
          dsimp [Q]
          simp only [map_add, map_mul]
          ring
        · rw [degree_X_sub_C]
          exact lt_of_le_of_lt degree_C_le (by norm_num)
      unfold obstruction
      rw [hd]
      simp only [Q, eval_add, eval_pow, eval_X, eval_mul, eval_C, a, b, t]
      linear_combination -2 * hl
    refine ⟨result, ?_⟩
    intro I g d N h1 h2 h3 h4 h5
    rw [result]
    have eq : (6 * H^2 + 4*H*s + s^2 - l*(4*H+s))*g =
        (6 : ℕ) • (H^2*g) + (4 : ℕ) • (H*s*g) + s^2*g -
        ((4 : ℕ) • (l*H*g) + l*s*g) := by
      simp only [nsmul_eq_mul]
      push_cast
      ring
    rw [eq, map_sub, map_add, map_add, map_add, map_nsmul, map_nsmul, map_nsmul,
      h1,h2,h3,h4,h5]
    simp only [nsmul_eq_mul]
    push_cast
    ring
