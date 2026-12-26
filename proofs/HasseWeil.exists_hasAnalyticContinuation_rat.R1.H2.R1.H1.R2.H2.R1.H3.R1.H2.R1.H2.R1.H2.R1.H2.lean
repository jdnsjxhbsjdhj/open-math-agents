import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
For a = c₄, b = c₆ and Δ = s³, factor b² as (a - 12s)(a² + 12as + 144s²).
Coprimality and congruences at two show that the first factor is a square r².
Write b = rv with v nonnegative. The positive integers (v ± (a + 6s))/2
have product 27s². The same argument shows that the expression
(v + a + 6s)/2 is a square k². Then r + 2k is a root of the invariant quartic.
-/

open WeierstrassCurve

namespace CubeRoot

/-- All primes occurring to odd order in the first factor divide the exceptional modulus. -/
private lemma sq_kernel_dvd (m n w : ℤ) (k : ℕ) (hk : k ≠ 0) (h3 : 3 ∣ k)
    (hm : 0 < m) (hn : 0 < n)
    (h : m * n = w ^ 2 ∨ m * n = 3 * w ^ 2)
    (hcommon : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → (p : ℤ) ∣ n → p ∣ k) :
    ∃ (a : ℕ) (r : ℤ), a ∣ k ∧ m = (a : ℤ) * r ^ 2 := by
  have hm0 : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm.ne'
  have hn0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn.ne'
  obtain ⟨a,b,ha,hb,hab,hsq⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hm0)
  have haux : ∃ c : ℕ, c ∣ 3 ∧ m.natAbs * n.natAbs = c * w.natAbs ^ 2 := by
    rcases h with h | h
    · refine ⟨1, one_dvd _, ?_⟩
      rw [one_mul, ← Int.natAbs_mul, h, Int.natAbs_pow]
    · refine ⟨3, dvd_refl _, ?_⟩
      rw [← Int.natAbs_mul, h, Int.natAbs_mul, Int.natAbs_pow] <;> rfl
  obtain ⟨c,hc,he⟩ := haux
  have hnz : c * w.natAbs ^ 2 ≠ 0 := he ▸ mul_ne_zero hm0 hn0
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hnz
  have hw0 : w.natAbs ^ 2 ≠ 0 := right_ne_zero_of_mul hnz
  refine ⟨a, (b : ℤ), ?_, ?_⟩
  · rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.prod_primeFactors_dvd_iff hk]
    intro p hp
    obtain ⟨hp', hpa⟩ := (Nat.mem_primeFactors_of_ne_zero ha.ne').mp hp
    refine (Nat.mem_primeFactors_of_ne_zero hk).mpr ⟨hp', ?_⟩
    have hpm : p ∣ m.natAbs := by rw [← hab]; exact dvd_mul_of_dvd_right hpa _
    by_contra hpk
    have hpn : ¬ p ∣ n.natAbs := fun hpn =>
      hpk (hcommon p hp' (Int.natCast_dvd.mpr hpm) (Int.natCast_dvd.mpr hpn))
    have hpc : ¬ p ∣ c := fun hpc => hpk (hpc.trans (hc.trans h3))
    have hv := congrArg (fun z : ℕ => z.factorization p) he
    change (m.natAbs * n.natAbs).factorization p = (c * w.natAbs ^ 2).factorization p at hv
    rw [Nat.factorization_mul hm0 hn0, Nat.factorization_mul hc0 hw0,
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpn,
      Nat.factorization_eq_zero_of_not_dvd hpc, ← hab,
      Nat.factorization_mul (pow_ne_zero 2 hb.ne') ha.ne', Finsupp.add_apply,
      Nat.factorization_eq_one_of_squarefree hsq hp' hpa] at hv
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hv
    omega
  · have hh := congrArg (fun t : ℕ => (t : ℤ)) hab
    change ((b ^ 2 * a : ℕ) : ℤ) = (m.natAbs : ℤ) at hh
    rw [Nat.cast_mul, Nat.cast_pow, Int.natAbs_of_nonneg hm.le] at hh
    exact hh.symm.trans (mul_comm _ _)

private lemma sq_kernel (m n w : ℤ) (hm : 0 < m) (hn : 0 < n)
    (h : m * n = w ^ 2 ∨ m * n = 3 * w ^ 2)
    (hcommon : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → (p : ℤ) ∣ n → p = 2 ∨ p = 3) :
    ∃ r : ℤ, m = r ^ 2 ∨ m = 2 * r ^ 2 ∨ m = 3 * r ^ 2 ∨ m = 6 * r ^ 2 := by
  have h6 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → (p : ℤ) ∣ n → p ∣ 6 := by
    intro p hp hpm hpn
    rcases hcommon p hp hpm hpn with rfl | rfl <;> decide
  obtain ⟨a,r,ha,hr⟩ := sq_kernel_dvd m n w 6 (by decide) (by decide) hm hn h h6
  have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 6 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 6) ha
    interval_cases a <;> first | decide | norm_num at ha
  refine ⟨r, ?_⟩
  rcases hcases with rfl | rfl | rfl | rfl <;> simp [hr]

private lemma sq_kernel_odd (m n w : ℤ) (hm : 0 < m) (hn : 0 < n)
    (h : m * n = 3 * w ^ 2)
    (hcommon : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → (p : ℤ) ∣ n → p = 3) :
    ∃ r : ℤ, m = r ^ 2 ∨ m = 3 * r ^ 2 := by
  have h3 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → (p : ℤ) ∣ n → p ∣ 3 := by
    intro p hp hpm hpn
    simpa only [hcommon p hp hpm hpn] using (dvd_refl (3 : ℕ))
  obtain ⟨a,r,ha,hr⟩ := sq_kernel_dvd m n w 3 (by decide) (dvd_refl _) hm hn (Or.inr h) h3
  refine ⟨r, ?_⟩
  rcases (Nat.dvd_prime Nat.prime_three).mp ha with rfl | rfl <;> simp [hr]

-- Squares modulo sixteen also give the restrictions needed modulo eight and four.
private lemma sq_residue₁₆ (z : ℤ) :
    z ^ 2 % 16 = 0 ∨ z ^ 2 % 16 = 1 ∨ z ^ 2 % 16 = 4 ∨ z ^ 2 % 16 = 9 := by
  have hh : z ^ 2 % 16 = (z % 16) * (z % 16) % 16 := by
    rw [sq, Int.mul_emod z z]
  rw [hh]
  set t := z % 16
  have hlo : 0 ≤ t := by dsimp [t]; omega
  have hhi : t < 16 := by dsimp [t]; omega
  interval_cases t <;> norm_num

private lemma cube_one_mod_four (s : ℤ) (h : s ^ 3 % 4 = 1) : s % 4 = 1 := by
  rw [show s ^ 3 = s * s * s by ring, Int.mul_emod (s * s) s, Int.mul_emod s s] at h
  have hcases : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases hcases with u | u | u | u <;> rw [u] at h ⊢ <;> norm_num at h

private lemma local_cases (W : WeierstrassCurve ℤ) (s : ℤ)
    (hc : IsCoprime W.c₄ W.Δ) (hs : W.Δ = s ^ 3) :
    W.c₄ % 8 = 1 ∨ (W.c₄ % 16 = 0 ∧ s % 4 = 1) := by
  rcases Int.even_or_odd W.a₁ with ⟨t,ht⟩ | ⟨t,ht⟩
  · right
    have hb₂ : (4 : ℤ) ∣ W.b₂ := ⟨t ^ 2 + W.a₂, by rw [b₂,ht]; ring⟩
    have hb₄ : (2 : ℤ) ∣ W.b₄ := ⟨W.a₄ + t * W.a₃, by rw [b₄,ht]; ring⟩
    obtain ⟨u,hu⟩ := hb₂
    obtain ⟨v,hv⟩ := hb₄
    have h16 : (16 : ℤ) ∣ W.c₄ :=
      ⟨u ^ 2 - 3 * v, by rw [c₄,hu,hv]; ring⟩
    have h2 : ¬ (2 : ℤ) ∣ W.Δ := by
      intro hD
      obtain ⟨m,n,hmn⟩ := hc
      have hm : (2 : ℤ) ∣ W.c₄ := dvd_trans (by decide : (2 : ℤ) ∣ 16) h16
      have h1 : (2 : ℤ) ∣ 1 := by
        rw [← hmn]
        exact dvd_add (dvd_mul_of_dvd_right hm m) (dvd_mul_of_dvd_right hD n)
      exact (by decide : ¬ (2 : ℤ) ∣ 1) h1
    have h4 : (4 : ℤ) ∣ W.Δ + 27 * W.b₆ ^ 2 :=
      ⟨-4 * u ^ 2 * W.b₈ - 16 * v ^ 3 + 18 * u * v * W.b₆, by rw [Δ,hu,hv]; ring⟩
    refine ⟨Int.dvd_iff_emod_eq_zero.mp h16, cube_one_mod_four s ?_⟩
    rw [← hs]
    have hsq : W.b₆ ^ 2 % 4 = 0 ∨ W.b₆ ^ 2 % 4 = 1 := by
      have := sq_residue₁₆ W.b₆
      omega
    omega
  · left
    let u := t ^ 2 + t + W.a₂
    have hu : W.b₂ = 4 * u + 1 := by rw [b₂,ht]; dsimp [u]; ring
    have he : W.c₄ = 8 * (2 * u ^ 2 + u - 3 * W.b₄) + 1 := by
      rw [c₄,hu]
      ring
    rw [he, Int.mul_add_emod_self_left]
    decide

private lemma exclude_kernel (a s k : ℤ)
    (h : a % 8 = 1 ∨ (a % 16 = 0 ∧ s % 4 = 1))
    (hker : a - 12*s = k^2 ∨ a - 12*s = 2*k^2 ∨ a - 12*s = 3*k^2 ∨ a - 12*s = 6*k^2) :
    a - 12*s = k^2 := by
  have hk := sq_residue₁₆ k
  omega

private lemma exclude_negative (a s k l : ℤ)
    (h : a % 8 = 1 ∨ (a % 16 = 0 ∧ s % 4 = 1))
    (hr : ∃ r : ℤ, a - 12*s = r^2)
    (hkl : a + 6*s = 3*k^2 - l^2) : False := by
  obtain ⟨r,hr⟩ := hr
  have hk := sq_residue₁₆ k
  have hl := sq_residue₁₆ l
  have hr' := sq_residue₁₆ r
  omega

private lemma int_root (q : ℚ) (z : ℤ) (n : ℕ) (hn : 0 < n) (h : q^n = (z : ℚ)) :
    ∃ m : ℤ, (m : ℚ) = q := by
  have hi : IsIntegral ℤ (q^n) := by
    rw [h]
    exact isIntegral_intCast z
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hn hi
  exact ⟨m, by simpa using hm⟩

private lemma cancel_square (a b c : ℤ) (ha : a ≠ 0) (h : a ^ 2 * b = c ^ 2) :
    ∃ t : ℤ, t ^ 2 = b ∧ c = a * t := by
  have hq : ((c : ℚ) / a) ^ 2 = (b : ℚ) := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 (by exact_mod_cast ha)), mul_comm]
    exact_mod_cast h.symm
  obtain ⟨t,ht⟩ := int_root _ _ _ (by decide) hq
  rw [← ht] at hq
  refine ⟨t, by exact_mod_cast hq, ?_⟩
  have hc := (eq_div_iff (by exact_mod_cast ha : (a : ℚ) ≠ 0)).mp ht
  rw [mul_comm] at hc
  exact_mod_cast hc.symm

private lemma first_square (a b s : ℤ) (hs : s ≠ 0) (hc : IsCoprime a (s^3))
    (hl : a%8 = 1 ∨ (a%16 = 0 ∧ s%4 = 1))
    (he : a^3 - b^2 = 1728*s^3) :
    ∃ r v : ℤ, a - 12*s = r^2 ∧ b = r*v ∧ v^2 = a^2 + 12*a*s + 144*s^2 ∧ 0 ≤ v := by
  let N := a^2 + 12*a*s + 144*s^2
  have hn : 0 < N := by
    dsimp [N]
    nlinarith [sq_nonneg (a+6*s), sq_pos_of_ne_zero hs]
  have heq : (a - 12*s) * N = b^2 := by
    dsimp [N]
    linear_combination he
  have hm : 0 < a - 12*s := by
    have hnn : 0 ≤ a-12*s := nonneg_of_mul_nonneg_left (heq.symm ▸ sq_nonneg b) hn
    omega
  have hpairs (p : ℕ) (hp : p.Prime) (hpm : (p : ℤ) ∣ a-12*s) (hpn : (p : ℤ) ∣ N) :
      p = 2 ∨ p = 3 := by
    have hpz : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpd : (p : ℤ) ∣ 432*s^2 := by
      have hv : 432*s^2 = N - (a-12*s)*(a+24*s) := by dsimp [N]; ring
      rw [hv]
      exact dvd_sub hpn (dvd_mul_of_dvd_left hpm _)
    rcases hpz.dvd_or_dvd hpd with h432 | hsq
    · have hd : p ∣ 432 := by exact_mod_cast h432
      rw [show (432 : ℕ) = 2^4 * 3^3 by decide] at hd
      rcases hp.dvd_mul.mp hd with h2 | h3
      · exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)).resolve_left hp.ne_one)
      · exact Or.inr (((Nat.dvd_prime Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)).resolve_left hp.ne_one)
    · have hps := hpz.dvd_of_dvd_pow hsq
      have hpa : (p : ℤ) ∣ a := (dvd_sub_left (dvd_mul_of_dvd_right hps 12)).mp hpm
      exact False.elim (hpz.not_unit (hc.isUnit_of_dvd' hpa (dvd_pow hps (by decide))))
  obtain ⟨r,hr⟩ := sq_kernel _ _ _ hm hn (Or.inl heq) hpairs
  have hrr := exclude_kernel a s r hl hr
  rw [hrr] at heq hm
  have hr0 : r ≠ 0 := by intro h; simp [h] at hm
  obtain ⟨v,hv,hb⟩ := cancel_square r N b hr0 heq
  rcases le_total 0 v with h | h
  · exact ⟨r,v,hrr,hb,hv,h⟩
  · exact ⟨-r,-v,by simpa using hrr,by simpa using hb,by simpa using hv,neg_nonneg.mpr h⟩

private lemma second_square (a s v : ℤ) (hs : s ≠ 0) (hc : IsCoprime a (s^3))
    (hl : a%8 = 1 ∨ (a%16 = 0 ∧ s%4 = 1)) (hr : ∃ r : ℤ, a-12*s=r^2)
    (hv : v^2 = a^2 + 12*a*s + 144*s^2) (hv0 : 0 ≤ v) :
    ∃ k : ℤ, a + 6*s + v = 2*k^2 := by
  let T := a + 6*s
  have hvT : v^2 - T^2 = 108*s^2 := by dsimp [T]; linear_combination hv
  have ht : 0 < 108*s^2 := by positivity
  have ht1 : 0 < T + v := by nlinarith
  have ht2 : 0 < v - T := by nlinarith
  have hd : (2 : ℤ) ∣ (T + v) ^ 2 := by
    refine ⟨T^2 + T*v + 54*s^2, ?_⟩
    linear_combination hvT
  obtain ⟨e,he⟩ := (show Prime (2 : ℤ) by norm_num).dvd_of_dvd_pow hd
  let f := v-e
  have hf : v-T = 2*f := by dsimp [f]; omega
  have hep : 0 < e := by omega
  have hfp : 0 < f := by omega
  have hef : e*f = 3*(3*s)^2 := by
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by norm_num)
    linear_combination hvT - (v-T)*he - 2*e*hf
  have hdiff : a+6*s = e-f := by change T = _; omega
  have hcom (p : ℕ) (hp : p.Prime) (hpe : (p : ℤ) ∣ e) (hpf : (p : ℤ) ∣ f) : p = 3 := by
    have hpz : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hd3 : (p : ℤ) ∣ 3*(3*s)^2 := hef ▸ dvd_mul_of_dvd_left hpe f
    have hps : (p : ℤ) ∣ 3 ∨ (p : ℤ) ∣ s := by
      rcases hpz.dvd_or_dvd hd3 with h | h
      · exact Or.inl h
      · exact hpz.dvd_or_dvd (hpz.dvd_of_dvd_pow h)
    rcases hps with h | h
    · exact ((Nat.dvd_prime Nat.prime_three).mp (by exact_mod_cast h)).resolve_left hp.ne_one
    · have hpa : (p : ℤ) ∣ a := by
        rw [show a = e-f-6*s by omega]
        exact dvd_sub (dvd_sub hpe hpf) (dvd_mul_of_dvd_right h _)
      exact False.elim (hpz.not_unit (hc.isUnit_of_dvd' hpa (dvd_pow h (by decide))))
  obtain ⟨k,hk⟩ := sq_kernel_odd e f (3*s) hep hfp hef hcom
  rcases hk with hk | hk
  · exact ⟨k,by rw [← hk]; exact he⟩
  · have hk0 : k ≠ 0 := by intro h; simp [h,hk] at hep
    have hsq : k^2 * f = (3*s)^2 := by
      rw [hk] at hef
      apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by norm_num)
      linear_combination hef
    obtain ⟨l,hl2,_⟩ := cancel_square k f (3*s) hk0 hsq
    exfalso
    apply exclude_negative a s k l hl hr
    · rw [hdiff,hk,hl2]


private lemma invariant_root (a b s : ℤ) (hs : s ≠ 0) (hc : IsCoprime a (s^3))
    (hl : a%8 = 1 ∨ (a%16 = 0 ∧ s%4 = 1))
    (he : a^3 - b^2 = 1728*s^3) :
    ∃ y : ℤ, y^4 - 6*a*y^2 - 8*b*y - 3*a^2 = 0 := by
  obtain ⟨r,v,hr,hb,hv,hv0⟩ := first_square a b s hs hc hl he
  obtain ⟨k,hk⟩ := second_square a s v hs hc hl ⟨r,hr⟩ hv hv0
  let y := r+2*k
  have hy : y^2 - a - 24*s = 2*(r*y+v) := by
    dsimp [y]
    linear_combination hr - 2*hk
  refine ⟨y, ?_⟩
  linear_combination (y^2 - a - 24*s + 2*(r*y+v))*hy - 4*y^2*hr + 4*hv - 8*y*hb

end CubeRoot

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro ι hinj hdet htrace hirr W hd hc hno hcube
  obtain ⟨s,hs⟩ := hcube
  have hs0 : s ≠ 0 := by intro h; apply hd; simp [hs,h]
  have hl := CubeRoot.local_cases W s hc hs
  have he := W.c_relation
  rw [hs] at he hc
  obtain ⟨y,hy⟩ := CubeRoot.invariant_root W.c₄ W.c₆ s hs0 hc hl he.symm
  exfalso
  apply hno
  have hq : (y : ℚ)^4 - 6*(W.c₄ : ℚ)*(y : ℚ)^2 - 8*(W.c₆ : ℚ)*(y : ℚ) -
      3*(W.c₄ : ℚ)^2 = 0 := by exact_mod_cast hy
  have hb : (4:ℚ) * (W.b₈ : ℚ) = (W.b₂ : ℚ) * W.b₆ - (W.b₄ : ℚ)^2 := by
    exact_mod_cast W.b_relation
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆] at hq
  push_cast at hq
  refine ⟨((y : ℚ) - W.b₂) / 12, ?_⟩
  apply mul_left_cancel₀ (show (6912 : ℚ) ≠ 0 by norm_num)
  linear_combination hq + 1728 * hb
