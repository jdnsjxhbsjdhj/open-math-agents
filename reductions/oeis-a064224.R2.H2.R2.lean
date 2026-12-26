import OMAReductions.R_oeis_a064224_R2

-- Reduction oeis-a064224.R2.H2.R2 of step oeis-a064224.R2.H2
-- Credit: @erubboli

/-!
A uniform finite cutoff in the starting point for every even block length.
This is a division-free version of the polynomial square-gap method in
MacLeod–Barrodale and the parent. For k=2m set

  F(X) = 2^(k-2) + ∏_{i<k} (X+2i).

A solution gives a square F(2y), but F(-1)<0. Starting from X^m, cancel
the upper coefficients of F one at a time, clearing denominators with
an integer d. The resulting R=d²F−P² has degree < m. If 2y is larger
than a coefficient bound, then |R(2y)| is smaller than the gap between
squares, hence zero. But then 2y+1 divides the nonzero R(-1), impossible
by the same coefficient bound. The explicit bound is deliberately crude.
Neither remaining finite-in-y family is proved uniformly in k here.
-/

namespace OMA.R_oeis_a064224_R2_H2_R2

open Polynomial Finset

/-- Blocks whose starting point is at most their length. -/
def H1 : Prop := ∀ k : ℕ, 4 ≤ k → Even k → k ∉ ({4,6,8,12,16,20} : Finset ℕ) →
    ∀ x y : ℕ, 1 < x → 1 < y → y ≤ k →
    ¬ ((k+1).Prime ∧ (k+1)%3 = 2 ∧ y ≡ 1 [MOD k+1]) →
    x*(x+1) ≠ ∏ i ∈ range k, (y+i)

/-- For each remaining length only an explicit bounded interval above k. -/
def H2 : Prop := ∀ k : ℕ, 4 ≤ k → Even k → k ∉ ({4,6,8,12,16,20} : Finset ℕ) →
    ∀ x y : ℕ, 1 < x → k < y →
    y ≤ k * ((2*k+1)^k + 2^k + k + 5)^(4^(k/2+1)) →
    ¬ ((k+1).Prime ∧ (k+1)%3 = 2 ∧ y ≡ 1 [MOD k+1]) →
    x*(x+1) ≠ ∏ i ∈ range k, (y+i)

lemma residual_height {m : ℕ} {B d : ℤ} (hb : 2*(m:ℤ)+4 ≤ B)
    (hd : 0 < d) (hd' : d ≤ B) (F P : ℤ[X]) (hf : ∀ i, |F.coeff i| ≤ B)
    (hp : ∀ i, |P.coeff i| ≤ B) (i : ℕ) (hi : i ≤ 2*m) :
    |(C (d^2)*F-P^2).coeff i| ≤ 2*B^3 := by
  have hb0 : 0 ≤ B := by omega
  have hsq : |(P^2).coeff i| ≤ B^3 := by
    rw [sq,coeff_mul]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal i, B*B := by
        refine sum_le_sum fun x _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hp _) (hp _) (abs_nonneg _) hb0
      _ = ((i:ℤ)+1)*(B*B) := by rw [sum_const,nsmul_eq_mul,Finset.Nat.card_antidiagonal]; push_cast; ring
      _ ≤ B*(B*B) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      _ = _ := by ring
  rw [coeff_sub,coeff_C_mul]
  have ht : |d^2*F.coeff i| ≤ B^3 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg d),pow_succ B 2]
    exact mul_le_mul (by gcongr) (hf i) (abs_nonneg _) (sq_nonneg _)
  exact (abs_sub _ _).trans (by linarith)

/-- One step drops the degree cutoff from m+j+1 to m+j, preserving all
integer coefficients and the relation between leading coefficient and scale. -/
lemma cancel_step {m j : ℕ} (hj : j < m) {d : ℤ} {F P : ℤ[X]}
    (hp : P.natDegree ≤ m) (top : P.coeff m = d)
    (hr : ∀ i, m+j < i → (C (d^2)*F-P^2).coeff i = 0) :
    let a := (C (d^2)*F-P^2).coeff (m+j)
    let Q := C (2*d)*P + C a * X^j
    ∀ i, m+j ≤ i → (C ((2*d^2)^2)*F-Q^2).coeff i = 0 := by
  intro a Q i hi
  have he : C ((2*d^2)^2)*F-Q^2 = C (4*d^2)*(C (d^2)*F-P^2) -
      C (4*d*a)*(P*X^j) - C (a^2)*X^(2*j) := by
    unfold Q
    simp only [map_mul,map_pow,map_ofNat,show 2*j=j+j by omega,pow_add]
    ring
  have hne : i ≠ 2*j := by omega
  rw [he,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul_X_pow,if_neg hne,
    coeff_mul_X_pow',if_pos (by omega : j ≤ i)]
  rcases hi.eq_or_lt with rfl | hgt
  · rw [Nat.add_sub_cancel,top]
    unfold a
    ring
  · rw [hr i hgt,coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega))]
    ring

lemma approximation {m : ℕ} {b : ℤ} (hb : 2*(m:ℤ)+4 ≤ b)
    (F : ℤ[X]) (hf : ∀ i, |F.coeff i| ≤ b)
    (hdeg : F.natDegree ≤ 2*m) (htop : F.coeff (2*m) = 1)
    (r : ℕ) (hr : r ≤ m) :
    ∃ (d : ℤ) (P : ℤ[X]), 0 < d ∧ d ≤ b^(4^r) ∧ P.natDegree ≤ m ∧
      P.coeff m = d ∧ (∀ i, |P.coeff i| ≤ b^(4^r)) ∧
      ∀ i, 2*m-r ≤ i → (C (d^2)*F-P^2).coeff i = 0 := by
  have hb1 : 1 ≤ b := by omega
  induction r with
  | zero =>
    refine ⟨1,X^m,by decide,by simpa using hb1,by simp,by simp,?_,?_⟩
    · intro i
      rw [coeff_X_pow,pow_zero,pow_one]
      split <;> simp <;> omega
    · intro i hi
      simp only [Nat.sub_zero] at hi
      rw [one_pow,map_one,one_mul,coeff_sub,← pow_mul,mul_comm m,coeff_X_pow]
      rcases hi.eq_or_lt with rfl | hgt
      · simp [htop]
      · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt),if_neg hgt.ne',sub_zero]
  | succ r ih =>
    obtain ⟨d,P,hd,hd',hp,top,hpc,prev⟩ := ih (by omega)
    let B := b^(4^r)
    have hbB : b ≤ B := le_self_pow₀ hb1 (by positivity)
    have hB : 2*(m:ℤ)+4 ≤ B := hb.trans hbB
    have hB4 : 4 ≤ B := by omega
    have hB0 : 0 < B := by omega
    have hbnext : b^(4^(r+1)) = B^4 := by rw [pow_succ, pow_mul]
    have hbudget : 2*B^2 + 2*B^3 ≤ B^4 := by
      have h := mul_le_mul_of_nonneg_right hB4 (by positivity : 0 ≤ B^3)
      have h' := mul_le_mul_of_nonneg_right hB4 (sq_nonneg B)
      linarith only [h,h',sq_nonneg B]
    let j := m-(r+1)
    have hj : j < m := by unfold j; omega
    have he : m+j = 2*m-(r+1) := by unfold j; omega
    let a := (C (d^2)*F-P^2).coeff (m+j)
    have ha : |a| ≤ 2*B^3 := residual_height hB hd hd' F P
      (fun i => (hf i).trans hbB) hpc (m+j) (by omega)
    rw [hbnext]
    refine ⟨2*d^2,C (2*d)*P + C a * X^j,by positivity,?_,?_,?_,?_,?_⟩
    · have he' : d ≤ B := hd'
      have h : 2*d^2 ≤ 2*B^2 := by gcongr
      exact h.trans ((le_add_of_nonneg_right (by positivity)).trans hbudget)
    · exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hp)
        ((natDegree_C_mul_X_pow_le _ _).trans hj.le))
    · rw [coeff_add,coeff_C_mul,top,coeff_C_mul_X_pow,if_neg hj.ne']
      ring
    · intro i
      rw [coeff_add,coeff_C_mul,coeff_C_mul_X_pow]
      apply (abs_add_le _ _).trans
      apply le_trans _ hbudget
      apply add_le_add
      · rw [abs_mul,abs_of_pos (by positivity : 0 < 2*d),sq,← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hd' (by decide)) (hpc i)
          (abs_nonneg _) (by positivity)
      · split
        · exact ha
        · rw [abs_zero]; positivity
    · rw [← he]
      exact cancel_step hj hp top (fun i hi => prev i (by omega))

lemma small_eval {m : ℕ} (hm : 1 ≤ m) (P : ℤ[X]) (hdeg : P.natDegree < m)
    {b : ℤ} (hb : 0 ≤ b) (hc : ∀ i < m, |P.coeff i| ≤ b)
    (x : ℤ) (hx : 1 ≤ |x|) : |P.eval x| ≤ m*b*|x|^(m-1) := by
  rw [eval_eq_sum_range' hdeg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range m, b*|x|^(m-1) := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul,abs_pow]
      have hil := mem_range.mp hi
      exact mul_le_mul (hc i hil) (pow_le_pow_right₀ hx (by omega)) (by positivity) hb
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,mul_assoc]

lemma square_gap (u v : ℤ) (hu : 1 ≤ u) (h : |u^2-v^2| < u) : u^2=v^2 := by
  rw [← sq_abs v] at h ⊢
  rw [abs_lt] at h
  rcases lt_trichotomy u |v| with hlo|he|hhi
  · have := pow_le_pow_left₀ (show 0 ≤ u+1 by omega) (show u+1 ≤ |v| by omega) 2
    nlinarith
  · rw [he]
  · have := pow_le_pow_left₀ (abs_nonneg v) (show |v| ≤ u-1 by omega) 2
    nlinarith

lemma eval_difference (P : ℤ[X]) (x y : ℤ) : x-y ∣ P.eval x - P.eval y := by
  rw [eval_eq_sum_range,eval_eq_sum_range,← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow x y i) _

/-- A monic polynomial with a negative value at −1, and growing at
least as fast as X^(2m) at the candidate point, cannot take square
values beyond this effective cutoff. -/
lemma square_cutoff {m : ℕ} (hm : 1 ≤ m) {b : ℤ} (hb : 2*(m:ℤ)+4 ≤ b)
    (F : ℤ[X]) (hf : ∀ i, |F.coeff i| ≤ b)
    (hdeg : F.natDegree ≤ 2*m) (htop : F.coeff (2*m) = 1)
    (hneg : F.eval (-1) < 0) (x z : ℤ) (hx : 1 ≤ x)
    (hlo : x^(2*m) ≤ F.eval x) (hz : F.eval x = z^2) :
    x ≤ m*b^(4^(m+1)) := by
  obtain ⟨d,P,hd,hd',hp,ht,hc,hvan⟩ := approximation hb F hf hdeg htop m le_rfl
  let R := C (d^2)*F-P^2
  let B := b^(4^m)
  have hB : b ≤ B := le_self_pow₀ (by omega) (by positivity)
  have hB2 : 2*(m:ℤ)+4 ≤ B := hb.trans hB
  have hB0 : 2 ≤ B := by omega
  have hr : R.natDegree < m := by
    have hh : R.natDegree ≤ m-1 := natDegree_le_iff_coeff_eq_zero.mpr
      fun i hi => hvan i (by omega)
    omega
  have hrh (i : ℕ) (hi : i < m) : |R.coeff i| ≤ B^4 := by
    refine (residual_height hB2 hd hd' F P (fun j => (hf j).trans hB) hc i (by omega)).trans ?_
    rw [pow_succ B 3,mul_comm (B^3)]
    exact mul_le_mul_of_nonneg_right hB0 (by positivity)
  have evalB := small_eval hm R hr (by positivity : 0 ≤ B^4) hrh
  rw [show b^(4^(m+1)) = B^4 by rw [pow_succ,pow_mul]]
  by_contra! large
  have small : |R.eval x| < x^m := by
    have h := evalB x (by rwa [abs_of_pos (by omega : 0 < x)])
    rw [abs_of_pos (by omega : 0 < x)] at h
    exact h.trans_lt ((mul_lt_mul_of_pos_right large (by positivity : 0 < x^(m-1))).trans_eq
      (by rw [← pow_succ',Nat.sub_add_cancel hm]))
  have hzx : x^m ≤ |d*z| := by
    have L : x^m ≤ |z| := by
      rw [hz, mul_comm 2 m, pow_mul] at hlo
      by_contra! h
      exact (pow_lt_pow_left₀ h (abs_nonneg z) (by decide : (2:ℕ) ≠ 0)).not_ge
        (by rwa [sq_abs])
    rw [abs_mul,abs_of_pos hd]
    exact L.trans (le_mul_of_one_le_left (abs_nonneg z) (by omega))
  have root : R.eval x = 0 := by
    have hs := small.trans_le hzx
    have h1 : 1 ≤ |d*z| := (one_le_pow₀ hx).trans hzx
    unfold R at hs ⊢
    rw [eval_sub,eval_mul,eval_C,eval_pow,hz,← mul_pow] at hs ⊢
    have hgap := square_gap |d*z| (P.eval x) h1 (by simpa only [sq_abs] using hs)
    rw [sq_abs] at hgap
    exact sub_eq_zero.mpr hgap
  have neg : R.eval (-1) < 0 := by
    unfold R
    rw [eval_sub,eval_mul,eval_C,eval_pow]
    exact sub_neg.mpr ((mul_neg_of_pos_of_neg (by positivity) hneg).trans_le (sq_nonneg _))
  have dvd := eval_difference R x (-1)
  rw [root] at dvd
  have low := Int.le_of_dvd (by omega) dvd
  have high := evalB (-1) (by decide)
  rw [abs_neg,abs_one,one_pow,mul_one,abs_of_neg neg] at high
  omega

lemma product_height (k : ℕ) : ∀ i,
    |(∏ j ∈ range k, (X + C (2*(j:ℤ)) : ℤ[X])).coeff i| ≤ (2*(k:ℤ)+1)^k := by
  induction k with
  | zero => intro i; simp [coeff_one]; split <;> norm_num
  | succ k ih =>
    intro i
    let A := ∏ j ∈ range k, (X + C (2*(j:ℤ)) : ℤ[X])
    let b := (2*(k:ℤ)+1)^k
    have hu : |(A * X).coeff i| ≤ b := by
      cases i with
      | zero => rw [coeff_mul_X_zero,abs_zero]; unfold b; positivity
      | succ i => rw [coeff_mul_X]; exact ih i
    rw [prod_range_succ,mul_add,coeff_add,coeff_mul_C]
    apply (abs_add_le _ _).trans
    calc
      _ ≤ b+b*(2*k) := by
        apply add_le_add hu
        rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*(k:ℤ) by positivity)]
        exact mul_le_mul_of_nonneg_right (ih i) (by positivity)
      _ = (2*(k:ℤ)+1)^(k+1) := by rw [pow_succ]; unfold b; ring
      _ ≤ _ := by apply pow_le_pow_left₀ (by positivity); omega

lemma negative_sample (k : ℕ) (hk : 4 ≤ k) :
    (2:ℤ)^(k-2) + ∏ i ∈ range k, (-1+2*(i:ℤ)) < 0 := by
  have h : (∏ i ∈ range k, (-1+2*(i:ℤ))) = - (∏ i ∈ range (k-2), (3+2*(i:ℤ))) := by
    have hsplit := prod_range_add (fun i => -1+2*(i:ℤ)) 2 (k-2)
    rw [Nat.add_sub_of_le (by omega : 2 ≤ k)] at hsplit
    rw [hsplit]
    have hinit : (∏ i ∈ range 2, (-1+2*(i:ℤ))) = -1 := by norm_num [prod_range_succ]
    rw [hinit,neg_one_mul]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    push_cast
    ring
  have hlt : (2:ℤ)^(k-2) < ∏ i ∈ range (k-2), (3+2*(i:ℤ)) := by
    calc
      _ = ∏ _i ∈ range (k-2), (2:ℤ) := by rw [prod_const,card_range]
      _ < _ := prod_lt_prod (fun _ _ => by decide) (fun i _ => by omega)
        ⟨0,mem_range.mpr (by omega),by norm_num⟩
  rw [h]
  omega

/-- An effective starting-point bound, independently of all residue tests. -/
lemma block_cutoff {k x y : ℕ} (hk : 4 ≤ k) (he : Even k) (hy : 1 < y)
    (heq : x*(x+1) = ∏ i ∈ range k, (y+i)) :
    y ≤ k * ((2*k+1)^k + 2^k + k + 5)^(4^(k/2+1)) := by
  let m := k/2
  have hkm : k = 2*m := by obtain ⟨u,hu⟩ := he; unfold m; omega
  have hm : 1 ≤ m := by omega
  let b := (2*(k:ℤ)+1)^k + 2^k + k + 5
  have hb : 2*(m:ℤ)+4 ≤ b := by
    have h0 : 0 ≤ (2*(k:ℤ)+1)^k := by positivity
    have h1 : 0 ≤ (2:ℤ)^k := by positivity
    unfold b
    omega
  let P : ℤ[X] := ∏ i ∈ range k, (X+C (2*(i:ℤ)))
  let F := C ((2:ℤ)^(k-2)) + P
  have hmon : P.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _
  have hdeg : P.natDegree = k := by
    unfold P
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
    simp only [natDegree_X_add_C,sum_const,card_range,smul_eq_mul,mul_one]
  have hd : F.natDegree ≤ 2*m := by
    refine (natDegree_add_le _ _).trans ?_
    rw [natDegree_C,hdeg]; omega
  have ht : F.coeff (2*m) = 1 := by
    unfold F
    rw [← hkm,coeff_add,coeff_C,if_neg (by omega : k ≠ 0),zero_add,← hdeg]
    exact hmon.coeff_natDegree
  have height (i : ℕ) : |F.coeff i| ≤ b := by
    unfold F b
    rw [coeff_add,coeff_C]
    have hC : |if i=0 then (2:ℤ)^(k-2) else 0| ≤ 2^k := by
      split
      · rw [abs_of_nonneg (by positivity : 0 ≤ (2:ℤ)^(k-2))]
        exact pow_le_pow_right₀ (by decide) (by omega)
      · rw [abs_zero]; positivity
    have hP : |P.coeff i| ≤ (2*(k:ℤ)+1)^k := product_height k i
    exact (abs_add_le _ _).trans (by omega)
  have ev (a : ℤ) : F.eval a = (2:ℤ)^(k-2) + ∏ i ∈ range k, (a+2*(i:ℤ)) := by
    simp only [F,P,eval_add,eval_prod,eval_C,eval_X]
  have neg : F.eval (-1) < 0 := by rw [ev]; exact negative_sample k hk
  have lo : (2*(y:ℤ))^(2*m) ≤ F.eval (2*(y:ℤ)) := by
    rw [ev,← hkm]
    apply le_add_of_nonneg_of_le (by positivity)
    simpa only [prod_const,card_range] using prod_le_prod (s := range k)
      (f := fun _ => 2*(y:ℤ)) (g := fun i : ℕ => 2*(y:ℤ)+2*(i:ℤ))
      (fun _ _ => by positivity) (fun i _ => by omega)
  have sqval : F.eval (2*(y:ℤ)) = ((2:ℤ)^(m-1)*(2*(x:ℤ)+1))^2 := by
    rw [ev]
    have hp : ∏ i ∈ range k, (2*(y:ℤ)+2*(i:ℤ)) = 2^k * ((x:ℤ)*(x+1)) := by
      simp_rw [← mul_add,prod_mul_distrib,prod_const,card_range]
      rw [show (x:ℤ)*(x+1) = ∏ i ∈ range k, ((y:ℤ)+i) by exact_mod_cast heq]
    rw [hp,mul_pow,← pow_mul,show (m-1)*2=k-2 by omega]
    have hpow : (2:ℤ)^k = 2^(k-2)*4 := by
      calc
        _ = (2:ℤ)^(k-2+2) := by rw [Nat.sub_add_cancel (by omega : 2 ≤ k)]
        _ = _ := by rw [pow_add]; ring
    rw [hpow]
    ring
  have bound := square_cutoff hm hb F height hd ht neg _ _ (by omega) lo sqval
  have hm' : m ≤ k := by omega
  have hn : y ≤ m * ((2*k+1)^k + 2^k + k + 5)^(4^(m+1)) := by
    have h : (y:ℤ) ≤ m*b^(4^(m+1)) := by omega
    unfold b at h
    exact_mod_cast h
  exact hn.trans (Nat.mul_le_mul_right _ hm')

theorem main : H1 → H2 → OMA.R_oeis_a064224_R2.H2 := by
  intro h₁ h₂ k hk he hskip x y hx hy hw heq
  rcases le_or_gt y k with h|h
  · exact h₁ k hk he hskip x y hx hy h hw heq
  · exact h₂ k hk he hskip x y hx h (block_cutoff hk he hy heq) hw heq

end OMA.R_oeis_a064224_R2_H2_R2
