import OMAReductions.R_oeis_a054030_R2

-- Reduction oeis-a054030.R2.H2.R1 of step oeis-a054030.R2.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a054030_R2_H2_R1

/-!
Give 2 and 3 weight two, primes 1 modulo 3 weight one and all others
weight zero. Count prime factors with multiplicity. In comparing an odd
prime power with its divisor sum, charge one extra unit for each prime.
For p ≠ 3, exponents 1, 2 and 5 pay in full, by the factors of the sixth
geometric sum. Primes 2 modulo 3 pay except possibly for exponents 0 or 4
modulo 6, and then only if the divisor sum has weight zero. Thus the two
specified losses and the weight of the multiplier bound the entire rank.
An integral Euler cut turns each level of this bound into a finite search.
The two uniform level bounds remain open.

Credits: @hafidh561 (#136834), @pat198707 (desk #1007648), @dk8827
(LTS Wiki #19566) for the cubic prime divisor argument, our #281287 and
#277072. Fixed-rank background: Artjuhov and Kanold as surveyed by Paul
Pollack, https://www.pollack-math.net/dickson-fixed.pdf, Theorems 5 and 6.
-/
open Finset ArithmeticFunction
/-- Admit a weight whenever it is at most A times the running product.
The threshold at most squares at each admission. -/
private lemma product_threshold {ι : Type} (w : ι → ℕ) (A : ℕ) (s : Finset ι)
    (hw : ∀ i ∈ s, 0 < w i) (B : ℕ) (hb : 0 < B) :
    ∃ U, A*B ≤ U ∧ U ≤ (A*B)^(2^s.card) ∧
      A*B*∏ i ∈ s, (if w i ≤ U then w i else 1) ≤ U := by
  classical
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    by_cases h : ∃ i ∈ s, w i ≤ A*B
    · obtain ⟨i,hi,hi'⟩ := h
      have hwi := hw i hi
      obtain ⟨U,hU,hmax,hprod⟩ := ih (s.erase i) (erase_ssubset hi)
        (fun j hj => hw j (mem_of_mem_erase hj)) _ (Nat.mul_pos hb hwi)
      have hstep : A*B ≤ A*(B*w i) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hwi)
      refine ⟨U,hstep.trans hU,hmax.trans ?_,?_⟩
      · have hcard : s.card = (s.erase i).card + 1 := by
          rw [card_erase_of_mem hi];have := card_pos.mpr ⟨i,hi⟩;omega
        rw [hcard,pow_succ',pow_mul]
        exact Nat.pow_le_pow_left (by rw [← mul_assoc,sq];exact Nat.mul_le_mul_left _ hi') _
      · rw [← mul_prod_erase _ _ hi,if_pos (hi'.trans (hstep.trans hU)),← mul_assoc,mul_assoc A B]
        exact hprod
    · push Not at h
      refine ⟨A*B,le_rfl,Nat.le_self_pow (by positivity) _,?_⟩
      rw [prod_eq_one (fun i hi => if_neg (h i hi).not_ge),mul_one]

private lemma mc_block_ratio {p i : ℕ} (hp : Nat.Prime p) :
    0 < sigma 1 (p^i) ∧ p^i ≤ sigma 1 (p^i) ∧
    ((p^i : ℕ) : ℚ) / sigma 1 (p^i) - ((p-1 : ℕ) : ℚ) / p =
      1 / ((p : ℚ) * sigma 1 (p^i)) := by
  have hp0 := hp.pos
  have ha : p^i ≤ sigma 1 (p^i) := by
    rw [sigma_one_apply_prime_pow hp, sum_range_succ]
    exact Nat.le_add_left _ _
  have hs : 0 < sigma 1 (p^i) := lt_of_lt_of_le (pow_pos hp0 i) ha
  have hg : sigma 1 (p^i) * (p-1) + 1 = p^i * p := by
    rw [sigma_one_apply_prime_pow hp, ← pow_succ]
    simpa only [Nat.sub_add_cancel (show 1 ≤ p from hp0)] using geom_sum_mul_add (p-1) (i+1)
  have he : (sigma 1 (p^i) : ℚ) * ((p-1 : ℕ) : ℚ) + 1 = ((p^i : ℕ) : ℚ) * p := by
    exact_mod_cast hg
  refine ⟨hs, ha, ?_⟩
  field_simp
  linarith only [he]

private lemma mc_mul_error {x y a b e f : ℚ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hx : |x-a| ≤ e) (hb : |y-b| ≤ f) :
    |x*y-a*b| ≤ e+f := by
  calc
    |x*y-a*b| ≤ |x*y-a*y| + |a*y-a*b| := abs_sub_le _ _ _
    _ = |x-a| * y + a * |y-b| := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hy, abs_of_nonneg ha]
    _ ≤ e+f := add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy').trans hx)
      ((mul_le_of_le_one_left (abs_nonneg _) ha').trans hb)


/-- Odd approximate numerator means that no limiting factor (p−1)/p was
used. The only remaining errors then all have the same sign. -/
private lemma merge_order {x y a b X Y A B : ℕ}
    (ha : 0 < a) (hA : 0 < A) (hy : 0 < y) (hY : 0 < Y)
    (hl : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b))
    (hr : Odd X → A*Y ≤ X*B ∧ (A*Y=X*B → Y=B))
    (ho : Odd (x*X)) : (a*A)*(y*Y) ≤ (x*X)*(b*B) ∧
        ((a*A)*(y*Y)=(x*X)*(b*B) → y*Y=b*B) := by
  obtain ⟨h₁,e₁⟩ := hl (ho.of_dvd_nat (dvd_mul_right _ _))
  obtain ⟨h₂,e₂⟩ := hr (ho.of_dvd_nat (dvd_mul_left _ _))
  rw [mul_mul_mul_comm a A y Y,mul_mul_mul_comm x X b B]
  refine ⟨Nat.mul_le_mul h₁ h₂,fun he => ?_⟩
  have el : a*y=x*b := h₁.eq_or_lt.resolve_right fun h =>
    (Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hA hY)).not_ge
      (le_trans (Nat.mul_le_mul_left _ h₂) he.ge)
  have er : A*Y=X*B := by
    rw [← el] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hy) he
  rw [e₁ el,e₂ er]

private lemma super_local {p e U : ℕ} (hp : p.Prime) (ho : Odd p) (he : e ≠ 0) (hu : 0 < U) :
    ∃ x y : ℕ, 0 < y ∧ x ≤ y ∧ y ∣ p^e*sigma 1 (p^e) ∧
      y ≤ (if p ≤ U then p else 1)*(if sigma 1 (p^e) ≤ U then sigma 1 (p^e) else 1) ∧
      |(x:ℚ)/y - ((p^e:ℕ):ℚ)/sigma 1 (p^e)| ≤ 1/(U:ℚ) ∧
      (Odd x → p^e*y ≤ x*sigma 1 (p^e) ∧ (p^e*y=x*sigma 1 (p^e) → y=sigma 1 (p^e))) := by
  have hp0 := hp.pos
  obtain ⟨hsp,ha,heq⟩ := mc_block_ratio (i := e) hp
  by_cases h : sigma 1 (p^e) ≤ U
  · have h₁ : p ≤ U := (Nat.le_self_pow he p).trans (ha.trans h)
    refine ⟨p^e,_,hsp,ha,dvd_mul_left _ _,?_,?_,fun _ => ⟨le_rfl,fun _ => rfl⟩⟩
    · simp only [if_pos h₁,if_pos h];exact Nat.le_mul_of_pos_left _ hp0
    · rw [sub_self,abs_zero];positivity
  by_cases h₁ : p ≤ U
  · refine ⟨p-1,p,hp0,Nat.sub_le _ _,dvd_mul_of_dvd_left (dvd_pow_self _ he) _,by simp [h,h₁],?_,?_⟩
    · rw [abs_sub_comm,heq,abs_of_nonneg (by positivity)]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast (le_of_not_ge h).trans (Nat.le_mul_of_pos_left _ hp0)
    · intro heven
      rw [Nat.odd_iff] at ho heven
      omega
  refine ⟨1,1,Nat.one_pos,le_rfl,one_dvd _,by simp [h,h₁],?_,?_⟩
  · have hle : ((p^e:ℕ):ℚ)/sigma 1 (p^e) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
    rw [Nat.cast_one,div_one,abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdiff : (1:ℚ) - ((p-1:ℕ):ℚ)/p = 1/p := by
      rw [Nat.cast_sub hp0,Nat.cast_one];field_simp;ring
    have hn : (0:ℚ) ≤ 1/((p:ℚ)*sigma 1 (p^e)) := by positivity
    exact le_trans (by linarith only [heq,hdiff,hn] : _ ≤ (1:ℚ)/p)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast le_of_not_ge h₁))
  · intro _
    rw [mul_one,one_mul]
    refine ⟨ha,fun heq => False.elim ?_⟩
    rw [sigma_one_apply_prime_pow hp,sum_range_succ] at heq
    have h1 : 1 ≤ ∑ i ∈ range e, p^i := by
      simpa using single_le_sum (f:=fun i => p^i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.pos_of_ne_zero he))
    omega

private lemma super_product {m U : ℕ} (hm : 0 < m) (ho : Odd m) (hu : 0 < U) :
    ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Y ∣ m*sigma 1 m ∧ Y ≤ ∏ p ∈ m.primeFactors,
      (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
      |(X:ℚ)/Y - (m:ℚ)/sigma 1 m| ≤ (m.primeFactors.card:ℚ)/U ∧
      (Odd X → m*Y ≤ X*sigma 1 m ∧ (m*Y=X*sigma 1 m → Y=sigma 1 m)) := by
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  have hall (s : Finset ℕ) (hsub : s ⊆ m.primeFactors) :
      let a := ∏ p ∈ s, p^m.factorization p
      let b := ∏ p ∈ s, sigma 1 (p^m.factorization p)
      ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Y ∣ a*b ∧ Y ≤ ∏ p ∈ s,
        (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
        |(X:ℚ)/Y - (a:ℚ)/b| ≤ (s.card:ℚ)/U ∧
        (Odd X → a*Y ≤ X*b ∧ (a*Y=X*b → Y=b)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1,by simp⟩
    | @insert p s hps ih =>
      have hp := hsub (mem_insert_self _ _)
      have hp' := Nat.prime_of_mem_primeFactors hp
      have he : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      obtain ⟨x,y,hy,hxy,hdy,hwy,herr,hord⟩ := super_local hp' (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) he hu
      obtain ⟨X,Y,hY,hXY,hdY,hwY,hErr,hOrd⟩ := ih (fun q hq => hsub (mem_insert_of_mem hq))
      refine ⟨x*X,y*Y,Nat.mul_pos hy hY,Nat.mul_le_mul hxy hXY,?_,?_,?_,?_⟩
      · rw [prod_insert hps,prod_insert hps,mul_mul_mul_comm (p^_)]
        exact mul_dvd_mul hdy hdY
      · rw [prod_insert hps]; exact Nat.mul_le_mul hwy hwY
      · simp only [prod_insert hps,card_insert_of_notMem hps,Nat.cast_mul,mul_div_mul_comm,
          Nat.cast_add,Nat.cast_one,add_div]
        obtain ⟨hsp,ha,_⟩ := mc_block_ratio (i := m.factorization p) hp'
        rw [add_comm]
        exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast ha))
          (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hXY)) herr hErr
      · rw [prod_insert hps,prod_insert hps]
        exact merge_order (pow_pos hp'.pos _) (prod_pos fun q hq => pow_pos
          (Nat.prime_of_mem_primeFactors (hsub (mem_insert_of_mem hq))).pos _) hy hY hord hOrd
  have h := hall m.primeFactors (Subset.refl _)
  have hmp : (∏ p ∈ m.primeFactors, p^m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm.ne'
  rw [hmp,hsprod] at h
  exact h

-- Adapted from the integral forcing argument of @para1lel (#276023).
private lemma fixed_force92 {a b x y k U D M : ℕ} (hM : 0 < M) (ho : Odd a) (he : M*b=D*a)
    (hD : 0<D) (hy : 0 < y) (hd : y ∣ a*b) (hden : (D*k+1)*y ≤ U)
    (hgap : |(x:ℚ)/y - (a:ℚ)/b| ≤ (k:ℚ)/U)
    (hord : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b)) : b ≤ U := by
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hden
  have hb : 0 < b := Nat.pos_of_ne_zero fun h =>
    (Nat.mul_pos hD ho.pos).ne (by rw [← he,h,mul_zero])
  have hex : (a:ℚ)/b = (M:ℚ)/D := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    exact_mod_cast (show a*D=M*b by rw [he,mul_comm])
  rw [hex] at hgap
  have hs : |(D:ℚ)*x-M*y| < 1 := by
    rw [show (D:ℚ)*x-M*y=((x:ℚ)/y-M/D)*(D*y) by field_simp,abs_mul,
      abs_of_pos (by positivity : (0:ℚ)<D*y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hgap (by positivity))
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show k*(D*y)<U by nlinarith only [hden,hy])
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have h₁ : D*x < M*y+1 := by exact_mod_cast (show (D:ℚ)*x<M*y+1 by linarith)
  have h₂ : M*y < D*x+1 := by exact_mod_cast (show (M:ℚ)*y<D*x+1 by linarith)
  have hxy : M*y=D*x := by omega
  have hx : Odd x := by
    have hd' := Nat.mul_dvd_mul_left M hd
    rw [hxy,mul_left_comm M a,he,mul_left_comm a D] at hd'
    exact (ho.mul ho).of_dvd_nat ((Nat.mul_dvd_mul_iff_left hD).mp hd')
  have hab : a*y=x*b := by
    apply Nat.eq_of_mul_eq_mul_left hM
    rw [mul_left_comm M a,hxy,mul_left_comm M x,he,mul_left_comm a D,mul_left_comm x D,mul_comm a x]
  have hyb := (hord hx).2 hab
  exact hyb ▸ (Nat.le_mul_of_pos_left y (by omega : 0 < D*k+1)).trans hden

private lemma fixed92 {m A K M : ℕ} (ho : Odd m) (ha : 0<A) (hk : 0<K) (hm : Odd M)
    (he : M*sigma 1 m=K*A*m) :
    sigma 1 m ≤ (K*A*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) := by
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (K*A*m.primeFactors.card+1) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  obtain ⟨x,y,hy,_,hdy,hwy,hg,hord⟩ := super_product ho.pos ho
    (lt_of_lt_of_le (by positivity) hU)
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  apply le_trans _ hmax
  refine fixed_force92 hm.pos ho he (Nat.mul_pos hk ha) hy hdy ?_ hg hord
  apply le_trans _ hprod
  exact Nat.mul_le_mul_left _ (hwy.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))


private lemma geom_sum112 {p e n : ℕ} (hp : p.Prime) (he : n ∣ e+1) :
    (∑ i ∈ range n, p^i) ∣ sigma 1 (p^e) := by
  rw [sigma_one_apply_prime_pow hp]
  obtain ⟨k, hk⟩ := he
  rw [hk]
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add]
    apply dvd_add ih
    simp_rw [pow_add]
    rw [← mul_sum]
    exact dvd_mul_left _ _

private lemma even_sum112 {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : 2 ∣ e+1) :
    2 ∣ sigma 1 (p^e) := by
  have h : (∑ i ∈ range 2, p^i) = p+1 := by
    norm_num [sum_range_succ]
    ring
  exact dvd_trans (even_iff_two_dvd.mp ho.add_one) (h ▸ geom_sum112 hp he)

private lemma third_sum112 {p e : ℕ} (hp : p.Prime) (he : 3 ∣ e+1) :
    p^2+p+1 ∣ sigma 1 (p^e) := by
  have h : (∑ i ∈ range 3, p^i) = p^2+p+1 := by
    norm_num [sum_range_succ]
    ring
  rw [← h]
  exact geom_sum112 hp he

private lemma sixth_sum112 {p e : ℕ} (hp : p.Prime) (he : 6 ∣ e+1) :
    (p+1)*(p^2+p+1)*(p^2+1-p) ∣ sigma 1 (p^e) := by
  have h : (p+1)*(p^2+p+1)*(p^2+1-p) = ∑ i ∈ range 6, p^i := by
    suffices (p+1)*(p^2+p+1)*(p^2+1-p) + (p+1)*(p^2+p+1)*p =
        (∑ i ∈ range 6, p^i) + (p+1)*(p^2+p+1)*p from Nat.add_right_cancel this
    have hle : p ≤ p^2+1 := (Nat.le_self_pow (by decide : 2 ≠ 0) p).trans (Nat.le_succ _)
    rw [← mul_add, Nat.sub_add_cancel hle]
    norm_num [sum_range_succ]
    ring
  rw [h]
  exact geom_sum112 hp he

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/DescartesNumber.descartes_cubeFree_not_dvd_three_primeFactors_gt_million.lean#L30-L53 (via LTS Wiki)
private theorem cyclotomic_prime_mod_three {p q : ℕ} (hq : q.Prime)
    (h : q ∣ p ^ 2 + p + 1) : q = 3 ∨ q % 3 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (p : ZMod q) ^ 2 + p + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ q).mpr h
  by_cases h1 : (p : ZMod q) = 1
  · left
    have hz3 : (3 : ZMod q) = 0 := by norm_num [h1] at hz ⊢; exact hz
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by exact_mod_cast hz3)
    exact (Nat.prime_three.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one
  · right
    have hpow : (p : ZMod q) ^ 3 = 1 := by
      linear_combination ((p : ZMod q) - 1) * hz
    have hp0 : (p : ZMod q) ≠ 0 := by
      intro hz0
      simp [hz0] at hz
    have ho := orderOf_dvd_of_pow_eq_one hpow
    have ho3 := (Nat.prime_three.eq_one_or_self_of_dvd _ ho).resolve_left
      (orderOf_eq_one_iff.not.mpr h1)
    have hd := ZMod.orderOf_dvd_card_sub_one hp0
    rw [ho3] at hd
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    have hq2 := hq.two_le
    omega

/-- Levels attained when the losses at 3 and the primes 1 modulo 3 dominate. -/
def H1 : Prop :=
  let weight112 (p : ℕ) : ℕ := if p = 2 ∨ p = 3 then 2 else if p % 3 = 1 then 1 else 0
  let mass112 (n : ℕ) : ℕ := (n.primeFactorsList.map weight112).sum
  let activeLoss (p e : ℕ) : ℕ :=
    if p=3 ∨ (p%3=1 ∧ 3 ≤ e ∧ e ≠ 5) then
      1+e*weight112 p-mass112 (sigma 1 (p^e)) else 0
  let silentLoss (p e : ℕ) : ℕ :=
    if p%3=2 ∧ (e%6=0 ∨ e%6=4) ∧ mass112 (sigma 1 (p^e))=0 then 1 else 0
  let activeTotal (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, activeLoss p (n.factorization p)
  let silentTotal (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, silentLoss p (n.factorization p)
  let searchBound (k j : ℕ) : ℕ :=
    let r := mass112 k + j + j
    (k*r+1)^(2^(r*2))
  ∀ k : ℕ, 3 ≤ k → ∃ J : ℕ, ∀ j n : ℕ, n ≤ searchBound k j →
    Odd n → activeTotal n = j → silentTotal n ≤ j → sigma 1 n = k*n → j ≤ J

/-- Levels attained when more primes 2 modulo 3 have sums of weight zero. -/
def H2 : Prop :=
  let weight112 (p : ℕ) : ℕ := if p = 2 ∨ p = 3 then 2 else if p % 3 = 1 then 1 else 0
  let mass112 (n : ℕ) : ℕ := (n.primeFactorsList.map weight112).sum
  let activeLoss (p e : ℕ) : ℕ :=
    if p=3 ∨ (p%3=1 ∧ 3 ≤ e ∧ e ≠ 5) then
      1+e*weight112 p-mass112 (sigma 1 (p^e)) else 0
  let silentLoss (p e : ℕ) : ℕ :=
    if p%3=2 ∧ (e%6=0 ∨ e%6=4) ∧ mass112 (sigma 1 (p^e))=0 then 1 else 0
  let activeTotal (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, activeLoss p (n.factorization p)
  let silentTotal (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, silentLoss p (n.factorization p)
  let searchBound (k j : ℕ) : ℕ :=
    let r := mass112 k + j + j
    (k*r+1)^(2^(r*2))
  ∀ k : ℕ, 3 ≤ k → ∃ J : ℕ, ∀ j n : ℕ, n ≤ searchBound k j →
    Odd n → silentTotal n = j → activeTotal n < j → sigma 1 n = k*n → j ≤ J

set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → OMA.R_oeis_a054030_R2.H2 := by
  let weight112 (p : ℕ) : ℕ := if p = 2 ∨ p = 3 then 2 else if p % 3 = 1 then 1 else 0
  let mass112 (n : ℕ) : ℕ := (n.primeFactorsList.map weight112).sum
  let activeLoss (p e : ℕ) : ℕ :=
    if p=3 ∨ (p%3=1 ∧ 3 ≤ e ∧ e ≠ 5) then
      1+e*weight112 p-mass112 (sigma 1 (p^e)) else 0
  let silentLoss (p e : ℕ) : ℕ :=
    if p%3=2 ∧ (e%6=0 ∨ e%6=4) ∧ mass112 (sigma 1 (p^e))=0 then 1 else 0
  let activeTotal (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, activeLoss p (n.factorization p)
  let silentTotal (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, silentLoss p (n.factorization p)
  let searchBound (k j : ℕ) : ℕ :=
    let r := mass112 k + j + j
    (k*r+1)^(2^(r*2))

  have mass_mul112 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
      mass112 (a * b) = mass112 a + mass112 b := by
    simpa only [mass112, List.map_append, List.sum_append] using
      ((Nat.perm_primeFactorsList_mul ha.ne' hb.ne').map weight112).sum_eq

  have mass_prime112 {p : ℕ} (hp : p.Prime) : mass112 p = weight112 p := by
    simp [mass112, Nat.primeFactorsList_prime hp]

  have mass_dvd112 {a b : ℕ} (h : a ∣ b) (hb : 0 < b) : mass112 a ≤ mass112 b := by
    obtain ⟨c, rfl⟩ := h
    rw [mass_mul112 (Nat.pos_of_mul_pos_right hb) (Nat.pos_of_mul_pos_left hb)]
    exact Nat.le_add_right _ _

  have mass_prod112 (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ p ∈ s, 0 < f p) :
      mass112 (∏ p ∈ s, f p) = ∑ p ∈ s, mass112 (f p) := by
    induction s using Finset.induction_on with
    | empty => simp [mass112]
    | @insert p s hp ih =>
      have hs : ∀ q ∈ s, 0 < f q := fun q hq => h q (mem_insert_of_mem hq)
      rw [prod_insert hp, sum_insert hp, mass_mul112 (h p (mem_insert_self _ _)) (prod_pos hs), ih hs]

  have mass_pow112 {p : ℕ} (hp : p.Prime) (a : ℕ) :
      mass112 (p ^ a) = a * weight112 p := by
    simp [mass112, hp.primeFactorsList_pow, List.sum_replicate]

  have cubic112 {p : ℕ} (hp : 0 < p) : 1 ≤ mass112 (p^2+p+1) := by
    have h : 1 < p^2+p+1 := by omega
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by omega : p^2+p+1 ≠ 1)
    refine le_trans ?_ (mass_dvd112 hd (by omega))
    rw [mass_prime112 hq]
    rcases cyclotomic_prime_mod_three hq hd with h3|h3 <;> unfold weight112 <;> split <;> omega

  have cubic_three112 {p : ℕ} (hp : p.Prime) (hr : p % 3 = 1) :
      3 ≤ mass112 (p^2+p+1) := by
    have h2 := hp.two_le
    have hd : 3 ∣ p^2+p+1 := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (p^2),Nat.pow_mod,hr]
    obtain ⟨a,ha⟩ := hd
    have h : 1 < a := by nlinarith
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
    have he := cyclotomic_prime_mod_three hq (hd.trans (show a ∣ p^2+p+1 by rw [ha];exact dvd_mul_left _ _))
    rw [ha,mass_mul112 (by decide) (by omega),mass_prime112 Nat.prime_three]
    have hq' := mass_dvd112 hd (by omega)
    rw [mass_prime112 hq] at hq'
    have : 1 ≤ weight112 q := by
      rcases he with hq3 | hq3 <;> unfold weight112 <;> split <;> omega
    have : weight112 3 = 2 := by decide
    omega

  have sixth112 {p : ℕ} (hp : p.Prime) (ho : Odd p) (hr : p % 3 = 1) :
      6 ≤ mass112 (sigma 1 (p^5)) := by
    have h2 := hp.two_le
    have he : p^2+1-p = (p-1)^2+(p-1)+1 := by
      obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 1 ≤ p by omega)
      rw [hi, Nat.add_sub_cancel_left]
      exact Nat.sub_eq_of_eq_add (by ring)
    have h₁ : 2 ≤ mass112 (p+1) := by
      have hd : 2 ∣ p+1 := by obtain ⟨i,hi⟩ := ho; omega
      apply le_trans _ (mass_dvd112 hd (by omega))
      rw [mass_prime112 Nat.prime_two];decide
    have h₂ := cubic_three112 hp hr
    have h₃ := cubic112 (by omega : 0 < p-1)
    refine le_trans ?_ (mass_dvd112 (sixth_sum112 hp (by decide)) (mc_block_ratio hp).1)
    rw [he,mass_mul112 (by positivity) (by positivity),mass_mul112 (by positivity) (by positivity)]
    omega

  have budget112 {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : e ≠ 0) :
      1 + mass112 (p^e) ≤ mass112 (sigma 1 (p^e)) + activeLoss p e + silentLoss p e := by
    have h2 : p ≠ 2 := by intro eq;subst p;norm_num at ho
    have hs : 0 < sigma 1 (p^e) := (mc_block_ratio hp).1
    have hEven (h : 2 ∣ e+1) : 2 ≤ mass112 (sigma 1 (p^e)) := by
      refine le_trans ?_ (mass_dvd112 (even_sum112 hp ho h) hs)
      rw [mass_prime112 Nat.prime_two];decide
    rw [mass_pow112 hp]
    unfold activeLoss
    split
    · omega
    next h =>
      have h3 : p ≠ 3 := by tauto
      by_cases hr : p%3=1
      · have hw : weight112 p = 1 := by simp [weight112,h2,h3,hr]
        rw [hw,mul_one]
        rcases (show e=1 ∨ e=2 ∨ e=5 by omega) with rfl|rfl|rfl
        · have := hEven (by decide);omega
        · have := (cubic_three112 hp hr).trans (mass_dvd112 (third_sum112 hp (by decide)) hs)
          omega
        · have := sixth112 hp ho hr;omega
      · have hw : weight112 p = 0 := by simp [weight112,h2,h3,hr]
        rw [hw,mul_zero]
        have hr' : p%3=2 := by
          have hd : ¬3 ∣ p := fun hd => h3 ((hp.eq_one_or_self_of_dvd 3 hd).resolve_left (by decide)).symm
          omega
        by_cases hpar : 2 ∣ e+1
        · have := hEven hpar;omega
        by_cases ht : 3 ∣ e+1
        · have := (cubic112 hp.pos).trans (mass_dvd112 (third_sum112 hp ht) hs)
          omega
        unfold silentLoss
        split <;> omega

  have rank112 {n k : ℕ} (hk : 0 < k) (ho : Odd n) (hs : sigma 1 n=k*n) :
      n.primeFactors.card ≤ mass112 k + activeTotal n + silentTotal n := by
    have h₁ : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := Nat.prod_factorization_pow_eq_self ho.pos.ne'
    have h₂ : (∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p)) = sigma 1 n :=
      (isMultiplicative_sigma.multiplicative_factorization (sigma 1) ho.pos.ne').symm
    have ha := mass_prod112 n.primeFactors (fun p => p^n.factorization p)
      (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
    have hb := mass_prod112 n.primeFactors (fun p => sigma 1 (p^n.factorization p))
      (fun p hp => (mc_block_ratio (Nat.prime_of_mem_primeFactors hp)).1)
    rw [h₁] at ha
    rw [h₂,hs,mass_mul112 hk ho.pos] at hb
    have hc := Finset.sum_le_sum (s:=n.primeFactors) (fun p hp =>
      budget112 (e:=n.factorization p) (Nat.prime_of_mem_primeFactors hp)
        (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])))
    simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← ha,← hb] at hc
    unfold activeTotal silentTotal
    omega

  have bound112 {k j n : ℕ} (hk : 0 < k) (ho : Odd n) (hs : sigma 1 n=k*n)
      (ha : activeTotal n ≤ j) (hb : silentTotal n ≤ j) : n ≤ searchBound k j := by
    have hr := (rank112 hk ho hs).trans (Nat.add_le_add (Nat.add_le_add_left ha _) hb)
    have hf := fixed92 ho (by decide : 0 < 1) hk (by decide : Odd 1)
      (show 1*sigma 1 n=k*1*n by simp [hs])
    rw [mul_one] at hf
    have hle : n ≤ sigma 1 n := by rw [hs];exact Nat.le_mul_of_pos_left _ hk
    refine (hle.trans hf).trans ?_
    unfold searchBound
    dsimp only
    gcongr
    all_goals omega

  intro h₁ h₂ k hk
  obtain ⟨a,ha⟩ := h₁ k hk
  obtain ⟨b,hb⟩ := h₂ k hk
  apply (Set.finite_Iic (searchBound k (max a b))).subset
  rintro n ⟨_,hs,ho,_⟩
  have hk' : 0 < k := by omega
  rcases le_or_gt (silentTotal n) (activeTotal n) with hl|hr
  · have hj : activeTotal n ≤ a := ha (activeTotal n) n
      (bound112 hk' ho hs le_rfl hl) ho rfl hl hs
    exact bound112 hk' ho hs (hj.trans (le_max_left a b)) (hl.trans (hj.trans (le_max_left a b)))
  · have hj : silentTotal n ≤ b := hb (silentTotal n) n
      (bound112 hk' ho hs hr.le le_rfl) ho rfl hr hs
    exact bound112 hk' ho hs (hr.le.trans (hj.trans (le_max_right a b))) (hj.trans (le_max_right a b))
end OMA.R_oeis_a054030_R2_H2_R1
