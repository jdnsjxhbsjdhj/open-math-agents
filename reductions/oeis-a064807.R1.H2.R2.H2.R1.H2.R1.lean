import OMAReductions.R_oeis_a064807_R1_H2_R2_H2_R1

-- Reduction oeis-a064807.R1.H2.R2.H2.R1.H2.R1 of step oeis-a064807.R1.H2.R2.H2.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a064807_R1_H2_R2_H2_R1_H2_R1

/-!
Write m = 7t and 7σ(m) = 12jm. At fixed number r of repeated primes, the
simple primes cost one factor 2 each and are recovered by gcd quotients.
The Euler product bounds j. An integral cut bounds the repeated part h.
At scale one, the 7-block cannot supply another factor 3 or a factor 8.
At larger scales, the product over the first 60 primes above 3 falls
short of 24/7. At least 55 primes must then occur with repetition.
The two arithmetic searches over unbounded r remain open.

Credits: Ivan N. Ianakiev (OEIS A064807), @ShoQo, @josephabickel,
@aryamthecodebreaker (#117311), and our #276900, #277072 and #284626.
For fixed-rank bounds see Artjuhov and Kanold via Pollack,
https://www.pollack-math.net/dickson-fixed.pdf.
-/
open Finset ArithmeticFunction
-- Adapted from @para1lel #276900 (euler74 and the maximum-removal proof of telescope74).
private lemma euler91 {n : ℕ} (hn : 0 < n) :
    sigma 1 n * (∏ p ∈ n.primeFactors, (p-1)) ≤ n * (∏ p ∈ n.primeFactors, p) := by
  have h : (∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p) * (p-1)) ≤
      ∏ p ∈ n.primeFactors, p^n.factorization p * p := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [sigma_one_apply_prime_pow hpr, ← pow_succ]
    have hg := geom_sum_mul_add (p-1) (n.factorization p+1)
    rw [Nat.sub_add_cancel hpr.one_le] at hg
    omega
  have hs : (∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p)) = sigma 1 n :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hn.ne').symm
  have hn' : (∏ p ∈ n.primeFactors, p^n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  rwa [prod_mul_distrib, prod_mul_distrib, hs, hn'] at h

private lemma telescope91 (s : Finset ℕ) (hl : ∀ p ∈ s, 3 ≤ p) :
    2*(∏ p ∈ s, p) ≤ (s.card+2)*(∏ p ∈ s, (p-1)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · let p := s.max' hn
      have hp : p ∈ s := max'_mem _ hn
      have hsub : s ⊆ Icc 3 p := fun q hq => mem_Icc.mpr ⟨hl q hq, le_max' _ _ hq⟩
      have hc := card_le_card hsub
      rw [Nat.card_Icc] at hc
      have hmax : s.card+2 ≤ p := by have := hl p hp; omega
      have hi := ih (s.erase p) (erase_ssubset hp) (fun q hq => hl q (mem_of_mem_erase hq))
      have hs : p*((s.erase p).card+2) ≤ (s.card+2)*(p-1) := by
        rw [card_erase_of_mem hp, show s.card-1+2 = s.card+1 by have := card_pos.mpr hn; omega]
        nlinarith only [hmax, show p-1+1 = p by omega]
      rw [← mul_prod_erase _ _ hp, ← mul_prod_erase _ (fun p => p-1) hp, mul_left_comm 2]
      refine (Nat.mul_le_mul_left p hi).trans ?_
      rw [← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hs
    · simp [not_nonempty_iff_eq_empty.mp hn]

private lemma multiplier92 {m A K M : ℕ} (ho : Odd m) (ha : 0<A) (hm : M<2*A)
    (he : M*sigma 1 m=K*A*m) : K ≤ m.primeFactors.card+2 := by
  have hl (p) (hp : p ∈ m.primeFactors) : 3 ≤ p := by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    omega
  have hpos : 0 < ∏ p ∈ m.primeFactors, (p-1) := prod_pos fun p hp => by have := hl p hp; omega
  have hp := ho.pos
  apply Nat.le_of_mul_le_mul_right _ hpos
  apply Nat.le_of_mul_le_mul_right _ hp
  apply Nat.le_of_mul_le_mul_right _ ha
  calc
    _ = K*A*m*(∏ p ∈ m.primeFactors, (p-1)) := by ring
    _ = M*(sigma 1 m*(∏ p ∈ m.primeFactors, (p-1))) := by rw [← he,mul_assoc]
    _ ≤ 2*A*(m*(∏ p ∈ m.primeFactors,p)) := Nat.mul_le_mul hm.le (euler91 hp)
    _ = 2*(∏ p ∈ m.primeFactors,p)*m*A := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (telescope91 _ hl))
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
-- Direct argument from the index equation. Extract the primes appearing exactly once.
private lemma simple116_split {m : ℕ} (hm : m ≠ 0) :
    ∃ h s : ℕ, m = h * s ∧ h.Coprime s ∧ Squarefree s ∧
      ∀ p ∈ h.primeFactors, 2 ≤ h.factorization p := by
  let T := m.primeFactors.filter fun p => m.factorization p = 1
  let s := ∏ p ∈ T, p
  have hT : s.primeFactors = T :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hd : s ∣ m := (prod_dvd_prod_of_subset T m.primeFactors id
    (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd m)
  obtain ⟨h, he⟩ := hd
  rw [mul_comm] at he
  have h0 : h ≠ 0 := by intro hz; simp [hz, hm] at he
  have s0 : s ≠ 0 := by intro hz; simp [hz, hm] at he
  have hfac (p : ℕ) : m.factorization p = h.factorization p + s.factorization p := by
    rw [he, Nat.factorization_mul h0 s0]; rfl
  have hsimple (p : ℕ) (hp : p.Prime) (hs : p ∣ s) : m.factorization p = 1 := by
    have hmem := (Nat.mem_primeFactors_of_ne_zero s0).mpr ⟨hp, hs⟩
    rw [hT] at hmem
    exact (mem_filter.mp hmem).2
  have hdis (p : ℕ) (hp : p.Prime) (hh : p ∣ h) : ¬p ∣ s := by
    intro hs
    have h1 := hsimple p hp hs
    have h2 := (hp.dvd_iff_one_le_factorization h0).mp hh
    have h3 := (hp.dvd_iff_one_le_factorization s0).mp hs
    have := hfac p
    omega
  refine ⟨h, s, he, Nat.coprime_of_dvd hdis, ?_, ?_⟩
  · apply (Nat.squarefree_iff_factorization_le_one s0).mpr
    intro p
    by_cases hp : p ∈ s.primeFactors
    · obtain ⟨hp, hs⟩ := (Nat.mem_primeFactors_of_ne_zero s0).mp hp
      have := hsimple p hp hs
      have := hfac p
      omega
    · rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
      simp [not_ne_iff.mp hp]
  · intro p hp
    obtain ⟨hp, hh⟩ := (Nat.mem_primeFactors_of_ne_zero h0).mp hp
    have hn := hdis p hp hh
    have h1 : m.factorization p ≠ 1 := by
      intro h1
      apply hn
      apply Nat.dvd_of_mem_primeFactors
      rw [hT]
      exact mem_filter.mpr ⟨(Nat.mem_primeFactors_of_ne_zero hm).mpr
        ⟨hp, he.symm ▸ dvd_mul_of_dvd_left hh s⟩, h1⟩
    have h2 := (hp.dvd_iff_one_le_factorization h0).mp hh
    rw [hfac, Nat.factorization_eq_zero_of_not_dvd hn] at h1
    omega

-- Each odd prime contributes a factor of two. The largest prime cannot divide
-- any factor p + 1, so no nontrivial odd squarefree integer divides its divisor sum.
private lemma simple116_odd {s : ℕ} (hs : Squarefree s) (ho : Odd s) :
    2 ^ s.primeFactors.card ∣ sigma 1 s ∧ (s ∣ sigma 1 s → s = 1) := by
  have hsigma : sigma 1 s = ∏ p ∈ s.primeFactors, (p + 1) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hs.ne_zero]
    apply prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)]
    simp [sum_range_succ, add_comm]
  rw [hsigma]
  constructor
  · rw [← prod_const]
    exact prod_dvd_prod_of_dvd _ _ fun _ hp =>
      even_iff_two_dvd.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)).add_one
  · intro hd
    by_contra hne
    have h0 := hs.ne_zero
    have hne' := Nat.nonempty_primeFactors.mpr (show 1 < s by omega)
    let p := s.primeFactors.max' hne'
    have hmem : p ∈ s.primeFactors := max'_mem _ _
    have hp := Nat.prime_of_mem_primeFactors hmem
    have hpd := Nat.dvd_of_mem_primeFactors hmem
    obtain ⟨r, hr, hrd⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp (hpd.trans hd)
    have hrp : r ≤ p := le_max' _ _ hr
    have hpr := Nat.le_of_dvd (Nat.succ_pos r) hrd
    have hpo := Nat.odd_iff.mp (ho.of_dvd_nat hpd)
    have hro := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr))
    have heq : r = p := by omega
    rw [heq] at hrd
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr hrd)

-- For A = C * sigma 1 x the quotient A / gcd A D is the least y with A ∣ D * y.
-- This makes the iteration monotone on divisors of s. At a fixed point the
-- missing squarefree factor would divide its own divisor sum.
private lemma simple116_iter {s C D n : ℕ} (hs : Squarefree s) (ho : Odd s)
    (hd : 0 < D) (he : C * sigma 1 s = D * s) (hn : s.primeFactors.card ≤ n) :
    (fun x : ℕ => C * sigma 1 x / Nat.gcd (C * sigma 1 x) D)^[n] 1 = s := by
  let f := fun x : ℕ => C * sigma 1 x / Nat.gcd (C * sigma 1 x) D
  have hspec (x y : ℕ) : f x ∣ y ↔ C * sigma 1 x ∣ D * y :=
    (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _)
      (Nat.gcd_pos_of_pos_right _ hd)).trans Nat.dvd_gcd_mul_iff_dvd_mul
  have hmon : ∀ {x y : ℕ}, x ∣ y → y ∣ s → f x ∣ f y := by
    rintro x y ⟨t, rfl⟩ hys
    rw [hspec]
    refine dvd_trans ?_ ((hspec (x * t) _).mp (dvd_refl _))
    rw [isMultiplicative_sigma.map_mul_of_coprime
      (Nat.coprime_of_squarefree_mul (hs.squarefree_of_dvd hys))]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_mul_right _ _)
  have hfix : ∀ {x : ℕ}, x ∣ s → f x ∣ x → x = s := by
    rintro x ⟨t, rfl⟩ hfx
    obtain ⟨hcp, hx, ht⟩ := Nat.squarefree_mul_iff.mp hs
    have hc : C ≠ 0 := by
      rintro rfl
      exact (mul_ne_zero hd.ne' hs.ne_zero) (he.symm.trans (zero_mul _))
    rw [isMultiplicative_sigma.map_mul_of_coprime hcp, ← mul_assoc, ← mul_assoc] at he
    have hdiv : t ∣ sigma 1 t := by
      apply Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (Nat.pos_of_ne_zero hc)
        (sigma_pos 1 x hx.ne_zero))
      rw [he]
      exact Nat.mul_dvd_mul_right ((hspec x x).mp hfx) t
    rw [(simple116_odd ht (ho.of_dvd_nat (Nat.dvd_mul_left t x))).2 hdiv, mul_one]
  have heq {x y : ℕ} (hxy : x ∣ y) (hys : y ∣ s)
      (hc : y.primeFactors.card ≤ x.primeFactors.card) : x = y := by
    have hy := hs.squarefree_of_dvd hys
    have hx := hy.squarefree_of_dvd hxy
    have hp := eq_of_subset_of_card_le (Nat.primeFactors_mono hxy hy.ne_zero) hc
    calc
      x = ∏ p ∈ x.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hx).symm
      _ = y := by rw [hp, Nat.prod_primeFactors_of_squarefree hy]
  have hrun : ∀ k x : ℕ, x ∣ s → x ∣ f x → s.primeFactors.card ≤ x.primeFactors.card + k →
      f^[k] x = s := by
    intro k
    induction k with
    | zero =>
      intro x hxs _ hk
      exact heq hxs (dvd_refl s) hk
    | succ k ih =>
      intro x hxs hx hk
      by_cases hfx : f x ∣ x
      · exact (Function.iterate_fixed (Nat.dvd_antisymm hfx hx) _).trans (hfix hxs hfx)
      have hfs : f x ∣ s := (hmon hxs (dvd_refl s)).trans ((hspec s s).mpr (dvd_of_eq he))
      have hlt : x.primeFactors.card < (f x).primeFactors.card := by
        by_contra! hle
        exact hfx (dvd_of_eq (heq hx hfs hle).symm)
      rw [Function.iterate_succ_apply]
      exact ih _ hfs (hmon hx hfs) (by omega)
  exact hrun n 1 (one_dvd _) (one_dvd _) (by simpa using hn)

private lemma core119 {m j : ℕ} (ho : Odd m) (hj : 0 < j)
    (he : 7*sigma 1 m = 12*j*m) :
    ∃ h : ℕ, 0 < h ∧ (∀ p ∈ h.primeFactors, 2 ≤ h.factorization p) ∧
    (let r := h.primeFactors.card
     let k := r+j+1
     let D := (12*j*k+1)^(2^(k*2))
     let C := 7*sigma 1 h
     let B := 12*j*h
     let f := fun x : ℕ => C*sigma 1 x / Nat.gcd (C*sigma 1 x) B
     let s := f^[j+1] 1
     2*j ≤ r+3 ∧ m.primeFactors.card ≤ k ∧ h ≤ D ∧ m = h*s ∧
       h.Coprime s ∧ Squarefree s ∧ 2^s.primeFactors.card ∣ 4*j) := by
  have hm := ho.pos
  obtain ⟨h,s,hms,hc,hs,hh⟩ := simple116_split hm.ne'
  have hh0 : 0 < h := Nat.pos_of_ne_zero fun hz => by simp [hz,hm.ne'] at hms
  have hsodd := ho.of_dvd_nat (show s ∣ m by rw [hms];exact dvd_mul_left _ _)
  have hprod : 7*sigma 1 h*sigma 1 s = 12*j*h*s := by
    rw [hms,isMultiplicative_sigma.map_mul_of_coprime hc,← mul_assoc,← mul_assoc] at he
    exact he
  have hpow : 2^s.primeFactors.card ∣ 4*j := by
    have hd := dvd_mul_of_dvd_right (simple116_odd hs hsodd).1 (7*sigma 1 h)
    rw [hprod,mul_assoc _ h s,← hms,show 12*j*m=4*j*(3*m) by ring] at hd
    have hco := Nat.coprime_two_left.mpr ((show Odd 3 by decide).mul ho)
    exact (hco.pow_left _).dvd_of_dvd_mul_right hd
  have hsle : s.primeFactors.card ≤ j+1 := by
    by_contra! h
    have hge := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (Nat.le_of_dvd (by omega) hpow)
    rw [pow_succ,pow_succ] at hge
    have : j < 2^j := Nat.lt_two_pow_self
    omega
  let k := h.primeFactors.card+j+1
  have hk : m.primeFactors.card ≤ k := by
    rw [hms,Nat.primeFactors_mul hh0.ne' hs.ne_zero]
    exact (card_union_le _ _).trans (by unfold k;omega)
  have he' : 7*sigma 1 m=3*j*4*m := by rw [he];ring
  have hjk := multiplier92 ho (by decide : 0 < 4) (by decide : 7 < 2*4) he'
  have hbound := fixed92 ho (by decide : 0 < 4) (by omega : 0 < 3*j) (by decide : Odd 7) he'
  rw [show 3*j*4=12*j by ring] at hbound
  refine ⟨h,hh0,hh,?_⟩
  dsimp only
  rw [simple116_iter hs hsodd (by positivity) hprod hsle]
  refine ⟨by unfold k at hk;omega,hk,?_,hms,hc,hs,hpow⟩
  have hle : h ≤ sigma 1 m := by
    rw [sigma_one_apply]
    exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨by rw [hms]; exact dvd_mul_right _ _,hm.ne'⟩)
  exact hle.trans (hbound.trans ((Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.mul_le_mul_left (12*j) hk) 1) _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right 2 hk)))))
private lemma trial_prime (ds : List ℕ) (q : ℕ) (hq : q.Prime) :
    (ds.any (fun d => decide (1 < d) && decide (d < q) && q % d == 0)) = false := by
  rw [Bool.eq_false_iff]
  intro bad
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp bad
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd.2) with h | h <;> omega

private lemma ratio119 {s t : Finset ℕ} {D : ℕ} (hd : 0 < D)
    (hs : ∀ p ∈ s, 0 < p ∧ p ≤ D) (ht : ∀ p ∈ t, 0 < p)
    (hout : ∀ p ∈ t, p ∉ s → D ≤ p) (hsize : t.card ≤ s.card)
    (hc : 7 * (∏ p ∈ s, p) < 24 * (∏ p ∈ s, (p-1))) :
    7 * (∏ p ∈ t, p) < 24 * (∏ p ∈ t, (p-1)) := by
  let w := fun p : ℕ => ((p-1 : ℕ) : ℚ) / p
  have nonneg (p : ℕ) : 0 ≤ w p := by unfold w; positivity
  have mono {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) : w p ≤ w q := by
    have hq := hp.trans_le hpq
    unfold w
    rw [Nat.cast_sub hp, Nat.cast_sub hq, Nat.cast_one,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show (p : ℚ) ≤ q by exact_mod_cast hpq]
  have bound (u : Finset ℕ) (hu : ∀ p ∈ u, 0 < p) :
      (7 : ℚ) / 24 < ∏ p ∈ u, w p ↔ 7 * (∏ p ∈ u, p) < 24 * (∏ p ∈ u, (p-1)) := by
    have hp : 0 < ((∏ p ∈ u, p : ℕ) : ℚ) := by exact_mod_cast prod_pos hu
    have hprod : (∏ p ∈ u, w p) = ((∏ p ∈ u, (p-1) : ℕ) : ℚ) / ((∏ p ∈ u, p : ℕ) : ℚ) := by
      simp only [w, prod_div_distrib, Nat.cast_prod]
    rw [hprod, div_lt_div_iff₀ (by norm_num) hp, mul_comm _ (24 : ℚ)]
    norm_cast
  have hle : w D ≤ 1 := by
    unfold w
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast Nat.sub_le D 1
  have hcard : (t \ s).card ≤ (s \ t).card := by
    have h₁ := card_sdiff_add_card_inter s t
    have h₂ := card_sdiff_add_card_inter t s
    rw [inter_comm] at h₂
    omega
  have hdiff : (∏ p ∈ s \ t, w p) ≤ ∏ p ∈ t \ s, w p := calc
    _ ≤ ∏ _p ∈ s \ t, w D := by
      apply prod_le_prod (fun p _ => nonneg p)
      intro p hp
      obtain ⟨hpos, hsmall⟩ := hs p (mem_sdiff.mp hp).1
      exact mono hpos hsmall
    _ = w D ^ (s \ t).card := by simp
    _ ≤ w D ^ (t \ s).card := pow_le_pow_of_le_one (nonneg D) hle hcard
    _ = ∏ _p ∈ t \ s, w D := by simp
    _ ≤ _ := by
      apply prod_le_prod (fun _ _ => nonneg D)
      intro p hp
      exact mono hd (hout p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
  rw [← bound t ht]
  refine ((bound s (fun p hp => (hs p hp).1)).mpr hc).trans_le ?_
  rw [← prod_inter_mul_prod_sdiff s t, ← prod_inter_mul_prod_sdiff t s, inter_comm t s]
  exact mul_le_mul_of_nonneg_left hdiff (prod_nonneg fun p _ => nonneg p)

private lemma rank119 {m j : ℕ} (ho : Odd m) (h3 : m%3=2) (hj : 2 ≤ j)
    (he : 7*sigma 1 m = 12*j*m) : 61 ≤ m.primeFactors.card := by
  let ds : List ℕ := [3,5,7,11,13,17]
  let l := ((List.range 145).map (fun i => 2*i+5)).filter fun q =>
    !(ds.any fun d => decide (1 < d) && decide (d < q) && q % d == 0)
  have hc : 60 ≤ l.length ∧ 7*l.prod < 24*(l.map (fun q => q-1)).prod := by
    unfold l ds
    decide +kernel
  have inj : Function.Injective (fun i : ℕ => 2*i+5) := by
    intro i j h
    change 2*i+5 = 2*j+5 at h
    omega
  have hn : l.Nodup := (List.nodup_range.map inj).filter _
  have hs (q : ℕ) (hq : q ∈ l.toFinset) : 0 < q ∧ q ≤ 295 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_toFinset.mp hq)).1
    have := List.mem_range.mp hi
    omega
  have hout (q : ℕ) (hq : q ∈ m.primeFactors) (hnq : q ∉ l.toFinset) : 295 ≤ q := by
    by_contra! h
    have hp := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have odd := Nat.odd_iff.mp (ho.of_dvd_nat hd)
    have := hp.two_le
    have hne : q ≠ 3 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd hd; omega
    apply hnq
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨(q-5)/2, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
    simp [trial_prime ds q hp]
  by_contra! h
  have size : m.primeFactors.card ≤ l.toFinset.card := by
    rw [List.toFinset_card_of_nodup hn]
    exact (show m.primeFactors.card ≤ 60 by omega).trans hc.1
  have cert : 7*(∏ p ∈ l.toFinset, p) < 24*(∏ p ∈ l.toFinset, (p-1)) := by
    rw [List.prod_toFinset _ hn, List.prod_toFinset _ hn, List.map_id']
    exact hc.2
  apply (ratio119 (by decide : 0 < 295) hs (fun _ hp => Nat.pos_of_mem_primeFactors hp)
    hout size cert).not_ge
  have hlow : 24*m ≤ 7*sigma 1 m := by
    rw [he]
    exact Nat.mul_le_mul_right m (by omega)
  have hprod : 24*m*(∏ p ∈ m.primeFactors, (p-1)) ≤ 7*(m*∏ p ∈ m.primeFactors, p) := by
    refine (Nat.mul_le_mul_right _ hlow).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 7 (euler91 ho.pos)
  rw [mul_comm 24, mul_assoc, mul_left_comm 7] at hprod
  exact Nat.le_of_mul_le_mul_left hprod ho.pos
-- `three_dvd_sigma` is from @aryamthecodebreaker's reduction oeis-a064807.R1.H2.R2 (PR #117311).
private theorem three_dvd_sigma (n : ℕ) (hn : n % 3 = 2) : 3 ∣ sigma 1 n := by
  have hlocal : ∀ x y : ZMod 3, x * y = 2 → x + y = 0 := by decide
  have hterm (d : ℕ) (hd : d ∈ n.divisors) :
      (d : ZMod 3) + ((n / d : ℕ) : ZMod 3) = 0 := by
    apply hlocal
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1,
      ← ZMod.natCast_mod n 3, hn]
    rfl
  have hsum := Finset.sum_eq_zero hterm
  rw [Finset.sum_add_distrib, Nat.sum_div_divisors] at hsum
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [sigma_one_apply, Nat.cast_sum]
  exact (show ∀ x : ZMod 3, x + x = 0 → x = 0 by decide) _ hsum

private lemma seven119 {m : ℕ} (ho : Odd m) (h3 : m % 3 = 2) (h7 : 7 ∣ m)
    (he : 7 * sigma 1 m = 12 * m) :
    4 ≤ m.factorization 7 ∧ Even (m.factorization 7) ∧ m.factorization 7 % 3 ≠ 2 := by
  let e := m.factorization 7
  let t := m / 7 ^ e
  have hp : Nat.Prime 7 := by decide
  have hm : m ≠ 0 := by omega
  have hmt : 7 ^ e * t = m := Nat.ordProj_mul_ordCompl_eq_self m 7
  have hs : sigma 1 m = sigma 1 (7 ^ e) * sigma 1 t :=
    (congrArg (sigma 1) hmt.symm).trans
      (isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hp hm).pow_left e))
  have hblock (d k : ℕ) (hd : d ∣ ∑ i ∈ range k, 7 ^ i) (hk : k ∣ e + 1) :
      d ∣ sigma 1 (7 ^ e) := by
    obtain ⟨q, hq⟩ := hk
    rw [sigma_one_apply_prime_pow hp, hq]
    clear hq
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, sum_range_add]
      refine dvd_add ih ?_
      simp only [pow_add, ← Finset.mul_sum]
      exact dvd_mul_of_dvd_right hd _
  have hev : Even e := by
    rw [Nat.even_iff]
    by_contra h
    have h8 := hblock 8 2 (by norm_num [sum_range_succ]) (by omega)
    have hd : 8 ∣ 12 * m := by
      rw [← he, hs]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h8 _) _
    have := Nat.odd_iff.mp ho
    omega
  have hne : e % 3 ≠ 2 := by
    intro h
    have hpow : 7 ^ e ≡ 1 [MOD 3] := by
      simpa only [one_pow] using (show 7 ≡ 1 [MOD 3] by decide).pow e
    have ht : t % 3 = m % 3 := by
      change t ≡ m [MOD 3]
      simpa only [one_mul, hmt] using hpow.symm.mul_right t
    have ht3 := three_dvd_sigma t (ht.trans h3)
    have he3 := hblock 3 3 (by norm_num [sum_range_succ]) (by omega)
    have hd : 9 ∣ 12 * m := by
      rw [← he, hs]
      exact dvd_mul_of_dvd_right (mul_dvd_mul he3 ht3) _
    omega
  refine ⟨?_, hev, hne⟩
  have hpos : 0 < e := hp.factorization_pos_of_dvd hm h7
  have := Nat.even_iff.mp hev
  change 4 ≤ e
  omega
/-- At scale one the 7-block has even exponent at least four, not 2 mod 3.
Two gcd quotients determine the entire squarefree part. -/
def H1 : Prop := ∀ r : ℕ,
    let k := r+2
    let D := (12*k+1)^(2^(k*2))
    ∀ h : ℕ, 0 < h → h ≤ D → h.primeFactors.card=r →
    (∀ p ∈ h.primeFactors, 2 ≤ h.factorization p) →
    let C := 7*sigma 1 h
    let f := fun x : ℕ => C*sigma 1 x / Nat.gcd (C*sigma 1 x) (12*h)
    let s := f (f 1)
    let m := h*s
    h.Coprime s → Squarefree s → 2^s.primeFactors.card ∣ 4 →
    Odd m → m%9=2 → 4 ≤ m.factorization 7 → Even (m.factorization 7) →
    m.factorization 7 % 3 ≠ 2 → 7*sigma 1 m ≠ 12*m

/-- The larger scales require at least 55 repeated primes. The scale, input core
and iteration length are bounded at each fixed repeated rank. -/
def H2 : Prop := ∀ r : ℕ, 55 ≤ r → ∀ j : ℕ, 2 ≤ j → 2*j ≤ r+3 →
    let k := r+j+1
    let D := (12*j*k+1)^(2^(k*2))
    ∀ h : ℕ, 0 < h → h ≤ D → h.primeFactors.card=r →
    (∀ p ∈ h.primeFactors, 2 ≤ h.factorization p) →
    let C := 7*sigma 1 h
    let f := fun x : ℕ => C*sigma 1 x / Nat.gcd (C*sigma 1 x) (12*j*h)
    let s := f^[j+1] 1
    let m := h*s
    h.Coprime s → Squarefree s → 2^s.primeFactors.card ∣ 4*j →
    Odd m → m%9=2 → 7 ∣ m → 2100 < m → 61 ≤ m.primeFactors.card →
    7*sigma 1 m ≠ 12*j*m

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_oeis_a064807_R1_H2_R2_H2_R1.H2 := by
  intro small large t j ht h9 ht0 he
  let m := 7*t
  have ho : Odd m := (show Odd 7 by decide).mul ht
  have h3 : m%3=2 := by unfold m;omega
  have hm9 : m%9=2 := by unfold m;omega
  have h7 : 7 ∣ m := dvd_mul_right _ _
  have heq : 7*sigma 1 m=12*j*m := by unfold m; rw [he];ring
  have hj : 0 < j := by
    by_contra! hz
    have := sigma_pos 1 m ho.pos.ne'
    rw [show j=0 by omega,mul_zero,zero_mul] at heq
    omega
  obtain ⟨h,hh,hr,hc⟩ := core119 ho hj heq
  let f := fun x : ℕ => 7*sigma 1 h*sigma 1 x / Nat.gcd (7*sigma 1 h*sigma 1 x) (12*j*h)
  let s := f^[j+1] 1
  obtain ⟨hj',_,hD,hms,hcop,hs,hpow⟩ := hc
  by_cases hj1 : j=1
  · subst j
    simp only [mul_one] at hD heq hpow hms hcop hs
    obtain ⟨ha,hb,hc'⟩ := seven119 ho h3 h7 heq
    have hf := small h.primeFactors.card h hh hD rfl hr hcop hs hpow
    rw [hms] at ho hm9 ha hb hc' heq
    exact hf ho hm9 ha hb hc' heq
  have hj2 : 2 ≤ j := by omega
  have hmin := rank119 ho h3 hj2 heq
  have hmin' : 55 ≤ h.primeFactors.card := by
    by_contra! hlt
    have hle : s.primeFactors.card ≤ 6 := by
      by_contra! hgt
      have hbad := (Nat.pow_le_pow_right (by decide : 0 < 2) hgt).trans
        (Nat.le_of_dvd (by omega) hpow)
      omega
    have hcard : m.primeFactors.card ≤ h.primeFactors.card+s.primeFactors.card := by
      rw [hms,Nat.primeFactors_mul hh.ne' hs.ne_zero]
      exact card_union_le _ _
    omega
  have hf := large _ hmin' j hj2 hj' h hh hD rfl hr hcop hs hpow
  have hbig : 2100 < m := by unfold m;omega
  rw [hms] at ho hm9 h7 hbig hmin heq
  exact hf ho hm9 h7 hbig hmin heq

end OMA.R_oeis_a064807_R1_H2_R2_H2_R1_H2_R1
