import OMAReductions.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1

-- Reduction OeisA1599.eq_one_of_odd_of_a.R1.H2.R1.H2.R1 of step OeisA1599.eq_one_of_odd_of_a.R1.H2.R1.H2
-- Credit: @para1lel

namespace OMA.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1_H2_R1

/-!
Separate the powerful core h from the set S of primes occurring once.
Reduce σ(h)/(hτ(h)) to D/R. Each p in S contributes (p+1)/2 to the
left of a divisibility against R times the simple primes. This bounds
S using only the core, without a prior bound on the number of primes.

* Composite half-sums consume extra prime factors with multiplicity.
* In each prefix, larger primes cancel. A composite half-sum is thus
  bounded recursively by earlier primes, with one fewer composite.
* A large prime half-sum must be in S, giving a Cunningham chain of the
  second kind. Fermat bounds its length in terms of the initial prime.

The powerful case uses the odd Euler product bound with a divisor-count
estimate. The exclusions across all ranks or all cores remain open.

Credits: Ore (1948), @marcusbuffett and @rickmanelius for the parent
reductions, @chinwas and @Alewawa for related A349500 work on the
least prime and repeated factors, our #285478, and Artjuhov and Kanold
via Paul Pollack https://www.pollack-math.net/dickson-fixed.pdf.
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

private lemma fixed92 {m D M : ℕ} (ho : Odd m) (hd : 0<D) (hm : 0<M)
    (he : M*sigma 1 m=D*m) :
    sigma 1 m ≤ (D*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) := by
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (D*m.primeFactors.card+1) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  obtain ⟨x,y,hy,_,hdy,hwy,hg,hord⟩ := super_product ho.pos ho
    (lt_of_lt_of_le (by positivity) hU)
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  apply le_trans _ hmax
  refine fixed_force92 hm ho he hd hy hdy ?_ hg hord
  apply le_trans _ hprod
  exact Nat.mul_le_mul_left _ (hwy.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))
private lemma tau122 {d : ℕ} (hd : 0 < d) (B : ℕ) (hB : 0 < B) :
    d.divisors.card ^ B ≤ (2 * B) ^ (B * d.primeFactors.card) * d := by
  rw [Nat.card_divisors hd.ne', ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ d.primeFactors, (2 * B) ^ B * p ^ d.factorization p := by
      refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro p hp
      let e := d.factorization p
      have he : e + 1 ≤ 2 ^ (e / B) * B := (Nat.div_lt_iff_lt_mul hB).mp Nat.lt_two_pow_self
      refine (Nat.pow_le_pow_left he B).trans ?_
      rw [mul_comm _ B, mul_pow, ← pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : B ≤ 2 * B) B)
        ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self e B)).trans
          (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le e))
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul,
        ← Nat.prod_primeFactors_pow_factorization hd.ne']
private lemma base122 {m D M : ℕ} (ho : Odd m) (hd : 0<D) (hm : 0<M)
    (he : M*sigma 1 m=D*m) : m ≤ (D*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) := by
  refine le_trans ?_ (fixed92 ho hd hm he)
  rw [sigma_one_apply]
  exact single_le_sum (f:=fun i => i) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self m ho.pos.ne')

private lemma ore122 {d H : ℕ} (ho : Odd d) (ht : 0<d.divisors.card) (hh : 0<H)
    (he : H*sigma 1 d=d.divisors.card*d) :
    let k := d.primeFactors.card
    let B := 2^(k*2)*2
    d ≤ (k+1)^B*(2*B)^(B*k) := by
  intro k B
  have h := base122 ho ht hh he
  have hB : 0<B := by unfold B; positivity
  have hT := tau122 ho.pos B hB
  apply Nat.le_of_mul_le_mul_right _ ho.pos
  calc
    d*d = d^2 := (sq _).symm
    _ ≤ ((d.divisors.card*k+1)^(2^(k*2)))^2 := Nat.pow_le_pow_left h _
    _ = (d.divisors.card*k+1)^B := (pow_mul _ _ _).symm
    _ ≤ ((k+1)*d.divisors.card)^B := Nat.pow_le_pow_left (by rw [add_mul,one_mul,mul_comm k];omega) _
    _ ≤ (k+1)^B*((2*B)^(B*k)*d) := by rw [mul_pow];exact Nat.mul_le_mul_left _ hT
    _ = _ := (mul_assoc _ _ _).symm

private lemma blocks124 {n : ℕ} (ho : Odd n) :
    ∃ (h : ℕ) (S : Finset ℕ), n = h * (∏ p ∈ S, p) ∧ Odd h ∧
      (∀ p ∈ h.primeFactors, 2 ≤ h.factorization p) ∧
      (∀ p ∈ S, Nat.Prime p ∧ Odd p ∧ ¬ p ∣ h) ∧
      sigma 1 n = sigma 1 h * 2 ^ S.card * (∏ p ∈ S, ((p + 1) / 2)) ∧
      sigma 0 n = sigma 0 h * 2 ^ S.card := by
  classical
  have hn : n ≠ 0 := by rintro rfl; simp at ho
  let P (p : ℕ) := n.factorization p = 1
  let S := n.primeFactors.filter P
  let F := n.factorization.filter (fun p => ¬ P p)
  let h := F.prod (· ^ ·)
  have hf : h.factorization = n.factorization.filter (fun p => ¬ P p) := by
    apply Nat.prod_pow_factorization_eq_self
    intro p hp
    rw [Finsupp.support_filter, Nat.support_factorization, mem_filter] at hp
    exact Nat.prime_of_mem_primeFactors hp.1
  have split_prod (f : ℕ → ℕ) :
      (n.factorization.prod fun p e => f (p ^ e)) =
        (F.prod fun p e => f (p ^ e)) * ∏ p ∈ S, f p := by
    rw [← Finsupp.prod_filter_mul_prod_filter_not P, Nat.mul_comm]
    apply congrArg (_ * ·)
    rw [Finsupp.prod, Finsupp.support_filter, Nat.support_factorization]
    apply prod_congr rfl
    intro p hp
    have hp1 := (mem_filter.mp hp).2
    rw [Finsupp.filter_apply_pos _ _ hp1, show n.factorization p = 1 from hp1, pow_one]
  have he : n = h * ∏ p ∈ S, p :=
    (Nat.prod_factorization_pow_eq_self hn).symm.trans (split_prod (fun m => m))
  have hh : h ≠ 0 := left_ne_zero_of_mul (he ▸ hn : h * (∏ p ∈ S, p) ≠ 0)
  have hsig (k : ℕ) : sigma k n = sigma k h * ∏ p ∈ S, sigma k p := by
    rw [IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hn,
      IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hh, hf]
    exact split_prod (sigma k)
  have hs (p : ℕ) (hp : p ∈ S) : Nat.Prime p ∧ Odd p ∧ ¬ p ∣ h := by
    obtain ⟨hpn, hp1⟩ := mem_filter.mp hp
    have pp := Nat.prime_of_mem_primeFactors hpn
    refine ⟨pp, ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpn), fun hph => ?_⟩
    have hm := Nat.mem_primeFactors.mpr ⟨pp, hph, hh⟩
    rw [← Nat.support_factorization, hf, Finsupp.support_filter, mem_filter] at hm
    exact hm.2 hp1
  refine ⟨h, S, he, ho.of_dvd_nat ⟨_, he⟩, ?_, hs, ?_, ?_⟩
  · intro p hp
    rw [← Nat.support_factorization, hf, Finsupp.support_filter, mem_filter] at hp
    rw [hf, Finsupp.filter_apply_pos (fun q => ¬ P q) _ hp.2]
    have h0 := Finsupp.mem_support_iff.mp hp.1
    have h1 : n.factorization p ≠ 1 := hp.2
    omega
  · rw [hsig, mul_assoc]
    apply congrArg (sigma 1 h * ·)
    calc
      _ = ∏ p ∈ S, 2 * ((p + 1) / 2) := by
        apply prod_congr rfl
        intro p hp
        obtain ⟨pp, op, _⟩ := hs p hp
        rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp op.add_one)]
        simp [sigma_apply, pp.divisors, Ne.symm pp.ne_one, add_comm]
      _ = _ := by rw [prod_mul_distrib, prod_const]
  · rw [hsig, ← prod_const (s := S) (b := 2)]
    apply congrArg (sigma 0 h * ·)
    apply prod_congr rfl
    intro p hp
    have pp := (hs p hp).1
    simp [sigma_apply, pp.divisors, Ne.symm pp.ne_one]
private lemma cost124_prod {T : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ p ∈ T, 0 < f p) :
    cardFactors (∏ p ∈ T, f p) = ∑ p ∈ T, cardFactors (f p) := by
  induction T using Finset.induction_on with
  | empty => simp [cardFactors_one]
  | @insert p T hpt ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [prod_insert hpt, sum_insert hpt, cardFactors_mul hf.1.ne' (prod_pos hf.2).ne', ih hf.2]

private lemma cost124 {S : Finset ℕ} {R : ℕ} (hr : 0 < R)
    (hp : ∀ p ∈ S, Nat.Prime p ∧ Odd p)
    (hd : (∏ p ∈ S, ((p+1)/2)) ∣ R * ∏ p ∈ S, p) :
    (S.filter (fun p => ¬ Nat.Prime ((p+1)/2))).card ≤ R.primeFactorsList.length := by
  have hpos : ∀ p ∈ S, 0 < p := fun p h => (hp p h).1.pos
  have hhalf : ∀ p ∈ S, 2 ≤ (p+1)/2 := by
    intro p h
    have := (hp p h).1.two_le
    have := Nat.odd_iff.mp (hp p h).2
    omega
  have hm : cardFactors (∏ p ∈ S, ((p+1)/2)) ≤ cardFactors (R * ∏ p ∈ S, p) :=
    (Nat.primeFactorsList_sublist_of_dvd hd (mul_pos hr (prod_pos hpos)).ne').length_le
  rw [cardFactors_mul hr.ne' (prod_pos hpos).ne', cost124_prod hpos,
    cost124_prod (f := fun p => (p+1)/2) (fun p h => lt_of_lt_of_le (by decide) (hhalf p h))] at hm
  rw [card_filter, ← cardFactors_apply]
  apply Nat.le_of_add_le_add_right
  refine le_trans ?_ hm
  rw [← sum_add_distrib]
  refine sum_le_sum fun p h => ?_
  rw [cardFactors_apply_prime (hp p h).1]
  have hh := hhalf p h
  have hne : cardFactors ((p+1)/2) ≠ 0 := by
    intro he
    rw [cardFactors_apply, List.length_eq_zero_iff] at he
    have hprod := Nat.prod_primeFactorsList (n := (p+1)/2) (by omega)
    rw [he, List.prod_nil] at hprod
    omega
  split
  · rename_i hn
    have := mt cardFactors_eq_one_iff_prime.mp hn
    omega
  · omega
private lemma prefix124 {S : Finset ℕ} {R : ℕ}
    (hp : ∀ p ∈ S, Nat.Prime p ∧ Odd p)
    (hd : (∏ p ∈ S, ((p + 1) / 2)) ∣ R * ∏ p ∈ S, p) (m : ℕ) :
    (∏ p ∈ S.filter (· ≤ m), ((p + 1) / 2)) ∣ R * ∏ p ∈ S.filter (· < m), p := by
  refine Nat.Coprime.dvd_of_dvd_mul_right (n := ∏ q ∈ S.filter (fun q => ¬ q < m), q) ?_ ?_
  · refine Nat.Coprime.prod_left fun p hpS => Nat.Coprime.prod_right fun q hqS => ?_
    obtain ⟨hps, hpm⟩ := mem_filter.mp hpS
    obtain ⟨hqs, hqm⟩ := mem_filter.mp hqS
    have hp2 := (hp p hps).1.two_le
    exact ((hp q hqs).1.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  · rw [mul_assoc, prod_filter_mul_prod_filter_not]
    exact (prod_dvd_prod_of_subset _ S (fun p => (p + 1) / 2) (filter_subset _ _)).trans hd
private lemma chain124 {S : Finset ℕ} {B : ℕ}
    (hp : ∀ p ∈ S, Nat.Prime p ∧ Odd p)
    (hstep : ∀ p ∈ S, B < p → (p + 1) / 2 ∈ S) :
    ∀ p ∈ S, p ≤ 2 ^ B * B + 1 := by
  have descend : ∀ p ∈ S, ∃ q ∈ S, q ≤ B ∧ ∃ k : ℕ,
      p = 2 ^ k * (q - 1) + 1 ∧ ∀ i ≤ k, 2 ^ i * (q - 1) + 1 ∈ S := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hps
      have hp2 := (hp p hps).1.two_le
      by_cases hle : p ≤ B
      · refine ⟨p, hps, hle, 0, ?_, ?_⟩
        · rw [pow_zero, one_mul, Nat.sub_add_cancel (by omega)]
        · intro i hi
          rw [Nat.eq_zero_of_le_zero hi, pow_zero, one_mul, Nat.sub_add_cancel (by omega)]
          exact hps
      obtain ⟨q, hqs, hqb, k, heq, hmem⟩ :=
        ih ((p + 1) / 2) (by omega) (hstep p hps (by omega))
      have hnext : p = 2 ^ (k + 1) * (q - 1) + 1 := by
        obtain ⟨a, ha⟩ := (hp p hps).2
        rw [pow_succ, mul_right_comm]
        omega
      refine ⟨q, hqs, hqb, k + 1, hnext, ?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact hnext ▸ hps
      · exact hmem i (Nat.le_of_lt_succ hlt)
  intro p hps
  obtain ⟨q, hqs, hqb, k, heq, hmem⟩ := descend p hps
  obtain ⟨hq, hodd⟩ := hp q hqs
  have hq2 := hq.two_le
  have hlen : k < q - 1 := by
    by_contra! hlong
    have hprime := (hp _ (hmem (q - 1) hlong)).1
    have hfermat := Nat.ModEq.pow_card_sub_one_eq_one hq (Nat.coprime_two_left.mpr hodd)
    have hmod := (hfermat.mul_right (q - 1)).add_right 1
    rw [one_mul, Nat.sub_add_cancel (by omega)] at hmod
    have hdvd := (hmod.dvd_iff (dvd_refl q)).mpr (dvd_refl q)
    have hgt := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_two_pow (n := q - 1) (by omega))
      (show 0 < q - 1 by omega)
    rw [one_mul] at hgt
    rcases hprime.eq_one_or_self_of_dvd q hdvd with h | h <;> omega
  rw [heq]
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    (by omega)) 1
private lemma height124 {S : Finset ℕ} {R : ℕ} (hr : 0 < R)
    (hp : ∀ p ∈ S, Nat.Prime p ∧ Odd p)
    (hd : (∏ p ∈ S, ((p+1)/2)) ∣ R * ∏ p ∈ S, p) :
    let step := fun t : ℕ => let b := 2*(R*∏ i ∈ Icc 1 t, i); 2^b*b+1
    ∀ p ∈ S, p ≤ step^[R.primeFactorsList.length+1] 0 := by
  intro step
  have key (k : ℕ) (hk : (S.filter (fun p => ¬ Nat.Prime ((p+1)/2))).card ≤ k) :
      ∀ p ∈ S, p ≤ step^[k+1] 0 := by
    induction k using Nat.strong_induction_on generalizing S with
    | h k ih =>
      let t := step^[k] 0
      let b := 2*(R*∏ i ∈ Icc 1 t, i)
      have hprod : 0 < ∏ i ∈ Icc 1 t, i := prod_pos fun _ hi => (mem_Icc.mp hi).1
      have hR : R ≤ R * ∏ i ∈ Icc 1 t, i := Nat.le_mul_of_pos_right _ hprod
      rw [Function.iterate_succ_apply']
      apply chain124 (B := b) hp
      intro p ps hbig
      have big : 2*(R*∏ i ∈ Icc 1 t, i) < p := hbig
      by_cases prime : Nat.Prime ((p+1)/2)
      · have dv := (dvd_prod_of_mem (fun i : ℕ => (i+1)/2) ps).trans hd
        rcases prime.dvd_mul.mp dv with small | tail
        · have := Nat.le_of_dvd hr small
          omega
        obtain ⟨q,qs,hq⟩ := (prime.prime.dvd_finsetProd_iff _).mp tail
        exact ((Nat.prime_dvd_prime_iff_eq prime (hp q qs).1).mp hq).symm ▸ qs
      · let T := S.filter (· < p)
        let bad := fun i : ℕ => ¬ Nat.Prime ((i+1)/2)
        have proper : T.filter bad ⊂ S.filter bad := by
          refine ⟨fun i hi => ?_,fun sub => ?_⟩
          · obtain ⟨hit,hb⟩ := mem_filter.mp hi
            exact mem_filter.mpr ⟨(mem_filter.mp hit).1,hb⟩
          · have ht := (mem_filter.mp (sub (mem_filter.mpr ⟨ps,prime⟩))).1
            exact lt_irrefl p (mem_filter.mp ht).2
        have lt := lt_of_lt_of_le (card_lt_card proper) hk
        have pre := prefix124 hp hd p
        have sub : T ⊆ S.filter (· ≤ p) := fun _ hi => mem_filter.mpr
          ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.le⟩
        have ht : (∏ i ∈ T, ((i+1)/2)) ∣ R * ∏ i ∈ T, i :=
          (prod_dvd_prod_of_subset _ _ _ sub).trans pre
        have ht' : ∀ i ∈ T, Nat.Prime i ∧ Odd i := fun i hi => hp i (mem_filter.mp hi).1
        have inc : T ⊆ Icc 1 t := by
          intro i hi
          refine mem_Icc.mpr ⟨(ht' i hi).1.pos,?_⟩
          have ub := ih (k-1) (by omega) ht' ht (show (T.filter bad).card ≤ k-1 by omega) i hi
          rw [Nat.sub_add_cancel (by omega)] at ub
          exact ub
        have dv : (p+1)/2 ∣ R * ∏ i ∈ Icc 1 t, i := by
          have d := dvd_prod_of_mem (fun i : ℕ => (i+1)/2)
            (show p ∈ S.filter (· ≤ p) from mem_filter.mpr ⟨ps,le_rfl⟩)
          exact (d.trans pre).trans (mul_dvd_mul_left R (prod_dvd_prod_of_subset _ _ _ inc))
        have := Nat.le_of_dvd (mul_pos hr hprod) dv
        omega
  exact key _ (cost124 hr hp hd)
/-- The powerful case, bounded at every fixed number of distinct primes. -/
def H1 : Prop := ∀ k : ℕ,
    let B := 2^(k*2)*2
    ∀ h : ℕ, 1 < h → Odd h → ¬ IsPrimePow h → ¬ IsSquare h → h.primeFactors.card = k →
    h ≤ (k+1)^B*(2*B)^(B*k) → (∀ p ∈ h.primeFactors, 2 ≤ h.factorization p) →
    (∀ p : ℕ, p.Prime → p%4=3 → Even (h.factorization p)) → ¬ sigma 1 h ∣ h * sigma 0 h

/-- For each powerful core, test bounded sets of simple primes. The reduced
numerator D must divide their product and their least half-sum divides R. -/
def H2 : Prop := ∀ h : ℕ, 1 < h → Odd h → (∀ p ∈ h.primeFactors, 2 ≤ h.factorization p) →
    let g := Nat.gcd (sigma 1 h) (h * sigma 0 h)
    let D := sigma 1 h / g
    let R := h * sigma 0 h / g
    let step := fun t : ℕ => let b := 2*(R*∏ i ∈ Icc 1 t, i); 2^b*b+1
    ∀ S : Finset ℕ, ∀ ne : S.Nonempty, (S.min' ne + 1)/2 ∣ R →
    (∀ p ∈ S, Nat.Prime p ∧ Odd p ∧ ¬ p ∣ h) →
    (∀ p ∈ S, p ≤ step^[R.primeFactorsList.length+1] 0) →
    (S.filter (fun p => ¬ Nat.Prime ((p+1)/2))).card ≤ R.primeFactorsList.length →
    D ∣ ∏ p ∈ S, p → ¬ D * (∏ p ∈ S, ((p+1)/2)) ∣ R * ∏ p ∈ S, p

theorem main : H1 → H2 → OMA.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1.H2 := by
  intro one two n ha ho hpp hgood hsquare
  obtain ⟨hn,hd⟩ := ha
  obtain ⟨h,S,he,hh,hpow,hS,hs,ht⟩ := blocks124 ho
  by_cases ne : S.Nonempty
  · let P := ∏ p ∈ S, p
    let C := ∏ p ∈ S, ((p+1)/2)
    let g := Nat.gcd (sigma 1 h) (h * sigma 0 h)
    let D := sigma 1 h / g
    let R := h * sigma 0 h / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (sigma_pos 1 h hh.pos.ne')
    have gD : g*D = sigma 1 h := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have gR : g*R = h*sigma 0 h := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hr : 0 < R := Nat.pos_of_mul_pos_left (show 0 < g*R by
      rw [gR]; exact mul_pos hh.pos (sigma_pos 0 h hh.pos.ne'))
    have div : D*C ∣ R*P := by
      apply Nat.dvd_of_mul_dvd_mul_left hg
      apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^S.card)
      rw [hs,ht,he] at hd
      rw [← mul_assoc g, ← mul_assoc g, gD, gR]
      convert hd using 1
      · unfold C; ring
      · unfold P; ring
    have dc : C ∣ R*P := (dvd_mul_left _ _).trans div
    have dp : D ∣ P := (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
      ((dvd_mul_right _ _).trans div)
    have primes : ∀ p ∈ S, Nat.Prime p ∧ Odd p := fun p hp => ⟨(hS p hp).1,(hS p hp).2.1⟩
    have seed : (S.min' ne + 1)/2 ∣ R := by
      have pre := prefix124 primes dc (S.min' ne)
      have empty : S.filter (· < S.min' ne) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro q hq
        obtain ⟨qs,qlt⟩ := mem_filter.mp hq
        exact qlt.not_ge (min'_le S q qs)
      rw [empty,prod_empty,mul_one] at pre
      exact (dvd_prod_of_mem (fun i : ℕ => (i+1)/2)
        (show S.min' ne ∈ S.filter (· ≤ S.min' ne) from
          mem_filter.mpr ⟨S.min'_mem ne,le_rfl⟩)).trans pre
    have h1 : 1 < h := by
      by_contra! small
      have hx : h = 1 := le_antisymm small hh.pos
      have r1 : R = 1 := by simp [R,g,hx]
      have le := Nat.le_of_dvd hr seed
      have := (primes _ (S.min'_mem ne)).1.two_le
      have := Nat.odd_iff.mp (primes _ (S.min'_mem ne)).2
      omega
    exact False.elim (two h h1 hh hpow S ne seed hS (height124 hr primes dc)
      (cost124 hr primes dc) dp div)
  · rw [not_nonempty_iff_eq_empty.mp ne,prod_empty,mul_one] at he
    subst h
    have ht0 : 0 < n.divisors.card := card_pos.mpr ⟨n,Nat.mem_divisors_self n hn.ne'⟩
    have heq : sigma 1 n ∣ n.divisors.card*n := by rw [mul_comm,← sigma_zero_apply];exact hd
    obtain ⟨H,hH⟩ := heq
    have eq : H*sigma 1 n = n.divisors.card*n := by rw [mul_comm];exact hH.symm
    have pos := Nat.pos_of_mul_pos_right (show 0 < H*sigma 1 n by rw [eq];exact mul_pos ht0 hn)
    by_contra hne
    exact one _ n (by omega) ho hpp hsquare rfl (ore122 ho ht0 pos eq) hpow hgood hd

end OMA.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1_H2_R1
