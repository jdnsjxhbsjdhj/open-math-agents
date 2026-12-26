import OMAReductions.R_oeis_a351458_R1

-- Reduction oeis-a351458.R1.H1.R1 of step oeis-a351458.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a351458_R1_H1_R1

/-!
The prime-power case has two finite arithmetic tests at each fixed number
of distinct primes. A passing digit bounds the input exponent. Conversely,
the exponent plus one must divide b, so the same height lemma applies.
The prime 3 cannot give a false positive since a multiple of 3 has second
digit at most 1. Both tests still range over unbounded ranks.

Credits: Antti Karttunen (OEIS A351458), Sudharsan Rajendiran, @YouXiangyu
(#172799), @ordinarybob (#252310, digit lemmas). Height argument adapted
from our #277072, #282729 and #284626. See Artjuhov and Kanold via Pollack,
https://www.pollack-math.net/dickson-fixed.pdf.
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
private lemma distance92 {m M K A x y U k : ℕ} (ho : Odd m) (hk : 0<K) (ha : 0<A)
    (he : M*sigma 1 m=K*A*m) (hM : M+1=2*A) (hy : 0<y) (hu : U≤A)
    (hd : (K*k+2)*y ≤ U) (hg : |(x:ℚ)/y - (m:ℚ)/sigma 1 m| ≤ (k:ℚ)/U) :
    K*x=2*y := by
  have hp : 0 < sigma 1 m := sigma_pos_iff.mpr ho.pos
  have hU : 0<U := lt_of_lt_of_le (by positivity) hd
  have hx : (m:ℚ)/sigma 1 m = (M:ℚ)/(K*A) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast (show m*(K*A)=M*sigma 1 m by rw [he,mul_comm m])
  have hq : (M:ℚ)+1=2*A := by exact_mod_cast hM
  have hg' : |(K:ℚ)*x-2*y| < 1 := by
    rw [hx] at hg
    have haux : (K:ℚ)*x-2*y=((x:ℚ)/y - M/((K:ℚ)*A))*(K*y)-y/A := by
      field_simp
      linear_combination (y:ℚ) * hq
    rw [haux]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul,abs_of_pos (by positivity : (0:ℚ)<K*y),abs_of_pos (by positivity : (0:ℚ)<y/A)]
    refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right hg (by positivity))
      (div_le_div_of_nonneg_left (by positivity) (by positivity : (0:ℚ)<U) (by exact_mod_cast hu))) ?_
    rw [div_mul_eq_mul_div,← add_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show k*(K*y)+y<U by nlinarith only [hd,hy])
  obtain ⟨hl,hr⟩ := abs_lt.mp hg'
  have h₁ : K*x < 2*y+1 := by exact_mod_cast (show (K:ℚ)*x<2*y+1 by linarith)
  have h₂ : 2*y < K*x+1 := by exact_mod_cast (show (2:ℚ)*y<K*x+1 by linarith)
  omega
-- Adapted from @para1lel #276023, with the approximating factors specified explicitly.
private lemma cut92_local {p e U : ℕ} (hp : p.Prime) (he : e ≠ 0) (hu : 0 < U) :
    let f := sigma 1 (p^e)
    let x := if p ≤ U then (if f ≤ U then p^e else p-1) else 1
    let y := if p ≤ U then (if f ≤ U then f else p) else 1
    0 < y ∧ x ≤ y ∧ y ≤ (if p ≤ U then p else 1)*(if f ≤ U then f else 1) ∧
      |(x:ℚ)/y - ((p^e:ℕ):ℚ)/f| ≤ 1/(U:ℚ) := by
  dsimp only
  have hp0 := hp.pos
  obtain ⟨hsp,ha,heq⟩ := mc_block_ratio (i := e) hp
  by_cases h : sigma 1 (p^e) ≤ U
  · have h₁ : p ≤ U := (Nat.le_self_pow he p).trans (ha.trans h)
    simp only [if_pos h₁,if_pos h]
    refine ⟨hsp,ha,Nat.le_mul_of_pos_left _ hp0,?_⟩
    rw [sub_self,abs_zero]
    positivity
  by_cases h₁ : p ≤ U
  · simp only [if_pos h₁,if_neg h,mul_one]
    refine ⟨hp0,Nat.sub_le _ _,le_rfl,?_⟩
    rw [abs_sub_comm,heq,abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact_mod_cast (le_of_not_ge h).trans (Nat.le_mul_of_pos_left _ hp0)
  simp only [if_neg h₁,if_neg h,mul_one]
  refine ⟨Nat.one_pos,le_rfl,le_rfl,?_⟩
  have hle : ((p^e:ℕ):ℚ)/sigma 1 (p^e) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
  rw [Nat.cast_one,div_one,abs_of_nonneg (sub_nonneg.mpr hle)]
  have hdiff : (1:ℚ) - ((p-1:ℕ):ℚ)/p = 1/p := by
    rw [Nat.cast_sub hp0,Nat.cast_one]
    field_simp
    ring
  have hn : (0:ℚ) ≤ 1/((p:ℚ)*sigma 1 (p^e)) := by positivity
  exact le_trans (by linarith only [heq,hdiff,hn] : _ ≤ (1:ℚ)/p)
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast le_of_not_ge h₁))

set_option maxHeartbeats 800000 in
private lemma cut92 {m U : ℕ} (ho : Odd m) (hu : 0 < U) :
    let S := m.primeFactors
    let f := fun p => sigma 1 (p^m.factorization p)
    let x := fun p => if p ≤ U then (if f p ≤ U then p^m.factorization p else p-1) else 1
    let y := fun p => if p ≤ U then (if f p ≤ U then f p else p) else 1
    0 < ∏ p ∈ S, y p ∧
      (∏ p ∈ S, y p) ≤ ∏ p ∈ S, (if p ≤ U then p else 1)*(if f p ≤ U then f p else 1) ∧
      |((∏ p ∈ S, x p : ℕ):ℚ)/(∏ p ∈ S, y p : ℕ) - (m:ℚ)/sigma 1 m| ≤ (S.card:ℚ)/U := by
  intro S f x y
  have hm : 0 < m := ho.pos
  have hall (s : Finset ℕ) (hsub : s ⊆ S) :
      0 < ∏ p ∈ s, y p ∧ (∏ p ∈ s, x p) ≤ ∏ p ∈ s, y p ∧
      (∏ p ∈ s, y p) ≤ ∏ p ∈ s, (if p ≤ U then p else 1)*(if f p ≤ U then f p else 1) ∧
      |((∏ p ∈ s, x p : ℕ):ℚ)/(∏ p ∈ s, y p : ℕ) -
        ((∏ p ∈ s, p^m.factorization p : ℕ):ℚ)/(∏ p ∈ s, f p : ℕ)| ≤ (s.card:ℚ)/U := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      have hp : p ∈ m.primeFactors := hsub (mem_insert_self _ _)
      have hp' := Nat.prime_of_mem_primeFactors hp
      have he : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      obtain ⟨hy,hxy,hwy,herr⟩ := cut92_local hp' he hu
      obtain ⟨hY,hXY,hwY,hErr⟩ := ih (fun q hq => hsub (mem_insert_of_mem hq))
      simp only [prod_insert hps,card_insert_of_notMem hps,Nat.cast_mul,mul_div_mul_comm,
        Nat.cast_add,Nat.cast_one,add_div]
      refine ⟨Nat.mul_pos hy hY,Nat.mul_le_mul hxy hXY,Nat.mul_le_mul hwy hwY,?_⟩
      obtain ⟨hsp,ha,_⟩ := mc_block_ratio (i := m.factorization p) hp'
      rw [add_comm]
      exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast ha))
        (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hXY)) herr hErr
  obtain ⟨hy,_,hw,herr⟩ := hall S (Subset.refl _)
  have hmp : (∏ p ∈ S, p^m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm.ne'
  have hsprod : (∏ p ∈ S, f p) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  rw [hmp,hsprod] at herr
  exact ⟨hy,hw,herr⟩
private lemma prefix92 {m U K : ℕ} (ho : Odd m)
    (hl : ∀ p ∈ m.primeFactors, p ∣ K → sigma 1 (p^m.factorization p) ≤ U) :
    let S := m.primeFactors
    let f := fun p => sigma 1 (p^m.factorization p)
    let x := fun p => if p ≤ U then (if f p ≤ U then p^m.factorization p else p-1) else 1
    let y := fun p => if p ≤ U then (if f p ≤ U then f p else p) else 1
    K*(∏ p ∈ S, x p) = 2*(∏ p ∈ S, y p) →
      ∃ u v : ℕ, m = u*v ∧ u.Coprime v ∧ 2*sigma 1 u = K*u ∧ u ≤ ∏ p ∈ S, y p := by
  intro S f x y he
  -- A largest limiting prime cannot divide any numerator block.
  have hall (p : ℕ) (hp : p ∈ S) (hpU : p ≤ U) : f p ≤ U := by
    by_contra hpf
    let B := S.filter (fun q => q ≤ U ∧ ¬f q ≤ U)
    have hb : B.Nonempty := ⟨p, mem_filter.mpr ⟨hp, hpU, hpf⟩⟩
    let r := B.max' hb
    obtain ⟨hr, hrU, hrf⟩ := mem_filter.mp (show r ∈ B from B.max'_mem hb)
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hd : r ∣ K*(∏ q ∈ S, x q) := by
      rw [he]
      apply dvd_mul_of_dvd_right
      have hy : y r = r := by simp only [y, if_pos hrU, if_neg hrf]
      exact hy ▸ dvd_prod_of_mem y hr
    have hx := (hrp.dvd_mul.mp hd).resolve_left (fun h => hrf (hl r hr h))
    obtain ⟨q, hq, hdq⟩ := hrp.prime.exists_mem_finset_dvd hx
    have hqp := Nat.prime_of_mem_primeFactors hq
    by_cases hqU : q ≤ U
    · simp only [x, if_pos hqU] at hdq
      by_cases hqf : f q ≤ U
      · rw [if_pos hqf] at hdq
        have heq := (hqp.dvd_iff_eq hrp.ne_one).mp (hrp.dvd_of_dvd_pow hdq)
        exact hrf (heq ▸ hqf)
      · rw [if_neg hqf] at hdq
        have hqr : q ≤ r := le_max' B q (mem_filter.mpr ⟨hq, hqU, hqf⟩)
        exact ((Nat.sub_lt hqp.pos Nat.one_pos).trans_le hqr).not_ge
          (Nat.le_of_dvd (Nat.sub_pos_of_lt hqp.one_lt) hdq)
    · simp only [x, if_neg hqU] at hdq
      exact hrp.not_dvd_one hdq
  let a := fun p : ℕ => p^m.factorization p
  let T := S.filter (· ≤ U)
  have hx : (∏ p ∈ T, a p) = ∏ p ∈ S, x p := by
    unfold T
    rw [prod_filter]
    refine prod_congr rfl fun p hp => ?_
    by_cases h : p ≤ U
    · simp only [x, if_pos h, if_pos (hall p hp h), a]
    · simp only [x, if_neg h]
  have hy : (∏ p ∈ T, f p) = ∏ p ∈ S, y p := by
    unfold T
    rw [prod_filter]
    refine prod_congr rfl fun p hp => ?_
    by_cases h : p ≤ U
    · simp only [y, if_pos h, if_pos (hall p hp h)]
    · simp only [y, if_neg h]
  have hc (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q ∈ S) (hne : p ≠ q) :
      Nat.Coprime (a p) (a q) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ ((Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hne))
  refine ⟨∏ p ∈ T, a p, ∏ p ∈ S with ¬p ≤ U, a p, ?_, ?_, ?_, ?_⟩
  · unfold T
    rw [prod_filter_mul_prod_filter_not]
    exact (Nat.prod_factorization_pow_eq_self ho.pos.ne').symm
  · refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    obtain ⟨hp, hpU⟩ := mem_filter.mp hp
    obtain ⟨hq, hqU⟩ := mem_filter.mp hq
    exact hc p hp q hq (fun e => hqU (e ▸ hpU))
  · have hs : sigma 1 (∏ p ∈ T, a p) = ∏ p ∈ T, f p :=
      isMultiplicative_sigma.map_prod a T fun p hp q hq =>
        hc p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
    rw [hs, hx, hy]
    exact he.symm
  · rw [← hy]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
    unfold f a
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1),
      sum_range_succ]
    exact Nat.le_add_left _ _
private lemma setup92 {n K : ℕ} (hn : 0<n) (hev : Even n) (he : sigma 1 n=K*n) :
    ∃ a m : ℕ, n=2^a*m ∧ 1 ≤ a ∧ Odd m ∧ (2^(a+1)-1)*sigma 1 m=K*2^a*m := by
  let a := n.factorization 2
  obtain ⟨m,hm⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr (le_refl a)
  have ha : 1 ≤ a := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp
    (by rw [pow_one];exact even_iff_two_dvd.mp hev)
  have ho : Nat.Coprime 2 m := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    have hd : 2^(a+1) ∣ n := by
      rw [pow_succ];exact (Nat.mul_dvd_mul_left _ h).trans (dvd_of_eq hm.symm)
    exact Nat.not_succ_le_self _ ((Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp hd)
  have hg : sigma 1 (2^a) + 1 = 2^(a+1) := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    simpa only [one_add_one_eq_two, mul_one] using geom_sum_mul_add (1 : ℕ) (a+1)
  refine ⟨a,m,hm,ha,Nat.coprime_two_left.mp ho,?_⟩
  rw [hm,isMultiplicative_sigma.map_mul_of_coprime (ho.pow_left _),← mul_assoc K] at he
  rw [← hg,Nat.add_sub_cancel];exact he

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
set_option maxHeartbeats 800000 in
private lemma height117 {n r L : ℕ} (hn : 0<n) (hr : 1<r) (he : sigma 1 n=r*n)
    (hl : ∀ p ∈ r.primeFactors, (∑ j ∈ range (n.factorization p+1),p^j) ≤ L) :
    let k := n.primeFactors.card
    let D := (r*k+L+2)^(2^(k*2))
    r ≤ k+2 ∧ n ≤ D*(r*D*k+1)^(2^(k*2)) := by
  intro k D
  have hrp : 0<r := by omega
  obtain ⟨a,m,hd,ho,he'⟩ : ∃ a m : ℕ, n=2^a*m ∧ Odd m ∧
      (2^(a+1)-1)*sigma 1 m=r*2^a*m := by
    rcases Nat.even_or_odd n with hev | ho
    · obtain ⟨a,m,hd,_,ho,h⟩ := setup92 hn hev he
      exact ⟨a,m,hd,ho,h⟩
    · exact ⟨0,n,by simp,ho,by simpa using he⟩
  have hmn : m ∣ n := dvd_of_mul_left_eq _ hd.symm
  have hk : m.primeFactors.card ≤ k := card_le_card fun p hp => Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp,(Nat.dvd_of_mem_primeFactors hp).trans hmn,hn.ne'⟩
  have hexp : 2^(m.primeFactors.card*2) ≤ 2^(k*2) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right 2 hk)
  have hA : 0<2^a := by positivity
  have hM : 2^(a+1)-1+1=2*2^a := by rw [pow_succ']; omega
  refine ⟨(multiplier92 ho hA (by omega) he').trans (Nat.add_le_add_right hk 2),?_⟩
  have hblock (p) (hp : p ∈ r.primeFactors) (b : ℕ) (hb : p^b ∣ n) : sigma 1 (p^b) ≤ L := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hle := (hpr.pow_dvd_iff_le_factorization hn.ne').mp hb
    rw [sigma_one_apply_prime_pow hpr]
    exact (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hle))
      (fun _ _ _ => Nat.zero_le _)).trans (hl p hp)
  have hD : 2^a ≤ D := by
    rcases Nat.even_or_odd r with hev | hodd
    · have hp : 2 ∈ r.primeFactors := Nat.mem_primeFactors.mpr
        ⟨Nat.prime_two,even_iff_two_dvd.mp hev,hrp.ne'⟩
      have hb := hblock 2 hp a (dvd_of_mul_right_eq _ hd.symm)
      exact (mc_block_ratio Nat.prime_two).2.1.trans (hb.trans
        ((show L ≤ r*k+L+2 by omega).trans (Nat.le_self_pow (by positivity) _)))
    let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
    have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
      have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
      unfold w
      split
      · exact (mc_block_ratio hp).1
      · exact hp.pos
    obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (r*k+L+2) _ hw 1 Nat.one_pos
    rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
    rw [mul_one] at hU
    by_cases hsmall : 2^a < U
    · exact hsmall.le.trans (hmax.trans (Nat.pow_le_pow_right (by positivity) hexp))
    obtain ⟨hy,hyw,hg⟩ := cut92 ho (show 0<U by omega)
    rw [mul_one,prod_product] at hprod
    simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
    have hbase : r*m.primeFactors.card+2 ≤ r*k+L+2 := by
      have := Nat.mul_le_mul_left r hk
      omega
    have hden := (Nat.mul_le_mul hbase
      (hyw.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))).trans hprod
    have hratio := distance92 ho hrp hA he' hM hy (not_lt.mp hsmall) hden hg
    have hl' (p) (hp : p ∈ m.primeFactors) (hp' : p ∣ r) : sigma 1 (p^m.factorization p) ≤ U := by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpow := (hpr.pow_dvd_iff_le_factorization ho.pos.ne').mpr (le_refl (m.factorization p))
      exact (hblock p (Nat.mem_primeFactors.mpr ⟨hpr,hp',hrp.ne'⟩) _ (hpow.trans hmn)).trans
        (by omega)
    obtain ⟨u,v,hu,_,heq,_⟩ := prefix92 ho hl' hratio
    obtain ⟨j,hj⟩ := hodd.mul (ho.of_dvd_nat (dvd_of_mul_right_eq v hu.symm))
    omega
  have hm : Odd (2^(a+1)-1) := by rw [Nat.odd_iff]; omega
  have hms : m ≤ sigma 1 m := by
    rw [sigma_apply]
    simpa only [pow_one] using single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_refl m,ho.pos.ne'⟩)
  rw [hd]
  refine Nat.mul_le_mul hD (hms.trans ((fixed92 ho hA hrp hm he').trans ?_))
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.mul_le_mul (Nat.mul_le_mul_left r hD) hk) 1) _).trans
    (Nat.pow_le_pow_right (by positivity) hexp)
-- Adapted from @para1lel's odd_sigma_square for oeis-a339599.R1.H2.R1.
private lemma odd_sigma_square108 (k : ℕ) (hk : Odd k) (hs : Odd (sigma 1 k)) : IsSquare k := by
  induction k using Nat.recOnPosPrimePosCoprime with
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨1, by simp⟩
  | prime_pow p n hp hn =>
    have hpo := (Nat.odd_pow_iff hn.ne').mp hk
    rw [sigma_one_apply_prime_pow hp, Finset.odd_sum_iff_odd_card_odd,
      Finset.filter_eq_self.mpr (fun i _ => hpo.pow), Finset.card_range, Nat.odd_iff] at hs
    have he : Even n := Nat.even_iff.mpr (by omega)
    exact he.isSquare_pow p
  | coprime a b _ _ hab ha hb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.odd_mul] at hs
    rw [Nat.odd_mul] at hk
    exact (ha hk.1 hs.1).mul (hb hk.2 hs.2)

open OMA.S_oeis_a351458
private theorem tail_excludes {p k n : ℕ} (hp : p.Prime) (hlt : p < Nat.nth Nat.Prime k) :
    ¬ p ∣ pexp k n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rw [pexp]
    split
    · exact hp.not_dvd_one
    · rename_i hn
      intro hdiv
      rcases hp.dvd_mul.mp hdiv with hit | hit
      · have eq := hp.dvd_of_dvd_pow hit
        exact (Nat.not_le_of_gt hlt) ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime k)).mp eq).ge
      · have later := hlt.trans ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self k))
        exact ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (Nat.prime_nth_prime k).one_lt) later hit

private theorem first_factor (k n : ℕ) :
    pexp k n=(Nat.nth Nat.Prime k)^(n%(Nat.nth Nat.Prime k))*
      pexp (k+1) (n/(Nat.nth Nat.Prime k)) := by
  by_cases z : n=0
  · subst n
    rw [pexp]
    simp only [Nat.zero_mod,pow_zero,Nat.zero_div,one_mul]
    rw [pexp]
    simp
  · conv_lhs => rw [pexp]
    simp only [dif_neg z]

private theorem exp_positive (k n : ℕ) : 0 < pexp k n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases z : n=0
    · subst n
      rw [pexp]
      simp
    · rw [first_factor]
      exact Nat.mul_pos (Nat.pow_pos (Nat.prime_nth_prime k).pos)
        (ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero z) (Nat.prime_nth_prime k).one_lt) _)

private theorem prefix_head (k t : ℕ) :
    (∏ j ∈ range (t+1),Nat.nth Nat.Prime (k+j)) =
    Nat.nth Nat.Prime k*(∏ j ∈ range t,Nat.nth Nat.Prime ((k+1)+j)) := by
  rw [prod_range_succ']
  simp only [Nat.add_zero]
  rw [Nat.mul_comm]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [show k+(j+1)=(k+1)+j by omega]

private theorem digit_valuation (k t n : ℕ) :
    (pexp k n).factorization (Nat.nth Nat.Prime (k+t)) =
    (n/(∏ j ∈ range t,Nat.nth Nat.Prime (k+j)))%(Nat.nth Nat.Prime (k+t)) := by
  induction t generalizing k n with
  | zero =>
    simp only [add_zero,range_zero,prod_empty,Nat.div_one]
    rw [first_factor, Nat.factorization_mul (pow_ne_zero _ (Nat.prime_nth_prime k).ne_zero)
      (exp_positive _ _).ne', (Nat.prime_nth_prime k).factorization_pow]
    have none := tail_excludes (n:=n/(Nat.nth Nat.Prime k)) (Nat.prime_nth_prime k)
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self k))
    simp [Nat.factorization_eq_zero_of_not_dvd none]
  | succ t ih =>
    have diff : Nat.nth Nat.Prime k ≠ Nat.nth Nat.Prime (k+(t+1)) :=
      ne_of_lt ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega))
    rw [first_factor, Nat.factorization_mul (pow_ne_zero _ (Nat.prime_nth_prime k).ne_zero)
      (exp_positive _ _).ne', (Nat.prime_nth_prime k).factorization_pow]
    rw [prefix_head,← Nat.div_div_eq_div_mul,show k+(t+1)=(k+1)+t by omega] at *
    simpa [Finsupp.single_apply,diff] using ih (k+1) (n/Nat.nth Nat.Prime k)

private theorem at_prime (m p : ℕ) (hp : p.Prime) :
    (A276086 m).factorization p =
    (m/(∏ j ∈ range (Nat.count Nat.Prime p),Nat.nth Nat.Prime j))%p := by
  have dig := digit_valuation 0 (Nat.count Nat.Prime p) m
  simpa only [Nat.zero_add,Nat.nth_count hp,A276086] using dig

private theorem normalized_digits (m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    (r ∣ A276086 m / m.gcd (A276086 m)) ↔
    ∀ p ∈ r.primeFactors, r.factorization p+m.factorization p ≤
       (m/(∏ j ∈ range (Nat.count Nat.Prime p),Nat.nth Nat.Prime j))%p := by
  have pos : 0 < A276086 m := exp_positive 0 m
  have gd := Nat.gcd_dvd_right m (A276086 m)
  have qp : 0 < A276086 m / m.gcd (A276086 m) :=
    Nat.div_pos (Nat.le_of_dvd pos gd) (Nat.gcd_pos_of_pos_left _ hm)
  rw [← Nat.factorization_le_iff_dvd hr.ne' qp.ne',Finsupp.le_def,
    Nat.factorization_div gd,Nat.factorization_gcd hm.ne' pos.ne']
  constructor
  · intro cond p member
    have prime := Nat.prime_of_mem_primeFactors member
    have exp := prime.factorization_pos_of_dvd hr.ne' (Nat.dvd_of_mem_primeFactors member)
    have bound := cond p
    change r.factorization p ≤ (A276086 m).factorization p-min (m.factorization p) ((A276086 m).factorization p) at bound
    rw [← at_prime m p prime]
    omega
  · intro cond p
    change r.factorization p ≤ (A276086 m).factorization p-min (m.factorization p) ((A276086 m).factorization p)
    by_cases mem : p∈r.primeFactors
    · have bound := cond p mem
      rw [← at_prime m p (Nat.prime_of_mem_primeFactors mem)] at bound
      omega
    · have h : p∉r.factorization.support := by simpa only [Nat.support_factorization] using mem
      rw [Finsupp.notMem_support_iff.mp h]
      omega
private lemma digit118 {m p b : ℕ} (hm : 0 < m) (hp : p.Prime) (hb : 0 < b) :
    p^b ∣ A276086 m / m.gcd (A276086 m) ↔
      b + m.factorization p ≤ (m/(∏ j ∈ range (Nat.count Nat.Prime p),Nat.nth Nat.Prime j))%p := by
  rw [normalized_digits m _ hm (pow_pos hp.pos b), Nat.primeFactors_prime_pow hb.ne' hp]
  simp [hp.factorization_pow]

private lemma prefix118 (k m : ℕ) (hd : (∏ j ∈ range k,Nat.nth Nat.Prime (0+j)) ∣ m)
    (hp : Nat.nth Nat.Prime k ∣ m) :
    (m/(∏ j ∈ range k,Nat.nth Nat.Prime j))%Nat.nth Nat.Prime k = 0 := by
  simp only [zero_add] at hd
  let P := ∏ j ∈ range k,Nat.nth Nat.Prime j
  have hn : ¬ Nat.nth Nat.Prime k ∣ P := by
    intro h
    obtain ⟨j,hj,hdiv⟩ := ((Nat.prime_nth_prime k).prime.dvd_finsetProd_iff (Nat.nth Nat.Prime)).mp h
    exact (not_le_of_gt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (mem_range.mp hj)))
      (Nat.le_of_dvd (Nat.prime_nth_prime j).pos hdiv)
  rw [← Nat.dvd_iff_mod_eq_zero]
  exact ((Nat.prime_nth_prime k).dvd_mul.mp
    (show Nat.nth Nat.Prime k ∣ P*(m/P) by rw [Nat.mul_div_cancel' hd]; exact hp)).resolve_left hn

private lemma large118 {m p b : ℕ} (hp : p.Prime) (hb : 0 < b) (hd : p ∣ m)
    (he : 0 < m.factorization p)
    (ht : b + m.factorization p ≤ (m/(∏ j ∈ range (Nat.count Nat.Prime p),Nat.nth Nat.Prime j))%p) :
    3 < p := by
  have hh := ht.trans_lt (Nat.mod_lt _ hp.pos)
  by_contra h
  have hp3 : p = 3 := by omega
  subst p
  have hzero : Nat.nth Nat.Prime 0 = 2 := by
    simpa only [show Nat.count Nat.Prime 2 = 0 by decide] using Nat.nth_count Nat.prime_two
  rw [show Nat.count Nat.Prime 3 = 1 by decide,prod_range_one,hzero] at ht
  omega

private lemma bound118 {m p b : ℕ} (hm : 0 < m) (hp : p.Prime) (hb : 0 < b)
    (hs : ArithmeticFunction.sigma 1 m = p^b*m) (hc : m.factorization p < p^b) :
    let k := m.primeFactors.card
    let r := p^b
    let D := (r*k+r^r+2)^(2^(k*2))
    r ≤ k+2 ∧ m ≤ D*(r*D*k+1)^(2^(k*2)) := by
  apply height117 hm (one_lt_pow₀ hp.one_lt hb.ne') hs
  intro q hq
  rw [Nat.primeFactors_prime_pow hb.ne' hp,mem_singleton] at hq
  subst q
  have h := geom_sum_mul_add (p-1) (m.factorization p+1)
  rw [Nat.sub_add_cancel hp.one_lt.le] at h
  exact (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.one_lt)).trans
    (((Nat.le_succ _).trans_eq h).trans ((Nat.pow_le_pow_left (Nat.le_self_pow hb.ne' p) _).trans
      (Nat.pow_le_pow_right (pow_pos hp.pos b) hc)))

/-- A false positive requires a shared prime above three and a short valuation. -/
def H1 : Prop := ∀ k p b : ℕ, p.Prime → 3 < p → 0 < b →
    let r := p^b
    let D := (r*k+r^r+2)^(2^(k*2))
    r ≤ k+2 → ∀ m : ℕ, 0 < m → m ≤ D*(r*D*k+1)^(2^(k*2)) →
    m.primeFactors.card=k → ArithmeticFunction.sigma 1 m=r*m → p ∣ m →
    b+m.factorization p < p →
    b+m.factorization p ≤ (m/(∏ j ∈ range (Nat.count Nat.Prime p),Nat.nth Nat.Prime j))%p →
    m.factorization p+1 ∣ b

/-- The reverse direction only tests valuations one less than a divisor of b.
For odd inputs and odd multipliers, enumerate squares only. -/
def H2 : Prop := ∀ k p b : ℕ, p.Prime → 0 < b →
    let P := ∏ j ∈ range (Nat.count Nat.Prime p),Nat.nth Nat.Prime j
    let r := p^b
    let D := (r*k+r^r+2)^(2^(k*2))
    r ≤ k+2 → ∀ m : ℕ, 0 < m → m ≤ D*(r*D*k+1)^(2^(k*2)) →
    m.primeFactors.card=k → (Odd p → Odd m → IsSquare m) →
    (b ≠ 1 ∨ ¬ P ∣ m) → ArithmeticFunction.sigma 1 m=r*m →
    m.factorization p+1 ∣ b → b+m.factorization p ≤ (m/P)%p

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → OMA.R_oeis_a351458_R1.H1 := by
  intro forward backward k m b hm hb hs hcase
  let p := Nat.nth Nat.Prime k
  have hp : p.Prime := Nat.prime_nth_prime k
  have eq : ArithmeticFunction.sigma 1 m = p^b*m := by rw [sigma_one_apply];exact hs
  have hk : Nat.count Nat.Prime p = k := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
  have rev (hd : m.factorization p+1 ∣ b) :
      b+m.factorization p ≤ (m/(∏ j ∈ range (Nat.count Nat.Prime p),Nat.nth Nat.Prime j))%p := by
    have hle := Nat.le_of_dvd hb hd
    have hc : m.factorization p < p^b := hle.trans
      ((Nat.lt_two_pow_self (n := b)).le.trans (Nat.pow_le_pow_left hp.two_le _))
    obtain ⟨hr,hbound⟩ := bound118 hm hp hb eq hc
    refine backward _ p b hp hb hr m hm hbound rfl ?_ ?_ eq hd
    · intro ho hn
      apply odd_sigma_square108 m hn
      rw [eq]
      exact ho.pow.mul hn
    · simpa only [hk,zero_add] using hcase
  split
  · rintro hd
    rename_i h
    have hrev := rev hd
    rw [hk,prefix118 k m h.1 h.2] at hrev
    omega
  · rw [digit118 hm hp hb]
    refine ⟨fun ht => ?_,rev⟩
    by_cases hpm : p ∣ m
    · have hv := hp.factorization_pos_of_dvd hm.ne' hpm
      have hlarge := large118 hp hb hpm hv ht
      have hlt := ht.trans_lt (Nat.mod_lt _ hp.pos)
      have hc : m.factorization p < p^b := lt_of_lt_of_le (by omega : m.factorization p < p)
        (Nat.le_self_pow hb.ne' p)
      obtain ⟨hr,hbound⟩ := bound118 hm hp hb eq hc
      exact forward _ p b hp hlarge hb hr m hm hbound rfl eq hpm hlt ht
    · change m.factorization p+1 ∣ b
      rw [Nat.factorization_eq_zero_of_not_dvd hpm,zero_add]
      exact one_dvd _

end OMA.R_oeis_a351458_R1_H1_R1
