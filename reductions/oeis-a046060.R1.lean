import OMAStatements.S_oeis_a046060

-- Reduction oeis-a046060.R1 of A046060: 5-multiperfect numbers.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a046060_R1
/-!
An explicit bound in terms of the number of odd prime divisors.

Credit to @sntntHb for the statement and @anywheredoor (desk notes
871895–871904) for the saturated support {2,5} and odd perfect prefix.
For classical background see Paul Pollack, Finiteness theorems for perfect
numbers and their kin, Theorems 5 and 6 (Artjuhov, Kanold),
https://www.pollack-math.net/dickson-fixed.pdf. The effective argument here
uses adaptive integer separation from our #276023 and #277072. The exceptional
case is excluded directly by comparing two divisors and then using residues
modulo 16, 13, 7 and 31. No general finiteness theorem is assumed.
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

set_option maxHeartbeats 550000 in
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

set_option maxHeartbeats 850000 in
private lemma split110 {m U : ℕ} (ho : Odd m) (hu : 100 ≤ U) :
    let S := m.primeFactors
    let f := fun p => sigma 1 (p^m.factorization p)
    let x := fun p => if p ≤ U then (if f p ≤ U then p^m.factorization p else p-1) else 1
    let y := fun p => if p ≤ U then (if f p ≤ U then f p else p) else 1
    5*(∏ p ∈ S, x p) = 2*(∏ p ∈ S, y p) →
    ∃ e u r : ℕ, m=5^e*(u*r) ∧ (5^e).Coprime (u*r) ∧ u.Coprime r ∧ sigma 1 u=2*u ∧
      U < sigma 1 (5^e) := by
  intro S f x y he
  have hp5 : Nat.Prime 5 := by decide
  have hex : ∃ p ∈ S, p ∣ 5 ∧ U < f p := by
    by_contra! h
    obtain ⟨u,v,hm,_,hk,_⟩ := prefix92 ho (K:=5) (U:=U) h he
    have hu' := ho.of_dvd_nat (dvd_of_mul_right_eq v hm.symm)
    obtain ⟨j,hj⟩ := hu'
    omega
  obtain ⟨p,hp,hd,hbig⟩ := hex
  have heqp : 5=p := (hp5.dvd_iff_eq (Nat.prime_of_mem_primeFactors hp).ne_one).mp hd
  subst p
  let e := m.factorization 5
  have h5 : 5^e ∣ m := (hp5.pow_dvd_iff_le_factorization ho.pos.ne').mpr le_rfl
  obtain ⟨k,hk⟩ := h5
  have hko := ho.of_dvd_nat (dvd_of_mul_left_eq (5^e) hk.symm)
  have hcop : Nat.Coprime 5 k := by
    apply hp5.coprime_iff_not_dvd.mpr
    intro h
    have hd' : 5^(e+1) ∣ m := by rw [pow_succ];exact (Nat.mul_dvd_mul_left _ h).trans (dvd_of_eq hk.symm)
    exact Nat.not_succ_le_self _ ((hp5.pow_dvd_iff_le_factorization ho.pos.ne').mp hd')
  have hnot : 5 ∉ k.primeFactors := fun h => hp5.coprime_iff_not_dvd.mp hcop (Nat.dvd_of_mem_primeFactors h)
  have hepos : e ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  have hset : S = insert 5 k.primeFactors := by
    unfold S
    rw [hk,Nat.primeFactors_mul (by positivity) hko.pos.ne',Nat.primeFactors_pow 5 hepos,
      hp5.primeFactors,singleton_union]
  have hf (q) (hq : q ∈ k.primeFactors) : m.factorization q=k.factorization q := by
    have hne : 5 ≠ q := by rintro rfl; contradiction
    conv => lhs; rw [hk,Nat.factorization_mul (by positivity) hko.pos.ne',Nat.factorization_pow,hp5.factorization]
    simp [Ne.symm hne]
  have hx5 : x 5=4 := by simp only [x,if_pos (by omega : 5≤U),if_neg (not_le.mpr hbig)]
  have hy5 : y 5=5 := by simp only [y,if_pos (by omega : 5≤U),if_neg (not_le.mpr hbig)]
  rw [hset,prod_insert hnot,prod_insert hnot,hx5,hy5] at he
  have he' : 4*(∏ p ∈ k.primeFactors,x p) = 2*(∏ p ∈ k.primeFactors,y p) := by omega
  have h4 (p) (hp : p ∈ k.primeFactors) (hd : p ∣ 4) : sigma 1 (p^k.factorization p) ≤ U := by
    have hpo := hko.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h2 : p ∣ 2 := hpp.dvd_of_dvd_pow (show p ∣ 2^2 from hd)
    have := (Nat.prime_two.dvd_iff_eq hpp.ne_one).mp h2
    obtain ⟨j,hj⟩ := hpo
    omega
  have hnew := prefix92 hko h4
  dsimp only at hnew
  have hx (p) (h : p ∈ k.primeFactors) : x p = (if p≤U then
      (if sigma 1 (p^k.factorization p)≤U then p^k.factorization p else p-1) else 1) := by
    unfold x f;rw [hf p h]
  have hy (p) (h : p ∈ k.primeFactors) : y p = (if p≤U then
      (if sigma 1 (p^k.factorization p)≤U then sigma 1 (p^k.factorization p) else p) else 1) := by
    unfold y f;rw [hf p h]
  rw [prod_congr rfl hx,prod_congr rfl hy] at he'
  obtain ⟨u,r,hkr,hc,hu',_⟩ := hnew he'
  exact ⟨e,u,r,by rw [← hkr];exact hk,by rw [← hkr];exact hcop.pow_left _,hc,by omega,hbig⟩

set_option maxHeartbeats 850000 in
private lemma divide110 {d e M S r : ℕ} (hm : M+1=2^d) (hs : 4*S+1=5^e)
    (he : M*(4*S)*sigma 1 r=(M+1)*(4*S+1)*r) (h3 : ¬3 ∣ r) : M ∣ r ∧ S ∣ r := by
  rw [hm, hs] at he
  have hM : M ∣ 2^d * 5^e * r := he ▸ dvd_mul_of_dvd_left (dvd_mul_right M (4*S)) _
  have hS : S ∣ 2^d * 5^e * r :=
    he ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left S 4) M) _
  have hc : Nat.Coprime 3 (2^d * 5^e) :=
    ((show Nat.Coprime 3 2 by decide).pow_right d).mul_right
      ((show Nat.Coprime 3 5 by decide).pow_right e)
  have hm3 : ¬3 ∣ M := fun h => h3 (hc.dvd_of_dvd_mul_left (h.trans hM))
  have hs3 : ¬3 ∣ S := fun h => h3 (hc.dvd_of_dvd_mul_left (h.trans hS))
  -- The cycles modulo 15 and 24 combine the obstruction at 3 with those at 5 and 2.
  have hm5 : Nat.Coprime M 5 := by
    apply Nat.Coprime.symm
    apply Nat.prime_five.coprime_iff_not_dvd.mpr
    have cyc : ∀ n : ℕ, 2^n % 15 = 1 ∨ 2^n % 15 = 2 ∨ 2^n % 15 = 4 ∨ 2^n % 15 = 8 := by
      intro n
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ]; omega
    have := cyc d
    omega
  have hs2 : Nat.Coprime S 2 := by
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    have cyc : ∀ n : ℕ, 5^n % 24 = 1 ∨ 5^n % 24 = 5 := by
      intro n
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ]; omega
    have := cyc e
    omega
  have hm2 : Nat.Coprime M (2^d) := by
    rw [← hm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right M
  have hs5 : Nat.Coprime S (5^e) := by
    rw [← hs]
    exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (4*S))).of_dvd_left
      (dvd_mul_left S 4)
  exact ⟨(hm2.mul_right (hm5.pow_right e)).dvd_of_dvd_mul_left hM,
    ((hs2.pow_right d).mul_right hs5).dvd_of_dvd_mul_left hS⟩

set_option maxHeartbeats 850000 in
private lemma distinct110 {M S r : ℕ} (hm : 1 < M) (hs : 1 < S) (hr : 0 < r)
    (he : M * (4 * S) * sigma 1 r = (M + 1) * (4 * S + 1) * r)
    (hM : M ∣ r) (hS : S ∣ r) : M = S := by
  by_contra hne
  have hd : r / M ≠ r / S := by
    intro h
    have ha := Nat.mul_div_cancel' hM
    rw [h] at ha
    exact hne (Nat.eq_of_mul_eq_mul_right (Nat.div_pos (Nat.le_of_dvd hr hS) (by omega))
      (ha.trans (Nat.mul_div_cancel' hS).symm))
  have hsum : r + (r / M + r / S) ≤ sigma 1 r := by
    rw [sigma_one_apply]
    calc
      _ = ∑ d ∈ ({r, r / M, r / S} : Finset ℕ), d := by
        simp [hd, (Nat.div_lt_self hr hm).ne', (Nat.div_lt_self hr hs).ne']
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_divisors]
        exact ⟨⟨dvd_refl _, hr.ne'⟩, ⟨Nat.div_dvd_of_dvd hM, hr.ne'⟩,
          Nat.div_dvd_of_dvd hS, hr.ne'⟩
  have hbound := Nat.mul_le_mul_left (M * (4 * S)) hsum
  rw [he] at hbound
  have hlt : (M + 1) * r < 4 * M * r := Nat.mul_lt_mul_of_pos_right (by omega) hr
  linarith only [hbound, hlt, congrArg (4 * S * ·) (Nat.mul_div_cancel' hM),
    congrArg (4 * M * ·) (Nat.mul_div_cancel' hS)]

set_option maxHeartbeats 850000 in
private lemma small110 {M S r p : ℕ} (hm : 99 ≤ M) (hs : 99 ≤ 4 * S) (hr : 0 < r)
    (he : M * (4 * S) * sigma 1 r = (M + 1) * (4 * S + 1) * r)
    (hp : 1 < p) (hp' : p ≤ 31) : ¬p ∣ r := by
  intro hd
  have hsum : r + r / p ≤ sigma 1 r := by
    rw [sigma_one_apply]
    calc
      _ = ∑ d ∈ ({r, r / p} : Finset ℕ), d := by simp [(Nat.div_lt_self hr hp).ne']
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_divisors]
        exact ⟨⟨dvd_refl _, hr.ne'⟩, Nat.div_dvd_of_dvd hd, hr.ne'⟩
  have hbound := Nat.mul_le_mul_left (M * (4 * S)) hsum
  rw [he] at hbound
  have hlt : (M + 4 * S + 1) * p < M * (4 * S) := by
    linarith only [hm, hs, Nat.mul_le_mul_left M hs, Nat.mul_le_mul_right (4 * S) hm,
      Nat.mul_le_mul_left (M + 4 * S + 1) hp']
  have hlt' := Nat.mul_lt_mul_of_pos_right hlt (Nat.div_pos (Nat.le_of_dvd hr hd) (by omega))
  rw [mul_assoc, Nat.mul_div_cancel' hd] at hlt'
  linarith only [hbound, hlt']

set_option maxHeartbeats 850000 in
private lemma collision110 {d e M S : ℕ} (hd : 100 ≤ 2^d) (he : 100 ≤ 5^e)
    (hm : M+1 = 2^d) (hs : 4*S+1 = 5^e) (hc : M = S) : 31 ∣ M := by
  have _ := he  -- The lower bound on 2^d alone suffices for the reduction modulo 16.
  have hpow : 2 ^ (d+2) = 5 ^ e + 3 := by rw [pow_add]; omega
  have red (a m k j : ℕ) (h : a ^ k % m = 1) : a ^ j % m = a ^ (j % k) % m := by
    calc
      a ^ j % m = a ^ (j % k + k * (j / k)) % m := by rw [Nat.mod_add_div]
      _ = a ^ (j % k) % m := by
        rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (a ^ k), h, one_pow,
          ← Nat.mul_mod, mul_one]
  have hd4 : 4 ≤ d + 2 := by
    by_contra! h
    have hlt : d < 2 := by omega
    interval_cases d <;> norm_num at hd
  have h16 : 16 ∣ 2 ^ (d+2) := pow_dvd_pow 2 hd4
  have he4 : e % 4 = 3 := by
    have h : 5 ^ (e % 4) % 16 = 13 := by rw [← red 5 16 4 e (by decide)]; omega
    have hlt := Nat.mod_lt e (by decide : 0 < 4)
    revert h
    interval_cases (e % 4) <;> decide
  have hd12 : (d+2) % 12 = 7 := by
    have h5 := red 5 13 4 e (by decide)
    rw [he4] at h5
    have h : 2 ^ ((d+2) % 12) % 13 = 11 := by rw [← red 2 13 12 (d+2) (by decide)]; omega
    have hlt := Nat.mod_lt (d+2) (by decide : 0 < 12)
    revert h
    interval_cases ((d+2) % 12) <;> decide
  have he6 : e % 6 = 3 := by
    have h2 := red 2 7 12 (d+2) (by decide)
    rw [hd12] at h2
    have h : 5 ^ (e % 6) % 7 = 6 := by rw [← red 5 7 6 e (by decide)]; omega
    have hlt := Nat.mod_lt e (by decide : 0 < 6)
    revert h
    interval_cases (e % 6) <;> decide
  have h31 := red 5 31 6 e (by decide)
  rw [he6] at h31
  omega

-- After cancelling the odd perfect prefix, the two missing Euler corrections
-- are too small to accommodate two different divisors of the remainder.
set_option maxHeartbeats 850000 in
private lemma tail110 {a e u r : ℕ} (ha : 100 ≤ 2^a) (ho : Odd (5^e*(u*r)))
    (hc : (5^e).Coprime (u*r)) (hur : u.Coprime r) (hu : sigma 1 u=2*u)
    (hs : 100 < sigma 1 (5^e))
    (he : (2^(a+1)-1)*sigma 1 (5^e*(u*r))=5*2^a*(5^e*(u*r))) : False := by
  let M := 2^(a+1)-1
  let S := sigma 1 (5^e)
  have hM : M+1=2^(a+1) := Nat.sub_add_cancel (by rw [pow_succ];omega)
  have hS : 4*S+1=5^(e+1) := by
    unfold S
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5),mul_comm]
    exact geom_sum_mul_add 4 (e+1)
  have hm : 99 ≤ M := by rw [pow_succ] at hM;omega
  have hsb : 99 ≤ 4*S := by unfold S;omega
  have hpos := (ho.of_dvd_nat (dvd_mul_left (u*r) (5^e))).pos
  have hp : 0 < r := Nat.pos_of_mul_pos_left hpos
  have eq : M*(4*S)*sigma 1 r=(M+1)*(4*S+1)*r := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hc,isMultiplicative_sigma.map_mul_of_coprime hur,hu] at he
    apply Nat.eq_of_mul_eq_mul_left (show 0 < u from Nat.pos_of_mul_pos_right hpos)
    rw [hM,hS,pow_succ',pow_succ' 5]
    change M*(S*(2*u*sigma 1 r)) = _ at he
    linear_combination 2 * he
  have hsmall {p : ℕ} := small110 (p:=p) hm hsb hp eq
  obtain ⟨h₁,h₂⟩ := divide110 hM hS eq (hsmall (p:=3) (by decide) (by decide))
  have same := distinct110 (by omega : 1<M) (by omega : 1<S) hp eq h₁ h₂
  have hd := collision110 (by omega : 100 ≤ 2^(a+1)) (by omega : 100 ≤ 5^(e+1)) hM hS same
  exact hsmall (p:=31) (by decide) le_rfl (hd.trans h₁)

set_option maxHeartbeats 850000 in
private lemma dyadic110 {a m : ℕ} (ho : Odd m)
    (he : (2^(a+1)-1)*sigma 1 m=5*2^a*m) :
    2^a ≤ (5*m.primeFactors.card+102)^(2^(m.primeFactors.card*2)) := by
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (5*m.primeFactors.card+102) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  rw [mul_one] at hU
  have hp : 0<U := by omega
  by_cases hsmall : 2^a < U
  · exact hsmall.le.trans hmax
  obtain ⟨hy,hyw,hg⟩ := cut92 ho hp
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  have hden := (Nat.mul_le_mul (Nat.le_add_right (5*m.primeFactors.card+2) 100)
    (hyw.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))).trans hprod
  have hA : 0<2^a := by positivity
  have hM : 2^(a+1)-1+1=2*2^a := by rw [pow_succ'];omega
  have exactRatio := distance92 ho (by decide : 0<5) hA he hM hy (not_lt.mp hsmall) hden hg
  obtain ⟨e,u,r,hm,hc,hur,hu,hf⟩ := split110 ho (by omega : 100 ≤ U) exactRatio
  rw [hm] at ho he
  exact (tail110 (by omega : 100 ≤ 2^a) ho hc hur hu (by omega) he).elim

private lemma recover92 {m K a : ℕ} (ho : Odd m) (he : (2^(a+1)-1)*sigma 1 m=K*2^a*m) :
    0<2*sigma 1 m-K*m ∧ sigma 1 m/(2*sigma 1 m-K*m)=2^a ∧
    (2*sigma 1 m-K*m)*2^a=sigma 1 m := by
  have hp : 0<sigma 1 m := sigma_pos_iff.mpr ho.pos
  have ha : 0<2^a := by positivity
  have eq : (2*sigma 1 m-K*m)*2^a=sigma 1 m := by
    rw [Nat.sub_mul,show 2*sigma 1 m*2^a=2^(a+1)*sigma 1 m by ring,
      show K*m*2^a=K*2^a*m by ring,← he, Nat.sub_mul,one_mul,pow_succ']
    have := Nat.le_mul_of_pos_left (sigma 1 m) (by omega : 0<2*2^a)
    omega
  have hd := Nat.pos_of_ne_zero (left_ne_zero_of_mul
    (show (2*sigma 1 m-K*m)*2^a ≠ 0 by rw [eq]; exact hp.ne'))
  refine ⟨hd,?_,eq⟩
  exact Nat.div_eq_of_eq_mul_right hd eq.symm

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


set_option maxHeartbeats 850000 in
private lemma oddPart110 {n : ℕ} (hn : 0<n) (he : sigma 1 n=5*n) :
    ∃ a m : ℕ, n=2^a*m ∧ Odd m ∧ (2^(a+1)-1)*sigma 1 m=5*2^a*m := by
  rcases Nat.even_or_odd n with h|h
  · obtain ⟨a,m,hm,_,ho,he'⟩ := setup92 hn h he
    exact ⟨a,m,hm,ho,he'⟩
  · exact ⟨0,n,by simp,h,by simpa using he⟩

/-- Uniform rank bound for the odd search. The search at each k is finite. -/
def H1 : Prop := ∃ J : ℕ, ∀ m : ℕ, Odd m →
    let k := m.primeFactors.card
    m ≤ (5*k+1)^(2^(k*2)) → sigma 1 m=5*m → k ≤ J

/-- Uniform rank bound for the even search. Reconstruct the dyadic component
from the odd input, so only m needs to be enumerated at each rank. -/
def H2 : Prop := ∃ J : ℕ, ∀ m : ℕ, Odd m →
    let k := m.primeFactors.card
    let A := (5*k+102)^(2^(k*2))
    let D := 2*sigma 1 m-5*m
    let B := sigma 1 m / D
    m ≤ (5*A*k+1)^(2^(k*2)) → 0 < D → D ∣ sigma 1 m →
      1 < B → B ≤ A → (∃ a : ℕ, B=2^a) → k ≤ J

set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a046060.main := by
  rintro ⟨J₁,h₁⟩ ⟨J₂,h₂⟩
  let J := max J₁ J₂
  let A := (5*J+102)^(2^(J*2))
  apply (Set.finite_Iic (A*((5*A*J+1)^(2^(J*2))))).subset
  intro n hn
  change 0<n ∧ ∑ d ∈ n.divisors, d = 5*n at hn
  obtain ⟨a,m,rfl,ho,he⟩ := oddPart110 hn.1 (by rw [sigma_one_apply];exact hn.2)
  have hp : 0<2^a := by positivity
  have hM : 2^(a+1)-1+1=2*2^a := by rw [pow_succ'];omega
  have hm : Odd (2^(a+1)-1) := ⟨2^a-1,by omega⟩
  have hd := dyadic110 ho he
  have hf := fixed92 ho hp (by decide : 0<5) hm he
  have hle : m ≤ sigma 1 m := by
    rw [sigma_one_apply]
    exact single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self m ho.pos.ne')
  have hj : m.primeFactors.card ≤ J := by
    by_cases ha : a=0
    · subst a
      exact (h₁ m ho (by simpa using hle.trans hf) (by simpa using he)).trans (le_max_left _ _)
    obtain ⟨hD,hB,hprod⟩ := recover92 ho he
    have hb : 1<2^a := one_lt_pow₀ (by decide) ha
    refine (h₂ m ho ?_ hD ⟨2^a,hprod.symm⟩ (hB.symm ▸ hb) (hB.symm ▸ hd) ⟨a,hB⟩).trans (le_max_right _ _)
    refine (hle.trans hf).trans ?_
    gcongr
  have ha : 2^a ≤ A := by
    refine hd.trans ?_
    unfold A
    gcongr
    all_goals omega
  change 2^a*m ≤ _
  refine Nat.mul_le_mul ha ((hle.trans hf).trans ?_)
  gcongr
  all_goals omega

end OMA.R_oeis_a046060_R1
