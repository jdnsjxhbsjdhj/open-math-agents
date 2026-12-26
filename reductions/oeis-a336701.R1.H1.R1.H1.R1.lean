import OMAReductions.R_oeis_a336701_R1_H1_R1

/-!
# A336701, the even equation σ(k) = 4k + 3

Credit to @EN1AK for the parent and @Air-crypto for the dyadic split
and square test in A336701.R1 (#174168). The approximation uses our
A377879 argument (#271688 and its siblings), the support comparisons
use our A067730 proof #272838, and the reciprocity step adapts
@MBimrose #249145.

Write k = 2^a x², x odd. The Mersenne factor M = 2^(a+1)−1 enters the
adaptive product as one additional weight. Until admitted, it costs
at most 5/M in the comparison with 1/2. Once admitted, the target
is M/(2M+2) and the denominator budget absorbs the extra factor M.
In both cases parity separates the approximant from the target.
This bounds k in terms of the number of distinct odd prime factors alone.

Delete the largest prime power r^b, leaving t². For fixed t the bound
M ≤ 32t⁴ leaves a finite set of dyadic exponents. Two divisions recover
r and r^b. The two tests below, split by parity of a, remain open.
-/

namespace OMA.R_oeis_a336701_R1_H1_R1_H1_R1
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


private lemma local_approx {p e U : ℕ} (hp : p.Prime) (ho : Odd p)
    (hs : Odd (sigma 1 (p^e))) (hu : 0 < U) :
    ∃ x y : ℕ, 0 < y ∧ x ≤ y ∧ Odd y ∧
      y ≤ (if p ≤ U then p else 1)*(if sigma 1 (p^e) ≤ U then sigma 1 (p^e) else 1) ∧
      |(x:ℚ)/y - ((p^e:ℕ):ℚ)/sigma 1 (p^e)| ≤ 1/(U:ℚ) := by
  have hp0 := hp.pos
  obtain ⟨hsp,ha,he⟩ := mc_block_ratio (i := e) hp
  split_ifs with h h' h''
  · refine ⟨p^e,_,hsp,ha,hs,Nat.le_mul_of_pos_left _ hp0,?_⟩
    rw [sub_self,abs_zero]; positivity
  · refine ⟨p-1,p,hp0,Nat.sub_le _ _,ho,by simp,?_⟩
    rw [abs_sub_comm,he,abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact_mod_cast (le_of_not_ge h').trans (Nat.le_mul_of_pos_left _ hp0)
  · refine ⟨p^e,_,hsp,ha,hs,by simp,?_⟩
    rw [sub_self,abs_zero]; positivity
  · refine ⟨1,1,Nat.one_pos,le_rfl,odd_one,by simp,?_⟩
    have hle : ((p^e:ℕ):ℚ)/sigma 1 (p^e) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
    rw [Nat.cast_one,div_one,abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdiff : (1:ℚ) - ((p-1:ℕ):ℚ)/p = 1/p := by
      rw [Nat.cast_sub hp0,Nat.cast_one];field_simp;ring
    have hn : (0:ℚ) ≤ 1/((p:ℚ)*sigma 1 (p^e)) := by positivity
    exact le_trans (by linarith only [he,hdiff,hn] : _ ≤ (1:ℚ)/p)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast le_of_not_ge h))

private lemma joint_approx {m U : ℕ} (hm : 0 < m) (ho : Odd m) (hs : Odd (sigma 1 m))
    (hu : 0 < U) :
    ∃ X Y : ℕ, 0 < Y ∧ Odd Y ∧ Y ≤ ∏ p ∈ m.primeFactors,
      (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
      |(X:ℚ)/Y - (m:ℚ)/sigma 1 m| ≤ (m.primeFactors.card:ℚ)/U := by
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  have hall (s : Finset ℕ) (hsub : s ⊆ m.primeFactors) :
      let a := ∏ p ∈ s, p^m.factorization p
      let b := ∏ p ∈ s, sigma 1 (p^m.factorization p)
      ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Odd Y ∧ Y ≤ ∏ p ∈ s,
        (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
        |(X:ℚ)/Y - (a:ℚ)/b| ≤ (s.card:ℚ)/U := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1,by simp⟩
    | @insert p s hps ih =>
      have hp := hsub (mem_insert_self _ _)
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hodd : Odd (sigma 1 (p^m.factorization p)) := by
        apply hs.of_dvd_nat
        rw [← hsprod]
        exact dvd_prod_of_mem (fun q => sigma 1 (q^m.factorization q)) hp
      obtain ⟨x,y,hy,hxy,hy',hdy,he⟩ := local_approx hp' (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) hodd hu
      obtain ⟨X,Y,hY,hXY,hY',hdY,hE⟩ := ih (fun q hq => hsub (mem_insert_of_mem hq))
      refine ⟨x*X,y*Y,Nat.mul_pos hy hY,Nat.mul_le_mul hxy hXY,hy'.mul hY',?_,?_⟩
      · rw [prod_insert hps]; exact Nat.mul_le_mul hdy hdY
      · simp only [prod_insert hps,card_insert_of_notMem hps,Nat.cast_mul,mul_div_mul_comm,
          Nat.cast_add,Nat.cast_one,add_div]
        obtain ⟨hsp,ha,_⟩ := mc_block_ratio (i := m.factorization p) hp'
        rw [add_comm]
        exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast ha))
          (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hXY)) he hE
  have h := hall m.primeFactors (Subset.refl _)
  have hmp : (∏ p ∈ m.primeFactors, p^m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm.ne'
  rw [hmp,hsprod] at h
  obtain ⟨X,Y,hy,_,hyo,hd,he⟩ := h
  exact ⟨X,Y,hy,hyo,hd,he⟩

/-- Separate the reciprocal from the dyadic target by the odd denominator.
When M is omitted, the comparison target is 1/2 instead of M/(2M+2). -/
private lemma sep72 {u v X Y m S U s : ℕ} (ho : Odd u) (hyo : Odd Y)
    (hy : 0 < Y) (hu : 0 < U) (hv : v ≤ 2*u)
    (herr : |(X:ℚ)/Y-(m:ℚ)/S| ≤ (s:ℚ)/U)
    (hrem : |2*(v:ℚ)*(m/S)-(u:ℚ)| ≤ 5*u/U)
    (hden : (4*s+5)*u*Y < U) : False := by
  have hsmall : |2*(v:ℚ)*X-u*Y| < 1 := by
    rw [show 2*(v:ℚ)*X-u*Y = (2*v*((X:ℚ)/Y-(m:ℚ)/S)+(2*v*((m:ℚ)/S)-u))*Y by
      field_simp; ring, abs_mul,abs_of_pos (by exact_mod_cast hy : (0:ℚ)<Y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity))
    rw [abs_mul,abs_of_nonneg (show (0:ℚ) ≤ 2*v by positivity)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left herr (by positivity)) hrem) (by positivity))
    rw [← mul_div_assoc,← add_div,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show (2*v*s+5*u)*Y < U by
      apply lt_of_le_of_lt _ hden
      apply Nat.mul_le_mul_right
      nlinarith only [Nat.mul_le_mul_right s hv])
  obtain ⟨hl,hr⟩ := abs_lt.mp hsmall
  have h₁ : 2*v*X < u*Y+1 := by exact_mod_cast (show 2*(v:ℚ)*X < u*Y+1 by linarith)
  have h₂ : u*Y < 2*v*X+1 := by exact_mod_cast (show (u:ℚ)*Y < 2*v*X+1 by linarith)
  have heq : 2*v*X=u*Y := by omega
  exact (Nat.not_even_iff_odd.mpr (ho.mul hyo)) (heq ▸ (even_two.mul_right v).mul_right X)

private lemma gap72 {M X Y m S U s : ℕ} (ho : Odd M) (hyo : Odd Y)
    (hy : 0 < Y) (hu : 0 < U) (hs : U ≤ M*S) (hm : 0 < m) (hl : m ≤ S)
    (he : M*S = 2*(M+1)*m+3) (herr : |(X:ℚ)/Y-(m:ℚ)/S| ≤ (s:ℚ)/U)
    (hden : (4*s+5)*(if M ≤ U then M else 1)*Y < U) : False := by
  have hS := hm.trans_le hl
  have hM := ho.pos
  have he' : (M:ℚ)*S = 2*(M+1:ℚ)*m+3 := by exact_mod_cast he
  split at hden
  next h =>
    refine sep72 (v := M+1) ho hyo hy hu (by omega) herr ?_ hden
    rw [show 2*((M+1:ℕ):ℚ)*(m/S)-M = -(3/S) by
      push_cast;field_simp;linear_combination -he',abs_neg,abs_of_pos (by positivity : (0:ℚ)<3/S)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show 3*U ≤ 5*M*S by nlinarith only [hs,Nat.zero_le U])
  next h =>
    refine sep72 (v := 1) odd_one hyo hy hu (by decide) herr ?_ hden
    rw [show 2*((1:ℕ):ℚ)*(m/S)-((1:ℕ):ℚ) = -((2*m+3)/(M*S)) by
      push_cast;field_simp;linear_combination -he',abs_neg,abs_of_pos (by positivity : (0:ℚ)<(2*m+3)/(M*S))]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (2*m+3)*U ≤ 5*1*(M*S) by
      rw [mul_comm M]
      exact (Nat.mul_le_mul (show 2*m+3 ≤ 5*1*S by omega) (le_of_not_ge h)).trans (by rw [mul_assoc]))

/-- A single additional weight M handles the entire power of two.
Consequently the bound only depends on the number of distinct odd primes. -/
private lemma uniform72 {M m : ℕ} (hM : Odd M) (hm : 0 < m) (ho : Odd m)
    (hs : Odd (sigma 1 m)) (he : M*sigma 1 m=2*(M+1)*m+3) :
    M*sigma 1 m < (4*m.primeFactors.card+6)^(2^(m.primeFactors.card*2+1)) := by
  let A := 4*m.primeFactors.card+6
  let s := m.primeFactors ×ˢ (univ : Finset Bool)
  let w (i : ℕ × Bool) := if i.1 = 0 then M else
    if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hn : (0,false) ∉ s := fun h => (Nat.prime_of_mem_primeFactors
    (mem_product.mp h).1).ne_zero rfl
  have hw (i : ℕ × Bool) (hi : i ∈ insert (0,false) s) : 0 < w i := by
    rcases mem_insert.mp hi with rfl|hi
    · exact hM.pos
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w;rw [if_neg hp.ne_zero]
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold w A _ hw 1 Nat.one_pos
  rw [mul_one,card_insert_of_notMem hn,show s.card = m.primeFactors.card*2 by
    unfold s;rw [card_product,show (univ : Finset Bool).card = 2 by decide]] at hmax
  have hu : 0 < U := lt_of_lt_of_le (by unfold A;positivity) hU
  obtain ⟨X,Y,hy,hyo,hd,herr⟩ := joint_approx hm ho hs hu
  have hden : (4*m.primeFactors.card+5)*(if M ≤ U then M else 1)*Y < U := by
    rw [mul_one,prod_insert hn,show w (0,false) = M from rfl,← mul_assoc] at hprod
    apply lt_of_lt_of_le _ hprod
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
      (show 4*m.primeFactors.card+5 < A by unfold A;omega)
      (by split;exact hM.pos;exact Nat.one_pos)) hy)
    apply Nat.mul_le_mul_left
    apply hd.trans
    unfold s
    rw [prod_product]
    apply le_of_eq
    refine prod_congr rfl (fun p hp => ?_)
    simp only [Fintype.prod_bool,w,(Nat.prime_of_mem_primeFactors hp).ne_zero,
      if_true,if_false,Bool.false_eq_true]
    exact mul_comm _ _
  apply lt_of_lt_of_le _ hmax
  by_contra! h
  have hms : m ≤ sigma 1 m := by
    rw [sigma_one_apply]
    exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩)
  exact gap72 hM hyo hy hu h hm hms he herr hden

private lemma take_last {x : ℕ} (hx : 1 < x) (ho : Odd x) :
    ∃ t r b : ℕ, 0 < t ∧ Odd t ∧ r.Prime ∧ Odd r ∧ 2 ≤ b ∧ Even b ∧
      (t^2).Coprime (r^b) ∧ x^2=t^2*r^b ∧ (∀ p : ℕ, p.Prime → p ∣ t^2 → p+2 ≤ r) := by
  have hs := Nat.nonempty_primeFactors.mpr hx
  let r := x.primeFactors.max' hs
  have hr : r ∈ x.primeFactors := Finset.max'_mem _ hs
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have hrOdd := ho.of_dvd_nat hd
  let t := ordCompl[r] x
  let j := x.factorization r
  have ht : 0 < t := Nat.ordCompl_pos r (by omega)
  have hxt : t ∣ x := Nat.ordCompl_dvd x r
  have hco : t.Coprime r := (Nat.coprime_ordCompl hp hx.ne_zero).symm
  have hj : 0 < j := by
    by_contra! h
    have he : r^j*t=x := Nat.ordProj_mul_ordCompl_eq_self x r
    rw [show j=0 by omega,pow_zero,one_mul] at he
    exact hp.coprime_iff_not_dvd.mp hco.symm (he.symm ▸ hd)
  refine ⟨t,r,j*2,ht,ho.of_dvd_nat hxt,hp,hrOdd,by omega,by rw [Nat.even_iff];omega,
    (hco.pow_left _).pow_right _,?_,?_⟩
  · have he : r^j*t=x := Nat.ordProj_mul_ordCompl_eq_self x r
    rw [pow_mul,← mul_pow,mul_comm t,he]
  · intro p hpp hpt
    have hpt' := hpp.dvd_of_dvd_pow hpt
    have hpx := hpt'.trans hxt
    have hle : p ≤ r := le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hpp,hpx,by omega⟩)
    have hne : p ≠ r := by rintro rfl;exact hp.coprime_iff_not_dvd.mp hco.symm hpt'
    have hop := ho.of_dvd_nat hpx
    exact (show ∀ a b : ℕ, Odd a → Odd b → a ≤ b → a ≠ b → a+2 ≤ b from by
      intro a b oa ob hab hne; rw [Nat.odd_iff] at oa ob;omega) _ _ hop hrOdd hle hne

private lemma unpack {t r b m : ℕ} (hr : r.Prime) (hb : 2 ≤ b) (hc : (t^2).Coprime (r^b))
    (ht : 0 < t) (he : m^2=t^2*r^b) :
    m.primeFactors = insert r t.primeFactors ∧ r ∉ t.primeFactors ∧
      m.primeFactors.card=t.primeFactors.card+1 ∧ (m^2).primeFactors=m.primeFactors := by
  have hnot : r ∉ t.primeFactors := by
    intro h
    have h₁ := dvd_pow (Nat.dvd_of_mem_primeFactors h) (show 2 ≠ 0 by decide)
    have h₂ := dvd_pow_self r (show b ≠ 0 by omega)
    exact hr.not_dvd_one (by simpa [hc.gcd_eq_one] using Nat.dvd_gcd h₁ h₂)
  have hh : (m^2).primeFactors=m.primeFactors := Nat.primeFactors_pow m (by decide)
  have h : m.primeFactors=insert r t.primeFactors := by
    rw [← hh,he,Nat.primeFactors_mul (by positivity) (pow_ne_zero _ hr.ne_zero),
      Nat.primeFactors_pow t (by decide),Nat.primeFactors_pow r (by omega),Nat.Prime.primeFactors hr,
      union_comm,singleton_union]
  exact ⟨h,hnot,by rw [h,card_insert_of_notMem hnot],hh⟩

-- Adapted from @Air-crypto, A336701.R1 (#174168), square_of_odd_sigma.
private lemma square_of_odd_sigma {m : ℕ} (hm : Odd m) (hs : Odd (sigma 1 m)) :
    IsSquare m := by
  have hfact (p : ℕ) (hp : p ∈ m.primeFactors) : Even (m.factorization p) := by
    by_contra he
    have hoa := (Nat.even_or_odd (m.factorization p)).resolve_left he
    have hop : Odd p := ((Nat.prime_of_mem_primeFactors hp).eq_two_or_odd').resolve_left (by
      intro heq
      subst p
      exact hm.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    have hdiv : 2 ∣ ∑ i ∈ range (m.factorization p + 1), p^i := by
      have hz : (p : ZMod 2) = 1 := by
        rw [← Nat.cast_one (R := ZMod 2), ZMod.natCast_eq_natCast_iff']
        simpa using Nat.odd_iff.mp hop
      apply (ZMod.natCast_eq_zero_iff _ 2).1
      push_cast
      simp only [hz, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
      exact (ZMod.natCast_eq_zero_iff _ 2).2 (hoa.add_odd odd_one).two_dvd
    apply hs.not_two_dvd_nat
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm.pos.ne']
    simp only [mul_one]
    exact hdiv.trans (dvd_prod_of_mem (fun p => ∑ i ∈ range (m.factorization p + 1), p ^ i) hp)
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
  rw [← pow_two, ← prod_pow]
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      Nat.prod_primeFactors_pow_factorization hm.pos.ne'
    _ = _ := prod_congr rfl (fun p hp => by
      obtain ⟨u, hu⟩ := hfact p hp
      rw [← pow_mul, show m.factorization p / 2 * 2 = m.factorization p by omega])

private lemma setup72 {k : ℕ} (hk : 0 < k) (he : Even k) (h : sigma 1 k = 4*k+3) :
    ∃ a x M : ℕ, 1 ≤ a ∧ Odd x ∧ 1 < x ∧ 3 ≤ M ∧ Odd M ∧ M+1=2^(a+1) ∧
      Odd (sigma 1 (x^2)) ∧ M*sigma 1 (x^2) = 2*(M+1)*x^2+3 ∧ k=2^a*x^2 := by
  let a := k.factorization 2
  let m := ordCompl[2] k
  let M := sigma 1 (2^a)
  have ha : 1 ≤ a := (Nat.prime_two.dvd_iff_one_le_factorization hk.ne').mp he.two_dvd
  have heq : 2^a*m=k := Nat.ordProj_mul_ordCompl_eq_self k 2
  have ho : Odd m := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hk.ne')
  have hM : M+1=2^(a+1) := by
    unfold M
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    simpa using geom_sum_mul_add (1 : ℕ) (a+1)
  have hm : 3 ≤ M := by
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ a+1)
    omega
  have hs : M*sigma 1 m = 2*(M+1)*m+3 := by
    rw [← heq,isMultiplicative_sigma.map_mul_of_coprime (ho.coprime_two_left.pow_left a)] at h
    rw [hM,pow_succ]
    exact h.trans (by ring)
  have hodd : Odd (M*sigma 1 m) := by rw [hs,mul_assoc]; exact (even_two.mul_right _).add_odd (by decide)
  have hsodd := hodd.of_dvd_nat (dvd_mul_left _ M)
  obtain ⟨x,hx⟩ := square_of_odd_sigma ho hsodd
  rw [← sq] at hx
  have hmx : 1 < m := by
    by_contra! hle
    have h1 : m = 1 := le_antisymm hle ho.pos
    rw [h1, show sigma 1 1 = 1 by decide, mul_one, mul_one] at hs
    omega
  have hx1 : 1 < x := by by_contra! ht; nlinarith
  rw [hx] at hsodd hs heq ho
  exact ⟨a,x,M,ha,ho.of_dvd_nat (dvd_pow_self _ (by decide : 2 ≠ 0)),hx1,hm,
    hodd.of_dvd_nat (dvd_mul_right _ _),hM,hsodd,hs,heq.symm⟩

-- Quadratic reciprocity adapted from @MBimrose's A067843 proof #249145.
private lemma local_norm {a t p : ℕ} (hp : p.Prime) (hd : p ∣ 2^(a+2)*t^2+3) :
    p = 3 ∨ (Even a ∧ p%3 = 1) ∨
      (Odd a ∧ (p%24 = 1 ∨ p%24 = 5 ∨ p%24 = 7 ∨ p%24 = 11)) := by
  by_cases hp3 : p = 3
  · exact Or.inl hp3
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2^(a+2)*t^2 := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    omega
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (3 : ℕ).Prime := ⟨Nat.prime_three⟩
  have hodd := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  have hmod : p % 3 ≠ 0 := fun h => hp3 ((hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero h))
  have hsq3 : IsSquare (p : ZMod 3) ↔ p % 3 = 1 := by
    have hs : ∀ x : ZMod 3, (∃ r, x = r * r) ↔ x = 0 ∨ x = 1 := by decide
    rw [← ZMod.natCast_mod p 3]
    rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h <;>
      rw [h, show IsSquare _ ↔ _ from hs _] <;> decide
  have hrec : IsSquare ((3 : ℕ) : ZMod p) ↔ (p % 4 = 1 ↔ p % 3 = 1) := by
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h4 | h4
    · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by decide), hsq3]
      omega
    · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 (by decide) hp3, hsq3]
      omega
  have hrel : -((2 : ZMod p)^(a+2)*(t : ZMod p)^2) = 3 := by
    have h := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at h
    linear_combination -h
  have cancel : ∀ b x : ZMod p, IsSquare x → b*x = 3 →
      (IsSquare b ↔ IsSquare ((3 : ℕ) : ZMod p)) := by
    intro b x hx he
    have h3 : (3 : ZMod p) ≠ 0 := by
      change ((3 : ℕ) : ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp Nat.prime_three]
      exact hp3
    have hne : x ≠ 0 := fun h => h3 (by rw [← he, h, mul_zero])
    change IsSquare b ↔ IsSquare (3 : ZMod p)
    rw [← he]
    refine ⟨fun h => h.mul hx, fun h => ?_⟩
    simpa only [mul_div_cancel_right₀ _ hne] using h.div hx
  have ht : IsSquare ((t : ZMod p)^2) := ⟨t, pow_two _⟩
  rcases Nat.even_or_odd a with ha | ha
  · refine Or.inr (Or.inl ⟨ha, ?_⟩)
    have he := (ha.add (by decide : Even (2 : ℕ))).isSquare_pow (2 : ZMod p)
    have hs := cancel (-1) _ (he.mul ht) (by rw [neg_one_mul]; exact hrel)
    rw [ZMod.exists_sq_eq_neg_one_iff, hrec] at hs
    omega
  · refine Or.inr (Or.inr ⟨ha, ?_⟩)
    have he := (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr ha)).isSquare_pow (2 : ZMod p)
    have hs := cancel (-2) _ (he.mul ht) (by rw [neg_mul, ← mul_assoc, ← pow_succ']; exact hrel)
    rw [ZMod.exists_sq_eq_neg_two_iff hp2, hrec] at hs
    omega

private lemma local_norm_three {a t : ℕ} (ha : Odd a)
    (hd : 2^(a+1)-1 ∣ 2^(a+2)*t^2+3) : 3 ∣ t ∧ ¬ 3 ∣ a+1 := by
  have he : 2 ∣ a+1 := even_iff_two_dvd.mp (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr ha))
  have hd3 : 3 ∣ 2^(a+2)*t^2+3 := (Nat.pow_sub_one_dvd_pow_sub_one 2 he).trans hd
  have hmul : 3 ∣ 2^(a+2)*t^2 := by omega
  have ht := Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp hmul).resolve_left
    (fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)))
  refine ⟨ht, fun h => ?_⟩
  have h6 : 6 ∣ a+1 := by omega
  have hd9 : 9 ∣ 2^(a+2)*t^2+3 := (by decide : 9 ∣ 2^6-1).trans
    ((Nat.pow_sub_one_dvd_pow_sub_one 2 h6).trans hd)
  have ht9 : 9 ∣ 2^(a+2)*t^2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ht 2) _
  omega

private lemma odd_norm_divisor {a x d : ℕ} (ha : Odd a) (hd : d ∣ 2^(a+2)*x^2+3)
    (h3 : ¬ 3 ∣ d) : d%24 = 1 ∨ d%24 = 5 ∨ d%24 = 7 ∨ d%24 = 11 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd1 : d = 1
    · subst d; decide
    have hd0 : d ≠ 0 := by rintro rfl;exact h3 (dvd_zero _)
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime hd1
    obtain ⟨u,hu⟩ : p ∣ d := Nat.minFac_dvd d
    have hpd : p ∣ d := ⟨u,hu⟩
    have hud : u ∣ d := ⟨p,hu.trans (mul_comm _ _)⟩
    have hlt : u < d := by
      have hpos : 0 < u := Nat.pos_of_dvd_of_pos hud (by omega)
      rw [hu];simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
    have hc := ih u hlt (hud.trans hd) (fun h => h3 (h.trans hud))
    have hp' := local_norm hp (hpd.trans hd)
    have hne : p ≠ 3 := fun hh => h3 (hh ▸ hpd)
    have hno := Nat.not_even_iff_odd.mpr ha
    rw [hu,Nat.mul_mod]
    rcases hp' with h|h|⟨_,h⟩
    · contradiction
    · exact (hno h.1).elim
    rcases h with h|h|h|h <;> rcases hc with h'|h'|h'|h' <;> rw [h,h'] <;> decide

private lemma odd72 {a x M : ℕ} (ha : Odd a) (hM : M+1=2^(a+1))
    (he : M*sigma 1 (x^2)=2^(a+2)*x^2+3) :
    9 ∣ x ∧ (a=1 ∨ a%6=3) := by
  have hd : M ∣ 2^(a+2)*x^2+3 := ⟨_,he.symm⟩
  obtain ⟨hx,ha3⟩ := local_norm_three ha (t := x) (by rwa [← hM,Nat.add_sub_cancel])
  constructor
  · obtain ⟨z,hz⟩ := hx
    by_cases h3 : 3 ∣ z
    · rw [hz];exact Nat.mul_dvd_mul_left 3 h3
    have hco := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 2 |>.pow_right 2
    have hd13 : 13 ∣ 2^(a+2)*x^2+3 := by
      rw [← he,hz,mul_pow,isMultiplicative_sigma.map_mul_of_coprime hco,
        show sigma 1 (3^2) = 13 by rw [sigma_one_apply_prime_pow Nat.prime_three];decide]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have h13 := local_norm (by decide : Nat.Prime 13) hd13
    have hno := Nat.not_even_iff_odd.mpr ha
    rcases h13 with h|h|h
    · exact (by decide : (13:ℕ) ≠ 3) h |>.elim
    · exact (hno h.1).elim
    · have hmod := h.2; omega
  · by_cases ha1 : a = 1
    · exact Or.inl ha1
    right
    have hae := Nat.odd_iff.mp ha
    have h3M : 3 ∣ M := by
      rw [show M=2^(a+1)-1 by omega]
      exact Nat.pow_sub_one_dvd_pow_sub_one 2 (by omega : 2 ∣ a+1)
    obtain ⟨d,hd'⟩ := h3M
    have h3d : ¬ 3 ∣ d := by
      intro h
      have h9 : 9 ∣ M := hd'.symm ▸ Nat.mul_dvd_mul_left 3 h
      have h9' : 9 ∣ 2^(a+2)*x^2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hx 2) _
      have := h9.trans hd
      omega
    have hh := odd_norm_divisor ha ((show d ∣ M from ⟨3,hd'.trans (mul_comm _ _)⟩).trans hd) h3d
    have h8 : 8 ∣ 2^(a+1) := pow_dvd_pow 2 (by omega : 3 ≤ a+1)
    have h5 : d%24=5 := by omega
    have h6 : a+1=6*((a+1)/6)+2 ∨ a%6=3 := by omega
    rcases h6 with h6|h6
    · have hp : 2^(a+1) ≡ 4 [MOD 9] := by
        rw [h6,pow_add,pow_mul]
        have hz := ((by decide : 2^6 ≡ 1 [MOD 9]).pow ((a+1)/6)).mul_right 4
        rw [one_pow, one_mul] at hz
        rw [show (2:ℕ)^2=4 by decide]
        exact hz
      change 2^(a+1)%9=4%9 at hp
      omega
    exact h6

/-- With G = r^b and T the preceding geometric sum, the positive difference
N = S*(T+G)-2*t*G controls both T and G. -/
private lemma recover72_bound {M t S r T G : ℕ} (ht : 0 < t) (hs : Odd S)
    (hT : 1 ≤ T) (hAB : M*S < 2*(M+1)*t) (hg : T*r+1 = G+T)
    (he : M*S*(T+G) = 2*(M+1)*t*G+3) : M ≤ 32*t^2 := by
  have ht2 : 1 ≤ t^2 := pow_pos ht _
  by_cases h : 2*t < S
  · have hMS := Nat.mul_le_mul_left M (show 2*t+1 ≤ S from h)
    nlinarith only [hAB, hMS, ht2, Nat.le_mul_of_pos_right t ht]
  have hS : S < 2*t := by obtain ⟨k,hk⟩ := hs; omega
  let d := 2*t-S
  have hd : 0 < d := Nat.sub_pos_of_lt hS
  have ed : d+S = 2*t := Nat.sub_add_cancel hS.le
  have eM : M*(S*(T+G)) = M*(2*t*G)+2*t*G+3 := by nlinarith only [he]
  have hlt : 2*t*G < S*(T+G) := by
    by_contra! hle
    have := Nat.mul_le_mul_left M hle
    omega
  let N := S*(T+G)-2*t*G
  have hN : 0 < N := Nat.sub_pos_of_lt hlt
  have eN : N+2*t*G = S*(T+G) := Nat.sub_add_cancel hlt.le
  have hM : M*N = 2*t*G+3 := by
    rw [← eN, mul_add] at eM
    omega
  have e : N+d+d*r*T = 2*t*T := by
    nlinarith only [eN, congrArg (·*(T+G)) ed, congrArg (d*·) hg]
  have hdr : d*r < 2*t := by
    by_contra! hle
    have := Nat.mul_le_mul_right T hle
    omega
  have hr : r ≤ 2*t := (Nat.le_mul_of_pos_left r hd).trans hdr.le
  have hTN : T ≤ N+d := by
    have hle := Nat.mul_le_mul_right T (show d*r+1 ≤ 2*t from hdr)
    rw [add_mul, one_mul] at hle
    omega
  have hG : G ≤ 4*t*N := by
    nlinarith only [hg, hT, Nat.mul_le_mul_right r hTN, Nat.mul_le_mul_left N hr,
      Nat.le_mul_of_pos_right (2*t) hN, hdr]
  apply Nat.le_of_mul_le_mul_right _ hN
  nlinarith only [hM, Nat.mul_le_mul_left (2*t) hG, Nat.le_mul_of_pos_right (t^2) hN, ht2]

/-- Adapted from our A66 `recover_block`. The remainder 3 requires ruling out
D = 1 using the lower bound on B. -/
private lemma recover72 {M t S r b : ℕ} (hm : 3 ≤ M) (hmo : Odd M) (ht : 0 < t)
    (hs : Odd S) (hr : 3 ≤ r) (hb : 2 ≤ b)
    (he : M*S*(∑ i ∈ range (b+1), r^i) = 2*(M+1)*t*r^b+3) :
    let B := 2*(M+1)*t
    let D := B-M*S
    let h := B-D*r
    M*S < B ∧ 1 < D ∧ 0 < h ∧ h < D ∧ B/D = r ∧ D+3 = h*(∑ i ∈ range b, r^i) ∧
    r^b = (D+3)/h*(r-1)+1 ∧ M ≤ 32*t^2 := by
  let B := 2*(M+1)*t
  let T := ∑ i ∈ range b, r^i
  have hT : 1+r ≤ T := by
    have hw := sum_le_sum_of_subset (f := fun i => r^i) (range_mono hb)
    simpa [sum_range_succ,T] using hw
  have hg : T*(r-1)+1 = r^b := by
    simpa only [show r-1+1=r by omega] using geom_sum_mul_add (r-1) b
  have hg' : T*r+1 = r^b+T := by
    rw [Nat.mul_sub,mul_one] at hg
    have := Nat.mul_le_mul_left T (show 1 ≤ r by omega)
    omega
  rw [sum_range_succ] at he
  change M*S*(T+r^b) = B*r^b+3 at he
  have hAB : M*S < B := by
    by_contra! h
    have := Nat.mul_le_mul_right (r^b) h
    have hM : 0 < M := by obtain ⟨k,hk⟩ := hmo; omega
    have hS : 0 < S := by obtain ⟨k,hk⟩ := hs; omega
    have h₁ := Nat.le_mul_of_pos_left T (Nat.mul_pos hM hS)
    rw [mul_add] at he
    omega
  let D := B-M*S
  have eD : D+M*S=B := Nat.sub_add_cancel hAB.le
  have eT : D*r*T+(D+3)=B*T := by
    nlinarith only [he,congrArg (D*·) hg',congrArg (·*r^b) eD,congrArg (·*T) eD]
  have hlt : D*r < B := by
    by_contra! h
    have := Nat.mul_le_mul_right T h
    omega
  let H := B-D*r
  have hH : H+D*r = B := Nat.sub_add_cancel hlt.le
  have hx : D+3=H*T := by
    have h := congrArg (·*T) hH
    rw [add_mul] at h
    omega
  have hp : 0 < H := Nat.sub_pos_of_lt hlt
  have hD : 1 < D := by
    have hB : 8 ≤ B := by
      have := Nat.le_mul_of_pos_right (2*(M+1)) ht
      unfold B
      omega
    have htH := Nat.le_mul_of_pos_left T hp
    have hh := Nat.mul_le_mul_left H (show 4 ≤ T by omega)
    by_contra! hu
    have hlow := Nat.mul_le_mul_right r hu
    rw [one_mul] at hlow
    omega
  have hsmall : H < D := by nlinarith only [hx,show 4 ≤ T by omega,hp,hD]
  refine ⟨hAB,hD,hp,hsmall,?_,hx,?_,?_⟩
  · change B/D = r
    exact Nat.div_eq_of_lt_le (by rw [mul_comm]; exact hlt.le)
      (by rw [mul_comm, mul_add, mul_one]; omega)
  · change r^b = (D+3)/H*(r-1)+1
    rw [hx, Nat.mul_div_cancel_left _ hp, hg]
  · exact recover72_bound ht hs (by omega : 1 ≤ T) hAB hg' he

-- Adapted from the prime-power comparison in our A65 Abundant.lean, necessary_product.
private lemma euler70 {m : ℕ} (hm : 0 < m) :
    sigma 1 m * (∏ p ∈ m.primeFactors, (p-1)) ≤ m * (∏ p ∈ m.primeFactors, p) := by
  have hprod : (∏ p ∈ m.primeFactors, p^m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  have h : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p) * (p-1)) ≤
      ∏ p ∈ m.primeFactors, p^m.factorization p * p := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [sigma_one_apply_prime_pow hpr, ← pow_succ]
    have hg := geom_sum_mul_add (p-1) (m.factorization p+1)
    rw [Nat.sub_add_cancel hpr.one_le] at hg
    omega
  rwa [prod_mul_distrib, prod_mul_distrib, hsprod, hprod] at h

/-- Exchange every prime outside the trial list for a missing smaller candidate.
This is the reciprocal version of our comparison for A067843 (#268401). -/
private lemma compare71 {m D b : ℕ} (s : Finset ℕ) (hD : 1 < D)
    (hs : ∀ p ∈ s, 1 < p ∧ p ≤ D)
    (ho : ∀ p ∈ m.primeFactors, p ∉ s → D ≤ p)
    (hk : m.primeFactors.card ≤ s.card)
    (hc : 1000 * (∏ p ∈ s, p) < b * (∏ p ∈ s, (p-1))) :
    1000 * (∏ p ∈ m.primeFactors, p) < b * (∏ p ∈ m.primeFactors, (p-1)) := by
  let w := fun p : ℕ => (p : ℚ) / (p-1 : ℕ)
  have mono {x y : ℕ} (hx : 1 < x) (hxy : x ≤ y) : w y ≤ w x := by
    unfold w
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt (hx.trans_le hxy))
      (by exact_mod_cast Nat.sub_pos_of_lt hx), Nat.cast_sub hx.le,
      Nat.cast_sub (hx.le.trans hxy), Nat.cast_one]
    linarith only [show (x:ℚ) ≤ y by exact_mod_cast hxy]
  have hcD : 1 ≤ w D := by
    rw [show w D = (D:ℚ)/(D-1:ℕ) from rfl, one_le_div (by exact_mod_cast Nat.sub_pos_of_lt hD)]
    exact_mod_cast Nat.sub_le D 1
  let t := m.primeFactors
  have hdiff : (t \ s).card ≤ (s \ t).card := by
    have h₁ := card_sdiff_add_card_inter t s
    have h₂ := card_sdiff_add_card_inter s t
    rw [inter_comm] at h₂
    change t.card ≤ s.card at hk
    omega
  have hnn (p : ℕ) : 0 ≤ w p := by unfold w; positivity
  have hprod : (∏ p ∈ t, w p) ≤ ∏ p ∈ s, w p := by
    rw [← prod_inter_mul_prod_sdiff t s, ← prod_inter_mul_prod_sdiff s t, inter_comm s t]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p _ => hnn p)
    calc
      _ ≤ ∏ _p ∈ t \ s, w D := prod_le_prod (fun p _ => hnn p) fun p hp =>
        mono hD (ho p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
      _ ≤ ∏ _p ∈ s \ t, w D := by simpa only [prod_const] using pow_le_pow_right₀ hcD hdiff
      _ ≤ _ := prod_le_prod (fun _ _ => hnn _) fun p hp =>
        (hs p (mem_sdiff.mp hp).1).elim fun h k => mono h k
  unfold w at hprod
  rw [prod_div_distrib, prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    ← Nat.cast_prod, ← Nat.cast_prod] at hprod
  have ht0 : 0 < ∏ p ∈ t, (p-1) := prod_pos fun _ hp =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hs0 : 0 < ∏ p ∈ s, (p-1) := prod_pos fun p hp => Nat.sub_pos_of_lt (hs p hp).1
  have hh := (div_le_div_iff₀ (by exact_mod_cast ht0) (by exact_mod_cast hs0)).mp hprod
  have hnat : (∏ p ∈ t, p)*(∏ p ∈ s, (p-1)) ≤ (∏ p ∈ s, p)*(∏ p ∈ t, (p-1)) := by
    exact_mod_cast hh
  have hlt : 1000*(∏ p ∈ t, p) < b*(∏ p ∈ t, (p-1)) := by
    apply Nat.lt_of_mul_lt_mul_right (a := ∏ p ∈ s, (p-1))
    nlinarith only [hnat, Nat.mul_lt_mul_of_pos_right hc ht0]
  exact hlt
private lemma apply71 {m b c d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hs : c * sigma 1 m * (∏ p ∈ m.primeFactors, (p-1)) ≤
      d * m * (∏ p ∈ m.primeFactors, p))
    (ht : 1000 * (∏ p ∈ m.primeFactors, p) < b * (∏ p ∈ m.primeFactors, (p-1))) :
    1000 * c * sigma 1 m < b * d * m := by
  apply Nat.lt_of_mul_lt_mul_right (a := ∏ p ∈ m.primeFactors, (p-1))
  have hu := Nat.mul_lt_mul_of_pos_left ht (Nat.mul_pos hd hm)
  nlinarith only [Nat.mul_le_mul_left 1000 hs, hu]

private lemma basic71 {m b : ℕ} (hm : 0 < m)
    (ht : 1000 * (∏ p ∈ m.primeFactors, p) < b * (∏ p ∈ m.primeFactors, (p-1))) :
    1000 * sigma 1 m < b * m := by
  simpa using apply71 (c := 1) (d := 1) hm (by decide) (by simpa using euler70 hm) ht

private lemma trial72 {m : ℕ} (hm : Odd m) (D b k lo : ℕ)
    (hr : ∀ p ∈ m.primeFactors, lo ≤ p)
    (hk : m.primeFactors.card ≤ k) (hD : 1 < D)
    (hc : let s := (range D).filter fun q => lo ≤ q ∧ Nat.Prime q
          k ≤ s.card ∧ 1000*(∏ p ∈ s, p) < b*(∏ p ∈ s, (p-1))) :
    1000*sigma 1 m < b*m := by
  let s := (range D).filter fun q => lo ≤ q ∧ Nat.Prime q
  apply basic71 hm.pos
  refine compare71 s hD ?_ ?_ (hk.trans hc.1) hc.2
  · intro p hp
    obtain ⟨h,_,hp⟩ := mem_filter.mp hp
    exact ⟨hp.one_lt,(mem_range.mp h).le⟩
  · intro p hp hnot
    exact le_of_not_gt (fun h => hnot (mem_filter.mpr
      ⟨mem_range.mpr h, hr p hp, Nat.prime_of_mem_primeFactors hp⟩))

private lemma support72 {M m : ℕ} (hm : Odd m) (he : M*sigma 1 m=2*(M+1)*m+3) :
    3 ≤ m.primeFactors.card ∧ (M=3 → 6 ≤ m.primeFactors.card) ∧
    (¬3 ∣ m → 7 ≤ m.primeFactors.card) ∧
    (¬3 ∣ m → ¬5 ∣ m → 15 ≤ m.primeFactors.card) := by
  have hlo (p : ℕ) (hp : p ∈ m.primeFactors) : 3 ≤ p := by
    have ho := Nat.odd_iff.mp (hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hg : 2*m < sigma 1 m := by
    by_contra! h
    nlinarith only [he,Nat.mul_le_mul_left M h,Nat.zero_le m]
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! ht
    have := trial72 hm 6 2000 2 3 hlo (by omega) (by decide) (by decide +kernel)
    omega
  · rintro rfl
    by_contra! ht
    have := trial72 hm 14 2666 5 3 hlo (by omega) (by decide) (by decide +kernel)
    omega
  · intro h3
    by_contra! ht
    have := trial72 hm 20 2000 6 5 (by
      intro p hp
      have ho := Nat.odd_iff.mp (hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
      have hn : p ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors hp)
      have := hlo p hp; omega) (by omega) (by decide) (by decide +kernel)
    omega
  · intro h3 h5
    by_contra! ht
    have := trial72 hm 60 2000 14 7 (by
      intro p hp
      have ho := Nat.odd_iff.mp (hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
      have hn : p ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors hp)
      have hn' : p ≠ 5 := fun h => h5 (h ▸ Nat.dvd_of_mem_primeFactors hp)
      have := hlo p hp; omega) (by omega) (by decide) (by decide +kernel)
    omega

/-- Even dyadic exponent. All prime factors of the divisor sum other than
three must split in the quadratic field of discriminant −3. -/
def H1 : Prop := ∀ t a : ℕ, Odd t → 2 ≤ t.primeFactors.card → 1 ≤ a → Even a →
  let M := 2^(a+1)-1
  let k := t.primeFactors.card+1
  let B := 2*(M+1)*t^2
  let D := B-M*sigma 1 (t^2)
  let r := B/D
  let h := B-D*r
  let V := (D+3)/h*(r-1)+1
  let b := Nat.log r V
  let m := t^2*V
  M ≤ 32*(t^2)^2 → 1 < D → 0 < h → h ∣ D+3 → r.Prime → Odd r →
  (∀ p : ℕ, p.Prime → p ∣ t^2 → p+2 ≤ r) → 2 ≤ b → Even b →
  (¬3 ∣ m → 7 ≤ k) → (¬3 ∣ m → ¬5 ∣ m → 15 ≤ k) →
  M*sigma 1 m < (4*k+6)^(2^(k*2+1)) →
  (∀ p : ℕ, p.Prime → p ∣ M*sigma 1 m → p = 3 ∨ p%3 = 1) → V ≠ r^b

/-- Odd dyadic exponent. There are at least four factors of three in m. -/
def H2 : Prop := ∀ t a : ℕ, Odd t → 2 ≤ t.primeFactors.card → 1 ≤ a → Odd a →
  let M := 2^(a+1)-1
  let k := t.primeFactors.card+1
  let B := 2*(M+1)*t^2
  let D := B-M*sigma 1 (t^2)
  let r := B/D
  let h := B-D*r
  let V := (D+3)/h*(r-1)+1
  let b := Nat.log r V
  let m := t^2*V
  M ≤ 32*(t^2)^2 → 1 < D → 0 < h → h ∣ D+3 → r.Prime → Odd r →
  (∀ p : ℕ, p.Prime → p ∣ t^2 → p+2 ≤ r) → 2 ≤ b → Even b →
  (a = 1 ∨ a%6 = 3) → 81 ∣ m → (M=3 → 6 ≤ k) →
  M*sigma 1 m < (4*k+6)^(2^(k*2+1)) →
  (∀ p : ℕ, p.Prime → p ∣ M*sigma 1 m →
    p = 3 ∨ p%24 = 1 ∨ p%24 = 5 ∨ p%24 = 7 ∨ p%24 = 11) → V ≠ r^b

theorem main : H1 → H2 → OMA.R_oeis_a336701_R1_H1_R1.H1 := by
  intro h₁ h₂ k hk hev h
  obtain ⟨a,x,M,ha,hx,hx1,hm,hmo,hM,hs,he,_⟩ := setup72 hk hev h
  have eq : M*sigma 1 (x^2) = 2^(a+2)*x^2+3 := by rw [he,hM,pow_succ' 2 (a+1)]
  have hf := uniform72 hmo (pow_pos hx.pos 2) hx.pow hs he
  have hc := support72 hx.pow he
  obtain ⟨t,r,b,ht,hto,hr,hro,hb,hbe,hco,heq,hpr⟩ := take_last hx1 hx
  obtain ⟨_,_,hct,hcm⟩ := unpack hr hb hco ht heq
  rw [hcm,hct,heq] at hc hf
  rw [heq,isMultiplicative_sigma.map_mul_of_coprime hco] at hs he
  have hS := hs.of_dvd_nat (dvd_mul_right _ _)
  rw [sigma_one_apply_prime_pow hr,← mul_assoc,← mul_assoc (2*(M+1))] at he
  have hr3 : 3 ≤ r := by have := hr.two_le;rw [Nat.odd_iff] at hro;omega
  obtain ⟨_,hD,hh,_,hquo,hdiv,hv,hmx⟩ := recover72 hm hmo (pow_pos ht 2) hS hr3 hb he
  have ht2 : 2 ≤ t.primeFactors.card := by have := hc.1;omega
  rcases Nat.even_or_odd a with hpar|hpar
  · have test := h₁ t a hto ht2 ha hpar
    dsimp only at test
    rw [← hM,Nat.add_sub_cancel,hquo,← hv,Nat.log_pow hr.one_lt] at test
    refine test hmx hD hh ⟨_,hdiv⟩ hr hro hpr hb hbe hc.2.2.1 hc.2.2.2 hf ?_ rfl
    intro p hp hd
    rw [← heq,eq] at hd
    rcases local_norm hp hd with h|h|h
    · exact Or.inl h
    · exact Or.inr h.2
    · exact (Nat.not_even_iff_odd.mpr h.1 hpar).elim
  · have test := h₂ t a hto ht2 ha hpar
    dsimp only at test
    rw [← hM,Nat.add_sub_cancel,hquo,← hv,Nat.log_pow hr.one_lt] at test
    obtain ⟨h9,h6⟩ := odd72 hpar hM eq
    have h81 : 81 ∣ t^2*r^b := heq ▸ pow_dvd_pow_of_dvd h9 2
    refine test hmx hD hh ⟨_,hdiv⟩ hr hro hpr hb hbe h6 h81 hc.2.1 hf ?_ rfl
    intro p hp hd
    rw [← heq,eq] at hd
    rcases local_norm hp hd with h|h|h
    · exact Or.inl h
    · exact (Nat.not_even_iff_odd.mpr hpar h.1).elim
    · exact Or.inr h.2

end OMA.R_oeis_a336701_R1_H1_R1_H1_R1

