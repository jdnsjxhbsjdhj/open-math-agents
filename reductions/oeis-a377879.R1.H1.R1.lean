import OMAReductions.R_oeis_a377879_R1

/-!
# Odd almost-perfect squares: a large-prime sieve and recovery from the residual square

Credit: @para1lel. Parent by @cgaray (#126388). For the norm restriction and
strict abundance argument see Shubham Barmase and Gemini 4 Neon,
https://github.com/shu195/odd-almost-perfect-3nmid-bound . We adapt our
adaptive threshold and Euclidean recovery from the even branch (#271453).

Suppose σ(m²)+1=2m², with m odd and greater than one. Every divisor of
σ(m²) is ±1 modulo 8. If m is squarefree, p | m therefore implies p = 5
or 23 modulo 24, with the same divisor restriction on p²+p+1. Below 87360,
trial divisions batched by two gcds give ∏ p/(p−1) < 77/50. Above that
cutoff a wheel modulo 10920 admits at most 480 residues. The i-th such
prime is at least 76440+22i, so an integral Bernoulli inequality telescopes
after raising to the 22nd power. Since the full product is at least 2,
there must be at least 1088223 distinct prime factors above the cutoff.

In both branches remove the largest prime power, leaving t². Two Euclidean
divisions determine the missing prime and its full power. An adaptive
product approximation bounds the search for each fixed support size.
The two uniform tests on t remain open.
-/
namespace OMA.R_oeis_a377879_R1_H1_R1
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

private lemma separate_odd {q X Y s m S U : ℕ} (ho : Odd q) (hyo : Odd Y)
    (hy : 0 < Y) (hu : 0 < U) (hs : U ≤ S) (he : q*S+1=(q+1)*m)
    (herr : |(X:ℚ)/Y-(m:ℚ)/S| ≤ (s:ℚ)/U) (hden : ((q+1)*s+1)*Y < U) : False := by
  have hs' := hu.trans_le hs
  have he' : (q:ℚ)*S+1=(q+1:ℚ)*m := by exact_mod_cast he
  have hsmall : |((q:ℚ)+1)*X-q*Y| < 1 := by
    rw [show ((q:ℚ)+1)*X-q*Y = (((q:ℚ)+1)*((X:ℚ)/Y-(m:ℚ)/S)+1/S)*Y by
      field_simp;linear_combination -Y*he', abs_mul, abs_of_pos (by exact_mod_cast hy : (0:ℚ)<Y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity))
    rw [abs_mul,abs_of_pos (show (0:ℚ)<q+1 by positivity),abs_of_pos (by positivity : (0:ℚ)<1/S)]
    have hi : (1:ℚ)/S ≤ 1/U := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hs)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left herr (by positivity)) hi) (by positivity))
    rw [← mul_div_assoc,← add_div,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast hden
  obtain ⟨hl,hr⟩ := abs_lt.mp hsmall
  have h₁ : (q+1)*X < q*Y+1 := by exact_mod_cast (show ((q:ℚ)+1)*X < q*Y+1 by linarith)
  have h₂ : q*Y < (q+1)*X+1 := by exact_mod_cast (show (q:ℚ)*Y < (q+1)*X+1 by linarith)
  have heq : (q+1)*X=q*Y := by omega
  exact (Nat.not_even_iff_odd.mpr (ho.mul hyo)) (heq ▸ ho.add_one.mul_right X)

private lemma finite_support {q m : ℕ} (hq : Odd q) (hm : 0 < m) (ho : Odd m)
    (he : q*sigma 1 m+1=(q+1)*m) :
    m < ((q+1)*m.primeFactors.card+2)^(2^(m.primeFactors.card*2)) := by
  let A := (q+1)*m.primeFactors.card+2
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold w A _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card = 2 by decide] at hmax
  have hu : 0 < U := lt_of_lt_of_le (by unfold A;positivity) hU
  have hs : Odd (sigma 1 m) := by
    have ht : Even (q*sigma 1 m+1) := he.symm ▸ hq.add_one.mul_right m
    rw [Nat.even_iff] at ht
    rw [Nat.odd_iff] at hq ⊢
    rw [Nat.add_mod,Nat.mul_mod,hq,one_mul] at ht
    omega
  obtain ⟨X,Y,hy,hyo,hd,herr⟩ := joint_approx hm ho hs hu
  have hden : ((q+1)*m.primeFactors.card+1)*Y < U := by
    rw [mul_one,prod_product] at hprod
    simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
    apply lt_of_lt_of_le _ hprod
    rw [show A = (q+1)*m.primeFactors.card+1+1 by unfold A;omega]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hy)
    apply Nat.mul_le_mul_left
    apply hd.trans
    exact le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))
  apply lt_of_lt_of_le _ hmax
  by_contra! h
  have hms : m ≤ sigma 1 m := by
    rw [sigma_one_apply]
    exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩)
  exact separate_odd hq hyo hy hu (h.trans hms) he herr hden

private lemma take_last {x : ℕ} (hx : 1 < x) (ho : Odd x) :
    ∃ t r b : ℕ, 0 < t ∧ Odd t ∧ r.Prime ∧ Odd r ∧ 0 < b ∧ x=t*r^b ∧ b=x.factorization r ∧
      (t^2).Coprime (r^(b*2)) ∧ x^2=t^2*r^(b*2) ∧ (∀ p : ℕ, p.Prime → p ∣ t^2 → p+2 ≤ r) := by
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
  refine ⟨t,r,j,ht,ho.of_dvd_nat hxt,hp,hrOdd,hj,?_,rfl,(hco.pow_left _).pow_right _,?_,?_⟩
  · rw [mul_comm];exact (Nat.ordProj_mul_ordCompl_eq_self x r).symm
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

/-- Recover the last prime by Euclidean division. The remainder is small enough
that the exponent is determined by a second division. -/
private lemma recover_largest {M m S r b : ℕ} (hM : Odd M) (hr : 2 ≤ r) (ho : Odd r) (hb : 2 ≤ b)
    (he : M*S*(∑ i ∈ range (b+1), r^i)+1 = (M+1)*m*r^b) :
    let D := (M+1)*m-M*S
    let h := (M+1)*m-D*r
    M*S < (M+1)*m ∧ 1 < D ∧ 0 < h ∧ h < D ∧
    (M+1)*m/D = r ∧ D-1 = h*(∑ i ∈ range b, r^i) ∧
    r^b = (D-1)/h*(r-1)+1 := by
  let B := (M+1)*m
  let A := M*S
  let T := ∑ i ∈ range b, r^i
  have hT : 1+r ≤ T := by
    have hw := sum_le_sum_of_subset (f := fun i => r^i) (range_mono hb)
    simpa [sum_range_succ,T] using hw
  have hg : T*(r-1)+1 = r^b := by
    simpa only [show r-1+1=r by omega] using geom_sum_mul_add (r-1) b
  have hg' : T*r+1 = r^b+T := by
    rw [Nat.mul_sub, mul_one] at hg
    have := Nat.mul_le_mul_left T (show 1 ≤ r by omega)
    omega
  change A*_+1 = B*r^b at he
  rw [sum_range_succ] at he
  have hAB : A < B := by
    by_contra! h
    have := Nat.mul_le_mul_right (r^b) h
    rw [mul_add] at he
    omega
  let D := B-A
  have eD : D+A=B := by unfold D;omega
  have eT : D*r*T+1+D = B*T+2 := by
    change A*(T+r^b)+1 = B*r^b at he
    nlinarith only [he,congrArg (D*·) hg',congrArg (·*r^b) eD,congrArg (·*T) eD]
  have hD : 1 < D := by
    by_contra! hd
    have eq : D = 1 := by omega
    rw [eq,one_mul] at eT
    have hbr : r=B := Nat.eq_of_mul_eq_mul_right (by omega : 0 < T) (by omega)
    have heven : Even r := hbr.symm ▸ (hM.add_one.mul_right m)
    exact Nat.not_even_iff_odd.mpr ho heven
  have hlt : D*r < B := by
    by_contra! h
    have := Nat.mul_le_mul_right T h
    omega
  let H := B-D*r
  have hH : H+D*r = B := by unfold H;omega
  have hx : D-1=H*T := by
    have h := congrArg (·*T) hH
    rw [add_mul] at h
    omega
  have hp : 0 < H := by omega
  have hsmall : H < D := by nlinarith only [hx, show 1 ≤ T by omega, hp, Nat.sub_add_cancel (show 1 ≤ D by omega)]
  refine ⟨hAB,hD,hp,hsmall,?_,hx,?_⟩
  · change B/D = r
    exact Nat.div_eq_of_lt_le (by nlinarith only [hlt]) (by nlinarith only [hH,hsmall])
  · change r^b = (D-1)/H*(r-1)+1
    rw [hx, Nat.mul_div_cancel_left _ hp, hg]

private lemma global_filter {m q : ℕ} (he : sigma 1 (m^2) + 1 = 2*m^2)
    (hq : q.Prime) (hd : q ∣ sigma 1 (m^2)) : q % 8 = 1 ∨ q % 8 = 7 := by
  have hs := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have h := congrArg (Nat.cast : ℕ → ZMod q) he
  rw [Nat.cast_add, hs, zero_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at h
  have hq2 : q ≠ 2 := by
    rintro rfl
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul] at h
    exact one_ne_zero h
  have : Fact q.Prime := ⟨hq⟩
  apply (ZMod.exists_sq_eq_two_iff hq2).mp
  exact ⟨2 * m, by linear_combination 2 * h⟩

private lemma sigma_divisor_filter {m d : ℕ} (he : sigma 1 (m^2) + 1 = 2*m^2)
    (hd : d ∣ sigma 1 (m^2)) : d % 8 = 1 ∨ d % 8 = 7 := by
  induction d using Nat.recOnMul with
  | zero =>
    have h := global_filter he Nat.prime_two ((dvd_zero _).trans hd)
    norm_num at h
  | one => exact .inl rfl
  | prime q hq => exact global_filter he hq hd
  | mul x y hx hy =>
    rw [Nat.mul_mod]
    rcases hx ((dvd_mul_right _ _).trans hd) with h | h <;>
      rcases hy ((dvd_mul_left _ _).trans hd) with h' | h' <;> norm_num [h, h']

private lemma geom_filter {m p l : ℕ} (hm : 0 < m) (he : sigma 1 (m^2) + 1 = 2*m^2)
    (hp : p ∈ m.primeFactors) (hl : l ∣ 2*m.factorization p+1) :
    ∀ d : ℕ, d ∣ ∑ i ∈ range l, p^i → d % 8 = 1 ∨ d % 8 = 7 := by
  have hlocal : sigma 1 (p^(2*m.factorization p)) ∣ sigma 1 (m^2) := by
    rw [IsMultiplicative.multiplicative_factorization (sigma 1) isMultiplicative_sigma
      (pow_ne_zero 2 hm.ne'), Finsupp.prod, Nat.support_factorization,
      Nat.primeFactors_pow _ (by decide : 2 ≠ 0), Nat.factorization_pow]
    exact dvd_prod_of_mem _ hp
  rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)] at hlocal
  intro d hd
  apply sigma_divisor_filter he
  apply dvd_trans hd
  refine dvd_trans ?_ hlocal
  obtain ⟨k, hk⟩ := hl
  rw [hk]
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add]
    simp_rw [pow_add]
    rw [← mul_sum]
    exact dvd_add ih (dvd_mul_left _ _)

private lemma geom_three (p : ℕ) : (∑ i ∈ range 3, p^i) = p^2+p+1 := by
  simp [sum_range_succ]
  ring

private lemma geom_odd_mod_eight {p : ℕ} (hp : Odd p) (k : ℕ) :
    (∑ i ∈ range (2*k+1), p^i) ≡ 1+k*(1+p) [MOD 8] := by
  have hs : p^2 ≡ 1 [MOD 8] := by
    rw [Nat.odd_iff] at hp
    unfold Nat.ModEq
    rw [Nat.pow_mod]
    have h : p%8 = 1 ∨ p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7 := by omega
    rcases h with h | h | h | h <;> rw [h]
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega, geom_sum_succ, geom_sum_succ]
    calc
      _ = p^2 * (∑ i ∈ range (2*k+1), p^i) + (1+p) := by ring
      _ ≡ 1 * (1+k*(1+p)) + (1+p) [MOD 8] := (hs.mul ih).add_right _
      _ = _ := by ring

private lemma length_filter {m : ℕ} (hm : 0 < m) (ho : Odd m)
    (he : sigma 1 (m^2)+1=2*m^2) :
    ∀ p ∈ m.primeFactors, ∀ l : ℕ, l ∣ 2*m.factorization p+1 →
      (p%8=1 → l%8=1 ∨ l%8=7) ∧ (p%8=3 → l%4=1) ∧
      (p%8=5 → l%8=1 ∨ l%8=3) ∧ (p%3=1 → ¬ 3 ∣ l) := by
  intro p hp l hl
  have hop := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k, rfl⟩ := Odd.of_dvd_nat (show Odd (2*m.factorization p+1) from ⟨_, rfl⟩) hl
  have hc := geom_filter hm he hp hl _ (dvd_refl _)
  have hmod : p ≡ p%8 [MOD 8] := (Nat.mod_mod p 8).symm
  have h8 := (geom_odd_mod_eight hop k).trans (((hmod.add_left 1).mul_left k).add_left 1)
  unfold Nat.ModEq at h8
  rw [h8] at hc
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · rw [h] at hc
    omega
  · rw [h] at hc
    omega
  · rw [h] at hc
    omega
  · intro h h3
    have ht := geom_filter hm he hp (h3.trans hl) 3
    rw [geom_three] at ht
    have hp3 : p ≡ 1 [MOD 3] := h
    have hd : 3 ∣ p^2+p+1 := Nat.dvd_iff_mod_eq_zero.mpr (((hp3.pow 2).add hp3).add_right 1)
    norm_num at ht
    exact ht hd

private lemma simple_filter {m : ℕ} (hm : 0 < m) (ho : Odd m) (hs : Squarefree m)
    (he : sigma 1 (m^2)+1=2*m^2) :
    ∀ p ∈ m.primeFactors, (p%24=5 ∨ p%24=23) ∧ p.Prime ∧
      (∀ d : ℕ, d ∣ p^2+p+1 → d%8=1 ∨ d%8=7) := by
  intro p hp
  obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hl : 3 ∣ 2*m.factorization p+1 := by
    rw [Nat.factorization_eq_one_of_squarefree hs hp' hd]
  refine ⟨?_, hp', ?_⟩
  · obtain ⟨h1, h3, _, h31⟩ := length_filter hm ho he p hp 3 hl
    have hodd := Nat.odd_iff.mp (ho.of_dvd_nat hd)
    have h30 := hp'.eq_one_or_self_of_dvd 3
    have h8 : p%8=5 ∨ p%8=7 := by omega
    have h32 : p%3=2 := by omega
    have h24 : ∀ r : Fin 24, (r.val%8=5 ∨ r.val%8=7) → r.val%3=2 →
        r.val=5 ∨ r.val=23 := by decide
    specialize h24 ⟨p%24, Nat.mod_lt _ (by decide)⟩
    simp only [Nat.mod_mod_of_dvd p (show 8 ∣ 24 by decide),
      Nat.mod_mod_of_dvd p (show 3 ∣ 24 by decide)] at h24
    exact h24 h8 h32
  · simpa only [geom_three] using geom_filter hm he hp hl

/-- A missing integer unit in the Euler product would cost at least
one in the divisor sum, in addition to the strictly positive local loss. -/
private lemma necessary_product {m : ℕ} (hm : 1 < m) (he : sigma 1 (m^2)+1=2*m^2) :
    2*(∏ p ∈ m.primeFactors, (p-1)) ≤ ∏ p ∈ m.primeFactors, p := by
  let s := m.primeFactors
  have hm0 : 0 < m := by omega
  have hn : 0 < m^2 := by positivity
  have hprod : (∏ p ∈ s, p^(m^2).factorization p) = m^2 := by
    unfold s
    rw [← Nat.primeFactors_pow m (show 2 ≠ 0 by decide)]
    exact Nat.prod_factorization_pow_eq_self hn.ne'
  have hsprod : (∏ p ∈ s, sigma 1 (p^(m^2).factorization p)) = sigma 1 (m^2) := by
    unfold s
    rw [← Nat.primeFactors_pow m (show 2 ≠ 0 by decide)]
    exact (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hn.ne').symm
  have hbound : ∏ p ∈ s, (p-1) ≤ m^2 := by
    apply le_trans _ hprod.le
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have hpm : p ∈ (m^2).primeFactors := by rwa [Nat.primeFactors_pow m (by decide)]
    have hpos : (m^2).factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
    exact (Nat.sub_le _ _).trans (Nat.le_self_pow hpos _)
  have hstrict : sigma 1 (m^2)*(∏ p ∈ s, (p-1)) < m^2*(∏ p ∈ s, p) := by
    have h : (∏ p ∈ s, sigma 1 (p^(m^2).factorization p)*(p-1)) <
        ∏ p ∈ s, p^(m^2).factorization p*p := by
      have hpos (p : ℕ) (hp : p ∈ s) : 0 < sigma 1 (p^(m^2).factorization p)*(p-1) := by
        have hpr := Nat.prime_of_mem_primeFactors hp
        exact Nat.mul_pos (mc_block_ratio hpr).1 (Nat.sub_pos_of_lt hpr.one_lt)
      have hlt (p : ℕ) (hp : p ∈ s) : sigma 1 (p^(m^2).factorization p)*(p-1) < p^(m^2).factorization p*p := by
        have hpr := Nat.prime_of_mem_primeFactors hp
        rw [sigma_one_apply_prime_pow hpr,← pow_succ]
        have h := geom_sum_mul_add (p-1) ((m^2).factorization p+1)
        rw [Nat.sub_add_cancel hpr.one_le] at h
        omega
      obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr hm
      exact prod_lt_prod hpos (fun q hq => (hlt q hq).le) ⟨p,hp,hlt p hp⟩
    rwa [prod_mul_distrib,prod_mul_distrib,hsprod,hprod] at h
  by_contra! h
  change (∏ p ∈ s, p) < 2*(∏ p ∈ s, (p-1)) at h
  nlinarith only [Nat.mul_le_mul_left (m^2) (Nat.succ_le_of_lt h),hstrict,
    congrArg (·*(∏ p ∈ s, (p-1))) he,hbound]

private lemma small_screen_of_trial {s : Finset ℕ}
    (hf : ∀ p ∈ s, (p%24 = 5 ∨ p%24 = 23) ∧ p.Prime ∧
      (∀ d : ℕ, d ∣ p^2+p+1 → d%8 = 1 ∨ d%8 = 7))
    (hl : ∀ p ∈ s, p < 87360) (ds es : List ℕ)
    (hds : ∀ d ∈ ds, d.Prime ∧ d ≤ 293)
    (hes : ∀ d ∈ es, d.Prime ∧ d%8 ≠ 1 ∧ d%8 ≠ 7)
    (hc : let l := (((List.range 3640).map (fun i => 24*i+5)) ++
            ((List.range 3640).map (fun i => 24*i+23))).filter fun q : ℕ =>
              (q.gcd ds.prod == 1 || (q ≤ 293 && ds.contains q)) && (q^2+q+1).gcd es.prod == 1
          50*l.prod < 77*(l.map (fun q => q-1)).prod) :
    50 * (∏ p ∈ s, p) < 77 * (∏ p ∈ s, (p-1)) := by
  let l := (((List.range 3640).map (fun i => 24*i+5)) ++
    ((List.range 3640).map (fun i => 24*i+23))).filter fun q : ℕ =>
      (q.gcd ds.prod == 1 || (q ≤ 293 && ds.contains q)) && (q^2+q+1).gcd es.prod == 1
  have inj (r : ℕ) : Function.Injective (fun i : ℕ => 24*i+r) := by
    intro i j h
    change 24*i+r = 24*j+r at h
    omega
  have hn : l.Nodup := by
    apply List.Nodup.filter
    refine List.nodup_append.mpr ⟨List.nodup_range.map (inj 5),
      List.nodup_range.map (inj 23), ?_⟩
    intro a ha b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    omega
  have hs : s ⊆ l.toFinset := by
    intro p hp
    obtain ⟨hr, hprime, hd⟩ := hf p hp
    have hlt := hl p hp
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_append.mpr
      rcases hr with h | h
      · exact Or.inl (List.mem_map.mpr ⟨p/24, List.mem_range.mpr (by omega), by omega⟩)
      · exact Or.inr (List.mem_map.mpr ⟨p/24, List.mem_range.mpr (by omega), by omega⟩)
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem,
        beq_iff_eq]
      constructor
      · by_cases h : p ∈ ds
        · exact Or.inr ⟨(hds p h).2, h⟩
        · left
          apply Nat.coprime_list_prod_right_iff.mpr
          intro d hmem
          apply hprime.coprime_iff_not_dvd.mpr
          intro hdiv
          have he := (Nat.prime_dvd_prime_iff_eq hprime (hds d hmem).1).mp hdiv
          exact h (he.symm ▸ hmem)
      · apply Nat.coprime_list_prod_right_iff.mpr
        intro d hmem
        obtain ⟨hdp, hd1, hd7⟩ := hes d hmem
        exact (hdp.coprime_iff_not_dvd.mpr fun h => (hd d h).elim hd1 hd7).symm
  have cert : 50 * (∏ p ∈ l.toFinset, p) < 77 * (∏ p ∈ l.toFinset, (p-1)) := by
    rw [List.prod_toFinset _ hn, List.prod_toFinset _ hn, List.map_id']
    exact hc
  have hle : (∏ p ∈ l.toFinset \ s, (p-1)) ≤ ∏ p ∈ l.toFinset \ s, p :=
    prod_le_prod' (fun _ _ => Nat.sub_le _ _)
  rw [← prod_sdiff hs, ← prod_sdiff hs, mul_left_comm 50, mul_left_comm 77] at cert
  exact Nat.lt_of_mul_lt_mul_left (cert.trans_le (Nat.mul_le_mul_right _ hle))

-- A gcd with each product performs the trial divisions together. The first
-- test also keeps the trial primes themselves, including 5 and 23.
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
private lemma small_screen {s : Finset ℕ}
    (hf : ∀ p ∈ s, (p%24 = 5 ∨ p%24 = 23) ∧ p.Prime ∧
      (∀ d : ℕ, d ∣ p^2+p+1 → d%8 = 1 ∨ d%8 = 7))
    (hl : ∀ p ∈ s, p < 87360) :
    50 * (∏ p ∈ s, p) < 77 * (∏ p ∈ s, (p-1)) := by
  exact small_screen_of_trial hf hl
    [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,
     109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,
     229,233,239,241,251,257,263,269,271,277,281,283,293]
    [13,19,37,43,61,67,109,139,157,163,181,211,229,277,283]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma tail_count {s : Finset ℕ}
    (hf : ∀ p ∈ s, (p % 24 = 5 ∨ p % 24 = 23) ∧ p.Prime ∧
      (∀ d : ℕ, d ∣ p ^ 2 + p + 1 → d % 8 = 1 ∨ d % 8 = 7))
    (hl : ∀ p ∈ s, 87360 ≤ p) {x : ℕ} (hx : 87360 ≤ x)
    (hu : ∀ p ∈ s, p ≤ x) : 76440 + 22 * s.card ≤ x := by
  let w := s.image (· % 10920)
  let R := (({5, 23} : Finset ℕ) ×ˢ Ico 1 5) ×ˢ
    (Ico 1 7 ×ˢ (Ico 1 13).filter (fun t : ℕ => ¬13 ∣ t ^ 2 + t + 1))
  have hR : R.card = 480 := by
    simp only [R, card_product]
    decide
  have hw : w.card ≤ 480 := by
    rw [← hR]
    apply card_le_card_of_injOn (fun r : ℕ => ((r % 24, r % 5), r % 7, r % 13))
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
      obtain ⟨h24, hpr, hd⟩ := hf p hp
      have hp' := hl p hp
      have hn (d : ℕ) (hd₁ : 2 ≤ d) (hd₂ : d ≤ 13) : p % d ≠ 0 := by
        intro h
        have := hpr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)
        omega
      have h13 : ¬13 ∣ (p % 13) ^ 2 + p % 13 + 1 := by
        intro h
        have hm := Nat.mod_modEq p 13
        have he := (((hm.pow 2).add hm).add (Nat.ModEq.refl 1)).dvd_iff (dvd_refl 13)
        have := hd 13 (he.mp h)
        norm_num at this
      have h₅ := hn 5 (by decide) (by decide)
      have h₇ := hn 7 (by decide) (by decide)
      have h₁₃ := hn 13 (by decide) (by decide)
      simp only [Finset.mem_coe, R, mem_product, mem_insert, mem_singleton, mem_Ico, mem_filter,
        Nat.mod_mod_of_dvd p (by decide : 24 ∣ 10920),
        Nat.mod_mod_of_dvd p (by decide : 5 ∣ 10920),
        Nat.mod_mod_of_dvd p (by decide : 7 ∣ 10920),
        Nat.mod_mod_of_dvd p (by decide : 13 ∣ 10920)]
      exact ⟨⟨h24, by omega⟩, by omega, by omega, h13⟩
    · intro a ha b hb he
      simp only [Prod.mk.injEq] at he
      have hm : Nat.ModEq (24 * 5 * (7 * 13)) a b :=
        (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (24 * 5) (7 * 13))).mp
          ⟨(Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 24 5)).mp he.1,
           (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 7 13)).mp he.2⟩
      apply hm.eq_of_lt_of_lt
      · obtain ⟨p, _, rfl⟩ := mem_image.mp ha
        exact Nat.mod_lt p (by decide : 0 < 10920)
      · obtain ⟨p, _, rfl⟩ := mem_image.mp hb
        exact Nat.mod_lt p (by decide : 0 < 10920)
  have hc : s.card ≤ (range (x / 10920 - 7) ×ˢ w).card := by
    apply card_le_card_of_injOn (fun p : ℕ => (p / 10920 - 8, p % 10920))
    · intro p hp
      have h₁ := hl p hp
      have h₂ := hu p hp
      have hq : p / 10920 - 8 < x / 10920 - 7 := by omega
      exact mem_product.mpr ⟨mem_range.mpr hq, mem_image_of_mem _ hp⟩
    · intro a ha b hb he
      simp only [Prod.mk.injEq] at he
      have h₁ := hl a ha
      have h₂ := hl b hb
      omega
  rw [card_product, card_range] at hc
  have := hc.trans (Nat.mul_le_mul_left _ hw)
  omega

/-- An integral version of Bernoulli's inequality, arranged to telescope. -/
private lemma local_step (n x p : ℕ) (hp : x+n ≤ p) :
    x*p^n ≤ (x+n)*(p-1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : (x+n)*p ≤ (x+(n+1))*(p-1) := by
      rw [Nat.mul_sub,mul_one];exact Nat.le_sub_of_add_le (by nlinarith)
    rw [pow_succ,pow_succ,← mul_assoc]
    apply le_trans (Nat.mul_le_mul_right p (ih (by omega)))
    rw [mul_right_comm,mul_comm ((p-1)^n),← mul_assoc (x+(n+1))]
    exact Nat.mul_le_mul_right _ hs

private lemma telescope (s : Finset ℕ)
    (hg : ∀ t ⊆ s, ∀ p ∈ t, (∀ x ∈ t, x ≤ p) → 76440+22*t.card ≤ p) :
    76440*(∏ p ∈ s, p)^22 ≤ (76440+22*s.card)*(∏ p ∈ s, (p-1))^22 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hn
    · simp [he]
    let p := s.max' hn
    have hp : p ∈ s := max'_mem _ hn
    have hmax := hg s (Subset.refl _) p hp (fun x hx => le_max' _ _ hx)
    have hprev := ih (s.erase p) (erase_ssubset hp)
      (fun t ht => hg t (Subset.trans ht (erase_subset _ _)))
    have hcard : 76440+22*s.card=76440+22*(s.erase p).card+22 := by
      rw [card_erase_of_mem hp];have := card_pos.mpr hn;omega
    rw [hcard] at hmax ⊢
    have hs := local_step 22 _ _ hmax
    rw [← mul_prod_erase _ _ hp,← mul_prod_erase _ (fun p => p-1) hp,mul_pow,mul_pow,
      mul_left_comm 76440]
    exact (Nat.mul_le_mul_left _ hprev).trans (by
      rw [← mul_assoc,mul_comm (p^22),← mul_assoc]; exact Nat.mul_le_mul_right _ hs)

private lemma combine_ratio {a b c d k : ℕ} (h : 2*(b*d) ≤ a*c)
    (ha : 50*a < 77*b) (hc : 76440*c^22 ≤ (76440+22*k)*d^22) (hd : 0 < d) :
    1088222 < k := by
  have hx : 100*d ≤ 77*c := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
    nlinarith only [h, Nat.mul_le_mul_right c ha.le]
  have hl := Nat.pow_le_pow_left hx 22
  rw [mul_pow,mul_pow] at hl
  have hz : 76440*100^22*d^22 ≤ 77^22*(76440+22*k)*d^22 := by
    rw [mul_assoc,mul_assoc (77^22)]
    apply le_trans (Nat.mul_le_mul_left _ hl)
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hc
  have := Nat.le_of_mul_le_mul_right hz (pow_pos hd 22)
  norm_num at this
  omega

private lemma many_primes {m : ℕ} (hm : 1 < m) (he : sigma 1 (m^2)+1=2*m^2)
    (hf : ∀ p ∈ m.primeFactors, (p%24=5 ∨ p%24=23) ∧ p.Prime ∧
      (∀ d : ℕ, d ∣ p^2+p+1 → d%8=1 ∨ d%8=7)) :
    1088222 < (m.primeFactors.filter (fun p => 87360 ≤ p)).card := by
  let s := m.primeFactors.filter (fun p => 87360 ≤ p)
  let t := m.primeFactors \ s
  have hsub : s ⊆ m.primeFactors := filter_subset _ _
  have hl (p : ℕ) (hp : p ∈ s) := (mem_filter.mp hp).2
  have ha := small_screen (s:=t) (fun p hp => hf p (mem_sdiff.mp hp).1) (by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    exact lt_of_not_ge fun h => h₂ (mem_filter.mpr ⟨h₁,h⟩))
  have hc := telescope s (fun u hu p hp hm =>
    tail_count (fun r hr => hf r (hsub (hu hr))) (fun r hr => hl r (hu hr)) (hl p (hu hp)) hm)
  have h := necessary_product hm he
  rw [← prod_sdiff hsub,← prod_sdiff hsub] at h
  exact combine_ratio h ha hc (prod_pos (fun p hp => Nat.sub_pos_of_lt (by have := hl p hp; omega)))

/-- Squarefree root. The large-prime count alone excludes the first million support sizes. -/
def H1 : Prop := ∀ t : ℕ, 1 < t → Odd t →
  let k := t.primeFactors.card+1
  let B := 2*t^2
  let D := B-sigma 1 (t^2)
  let r := B/D
  let h := B-D*r
  let V := (D-1)/h*(r-1)+1
  let m := t*r
  1 < D → 0 < h → h ∣ D-1 → r.Prime → Odd r →
    (∀ p : ℕ, p.Prime → p ∣ t^2 → p+2 ≤ r) →
    Squarefree m → t^2*V < (2*k+2)^(2^(k*2)) →
    1088222 < (m.primeFactors.filter (fun p => 87360 ≤ p)).card →
    (∀ p ∈ m.primeFactors, (p%24=5 ∨ p%24=23) ∧ (∀ d, d ∣ p^2+p+1 → d%8=1 ∨ d%8=7)) →
    V ≠ r^2

/-- Root divisible by a square. Test all divisors of each geometric sum length. -/
def H2 : Prop := ∀ t : ℕ, 1 < t → Odd t →
  let k := t.primeFactors.card+1
  let B := 2*t^2
  let D := B-sigma 1 (t^2)
  let r := B/D
  let h := B-D*r
  let V := (D-1)/h*(r-1)+1
  let b := Nat.log r V
  let m := t*r^(b/2)
  1 < D → 0 < h → h ∣ D-1 → r.Prime → Odd r →
    (∀ p : ℕ, p.Prime → p ∣ t^2 → p+2 ≤ r) →
    ¬ Squarefree m → t^2*V < (2*k+2)^(2^(k*2)) → 2 ≤ b → Even b →
    (∀ p ∈ m.primeFactors, ∀ l : ℕ, l ∣ 2*m.factorization p+1 →
      (p%8=1 → l%8=1 ∨ l%8=7) ∧ (p%8=3 → l%4=1) ∧
      (p%8=5 → l%8=1 ∨ l%8=3) ∧ (p%3=1 → ¬ 3 ∣ l)) →
    (∀ d, d ∣ sigma 1 (t^2*V) → d%8=1 ∨ d%8=7) → V ≠ r^b

theorem main : H1 → H2 → OMA.R_oeis_a377879_R1.H1 := by
  intro h1 h2 m ho hm _ heq
  have he : sigma 1 (m^2)+1=2*m^2 := by
    rw [sigma_one_apply,heq,Nat.sub_add_cancel (by nlinarith)]
  have eq : 1*sigma 1 (m^2)+1=(1+1)*m^2 := by rw [one_mul];exact he
  have hbnd := finite_support odd_one (by positivity : 0 < m^2) ho.pow eq
  obtain ⟨t,r,j,ht,hto,hr,hro,hj,htj,hjr,hco,hx,hpr⟩ := take_last (by omega : 1 < m) ho
  have hb : 2 ≤ j*2 := by omega
  obtain ⟨hf,_,hct,hcm⟩ := unpack hr hb hco ht hx
  rw [hcm,hct,hx] at hbnd
  rw [hx,isMultiplicative_sigma.map_mul_of_coprime hco,sigma_one_apply_prime_pow hr,
    ← mul_assoc,← mul_assoc] at eq
  obtain ⟨_,hD,hh,_,hquo,hdiv,hv⟩ := recover_largest odd_one hr.two_le hro hb eq
  simp only [one_mul] at hD hh hquo hdiv hv
  have ht1 : 1 < t := by
    by_contra! h'
    simp [show t=1 by omega] at hD
  by_cases hs : Squarefree m
  · have hjs : j=1 := hjr.trans (Nat.factorization_eq_one_of_squarefree hs hr
      (Nat.dvd_of_mem_primeFactors (hf.symm ▸ mem_insert_self _ _)))
    rw [hjs,pow_one] at htj
    have test := h1 t ht1 hto
    dsimp only at test
    rw [hquo,← htj,← hv] at test
    have hlo := simple_filter (by omega) ho hs he
    exact test hD hh ⟨_,hdiv⟩ hr hro hpr hs hbnd (many_primes (by omega) he hlo)
      (fun p hp => ⟨(hlo p hp).1,(hlo p hp).2.2⟩) (by rw [hjs])
  · have test := h2 t ht1 hto
    dsimp only at test
    rw [hquo,← hv,Nat.log_pow hr.one_lt,Nat.mul_div_cancel _ (by decide : 0 < 2),← htj] at test
    have hflt : ∀ d, d ∣ sigma 1 (t^2*r^(j*2)) → d%8=1 ∨ d%8=7 := by
      rw [← hx]; exact fun _ hd => sigma_divisor_filter he hd
    exact test hD hh ⟨_,hdiv⟩ hr hro hpr hs hbnd hb (by rw [Nat.even_iff];omega)
      (length_filter (by omega) ho he) hflt rfl

end OMA.R_oeis_a377879_R1_H1_R1

