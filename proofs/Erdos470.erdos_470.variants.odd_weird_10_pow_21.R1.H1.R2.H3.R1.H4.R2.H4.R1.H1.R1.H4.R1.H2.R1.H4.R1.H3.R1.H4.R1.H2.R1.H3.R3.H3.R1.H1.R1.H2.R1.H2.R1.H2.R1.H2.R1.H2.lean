import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/- The 37,41,61 branch of @AndrewRegnier's reduction.

AM-GM bounds the extra prime factors. When 41 occurs just once, 3
divides the excess. When it occurs twice, parity and residues modulo
3 and 11 exclude the four small gaps in the prefix divisor sums.
Dilations by the four tail primes then give the required subset.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

private def Reaches (D : Finset ℕ) (t : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = t

private lemma Reaches.mono {D E : Finset ℕ} {t : ℕ} (h : Reaches D t) (sub : D ⊆ E) :
    Reaches E t := by
  obtain ⟨S,hS,e⟩ := h
  exact ⟨S,hS.trans sub,e⟩

private lemma Reaches.add {D : Finset ℕ} {t : ℕ} (h : Reaches D t) {d : ℕ} (fresh : d ∉ D) :
    Reaches (insert d D) (d+t) := by
  obtain ⟨S,hS,e⟩ := h
  exact ⟨insert d S,insert_subset_insert d hS,by rw [sum_insert (fun hd => fresh (hS hd)),e]⟩

-- Bit t records whether a subset has sum t.
private def mask : List ℕ → ℕ
  | [] => 1
  | d::ds => let n := mask ds; n ||| (n <<< d)

private lemma mask_sound (ds : List ℕ) (nd : ds.Nodup) (t : ℕ)
    (bit : (mask ds).testBit t = true) : Reaches ds.toFinset t := by
  induction ds generalizing t with
  | nil =>
    change ((2:ℕ)^0).testBit t = true at bit
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at bit
    exact ⟨∅,empty_subset _,by simpa using bit⟩
  | cons d ds ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons]
    simp only [mask,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at bit
    rcases bit with h | ⟨le,h⟩
    · exact (ih nd t h).mono (subset_insert _ _)
    · simpa only [Nat.add_sub_of_le le] using (ih nd (t-d) h).add
        (d := d) (by simpa using fresh)

private def seed : List ℕ := [1,3,5,9,15,25,27,37,41,45,61,75,81,111,123,135,183,185]

-- Once the interval is long enough we need only the endpoints.
private def chain (lo : ℕ) : ℕ → List ℕ → ℕ
  | hi, [] => hi
  | hi, d::ds => if d+lo ≤ hi+1 then chain lo (hi+d) ds else 0

private def Covers (D : Finset ℕ) (lo hi : ℕ) :=
  ∀ t : ℕ, lo ≤ t → t ≤ hi → Reaches D t

private lemma grow (lo hi : ℕ) (xs ds : List ℕ) (nd : (ds ++ xs).Nodup)
    (h : Covers xs.toFinset lo hi) (pos : 0 < lo) :
    Covers (ds ++ xs).toFinset lo (chain lo hi ds) := by
  induction ds generalizing xs hi with
  | nil => simpa [chain] using h
  | cons d ds ih =>
    change (d :: (ds ++ xs)).Nodup at nd
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    simp only [List.mem_append,not_or] at fresh
    rw [chain]
    split
    · rename_i hb
      have nd' : (ds ++ d :: xs).Nodup := by
        obtain ⟨nd₁,nd₂,disj⟩ := List.nodup_append.mp nd
        refine List.nodup_append.mpr ⟨nd₁,List.nodup_cons.mpr ⟨fresh.2,nd₂⟩,?_⟩
        intro a ha b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact fun e => fresh.1 (e ▸ ha)
        · exact disj a ha b hb
      have sub : (ds ++ d :: xs).toFinset ⊆ (d :: ds ++ xs).toFinset := by
        intro a hmem
        simp at hmem ⊢
        tauto
      have step : Covers (d :: xs).toFinset lo (hi+d) := by
        rw [List.toFinset_cons]
        intro t hl hu
        by_cases ht : t ≤ hi
        · exact (h t hl ht).mono (subset_insert _ _)
        · have eq : d + (t-d) = t := by omega
          simpa only [eq] using (h (t-d) (by omega) (by omega)).add
            (d := d) (by simpa using fresh.2)
      exact fun t l u => (ih _ _ nd' step _ l u).mono sub
    · intro t ht hu
      omega

private def B : ℕ := 81*25*37*41*61

private def more : List ℕ :=
  [205,225,305,333,369,405,549,555,615,
   675,915,925,999,1025,1107,1517,1525,1647,
   1665,1845,2025,2257,2501,2745,2775,2997,3075,
   3321,4551,4575,4941,4995,5535,6771,7503,7585,
   8235,8325,9225,11285,12505,13653,13725,14985,16605,
   20313,22509,22755,24705,24975,27675,33855,37515,37925,
   40959,41175,56425,60939,62525,67527,68265,74925,83025,
   92537,101565,112545,113775,122877,123525,169275,182817,187575,
   202581,204795,277611,304695,337635,341325,462685,507825,562725,
   614385,832833,914085,1012905,1023975,1388055,1523475,1688175,2313425,
   2498499,3071925,4164165,4570425,5064525,6940275,7495497,12492495,20820825,
   37477485,62462475]

set_option maxRecDepth 5000 in
private lemma base_interval (t : ℕ) (ht : t ≤ 180000000) (low : 23 ≤ t ∨ (t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22)) :
    Reaches B.divisors t := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have dvd : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
  have long : 180000000 ≤ chain 23 1139 more := by decide +kernel
  have cert : ((mask seed ||| 2^2 ||| 2^7 ||| 2^11 ||| 2^22) &&& (2^1140-1)) = 2^1140-1 := by
    decide +kernel
  have sub : (more ++ seed).toFinset ⊆ B.divisors := by
    exact fun d h => Nat.mem_divisors.mpr ⟨dvd d (List.mem_toFinset.mp h),by decide⟩
  have hseed (u : ℕ) (hu : u ≤ 1139) (hl : 23 ≤ u ∨ (u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 11 ∧ u ≠ 22)) :
      Reaches seed.toFinset u := by
    apply mask_sound _ (List.nodup_append.mp hd).2.1
    have bit := congrArg (fun n : ℕ => n.testBit u) cert
    have h : u < 1140 := by omega
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,
      decide_eq_true h,Bool.and_true,Bool.or_eq_true,decide_eq_true_eq] at bit
    rcases bit with (((yes|e)|e)|e)|e <;> first | exact yes | omega
  by_cases small : t ≤ 1139
  · exact (hseed t small low).mono (fun _ h => sub (List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_toFinset.mp h))))
  have h : Covers seed.toFinset 23 1139 := fun u l r => hseed u r (.inl l)
  exact (grow 23 1139 seed more hd h (by decide) t (by omega) (ht.trans long)).mono sub

-- Dilation gives disjoint blocks, since the new prime does not divide the old product.
private lemma dilate {b p H : ℕ} (bp : 0 < b) (pp : p.Prime) (np : ¬ p ∣ b)
    (room : 23*p + 23 ≤ H) (cov : Covers b.divisors 23 H) :
    Covers (b*p).divisors 23 (H*p) := by
  intro t low high
  have pos := pp.pos
  have sb : b.divisors ⊆ (b*p).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_pos bp pos).ne' (dvd_mul_right _ _)
  by_cases h : t ≤ H
  · exact (cov t low h).mono sb
  let j := (t-23)/p
  have jlo : 23 ≤ j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have jhi : j ≤ H := by
    apply le_of_mul_le_mul_right _ pos
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le t 23).trans high)
  let i := 23 + (t-23)%p
  have ihi : i ≤ H := by
    have := Nat.mod_lt (t-23) pos
    unfold i
    omega
  have eq : i + p*j = t := by
    have := Nat.div_add_mod (t-23) p
    unfold i j
    omega
  obtain ⟨U,hU,eU⟩ := cov i (by unfold i; omega) ihi
  obtain ⟨V,hV,eV⟩ := cov j jlo jhi
  have disj : Disjoint U (V.image (p * ·)) := by
    apply disjoint_left.mpr
    intro d h₁ h₂
    obtain ⟨r,_,rfl⟩ := mem_image.mp h₂
    exact np (dvd_trans (dvd_mul_right p r) (Nat.mem_divisors.mp (hU h₁)).1)
  refine ⟨U ∪ V.image (p * ·),union_subset (hU.trans sb) ?_,?_⟩
  · intro d hd
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
    rw [mul_comm p r]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp (hV hr)).1
      (dvd_refl p),(Nat.mul_pos bp pos).ne'⟩
  · rw [sum_union disj,sum_image (by exact fun _ _ _ _ e => Nat.mul_left_cancel pos e),
      eU,← mul_sum,eV,eq]

-- Separate multiples of p from the divisors prime to p. The latter divide
-- n / p^e, which sharpens the excess estimate whenever an exponent repeats.
private lemma excess_bound {n p e : ℕ} (hn : 0 < n) (hp : p.Prime)
    (pe : 0 < e) (dvd : p^e ∣ n)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) :
    σ 1 n < 2*n + 2*(n / p^e) := by
  have def_lt {d : ℕ} (hd : d ∣ n) (big : 1 < d) : σ 1 (n/d) < 2*(n/d) := by
    have bad := prim (n/d) (Nat.mem_properDivisors.mpr
      ⟨Nat.div_dvd_of_dvd hd, Nat.div_lt_self hn big⟩)
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at bad
    omega
  have pd : p ∣ n := dvd_trans (dvd_pow_self p pe.ne') dvd
  have hl := Nat.mul_lt_mul_of_pos_left (def_lt pd hp.one_lt) hp.pos
  rw [show p*(2*(n/p)) = 2*n by rw [mul_left_comm,Nat.mul_div_cancel' pd]] at hl
  have hr := def_lt dvd (one_lt_pow₀ hp.one_lt pe.ne')
  refine lt_of_le_of_lt ?_ (Nat.add_lt_add hl hr)
  simp only [sigma_one_apply]
  let S := (n/p).divisors.image (p * ·)
  have sub : n.divisors ⊆ S ∪ (n / p^e).divisors := by
    intro d hd
    have div := (Nat.mem_divisors.mp hd).1
    rw [mem_union]
    by_cases hit : p ∣ d
    · obtain ⟨q,rfl⟩ := hit
      exact .inl (mem_image.mpr ⟨q,Nat.mem_divisors.mpr
        ⟨(Nat.dvd_div_iff_mul_dvd pd).mpr div,(Nat.div_pos (Nat.le_of_dvd hn pd) hp.pos).ne'⟩,rfl⟩)
    · have co := (hp.coprime_iff_not_dvd.mpr hit).symm.pow_right e
      have div' : d ∣ (n / p^e) * p^e := by rwa [Nat.div_mul_cancel dvd]
      exact .inr (Nat.mem_divisors.mpr ⟨co.dvd_of_dvd_mul_right div',
        (Nat.div_pos (Nat.le_of_dvd hn dvd) (pow_pos hp.pos _)).ne'⟩)
  have total : ∑ i ∈ S, i = p * ∑ i ∈ (n/p).divisors, i := by
    unfold S
    rw [sum_image (by exact fun _ _ _ _ eq => Nat.mul_left_cancel hp.pos eq),mul_sum]
  rw [← total]
  refine (sum_le_sum_of_subset sub).trans ?_
  rw [← sum_union_inter]
  exact Nat.le_add_right _ _

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p+1 := by
  simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i := 1) hp

private lemma sigma_base : σ 1 B = 371168952 := by
  unfold B
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (81*25*37*41) 61),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (81*25*37) 41),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (81*25) 37),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 81 25),
    sigma_prime (by decide : Nat.Prime 37),sigma_prime (by decide : Nat.Prime 41),
    sigma_prime (by decide : Nat.Prime 61),show 81 = 3^4 by rfl,show 25 = 5^2 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  norm_num [sum_range_succ]

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 63 ≤ p) : ¬p ∣ B := by
  unfold B
  rw [show 81 = 3^4 by rfl,show 25 = 5^2 by rfl]
  simp only [hp.dvd_mul]
  rintro ((((h|h)|h)|h)|h)
  · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0 < 5) (hp.dvd_of_dvd_pow h); omega
  all_goals have := Nat.le_of_dvd (by decide) h; omega

private lemma extend {p q b : ℕ} (pp : p.Prime) (qq : q.Prime) (q_lt : q < p)
    (n : ¬ p ∣ b) : ¬ p ∣ b*q := by
  rw [pp.dvd_mul]
  exact not_or.mpr ⟨n,fun d => q_lt.not_ge (Nat.le_of_dvd qq.pos d)⟩

private lemma proper {m n : ℕ} (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (d : m ∣ n) (h : m < n) : σ 1 m < 2*m := by
  have v := prim _ (Nat.mem_properDivisors.mpr ⟨d,h⟩)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,two_mul]
  exact Nat.add_lt_add_right v _
private lemma sigma_twice : σ 1 (B*41) = 15226764388 := by
  rw [show B*41 = 81*25*37*1681*61 by rfl]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (81*25*37*1681) 61),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (81*25*37) 1681),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (81*25) 37),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 81 25),
    sigma_prime (by decide : Nat.Prime 37),show 1681 = 41^2 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 41),
    sigma_prime (by decide : Nat.Prime 61),show 81 = 3^4 by rfl,show 25 = 5^2 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  norm_num [sum_range_succ]


private lemma quad (a b c d : ℕ) : 256*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  have pair (x y : ℕ) : 4*x*y ≤ (x+y)^2 := by
    have v : (4:ℤ)*x*y ≤ ((x:ℤ)+y)^2 := by nlinarith [sq_nonneg ((x : ℤ)-y)]
    exact_mod_cast v
  calc
    256*(a*b*c*d) = 16*((4*a*b)*(4*c*d)) := by ring
    _ ≤ 16*((a+b)^2*(c+d)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (pair a b) (pair c d))
    _ = (4*(a+b)*(c+d))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (pair (a+b) (c+d)) _
    _ = (a+b+c+d)^4 := by ring

private lemma amgm {p q r s a : ℕ}
    (h : a*(p*q*r+p*q*s+p*r*s+q*r*s) < p*q*r*s) :
    (4*a)^4 < p*q*r*s := by
  let t := p*q*r*s
  let u := p*q*r+p*q*s+p*r*s+q*r*s
  have ag : 256*t^3 ≤ u^4 := by
    unfold u t
    convert quad (p*q*r) (p*q*s) (p*r*s) (q*r*s) using 1
    ring
  have lt : (4*a)^4*t^3 < t*t^3 := by
    calc
      (4*a)^4*t^3 = a^4*(256*t^3) := by ring
      _ ≤ a^4*u^4 := Nat.mul_le_mul_left _ ag
      _ = (a*u)^4 := by rw [mul_pow]
      _ < t^4 := Nat.pow_lt_pow_left h (by decide)
      _ = t*t^3 := by ring
  exact Nat.lt_of_mul_lt_mul_right lt

-- For a deficient product C*p*q*r*s the reciprocal sum is less than
-- the relative shortfall of the prefix divisor sum from 2*C.
private lemma mass {C a L p q r s n m : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 63 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 63 ≤ x → ¬x ∣ C)
    (weight : 2*C*a ≤ σ 1 C*(a+1)) (limit : 10^21 ≤ C*(4*a)^4*(L+1))
    (lp : 0 < L) (eq : n = C*p*q*r*s*m) (lt : n < 10^21)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : m ≤ L := by
  by_contra! bad
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have d := proper prim (show C*p*q*r*s ∣ n from ⟨m,eq⟩)
    (by rw [eq]; exact lt_mul_of_one_lt_right (by positivity) (by omega))
  have c₁ := (pp.coprime_iff_not_dvd.mpr (cp pp hp)).symm
  have c₂ := (pq.coprime_iff_not_dvd.mpr (extend pq pp hpq (cp pq (by omega)))).symm
  have c₃ := (pr.coprime_iff_not_dvd.mpr (extend pr pq hqr
    (extend pr pp (by omega) (cp pr (by omega))))).symm
  have c₄ := (ps.coprime_iff_not_dvd.mpr (extend ps pr hrs (extend ps pq (by omega)
    (extend ps pp (by omega) (cp ps (by omega)))))).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime c₄,sigma_prime ps,
    isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime pr,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pq,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp] at d
  have lower : a*(p*q*r+p*q*s+p*r*s+q*r*s) < p*q*r*s := by
    suffices 2*C*(a*(p*q*r+p*q*s+p*r*s+q*r*s)) < 2*C*(p*q*r*s) from
      Nat.lt_of_mul_lt_mul_left this
    have ex : p*q*r*s+(p*q*r+p*q*s+p*r*s+q*r*s) ≤ (p+1)*(q+1)*(r+1)*(s+1) := by
      clear * - p q r s
      ring_nf
      omega
    have h := Nat.mul_le_mul weight ex
    have v := Nat.mul_lt_mul_of_pos_right d (Nat.succ_pos a)
    linarith only [h,v]
  have aux := Nat.mul_le_mul (Nat.mul_le_mul_left C (amgm lower).le) bad
  rw [eq,show C*p*q*r*s = C*(p*q*r*s) by ring] at lt
  exact lt.not_ge (limit.trans aux)

private lemma factor_three {p q r s m k b : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 63 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (pk : k.Prime) (hk : k < 63) (h₃ : 3 ∣ k+1) (split : B = k*b)
    (cop : k.Coprime b) (hm : ¬ k ∣ m) : 3 ∣ σ 1 (B*p*q*r*s*m) := by
  have c {x : ℕ} (px : x.Prime) (lk : k < x) : k.Coprime x :=
    (px.coprime_iff_not_dvd.mpr fun d => lk.not_ge (Nat.le_of_dvd pk.pos d)).symm
  have co : k.Coprime (b*p*q*r*s*m) :=
    ((((cop.mul_right (c pp (by omega))).mul_right (c pq (by omega))).mul_right
      (c pr (by omega))).mul_right (c ps (by omega))).mul_right (pk.coprime_iff_not_dvd.mpr hm)
  rw [split,show k*b*p*q*r*s*m = k*(b*p*q*r*s*m) by ring,
    isMultiplicative_sigma.map_mul_of_coprime co,sigma_prime pk]
  exact dvd_mul_of_dvd_left h₃ _


private lemma coprime_six {p : ℕ} (pp : p.Prime) (hp : 7 ≤ p) : Nat.Coprime 6 p :=
  (pp.coprime_iff_not_dvd.mpr fun d => (Nat.le_of_dvd (by decide) d).not_gt hp).symm

private lemma special {m : ℕ} (ms : m ≤ 200) (hm : 41 ∣ m) (cm : Nat.Coprime 6 m) :
    m = 41 := by
  have h : ∀ k ∈ List.range 201, 41 ∣ k → Nat.Coprime 6 k → k = 41 := by decide +kernel
  exact h m (List.mem_range.mpr (by omega)) hm cm

private lemma mod_three {p : ℕ} (pp : p.Prime) (hp : 7 ≤ p) : (p+1)%3 = 0 ∨ (p+1)%3 = 2 := by
  have h : ¬3 ∣ p := fun d => (pp.eq_one_or_self_of_dvd 3 d).elim (by decide) (by omega)
  omega

private lemma twice {n p q r s t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 63 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (eqm : n = B*p*q*r*s*41) (eq : σ 1 n = 2*n+t) :
    t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 := by
  have c {x : ℕ} (px : x.Prime) (lx : 63 ≤ x) : ¬ x ∣ B*41 := by
    rw [px.dvd_mul]
    exact not_or.mpr ⟨coprime_B px lx,fun d => (Nat.le_of_dvd (by decide) d).not_gt (by omega)⟩
  have c₁ := (pp.coprime_iff_not_dvd.mpr (c pp hp)).symm
  have c₂ := (pq.coprime_iff_not_dvd.mpr (extend pq pp hpq (c pq (by omega)))).symm
  have c₃ := (pr.coprime_iff_not_dvd.mpr (extend pr pq hqr
    (extend pr pp (by omega) (c pr (by omega))))).symm
  have c₄ := (ps.coprime_iff_not_dvd.mpr (extend ps pr hrs (extend ps pq (by omega)
    (extend ps pp (by omega) (c ps (by omega)))))).symm
  have vs : σ 1 n = 15226764388*(p+1)*(q+1)*(r+1)*(s+1) := by
    rw [eqm,show B*p*q*r*s*41 = B*41*p*q*r*s by ring,
      isMultiplicative_sigma.map_mul_of_coprime c₄,sigma_prime ps,
      isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime pr,
      isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pq,
      isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp,sigma_twice]
  have un : ¬11 ∣ n := by
    rw [eqm]
    have x {a : ℕ} (pa : a.Prime) (la : 63 ≤ a) : ¬11 ∣ a :=
      fun d => (pa.eq_one_or_self_of_dvd 11 d).elim (by decide) (by omega)
    have l : Nat.Prime 11 := by decide
    simp only [l.dvd_mul,not_or]
    exact ⟨⟨⟨⟨⟨by decide,x pp hp⟩,x pq (by omega)⟩,x pr (by omega)⟩,x ps (by omega)⟩,by decide⟩
  have eleven : ¬11 ∣ t := by
    intro ht
    have d : 11 ∣ σ 1 n := by
      rw [vs]
      simp only [mul_assoc]
      exact dvd_mul_of_dvd_left (by decide : 11 ∣ 15226764388) _
    rw [eq] at d
    exact un (((by decide : Nat.Prime 11).dvd_mul.mp ((Nat.dvd_add_iff_left ht).mpr d)).resolve_left (by decide))
  have two : 2 ∣ σ 1 n := by
    rw [vs]
    simp only [mul_assoc]
    exact dvd_mul_of_dvd_left (by decide : 2 ∣ 15226764388) _
  have tn : 3 ∣ n := by
    rw [eqm]
    simp only [mul_assoc]
    exact dvd_mul_of_dvd_left (by decide : 3 ∣ B) _
  have three : σ 1 n % 3 ≠ 2 := by
    have vp := mod_three pp (by omega)
    have vq := mod_three pq (by omega)
    have vr := mod_three pr (by omega)
    have vw := mod_three ps (by omega)
    rw [vs,Nat.mul_mod,Nat.mul_mod (15226764388*(p+1)*(q+1)) (r+1),
      Nat.mul_mod (15226764388*(p+1)) (q+1),Nat.mul_mod 15226764388 (p+1)]
    rcases vp with vp|vp <;> rcases vq with vq|vq <;> rcases vr with vr|vr <;>
      rcases vw with vw|vw <;> rw [vp,vq,vr,vw] <;> decide
  clear * - two tn three eleven eq
  omega
private lemma reach {p q r s : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 63 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (small : p ≤ 1000000) (smallS : s ≤ 22000000) (t : ℕ) (ht : t ≤ 180000000*p*q*r*s) (dv : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
    Reaches (B*p*q*r*s).divisors t := by
  have bp : 0 < B := by decide
  have pos := pp.pos
  have poq := pq.pos
  have por := pr.pos
  have pos' := ps.pos
  by_cases low : t ≤ 180000000
  · exact (base_interval t low (.inr dv)).mono (Nat.divisors_subset_of_dvd (by positivity)
      (by simp only [mul_assoc]; exact dvd_mul_right _ _))
  have np := coprime_B pp hp
  have nq := extend pq pp hpq (coprime_B pq (by omega))
  have nr := extend pr pq hqr (extend pr pp (by omega) (coprime_B pr (by omega)))
  have ns := extend ps pr hrs (extend ps pq (by omega) (extend ps pp
    (by omega) (coprime_B ps (by omega))))
  have a : Covers B.divisors 23 180000000 := fun u l h => base_interval u h (.inl l)
  have b := dilate bp pp np (by omega) a
  have c := dilate (by positivity) pq nq (by omega) b
  have lq := Nat.le_mul_of_pos_right (180000000*p) poq
  have d := dilate (by positivity) pr nr (by omega) c
  have lr := Nat.le_mul_of_pos_right (180000000*p*q) por
  exact dilate (by positivity) ps ns (by omega) d t (by omega) ht

private def Heavy (n : ℕ) : Prop := ∃ k e : ℕ, k.Prime ∧ 0 < e ∧ 1369 ≤ k^e ∧ k^e ∣ n

private lemma bound_by_power {n t m p q r s k e : ℕ} (pos : 0 < n)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (eq : σ 1 n = 2*n+t)
    (eqm : n = B*p*q*r*s*m) (pk : k.Prime) (ep : 0 < e) (dvd : k^e ∣ n)
    (cost : 2*B*m ≤ 180000000*k^e) : t ≤ 180000000*p*q*r*s := by
  have lt := excess_bound pos pk ep dvd prim
  rw [eq] at lt
  have h : t ≤ 2*(n/k^e) := by clear * - lt; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pk.pos e)
  calc
    t*k^e ≤ (2*(n/k^e))*k^e := Nat.mul_le_mul_right _ h
    _ = 2*B*m*(p*q*r*s) := by rw [mul_assoc,Nat.div_mul_cancel dvd,eqm]; ring
    _ ≤ 180000000*k^e*(p*q*r*s) := Nat.mul_le_mul_right _ cost
    _ = 180000000*p*q*r*s*k^e := by ring

private def Limited (n h : ℕ) := Heavy n ∨ n ≤ h

private lemma Limited.mul {n m a b : ℕ} (u : Limited n a) (v : Limited m b) :
    Limited (n*m) (a*b) := by
  rcases u with ⟨k,e,hk,he,large,d⟩|hn
  · exact .inl ⟨k,e,hk,he,large,dvd_mul_of_dvd_left d _⟩
  rcases v with ⟨k,e,hk,he,large,d⟩|hm
  · exact .inl ⟨k,e,hk,he,large,dvd_mul_of_dvd_right d _⟩
  exact .inr (Nat.mul_le_mul hn hm)

private lemma limited_power {p : ℕ} (pp : p.Prime) (hp : 37 ≤ p) (e : ℕ) :
    Limited (p^e) p := by
  by_cases h : 2 ≤ e
  · exact .inl ⟨p,2,pp,by decide,Nat.pow_le_pow_left hp 2,Nat.pow_dvd_pow _ h⟩
  · right
    simpa only [pow_one] using Nat.pow_le_pow_right pp.pos (show e ≤ 1 by omega)

private lemma limited_five (e : ℕ) : Limited (5^e) (5^4) := by
  by_cases h : 5 ≤ e
  · exact .inl ⟨5,5,by decide,by decide,by decide,Nat.pow_dvd_pow _ h⟩
  exact .inr (Nat.pow_le_pow_right (by decide) (by omega))

set_option maxHeartbeats 600000 in
private lemma no_weird {n p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 63 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (div : B*p*q*r*s ∣ n) (co : ∃ u, n = 81*u ∧ Nat.Coprime 6 u)
    (repeatBound : Heavy n ∨ n ≤ B*p*q*r*s*25) (lt : n < 10^21) (weird : n.Weird)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have pos : 0 < n := weird.1.pos
  have le := Nat.le_of_dvd pos div
  have bp : 0 < B := by decide
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have bot := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp)
    (hp.trans hpq.le)) ((hp.trans hpq.le).trans hqr.le)
  have smallP : p ≤ 1000000 := by
    by_contra! bad
    have u : 1000001 ≤ q := Nat.le_trans bad hpq.le
    have v := u.trans hqr.le
    have b := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B bad) u)
      v) (v.trans hrs.le)
    exact (show ¬B*1000001*1000001*1000001*1000001 < 10^21 by decide)
      (b.trans_lt (le.trans_lt lt))
  have small : s ≤ 22000000 := by
    have h := (Nat.mul_le_mul_right s bot).trans_lt (le.trans_lt lt)
    clear * - h
    unfold B at h
    omega
  obtain ⟨m,eqm⟩ := div
  have mp : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at eqm; omega
  have ms : m ≤ 200 := mass (a := 102) pp pq pr ps hp hpq hqr hrs bp coprime_B
    (by rw [sigma_base]; decide) (by decide) (by decide) eqm lt prim
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t
    unfold t
    omega
  have dv : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 := by
    by_cases hit : 41 ∣ m
    · obtain ⟨u,eu,cu⟩ := co
      have d : m ∣ u := by
        apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 81)
        rw [← eu,eqm]
        refine Nat.mul_dvd_mul ?_ (dvd_refl _)
        simp only [mul_assoc]
        exact dvd_mul_of_dvd_left (by decide : 81 ∣ B) _
      rw [special ms hit (Nat.Coprime.of_dvd_right d cu)] at eqm
      exact twice pp pq pr ps hp hpq hqr hrs eqm eq
    have v := factor_three pp pq pr ps hp hpq hqr hrs (by decide : Nat.Prime 41)
      (by decide) (by decide) (b := B/41) (by decide) (by decide) hit
    rw [← eqm,eq,add_comm] at v
    have d : 3 ∣ n := by
      rw [eqm]
      simp only [mul_assoc]
      exact dvd_mul_of_dvd_left (by decide : 3 ∣ B) _
    have z := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right d 2)).mpr v
    clear * - z
    omega
  have upper : t ≤ 180000000*p*q*r*s := by
    rcases repeatBound with ⟨k,e,pk,ep,large,dvd⟩ | bound
    · apply bound_by_power pos prim eq eqm pk ep dvd
      clear * - ms large
      unfold B
      omega
    · rw [eqm] at bound
      have lm := Nat.le_of_mul_le_mul_left bound (by positivity)
      have ls := ((hp.trans hpq.le).trans hqr.le).trans hrs.le
      have ds : s^1 ∣ n := by rw [eqm,pow_one]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      apply bound_by_power pos prim eq eqm ps (by decide) ds
      clear * - lm ls
      rw [pow_one]
      unfold B
      omega
  obtain ⟨S,hS,hs⟩ := reach pp pq pr ps hp hpq hqr hrs smallP small t upper dv
  have sub : S ⊆ n.properDivisors := by
    intro d hd
    have d₀ := (Nat.mem_divisors.mp (hS hd)).1.trans (show B*p*q*r*s ∣ n from ⟨m,eqm⟩)
    have d₁ := single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hd
    rw [hs] at d₁
    have strict : 180000000*p*q*r*s < B*p*q*r*s := by
      gcongr
      decide
    exact Nat.mem_properDivisors.mpr ⟨d₀,(d₁.trans upper).trans_lt (strict.trans_le le)⟩
  apply weird.2
  refine ⟨pos,n.properDivisors \ S,sdiff_subset,?_⟩
  have add := sum_sdiff sub (f := fun i : ℕ => i)
  rw [hs] at add
  clear * - add ab
  unfold t at add
  omega

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro xs ys h
  obtain ⟨slots,tail,len⟩ := h
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,⟨s,l⟩,rfl⟩ := List.length_eq_four.mp len
  rcases tail with ⟨hp,_,pp,_,hi,hq,_,pq,_,hj,hr,_,pr,_,hk,hs,_,ps,_,hl,_⟩
  cases slots
  rename_i h₁ slots
  cases slots
  rename_i h₂ slots
  cases slots
  rename_i h₃ slots
  cases slots
  rename_i h₄ slots
  cases slots
  rename_i h₅ slots
  cases slots
  intro _
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← h₁.2.1,← h₂.2.1,← h₃.2.1,← h₄.2.1,← h₅.2.1,
    ← h₁.2.2.2 rfl]
  refine no_weird pp pq pr ps hp (by omega) (by omega) (by omega) ?_ ?_ ?_
  · unfold B
    simp only [mul_assoc]
    exact Nat.mul_dvd_mul (dvd_refl _) (Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 h₂.2.2.1)
      (Nat.mul_dvd_mul (dvd_pow_self 37 (Nat.ne_of_gt h₃.2.2.1))
      (Nat.mul_dvd_mul (dvd_pow_self 41 (Nat.ne_of_gt h₄.2.2.1))
      (Nat.mul_dvd_mul (dvd_pow_self 61 (Nat.ne_of_gt h₅.2.2.1))
      (Nat.mul_dvd_mul (dvd_pow_self p hi.ne')
      (Nat.mul_dvd_mul (dvd_pow_self q hj.ne')
      (Nat.mul_dvd_mul (dvd_pow_self r hk.ne') (dvd_pow_self s hl.ne'))))))))
  · refine ⟨_,rfl,?_⟩
    exact ((by decide : Nat.Coprime 6 5).pow_right _).mul_right
      (((by decide : Nat.Coprime 6 37).pow_right _).mul_right
      (((by decide : Nat.Coprime 6 41).pow_right _).mul_right
      (((by decide : Nat.Coprime 6 61).pow_right _).mul_right
      (((coprime_six pp (by omega)).pow_right _).mul_right
      (((coprime_six pq (by omega)).pow_right _).mul_right
      (((coprime_six pr (by omega)).pow_right _).mul_right
      ((coprime_six ps (by omega)).pow_right _)))))))
  have h : Limited (3^4) (3^4) := Or.inr le_rfl
  rw [show B*p*q*r*s*25 = 3^4*(5^4*(37*(41*(61*(p*(q*(r*s))))))) by unfold B; ring]
  exact h.mul ((limited_five _).mul
    ((limited_power (by decide : Nat.Prime 37) (by decide) _).mul
    ((limited_power (by decide : Nat.Prime 41) (by decide) _).mul
    ((limited_power (by decide : Nat.Prime 61) (by decide) _).mul
    ((limited_power pp (by omega) _).mul ((limited_power pq (by omega) _).mul
    ((limited_power pr (by omega) _).mul (limited_power ps (by omega) _))))))))
