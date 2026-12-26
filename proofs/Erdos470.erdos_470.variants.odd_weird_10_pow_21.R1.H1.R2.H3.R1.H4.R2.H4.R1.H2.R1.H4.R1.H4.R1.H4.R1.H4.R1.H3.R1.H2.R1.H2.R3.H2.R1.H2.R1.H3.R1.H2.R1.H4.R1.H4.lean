import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1

/- AM-GM bounds extra factors of the minimal product by 320.
If 11 has exponent two then the excess is divisible by 7. Otherwise
only multipliers 11, 121 and 209 remain. Congruences and the least
prime exclude the small gaps, with extra checks for factors 3,13,23.
An extra copy of a large prime gives a square divisor and the required
upper bound on the excess for our divisor subset-sum construction.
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

private def seed : List ℕ :=
  [1,3,7,9,11,19,21,27,33,57,
   63,73,77,99,121,133,171,189,209,219,
   231]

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

private def B : ℕ := 27*7*121*19*73

private def more : List ℕ :=
  [297,363,399,511,513,627,657,693,803,
   847,1089,1197,1387,1463,1533,1881,1971,2079,
   2299,2409,2541,3267,3591,4161,4389,4599,5621,
   5643,6897,7227,7623,8833,9709,12483,13167,13797,
   15257,16093,16863,20691,21681,22869,26499,29127,37449,
   39501,45771,48279,50589,61831,62073,79497,87381,106799,
   137313,144837,151767,167827,185493,238491,262143,320397,411939,
   434511,503481,556479,961191,1174789,1510443,1669437,2883573,3524367,
   4531329,10573101]

set_option maxRecDepth 5000 in
private lemma base_interval (t : ℕ) (ht : t ≤ 26000000)
    (low : 7 ≤ t ∨ t = 0 ∨ t = 4) : Reaches B.divisors t := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have dvd : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
  have long : 26000000 ≤ chain 7 1000 more := by decide +kernel
  have cert : ∀ u ∈ List.range 1001, 7 ≤ u ∨ u = 0 ∨ u = 4 →
      (mask seed).testBit u = true := by decide +kernel
  have sub : (more ++ seed).toFinset ⊆ B.divisors := by
    exact fun d h => Nat.mem_divisors.mpr ⟨dvd d (List.mem_toFinset.mp h),by decide⟩
  have hseed (u : ℕ) (hu : u ≤ 1000) (hl : 7 ≤ u ∨ u = 0 ∨ u = 4) :
      Reaches seed.toFinset u :=
    mask_sound _ (List.nodup_append.mp hd).2.1 u (cert u (List.mem_range.mpr (by omega)) hl)
  by_cases small : t ≤ 1000
  · exact (hseed t small low).mono (fun _ h => sub (List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_toFinset.mp h))))
  have h : Covers seed.toFinset 7 1000 := fun u l r => hseed u r (.inl l)
  exact (grow 7 1000 seed more hd h (by decide) t (by omega) (ht.trans long)).mono sub

-- Dilation gives disjoint blocks, since the new prime does not divide the old product.
private lemma dilate {b p H : ℕ} (bp : 0 < b) (pp : p.Prime) (np : ¬ p ∣ b)
    (room : 7*p + 7 ≤ H) (cov : Covers b.divisors 7 H) :
    Covers (b*p).divisors 7 (H*p) := by
  intro t low high
  have pos := pp.pos
  have sb : b.divisors ⊆ (b*p).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_pos bp pos).ne' (dvd_mul_right _ _)
  by_cases h : t ≤ H
  · exact (cov t low h).mono sb
  let j := (t-7)/p
  have jlo : 7 ≤ j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have jhi : j ≤ H := by
    apply le_of_mul_le_mul_right _ pos
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le t 7).trans high)
  let i := 7 + (t-7)%p
  have ihi : i ≤ H := by
    have := Nat.mod_lt (t-7) pos
    unfold i
    omega
  have eq : i + p*j = t := by
    have := Nat.div_add_mod (t-7) p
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

private lemma sigma_base : σ 1 B = 62988800 := by
  rw [show B = 3^3*7*11^2*19^1*73^1 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^2*19^1) (73^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^2) (19^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7) (11^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3) 7),
    sigma_prime (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 19),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 73)]
  norm_num [sum_range_succ]

private lemma sigma_11 : σ 1 (B*11) = 693350400 := by
  rw [show B*11 = 3^3*7*11^3*19^1*73^1 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^3*19^1) (73^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^3) (19^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7) (11^3)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3) 7),
    sigma_prime (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 19),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 73)]
  norm_num [sum_range_succ]

private lemma sigma_121 : σ 1 (B*121) = 7627328000 := by
  rw [show B*121 = 3^3*7*11^4*19^1*73^1 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^4*19^1) (73^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^4) (19^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7) (11^4)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3) 7),
    sigma_prime (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 19),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 73)]
  norm_num [sum_range_succ]

private lemma sigma_209 : σ 1 (B*209) = 13208325120 := by
  rw [show B*209 = 3^3*7*11^3*19^2*73^1 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^3*19^2) (73^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^3) (19^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7) (11^3)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3) 7),
    sigma_prime (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 19),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 73)]
  norm_num [sum_range_succ]

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 231 ≤ p) : ¬p ∣ B := by
  unfold B
  simp only [hp.dvd_mul]
  rintro ((((h|h)|h)|h)|h) <;> have := Nat.le_of_dvd (by decide) h <;> omega

private lemma extend {p q b : ℕ} (pp : p.Prime) (qq : q.Prime) (q_lt : q < p)
    (n : ¬ p ∣ b) : ¬ p ∣ b*q := by
  rw [pp.dvd_mul]
  exact not_or.mpr ⟨n,fun d => q_lt.not_ge (Nat.le_of_dvd qq.pos d)⟩

private lemma proper {m n : ℕ} (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (d : m ∣ n) (h : m < n) : σ 1 m < 2*m := by
  have v := prim _ (Nat.mem_properDivisors.mpr ⟨d,h⟩)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,two_mul]
  exact Nat.add_lt_add_right v _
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
    (ps : s.Prime) (hp : 231 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 231 ≤ x → ¬x ∣ C)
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

private lemma reach {p q r s : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 231 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (small : s ≤ 2600000) (t : ℕ) (ht : t ≤ 26000000*p*q*r*s) (dv : 7 ≤ t ∨ t = 0 ∨ t = 4) :
    Reaches (B*p*q*r*s).divisors t := by
  have bp : 0 < B := by decide
  have pos := pp.pos
  have poq := pq.pos
  have por := pr.pos
  have pos' := ps.pos
  by_cases low : t ≤ 26000000
  · exact (base_interval t low dv).mono (Nat.divisors_subset_of_dvd (by positivity)
      (by simp only [mul_assoc]; exact dvd_mul_right _ _))
  have np := coprime_B pp hp
  have nq := extend pq pp hpq (coprime_B pq (by omega))
  have nr := extend pr pq hqr (extend pr pp (by omega) (coprime_B pr (by omega)))
  have ns := extend ps pr hrs (extend ps pq (by omega) (extend ps pp
    (by omega) (coprime_B ps (by omega))))
  have a : Covers B.divisors 7 26000000 := fun u l h => base_interval u h (.inl l)
  have b := dilate bp pp np (by omega) a
  have c := dilate (by positivity) pq nq (by omega) b
  have lq := Nat.le_mul_of_pos_right (26000000*p) poq
  have d := dilate (by positivity) pr nr (by omega) c
  have lr := Nat.le_mul_of_pos_right (26000000*p*q) por
  exact dilate (by positivity) ps ns (by omega) d t (by omega) ht

private lemma bound_by_power {n t m p q r s k e : ℕ} (pos : 0 < n)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (eq : σ 1 n = 2*n+t)
    (eqm : n = B*p*q*r*s*m) (pk : k.Prime) (ep : 0 < e) (dvd : k^e ∣ n)
    (cost : 2*B*m ≤ 26000000*k^e) : t ≤ 26000000*p*q*r*s := by
  have lt := excess_bound pos pk ep dvd prim
  rw [eq] at lt
  have h : t ≤ 2*(n/k^e) := by clear * - lt; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pk.pos e)
  calc
    t*k^e ≤ (2*(n/k^e))*k^e := Nat.mul_le_mul_right _ h
    _ = 2*B*m*(p*q*r*s) := by rw [mul_assoc,Nat.div_mul_cancel dvd,eqm]; ring
    _ ≤ 26000000*k^e*(p*q*r*s) := Nat.mul_le_mul_right _ cost
    _ = 26000000*p*q*r*s*k^e := by ring

-- Trial division below 80 recognized by one gcd.
private def trial : ℕ := 3217644767340672907899084554130

private lemma hits {p : ℕ} (hp : p.Prime) {xs : List ℕ} (d : p ∣ xs.prod) :
    ∃ x ∈ xs, p ∣ x := by
  induction xs with
  | nil => exact False.elim (hp.not_dvd_one d)
  | cons a xs ih =>
    rw [List.prod_cons,hp.dvd_mul] at d
    rcases d with h|h
    · exact ⟨a,.head _,h⟩
    obtain ⟨x,hx,dx⟩ := ih h
    exact ⟨x,.tail _ hx,dx⟩

private lemma no_small {p : ℕ} (pp : p.Prime) (hp : 231 ≤ p) : p.gcd trial = 1 := by
  have h : ∀ x ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79],
      ¬ p ∣ x := by
    intro x hx h
    have s : ∀ y ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79],
        0 < (y : ℕ) ∧ y < 231 := by decide
    have := Nat.le_of_dvd (s x hx).1 h
    have := (s x hx).2
    omega
  apply pp.coprime_iff_not_dvd.mpr
  rw [show trial = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79].prod by decide]
  intro d
  obtain ⟨x,hx,dx⟩ := hits pp d
  exact h x hx dx

private def ps : List ℕ :=
  [233,239,241,251,257,263,269,271,277,281,283,293,
   307,311,313,317,331,337,347,349,353,359,367,373,
   379,383,389,397,401,409,419,421,431,433,439,443,
   449,457,461,463,467,479,487,491,499,503,509,521,
   523,541,547,557,563,569,571,577,587,593,599,601,
   607,613,617,619,631,641,643,647,653,659,661,673,
   677,683,691,701,709,719,727,733,739,743,751,757,
   761,769,773,787,797,809,811,821,823,827,829,839,
   853,857,859,863,877,881,883,887,907,911,919,929,
   937,941,947,953,967,971,977,983,991,997,1009,1013,
   1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,
   1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,
   1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,
   1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327]

private def filt : ℕ := 1768038549574331837243225719799031454341910435357035040165123969126057174365396914192432686896784076122015340453491186119699632900831237256456344167003926019730807244657913761372119677907148590613063359065778414253670282142897380009536986794947670882798554384725480379574686279709683853957242915093626507104733864167538541501469553782594777054877866029805758784586548585509859129047578586636339280480918780412329712265395290688229428250281394147001908046684412676611976651067

private def Checked (M v A w k : ℕ) : Prop :=
  ∀ j ∈ List.range k, 231 ≤ Nat.gcd (M*j+v) filt →
    Nat.gcd (M*j+v) 897 = 1 → ∀ x ∈ ps, x ∣ M*j+v → ¬ x+1 ∣ 2*(A*j+w)

private instance (M v A w k : ℕ) : Decidable (Checked M v A w k) := by
  unfold Checked; infer_instance

set_option maxRecDepth 4500 in
private lemma reject {p i M v A w k : ℕ} (pp : p.Prime) (hp : 231 ≤ p) (mp : p ≤ 1330)
    (cert : Checked M v A w k) (hi : i < k) (dp : p ∣ M*i+v)
    (cop : Nat.gcd (M*i+v) 897 = 1) (dw : p+1 ∣ 2*(A*i+w)) : False := by
  have cover : ∀ x ∈ List.range 1331, 231 ≤ x → Nat.gcd x trial = 1 → x ∈ ps ∧ x ∣ filt := by
    decide +kernel
  obtain ⟨ip,d⟩ := cover p (List.mem_range.mpr (by omega)) hp (no_small pp (by omega))
  have h := Nat.dvd_gcd dp d
  have vpos : 0 < filt := by decide
  exact cert i (List.mem_range.mpr hi)
    (hp.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ vpos) h)) cop p ip dp dw

private lemma obstruction {p q r s A M v w k C e : ℕ} (pp : p.Prime) (hp : 231 ≤ p)
    (cop : Nat.gcd (p*q*r*s) 897 = 1)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (lt : C*(p*q*r*s) < 10^21)
    (eq : A*(p*q*r*s)+e = M*w) (dh : p+1 ∣ 2*w)
    (cm : Nat.gcd M A = 1) (mp : 0 < M) (vr : v < M)
    (cap : 10^21 ≤ C*(1330*1330*1330*1330)) (limit : 10^21 ≤ C*(M*k))
    {b : ℕ} (cong : A*v+e=M*b) (cert : Checked M v A b k) : False := by
  have ub : p ≤ 1330 := by
    by_contra! f
    have u := Nat.mul_le_mul_left C (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul f.le (f.le.trans hpq.le))
        (f.le.trans (hpq.le.trans hqr.le))) (f.le.trans (hpq.le.trans (hqr.le.trans hrs.le))))
    exact cap.not_gt (u.trans_lt lt)
  let P := p*q*r*s
  have d : A*P+e ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ⟨w,eq⟩
  have g : A*v+e ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ⟨b,cong⟩
  have j : P%M = v%M := Nat.ModEq.cancel_left_of_coprime cm
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl e) (d.trans g.symm))
  rw [Nat.mod_eq_of_lt vr] at j
  have h := Nat.mod_add_div P M
  rw [j,add_comm] at h
  have hi : P/M < k := by
    by_contra! l
    have low := (Nat.mul_le_mul_left M l).trans (Nat.mul_div_le P M)
    exact limit.not_gt ((Nat.mul_le_mul_left C low).trans_lt lt)
  have hw : w = A*(P/M)+b := by
    apply Nat.eq_of_mul_eq_mul_left mp
    rw [← eq]
    change A*P+e = _
    calc
      A*P+e = A*(M*(P/M)+v)+e := by rw [h]
      _ = M*(A*(P/M))+(A*v+e) := by ring
      _ = M*(A*(P/M)+b) := by rw [cong]; ring
  apply reject pp hp ub cert hi
  · rw [h]; unfold P; rw [mul_assoc,mul_assoc]; exact dvd_mul_right _ _
  · rw [h]; exact cop
  · rw [← hw]; exact dh

set_option maxRecDepth 4800 in
private lemma case0 : Checked 1848934400 161217009 116304111 10141085 1551 := by decide +kernel

set_option maxRecDepth 4800 in
private lemma case1 : Checked 61018624000 12137656273 3838035663 763451461 5 := by decide +kernel

set_option maxRecDepth 4800 in
private lemma case2 : Checked 61018624000 36412968819 3838035663 2290354383 5 := by decide +kernel

private lemma avoid {p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 231 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    Nat.gcd (p*q*r*s) 897 = 1 := by
  have h {x : ℕ} (px : x.Prime) (l : 231 ≤ x) : x.Coprime 897 := by
    apply px.coprime_iff_not_dvd.mpr
    rw [show 897 = 3*13*23 by rfl]
    simp only [px.dvd_mul]
    rintro ((d|d)|d) <;> have := Nat.le_of_dvd (by decide) d <;> omega
  exact (((h pp hp).mul_left (h pq (by omega))).mul_left (h pr (by omega))).mul_left
    (h ps (by omega))

private lemma plus_two {p : ℕ} (pp : p.Prime) (hp : 231 ≤ p) : ∃ a, p+1 = 2*a := by
  obtain ⟨k,h⟩ := pp.odd_of_ne_two (by omega)
  exact ⟨k+1,by omega⟩

private lemma eleven {p q r s t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 231 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (eq : 693350400*((p+1)*(q+1)*(r+1)*(s+1)) = 2*348912333*(p*q*r*s)+t)
    (lt : 348912333*(p*q*r*s) < 10^21) : 7 ≤ t ∨ t = 0 ∨ t = 4 := by
  by_contra! bad
  have l : 6 ∣ 693350400*((p+1)*(q+1)*(r+1)*(s+1)) :=
    dvd_mul_of_dvd_left (by decide) _
  rw [eq] at l
  have f : 6 ∣ t := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (by decide : 6 ∣ 2*348912333)
    (p*q*r*s))).mpr l
  have cases : t = 6 := by clear * - f bad; omega
  clear l bad f
  obtain ⟨a,ha⟩ := plus_two pp hp
  obtain ⟨b,hb⟩ := plus_two pq (by omega)
  obtain ⟨c,hc⟩ := plus_two pr (by omega)
  obtain ⟨d,hd⟩ := plus_two ps (by omega)
  rw [ha,hb,hc,hd,show 2*a*(2*b)*(2*c)*(2*d) = 16*(a*b*c*d) by ring] at eq
  have dh : p+1 ∣ 2*(a*b*c*d) := by rw [ha]; exact ⟨b*c*d,by ring⟩
  have norm : 116304111*(p*q*r*s)+1 = 1848934400*(a*b*c*d) := by
    rw [cases] at eq; linarith only [eq]
  exact obstruction pp hp (avoid pp pq pr ps hp hpq hqr hrs) hpq hqr hrs lt norm dh (by decide) (by decide)
    (v := 161217009) (k := 1551) (b := 10141085) (by decide) (by decide) (by decide) (by decide) case0

private lemma square {p q r s t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 231 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (eq : 7627328000*((p+1)*(q+1)*(r+1)*(s+1)) = 2*3838035663*(p*q*r*s)+t)
    (lt : 3838035663*(p*q*r*s) < 10^21) : 7 ≤ t ∨ t = 0 ∨ t = 4 := by
  by_contra! bad
  have l : 2 ∣ 7627328000*((p+1)*(q+1)*(r+1)*(s+1)) :=
    dvd_mul_of_dvd_left (by decide) _
  rw [eq] at l
  have f : 2 ∣ t := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (by decide : 2 ∣ 2*3838035663)
    (p*q*r*s))).mpr l
  have cases : t = 2 ∨ t = 6 := by clear * - f bad; omega
  clear l bad f
  obtain ⟨a,ha⟩ := plus_two pp hp
  obtain ⟨b,hb⟩ := plus_two pq (by omega)
  obtain ⟨c,hc⟩ := plus_two pr (by omega)
  obtain ⟨d,hd⟩ := plus_two ps (by omega)
  rw [ha,hb,hc,hd,show 2*a*(2*b)*(2*c)*(2*d) = 16*(a*b*c*d) by ring] at eq
  have dh : p+1 ∣ 2*(a*b*c*d) := by rw [ha]; exact ⟨b*c*d,by ring⟩
  rcases cases with te|te
  · have norm : 3838035663*(p*q*r*s)+1 = 61018624000*(a*b*c*d) := by
      rw [te] at eq; linarith only [eq]
    exact obstruction pp hp (avoid pp pq pr ps hp hpq hqr hrs) hpq hqr hrs lt norm dh (by decide) (by decide)
      (v := 12137656273) (k := 5) (b := 763451461) (by decide) (by decide) (by decide) (by decide) case1
  · have norm : 3838035663*(p*q*r*s)+3 = 61018624000*(a*b*c*d) := by
      rw [te] at eq; linarith only [eq]
    exact obstruction pp hp (avoid pp pq pr ps hp hpq hqr hrs) hpq hqr hrs lt norm dh (by decide) (by decide)
      (v := 36412968819) (k := 5) (b := 2290354383) (by decide) (by decide) (by decide) (by decide) case2

private def Tail (P m : ℕ) := m = 1 ∨ ∃ k, Nat.Prime k ∧ 231 ≤ k ∧ k ∣ P ∧ k ∣ m

private lemma Tail.mul {a b p q : ℕ} (u : Tail p a) (v : Tail q b) : Tail (p*q) (a*b) := by
  rcases u with rfl|⟨k,pk,l,d,e⟩
  · rcases v with rfl|⟨k,pk,l,d,e⟩
    · exact .inl rfl
    · exact .inr ⟨k,pk,l,dvd_mul_of_dvd_right d _,dvd_mul_of_dvd_right e _⟩
  exact .inr ⟨k,pk,l,dvd_mul_of_dvd_left d _,dvd_mul_of_dvd_left e _⟩

private lemma extra {p i : ℕ} (pp : p.Prime) (hp : 231 ≤ p) (hi : 0 < i) :
    ∃ a, p^i = p*a ∧ Tail p a := by
  cases i with
  | zero => omega
  | succ i =>
    refine ⟨p^i,pow_succ' _ _,?_⟩
    cases i with
    | zero => exact .inl rfl
    | succ i => exact .inr ⟨p,pp,hp,dvd_refl _,dvd_pow_self _ (Nat.succ_ne_zero _)⟩

private lemma shapes {c d e : ℕ} :
    let m := 11^c*19^d*73^e
    m = 1 ∨ m = 11 ∨ m = 19 ∨ m = 73 ∨ m = 121 ∨ m = 209 ∨ 321 ≤ m := by
  dsimp only
  by_cases a : 3 ≤ c
  · have l := (show 321 ≤ 11^3 by decide).trans (Nat.pow_le_pow_right (by decide) a)
    have t := (l.trans (Nat.le_mul_of_pos_right _ (show 0 < 19^d by positivity))).trans
      (Nat.le_mul_of_pos_right _ (show 0 < 73^e by positivity))
    exact .inr (.inr (.inr (.inr (.inr (.inr t)))))
  by_cases b : 2 ≤ d
  · have l := (show 321 ≤ 19^2 by decide).trans (Nat.pow_le_pow_right (by decide) b)
    have t := (l.trans (Nat.le_mul_of_pos_left _ (show 0 < 11^c by positivity))).trans
      (Nat.le_mul_of_pos_right _ (show 0 < 73^e by positivity))
    exact .inr (.inr (.inr (.inr (.inr (.inr t)))))
  by_cases f : 2 ≤ e
  · have l := (show 321 ≤ 73^2 by decide).trans (Nat.pow_le_pow_right (by decide) f)
    have t := l.trans (Nat.le_mul_of_pos_left _ (show 0 < 11^c*19^d by positivity))
    exact .inr (.inr (.inr (.inr (.inr (.inr t)))))
  interval_cases c <;> interval_cases d <;> interval_cases e <;> decide

private lemma multiplier {p q r s a b f i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime) (hp : 231 ≤ p) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) (ha : 2 ≤ a) (hb : 1 ≤ b) (hf : 1 ≤ f) (hi : 0 < i)
    (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) : ∃ m,
    3^3*(7^1*(11^a*(19^b*(73^f*(p^i*(q^j*(r^k*s^l))))))) = B*p*q*r*s*m ∧
    (m = 1 ∨ m = 11 ∨ m = 19 ∨ m = 73 ∨ m = 121 ∨ m = 209 ∨ 321 ≤ m ∨
      ∃ x, Nat.Prime x ∧ 231 ≤ x ∧ x ∣ p*q*r*s ∧ x ∣ m) := by
  obtain ⟨u,eu,hu⟩ := extra pp (by omega) hi
  obtain ⟨v,ev,hv⟩ := extra pq (by omega) hj
  obtain ⟨w,ew,hw⟩ := extra pr (by omega) hk
  obtain ⟨z,ez,hz⟩ := extra ps (by omega) hl
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hf
  refine ⟨11^c*19^d*73^e*(u*v*w*z),?_,?_⟩
  · rw [eu,ev,ew,ez,pow_add (11 : ℕ) 2 c,pow_add (19 : ℕ) 1 d,pow_add (73 : ℕ) 1 e]
    unfold B
    ring
  have t := ((hu.mul hv).mul hw).mul hz
  rcases t with h|⟨x,px,l,dv,dw⟩
  · rw [h,mul_one]
    have h' := shapes (c := c) (d := d) (e := e)
    dsimp only at h'
    exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
      (Or.imp_right Or.inl))))) h'
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr
    ⟨x,px,l,dv,dvd_mul_of_dvd_right dw _⟩))))))

private lemma large {P m : ℕ} (mp : 0 < m) (ms : m ≤ 320)
    (v : ∃ k, Nat.Prime k ∧ 231 ≤ k ∧ k ∣ P ∧ k ∣ m) :
    m.Prime ∧ 231 ≤ m ∧ m ∣ P := by
  obtain ⟨k,pk,l,d,e⟩ := v
  have h : m = k := by
    obtain ⟨a,ha⟩ := e
    by_cases t : 2 ≤ a
    · have := Nat.mul_le_mul l t; omega
    have : a = 1 := by
      have s : a ≠ 0 := by intro aa; rw [aa,mul_zero] at ha; omega
      omega
    simpa only [this,mul_one] using ha
  exact h.symm ▸ ⟨pk,l,d⟩

private lemma regular {p q r s m t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 231 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hm : ¬ 11 ∣ m) (eq : σ 1 (B*m*p*q*r*s) = 2*(B*m*p*q*r*s)+t) :
    7 ≤ t ∨ t = 0 ∨ t = 4 := by
  have avoid {x : ℕ} (px : x.Prime) (l : 231 ≤ x) : Nat.Coprime 11 x :=
    (px.coprime_iff_not_dvd.mpr (fun d => l.not_gt ((Nat.le_of_dvd (by decide) d).trans_lt
      (by decide : 11 < 231)))).symm
  have h₀ : Nat.Coprime 11 (262143*m) := (by decide : Nat.Coprime 11 262143).mul_right
    ((show Nat.Prime 11 by decide).coprime_iff_not_dvd.mpr hm)
  have h : Nat.Coprime 121 (262143*m*p*q*r*s) :=
    ((((h₀.mul_right (avoid pp hp)).mul_right (avoid pq (by omega))).mul_right
      (avoid pr (by omega))).mul_right (avoid ps (by omega))).pow_left 2
  have e : B*m*p*q*r*s = 121*(262143*m*p*q*r*s) := by unfold B; ring
  have v : 7 ∣ σ 1 (B*m*p*q*r*s) := by
    rw [e,isMultiplicative_sigma.map_mul_of_coprime h]
    apply dvd_mul_of_dvd_left
    rw [show 121 = 11^2 by rfl,sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
    norm_num [sum_range_succ]
  rw [eq] at v
  have d : 7 ∣ 2*(B*m*p*q*r*s) := by
    apply dvd_mul_of_dvd_right
    simp only [mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
  have u := (Nat.dvd_add_iff_right d).mpr v
  clear * - u; omega

private lemma exceptional {p q r s m t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 231 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hm : m = 11 ∨ m = 121 ∨ m = 209)
    (eq : σ 1 (B*m*p*q*r*s) = 2*(B*m*p*q*r*s)+t) (lt : B*m*p*q*r*s < 10^21) :
    7 ≤ t ∨ t = 0 ∨ t = 4 := by
  have cp {x : ℕ} (px : x.Prime) (hx : 231 ≤ x) : ¬x ∣ B*m := by
    rw [px.dvd_mul]
    refine not_or.mpr ⟨coprime_B px hx,fun d => ?_⟩
    have := Nat.le_of_dvd (by omega : 0 < m) d
    omega
  have c₁ := (pp.coprime_iff_not_dvd.mpr (cp pp hp)).symm
  have c₂ := (pq.coprime_iff_not_dvd.mpr (extend pq pp hpq (cp pq (by omega)))).symm
  have c₃ := (pr.coprime_iff_not_dvd.mpr (extend pr pq hqr
    (extend pr pp (by omega) (cp pr (by omega))))).symm
  have c₄ := (ps.coprime_iff_not_dvd.mpr (extend ps pr hrs (extend ps pq (by omega)
    (extend ps pp (by omega) (cp ps (by omega)))))).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime c₄,sigma_prime ps,
    isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime pr,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pq,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp] at eq
  rcases hm with rfl|rfl|rfl
  · rw [sigma_11] at eq
    have ex : B*11*p*q*r*s = 348912333*(p*q*r*s) := by unfold B; ring
    rw [ex] at eq lt
    exact eleven pp pq pr ps hp hpq hqr hrs (by linarith only [eq]) lt
  · rw [sigma_121] at eq
    have ex : B*121*p*q*r*s = 3838035663*(p*q*r*s) := by unfold B; ring
    rw [ex] at eq lt
    exact square pp pq pr ps hp hpq hqr hrs (by linarith only [eq]) lt
  · rw [sigma_209] at eq
    have h : 9 ∣ 13208325120*(p+1)*(q+1)*(r+1)*(s+1) := by
      simp only [mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    rw [eq] at h
    have d : 9 ∣ 2*(B*209*p*q*r*s) := by
      apply dvd_mul_of_dvd_right
      simp only [mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    have v := (Nat.dvd_add_iff_right d).mpr h
    clear * - v; omega

private def Choice (m P : ℕ) := (m = 1 ∨ m = 19 ∨ m = 73) ∨
  (m = 11 ∨ m = 121 ∨ m = 209) ∨ (m.Prime ∧ 231 ≤ m ∧ m ∣ P)

private lemma choose {P m : ℕ} (mp : 0 < m) (ms : m ≤ 320)
    (shape : m = 1 ∨ m = 11 ∨ m = 19 ∨ m = 73 ∨ m = 121 ∨ m = 209 ∨ 321 ≤ m ∨
      ∃ x, Nat.Prime x ∧ 231 ≤ x ∧ x ∣ P ∧ x ∣ m) : Choice m P := by
  rcases shape with h|h|h|h|h|h|h|h
  · exact .inl (.inl h)
  · exact .inr (.inl (.inl h))
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr h))
  · exact .inr (.inl (.inr (.inl h)))
  · exact .inr (.inl (.inr (.inr h)))
  · omega
  · exact .inr (.inr (large mp ms h))

private lemma cost {m p q r s n t : ℕ} (ps : s.Prime) (ls : 231 ≤ s) (pos : 0 < n)
    (eq : σ 1 n = 2*n+t) (eqm : n = B*p*q*r*s*m) (ms : m ≤ 320)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (hm : Choice m (p*q*r*s)) :
    t ≤ 26000000*p*q*r*s := by
  rcases hm with h|h|⟨pm,lm,dm⟩
  · have ds : s^1 ∣ n := by
      rw [pow_one,eqm]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact bound_by_power pos prim eq eqm ps (by decide) ds
      (by clear * - h ls; unfold B; rw [pow_one]; omega)
  · have d : 11^3 ∣ n := by
      rw [eqm,show B*p*q*r*s*m = B*m*(p*q*r*s) by ring]
      apply dvd_mul_of_dvd_left
      rcases h with rfl|rfl|rfl <;> decide
    exact bound_by_power pos prim eq eqm (by decide : Nat.Prime 11) (by decide) d
      (by clear * - ms; unfold B; omega)
  · have d : m^2 ∣ n := by
      rw [eqm,show B*p*q*r*s*m = B*((p*q*r*s)*m) by ring,pow_two]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul dm (dvd_refl _)) _
    exact bound_by_power pos prim eq eqm pm (by decide) d
      (by have h := Nat.pow_le_pow_left lm 2; clear * - ms h; unfold B; omega)

private lemma no_weird {n p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 231 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (decomp : ∃ m, n = B*p*q*r*s*m ∧ (m = 1 ∨ m = 11 ∨ m = 19 ∨ m = 73 ∨ m = 121 ∨ m = 209 ∨ 321 ≤ m ∨
      ∃ x, Nat.Prime x ∧ 231 ≤ x ∧ x ∣ p*q*r*s ∧ x ∣ m))
    (lt : n < 10^21) (weird : n.Weird)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have pos : 0 < n := weird.1.pos
  obtain ⟨m,eqm,shape⟩ := decomp
  have div : B*p*q*r*s ∣ n := ⟨m,eqm⟩
  have le := Nat.le_of_dvd pos div
  have bp : 0 < B := by decide
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have bot := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp)
    (hp.trans hpq.le)) ((hp.trans hpq.le).trans hqr.le)
  have small : s ≤ 2600000 := by
    have h := (Nat.mul_le_mul_right s bot).trans_lt (le.trans_lt lt)
    clear * - h
    unfold B at h
    omega
  have mp : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at eqm; omega
  have ms : m ≤ 320 := mass (a := 140) pp pq pr ps hp hpq hqr hrs bp coprime_B
    (by rw [sigma_base]; decide) (by decide) (by decide) eqm lt prim
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t
    unfold t
    omega
  have hm := choose mp ms shape
  have dv : 7 ≤ t ∨ t = 0 ∨ t = 4 := by
    have ex : n = B*m*p*q*r*s := by rw [eqm]; ring
    rw [ex] at eq lt
    rcases hm with h|h|⟨pm,lm,_⟩
    · exact regular pp pq pr ps hp hpq hqr hrs (by clear * - h; omega) eq
    · exact exceptional pp pq pr ps hp hpq hqr hrs h eq lt
    · have nd : ¬11 ∣ m := fun d => (pm.eq_one_or_self_of_dvd 11 d).elim (by decide)
        (by clear * - lm; omega)
      exact regular pp pq pr ps hp hpq hqr hrs nd eq
  have ds : s^1 ∣ n := by
    rw [pow_one,eqm]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have strict : t < n := by
    have v := excess_bound pos ps (by decide : 0 < 1) ds prim
    rw [eq,pow_one] at v
    have low := Nat.mul_le_mul_left (n/s) (show 3 ≤ s by clear * - hp hpq hqr hrs; omega)
    have g : n/s*s ≤ n := Nat.div_mul_le_self n s
    clear * - v low g pos
    omega
  have up := cost ps (((hp.trans hpq.le).trans hqr.le).trans hrs.le) pos eq eqm ms prim hm
  have reached := (reach pp pq pr ps hp hpq hqr hrs small t up dv).mono
    (Nat.divisors_subset_of_dvd (show n ≠ 0 from pos.ne') ⟨m,eqm⟩)
  obtain ⟨S,hS,hs⟩ := reached
  have sub : S ⊆ n.properDivisors := by
    intro d hd
    have d₀ := (Nat.mem_divisors.mp (hS hd)).1
    have d₁ := single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hd
    rw [hs] at d₁
    exact Nat.mem_properDivisors.mpr ⟨d₀,d₁.trans_lt strict⟩
  apply weird.2
  refine ⟨pos,n.properDivisors \ S,sdiff_subset,?_⟩
  have add := sum_sdiff sub (f := fun i : ℕ => i)
  rw [hs] at add
  clear * - add ab
  unfold t at add
  omega

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
    ← h₁.2.2.2 rfl,← h₂.2.2.2 rfl]
  exact no_weird pp pq pr ps hp (by omega) (by omega) (by omega)
    (multiplier pp pq pr ps hp (by omega) (by omega) (by omega) h₃.2.2.1 h₄.2.2.1 h₅.2.2.1 hi hj hk hl)
