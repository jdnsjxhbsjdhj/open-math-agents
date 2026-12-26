import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

/- For the 67,79 prefix, a deficient subproduct forces large tail
primes. A second bound from the three-variable AM-GM inequality
leaves five possible multipliers. The only unresolved small gap is
excess 6 for the minimal product. Its congruence class and the smallest
tail prime restrict the remaining search to eight indices per prime.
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
   63,67,77,79,99,133,171,189,201,209,
   231,237,297,399]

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

private def B : ℕ := 27*7*11*19*67*79

private def more : List ℕ :=
  [469,513,553,603,627,693,711,737,869,
   1197,1273,1407,1463,1501,1659,1809,1881,2079,
   2133,2211,2607,3591,3819,4221,4389,4503,4977,
   5159,5293,5643,6083,6633,7821,8911,10507,11457,
   12663,13167,13509,14003,14931,15477,15879,16511,18249,
   19899,23463,26733,31521,34371,37051,39501,40527,42009,
   46431,47637,49533,54747,58223,80199,94563,98021,100567,
   111153,115577,126027,139293,142911,148599,164241,174669,240597,
   283689,294063,301701,333459,346731,378081,407561,445797,524007,
   703969,882189,905103,1000377,1040193,1106237,1222683,1572021,2111907,
   2646567,2715309,3120579,3318711,3668049,6335721,7743659,9956133,11004147,
   19007163,23230977,29868399,69692931]

set_option maxRecDepth 5000 in
private lemma base_interval (t : ℕ) (ht : t ≤ 180000000)
    (low : 7 ≤ t ∨ t = 0 ∨ t = 4) : Reaches B.divisors t := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have dvd : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
  have long : 180000000 ≤ chain 7 1000 more := by decide +kernel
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

private lemma sigma_base : σ 1 B = 417792000 := by
  rw [show B = 3^3*7*11^1*19^1*67^1*79^1 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^1*19^1*67^1) (79^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^1*19^1) (67^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^1) (19^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7) (11^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3) 7),
    sigma_prime (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 19),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 67),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 79)]
  norm_num [sum_range_succ]

private lemma sigma_11 : σ 1 (B*11) = 4630528000 := by
  rw [show B*11 = 3^3*7*11^2*19^1*67^1*79^1 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^2*19^1*67^1) (79^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^2*19^1) (67^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^2) (19^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7) (11^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3) 7),
    sigma_prime (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 19),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 67),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 79)]
  norm_num [sum_range_succ]

private lemma sigma_19 : σ 1 (B*19) = 7958937600 := by
  rw [show B*19 = 3^3*7*11^1*19^2*67^1*79^1 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^1*19^2*67^1) (79^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^1*19^2) (67^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^1) (19^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7) (11^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3) 7),
    sigma_prime (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 19),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 67),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 79)]
  norm_num [sum_range_succ]

private lemma sigma_67 : σ 1 (B*67) = 27998208000 := by
  rw [show B*67 = 3^3*7*11^1*19^1*67^2*79^1 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^1*19^1*67^2) (79^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^1*19^1) (67^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^1) (19^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7) (11^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3) 7),
    sigma_prime (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 19),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 67),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 79)]
  norm_num [sum_range_succ]

private lemma sigma_79 : σ 1 (B*79) = 33010790400 := by
  rw [show B*79 = 3^3*7*11^1*19^1*67^1*79^2 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^1*19^1*67^1) (79^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^1*19^1) (67^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11^1) (19^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7) (11^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3) 7),
    sigma_prime (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 19),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 67),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 79)]
  norm_num [sum_range_succ]

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 81 ≤ p) : ¬p ∣ B := by
  unfold B
  simp only [hp.dvd_mul]
  rintro (((((h|h)|h)|h)|h)|h) <;> have := Nat.le_of_dvd (by decide) h <;> omega

private lemma extend {p q b : ℕ} (pp : p.Prime) (qq : q.Prime) (q_lt : q < p)
    (n : ¬ p ∣ b) : ¬ p ∣ b*q := by
  rw [pp.dvd_mul]
  exact not_or.mpr ⟨n,fun d => q_lt.not_ge (Nat.le_of_dvd qq.pos d)⟩

private lemma proper {m n : ℕ} (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (d : m ∣ n) (h : m < n) : σ 1 m < 2*m := by
  have v := prim _ (Nat.mem_properDivisors.mpr ⟨d,h⟩)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,two_mul]
  exact Nat.add_lt_add_right v _
private lemma lower {p q r n : ℕ} (pp : p.Prime) (hp : 81 ≤ p) (pq : q.Prime) (pr : r.Prime)
    (d : B*p*q*r ∣ n) (pos : 0 < n) (prim : ∀ x ∈ n.properDivisors, x.Deficient) :
    1143 ≤ p := by
  have dp : B*p ∣ B*p*q*r := by rw [mul_assoc (B*p)]; exact dvd_mul_right _ _
  have lt : B*p < B*p*q*r := by
    rw [mul_assoc (B*p)]
    exact lt_mul_of_one_lt_right (Nat.mul_pos (by decide) pp.pos)
      (one_lt_mul_of_lt_of_le pq.one_lt pr.one_lt.le)
  have h := proper prim (dp.trans d) (lt.trans_le (Nat.le_of_dvd pos d))
  rw [isMultiplicative_sigma.map_mul_of_coprime
    (pp.coprime_iff_not_dvd.mpr (coprime_B pp hp)).symm,sigma_prime pp,sigma_base] at h
  unfold B at h; omega

private lemma triple (x y z : ℕ) : 27*(x*y*z) ≤ (x+y+z)^3 := by
  have h₁ : 4*x*y ≤ (x+y)^2 := by
    have v : (4:ℤ)*x*y ≤ ((x:ℤ)+y)^2 := by nlinarith [sq_nonneg ((x : ℤ)-y)]
    exact_mod_cast v
  have h₂ (u : ℕ) : 27*u^2*z ≤ 4*(u+z)^3 := by
    have v : (27:ℤ)*u^2*z ≤ 4*((u:ℤ)+z)^3 := by
      have d : (0:ℤ) ≤ (u-2*(z:ℤ))^2*(4*(u:ℤ)+z) := by positivity
      linarith only [d]
    exact_mod_cast v
  linarith only [Nat.mul_le_mul_right z h₁, h₂ (x+y)]

private lemma mass {p q r n m : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hp : 81 ≤ p) (hpq : p < q) (hqr : q < r)
    (eq : n = B*p*q*r*m) (lt : n < 10^21)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : m ≤ 118 := by
  by_contra! bad
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have bp : 0 < B := by decide
  have d := proper prim (show B*p*q*r ∣ n from ⟨m,eq⟩)
    (by rw [eq]; exact lt_mul_of_one_lt_right (by positivity) (by omega))
  have c₁ := (pp.coprime_iff_not_dvd.mpr (coprime_B pp hp)).symm
  have c₂ := (pq.coprime_iff_not_dvd.mpr (extend pq pp hpq (coprime_B pq (by omega)))).symm
  have c₃ := (pr.coprime_iff_not_dvd.mpr (extend pr pq hqr
    (extend pr pp (by omega) (coprime_B pr (by omega))))).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime pr,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pq,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp,sigma_base] at d
  have low : 1142*(p*q+p*r+q*r) < p*q*r := by
    unfold B at d
    have lower : 0 ≤ p*q*r := Nat.zero_le _
    linarith only [d,lower,Nat.zero_le p,Nat.zero_le q,Nat.zero_le r]
  have v : 27*(p*q*r)^2 ≤ (p*q+p*r+q*r)^3 := by
    convert triple (p*q) (p*r) (q*r) using 1; ring
  have u : 3426^3*(p*q*r)^2 < p*q*r*(p*q*r)^2 := by
    calc
      _ = 1142^3*(27*(p*q*r)^2) := by ring
      _ ≤ 1142^3*(p*q+p*r+q*r)^3 := Nat.mul_le_mul_left _ v
      _ = (1142*(p*q+p*r+q*r))^3 := by rw [mul_pow]
      _ < (p*q*r)^3 := Nat.pow_lt_pow_left low (by decide)
      _ = _ := by ring
  have b := Nat.mul_le_mul (Nat.mul_le_mul_left B (Nat.lt_of_mul_lt_mul_right u).le) bad
  rw [eq,show B*p*q*r=B*(p*q*r) by ring] at lt
  exact (show 10^21 ≤ B*3426^3*119 by decide).not_gt (b.trans_lt lt)

private lemma reach {p q r : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (hp : 1143 ≤ p) (hpq : p < q) (hqr : q < r)
    (small : r ≤ 3661000) (t : ℕ) (ht : t ≤ 180000000*p*q*r) (dv : 7 ≤ t ∨ t = 0 ∨ t = 4) :
    Reaches (B*p*q*r).divisors t := by
  have bp : 0 < B := by decide
  have pos := pp.pos
  have poq := pq.pos
  have por := pr.pos
  by_cases low : t ≤ 180000000
  · exact (base_interval t low dv).mono (Nat.divisors_subset_of_dvd (by positivity)
      (by simp only [mul_assoc]; exact dvd_mul_right _ _))
  have np := coprime_B pp (by omega)
  have nq := extend pq pp hpq (coprime_B pq (by omega))
  have nr := extend pr pq hqr (extend pr pp (by omega) (coprime_B pr (by omega)))
  have a : Covers B.divisors 7 180000000 := fun u l h => base_interval u h (.inl l)
  have b := dilate bp pp np (by omega) a
  have c := dilate (by positivity) pq nq (by omega) b
  have lq := Nat.le_mul_of_pos_right (180000000*p) poq
  exact dilate (by positivity) pr nr (by omega) c t (by omega) ht

private lemma bound_by_power {n t m p q r k e : ℕ} (pos : 0 < n)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (eq : σ 1 n = 2*n+t)
    (eqm : n = B*p*q*r*m) (pk : k.Prime) (ep : 0 < e) (dvd : k^e ∣ n)
    (cost : 2*B*m ≤ 180000000*k^e) : t ≤ 180000000*p*q*r := by
  have lt := excess_bound pos pk ep dvd prim
  rw [eq] at lt
  have h : t ≤ 2*(n/k^e) := by clear * - lt; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pk.pos e)
  calc
    t*k^e ≤ (2*(n/k^e))*k^e := Nat.mul_le_mul_right _ h
    _ = 2*B*m*(p*q*r) := by rw [mul_assoc,Nat.div_mul_cancel dvd,eqm]; ring
    _ ≤ 180000000*k^e*(p*q*r) := Nat.mul_le_mul_right _ cost
    _ = 180000000*p*q*r*k^e := by ring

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

private lemma no_small {p : ℕ} (pp : p.Prime) (hp : 1143 ≤ p) : p.gcd trial = 1 := by
  have h : ∀ x ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79],
      ¬ p ∣ x := by
    intro x hx h
    have s : ∀ y ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79],
        0 < (y : ℕ) ∧ y < 1143 := by decide
    have := Nat.le_of_dvd (s x hx).1 h
    have := (s x hx).2
    omega
  apply pp.coprime_iff_not_dvd.mpr
  rw [show trial = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79].prod by decide]
  intro d
  obtain ⟨x,hx,dx⟩ := hits pp d
  exact h x hx dx

-- For each possible least prime, record the first solution of the
-- progression modulo that prime. The certificate verifies these starts.
private def rows : List (ℕ × ℕ) :=
  [(1151,200),(1153,425),(1163,1060),(1171,481),(1181,1044),(1187,304),(1193,364),
   (1201,892),(1213,61),(1217,771),(1223,697),(1229,448),(1231,1198),(1237,350),
   (1249,764),(1259,673),(1277,1213),(1279,907),(1283,1045),(1289,33),(1291,509),
   (1297,772),(1301,491),(1303,440),(1307,735),(1319,510),(1321,479),(1327,773),
   (1361,417),(1367,1201),(1373,502),(1381,102),(1399,953),(1409,311),(1423,1040),
   (1427,489),(1429,713),(1433,632),(1439,1107),(1447,599),(1451,1282),(1453,1059),
   (1459,211),(1471,288),(1481,816),(1483,183),(1487,666),(1489,1269),(1493,113),
   (1499,584),(1511,608),(1523,508),(1531,460),(1543,107),(1549,495),(1553,2),
   (1559,616),(1567,1362),(1571,1511),(1579,1349),(1583,1246),(1597,383),(1601,1591),
   (1607,1571),(1609,1321),(1613,416),(1619,585),(1621,797),(1627,1472),(1637,370),
   (1657,1303),(1663,188),(1667,106),(1669,774),(1693,1122),(1697,1655),(1699,386),
   (1709,1375),(1721,97),(1723,936),(1733,687),(1741,209),(1747,324),(1753,88),
   (1759,406),(1777,1446),(1783,545),(1787,910),(1789,520),(1801,1182),(1811,1368),
   (1823,674),(1831,884),(1847,1185),(1861,1696),(1867,1139),(1871,1345),(1873,1647),
   (1877,1295),(1879,1255),(1889,890),(1901,163),(1907,1286),(1913,699),(1931,1373),
   (1933,890),(1949,276),(1951,662),(1973,60),(1979,1554),(1987,1609),(1993,782),
   (1997,40),(1999,1866),(2003,1252),(2011,1196),(2017,1220),(2027,1861),(2029,677),
   (2039,1242),(2053,791),(2063,1760),(2069,943),(2081,940),(2083,1480),(2087,1061),
   (2089,148),(2099,1912),(2111,954),(2113,598),(2129,491),(2131,1725),(2137,280),
   (2141,2079),(2143,632),(2153,165),(2161,634),(2179,1786),(2203,1416),(2207,1240),
   (2213,516),(2221,509),(2237,7),(2239,1310),(2243,1774),(2251,582),(2267,527),
   (2269,1731),(2273,39),(2281,1752),(2287,7),(2293,1134),(2297,1899),(2309,1244),
   (2311,796),(2333,1741),(2339,1349),(2341,1822),(2347,2235),(2351,1531),(2357,2113),
   (2371,1080),(2377,108),(2381,1319),(2383,1303),(2389,1021),(2393,705),(2399,1386),
   (2411,82),(2417,2113),(2423,846),(2437,1655),(2441,184),(2447,2255),(2459,2108),
   (2467,449),(2473,917),(2477,898),(2503,171),(2521,1421),(2531,1979),(2539,1418),
   (2543,1534),(2549,18),(2551,1362),(2557,1068),(2579,2126),(2591,2321),(2593,2372),
   (2609,1769),(2617,2543),(2621,236),(2633,2195),(2647,1861),(2657,263),(2659,1770),
   (2663,1665),(2671,1927),(2677,365),(2683,705),(2687,172),(2689,753),(2693,38),
   (2699,910),(2707,716),(2711,623),(2713,1246),(2719,2059),(2729,2253),(2731,683),
   (2741,278),(2749,2205),(2753,1268),(2767,687),(2777,2721),(2789,160),(2791,2466),
   (2797,1983),(2801,1656),(2803,2614),(2819,2729),(2833,186),(2837,2341),(2843,1394),
   (2851,1553),(2857,1733),(2861,2220),(2879,1448),(2887,1009),(2897,501),(2903,2534),
   (2909,2158),(2917,6),(2927,2180),(2939,1391),(2953,2761),(2957,687),(2963,1986),
   (2969,1016),(2971,963),(2999,1880),(3001,2648),(3011,386),(3019,118),(3023,2736),
   (3037,1942),(3041,2600),(3049,811),(3061,1561),(3067,3006),(3079,1062),(3083,230),
   (3089,691),(3109,847),(3119,2446),(3121,960),(3137,2856),(3163,1229),(3167,2092),
   (3169,150),(3181,9),(3187,1218),(3191,2032),(3203,2202),(3209,431),(3217,2119),
   (3221,173),(3229,1271),(3251,3142),(3253,998),(3257,1857),(3259,1821),(3271,2396),
   (3299,1246),(3301,3148),(3307,738),(3313,2895),(3319,2485),(3323,490),(3329,2360),
   (3331,27),(3343,2691),(3347,2893),(3359,629),(3361,69),(3371,2544),(3373,1155),
   (3389,2252),(3391,761),(3407,1330),(3413,1258),(3433,241)]

private def Safe (p v : ℕ) : Prop :=
  v < p ∧ p ∣ 557056000*v+147379029 ∧ p.gcd 557056000 = 1 ∧
    ∀ j ∈ List.range 8, v+p*j < 8587 → ¬ p+1 ∣ 2*(69692931*(v+p*j)+18438499)

private instance (p v : ℕ) : Decidable (Safe p v) := by unfold Safe; infer_instance

set_option maxRecDepth 6400 in
set_option maxHeartbeats 1000000 in
private lemma no_first {i p : ℕ} (pp : p.Prime) (hp : 1143 ≤ p) (mp : p ≤ 3440)
    (hi : i < 8587) (dp : p ∣ 557056000*i+147379029)
    (dw : p+1 ∣ 2*(69692931*i+18438499)) : False := by
  have cover : ∀ x ∈ List.range 3441, 1143 ≤ x → Nat.gcd x trial = 1 → x ∈ rows.map Prod.fst := by
    decide +kernel
  have cert : ∀ t ∈ rows, Safe t.1 t.2 := by decide +kernel
  obtain ⟨⟨u,v⟩,ht,he⟩ := List.mem_map.mp (cover p (List.mem_range.mpr (by omega)) hp
    (no_small pp hp))
  change u = p at he
  subst u
  obtain ⟨hv,hg,hc,h⟩ := cert _ ht
  have c := (Nat.modEq_zero_iff_dvd.mpr dp).trans (Nat.modEq_zero_iff_dvd.mpr hg).symm
  have k : i%p = v%p := Nat.ModEq.cancel_left_of_coprime hc
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 147379029) c)
  rw [Nat.mod_eq_of_lt hv] at k
  have u := Nat.mod_add_div i p
  rw [k] at u
  have d : i/p < 8 := (Nat.div_lt_iff_lt_mul pp.pos).mpr (by omega)
  exact h _ (List.mem_range.mpr d) (by rw [u]; exact hi) (by rw [u]; exact dw)

private lemma parameter {P W : ℕ} (eq : 69692931*P+1 = 557056000*W)
    (lt : 209078793*P < 10^21) :
    ∃ i < 8587, P = 557056000*i+147379029 ∧ W = 69692931*i+18438499 := by
  have d : 69692931*P+1 ≡ 0 [MOD 557056000] := Nat.modEq_zero_iff_dvd.mpr ⟨W,eq⟩
  have k : 69692931*147379029+1 ≡ 0 [MOD 557056000] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨18438499,by decide⟩
  have j : P%557056000 = 147379029%557056000 :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 557056000 69692931 = 1)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (d.trans k.symm))
  rw [Nat.mod_eq_of_lt (by decide : 147379029 < 557056000)] at j
  have h := Nat.mod_add_div P 557056000
  rw [j,add_comm] at h
  refine ⟨P/557056000, ?_, h.symm, ?_⟩
  · clear * - h lt; omega
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 557056000)
    rw [← eq]
    linarith only [h]

private lemma plus_two {p : ℕ} (pp : p.Prime) (hp : 1143 ≤ p) : ∃ a, p+1 = 2*a := by
  obtain ⟨k,h⟩ := pp.odd_of_ne_two (by omega)
  exact ⟨k+1,by omega⟩

private lemma first_bound {p q r : ℕ} (hpq : p < q) (hqr : q < r)
    (h : 2*209078793*(p*q*r) < 417792000*((p+1)*(q+1)*(r+1))) : p ≤ 3440 := by
  by_contra! bad
  have aux (x : ℕ) (hx : 3440 ≤ x) : 3440*(x+1) ≤ 3441*x := by omega
  have v := Nat.mul_le_mul (Nat.mul_le_mul (aux p bad.le) (aux q (by omega)))
    (aux r (by omega))
  linarith only [h,v,Nat.zero_le (p*q*r)]

private lemma obstruction {p q r t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hp : 1143 ≤ p) (hpq : p < q) (hqr : q < r)
    (eq : 417792000*((p+1)*(q+1)*(r+1)) = 2*209078793*(p*q*r)+t)
    (lt : 209078793*(p*q*r) < 10^21) : 7 ≤ t ∨ t = 0 ∨ t = 4 := by
  by_contra! bad
  have l : 6 ∣ 417792000*((p+1)*(q+1)*(r+1)) := dvd_mul_of_dvd_left (by decide) _
  rw [eq] at l
  have f : 6 ∣ t := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (by decide : 6 ∣ 2*209078793)
    (p*q*r))).mpr l
  have te : t = 6 := by clear * - f bad; omega
  have mp := first_bound hpq hqr (by rw [eq,te]; exact Nat.lt_add_of_pos_right (by decide))
  obtain ⟨a,ha⟩ := plus_two pp hp
  obtain ⟨b,hb⟩ := plus_two pq (by omega)
  obtain ⟨c,hc⟩ := plus_two pr (by omega)
  rw [ha,hb,hc,te,show 2*a*(2*b)*(2*c) = 8*(a*b*c) by ring] at eq
  have norm : 69692931*(p*q*r)+1 = 557056000*(a*b*c) := by linarith only [eq]
  obtain ⟨i,hi,hP,hW⟩ := parameter norm lt
  apply no_first pp hp mp hi
  · rw [← hP,mul_assoc]; exact dvd_mul_right _ _
  · rw [ha,← hW]; exact ⟨b*c,by ring⟩

private def Shape (m : ℕ) := m = 1 ∨ m = 11 ∨ m = 19 ∨ m = 67 ∨ m = 79 ∨ 119 ≤ m

private lemma Shape.mul {a b : ℕ} (ha : Shape a) (hb : Shape b) : Shape (a*b) := by
  by_cases h : a = 1
  · simpa only [h,one_mul] using hb
  by_cases i : b = 1
  · simpa only [i,mul_one] using ha
  have l : 11 ≤ a := by unfold Shape at ha; omega
  have r : 11 ≤ b := by unfold Shape at hb; omega
  have := Nat.mul_le_mul l r
  unfold Shape
  omega

private lemma Shape.pow {a : ℕ} (ha : Shape a) (k : ℕ) : Shape (a^k) := by
  induction k with
  | zero => exact .inl rfl
  | succ k ih => rw [pow_succ]; exact ih.mul ha

private lemma multiplier {p q r a b c d i j k : ℕ} (hpq : p < q) (hqr : q < r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (hi : 0 < i)
    (hj : 0 < j) (hk : 0 < k) : ∃ m,
    3^3*(7^1*(11^a*(19^b*(67^c*(79^d*(p^i*(q^j*r^k))))))) = B*p*q*r*m ∧
    (1143 ≤ p → Shape m) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i from hi)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j from hj)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k from hk)
  refine ⟨11^a*19^b*67^c*79^d*(p^i*q^j*r^k),?_,?_⟩
  · simp only [pow_add,pow_one]
    unfold B; ring
  intro hp
  have u : Shape 11 := by unfold Shape; decide
  have v : Shape 19 := by unfold Shape; decide
  have w : Shape 67 := by unfold Shape; decide
  have z : Shape 79 := by unfold Shape; decide
  have t : Shape p := by unfold Shape; omega
  have s : Shape q := by unfold Shape; omega
  have f : Shape r := by unfold Shape; omega
  exact ((((u.pow a).mul (v.pow b)).mul (w.pow c)).mul (z.pow d)).mul
    (((t.pow i).mul (s.pow j)).mul (f.pow k))

private lemma gap {p q r m t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hp : 1143 ≤ p) (hpq : p < q) (hqr : q < r)
    (hm : m = 1 ∨ m = 11 ∨ m = 19 ∨ m = 67 ∨ m = 79)
    (eq : σ 1 (B*m*p*q*r) = 2*(B*m*p*q*r)+t) (lt : B*m*p*q*r < 10^21) :
    7 ≤ t ∨ t = 0 ∨ t = 4 := by
  have cp {x : ℕ} (px : x.Prime) (hx : 1143 ≤ x) : ¬x ∣ B*m := by
    rw [px.dvd_mul]
    refine not_or.mpr ⟨coprime_B px (by omega),fun d => ?_⟩
    have := Nat.le_of_dvd (by omega : 0 < m) d
    omega
  have c₁ := (pp.coprime_iff_not_dvd.mpr (cp pp hp)).symm
  have c₂ := (pq.coprime_iff_not_dvd.mpr (extend pq pp hpq (cp pq (by omega)))).symm
  have c₃ := (pr.coprime_iff_not_dvd.mpr (extend pr pq hqr
    (extend pr pp (by omega) (cp pr (by omega))))).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime pr,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pq,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp] at eq
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · rw [mul_one,sigma_base] at eq
    rw [mul_one] at lt
    have ex : B*p*q*r = 209078793*(p*q*r) := by unfold B; ring
    rw [ex] at eq lt
    exact obstruction pp pq pr hp hpq hqr (by linarith only [eq]) lt
  · rw [sigma_11] at eq
    have h : 7 ∣ 4630528000*(p+1)*(q+1)*(r+1) := by
      simp only [mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    rw [eq] at h
    have d : 7 ∣ 2*(B*11*p*q*r) := by
      apply dvd_mul_of_dvd_right
      simp only [mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    have v := (Nat.dvd_add_iff_right d).mpr h
    clear * - v; omega
  · rw [sigma_19] at eq
    have h : 9 ∣ 7958937600*(p+1)*(q+1)*(r+1) := by
      simp only [mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    rw [eq] at h
    have d : 9 ∣ 2*(B*19*p*q*r) := by
      apply dvd_mul_of_dvd_right
      simp only [mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    have v := (Nat.dvd_add_iff_right d).mpr h
    clear * - v; omega
  · rw [sigma_67] at eq
    have h : 9 ∣ 27998208000*(p+1)*(q+1)*(r+1) := by
      simp only [mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    rw [eq] at h
    have d : 9 ∣ 2*(B*67*p*q*r) := by
      apply dvd_mul_of_dvd_right
      simp only [mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    have v := (Nat.dvd_add_iff_right d).mpr h
    clear * - v; omega
  · rw [sigma_79] at eq
    have h : 9 ∣ 33010790400*(p+1)*(q+1)*(r+1) := by
      simp only [mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    rw [eq] at h
    have d : 9 ∣ 2*(B*79*p*q*r) := by
      apply dvd_mul_of_dvd_right
      simp only [mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _
    have v := (Nat.dvd_add_iff_right d).mpr h
    clear * - v; omega

private lemma no_weird {n p q r : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (h81 : 81 ≤ p) (hpq : p < q) (hqr : q < r)
    (decomp : ∃ m, n = B*p*q*r*m ∧ (1143 ≤ p → Shape m))
    (lt : n < 10^21) (weird : n.Weird)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have pos : 0 < n := weird.1.pos
  obtain ⟨m,eqm,shape⟩ := decomp
  have div : B*p*q*r ∣ n := ⟨m,eqm⟩
  have hp := lower pp h81 pq pr div pos prim
  have small : r ≤ 3661000 := by
    have bot := Nat.mul_le_mul (Nat.mul_le_mul_left B hp) (hp.trans hpq.le)
    have h := (Nat.mul_le_mul_right r bot).trans_lt ((Nat.le_of_dvd pos div).trans_lt lt)
    clear * - h
    unfold B at h; omega
  have ms := mass pp pq pr h81 hpq hqr eqm lt prim
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t
    unfold t
    omega
  have hm : m = 1 ∨ m = 11 ∨ m = 19 ∨ m = 67 ∨ m = 79 := by
    specialize shape hp
    unfold Shape at shape
    clear * - ms shape; omega
  have dv : 7 ≤ t ∨ t = 0 ∨ t = 4 := by
    have ex : n = B*m*p*q*r := by rw [eqm]; ring
    rw [ex] at eq lt
    exact gap pp pq pr hp hpq hqr hm eq lt
  have ds : r^1 ∣ n := by
    rw [pow_one,eqm]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have strict : t < n := by
    have v := excess_bound pos pr (by decide : 0 < 1) ds prim
    rw [eq,pow_one] at v
    have low := Nat.mul_le_mul_left (n/r) (show 3 ≤ r by clear * - hp hpq hqr; omega)
    have g : n/r*r ≤ n := Nat.div_mul_le_self n r
    clear * - v low g pos
    omega
  have up := bound_by_power pos prim eq eqm pr (by decide) ds (by clear * - hm hp hpq hqr; unfold B; rw [pow_one]; omega)
  have reached := (reach pp pq pr hp hpq hqr small t up dv).mono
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
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro xs ys h
  obtain ⟨slots,tail,len⟩ := h
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_three.mp len
  rcases tail with ⟨hp,_,pp,_,hi,hq,_,pq,_,hj,hr,_,pr,_,hk,_⟩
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
  rename_i h₆ slots
  cases slots
  intro _
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← h₁.2.1,← h₂.2.1,← h₃.2.1,← h₄.2.1,← h₅.2.1,← h₆.2.1,
    ← h₁.2.2.2 rfl,← h₂.2.2.2 rfl]
  exact no_weird pp pq pr hp (by omega) (by omega)
    (multiplier (by omega) (by omega) h₃.2.2.1 h₄.2.2.1 h₅.2.2.1 h₆.2.2.1 hi hj hk)
