import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1

/- For 3³·7·13²·23·31, a congruence sieve will exclude excess 18.
AM-GM bounds the remaining multiplicity. The 23- and 31-powers then
force the excess past the gaps in the divisor subset sums. We cover
the excess by four coprime dilations, keeping an additional divisor
when both 23 and 31 are squared. -/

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
  [1,3,7,9,13,21,23,27,31,39,
   63,69,91,93,117,161,169,189,207,217,
   273,279]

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

private def B : ℕ := 27*7*169*23*31

private def more : List ℕ :=
  [299,351,403,483,507,621,651,713,819,
   837,897,1183,1209,1449,1521,1953,2093,2139,
   2457,2691,2821,3549,3627,3887,4347,4563,4991,
   5239,5859,6279,6417,8073,8463,9269,10647,10881,
   11661,14973,15717,18837,19251,25389,27209,27807,31941,
   34983,36673,44919,47151,56511,64883,76167,81627,83421,
   104949,110019,120497,134757,141453,194649,244881,250263,330057,
   361491,583947,734643,843479,990171,1084473,1751841,2530437,3253419,
   7591311]

set_option maxRecDepth 5000 in
private lemma base_interval : Covers B.divisors 19 20000000 := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have dvd : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
  have long : 20000000 ≤ chain 19 1000 more := by decide +kernel
  have cert : ∀ u ∈ List.range 1001, 19 ≤ u → (mask seed).testBit u = true := by decide +kernel
  have sub : (more ++ seed).toFinset ⊆ B.divisors := by
    exact fun d h => Nat.mem_divisors.mpr ⟨dvd d (List.mem_toFinset.mp h),by decide⟩
  have h : Covers seed.toFinset 19 1000 := fun u l r =>
    mask_sound _ (List.nodup_append.mp hd).2.1 u (cert u (List.mem_range.mpr (by omega)) l)
  exact fun t low ht => (grow 19 1000 seed more hd h (by decide) t low (ht.trans long)).mono sub

private lemma extra_interval : Covers (B*23).divisors 19 36000000 := by
  intro t l h
  have sub : B.divisors ⊆ (B*23).divisors := Nat.divisors_subset_of_dvd
    (by decide) (dvd_mul_right _ _)
  by_cases small : t ≤ 20000000
  · exact (base_interval t l small).mono sub
  obtain ⟨U,hu,e⟩ := base_interval (t-16896789) (by omega) (by omega)
  have fresh : 16896789 ∉ U := fun d => (show ¬16896789 ∣ B by decide)
    (Nat.mem_divisors.mp (hu d)).1
  refine ⟨insert 16896789 U,insert_subset (Nat.mem_divisors.mpr ⟨by decide,by decide⟩)
    (hu.trans sub),?_⟩
  rw [sum_insert fresh,e]; omega

private lemma dilate {b p H : ℕ} (bp : 0 < b) (pp : p.Prime) (np : ¬ p ∣ b)
    (room : 19*p + 19 ≤ H) (cov : Covers b.divisors 19 H) :
    Covers (b*p).divisors 19 (H*p) := by
  intro t low high
  have pos := pp.pos
  have sb : b.divisors ⊆ (b*p).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_pos bp pos).ne' (dvd_mul_right _ _)
  by_cases h : t ≤ H
  · exact (cov t low h).mono sb
  let j := (t-19)/p
  have jlo : 19 ≤ j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have jhi : j ≤ H := by
    apply le_of_mul_le_mul_right _ pos
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le t 19).trans high)
  let i := 19 + (t-19)%p
  have ihi : i ≤ H := by
    have := Nat.mod_lt (t-19) pos
    unfold i
    omega
  have eq : i + p*j = t := by
    have := Nat.div_add_mod (t-19) p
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

private lemma sigma_formula {a b c n : ℕ}
    (eq : n = 3^3*7^a*13^2*23^b*31^c)
    (h₀ : Nat.Coprime (3^3) (7^a)) (h₁ : Nat.Coprime (3^3*7^a) (13^2))
    (h₂ : Nat.Coprime (3^3*7^a*13^2) (23^b)) (h₃ : Nat.Coprime (3^3*7^a*13^2*23^b) (31^c)) :
    σ 1 n = 40 * (∑ i ∈ range (a+1), 7^i) * 183 * (∑ i ∈ range (b+1), 23^i) *
      (∑ i ∈ range (c+1), 31^i) := by
  rw [eq,isMultiplicative_sigma.map_mul_of_coprime h₃,
    isMultiplicative_sigma.map_mul_of_coprime h₂,isMultiplicative_sigma.map_mul_of_coprime h₁,
    isMultiplicative_sigma.map_mul_of_coprime h₀,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 23),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 31)]
  norm_num [sum_range_succ]

private lemma sigma_1 : σ 1 (B*1) = 44974080 := by
  exact (sigma_formula (a := 1) (b := 1) (c := 1) (n := B*1)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_23 : σ 1 (B*23) = 1036277760 := by
  exact (sigma_formula (a := 1) (b := 2) (c := 1) (n := B*23)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_31 : σ 1 (B*31) = 1395601920 := by
  exact (sigma_formula (a := 1) (b := 1) (c := 2) (n := B*31)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_529 : σ 1 (B*529) = 23836262400 := by
  exact (sigma_formula (a := 1) (b := 3) (c := 1) (n := B*529)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_713 : σ 1 (B*713) = 32156994240 := by
  exact (sigma_formula (a := 1) (b := 2) (c := 2) (n := B*713)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma sigma_961 : σ 1 (B*961) = 43265064960 := by
  exact (sigma_formula (a := 1) (b := 1) (c := 3) (n := B*961)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 115 ≤ p) : ¬p ∣ B := by
  unfold B
  rw [show 169 = 13*13 by rfl]
  simp only [hp.dvd_mul]
  rintro ((((h|h)|(h|h))|h)|h) <;> have := Nat.le_of_dvd (by decide) h <;> omega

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
    (ps : s.Prime) (hp : 115 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 115 ≤ x → ¬x ∣ C)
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

private lemma reach {C H p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 115 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 115 ≤ x → ¬x ∣ C)
    (a : Covers C.divisors 19 H) (hl : 20000000 ≤ H)
    (lp : p ≤ 1000000) (small : s ≤ 57000000) : Covers (C*p*q*r*s).divisors 19 (H*p*q*r*s) := by
  have poq := pq.pos
  have por := pr.pos
  have np := cp pp hp
  have nq := extend pq pp hpq (cp pq (by omega))
  have nr := extend pr pq hqr (extend pr pp (by omega) (cp pr (by omega)))
  have ns := extend ps pr hrs (extend ps pq (by omega) (extend ps pp
    (by omega) (cp ps (by omega))))
  have b := dilate bp pp np (by omega) a
  have h₀ := Nat.mul_le_mul hl hp
  have c := dilate (by positivity) pq nq (by omega) b
  have lq := Nat.le_mul_of_pos_right (H*p) poq
  have d := dilate (by positivity) pr nr (by omega) c
  have lr := Nat.le_mul_of_pos_right (H*p*q) por
  exact dilate (by positivity) ps ns (by omega) d

private lemma bound_by_power {n t m p q r s k e H : ℕ} (pos : 0 < n)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (eq : σ 1 n = 2*n+t)
    (eqm : n = B*p*q*r*s*m) (pk : k.Prime) (ep : 0 < e) (dvd : k^e ∣ n)
    (cost : 2*B*m ≤ H*k^e) : t ≤ H*p*q*r*s := by
  have lt := excess_bound pos pk ep dvd prim
  rw [eq] at lt
  have h : t ≤ 2*(n/k^e) := by clear * - lt; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pk.pos e)
  calc
    t*k^e ≤ (2*(n/k^e))*k^e := Nat.mul_le_mul_right _ h
    _ = 2*B*m*(p*q*r*s) := by rw [mul_assoc,Nat.div_mul_cancel dvd,eqm]; ring
    _ ≤ H*k^e*(p*q*r*s) := Nat.mul_le_mul_right _ cost
    _ = H*p*q*r*s*k^e := by ring

private def BaseMultiplier (d : ℕ) := d = 1 ∨ d = 23 ∨ d = 31 ∨ d = 529 ∨ d = 713 ∨ d = 961

private lemma bounded_multiplier {a b : ℕ} (h : 23^a*31^b ≤ 4633) : BaseMultiplier (23^a*31^b) := by
  have l : a < 3 := by
    by_contra! n
    have w := (Nat.pow_le_pow_right (show 0 < 23 by decide) n).trans
      (Nat.le_mul_of_pos_right _ (show 0 < 31^b by positivity))
    omega
  have r : b < 3 := by
    by_contra! n
    have w := (Nat.pow_le_pow_right (show 0 < 31 by decide) n).trans
      (Nat.le_mul_of_pos_left _ (show 0 < 23^a by positivity))
    omega
  unfold BaseMultiplier
  revert h
  interval_cases a <;> interval_cases b <;> decide

private def Tail (P m : ℕ) := m = 1 ∨ (Nat.Prime m ∧ 115 ≤ m ∧ m ∣ P) ∨ 4634 ≤ m

private lemma Tail.mul {a b p q : ℕ} (u : Tail p a) (v : Tail q b) : Tail (p*q) (a*b) := by
  by_cases ha : a = 1
  · rw [ha,one_mul]
    rcases v with h|⟨px,l,d⟩|h
    · exact .inl h
    · exact .inr (.inl ⟨px,l,dvd_mul_of_dvd_right d _⟩)
    · exact .inr (.inr h)
  by_cases hb : b = 1
  · rw [hb,mul_one]
    rcases u with h|⟨px,l,d⟩|h
    · exact .inl h
    · exact .inr (.inl ⟨px,l,dvd_mul_of_dvd_left d _⟩)
    · exact .inr (.inr h)
  have h₁ : 115 ≤ a := by unfold Tail at u; omega
  have h₂ : 115 ≤ b := by unfold Tail at v; omega
  exact .inr (.inr ((show 4634 ≤ 115*115 by decide).trans (Nat.mul_le_mul h₁ h₂)))

private lemma extra {p i : ℕ} (pp : p.Prime) (hp : 115 ≤ p) (hi : 0 < i) :
    ∃ a, p^i = p*a ∧ Tail p a := by
  cases i with
  | zero => omega
  | succ i =>
    refine ⟨p^i,pow_succ' _ _,?_⟩
    rcases i with _|(_|i)
    · exact .inl rfl
    · rw [pow_one]; exact .inr (.inl ⟨pp,hp,dvd_refl _⟩)
    · exact .inr (.inr (((show 4634 ≤ 115^2 by decide).trans
        (Nat.pow_le_pow_left hp 2)).trans (Nat.pow_le_pow_right pp.pos (by omega))))

private lemma choice {p q r s a b i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime) (hp : 115 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (ha : 1 ≤ a) (hb : 1 ≤ b) (hi : 0 < i)
    (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) : ∃ c d u,
    3^3*(7^1*(13^2*(23^a*(31^b*(p^i*(q^j*(r^k*s^l))))))) = B*p*q*r*s*((23^c*31^d)*u) ∧
    Nat.Coprime B (p*q*r*s*u) ∧ Tail (p*q*r*s) u := by
  obtain ⟨x,ex,hx⟩ := extra pp (by omega) hi
  obtain ⟨y,ey,hy⟩ := extra pq (by omega) hj
  obtain ⟨z,ez,hz⟩ := extra pr (by omega) hk
  obtain ⟨w,ew,hw⟩ := extra ps (by omega) hl
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨c,d,x*y*z*w,?_,?_,((hx.mul hy).mul hz).mul hw⟩
  · rw [ex,ey,ez,ew,pow_add (23 : ℕ) 1 c,pow_add (31 : ℕ) 1 d]
    unfold B; ring
  have cop : Nat.Coprime B (p^i*q^j*r^k*s^l) := by
    have c₁ := (pp.coprime_iff_not_dvd.mpr (coprime_B pp (by omega))).symm
    have c₂ := (pq.coprime_iff_not_dvd.mpr (coprime_B pq (by omega))).symm
    have c₃ := (pr.coprime_iff_not_dvd.mpr (coprime_B pr (by omega))).symm
    have c₄ := (ps.coprime_iff_not_dvd.mpr (coprime_B ps (by omega))).symm
    exact (((c₁.pow_right i).mul_right (c₂.pow_right j)).mul_right (c₃.pow_right k)).mul_right
      (c₄.pow_right l)
  rw [ex,ey,ez,ew,show p*x*(q*y)*(r*z)*(s*w) = p*q*r*s*(x*y*z*w) by ring] at cop
  exact cop

private lemma successor_pair {p q : ℕ} (pp : p.Prime) (pq : q.Prime)
    (hp : 115 ≤ p) (hq : 115 ≤ q) : ((p+1)*(q+1))%3 = 0 ∨ ((p+1)*(q+1))%3 = 1 := by
  have hr {x : ℕ} (px : x.Prime) (lx : 115 ≤ x) : (x+1)%3 = 0 ∨ (x+1)%3 = 2 := by
    have nd : ¬3 ∣ x := fun d => (px.eq_one_or_self_of_dvd 3 d).elim (by decide) (by omega)
    omega
  rw [Nat.mul_mod]
  rcases hr pp hp with h|h <;> rcases hr pq hq with i|i <;> rw [h,i] <;> decide

private lemma residues {x y z w : ℕ} (px : x.Prime) (py : y.Prime) (pz : z.Prime)
    (lx : 115 ≤ x) (ly : 115 ≤ y) (lz : 115 ≤ z) :
    ((x+1)*(y+1)*(z+1)*(w^2+w+1))%3 = 0 ∨ ((x+1)*(y+1)*(z+1)*(w^2+w+1))%3 = 2 := by
  have h := successor_pair px py lx ly
  have nd : ¬3 ∣ z := fun d => (pz.eq_one_or_self_of_dvd 3 d).elim (by decide) (by omega)
  have a : (z+1)%3 = 0 ∨ (z+1)%3 = 2 := by omega
  have b : (w^2+w+1)%3 = 0 ∨ (w^2+w+1)%3 = 1 := by
    rw [Nat.add_mod,Nat.add_mod (w^2) w,Nat.pow_mod]
    have t := Nat.mod_lt w (by decide : 0 < 3)
    interval_cases w%3 <;> decide
  rw [Nat.mul_mod,Nat.mul_mod ((x+1)*(y+1)) (z+1)]
  rcases h with u|u <;> rcases a with v|v <;> rcases b with k|k <;> rw [u,v,k] <;> decide

private lemma one_square {x y z w : ℕ} (px : x.Prime) (py : y.Prime) (pz : z.Prime) (pw : w.Prime)
    (lx : 115 ≤ x) (ly : 115 ≤ y) (lz : 115 ≤ z) (xy : x < y) (yz : y < z)
    (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) :
    σ 1 (x*y*z*w^2)%3 = 0 ∨ σ 1 (x*y*z*w^2)%3 = 2 := by
  have c₁ := (Nat.coprime_primes px py).mpr xy.ne
  have c₂ := ((Nat.coprime_primes px pz).mpr (xy.trans yz).ne).mul_left
    ((Nat.coprime_primes py pz).mpr yz.ne)
  have c₃ := ((((Nat.coprime_primes pw px).mpr wx).mul_right
    ((Nat.coprime_primes pw py).mpr wy)).mul_right
    ((Nat.coprime_primes pw pz).mpr wz)).symm.pow_right 2
  have g : σ 1 (w^2) = w^2+w+1 := by
    rw [sigma_one_apply_prime_pow pw]; norm_num [sum_range_succ]; ring
  rw [isMultiplicative_sigma.map_mul_of_coprime c₃,g,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pz,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime px,sigma_prime py]
  exact residues px py pz lx ly lz

private lemma product_sigma {p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    σ 1 (p*q*r*s) = (p+1)*(q+1)*(r+1)*(s+1) := by
  have c₁ := (Nat.coprime_primes pp pq).mpr hpq.ne
  have c₂ := ((Nat.coprime_primes pp pr).mpr (hpq.trans hqr).ne).mul_left
    ((Nat.coprime_primes pq pr).mpr hqr.ne)
  have c₃ := (((Nat.coprime_primes pp ps).mpr ((hpq.trans hqr).trans hrs).ne).mul_left
    ((Nat.coprime_primes pq ps).mpr (hqr.trans hrs).ne)).mul_left
    ((Nat.coprime_primes pr ps).mpr hrs.ne)
  rw [isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime ps,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pr,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp,sigma_prime pq]

private lemma cost {d u p q r s n t : ℕ} (ps : s.Prime) (ls : 115 ≤ s) (pos : 0 < n)
    (eq : σ 1 n = 2*n+t) (eqm : n = B*p*q*r*s*(d*u)) (ms : d*u ≤ 4633)
    (prim : ∀ a ∈ n.properDivisors, a.Deficient) (hd : BaseMultiplier d) (ht : Tail (p*q*r*s) u) :
    t ≤ 20000000*p*q*r*s ∨ (d = 713 ∧ t ≤ 36000000*p*q*r*s) := by
  have from_power (x e : ℕ) (px : x.Prime) (he : 0 < e) (h : x^e ∣ B*d)
      (cost : 2*B*(d*u) ≤ 20000000*x^e) : t ≤ 20000000*p*q*r*s := by
    have dh : x^e ∣ n := by
      rw [eqm,show B*p*q*r*s*(d*u) = B*d*(p*q*r*s*u) by ring]
      exact dvd_mul_of_dvd_left h _
    exact bound_by_power pos prim eq eqm px he dh cost
  have up : u ≤ 4633 := (Nat.le_mul_of_pos_left _ (show 0 < d by unfold BaseMultiplier at hd; omega)).trans ms
  rcases ht with rfl|⟨px,l,dx⟩|big
  · have ds : s^1 ∣ n := by
      rw [pow_one,eqm]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    rcases hd with h|h|h|h|h|h
    · exact .inl (bound_by_power pos prim eq eqm ps (by decide) ds
        (by rw [h,pow_one]; unfold B; omega))
    · exact .inl (from_power 23 2 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
    · exact .inl (from_power 31 2 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
    · exact .inl (from_power 23 3 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
    · have dv : 31^2 ∣ n := by
        rw [eqm,show B*p*q*r*s*(d*1) = B*d*(p*q*r*s) by ring,h]
        exact dvd_mul_of_dvd_left (by decide) _
      exact .inr ⟨h,bound_by_power pos prim eq eqm (by decide : Nat.Prime 31)
        (by decide) dv (by rw [h]; decide)⟩
    · exact .inl (from_power 31 3 (by decide) (by decide) (by rw [h]; decide) (by rw [h]; decide))
  · have dv : u^2 ∣ n := by
      rw [eqm,show B*p*q*r*s*(d*u) = B*d*((p*q*r*s)*u) by ring,pow_two]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul dx (dvd_refl u)) _
    exact .inl (bound_by_power pos prim eq eqm px (by decide) dv
      (by have h := Nat.pow_le_pow_left l 2; clear * - ms h; unfold B; omega))

  · omega


private lemma small_first {p q r s : ℕ} (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (h : 2*22773933*(p*q*r*s) < 44974080*((p+1)*(q+1)*(r+1)*(s+1))) : p ≤ 320 := by
  by_contra! bad
  have aux (x : ℕ) (hx : 320 ≤ x) : 320*(x+1) ≤ 321*x := by omega
  have v := Nat.mul_le_mul (Nat.mul_le_mul (aux p bad.le) (aux q (by omega)))
    (Nat.mul_le_mul (aux r (by omega)) (aux s (by omega)))
  have g := Nat.mul_le_mul_left (321^4) (Nat.zero_le (p*q*r*s))
  linarith only [h,v,g]

-- For t = 18 write P = pqrs = 39976960*i+16057267 and
-- W = (p+1)(q+1)(r+1)(s+1)/16 = 2530437*i+1016383.
-- The two constraints p ∣ P and p+1 ∣ 2W combine into one linear
-- congruence modulo p(p+1). Each row stores p and a start value for
-- that prime. The modulus after cancellation leaves at most 136 indices.
private def rows : List (ℕ × ℕ) :=
  [(127,653),(131,0),(137,0),(139,0),(149,0),(151,673),
   (157,2058),(163,5077),(167,0),(173,0),(179,0),(181,0),
   (191,0),(193,13346),(197,0),(199,13541),(211,12073),(223,0),
   (227,0),(229,0),(233,0),(239,0),(241,15827),(251,0),
   (257,0),(263,0),(269,0),(271,13701),(277,32567),(281,0),
   (283,24643),(293,0),(307,0),(311,0),(313,26896),(317,0)]

private def qs : List ℕ :=
  [127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,
   211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,
   307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,
   401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,
   499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,
   607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,
   709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,
   823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,
   937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,
   1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,
   1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,
   1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,
   1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,
   1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,
   1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,
   1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,
   1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,
   1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,
   2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,
   2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,
   2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,
   2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,
   2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,
   2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,
   2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,
   3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,
   3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,
   3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,
   3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,
   3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,
   3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,
   3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,
   3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,
   4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,
   4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,
   4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,
   4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,
   4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,
   4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,
   4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,
   5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,
   5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,
   5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,
   5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,
   5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,
   5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,
   5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,
   5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,
   6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,
   6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,
   6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,
   6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,
   6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,
   6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,
   6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,
   7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,
   7247,7253,7283,7297]

private def allQ : ℕ := 422224696251660912134150407570670342380455557374563080457600834388434463841580771465660139179806357036524378035950573733225063072835424258955188884631903187651545889338255004325990604149314796169115444081109109938163796812570944269975505390384314433631028622086538473942665472970857255180599439067169996144963590730497656677361838081336909614046258946453157647135687164406052507359654241976650938130389478726726829474641947432661439972739504432503887493256756374362282613020411084200563345333266306325940423464945066139018639626435991528319863166663756960770157437245614423930274719477901194138517678094076026761360065348276201111376577114947526078106020255628069815413414743400318197153300184406120754030441208313896263487324204305383772653969094553950992959680594862983276533890469163728552907882910226991256377920254079636905822065543461996522358984965384703088919197836841017819686676382501109794797570376058452911542755278560874667818648549325623184167238173598547137003896678623131530989595114250016889580767577558832339627372443992529361575619915576632505638043722777757010282183328306073610785460878351722593998975394720023659182912800238051161498573201789996945173908769989371605865402127464401029796166439185941646090828618552981503717973249313274629466967175982126307185510161359161030853221976448902012456309514472482194230744553737522973492537609167206022985597754503928203805619427838790310483539846182612101863439327011447684040846458952071210650063213111083542060105396174118152887567684616385044317865222623519283254463021599317749210949459966439048961192842589168165666166344402314644495528410911935063332480870328055717840836443068983270711945755640628577611749623397112934879466993485313710306142137440758659195560438574001796047495306046991169794158797883369015038432159628881360966206907501678808899443578034461420922337290148536084653479865730077399420133905253926307639261903023942689443570240421476680739078234397887817860867606090696555635738284740532500833352244980463693431284967412303507558536523025734093360251866646179665348901432463118713075382005175296058888597061514088023344370006537559093920429899453032980442171517850828318660900368909928390574273056822766592162690097119350330367924551752325332377466458401943309458810572079730726823850066998382496503921655771405578570524009170080914064307295225451376327508713333759856649241845997731678008718906741334954683783473534082554696910553520745613707339750543883663892217030834671151525448059270355025945920030602291302225844322053563304364530544162124900453208237507919133992020995765439501981218406054941922493523167553452884108644457838434373112563231058130804121810408984782018614016844113805110479711278238083884943107083877364458647517755860572788220039226504623775511053266702624215363206407624726445294317897341053490719967519541227732289396421561552170131690660719907125303100511384521898201665859699104981880715667035476603124899711115330689977203541148284120427155440440131747177606825760081901056732068453208476865010786784533750333038368831915799624525021581969117537784058751273

private def safe (p i : ℕ) : Prop :=
  let P := 39976960*i+16057267
  let W := 2530437*i+1016383
  i < 1098379 → p*p ≤ Nat.gcd P allQ →
    ∀ q ∈ qs, p < q → q ∣ P → ¬ (p+1)*(q+1) ∣ 4*W

private instance (p i : ℕ) : Decidable (safe p i) := by unfold safe; infer_instance

private def valid (p r : ℕ) : Prop :=
  let L := p*(p+1)
  let a := (p+1)*39976960 + 2*p*2530437
  let b := ((p+1)*16057267 + 2*p*1016383)
  let D := L / L.gcd a
  L.gcd a ∣ b → 8128 ≤ D ∧ r < D ∧ L ∣ a*r+b ∧
    ∀ j ∈ List.range 136, safe p (r+D*j)

private instance (p r : ℕ) : Decidable (valid p r) := by unfold valid; infer_instance

-- Trial division below 84 recognized by one gcd.
private def trial : ℕ := 267064515689275851355624017992790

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

private lemma no_small {p : ℕ} (pp : p.Prime) (hp : 115 ≤ p) : p.gcd trial = 1 := by
  have h : ∀ x ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83],
      ¬ p ∣ x := by
    intro x hx h
    have s : ∀ y ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83],
        0 < (y : ℕ) ∧ y < 115 := by decide
    have := Nat.le_of_dvd (s x hx).1 h
    have := (s x hx).2
    omega
  apply pp.coprime_iff_not_dvd.mpr
  rw [show trial = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83].prod by decide]
  intro d
  obtain ⟨x,hx,dx⟩ := hits pp d
  exact h x hx dx

set_option maxRecDepth 18000 in
private lemma second_list {q : ℕ} (hq : q.Prime) (m : 115 ≤ q) (v : q ≤ 7300) :
    q ∈ qs ∧ q ∣ allQ := by
  have cert : ∀ i ∈ List.range 7301, 115 ≤ i → Nat.gcd i trial = 1 → i ∣ allQ := by
    decide +kernel
  have d := cert q (List.mem_range.mpr (by omega)) m (no_small hq m)
  refine ⟨?_,d⟩
  rw [show allQ = qs.prod by decide +kernel] at d
  obtain ⟨x,hx,dx⟩ := hits hq d
  have h : ∀ y ∈ qs, y ≤ 7300 ∧ Nat.gcd y trial = 1 := by decide +kernel
  obtain ⟨a,da⟩ := dx
  have ma : a < 64 := by
    have := Nat.mul_le_mul_right a m
    have := (h x hx).1
    omega
  have sa : a = 1 := by
    have cd : Nat.gcd a trial = 1 := Nat.Coprime.of_dvd_left ⟨q,da.trans (Nat.mul_comm _ _)⟩ (h x hx).2
    have c : ∀ u ∈ List.range 64, Nat.gcd u trial = 1 → u = 1 := by decide +kernel
    exact c a (List.mem_range.mpr ma) cd
  simpa only [da,sa,mul_one] using hx

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private lemma first_list {p : ℕ} (pp : p.Prime) (hp : 115 ≤ p) (mp : p ≤ 320)
    : ∃ r, valid p r := by
  have cover : ∀ i ∈ List.range 321, 115 ≤ i → Nat.gcd i trial = 1 → i ∈ rows.map Prod.fst := by
    decide +kernel
  have cert : ∀ r ∈ rows, valid r.1 r.2 := by decide +kernel
  obtain ⟨r,hr,er⟩ := List.mem_map.mp (cover p (List.mem_range.mpr (by omega)) hp (no_small pp hp))
  rw [← er]
  exact ⟨_,cert r hr⟩

private lemma linear {a b L r i : ℕ} (hl : 0 < L) (h : L ∣ a*i+b)
    (hi : i < 1098379) (d : 8128 ≤ L / L.gcd a) (hr : r < L / L.gcd a)
    (s : L ∣ a*r+b) : ∃ j ∈ List.range 136, i = r + L / L.gcd a * j := by
  let D := L / L.gcd a
  have c : a*i+b ≡ a*r+b [MOD L] := (Nat.modEq_zero_iff_dvd.mpr h).trans
    (Nat.modEq_zero_iff_dvd.mpr s).symm
  have v : i % D = r % D := Nat.ModEq.cancel_left_div_gcd hl
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl b) c)
  rw [Nat.mod_eq_of_lt hr] at v
  refine ⟨i/D,List.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by unfold D; omega)).mpr ?_),?_⟩
  · unfold D; omega
  · simpa only [v] using (Nat.mod_add_div i D).symm

private lemma no_pair {p q i : ℕ} (pp : p.Prime) (pq : q.Prime) (hp : 115 ≤ p)
    (mp : p ≤ 320) (hpq : p < q) (mq : q ≤ 7300)
    (hi : i < 1098379)
    (dp : p ∣ 39976960*i+16057267) (dq : q ∣ 39976960*i+16057267)
    (sp : p+1 ∣ 2*(2530437*i+1016383))
    (sq : (p+1)*(q+1) ∣ 4*(2530437*i+1016383)) : False := by
  let L := p*(p+1)
  let a := (p+1)*39976960 + 2*p*2530437
  let b := ((p+1)*16057267 + 2*p*1016383)
  have hl : 0 < L := Nat.mul_pos pp.pos (Nat.succ_pos _)
  have s : L ∣ a*i+b := by
    rw [show a*i+b = (39976960*i+16057267)*(p+1) + p*(2*(2530437*i+1016383)) by
      unfold a b; ring]
    exact dvd_add (Nat.mul_dvd_mul dp (dvd_refl _)) (Nat.mul_dvd_mul (dvd_refl _) sp)
  have t : L.gcd a ∣ b := (Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right L a) i)).mpr ((Nat.gcd_dvd_left _ _).trans s)
  obtain ⟨r,hr⟩ := first_list pp hp mp
  obtain ⟨d,u,h,v⟩ := hr t
  obtain ⟨j,hj,w⟩ := linear hl s hi d u h
  have ok : safe p i := by rw [w]; exact v j hj
  obtain ⟨iq,aq⟩ := second_list pq (hp.trans hpq.le) mq
  have ap := (second_list pp hp (hpq.le.trans mq)).2
  have cp := (pq.coprime_iff_not_dvd.mpr (fun d => hpq.not_ge (Nat.le_of_dvd pp.pos d))).symm
  have g := Nat.dvd_gcd (cp.mul_dvd_of_dvd_of_dvd dp dq) (cp.mul_dvd_of_dvd_of_dvd ap aq)
  have pos : 0 < 39976960*i+16057267 := by omega
  exact ok hi ((Nat.mul_le_mul_left p hpq.le).trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos) g))
    q iq hpq dq sq

private lemma parameter {P W : ℕ}
    (eq : 2530437*P + 1 = 39976960*W) (lt : 22773933*P < 10^21) :
    ∃ i < 1098379, P = 39976960*i+16057267 ∧ W = 2530437*i+1016383 := by
  have d : 2530437*P+1 ≡ 0 [MOD 39976960] := Nat.modEq_zero_iff_dvd.mpr ⟨W,eq⟩
  have k : 2530437*16057267+1 ≡ 0 [MOD 39976960] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨1016383,by omega⟩
  have j : P%39976960 = 16057267%39976960 :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 39976960 2530437 = 1)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (d.trans k.symm))
  rw [Nat.mod_eq_of_lt (by omega : 16057267 < 39976960)] at j
  have h := Nat.mod_add_div P 39976960
  refine ⟨P/39976960, ?_, ?_, ?_⟩ <;> omega

private lemma plus_two {p : ℕ} (pp : p.Prime) (hp : 115 ≤ p) : ∃ a, p+1 = 2*a := by
  obtain ⟨k,h⟩ := pp.odd_of_ne_two (by omega)
  exact ⟨k+1,by omega⟩

private lemma only_one {p q r s t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 115 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (eq : 44974080*((p+1)*(q+1)*(r+1)*(s+1)) = 2*22773933*(p*q*r*s)+t)
    (lt : 22773933*(p*q*r*s) < 10^21) :
    t ≠ 18 := by
  intro te
  have mp := small_first hpq hqr hrs (by rw [eq]; omega)
  have mq : q ≤ 7300 := by
    by_contra! bad
    have v := Nat.mul_le_mul_left 22773933 (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul hp bad.le) (show 7300 ≤ r by omega))
      (show 7300 ≤ s by omega))
    exact (by decide : 10^21 ≤ 22773933*(115*7300*7300*7300)).not_gt (v.trans_lt lt)
  obtain ⟨a,ha⟩ := plus_two pp hp
  obtain ⟨b,hb⟩ := plus_two pq (by omega)
  obtain ⟨c,hc⟩ := plus_two pr (by omega)
  obtain ⟨d,hd⟩ := plus_two ps (by omega)
  rw [ha,hb,hc,hd,show 2*a*(2*b)*(2*c)*(2*d) = 16*(a*b*c*d) by ring] at eq
  have norm : 2530437*(p*q*r*s)+1 = 39976960*(a*b*c*d) := by clear * - eq te; omega
  obtain ⟨i,hi,hP,hW⟩ := parameter norm lt
  apply no_pair pp pq hp mp hpq mq hi
  · rw [← hP,mul_assoc,mul_assoc]; exact dvd_mul_right _ _
  · rw [← hP,mul_assoc,mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · rw [ha,← hW]; exact ⟨b*c*d,by ring⟩
  · rw [ha,hb,← hW]; exact ⟨c*d,by ring⟩

set_option maxHeartbeats 1400000 in
private lemma gap {p q r s d u t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 115 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hd : BaseMultiplier d) (ht : Tail (p*q*r*s) u) (ms : d*u ≤ 4633)
    (cop : Nat.Coprime B (p*q*r*s*u)) (lt : B*d*(p*q*r*s*u) < 10^21)
    (eq : σ 1 (B*d*(p*q*r*s*u)) = 2*(B*d*(p*q*r*s*u))+t) (pos : 0 < t) : 19 ≤ t := by
  have c : Nat.Coprime (B*d) (p*q*r*s*u) := cop.mul_left ((cop.pow_left 2).coprime_dvd_left (by
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
  rw [isMultiplicative_sigma.map_mul_of_coprime c] at eq
  have up : u ≤ 4633 := (Nat.le_mul_of_pos_left _ (show 0 < d by unfold BaseMultiplier at hd; omega)).trans ms
  have bound (g : ℕ) (hg : 19 ≤ g) (hb : g ∣ B) (hs : g ∣ σ 1 (B*d)) : 19 ≤ t := by
    have dw := dvd_mul_of_dvd_left hs (σ 1 (p*q*r*s*u))
    rw [eq] at dw
    have db : g ∣ 2*(B*d*(p*q*r*s*u)) := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb _) _) _
    exact hg.trans (Nat.le_of_dvd pos ((Nat.dvd_add_iff_right db).mpr dw))
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [sigma_1,mul_one B] at eq
    unfold B at eq
    have dv : 18 ∣ t := by clear * - eq; omega
    suffices ne : t ≠ 18 by clear * - dv ne pos; omega
    rcases ht with h|⟨pu,lu,du⟩|h
    · rw [h,mul_one,product_sigma pp pq pr ps hpq hqr hrs] at eq
      rw [h,mul_one,mul_one] at lt
      exact only_one pp pq pr ps hp hpq hqr hrs (by linarith only [eq]) lt
    · clear bound cop ms c lt pos up dv
      have R : σ 1 (p*q*r*s*u)%3 = 0 ∨ σ 1 (p*q*r*s*u)%3 = 2 := by
        simp only [pu.dvd_mul] at du
        rcases du with ((d|d)|d)|d
        · have e := (pp.eq_one_or_self_of_dvd u d).resolve_left pu.ne_one
          rw [e,show p*q*r*s*p = q*r*s*p^2 by ring]
          exact one_square pq pr ps pp (by omega) (by omega) (by omega) hqr hrs
            hpq.ne (hpq.trans hqr).ne ((hpq.trans hqr).trans hrs).ne
        · have e := (pq.eq_one_or_self_of_dvd u d).resolve_left pu.ne_one
          rw [e,show p*q*r*s*q = p*r*s*q^2 by ring]
          exact one_square pp pr ps pq (by omega) (by omega) (by omega) (hpq.trans hqr) hrs
            hpq.ne' hqr.ne (hqr.trans hrs).ne
        · have e := (pr.eq_one_or_self_of_dvd u d).resolve_left pu.ne_one
          rw [e,show p*q*r*s*r = p*q*s*r^2 by ring]
          exact one_square pp pq ps pr (by omega) (by omega) (by omega) hpq (hqr.trans hrs)
            (hpq.trans hqr).ne' hqr.ne' hrs.ne
        · have e := (ps.eq_one_or_self_of_dvd u d).resolve_left pu.ne_one
          rw [e,show p*q*r*s*s = p*q*r*s^2 by ring]
          exact one_square pp pq pr ps (by omega) (by omega) (by omega) hpq hqr
            ((hpq.trans hqr).trans hrs).ne' (hqr.trans hrs).ne' hrs.ne'
      clear * - eq R; omega
    · omega
  · exact bound 21 (by decide) (by decide) (by rw [sigma_23]; decide)
  · exact bound 27 (by decide) (by decide) (by rw [sigma_31]; decide)
  · have hu : u = 1 := by unfold Tail at ht; clear * - ht ms; omega
    rw [hu,mul_one,sigma_529,product_sigma pp pq pr ps hpq hqr hrs] at eq
    have R : ((p+1)*(q+1)*((r+1)*(s+1)))%3 = 0 ∨ ((p+1)*(q+1)*((r+1)*(s+1)))%3 = 1 := by
      rw [Nat.mul_mod]
      rcases successor_pair pp pq hp (by omega) with h|h <;>
        rcases successor_pair pr ps (by omega) (by omega) with v|v <;> rw [h,v] <;> decide
    rw [mul_assoc ((p+1)*(q+1)) (r+1) (s+1)] at eq
    clear * - R eq pos; unfold B at eq; omega
  · exact bound 63 (by decide) (by decide) (by rw [sigma_713]; decide)
  · exact bound 117 (by decide) (by decide) (by rw [sigma_961]; decide)

set_option maxHeartbeats 400000 in
private lemma no_weird {n p q r s a b i j k l : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 115 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (e : n = 3^3*(7^1*(13^2*(23^a*(31^b*(p^i*(q^j*(r^k*s^l))))))))
    (lt : n < 10^21) (weird : n.Weird)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have pos : 0 < n := weird.1.pos
  obtain ⟨c,d,u,ec,cop,ht⟩ := choice pp pq pr ps hp hpq hqr hrs ha hb hi hj hk hl
  let m := 23^c*31^d
  have eqm : n = B*p*q*r*s*(m*u) := e.trans ec
  have div : B*p*q*r*s ∣ n := ⟨m*u,eqm⟩
  have le := Nat.le_of_dvd pos div
  have bp : 0 < B := by decide
  have bot := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp)
    (hp.trans hpq.le)) ((hp.trans hpq.le).trans hqr.le)
  have bound : s ≤ 57000000 := by
    have h := (Nat.mul_le_mul_right s bot).trans_lt (le.trans_lt lt)
    clear * - h; unfold B at h; omega
  have lp : p ≤ 1000000 := by
    by_contra! h
    have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B h.le)
      (h.le.trans hpq.le)) (h.le.trans (hpq.le.trans hqr.le)))
      (h.le.trans (hpq.le.trans (hqr.le.trans hrs.le)))
    exact (show 10^21 ≤ B*1000000*1000000*1000000*1000000 by decide).not_gt (v.trans_lt (le.trans_lt lt))
  have ms : m*u ≤ 4633 := mass (a := 78) pp pq pr ps hp hpq hqr hrs bp coprime_B
    (by rw [show σ 1 B = 44974080 by simpa using sigma_1]; decide)
    (by decide) (by decide) eqm lt prim
  have pu : 0 < u := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero,mul_zero] at eqm; omega)
  have hd : BaseMultiplier m := bounded_multiplier ((Nat.le_mul_of_pos_right _ pu).trans ms)
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t; unfold t; omega
  have low : 19 ≤ t := by
    have ex : n = B*m*(p*q*r*s*u) := by rw [eqm]; ring
    rw [ex] at eq lt
    exact gap pp pq pr ps hp hpq hqr hrs hd ht ms cop lt eq (by clear * - ab t; unfold t; omega)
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
  have reached : Reaches n.divisors t := by
    rcases cost ps (((hp.trans hpq.le).trans hqr.le).trans hrs.le) pos eq eqm ms prim hd ht with
      v|⟨hm,v⟩
    · exact (reach pp pq pr ps hp hpq hqr hrs bp coprime_B base_interval
        le_rfl lp bound t low v).mono (Nat.divisors_subset_of_dvd pos.ne' div)
    · have cp {x : ℕ} (px : x.Prime) (hx : 115 ≤ x) : ¬x ∣ B*23 := by
        rw [px.dvd_mul]
        exact not_or.mpr ⟨coprime_B px hx,fun h => hx.not_gt
          ((Nat.le_of_dvd (by decide) h).trans_lt (by decide))⟩
      have d' : B*23*p*q*r*s ∣ n := ⟨31*u,by rw [eqm,hm]; ring⟩
      exact (reach pp pq pr ps hp hpq hqr hrs (by decide) cp extra_interval
        (by decide) lp bound t low v).mono (Nat.divisors_subset_of_dvd pos.ne' d')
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
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
    ← h₁.2.2.2 rfl,← h₂.2.2.2 rfl,← h₃.2.2.2 rfl]
  exact no_weird pp pq pr ps hp (by omega) (by omega) (by omega)
    h₄.2.2.1 h₅.2.2.1 hi hj hk hl rfl
