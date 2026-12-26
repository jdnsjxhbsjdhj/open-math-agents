import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1

/-! The paired 13,19 and 19,47 branches of @AndrewRegnier's reduction.

A common congruence test handles the two smallest primes in both cases.
For a non-squarefree tail, separately sieve using the divisor sum of
one whole prime power. In either case the remaining excess is a subset
sum of proper divisors by repeated dilation.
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

private lemma quint (a b c d x : ℕ) : 3125*(a*b*c*d*x) ≤ (a+b+c+d+x)^5 := by
  have h (s : ℕ) : 3125*s^4*x ≤ 256*(s+x)^5 := by
    have g (u v : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) : 3125*u^4*v ≤ 256*(u+v)^5 := by
      rw [← sub_nonneg, show 256*(u+v)^5-3125*u^4*v =
        (u-4*v)^2*(256*u^3 + 203*u^2*v + 88*u*v^2 + 16*v^3) by ring]
      positivity
    exact_mod_cast g s x (by positivity) (by positivity)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 256)
  calc
    256*(3125*(a*b*c*d*x)) = 3125*(256*(a*b*c*d))*x := by ring
    _ ≤ 3125*(a+b+c+d)^4*x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (quad a b c d))
    _ ≤ 256*(a+b+c+d+x)^5 := h _


private def qs : List ℕ :=
  [79,83,89,97,101,103,107,109,113,127,131,137,
   139,149,151,157,163,167,173,179,181,191,193,197,
   199,211,223,227,229,233,239,241,251,257,263,269,
   271,277,281,283,293,307,311,313,317,331,337,347,
   349,353,359,367,373,379,383,389,397,401,409,419,
   421,431,433,439,443,449,457,461,463,467,479,487,
   491,499,503,509,521,523,541,547,557,563,569,571,
   577,587,593,599,601,607,613,617,619,631,641,643,
   647,653,659,661,673,677,683,691,701,709,719,727,
   733,739,743,751,757,761,769,773,787,797,809,811,
   821,823,827,829,839,853,857,859,863,877,881,883,
   887,907,911,919,929,937,941,947,953,967,971,977,
   983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,
   1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,
   1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,
   1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,
   1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,
   1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,
   1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,
   1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,
   1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,
   1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,
   1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,
   1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,
   2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,
   2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,
   2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,
   2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,
   2411,2417,2423,2437,2441,2447,2459,2467,2473,2477]

private def allQ : ℕ := 195135263588281111454917815616875436280397059769802452038060502225761731709544508540166551781806880196713593927184634645878091378094391139649582484607577856429110071286680679343728861504463459665835255435515411334142638297827586646782084183009498281373743238921431547176173284190820849449546149473002571575118446777077178834265187852320825126098283674094308900186386481171763532964771758138187320025810074252284710171027193841497764674448383847523647496962508416628883843633557343064085134093779901136647902265981594498407451228296655263641178773211168878356037620378655073935524596731184305883496211922890676577037535111083740698818341130674577848248075645795791037085215488728391752268154112011234475226847182453477002291313043611857487313907973966465297886546763723411131400302103878074838120083327861229165761988644324393735845429121027269089787940071141575767052171132153340796186518091180694870808963488745796306240810133261511513579508804543201750418893217578515861354213742499087891336242926727850833474269509986130634071

private def trial : ℕ := 40729680599249024150621323470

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

private lemma no_small {p : ℕ} (pp : p.Prime) (hp : 75 ≤ p) : p.gcd trial = 1 := by
  have h : ∀ x ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73],
      ¬ p ∣ x := by
    intro x hx h
    have s : ∀ y ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73],
        0 < (y : ℕ) ∧ y < 75 := by decide
    have := Nat.le_of_dvd (s x hx).1 h
    have := (s x hx).2
    omega
  apply pp.coprime_iff_not_dvd.mpr
  rw [show trial = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73].prod by decide]
  intro d
  obtain ⟨x,hx,dx⟩ := hits pp d
  exact h x hx dx

set_option maxRecDepth 18000 in
private lemma second_list {q : ℕ} (hq : q.Prime) (m : 75 ≤ q) (v : q ≤ 2500) :
    q ∈ qs ∧ q ∣ allQ := by
  have cert : ∀ i ∈ List.range 2501, 75 ≤ i → Nat.gcd i trial = 1 → i ∣ allQ := by
    decide +kernel
  have d := cert q (List.mem_range.mpr (by omega)) m (no_small hq m)
  refine ⟨?_,d⟩
  rw [show allQ = qs.prod by decide +kernel] at d
  obtain ⟨x,hx,dx⟩ := hits hq d
  have h : ∀ y ∈ qs, y ≤ 2500 ∧ Nat.gcd y trial = 1 := by decide +kernel
  obtain ⟨a,da⟩ := dx
  have ma : a < 55 := by
    have := Nat.mul_le_mul_right a m
    have := (h x hx).1
    omega
  have sa : a = 1 := by
    have cd : Nat.gcd a trial = 1 := Nat.Coprime.of_dvd_left ⟨q,da.trans (Nat.mul_comm _ _)⟩ (h x hx).2
    have c : ∀ u ∈ List.range 55, Nat.gcd u trial = 1 → u = 1 := by decide +kernel
    exact c a (List.mem_range.mpr ma) cd
  simpa only [da,sa,mul_one] using hx

-- For a fixed excess and prefix, P = M*i+v is the product of the tail
-- primes, and W = A*i+w is the product of their successors divided by the appropriate power of two.
-- Combine p ∣ P and p+1 ∣ 2W modulo p(p+1) before testing q.
private def safe (M v A w K p i : ℕ) : Prop :=
  let P := M*i+v
  let W := A*i+w
  i < K → ¬3 ∣ P → p*p ≤ Nat.gcd P allQ →
    ∀ q ∈ qs, p < q → q ∣ P → ¬ (p+1)*(q+1) ∣ 4*W

private instance (M v A w K p i : ℕ) : Decidable (safe M v A w K p i) := by
  unfold safe; infer_instance

private def valid (M v A w K J p r : ℕ) : Prop :=
  let L := p*(p+1)
  let a := (p+1)*M + 2*p*A
  let b := (p+1)*v + 2*p*w
  let D := L / L.gcd a
  L.gcd a ∣ b → K ≤ J*D ∧ r < D ∧ L ∣ a*r+b ∧
    ∀ j ∈ List.range J, safe M v A w K p (r+D*j)

private instance (M v A w K J p r : ℕ) : Decidable (valid M v A w K J p r) := by
  unfold valid; infer_instance

private def checked (M v A w K J : ℕ) (rows : List (ℕ × ℕ)) :=
  (∀ i ∈ List.range 521, 75 ≤ i → Nat.gcd i trial = 1 → i ∈ rows.map Prod.fst) ∧
  ∀ r ∈ rows, valid M v A w K J r.1 r.2

private instance (M v A w K J : ℕ) (rows : List (ℕ × ℕ)) : Decidable (checked M v A w K J rows) := by
  unfold checked; infer_instance

private lemma linear {a b L r i K J : ℕ} (hl : 0 < L) (h : L ∣ a*i+b)
    (hi : i < K) (d : K ≤ J*(L / L.gcd a)) (hr : r < L / L.gcd a)
    (s : L ∣ a*r+b) : ∃ j ∈ List.range J, i = r + L / L.gcd a * j := by
  let D := L / L.gcd a
  have c : a*i+b ≡ a*r+b [MOD L] := (Nat.modEq_zero_iff_dvd.mpr h).trans
    (Nat.modEq_zero_iff_dvd.mpr s).symm
  have v : i % D = r % D := Nat.ModEq.cancel_left_div_gcd hl
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl b) c)
  rw [Nat.mod_eq_of_lt hr] at v
  refine ⟨i/D,List.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by unfold D; omega)).mpr ?_),?_⟩
  · unfold D; omega
  · simpa only [v] using (Nat.mod_add_div i D).symm

private lemma no_pair {p q i M v A w K J : ℕ} (pp : p.Prime) (pq : q.Prime) (hp : 75 ≤ p)
    (mp : p ≤ 520) (hpq : p < q) (mq : q ≤ 2500)
    {rows : List (ℕ × ℕ)} (hc : checked M v A w K J rows) (hi : i < K)
    (avoid : ¬3 ∣ M*i+v) (dp : p ∣ M*i+v) (dq : q ∣ M*i+v)
    (sp : p+1 ∣ 2*(A*i+w))
    (sq : (p+1)*(q+1) ∣ 4*(A*i+w)) : False := by
  let L := p*(p+1)
  let a := (p+1)*M + 2*p*A
  let b := ((p+1)*v + 2*p*w)
  have hl : 0 < L := Nat.mul_pos pp.pos (Nat.succ_pos _)
  have s : L ∣ a*i+b := by
    rw [show a*i+b = (M*i+v)*(p+1) + p*(2*(A*i+w)) by
      unfold a b; ring]
    exact dvd_add (Nat.mul_dvd_mul dp (dvd_refl _)) (Nat.mul_dvd_mul (dvd_refl _) sp)
  have t : L.gcd a ∣ b := (Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right L a) i)).mpr ((Nat.gcd_dvd_left _ _).trans s)
  obtain ⟨r,hr,e⟩ := List.mem_map.mp (hc.1 p (List.mem_range.mpr (by omega)) hp (no_small pp hp))
  have hx := hc.2 r hr
  rw [e] at hx
  obtain ⟨d,u,h,hv⟩ := hx t
  obtain ⟨j,hj,hw⟩ := linear hl s hi d u h
  have ok : safe M v A w K p i := by rw [hw]; exact hv j hj
  obtain ⟨iq,aq⟩ := second_list pq (hp.trans hpq.le) mq
  have ap := (second_list pp hp (hpq.le.trans mq)).2
  have cp := (pq.coprime_iff_not_dvd.mpr (fun d => hpq.not_ge (Nat.le_of_dvd pp.pos d))).symm
  have g := Nat.dvd_gcd (cp.mul_dvd_of_dvd_of_dvd dp dq) (cp.mul_dvd_of_dvd_of_dvd ap aq)
  have pos : 0 < allQ := by decide
  exact ok hi avoid ((Nat.mul_le_mul_left p hpq.le).trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ pos) g))
    q iq hpq dq sq

private def rows916 : List (ℕ × ℕ) :=
  [(79,145),(83,0),(89,0),(97,0),(101,0),(103,0),
   (107,0),(109,5490),(113,0),(127,5361),(131,0),(137,0),
   (139,0),(149,0),(151,0),(157,3398),(163,833),(167,0),
   (173,0),(179,0),(181,0),(191,0),(193,431),(197,0),
   (199,15065),(211,9945),(223,0),(227,0),(229,4225),(233,0),
   (239,0),(241,9560),(251,0),(257,0),(263,0),(269,0),
   (271,19441),(277,24658),(281,0),(283,4479),(293,0),(307,0),
   (311,0),(313,37061),(317,0),(331,23573),(337,0),(347,0),
   (349,0),(353,0),(359,0),(367,6065),(373,26071),(379,0),
   (383,0),(389,0),(397,60091),(401,0),(409,14240),(419,0),
   (421,22115),(431,0),(433,0),(439,74845),(443,0),(449,0),
   (457,100617),(461,0),(463,10769),(467,0),(479,0),(487,58085),
   (491,0),(499,112965),(503,0),(509,0)]

set_option maxRecDepth 6000 in
private lemma sieve916 : checked 312320000 87655507 9912357 2781995 107672 35 rows916 := by decide +kernel

private def rows918 : List (ℕ × ℕ) :=
  [(79,435),(83,0),(89,0),(97,0),(101,1186),(103,0),
   (107,0),(109,4480),(113,0),(127,7955),(131,2467),(137,2923),
   (139,0),(149,1145),(151,0),(157,10194),(163,2499),(167,0),
   (173,4902),(179,0),(181,0),(191,5811),(193,1293),(197,0),
   (199,5395),(211,7469),(223,0),(227,0),(229,12675),(233,0),
   (239,3835),(241,28680),(251,0),(257,8151),(263,3787),(269,0),
   (271,21467),(277,35471),(281,4845),(283,13437),(293,0),(307,0),
   (311,0),(313,12901),(317,8211),(331,15773),(337,0),(347,9803),
   (349,0),(353,17260),(359,0),(367,18195),(373,8462),(379,0),
   (383,9299),(389,0),(397,22267),(401,8541),(409,42720),(419,0),
   (421,66345),(431,0),(433,0),(439,31375),(443,5435),(449,0),
   (457,92545),(461,0),(463,32307),(467,0),(479,21715),(487,55427),
   (491,32593),(499,89395),(503,0),(509,24170)]

set_option maxRecDepth 6000 in
private lemma sieve918 : checked 312320000 262966521 9912357 8345985 107672 63 rows918 := by decide +kernel

private def rows1729 : List (ℕ × ℕ) :=
  [(79,1425),(83,0),(89,0),(97,0),(101,0),(103,0),
   (107,0),(109,5045),(113,0),(127,0),(131,0),(137,0),
   (139,0),(149,0),(151,0),(157,9012),(163,12267),(167,0),
   (173,0),(179,0),(181,0),(191,0),(193,12338),(197,0),
   (199,14905),(211,12843),(223,0),(227,0),(229,7100),(233,0),
   (239,0),(241,17035),(251,0),(257,0),(263,0),(269,0),
   (271,17009),(277,10633),(281,0),(283,12651),(293,0),(307,0),
   (311,0),(313,12203),(317,0),(331,39569),(337,0),(347,0),
   (349,0),(353,0),(359,0),(367,39553),(373,42764),(379,0),
   (383,0),(389,0),(397,67924),(401,0),(409,19360),(419,0),
   (421,58604),(431,0),(433,0),(439,73905),(443,0),(449,0),
   (457,29651),(461,0),(463,51905),(467,0),(479,0),(487,100869),
   (491,0),(499,27055),(503,0),(509,0)]

set_option maxRecDepth 6000 in
private lemma sieve1729 : checked 1983232000 1604206659 62778261 50780395 893 1 rows1729 := by decide +kernel

private def rows6376 : List (ℕ × ℕ) :=
  [(79,2024),(83,0),(89,0),(97,0),(101,0),(103,0),
   (107,0),(109,5229),(113,0),(127,528),(131,0),(137,0),
   (139,0),(149,0),(151,0),(157,6716),(163,2896),(167,0),
   (173,0),(179,0),(181,0),(191,0),(193,9777),(197,0),
   (199,384),(211,726),(223,0),(227,0),(229,6514),(233,0),
   (239,0),(241,1896),(251,0),(257,0),(263,0),(269,0),
   (271,14528),(277,36058),(281,0),(283,33542),(293,0),(307,0),
   (311,0),(313,25385),(317,0),(331,51122),(337,0),(347,0),
   (349,0),(353,0),(359,0),(367,55504),(373,67874),(379,0),
   (383,0),(389,0),(397,16142),(401,0),(409,43814),(419,0),
   (421,33021),(431,0),(433,0),(439,73044),(443,0),(449,0),
   (457,61539),(461,0),(463,25064),(467,0),(479,0),(487,40008),
   (491,0),(499,2934),(503,0),(509,0)]

set_option maxRecDepth 6000 in
private lemma sieve6376 : checked 2187020800 1051209301 69386499 33351184 2197 1 rows6376 := by decide +kernel

private def rows6378 : List (ℕ × ℕ) :=
  [(79,2913),(83,0),(89,0),(97,0),(101,354),(103,0),
   (107,0),(109,3698),(113,0),(127,1585),(131,1751),(137,775),
   (139,0),(149,2328),(151,0),(157,7746),(163,8689),(167,0),
   (173,2055),(179,0),(181,0),(191,5073),(193,10611),(197,0),
   (199,1153),(211,2179),(223,0),(227,0),(229,19543),(233,0),
   (239,8433),(241,5689),(251,0),(257,7028),(263,1861),(269,0),
   (271,6729),(277,31169),(281,7002),(283,20255),(293,0),(307,0),
   (311,0),(313,27015),(317,4299),(331,43475),(337,0),(347,14293),
   (349,0),(353,18811),(359,0),(367,31457),(373,64121),(379,0),
   (383,15025),(389,0),(397,48427),(401,6684),(409,47598),(419,0),
   (421,10233),(431,0),(433,0),(439,25973),(443,11351),(449,0),
   (457,79965),(461,0),(463,75193),(467,0),(479,18513),(487,1197),
   (491,20661),(499,8803),(503,0),(509,37193)]

set_option maxRecDepth 6000 in
private lemma sieve6378 : checked 2187020800 966607103 69386499 30667053 2197 2 rows6378 := by decide +kernel

private def rows1 : List (ℕ × ℕ) :=
  [(79,1428),(83,0),(89,0),(97,0),(101,0),(103,0),
   (107,0),(109,3208),(113,0),(127,6228),(131,0),(137,0),
   (139,0),(149,0),(151,0),(157,7251),(163,3776),(167,0),
   (173,0),(179,0),(181,0),(191,0),(193,11418),(197,0),
   (199,8908),(211,4536),(223,0),(227,0),(229,26003),(233,0),
   (239,0),(241,6178),(251,0),(257,0),(263,0),(269,0),
   (271,13044),(277,115),(281,0),(283,21510),(293,0),(307,0),
   (311,0),(313,13493),(317,0),(331,21824),(337,0),(347,0),
   (349,0),(353,0),(359,0),(367,22300),(373,66645),(379,0),
   (383,0),(389,0),(397,32475),(401,0),(409,31738),(419,0),
   (421,17447),(431,0),(433,0),(439,96048),(443,0),(449,0),
   (457,2940),(461,0),(463,39108),(467,0),(479,0),(487,29964),
   (491,0),(499,88808),(503,0),(509,0)]

set_option maxRecDepth 6000 in
private lemma sieve1 : checked 49971200 644007 3169257 40844 701585 223 rows1 := by decide +kernel

private def rows476 : List (ℕ × ℕ) :=
  [(79,1633),(83,0),(89,0),(97,0),(101,0),(103,0),
   (107,0),(109,398),(113,0),(127,7777),(131,0),(137,0),
   (139,0),(149,0),(151,0),(157,724),(163,4833),(167,0),
   (173,0),(179,0),(181,0),(191,0),(193,14190),(197,0),
   (199,15813),(211,8941),(223,0),(227,0),(229,9218),(233,0),
   (239,0),(241,12476),(251,0),(257,0),(263,0),(269,0),
   (271,33217),(277,32464),(281,0),(283,34157),(293,0),(307,0),
   (311,0),(313,21752),(317,0),(331,51401),(337,0),(347,0),
   (349,0),(353,0),(359,0),(367,11265),(373,59006),(379,0),
   (383,0),(389,0),(397,33009),(401,0),(409,51163),(419,0),
   (421,16507),(431,0),(433,0),(439,6833),(443,0),(449,0),
   (457,22084),(461,0),(463,41961),(467,0),(479,0),(487,52865),
   (491,0),(499,55263),(503,0),(509,0)]

set_option maxRecDepth 6000 in
private lemma sieve476 : checked 7049062400 1624666627 446865237 102993419 106 1 rows476 := by decide +kernel

private def rows478 : List (ℕ × ℕ) :=
  [(79,1739),(83,0),(89,0),(97,0),(101,82),(103,0),
   (107,0),(109,1194),(113,0),(127,7075),(131,457),(137,3021),
   (139,0),(149,414),(151,0),(157,2172),(163,1133),(167,0),
   (173,951),(179,0),(181,0),(191,5987),(193,5128),(197,0),
   (199,7639),(211,4457),(223,0),(227,0),(229,1319),(233,0),
   (239,8619),(241,8267),(251,0),(257,604),(263,7475),(269,0),
   (271,25939),(277,20386),(281,0),(283,22099),(293,0),(307,0),
   (311,0),(313,16115),(317,1595),(331,44311),(337,0),(347,17713),
   (349,0),(353,6394),(359,0),(367,33795),(373,37516),(379,0),
   (383,2275),(389,0),(397,20024),(401,16004),(409,69644),(419,0),
   (421,49521),(431,0),(433,0),(439,20499),(443,16815),(449,0),
   (457,66252),(461,0),(463,18467),(467,0),(479,29859),(487,39767),
   (491,20977),(499,41039),(503,0),(509,27979)]

set_option maxRecDepth 6000 in
private lemma sieve478 : checked 7049062400 4873999881 446865237 308980257 106 1 rows478 := by decide +kernel

private def rows361 : List (ℕ × ℕ) :=
  [(79,1074),(83,0),(89,0),(97,0),(101,0),(103,0),
   (107,0),(109,1484),(113,0),(127,2594),(131,0),(137,0),
   (139,0),(149,0),(151,0),(157,5620),(163,5810),(167,0),
   (173,0),(179,0),(181,0),(191,0),(193,18652),(197,0),
   (199,14754),(211,554),(223,0),(227,0),(229,18179),(233,0),
   (239,0),(241,3860),(251,0),(257,0),(263,0),(269,0),
   (271,4026),(277,10097),(281,0),(283,29876),(293,0),(307,0),
   (311,0),(313,45205),(317,0),(331,40342),(337,0),(347,0),
   (349,0),(353,0),(359,0),(367,55554),(373,4553),(379,0),
   (383,0),(389,0),(397,48488),(401,0),(409,22989),(419,0),
   (421,59860),(431,0),(433,0),(439,87174),(443,0),(449,0),
   (457,7088),(461,0),(463,104938),(467,0),(479,0),(487,92978),
   (491,0),(499,123904),(503,0),(509,0)]

set_option maxRecDepth 6000 in
private lemma sieve361 : checked 18089574400 16234412687 1144101777 1026769342 6 1 rows361 := by decide +kernel

private def rows893 : List (ℕ × ℕ) :=
  [(79,2589),(83,0),(89,0),(97,0),(101,0),(103,0),
   (107,0),(109,4544),(113,0),(127,0),(131,0),(137,0),
   (139,0),(149,0),(151,0),(157,4973),(163,4485),(167,0),
   (173,0),(179,0),(181,0),(191,0),(193,3076),(197,0),
   (199,9069),(211,6071),(223,0),(227,0),(229,24054),(233,0),
   (239,0),(241,10099),(251,0),(257,0),(263,0),(269,0),
   (271,21461),(277,9312),(281,0),(283,37921),(293,0),(307,0),
   (311,0),(313,29276),(317,0),(331,14599),(337,0),(347,0),
   (349,0),(353,0),(359,0),(367,6045),(373,17568),(379,0),
   (383,0),(389,0),(397,30320),(401,0),(409,74554),(419,0),
   (421,71755),(431,0),(433,0),(439,95349),(443,0),(449,0),
   (457,20673),(461,0),(463,31581),(467,0),(479,0),(487,78629),
   (491,0),(499,1219),(503,0),(509,0)]

set_option maxRecDepth 6000 in
private lemma sieve893 : checked 44761546240 1796189939 2830146501 113568031 1 1 rows893 := by decide +kernel

private lemma parameter {P W C M v A w e K : ℕ}
    (eq : A*P+e = M*W) (lt : C*P < 10^21)
    (cm : Nat.gcd M A = 1) (mp : 0 < M) (cong : A*v+e=M*w) (vr : v < M)
    (limit : 10^21 ≤ C*(M*K)) : ∃ i < K, P = M*i+v ∧ W = A*i+w := by
  have d : A*P+e ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ⟨W,eq⟩
  have g : A*v+e ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ⟨w,cong⟩
  have j : P%M = v%M := Nat.ModEq.cancel_left_of_coprime cm
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl e) (d.trans g.symm))
  rw [Nat.mod_eq_of_lt vr] at j
  have h := Nat.mod_add_div P M
  rw [j,add_comm] at h
  refine ⟨P/M,?_,h.symm,?_⟩
  · by_contra! l
    have low := (Nat.mul_le_mul_left M l).trans (Nat.mul_div_le P M)
    exact limit.not_gt ((Nat.mul_le_mul_left C low).trans_lt lt)
  · apply Nat.eq_of_mul_eq_mul_left mp
    rw [← eq]
    calc
      A*P+e = A*(M*(P/M)+v)+e := by rw [h]
      _ = M*(A*(P/M))+(A*v+e) := by ring
      _ = M*(A*(P/M)+w) := by rw [cong]; ring

private lemma plus_two {p : ℕ} (pp : p.Prime) (hp : 47 ≤ p) : ∃ a, p+1 = 2*a := by
  obtain ⟨k,h⟩ := pp.odd_of_ne_two (by omega)
  exact ⟨k+1,by omega⟩


-- The multiplier p need not be coprime to b. The remainder i is below
-- 2p, so only p itself can collide with a scaled divisor. If it was
-- used, move it into the quotient before choosing the scaled subset.
private lemma rescale {b p H : ℕ} (bp : 0 < b) (lp : 19 ≤ p)
    (room : 19*p + 19 ≤ H) (cov : Covers b.divisors 19 H) :
    Covers (b*p).divisors 19 (H*p) := by
  intro t low high
  have pos : 0 < p := by omega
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
  have lt : i < 2*p := by
    have := Nat.mod_lt (t-19) pos
    unfold i
    omega
  obtain ⟨T,hT,small,miss,k,kl,ku,eqk⟩ : ∃ T ⊆ b.divisors, (∑ d ∈ T, d) < 2*p ∧ p ∉ T ∧
      ∃ k, 19 ≤ k ∧ k ≤ H ∧ (∑ d ∈ T, d) + p*k = t := by
    by_cases used : p ∈ U
    · have e := sum_erase_add _ (fun d : ℕ => d) used
      have bound : j+1 ≤ H := by
        apply Nat.le_of_mul_le_mul_left _ pos
        rw [Nat.mul_succ,mul_comm p H]
        omega
      exact ⟨U.erase p,(erase_subset p U).trans hU,by omega,notMem_erase _ _,
        j+1,by omega,bound,by rw [Nat.mul_succ]; omega⟩
    · exact ⟨U,hU,by omega,used,j,jlo,jhi,by rw [eU]; exact eq⟩
  obtain ⟨V,hV,eV⟩ := cov k kl ku
  have disj : Disjoint T (V.image (p * ·)) := by
    apply disjoint_left.mpr
    intro d h₁ h₂
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h₂
    have h := (single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) h₁).trans_lt small
    rw [mul_comm 2] at h
    have rpos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (hV hr)).1 bp
    have := Nat.lt_of_mul_lt_mul_left h
    rw [show r = 1 by omega,mul_one] at h₁
    exact miss h₁
  refine ⟨T ∪ V.image (p * ·),union_subset (hT.trans sb) ?_,?_⟩
  · intro d hd
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
    rw [mul_comm p r]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp (hV hr)).1
      (dvd_refl p),(Nat.mul_pos bp pos).ne'⟩
  · rw [sum_union disj,sum_image (by exact fun _ _ _ _ e => Nat.mul_left_cancel pos e),
      ← mul_sum,eV,eqk]


namespace FiveTail

private def seed : List ℕ := [1,3,7,9,13,19,21,27,39,49,57,63]

private def B : ℕ := 27*49*13*19

private def more : List ℕ :=
  [91,117,133,147,171,189,247,273,351,399,441,513,
   637,741,819,931,1197,1323,1729,1911,2223,2457,2793,3591,
   5187,5733,6669,8379,12103,15561,17199,25137,36309,46683,108927]

private lemma base_interval (t : ℕ) (ht : t ≤ 311000) (low : 19 ≤ t ∨ (t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 15 ∧ t ≠ 18)) :
    Reaches B.divisors t := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have dvd : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
  have long : 311000 ≤ chain 19 289 more := by decide +kernel
  have cert : ((mask seed ||| 2^2 ||| 2^5 ||| 2^6 ||| 2^15 ||| 2^18) &&& (2^290-1)) = 2^290-1 := by
    decide +kernel
  have sub : (more ++ seed).toFinset ⊆ B.divisors := by
    exact fun d h => Nat.mem_divisors.mpr ⟨dvd d (List.mem_toFinset.mp h),by decide⟩
  have hseed (u : ℕ) (hu : u ≤ 289) (hl : 19 ≤ u ∨ (u ≠ 2 ∧ u ≠ 5 ∧ u ≠ 6 ∧ u ≠ 15 ∧ u ≠ 18)) :
      Reaches seed.toFinset u := by
    apply mask_sound _ (List.nodup_append.mp hd).2.1
    have bit := congrArg (fun n : ℕ => n.testBit u) cert
    have h : u < 290 := by omega
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,
      decide_eq_true h,Bool.and_true,Bool.or_eq_true,decide_eq_true_eq] at bit
    rcases bit with ((((yes|e)|e)|e)|e)|e <;> first | exact yes | omega
  by_cases small : t ≤ 289
  · exact (hseed t small low).mono (fun _ h => sub (List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_toFinset.mp h))))
  have h : Covers seed.toFinset 19 289 := fun u l r => hseed u r (.inl l)
  exact (grow 19 289 seed more hd h (by decide) t (by omega) (ht.trans long)).mono sub

-- Dilation gives disjoint blocks, since the new prime does not divide the old product.
private lemma sigma_base : σ 1 B = 638400 := by
  unfold B
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (27*49*13) 19),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (27*49) 13),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 27 49),
    sigma_prime (by decide : Nat.Prime 13),sigma_prime (by decide : Nat.Prime 19),
    show 27 = 3^3 by rfl,show 49 = 7^2 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
  norm_num [sum_range_succ]

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 99 ≤ p) : ¬p ∣ B := by
  unfold B
  rw [show 27 = 3^3 by rfl,show 49 = 7^2 by rfl]
  simp only [hp.dvd_mul]
  rintro (((h|h)|h)|h)
  · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0 < 7) (hp.dvd_of_dvd_pow h); omega
  all_goals have := Nat.le_of_dvd (by decide) h; omega

private lemma amgm {p q r s z a : ℕ}
    (h : a*(p*q*r*s+p*q*r*z+p*q*s*z+p*r*s*z+q*r*s*z) < p*q*r*s*z) :
    (5*a)^5 < p*q*r*s*z := by
  let t := p*q*r*s*z
  let u := p*q*r*s+p*q*r*z+p*q*s*z+p*r*s*z+q*r*s*z
  have ag : 3125*t^4 ≤ u^5 := by
    unfold u t
    convert quint (p*q*r*s) (p*q*r*z) (p*q*s*z) (p*r*s*z) (q*r*s*z) using 1
    ring
  have lt : (5*a)^5*t^4 < t*t^4 := by
    calc
      (5*a)^5*t^4 = a^5*(3125*t^4) := by ring
      _ ≤ a^5*u^5 := Nat.mul_le_mul_left _ ag
      _ = (a*u)^5 := by rw [mul_pow]
      _ < t^5 := Nat.pow_lt_pow_left h (by decide)
      _ = t*t^4 := by ring
  exact Nat.lt_of_mul_lt_mul_right lt

-- For a deficient product C*p*q*r*s*z the reciprocal sum is less than
-- the relative shortfall of the prefix divisor sum from 2*C.
private lemma mass {C a L p q r s z n m : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (pz : z.Prime) (hp : 99 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 99 ≤ x → ¬x ∣ C)
    (weight : 2*C*a ≤ σ 1 C*(a+1)) (limit : 10^21 ≤ C*(5*a)^5*(L+1))
    (lp : 0 < L) (eq : n = C*p*q*r*s*z*m) (lt : n < 10^21)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : m ≤ L := by
  by_contra! bad
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have pz' := pz.pos
  have d := proper prim (show C*p*q*r*s*z ∣ n from ⟨m,eq⟩)
    (by rw [eq]; exact lt_mul_of_one_lt_right (by positivity) (by omega))
  have c₁ := (pp.coprime_iff_not_dvd.mpr (cp pp hp)).symm
  have c₂ := (pq.coprime_iff_not_dvd.mpr (extend pq pp hpq (cp pq (by omega)))).symm
  have c₃ := (pr.coprime_iff_not_dvd.mpr (extend pr pq hqr
    (extend pr pp (by omega) (cp pr (by omega))))).symm
  have c₄ := (ps.coprime_iff_not_dvd.mpr (extend ps pr hrs (extend ps pq (by omega)
    (extend ps pp (by omega) (cp ps (by omega)))))).symm
  have c₅ := (pz.coprime_iff_not_dvd.mpr (extend pz ps hsz (extend pz pr (by omega)
    (extend pz pq (by omega) (extend pz pp (by omega) (cp pz (by omega))))))).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime c₅,sigma_prime pz,
    isMultiplicative_sigma.map_mul_of_coprime c₄,sigma_prime ps,
    isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime pr,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pq,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp] at d
  have lower : a*(p*q*r*s+p*q*r*z+p*q*s*z+p*r*s*z+q*r*s*z) < p*q*r*s*z := by
    suffices 2*C*(a*(p*q*r*s+p*q*r*z+p*q*s*z+p*r*s*z+q*r*s*z)) < 2*C*(p*q*r*s*z) from
      Nat.lt_of_mul_lt_mul_left this
    have ex : p*q*r*s*z+(p*q*r*s+p*q*r*z+p*q*s*z+p*r*s*z+q*r*s*z) ≤ (p+1)*(q+1)*(r+1)*(s+1)*(z+1) := by
      clear * - p q r s z
      ring_nf
      omega
    have h := Nat.mul_le_mul weight ex
    have v := Nat.mul_lt_mul_of_pos_right d (Nat.succ_pos a)
    linarith only [h,v]
  have aux := Nat.mul_le_mul (Nat.mul_le_mul_left C (amgm lower).le) bad
  rw [eq,show C*p*q*r*s*z = C*(p*q*r*s*z) by ring] at lt
  exact lt.not_ge (limit.trans aux)


private lemma reach {p q r s z : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (pz : z.Prime) (hp : 99 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (small : p ≤ 10000) (smallR : r ≤ 1000000) (smallS : z ≤ 32000000) (t : ℕ) (ht : t ≤ 311000*p*q*r*s*z) (dv : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 15 ∧ t ≠ 18) :
    Reaches (B*p*q*r*s*z).divisors t := by
  have bp : 0 < B := by decide
  have pos := pp.pos
  have poq := pq.pos
  have por := pr.pos
  have pos' := ps.pos
  have poz := pz.pos
  by_cases low : t ≤ 311000
  · exact (base_interval t low (.inr dv)).mono (Nat.divisors_subset_of_dvd (by positivity)
      (by simp only [mul_assoc]; exact dvd_mul_right _ _))
  have np := coprime_B pp hp
  have nq := extend pq pp hpq (coprime_B pq (by omega))
  have nr := extend pr pq hqr (extend pr pp (by omega) (coprime_B pr (by omega)))
  have ns := extend ps pr hrs (extend ps pq (by omega) (extend ps pp
    (by omega) (coprime_B ps (by omega))))
  have nz := extend pz ps hsz (extend pz pr (by omega) (extend pz pq (by omega)
    (extend pz pp (by omega) (coprime_B pz (by omega)))))
  have a : Covers B.divisors 19 311000 := fun u l h => base_interval u h (.inl l)
  have b := dilate bp pp np (by omega) a
  have c := dilate (by positivity) pq nq (by omega) b
  have lq := Nat.le_mul_of_pos_right (311000*p) poq
  have d := dilate (by positivity) pr nr (by omega) c
  have lr := Nat.le_mul_of_pos_right (311000*p*q) por
  have lo : 311000*99*99*99 ≤ 311000*p*q*r :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) (hp.trans hpq.le)) ((hp.trans hpq.le).trans hqr.le)
  have e := dilate (by positivity) ps ns (by omega) d
  have ls := Nat.le_mul_of_pos_right (311000*p*q*r) pos'
  exact dilate (by positivity) pz nz (by omega) e t (by omega) ht


private def factor (a b c : ℕ) := 7^a*13^b*19^c

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => geom p n + p^(n+1)

private lemma geom_eq (p n : ℕ) : geom p n = ∑ i ∈ range (n+1), p^i := by
  induction n with
  | zero => simp [geom]
  | succ n ih => rw [geom,ih,← sum_range_succ]

private def total (a b c : ℕ) := 40*geom 7 (2+a)*geom 13 (1+b)*geom 19 (1+c)

private lemma prefix_sigma (a b c : ℕ) : σ 1 (B*factor a b c) = total a b c := by
  have h₁ := (show Nat.Coprime 27 7 by decide).pow_right (2+a)
  have h₂ := ((show Nat.Coprime 27 13 by decide).mul_left
    ((show Nat.Coprime 7 13 by decide).pow_left (2+a))).pow_right (1+b)
  have h₃ := (((show Nat.Coprime 27 19 by decide).mul_left
    ((show Nat.Coprime 7 19 by decide).pow_left (2+a))).mul_left
    ((show Nat.Coprime 13 19 by decide).pow_left (1+b))).pow_right (1+c)
  rw [show B*factor a b c = 27*7^(2+a)*13^(1+b)*19^(1+c) by unfold B factor; ring,
    isMultiplicative_sigma.map_mul_of_coprime h₃,isMultiplicative_sigma.map_mul_of_coprime h₂,
    isMultiplicative_sigma.map_mul_of_coprime h₁,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 19),show 27 = 3^3 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  unfold total
  simp only [geom_eq]
  rw [show (∑ i ∈ range (3+1), 3^i : ℕ) = 40 by decide]

private lemma exceptions {a b c t : ℕ} (m : factor a b c ≤ 7492)
    (g : Nat.gcd (2*(B*factor a b c)) (total a b c) ∣ t) (gap : t ∈ [2,5,6,15,18]) :
    ((t = 6 ∧ B*factor a b c = 29737071 ∧ total a b c = 58560000) ∨
      (t = 18 ∧ B*factor a b c = 29737071 ∧ total a b c = 58560000) ∨
      (t = 18 ∧ B*factor a b c = 565004349 ∧ total a b c = 1115568000) ∨
      (t = 6 ∧ B*factor a b c = 208159497 ∧ total a b c = 410066400) ∨
      (t = 18 ∧ B*factor a b c = 208159497 ∧ total a b c = 410066400)) := by
  have cert : ∀ x ∈ List.range 6, ∀ y ∈ List.range 5, ∀ z ∈ List.range 4,
      factor x y z ≤ 7492 → ∀ v ∈ [2,5,6,15,18], Nat.gcd (2*(B*factor x y z)) (total x y z) ∣ v →
      ((v = 6 ∧ B*factor x y z = 29737071 ∧ total x y z = 58560000) ∨
      (v = 18 ∧ B*factor x y z = 29737071 ∧ total x y z = 58560000) ∨
      (v = 18 ∧ B*factor x y z = 565004349 ∧ total x y z = 1115568000) ∨
      (v = 6 ∧ B*factor x y z = 208159497 ∧ total x y z = 410066400) ∨
      (v = 18 ∧ B*factor x y z = 208159497 ∧ total x y z = 410066400)) := by decide +kernel
  have ma : a < 6 := by
    by_contra! e
    exact (show ¬7^6 ≤ (7492 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      (((Nat.le_mul_of_pos_right _ (by positivity : 0 < 13^b)).trans
        (Nat.le_mul_of_pos_right _ (by positivity : 0 < 19^c))).trans m))
  have mb : b < 5 := by
    by_contra! e
    exact (show ¬13^5 ≤ (7492 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      (((Nat.le_mul_of_pos_left _ (by positivity : 0 < 7^a)).trans
        (Nat.le_mul_of_pos_right _ (by positivity : 0 < 19^c))).trans m))
  have mc : c < 4 := by
    by_contra! e
    exact (show ¬19^4 ≤ (7492 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 7^a*13^b)).trans m))
  exact cert a (List.mem_range.mpr ma) b (List.mem_range.mpr mb) c (List.mem_range.mpr mc) m t gap g

private lemma product_sigma {p q r s z : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (pz : z.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z) :
    σ 1 (p*q*r*s*z) = (p+1)*(q+1)*(r+1)*(s+1)*(z+1) := by
  have c₁ := (Nat.coprime_primes pp pq).mpr hpq.ne
  have c₂ := ((Nat.coprime_primes pp pr).mpr (hpq.trans hqr).ne).mul_left
    ((Nat.coprime_primes pq pr).mpr hqr.ne)
  have c₃ := (((Nat.coprime_primes pp ps).mpr ((hpq.trans hqr).trans hrs).ne).mul_left
    ((Nat.coprime_primes pq ps).mpr (hqr.trans hrs).ne)).mul_left
    ((Nat.coprime_primes pr ps).mpr hrs.ne)
  have c₄ := ((((Nat.coprime_primes pp pz).mpr (by omega)).mul_left
    ((Nat.coprime_primes pq pz).mpr (by omega))).mul_left
    ((Nat.coprime_primes pr pz).mpr (by omega))).mul_left
    ((Nat.coprime_primes ps pz).mpr hsz.ne)
  rw [isMultiplicative_sigma.map_mul_of_coprime c₄,sigma_prime pz,
    isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime ps,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pr,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp,sigma_prime pq]

private lemma obstruct {p q r s z C S t g e M v A w K J : ℕ} {rows : List (ℕ × ℕ)}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime) (pz : z.Prime) (hp : 99 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (eq : S*((p+1)*(q+1)*(r+1)*(s+1)*(z+1)) = 2*C*(p*q*r*s*z)+t) (lt : C*(p*q*r*s*z) < 10^21)
    (lower : 29737071 ≤ C) (cm : Nat.gcd M A = 1) (mp : 0 < M) (cong : A*v+e=M*w) (vr : v < M)
    (limit : 10^21 ≤ C*(M*K)) (cert : checked M v A w K J rows)
    (hg : 0 < g) (te : t = g*e) (ca : 2*C = g*A) (sm : 32*S = g*M) : False := by
  have up : p ≤ 520 := by
    by_contra! h
    have lq : 521 ≤ q := Nat.le_trans h hpq.le
    have lr := lq.trans hqr.le
    have ls := lr.trans hrs.le
    have low := Nat.mul_le_mul lower (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h lq) lr) ls) (ls.trans hsz.le))
    exact (show ¬(29737071 : ℕ)*(521*521*521*521*521) < 10^21 by decide) (low.trans_lt lt)
  have uq : q ≤ 2500 := by
    by_contra! h
    have lr : 2501 ≤ r := Nat.le_trans h hqr.le
    have ls := lr.trans hrs.le
    have low := Nat.mul_le_mul lower (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul hp h) lr) ls) (ls.trans hsz.le))
    exact (show ¬(29737071 : ℕ)*(99*2501*2501*2501*2501) < 10^21 by decide) (low.trans_lt lt)
  obtain ⟨x,hx⟩ := plus_two pp (by omega)
  obtain ⟨y,hy⟩ := plus_two pq (by omega)
  obtain ⟨l,hl⟩ := plus_two pr (by omega)
  obtain ⟨u,hu⟩ := plus_two ps (by omega)
  obtain ⟨k,hk⟩ := plus_two pz (by omega)
  rw [hx,hy,hl,hu,hk,ca,te] at eq
  have norm : A*(p*q*r*s*z)+e = M*(x*y*l*u*k) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    linarith only [eq,congrArg (· * (x*y*l*u*k)) sm]
  obtain ⟨i,hi,hP,hW⟩ := parameter norm lt cm mp cong vr limit
  have avoid : ¬3 ∣ p*q*r*s*z := by
    have c (x : ℕ) (px : x.Prime) (hx : 99 ≤ x) : ¬3 ∣ x := by
      intro d
      rcases (Nat.dvd_prime px).mp d with h|h <;> omega
    simp only [(by decide : Nat.Prime 3).dvd_mul]
    exact fun bad => by
      rcases bad with (((b|b)|b)|b)|b
      · exact c p pp hp b
      · exact c q pq (by omega) b
      · exact c r pr (by omega) b
      · exact c s ps (by omega) b
      · exact c z pz (by omega) b
  rw [hP] at avoid
  apply no_pair pp pq (by omega) up hpq uq cert hi avoid
  · rw [← hP]; simp only [mul_assoc]; exact dvd_mul_right _ _
  · rw [← hP]; simp only [mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · rw [hx,← hW]; exact ⟨y*l*u*k,by ring⟩
  · rw [hx,hy,← hW]; exact ⟨l*u*k,by ring⟩

set_option maxHeartbeats 800000 in
private lemma no_gap {p q r s z a b c u t : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (pz : z.Prime) (hp : 99 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (hu : u = 1 ∨ 99 ≤ u) (ms : factor a b c*u ≤ 7492)
    (cop : Nat.Coprime (B*factor a b c) (p*q*r*s*z*u))
    (eq : σ 1 (B*factor a b c*(p*q*r*s*z*u)) = 2*(B*factor a b c*(p*q*r*s*z*u))+t)
    (lt : B*factor a b c*(p*q*r*s*z*u) < 10^21) : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 15 ∧ t ≠ 18 := by
  by_contra! bad
  rw [isMultiplicative_sigma.map_mul_of_coprime cop,prefix_sigma] at eq
  have dg : Nat.gcd (2*(B*factor a b c)) (total a b c) ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left
      (Nat.gcd_dvd_left (2*(B*factor a b c)) (total a b c)) (p*q*r*s*z*u))).mpr
    rw [mul_assoc 2,← eq]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have h := (Nat.le_mul_of_pos_right _ (show 0 < u by omega)).trans ms
  have cases := exceptions h dg (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  have force : 91 ≤ factor a b c := by
    clear * - cases
    unfold B at cases
    omega
  have e : u = 1 := by
    by_contra e
    have mu := (Nat.mul_le_mul force (show 99 ≤ u by omega)).trans ms
    exact absurd mu (by decide)
  rw [e,mul_one,product_sigma pp pq pr ps pz hpq hqr hrs hsz,← mul_assoc 2] at eq
  rw [e,mul_one] at lt
  rcases cases with ⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩
  · rw [f,g,et] at eq
    rw [f] at lt
    exact obstruct pp pq pr ps pz hp hpq hqr hrs hsz eq lt (by decide)
      (M := 312320000) (A := 9912357) (v := 87655507) (w := 2781995) (K := 107672) (g := 6) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) sieve916
      (by decide) (by decide) (by decide) (by decide)
  · rw [f,g,et] at eq
    rw [f] at lt
    exact obstruct pp pq pr ps pz hp hpq hqr hrs hsz eq lt (by decide)
      (M := 312320000) (A := 9912357) (v := 262966521) (w := 8345985) (K := 107672) (g := 6) (e := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) sieve918
      (by decide) (by decide) (by decide) (by decide)
  · rw [f,g,et] at eq
    rw [f] at lt
    exact obstruct pp pq pr ps pz hp hpq hqr hrs hsz eq lt (by decide)
      (M := 1983232000) (A := 62778261) (v := 1604206659) (w := 50780395) (K := 893) (g := 18) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) sieve1729
      (by decide) (by decide) (by decide) (by decide)
  · rw [f,g,et] at eq
    rw [f] at lt
    exact obstruct pp pq pr ps pz hp hpq hqr hrs hsz eq lt (by decide)
      (M := 2187020800) (A := 69386499) (v := 1051209301) (w := 33351184) (K := 2197) (g := 6) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) sieve6376
      (by decide) (by decide) (by decide) (by decide)
  · rw [f,g,et] at eq
    rw [f] at lt
    exact obstruct pp pq pr ps pz hp hpq hqr hrs hsz eq lt (by decide)
      (M := 2187020800) (A := 69386499) (v := 966607103) (w := 30667053) (K := 2197) (g := 6) (e := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) sieve6378
      (by decide) (by decide) (by decide) (by decide)

private lemma bound_by_power {u n t m p q r s z k e : ℕ} (pos : 0 < n)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (eq : σ 1 n = 2*n+t)
    (eqm : n = B*p*q*r*s*z*m) (pk : k.Prime) (ep : 0 < e) (dvd : k^e ∣ n)
    (cost : 2*B*m ≤ u*k^e) : t ≤ u*p*q*r*s*z := by
  have lt := excess_bound pos pk ep dvd prim
  rw [eq] at lt
  have h : t ≤ 2*(n/k^e) := by clear * - lt; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pk.pos e)
  calc
    t*k^e ≤ (2*(n/k^e))*k^e := Nat.mul_le_mul_right _ h
    _ = 2*B*m*(p*q*r*s*z) := by rw [mul_assoc,Nat.div_mul_cancel dvd,eqm]; ring
    _ ≤ u*k^e*(p*q*r*s*z) := Nat.mul_le_mul_right _ cost
    _ = u*p*q*r*s*z*k^e := by ring

private lemma tail_split {x : ℕ} (hp : 99 ≤ x) (a : ℕ) : x^a = 1 ∨ 99 ≤ x^a := by
  cases a with
  | zero => exact Or.inl (pow_zero _)
  | succ a => exact Or.inr (hp.trans (Nat.le_self_pow (by omega) _))

private lemma tail_mul {x y : ℕ} (h : x = 1 ∨ 99 ≤ x) (k : y = 1 ∨ 99 ≤ y) :
    x*y = 1 ∨ 99 ≤ x*y := by
  rcases h with rfl|h
  · simpa only [one_mul] using k
  exact Or.inr (h.trans (Nat.le_mul_of_pos_right _ (by omega)))

private lemma tail_coprime {p : ℕ} (pp : p.Prime) (hp : 99 ≤ p) (a b c : ℕ) :
    Nat.Coprime (B*factor a b c) p := by
  apply (pp.coprime_iff_not_dvd.mpr ?_).symm
  unfold factor
  simp only [pp.dvd_mul]
  rintro (h|(h|h)|h)
  · exact coprime_B pp hp h
  · have := Nat.le_of_dvd (by decide : 0 < 7) (pp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0 < 13) (pp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0 < 19) (pp.dvd_of_dvd_pow h); omega

set_option maxHeartbeats 1000000 in
private lemma no_weird {n p q r s z a b c i j k l o : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (pz : z.Prime) (hp : 99 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hi : 0 < i) (hj : 0 < j)
    (hk : 0 < k) (hl : 0 < l) (ho : 0 < o)
    (en : n = 3^3*(7^a*(13^b*(19^c*(p^i*(q^j*(r^k*(s^l*z^o))))))))
    (lt : n < 10^21) (weird : n.Weird) (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i from hi)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j from hj)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k from hk)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ l from hl)
  obtain ⟨o,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ o from ho)
  let u := p^i*q^j*r^k*s^l*z^o
  let m := factor a b c*u
  have eqm : n = B*p*q*r*s*z*m := by rw [en]; unfold B m u factor; ring
  have ef : n = B*factor a b c*(p*q*r*s*z*u) := by rw [eqm]; unfold m; ring
  have pos : 0 < n := weird.1.pos
  have div : B*p*q*r*s*z ∣ n := ⟨m,eqm⟩
  have le := Nat.le_of_dvd pos div
  have bp : 0 < B := by decide
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have pz' := pz.pos
  have smallP : p ≤ 10000 := by
    by_contra! bad
    have u : 10001 ≤ q := Nat.le_trans bad hpq.le
    have v := u.trans hqr.le
    have w := v.trans hrs.le
    have b := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left B bad) u) v) w) (w.trans hsz.le)
    exact (show ¬B*10001*10001*10001*10001*10001 < 10^21 by decide)
      (b.trans_lt (le.trans_lt lt))
  have smallR : r ≤ 1000000 := by
    by_contra! bad
    have w : 1000001 ≤ s := Nat.le_trans bad hrs.le
    have b := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left B hp) (hp.trans hpq.le)) bad) w) (w.trans hsz.le)
    exact (show ¬B*99*99*1000001*1000001*1000001 < 10^21 by decide) (b.trans_lt (le.trans_lt lt))
  have small : z ≤ 32000000 := by
    have bot := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp)
      (hp.trans hpq.le)) ((hp.trans hpq.le).trans hqr.le))
      (((hp.trans hpq.le).trans hqr.le).trans hrs.le)
    have h := (Nat.mul_le_mul_right z bot).trans_lt (le.trans_lt lt)
    clear * - h
    unfold B at h
    omega
  have ms : m ≤ 7492 := mass (a := 42) pp pq pr ps pz hp hpq hqr hrs hsz bp coprime_B
    (by rw [sigma_base]; decide) (by decide) (by decide) eqm lt prim
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t
    unfold t
    omega
  have dv : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 15 ∧ t ≠ 18 := by
    have cp := tail_coprime pp hp a b c
    have cq := tail_coprime pq (by omega) a b c
    have cr := tail_coprime pr (by omega) a b c
    have cs := tail_coprime ps (by omega) a b c
    have cz := tail_coprime pz (by omega) a b c
    have cop := ((((cp.mul_right cq).mul_right cr).mul_right cs).mul_right cz).mul_right
      (((((cp.pow_right i).mul_right (cq.pow_right j)).mul_right (cr.pow_right k)).mul_right
        (cs.pow_right l)).mul_right (cz.pow_right o))
    have hu : u = 1 ∨ 99 ≤ u := tail_mul (tail_mul (tail_mul (tail_mul (tail_split hp i)
      (tail_split (show 99 ≤ q by omega) j)) (tail_split (show 99 ≤ r by omega) k))
      (tail_split (show 99 ≤ s by omega) l)) (tail_split (show 99 ≤ z by omega) o)
    rw [ef] at eq lt
    exact no_gap pp pq pr ps pz hp hpq hqr hrs hsz hu ms cop eq lt
  have dz : z^1 ∣ n := by rw [eqm,pow_one]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have strict : t < n := by
    have v := excess_bound pos pz (by decide : 0 < 1) dz prim
    rw [eq,pow_one] at v
    have low := Nat.mul_le_mul_left (n/z) (show 3 ≤ z by omega)
    have g : n/z*z ≤ n := Nat.div_mul_le_self n z
    clear * - v low g pos
    omega
  have reached : Reaches n.divisors t := by
    have sub := Nat.divisors_subset_of_dvd pos.ne' div
    have f := reach pp pq pr ps pz hp hpq hqr hrs hsz smallP smallR small
    by_cases h : t ≤ 311000*p*q*r*s*z
    · exact (f t h dv).mono sub
    have lm : 19 ≤ m := by
      by_contra! l
      apply h
      apply bound_by_power pos prim eq eqm pz (by decide) dz
      rw [pow_one]
      unfold B
      omega
    have cov : Covers (B*p*q*r*s*z).divisors 19 (311000*p*q*r*s*z) := by
      intro v vl vu
      exact f v vu (by omega)
    have room : 19*m+19 ≤ 311000*p*q*r*s*z := by
      have low : 311000*99 ≤ 311000*p*q*r*s*z := by
        rw [mul_assoc (311000*p),mul_assoc (311000*p),mul_assoc (311000*p)]
        exact (Nat.mul_le_mul_left _ hp).trans (Nat.le_mul_of_pos_right _ (by positivity))
      omega
    have high := bound_by_power (u := 311000*m) pos prim eq eqm pz (by decide) dz (by
      rw [pow_one,mul_assoc 311000]
      rw [mul_comm m z,← mul_assoc 311000 z m]
      exact Nat.mul_le_mul_right m (show 2*B ≤ 311000*z by unfold B; omega))
    rw [eqm]
    exact rescale (by positivity) lm room cov t (by omega) (by linarith only [high])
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


end FiveTail


namespace FourTail

private def seed : List ℕ := [1,3,7,9,13,19,21,27,39,47,57,63]

private def B : ℕ := 27*7*169*19*47

private def more : List ℕ :=
  [91,117,133,141,169,171,189,247,273,329,351,399,
   423,507,513,611,741,819,893,987,1183,1197,1269,1521,
   1729,1833,2223,2457,2679,2961,3211,3549,3591,4277,4563,5187,
   5499,6251,6669,7943,8037,8883,9633,10647,11609,12831,15561,16497,
   18753,22477,23829,24111,28899,31941,34827,38493,46683,55601,56259,67431,
   71487,81263,86697,104481,115479,150917,166803,168777,202293,214461,243789,313443,
   452751,500409,606879,731367,1056419,1358253,1501227,2194101,3169257,4074759,9507771]

private lemma base_interval (t : ℕ) (ht : t ≤ 25000000) (low : 19 ≤ t ∨ (t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 15 ∧ t ≠ 18)) :
    Reaches B.divisors t := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have dvd : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
  have long : 25000000 ≤ chain 19 287 more := by decide +kernel
  have cert : ((mask seed ||| 2^2 ||| 2^5 ||| 2^6 ||| 2^15 ||| 2^18) &&& (2^288-1)) = 2^288-1 := by
    decide +kernel
  have sub : (more ++ seed).toFinset ⊆ B.divisors := by
    exact fun d h => Nat.mem_divisors.mpr ⟨dvd d (List.mem_toFinset.mp h),by decide⟩
  have hseed (u : ℕ) (hu : u ≤ 287) (hl : 19 ≤ u ∨ (u ≠ 2 ∧ u ≠ 5 ∧ u ≠ 6 ∧ u ≠ 15 ∧ u ≠ 18)) :
      Reaches seed.toFinset u := by
    apply mask_sound _ (List.nodup_append.mp hd).2.1
    have bit := congrArg (fun n : ℕ => n.testBit u) cert
    have h : u < 288 := by omega
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,
      decide_eq_true h,Bool.and_true,Bool.or_eq_true,decide_eq_true_eq] at bit
    rcases bit with ((((yes|e)|e)|e)|e)|e <;> first | exact yes | omega
  by_cases small : t ≤ 287
  · exact (hseed t small low).mono (fun _ h => sub (List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_toFinset.mp h))))
  have h : Covers seed.toFinset 19 287 := fun u l r => hseed u r (.inl l)
  exact (grow 19 287 seed more hd h (by decide) t (by omega) (ht.trans long)).mono sub

-- Dilation gives disjoint blocks, since the new prime does not divide the old product.
private lemma sigma_formula {a b c n : ℕ}
    (eq : n = 3^3*7^a*13^2*19^b*47^c)
    (h₀ : Nat.Coprime (3^3) (7^a)) (h₁ : Nat.Coprime (3^3*7^a) (13^2))
    (h₂ : Nat.Coprime (3^3*7^a*13^2) (19^b)) (h₃ : Nat.Coprime (3^3*7^a*13^2*19^b) (47^c)) :
    σ 1 n = 40 * (∑ i ∈ range (a+1), 7^i) * 183 * (∑ i ∈ range (b+1), 19^i) *
      (∑ i ∈ range (c+1), 47^i) := by
  rw [eq,isMultiplicative_sigma.map_mul_of_coprime h₃,
    isMultiplicative_sigma.map_mul_of_coprime h₂,isMultiplicative_sigma.map_mul_of_coprime h₁,
    isMultiplicative_sigma.map_mul_of_coprime h₀,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 19),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 47)]
  norm_num [sum_range_succ]

private lemma sigma_1 : σ 1 (B*1) = 56217600 := by
  exact (sigma_formula (a := 1) (b := 1) (c := 1) (n := B*1)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by norm_num [sum_range_succ])

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 75 ≤ p) : ¬p ∣ B := by
  unfold B
  rw [show 169 = 13*13 by rfl]
  simp only [hp.dvd_mul]
  rintro ((((h|h)|(h|h))|h)|h) <;> have := Nat.le_of_dvd (by decide) h <;> omega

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
private lemma low {C a p q r s n m : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 75 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 75 ≤ x → ¬x ∣ C)
    (weight : 2*C*a ≤ σ 1 C*(a+1))
    (hm : 1 < m) (eq : n = C*p*q*r*s*m)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : a*(p*q*r+p*q*s+p*r*s+q*r*s) < p*q*r*s := by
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
  suffices 2*C*(a*(p*q*r+p*q*s+p*r*s+q*r*s)) < 2*C*(p*q*r*s) from
    Nat.lt_of_mul_lt_mul_left this
  have ex : p*q*r*s+(p*q*r+p*q*s+p*r*s+q*r*s) ≤ (p+1)*(q+1)*(r+1)*(s+1) := by
    clear * - p q r s
    ring_nf
    omega
  have h := Nat.mul_le_mul weight ex
  have v := Nat.mul_lt_mul_of_pos_right d (Nat.succ_pos a)
  linarith only [h,v]

private lemma mass {C a L p q r s n m : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 75 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 75 ≤ x → ¬x ∣ C)
    (weight : 2*C*a ≤ σ 1 C*(a+1)) (limit : 10^21 ≤ C*(4*a)^4*(L+1))
    (lp : 0 < L) (eq : n = C*p*q*r*s*m) (lt : n < 10^21)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : m ≤ L := by
  by_contra! bad
  have lower := low pp pq pr ps hp hpq hqr hrs bp cp weight (by omega) eq prim
  have aux := Nat.mul_le_mul (Nat.mul_le_mul_left C (amgm lower).le) bad
  rw [eq,show C*p*q*r*s = C*(p*q*r*s) by ring] at lt
  exact lt.not_ge (limit.trans aux)

private lemma reach {C H p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 75 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 75 ≤ x → ¬x ∣ C)
    (a : Covers C.divisors 19 H) (hl : 25000000 ≤ H)
    (lp : p ≤ 1000000) (lqq : q ≤ 57000000) (small : s ≤ 350000000) : Covers (C*p*q*r*s).divisors 19 (H*p*q*r*s) := by
  have poq := pq.pos
  have por := pr.pos
  have np := cp pp (by omega)
  have nq := extend pq pp hpq (cp pq (by omega))
  have nr := extend pr pq hqr (extend pr pp (by omega) (cp pr (by omega)))
  have ns := extend ps pr hrs (extend ps pq (by omega) (extend ps pp
    (by omega) (cp ps (by omega))))
  have b := dilate bp pp np (by omega) a
  have h₀ := Nat.mul_le_mul hl hp
  have c := dilate (by positivity) pq nq (by omega) b
  have lq := Nat.mul_le_mul h₀ (hp.trans hpq.le)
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

private lemma product_pow_sigma {p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (i j k l : ℕ) :
    σ 1 (p^i*q^j*r^k*s^l) = σ 1 (p^i) * σ 1 (q^j) * σ 1 (r^k) * σ 1 (s^l) := by
  have c₁ := ((Nat.coprime_primes pp pq).mpr hpq.ne).pow_left i |>.pow_right j
  have c₂ := (((Nat.coprime_primes pp pr).mpr (hpq.trans hqr).ne).pow_left i |>.pow_right k).mul_left
    (((Nat.coprime_primes pq pr).mpr hqr.ne).pow_left j |>.pow_right k)
  have c₃ := ((((Nat.coprime_primes pp ps).mpr ((hpq.trans hqr).trans hrs).ne).pow_left i |>.pow_right l).mul_left
    (((Nat.coprime_primes pq ps).mpr (hqr.trans hrs).ne).pow_left j |>.pow_right l)).mul_left
    (((Nat.coprime_primes pr ps).mpr hrs.ne).pow_left k |>.pow_right l)
  rw [isMultiplicative_sigma.map_mul_of_coprime c₃,
    isMultiplicative_sigma.map_mul_of_coprime c₂,isMultiplicative_sigma.map_mul_of_coprime c₁]

private lemma parts (a b c d : ℕ) :
    a ∣ a*b*c*d ∧ b ∣ a*b*c*d ∧ c ∣ a*b*c*d ∧ d ∣ a*b*c*d :=
  ⟨⟨b*c*d,by ring⟩,⟨a*c*d,by ring⟩,⟨a*b*d,by ring⟩,dvd_mul_left _ _⟩

private def factor (a b : ℕ) := 19^a*47^b

private def total (a b : ℕ) := 40*8*183*FiveTail.geom 19 (1+a)*FiveTail.geom 47 (1+b)

private lemma prefix_sigma (a b : ℕ) : σ 1 (B*factor a b) = total a b := by
  have h₁ := (show Nat.Coprime (3^3*7^1*13^2) 19 by decide).pow_right (1+a)
  have h₂ := ((show Nat.Coprime (3^3*7^1*13^2) 47 by decide).mul_left
    ((show Nat.Coprime 19 47 by decide).pow_left (1+a))).pow_right (1+b)
  rw [sigma_formula (a := 1) (b := 1+a) (c := 1+b) (n := B*factor a b)
    (by unfold B factor; ring) (by decide) (by decide) h₁ h₂]
  unfold total
  rw [FiveTail.geom_eq,FiveTail.geom_eq,show (∑ i ∈ range (1+1), 7^i : ℕ) = 8 by decide]

private lemma exceptions {a b t : ℕ} (m : factor a b ≤ 6796)
    (g : Nat.gcd (2*(B*factor a b)) (total a b) ∣ t) (gap : t ∈ [2,5,6,15,18]) :
    ((t = 18 ∧ B*factor a b = 28523313 ∧ total a b = 56217600) ∨
      (t = 6 ∧ B*factor a b = 1340595711 ∧ total a b = 2643398400) ∨
      (t = 18 ∧ B*factor a b = 1340595711 ∧ total a b = 2643398400) ∨
      (t = 18 ∧ B*factor a b = 10296915993 ∧ total a b = 20350771200) ∨
      (t = 18 ∧ B*factor a b = 25471318509 ∧ total a b = 50356739520)) := by
  have cert : ∀ x ∈ List.range 3, ∀ y ∈ List.range 3,
      factor x y ≤ 6796 → ∀ v ∈ [2,5,6,15,18], Nat.gcd (2*(B*factor x y)) (total x y) ∣ v →
      ((v = 18 ∧ B*factor x y = 28523313 ∧ total x y = 56217600) ∨
      (v = 6 ∧ B*factor x y = 1340595711 ∧ total x y = 2643398400) ∨
      (v = 18 ∧ B*factor x y = 1340595711 ∧ total x y = 2643398400) ∨
      (v = 18 ∧ B*factor x y = 10296915993 ∧ total x y = 20350771200) ∨
      (v = 18 ∧ B*factor x y = 25471318509 ∧ total x y = 50356739520)) := by decide +kernel
  have ma : a < 3 := by
    by_contra! e
    exact (show ¬19^3 ≤ (6796 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 47^b)).trans m))
  have mb : b < 3 := by
    by_contra! e
    exact (show ¬47^3 ≤ (6796 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 19^a)).trans m))
  exact cert a (List.mem_range.mpr ma) b (List.mem_range.mpr mb) m t gap g

private lemma obstruct {p q r s C S t M v A w e K J : ℕ} {rows : List (ℕ × ℕ)}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime) (hp : 75 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (ht : 0 < t)
    (eq : S*((p+1)*(q+1)*(r+1)*(s+1)) = 2*C*(p*q*r*s)+t) (lt : C*(p*q*r*s) < 10^21)
    (a : S*521^4 ≤ 2*C*520^4) (b : S*(76*2501^3) ≤ 2*C*(75*2500^3) ∨ 1340595711 ≤ C)
    (cm : Nat.gcd M A = 1) (mp : 0 < M) (cong : A*v+e=M*w) (vr : v < M)
    (limit : 10^21 ≤ C*(M*K)) (cert : checked M v A w K J rows)
    {g : ℕ} (hg : 0 < g) (te : t = g*e) (ca : 2*C = g*A) (sm : 16*S = g*M) : False := by
  have aux (x m : ℕ) (hx : m ≤ x) : m*(x+1) ≤ (m+1)*x := by nlinarith
  have up : p ≤ 520 := by
    by_contra! bad
    have v := Nat.mul_le_mul (Nat.mul_le_mul (aux p 520 bad.le) (aux q 520 (by omega)))
      (Nat.mul_le_mul (aux r 520 (by omega)) (aux s 520 (by omega)))
    linarith only [Nat.mul_le_mul_left S v,Nat.mul_le_mul_right (p*q*r*s) a,eq,ht]
  have uq : q ≤ 2500 := by
    by_contra! bad
    rcases b with b|b
    · have v := Nat.mul_le_mul (Nat.mul_le_mul (aux p 75 hp) (aux q 2500 bad.le))
        (Nat.mul_le_mul (aux r 2500 (by omega)) (aux s 2500 (by omega)))
      linarith only [Nat.mul_le_mul_left S v,Nat.mul_le_mul_right (p*q*r*s) b,eq,ht]
    · have h : 2501 ≤ q := bad
      have lr := h.trans hqr.le
      have ls := lr.trans hrs.le
      have low := Nat.mul_le_mul b (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp h) lr) ls)
      exact (show ¬(1340595711 : ℕ)*(75*2501*2501*2501) < 10^21 by decide) (low.trans_lt lt)
  obtain ⟨x,hx⟩ := plus_two pp (by omega)
  obtain ⟨y,hy⟩ := plus_two pq (by omega)
  obtain ⟨z,hz⟩ := plus_two pr (by omega)
  obtain ⟨u,hu⟩ := plus_two ps (by omega)
  rw [hx,hy,hz,hu,ca,te] at eq
  have norm : A*(p*q*r*s)+e = M*(x*y*z*u) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    linarith only [eq,congrArg (· * (x*y*z*u)) sm]
  obtain ⟨i,hi,hP,hW⟩ := parameter norm lt cm mp cong vr limit
  have avoid : ¬3 ∣ p*q*r*s := by
    have c (x : ℕ) (px : x.Prime) (hx : 75 ≤ x) : ¬3 ∣ x := by
      intro d
      rcases (Nat.dvd_prime px).mp d with h|h <;> omega
    simp only [(by decide : Nat.Prime 3).dvd_mul]
    exact fun bad => by
      rcases bad with ((b|b)|b)|b
      · exact c p pp hp b
      · exact c q pq (by omega) b
      · exact c r pr (by omega) b
      · exact c s ps (by omega) b
  rw [hP] at avoid
  apply no_pair pp pq hp up hpq uq cert hi avoid
  · rw [← hP,mul_assoc,mul_assoc]; exact dvd_mul_right _ _
  · rw [← hP,mul_assoc,mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · rw [hx,← hW]; exact ⟨y*z*u,by ring⟩
  · rw [hx,hy,← hW]; exact ⟨z*u,by ring⟩

private def good (C S t e x v : ℕ) :=
  let A := 2*C*x^e
  let M := S*FiveTail.geom x e
  Nat.gcd M A ∣ t → v < M / M.gcd A ∧ M ∣ A*v+t ∧ 10^21 ≤ C*(x^e*v)

private instance (C S t e x v : ℕ) : Decidable (good C S t e x v) := by
  unfold good; infer_instance

private def checks (C S t e a : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | n+1, rs =>
    let x := a+n
    if x.gcd trial = 1 then
      match rs with
      | [] => false
      | r::rs => decide (good C S t e x r) && checks C S t e a n rs
    else checks C S t e a n rs

private lemma checks_good {C S t e a n x : ℕ} {rs : List ℕ} (h : checks C S t e a n rs = true)
    (left : a ≤ x) (right : x < a+n) (prime : x.gcd trial = 1) : ∃ r, good C S t e x r := by
  induction n generalizing rs with
  | zero => omega
  | succ n ih =>
    rw [checks.eq_def] at h
    dsimp only at h
    by_cases v : (a+n).gcd trial = 1
    · rw [if_pos v] at h
      cases rs with
      | nil => contradiction
      | cons r rs =>
        change (decide (good C S t e (a+n) r) && checks C S t e a n rs) = true at h
        obtain ⟨gg,more⟩ := Bool.and_eq_true_iff.mp h
        by_cases e : x = a+n
        · exact ⟨r,e.symm ▸ of_decide_eq_true gg⟩
        · exact ih more (by omega)
    · rw [if_neg v] at h
      have ne : x ≠ a+n := fun e => v (e ▸ prime)
      exact ih h (by omega)

private lemma force {x e T C S t : ℕ} {n : ℕ} {rs : List ℕ}
    (px : x.Prime) (lx : 75 ≤ x) (ux : x < 75+n) (ps : 0 < S)
    (dt : x^e ∣ T) (ds : σ 1 (x^e) ∣ σ 1 T)
    (eq : S*σ 1 T = 2*(C*T)+t) (lt : C*T < 10^21)
    (cert : checks C S t e 75 n rs = true) : False := by
  obtain ⟨v,ok⟩ := checks_good cert lx ux (no_small px lx)
  rw [sigma_one_apply_prime_pow px,← FiveTail.geom_eq] at ds
  obtain ⟨Y,hY⟩ := dt
  obtain ⟨W,hW⟩ := ds
  let A := 2*C*x^e
  let M := S*FiveTail.geom x e
  have hm : 0 < M := by
    have g : 0 < FiveTail.geom x e := by
      cases e with
      | zero => rw [FiveTail.geom]; decide
      | succ k => rw [FiveTail.geom]; have := px.pos; positivity
    exact Nat.mul_pos ps g
  have norm : A*Y+t = M*W := by
    unfold A M
    rw [hW,hY] at eq
    linarith only [eq]
  have cg : Nat.gcd M A ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right M A) Y)).mpr
    rw [norm]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  obtain ⟨vr,d,hb⟩ : v < M / M.gcd A ∧ M ∣ A*v+t ∧ 10^21 ≤ C*(x^e*v) := ok cg
  have n₁ : A*Y+t ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ⟨W,norm⟩
  have n₂ : A*v+t ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr d
  have j : Y%(M / M.gcd A) = v%(M / M.gcd A) := Nat.ModEq.cancel_left_div_gcd hm
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl t) (n₁.trans n₂.symm))
  rw [Nat.mod_eq_of_lt vr] at j
  have h := Nat.mod_le Y (M / M.gcd A)
  rw [j] at h
  rw [hY] at lt
  exact lt.not_ge (hb.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1200000 in
private lemma test1_2 : checks 28523313 56217600 18 2 75 6722
  [0,116122236137047,0,37330927272127,0,24095844794167,0,0,
   50275271138087,0,0,0,0,0,0,0,
   0,0,116643152191023,0,0,0,18142901198807,0,
   0,0,80760741557687,0,115597381381743,0,22480869316407,0,
   0,0,0,0,16079884507383,0,0,0,
   0,0,0,125252365883167,0,0,0,0,
   15111985240247,0,0,0,85347741607127,0,65186161678863,0,
   0,49904348571007,24427396410503,0,0,0,56671255600503,56452819179143,
   0,0,0,47447491010127,0,0,5321640713023,0,
   0,92893967075183,0,0,0,0,7714305985487,0,
   0,0,0,64256789925367,0,0,0,0,
   91963401874023,0,0,0,0,0,0,92037036488687,
   0,0,90930367100183,0,0,0,0,0,
   0,33435336135263,0,0,0,0,1202170076943,0,
   0,0,70124192083103,0,0,0,0,0,
   0,0,52953076034447,0,50607256804063,0,0,0,
   0,0,0,0,21236748187543,0,0,0,
   0,0,0,90046774040247,0,0,0,0,
   0,3698551817087,0,0,87244596644487,6522910999343,0,72348325321007,
   0,0,51949568153983,0,0,0,0,0,
   0,0,0,0,0,0,10529386892743,0,
   40421536740287,7241774797207,0,0,0,24852710076847,0,19731811177223,
   0,7147375130727,0,0,12090671555103,0,0,0,
   0,0,0,0,74172412987727,0,59182500085223,0,
   0,0,0,0,0,74926971145703,5608800363287,0,
   0,0,40289734096967,0,0,0,0,48289198408223,
   0,0,0,71341641770383,0,0,0,0,
   0,0,0,58925625338287,54241557815287,0,0,6879582198167,
   61441910303183,0,0,0,69767310785863,0,0,0,
   0,0,0,0,0,19777244956807,8134402972463,0,
   0,61726248161927,66929726728423,14275682348047,38499109607127,0,0,0,
   0,2842423258807,0,0,0,0,0,0,
   0,54673641607063,0,0,0,0,10021886108383,0,
   0,0,0,27978629864143,0,0,0,0,
   59760451844207,0,0,0,0,33297791026647,0,0,
   58240637516383,0,0,0,0,0,0,0,
   34450632681767,55562494092863,0,45584357408327,0,16920387928047,0,0,
   0,0,0,0,29457634456663,0,0,0,
   0,40051481812143,0,0,9051372382463,0,0,0,
   0,0,0,33807808502727,0,0,0,34762708334407,
   0,0,47795052420687,0,0,0,0,2651157551967,
   0,19047933085023,0,0,0,42966738375183,0,0,
   43329464599767,0,0,5189643208887,0,43233404853303,0,0,
   0,0,0,15046350710927,0,14635309561823,0,0,
   0,22544604041463,0,0,0,0,0,0,
   0,0,0,0,0,15591080947127,0,0,
   0,0,0,0,0,0,0,0,
   0,0,0,32776568751743,0,0,0,29661620784463,
   0,18990833383383,0,0,0,8943235915247,0,0,
   0,0,0,21631481925207,0,0,34968202862343,0,
   0,0,0,0,24886945126247,6904141639823,0,0,
   0,7146447105983,0,0,0,0,0,0,
   0,0,0,30870006422607,0,29318644888927,0,13564227344247,
   0,31591313513847,0,0,0,5658855212263,0,22958887460903,
   0,0,0,0,22008305100063,0,0,0,
   0,20702788006247,0,24152330277383,0,9886865390767,0,0,
   0,25712590875287,0,21352234548943,0,627136984767,12798645494983,0,
   0,25509332919223,13269014564423,0,0,0,0,0,
   0,0,0,0,0,11409790563207,0,0,
   4697369610367,6327486664983,0,0,0,0,0,22198764287927,
   0,0,0,0,0,5720469361343,0,0,
   0,0,0,14282544471703,0,0,0,0,
   15708238999727,0,0,0,0,253665898127,0,0,
   13645203435807,0,0,0,0,0,0,0,
   0,0,0,1201510582647,0,7214026654583,0,10138447753567,
   5537384844007,6041714705943,0,0,7620342315087,0,0,1751006154143,
   2078000123207,0,0,173960125167,0,0,2618667482047,0,
   0,0,0,1819037735783,0,4118441963263,0,15419158317743,
   0,0,0,0,0,0,0,0,
   0,0,0,0,0,3686033760327,0,0,
   4758011779407,0,6002974042903,0,0,0,0,0,
   0,0,0,0,0,12347384599823,0,0,
   0,0,0,6603172724383,0,0,0,6395293805087,
   0,0,0,10837817636967,0,8955373071583,0,0,
   0,0,7228669816823,0,0,2981986561167,0,0,
   0,0,0,0,0,0,0,0,
   0,0,2918494162447,0,5288101960423,0,0,0,
   0,0,3715422712703,0,0,0,5999229581903,0,
   0,626051949607,0,444441576263,0,161598322927,0,5134735099447,
   916497479623,0,0,0,0,0,545858020607,0,
   0,708215492103,0,0,0,0,0,0,
   0,0,0,0,3222341047183,0,0,0,
   0,3401278387183,0,0,0,0,409480542487,150673801343,
   0,1681634611807,0,0,1641164955767,0,0,0,
   1439562020447,0,0,0,0,0,2167252717863,0,
   0,535689481143,0,3607777023087,0,73322371103,0,0,
   0,0,0,0,0,1442745356023,0,3019088816047,
   0,0,0,0,0,0,0,0,
   0,0,0,2977428335903,0,0,0,1698137991863,
   0,0,0,117885547223,0,830221637647,0,2609503159527,
   0,274203448967,0,0,0,0,0,0,
   0,1118711083543,0,1152191818967,0,1536062936383,0,0,
   0,0,162312826223,0,1714534913983,0,1782034561367,0,
   0,404369243543,0,0,0,215818798087,0,770871449007,
   0,0,860053277183,0,0,0,0,23392616023,
   0,0,0,0,1026497931063,0,0,0,
   0,963392361543,498934239903,0,0,0,825082836303,0,
   0,0,0,216285291127,682217766447,0,0,332386890847,
   0,164790999527,0,0,508988767567,0,53249690407,0,
   0,0,0,0,0,0,0,0,
   0,216205674663,0,0,0,0,0,0,
   0,0,0,0,0,0,0,51435238143,
   0,65758203287,0,0,0,0,81005778343,114992310207,
   0,0,0,0,142314454383,0,0,0,
   0,0,0,0,0,76481479183,43405283863,0,
   0,0,0,0,0,31651933487,0,0,
   0,0,0,14599591807,0,22981356567,0,0] = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1200000 in
private lemma test1_3 : checks 28523313 56217600 18 3 75 8
  [898745107913] = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1200000 in
private lemma test476_2 : checks 1340595711 2643398400 6 2 75 70
  [0,0,3090448750507,0,0,0,0,0,
   2001849533627,0,3044080091187,0,0] = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1200000 in
private lemma test478_2 : checks 1340595711 2643398400 18 2 75 70
  [0,0,1652631496321,244120359689,0,0,0,928755626009,
   1466392981681,1037057816009,2073485412761,0,0] = true := by decide +kernel

private lemma no_repeat {C S t u x i T : ℕ} (px : x.Prime) (lx : 75 ≤ x) (ub : x^i ≤ u)
    (dt : x^(1+i) ∣ T) (ds : σ 1 (x^(1+i)) ∣ σ 1 T)
    (eq : S*σ 1 T = 2*(C*T)+t) (lt : C*T < 10^21)
    (cs : (C = 28523313 ∧ S = 56217600 ∧ t = 18 ∧ u ≤ 6796) ∨
        (C = 1340595711 ∧ S = 2643398400 ∧ (t = 6 ∨ t = 18) ∧ u ≤ 144) ∨ u < 75) : i = 0 := by
  by_contra h
  have ux := (Nat.le_self_pow h x).trans ub
  rcases cs with ⟨rfl,rfl,rfl,b⟩|⟨rfl,rfl,hg,b⟩|b
  · have hi : i ≤ 2 := by
      by_contra! bad
      exact (show ¬75^3 ≤ 6796 by decide) (((Nat.pow_le_pow_left lx 3).trans
        (Nat.pow_le_pow_right px.pos bad)).trans (ub.trans b))
    have choices : i = 1 ∨ i = 2 := by omega
    rcases choices with rfl|rfl
    · exact force px lx (by omega) (by decide) dt ds eq lt test1_2
    have xu : x ≤ 82 := by
      by_contra! e
      exact (show ¬83^2 ≤ 6796 by decide) ((Nat.pow_le_pow_left e 2).trans (ub.trans b))
    exact force px lx (by omega) (by decide) dt ds eq lt test1_3
  · have hi : i ≤ 1 := by
      by_contra! bad
      exact (show ¬75^2 ≤ 144 by decide) (((Nat.pow_le_pow_left lx 2).trans
        (Nat.pow_le_pow_right px.pos bad)).trans (ub.trans b))
    have : i = 1 := by omega
    subst i
    rcases hg with rfl|rfl
    · exact force px lx (by omega) (by decide) dt ds eq lt test476_2
    · exact force px lx (by omega) (by decide) dt ds eq lt test478_2
  · omega

set_option maxHeartbeats 1100000 in
private lemma gap {p q r s a b i j k l t T u : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 75 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (pu : 0 < u) (ms : factor a b*u ≤ 6796) (eu : u = p^i*q^j*r^k*s^l)
    (e : T = p^(1+i)*q^(1+j)*r^(1+k)*s^(1+l)) (cop : Nat.Coprime (B*factor a b) T)
    (lt : B*factor a b*T < 10^21) (eq : σ 1 (B*factor a b*T) = 2*(B*factor a b*T)+t) :
    t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 15 ∧ t ≠ 18 := by
  by_contra! bad
  rw [isMultiplicative_sigma.map_mul_of_coprime cop,prefix_sigma] at eq
  have dg : Nat.gcd (2*(B*factor a b)) (total a b) ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left
      (Nat.gcd_dvd_left (2*(B*factor a b)) (total a b)) T)).mpr
    rw [mul_assoc 2,← eq]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have h := (Nat.le_mul_of_pos_right _ pu).trans ms
  have cases := exceptions h dg (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  have cs : (B*factor a b = 28523313 ∧ total a b = 56217600 ∧ t = 18 ∧ u ≤ 6796) ∨
       (B*factor a b = 1340595711 ∧ total a b = 2643398400 ∧ (t = 6 ∨ t = 18) ∧ u ≤ 144) ∨ u < 75 := by
    clear * - cases ms
    unfold B at *
    rcases cases with ⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩
    · rw [show factor a b = 1 by omega] at ms; omega
    · rw [show factor a b = 47 by omega] at ms; omega
    · rw [show factor a b = 47 by omega] at ms; omega
    · rw [show factor a b = 361 by omega] at ms; omega
    · rw [show factor a b = 893 by omega] at ms; omega
  obtain ⟨u₁,u₂,u₃,u₄⟩ := parts (p^i) (q^j) (r^k) (s^l)
  rw [← eu] at u₁ u₂ u₃ u₄
  obtain ⟨d₁,d₂,d₃,d₄⟩ := parts (p^(1+i)) (q^(1+j)) (r^(1+k)) (s^(1+l))
  rw [← e] at d₁ d₂ d₃ d₄
  obtain ⟨w₁,w₂,w₃,w₄⟩ := parts (σ 1 (p^(1+i))) (σ 1 (q^(1+j))) (σ 1 (r^(1+k))) (σ 1 (s^(1+l)))
  rw [← product_pow_sigma pp pq pr ps hpq hqr hrs,← e] at w₁ w₂ w₃ w₄
  have zero0 := no_repeat pp (by omega) (Nat.le_of_dvd pu u₁) d₁ w₁ eq lt cs
  have zero1 := no_repeat pq (by omega) (Nat.le_of_dvd pu u₂) d₂ w₂ eq lt cs
  have zero2 := no_repeat pr (by omega) (Nat.le_of_dvd pu u₃) d₃ w₃ eq lt cs
  have zero3 := no_repeat ps (by omega) (Nat.le_of_dvd pu u₄) d₄ w₄ eq lt cs
  rw [zero0,zero1,zero2,zero3,add_zero,pow_one,pow_one,pow_one,pow_one] at e
  rw [e,product_sigma pp pq pr ps hpq hqr hrs,← mul_assoc 2] at eq
  rw [e] at lt
  rcases cases with ⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩
  · rw [f,g,et] at eq
    rw [f] at lt
    exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt (by decide) (by decide)
      (M := 49971200) (A := 3169257) (v := 644007) (w := 40844) (K := 701585) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) sieve1
      (g := 18) (by decide) rfl (by decide) (by decide)
  · rw [f,g,et] at eq
    rw [f] at lt
    exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt (by decide) (by decide)
      (M := 7049062400) (A := 446865237) (v := 1624666627) (w := 102993419) (K := 106) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) sieve476
      (g := 6) (by decide) rfl (by decide) (by decide)
  · rw [f,g,et] at eq
    rw [f] at lt
    exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt (by decide) (by decide)
      (M := 7049062400) (A := 446865237) (v := 4873999881) (w := 308980257) (K := 106) (e := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) sieve478
      (g := 6) (by decide) rfl (by decide) (by decide)
  · rw [f,g,et] at eq
    rw [f] at lt
    exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt (by decide) (by decide)
      (M := 18089574400) (A := 1144101777) (v := 16234412687) (w := 1026769342) (K := 6) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) sieve361
      (g := 18) (by decide) rfl (by decide) (by decide)
  · rw [f,g,et] at eq
    rw [f] at lt
    exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt (by decide) (by decide)
      (M := 44761546240) (A := 2830146501) (v := 1796189939) (w := 113568031) (K := 1) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) sieve893
      (g := 18) (by decide) rfl (by decide) (by decide)

private lemma tail_coprime {p : ℕ} (pp : p.Prime) (hp : 75 ≤ p) (a b : ℕ) :
    Nat.Coprime (B*factor a b) p := by
  apply (pp.coprime_iff_not_dvd.mpr ?_).symm
  unfold factor
  simp only [pp.dvd_mul]
  rintro (h|h|h)
  · exact coprime_B pp hp h
  · have := Nat.le_of_dvd (by decide : 0 < 19) (pp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0 < 47) (pp.dvd_of_dvd_pow h); omega

private lemma fill {n p q r s m t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 75 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ms : m ≤ 6796) (pos : 0 < n) (eq : σ 1 n = 2*n+t) (eqm : n = B*p*q*r*s*m)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (lp : p ≤ 1000000) (lqq : q ≤ 57000000)
    (bound : s ≤ 350000000) (gapfree : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 15 ∧ t ≠ 18) :
    Reaches n.divisors t := by
  have div : B*p*q*r*s ∣ n := ⟨m,eqm⟩
  have ds : s^1 ∣ n := by rw [pow_one,eqm]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have bp : 0 < B := by decide
  have ls := ((hp.trans hpq.le).trans hqr.le).trans hrs.le
  by_cases h : t ≤ 25000000
  · apply (base_interval t h (.inr gapfree)).mono
    apply Nat.divisors_subset_of_dvd pos.ne'
    exact dvd_trans (by simp only [mul_assoc]; exact dvd_mul_right _ _) div
  have base : Covers B.divisors 19 25000000 := fun v l e => base_interval v e (.inl l)
  have cov := reach pp pq pr ps hp hpq hqr hrs bp coprime_B base le_rfl lp lqq bound
  by_cases short : t ≤ 25000000*p*q*r*s
  · exact (cov t (by omega) short).mono (Nat.divisors_subset_of_dvd pos.ne' div)
  have lm : 19 ≤ m := by
    by_contra! l
    apply short
    apply bound_by_power pos prim eq eqm ps (by decide) ds
    rw [pow_one]
    clear * - l ls
    unfold B
    omega
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have room : 19*(m)+19 ≤ 25000000*p*q*r*s := by
    have low : 25000000 ≤ 25000000*p*q*r*s := by
      simp only [mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have high := bound_by_power (H := 25000000*(m)) pos prim eq eqm ps (by decide) ds (by
    rw [pow_one,mul_assoc 25000000,mul_comm (m) s,← mul_assoc 25000000 s (m)]
    exact Nat.mul_le_mul_right (m) (show 2*B ≤ 25000000*s by clear * - ls; unfold B; omega))
  rw [eqm]
  exact rescale (by positivity) lm room cov t (by omega) (by linarith only [high])

set_option maxHeartbeats 1100000 in
private lemma no_weird {n p q r s a b i j k l : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 75 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (e : n = 3^3*(7^1*(13^2*(19^a*(47^b*(p^i*(q^j*(r^k*s^l))))))))
    (lt : n < 10^21) (weird : n.Weird)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have pos : 0 < n := weird.1.pos
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i from hi)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j from hj)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k from hk)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ l from hl)
  let d := factor y z
  let u := p^i*q^j*r^k*s^l
  let T := p^(1+i)*q^(1+j)*r^(1+k)*s^(1+l)
  have eqT : n = B*d*T := by rw [e]; unfold B d T factor; ring
  have eT : T = p*q*r*s*u := by unfold T u; simp only [pow_add,pow_one]; ring
  have eqm : n = B*p*q*r*s*(d*u) := by rw [eqT,eT]; ring
  have pu : 0 < u := by
    have := pp.pos; have := pq.pos; have := pr.pos; have := ps.pos; unfold u; positivity
  have ms : d*u ≤ 6796 := mass (a := 67) pp pq pr ps hp hpq hqr hrs (by decide) coprime_B
    (by have hs : σ 1 B = 56217600 := by simpa only [mul_one] using sigma_1
        rw [hs]; decide) (by decide) (by decide) eqm lt prim
  have cop : Nat.Coprime (B*d) T := by
    have c₁ := tail_coprime pp hp y z
    have c₂ := tail_coprime pq (hp.trans hpq.le) y z
    have c₃ := tail_coprime pr ((hp.trans hpq.le).trans hqr.le) y z
    have c₄ := tail_coprime ps (((hp.trans hpq.le).trans hqr.le).trans hrs.le) y z
    exact (((c₁.pow_right (1+i)).mul_right (c₂.pow_right (1+j))).mul_right
      (c₃.pow_right (1+k))).mul_right (c₄.pow_right (1+l))
  have div : B*p*q*r*s ∣ n := ⟨d*u,eqm⟩
  have le := Nat.le_of_dvd pos div
  have bot := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp)
    (hp.trans hpq.le)) ((hp.trans hpq.le).trans hqr.le)
  have bound : s ≤ 350000000 := by
    have h := (Nat.mul_le_mul_right s bot).trans_lt (le.trans_lt lt)
    clear * - h; unfold B at h; omega
  have lp : p ≤ 1000000 := by
    by_contra! h
    have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B h.le)
      (h.le.trans hpq.le)) (h.le.trans (hpq.le.trans hqr.le)))
      (h.le.trans (hpq.le.trans (hqr.le.trans hrs.le)))
    exact (show 10^21 ≤ B*1000000*1000000*1000000*1000000 by decide).not_gt (v.trans_lt (le.trans_lt lt))
  have lqq : q ≤ 57000000 := by
    by_contra! h
    have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp) h.le)
      (h.le.trans hqr.le)) (h.le.trans (hqr.le.trans hrs.le))
    exact (show 10^21 ≤ B*75*57000000*57000000*57000000 by decide).not_gt (v.trans_lt (le.trans_lt lt))
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t; unfold t; omega
  have gapfree : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 15 ∧ t ≠ 18 := by
    rw [eqT] at eq lt
    exact gap pp pq pr ps hp hpq hqr hrs (i := i) (j := j) (k := k) (l := l) (a := y) (b := z) (u := u) (T := T) pu ms rfl rfl cop lt eq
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
  have reached := fill pp pq pr ps hp hpq hqr hrs ms pos eq eqm prim lp lqq bound gapfree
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

end FourTail

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
  constructor
  · intro xs ys h
    obtain ⟨slots,tail,len⟩ := h
    obtain ⟨⟨p,i⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil (show ys ≠ [] by intro e; simp [e] at len)
    simp only [List.length_cons,Nat.succ.injEq] at len
    obtain ⟨⟨q,j⟩,⟨r,k⟩,⟨s,l⟩,⟨z,o⟩,rfl⟩ := List.length_eq_four.mp len
    rcases tail with ⟨hp,_,pp,_,hi,hq,_,pq,_,hj,hr,_,pr,_,hk,hs,_,ps,_,hl,hz,_,pz,_,ho,_⟩
    cases slots
    rename_i h₁ slots
    cases slots
    rename_i h₂ slots
    cases slots
    rename_i h₃ slots
    cases slots
    rename_i h₄ slots
    cases slots
    intro _
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,← h₁.2.1,← h₂.2.1,← h₃.2.1,← h₄.2.1,
      ← h₁.2.2.2 rfl]
    exact FiveTail.no_weird pp pq pr ps pz hp (by omega) (by omega) (by omega) (by omega)
      h₂.2.2.1 h₃.2.2.1 h₄.2.2.1 hi hj hk hl ho rfl
  · intro xs ys h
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
    exact FourTail.no_weird pp pq pr ps hp (by omega) (by omega) (by omega)
      h₄.2.2.1 h₅.2.2.1 hi hj hk hl rfl
