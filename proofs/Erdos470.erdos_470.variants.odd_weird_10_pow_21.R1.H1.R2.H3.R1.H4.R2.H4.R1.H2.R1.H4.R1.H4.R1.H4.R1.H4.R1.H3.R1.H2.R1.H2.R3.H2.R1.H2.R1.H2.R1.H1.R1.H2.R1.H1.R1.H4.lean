import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-! The 11,29 branch of @AndrewRegnier's reduction.

Bound the multiplier beyond the minimum prime powers by AM-GM applied
to the five remaining reciprocals. Only three prefix exponent patterns
can leave an excess in a gap of the initial divisor sums. For each,
the first two tail primes obey simultaneous congruences ruled out below.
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

private def seed : List ℕ := [1,3,7,9,11,21,27,29,33,49,63,77]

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

private def B : ℕ := 27*49*11*29

private def more : List ℕ :=
  [87,99,147,189,203,231,261,297,319,441,539,609,
   693,783,957,1323,1421,1617,1827,2079,2233,2871,4263,4851,
   5481,6699,8613,12789,14553,15631,20097,38367,46893,60291,140679]

private lemma base_interval (t : ℕ) (ht : t ≤ 398000) (low : 27 ≤ t ∨ (t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 26)) :
    Reaches B.divisors t := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have dvd : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
  have long : 398000 ≤ chain 27 303 more := by decide +kernel
  have cert : ((mask seed ||| 2^2 ||| 2^5 ||| 2^6 ||| 2^26) &&& (2^304-1)) = 2^304-1 := by
    decide +kernel
  have sub : (more ++ seed).toFinset ⊆ B.divisors := by
    exact fun d h => Nat.mem_divisors.mpr ⟨dvd d (List.mem_toFinset.mp h),by decide⟩
  have hseed (u : ℕ) (hu : u ≤ 303) (hl : 27 ≤ u ∨ (u ≠ 2 ∧ u ≠ 5 ∧ u ≠ 6 ∧ u ≠ 26)) :
      Reaches seed.toFinset u := by
    apply mask_sound _ (List.nodup_append.mp hd).2.1
    have bit := congrArg (fun n : ℕ => n.testBit u) cert
    have h : u < 304 := by omega
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,
      decide_eq_true h,Bool.and_true,Bool.or_eq_true,decide_eq_true_eq] at bit
    rcases bit with (((yes|e)|e)|e)|e <;> first | exact yes | omega
  by_cases small : t ≤ 303
  · exact (hseed t small low).mono (fun _ h => sub (List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_toFinset.mp h))))
  have h : Covers seed.toFinset 27 303 := fun u l r => hseed u r (.inl l)
  exact (grow 27 303 seed more hd h (by decide) t (by omega) (ht.trans long)).mono sub

-- Dilation gives disjoint blocks, since the new prime does not divide the old product.
private lemma dilate {b p H : ℕ} (bp : 0 < b) (pp : p.Prime) (np : ¬ p ∣ b)
    (room : 27*p + 27 ≤ H) (cov : Covers b.divisors 27 H) :
    Covers (b*p).divisors 27 (H*p) := by
  intro t low high
  have pos := pp.pos
  have sb : b.divisors ⊆ (b*p).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_pos bp pos).ne' (dvd_mul_right _ _)
  by_cases h : t ≤ H
  · exact (cov t low h).mono sb
  let j := (t-27)/p
  have jlo : 27 ≤ j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have jhi : j ≤ H := by
    apply le_of_mul_le_mul_right _ pos
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le t 27).trans high)
  let i := 27 + (t-27)%p
  have ihi : i ≤ H := by
    have := Nat.mod_lt (t-27) pos
    unfold i
    omega
  have eq : i + p*j = t := by
    have := Nat.div_add_mod (t-27) p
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

private lemma sigma_base : σ 1 B = 820800 := by
  unfold B
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (27*49*11) 29),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (27*49) 11),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 27 49),
    sigma_prime (by decide : Nat.Prime 11),sigma_prime (by decide : Nat.Prime 29),
    show 27 = 3^3 by rfl,show 49 = 7^2 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
  norm_num [sum_range_succ]

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 73 ≤ p) : ¬p ∣ B := by
  unfold B
  rw [show 27 = 3^3 by rfl,show 49 = 7^2 by rfl]
  simp only [hp.dvd_mul]
  rintro (((h|h)|h)|h)
  · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0 < 7) (hp.dvd_of_dvd_pow h); omega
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
    (ps : s.Prime) (pz : z.Prime) (hp : 73 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 73 ≤ x → ¬x ∣ C)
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


private def qs : List ℕ :=
  [73,79,83,89,97,101,103,107,109,113,127,131,
   137,139,149,151,157,163,167,173,179,181,191,193,
   197,199,211,223,227,229,233,239,241,251,257,263,
   269,271,277,281,283,293,307,311,313,317,331,337,
   347,349,353,359,367,373,379,383,389,397,401,409,
   419,421,431,433,439,443,449,457,461,463,467,479,
   487,491,499,503,509,521,523,541,547,557,563,569,
   571,577,587,593,599,601,607,613,617,619,631]

private def allQ : ℕ := 3051646967948970261844483624987703305488165692291003223330725306780000755291314146699904224289210965694411035892789381482430275087554277470635815630393233385208128753899631429954132180590435645048764320032317855071475028882665389687947

private def trial : ℕ := 557940830126698960967415390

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

private lemma no_small {p : ℕ} (pp : p.Prime) (hp : 73 ≤ p) : p.gcd trial = 1 := by
  have h : ∀ x ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71],
      ¬ p ∣ x := by
    intro x hx h
    have s : ∀ y ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71],
        0 < (y : ℕ) ∧ y < 73 := by decide
    have := Nat.le_of_dvd (s x hx).1 h
    have := (s x hx).2
    omega
  apply pp.coprime_iff_not_dvd.mpr
  rw [show trial = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71].prod by decide]
  intro d
  obtain ⟨x,hx,dx⟩ := hits pp d
  exact h x hx dx

set_option maxRecDepth 18000 in
private lemma second_list {q : ℕ} (hq : q.Prime) (m : 73 ≤ q) (v : q ≤ 634) :
    q ∈ qs ∧ q ∣ allQ := by
  have cert : ∀ i ∈ List.range 635, 73 ≤ i → Nat.gcd i trial = 1 → i ∣ allQ := by
    decide +kernel
  have d := cert q (List.mem_range.mpr (by omega)) m (no_small hq m)
  refine ⟨?_,d⟩
  rw [show allQ = qs.prod by decide +kernel] at d
  obtain ⟨x,hx,dx⟩ := hits hq d
  have h : ∀ y ∈ qs, y ≤ 634 ∧ Nat.gcd y trial = 1 := by decide +kernel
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

-- For a fixed excess and prefix, P = M*i+v is the product of the five
-- primes, and W = A*i+w is the product of their successors divided by 32.
-- Combine p ∣ P and p+1 ∣ 2W modulo p(p+1) before testing q.
private def safe (M v A w K p i : ℕ) : Prop :=
  let P := M*i+v
  let W := A*i+w
  i < K → p*p ≤ Nat.gcd P allQ →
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
  (∀ i ∈ List.range 412, 73 ≤ i → Nat.gcd i trial = 1 → i ∈ rows.map Prod.fst) ∧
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

private lemma no_pair {p q i M v A w K J : ℕ} (pp : p.Prime) (pq : q.Prime) (hp : 73 ≤ p)
    (mp : p ≤ 411) (hpq : p < q) (mq : q ≤ 634)
    {rows : List (ℕ × ℕ)} (hc : checked M v A w K J rows) (hi : i < K)
    (dp : p ∣ M*i+v) (dq : q ∣ M*i+v)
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
  exact ok hi ((Nat.mul_le_mul_left p hpq.le).trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ pos) g))
    q iq hpq dq sq

private def rows203 : List (ℕ × ℕ) :=
  [(73,891),(79,131),(83,0),(89,0),(97,0),(101,0),
   (103,1283),(107,0),(109,0),(113,0),(127,7307),(131,0),
   (137,0),(139,0),(149,0),(151,8111),(157,7392),(163,10695),
   (167,0),(173,0),(179,0),(181,0),(191,0),(193,3393),
   (197,0),(199,8411),(211,119),(223,0),(227,0),(229,9006),
   (233,0),(239,0),(241,0),(251,0),(257,0),(263,0),
   (269,0),(271,23299),(277,20990),(281,0),(283,6931),(293,0),
   (307,0),(311,0),(313,12328),(317,0),(331,10529),(337,38723),
   (347,0),(349,0),(353,0),(359,0),(367,54523),(373,0),
   (379,66631),(383,0),(389,0),(397,74217),(401,0),(409,896)]

set_option maxRecDepth 6000 in
private lemma sieve203 : checked 891904000 513639227 28557837 16446193 13087 5 rows203 := by decide +kernel

private def rows9317 : List (ℕ × ℕ) :=
  [(73,523),(79,273),(83,0),(89,0),(97,0),(101,0),
   (103,3401),(107,0),(109,0),(113,0),(127,4177),(131,0),
   (137,0),(139,0),(149,0),(151,8433),(157,9882),(163,209),
   (167,0),(173,0),(179,0),(181,0),(191,0),(193,17402),
   (197,0),(199,9173),(211,14151),(223,0),(227,0),(229,15018),
   (233,0),(239,0),(241,0),(251,0),(257,0),(263,0),
   (269,0),(271,2193),(277,7816),(281,0),(283,37541),(293,0),
   (307,0),(311,0),(313,45443),(317,0),(331,901),(337,21536),
   (347,0),(349,0),(353,0),(359,0),(367,67297),(373,0),
   (379,30853),(383,0),(389,0),(397,66669),(401,0),(409,68843)]

set_option maxRecDepth 6000 in
private lemma sieve9317 : checked 41228800000 11165375893 1310706243 354958861 7 1 rows9317 := by decide +kernel

private def rows1421 : List (ℕ × ℕ) :=
  [(73,135),(79,1979),(83,0),(89,0),(97,0),(101,0),
   (103,1271),(107,0),(109,0),(113,0),(127,4779),(131,0),
   (137,0),(139,0),(149,0),(151,6111),(157,3978),(163,5541),
   (167,0),(173,0),(179,0),(181,0),(191,0),(193,17515),
   (197,0),(199,10899),(211,8231),(223,0),(227,0),(229,3079),
   (233,0),(239,0),(241,0),(251,0),(257,0),(263,0),
   (269,0),(271,2003),(277,1926),(281,0),(283,5687),(293,0),
   (307,0),(311,0),(313,22750),(317,0),(331,20991),(337,54402),
   (347,0),(349,0),(353,0),(359,0),(367,58187),(373,0),
   (379,55549),(383,0),(389,0),(397,78518),(401,0),(409,43794)]

set_option maxRecDepth 6000 in
private lemma sieve1421 : checked 6245557760 3483954221 199904859 111512759 267 1 rows1421 := by decide +kernel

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


private lemma reach {p q r s z : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (pz : z.Prime) (hp : 73 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (small : p ≤ 10000) (smallR : r ≤ 1000000) (smallS : z ≤ 84000000) (t : ℕ) (ht : t ≤ 398000*p*q*r*s*z) (dv : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 26) :
    Reaches (B*p*q*r*s*z).divisors t := by
  have bp : 0 < B := by decide
  have pos := pp.pos
  have poq := pq.pos
  have por := pr.pos
  have pos' := ps.pos
  have poz := pz.pos
  by_cases low : t ≤ 398000
  · exact (base_interval t low (.inr dv)).mono (Nat.divisors_subset_of_dvd (by positivity)
      (by simp only [mul_assoc]; exact dvd_mul_right _ _))
  have np := coprime_B pp hp
  have nq := extend pq pp hpq (coprime_B pq (by omega))
  have nr := extend pr pq hqr (extend pr pp (by omega) (coprime_B pr (by omega)))
  have ns := extend ps pr hrs (extend ps pq (by omega) (extend ps pp
    (by omega) (coprime_B ps (by omega))))
  have nz := extend pz ps hsz (extend pz pr (by omega) (extend pz pq (by omega)
    (extend pz pp (by omega) (coprime_B pz (by omega)))))
  have a : Covers B.divisors 27 398000 := fun u l h => base_interval u h (.inl l)
  have b := dilate bp pp np (by omega) a
  have c := dilate (by positivity) pq nq (by omega) b
  have lq := Nat.le_mul_of_pos_right (398000*p) poq
  have d := dilate (by positivity) pr nr (by omega) c
  have lr := Nat.le_mul_of_pos_right (398000*p*q) por
  have lo : 398000*73*73*73 ≤ 398000*p*q*r :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) (hp.trans hpq.le)) ((hp.trans hpq.le).trans hqr.le)
  have e := dilate (by positivity) ps ns (by omega) d
  have ls := Nat.le_mul_of_pos_right (398000*p*q*r) pos'
  exact dilate (by positivity) pz nz (by omega) e t (by omega) ht


-- The multiplier p need not be coprime to b. The remainder i is below
-- 2p, so only p itself can collide with a scaled divisor. If it was
-- used, move it into the quotient before choosing the scaled subset.
private lemma rescale {b p H : ℕ} (bp : 0 < b) (lp : 27 ≤ p)
    (room : 27*p + 27 ≤ H) (cov : Covers b.divisors 27 H) :
    Covers (b*p).divisors 27 (H*p) := by
  intro t low high
  have pos : 0 < p := by omega
  have sb : b.divisors ⊆ (b*p).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_pos bp pos).ne' (dvd_mul_right _ _)
  by_cases h : t ≤ H
  · exact (cov t low h).mono sb
  let j := (t-27)/p
  have jlo : 27 ≤ j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have jhi : j ≤ H := by
    apply le_of_mul_le_mul_right _ pos
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le t 27).trans high)
  let i := 27 + (t-27)%p
  have ihi : i ≤ H := by
    have := Nat.mod_lt (t-27) pos
    unfold i
    omega
  have eq : i + p*j = t := by
    have := Nat.div_add_mod (t-27) p
    unfold i j
    omega
  obtain ⟨U,hU,eU⟩ := cov i (by unfold i; omega) ihi
  have lt : i < 2*p := by
    have := Nat.mod_lt (t-27) pos
    unfold i
    omega
  obtain ⟨T,hT,small,miss,k,kl,ku,eqk⟩ : ∃ T ⊆ b.divisors, (∑ d ∈ T, d) < 2*p ∧ p ∉ T ∧
      ∃ k, 27 ≤ k ∧ k ≤ H ∧ (∑ d ∈ T, d) + p*k = t := by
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


private def factor (a b c : ℕ) := 7^a*11^b*29^c

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => geom p n + p^(n+1)

private lemma geom_eq (p n : ℕ) : geom p n = ∑ i ∈ range (n+1), p^i := by
  induction n with
  | zero => simp [geom]
  | succ n ih => rw [geom,ih,← sum_range_succ]

private def total (a b c : ℕ) := 40*geom 7 (2+a)*geom 11 (1+b)*geom 29 (1+c)

private lemma prefix_sigma (a b c : ℕ) : σ 1 (B*factor a b c) = total a b c := by
  have h₁ := (show Nat.Coprime 27 7 by decide).pow_right (2+a)
  have h₂ := ((show Nat.Coprime 27 11 by decide).mul_left
    ((show Nat.Coprime 7 11 by decide).pow_left (2+a))).pow_right (1+b)
  have h₃ := (((show Nat.Coprime 27 29 by decide).mul_left
    ((show Nat.Coprime 7 29 by decide).pow_left (2+a))).mul_left
    ((show Nat.Coprime 11 29 by decide).pow_left (1+b))).pow_right (1+c)
  rw [show B*factor a b c = 27*7^(2+a)*11^(1+b)*29^(1+c) by unfold B factor; ring,
    isMultiplicative_sigma.map_mul_of_coprime h₃,isMultiplicative_sigma.map_mul_of_coprime h₂,
    isMultiplicative_sigma.map_mul_of_coprime h₁,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 29),show 27 = 3^3 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  unfold total
  simp only [geom_eq]
  rw [show (∑ i ∈ range (3+1), 3^i : ℕ) = 40 by decide]

private lemma exceptions {a b c t : ℕ} (m : factor a b c ≤ 14436)
    (g : Nat.gcd (B*factor a b c) (total a b c) ∣ t) (gap : t ∈ [2,5,6,26]) :
    t = 6 ∧ ((B*factor a b c = 85673511 ∧ total a b c = 167232000) ∨
    (B*factor a b c = 3932118729 ∧ total a b c = 7730400000) ∨
    (B*factor a b c = 599714577 ∧ total a b c = 1171042080)) := by
  have cert : ∀ x ∈ List.range 5, ∀ y ∈ List.range 4, ∀ z ∈ List.range 3,
      factor x y z ≤ 14436 → ∀ v ∈ [2,5,6,26], Nat.gcd (B*factor x y z) (total x y z) ∣ v →
      v = 6 ∧ ((B*factor x y z = 85673511 ∧ total x y z = 167232000) ∨
      (B*factor x y z = 3932118729 ∧ total x y z = 7730400000) ∨
      (B*factor x y z = 599714577 ∧ total x y z = 1171042080)) := by decide +kernel
  have ma : a < 5 := by
    by_contra! e
    exact (show ¬7^5 ≤ (14436 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      (((Nat.le_mul_of_pos_right _ (by positivity : 0 < 11^b)).trans
        (Nat.le_mul_of_pos_right _ (by positivity : 0 < 29^c))).trans m))
  have mb : b < 4 := by
    by_contra! e
    exact (show ¬11^4 ≤ (14436 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      (((Nat.le_mul_of_pos_left _ (by positivity : 0 < 7^a)).trans
        (Nat.le_mul_of_pos_right _ (by positivity : 0 < 29^c))).trans m))
  have mc : c < 3 := by
    by_contra! e
    exact (show ¬29^3 ≤ (14436 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 7^a*11^b)).trans m))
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

private lemma obstruct {p q r s z C S M v A w K J : ℕ} {rows : List (ℕ × ℕ)}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime) (pz : z.Prime) (hp : 73 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (eq : S*((p+1)*(q+1)*(r+1)*(s+1)*(z+1)) = 2*C*(p*q*r*s*z)+6) (lt : C*(p*q*r*s*z) < 10^21)
    (lower : 85673511 ≤ C) (cm : Nat.gcd M A = 1) (mp : 0 < M) (cong : A*v+1=M*w) (vr : v < M)
    (limit : 10^21 ≤ C*(M*K)) (cert : checked M v A w K J rows)
    (ca : 2*C = 6*A) (sm : 32*S = 6*M) : False := by
  have up : p ≤ 411 := by
    by_contra! h
    have lq : 412 ≤ q := Nat.le_trans h hpq.le
    have lr := lq.trans hqr.le
    have ls := lr.trans hrs.le
    have low := Nat.mul_le_mul lower (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h lq) lr) ls) (ls.trans hsz.le))
    exact (show ¬(85673511 : ℕ)*(412*412*412*412*412) < 10^21 by decide) (low.trans_lt lt)
  have uq : q ≤ 634 := by
    by_contra! h
    have lr : 635 ≤ r := Nat.le_trans h hqr.le
    have ls := lr.trans hrs.le
    have low := Nat.mul_le_mul lower (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul hp h) lr) ls) (ls.trans hsz.le))
    exact (show ¬(85673511 : ℕ)*(73*635*635*635*635) < 10^21 by decide) (low.trans_lt lt)
  obtain ⟨x,hx⟩ := plus_two pp (by omega)
  obtain ⟨y,hy⟩ := plus_two pq (by omega)
  obtain ⟨l,hl⟩ := plus_two pr (by omega)
  obtain ⟨u,hu⟩ := plus_two ps (by omega)
  obtain ⟨k,hk⟩ := plus_two pz (by omega)
  rw [hx,hy,hl,hu,hk,ca] at eq
  have norm : A*(p*q*r*s*z)+1 = M*(x*y*l*u*k) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
    linarith only [eq,congrArg (· * (x*y*l*u*k)) sm]
  obtain ⟨i,hi,hP,hW⟩ := parameter norm lt cm mp cong vr limit
  apply no_pair pp pq hp up hpq uq cert hi
  · rw [← hP]; simp only [mul_assoc]; exact dvd_mul_right _ _
  · rw [← hP]; simp only [mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · rw [hx,← hW]; exact ⟨y*l*u*k,by ring⟩
  · rw [hx,hy,← hW]; exact ⟨l*u*k,by ring⟩

private lemma no_gap {p q r s z a b c u t : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (pz : z.Prime) (hp : 73 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (hu : u = 1 ∨ 73 ≤ u) (ms : factor a b c*u ≤ 14436)
    (cop : Nat.Coprime (B*factor a b c) (p*q*r*s*z*u))
    (eq : σ 1 (B*factor a b c*(p*q*r*s*z*u)) = 2*(B*factor a b c*(p*q*r*s*z*u))+t)
    (lt : B*factor a b c*(p*q*r*s*z*u) < 10^21) : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 26 := by
  by_contra! bad
  rw [isMultiplicative_sigma.map_mul_of_coprime cop,prefix_sigma] at eq
  have dg : Nat.gcd (B*factor a b c) (total a b c) ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left (B*factor a b c) (total a b c)) (p*q*r*s*z*u)) 2)).mpr
    rw [← eq]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have h := (Nat.le_mul_of_pos_right _ (show 0 < u by omega)).trans ms
  obtain ⟨et,cases⟩ := exceptions h dg (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  have force : 203 ≤ factor a b c := by
    clear * - cases
    unfold B at cases
    omega
  have e : u = 1 := by
    by_contra e
    have mu := (Nat.mul_le_mul force (show 73 ≤ u by omega)).trans ms
    exact absurd mu (by decide)
  rw [e,mul_one,product_sigma pp pq pr ps pz hpq hqr hrs hsz,et,← mul_assoc 2] at eq
  rw [e,mul_one] at lt
  rcases cases with ⟨f,g⟩|⟨f,g⟩|⟨f,g⟩
  · rw [f,g] at eq
    rw [f] at lt
    exact obstruct pp pq pr ps pz hp hpq hqr hrs hsz eq lt (by decide)
      (M := 891904000) (A := 28557837) (v := 513639227) (w := 16446193) (K := 13087)
      (by decide) (by decide) (by decide) (by decide) (by decide) sieve203 (by decide) (by decide)
  · rw [f,g] at eq
    rw [f] at lt
    exact obstruct pp pq pr ps pz hp hpq hqr hrs hsz eq lt (by decide)
      (M := 41228800000) (A := 1310706243) (v := 11165375893) (w := 354958861) (K := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) sieve9317 (by decide) (by decide)
  · rw [f,g] at eq
    rw [f] at lt
    exact obstruct pp pq pr ps pz hp hpq hqr hrs hsz eq lt (by decide)
      (M := 6245557760) (A := 199904859) (v := 3483954221) (w := 111512759) (K := 267)
      (by decide) (by decide) (by decide) (by decide) (by decide) sieve1421 (by decide) (by decide)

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

private lemma tail_split {x : ℕ} (hp : 73 ≤ x) (a : ℕ) : x^a = 1 ∨ 73 ≤ x^a := by
  cases a with
  | zero => exact Or.inl (pow_zero _)
  | succ a => exact Or.inr (hp.trans (Nat.le_self_pow (by omega) _))

private lemma tail_mul {x y : ℕ} (h : x = 1 ∨ 73 ≤ x) (k : y = 1 ∨ 73 ≤ y) :
    x*y = 1 ∨ 73 ≤ x*y := by
  rcases h with rfl|h
  · simpa only [one_mul] using k
  exact Or.inr (h.trans (Nat.le_mul_of_pos_right _ (by omega)))

private lemma tail_coprime {p : ℕ} (pp : p.Prime) (hp : 73 ≤ p) (a b c : ℕ) :
    Nat.Coprime (B*factor a b c) p := by
  apply (pp.coprime_iff_not_dvd.mpr ?_).symm
  unfold factor
  simp only [pp.dvd_mul]
  rintro (h|(h|h)|h)
  · exact coprime_B pp hp h
  · have := Nat.le_of_dvd (by decide : 0 < 7) (pp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0 < 11) (pp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0 < 29) (pp.dvd_of_dvd_pow h); omega

set_option maxHeartbeats 1000000 in
private lemma no_weird {n p q r s z a b c i j k l o : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (pz : z.Prime) (hp : 73 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsz : s < z)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hi : 0 < i) (hj : 0 < j)
    (hk : 0 < k) (hl : 0 < l) (ho : 0 < o)
    (en : n = 3^3*(7^a*(11^b*(29^c*(p^i*(q^j*(r^k*(s^l*z^o))))))))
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
    exact (show ¬B*73*73*1000001*1000001*1000001 < 10^21 by decide) (b.trans_lt (le.trans_lt lt))
  have small : z ≤ 84000000 := by
    have bot := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp)
      (hp.trans hpq.le)) ((hp.trans hpq.le).trans hqr.le))
      (((hp.trans hpq.le).trans hqr.le).trans hrs.le)
    have h := (Nat.mul_le_mul_right z bot).trans_lt (le.trans_lt lt)
    clear * - h
    unfold B at h
    omega
  have ms : m ≤ 14436 := mass (a := 35) pp pq pr ps pz hp hpq hqr hrs hsz bp coprime_B
    (by rw [sigma_base]; decide) (by decide) (by decide) eqm lt prim
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t
    unfold t
    omega
  have dv : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 26 := by
    have cp := tail_coprime pp hp a b c
    have cq := tail_coprime pq (by omega) a b c
    have cr := tail_coprime pr (by omega) a b c
    have cs := tail_coprime ps (by omega) a b c
    have cz := tail_coprime pz (by omega) a b c
    have cop := ((((cp.mul_right cq).mul_right cr).mul_right cs).mul_right cz).mul_right
      (((((cp.pow_right i).mul_right (cq.pow_right j)).mul_right (cr.pow_right k)).mul_right
        (cs.pow_right l)).mul_right (cz.pow_right o))
    have hu : u = 1 ∨ 73 ≤ u := tail_mul (tail_mul (tail_mul (tail_mul (tail_split hp i)
      (tail_split (show 73 ≤ q by omega) j)) (tail_split (show 73 ≤ r by omega) k))
      (tail_split (show 73 ≤ s by omega) l)) (tail_split (show 73 ≤ z by omega) o)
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
    by_cases h : t ≤ 398000*p*q*r*s*z
    · exact (f t h dv).mono sub
    have lm : 27 ≤ m := by
      by_contra! l
      apply h
      apply bound_by_power pos prim eq eqm pz (by decide) dz
      rw [pow_one]
      unfold B
      omega
    have cov : Covers (B*p*q*r*s*z).divisors 27 (398000*p*q*r*s*z) := by
      intro v vl vu
      exact f v vu (by omega)
    have room : 27*m+27 ≤ 398000*p*q*r*s*z := by
      have low : 398000 ≤ 398000*p*q*r*s*z := by
        rw [mul_assoc,mul_assoc,mul_assoc,mul_assoc]
        exact Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have high := bound_by_power (u := 398000*m) pos prim eq eqm pz (by decide) dz (by
      rw [pow_one,mul_assoc 398000]
      rw [mul_comm m z,← mul_assoc 398000 z m]
      exact Nat.mul_le_mul_right m (show 2*B ≤ 398000*z by unfold B; omega))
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

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro xs ys h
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
  exact no_weird pp pq pr ps pz hp (by omega) (by omega) (by omega) (by omega)
    h₂.2.2.1 h₃.2.2.1 h₄.2.2.1 hi hj hk hl ho rfl
