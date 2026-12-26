import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/- Erdős 470, #276871 H1 by @AndrewRegnier. Proof by @pankajarm.
The conclusion follows directly from the eight-factor argument for
#257840 H1 by @pankajarm (proof blob 126a73720175fa54394914370cfb98461cff69e3).
Take the fifth prime to be 31. The remaining primes start at 33 or
higher, and the exponent of 3 is at least three. These are stronger
bounds than the 29 and two needed by the general argument. -/
namespace W470
/- The finite subset-sum certificate is adapted from
@AllInStride (proof blob 8e5dc40d400ee75bc818acee09222fa12ad61d5a).
The complement argument there credits @bdolan02, PRs #235310 and #235023.
Here the divisors come from 3²·11·13·19. -/
open Finset ArithmeticFunction

/-- A subset of the proper divisors whose sum is the excess complements to a
subset summing to `n`.  This is the small specialization of the cited
`bdolan02` complement argument. -/
private lemma pseudoperfect_of_excess_subset {n E : ℕ}
    (hn : 0 < n)
    (hproper : (∑ d ∈ n.properDivisors, d) = n + E)
    {s : Finset ℕ} (hsub : s ⊆ n.properDivisors) (hsum : ∑ d ∈ s, d = E) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ s, sdiff_subset, ?_⟩
  have hsplit := sum_sdiff (f := fun d : ℕ => d) hsub
  omega

def Represented (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ s ⊆ S, ∑ d ∈ s, d = x

def Cover (m : ℕ) : Prop :=
  ∀ x : ℕ, 65 ≤ x → 2*x ≤ m → Represented m.divisors x

private def prefixDivisors : List ℕ :=
  [1, 3, 9, 11, 13, 19, 33, 39, 57]

/-- Capped subset-sum dynamic program.  Capping keeps the executable
certificate linear in the target interval rather than exponential in the
number of divisors. -/
private def reachable (cap : ℕ) : List ℕ → Finset ℕ
  | [] => {0}
  | d :: ds =>
      let old := reachable cap ds
      old ∪ (old.image (d + ·)).filter (· ≤ cap)

private lemma mem_reachable_is_represented {cap x : ℕ} {ds : List ℕ}
    (hnd : ds.Nodup) (hx : x ∈ reachable cap ds) :
    Represented ds.toFinset x := by
  induction ds generalizing x with
  | nil =>
      simp only [reachable, mem_singleton] at hx
      subst x
      exact ⟨∅, empty_subset _, by simp⟩
  | cons d ds ih =>
      have hdmem : d ∉ ds := (List.nodup_cons.mp hnd).1
      have hnd' : ds.Nodup := (List.nodup_cons.mp hnd).2
      simp only [reachable, mem_union, mem_filter, mem_image] at hx
      rcases hx with hx | ⟨⟨y, hy, rfl⟩, _⟩
      · obtain ⟨s, hs, hsum⟩ := ih hnd' hx
        exact ⟨s, hs.trans (by simp), hsum⟩
      · obtain ⟨s, hs, hsum⟩ := ih hnd' hy
        have hdnot : d ∉ s := fun h => hdmem (List.mem_toFinset.mp (hs h))
        refine ⟨insert d s, ?_, ?_⟩
        · simpa only [List.toFinset_cons] using insert_subset_insert d hs
        · rw [sum_insert hdnot, hsum]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma prefix_check :
    ∀ x ∈ Finset.Icc 39 146, x ∈ reachable 146 prefixDivisors := by
  decide +kernel

private lemma represented_mono {S T : Finset ℕ} {x : ℕ}
    (hST : S ⊆ T) (hx : Represented S x) : Represented T x := by
  obtain ⟨s, hs, hsum⟩ := hx
  exact ⟨s, hs.trans hST, hsum⟩

/-- Append one coin to an already covered interval.  The inequality on `a`
is precisely what makes the translated old interval overlap the old one. -/
private lemma represented_insert_interval {S : Finset ℕ} {L U a : ℕ}
    (hcov : ∀ x, L ≤ x → x ≤ U → Represented S x)
    (hLpos : 0 < L) (hLU : L ≤ U) (ha : a ∉ S) (haU : a ≤ U - L + 1) :
    ∀ x, L ≤ x → x ≤ U + a → Represented (insert a S) x := by
  intro x hxL hxU
  by_cases hxold : x ≤ U
  · exact represented_mono (subset_insert a S) (hcov x hxL hxold)
  · have hale : a ≤ x := by omega
    have hxaL : L ≤ x - a := by omega
    have hxaU : x - a ≤ U := by omega
    obtain ⟨s, hs, hsum⟩ := hcov (x - a) hxaL hxaU
    have hanot : a ∉ s := fun h => ha (hs h)
    refine ⟨insert a s, insert_subset_insert a hs, ?_⟩
    rw [sum_insert hanot, hsum]
    omega


set_option maxHeartbeats 1600000 in
/-- The nine small divisors of 3²·11·13·19 cover [39,146]. Starting
at 39 gives enough overlap to append 99. Ten overlapping translates
then reach 18092, beyond half the seed. The finite check uses the method
of @AllInStride. -/
lemma seed : Cover 24453 := by
  let S0 := prefixDivisors.toFinset
  let S1 := insert 99 S0
  let S2 := insert 171 S1
  let S3 := insert 247 S2
  let S4 := insert 429 S3
  let S5 := insert 741 S4
  let S6 := insert 1287 S5
  let S7 := insert 2717 S6
  let S8 := insert 2223 S7
  let S9 := insert 1881 S8
  let S10 := insert 8151 S9
  have hprefix : S10 ⊆ (24453 : ℕ).divisors := by
    intro d hdm
    apply Nat.mem_divisors.mpr
    refine ⟨?_, by decide⟩
    simp only [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, S0, prefixDivisors, mem_insert,
      List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hdm
    rcases hdm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have h0 : ∀ x, 39 ≤ x → x ≤ 146 → Represented S0 x := by
    intro x hx39 hx146
    exact mem_reachable_is_represented (by decide : prefixDivisors.Nodup)
      (prefix_check x (Finset.mem_Icc.mpr ⟨hx39, hx146⟩))
  have h1 : ∀ x, 39 ≤ x → x ≤ 245 → Represented S1 x := by
    exact represented_insert_interval (S := S0) (L := 39) (U := 146) (a := 99)
      h0 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h2 : ∀ x, 39 ≤ x → x ≤ 416 → Represented S2 x := by
    exact represented_insert_interval (S := S1) (L := 39) (U := 245) (a := 171)
      h1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h3 : ∀ x, 39 ≤ x → x ≤ 663 → Represented S3 x := by
    exact represented_insert_interval (S := S2) (L := 39) (U := 416) (a := 247)
      h2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h4 : ∀ x, 39 ≤ x → x ≤ 1092 → Represented S4 x := by
    exact represented_insert_interval (S := S3) (L := 39) (U := 663) (a := 429)
      h3 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h5 : ∀ x, 39 ≤ x → x ≤ 1833 → Represented S5 x := by
    exact represented_insert_interval (S := S4) (L := 39) (U := 1092) (a := 741)
      h4 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h6 : ∀ x, 39 ≤ x → x ≤ 3120 → Represented S6 x := by
    exact represented_insert_interval (S := S5) (L := 39) (U := 1833) (a := 1287)
      h5 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h7 : ∀ x, 39 ≤ x → x ≤ 5837 → Represented S7 x := by
    exact represented_insert_interval (S := S6) (L := 39) (U := 3120) (a := 2717)
      h6 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h8 : ∀ x, 39 ≤ x → x ≤ 8060 → Represented S8 x := by
    exact represented_insert_interval (S := S7) (L := 39) (U := 5837) (a := 2223)
      h7 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h9 : ∀ x, 39 ≤ x → x ≤ 9941 → Represented S9 x := by
    exact represented_insert_interval (S := S8) (L := 39) (U := 8060) (a := 1881)
      h8 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h10 : ∀ x, 39 ≤ x → x ≤ 18092 → Represented S10 x := by
    exact represented_insert_interval (S := S9) (L := 39) (U := 9941) (a := 8151)
      h9 (by norm_num) (by norm_num) (by decide) (by norm_num)
  intro x hx65 hx
  exact represented_mono hprefix (h10 x (by omega) (by omega))

/-- For each residue choose a subset of divisors of the seed prime to p. -/
private def seedResidues (p r : ℕ) : Finset ℕ :=
  let sets : List (Finset ℕ) :=
    if p = 3 then
      [{1, 11}, {13}, {11}]
    else if p = 11 then
      [{3, 19}, {3, 9}, {13}, {1, 13}, {9, 39},
       {247}, {39}, {117}, {19}, {1, 19},
       {3, 117}]
    else if p = 13 then
      [{11, 171}, {209}, {171}, {1, 171}, {3, 209},
       {57}, {19}, {33}, {99}, {1, 99},
       {3, 33}, {3, 99}, {11, 209}]
    else
      [{9, 143}, {39}, {1, 39}, {117}, {99},
       {1, 99}, {3, 117}, {3, 99}, {13, 33}, {1, 13, 33},
       {143}, {429}, {1, 429}, {3, 143}, {33},
       {1, 33}, {13, 117}, {3, 33}, {33, 99}]
  sets.getD r ∅

set_option maxHeartbeats 2000000 in
private lemma seedResidues_checked (p : ℕ) (hp : p = 3 ∨ p = 11 ∨ p = 13 ∨ p = 19) :
    ∀ r ∈ Finset.range p,
      (∀ d ∈ seedResidues p r, d ∣ 24453 ∧ ¬ p ∣ d) ∧
      p ≤ (∑ d ∈ seedResidues p r, d) ∧
      (∑ d ∈ seedResidues p r, d) ≤ 500 ∧
      (∑ d ∈ seedResidues p r, d) % p = r := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide +kernel

lemma extras {p m x : ℕ} (hp : p = 3 ∨ p = 11 ∨ p = 13 ∨ p = 19) (hd : 24453 ∣ m) (hm : 0 < m) :
    ∃ t : Finset ℕ, t ⊆ m.divisors ∧ (∀ d ∈ t, ¬ p ∣ d) ∧
      p ≤ (∑ d ∈ t, d) ∧ (∑ d ∈ t, d) ≤ 500 ∧ (∑ d ∈ t, d) % p = x % p := by
  have hr : x % p ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  obtain ⟨hdiv, hs⟩ := seedResidues_checked p hp (x % p) hr
  refine ⟨seedResidues p (x % p), ?_, fun d h => (hdiv d h).2, hs⟩
  intro d h
  exact Nat.mem_divisors.mpr ⟨(hdiv d h).1.trans hd, hm.ne'⟩


/- The low digits use divisors that are prime to p. All higher digits
are multiples of p. This makes the two finite sets disjoint. -/
private def Digits (m p : ℕ) : Prop :=
  ∀ x : ℕ, m < 2*x → ∃ t : Finset ℕ, t ⊆ m.divisors ∧
    (∀ d ∈ t, ¬p ∣ d) ∧ (∑ d ∈ t, d) + 65*p ≤ x ∧
    (∑ d ∈ t, d) % p = x % p

private lemma append_one {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hc : Cover m) (low : Digits m p) : Cover (m*p) := by
  intro x hx hx2
  have hsub : m.divisors ⊆ (m*p).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans
      (dvd_mul_right _ _), (Nat.mul_pos hm hp).ne'⟩
  by_cases hsmall : 2*x ≤ m
  · exact represented_mono hsub (hc x hx hsmall)
  obtain ⟨t,ht,hnd,hsl,hmod⟩ := low x (by omega)
  let s := ∑ d ∈ t, d
  have hd : p ∣ x - s := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hs := Nat.mod_add_div s p
    have hx' := Nat.mod_add_div x p
    have he : x - s = p * (x / p - s / p) := by
      rw [Nat.mul_sub]
      change s % p = x % p at hmod
      omega
    rw [he, Nat.mul_mod_right]
  obtain ⟨y, hy⟩ := hd
  change s + 65*p ≤ x at hsl
  have hxy : x = s + p*y := by omega
  have hy1 : 65 ≤ y := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [Nat.mul_comm p 65]
    omega
  have hy2 : 2*y ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [Nat.mul_left_comm p 2, Nat.mul_comm p m]
    omega
  obtain ⟨u,hu,hsu⟩ := hc y hy1 hy2
  have hdis : Disjoint t (u.image (fun d => p*d)) := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha ha'
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp ha'
    exact hnd _ ha (dvd_mul_right _ _)
  refine ⟨t ∪ u.image (fun d => p*d), ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hsub (ht ha)
    obtain ⟨d,hdu,rfl⟩ := Finset.mem_image.mp ha
    have hd' := (Nat.mem_divisors.mp (hu hdu)).1
    refine Nat.mem_divisors.mpr ⟨?_,(Nat.mul_pos hm hp).ne'⟩
    rw [Nat.mul_comm m]
    exact Nat.mul_dvd_mul_left p hd'
  · rw [Finset.sum_union hdis, Finset.sum_image, ← Finset.mul_sum, hsu]
    · exact hxy.symm
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h

private lemma append_pow {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hc : Cover m) (low : Digits m p) (k : ℕ) : Cover (m*p^k) := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    have hh := Nat.mul_pos hm (pow_pos hp k)
    apply append_one hh hp ih
    intro x hx
    obtain ⟨t,ht,ht',ha,hb⟩ := low x
      (lt_of_le_of_lt (Nat.le_mul_of_pos_right m (pow_pos hp k)) hx)
    refine ⟨t,?_,ht',ha,hb⟩
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (ht hd)).1.trans
      (dvd_mul_right _ _),hh.ne'⟩

lemma fresh_pow {m p : ℕ} (hc : Cover m) (hp : 23 ≤ p)
    (hb : 138*p ≤ m) (hcop : p.Coprime m) (k : ℕ) : Cover (m*p^k) := by
  apply append_pow (by omega) (by omega) hc _ k
  intro x hx
  have hmod := Nat.mod_lt x (show 0 < p by omega)
  obtain ⟨t,ht,hts⟩ := hc (x%p+p+p+p) (by omega) (by omega)
  refine ⟨t,ht,?_,by omega,by rw [hts, Nat.add_mod_right, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_mod]⟩
  intro d hd hpd
  have hdv := hpd.trans (Nat.mem_divisors.mp (ht hd)).1
  have he := hcop.gcd_eq_one
  rw [Nat.gcd_eq_left hdv] at he
  omega

lemma extra_pow {m p : ℕ} (hc : Cover m) (hb : 24453 ≤ m)
    (hd : 24453 ∣ m) (hp : p = 3 ∨ p = 11 ∨ p = 13 ∨ p = 19) (k : ℕ) : Cover (m*p^k) := by
  apply append_pow (by omega) (by omega) hc _ k
  intro x hx
  obtain ⟨t,ht,hnd,_,hs,hmod⟩ := extras (x := x) hp hd (by omega)
  exact ⟨t,ht,hnd,by omega,hmod⟩


lemma base {w a b c : ℕ} (hw : 2 ≤ w) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Cover (3^w*11^a*13^b*19^c) ∧ 24453 ∣ 3^w*11^a*13^b*19^c ∧
    24453 ≤ 3^w*11^a*13^b*19^c := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hw
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [show 3^(2+u)*11^(1+v)*13^(1+t)*19^(1+s) = 24453*3^u*11^v*13^t*19^s by
    rw [pow_add, pow_add, pow_add, pow_add]; ring]
  have h3 := Nat.le_mul_of_pos_right 24453 (show 0 < 3^u by positivity)
  have h11 := Nat.le_mul_of_pos_right (24453 * 3^u) (show 0 < 11^v by positivity)
  have h13 := Nat.le_mul_of_pos_right (24453 * 3^u * 11^v) (show 0 < 13^t by positivity)
  have h19 := Nat.le_mul_of_pos_right (24453 * 3^u * 11^v * 13^t) (show 0 < 19^s by positivity)
  have d3 : 24453 ∣ 24453*3^u := dvd_mul_right _ _
  have d11 : 24453 ∣ 24453*3^u*11^v := d3.trans (dvd_mul_right _ _)
  have d13 : 24453 ∣ 24453*3^u*11^v*13^t := d11.trans (dvd_mul_right _ _)
  have c3 := extra_pow (p := 3) seed (le_refl _) (dvd_refl _) (by decide) u
  have c11 := extra_pow (p := 11) c3 h3 d3 (by decide) v
  have c13 := extra_pow (p := 13) c11 (h3.trans h11) d11 (by decide) t
  have c19 := extra_pow (p := 19) c13 ((h3.trans h11).trans h13) d13 (by decide) s
  exact ⟨c19, d13.trans (dvd_mul_right _ _), ((h3.trans h11).trans h13).trans h19⟩


def geo (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => geo p j * p + 1

def number (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map fun x => x.1 ^ x.2).prod

def total (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map fun x => geo x.1 x.2).prod

private theorem geo_pos (p e : ℕ) : 0 < geo p e := by
  cases e <;> simp [geo]

private theorem pow_pos_of {p e : ℕ} (hp : 0 < p) : 0 < p ^ e := by
  positivity

private theorem geo_ge_pow {p e : ℕ} (_hp : 0 < p) : p ^ e ≤ geo p e := by
  induction e with
  | zero => simp [geo]
  | succ e ih =>
      rw [geo, pow_succ]
      exact Nat.mul_le_mul_right p ih |>.trans (Nat.le_add_right _ _)

private theorem geo_gt_pow {p e : ℕ} (hp : 0 < p) (he : 0 < e) :
    p ^ e < geo p e := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  rw [geo, pow_succ]
  have h := geo_ge_pow (p := p) (e := j) hp
  nlinarith

private theorem geo_tel {p e : ℕ} (hp : 0 < p) :
    geo p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [geo, Nat.sub_add_cancel hp]
  | succ e ih =>
      rw [geo, pow_succ]
      have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp
      nlinarith

private theorem geo_ratio {p e lo : ℕ} (hl : 2 ≤ lo) (hp : lo ≤ p) (_he : 0 < e) :
    geo p e * (lo - 1) < p ^ e * lo := by
  have hp0 : 0 < p := by omega
  have hlo0 : 0 < lo := by omega
  have hbasic : geo p e * (p - 1) < p ^ e * p := by
    have ht := geo_tel (p := p) (e := e) hp0
    rw [pow_succ] at ht
    omega
  have hcross : p * (lo - 1) ≤ lo * (p - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_comm lo p]
    omega
  have h1 := Nat.mul_le_mul_left (geo p e) hcross
  have h2 := Nat.mul_lt_mul_of_pos_left hbasic hlo0
  have h3 : geo p e * (p * (lo - 1)) < p ^ e * (p * lo) := by
    nlinarith
  have h3' : p * (geo p e * (lo - 1)) < p * (p ^ e * lo) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using h3
  exact (Nat.mul_lt_mul_left hp0).mp h3'

lemma n_cons (p j : ℕ) (fs : List (ℕ × ℕ)) :
    number ((p,j)::fs) = p^j * number fs := by simp [number]

lemma s_cons (p j : ℕ) (fs : List (ℕ × ℕ)) :
    total ((p,j)::fs) = geo p j * total fs := by simp [total]

private theorem geo_eq_sum (p e : ℕ) :
    geo p e = ∑ i ∈ Finset.range (e+1), p^i := by
  induction e with
  | zero => simp [geo]
  | succ e ih =>
      rw [geo, geom_sum_succ, ← ih]
      ac_rfl

private theorem coprime_tail {p e : ℕ} (hp : p.Prime) :
    ∀ (fs : List (ℕ × ℕ)),
      (∀ x ∈ fs, x.1.Prime ∧ p < x.1) →
      Nat.Coprime (p^e) (number fs) := by
  intro fs
  induction fs with
  | nil => simp [number]
  | cons x fs ih =>
      intro h
      have hx := h x (List.mem_cons_self ..)
      have htail : ∀ y ∈ fs, y.1.Prime ∧ p < y.1 :=
        fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [number, List.map_cons, List.prod_cons]
      exact ((Nat.coprime_primes hp hx.1).mpr (by omega)).pow e x.2 |>.mul_right (ih htail)

theorem sigma_list (fs : List (ℕ × ℕ))
    (h : ∀ x ∈ fs, x.1.Prime)
    (hp : fs.Pairwise (fun x y => x.1 < y.1)) :
    ArithmeticFunction.sigma 1 (number fs) = total fs := by
  induction fs with
  | nil => simp [number, total]
  | cons x fs ih =>
      have hx : x.1.Prime := h x (List.mem_cons_self ..)
      have hpair := List.pairwise_cons.mp hp
      have htail : ∀ y ∈ fs, y.1.Prime :=
        fun y hy => h y (List.mem_cons_of_mem _ hy)
      have hcop : Nat.Coprime (x.1^x.2) (number fs) :=
        coprime_tail hx fs (fun y hy => ⟨htail y hy, hpair.1 y hy⟩)
      change ArithmeticFunction.sigma 1 (x.1^x.2 * number fs) =
        geo x.1 x.2 * total fs
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
        ih htail hpair.2, ArithmeticFunction.sigma_one_apply_prime_pow hx,
        geo_eq_sum]

private theorem deficient_sigma_lt {d : ℕ} (h : d.Deficient) :
    sigma 1 d < 2*d := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  simpa [two_mul] using Nat.add_lt_add_right h d

private theorem sigma_prime_pow_succ {p k : ℕ} (hp : p.Prime) :
    sigma 1 (p^(k+1)) = p * sigma 1 (p^k) + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, geom_sum_succ]

theorem modest {n E p : ℕ} (hn : 0 < n) (hp : p.Prime) (hp35 : 35 ≤ p)
    (hd : p ∣ n) (hmin : ∀ d ∈ n.properDivisors, d.Deficient)
    (he : sigma 1 n = 2*n + E) : 17 * E < n := by
  let e := n.factorization p
  let m := ordCompl[p] n
  have hepos : 0 < e := hp.factorization_pos_of_dvd hn.ne' hd
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hepos.ne'
  have hsplit : p^(k+1) * m = n := by
    simpa [e, hk, m] using Nat.ordProj_mul_ordCompl_eq_self n p
  have hmpos : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hm
    have hz : n = 0 := by rw [← hsplit, hm, mul_zero]
    omega
  let d := p^k * m
  have hdpos : 0 < d := Nat.mul_pos (pow_pos hp.pos k) hmpos
  have hnform : p*d = n := by
    rw [← hsplit]
    simp only [d, pow_succ]
    ring
  have hdn : d ∣ n := ⟨p, by rw [← hnform, mul_comm]⟩
  have hdlt : d < n := by
    have hh := Nat.mul_lt_mul_of_pos_right hp.one_lt hdpos
    simpa [hnform] using hh
  have hdef : d.Deficient := hmin d (Nat.mem_properDivisors.mpr ⟨hdn, hdlt⟩)
  have hsigDlt : sigma 1 d < 2*d := deficient_sigma_lt hdef
  have hcop : p.Coprime m := Nat.coprime_ordCompl hp hn.ne'
  have hsigN : sigma 1 n = sigma 1 (p^(k+1)) * sigma 1 m := by
    rw [← hsplit]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left (k+1))
  have hsigD : sigma 1 d = sigma 1 (p^k) * sigma 1 m := by
    dsimp only [d]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left k)
  have hsigpk : 1 ≤ sigma 1 (p^k) :=
    sigma_pos 1 _ (pow_ne_zero k hp.ne_zero)
  have hlocal : sigma 1 (p^(k+1)) ≤ (p+1) * sigma 1 (p^k) := by
    rw [sigma_prime_pow_succ hp]
    nlinarith
  have hsigle : sigma 1 n ≤ (p+1) * sigma 1 d := by
    rw [hsigN, hsigD]
    calc
      _ ≤ ((p+1) * sigma 1 (p^k)) * sigma 1 m :=
        Nat.mul_le_mul_right _ hlocal
      _ = _ := by ring
  have hE : E < 2*d := by
    rw [he] at hsigle
    have hstrict := hsigle.trans_lt (Nat.mul_lt_mul_of_pos_left hsigDlt (by omega))
    rw [← hnform] at hstrict
    nlinarith
  calc
    17*E < 17*(2*d) := Nat.mul_lt_mul_of_pos_left hE (by omega)
    _ = 34*d := by ring
    _ < p*d := Nat.mul_lt_mul_of_pos_right (by omega) hdpos
    _ = n := hnform

/- Nine divisors of 3²·11·13·19 suffice for all sums below
65 except 2, 5, 6, 7, 8, 18 and 38. -/
private def smallCoins : List ℕ := [1, 3, 9, 11, 13, 19, 33, 39, 57]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private lemma smallCoins_check :
    ∀ x ∈ Finset.range 65,
      x = 2 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 18 ∨ x = 38 ∨ x ∈ reachable 64 smallCoins := by
  decide +kernel

private lemma sum37 {n E : ℕ} (heq : sigma 1 n = 2*n+E) :
    (∑ d ∈ n.properDivisors, d) = n + E := by
  have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [← sigma_one_apply, heq] at h
  omega

set_option maxHeartbeats 1500000 in
lemma small35 {n E : ℕ} (hw : n.Weird) (heq : sigma 1 n = 2*n+E)
    (hsize : 17*E < n) (hc : Cover n) (hd : 24453 ∣ n) (hb : 24453 < n) :
    E = 2 ∨ E = 5 ∨ E = 6 ∨ E = 7 ∨ E = 8 ∨ E = 18 ∨ E = 38 := by
  have hproper := sum37 heq
  have hshort : E < 65 := by
    clear hd
    by_contra! h
    obtain ⟨s,hsd,hse⟩ := hc E h (by omega)
    have ht : s ⊆ n.properDivisors := by
      intro d hds
      have hle : d ≤ ∑ b ∈ s, b :=
        Finset.single_le_sum (f := fun b => b) (fun _ _ => Nat.zero_le _) hds
      exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hsd hds)).1, by omega⟩
    exact hw.2 (pseudoperfect_of_excess_subset hw.1.pos hproper ht hse)
  rcases smallCoins_check E (Finset.mem_range.mpr hshort) with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  obtain ⟨s, hsub, hsum⟩ := mem_reachable_is_represented (by decide : smallCoins.Nodup) h
  have hcoins : smallCoins.toFinset ⊆ n.properDivisors := by
    intro d hdm
    have hdD : d ∣ 24453 := by
      simp only [smallCoins, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hdm
      rcases hdm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact Nat.mem_properDivisors.mpr
      ⟨hdD.trans hd, lt_of_le_of_lt (Nat.le_of_dvd (by norm_num) hdD) hb⟩
  exact (hw.2 (pseudoperfect_of_excess_subset hw.1.pos hproper (hsub.trans hcoins) hsum)).elim



lemma large_last {m s n r k : ℕ} (hm : 800000000 ≤ m) (hr : 40 ≤ r)
    (pr : r.Prime) (hk : 1 ≤ k) (hn : n = m * r^k) (hnlt : n < 10^21)
    (hmin : ∀ d ∈ n.properDivisors, d.Deficient) (hsm : sigma 1 m = s)
    (hab : 2*n < s * geo r k) (hgap : m < 138*r) :
    m < 373000000000 ∧ s < 2*m ∧ 2*m - s < 276 := by
  have hk1 : k = 1 := by
    by_contra hne
    have hr0 : 5000000 ≤ r := by omega
    have hr2 : 5000000 ^ 2 ≤ r ^ k :=
      (Nat.pow_le_pow_left hr0 2).trans (Nat.pow_le_pow_right pr.pos (by omega))
    have hsize := Nat.mul_le_mul hm hr2
    rw [← hn] at hsize
    omega
  subst k
  rw [pow_one] at hn
  have hcap : m < 373000000000 := by
    by_contra h
    have hlarge := Nat.mul_le_mul (show 373000000000 ≤ m by omega)
      (show 2700000000 ≤ r by omega)
    rw [← hn] at hlarge
    omega
  have hlt : m < n := by
    have h := Nat.mul_lt_mul_of_pos_left pr.one_lt (show 0 < m by omega)
    simpa only [mul_one, hn] using h
  have hdef := hmin m (Nat.mem_properDivisors.mpr ⟨⟨r, hn⟩, hlt⟩)
  have hs : s < 2*m := by
    rw [← hsm, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simpa [two_mul] using Nat.add_lt_add_right hdef m
  refine ⟨hcap, hs, ?_⟩
  rw [hn, geo, geo, one_mul, mul_add, mul_one, ← mul_assoc] at hab
  by_contra h
  have hbad := Nat.mul_le_mul_right r (show s + 276 ≤ 2*m by omega)
  rw [add_mul] at hbad
  omega



set_option maxHeartbeats 2400000 in
private theorem liml {l p q r w a b c d i j k : ℕ}
    (hw2 : 2 ≤ w) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hl : 29 ≤ l) (hp31 : 31 ≤ p) (hlp : l < p) (hpq : p < q) (hqr : q < r)
    :
    let fs : List (ℕ × ℕ) := [(3,w),(11,a),(13,b),(19,c),(l,d),(p,i),(q,j),(r,k)]
    2*number fs < total fs → l < 170 := by
  intro fs hav
  by_contra! high
  have z0 := (geo_ratio (lo := 3) (p := 3) (e := w) (by decide) (by omega) (by omega)).le
  have z1 := Nat.mul_le_mul z0
    (geo_ratio (lo := 11) (p := 11) (e := a) (by decide) (by omega) (by omega)).le
  have z2 := Nat.mul_le_mul z1
    (geo_ratio (lo := 13) (p := 13) (e := b) (by decide) (by omega) (by omega)).le
  have z3 := Nat.mul_le_mul z2
    (geo_ratio (lo := 19) (p := 19) (e := c) (by decide) (by omega) (by omega)).le
  have z4 := Nat.mul_le_mul z3
    (geo_ratio (lo := 170) (p := l) (e := d) (by decide) (by omega) (by omega)).le
  have z5 := Nat.mul_le_mul z4
    (geo_ratio (lo := 170) (p := p) (e := i) (by decide) (by omega) (by omega)).le
  have z6 := Nat.mul_le_mul z5
    (geo_ratio (lo := 170) (p := q) (e := j) (by decide) (by omega) (by omega)).le
  have z7 := Nat.mul_le_mul z6
    (geo_ratio (lo := 170) (p := r) (e := k) (by decide) (by omega) (by omega)).le
  have hz : total fs * (2*10*12*18*169*169*169*169) ≤
      number fs * (3*11*13*19*170*170*170*170) := by
    simpa only [fs, s_cons, n_cons, show total [] = 1 by rfl, show number [] = 1 by rfl,
      one_mul, Nat.reduceSub, mul_one, mul_assoc, mul_left_comm, mul_comm] using z7
  omega

set_option maxHeartbeats 2400000 in
private theorem limp {l p q r w a b c d i j k : ℕ}
    (hw2 : 2 ≤ w) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hl : 29 ≤ l) (hp31 : 31 ≤ p) (hlp : l < p) (hpq : p < q) (hqr : q < r)
    :
    let fs : List (ℕ × ℕ) := [(3,w),(11,a),(13,b),(19,c),(l,d),(p,i),(q,j),(r,k)]
    2*number fs < total fs → p < 1000 := by
  intro fs hav
  by_contra! high
  have z0 := (geo_ratio (lo := 3) (p := 3) (e := w) (by decide) (by omega) (by omega)).le
  have z1 := Nat.mul_le_mul z0
    (geo_ratio (lo := 11) (p := 11) (e := a) (by decide) (by omega) (by omega)).le
  have z2 := Nat.mul_le_mul z1
    (geo_ratio (lo := 13) (p := 13) (e := b) (by decide) (by omega) (by omega)).le
  have z3 := Nat.mul_le_mul z2
    (geo_ratio (lo := 19) (p := 19) (e := c) (by decide) (by omega) (by omega)).le
  have z4 := Nat.mul_le_mul z3
    (geo_ratio (lo := 29) (p := l) (e := d) (by decide) (by omega) (by omega)).le
  have z5 := Nat.mul_le_mul z4
    (geo_ratio (lo := 1000) (p := p) (e := i) (by decide) (by omega) (by omega)).le
  have z6 := Nat.mul_le_mul z5
    (geo_ratio (lo := 1000) (p := q) (e := j) (by decide) (by omega) (by omega)).le
  have z7 := Nat.mul_le_mul z6
    (geo_ratio (lo := 1000) (p := r) (e := k) (by decide) (by omega) (by omega)).le
  have hz : total fs * (2*10*12*18*28*999*999*999) ≤
      number fs * (3*11*13*19*29*1000*1000*1000) := by
    simpa only [fs, s_cons, n_cons, show total [] = 1 by rfl, show number [] = 1 by rfl,
      one_mul, Nat.reduceSub, mul_one, mul_assoc, mul_left_comm, mul_comm] using z7
  omega

set_option maxHeartbeats 2400000 in
private theorem limq2 {l p q r w a b c d i j k : ℕ}
    (hw2 : 2 ≤ w) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hl : 29 ≤ l) (hp31 : 31 ≤ p) (hlp : l < p) (hpq : p < q) (hqr : q < r)
    (eqw : w = 2) :
    let fs : List (ℕ × ℕ) := [(3,w),(11,a),(13,b),(19,c),(l,d),(p,i),(q,j),(r,k)]
    2*number fs < total fs → q < 150000 := by
  intro fs hav
  by_contra! high
  have z0a : geo 3 w * 9 ≤ 3^w * 13 := by rw [eqw]; decide
  have z0 := z0a
  have z1 := Nat.mul_le_mul z0
    (geo_ratio (lo := 11) (p := 11) (e := a) (by decide) (by omega) (by omega)).le
  have z2 := Nat.mul_le_mul z1
    (geo_ratio (lo := 13) (p := 13) (e := b) (by decide) (by omega) (by omega)).le
  have z3 := Nat.mul_le_mul z2
    (geo_ratio (lo := 19) (p := 19) (e := c) (by decide) (by omega) (by omega)).le
  have z4 := Nat.mul_le_mul z3
    (geo_ratio (lo := 29) (p := l) (e := d) (by decide) (by omega) (by omega)).le
  have z5 := Nat.mul_le_mul z4
    (geo_ratio (lo := 31) (p := p) (e := i) (by decide) (by omega) (by omega)).le
  have z6 := Nat.mul_le_mul z5
    (geo_ratio (lo := 150000) (p := q) (e := j) (by decide) (by omega) (by omega)).le
  have z7 := Nat.mul_le_mul z6
    (geo_ratio (lo := 150000) (p := r) (e := k) (by decide) (by omega) (by omega)).le
  have hz : total fs * (9*10*12*18*28*30*149999*149999) ≤
      number fs * (13*11*13*19*29*31*150000*150000) := by
    simpa only [fs, s_cons, n_cons, show total [] = 1 by rfl, show number [] = 1 by rfl,
      one_mul, Nat.reduceSub, mul_one, mul_assoc, mul_left_comm, mul_comm] using z7
  omega

set_option maxHeartbeats 2400000 in
private theorem limq {l p q r w a b c d i j k : ℕ}
    (hw2 : 2 ≤ w) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hl : 29 ≤ l) (hp31 : 31 ≤ p) (hlp : l < p) (hpq : p < q) (hqr : q < r)
    (eqa : a = 1) (eqb : b = 1) (eqc : c = 1) :
    let fs : List (ℕ × ℕ) := [(3,w),(11,a),(13,b),(19,c),(l,d),(p,i),(q,j),(r,k)]
    2*number fs < total fs → q < 150000 := by
  intro fs hav
  by_contra! high
  have z0 := (geo_ratio (lo := 3) (p := 3) (e := w) (by decide) (by omega) (by omega)).le
  have z1a : geo 11 a * 11 ≤ 11^a * 12 := by rw [eqa]; decide
  have z1 := Nat.mul_le_mul z0
    z1a
  have z2a : geo 13 b * 13 ≤ 13^b * 14 := by rw [eqb]; decide
  have z2 := Nat.mul_le_mul z1
    z2a
  have z3a : geo 19 c * 19 ≤ 19^c * 20 := by rw [eqc]; decide
  have z3 := Nat.mul_le_mul z2
    z3a
  have z4 := Nat.mul_le_mul z3
    (geo_ratio (lo := 29) (p := l) (e := d) (by decide) (by omega) (by omega)).le
  have z5 := Nat.mul_le_mul z4
    (geo_ratio (lo := 31) (p := p) (e := i) (by decide) (by omega) (by omega)).le
  have z6 := Nat.mul_le_mul z5
    (geo_ratio (lo := 150000) (p := q) (e := j) (by decide) (by omega) (by omega)).le
  have z7 := Nat.mul_le_mul z6
    (geo_ratio (lo := 150000) (p := r) (e := k) (by decide) (by omega) (by omega)).le
  have hz : total fs * (2*11*13*19*28*30*149999*149999) ≤
      number fs * (3*12*14*20*29*31*150000*150000) := by
    simpa only [fs, s_cons, n_cons, show total [] = 1 by rfl, show number [] = 1 by rfl,
      one_mul, Nat.reduceSub, mul_one, mul_assoc, mul_left_comm, mul_comm] using z7
  omega

-- A geometric upper bound at independent lower cutoffs for l, p and q.
-- One unit of slack suffices since the omitted factor l^d*p^i*q^j exceeds 276.
private lemma rare_ratio {N S l p q d i j L P Q : ℕ}
    (hd : 1 ≤ d) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hL : 29 ≤ L) (hP : 31 ≤ P) (hQ : 37 ≤ Q)
    (hl : L ≤ l) (hp : P ≤ p) (hq : Q ≤ q)
    (bound : S * (L * P * Q) + ((L-1) * (P-1) * (Q-1)) ≤
      2 * N * ((L-1) * (P-1) * (Q-1))) :
    S * geo l d * geo p i * geo q j + 276 ≤ 2 * (N * l^d * p^i * q^j) := by
  have hl' := geo_ratio (lo := L) (by omega) hl hd
  have hp' := geo_ratio (lo := P) (by omega) hp hi
  have hq' := geo_ratio (lo := Q) (by omega) hq hj
  have hgeo : S * geo l d * geo p i * geo q j * ((L-1) * (P-1) * (Q-1)) ≤
      S * (L * P * Q) * (l^d * p^i * q^j) := by
    have h := Nat.mul_le_mul_left S (Nat.mul_le_mul (Nat.mul_le_mul hl'.le hp'.le) hq'.le)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  have hpos : 276 ≤ l^d * p^i * q^j := by
    apply le_trans (by decide : 276 ≤ 29^1 * 31^1 * 37^1)
    gcongr <;> omega
  have hconst := Nat.mul_le_mul_left ((L-1) * (P-1) * (Q-1)) hpos
  have hbig := Nat.mul_le_mul_right (l^d * p^i * q^j) bound
  rw [add_mul] at hbig
  have hfull := (Nat.add_le_add hgeo hconst).trans hbig
  have hden : 0 < (L-1) * (P-1) * (Q-1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ hden
  rw [add_mul]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hfull

/- For fixed preceding prime powers the remaining expression has
the form A*q - B. The smallest strictly positive value for any
integer q is A - B % A. -/
private theorem rareGap {N S q d : ℕ}
    (hlo : S * (q + 1) < 2 * N * q)
    (hhi : 2 * N * q < S * (q + 1) + d)
    (hcheck : d ≤ (2*N-S) - S % (2*N-S)) : False := by
  rw [Nat.mul_add, Nat.mul_one] at hlo hhi
  have hpos : S < (2*N-S) * q := by
    rw [Nat.sub_mul]
    omega
  have hsm : (2*N-S) * q < S + d := by
    rw [Nat.sub_mul]
    omega
  let A := 2*N-S
  have ha : 0 < A := by
    by_contra! h
    have hz : 2*N-S = 0 := Nat.eq_zero_of_le_zero h
    rw [hz, Nat.zero_mul] at hpos
    omega
  have hdiv : S / A < q := (Nat.div_lt_iff_lt_mul ha).mpr (by
    rw [Nat.mul_comm q A]
    exact hpos)
  have hnext : A * (S / A + 1) ≤ A * q := Nat.mul_le_mul_left A hdiv
  rw [Nat.mul_add, Nat.mul_one] at hnext
  have hmod := Nat.mod_add_div S A
  change d ≤ A - S % A at hcheck
  change A * q < S + d at hsm
  omega

-- Beyond either cutoff the geometric bound suffices. Otherwise only
-- the first two powers of each of l, p and q fit. For the first power
-- of q use the exact linear remainder. A second power forces q < 76.
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem rareCert :
    ∀ w : Fin 8, 2 ≤ w.val →
    ∀ a b c : Fin 4, 1 ≤ a.val → 1 ≤ b.val → 1 ≤ c.val →
      let N := 3^w.val * 11^a.val * 13^b.val * 19^c.val
      let S := geo 3 w.val * geo 11 a.val * geo 13 b.val * geo 19 c.val
      N * 29 * 31 * 37 < 373000000000 →
      (w.val = 2 → S * (29 * 31 * 37) + 28 * 30 * 36 ≤ 2 * N * (28 * 30 * 36)) ∧
      (3 ≤ w.val →
        S * (43 * 44 * 45) + 42 * 43 * 44 ≤ 2 * N * (42 * 43 * 44) ∧
        S * (29 * 60 * 61) + 28 * 59 * 60 ≤ 2 * N * (28 * 59 * 60) ∧
        ∀ l : Fin 43, 29 ≤ l.val → l.val.Prime →
        ∀ d : Fin 3, 1 ≤ d.val → N * l.val^d.val * 31 * 37 < 373000000000 →
        ∀ p : Fin 60, 31 ≤ p.val → l.val < p.val →
        ∀ i : Fin 3, 1 ≤ i.val →
          let M := N * l.val^d.val * p.val^i.val
          let T := S * geo l.val d.val * geo p.val i.val
          M * 37 < 373000000000 →
          276 ≤ (2*M-T) - T % (2*M-T) ∧
          (M * 37^2 < 373000000000 →
            ∀ q : Fin 76, 37 ≤ q.val →
            T * geo q.val 2 < 2 * (M * q.val^2) →
            2 * (M * q.val^2) < T * geo q.val 2 + 276 → False)) := by decide +kernel

set_option maxHeartbeats 5500000 in
private lemma rare {l p q w a b c d i j : ℕ}
    (hw2 : 2 ≤ w) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hl : 29 ≤ l) (hlp : l < p) (hpq : p < q)
    (pl : l.Prime) (hp31 : 31 ≤ p) (hq37 : 37 ≤ q) :
    let ms : List (ℕ × ℕ) := [(3,w),(11,a),(13,b),(19,c),(l,d),(p,i),(q,j)]
    number ms < 373000000000 → total ms < 2 * number ms →
    2 * number ms < total ms + 276 → False := by
  intro ms hcap hlo hhi
  have hN : number ms = 3^w * 11^a * 13^b * 19^c * l^d * p^i * q^j := by
    simp [ms, number]; ring
  have hS : total ms = geo 3 w * geo 11 a * geo 13 b * geo 19 c *
      geo l d * geo p i * geo q j := by
    simp [ms, total]; ring
  rw [hN] at hcap
  rw [hN, hS] at hlo hhi
  have capw : w < 8 := by
    by_contra! h
    apply Nat.not_le.mpr hcap
    apply le_trans (by decide : 373000000000 ≤ 3^8 * 11^1 * 13^1 * 19^1 * 29^1 * 31^1 * 37^1)
    gcongr <;> omega
  have capa : a < 4 := by
    by_contra! h
    apply Nat.not_le.mpr hcap
    apply le_trans (by decide : 373000000000 ≤ 3^2 * 11^4 * 13^1 * 19^1 * 29^1 * 31^1 * 37^1)
    gcongr <;> omega
  have capb : b < 4 := by
    by_contra! h
    apply Nat.not_le.mpr hcap
    apply le_trans (by decide : 373000000000 ≤ 3^2 * 11^1 * 13^4 * 19^1 * 29^1 * 31^1 * 37^1)
    gcongr <;> omega
  have capc : c < 4 := by
    by_contra! h
    apply Nat.not_le.mpr hcap
    apply le_trans (by decide : 373000000000 ≤ 3^2 * 11^1 * 13^1 * 19^4 * 29^1 * 31^1 * 37^1)
    gcongr <;> omega
  have hbase : 3^w * 11^a * 13^b * 19^c * 29 * 31 * 37 < 373000000000 := by
    apply lt_of_le_of_lt _ hcap
    exact Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (hl.trans (Nat.le_self_pow (by omega : d ≠ 0) l)))
      (hp31.trans (Nat.le_self_pow (by omega : i ≠ 0) p)))
      (hq37.trans (Nat.le_self_pow (by omega : j ≠ 0) q))
  have cert := rareCert ⟨w,capw⟩ hw2 ⟨a,capa⟩ ⟨b,capb⟩ ⟨c,capc⟩ ha hb hc hbase
  by_cases hw : w = 2
  · exact (Nat.not_le.mpr hhi) (rare_ratio hd hi hj (le_refl _) (le_refl _) (le_refl _)
      hl hp31 hq37 (cert.1 hw))
  have hw3 : 3 ≤ w := by omega
  obtain ⟨cl,cp,csmall⟩ := cert.2 hw3
  by_cases hbig : 43 ≤ l
  · exact (Nat.not_le.mpr hhi) (rare_ratio hd hi hj (by decide : 29 ≤ 43)
      (by decide : 31 ≤ 44) (by decide : 37 ≤ 45) hbig (by omega) (by omega) cl)
  by_cases hbigp : 60 ≤ p
  · exact (Nat.not_le.mpr hhi) (rare_ratio hd hi hj (le_refl _)
      (by decide : 31 ≤ 60) (by decide : 37 ≤ 61) hl hbigp (by omega) cp)
  have capd : d < 3 := by
    by_contra! h
    apply Nat.not_le.mpr hcap
    apply le_trans (by decide : 373000000000 ≤ 3^3 * 11^1 * 13^1 * 19^1 * 29^3 * 31^1 * 37^1)
    gcongr <;> omega
  have capi : i < 3 := by
    by_contra! h
    apply Nat.not_le.mpr hcap
    apply le_trans (by decide : 373000000000 ≤ 3^3 * 11^1 * 13^1 * 19^1 * 29^1 * 31^3 * 37^1)
    gcongr <;> omega
  have capj : j < 3 := by
    by_contra! h
    apply Nat.not_le.mpr hcap
    apply le_trans (by decide : 373000000000 ≤ 3^3 * 11^1 * 13^1 * 19^1 * 29^1 * 31^1 * 37^3)
    gcongr <;> omega
  have hc1 : 3^w * 11^a * 13^b * 19^c * l^d * 31 * 37 < 373000000000 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hp31.trans
      (Nat.le_self_pow (by omega : i ≠ 0) p))) (hq37.trans (Nat.le_self_pow (by omega : j ≠ 0) q))) hcap
  have hc2 : 3^w * 11^a * 13^b * 19^c * l^d * p^i * 37 < 373000000000 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (hq37.trans (Nat.le_self_pow (by omega : j ≠ 0) q))) hcap
  have hlast := csmall ⟨l,by omega⟩ hl pl ⟨d,capd⟩ hd hc1
    ⟨p,by omega⟩ hp31 hlp ⟨i,capi⟩ hi hc2
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
  · rw [pow_one q, show geo q 1 = q + 1 by simp [geo], ← Nat.mul_assoc 2] at hlo hhi
    exact rareGap hlo hhi hlast.1
  · have hqmax : q < 76 := by
      by_contra! h
      apply Nat.not_le.mpr hcap
      apply le_trans (by decide : 373000000000 ≤ 3^3 * 11^1 * 13^1 * 19^1 * 29^1 * 31^1 * 76^2)
      gcongr <;> omega
    have hc3 : 3^w * 11^a * 13^b * 19^c * l^d * p^i * 37^2 < 373000000000 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq37 2)) hcap
    exact hlast.2 hc3 ⟨q,hqmax⟩ hq37 hlo hhi



set_option maxHeartbeats 5000000 in
theorem eight {l p q r w a b c d i j k : ℕ}
    (hw2 : 2 ≤ w) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hl : 29 ≤ l) (hlp : l < p) (hpq : p < q) (hqr : q < r)
    (pl : l.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) :
    let ms : List (ℕ × ℕ) := [(3,w),(11,a),(13,b),(19,c),(l,d),(p,i),(q,j)]
    let fs := ms ++ [(r,k)]
    let n := number fs
    (∀ x ∈ fs, x.1.Prime) ∧ fs.Pairwise (fun x y => x.1 < y.1) →
    n < 10^21 → n.Weird → (∀ v ∈ n.properDivisors, v.Deficient) →
    ∃ E : ℕ, (E = 2 ∨ E = 5 ∨ E = 6 ∨ E = 7 ∨ E = 8 ∨ E = 18 ∨ E = 38) ∧ total fs = 2*n + E := by
  intro ms fs n hpw hlt hw hmin
  let m := number ms
  have hm : m = 3^w*11^a*13^b*19^c*l^d*p^i*q^j := by
    simp [m,ms,number]; ring
  have hn : n = m * r^k := by simp [n,m,fs,number]
  have hsn : sigma 1 n = total fs := sigma_list fs hpw.1 hpw.2
  have hav : 2*n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hw.1
  have hb2 : 709137 ≤ 3^w*11^a*13^b*19^c*l^d := by
    apply le_trans (by decide : 709137 ≤ 3^2*11^1*13^1*19^1*29^1)
    gcongr <;> omega
  have hfirst : 709137*p ≤ 3^w*11^a*13^b*19^c*l^d*p^i :=
    Nat.mul_le_mul hb2 (Nat.le_self_pow (by omega : i ≠ 0) p)
  have hm0 : 709137*p*q ≤ m := by
    rw [hm]
    exact Nat.mul_le_mul hfirst (Nat.le_self_pow (by omega : j ≠ 0) q)
  have hp31 : 31 ≤ p := by
    have : 30 ≤ p := by omega
    by_contra! high
    interval_cases p <;> norm_num at pp
  have hq37 : 37 ≤ q := by
    have : 32 ≤ q := by omega
    by_contra! high
    interval_cases q <;> norm_num at pq
  have hr41 : 41 ≤ r := by
    have : 38 ≤ r := by omega
    by_contra! high
    interval_cases r <;> norm_num at pr
  have htot : 2*n < total fs := hsn ▸ hav
  have hlmax := liml hw2 ha hb hc hd hi hj hk hl hp31 hlp hpq hqr htot
  have hpmax := limp hw2 ha hb hc hd hi hj hk hl hp31 hlp hpq hqr htot
  have hqmax : 138*q ≤ 3^w*11^a*13^b*19^c*l^d*p^i := by
    by_cases sm : q < 150000
    · omega
    have hw3 : 3 ≤ w := by
      by_contra! hwsmall
      exact sm (limq2 hw2 ha hb hc hd hi hj hk hl hp31 hlp hpq hqr (by omega) htot)
    have hbig : 700000000 ≤ 3^w*11^a*13^b*19^c*l^d*p^i := by
      by_cases ha2 : 2 ≤ a
      · apply le_trans (by decide : 700000000 ≤ 3^3*11^2*13^1*19^1*29^1*31^1)
        gcongr <;> omega
      by_cases hb2' : 2 ≤ b
      · apply le_trans (by decide : 700000000 ≤ 3^3*11^1*13^2*19^1*29^1*31^1)
        gcongr <;> omega
      by_cases hc2 : 2 ≤ c
      · apply le_trans (by decide : 700000000 ≤ 3^3*11^1*13^1*19^2*29^1*31^1)
        gcongr <;> omega
      exact (sm (limq hw2 ha hb hc hd hi hj hk hl hp31 hlp hpq hqr (by omega) (by omega) (by omega) htot)).elim
    by_contra! high
    have hq5 : 5000000 ≤ q := by omega
    apply Nat.not_le.mpr hlt
    rw [hn, hm]
    apply le_trans (by decide : 10^21 ≤ 700000000*5000000^1*5000000^1)
    exact Nat.mul_le_mul (Nat.mul_le_mul hbig (by gcongr <;> omega)) (by gcongr <;> omega)
  have hbound : 138*r ≤ m := by
    by_contra! hgap
    have hlargePrefix : 800000000 ≤ m := by
      apply le_trans (by decide : 800000000 ≤ 709137*31*37)
      exact le_trans (by gcongr <;> omega) hm0
    have hsm : sigma 1 m = total ms := sigma_list ms
      (fun x hx => hpw.1 x (List.mem_append_left _ hx)) (List.pairwise_append.mp hpw.2).1
    have hab : 2*n < total ms * geo r k := by
      rw [hsn] at hav
      simpa [fs,total] using hav
    obtain ⟨hcap,hdef,hgap'⟩ := large_last hlargePrefix (by omega) pr hk hn hlt hmin hsm hab hgap
    have hδ : 2*m < total ms + 276 := by omega
    exact rare hw2 ha hb hc hd hi hj hl hlp hpq pl hp31 hq37 hcap hdef hδ
  obtain ⟨h0,hbase,hbasele⟩ := base hw2 ha hb hc
  have cop4 : Nat.Coprime l (3^w*11^a*13^b*19^c) := by
    have u0 := ((Nat.coprime_primes pl (by decide : Nat.Prime 3)).mpr (by omega)).pow_right w
    have u1 := ((Nat.coprime_primes pl (by decide : Nat.Prime 11)).mpr (by omega)).pow_right a
    have u2 := ((Nat.coprime_primes pl (by decide : Nat.Prime 13)).mpr (by omega)).pow_right b
    have u3 := ((Nat.coprime_primes pl (by decide : Nat.Prime 19)).mpr (by omega)).pow_right c
    exact (((u0.mul_right u1).mul_right u2).mul_right u3)
  have h5 := fresh_pow h0 (p := l) (by omega) (by omega) cop4 d
  have cop5 : Nat.Coprime p (3^w*11^a*13^b*19^c*l^d) := by
    have u0 := ((Nat.coprime_primes pp (by decide : Nat.Prime 3)).mpr (by omega)).pow_right w
    have u1 := ((Nat.coprime_primes pp (by decide : Nat.Prime 11)).mpr (by omega)).pow_right a
    have u2 := ((Nat.coprime_primes pp (by decide : Nat.Prime 13)).mpr (by omega)).pow_right b
    have u3 := ((Nat.coprime_primes pp (by decide : Nat.Prime 19)).mpr (by omega)).pow_right c
    have u4 := ((Nat.coprime_primes pp pl).mpr (by omega)).pow_right d
    exact ((((u0.mul_right u1).mul_right u2).mul_right u3).mul_right u4)
  have h6 := fresh_pow h5 (p := p) (by omega) (by omega) cop5 i
  have cop6 : Nat.Coprime q (3^w*11^a*13^b*19^c*l^d*p^i) := by
    have u0 := ((Nat.coprime_primes pq (by decide : Nat.Prime 3)).mpr (by omega)).pow_right w
    have u1 := ((Nat.coprime_primes pq (by decide : Nat.Prime 11)).mpr (by omega)).pow_right a
    have u2 := ((Nat.coprime_primes pq (by decide : Nat.Prime 13)).mpr (by omega)).pow_right b
    have u3 := ((Nat.coprime_primes pq (by decide : Nat.Prime 19)).mpr (by omega)).pow_right c
    have u4 := ((Nat.coprime_primes pq pl).mpr (by omega)).pow_right d
    have u5 := ((Nat.coprime_primes pq pp).mpr (by omega)).pow_right i
    exact (((((u0.mul_right u1).mul_right u2).mul_right u3).mul_right u4).mul_right u5)
  have h7 := fresh_pow h6 (p := q) (by omega) (by omega) cop6 j
  have cop7 : Nat.Coprime r (3^w*11^a*13^b*19^c*l^d*p^i*q^j) := by
    have u0 := ((Nat.coprime_primes pr (by decide : Nat.Prime 3)).mpr (by omega)).pow_right w
    have u1 := ((Nat.coprime_primes pr (by decide : Nat.Prime 11)).mpr (by omega)).pow_right a
    have u2 := ((Nat.coprime_primes pr (by decide : Nat.Prime 13)).mpr (by omega)).pow_right b
    have u3 := ((Nat.coprime_primes pr (by decide : Nat.Prime 19)).mpr (by omega)).pow_right c
    have u4 := ((Nat.coprime_primes pr pl).mpr (by omega)).pow_right d
    have u5 := ((Nat.coprime_primes pr pp).mpr (by omega)).pow_right i
    have u6 := ((Nat.coprime_primes pr pq).mpr (by omega)).pow_right j
    exact ((((((u0.mul_right u1).mul_right u2).mul_right u3).mul_right u4).mul_right u5).mul_right u6)
  have h8 : Cover n := by
    rw [hn,hm]
    exact fresh_pow h7 (p := r) (by omega) (by omega) cop7 k
  have hdiv : 24453 ∣ n := by
    rw [hn,hm]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hbase _) _) _) _
  have hlast : r ∣ n := hn.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self r (by omega : k ≠ 0)) _
  have hn4 : m ≤ n := hn.symm ▸ Nat.le_mul_of_pos_right _ (pow_pos pr.pos k)
  have hbig : 24453 < n := by
    have hh := (Nat.le_mul_of_pos_right _ pq.pos).trans hm0
    omega
  obtain ⟨E,heq⟩ := Nat.exists_eq_add_of_le hav.le
  exact ⟨E, small35 hw heq (modest hw.1.pos pr (by omega) hlast hmin heq)
    h8 hdiv hbig, hsn.symm.trans heq⟩

/- Exponent enumeration adapted from @AllInStride. Test the four
variable primes by successive residual bounds. -/
def scanTo (stop accept : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, i => stop i || (accept i && scanTo stop accept fuel (i+1))

theorem scanTo_hit {stop accept : ℕ → Bool} {fuel lo x : ℕ}
    (ok : scanTo stop accept fuel lo = true) (hx : lo ≤ x)
    (hn : ∀ i, lo ≤ i → i ≤ x → stop i = false) : accept x = true := by
  induction fuel generalizing lo with
  | zero => simp [scanTo] at ok
  | succ fuel ih =>
    simp only [scanTo, hn lo le_rfl hx, Bool.false_or, Bool.and_eq_true] at ok
    rcases hx.eq_or_lt with rfl | hx
    · exact ok.1
    · exact ih ok.2 hx (fun i hi => hn i (by omega))

def Fits (s x : ℕ × ℕ) : Prop := s.1 = x.1 ∧ 1 ≤ x.1 ∧ s.2 ≤ x.2

lemma fits_bound {ds xs : List (ℕ × ℕ)} (h : List.Forall₂ Fits ds xs) :
    number ds ≤ number xs := by
  induction h with
  | nil => exact le_rfl
  | @cons x y ds xs hf _ ih =>
    rcases x with ⟨p,m⟩
    rcases y with ⟨q,e⟩
    obtain ⟨hp,hq,he⟩ := hf
    change p = q at hp
    subst q
    rw [n_cons,n_cons]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hq he) ih

/-- Search for a multiplier giving a small positive residue by Euclidean steps.
Its correctness need not be assumed. The actual residue is checked below. -/
private def multiplier (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | f+1, a, b, c, d =>
      if b = 0 then c else multiplier m f b (a%b) d ((c+m-(a/b*d)%m)%m)

private def gapCheck (E N S : ℕ) : Bool :=
  let k := multiplier S 128 S (2*N) 0 1
  let r := 2*N*k % S
  decide (¬ Nat.gcd (2*N) S ∣ E) ||
    decide (0 < r ∧ 10^21*r ≤ N*(S-(E*k)%S))

private theorem gapCheck_ok {E N S Q T : ℕ} (hq : 0 < Q)
    (hlt : N*Q < 10^21) (heq : S*T = 2*(N*Q)+E)
    (ok : gapCheck E N S = true) :
    False := by
  let k := multiplier S 128 S (2*N) 0 1
  let r := 2*N*k % S
  have hd : Nat.gcd (2*N) S ∣ E := by
    have h1 : Nat.gcd (2*N) S ∣ 2*(N*Q) := by
      rw [← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have h2 : Nat.gcd (2*N) S ∣ S*T := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    rw [heq] at h2
    exact (Nat.dvd_add_right h1).mp h2
  simp only [gapCheck, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with h|⟨hr,hsize⟩
  · exact (h hd).elim
  · change 0 < r at hr
    change 10^21*r ≤ N*(S-(E*k)%S) at hsize
    have hm : S ∣ r*Q + E*k%S := by
      apply Nat.modEq_zero_iff_dvd.mp
      refine (((Nat.mod_modEq (2*N*k) S).mul_right Q).add
        (Nat.mod_modEq (E*k) S)).trans ?_
      rw [show 2*N*k*Q+E*k = S*T*k by rw [heq]; ring]
      exact (dvd_mul_of_dvd_left (dvd_mul_right S T) k).modEq_zero_nat
    have hsum := Nat.le_of_dvd (Nat.add_pos_left (Nat.mul_pos hr hq) _) hm
    have hres : S-(E*k)%S ≤ r*Q := by omega
    have hbad := hsize.trans (Nat.mul_le_mul_left N hres)
    rw [Nat.mul_left_comm N r Q, Nat.mul_comm r (N*Q)] at hbad
    exact (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_right hlt hr) hbad).elim

/-- The last prime need only be tested while its geometric sum could
supply the missing factor. Each tested base is checked even if composite. -/
private def lastCheck (E N S lo : ℕ) : Bool :=
  scanTo (fun x => decide (S*x ≤ 2*N*(x-1))) (fun r =>
    scanTo (fun u => decide (10^21 ≤ N*r^u))
      (fun u => decide (S*geo r u ≠ 2*(N*r^u)+E)) 20 1) 90 lo

private theorem lastCheck_ok {E N S lo r k : ℕ}
    (hk : 1 ≤ k) (hl : 2 ≤ lo) (hr : lo ≤ r) (he : 0 < E)
    (hlt : N*r^k < 10^21) (heq : S*geo r k = 2*(N*r^k)+E)
    (ok : lastCheck E N S lo = true) : False := by
  have hrp : 0 < r := by omega
  rw [lastCheck] at ok
  have hstep := scanTo_hit ok hr (by
    intro x hx hxr
    have h1 := geo_ratio (lo := x) (e := k) (by omega) hxr hk
    have h2 : 2*N*r^k < S*geo r k := by
      rw [heq, Nat.mul_assoc]
      exact Nat.lt_add_of_pos_right he
    have h3 := Nat.mul_lt_mul_of_pos_right h2 (show 0 < x-1 by omega)
    have h4 := Nat.mul_le_mul_left S h1.le
    rw [← Nat.mul_assoc] at h4
    have h5 : 2*N*(x-1) < S*x := by
      apply (Nat.mul_lt_mul_right (pow_pos hrp k)).mp
      simpa only [mul_assoc, mul_left_comm, mul_comm] using h3.trans_le h4
    exact decide_eq_false (Nat.not_le.mpr h5))
  have hres := scanTo_hit hstep hk (by
    intro u _ hu
    have h1 := Nat.mul_le_mul_left N (Nat.pow_le_pow_right hrp hu)
    exact decide_eq_false (Nat.not_le.mpr (h1.trans_lt hlt)))
  exact (of_decide_eq_true hres) heq

private def donePair (N S x : ℕ) : Bool :=
  decide (10^21 ≤ N*(x*x) ∨ S*(x*x) ≤ 2*N*((x-1)*(x-1)))

/-- When the first prime power leaves the residual congruence possible,
scan the next prime and its exponent before bounding the final power. -/
private def pairCheck (E N S lo : ℕ) : Bool :=
  scanTo (donePair N S) (fun q =>
    decide (¬ q.Prime) ||
    scanTo (fun u => decide (10^21 ≤ N*q^u * q))
      (fun u =>
        let m := N*q^u
        let s := S*geo q u
        decide (2*m ≤ s) || gapCheck E m s || lastCheck E m s (q+1)) 20 1) 190 lo

set_option maxHeartbeats 1100000 in
private theorem pairCheck_ok {E N S lo q r j k : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 29 ≤ lo) (hq : lo ≤ q) (hqr : q < r)
    (pq : q.Prime) (pr : r.Prime) (hdelta : 0 < E ∧ E ≤ 38)
    (hn : 39 ≤ N) (hlt : N*(q^j*r^k) < 10^21)
    (heq : S*(geo q j*geo r k) = 2*(N*(q^j*r^k))+E)
    (ok : pairCheck E N S lo = true) : False := by
  have lq : q ≤ q^j := Nat.le_self_pow (by omega) _
  have lr : r ≤ r^k := Nat.le_self_pow (by omega) _
  have tpos : 0 < q^j*r^k := Nat.mul_pos (by omega) (by omega)
  have hcut (x : ℕ) (hx : lo ≤ x) (hxq : x ≤ q) : donePair N S x = false := by
    have l : N*(x*x) ≤ N*(q^j*r^k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    have h1 := geo_ratio (lo := x) (e := j) (by omega) hxq hj
    have h2 := geo_ratio (lo := x) (p := r) (e := k) (by omega) (by omega) hk
    have hA : (geo q j*geo r k)*((x-1)*(x-1)) ≤ (q^j*r^k)*(x*x) := by
      rw [mul_mul_mul_comm (geo q j), mul_mul_mul_comm (q^j)]
      exact Nat.mul_le_mul h1.le h2.le
    have hB : 2*N*(q^j*r^k) < S*(geo q j*geo r k) := by
      rw [heq, Nat.mul_assoc]
      exact Nat.lt_add_of_pos_right (by omega)
    have hC := Nat.mul_lt_mul_of_pos_right hB
      (show 0 < (x-1)*(x-1) by exact Nat.mul_pos (by omega) (by omega))
    have hD := Nat.mul_le_mul_left S hA
    rw [← Nat.mul_assoc] at hD
    have hE := hC.trans_le hD
    have hF : 2*N*((x-1)*(x-1)) < S*(x*x) := by
      apply (Nat.mul_lt_mul_right tpos).mp
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hE
    unfold donePair
    exact decide_eq_false (not_or.mpr ⟨Nat.not_le.mpr (l.trans_lt hlt), Nat.not_le.mpr hF⟩)
  rw [pairCheck] at ok
  have hqstep := scanTo_hit ok hq hcut
  rw [decide_eq_false (not_not.mpr pq), Bool.false_or] at hqstep
  rw [← Nat.mul_assoc] at hlt
  rw [← Nat.mul_assoc, ← Nat.mul_assoc N] at heq
  have hstep := scanTo_hit hqstep hj (by
    intro u _ hu
    have h1 := Nat.mul_le_mul_left N (Nat.pow_le_pow_right pq.pos hu)
    have h2 : q ≤ r^k := by omega
    exact decide_eq_false (Nat.not_le.mpr ((Nat.mul_le_mul h1 h2).trans_lt hlt)))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hstep
  rcases hstep with (hab | hgap) | hlast
  · have hgr : r^k + 1 ≤ geo r k := geo_gt_pow pr.pos hk
    have hbad := Nat.mul_le_mul hab hgr
    rw [heq, Nat.mul_add, Nat.mul_one, Nat.mul_assoc 2] at hbad
    have hnq : 39 ≤ N*q^j := hn.trans (Nat.le_mul_of_pos_right _ (pow_pos pq.pos _))
    omega
  · exact gapCheck_ok (pow_pos pr.pos _) hlt heq hgap
  · exact lastCheck_ok hk (by omega : 2 ≤ q+1) hqr (by omega : 0 < E) hlt heq hlast

private def doneBox (N S x : ℕ) : Bool :=
  decide (10^21 ≤ N*(x*(x*x)) ∨ S*(x*((x+1)*(x+1))) ≤ 2*N*((x-1)*(x*x)))

private def triple (E N S z : ℕ) : Bool :=
  gapCheck E N S ||
    scanTo (doneBox N S) (fun p =>
      decide (¬ p.Prime) ||
      scanTo (fun u => decide (10^21 ≤ N*p^u * (p*p)))
        (fun u =>
          let m := N*p^u
          let s := S*geo p u
          decide (2*m ≤ s) || gapCheck E m s || pairCheck E m s (p+1)) 20 1) 80 z

set_option maxHeartbeats 1200000 in
private theorem triple_ok {E N S z p q r i j k : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hz : 29 ≤ z) (hp : z ≤ p) (hpq : p < q) (hqr : q < r)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hdelta : 0 < E ∧ E ≤ 38) (hn : 39 ≤ N)
    (hlt : N*(p^i*(q^j*r^k)) < 10^21)
    (heq : S*(geo p i*(geo q j*geo r k)) = 2*(N*(p^i*(q^j*r^k)))+E)
    (ok : triple E N S z = true) : False := by
  have lp : p ≤ p^i := Nat.le_self_pow (by omega) _
  have lq : q ≤ q^j := Nat.le_self_pow (by omega) _
  have lr : r ≤ r^k := Nat.le_self_pow (by omega) _
  have qpos : 0 < q^j*r^k := Nat.mul_pos (by omega) (by omega)
  have tpos := Nat.mul_pos (show 0 < p^i by omega) qpos
  rw [triple, Bool.or_eq_true] at ok
  rcases ok with hgap | hscan
  · exact gapCheck_ok tpos hlt heq hgap
  have hcut (x : ℕ) (hx : z ≤ x) (hxp : x ≤ p) : doneBox N S x = false := by
    have l : N*(x*(x*x)) ≤ N*(p^i*(q^j*r^k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
    have h1 := geo_ratio (lo := x) (e := i) (by omega) hxp hi
    have h2 := geo_ratio (lo := x+1) (p := q) (e := j) (by omega) (by omega) hj
    have h3 := geo_ratio (lo := x+1) (p := r) (e := k) (by omega) (by omega) hk
    simp only [Nat.add_sub_cancel] at h2 h3
    have hA : (geo p i*(geo q j*geo r k))*((x-1)*(x*x)) ≤
        (p^i*(q^j*r^k))*(x*((x+1)*(x+1))) := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        Nat.mul_le_mul h1.le (Nat.mul_le_mul h2.le h3.le)
    have hB : 2*N*(p^i*(q^j*r^k)) < S*(geo p i*(geo q j*geo r k)) := by
      rw [heq, Nat.mul_assoc]
      exact Nat.lt_add_of_pos_right (by omega)
    have hC := Nat.mul_lt_mul_of_pos_right hB
      (show 0 < (x-1)*(x*x) by exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
    have hD := Nat.mul_le_mul_left S hA
    rw [← Nat.mul_assoc] at hD
    have hE := hC.trans_le hD
    have hF : 2*N*((x-1)*(x*x)) < S*(x*((x+1)*(x+1))) := by
      apply (Nat.mul_lt_mul_right tpos).mp
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hE
    unfold doneBox
    exact decide_eq_false (not_or.mpr ⟨Nat.not_le.mpr (l.trans_lt hlt), Nat.not_le.mpr hF⟩)
  have hpstep := scanTo_hit hscan hp hcut
  rw [decide_eq_false (not_not.mpr pp), Bool.false_or] at hpstep
  rw [← Nat.mul_assoc] at hlt
  rw [← Nat.mul_assoc, ← Nat.mul_assoc N] at heq
  have hstep := scanTo_hit hpstep hi (by
    intro u _ hu
    have h1 := Nat.mul_le_mul_left N (Nat.pow_le_pow_right pp.pos hu)
    have h2 : p*p ≤ q^j*r^k := Nat.mul_le_mul (by omega) (by omega)
    exact decide_eq_false (Nat.not_le.mpr ((Nat.mul_le_mul h1 h2).trans_lt hlt)))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hstep
  rcases hstep with (hbad | hgap) | hpair
  · have hq : q^j < geo q j := geo_gt_pow pq.pos hj
    have hr : r^k < geo r k := geo_gt_pow pr.pos hk
    have hs : q^j*r^k + 1 ≤ geo q j*geo r k :=
      Nat.mul_lt_mul_of_lt_of_lt hq hr
    have hd := Nat.mul_le_mul hbad hs
    rw [heq, Nat.mul_add, Nat.mul_one, Nat.mul_assoc 2] at hd
    have hm : 39 ≤ N*p^i := hn.trans (Nat.le_mul_of_pos_right _ (pow_pos pp.pos _))
    omega
  · exact gapCheck_ok qpos hlt heq hgap
  · exact pairCheck_ok hj hk (by omega : 29 ≤ p+1) hpq hqr pq pr hdelta
      (hn.trans (Nat.le_mul_of_pos_right _ (pow_pos pp.pos _))) hlt heq hpair

private def doneFour (N S x : ℕ) : Bool :=
  decide (10^21 ≤ N*(x*(x*(x*x))) ∨
    S*(x*(x*(x*x))) ≤ 2*N*((x-1)*((x-1)*((x-1)*(x-1)))))

private def walk (E N S : ℕ) : Bool :=
  gapCheck E N S ||
    scanTo (doneFour N S) (fun l =>
      decide (¬ l.Prime) ||
      scanTo (fun u => decide (10^21 ≤ N*l^u * (l*(l*l))))
        (fun u =>
          let m := N*l^u
          let s := S*geo l u
          decide (2*m ≤ s) || triple E m s (l+1)) 20 1) 40 29

set_option maxHeartbeats 2100000 in
private theorem walk_ok {E N S l p q r d i j k : ℕ}
    (hd : 1 ≤ d) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hl : 29 ≤ l) (hlp : l < p) (hpq : p < q) (hqr : q < r)
    (pl : l.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hdelta : 0 < E ∧ E ≤ 38) (hn : 39 ≤ N)
    (hlt : N*(l^d*(p^i*(q^j*r^k))) < 10^21)
    (heq : S*(geo l d*(geo p i*(geo q j*geo r k))) = 2*(N*(l^d*(p^i*(q^j*r^k))))+E)
    (ok : walk E N S = true) : False := by
  have ll : l ≤ l^d := Nat.le_self_pow (by omega) _
  have lp : p ≤ p^i := Nat.le_self_pow (by omega) _
  have lq : q ≤ q^j := Nat.le_self_pow (by omega) _
  have lr : r ≤ r^k := Nat.le_self_pow (by omega) _
  have tpos : 0 < l^d*(p^i*(q^j*r^k)) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
  rw [walk, Bool.or_eq_true] at ok
  rcases ok with hgap | hscan
  · exact gapCheck_ok tpos hlt heq hgap
  have hcut (x : ℕ) (hx : 29 ≤ x) (hxl : x ≤ l) : doneFour N S x = false := by
    have hs : N*(x*(x*(x*x))) ≤ N*(l^d*(p^i*(q^j*r^k))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))))
    have h1 := geo_ratio (lo := x) (e := d) (by omega) hxl hd
    have h2 := geo_ratio (lo := x) (p := p) (e := i) (by omega) (by omega) hi
    have h3 := geo_ratio (lo := x) (p := q) (e := j) (by omega) (by omega) hj
    have h4 := geo_ratio (lo := x) (p := r) (e := k) (by omega) (by omega) hk
    have hA : (geo l d*(geo p i*(geo q j*geo r k)))*((x-1)*((x-1)*((x-1)*(x-1)))) ≤
        (l^d*(p^i*(q^j*r^k)))*(x*(x*(x*x))) := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        Nat.mul_le_mul h1.le (Nat.mul_le_mul h2.le (Nat.mul_le_mul h3.le h4.le))
    have hB : 2*N*(l^d*(p^i*(q^j*r^k))) < S*(geo l d*(geo p i*(geo q j*geo r k))) := by
      rw [heq, Nat.mul_assoc]
      exact Nat.lt_add_of_pos_right (by omega)
    have hx0 : 0 < x-1 := by omega
    have hC := Nat.mul_lt_mul_of_pos_right hB (Nat.mul_pos hx0 (Nat.mul_pos hx0 (Nat.mul_pos hx0 hx0)))
    have hD := Nat.mul_le_mul_left S hA
    rw [← Nat.mul_assoc] at hD
    have hE := hC.trans_le hD
    have hF : 2*N*((x-1)*((x-1)*((x-1)*(x-1)))) < S*(x*(x*(x*x))) := by
      apply (Nat.mul_lt_mul_right tpos).mp
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hE
    unfold doneFour
    exact decide_eq_false (not_or.mpr ⟨Nat.not_le.mpr (hs.trans_lt hlt), Nat.not_le.mpr hF⟩)
  have hlstep := scanTo_hit hscan hl hcut
  rw [decide_eq_false (not_not.mpr pl), Bool.false_or] at hlstep
  rw [← Nat.mul_assoc] at hlt
  rw [← Nat.mul_assoc, ← Nat.mul_assoc N] at heq
  have hstep := scanTo_hit hlstep hd (by
    intro u _ hu
    have h1 := Nat.mul_le_mul_left N (Nat.pow_le_pow_right pl.pos hu)
    have h2 : l*(l*l) ≤ p^i*(q^j*r^k) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
    exact decide_eq_false (Nat.not_le.mpr ((Nat.mul_le_mul h1 h2).trans_lt hlt)))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hstep
  rcases hstep with hbad | ht
  · have hp' : p^i < geo p i := geo_gt_pow pp.pos hi
    have hq' : q^j < geo q j := geo_gt_pow pq.pos hj
    have hr' : r^k < geo r k := geo_gt_pow pr.pos hk
    have hs : p^i*(q^j*r^k) + 1 ≤ geo p i*(geo q j*geo r k) :=
      Nat.mul_lt_mul_of_lt_of_lt hp' (Nat.mul_lt_mul_of_lt_of_lt hq' hr')
    have hb := Nat.mul_le_mul hbad hs
    rw [heq, Nat.mul_add, Nat.mul_one, Nat.mul_assoc 2] at hb
    have hm : 39 ≤ N*l^d := hn.trans (Nat.le_mul_of_pos_right _ (pow_pos pl.pos _))
    omega
  · exact triple_ok hi hj hk (by omega : 29 ≤ l+1) hlp hpq hqr pp pq pr hdelta
      (hn.trans (Nat.le_mul_of_pos_right _ (pow_pos pl.pos _))) hlt heq ht

private def slotsE : List (ℕ × ℕ) := [(3,2),(11,1),(13,1),(19,1)]

private def fixedE (E : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], N, S => walk E N S
  | (p,m)::xs, N,S =>
      decide (¬ Nat.gcd (2*N) S ∣ E) ||
      scanTo (fun j => decide (10^21 ≤ N*p^j * number xs * 29^4))
        (fun j => fixedE E xs (N*p^j) (S*geo p j)) 28 m

private theorem fixedE_ok {E N S Q T : ℕ} {ds xs : List (ℕ × ℕ)}
    (hfit : List.Forall₂ Fits ds xs) (hq : 29^4 ≤ Q)
    (hlt : N * number xs * Q < 10^21)
    (heq : S * total xs * T = 2 * (N * number xs * Q) + E)
    (ok : fixedE E ds N S = true) :
    walk E (N * number xs) (S * total xs) = true := by
  induction hfit generalizing N S with
  | nil =>
    simp only [show number [] = 1 by rfl, show total [] = 1 by rfl, Nat.mul_one]
    exact ok
  | @cons x y ds xs hf ht ih =>
    rcases x with ⟨p,m⟩
    rcases y with ⟨q,e⟩
    obtain ⟨hp,hq',he⟩ := hf
    change p = q at hp
    subst q
    change m ≤ e at he
    rw [fixedE, Bool.or_eq_true] at ok
    rcases ok with hbad | ok
    · have h₁ : Nat.gcd (2*N) S ∣ S * total ((p,e)::xs) * T :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _) _
      rw [heq] at h₁
      have h₂ : Nat.gcd (2*N) S ∣ 2 * (N * number ((p,e)::xs) * Q) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _
      exact False.elim ((of_decide_eq_true hbad) ((Nat.dvd_add_right h₂).mp h₁))
    simp only [n_cons,s_cons,← Nat.mul_assoc N (p^e) (number xs),
      ← Nat.mul_assoc S (geo p e) (total xs)] at hlt heq ⊢
    have step := scanTo_hit ok he (by
      intro i _ hi
      have hstep := Nat.mul_le_mul
        (Nat.mul_le_mul_left N (Nat.pow_le_pow_right hq' hi)) (fits_bound ht)
      exact decide_eq_false (Nat.not_le.mpr ((Nat.mul_le_mul hstep hq).trans_lt hlt)))
    exact ih hlt heq step

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
private theorem fixed2_checked : fixedE 2 slotsE 1 1 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
private theorem fixed6_checked : fixedE 6 slotsE 1 1 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
private theorem fixed8_checked : fixedE 8 slotsE 1 1 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
private theorem fixed18_checked : fixedE 18 slotsE 1 1 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
private theorem fixed38_checked : fixedE 38 slotsE 1 1 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
private theorem fixed5_checked : fixedE 5 slotsE 1 1 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
private theorem fixed7_checked : fixedE 7 slotsE 1 1 = true := by decide +kernel

theorem exc {l p q r w a b c d i j k E : ℕ}
    (hw2 : 2 ≤ w) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hl : 29 ≤ l) (hlp : l < p) (hpq : p < q) (hqr : q < r)
    (pl : l.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hE : E = 2 ∨ E = 5 ∨ E = 6 ∨ E = 7 ∨ E = 8 ∨ E = 18 ∨ E = 38) :
    let fs : List (ℕ × ℕ) := [(3,w),(11,a),(13,b),(19,c),(l,d),(p,i),(q,j),(r,k)]
    number fs < 10^21 → total fs = 2 * number fs + E → False := by
  intro fs hlt heq
  let xs : List (ℕ × ℕ) := [(3,w),(11,a),(13,b),(19,c)]
  have hfit : List.Forall₂ Fits slotsE xs :=
    .cons ⟨rfl,by norm_num,hw2⟩ (.cons ⟨rfl,by norm_num,ha⟩
      (.cons ⟨rfl,by norm_num,hb⟩ (.cons ⟨rfl,by norm_num,hc⟩ .nil)))
  have hQ : 29^4 ≤ l^d*(p^i*(q^j*r^k)) := by
    change 29*(29*(29*29)) ≤ _
    exact Nat.mul_le_mul (hl.trans (Nat.le_self_pow (by omega) _))
      (Nat.mul_le_mul ((hl.trans hlp.le).trans (Nat.le_self_pow (by omega) _))
      (Nat.mul_le_mul ((show 29 ≤ q by omega).trans (Nat.le_self_pow (by omega) _))
        ((show 29 ≤ r by omega).trans (Nat.le_self_pow (by omega) _))))
  have hN : number fs = 1 * number xs * (l^d*(p^i*(q^j*r^k))) := by
    simp [fs, xs, number]; ring
  have hS : total fs = 1 * total xs * (geo l d*(geo p i*(geo q j*geo r k))) := by
    simp [fs, xs, total]; ring
  rw [hN] at hlt
  rw [hN, hS] at heq
  have hn := (show 39 ≤ 1 * number slotsE by decide).trans
    (Nat.mul_le_mul_left 1 (fits_bound hfit))
  have ok : fixedE E slotsE 1 1 = true := by
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fixed2_checked
    · exact fixed5_checked
    · exact fixed6_checked
    · exact fixed7_checked
    · exact fixed8_checked
    · exact fixed18_checked
    · exact fixed38_checked
  exact walk_ok hd hi hj hk hl hlp hpq hqr pl pp pq pr (by omega : 0 < E ∧ E ≤ 38) hn hlt heq
    (fixedE_ok hfit hQ hlt heq ok)

end W470

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro _ xs ys h hpw
  obtain ⟨hs,ht,hL⟩ := h
  rcases xs with _ | ⟨⟨p0,w⟩, _ | ⟨⟨p1,a⟩, _ | ⟨⟨p2,b⟩, _ | ⟨⟨p3,c⟩, _ | ⟨⟨p4,d⟩, _ | ⟨_,_⟩⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-,rfl,hw3⟩,⟨-,rfl,ha⟩,⟨-,rfl,hb⟩,⟨-,rfl,hc⟩,⟨-,rfl,hd⟩⟩ := hs

  rcases ys with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨_,_⟩⟩⟩⟩ <;> simp at hL
  simp only [List.foldr_cons, List.foldr_nil] at ht
  obtain ⟨hp,_,pp,_,hi,hq,_,pq,_,hj,hr,_,pr,_,hk,_⟩ := ht
  have hw2 : 2 ≤ w := by omega
  have hl29 : 29 ≤ (31 : ℕ) := by decide
  have hlp : 31 < p := by omega
  have pl : Nat.Prime 31 := by decide
  intro n hlt hw hmin
  obtain ⟨E,hE,hEq⟩ := W470.eight hw2 ha hb hc hd hi hj hk hl29 hlp
    (by omega) (by omega) pl pp pq pr hpw hlt hw hmin
  exact W470.exc hw2 ha hb hc hd hi hj hk hl29 hlp
    (by omega) (by omega) pl pp pq pr hE hlt hEq
