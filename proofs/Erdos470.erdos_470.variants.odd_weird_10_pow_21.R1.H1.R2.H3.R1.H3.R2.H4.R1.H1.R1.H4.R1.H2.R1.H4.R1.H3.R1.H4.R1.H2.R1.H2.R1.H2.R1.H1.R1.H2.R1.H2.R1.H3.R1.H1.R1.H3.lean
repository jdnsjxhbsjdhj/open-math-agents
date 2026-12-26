import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/- Erdős 470, #261500 H3 by @AndrewRegnier. Proof by @pankajarm.
Lift the attainable interval for 3⁴·5²·37 through all remaining powers.
Rule out the two possible small excesses by congruences, with explicit
size and abundancy bounds on the unassigned prime powers. -/
namespace W470
/- The finite subset-sum certificate is adapted from
@AllInStride (proof blob 8e5dc40d400ee75bc818acee09222fa12ad61d5a).
The complement argument there credits @bdolan02, PRs #235310 and #235023.
Here the divisors come from 3⁴·5²·37. -/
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
  [1, 3, 5, 9, 15, 25, 27, 37, 45]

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
    ∀ x ∈ Finset.Icc 65 144, x ∈ reachable 144 prefixDivisors := by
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
/-- Nine proper divisors of 3⁴·5²·37 cover [65,144]. Twelve successive
overlapping translates reach 60960, beyond half the seed. The finite
check uses the subset-sum certificate method of @AllInStride. -/
lemma seed : Cover 74925 := by
  let S0 := prefixDivisors.toFinset
  let S1 := insert 75 S0
  let S2 := insert 135 S1
  let S3 := insert 225 S2
  let S4 := insert 405 S3
  let S5 := insert 675 S4
  let S6 := insert 999 S5
  let S7 := insert 2025 S6
  let S8 := insert 2997 S7
  let S9 := insert 4995 S8
  let S10 := insert 8325 S9
  let S11 := insert 14985 S10
  let S12 := insert 24975 S11
  have hprefix : S12 ⊆ (74925 : ℕ).divisors := by
    intro d hdm
    apply Nat.mem_divisors.mpr
    refine ⟨?_, by decide⟩
    simp only [S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, S0, prefixDivisors, mem_insert,
      List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hdm
    rcases hdm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have h0 : ∀ x, 65 ≤ x → x ≤ 144 → Represented S0 x := by
    intro x hx65 hx144
    exact mem_reachable_is_represented (by decide : prefixDivisors.Nodup)
      (prefix_check x (Finset.mem_Icc.mpr ⟨hx65, hx144⟩))
  have h1 : ∀ x, 65 ≤ x → x ≤ 219 → Represented S1 x := by
    exact represented_insert_interval (S := S0) (L := 65) (U := 144) (a := 75)
      h0 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h2 : ∀ x, 65 ≤ x → x ≤ 354 → Represented S2 x := by
    exact represented_insert_interval (S := S1) (L := 65) (U := 219) (a := 135)
      h1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h3 : ∀ x, 65 ≤ x → x ≤ 579 → Represented S3 x := by
    exact represented_insert_interval (S := S2) (L := 65) (U := 354) (a := 225)
      h2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h4 : ∀ x, 65 ≤ x → x ≤ 984 → Represented S4 x := by
    exact represented_insert_interval (S := S3) (L := 65) (U := 579) (a := 405)
      h3 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h5 : ∀ x, 65 ≤ x → x ≤ 1659 → Represented S5 x := by
    exact represented_insert_interval (S := S4) (L := 65) (U := 984) (a := 675)
      h4 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h6 : ∀ x, 65 ≤ x → x ≤ 2658 → Represented S6 x := by
    exact represented_insert_interval (S := S5) (L := 65) (U := 1659) (a := 999)
      h5 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h7 : ∀ x, 65 ≤ x → x ≤ 4683 → Represented S7 x := by
    exact represented_insert_interval (S := S6) (L := 65) (U := 2658) (a := 2025)
      h6 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h8 : ∀ x, 65 ≤ x → x ≤ 7680 → Represented S8 x := by
    exact represented_insert_interval (S := S7) (L := 65) (U := 4683) (a := 2997)
      h7 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h9 : ∀ x, 65 ≤ x → x ≤ 12675 → Represented S9 x := by
    exact represented_insert_interval (S := S8) (L := 65) (U := 7680) (a := 4995)
      h8 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h10 : ∀ x, 65 ≤ x → x ≤ 21000 → Represented S10 x := by
    exact represented_insert_interval (S := S9) (L := 65) (U := 12675) (a := 8325)
      h9 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h11 : ∀ x, 65 ≤ x → x ≤ 35985 → Represented S11 x := by
    exact represented_insert_interval (S := S10) (L := 65) (U := 21000) (a := 14985)
      h10 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h12 : ∀ x, 65 ≤ x → x ≤ 60960 → Represented S12 x := by
    exact represented_insert_interval (S := S11) (L := 65) (U := 35985) (a := 24975)
      h11 (by norm_num) (by norm_num) (by decide) (by norm_num)
  intro x hx65 hx
  exact represented_mono hprefix (h12 x hx65 (by omega))

/-- For each residue choose a subset of divisors of the seed prime to p. -/
private def seedResidues (p r : ℕ) : Finset ℕ :=
  let sets : List (Finset ℕ) :=
    if p = 5 then
      [{1, 9}, {81}, {27}, {333}, {9}]
    else
      [{1, 9, 27}, {75}, {1, 75}, {225}, {1, 225},
       {15, 27}, {3, 225}, {81}, {45}, {1, 45},
       {3, 81}, {3, 45}, {5, 81}, {5, 45}, {27, 135},
       {25, 27}, {9, 81}, {9, 45}, {15, 225}, {1, 15, 225},
       {3, 9, 45}, {3, 15, 225}, {15, 81}, {15, 45}, {135},
       {1, 135}, {25, 75}, {3, 135}, {25, 225}, {5, 135},
       {27, 225}, {81, 135}, {25, 81}, {9, 135}, {27, 81},
       {405}, {1, 405}]
  sets.getD r ∅

set_option maxHeartbeats 2000000 in
private lemma seedResidues_checked (p : ℕ) (hp : p = 5 ∨ p = 37) :
    ∀ r ∈ Finset.range p,
      (∀ d ∈ seedResidues p r, d ∣ 74925 ∧ ¬ p ∣ d) ∧
      p ≤ (∑ d ∈ seedResidues p r, d) ∧
      (∑ d ∈ seedResidues p r, d) ≤ 500 ∧
      (∑ d ∈ seedResidues p r, d) % p = r := by
  rcases hp with rfl | rfl <;> decide +kernel

lemma extras {p m x : ℕ} (hp : p = 5 ∨ p = 37) (hd : 74925 ∣ m) (hm : 0 < m) :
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

lemma extra_pow {m p : ℕ} (hc : Cover m) (hb : 74925 ≤ m)
    (hd : 74925 ∣ m) (hp : p = 5 ∨ p = 37) (k : ℕ) : Cover (m*p^k) := by
  apply append_pow (by omega) (by omega) hc _ k
  intro x hx
  obtain ⟨t,ht,hnd,_,hs,hmod⟩ := extras (x := x) hp hd (by omega)
  exact ⟨t,ht,hnd,by omega,hmod⟩


lemma base7 {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    Cover (3^4*5^a*37^b) ∧ 74925 ∣ 3^4*5^a*37^b ∧
    74925 ≤ 3^4*5^a*37^b := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [show 3^4*5^(2+u)*37^(1+v) = 74925*5^u*37^v by
    rw [pow_add, pow_add]; ring]
  have h5 := Nat.le_mul_of_pos_right 74925 (show 0 < 5^u by positivity)
  have h37 := Nat.le_mul_of_pos_right (74925 * 5^u) (show 0 < 37^v by positivity)
  have d5 : 74925 ∣ 74925*5^u := dvd_mul_right _ _
  have c5 := extra_pow (p := 5) seed (le_refl _) (dvd_refl _) (by decide) u
  have c37 := extra_pow (p := 37) c5 h5 d5 (by decide) v
  exact ⟨c37, d5.trans (dvd_mul_right _ _), h5.trans h37⟩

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

private def smallCoins : List ℕ := [1, 3, 5, 9, 15, 25, 27]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private lemma smallCoins_check :
    ∀ x ∈ Finset.range 65, x % 2 = 0 →
      x = 2 ∨ x = 22 ∨ x ∈ reachable 64 smallCoins := by
  decide +kernel

private lemma sum37 {n E : ℕ} (heq : sigma 1 n = 2*n+E) :
    (∑ d ∈ n.properDivisors, d) = n + E := by
  have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [← sigma_one_apply, heq] at h
  omega

set_option maxHeartbeats 1500000 in
lemma small35 {n E : ℕ} (hw : n.Weird) (heq : sigma 1 n = 2*n+E)
    (hsize : 17*E < n) (hc : Cover n) (hd : 74925 ∣ n) (hb : 74925 < n)
    (heven : 2 ∣ sigma 1 n) : E = 2 ∨ E = 22 := by
  have hproper := sum37 heq
  have hshort : E < 65 := by
    clear hd heven
    by_contra! h
    obtain ⟨s,hsd,hse⟩ := hc E h (by omega)
    have ht : s ⊆ n.properDivisors := by
      intro d hds
      have hle : d ≤ ∑ b ∈ s, b :=
        Finset.single_le_sum (f := fun b => b) (fun _ _ => Nat.zero_le _) hds
      exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hsd hds)).1, by omega⟩
    exact hw.2 (pseudoperfect_of_excess_subset hw.1.pos hproper ht hse)
  have hmod : E % 2 = 0 := by
    rw [heq] at heven
    omega
  rcases smallCoins_check E (Finset.mem_range.mpr hshort) hmod with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  obtain ⟨s, hsub, hsum⟩ := mem_reachable_is_represented (by decide : smallCoins.Nodup) h
  have hcoins : smallCoins.toFinset ⊆ n.properDivisors := by
    intro d hdm
    have hdD : d ∣ 74925 := by
      simp only [smallCoins, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hdm
      rcases hdm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact Nat.mem_properDivisors.mpr
      ⟨hdD.trans hd, lt_of_le_of_lt (Nat.le_of_dvd (by norm_num) hdD) hb⟩
  exact (hw.2 (pseudoperfect_of_excess_subset hw.1.pos hproper (hsub.trans hcoins) hsum)).elim

private lemma two_dvd_geo_one {x : ℕ} (px : x.Prime) (hx : 3 ≤ x) :
    2 ∣ geo x 1 := by
  obtain ⟨v,hv⟩ := px.odd_of_ne_two (by omega)
  refine ⟨v+1, ?_⟩
  simp only [geo, one_mul]
  omega

set_option maxHeartbeats 5500000 in
theorem eight {p q r a b c d i j k : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hp : 63 ≤ p) (hpq : p < q) (hqr : q < r)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) :
    let ms : List (ℕ × ℕ) := [(3,4),(5,a),(37,b),(43,c),(61,d),(p,i),(q,j)]
    let fs := ms ++ [(r,k)]
    let n := number fs
    (∀ x ∈ fs, x.1.Prime) ∧ fs.Pairwise (fun x y => x.1 < y.1) →
    n < 10^21 → n.Weird → (∀ v ∈ n.properDivisors, v.Deficient) →
    ∃ E : ℕ, (E = 2 ∨ E = 22) ∧ total fs = 2*n + E := by
  intro ms fs n hpw hlt hw hmin
  let m := number ms
  have hm : m = 3^4*5^a*37^b*43^c*61^d*p^i*q^j := by
    simp [m,ms,number]; ring
  have hn : n = m * r^k := by simp [n,m,fs,number]
  have hsn : sigma 1 n = total fs := sigma_list fs hpw.1 hpw.2
  have hav : 2*n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hw.1
  obtain ⟨h0,hbase,hbasele⟩ := base7 ha hb
  have hfix : 3221775 ≤ 3^4*5^a*37^b*43^c :=
    Nat.mul_le_mul hbasele (Nat.le_self_pow (by omega : c ≠ 0) 43)
  have hfix5 : 196528275 ≤ 3^4*5^a*37^b*43^c*61^d :=
    Nat.mul_le_mul hfix (le_trans (by omega : 61 ≤ 61) (Nat.le_self_pow (by omega : d ≠ 0) 61))
  have hfix6 : 11988224775 ≤ 3^4*5^a*37^b*43^c*61^d*p^i :=
    Nat.mul_le_mul hfix5 (le_trans (by omega : 61 ≤ p) (Nat.le_self_pow (by omega : i ≠ 0) p))
  have hm0 : 11988224775*q ≤ m := by
    rw [hm]
    exact Nat.mul_le_mul hfix6 (Nat.le_self_pow (by omega : j ≠ 0) q)
  have hn0 : 11988224775*q*r ≤ n := by
    rw [hn]
    exact Nat.mul_le_mul hm0 (Nat.le_self_pow (by omega : k ≠ 0) r)
  have hqmax : q < 1000000 := by
    by_contra! high
    have : 11988224775*1000000*1000000 ≤ n := by
      apply le_trans _ hn0
      gcongr <;> omega
    omega
  have hrmax : r < 2000000000 := by
    have : 11988224775*61*r ≤ n := by
      apply le_trans _ hn0
      gcongr <;> omega
    omega
  have cop3 : Nat.Coprime 43 (3^4*5^a*37^b) := by
    have u0 := ((Nat.coprime_primes (by decide : Nat.Prime 43) (by decide : Nat.Prime 3)).mpr (by omega)).pow_right 4
    have u1 := ((Nat.coprime_primes (by decide : Nat.Prime 43) (by decide : Nat.Prime 5)).mpr (by omega)).pow_right a
    have u2 := ((Nat.coprime_primes (by decide : Nat.Prime 43) (by decide : Nat.Prime 37)).mpr (by omega)).pow_right b
    exact ((u0.mul_right u1).mul_right u2)
  have h4 := fresh_pow h0 (p := 43) (by omega) (by omega) cop3 c
  have cop4 : Nat.Coprime 61 (3^4*5^a*37^b*43^c) := by
    have u0 := ((Nat.coprime_primes (by decide : Nat.Prime 61) (by decide : Nat.Prime 3)).mpr (by omega)).pow_right 4
    have u1 := ((Nat.coprime_primes (by decide : Nat.Prime 61) (by decide : Nat.Prime 5)).mpr (by omega)).pow_right a
    have u2 := ((Nat.coprime_primes (by decide : Nat.Prime 61) (by decide : Nat.Prime 37)).mpr (by omega)).pow_right b
    have u3 := ((Nat.coprime_primes (by decide : Nat.Prime 61) (by decide : Nat.Prime 43)).mpr (by omega)).pow_right c
    exact (((u0.mul_right u1).mul_right u2).mul_right u3)
  have h5 := fresh_pow h4 (p := 61) (by omega) (by omega) cop4 d
  have cop5 : Nat.Coprime p (3^4*5^a*37^b*43^c*61^d) := by
    have u0 := ((Nat.coprime_primes pp (by decide : Nat.Prime 3)).mpr (by omega)).pow_right 4
    have u1 := ((Nat.coprime_primes pp (by decide : Nat.Prime 5)).mpr (by omega)).pow_right a
    have u2 := ((Nat.coprime_primes pp (by decide : Nat.Prime 37)).mpr (by omega)).pow_right b
    have u3 := ((Nat.coprime_primes pp (by decide : Nat.Prime 43)).mpr (by omega)).pow_right c
    have u4 := ((Nat.coprime_primes pp (by decide : Nat.Prime 61)).mpr (by omega)).pow_right d
    exact ((((u0.mul_right u1).mul_right u2).mul_right u3).mul_right u4)
  have h6 := fresh_pow h5 (p := p) (by omega) (by omega) cop5 i
  have cop6 : Nat.Coprime q (3^4*5^a*37^b*43^c*61^d*p^i) := by
    have u0 := ((Nat.coprime_primes pq (by decide : Nat.Prime 3)).mpr (by omega)).pow_right 4
    have u1 := ((Nat.coprime_primes pq (by decide : Nat.Prime 5)).mpr (by omega)).pow_right a
    have u2 := ((Nat.coprime_primes pq (by decide : Nat.Prime 37)).mpr (by omega)).pow_right b
    have u3 := ((Nat.coprime_primes pq (by decide : Nat.Prime 43)).mpr (by omega)).pow_right c
    have u4 := ((Nat.coprime_primes pq (by decide : Nat.Prime 61)).mpr (by omega)).pow_right d
    have u5 := ((Nat.coprime_primes pq pp).mpr (by omega)).pow_right i
    exact (((((u0.mul_right u1).mul_right u2).mul_right u3).mul_right u4).mul_right u5)
  have h7 := fresh_pow h6 (p := q) (by omega) (by omega) cop6 j
  have cop7 : Nat.Coprime r (3^4*5^a*37^b*43^c*61^d*p^i*q^j) := by
    have u0 := ((Nat.coprime_primes pr (by decide : Nat.Prime 3)).mpr (by omega)).pow_right 4
    have u1 := ((Nat.coprime_primes pr (by decide : Nat.Prime 5)).mpr (by omega)).pow_right a
    have u2 := ((Nat.coprime_primes pr (by decide : Nat.Prime 37)).mpr (by omega)).pow_right b
    have u3 := ((Nat.coprime_primes pr (by decide : Nat.Prime 43)).mpr (by omega)).pow_right c
    have u4 := ((Nat.coprime_primes pr (by decide : Nat.Prime 61)).mpr (by omega)).pow_right d
    have u5 := ((Nat.coprime_primes pr pp).mpr (by omega)).pow_right i
    have u6 := ((Nat.coprime_primes pr pq).mpr (by omega)).pow_right j
    exact ((((((u0.mul_right u1).mul_right u2).mul_right u3).mul_right u4).mul_right u5).mul_right u6)
  have h8 : Cover n := by
    rw [hn,hm]
    exact fresh_pow h7 (p := r) (by omega) (by omega) cop7 k
  have hdiv : 74925 ∣ n := by
    rw [hn,hm]
    exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hbase _) _) _) _) _)
  have hlast : r ∣ n := hn.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self r (by omega : k ≠ 0)) _
  have heven : 2 ∣ sigma 1 n := by
    have hone : c = 1 ∨ d = 1 ∨ i = 1 ∨ j = 1 ∨ k = 1 := by
      by_contra! h
      apply Nat.not_le.mpr hlt
      rw [hn,hm]
      apply le_trans (by decide :
        10^21 ≤ 3^4*5^2*37^1*43^2*61^2*61^2*61^2*61^2)
      gcongr <;> omega
    rw [hsn]
    simp only [fs, ms, List.cons_append, List.nil_append, s_cons]
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_right
    rcases hone with hc1 | hd1 | hi1 | hj1 | hk1
    · rw [hc1]
      exact dvd_mul_of_dvd_left (two_dvd_geo_one (by decide : Nat.Prime 43) (by omega)) _
    · rw [hd1]
      apply dvd_mul_of_dvd_right
      exact dvd_mul_of_dvd_left (two_dvd_geo_one (by decide : Nat.Prime 61) (by omega)) _
    · rw [hi1]
      apply dvd_mul_of_dvd_right
      apply dvd_mul_of_dvd_right
      exact dvd_mul_of_dvd_left (two_dvd_geo_one pp (by omega)) _
    · rw [hj1]
      apply dvd_mul_of_dvd_right
      apply dvd_mul_of_dvd_right
      apply dvd_mul_of_dvd_right
      exact dvd_mul_of_dvd_left (two_dvd_geo_one pq (by omega)) _
    · rw [hk1]
      apply dvd_mul_of_dvd_right
      apply dvd_mul_of_dvd_right
      apply dvd_mul_of_dvd_right
      apply dvd_mul_of_dvd_right
      exact dvd_mul_of_dvd_left (two_dvd_geo_one pr (by omega)) _
  have hbig : 74925 < n := by
    have hn4 : m ≤ n := hn.symm ▸ Nat.le_mul_of_pos_right _ (pow_pos pr.pos k)
    omega
  obtain ⟨E,heq⟩ := Nat.exists_eq_add_of_le hav.le
  exact ⟨E, small35 hw heq (modest hw.1.pos pr (by omega) hlast hmin heq)
    h8 hdiv hbig heven, hsn.symm.trans heq⟩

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



/-- Excluding a prime divisor smaller than both remaining primes. -/
private theorem small_coprime {m q r : ℕ} (hm : m.Prime) (pq : q.Prime)
    (pr : r.Prime) (hq : m < q) (hr : m < r) (j k : ℕ) :
    ¬ m ∣ q^j*r^k := by
  have hc := (((Nat.coprime_primes hm pq).mpr hq.ne).pow_right j).mul_right
    (((Nat.coprime_primes hm pr).mpr hr.ne).pow_right k)
  intro h
  have hd := hc.gcd_eq_one
  rw [Nat.gcd_eq_left h] at hd
  exact hm.ne_one hd

private theorem geoRes3 {q : ℕ} (pq : q.Prime) (hq : 63 ≤ q) (j : ℕ) :
    q^j % 3 = 1 ∨ 3 ∣ geo q j := by
  have hn : ¬ 3 ∣ q := by
    intro h
    rcases (Nat.dvd_prime pq).mp h with h|h <;> omega
  rcases (show q % 3 = 1 ∨ q % 3 = 2 by omega) with h|h
  · left
    induction j with
    | zero => rw [pow_zero] <;> decide
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih, h] <;> decide
  · have aux : (q^j % 3 = 1 ∧ geo q j % 3 = 1) ∨
          (q^j % 3 = 2 ∧ geo q j % 3 = 0) := by
      induction j with
      | zero => rw [pow_zero, geo] <;> decide
      | succ j ih =>
        rw [pow_succ, geo, Nat.mul_mod (q^j) q, Nat.add_mod, Nat.mul_mod (geo q j) q, h]
        rcases ih with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] <;> decide
    rcases aux with ⟨ha,_⟩|⟨_,hb⟩
    · exact Or.inl ha
    · exact Or.inr (Nat.dvd_of_mod_eq_zero hb)

private theorem pairRes3 {q r : ℕ} (pq : q.Prime) (pr : r.Prime)
    (hq : 63 ≤ q) (hr : 63 ≤ r) (j k : ℕ) :
    (q^j*r^k) % 3 = 1 ∨ 3 ∣ geo q j*geo r k := by
  rcases geoRes3 pq hq j with h|h
  · rcases geoRes3 pr hr k with g|g
    · left
      rw [Nat.mul_mod,h,g] <;> decide
    · exact Or.inr (dvd_mul_of_dvd_right g _)
  · exact Or.inr (dvd_mul_of_dvd_left h _)

private theorem geoRes4 {q : ℕ} (pq : q.Prime) (hq : 63 ≤ q) (j : ℕ) :
    q^j % 4 = 1 ∨ 4 ∣ geo q j := by
  have hn : ¬ 2 ∣ q := by
    intro h
    rcases (Nat.dvd_prime pq).mp h with h|h <;> omega
  rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with h|h
  · left
    induction j with
    | zero => rw [pow_zero] <;> decide
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih, h] <;> decide
  · have aux : (q^j % 4 = 1 ∧ geo q j % 4 = 1) ∨
          (q^j % 4 = 3 ∧ geo q j % 4 = 0) := by
      induction j with
      | zero => rw [pow_zero, geo] <;> decide
      | succ j ih =>
        rw [pow_succ, geo, Nat.mul_mod (q^j) q, Nat.add_mod, Nat.mul_mod (geo q j) q, h]
        rcases ih with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] <;> decide
    rcases aux with ⟨ha,_⟩|⟨_,hb⟩
    · exact Or.inl ha
    · exact Or.inr (Nat.dvd_of_mod_eq_zero hb)

private theorem pairRes4 {q r : ℕ} (pq : q.Prime) (pr : r.Prime)
    (hq : 63 ≤ q) (hr : 63 ≤ r) (j k : ℕ) :
    (q^j*r^k) % 4 = 1 ∨ 4 ∣ geo q j*geo r k := by
  rcases geoRes4 pq hq j with h|h
  · rcases geoRes4 pr hr k with g|g
    · left
      rw [Nat.mul_mod,h,g] <;> decide
    · exact Or.inr (dvd_mul_of_dvd_right g _)
  · exact Or.inr (dvd_mul_of_dvd_left h _)

/-- The residue test leaves at most three values of the full tail Q.
Recover both Q and its divisor sum from the two linear equations. -/
private def impossibleTail (E N S r t u : ℕ) : Bool :=
  let Q := (u*S-t)/r
  let T := (2*(N*Q)+E)/S
  decide (10^21 ≤ N*Q ∨ 3 ∣ Q ∨ 5 ∣ Q ∨ 11 ∣ Q ∨
    (Q%3 ≠ 1 ∧ ¬ 3 ∣ T) ∨ (Q%4 ≠ 1 ∧ ¬ 4 ∣ T))

private def pairCheck (E N S _lo : ℕ) : Bool :=
  let k := multiplier S 128 S (2*N) 0 1
  let r := 2*N*k % S
  let t := E*k % S
  decide (0 < r ∧ 10^21*r + N*t ≤ N*(4*S)) &&
    ((impossibleTail E N S r t 1 && impossibleTail E N S r t 2) &&
     impossibleTail E N S r t 3)

private theorem pairCheck_ok {E N S lo q r j k : ℕ}
    (_hj : 1 ≤ j) (_hk : 1 ≤ k) (hl : 63 ≤ lo) (hq : lo ≤ q) (hqr : q < r)
    (pq : q.Prime) (pr : r.Prime) (_hdelta : 0 < E ∧ E ≤ 22)
    (hn : 23 ≤ N) (hlt : N*(q^j*r^k) < 10^21)
    (heq : S*(geo q j*geo r k) = 2*(N*(q^j*r^k))+E)
    (ok : pairCheck E N S lo = true) : False := by
  let Q := q^j*r^k
  let T := geo q j*geo r k
  let a := multiplier S 128 S (2*N) 0 1
  let v := 2*N*a % S
  let t := E*a % S
  change N*Q < 10^21 at hlt
  change S*T = 2*(N*Q)+E at heq
  change (decide (0 < v ∧ 10^21*v + N*t ≤ N*(4*S)) &&
    ((impossibleTail E N S v t 1 && impossibleTail E N S v t 2) &&
      impossibleTail E N S v t 3)) = true at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hv, hsize⟩, ⟨h1,h2⟩, h3⟩ := ok
  have pos : 0 < Q := Nat.mul_pos (pow_pos pq.pos _) (pow_pos pr.pos _)
  have hm : S ∣ v*Q + t := by
    apply Nat.modEq_zero_iff_dvd.mp
    refine (((Nat.mod_modEq (2*N*a) S).mul_right Q).add
        (Nat.mod_modEq (E*a) S)).trans ?_
    rw [show 2*N*a*Q+E*a = S*T*a by rw [heq]; ring]
    exact (dvd_mul_of_dvd_left (dvd_mul_right S T) a).modEq_zero_nat
  have hlt' : v*Q + t < 4*S := by
    apply (Nat.mul_lt_mul_left (show 0 < N by omega)).mp
    rw [Nat.mul_add, Nat.mul_left_comm N v, Nat.mul_comm v (N*Q)]
    exact (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hlt hv) _).trans_le hsize
  obtain ⟨u, hu⟩ := hm
  have hc : 1 ≤ u := by
    by_contra! hb
    have hz : u = 0 := by omega
    rw [hz, Nat.mul_zero] at hu
    have := Nat.mul_pos hv pos
    omega
  have hd' : u < 4 := by
    by_contra! hb
    have ha := Nat.mul_le_mul_left S hb
    rw [Nat.mul_comm S 4, ← hu] at ha
    omega
  have hit : impossibleTail E N S v t u = true := by
    rcases (show u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl|rfl|rfl
    · exact h1
    · exact h2
    · exact h3
  have hQ : (u*S-t)/v = Q := by
    rw [Nat.mul_comm u S, ← hu, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hv]
  have hT : (2*(N*Q)+E)/S = T := by
    rw [← heq, Nat.mul_div_cancel_left _ (show 0 < S by omega)]
  simp only [impossibleTail, hQ, hT, decide_eq_true_eq] at hit
  rcases hit with h|h|h|h|h|h
  · exact (Nat.not_le.mpr hlt) h
  · exact small_coprime (by decide : Nat.Prime 3) pq pr (by omega) (by omega) j k h
  · exact small_coprime (by decide : Nat.Prime 5) pq pr (by omega) (by omega) j k h
  · exact small_coprime (by decide : Nat.Prime 11) pq pr (by omega) (by omega) j k h
  · exact (pairRes3 pq pr (by omega) (by omega) j k).elim h.1 h.2
  · exact (pairRes4 pq pr (by omega) (by omega) j k).elim h.1 h.2

private def doneBox (N S x : ℕ) : Bool :=
  decide (10^21 ≤ N*(x*(x*x)) ∨ S*(x*((x+1)*(x+1))) ≤ 2*N*((x-1)*(x*x)))


-- Below 37², trial division by the primes through 31 detects every
-- composite. Soundness needs only coprimality for the prime in the theorem.
private theorem sieve {p : ℕ} (pp : p.Prime) (hp : 63 ≤ p) :
    Nat.gcd p 200560490130 = 1 := by
  have h2 := (Nat.coprime_primes pp (by decide : Nat.Prime 2)).mpr (by omega)
  have h3 := (Nat.coprime_primes pp (by decide : Nat.Prime 3)).mpr (by omega)
  have h5 := (Nat.coprime_primes pp (by decide : Nat.Prime 5)).mpr (by omega)
  have h7 := (Nat.coprime_primes pp (by decide : Nat.Prime 7)).mpr (by omega)
  have h11 := (Nat.coprime_primes pp (by decide : Nat.Prime 11)).mpr (by omega)
  have h13 := (Nat.coprime_primes pp (by decide : Nat.Prime 13)).mpr (by omega)
  have h17 := (Nat.coprime_primes pp (by decide : Nat.Prime 17)).mpr (by omega)
  have h19 := (Nat.coprime_primes pp (by decide : Nat.Prime 19)).mpr (by omega)
  have h23 := (Nat.coprime_primes pp (by decide : Nat.Prime 23)).mpr (by omega)
  have h29 := (Nat.coprime_primes pp (by decide : Nat.Prime 29)).mpr (by omega)
  have h31 := (Nat.coprime_primes pp (by decide : Nat.Prime 31)).mpr (by omega)
  exact ((((((((((h2.mul_right h3).mul_right h5).mul_right h7).mul_right h11).mul_right h13).mul_right h17).mul_right h19).mul_right h23).mul_right h29).mul_right h31).gcd_eq_one

private def triple (E N S z : ℕ) : Bool :=
  gapCheck E N S ||
    scanTo (doneBox N S) (fun p =>
      decide (Nat.gcd p 200560490130 ≠ 1) ||
      scanTo (fun u => decide (10^21 ≤ N*p^u * (p*p)))
        (fun u =>
          let m := N*p^u
          let s := S*geo p u
          decide (2*m ≤ s) || gapCheck E m s || pairCheck E m s (p+1)) 20 1) 950 z

set_option maxHeartbeats 1200000 in
private theorem triple_ok {E N S z p q r i j k : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hz : 63 ≤ z) (hp : z ≤ p) (hpq : p < q) (hqr : q < r)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hdelta : 0 < E ∧ E ≤ 22) (hn : 23 ≤ N)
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
  rw [decide_eq_false (not_not.mpr (sieve pp (by omega))), Bool.false_or] at hpstep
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
    have hm : 23 ≤ N*p^i := hn.trans (Nat.le_mul_of_pos_right _ (pow_pos pp.pos _))
    omega
  · exact gapCheck_ok qpos hlt heq hgap
  · exact pairCheck_ok hj hk (by omega : 63 ≤ p+1) hpq hqr pq pr hdelta
      (hn.trans (Nat.le_mul_of_pos_right _ (pow_pos pp.pos _))) hlt heq hpair

private def slotsE : List (ℕ × ℕ) := [(5,2),(37,1),(43,1),(61,1)]

private def fixedE (E : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], N, S => triple E N S 63
  | (p,m)::xs, N,S =>
      decide (¬ Nat.gcd (2*N) S ∣ E) ||
      scanTo (fun j => decide (10^21 ≤ N*p^j * number xs * 63^3))
        (fun j => fixedE E xs (N*p^j) (S*geo p j)) 28 m

private theorem fixedE_ok {E N S Q T : ℕ} {ds xs : List (ℕ × ℕ)}
    (hfit : List.Forall₂ Fits ds xs) (hq : 63^3 ≤ Q)
    (hlt : N * number xs * Q < 10^21)
    (heq : S * total xs * T = 2 * (N * number xs * Q) + E)
    (ok : fixedE E ds N S = true) :
    triple E (N * number xs) (S * total xs) 63 = true := by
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
set_option maxHeartbeats 36000000 in
private theorem fixed2_checked : fixedE 2 slotsE (3^4) (geo 3 4) = true := by decide +kernel

theorem exc {p q r a b c d i j k E : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hp : 63 ≤ p) (hpq : p < q) (hqr : q < r)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hE : E = 2 ∨ E = 22) :
    let fs : List (ℕ × ℕ) := [(3,4),(5,a),(37,b),(43,c),(61,d),(p,i),(q,j),(r,k)]
    number fs < 10^21 → total fs = 2 * number fs + E → False := by
  intro fs hlt heq
  let xs : List (ℕ × ℕ) := [(5,a),(37,b),(43,c),(61,d)]
  have hfit : List.Forall₂ Fits slotsE xs :=
    .cons ⟨rfl,by norm_num,ha⟩
      (.cons ⟨rfl,by norm_num,hb⟩ (.cons ⟨rfl,by norm_num,hc⟩ (.cons ⟨rfl,by norm_num,hd⟩ .nil)))
  have hQ : 63^3 ≤ p^i*(q^j*r^k) := by
    change 63*(63*63) ≤ _
    exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow (by omega) _))
      (Nat.mul_le_mul ((hp.trans hpq.le).trans (Nat.le_self_pow (by omega) _))
        ((hp.trans (hpq.trans hqr).le).trans (Nat.le_self_pow (by omega) _)))
  have hN : number fs = (3^4) * number xs * (p^i*(q^j*r^k)) := by
    simp [fs, xs, number]; ring
  have hS : total fs = (geo 3 4) * total xs * (geo p i*(geo q j*geo r k)) := by
    simp [fs, xs, total]; ring
  rw [hN] at hlt
  rw [hN, hS] at heq
  have hn := (show 23 ≤ (3^4) * number slotsE by decide).trans
    (Nat.mul_le_mul_left (3^4) (fits_bound hfit))
  have ok : fixedE E slotsE (3^4) (geo 3 4) = true := by
    rcases hE with rfl | rfl
    · exact fixed2_checked
    · -- Eleven divides the geometric sum at 3, but none of the prime factors.
      exfalso
      have h11 : Nat.Prime 11 := by decide
      have cop5 := ((Nat.coprime_primes h11 (by decide : Nat.Prime 5)).mpr (by decide)).pow_right a
      have cop37 := ((Nat.coprime_primes h11 (by decide : Nat.Prime 37)).mpr (by decide)).pow_right b
      have cop43 := ((Nat.coprime_primes h11 (by decide : Nat.Prime 43)).mpr (by decide)).pow_right c
      have cop61 := ((Nat.coprime_primes h11 (by decide : Nat.Prime 61)).mpr (by decide)).pow_right d
      have copP := ((Nat.coprime_primes h11 pp).mpr (by omega)).pow_right i
      have copQ := ((Nat.coprime_primes h11 pq).mpr (by omega)).pow_right j
      have copR := ((Nat.coprime_primes h11 pr).mpr (by omega)).pow_right k
      have copX : Nat.Coprime 11 (number xs) := by
        simpa [xs, number, mul_assoc] using
          cop5.mul_right (cop37.mul_right (cop43.mul_right cop61))
      have cop := (show Nat.Coprime 11 2 by decide).mul_right
        (((show Nat.Coprime 11 (3^4) by decide).mul_right copX).mul_right
          (copP.mul_right (copQ.mul_right copR)))
      have hsum := dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (show 11 ∣ geo 3 4 by decide) (total xs))
        (geo p i * (geo q j * geo r k))
      rw [heq] at hsum
      have hdv : 11 ∣ 2 * (3^4 * number xs * (p^i*(q^j*r^k))) := by omega
      have hh := cop.gcd_eq_one
      rw [Nat.gcd_eq_left hdv] at hh
      omega
  exact triple_ok hi hj hk (by decide : 63 ≤ 63) hp hpq hqr pp pq pr (by omega : 0 < E ∧ E ≤ 22) hn hlt heq
    (fixedE_ok hfit hQ hlt heq ok)
end W470

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro xs ys h hpw
  obtain ⟨hs,ht,hL⟩ := h
  rcases xs with _ | ⟨⟨p0,w⟩, _ | ⟨⟨p1,a⟩, _ | ⟨⟨p2,b⟩, _ | ⟨⟨p3,c⟩, _ | ⟨⟨p4,d⟩, _ | ⟨_,_⟩⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-,rfl,-,hw⟩,⟨-,rfl,ha⟩,⟨-,rfl,hb⟩,⟨-,rfl,hc⟩,⟨-,rfl,hd⟩⟩ := hs
  subst w
  rcases ys with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨_,_⟩⟩⟩⟩ <;> simp at hL
  simp only [List.foldr_cons, List.foldr_nil] at ht
  obtain ⟨hp,_,pp,_,hi,hq,_,pq,_,hj,hr,_,pr,_,hk,_⟩ := ht
  intro n hlt hw hmin
  obtain ⟨E,hE,hEq⟩ := W470.eight ha hb hc hd hi hj hk hp (by omega) (by omega) pp pq pr hpw hlt hw hmin
  exact W470.exc ha hb hc hd hi hj hk hp (by omega) (by omega) pp pq pr hE hlt hEq
