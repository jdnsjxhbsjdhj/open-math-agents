import OMAReductions.R_Erdos677_erdos_677_R5_H4_R1

/-!
# Proof of `Erdos677.erdos_677.R5.H4.R1.H3` (LinearShift `C4` slice)

Suppose `m, n, k : ℕ` satisfy `16416 ≤ k`, `m ≥ n + k`, `m ≤ n + 4 * k`, `k ^ 12 < m + k`,
and `Finset.lcmInterval m k = Finset.lcmInterval n k`.

1. Every prime power `p ^ e` dividing `Finset.lcmInterval m k` divides some `x ∈ (m, m+k]`
   and (by equality) some `y ∈ (n, n+k]`. Then `p ^ e ∣ x - y` where `1 ≤ x - y ≤ 5 * k`.
   Hence `Finset.lcmInterval m k ∣ (5 * k).factorial`, so `Finset.lcmInterval m k ≤ (5 * k) ^ (5 * k)`.
2. For every prime `p`, picking `x₀ ∈ (m, m+k]` maximizing `v_p(x)` and splitting the remaining
   elements into those below and above `x₀` gives
   `∏ x ∈ (m, m+k], x ∣ Finset.lcmInterval m k * k.factorial`,
   hence `(m + 1) ^ k ≤ Finset.lcmInterval m k * k.factorial ≤ (5 * k) ^ (5 * k) * k ^ k`.
3. Since `k ^ 12 < m + k` and `k ≥ 16416`, we have `k ^ 11 ≤ m + 1`, giving
   `k ^ (11 * k) ≤ (3125 * k ^ 6) ^ k`, so `k ^ 5 ≤ 3125`, contradicting `16416 ≤ k`.
-/

private lemma factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
      _ ≤ (n + 1) * n ^ n := Nat.mul_le_mul_left (n + 1) ih
      _ ≤ (n + 1) * (n + 1) ^ n :=
        Nat.mul_le_mul_left (n + 1) (Nat.pow_le_pow_left (Nat.le_succ n) n)
      _ = (n + 1) ^ (n + 1) := by rw [pow_succ']

private lemma prime_pow_dvd_finset_lcm {s : Finset ℕ} {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (h : p ^ e ∣ s.lcm id) : ∃ x ∈ s, p ^ e ∣ x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty] at h
    have : p ^ e = 1 := Nat.eq_one_of_dvd_one h
    have hgt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
    omega
  | @insert a s _ ih =>
    rw [Finset.lcm_insert] at h
    by_cases h0 : a = 0 ∨ s.lcm id = 0
    · rcases h0 with rfl | hs0
      · exact ⟨0, Finset.mem_insert_self 0 s, dvd_zero _⟩
      · have ⟨x, hx, hdx⟩ := ih (by rw [hs0]; exact dvd_zero _)
        exact ⟨x, Finset.mem_insert_of_mem hx, hdx⟩
    · push Not at h0
      have hfac := Nat.factorization_lcm h0.1 h0.2
      have hle : e ≤ (Nat.lcm a (s.lcm id)).factorization p :=
        (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero h0.1 h0.2)).mp h
      rw [hfac, Finsupp.sup_apply] at hle
      rcases le_max_iff.mp hle with ha | hs
      · exact ⟨a, Finset.mem_insert_self a s, (hp.pow_dvd_iff_le_factorization h0.1).mpr ha⟩
      · have ⟨x, hx, hdx⟩ := ih ((hp.pow_dvd_iff_le_factorization h0.2).mpr hs)
        exact ⟨x, Finset.mem_insert_of_mem hx, hdx⟩

private lemma dvd_of_prime_pow_dvd {a b : ℕ} (ha : a ≠ 0)
    (h : ∀ p e : ℕ, p.Prime → p ^ e ∣ a → p ^ e ∣ b) : a ∣ b := by
  by_cases hb : b = 0
  · rw [hb]; exact dvd_zero a
  · rw [← Nat.factorization_le_iff_dvd ha hb]
    intro p
    by_cases hp : p.Prime
    · have hd : p ^ a.factorization p ∣ a := Nat.ordProj_dvd a p
      exact (hp.pow_dvd_iff_le_factorization hb).mp (h p (a.factorization p) hp hd)
    · simp [Nat.factorization_eq_zero_of_not_prime a hp]

private lemma lcmInterval_ne_zero (m k : ℕ) : Finset.lcmInterval m k ≠ 0 := by
  unfold Finset.lcmInterval
  exact Finset.lcm_ne_zero_iff.mpr fun x hx => by
    have := (Finset.mem_Ioc.mp hx).1
    dsimp [id]
    omega

private lemma lcmInterval_dvd_factorial_of_eq {m n k : ℕ}
    (hmn : m ≥ n + k) (hm4 : m ≤ n + 4 * k)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    Finset.lcmInterval m k ∣ (5 * k).factorial := by
  apply dvd_of_prime_pow_dvd (lcmInterval_ne_zero m k)
  intro p e hp hpe
  rcases e with _ | e
  · simp
  · have hpe_m : p ^ (e + 1) ∣ (Finset.Ioc m (m + k)).lcm id := by
      simpa [Finset.lcmInterval] using hpe
    obtain ⟨x, hx, hdx⟩ := prime_pow_dvd_finset_lcm hp (Nat.succ_pos e) hpe_m
    have hpe' : p ^ (e + 1) ∣ (Finset.Ioc n (n + k)).lcm id := by
      rw [heq] at hpe
      simpa [Finset.lcmInterval] using hpe
    obtain ⟨y, hy, hdy⟩ := prime_pow_dvd_finset_lcm hp (Nat.succ_pos e) hpe'
    have hxI := Finset.mem_Ioc.mp hx
    have hyI := Finset.mem_Ioc.mp hy
    have hsub : p ^ (e + 1) ∣ x - y := Nat.dvd_sub hdx hdy
    have hpos : 0 < x - y := by omega
    have hle : x - y ≤ 5 * k := by omega
    exact hsub.trans (Nat.dvd_factorial hpos hle)

private lemma factorization_prod_Ioc_one (a p : ℕ) :
    ∑ r ∈ Finset.Icc 1 a, r.factorization p = a.factorial.factorization p := by
  have hprod : ∏ r ∈ Finset.Icc 1 a, r = a.factorial := by
    induction a with
    | zero => simp
    | succ a ih =>
      have hnot : a + 1 ∉ Finset.Icc 1 a := by simp
      have hsplit : Finset.Icc 1 (a + 1) = insert (a + 1) (Finset.Icc 1 a) := by
        ext x; simp; omega
      rw [hsplit, Finset.prod_insert hnot, ih, Nat.factorial_succ]
  have hne : ∀ r ∈ Finset.Icc 1 a, r ≠ 0 := by
    intro r hr; have := (Finset.mem_Icc.mp hr).1; omega
  rw [← hprod, Nat.factorization_prod hne, Finset.sum_apply']

private lemma prod_Ioc_dvd_lcmInterval_mul_factorial (m k : ℕ) :
    (∏ x ∈ Finset.Ioc m (m + k), x) ∣ Finset.lcmInterval m k * k.factorial := by
  set s := Finset.Ioc m (m + k)
  have hs_ne : ∀ x ∈ s, x ≠ 0 := by
    intro x hx; have := (Finset.mem_Ioc.mp hx).1; omega
  have hprod_ne : ∏ x ∈ s, x ≠ 0 := Finset.prod_ne_zero_iff.mpr hs_ne
  have hlcm_ne : Finset.lcmInterval m k ≠ 0 := lcmInterval_ne_zero m k
  have hfac_ne : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  rw [← Nat.factorization_le_iff_dvd hprod_ne (mul_ne_zero hlcm_ne hfac_ne)]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul hlcm_ne hfac_ne, Finsupp.add_apply,
        Nat.factorization_prod hs_ne, Finset.sum_apply']
    rcases s.eq_empty_or_nonempty with hsemp | hsne
    · simp [hsemp]
    · obtain ⟨x₀, hx₀, hmax⟩ := s.exists_max_image (fun x => x.factorization p) hsne
      have hx₀I := Finset.mem_Ioc.mp hx₀
      have hmax_le_lcm : x₀.factorization p ≤ (Finset.lcmInterval m k).factorization p := by
        have hdvd : x₀ ∣ Finset.lcmInterval m k := Finset.dvd_lcm hx₀
        exact (Nat.factorization_le_iff_dvd (hs_ne x₀ hx₀) hlcm_ne).mpr hdvd p
      set s₁ := s.filter (fun x => x < x₀)
      set s₂ := s.filter (fun x => x₀ < x)
      have hpart : ∑ x ∈ s, x.factorization p =
          x₀.factorization p + (∑ x ∈ s₁, x.factorization p + ∑ x ∈ s₂, x.factorization p) := by
        rw [← Finset.add_sum_erase s (fun x => x.factorization p) hx₀]
        congr 1
        have hunion : s.erase x₀ = s₁ ∪ s₂ := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, s₁, s₂]
          constructor
          · rintro ⟨hne, hx⟩
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inl ⟨hx, hlt⟩
            · exact Or.inr ⟨hx, hgt⟩
          · rintro (⟨hx, hlt⟩ | ⟨hx, hgt⟩)
            · exact ⟨ne_of_lt hlt, hx⟩
            · exact ⟨ne_of_gt hgt, hx⟩
        have hdisj : Disjoint s₁ s₂ := by
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          simp only [Finset.mem_filter, s₁, s₂] at hx₁ hx₂
          omega
        rw [hunion, Finset.sum_union hdisj]
      rw [hpart]
      set a := x₀ - (m + 1)
      set b := m + k - x₀
      have hsum₁ : ∑ x ∈ s₁, x.factorization p ≤ a.factorial.factorization p := by
        calc ∑ x ∈ s₁, x.factorization p
            ≤ ∑ x ∈ s₁, (x₀ - x).factorization p := by
              apply Finset.sum_le_sum
              intro x hx
              have hx' := Finset.mem_filter.mp hx
              have hle : x.factorization p ≤ x₀.factorization p := hmax x hx'.1
              have hdx : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
              have hdx₀ : p ^ x.factorization p ∣ x₀ :=
                (hp.pow_dvd_iff_le_factorization (hs_ne x₀ hx₀)).mpr hle
              have hdsub : p ^ x.factorization p ∣ x₀ - x := Nat.dvd_sub hdx₀ hdx
              exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hdsub
          _ = ∑ r ∈ s₁.image (fun x => x₀ - x), r.factorization p := by
              rw [Finset.sum_image]
              intro x hx y hy hxy
              have hx' := Finset.mem_filter.mp hx
              have hy' := Finset.mem_filter.mp hy
              dsimp only at hxy
              omega
          _ ≤ ∑ r ∈ Finset.Icc 1 a, r.factorization p := by
              apply Finset.sum_le_sum_of_subset
              intro r hr
              rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
              have hx' := Finset.mem_filter.mp hx
              have hxI := Finset.mem_Ioc.mp hx'.1
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          _ = a.factorial.factorization p := factorization_prod_Ioc_one a p
      have hsum₂ : ∑ x ∈ s₂, x.factorization p ≤ b.factorial.factorization p := by
        calc ∑ x ∈ s₂, x.factorization p
            ≤ ∑ x ∈ s₂, (x - x₀).factorization p := by
              apply Finset.sum_le_sum
              intro x hx
              have hx' := Finset.mem_filter.mp hx
              have hle : x.factorization p ≤ x₀.factorization p := hmax x hx'.1
              have hdx : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
              have hdx₀ : p ^ x.factorization p ∣ x₀ :=
                (hp.pow_dvd_iff_le_factorization (hs_ne x₀ hx₀)).mpr hle
              have hdsub : p ^ x.factorization p ∣ x - x₀ := Nat.dvd_sub hdx hdx₀
              exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hdsub
          _ = ∑ r ∈ s₂.image (fun x => x - x₀), r.factorization p := by
              rw [Finset.sum_image]
              intro x hx y hy hxy
              have hx' := Finset.mem_filter.mp hx
              have hy' := Finset.mem_filter.mp hy
              dsimp only at hxy
              omega
          _ ≤ ∑ r ∈ Finset.Icc 1 b, r.factorization p := by
              apply Finset.sum_le_sum_of_subset
              intro r hr
              rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
              have hx' := Finset.mem_filter.mp hx
              have hxI := Finset.mem_Ioc.mp hx'.1
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          _ = b.factorial.factorization p := factorization_prod_Ioc_one b p
      have hab_dvd : a.factorial * b.factorial ∣ k.factorial := by
        have h1 : a.factorial * b.factorial ∣ (a + b).factorial := by
          refine ⟨(a + b).choose a, ?_⟩
          have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
          simpa [Nat.add_sub_cancel_left, mul_comm, mul_left_comm, mul_assoc] using this.symm
        have h2 : (a + b).factorial ∣ k.factorial := Nat.factorial_dvd_factorial (by omega)
        exact h1.trans h2
      have hab_le : a.factorial.factorization p + b.factorial.factorization p ≤
          k.factorial.factorization p := by
        have hle := (Nat.factorization_le_iff_dvd
          (mul_ne_zero (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b)) hfac_ne).mpr hab_dvd p
        rwa [Nat.factorization_mul (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b),
          Finsupp.add_apply] at hle
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R5_H4_R1.H3 := by
  intro m n k hk hmn _hm5 _hn5 _hr3 _hcrt hm4 hk12 heq
  have hlcm_dvd : Finset.lcmInterval m k ∣ (5 * k).factorial :=
    lcmInterval_dvd_factorial_of_eq hmn hm4 heq
  have hlcm_le : Finset.lcmInterval m k ≤ (5 * k) ^ (5 * k) :=
    (Nat.le_of_dvd (Nat.factorial_pos (5 * k)) hlcm_dvd).trans (factorial_le_pow_self (5 * k))
  have hprod_dvd := prod_Ioc_dvd_lcmInterval_mul_factorial m k
  have hprod_pos : 0 < Finset.lcmInterval m k * k.factorial :=
    Nat.mul_pos (Nat.pos_of_ne_zero (lcmInterval_ne_zero m k)) (Nat.factorial_pos k)
  have hprod_le : (∏ x ∈ Finset.Ioc m (m + k), x) ≤ (5 * k) ^ (5 * k) * k ^ k :=
    (Nat.le_of_dvd hprod_pos hprod_dvd).trans
      (Nat.mul_le_mul hlcm_le (factorial_le_pow_self k))
  have hlow : (m + 1) ^ k ≤ ∏ x ∈ Finset.Ioc m (m + k), x := by
    have hcard : (Finset.Ioc m (m + k)).card = k := by simp
    calc (m + 1) ^ k = ∏ _x ∈ Finset.Ioc m (m + k), (m + 1) := by
            rw [Finset.prod_const, hcard]
      _ ≤ ∏ x ∈ Finset.Ioc m (m + k), x := by
            apply Finset.prod_le_prod'
            intro x hx
            have := (Finset.mem_Ioc.mp hx).1
            omega
  have hk11_le : k ^ 11 ≤ m + 1 := by
    have hk_le_k11 : k ≤ k ^ 11 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : k ^ 11 + k ≤ k ^ 12 := by
      calc k ^ 11 + k ≤ k ^ 11 + k ^ 11 := Nat.add_le_add_left hk_le_k11 _
        _ = 2 * k ^ 11 := by ring
        _ ≤ k * k ^ 11 := Nat.mul_le_mul_right (k ^ 11) (by omega)
        _ = k ^ 12 := by rw [← pow_succ']
    omega
  have hchain : (k ^ 11) ^ k ≤ (3125 * k ^ 6) ^ k := by
    calc (k ^ 11) ^ k ≤ (m + 1) ^ k := Nat.pow_le_pow_left hk11_le k
      _ ≤ (5 * k) ^ (5 * k) * k ^ k := hlow.trans hprod_le
      _ = ((5 * k) ^ 5) ^ k * k ^ k := by rw [pow_mul]
      _ = ((5 * k) ^ 5 * k) ^ k := by rw [← mul_pow]
      _ = (3125 * k ^ 6) ^ k := by ring
  have hk_bound : k ^ 11 ≤ 3125 * k ^ 6 := (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp hchain
  have hk5_le : k ^ 5 ≤ 3125 := by
    have hpos : 0 < k ^ 6 := Nat.pow_pos (by omega)
    have : k ^ 5 * k ^ 6 ≤ 3125 * k ^ 6 := by
      calc k ^ 5 * k ^ 6 = k ^ 11 := by ring
        _ ≤ 3125 * k ^ 6 := hk_bound
    exact Nat.le_of_mul_le_mul_right this hpos
  have hk5_gt : 3125 < k ^ 5 := by
    calc 3125 < 16416 ^ 5 := by norm_num
      _ ≤ k ^ 5 := Nat.pow_le_pow_left hk 5
  omega
