import OMAStatements.S_mo_498110

namespace OMA.S_mo_498110

lemma two_mul_L {L : Type} [Ring L] [Algebra (ZMod 2) L] (x : L) : x + x = 0 := by
  have h : ((1 : ZMod 2) + 1) • x = 0 := by
    rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  simpa [add_smul] using h

lemma cast_eq_smul {L : Type} [Ring L] [Algebra (ZMod 2) L] (c : ℕ) (x : L) :
    (c : L) * x = (c : ZMod 2) • x := by
  rw [Algebra.smul_def, map_natCast]

lemma lucas (n k : ℕ) : n.choose k % 2 = ((n % 2).choose (k % 2) * (n / 2).choose (k / 2)) % 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := 2)

lemma even_choose : ∀ m j : ℕ, 1 ≤ j → j ≤ 2 ^ m - 1 → (2 ^ m - 1 - j).choose j % 2 = 0 := by
  intro m
  induction m with
  | zero => intro j h1 h2; simp at h2; omega
  | succ m ih =>
    intro j h1 h2
    rw [lucas]
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rcases Nat.even_or_odd' j with ⟨i, hi | hi⟩
    · have e : (2 ^ (m + 1) - 1 - j) / 2 = 2 ^ m - 1 - i := by omega
      have e2 : j / 2 = i := by omega
      rw [e, e2, Nat.mul_mod, ih i (by omega) (by omega), mul_zero, Nat.zero_mod]
    · have e : (2 ^ (m + 1) - 1 - j) % 2 = 0 := by omega
      have e2 : j % 2 = 1 := by omega
      rw [e, e2]; simp

lemma odd_choose : ∀ m s : ℕ, 2 ≤ s → s % 2 = 0 → (2 ^ m * s - 1).choose (2 ^ m) % 2 = 1 := by
  intro m
  induction m with
  | zero => intro s h1 h2; simp; omega
  | succ m ih =>
    intro s h1 h2
    rw [lucas]
    have hp : 2 ^ (m + 1) * s = 2 * (2 ^ m * s) := by ring
    have hp' : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hpos : 1 ≤ 2 ^ m * s := Nat.mul_pos (by positivity) (by omega)
    have e : (2 ^ (m + 1) * s - 1) % 2 = 1 := by omega
    have e1 : (2 ^ (m + 1) * s - 1) / 2 = 2 ^ m * s - 1 := by omega
    have e2 : 2 ^ (m + 1) % 2 = 0 := by omega
    have e3 : 2 ^ (m + 1) / 2 = 2 ^ m := by omega
    rw [e, e1, e2, e3, Nat.mul_mod, ih s h1 h2]; rfl

lemma dgen_pow {L : Type} [Ring L] [Algebra (ZMod 2) L] (lam : ℕ → L) (m n : ℕ)
    (h : n + 1 = 2 ^ m) : dgen lam n = 0 := by
  unfold dgen
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hn : n = 2 ^ m - 1 := by omega
  have := even_choose m j hj.1 (by omega)
  rw [← hn] at this
  rw [cast_eq_smul, (ZMod.natCast_eq_zero_iff _ 2).2 (Nat.dvd_of_mod_eq_zero this), zero_smul]

lemma dgen_ne {L : Type} [Ring L] [Algebra (ZMod 2) L] (lam : ℕ → L)
    (hl : LinearIndependent (ZMod 2)
      (fun p : {p : ℕ × ℕ // p.2 ≤ 2 * p.1} => lam p.1.1 * lam p.1.2)) (n : ℕ)
    (h : ¬ ∃ m, n + 1 = 2 ^ m) : dgen lam n ≠ 0 := by
  obtain ⟨m, r, hr, hn⟩ := Nat.exists_eq_two_pow_mul_odd (n := n + 1) (by omega)
  have hr3 : 3 ≤ r := by
    rcases hr with ⟨t, ht⟩
    by_contra hc
    exact h ⟨m, by rw [hn, show r = 1 by omega, mul_one]⟩
  intro h0
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hge : 2 ^ m * 3 ≤ n + 1 := by rw [hn]; exact Nat.mul_le_mul_left _ hr3
  have hodd := odd_choose m (r - 1) (by omega) (by rcases hr with ⟨t, ht⟩; omega)
  have e : 2 ^ m * (r - 1) - 1 = n - 2 ^ m := by
    rw [Nat.mul_sub, mul_one, ← hn]; omega
  rw [e] at hodd
  -- rewrite the sum over admissible pairs
  let S : Finset ℕ := (Finset.Icc 1 n).filter fun j => 2 * j ≤ n
  have h1 : ∑ j ∈ S, ((n - j).choose j : ZMod 2) • (lam (n - j) * lam (j - 1)) = 0 := by
    rw [← h0, dgen, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    rw [cast_eq_smul]
    split_ifs with hj
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  let g : S → {p : ℕ × ℕ // p.2 ≤ 2 * p.1} := fun j => ⟨(n - j.1, j.1 - 1), by
    have := (Finset.mem_filter.1 j.2).2
    show j.1 - 1 ≤ 2 * (n - j.1)
    omega⟩
  have hg : Function.Injective g := by
    intro a b hab
    have ha := (Finset.mem_Icc.1 (Finset.mem_filter.1 a.2).1)
    have hb := (Finset.mem_Icc.1 (Finset.mem_filter.1 b.2).1)
    have : a.1 - 1 = b.1 - 1 := congrArg (fun x => x.1.2) hab
    exact Subtype.ext (by omega)
  have h2 := Fintype.linearIndependent_iff.1 (hl.comp g hg)
    (fun j => ((n - j.1).choose j.1 : ZMod 2)) (by
      rw [← h1, ← Finset.sum_coe_sort S]; rfl)
  have h3 := h2 ⟨2 ^ m, by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]; omega⟩
  rw [ZMod.natCast_eq_zero_iff] at h3
  have : (n - 2 ^ m).choose (2 ^ m) % 2 = 0 := Nat.mod_eq_zero_of_dvd h3
  omega

lemma deg_eq : ∀ k n : ℕ, deg k n + 2 * k + 1 = 2 ^ k * (n + 1) := by
  intro k
  induction k with
  | zero => intro n; simp [deg]
  | succ k ih =>
    intro n
    have := ih (2 * n + 1)
    simp only [deg]
    push_cast at this ⊢
    rw [pow_succ]
    linarith

lemma pow_big : ∀ k : ℕ, 2 ≤ k → (2 * k : ℤ) ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]; push_cast
    have : (2 : ℤ) ≤ k := by exact_mod_cast hk
    linarith

end OMA.S_mo_498110

open OMA.S_mo_498110 in
theorem OMA.solution : type_of% @OMA.S_mo_498110.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k n
    refine ⟨deg_eq k n, fun hn hk => ?_⟩
    have h := deg_eq k n
    have hp := pow_big k hk
    have hk' : (2 : ℤ) ≤ k := by exact_mod_cast hk
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    constructor <;> intro hc <;> rw [hc] at h <;>
      nlinarith [mul_le_mul_of_nonneg_right hp (show (0 : ℤ) ≤ n + 1 by linarith),
        mul_nonneg (show (0 : ℤ) ≤ k - 2 by linarith) (show (0 : ℤ) ≤ n - 2 by linarith)]
  · intro L _ _ lam d hL hd hlam
    have key : ∀ k n, d (W lam d k n) = 0 ∧ W lam d k n =
        ((List.range k).map fun i => dgen lam (2 ^ i * (n + 1) - 1)).prod := by
      intro k
      induction k with
      | zero =>
        intro n
        refine ⟨?_, by simp [W]⟩
        have := hL 1 1
        simp only [mul_one, one_mul] at this
        simpa [W] using this
      | succ k ih =>
        intro n
        refine ⟨by simp only [W]; exact hd _, ?_⟩
        obtain ⟨i1, i2⟩ := ih (2 * n + 1)
        simp only [W]
        rw [hL, i1, mul_zero, add_zero, hlam, i2, List.range_succ_eq_map, List.map_cons,
          List.prod_cons, List.map_map]
        congr 2
        · simp
        · refine List.map_congr_left fun i _ => ?_
          simp only [Function.comp]
          congr 1
          rw [Nat.succ_eq_add_one, pow_succ]
          congr 1
          ring
    have w1 : ∀ n, W lam d 1 n = dgen lam n := by
      intro n
      rw [(key 1 n).2]; simp
    refine ⟨key, ?_, ?_, ?_⟩
    · intro m k n hn hk
      obtain ⟨k, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
      rw [(key _ n).2, List.range_succ_eq_map, List.map_cons, List.prod_cons]
      simp [dgen_pow lam m n hn]
    · intro hl n
      refine ⟨⟨fun h => ?_, fun ⟨m, hm⟩ => ?_⟩, ?_⟩
      · by_contra hc
        exact dgen_ne lam hl n hc (by rw [← w1, h])
      · rw [w1, dgen_pow lam m n hm]
      · intro h i
        apply dgen_ne lam hl
        rintro ⟨m, hm⟩
        have hpos : 1 ≤ 2 ^ i * (n + 1) := Nat.mul_pos (by positivity) (by omega)
        rw [Nat.sub_add_cancel hpos] at hm
        obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ hm)
        exact h ⟨t, ht⟩
    · intro h03
      rw [(key 2 2).2]
      have t2 : (3 : L) = 1 := by
        have := two_mul_L (1 : L)
        calc (3 : L) = (1 + 1) + 1 := by norm_num
          _ = 1 := by rw [this, zero_add]
      have t4 : (4 : L) = 0 := by
        have := two_mul_L (1 : L)
        calc (4 : L) = (1 + 1) + (1 + 1) := by norm_num
          _ = 0 := by rw [this, zero_add]
      have a : dgen lam 2 = lam 1 * lam 0 := by
        simp [dgen, Finset.sum_Icc_succ_top]
      have b : dgen lam 5 = lam 3 * lam 1 := by
        simp [dgen, Finset.sum_Icc_succ_top, Nat.choose, t2, t4]
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
        List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
      norm_num
      rw [a, b]
      calc lam 1 * lam 0 * (lam 3 * lam 1) = lam 1 * (lam 0 * lam 3) * lam 1 := by
            simp only [mul_assoc]
        _ = _ := by rw [h03]; simp only [mul_assoc]
  · intro n i hn h
    have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hle : n + 1 ≤ 2 ^ i * (n + 1) := Nat.le_mul_of_pos_left _ hp
    have hn7 : n ≤ 7 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      omega
    have hi : i ≤ 3 := by
      by_contra hc
      have h16 : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ 4 * 2 ≤ 2 ^ i * (n + 1) := Nat.mul_le_mul h16 (by omega)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      omega
    interval_cases i <;> interval_cases n <;> simp at h ⊢
