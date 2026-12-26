import OMAReductions.R_oeis_a237595_R1_H1_R1

-- Step oeis-a237595.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a237595.R1.H1.R1
-- Credit: @chrisneeley

private def trialDiv : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, n, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else trialDiv fuel n (d + 1)

private def fastPrime (n : ℕ) : Bool :=
  if n < 2 then false else trialDiv n n 2

private lemma trialDiv_eq_true_iff (fuel n d : ℕ) (hd : 2 ≤ d) (hfuel : n < d + fuel) :
    trialDiv fuel n d = true ↔ ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    constructor
    · intro _ k hk1 hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      have : d ≤ d * d := Nat.le_mul_self d
      omega
    · intro _; rfl
  | succ fuel ih =>
    simp only [trialDiv]
    split_ifs with h1 h2
    · constructor
      · intro _ k hk1 hk2
        have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
        omega
      · intro _; rfl
    · constructor
      · intro h; simp at h
      · intro h
        have hmod : n % d = 0 := by simpa using h2
        exact False.elim (h d le_rfl (Nat.le_of_not_gt h1) (Nat.dvd_of_mod_eq_zero hmod))
    · rw [ih (d + 1) (by omega) (by omega)]
      constructor
      · intro h k hk1 hk2
        rcases eq_or_lt_of_le hk1 with rfl | hlt
        · intro hdvd
          have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
          simp [hmod] at h2
        · exact h k (by omega) hk2
      · intro h k hk1 hk2
        exact h k (by omega) hk2

private lemma fastPrime_iff (n : ℕ) : fastPrime n = true ↔ n.Prime := by
  unfold fastPrime
  split_ifs with h
  · constructor
    · intro hf; simp at hf
    · intro hp; exact False.elim (by have := hp.two_le; omega)
  · rw [trialDiv_eq_true_iff n n 2 (by omega) (by omega)]
    rw [Nat.prime_def_lt]
    constructor
    · intro hall
      refine ⟨by omega, fun m hmlt hm => ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hm0 | hm1
      · have : m = 0 := by omega
        subst this; simp at hm; omega
      · obtain ⟨q, hq⟩ := hm
        have hq2 : 2 ≤ q := by nlinarith
        rcases le_or_gt (m * m) n with hmm | hmm
        · exact hall m (by omega) hmm ⟨q, hq⟩
        · have hqq : q * q ≤ n := by nlinarith
          exact hall q hq2 hqq ⟨m, by rw [Nat.mul_comm]; exact hq⟩
    · intro ⟨_, hdiv⟩ k hk1 hk2 hkdvd
      have hklt : k < n := by nlinarith
      have := hdiv k hklt hkdvd
      omega

private def fastPiAux : ℕ → ℕ → ℕ
  | 0, acc => acc
  | m + 1, acc => fastPiAux m (acc + if fastPrime m then 1 else 0)

private lemma fastPiAux_add (m acc : ℕ) :
    fastPiAux m acc = acc + Nat.primeCounting' m := by
  induction m generalizing acc with
  | zero => simp [fastPiAux, Nat.primeCounting']
  | succ m ih =>
    simp only [fastPiAux, ih]
    rw [Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting']
    have hiff : (fastPrime m = true) ↔ m.Prime := fastPrime_iff m
    by_cases hp : m.Prime
    · have ht : fastPrime m = true := hiff.mpr hp
      simp only [ht, ↓reduceIte, hp]
      omega
    · have hf : fastPrime m = false := by
        cases h : fastPrime m
        · rfl
        · exact False.elim (hp (hiff.mp h))
      simp only [hf, Bool.false_eq_true, ↓reduceIte, hp]
      omega

private lemma fastPi_eq (n : ℕ) : fastPiAux (n + 1) 0 = Nat.primeCounting n := by
  simpa [Nat.primeCounting] using fastPiAux_add (n + 1) 0

private def witnessK : Array ℕ :=
  #[0, 6, 0, 5, 2, 5, 0, 6, 0, 5, 2, 7, 0, 6, 0, 5, 2, 5, 0, 21, 3, 6, 2, 5, 0, 6, 0, 5, 3, 5, 2, 6, 0, 5, 2, 13, 0, 6, 0, 5, 2, 7, 0, 6, 3, 5, 2, 5, 0, 10, 3, 6, 2, 5, 0, 6, 0, 5, 3, 5, 2, 17, 0, 6, 2, 5, 0, 6, 0, 5, 3, 10, 2, 6, 0, 5, 2, 7, 0, 10, 3, 6, 2, 5, 0, 6, 4, 5, 3, 5, 2, 6, 0, 5, 2, 5, 0, 6, 0, 5, 2, 10, 0, 21, 0, 13, 2, 7, 0, 10, 9, 6, 9, 5, 8, 6, 4, 5, 3, 7, 2, 6, 0, 5, 2, 5, 0, 10, 3, 7, 2, 7, 0, 6, 0, 5, 9, 5, 4, 21, 3, 6, 2, 5, 0, 17, 0, 6, 3, 5, 2, 6, 0, 5, 3, 13, 2, 6, 0, 5, 2, 7, 0, 6, 3, 5, 2, 5, 0, 10, 3, 7, 2, 7, 0, 6, 0, 5, 14, 5, 4, 6, 3, 5, 2, 5, 0, 21, 0, 13, 2, 7, 0, 10, 0, 6, 9, 5, 11, 10, 4, 24, 3, 7, 2, 17, 0, 6, 14, 5, 8, 6, 4, 5, 3, 5, 2, 6, 0, 5, 2, 7, 0, 6, 0, 5, 2, 5, 0, 47, 3, 7, 2, 10, 0, 6, 0, 5, 12, 10, 4, 6, 3, 5, 2, 17, 0, 6, 3, 5, 2, 7, 0, 6, 3, 5, 2, 5, 0, 21, 3, 6, 2, 5, 0, 6, 0, 5, 3, 5, 2, 17, 0, 7, 2, 23, 0, 6, 0, 5, 9, 10, 4, 10, 3, 23, 2, 7, 0, 21, 8, 6, 12, 5, 8, 6, 4, 5, 3, 5]

private def piLookup (k : ℕ) : ℕ :=
  match k with
  | 2 => 2
  | 3 => 4
  | 4 => 6
  | 5 => 9
  | 6 => 11
  | 7 => 15
  | 8 => 18
  | 9 => 22
  | 10 => 25
  | 11 => 30
  | 12 => 34
  | 13 => 39
  | 14 => 44
  | 17 => 61
  | 21 => 85
  | 23 => 99
  | 24 => 105
  | 47 => 329
  | _ => 0

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
private lemma piLookup_ok : ∀ k ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 21, 23, 24, 47], fastPiAux (k ^ 2 + 1) 0 = piLookup k := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private lemma checkAll :
    (List.range 300).all (fun i =>
      let n := i + 5
      if fastPrime n then true
      else
        let k := witnessK.getD i 0
        decide (2 ≤ k ∧ k ≤ n ∧ k ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 21, 23, 24, 47]) && fastPrime (n + piLookup k)) = true := by
  decide

theorem OMA.solution : OMA.R_oeis_a237595_R1_H1_R1.H1 := by
  intro n hn1 hn2 hnp
  have hi : n - 5 ∈ List.range 300 := by
    rw [List.mem_range]; omega
  have hcheck := List.all_eq_true.mp checkAll (n - 5) hi
  have hne : n - 5 + 5 = n := by omega
  simp only [hne] at hcheck
  have hfp : fastPrime n = false := by
    cases h : fastPrime n
    · rfl
    · exact False.elim (hnp ((fastPrime_iff n).mp h))
  simp only [hfp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨hk1, hk2, hkmem⟩, hprime⟩
  refine ⟨witnessK.getD (n - 5) 0, hk1, hk2, ?_⟩
  have hpi : Nat.primeCounting (witnessK.getD (n - 5) 0 ^ 2) = piLookup (witnessK.getD (n - 5) 0) := by
    rw [← fastPi_eq]
    exact piLookup_ok _ hkmem
  rw [hpi]
  exact (fastPrime_iff _).mp hprime
