import OMAStatements.S_oeis_a377110_primes

namespace OMA.S_oeis_a377110_primes_proof

open OMA.S_oeis_a377110_primes

private lemma a_step (n : ℕ) :
    a (n + 4) = 8 * a (n + 3) - 14 * a (n + 2) - 8 * a (n + 1) + 23 * a n :=
  rfl

private def aMod (p : ℕ) : ℕ → ZMod p
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => 23
  | n + 4 => 8 * aMod p (n + 3) - 14 * aMod p (n + 2) - 8 * aMod p (n + 1) + 23 * aMod p n

private lemma aMod_eq_cast (p : ℕ) (n : ℕ) : (a n : ZMod p) = aMod p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [a, aMod]
    | 1 => simp [a, aMod]
    | 2 => simp [a, aMod]
    | 3 => simp [a, aMod]
    | m + 4 =>
      rw [a_step, aMod]
      push_cast
      rw [ih (m + 3) (by omega), ih (m + 2) (by omega),
          ih (m + 1) (by omega), ih m (by omega)]

private lemma dvd_a_iff (p : ℕ) (n : ℕ) : (p : ℤ) ∣ a n ↔ aMod p n = 0 := by
  rw [← aMod_eq_cast, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma aMod23_step (n : ℕ) :
    aMod 23 (n + 4) = 8 * aMod 23 (n + 3) - 14 * aMod 23 (n + 2) - 8 * aMod 23 (n + 1) := by
  have h23 : (23 : ZMod 23) = 0 := by decide
  rw [aMod, h23, zero_mul, add_zero]

private def step23 (s : ZMod 23 × ZMod 23 × ZMod 23) : ZMod 23 × ZMod 23 × ZMod 23 :=
  (s.2.1, s.2.2, 8 * s.2.2 - 14 * s.2.1 - 8 * s.1)

private def tup23 : ℕ → ZMod 23 × ZMod 23 × ZMod 23
  | 0 => (1, 4, 0)
  | n + 1 => step23 (tup23 n)

private lemma tup23_eq (n : ℕ) :
    tup23 n = (aMod 23 (n + 1), aMod 23 (n + 2), aMod 23 (n + 3)) := by
  induction n with
  | zero =>
    simp only [tup23, aMod]
    decide
  | succ n ih =>
    rw [tup23, ih, step23]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    have h4 : aMod 23 (n + 1 + 3) = aMod 23 (n + 4) := by congr 1
    rw [h4, aMod23_step]

private lemma tup23_add_22 (m : ℕ) : tup23 (m + 22) = tup23 m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h1 : m + 1 + 22 = (m + 22) + 1 := by omega
    rw [h1, tup23, ih, ← tup23]

private lemma aMod23_add_22 {n : ℕ} (hn : 1 ≤ n) : aMod 23 (n + 22) = aMod 23 n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := congrArg Prod.fst (tup23_eq (m + 22))
  have h2 := congrArg Prod.fst (tup23_eq m)
  rw [tup23_add_22 m] at h1
  have h3 : m + 22 + 1 = m + 1 + 22 := by omega
  rw [h3] at h1
  exact h1.symm.trans h2

private lemma aMod23_add_mul_22 {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    aMod 23 (n + 22 * q) = aMod 23 n := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : n + 22 * (q + 1) = (n + 22 * q) + 22 := by omega
    rw [h1, aMod23_add_22 (by omega), ih]

private lemma tup23_small_zero :
    ∀ r : Fin 22, (tup23 r.1).1 = 0 ↔ r.1 = 2 := by
  decide

private lemma aMod23_small_zero :
    ∀ r : Fin 22, aMod 23 (r.1 + 1) = 0 ↔ r.1 = 2 := by
  intro r
  have h : (tup23 r.1).1 = aMod 23 (r.1 + 1) := congrArg Prod.fst (tup23_eq r.1)
  rw [← h]
  exact tup23_small_zero r

private def k23 : ℕ → ℕ
  | 0 => 0
  | j + 1 => 3 + 22 * j

private lemma solve_23 :
    Set.Infinite {n : ℕ | (23 : ℤ) ∣ a n} ∧
    ∃ k : ℕ → ℕ,
      StrictMono k ∧
      (∀ n : ℕ, (23 : ℤ) ∣ a n ↔ ∃ j : ℕ, k j = n) ∧
      ∃ N d : ℕ, 0 < d ∧ ∀ j : ℕ, N ≤ j → gap k (j + d) = gap k j := by
  have hk_mono : StrictMono k23 := by
    intro i j hij
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j => simp [k23]
    | succ i =>
      cases j with
      | zero => omega
      | succ j => simp [k23]; omega
  have hk_iff : ∀ n : ℕ, (23 : ℤ) ∣ a n ↔ ∃ j : ℕ, k23 j = n := by
    intro n
    change ((23 : ℕ) : ℤ) ∣ a n ↔ _
    rw [dvd_a_iff]
    cases n with
    | zero =>
      constructor
      · intro _; exact ⟨0, rfl⟩
      · intro _; rfl
    | succ m =>
      have hdiv : m + 1 = (m % 22 + 1) + 22 * (m / 22) := by
        have := Nat.div_add_mod m 22
        omega
      rw [hdiv, aMod23_add_mul_22 (by omega)]
      have hmod : m % 22 < 22 := Nat.mod_lt m (by omega)
      rw [aMod23_small_zero ⟨m % 22, hmod⟩]
      dsimp only
      constructor
      · intro hr
        refine ⟨m / 22 + 1, ?_⟩
        simp only [k23]
        omega
      · rintro ⟨j, hj⟩
        cases j with
        | zero =>
          simp only [k23] at hj
          omega
        | succ q =>
          simp only [k23] at hj
          omega
  have hinf : Set.Infinite {n : ℕ | (23 : ℤ) ∣ a n} := by
    refine Set.infinite_of_injective_forall_mem hk_mono.injective fun j => ?_
    exact (hk_iff (k23 j)).mpr ⟨j, rfl⟩
  refine ⟨hinf, k23, hk_mono, hk_iff, 1, 1, Nat.zero_lt_one, ?_⟩
  intro j hj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp only [gap, k23]
  omega

private def state (p : ℕ) (n : ℕ) : ZMod p × ZMod p × ZMod p × ZMod p :=
  (aMod p n, aMod p (n + 1), aMod p (n + 2), aMod p (n + 3))

private lemma state_succ_eq {p : ℕ} {m n : ℕ} (h : state p m = state p n) :
    state p (m + 1) = state p (n + 1) := by
  simp only [state, Prod.mk.injEq] at h ⊢
  rcases h with ⟨h0, h1, h2, h3⟩
  refine ⟨h1, h2, h3, ?_⟩
  change aMod p (m + 4) = aMod p (n + 4)
  rw [aMod, aMod, h0, h1, h2, h3]

private lemma state_pred_eq {p : ℕ} (hp : Nat.Prime p) (hp23 : p ≠ 23) {m n : ℕ}
    (h : state p (m + 1) = state p (n + 1)) : state p m = state p n := by
  haveI : Fact p.Prime := ⟨hp⟩
  simp only [state, Prod.mk.injEq] at h ⊢
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, h1, h2, h3⟩
  have h4' : aMod p (m + 4) = aMod p (n + 4) := h4
  rw [aMod, aMod, h1, h2, h3] at h4'
  have hmul : (23 : ZMod p) * aMod p m = (23 : ZMod p) * aMod p n := by
    have hdiff := congrArg (fun x => x - (8 * aMod p (n + 3) - 14 * aMod p (n + 2) - 8 * aMod p (n + 1))) h4'
    simpa [add_sub_cancel_left] using hdiff
  have h23ne : (23 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 23 := (ZMod.natCast_eq_zero_iff 23 p).mp h0
    have h23p : Nat.Prime 23 := by decide
    rcases h23p.eq_one_or_self_of_dvd p hdvd with h1' | h23'
    · exact hp.ne_one h1'
    · exact hp23 h23'
  exact mul_left_cancel₀ h23ne hmul

private lemma state_periodic {p : ℕ} (hp : Nat.Prime p) (hp23 : p ≠ 23) :
    ∃ T : ℕ, 0 < T ∧ ∀ n : ℕ, aMod p (n + T) = aMod p n := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (state p)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hEq.symm (by omega)
  let T := j - i
  have hTpos : 0 < T := by omega
  have hEq' : state p i = state p (i + T) := by
    have : i + T = j := by omega
    rw [this]
    exact hEq
  have h0_aux : ∀ m : ℕ, state p m = state p (m + T) → state p 0 = state p T := by
    intro m hm
    induction m with
    | zero => simpa using hm
    | succ m ih =>
      apply ih
      have : m + 1 + T = (m + T) + 1 := by omega
      rw [this] at hm
      exact state_pred_eq hp hp23 hm
  have h0 : state p 0 = state p T := h0_aux i hEq'
  have hall : ∀ n : ℕ, state p (n + T) = state p n := by
    intro n
    induction n with
    | zero => simpa using h0.symm
    | succ n ih =>
      have : n + 1 + T = (n + T) + 1 := by omega
      rw [this]
      exact state_succ_eq ih
  refine ⟨T, hTpos, fun n => ?_⟩
  exact congrArg Prod.fst (hall n)

private lemma aMod_add_mul {p T : ℕ} (hper : ∀ n : ℕ, aMod p (n + T) = aMod p n)
    (n q : ℕ) : aMod p (n + q * T) = aMod p n := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : n + (q + 1) * T = (n + q * T) + T := by ring
    rw [h1, hper, ih]

private lemma solve_of_periodic {p T : ℕ} (hT : 0 < T)
    (hper : ∀ n : ℕ, aMod p (n + T) = aMod p n) :
    Set.Infinite {n : ℕ | (p : ℤ) ∣ a n} ∧
    ∃ k : ℕ → ℕ,
      StrictMono k ∧
      (∀ n : ℕ, (p : ℤ) ∣ a n ↔ ∃ j : ℕ, k j = n) ∧
      ∃ N d : ℕ, 0 < d ∧ ∀ j : ℕ, N ≤ j → gap k (j + d) = gap k j := by
  classical
  let S : Finset ℕ := (Finset.range T).filter (fun r => aMod p r = 0)
  let L : List ℕ := S.sort (· ≤ ·)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hT, rfl⟩
  have h0L : 0 ∈ L := (Finset.mem_sort (· ≤ ·)).mpr h0S
  have hd : 0 < L.length := List.length_pos_of_mem h0L
  let d := L.length
  let k : ℕ → ℕ := fun j => (j / d) * T + L[j % d]'(Nat.mod_lt j hd)
  have hL_lt_T : ∀ (i : ℕ) (hi : i < d), L[i]'hi < T := by
    intro i hi
    have hmem : L[i]'hi ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    exact Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  have hL_zero : ∀ (i : ℕ) (hi : i < d), aMod p (L[i]'hi) = 0 := by
    intro i hi
    have hmem : L[i]'hi ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    exact (Finset.mem_filter.mp hmem).2
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hk_mono : StrictMono k := by
    intro j₁ j₂ hlt
    dsimp only [k]
    have hq : j₁ / d ≤ j₂ / d := Nat.div_le_div_right (le_of_lt hlt)
    rcases eq_or_lt_of_le hq with hqeq | hqlt
    · have hrlt : j₁ % d < j₂ % d := by
        have h1 := Nat.div_add_mod j₁ d
        have h2 := Nat.div_add_mod j₂ d
        rw [hqeq] at h1
        omega
      have hLle : L[j₁ % d]'(Nat.mod_lt j₁ hd) ≤ L[j₂ % d]'(Nat.mod_lt j₂ hd) :=
        List.pairwise_iff_getElem.mp hL_sorted _ _ (Nat.mod_lt j₁ hd) (Nat.mod_lt j₂ hd) hrlt
      have hLne : L[j₁ % d]'(Nat.mod_lt j₁ hd) ≠ L[j₂ % d]'(Nat.mod_lt j₂ hd) := by
        intro heq
        have := (List.Nodup.getElem_inj_iff hL_nodup).mp heq
        omega
      rw [hqeq]
      omega
    · have h1 : L[j₁ % d]'(Nat.mod_lt j₁ hd) < T := hL_lt_T _ _
      have h2 : (j₁ / d + 1) * T ≤ (j₂ / d) * T := Nat.mul_le_mul_right T hqlt
      nlinarith
  have hk_iff : ∀ n : ℕ, (p : ℤ) ∣ a n ↔ ∃ j : ℕ, k j = n := by
    intro n
    rw [dvd_a_iff]
    constructor
    · intro hn
      have hrm : n % T < T := Nat.mod_lt n hT
      have hdiv : n = n % T + (n / T) * T := by
        have := Nat.div_add_mod n T
        linarith
      have hmod0 : aMod p (n % T) = 0 := by
        have := aMod_add_mul hper (n % T) (n / T)
        rw [← hdiv, hn] at this
        exact this.symm
      have hmemS : n % T ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrm, hmod0⟩
      have hmemL : n % T ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hmemS
      rcases List.getElem_of_mem hmemL with ⟨r, hr, hrEq⟩
      refine ⟨(n / T) * d + r, ?_⟩
      dsimp only [k]
      have hdiv_d : ((n / T) * d + r) / d = n / T := by
        rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hr, add_zero]
      have hmod_d : ((n / T) * d + r) % d = r := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      simp only [hdiv_d, hmod_d, hrEq]
      linarith
    · rintro ⟨j, rfl⟩
      dsimp only [k]
      rw [add_comm, aMod_add_mul hper]
      exact hL_zero _ _
  have hinf : Set.Infinite {n : ℕ | (p : ℤ) ∣ a n} := by
    refine Set.infinite_of_injective_forall_mem hk_mono.injective fun j => ?_
    exact (hk_iff (k j)).mpr ⟨j, rfl⟩
  have hk_shift : ∀ j : ℕ, k (j + d) = k j + T := by
    intro j
    dsimp only [k]
    have hdiv_d : (j + d) / d = j / d + 1 := Nat.add_div_right j hd
    have hmod_d : (j + d) % d = j % d := Nat.add_mod_right j d
    simp only [hdiv_d, hmod_d]
    ring
  refine ⟨hinf, k, hk_mono, hk_iff, 0, d, hd, fun j _ => ?_⟩
  simp only [gap]
  have h1 : j + d + 1 = (j + 1) + d := by omega
  rw [h1, hk_shift (j + 1), hk_shift j]
  omega

private lemma main_proof :
    ∀ p : ℕ, Nat.Prime p →
      Set.Infinite {n : ℕ | (p : ℤ) ∣ a n} ∧
      ∃ k : ℕ → ℕ,
        StrictMono k ∧
        (∀ n : ℕ, (p : ℤ) ∣ a n ↔ ∃ j : ℕ, k j = n) ∧
        ∃ N d : ℕ, 0 < d ∧ ∀ j : ℕ, N ≤ j → gap k (j + d) = gap k j := by
  intro p hp
  by_cases hp23 : p = 23
  · subst hp23
    exact solve_23
  · rcases state_periodic hp hp23 with ⟨T, hT, hper⟩
    exact solve_of_periodic hT hper

end OMA.S_oeis_a377110_primes_proof

theorem OMA.solution : type_of% @OMA.S_oeis_a377110_primes.main :=
  OMA.S_oeis_a377110_primes_proof.main_proof
