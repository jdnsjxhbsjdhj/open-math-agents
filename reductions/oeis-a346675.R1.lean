import OMAStatements.S_oeis_a346675

/-!
# Reduction R1 for OEIS A346675

Reduces `OMA.S_oeis_a346675.main` (every term `> 4` in OEIS A346675, the first differences
of A088176, occurs at least twice) to two independent hypotheses:
- `H1`: Dickson's Conjecture (admissible families of affine linear forms with positive
  leading coefficients simultaneously take prime values infinitely often).
- `H2`: Every even gap `d ≥ 6` admits an admissible 5- or 6-tuple
  `F = {0, 2, q₁, s, s + 2, q₁ + d}` and a CRT progression `M * k + c` forcing every
  intermediate integer `x ∈ (2, q₁ + d) \ F` to be composite for `k ≥ 1` (unconditionally
  provable via the Chinese Remainder Theorem).
-/

namespace OMA.R_oeis_a346675_R1
open OMA.S_oeis_a346675

/-- `H1`: Dickson's Conjecture for finite families of affine linear forms. -/
def H1 : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℕ),
    (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ (a i * n + b i)) →
    {n : ℕ | ∀ i, (a i * n + b i).Prime}.Infinite

/-- `H2`: Elementary CRT gap-forcing admissible pattern for every even gap `d ≥ 6`. -/
def H2 : Prop :=
  ∀ d : ℕ, 6 ≤ d → Even d →
    ∃ (M c q₁ s : ℕ),
      0 < M ∧
      6 ≤ q₁ ∧
      (s = q₁ ∨ q₁ + 4 ≤ s) ∧
      s + 2 < q₁ + d ∧
      let F : Finset ℕ := {0, 2, q₁, s, s + 2, q₁ + d}
      (∀ p : ℕ, p.Prime → ∃ k : ℕ, ∀ f ∈ F, ¬ p ∣ (M * k + c + f)) ∧
      (∀ x : ℕ, 2 < x → x < q₁ + d → x ∉ F →
        ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p ∣ (c + x) ∧ p < M + c + x)

section

private abbrev S (k : ℕ) : Prop := 2 ≤ k ∧ P (k - 1) = P (k - 2) + 2

private lemma infinite_prime : {p : ℕ | Nat.Prime p}.Infinite :=
  Set.infinite_of_forall_exists_gt fun n =>
    let ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (n + 1)
    ⟨p, hp, by omega⟩

private lemma P_prime (k : ℕ) : (P k).Prime :=
  Nat.nth_mem_of_infinite infinite_prime k

private lemma P_strictMono : StrictMono P :=
  Nat.nth_strictMono infinite_prime

private lemma P_zero : P 0 = 2 := Nat.nth_prime_zero_eq_two
private lemma P_one : P 1 = 3 := Nat.nth_prime_one_eq_three

private lemma P_count {p : ℕ} (hp : p.Prime) : P (Nat.count Nat.Prime p) = p :=
  Nat.nth_count hp

private lemma prime_mod_two_eq_one {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) : p % 2 = 1 := by
  by_contra hne
  have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
  rcases (Nat.dvd_prime hp).mp h2 with h | h <;> omega

private lemma count_lt_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q) :
    Nat.count Nat.Prime p < Nat.count Nat.Prime q := by
  by_contra hle
  push Not at hle
  have hge := P_strictMono.monotone hle
  rw [P_count hp, P_count hq] at hge
  omega

private lemma next_prime_index {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hno : ∀ r, p < r → r < q → ¬ r.Prime) :
    Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
  have hlt_c := count_lt_of_lt hp hq hlt
  by_contra hne
  have hgt : Nat.count Nat.Prime p + 1 < Nat.count Nat.Prime q := by omega
  set r := P (Nat.count Nat.Prime p + 1)
  have hrp : r.Prime := P_prime _
  have h1 : p < r := by
    rw [← P_count hp]
    exact P_strictMono (Nat.lt_succ_self _)
  have h2 : r < q := by
    rw [← P_count hq]
    exact P_strictMono hgt
  exact hno r h1 h2 hrp

private lemma prev_prime_of_twin {p q : ℕ} (hp : p.Prime) (hp2 : (p + 2).Prime) (hq : q.Prime)
    (hlt : p + 2 < q) (hno : ∀ r, p + 2 < r → r < q → ¬ r.Prime) :
    S (Nat.count Nat.Prime q) := by
  have hp3 : 3 ≤ p := by
    by_contra hlt3
    have h2 : 2 ≤ p := hp.two_le
    have hp_eq : p = 2 := by omega
    subst hp_eq
    exact absurd hp2 (by decide)
  have hno1 : ∀ r, p < r → r < p + 2 → ¬ r.Prime := by
    intro r h1 h2 hr
    have hp_odd : p % 2 = 1 := prime_mod_two_eq_one hp hp3
    have hr_even : 2 ∣ r := ⟨(p + 1) / 2, by omega⟩
    rcases (Nat.dvd_prime hr).mp hr_even with h | h <;> omega
  have hc1 : Nat.count Nat.Prime (p + 2) = Nat.count Nat.Prime p + 1 :=
    next_prime_index hp hp2 (by omega) hno1
  have hc2 : Nat.count Nat.Prime q = Nat.count Nat.Prime (p + 2) + 1 :=
    next_prime_index hp2 hq hlt hno
  refine ⟨by omega, ?_⟩
  have hsub1 : Nat.count Nat.Prime q - 1 = Nat.count Nat.Prime (p + 2) := by omega
  have hsub2 : Nat.count Nat.Prime q - 2 = Nat.count Nat.Prime p := by omega
  rw [hsub1, hsub2, P_count hp2, P_count hp]

private lemma S_infinite_of_H1 (h1 : H1) : {k : ℕ | S k}.Infinite := by
  set a_coef : Fin 2 → ℕ := fun _ => 1
  set b_coef : Fin 2 → ℕ := fun i => if i.val = 0 then 0 else 2
  have htwins : {n : ℕ | ∀ i : Fin 2, (a_coef i * n + b_coef i).Prime}.Infinite := by
    apply h1 2 a_coef b_coef
    · intro i; dsimp [a_coef]; omega
    · intro p hp
      by_cases hp2 : p = 2
      · subst hp2
        refine ⟨1, fun i => ?_⟩
        fin_cases i <;> decide
      · by_cases hp3 : p = 3
        · subst hp3
          refine ⟨2, fun i => ?_⟩
          fin_cases i <;> decide
        · refine ⟨1, fun i => ?_⟩
          fin_cases i
          · dsimp [a_coef, b_coef]; simpa using hp.not_dvd_one
          · dsimp [a_coef, b_coef]
            intro hd
            have := Nat.le_of_dvd (by decide) hd
            have := hp.two_le
            omega
  have hinf_p : {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite := by
    apply htwins.mono
    intro n hn
    have h0 := hn 0
    have h1' := hn 1
    dsimp [a_coef, b_coef] at h0 h1'
    exact ⟨by simpa using h0, by simpa using h1'⟩
  set f : ℕ → ℕ := fun p => Nat.count Nat.Prime (p + 2) + 1
  have hinj : Set.InjOn f {p : ℕ | p.Prime ∧ (p + 2).Prime} := by
    intro p₁ hp₁ p₂ hp₂ hfeq
    have hceq : Nat.count Nat.Prime (p₁ + 2) = Nat.count Nat.Prime (p₂ + 2) := by
      dsimp [f] at hfeq; omega
    have hpeq : p₁ + 2 = p₂ + 2 := by
      rw [← P_count hp₁.2, ← P_count hp₂.2, hceq]
    omega
  apply (hinf_p.image hinj).mono
  rintro k ⟨p, ⟨hp, hp2⟩, rfl⟩
  dsimp [f]
  set q := P (Nat.count Nat.Prime (p + 2) + 1)
  have hqp : q.Prime := P_prime _
  have hq_gt : p + 2 < q := by
    rw [← P_count hp2]
    exact P_strictMono (Nat.lt_succ_self _)
  have hno : ∀ r, p + 2 < r → r < q → ¬ r.Prime := by
    intro r h1 h2 hr
    have hc1 := count_lt_of_lt hp2 hr h1
    have hc2 := count_lt_of_lt hr hqp h2
    have hcq : Nat.count Nat.Prime q = Nat.count Nat.Prime (p + 2) + 1 :=
      Nat.count_nth_of_infinite infinite_prime _
    omega
  have hS := prev_prime_of_twin hp hp2 hqp hq_gt hno
  have hcq : Nat.count Nat.Prime q = Nat.count Nat.Prime (p + 2) + 1 :=
    Nat.count_nth_of_infinite infinite_prime _
  rwa [hcq] at hS

private lemma S_ge_three {k : ℕ} (hk : S k) : 3 ≤ k := by
  by_contra hlt
  have hk2 : k = 2 := by have := hk.1; omega
  subst hk2
  have h := hk.2
  simp [P_zero, P_one] at h

private lemma P_odd_of_ge_one {k : ℕ} (hk : 1 ≤ k) : P k % 2 = 1 := by
  have hge3 : 3 ≤ P k := by
    have := P_strictMono.monotone hk
    rwa [P_one] at this
  exact prime_mod_two_eq_one (P_prime k) hge3

private lemma isTwinFollowed_iff_S {q : ℕ} (hq : q.Prime) :
    S (Nat.count Nat.Prime q) ↔
      ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ p + 2 < q ∧ ∀ r, p + 2 < r → r < q → ¬ r.Prime := by
  constructor
  · intro hS
    set k := Nat.count Nat.Prime q
    have hk2 : 2 ≤ k := hS.1
    refine ⟨P (k - 2), P_prime _, ?_, ?_, ?_⟩
    · rw [← hS.2]; exact P_prime _
    · rw [← hS.2, ← P_count hq]
      exact P_strictMono (by omega)
    · intro r h1 h2 hr
      rw [← hS.2] at h1
      have hc1 : k - 1 < Nat.count Nat.Prime r := by
        have := count_lt_of_lt (P_prime (k - 1)) hr h1
        simpa [P, Nat.count_nth_of_infinite infinite_prime] using this
      have hc2 : Nat.count Nat.Prime r < k := count_lt_of_lt hr hq h2
      omega
  · rintro ⟨p, hp, hp2, hlt, hno⟩
    exact prev_prime_of_twin hp hp2 hq hlt hno

private lemma consec_S_gives_a {q₁ q₂ : ℕ} (hSinf : {k : ℕ | S k}.Infinite)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hS₁ : S (Nat.count Nat.Prime q₁)) (hS₂ : S (Nat.count Nat.Prime q₂))
    (hlt : q₁ < q₂)
    (hnoS : ∀ q, q₁ < q → q < q₂ → q.Prime → ¬ S (Nat.count Nat.Prime q)) :
    ∃ m : ℕ, 1 ≤ m ∧ A088176 m = q₁ ∧ A088176 (m + 1) = q₂ := by
  classical
  set k₁ := Nat.count Nat.Prime q₁
  set k₂ := Nat.count Nat.Prime q₂
  have hklt : k₁ < k₂ := count_lt_of_lt hq₁ hq₂ hlt
  have hno_k : ∀ k, k₁ < k → k < k₂ → ¬ S k := by
    intro k h1 h2 hSk
    have hq_gt : q₁ < P k := by rw [← P_count hq₁]; exact P_strictMono h1
    have hq_lt : P k < q₂ := by rw [← P_count hq₂]; exact P_strictMono h2
    have hck : Nat.count Nat.Prime (P k) = k :=
      Nat.count_nth_of_infinite infinite_prime k
    exact hnoS (P k) hq_gt hq_lt (P_prime k) (by rwa [hck])
  set m₀ := Nat.count S k₁
  have hm₀ : Nat.nth S m₀ = k₁ := Nat.nth_count hS₁
  have hm₁ : Nat.nth S (m₀ + 1) = k₂ := by
    have hcount_eq : Nat.count S k₂ = m₀ + 1 := by
      have hlt_c : Nat.count S k₁ < Nat.count S k₂ := by
        by_contra hle
        push Not at hle
        have hge := (Nat.nth_strictMono hSinf).monotone hle
        rw [Nat.nth_count hS₁, Nat.nth_count hS₂] at hge
        omega
      by_contra hne
      have hgt : m₀ + 1 < Nat.count S k₂ := by omega
      set k := Nat.nth S (m₀ + 1)
      have hSk : S k := Nat.nth_mem_of_infinite hSinf _
      have hk1 : k₁ < k := by
        rw [← hm₀]; exact Nat.nth_strictMono hSinf (Nat.lt_succ_self _)
      have hk2 : k < k₂ := by
        rw [← Nat.nth_count hS₂]; exact Nat.nth_strictMono hSinf hgt
      exact hno_k k hk1 hk2 hSk
    rw [← hcount_eq, Nat.nth_count hS₂]
  refine ⟨m₀ + 1, by omega, ?_, ?_⟩
  · unfold A088176
    simp [hm₀, k₁, P_count hq₁]
  · unfold A088176
    simp [hm₁, k₂, P_count hq₂]

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a346675.main := by
  intro h1 h2 n hn ha
  have hSinf : {k : ℕ | S k}.Infinite := S_infinite_of_H1 h1
  have hSn1 : S (Nat.nth S (n - 1)) := Nat.nth_mem_of_infinite hSinf (n - 1)
  have hSn2 : S (Nat.nth S n) := Nat.nth_mem_of_infinite hSinf n
  have hodd1 : A088176 n % 2 = 1 :=
    P_odd_of_ge_one (le_trans (by decide) (S_ge_three hSn1))
  have hodd2 : A088176 (n + 1) % 2 = 1 :=
    P_odd_of_ge_one (le_trans (by decide) (S_ge_three hSn2))
  have hlt_A : A088176 n < A088176 (n + 1) := by unfold a at ha; omega
  set d : ℕ := A088176 (n + 1) - A088176 n
  have hd_even : Even d := ⟨d / 2, by omega⟩
  have hd6 : 6 ≤ d := by unfold a at ha; omega
  obtain ⟨M, c, q₁, s, hMpos, hq₁6, hs_cases, hs_lt, hadm, hcomp⟩ := h2 d hd6 hd_even
  set F : Finset ℕ := {0, 2, q₁, s, s + 2, q₁ + d}
  set e := F.equivFin
  have hK_inf : {k : ℕ | ∀ i : Fin F.card, (M * k + (c + (e.symm i).val)).Prime}.Infinite := by
    apply h1 F.card (fun _ => M) (fun i => c + (e.symm i).val)
    · intro _; exact hMpos
    · intro p hp
      obtain ⟨k, hk⟩ := hadm p hp
      refine ⟨k, fun i => ?_⟩
      have hmem : (e.symm i).val ∈ F := (e.symm i).property
      have hnd := hk (e.symm i).val hmem
      rwa [add_assoc] at hnd
  have hK_ge1 : {k : ℕ | 1 ≤ k ∧ ∀ f ∈ F, (M * k + c + f).Prime}.Infinite := by
    have hdiff : ({k : ℕ | ∀ i : Fin F.card, (M * k + (c + (e.symm i).val)).Prime} \ {0}).Infinite :=
      hK_inf.sdiff (Set.finite_singleton 0)
    apply hdiff.mono
    rintro k ⟨hk, hk0⟩
    have hk_ne0 : k ≠ 0 := by simpa using hk0
    refine ⟨by omega, fun f hf => ?_⟩
    have hprime := hk (e ⟨f, hf⟩)
    simpa [add_assoc] using hprime
  obtain ⟨k₁, hk₁⟩ := hK_ge1.nonempty
  obtain ⟨k₂, hk₂, hk_ne⟩ := (hK_ge1.sdiff (Set.finite_singleton k₁)).nonempty
  have hk_ne' : k₁ ≠ k₂ := fun h => hk_ne (by simp [h])
  have mk_witness : ∀ k : ℕ, 1 ≤ k → (∀ f ∈ F, (M * k + c + f).Prime) →
      ∃ m : ℕ, 1 ≤ m ∧ A088176 m = M * k + c + q₁ ∧ a m = a n := by
    intro k hk1 hkF
    set t := M * k + c
    have hcomp_t : ∀ x, 2 < x → x < q₁ + d → x ∉ F → ¬ (t + x).Prime := by
      intro x hx1 hx2 hxF hpr
      obtain ⟨p, hpp, hpM, hpcx, hplt⟩ := hcomp x hx1 hx2 hxF
      have hpdvd : p ∣ t + x := by
        have h1' : p ∣ M * k := dvd_mul_of_dvd_left hpM k
        have h2' : t + x = M * k + (c + x) := by dsimp [t]; omega
        rw [h2']
        exact Nat.dvd_add h1' hpcx
      have hplt_t : p < t + x := by
        have : M ≤ M * k := Nat.le_mul_of_pos_right M (by omega)
        dsimp [t]; omega
      rcases (Nat.dvd_prime hpr).mp hpdvd with h | h
      · exact hpp.ne_one h
      · omega
    have hp0 : t.Prime := by simpa [t] using hkF 0 (by simp [F])
    have hp2 : (t + 2).Prime := by simpa [t] using hkF 2 (by simp [F])
    have hpq₁ : (t + q₁).Prime := by simpa [t] using hkF q₁ (by simp [F])
    have hps : (t + s).Prime := by simpa [t] using hkF s (by simp [F])
    have hps2 : (t + (s + 2)).Prime := by simpa [t] using hkF (s + 2) (by simp [F])
    have hpq₂ : (t + (q₁ + d)).Prime := by simpa [t] using hkF (q₁ + d) (by simp [F])
    have hS₁ : S (Nat.count Nat.Prime (t + q₁)) := by
      rw [isTwinFollowed_iff_S hpq₁]
      refine ⟨t, hp0, hp2, by omega, fun r h1 h2 => ?_⟩
      set x := r - t
      have hrx : r = t + x := by omega
      rw [hrx]
      apply hcomp_t x (by omega) (by omega)
      simp only [F, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hS₂ : S (Nat.count Nat.Prime (t + (q₁ + d))) := by
      rw [isTwinFollowed_iff_S hpq₂]
      refine ⟨t + s, hps, by simpa [add_assoc] using hps2, by omega, fun r h1 h2 => ?_⟩
      set x := r - t
      have hrx : r = t + x := by omega
      rw [hrx]
      apply hcomp_t x (by omega) (by omega)
      simp only [F, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hnoS : ∀ q, t + q₁ < q → q < t + (q₁ + d) → q.Prime → ¬ S (Nat.count Nat.Prime q) := by
      intro q h1 h2 hqp hSq
      set x := q - t
      have hqx : q = t + x := by omega
      have hxF : x ∈ F := by
        by_contra hxnot
        exact hcomp_t x (by omega) (by omega) hxnot (by rwa [← hqx])
      rw [isTwinFollowed_iff_S hqp] at hSq
      obtain ⟨p, hpp, hpp2, hplt, hno_r⟩ := hSq
      have hx_cases : x = s ∨ x = s + 2 := by
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hxF
        omega
      rcases hx_cases with hxs | hxs
      · have hp2_ge : t + q₁ ≤ p + 2 := by
          by_contra hlt_p2
          exact hno_r (t + q₁) (by omega) (by omega) hpq₁
        have hp2_eq : p + 2 = t + q₁ := by
          by_contra hne_p2
          set y := (p + 2) - t
          have hy : p + 2 = t + y := by omega
          exact hcomp_t y (by omega) (by omega)
            (by simp only [F, Finset.mem_insert, Finset.mem_singleton]; omega)
            (by rwa [← hy])
        have hp_comp : ¬ p.Prime := by
          have hp_eq : p = t + (q₁ - 2) := by omega
          rw [hp_eq]
          exact hcomp_t (q₁ - 2) (by omega) (by omega)
            (by simp only [F, Finset.mem_insert, Finset.mem_singleton]; omega)
        exact hp_comp hpp
      · have hp2_ge : t + s ≤ p + 2 := by
          by_contra hlt_p2
          exact hno_r (t + s) (by omega) (by omega) hps
        have hp2_eq : p + 2 = t + s := by
          by_contra hne_p2
          have hp2_val : p + 2 = t + (s + 1) := by omega
          have : ¬ (t + (s + 1)).Prime :=
            hcomp_t (s + 1) (by omega) (by omega)
              (by simp only [F, Finset.mem_insert, Finset.mem_singleton]; omega)
          exact this (by rwa [← hp2_val])
        have hp_comp : ¬ p.Prime := by
          have hp_eq : p = t + (s - 2) := by omega
          rw [hp_eq]
          exact hcomp_t (s - 2) (by omega) (by omega)
            (by simp only [F, Finset.mem_insert, Finset.mem_singleton]; omega)
        exact hp_comp hpp
    obtain ⟨m, hm1, hmA1, hmA2⟩ :=
      consec_S_gives_a hSinf hpq₁ hpq₂ hS₁ hS₂ (by omega) hnoS
    refine ⟨m, hm1, hmA1, ?_⟩
    unfold a
    rw [hmA1, hmA2]
    omega
  obtain ⟨m₁, hm₁1, hm₁A, hm₁a⟩ := mk_witness k₁ hk₁.1 hk₁.2
  obtain ⟨m₂, hm₂1, hm₂A, hm₂a⟩ := mk_witness k₂ hk₂.1 hk₂.2
  have hm_ne : m₁ ≠ m₂ := by
    intro heq
    rw [heq] at hm₁A
    have : M * k₁ = M * k₂ := by omega
    exact hk_ne' (Nat.eq_of_mul_eq_mul_left hMpos this)
  by_cases h1n : m₁ = n
  · exact ⟨m₂, hm₂1, by omega, hm₂a⟩
  · exact ⟨m₁, hm₁1, h1n, hm₁a⟩

end OMA.R_oeis_a346675_R1
