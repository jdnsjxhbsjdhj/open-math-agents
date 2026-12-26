import OMAReductions.R_oeis_a329453_R1

-- Credit: @ArcaneSgtPepper
open OMA.S_oeis_a329453

namespace TwoPrimeSums

-- Only pairs three apart will have prime sum. The six residues allow
-- Dirichlet's theorem at that distance and force small divisors otherwise.
def stripe (n : ℕ) : ℕ :=
  match n % 6 with
  | 0 => 12
  | 1 => 21
  | 2 => 4
  | 3 => 17
  | 4 => 8
  | _ => 13

lemma shift (n d : ℕ) : stripe (n % 6 + d) = stripe (n + d) := by
  unfold stripe
  rw [Nat.mod_add_mod]

lemma allowed (n : ℕ) : (stripe n + stripe (n+3)).Coprime 30 := by
  have small : ∀ i < 6, (stripe i + stripe (i+3)).Coprime 30 := by decide +kernel
  have h := small (n % 6) (by omega)
  rw [shift] at h
  simpa [stripe] using h

lemma forbidden (n d : ℕ) (hp : 0 < d) (hl : d < 5) (hne : d ≠ 3) :
    ¬ (stripe n + stripe (n+d)).Coprime 30 := by
  have small : ∀ i < 6, ∀ j < 5, 0 < j → j ≠ 3 →
      ¬ (stripe i + stripe (i+j)).Coprime 30 := by decide +kernel
  have h := small (n % 6) (by omega) d hl hp hne
  rw [shift] at h
  simpa [stripe] using h

noncomputable def f : ℕ → ℕ
  | 0 => 42
  | 1 => 51
  | 2 => 64
  | n + 3 => sInf {v | f (n+2) < v ∧ v ≡ stripe (n+3) [MOD 30] ∧ (f n + v).Prime}

lemma next_term (n : ℕ) (h : f n ≡ stripe n [MOD 30]) :
    f (n+2) < f (n+3) ∧ f (n+3) ≡ stripe (n+3) [MOD 30] ∧ (f n + f (n+3)).Prime := by
  rw [f]
  apply Nat.sInf_mem (s := {v | f (n+2) < v ∧ v ≡ stripe (n+3) [MOD 30] ∧ (f n + v).Prime})
  obtain ⟨p, hp, prime, he⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (f n + f (n+2)) (by decide) (allowed n)
  refine ⟨p - f n, by omega, ?_, ?_⟩
  · apply h.add_left_cancel
    rwa [Nat.add_sub_of_le (show f n ≤ p by omega)]
  · rwa [Nat.add_sub_of_le (show f n ≤ p by omega)]

lemma residues (n : ℕ) : f n ≡ stripe n [MOD 30] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => decide
    | m + 3 => exact (next_term m (ih m (by omega))).2.1

lemma increasing : StrictMono f := by
  apply strictMono_nat_of_lt_succ
  intro n
  match n with
  | 0 | 1 => decide
  | m + 2 => exact (next_term m (residues m)).1

lemma pattern (n d : ℕ) (hd : 0 < d) (hl : d < 5) :
    (f n + f (n+d)).Prime ↔ d = 3 := by
  constructor
  · intro hp
    by_contra h
    apply forbidden n d hd hl h
    have high : 30 < f n := lt_of_lt_of_le (by decide : 30 < f 0) (increasing.monotone (Nat.zero_le n))
    have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 30) (by omega))
    rw [Nat.coprime_iff_gcd_eq_one, ← ((residues n).add (residues (n+d))).gcd_eq]
    exact cop
  · rintro rfl
    exact (next_term n (residues n)).2.2

lemma good : Good f := by
  refine ⟨increasing.injective, fun n => ?_⟩
  have pairs : ∀ p : Fin 5 × Fin 5, p.1 < p.2 ∧ (f (n+p.1) + f (n+p.2)).Prime ↔
      p.1.val + 3 = p.2.val := by
    rintro ⟨i,j⟩
    change i < j ∧ (f (n+i) + f (n+j)).Prime ↔ i.val + 3 = j.val
    by_cases hij : i < j
    · have h := pattern (n+i) (j.val-i.val) (by omega) (by omega)
      rw [show n+i.val+(j.val-i.val) = n+j.val by omega] at h
      rw [h]
      omega
    · omega
  unfold primePairs
  simp_rw [pairs]
  decide +kernel

end TwoPrimeSums

lemma TwoPrimeSums.len (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => rfl
  | succ k h => simp [terms, h]

-- A least natural in a nonempty set of extendable choices is itself
-- extendable. No prime-pair conjecture is needed for arbitrary prefixes.
theorem OMA.solution : OMA.R_oeis_a329453_R1.H1 := by
  intro k
  induction k with
  | zero => exact ⟨_, TwoPrimeSums.f, TwoPrimeSums.good, fun i hi => by omega, rfl⟩
  | succ k ih =>
    obtain ⟨g, hg, agree, hgk⟩ := Nat.sInf_mem ih
    refine ⟨g (k+1), g, hg, ?_, rfl⟩
    intro i hi
    rw [terms]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [List.getD_append _ _ _ _ (by rwa [TwoPrimeSums.len]), agree i h]
    · rw [List.getD_append_right _ _ _ _ (by rw [TwoPrimeSums.len]), TwoPrimeSums.len,
        Nat.sub_self]
      exact hgk
