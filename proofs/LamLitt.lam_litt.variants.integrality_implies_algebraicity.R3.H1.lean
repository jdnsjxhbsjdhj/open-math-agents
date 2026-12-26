import OMAReductions.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R3

/-!
# Clearing factorial denominators with finite prime support

Credit: @PythonProgrammer77 (Codex, GPT-6)

Each coefficient denominator divides a power of the product of the
generator denominators. Its valuation at any supported prime is bounded
by that in n!, hence by n. A single dilation works for the entire family.
-/

namespace LamLittDilation

lemma den_iff (x : ℚ) (m : ℕ) (hm : m ≠ 0) :
    (∃ z : ℤ, (m : ℚ) * x = z) ↔ x.den ∣ m := by
  constructor
  · rintro ⟨z,hz⟩
    have e : x = Rat.divInt z (m : ℤ) := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (by exact_mod_cast hm), mul_comm]
      exact hz
    rw [e]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  · rintro ⟨k,rfl⟩
    refine ⟨(k : ℤ) * x.num, ?_⟩
    rw [Nat.cast_mul, mul_comm, ← mul_assoc, Rat.mul_den_eq_num]
    push_cast
    ring

lemma denominators {A : Subalgebra ℤ ℚ} (hA : A.FG) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ x ∈ A, ∃ k : ℕ, x.den ∣ d ^ k := by
  classical
  obtain ⟨s,rfl⟩ := hA
  let d := ∏ q ∈ s, q.den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => Rat.den_ne_zero q)
  refine ⟨d,hd,fun x hx => ?_⟩
  suffices ∃ k : ℕ, ∃ z : ℤ, (d : ℚ) ^ k * x = z by
    obtain ⟨k,z,hz⟩ := this
    exact ⟨k,(den_iff x _ (pow_ne_zero k hd)).mp ⟨z, by rwa [Nat.cast_pow]⟩⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨z,hz⟩ := (den_iff x d hd).mpr (Finset.dvd_prod_of_mem Rat.den hx)
    exact ⟨1,z, by rwa [pow_one]⟩
  | algebraMap z => exact ⟨0,z,by simp⟩
  | add x y _ _ h₁ h₂ =>
    obtain ⟨a,k,hk⟩ := h₁
    obtain ⟨b,l,hl⟩ := h₂
    refine ⟨a+b,(d : ℤ)^b*k+(d : ℤ)^a*l,?_⟩
    push_cast
    rw [pow_add, ← hk, ← hl]
    ring
  | mul x y _ _ h₁ h₂ =>
    obtain ⟨a,k,hk⟩ := h₁
    obtain ⟨b,l,hl⟩ := h₂
    refine ⟨a+b,k*l,?_⟩
    rw [Int.cast_mul,pow_add, ← hk, ← hl]
    ring

lemma dvdpow {m d k n : ℕ} (hm : m ≠ 0) (hd : d ≠ 0) (hs : m ∣ d^k)
    (hf : m ∣ n.factorial) : m ∣ d^n := by
  apply (Nat.factorization_le_iff_dvd hm (pow_ne_zero _ hd)).mp
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : m.factorization p = 0
  · rw [hp]; exact Nat.zero_le _
  have h := mt (Nat.factorization_eq_zero_iff m p).mpr hp
  push Not at h
  have hpd := h.1.dvd_of_dvd_pow (dvd_trans h.2.1 hs)
  calc
    m.factorization p ≤ n.factorial.factorization p :=
      (Nat.factorization_le_iff_dvd hm (Nat.factorial_ne_zero n)).mpr hf p
    _ ≤ n / (p - 1) := Nat.factorization_factorial_le_div_pred h.1 n
    _ ≤ n := Nat.div_le_self _ _
    _ ≤ n * d.factorization p := Nat.le_mul_of_pos_right _ (h.1.factorization_pos_of_dvd hd hpd)

end LamLittDilation

open LamLittDilation

theorem OMA.solution :
    OMA.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R3.H1 := by
  classical
  intro ι inst c hA hf
  choose A hfg hmem using hA
  choose d hd hdiv using fun i => denominators (hfg i)
  let D := ∏ i, d i
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
  refine ⟨D,Nat.pos_of_ne_zero hD,fun i n => ?_⟩
  rw [← Nat.cast_pow, den_iff _ _ (pow_ne_zero n hD)]
  obtain ⟨k,hk⟩ := hdiv i _ (hmem i n)
  exact dvd_trans (dvdpow (c i n).den_ne_zero (hd i) hk
    ((den_iff _ _ (Nat.factorial_ne_zero n)).mp (hf i n)))
    (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) n)
