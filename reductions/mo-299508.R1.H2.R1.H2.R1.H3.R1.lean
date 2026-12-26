import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1

open Filter Real
open scoped Topology

private lemma le_cube (a : ℕ) : a ≤ a ^ 3 := by
  cases a with
  | zero => simp
  | succ a =>
    nlinarith only [Nat.zero_le a, Nat.zero_le (a ^ 2), Nat.zero_le (a ^ 3)]

private lemma prime_recovery {m h n p q : ℕ}
    (hm : 0 < m) (hp : h < p) (hl : m ≤ n) (hu : n ≤ m + h)
    (heq : q * p ^ 2 = n) :
    (m - 1) / p ^ 2 < (m + h) / p ^ 2 ∧ q = (m + h) / p ^ 2 := by
  have hp2 : 0 < p ^ 2 := pow_pos (by omega) _
  have hqle : q ≤ (m + h) / p ^ 2 := (Nat.le_div_iff_mul_le hp2).2 (by rwa [heq])
  have hqe : q = (m + h) / p ^ 2 := by
    apply le_antisymm hqle
    by_contra! hh
    have hnext := (Nat.le_div_iff_mul_le hp2).1 (show q + 1 ≤ (m + h) / p ^ 2 by omega)
    rw [Nat.add_mul, one_mul, heq] at hnext
    have hgap : h < p ^ 2 := hp.trans_le (by simpa [pow_two] using Nat.le_mul_of_pos_left p (by omega : 0 < p))
    omega
  have hbefore : (m - 1) / p ^ 2 < q :=
    (Nat.div_lt_iff_lt_mul hp2).2 (by omega)
  exact ⟨hqe ▸ hbefore, hqe⟩

private lemma cofactor_recovery {m h n p q : ℕ}
    (hm : 0 < m) (hp : h < p) (hl : m ≤ n) (hu : n ≤ m + h)
    (heq : q * p ^ 2 = n) :
    Nat.sqrt ((m - 1) / q) < Nat.sqrt ((m + h) / q) ∧
      Nat.sqrt ((m + h) / q) = p := by
  have hq : 0 < q := by
    by_contra! hz
    have : q = 0 := by omega
    simp [this] at heq
    omega
  have hbefore : Nat.sqrt ((m - 1) / q) < p := by
    apply Nat.sqrt_lt'.2
    apply (Nat.div_lt_iff_lt_mul hq).2
    rw [Nat.mul_comm, heq]
    omega
  have hafter : p ≤ Nat.sqrt ((m + h) / q) := by
    apply Nat.le_sqrt'.2
    apply (Nat.le_div_iff_mul_le hq).2
    rwa [Nat.mul_comm, heq]
  have hnext : Nat.sqrt ((m + h) / q) < p + 1 := by
    by_contra! hc
    have hmul := (Nat.le_div_iff_mul_le hq).1 (Nat.le_sqrt'.1 hc)
    rw [Nat.mul_comm ((p + 1) ^ 2) q] at hmul
    have hs : (p + 1) ^ 2 = p ^ 2 + (2 * p + 1) := by ring
    rw [hs, Nat.mul_add, heq] at hmul
    have hgap := Nat.le_mul_of_pos_left (2 * p + 1) hq
    omega
  have hroot : Nat.sqrt ((m + h) / q) = p := by omega
  exact ⟨hroot.symm ▸ hbefore, hroot⟩

open OMA.R_mo_299508_R1_H2_R1_H2_R1 (one_lt_log_of_three_le)

-- Count quotient jumps with prime coordinate at most the cube root of the endpoint.
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    Tendsto (fun m : ℕ =>
      let M := (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))
      let h := ⌊M⌋₊
      let P := ⌊2 * M * Real.sqrt (Real.log (m : ℝ))⌋₊
      let Q := ⌊M / Real.log (m : ℝ)⌋₊
      let r := Nat.sqrt (Nat.sqrt (Nat.sqrt h))
      let U := (Finset.Icc 1 r).product (Finset.Icc 1 r)
      ({p : ℕ | let q := (m + h) / p ^ 2
        p.Prime ∧ h < p ∧ p ^ 3 ≤ m + h ∧ (m - 1) / p ^ 2 < q ∧
          P < p ∧ Q < q ∧
          ¬ (∃ uv ∈ U, uv.1 * uv.2 * h < p ∧
            (2 * uv.1 * p + uv.2 * q - Nat.sqrt h) ^ 3 ≤ 27 * (uv.1 ^ 2 * uv.2 * m))}.ncard : ℝ)
        / M) atTop (𝓝 0)

-- Count square root jumps with cofactor at most the cube root of the endpoint.
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    Tendsto (fun m : ℕ =>
      let M := (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))
      let h := ⌊M⌋₊
      let P := ⌊2 * M * Real.sqrt (Real.log (m : ℝ))⌋₊
      let Q := ⌊M / Real.log (m : ℝ)⌋₊
      let r := Nat.sqrt (Nat.sqrt (Nat.sqrt h))
      let U := (Finset.Icc 1 r).product (Finset.Icc 1 r)
      ({q : ℕ | let p := Nat.sqrt ((m + h) / q)
        0 < q ∧ q ^ 3 ≤ m + h ∧ Nat.sqrt ((m - 1) / q) < p ∧
          p.Prime ∧ P < p ∧ Q < q ∧
          ¬ (∃ uv ∈ U, uv.1 * uv.2 * h < p ∧
            (2 * uv.1 * p + uv.2 * q - Nat.sqrt h) ^ 3 ≤ 27 * (uv.1 ^ 2 * uv.2 * m))}.ncard : ℝ)
        / M) atTop (𝓝 0)

-- Count values near the selected rational slopes.
def H3 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    Tendsto (fun m : ℕ =>
      let M := (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))
      let h := ⌊M⌋₊
      let r := Nat.sqrt (Nat.sqrt (Nat.sqrt h))
      let U := (Finset.Icc 1 r).product (Finset.Icc 1 r)
      ((⋃ uv ∈ U, {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
        ∃ p q : ℕ, uv.1 * uv.2 * h < p ∧ q * p ^ 2 = n ∧
          (2 * uv.1 * p + uv.2 * q - Nat.sqrt h) ^ 3 ≤ 27 * (uv.1 ^ 2 * uv.2 * m)}).ncard : ℝ)
        / M) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → OMA.R_mo_299508_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 k hk
  let slopeParameters (h : ℕ) : Finset (ℕ × ℕ) :=
    let r := Nat.sqrt (Nat.sqrt (Nat.sqrt h))
    (Finset.Icc 1 r).product (Finset.Icc 1 r)

  let nearFactor (m h p q : ℕ) : Prop :=
    ∃ uv ∈ slopeParameters h,
      uv.1 * uv.2 * h < p ∧
        (2 * uv.1 * p + uv.2 * q - Nat.sqrt h) ^ 3 ≤ 27 * (uv.1 ^ 2 * uv.2 * m)

  let primeJumps (m h P Q : ℕ) : Set ℕ :=
    {p | p.Prime ∧ h < p ∧ p ^ 3 ≤ m + h ∧ (m - 1) / p ^ 2 < (m + h) / p ^ 2 ∧
      P < p ∧ Q < (m + h) / p ^ 2 ∧
      ¬ nearFactor m h p ((m + h) / p ^ 2)}

  let cofactorJumps (m h P Q : ℕ) : Set ℕ :=
    {q | 0 < q ∧ q ^ 3 ≤ m + h ∧
      Nat.sqrt ((m - 1) / q) < Nat.sqrt ((m + h) / q) ∧
      (Nat.sqrt ((m + h) / q)).Prime ∧
      P < Nat.sqrt ((m + h) / q) ∧ Q < q ∧
      ¬ nearFactor m h (Nat.sqrt ((m + h) / q)) q}

  let nearSection (m h : ℕ) (uv : ℕ × ℕ) : Set ℕ :=
    {n | m ≤ n ∧ n ≤ m + h ∧
      ∃ p q : ℕ, uv.1 * uv.2 * h < p ∧ q * p ^ 2 = n ∧
        (2 * uv.1 * p + uv.2 * q - Nat.sqrt h) ^ 3 ≤ 27 * (uv.1 ^ 2 * uv.2 * m)}

  let nearValues (m h : ℕ) : Set ℕ :=
    ⋃ uv ∈ slopeParameters h, nearSection m h uv

  have count_bound {m h P Q : ℕ} (hm : 0 < m) :
      {n : ℕ | m ≤ n ∧ n ≤ m + h ∧ ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧ h < p ∧ P < p ∧ Q < n / p ^ 2}.ncard ≤
        (primeJumps m h P Q).ncard + (cofactorJumps m h P Q).ncard + (nearValues m h).ncard := by
    let fromPrime : ℕ → ℕ := fun p => ((m + h) / p ^ 2) * p ^ 2
    let fromCofactor : ℕ → ℕ := fun q => q * Nat.sqrt ((m + h) / q) ^ 2
    let A := fromPrime '' primeJumps m h P Q
    let B := fromCofactor '' cofactorJumps m h P Q
    let C := nearValues m h
    have hsub : {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧ h < p ∧ P < p ∧ Q < n / p ^ 2} ⊆ A ∪ B ∪ C := by
      rintro n ⟨hl, hu', p, hprime, hdvd, hp, hP, hQ⟩
      obtain ⟨q, hq⟩ := hdvd
      have heq : q * p ^ 2 = n := by rw [Nat.mul_comm, ← hq]
      have hQ' : Q < q := by
        rwa [← heq, Nat.mul_div_cancel _ (pow_pos (by omega : 0 < p) _)] at hQ
      by_cases hfar : nearFactor m h p q
      · obtain ⟨u, humem, hu, ht⟩ := hfar
        exact Or.inr (Set.mem_iUnion.2 ⟨u, Set.mem_iUnion.2 ⟨humem, hl, hu', p, q, hu, heq, ht⟩⟩)
      apply Or.inl
      rcases le_total p q with hpq | hqp
      · have hcube : p ^ 3 ≤ m + h := by
          calc
            p ^ 3 = p * p ^ 2 := by ring
            _ ≤ q * p ^ 2 := Nat.mul_le_mul_right _ hpq
            _ = n := heq
            _ ≤ m + h := hu'
        obtain ⟨hjump, hqe⟩ := prime_recovery hm hp hl hu' heq
        exact Or.inl ⟨p, ⟨hprime, hp, hcube, hjump, hP, hqe ▸ hQ',
          by simpa only [← hqe] using hfar⟩, by
            dsimp [fromPrime]
            rwa [← hqe]⟩
      · have hcube : q ^ 3 ≤ m + h := by
          calc
            q ^ 3 = q * q ^ 2 := by ring
            _ ≤ q * p ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqp _)
            _ = n := heq
            _ ≤ m + h := hu'
        have hqpos : 0 < q := by
          by_contra! hz
          have : q = 0 := by omega
          simp [this] at heq
          omega
        obtain ⟨hjump, hroot⟩ := cofactor_recovery hm hp hl hu' heq
        exact Or.inr ⟨q, ⟨hqpos, hcube, hjump, hroot.symm ▸ hprime, hroot.symm ▸ hP, hQ', by
          simpa only [hroot] using hfar⟩, by
          dsimp [fromCofactor]
          rwa [hroot]⟩
    have hA : (primeJumps m h P Q).Finite :=
      (Set.finite_Iic (m + h)).subset fun p hp => (le_cube p).trans hp.2.2.1
    have hB : (cofactorJumps m h P Q).Finite :=
      (Set.finite_Iic (m + h)).subset fun q hq => (le_cube q).trans hq.2.1
    have hC : C.Finite := (Set.finite_Icc m (m + h)).subset (by
      intro n hn
      obtain ⟨u, hmem⟩ := Set.mem_iUnion.1 hn
      obtain ⟨_, hs⟩ := Set.mem_iUnion.1 hmem
      exact ⟨hs.1, hs.2.1⟩)
    calc
      _ ≤ (A ∪ B ∪ C).ncard :=
        Set.ncard_le_ncard hsub (((hA.image _).union (hB.image _)).union hC)
      _ ≤ (A.ncard + B.ncard) + C.ncard :=
        (Set.ncard_union_le (A ∪ B) C).trans (Nat.add_le_add_right (Set.ncard_union_le A B) _)
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add (Set.ncard_image_le hA) (Set.ncard_image_le hB)) _

  have hsum : Tendsto (fun m : ℕ =>
      let M := (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))
      let h := ⌊M⌋₊
      let P := ⌊2 * M * Real.sqrt (Real.log (m : ℝ))⌋₊
      let Q := ⌊M / Real.log (m : ℝ)⌋₊
      ((primeJumps m h P Q).ncard + (cofactorJumps m h P Q).ncard + (nearValues m h).ncard : ℝ) / M)
      atTop (𝓝 0) := by
    simpa only [add_zero, add_div] using ((h1 k hk).add (h2 k hk)).add (h3 k hk)
  refine squeeze_zero' ?_ ?_ hsum
  · exact Filter.Eventually.of_forall fun m => by positivity
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with m hm
    let M := (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))
    let h := ⌊M⌋₊
    let P := ⌊2 * M * Real.sqrt (Real.log (m : ℝ))⌋₊
    let Q := ⌊M / Real.log (m : ℝ)⌋₊
    have hM : 0 ≤ M := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hL : 1 < Real.log (m : ℝ) := one_lt_log_of_three_le hm
    have hsqrt : 1 ≤ Real.sqrt (Real.log (m : ℝ)) := Real.one_le_sqrt.mpr hL.le
    have hMX : M ≤ 2 * M * Real.sqrt (Real.log (m : ℝ)) := by nlinarith
    let S := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
        2 * M * Real.sqrt (Real.log (m : ℝ)) < (p : ℝ) ∧
        M / Real.log (m : ℝ) < ((n / p ^ 2 : ℕ) : ℝ)}
    let T := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧ ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧ h < p ∧ P < p ∧ Q < n / p ^ 2}
    have hST : S ⊆ T := by
      rintro n ⟨hl, hu, p, hp, hdvd, hlarge, hcofactor⟩
      have hp' : (h : ℝ) < (p : ℝ) :=
        ((Nat.floor_le hM).trans hMX).trans_lt hlarge
      exact ⟨hl, hu, p, hp, hdvd, by exact_mod_cast hp',
        (Nat.floor_lt' hp.pos.ne').2 hlarge, (Nat.floor_lt (div_nonneg hM (by linarith))).2 hcofactor⟩
    have hT : T.Finite := (Set.finite_Icc m (m + h)).subset fun n hn => ⟨hn.1, hn.2.1⟩
    have hcard :=
      (Set.ncard_le_ncard hST hT).trans (count_bound (m := m) (h := h) (P := P) (Q := Q) (by omega))
    have hcast : (S.ncard : ℝ) ≤
        (primeJumps m h P Q).ncard + (cofactorJumps m h P Q).ncard + (nearValues m h).ncard := by
      exact_mod_cast hcard
    exact div_le_div_of_nonneg_right hcast hM

end OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1
