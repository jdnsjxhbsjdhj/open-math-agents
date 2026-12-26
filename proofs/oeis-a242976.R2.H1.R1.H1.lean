import OMAReductions.R_oeis_a242976_R2_H1_R1
import Mathlib

/-!
# Proof of `oeis-a242976.R2.H1.R1.H1`

For every even `2 < n ≤ 302`, we prove `0 < a n` by exhibiting a triple `(i, j, k)`
with `0 < i ≤ j ≤ k`, `i + j + k = n`, and `T i ∧ T j ∧ T k`.
We verify 31 prime-index triples `(m, p, t)` up to `p = 1669` in a single linear pass
computing `Nat.count Nat.Prime`, then check that every even `n ∈ [4..302]` is a sum
of three indices from this certified list.
-/

namespace OMA.Proof_oeis_a242976_R2_H1_R1_H1

open OMA.S_oeis_a242976

private def noDiv (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | k + 2 => (n % (k + 2) != 0) && noDiv n (k + 1)

private theorem noDiv_true {n m k : ℕ} (h : noDiv n m = true) (hk2 : 2 ≤ k) (hkm : k ≤ m) :
    n % k ≠ 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [noDiv, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · exact h.1
      · exact ih h.2 (by omega)

private theorem noDiv_of_prime {p m : ℕ} (hp : p.Prime) (hm : m < p) : noDiv p m = true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m =>
      simp only [noDiv, Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨?_, ih (by omega)⟩
      intro hmod
      have hdvd : m + 2 ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h2 <;> omega

private def isPrime1700 (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDiv n (min (n - 1) 41)

private theorem isPrime1700_sound {n : ℕ} (h : isPrime1700 n = true) (hn : n ≤ 1700) : n.Prime := by
  simp only [isPrime1700, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hm41 : n.minFac ≤ 41 := by
    by_contra hgt
    have : 42 ≤ n.minFac := by omega
    nlinarith
  have hmlt : n.minFac ≤ n - 1 := by
    have : n.minFac < n := by nlinarith
    omega
  exact noDiv_true h.2 hm2 (le_min hmlt hm41) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private theorem isPrime1700_of_prime {p : ℕ} (hp : p.Prime) : isPrime1700 p = true := by
  simp only [isPrime1700, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, noDiv_of_prime hp (by have := hp.two_le; omega)⟩

private theorem isPrime1700_iff {n : ℕ} (hn : n ≤ 1700) : isPrime1700 n = true ↔ n.Prime :=
  ⟨fun h => isPrime1700_sound h hn, isPrime1700_of_prime⟩

private def verifyTable : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | 0, _, _, [] => true
  | 0, _, _, _ :: _ => false
  | fuel + 1, n, c, l =>
    let ip := isPrime1700 n
    let c' := c + if ip then 1 else 0
    match l with
    | [] => true
    | (m, p, t) :: rest =>
      if n == p then
        ip && decide (0 < m) && decide (c = m - 1) && decide (2 * (p % m) = t * (t + 1)) &&
          verifyTable fuel (n + 1) c' rest
      else
        verifyTable fuel (n + 1) c' ((m, p, t) :: rest)

private theorem verifyTable_sound :
    ∀ fuel n c l,
      n + fuel ≤ 1701 →
      c = Nat.count Nat.Prime n →
      verifyTable fuel n c l = true →
      ∀ x ∈ l, 0 < x.1 ∧ T x.1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro n c l _ _ h
    cases l with
    | nil => intro x hx; cases hx
    | cons _ _ => simp [verifyTable] at h
  | succ fuel ih =>
    intro n c l hbound hc h
    have hn : n ≤ 1700 := by omega
    have hc' : c + (if isPrime1700 n then 1 else 0) = Nat.count Nat.Prime (n + 1) := by
      rw [hc, Nat.count_succ]
      by_cases hp : n.Prime
      · have hip : isPrime1700 n = true := isPrime1700_of_prime hp
        simp [hip, hp]
      · have hip : isPrime1700 n = false := by
          cases hval : isPrime1700 n with
          | false => rfl
          | true => exact False.elim (hp (isPrime1700_sound hval hn))
        simp [hip, hp]
    cases l with
    | nil => intro x hx; cases hx
    | cons hd rest =>
      rcases hd with ⟨m, p, t⟩
      dsimp only [verifyTable] at h
      by_cases hnp : n = p
      · subst hnp
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨⟨hip, hmpos⟩, hcm⟩, htri⟩, hrest⟩
        have hprime : n.Prime := isPrime1700_sound hip hn
        have hnth : Nat.nth Nat.Prime (m - 1) = n := by
          rw [← hcm, hc]
          exact Nat.nth_count hprime
        have hTm : T m := ⟨t, by rw [hnth]; exact htri⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxrest
        · exact ⟨hmpos, hTm⟩
        · exact ih (n + 1) (c + if isPrime1700 n then 1 else 0) rest (by omega) hc' hrest x hxrest
      · have hbeq : (n == p) = false := beq_false_of_ne hnp
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        exact ih (n + 1) (c + if isPrime1700 n then 1 else 0) ((m, p, t) :: rest) (by omega) hc' h

private def goodTable : List (ℕ × ℕ × ℕ) :=
  [(1, 2, 0), (2, 3, 1), (4, 7, 2), (5, 11, 1), (6, 13, 1), (7, 17, 2), (8, 19, 2),
   (12, 37, 1), (14, 43, 1), (19, 67, 4), (21, 73, 4), (31, 127, 2), (32, 131, 2),
   (34, 139, 2), (41, 179, 5), (46, 199, 5), (62, 293, 9), (63, 307, 10), (64, 311, 10),
   (74, 373, 2), (76, 383, 2), (79, 401, 3), (94, 491, 6), (99, 523, 7), (125, 691, 11),
   (166, 983, 17), (178, 1061, 18), (181, 1087, 1), (221, 1381, 10), (251, 1597, 13),
   (263, 1669, 13)]

private def goodIndices : List ℕ := goodTable.map Prod.fst

private theorem goodTable_ok : verifyTable 1670 0 0 goodTable = true := by decide +kernel

private theorem goodIndices_sound {m : ℕ} (hm : m ∈ goodIndices) : 0 < m ∧ T m := by
  unfold goodIndices at hm
  rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
  exact verifyTable_sound 1670 0 0 goodTable (by omega) (by simp) goodTable_ok x hx

private def findTriple (L : List ℕ) (n : ℕ) : Bool :=
  L.any fun i =>
    L.any fun j =>
      decide (i ≤ j ∧ i + j ≤ n) && decide (j ≤ n - i - j) && L.elem (n - i - j)

private theorem findTriple_sound {L : List ℕ} {n : ℕ} (h : findTriple L n = true) :
    ∃ i ∈ L, ∃ j ∈ L, ∃ k ∈ L, i ≤ j ∧ j ≤ k ∧ i + j + k = n := by
  unfold findTriple at h
  rw [List.any_eq_true] at h
  rcases h with ⟨i, hi, h⟩
  rw [List.any_eq_true] at h
  rcases h with ⟨j, hj, h⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hij, hsum⟩, hjk⟩, hk⟩
  exact ⟨i, hi, j, hj, n - i - j, List.mem_of_elem_eq_true hk, hij, hjk, by omega⟩

private def checkEvens : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, k => findTriple goodIndices (2 * k) && checkEvens count (k + 1)

private theorem checkEvens_sound :
    ∀ count lo, checkEvens count lo = true →
      ∀ k, lo ≤ k → k < lo + count → findTriple goodIndices (2 * k) = true := by
  intro count
  induction count with
  | zero => intro lo _ k h1 h2; omega
  | succ count ih =>
    intro lo h k h1 h2
    unfold checkEvens at h
    simp only [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) h.2 k (by omega) (by omega)

private theorem evens_ok : checkEvens 150 2 = true := by decide +kernel

end OMA.Proof_oeis_a242976_R2_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a242976_R2_H1_R1.H1 := by
  intro n hlo hhi heven
  rcases heven with ⟨k, rfl⟩
  have hk2 : 2 ≤ k := by omega
  have hk152 : k < 2 + 150 := by omega
  have hfind := OMA.Proof_oeis_a242976_R2_H1_R1_H1.checkEvens_sound 150 2
    OMA.Proof_oeis_a242976_R2_H1_R1_H1.evens_ok k hk2 hk152
  have h2k : 2 * k = k + k := by omega
  rw [h2k] at hfind
  rcases OMA.Proof_oeis_a242976_R2_H1_R1_H1.findTriple_sound hfind with
    ⟨i, hi, j, hj, m, hm, hij, hjm, hsum⟩
  have ⟨hipos, hTi⟩ := OMA.Proof_oeis_a242976_R2_H1_R1_H1.goodIndices_sound hi
  have ⟨_, hTj⟩ := OMA.Proof_oeis_a242976_R2_H1_R1_H1.goodIndices_sound hj
  have ⟨_, hTm⟩ := OMA.Proof_oeis_a242976_R2_H1_R1_H1.goodIndices_sound hm
  unfold OMA.S_oeis_a242976.a
  have hfin : {x : ℕ × ℕ × ℕ | 0 < x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2 ∧
      x.1 + x.2.1 + x.2.2 = k + k ∧ OMA.S_oeis_a242976.T x.1 ∧
      OMA.S_oeis_a242976.T x.2.1 ∧ OMA.S_oeis_a242976.T x.2.2}.Finite := by
    refine ((Set.finite_Iic (k + k)).prod
      ((Set.finite_Iic (k + k)).prod (Set.finite_Iic (k + k)))).subset ?_
    rintro ⟨a, b, c⟩ ⟨_, _, _, habc, _, _, _⟩
    dsimp only at habc
    exact ⟨by simp only [Set.mem_Iic]; omega,
      ⟨by simp only [Set.mem_Iic]; omega, by simp only [Set.mem_Iic]; omega⟩⟩
  exact (Set.ncard_pos hfin).mpr ⟨(i, j, m), hipos, hij, hjm, hsum, hTi, hTj, hTm⟩
