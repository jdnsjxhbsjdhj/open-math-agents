import OMAReductions.R_oeis_a329073_R1_H4_R1_H2_R1

open Finset Polynomial OMA.S_oeis_a329073

private lemma coeff_X_sq_add_C_pow (j : ℕ) (c : ℤ) :
    ((X ^ 2 + C c) ^ j).coeff j =
      if j % 2 = 0 then (j.choose (j / 2) : ℤ) * c ^ (j / 2) else 0 := by
  rw [add_pow, finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (j + 1),
      ((X ^ 2) ^ i * (C c) ^ (j - i) * (j.choose i : ℤ[X])).coeff j =
      if j = 2 * i then (j.choose i : ℤ) * c ^ (j - i) else 0 := by
    intro i _
    have hpow : (X ^ 2 : ℤ[X]) ^ i = X ^ (2 * i) := by rw [← pow_mul]
    have hC1 : (C c : ℤ[X]) ^ (j - i) = C (c ^ (j - i)) := by rw [map_pow]
    have hC2 : (j.choose i : ℤ[X]) = C (j.choose i : ℤ) := by simp
    rw [hpow, hC1, hC2, mul_assoc, ← map_mul, mul_comm (X ^ (2 * i)),
      coeff_C_mul_X_pow]
    split_ifs with h
    · rw [mul_comm]
    · rfl
  rw [Finset.sum_congr rfl hterm]
  by_cases hev : j % 2 = 0
  · simp only [hev, ↓reduceIte]
    have hmem : j / 2 ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (j / 2)]
    · have h2 : j = 2 * (j / 2) := by omega
      have hsub : j - j / 2 = j / 2 := by omega
      rw [if_pos h2, hsub]
    · intro i _ hne
      have hne2 : j ≠ 2 * i := by omega
      simp [hne2]
    · intro hnot; exact absurd hmem hnot
  · simp only [hev, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne2 : j ≠ 2 * i := by omega
    simp [hne2]

private lemma T_eq_sum (n : ℕ) (b c : ℤ) :
    T n b c = ∑ k ∈ Finset.range (n / 2 + 1),
      (n.choose (2 * k) : ℤ) * ((2 * k).choose k : ℤ) * c ^ k * b ^ (n - 2 * k) := by
  unfold T
  have hrew : (X ^ 2 + C b * X + C c : ℤ[X]) = (X ^ 2 + C c) + C b * X := by ring
  rw [hrew, add_pow, finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      ((X ^ 2 + C c) ^ j * (C b * X) ^ (n - j) * (n.choose j : ℤ[X])).coeff n =
      (n.choose j : ℤ) * b ^ (n - j) * ((X ^ 2 + C c) ^ j).coeff j := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmul : (X ^ 2 + C c) ^ j * (C b * X) ^ (n - j) * (n.choose j : ℤ[X]) =
        C ((n.choose j : ℤ) * b ^ (n - j)) * ((X ^ 2 + C c) ^ j * X ^ (n - j)) := by
      rw [mul_pow, ← map_pow, show (n.choose j : ℤ[X]) = C (n.choose j : ℤ) by simp, map_mul]
      ring
    rw [hmul, coeff_C_mul, coeff_mul_X_pow']
    have hge : n - j ≤ n := Nat.sub_le n j
    have hsub : n - (n - j) = j := by omega
    simp [hge, hsub]
  rw [Finset.sum_congr rfl hterm]
  have hterm2 : ∀ j ∈ Finset.range (n + 1),
      (n.choose j : ℤ) * b ^ (n - j) * ((X ^ 2 + C c) ^ j).coeff j =
      if j % 2 = 0 then (n.choose j : ℤ) * (j.choose (j / 2) : ℤ) * c ^ (j / 2) * b ^ (n - j) else 0 := by
    intro j _
    rw [coeff_X_sq_add_C_pow]
    split_ifs
    · ring
    · ring
  rw [Finset.sum_congr rfl hterm2, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => j / 2) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  · intro j1 hj1 j2 hj2 heq
    simp only [Finset.mem_filter, Finset.mem_range] at hj1 hj2
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    refine ⟨2 * k, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have h2 : 2 * (j / 2) = j := by omega
    rw [h2]

private lemma choose_mul_choose_sub (n k : ℕ) :
    n.choose k * (n - k).choose k = n.choose (2 * k) * (2 * k).choose k := by
  have h := Nat.choose_mul (n := n) (k := 2 * k) (s := k) (by omega : k ≤ 2 * k)
  have hsub : 2 * k - k = k := by omega
  rw [hsub] at h
  exact h.symm

private lemma rhs_inner_eq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 =
    ∑ k ∈ Finset.range (n / 2 + 1),
      (-4 : ℤ) ^ k * ((n.choose (2 * k) : ℤ) * ((2 * k).choose k : ℤ)) ^ 2 := by
  have hsub : Finset.range (n / 2 + 1) ⊆ Finset.range (n + 1) := by
    intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hch : (n.choose k : ℤ) * ((n - k).choose k : ℤ) =
        (n.choose (2 * k) : ℤ) * ((2 * k).choose k : ℤ) := by
      exact_mod_cast choose_mul_choose_sub n k
    calc
      (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2
          = (-4 : ℤ) ^ k * ((n.choose k : ℤ) * ((n - k).choose k : ℤ)) ^ 2 := by ring
      _ = (-4 : ℤ) ^ k * ((n.choose (2 * k) : ℤ) * ((2 * k).choose k : ℤ)) ^ 2 := by rw [hch]
  · intro k hk hnot
    simp only [Finset.mem_range] at hk hnot
    have hlt : n - k < k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

private def adjAddMod (M : ℕ) : List ℕ → List ℕ
  | [] => []
  | [_] => [1 % M]
  | a :: b :: rest => (a + b) % M :: adjAddMod M (b :: rest)

private def nextRow (M : ℕ) (row : List ℕ) : List ℕ :=
  1 % M :: adjAddMod M row

private lemma adjAddMod_length (M : ℕ) : ∀ L : List ℕ, (adjAddMod M L).length = L.length
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by simp [adjAddMod, adjAddMod_length M (b :: rest)]

private lemma adjAddMod_getD (M : ℕ) : ∀ (L : List ℕ) (j : ℕ), j < L.length →
    (adjAddMod M L).getD j 0 =
      if j + 1 = L.length then 1 % M else (L.getD j 0 + L.getD (j + 1) 0) % M
  | [], _, h => by simp at h
  | [a], j, h => by
    have hj : j = 0 := by simp at h; omega
    subst hj; simp [adjAddMod]
  | a :: b :: rest, 0, _ => by simp [adjAddMod]
  | a :: b :: rest, j + 1, h => by
    simp only [adjAddMod, List.getD_cons_succ, List.length_cons] at h ⊢
    have ih := adjAddMod_getD M (b :: rest) j (by simpa using Nat.lt_of_succ_lt_succ h)
    simpa [List.length_cons] using ih

private lemma nextRow_spec (M n : ℕ) (row : List ℕ)
    (hlen : row.length = n + 1)
    (hget : ∀ j ≤ n, row.getD j 0 = n.choose j % M) :
    (nextRow M row).length = n + 2 ∧
    ∀ j ≤ n + 1, (nextRow M row).getD j 0 = (n + 1).choose j % M := by
  constructor
  · simp [nextRow, adjAddMod_length, hlen]
  · intro j hj
    cases j with
    | zero => simp [nextRow]
    | succ j =>
      simp only [nextRow, List.getD_cons_succ]
      rw [adjAddMod_getD M row j (by omega)]
      rw [hlen]
      by_cases hlast : j + 1 = n + 1
      · rw [hlast]
        simp [Nat.choose_self]
      · simp only [hlast, ↓reduceIte]
        rw [hget j (by omega), hget (j + 1) (by omega), Nat.choose_succ_succ]
        simp [Nat.add_mod]

private def evalRowAux (M : ℕ) : List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ)
  | _, [], t41, t1m1, an, _, _ => (t41, t1m1, an)
  | [], _, t41, t1m1, an, _, _ => (t41, t1m1, an)
  | r0 :: rest, c0 :: cs, t41, t1m1, an, pm1, pm4 =>
    let v := (r0 * c0) % M
    let t41' := (t41 * 16 + v) % M
    let t1m1' := (t1m1 + v * pm1) % M
    let an' := (an + pm4 * ((v * v) % M)) % M
    let pm1' := (pm1 * (M - 1)) % M
    let pm4' := (pm4 * (M - 4 % M)) % M
    evalRowAux M rest.tail cs t41' t1m1' an' pm1' pm4'

private lemma zmod_cast_sub_mod (M a : ℕ) (hM : 0 < M) :
    (((M - a % M) : ℕ) : ZMod M) = -(a : ZMod M) := by
  have hle : a % M ≤ M := (Nat.mod_lt a hM).le
  rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]

private lemma zmod_cast_sub_mod_mod (M a : ℕ) (hM : 0 < M) :
    ((((M - a % M) % M) : ℕ) : ZMod M) = -(a : ZMod M) := by
  rw [ZMod.natCast_mod]
  exact zmod_cast_sub_mod M a hM

private lemma evalRowAux_spec (M n : ℕ) (hM : 4 < M) :
    ∀ (cs : List ℕ) (row : List ℕ) (k0 t41 t1m1 an pm1 pm4 : ℕ),
      (∀ i < cs.length, row.getD (2 * i) 0 = n.choose (2 * (k0 + i)) % M) →
      (∀ i < cs.length, cs.getD i 0 = (2 * (k0 + i)).choose (k0 + i) % M) →
      (pm1 : ZMod M) = (-1 : ZMod M) ^ k0 →
      (pm4 : ZMod M) = (-4 : ZMod M) ^ k0 →
      let res := evalRowAux M row cs t41 t1m1 an pm1 pm4
      (2 * (k0 + cs.length) ≤ n + 2) →
      (cs.length = 0 ∨ 1 ≤ row.length) →
      (∀ i < cs.length, 2 * i < row.length) →
      ((res.1 : ZMod M) = (t41 : ZMod M) * (16 : ZMod M) ^ cs.length +
          ∑ i ∈ Finset.range cs.length,
            ((n.choose (2 * (k0 + i)) : ℤ) * ((2 * (k0 + i)).choose (k0 + i) : ℤ) : ZMod M) *
              (16 : ZMod M) ^ (cs.length - 1 - i)) ∧
      ((res.2.1 : ZMod M) = (t1m1 : ZMod M) +
          ∑ i ∈ Finset.range cs.length,
            ((n.choose (2 * (k0 + i)) : ℤ) * ((2 * (k0 + i)).choose (k0 + i) : ℤ) : ZMod M) *
              (-1 : ZMod M) ^ (k0 + i)) ∧
      ((res.2.2 : ZMod M) = (an : ZMod M) +
          ∑ i ∈ Finset.range cs.length,
            (-4 : ZMod M) ^ (k0 + i) *
              (((n.choose (2 * (k0 + i)) : ℤ) * ((2 * (k0 + i)).choose (k0 + i) : ℤ)) : ZMod M) ^ 2)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [evalRowAux]
  | c0 :: cs, [], _, _, _, _, _, _, _, _, _, _, _, _, hrowlen => by
    exfalso
    have := hrowlen 0 (by simp)
    simp at this
  | c0 :: cs, r0 :: rest, k0, t41, t1m1, an, pm1, pm4, hrow, hcs, hpm1, hpm4, hle, _, hrowlen => by
    have hr0 : r0 = n.choose (2 * k0) % M := by simpa using hrow 0 (by simp)
    have hc0 : c0 = (2 * k0).choose k0 % M := by simpa using hcs 0 (by simp)
    have hrow' : ∀ i < cs.length, rest.tail.getD (2 * i) 0 = n.choose (2 * (k0 + 1 + i)) % M := by
      intro i hi
      have h1 := hrow (i + 1) (by simp; omega)
      have h2 : 2 * (k0 + (i + 1)) = 2 * (k0 + 1 + i) := by omega
      rw [h2] at h1
      have hget : (r0 :: rest).getD (2 * (i + 1)) 0 = rest.tail.getD (2 * i) 0 := by
        cases rest with
        | nil =>
          have := hrowlen (i + 1) (by simp; omega)
          simp at this
        | cons r1 rs =>
          simp [show 2 * (i + 1) = (2 * i + 1) + 1 by omega]
      rw [← hget]
      exact h1
    have hcs' : ∀ i < cs.length, cs.getD i 0 = (2 * (k0 + 1 + i)).choose (k0 + 1 + i) % M := by
      intro i hi
      have h1 := hcs (i + 1) (by simp; omega)
      have h2 : k0 + (i + 1) = k0 + 1 + i := by omega
      rw [h2] at h1
      simpa using h1
    have hrowlen' : ∀ i < cs.length, 2 * i < rest.tail.length := by
      intro i hi
      have h1 := hrowlen (i + 1) (by simp; omega)
      cases rest with
      | nil => simp at h1
      | cons r1 rs => simp at h1 ⊢; omega
    have hpm1' : (((pm1 * (M - 1)) % M : ℕ) : ZMod M) = (-1 : ZMod M) ^ (k0 + 1) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, hpm1]
      have h1 : ((M - 1 : ℕ) : ZMod M) = (-1 : ZMod M) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [h1, pow_succ]
    have hpm4' : (((pm4 * (M - 4 % M)) % M : ℕ) : ZMod M) = (-4 : ZMod M) ^ (k0 + 1) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, hpm4, zmod_cast_sub_mod M 4 (by omega), pow_succ]
      simp
    have hne_or : cs.length = 0 ∨ 1 ≤ rest.tail.length := by
      by_cases h0 : cs.length = 0
      · exact Or.inl h0
      · right; have := hrowlen' 0 (by omega); omega
    have ih := evalRowAux_spec M n hM cs rest.tail (k0 + 1)
      ((t41 * 16 + (r0 * c0) % M) % M)
      ((t1m1 + (r0 * c0) % M * pm1) % M)
      ((an + pm4 * (((r0 * c0) % M * ((r0 * c0) % M)) % M)) % M)
      ((pm1 * (M - 1)) % M)
      ((pm4 * (M - 4 % M)) % M)
      hrow' hcs' hpm1' hpm4' (by simp at hle; omega) hne_or hrowlen'
    have hv : (((r0 * c0) % M : ℕ) : ZMod M) =
        ((n.choose (2 * k0) : ℤ) * ((2 * k0).choose k0 : ℤ) : ZMod M) := by
      rw [hr0, hc0, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod]
      push_cast; rfl
    rcases ih with ⟨ih1, ih2, ih3⟩
    dsimp only [evalRowAux]
    refine ⟨?_, ?_, ?_⟩
    · rw [ih1, List.length_cons, Finset.sum_range_succ']
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, hv]
      have hcast16 : ((16 : ℕ) : ZMod M) = (16 : ZMod M) := by norm_num
      rw [hcast16]
      have hshift : ∀ i ∈ Finset.range cs.length,
          ((n.choose (2 * (k0 + 1 + i)) : ℤ) * ((2 * (k0 + 1 + i)).choose (k0 + 1 + i) : ℤ) : ZMod M) *
            (16 : ZMod M) ^ (cs.length - 1 - i) =
          ((n.choose (2 * (k0 + (i + 1))) : ℤ) * ((2 * (k0 + (i + 1))).choose (k0 + (i + 1)) : ℤ) : ZMod M) *
            (16 : ZMod M) ^ (cs.length + 1 - 1 - (i + 1)) := by
        intro i _
        have h1 : k0 + 1 + i = k0 + (i + 1) := by omega
        have h2 : cs.length + 1 - 1 - (i + 1) = cs.length - 1 - i := by omega
        rw [h1, h2]
      rw [Finset.sum_congr rfl hshift]
      have h0 : cs.length + 1 - 1 - 0 = cs.length := by omega
      rw [h0, pow_succ', add_mul]
      simp only [add_zero]
      ring
    · rw [ih2, List.length_cons, Finset.sum_range_succ']
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, hv, hpm1]
      have hshift : ∀ i ∈ Finset.range cs.length,
          ((n.choose (2 * (k0 + 1 + i)) : ℤ) * ((2 * (k0 + 1 + i)).choose (k0 + 1 + i) : ℤ) : ZMod M) *
            (-1 : ZMod M) ^ (k0 + 1 + i) =
          ((n.choose (2 * (k0 + (i + 1))) : ℤ) * ((2 * (k0 + (i + 1))).choose (k0 + (i + 1)) : ℤ) : ZMod M) *
            (-1 : ZMod M) ^ (k0 + (i + 1)) := by
        intro i _
        have h1 : k0 + 1 + i = k0 + (i + 1) := by omega
        rw [h1]
      rw [Finset.sum_congr rfl hshift]
      simp only [add_zero]
      ring
    · rw [ih3, List.length_cons, Finset.sum_range_succ']
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, hv, hpm4]
      have hshift : ∀ i ∈ Finset.range cs.length,
          (-4 : ZMod M) ^ (k0 + 1 + i) *
            (((n.choose (2 * (k0 + 1 + i)) : ℤ) * ((2 * (k0 + 1 + i)).choose (k0 + 1 + i) : ℤ)) : ZMod M) ^ 2 =
          (-4 : ZMod M) ^ (k0 + (i + 1)) *
            (((n.choose (2 * (k0 + (i + 1))) : ℤ) * ((2 * (k0 + (i + 1))).choose (k0 + (i + 1)) : ℤ)) : ZMod M) ^ 2 := by
        intro i _
        have h1 : k0 + 1 + i = k0 + (i + 1) := by omega
        rw [h1]
      rw [Finset.sum_congr rfl hshift]
      simp only [add_zero]
      ring

private def runLoop (M : ℕ) : ℕ → ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, lhs, rhs, pow50 => lhs == (rhs * pow50) % M
  | rem + 1, n, row, cb, lhs, rhs, pow50 =>
    let cb' := if n % 2 == 0 then cb ++ [row.getD (n / 2) 0] else cb
    let (t41_raw, t1m1, an) := evalRowAux M row cb' 0 0 0 1 1
    let t41 := if n % 2 == 1 then (t41_raw * 4) % M else t41_raw
    let u := (t41 * ((t1m1 * t1m1) % M)) % M
    let neg50 := (M - 50 % M) % M
    let lhs' := (lhs * neg50 + u) % M
    let rhs' := (rhs + an) % M
    let pow50' := if n == 0 then 1 % M else (pow50 * neg50) % M
    runLoop M rem (n + 1) (nextRow M row) cb' lhs' rhs' pow50'

private lemma runLoop_spec (p : ℕ) (hp : 5 < p) :
    ∀ (rem n : ℕ) (row cb : List ℕ) (lhs rhs pow50 : ℕ),
      row.length = n + 1 →
      (∀ j ≤ n, row.getD j 0 = n.choose j % (p * p)) →
      cb.length = (n + 1) / 2 →
      (∀ i < cb.length, cb.getD i 0 = (2 * i).choose i % (p * p)) →
      (lhs : ZMod (p * p)) =
        ∑ k ∈ Finset.range n, (U k : ZMod (p * p)) * (-50 : ZMod (p * p)) ^ (n - 1 - k) →
      (rhs : ZMod (p * p)) =
        ∑ m ∈ Finset.range n,
          ((∑ k ∈ Finset.range (m + 1),
              (-4 : ℤ) ^ k * (m.choose k : ℤ) ^ 2 * ((m - k).choose k : ℤ) ^ 2 : ℤ) : ZMod (p * p)) →
      (n = 0 ∨ (pow50 : ZMod (p * p)) = (-50 : ZMod (p * p)) ^ (n - 1)) →
      runLoop (p * p) rem n row cb lhs rhs pow50 = true →
      (n + rem ≥ 1) →
      (∑ k ∈ Finset.range (n + rem),
          (U k : ZMod (p * p)) * (-50 : ZMod (p * p)) ^ (n + rem - 1 - k)) =
      (∑ m ∈ Finset.range (n + rem),
          ((∑ k ∈ Finset.range (m + 1),
              (-4 : ℤ) ^ k * (m.choose k : ℤ) ^ 2 * ((m - k).choose k : ℤ) ^ 2 : ℤ) : ZMod (p * p))) *
        (-50 : ZMod (p * p)) ^ (n + rem - 1)
  | 0, n, _, _, lhs, rhs, pow50, _, _, _, _, hlhs, hrhs, hpow, hrun, hge => by
    unfold runLoop at hrun
    simp only [beq_iff_eq] at hrun
    have hpow' : (pow50 : ZMod (p * p)) = (-50 : ZMod (p * p)) ^ (n - 1) := by
      rcases hpow with rfl | h
      · omega
      · exact h
    have hEq : (lhs : ZMod (p * p)) = (((rhs * pow50) % (p * p) : ℕ) : ZMod (p * p)) := by
      rw [hrun]
    rw [ZMod.natCast_mod, Nat.cast_mul, hlhs, hrhs, hpow'] at hEq
    simpa using hEq
  | rem + 1, n, row, cb, lhs, rhs, pow50, hrowlen, hrowget, hcblen, hcbget, hlhs, hrhs, hpow, hrun, hge => by
    set M := p * p
    have hM4 : 4 < M := by dsimp only [M]; nlinarith
    have hMpos : 0 < M := by omega
    set cb' := if n % 2 == 0 then cb ++ [row.getD (n / 2) 0] else cb
    have hcb'_len : cb'.length = n / 2 + 1 := by
      dsimp only [cb']
      by_cases hev : n % 2 = 0
      · simp [hev, hcblen]; omega
      · simp [hev, hcblen]; omega
    have hcb'_get : ∀ i < cb'.length, cb'.getD i 0 = (2 * i).choose i % M := by
      intro i hi
      dsimp only [cb'] at hi ⊢
      by_cases hev : n % 2 = 0
      · simp only [beq_iff_eq, hev, ↓reduceIte] at hi ⊢
        by_cases hilt : i < cb.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt, ← List.getD_eq_getElem?_getD]
          exact hcbget i hilt
        · have hieq : i = cb.length := by simp at hi; omega
          have hin : i = n / 2 := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
          have hsub0 : i - cb.length = 0 := by omega
          rw [hsub0]
          simp only [List.getElem?_cons_zero, Option.getD_some]
          rw [hrowget (n / 2) (by omega)]
          have h2i : 2 * i = n := by omega
          rw [h2i, ← hin]
      · simp only [beq_iff_eq, hev, ↓reduceIte] at hi ⊢
        exact hcbget i hi
    have hrow_ev : ∀ i < cb'.length, row.getD (2 * i) 0 = n.choose (2 * (0 + i)) % M := by
      intro i hi
      simp only [zero_add]
      exact hrowget (2 * i) (by omega)
    have hcs_ev : ∀ i < cb'.length, cb'.getD i 0 = (2 * (0 + i)).choose (0 + i) % M := by
      intro i hi
      simp only [zero_add]
      exact hcb'_get i hi
    have hrow_lt : ∀ i < cb'.length, 2 * i < row.length := by
      intro i hi; omega
    have heval := evalRowAux_spec M n hM4 cb' row 0 0 0 0 1 1 hrow_ev hcs_ev
      (by simp) (by simp) (by omega) (Or.inr (by omega)) hrow_lt
    set res := evalRowAux M row cb' 0 0 0 1 1
    rcases heval with ⟨he1, he2, he3⟩
    have ht41_eq :
        (((if n % 2 == 1 then (res.1 * 4) % M else res.1 : ℕ) : ZMod M)) = (T n 4 1 : ZMod M) := by
      rw [T_eq_sum n 4 1, Int.cast_sum]
      rw [hcb'_len] at he1
      simp only [Nat.cast_zero, zero_mul, zero_add, zero_add] at he1
      by_cases hodd : n % 2 = 1
      · simp only [beq_iff_eq, hodd, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul]
        rw [he1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : i < n / 2 + 1 := Finset.mem_range.mp hi
        have hexp : n - 2 * i = 2 * (n / 2 - i) + 1 := by omega
        have hsub : n / 2 + 1 - 1 - i = n / 2 - i := by omega
        rw [hsub, hexp]
        push_cast
        have h16 : (16 : ZMod M) ^ (n / 2 - i) * (4 : ZMod M) = (4 : ZMod M) ^ (2 * (n / 2 - i) + 1) := by
          rw [pow_succ, pow_mul]; norm_num
        rw [mul_assoc, h16]
        ring
      · simp only [beq_iff_eq, hodd, ↓reduceIte]
        rw [he1]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : i < n / 2 + 1 := Finset.mem_range.mp hi
        have hexp : n - 2 * i = 2 * (n / 2 - i) := by omega
        have hsub : n / 2 + 1 - 1 - i = n / 2 - i := by omega
        rw [hsub, hexp]
        push_cast
        have h16 : (16 : ZMod M) ^ (n / 2 - i) = (4 : ZMod M) ^ (2 * (n / 2 - i)) := by
          rw [pow_mul]; norm_num
        rw [h16]
        ring
    have ht1m1_eq : (res.2.1 : ZMod M) = (T n 1 (-1) : ZMod M) := by
      rw [T_eq_sum n 1 (-1), Int.cast_sum, hcb'_len] at *
      rw [he2]
      simp only [Nat.cast_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    have han_eq : (res.2.2 : ZMod M) =
        ((∑ k ∈ Finset.range (n + 1),
            (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 : ℤ) : ZMod M) := by
      rw [rhs_inner_eq n, Int.cast_sum, he3, hcb'_len]
      simp only [Nat.cast_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    set t41 := if n % 2 == 1 then (res.1 * 4) % M else res.1
    set u := (t41 * ((res.2.1 * res.2.1) % M)) % M
    have hu_eq : (u : ZMod M) = (U n : ZMod M) := by
      dsimp only [u, U]
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ht41_eq, ht1m1_eq]
      push_cast
      ring
    set neg50 := (M - 50 % M) % M
    have hneg50 : (neg50 : ZMod M) = (-50 : ZMod M) := by
      dsimp only [neg50]
      simpa using zmod_cast_sub_mod_mod M 50 hMpos
    set lhs' := (lhs * neg50 + u) % M
    have hlhs' : (lhs' : ZMod M) =
        ∑ k ∈ Finset.range (n + 1), (U k : ZMod M) * (-50 : ZMod M) ^ (n + 1 - 1 - k) := by
      dsimp only [lhs']
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, hlhs, hneg50, hu_eq,
        Finset.sum_range_succ, Finset.sum_mul]
      have hlast : n + 1 - 1 - n = 0 := by omega
      rw [hlast, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hexp : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
      rw [hexp, pow_succ, mul_assoc]
    set rhs' := (rhs + res.2.2) % M
    have hrhs' : (rhs' : ZMod M) =
        ∑ m ∈ Finset.range (n + 1),
          ((∑ k ∈ Finset.range (m + 1),
              (-4 : ℤ) ^ k * (m.choose k : ℤ) ^ 2 * ((m - k).choose k : ℤ) ^ 2 : ℤ) : ZMod M) := by
      dsimp only [rhs']
      rw [ZMod.natCast_mod, Nat.cast_add, hrhs, han_eq]
      symm
      exact Finset.sum_range_succ _ n
    set pow50' := if n == 0 then 1 % M else (pow50 * neg50) % M
    have hpow' : (n + 1 = 0) ∨ (pow50' : ZMod M) = (-50 : ZMod M) ^ (n + 1 - 1) := by
      right
      dsimp only [pow50']
      by_cases hn0 : n = 0
      · subst hn0; simp [ZMod.natCast_mod]
      · simp only [beq_iff_eq, hn0, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, hneg50]
        rcases hpow with h0 | hp_eq
        · exact absurd h0 hn0
        · rw [hp_eq]
          have hexp : n + 1 - 1 = (n - 1) + 1 := by omega
          rw [hexp, pow_succ]
    rcases nextRow_spec M n row hrowlen hrowget with ⟨hnxtlen, hnxtget⟩
    have hcblen' : cb'.length = (n + 1 + 1) / 2 := by omega
    have hrun' : runLoop M rem (n + 1) (nextRow M row) cb' lhs' rhs' pow50' = true := by
      unfold runLoop at hrun
      exact hrun
    have hres := runLoop_spec p hp rem (n + 1) (nextRow M row) cb' lhs' rhs' pow50'
      hnxtlen hnxtget hcblen' hcb'_get hlhs' hrhs' hpow' hrun' (by omega)
    have hadd : n + 1 + rem = n + (rem + 1) := by omega
    rwa [hadd] at hres

private def checkPrime (p : ℕ) : Bool :=
  runLoop (p * p) p 0 [1 % (p * p)] [] 0 0 1

private lemma checkPrime_sound {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) (hchk : checkPrime p = true) :
    CongSq (S0 (-50) p)
      ((∑ n ∈ Finset.range p, ∑ k ∈ Finset.range (n + 1),
          (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 : ℤ) : ℚ) p := by
  unfold checkPrime at hchk
  have hmod := runLoop_spec p hp5 p 0 [1 % (p * p)] [] 0 0 1
    rfl (fun j hj => by rw [show j = 0 by omega]; simp)
    rfl (fun i hi => by simp at hi)
    (by simp) (by simp) (Or.inl rfl) hchk (by omega)
  simp only [zero_add] at hmod
  set L : ℤ := ∑ k ∈ Finset.range p, U k * (-50 : ℤ) ^ (p - 1 - k)
  set R : ℤ := ∑ m ∈ Finset.range p, ∑ k ∈ Finset.range (m + 1),
    (-4 : ℤ) ^ k * (m.choose k : ℤ) ^ 2 * ((m - k).choose k : ℤ) ^ 2
  set D : ℤ := (-50 : ℤ) ^ (p - 1)
  have hzmod : ((L - R * D : ℤ) : ZMod (p * p)) = 0 := by
    rw [Int.cast_sub, sub_eq_zero]
    have hL : (L : ZMod (p * p)) =
        ∑ k ∈ Finset.range p, (U k : ZMod (p * p)) * (-50 : ZMod (p * p)) ^ (p - 1 - k) := by
      dsimp only [L]; push_cast; rfl
    have hRD : ((R * D : ℤ) : ZMod (p * p)) =
        (∑ m ∈ Finset.range p,
          ((∑ k ∈ Finset.range (m + 1),
              (-4 : ℤ) ^ k * (m.choose k : ℤ) ^ 2 * ((m - k).choose k : ℤ) ^ 2 : ℤ) : ZMod (p * p))) *
        (-50 : ZMod (p * p)) ^ (p - 1) := by
      dsimp only [R, D]; push_cast; rfl
    rw [hL, hRD]
    exact hmod
  have hdvd : ((p * p : ℕ) : ℤ) ∣ L - R * D :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (L - R * D) (p * p)).mp hzmod
  rcases hdvd with ⟨q, hq⟩
  refine ⟨(q : ℚ) / (D : ℚ), ?_, ?_⟩
  · have hD0 : (D : ℚ) ≠ 0 := by
      dsimp only [D]
      push_cast
      exact pow_ne_zero _ (by norm_num)
    have hS0 : S0 (-50) p = (L : ℚ) / (D : ℚ) := by
      unfold S0
      rw [eq_div_iff hD0, Finset.sum_mul]
      dsimp only [L, D]
      push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkp : k < p := Finset.mem_range.mp hk
      have h50 : (-50 : ℚ) ≠ 0 := by norm_num
      have hexp : p - 1 = k + (p - 1 - k) := by omega
      rw [hexp, pow_add]
      have hsub : k + (p - 1 - k) - k = p - 1 - k := by omega
      rw [hsub]
      field_simp
    rw [hS0, div_sub' hD0, mul_comm (D : ℚ) (R : ℚ)]
    have hq_rat : (L : ℚ) - (R : ℚ) * (D : ℚ) = (p : ℚ) ^ 2 * (q : ℚ) := by
      have h1 : (L - R * D : ℤ) = ((p : ℤ) ^ 2) * q := by
        simpa [sq] using hq
      exact_mod_cast h1
    rw [hq_rat]
    ring
  · have hcop50 : Nat.Coprime 50 p := by
      have hndvd : ¬ p ∣ 50 := by
        intro h
        have hle : p ≤ 50 := Nat.le_of_dvd (by omega) h
        have hfac : p ∣ 2 * 5 * 5 := h
        rcases hp.dvd_mul.mp hfac with h25 | h5
        · rcases hp.dvd_mul.mp h25 with h2 | h5'
          · have := Nat.le_of_dvd (by omega) h2; omega
          · have := Nat.le_of_dvd (by omega) h5'; omega
        · have := Nat.le_of_dvd (by omega) h5; omega
      exact (hp.coprime_iff_not_dvd.mpr hndvd).symm
    have hDabs : D.natAbs = 50 ^ (p - 1) := by
      dsimp only [D]
      rw [Int.natAbs_pow]
      norm_num
    have hcopD : Nat.Coprime D.natAbs p := by
      rw [hDabs]
      exact hcop50.pow_left (p - 1)
    have hden_dvd : ((q : ℚ) / (D : ℚ)).den ∣ D.natAbs := by
      have heq : (q : ℚ) / (D : ℚ) = Rat.divInt q D := by
        rw [Rat.divInt_eq_div]
      rw [heq]
      exact Int.natCast_dvd.mp (Rat.den_dvd q D)
    exact hcopD.coprime_dvd_left hden_dvd

private def primes1 : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149]

private def primes2 : List ℕ :=
  [151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229]

private def primes3 : List ℕ :=
  [233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

private lemma check_primes1 : primes1.all checkPrime = true := by decide +kernel
private lemma check_primes2 : primes2.all checkPrime = true := by decide +kernel
private lemma check_primes3 : primes3.all checkPrime = true := by decide +kernel

private lemma mem_primes_all (p : ℕ) (hp300 : p ≤ 300) (hp : p.Prime) (hp5 : 5 < p) :
    p ∈ primes1 ++ primes2 ++ primes3 := by
  have hall : ∀ n < 301, (5 < n ∧ n.Prime) → n ∈ primes1 ++ primes2 ++ primes3 := by decide +kernel
  exact hall p (by omega) ⟨hp5, hp⟩

theorem OMA.solution : OMA.R_oeis_a329073_R1_H4_R1_H2_R1.H1 := by
  intro p hp300 hp hp5
  have hmem := mem_primes_all p hp300 hp hp5
  have hchk : checkPrime p = true := by
    simp only [List.mem_append] at hmem
    rcases hmem with (h1 | h2) | h3
    · exact List.all_eq_true.mp check_primes1 p h1
    · exact List.all_eq_true.mp check_primes2 p h2
    · exact List.all_eq_true.mp check_primes3 p h3
  exact checkPrime_sound hp hp5 hchk
