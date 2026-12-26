import OMAReductions.R_arxiv_2307_09736_R1_H1_R1_H1_R1

/-
Proof of `arxiv-2307.09736.R1.H1.R1.H1.R1.H1`:
For every `n ≤ 300` with `n ≡ 1 (mod 4)` not covered by powers of 2, prime
powers `q ≡ 1 (mod 4)`, or Paley-II orders `2^a (q + 1)` within `[n, n+3]`,
there exists a symmetric `n × n` matrix over `{-1, 1}` whose distinct rows have
inner product of absolute value at most `3`.

Only 9 values `n ≤ 300` survive the hypotheses:
`n ∈ {65, 85, 129, 133, 153, 185, 209, 261, 265}`,
with `n + 3 ∈ {68, 88, 132, 136, 156, 188, 212, 264, 268}`.
Deleting 3 rows and columns from a symmetric Hadamard matrix of order `n + 3`
yields a symmetric `n × n` `±1` matrix with all off-diagonal inner products in
`[-3, 3]`.

We construct all 9 symmetric Hadamard matrices from 7 Propus difference triples
`(A, B, D)` over `ZMod v` (with `A` symmetric and `PAF_A + 2*PAF_B + PAF_D = 0`)
for `v ∈ {11, 17, 33, 39, 47, 53, 67}`, together with Kronecker doubling
`H_2 ⊗ H_m` for `88 = 2*44`, `136 = 2*68`, `264 = 2*132`.

Sources for published Propus difference families used as verified bitmasks:
- `v = 33`: Balonin, Balonin, Dokovic, Karbovskiy, Sergeev, arXiv:1708.05098
- `v = 47, 53`: Balonin, Dokovic, Karbovskiy, arXiv:1710.03037
- `v = 67`: Balonin, Dokovic, arXiv:1803.08787
-/

namespace OMA.P_arxiv_2307_09736_R1_H1_R1_H1_R1_H1

open scoped BigOperators

private def SymmHadamard (m : ℕ) : Prop :=
  ∃ M : Matrix (Fin m) (Fin m) ℤ,
    M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k : Fin m, M i k * M j k = 0

/- Section 1: Deleting up to 3 rows/columns from a symmetric Hadamard matrix. -/

private theorem exists_of_symmHadamard {n m : ℕ} (hnm : n ≤ m) (hmn : m ≤ n + 3)
    (hM : SymmHadamard m) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → |∑ k : Fin n, H i k * H j k| ≤ (3 : ℤ) := by
  obtain ⟨M, hsym, hpm, horth⟩ := hM
  set d := m - n
  have hnd : n + d = m := Nat.add_sub_cancel' hnm
  let e : Fin (n + d) ≃ Fin m := finCongr hnd
  let H : Matrix (Fin n) (Fin n) ℤ := fun i j =>
    M (e (Fin.castAdd d i)) (e (Fin.castAdd d j))
  refine ⟨H, ?_, fun i j => hpm _ _, ?_⟩
  · ext i j
    exact hsym.apply (e (Fin.castAdd d i)) (e (Fin.castAdd d j))
  · intro i j hij
    have hij' : e (Fin.castAdd d i) ≠ e (Fin.castAdd d j) := by
      intro heq
      exact hij (Fin.castAdd_injective n d (e.injective heq))
    have hzero : ∑ k : Fin m, M (e (Fin.castAdd d i)) k * M (e (Fin.castAdd d j)) k = 0 :=
      horth _ _ hij'
    rw [← Equiv.sum_comp e, Fin.sum_univ_add] at hzero
    have hsum : ∑ k : Fin n, H i k * H j k =
        -(∑ k : Fin d, M (e (Fin.castAdd d i)) (e (Fin.natAdd n k)) *
          M (e (Fin.castAdd d j)) (e (Fin.natAdd n k))) := by
      linarith
    rw [hsum, abs_neg]
    calc |∑ k : Fin d, M (e (Fin.castAdd d i)) (e (Fin.natAdd n k)) *
            M (e (Fin.castAdd d j)) (e (Fin.natAdd n k))|
        ≤ ∑ k : Fin d, |M (e (Fin.castAdd d i)) (e (Fin.natAdd n k)) *
            M (e (Fin.castAdd d j)) (e (Fin.natAdd n k))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin d, (1 : ℤ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rcases hpm (e (Fin.castAdd d i)) (e (Fin.natAdd n k)) with h1 | h1 <;>
            rcases hpm (e (Fin.castAdd d j)) (e (Fin.natAdd n k)) with h2 | h2 <;>
            simp [h1, h2]
      _ = (d : ℤ) := by simp
      _ ≤ 3 := by omega

/- Section 2: Doubling a symmetric Hadamard matrix via `H_2 ⊗ M`. -/

private def h2 (a b : Fin 2) : ℤ :=
  if a = 1 ∧ b = 1 then -1 else 1

private theorem symmHadamard_double {m : ℕ} (hM : SymmHadamard m) :
    SymmHadamard (2 * m) := by
  obtain ⟨M, hsym, hpm, horth⟩ := hM
  let e : Fin 2 × Fin m ≃ Fin (2 * m) := finProdFinEquiv
  let H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ := fun x y =>
    h2 (e.symm x).1 (e.symm y).1 * M (e.symm x).2 (e.symm y).2
  refine ⟨H, ?_, ?_, ?_⟩
  · ext x y
    change H y x = H x y
    simp only [H, h2, and_comm, hsym.apply]
  · intro x y
    simp only [H, h2]
    split_ifs <;> rcases hpm (e.symm x).2 (e.symm y).2 with h | h <;> simp [h]
  · intro x y hxy
    have hxy' : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
    rw [← Equiv.sum_comp e]
    simp only [H, Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have hfac : ∑ a : Fin 2, ∑ b : Fin m,
        (h2 (e.symm x).1 a * M (e.symm x).2 b) * (h2 (e.symm y).1 a * M (e.symm y).2 b) =
        (∑ a : Fin 2, h2 (e.symm x).1 a * h2 (e.symm y).1 a) *
        (∑ b : Fin m, M (e.symm x).2 b * M (e.symm y).2 b) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hfac]
    by_cases h1 : (e.symm x).1 = (e.symm y).1
    · have h2ne : (e.symm x).2 ≠ (e.symm y).2 := fun h2eq =>
        hxy' (Prod.ext h1 h2eq)
      rw [horth _ _ h2ne, mul_zero]
    · have hzero2 : ∑ a : Fin 2, h2 (e.symm x).1 a * h2 (e.symm y).1 a = 0 := by
        revert h1
        generalize (e.symm x).1 = u
        generalize (e.symm y).1 = v
        fin_cases u <;> fin_cases v <;> decide
      rw [hzero2, zero_mul]

/- Section 3: Propus construction of symmetric Hadamard matrices of order `4v`. -/

private def bitSign (mask i : ℕ) : ℤ :=
  if mask.testBit i then -1 else 1

private def pafFold (mask v s : ℕ) : ℤ :=
  (List.range v).foldl
    (fun acc i => acc + bitSign mask i * bitSign mask ((i + s) % v)) 0

private def checkPropus (v ma mb md : ℕ) : Bool :=
  (List.range v).all (fun i => ma.testBit i == ma.testBit ((v - i) % v)) &&
  (List.range (v - 1)).all (fun s =>
    pafFold ma v (s + 1) + 2 * pafFold mb v (s + 1) + pafFold md v (s + 1) == 0)

private theorem foldl_add_list {α : Type} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private theorem list_sum_range_eq (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private theorem pafFold_eq_sum {v : ℕ} [NeZero v] (mask : ℕ) (s : ZMod v) :
    pafFold mask v s.val =
      ∑ k : ZMod v, bitSign mask k.val * bitSign mask (k + s).val := by
  unfold pafFold
  rw [foldl_add_list, zero_add, list_sum_range_eq]
  rw [← Equiv.sum_comp (ZMod.finEquiv v).toEquiv]
  have hcast : ∀ k : Fin v, (ZMod.finEquiv v).toEquiv k = (k.val : ZMod v) := by
    intro k
    apply ZMod.val_injective v
    rw [ZMod.val_natCast_of_lt k.isLt]
    cases v with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ n => rfl
  simp_rw [hcast]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    bitSign mask (i : ZMod v).val * bitSign mask ((i : ZMod v) + s).val) v]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiv : i < v := Finset.mem_range.mp hi
  have hval : (i : ZMod v).val = i := ZMod.val_natCast_of_lt hiv
  have hadd : ((i : ZMod v) + s).val = (i + s.val) % v := by
    rw [ZMod.val_add, hval]
  rw [hval, hadd]

private theorem sum_shift_sub {v : ℕ} [NeZero v] (f g : ZMod v → ℤ) (i j : ZMod v) :
    ∑ k : ZMod v, f (k - i) * g (k - j) = ∑ k : ZMod v, f k * g (k + (i - j)) := by
  rw [← Equiv.sum_comp (Equiv.addRight i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  change f ((k + i) - i) * g ((k + i) - j) = f k * g (k + (i - j))
  congr 1 <;> ring_nf

private theorem sum_shift_neg {v : ℕ} [NeZero v] (f g : ZMod v → ℤ) (i j : ZMod v) :
    ∑ k : ZMod v, f (-i - k) * g (-j - k) = ∑ k : ZMod v, f k * g (k + (i - j)) := by
  rw [← Equiv.sum_comp (Equiv.subLeft (-i))]
  refine Finset.sum_congr rfl fun k _ => ?_
  change f (-i - (-i - k)) * g (-j - (-i - k)) = f k * g (k + (i - j))
  congr 1 <;> ring_nf

private theorem sum_shift_add {v : ℕ} [NeZero v] (f g : ZMod v → ℤ) (i j : ZMod v) :
    ∑ k : ZMod v, f (i + k) * g (j + k) = ∑ k : ZMod v, f k * g (k + (j - i)) := by
  rw [← Equiv.sum_comp (Equiv.subRight i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  change f (i + (k - i)) * g (j + (k - i)) = f k * g (k + (j - i))
  congr 1 <;> ring_nf

private theorem sum_paf_neg {v : ℕ} [NeZero v] (f : ZMod v → ℤ) (s : ZMod v) :
    ∑ k : ZMod v, f k * f (k + (-s)) = ∑ k : ZMod v, f k * f (k + s) := by
  rw [← Equiv.sum_comp (Equiv.addRight s)]
  refine Finset.sum_congr rfl fun k _ => ?_
  change f (k + s) * f ((k + s) + (-s)) = f k * f (k + s)
  rw [mul_comm]
  congr 2
  ring

private theorem sum_cross_circ_back {v : ℕ} [NeZero v] (a b : ZMod v → ℤ)
    (i j : ZMod v) :
    ∑ k : ZMod v, a (k - i) * b (-j - k) = ∑ k : ZMod v, b (-i - k) * a (k - j) := by
  rw [← Equiv.sum_comp (Equiv.addRight (i - j))]
  refine Finset.sum_congr rfl fun k _ => ?_
  change a ((k + (i - j)) - i) * b (-j - (k + (i - j))) = b (-i - k) * a (k - j)
  rw [mul_comm]
  have h1 : k + (i - j) - i = k - j := by ring
  have h2 : -j - (k + (i - j)) = -i - k := by ring
  rw [h1, h2]

private theorem sum_cross_circ_backT {v : ℕ} [NeZero v] (a b : ZMod v → ℤ)
    (i j : ZMod v) :
    ∑ k : ZMod v, a (k - i) * b (j + k) = ∑ k : ZMod v, b (i + k) * a (k - j) := by
  rw [← Equiv.sum_comp (Equiv.addRight (i - j))]
  refine Finset.sum_congr rfl fun k _ => ?_
  change a ((k + (i - j)) - i) * b (j + (k + (i - j))) = b (i + k) * a (k - j)
  rw [mul_comm]
  have h1 : k + (i - j) - i = k - j := by ring
  have h2 : j + (k + (i - j)) = i + k := by ring
  rw [h1, h2]

private theorem sum_cross_back_backT {v : ℕ} [NeZero v] (b d : ZMod v → ℤ) (i j : ZMod v) :
    ∑ k : ZMod v, b (-i - k) * d (j + k) = ∑ k : ZMod v, d (-i - k) * b (j + k) := by
  rw [← Equiv.sum_comp (Equiv.subLeft (-i - j))]
  refine Finset.sum_congr rfl fun k _ => ?_
  change b (-i - (-i - j - k)) * d (j + (-i - j - k)) = d (-i - k) * b (j + k)
  rw [mul_comm]
  have h1 : -i - (-i - j - k) = j + k := by ring
  have h2 : j + (-i - j - k) = -i - k := by ring
  rw [h1, h2]

private theorem sum_cross_add_neg {v : ℕ} [NeZero v] (f g : ZMod v → ℤ) (i j : ZMod v) :
    ∑ k : ZMod v, f (i + k) * g (j + k) = ∑ k : ZMod v, g (-i - k) * f (-j - k) := by
  rw [sum_shift_add, sum_shift_neg]
  rw [← Equiv.sum_comp (Equiv.addRight (i - j))]
  refine Finset.sum_congr rfl fun k _ => ?_
  change f (k + (i - j)) * g ((k + (i - j)) + (j - i)) = g k * f (k + (i - j))
  rw [mul_comm]
  congr 2
  ring

private theorem symmHadamard_of_propus {v : ℕ} [NeZero v] (ma mb md : ℕ)
    (hchk : checkPropus v ma mb md = true) : SymmHadamard (4 * v) := by
  unfold checkPropus at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
  obtain ⟨hsymA_b, hpaf_b⟩ := hchk
  let a : ZMod v → ℤ := fun x => bitSign ma x.val
  let b : ZMod v → ℤ := fun x => bitSign mb x.val
  let d : ZMod v → ℤ := fun x => bitSign md x.val
  have hasym : ∀ x : ZMod v, a (-x) = a x := by
    intro x
    simp only [a, bitSign]
    have hxv : x.val < v := x.val_lt
    have hbit := hsymA_b x.val hxv
    have hneg : (-x).val = (v - x.val) % v := ZMod.neg_val' x
    rw [hneg, ← hbit]
  have hpaf : ∀ s : ZMod v, s ≠ 0 →
      (∑ k : ZMod v, a k * a (k + s)) +
      2 * (∑ k : ZMod v, b k * b (k + s)) +
      (∑ k : ZMod v, d k * d (k + s)) = 0 := by
    intro s hs
    have hspos : 0 < s.val := Nat.pos_of_ne_zero (fun h => hs ((ZMod.val_eq_zero s).mp h))
    have hslt : s.val - 1 < v - 1 := by have := s.val_lt; omega
    have h0 := hpaf_b (s.val - 1) hslt
    have hss : s.val - 1 + 1 = s.val := by omega
    rw [hss] at h0
    rw [pafFold_eq_sum ma s, pafFold_eq_sum mb s, pafFold_eq_sum md s] at h0
    exact h0
  let Bmat : Matrix (Fin 4 × ZMod v) (Fin 4 × ZMod v) ℤ := fun x y =>
    match x.1, y.1 with
    | 0, 0 => a (y.2 - x.2)
    | 0, 1 => b (-x.2 - y.2)
    | 0, 2 => b (-x.2 - y.2)
    | 0, 3 => d (-x.2 - y.2)
    | 1, 0 => b (-x.2 - y.2)
    | 1, 1 => -d (x.2 + y.2)
    | 1, 2 => -a (y.2 - x.2)
    | 1, 3 => b (x.2 + y.2)
    | 2, 0 => b (-x.2 - y.2)
    | 2, 1 => -a (y.2 - x.2)
    | 2, 2 => d (x.2 + y.2)
    | 2, 3 => -b (x.2 + y.2)
    | 3, 0 => d (-x.2 - y.2)
    | 3, 1 => b (x.2 + y.2)
    | 3, 2 => -b (x.2 + y.2)
    | 3, 3 => -a (y.2 - x.2)
  have hBsym : ∀ x y, Bmat y x = Bmat x y := by
    rintro ⟨p1, i⟩ ⟨p2, j⟩
    have ha_swap : a (i - j) = a (j - i) := by rw [← hasym (j - i)]; congr 1; ring
    have hneg_swap : -j - i = -i - j := by ring
    have hadd_swap : j + i = i + j := by ring
    fin_cases p1 <;> fin_cases p2 <;> simp only [Bmat, ha_swap, hneg_swap, hadd_swap]
  have hBpm : ∀ x y, Bmat x y = 1 ∨ Bmat x y = -1 := by
    have hpmSign : ∀ m i, bitSign m i = 1 ∨ bitSign m i = -1 := fun m i => by
      unfold bitSign; split_ifs <;> simp
    have hpmNeg : ∀ x : ℤ, (x = 1 ∨ x = -1) → (-x = 1 ∨ -x = -1) := by
      intro x hx; rcases hx with rfl | rfl <;> simp
    rintro ⟨p1, i⟩ ⟨p2, j⟩
    fin_cases p1 <;> fin_cases p2 <;> simp only [Bmat]
    all_goals first | exact hpmSign _ _ | exact hpmNeg _ (hpmSign _ _)
  have hBorth : ∀ x y, x ≠ y → ∑ z : Fin 4 × ZMod v, Bmat x z * Bmat y z = 0 := by
    rintro ⟨p1, i⟩ ⟨p2, j⟩ hne
    rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    fin_cases p1 <;> fin_cases p2
    · -- (0, 0)
      have hij : i - j ≠ 0 := sub_ne_zero.mpr (fun h => hne (by rw [h]))
      simp only [Bmat, sum_shift_sub, sum_shift_neg]
      have hp := hpaf (i - j) hij
      linarith
    · -- (0, 1)
      simp only [Bmat, mul_neg, Finset.sum_neg_distrib]
      have h1 := sum_cross_circ_back a b i j
      have h2 := sum_cross_back_backT b d i j
      linarith
    · -- (0, 2)
      simp only [Bmat, mul_neg, Finset.sum_neg_distrib]
      have h1 := sum_cross_circ_back a b i j
      have h2 := sum_cross_back_backT b d i j
      linarith
    · -- (0, 3)
      simp only [Bmat, mul_neg, Finset.sum_neg_distrib]
      have h1 := sum_cross_circ_back a d i j
      have h2 := sum_cross_back_backT b b i j
      linarith
    · -- (1, 0)
      simp only [Bmat, neg_mul, Finset.sum_neg_distrib]
      have h1 := sum_cross_circ_back a b j i
      have h2 := sum_cross_back_backT b d j i
      have hs1 : ∑ k : ZMod v, b (-i - k) * a (k - j) = ∑ k : ZMod v, a (k - j) * b (-i - k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs2 : ∑ k : ZMod v, d (i + k) * b (-j - k) = ∑ k : ZMod v, b (-j - k) * d (i + k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs3 : ∑ k : ZMod v, a (k - i) * b (-j - k) = ∑ k : ZMod v, b (-j - k) * a (k - i) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs4 : ∑ k : ZMod v, b (i + k) * d (-j - k) = ∑ k : ZMod v, d (-j - k) * b (i + k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      linarith
    · -- (1, 1)
      have hij : i - j ≠ 0 := sub_ne_zero.mpr (fun h => hne (by rw [h]))
      simp only [Bmat, neg_mul_neg, sum_shift_sub, sum_shift_neg, sum_shift_add]
      have hd : ∑ k : ZMod v, d k * d (k + (j - i)) = ∑ k : ZMod v, d k * d (k + (i - j)) := by
        rw [show j - i = -(i - j) by ring, sum_paf_neg]
      have hb : ∑ k : ZMod v, b k * b (k + (j - i)) = ∑ k : ZMod v, b k * b (k + (i - j)) := by
        rw [show j - i = -(i - j) by ring, sum_paf_neg]
      have hp := hpaf (i - j) hij
      linarith
    · -- (1, 2)
      simp only [Bmat, mul_neg, neg_mul, Finset.sum_neg_distrib]
      have h1 := sum_cross_circ_backT a d i j
      have h2 : ∑ k : ZMod v, d (i + k) * a (k - j) = ∑ k : ZMod v, a (k - i) * d (j + k) := h1.symm
      have h3 : ∑ k : ZMod v, b (-i - k) * b (-j - k) = ∑ k : ZMod v, b k * b (k + (i - j)) :=
        sum_shift_neg b b i j
      have h4 : ∑ k : ZMod v, b (i + k) * b (j + k) = ∑ k : ZMod v, b k * b (k + (j - i)) :=
        sum_shift_add b b i j
      have h5 : ∑ k : ZMod v, b k * b (k + (j - i)) = ∑ k : ZMod v, b k * b (k + (i - j)) := by
        rw [show j - i = -(i - j) by ring, sum_paf_neg]
      linarith
    · -- (1, 3)
      simp only [Bmat, mul_neg, neg_mul, Finset.sum_neg_distrib]
      have h2 := sum_cross_circ_backT a b i j
      have hs1 := sum_cross_add_neg d b i j
      have hs2 : ∑ k : ZMod v, b (i + k) * a (k - j) = ∑ k : ZMod v, a (k - i) * b (j + k) := h2.symm
      linarith
    · -- (2, 0)
      simp only [Bmat, neg_mul, Finset.sum_neg_distrib]
      have h1 := sum_cross_circ_back a b j i
      have h2 := sum_cross_back_backT b d j i
      have hs1 : ∑ k : ZMod v, b (-i - k) * a (k - j) = ∑ k : ZMod v, a (k - j) * b (-i - k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs2 : ∑ k : ZMod v, a (k - i) * b (-j - k) = ∑ k : ZMod v, b (-j - k) * a (k - i) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs3 : ∑ k : ZMod v, d (i + k) * b (-j - k) = ∑ k : ZMod v, b (-j - k) * d (i + k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs4 : ∑ k : ZMod v, b (i + k) * d (-j - k) = ∑ k : ZMod v, d (-j - k) * b (i + k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      linarith
    · -- (2, 1)
      simp only [Bmat, mul_neg, neg_mul, Finset.sum_neg_distrib]
      have h1 := sum_cross_circ_backT a d j i
      have hs1 : ∑ k : ZMod v, a (k - i) * d (j + k) = ∑ k : ZMod v, d (j + k) * a (k - i) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs2 : ∑ k : ZMod v, d (i + k) * a (k - j) = ∑ k : ZMod v, a (k - j) * d (i + k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have h3 : ∑ k : ZMod v, b (-i - k) * b (-j - k) = ∑ k : ZMod v, b k * b (k + (i - j)) :=
        sum_shift_neg b b i j
      have h4 : ∑ k : ZMod v, b (i + k) * b (j + k) = ∑ k : ZMod v, b k * b (k + (j - i)) :=
        sum_shift_add b b i j
      have h5 : ∑ k : ZMod v, b k * b (k + (j - i)) = ∑ k : ZMod v, b k * b (k + (i - j)) := by
        rw [show j - i = -(i - j) by ring, sum_paf_neg]
      linarith
    · -- (2, 2)
      have hij : i - j ≠ 0 := sub_ne_zero.mpr (fun h => hne (by rw [h]))
      simp only [Bmat, neg_mul_neg, sum_shift_sub, sum_shift_neg, sum_shift_add]
      have hd : ∑ k : ZMod v, d k * d (k + (j - i)) = ∑ k : ZMod v, d k * d (k + (i - j)) := by
        rw [show j - i = -(i - j) by ring, sum_paf_neg]
      have hb : ∑ k : ZMod v, b k * b (k + (j - i)) = ∑ k : ZMod v, b k * b (k + (i - j)) := by
        rw [show j - i = -(i - j) by ring, sum_paf_neg]
      have hp := hpaf (i - j) hij
      linarith
    · -- (2, 3)
      simp only [Bmat, mul_neg, neg_mul, Finset.sum_neg_distrib]
      have h2 := sum_cross_circ_backT a b i j
      have hs1 := sum_cross_add_neg d b i j
      linarith
    · -- (3, 0)
      simp only [Bmat, neg_mul, Finset.sum_neg_distrib]
      have h1 := sum_cross_circ_back a d j i
      have hs1 : ∑ k : ZMod v, d (-i - k) * a (k - j) = ∑ k : ZMod v, a (k - j) * d (-i - k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs2 : ∑ k : ZMod v, a (k - i) * d (-j - k) = ∑ k : ZMod v, d (-j - k) * a (k - i) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      linarith
    · -- (3, 1)
      simp only [Bmat, mul_neg, neg_mul, Finset.sum_neg_distrib]
      have h2 := sum_cross_circ_backT a b j i
      have hs1 := sum_cross_add_neg b d i j
      have hs2 : ∑ k : ZMod v, b (i + k) * a (k - j) = ∑ k : ZMod v, a (k - j) * b (i + k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs3 : ∑ k : ZMod v, a (k - i) * b (j + k) = ∑ k : ZMod v, b (j + k) * a (k - i) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      linarith
    · -- (3, 2)
      simp only [Bmat, mul_neg, neg_mul, Finset.sum_neg_distrib]
      have h2 := sum_cross_circ_backT a b j i
      have hs1 := sum_cross_add_neg b d i j
      have hs2 : ∑ k : ZMod v, b (i + k) * a (k - j) = ∑ k : ZMod v, a (k - j) * b (i + k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs3 : ∑ k : ZMod v, a (k - i) * b (j + k) = ∑ k : ZMod v, b (j + k) * a (k - i) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      linarith
    · -- (3, 3)
      have hij : i - j ≠ 0 := sub_ne_zero.mpr (fun h => hne (by rw [h]))
      simp only [Bmat, neg_mul_neg, sum_shift_sub, sum_shift_neg, sum_shift_add]
      have hb : ∑ k : ZMod v, b k * b (k + (j - i)) = ∑ k : ZMod v, b k * b (k + (i - j)) := by
        rw [show j - i = -(i - j) by ring, sum_paf_neg]
      have hp := hpaf (i - j) hij
      linarith
  let e : Fin 4 × ZMod v ≃ Fin (4 * v) :=
    (Equiv.prodCongr (Equiv.refl (Fin 4)) (ZMod.finEquiv v).toEquiv.symm).trans finProdFinEquiv
  refine ⟨fun x y => Bmat (e.symm x) (e.symm y), ?_, fun x y => hBpm _ _, ?_⟩
  · ext x y
    exact hBsym (e.symm x) (e.symm y)
  · intro x y hxy
    rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply]
    exact hBorth (e.symm x) (e.symm y) (fun h => hxy (e.symm.injective h))

/- Section 4: Verified Propus certificates for `v ∈ {11, 17, 33, 39, 47, 53, 67}`. -/

private theorem had_44 : SymmHadamard 44 :=
  symmHadamard_of_propus (v := 11) 1266 1112 1018 (by decide +kernel)

private theorem had_68 : SymmHadamard 68 :=
  symmHadamard_of_propus (v := 17) 120750 42179 6652 (by decide +kernel)

private theorem had_88 : SymmHadamard 88 :=
  symmHadamard_double had_44

private theorem had_132 : SymmHadamard 132 :=
  symmHadamard_of_propus (v := 33) 7049072791 4388189774 4565166130 (by decide +kernel)

private theorem had_136 : SymmHadamard 136 :=
  symmHadamard_double had_68

private theorem had_156 : SymmHadamard 156 :=
  symmHadamard_of_propus (v := 39) 231325842349 165846453128 547300209324 (by decide +kernel)

private theorem had_188 : SymmHadamard 188 :=
  symmHadamard_of_propus (v := 47) 108899495891142 75579949344415 48955590218759 (by decide +kernel)

private theorem had_212 : SymmHadamard 212 :=
  symmHadamard_of_propus (v := 53) 5658852726101515 6564213856406031 4065682484665442 (by decide +kernel)

private theorem had_264 : SymmHadamard 264 :=
  symmHadamard_double had_132

private theorem had_268 : SymmHadamard 268 :=
  symmHadamard_of_propus (v := 67) 80784808594132142178 135830410670804924053 61234474366642895648 (by decide +kernel)

/- Section 5: Elimination of all other `n ≤ 300` with `n % 4 = 1`. -/

private def pp1Mod4 : List (ℕ × ℕ) :=
  [(5, 1), (3, 2), (13, 1), (17, 1), (5, 2), (29, 1), (37, 1), (41, 1), (7, 2), (53, 1),
   (61, 1), (73, 1), (3, 4), (89, 1), (97, 1), (101, 1), (109, 1), (113, 1), (11, 2),
   (5, 3), (137, 1), (149, 1), (157, 1), (13, 2), (173, 1), (181, 1), (193, 1), (197, 1),
   (229, 1), (233, 1), (241, 1), (257, 1), (269, 1), (277, 1), (281, 1), (17, 2), (293, 1)]

private theorem pp1Mod4_valid :
    ∀ pe ∈ pp1Mod4, pe.1.Prime ∧ 1 ≤ pe.2 ∧ pe.1 ^ pe.2 % 4 = 1 := by
  decide +kernel

private def survivingList : List ℕ :=
  [65, 85, 129, 133, 153, 185, 209, 261, 265]

private def isCovered (n : ℕ) : Bool :=
  survivingList.elem n ||
  (List.range 10).any (fun k => n ≤ 2 ^ k && 2 ^ k ≤ n + 3) ||
  pp1Mod4.any (fun pe => n == pe.1 ^ pe.2) ||
  (List.range 9).any (fun a0 =>
    let a := a0 + 1
    pp1Mod4.any (fun pe =>
      let m := 2 ^ a * (pe.1 ^ pe.2 + 1)
      n ≤ m && m ≤ n + 3))

private theorem all_n_covered :
    ∀ n : Fin 301, n.val % 4 = 1 → isCovered n.val = true := by
  decide +kernel

private theorem main_proof : OMA.R_arxiv_2307_09736_R1_H1_R1_H1_R1.H1 := by
  intro n hle _ hmod4 hpow2 hpp hpaley
  have hcov := all_n_covered ⟨n, by omega⟩ hmod4
  unfold isCovered at hcov
  simp only [Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, beq_iff_eq] at hcov
  rcases hcov with ((hsurv | ⟨k, _, hk1, hk2⟩) | ⟨pe, hpe, hneq⟩) | ⟨a0, _, pe, hpe, hm1, hm2⟩
  · simp only [survivingList, List.mem_cons, List.not_mem_nil, or_false] at hsurv
    rcases hsurv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exists_of_symmHadamard (by omega) (by omega) had_68
    · exact exists_of_symmHadamard (by omega) (by omega) had_88
    · exact exists_of_symmHadamard (by omega) (by omega) had_132
    · exact exists_of_symmHadamard (by omega) (by omega) had_136
    · exact exists_of_symmHadamard (by omega) (by omega) had_156
    · exact exists_of_symmHadamard (by omega) (by omega) had_188
    · exact exists_of_symmHadamard (by omega) (by omega) had_212
    · exact exists_of_symmHadamard (by omega) (by omega) had_264
    · exact exists_of_symmHadamard (by omega) (by omega) had_268
  · exact absurd (hpow2 k hk1) (by omega)
  · obtain ⟨hp, he, hpm⟩ := pp1Mod4_valid pe hpe
    exact absurd ⟨pe.1, pe.2, hp, he, hneq, hpm⟩ hpp
  · obtain ⟨hp, he, hpm⟩ := pp1Mod4_valid pe hpe
    exact absurd ⟨a0 + 1, pe.1, pe.2, by omega, hp, he, hpm, hm1, hm2⟩ hpaley

end OMA.P_arxiv_2307_09736_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_2307_09736_R1_H1_R1_H1_R1.H1 :=
  OMA.P_arxiv_2307_09736_R1_H1_R1_H1_R1_H1.main_proof
