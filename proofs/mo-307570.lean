import OMAStatements.S_mo_307570

open OMA.S_mo_307570

namespace O271C

variable {V : Type} [AddCommGroup V]

theorem sgn (a b : ℕ) : (-1 : ℤ) ^ (a + 2 * b) = (-1) ^ a := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

theorem expand (S : PreLieSystem V) (m n q : ℕ) (f g h : V) :
    gcomp S (m + n) q (gcomp S m n f g) h =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + n + 1),
        ((-1 : ℤ) ^ (i * n + j * q)) • S.comp j (S.comp i f g) h := by
  unfold gcomp
  have e : ∀ j, S.comp j (∑ i ∈ Finset.range (m + 1), ((-1 : ℤ) ^ (i * n)) • S.comp i f g) h =
      ∑ i ∈ Finset.range (m + 1), ((-1 : ℤ) ^ (i * n)) • S.comp j (S.comp i f g) h := by
    intro j
    show ((S.comp j).flip h) _ = _
    rw [map_sum]
    simp only [map_zsmul]
    rfl
  simp only [e, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add, mul_comm]

theorem expand_right (S : PreLieSystem V) (m n q : ℕ) (f g h : V) :
    gcomp S m (n + q) f (gcomp S n q g h) =
      ∑ i ∈ Finset.range (m + 1), ∑ y ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ (i * (n + q) + y * q)) • S.comp i f (S.comp y g h) := by
  unfold gcomp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_zsmul, smul_smul, pow_add]

theorem split (F : ℕ → V) (m n i : ℕ) (hi : i ≤ m) :
    ∑ j ∈ Finset.range (m + n + 1), F j =
      ∑ j ∈ Finset.range i, F j + ∑ y ∈ Finset.range (n + 1), F (i + y) +
        ∑ j ∈ Finset.Ico (i + n + 1) (m + n + 1), F j := by
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive F (Nat.zero_le (i + n + 1)) (show i + n + 1 ≤ m + n + 1 by omega),
    ← Finset.sum_Ico_consecutive F (Nat.zero_le i) (show i ≤ i + n + 1 by omega),
    Finset.sum_Ico_eq_sum_range F i (i + n + 1), show i + n + 1 - i = n + 1 by omega]

theorem ident (S : PreLieSystem V) (m n q : ℕ) (f g h : V)
    (hf : f ∈ S.hom m) (hg : g ∈ S.hom n) (hh : h ∈ S.hom q) :
    gcomp S (m + n) q (gcomp S m n f g) h =
        gcomp S m (n + q) f (gcomp S n q g h) + brace S m n q f g h +
          ((-1 : ℤ) ^ (n * q)) • brace S m q n f h g := by
  rw [expand]
  rw [Finset.sum_congr rfl (fun i hi => split
    (fun j => ((-1 : ℤ) ^ (i * n + j * q)) • S.comp j (S.comp i f g) h) m n i
    (by rw [Finset.mem_range] at hi; omega))]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hB : ∑ i ∈ Finset.range (m + 1), ∑ y ∈ Finset.range (n + 1),
      ((-1 : ℤ) ^ (i * n + (i + y) * q)) • S.comp (i + y) (S.comp i f g) h =
      gcomp S m (n + q) f (gcomp S n q g h) := by
    rw [expand_right]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_range] at hi hy
    rw [S.sequential m n q i (i + y) f g h hf hg hh (by omega) (by omega) (by omega),
      show i + y - i = y by omega, show i * n + (i + y) * q = i * (n + q) + y * q by ring]
  have hA : ∑ i ∈ Finset.range (m + 1), ∑ x ∈ Finset.range i,
      ((-1 : ℤ) ^ (i * n + x * q)) • S.comp x (S.comp i f g) h =
      ((-1 : ℤ) ^ (n * q)) • brace S m q n f h g := by
    calc ∑ i ∈ Finset.range (m + 1), ∑ x ∈ Finset.range i,
          ((-1 : ℤ) ^ (i * n + x * q)) • S.comp x (S.comp i f g) h
        = ∑ i ∈ Finset.range (m + 1), ∑ x ∈ Finset.range i,
          ((-1 : ℤ) ^ (i * n + x * q)) • S.comp (i + q) (S.comp x f h) g := by
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mem_range] at hi hx
          rw [S.parallel m n q i x f g h hf hg hh hx (by omega)]
      _ = ∑ x ∈ Finset.range (m + 1), ∑ i ∈ Finset.Ico (x + 1) (m + 1),
          ((-1 : ℤ) ^ (i * n + x * q)) • S.comp (i + q) (S.comp x f h) g := by
          apply Finset.sum_comm'
          intro i x
          simp only [Finset.mem_range, Finset.mem_Ico]
          omega
      _ = ((-1 : ℤ) ^ (n * q)) • brace S m q n f h g := by
          unfold brace
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [show x + q + 1 = x + 1 + q by ring, show m + q + 1 = m + 1 + q by ring,
            ← Finset.sum_Ico_add' (fun j => ((-1 : ℤ) ^ (x * q + j * n)) •
              S.comp j (S.comp x f h) g) (x + 1) (m + 1) q, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [smul_smul, ← pow_add,
            show n * q + (x * q + (i + q) * n) = (i * n + x * q) + 2 * (n * q) by ring, sgn]
  have hC : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.Ico (i + n + 1) (m + n + 1),
      ((-1 : ℤ) ^ (i * n + j * q)) • S.comp j (S.comp i f g) h = brace S m n q f g h := rfl
  rw [hA, hB, hC]
  abel

end O271C

open O271C in
theorem OMA.solution : type_of% @OMA.S_mo_307570.main := by
  intro V _ S m n q f g h hf hg hh
  refine ⟨ident S m n q f g h hf hg hh, ?_⟩
  rw [ident S m n q f g h hf hg hh, ident S m q n f h g hf hh hg, mul_comm q n]
  have hss : (-1 : ℤ) ^ (n * q) * (-1 : ℤ) ^ (n * q) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  simp only [smul_sub, smul_add, smul_smul, hss, one_smul]
  abel
