import OMAStatements.S_mo_129201

open OMA.S_mo_129201
open scoped BigOperators

private abbrev V (g : ℕ) := (Fin g → ZMod 2) × (Fin g → ZMod 2)

private def headEquiv (g : ℕ) : V (g + 1) ≃ (ZMod 2 × ZMod 2) × V g where
  toFun v := ((v.1 0, v.2 0), (fun i => v.1 i.succ, fun i => v.2 i.succ))
  invFun a := (Fin.cons a.1.1 a.2.1, Fin.cons a.1.2 a.2.2)
  left_inv v := by
    apply Prod.ext <;> funext i <;> refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv a := by simp

private theorem splitQ (g : ℕ) (v : V (g + 1)) :
    arfQ (g + 1) v = (headEquiv g v).1.1 * (headEquiv g v).1.2 +
      arfQ g (headEquiv g v).2 := by
  exact Fin.sum_univ_succ _

private theorem countCard (g : ℕ) (p : ZMod 2) :
    arfCount g p = Fintype.card {v : V g // arfQ g v = p} := by
  simp [arfCount, Fintype.card_subtype]

private theorem countStep (g : ℕ) (p : ZMod 2) :
    arfCount (g + 1) p = 3 * arfCount g p + arfCount g (p - 1) := by
  let e : {v : V (g + 1) // arfQ (g + 1) v = p} ≃
      Σ a : ZMod 2 × ZMod 2, {v : V g // arfQ g v = p - a.1 * a.2} :=
    { toFun := fun v => ⟨(headEquiv g v.1).1, (headEquiv g v.1).2, by
        have h := v.property
        rw [splitQ] at h
        rw [eq_sub_iff_add_eq, add_comm]
        exact h⟩
      invFun := fun a => ⟨(headEquiv g).symm (a.1, a.2.1), by
        rw [splitQ, Equiv.apply_symm_apply, a.2.property]
        abel⟩
      left_inv := fun v => Subtype.ext ((headEquiv g).symm_apply_apply v.1)
      right_inv := by
        intro ⟨a, v⟩
        have h := (headEquiv g).apply_symm_apply (a, v.1)
        simp [h]
        exact heq_of_eq (Subtype.ext rfl) }
  rw [countCard, Fintype.card_congr e, Fintype.card_sigma, Fintype.sum_prod_type]
  simp_rw [← countCard]
  change (∑ a : Fin 2, ∑ b : Fin 2, arfCount g (p - (show ZMod 2 from a) * (show ZMod 2 from b))) = _
  simp only [Fin.sum_univ_two]
  change arfCount g (p - (0 : ZMod 2) * 0) + arfCount g (p - (0 : ZMod 2) * 1) +
    (arfCount g (p - (1 : ZMod 2) * 0) + arfCount g (p - (1 : ZMod 2) * 1)) = _
  simp only [zero_mul, mul_zero, one_mul, sub_zero]
  ring

private theorem zeroCount : arfCount 0 0 = 1 ∧ arfCount 0 1 = 0 := by
  constructor
  · rw [countCard]
    simp [arfQ]
  · rw [countCard]
    simp [arfQ]

private theorem counts (n : ℕ) :
    arfCount (n + 1) 0 = 2 ^ n * (2 ^ (n + 1) + 1) ∧
    arfCount (n + 1) 1 = 2 ^ n * (2 ^ (n + 1) - 1) := by
  have hz : (0 : ZMod 2) - 1 = 1 := by decide
  induction n with
  | zero =>
    rw [countStep 0 0, countStep 0 1, hz, sub_self]
    norm_num [zeroCount.1, zeroCount.2]
  | succ n ih =>
    rw [countStep (n + 1) 0, countStep (n + 1) 1, hz, sub_self, ih.1, ih.2]
    have hp : 1 ≤ (2 : ℕ) ^ (n + 1) := Nat.succ_le_of_lt (by positivity)
    have hs : 1 ≤ (2 : ℕ) ^ (n + 1 + 1) := Nat.succ_le_of_lt (by positivity)
    constructor <;> zify [hp, hs] <;>
      simp only [pow_succ (2 : ℤ) (n + 1), pow_succ (2 : ℤ) n] <;> ring

private theorem allCounts (g : ℕ) (hg : 1 ≤ g) :
    arfCount g 0 = 2 ^ (g - 1) * (2 ^ g + 1) ∧
    arfCount g 1 = 2 ^ (g - 1) * (2 ^ g - 1) ∧
    arfCount g 0 + arfCount g 1 = 2 ^ (2 * g) ∧
    (arfCount g 0 : ℤ) - (arfCount g 1 : ℤ) = (2 : ℤ) ^ g := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
  have h := counts n
  simp only [Nat.succ_sub_one]
  have hp : 1 ≤ (2 : ℕ) ^ (n + 1) := Nat.succ_le_of_lt (by positivity)
  refine ⟨h.1, h.2, ?_, ?_⟩
  · change arfCount (n + 1) 0 + arfCount (n + 1) 1 = 2 ^ (2 * (n + 1))
    rw [h.1, h.2, show 2 * (n + 1) = (n + 1) + (n + 1) by omega,
      pow_add 2 (n + 1) (n + 1)]
    zify [hp]
    simp only [pow_succ (2 : ℤ) n]
    ring
  · change (arfCount (n + 1) 0 : ℤ) - (arfCount (n + 1) 1 : ℤ) = (2 : ℤ) ^ (n + 1)
    rw [h.1, h.2]
    push_cast [Nat.cast_sub hp]
    simp only [pow_succ (2 : ℤ) n]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_129201.main := by
  refine ⟨allCounts, ?_, ?_⟩
  · norm_num [(counts 0).1, (counts 0).2, (counts 1).1, (counts 1).2,
      (counts 2).1, (counts 2).2, (counts 3).1, (counts 3).2]
  · intro g v w
    simp only [arfQ, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
