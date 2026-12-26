import OMAReductions.R_arxiv_1806_07720_R1

-- Reduction arxiv-1806.07720.R1.H2.R1 of step arxiv-1806.07720.R1.H2
-- Credit: @v3ai

/-!
# Off-diagonal loose cycles: the lower bound is proved, the upper bound is split by uniformity

The step asks, for `3 ≤ k` and `3 ≤ m < n`, that `(k - 1) n + ⌊(m - 1) / 2⌋` is the least `N`
with `RamseyProp k n m N`. This file proves the lower half for every `k ≥ 3`, `n ≥ 1`, `m ≥ 1`
(`lower_bound`, the standard two-block colouring of Gyárfás, Sárközy and Szemerédi), so only
the upper bound `RamseyProp k n m ((k - 1) n + ⌊(m - 1) / 2⌋)` remains. It is split along the
literature:
* `H1`: `k = 3` (3-uniform loose cycles, reported as settled in the literature);
* `H2`: `k = 4` with `n > m` (4-uniform loose cycles, reported as settled in the literature);
* `H3`: `k ≥ 5`, the open part (arXiv:1806.07720 treats `k = 5` for large `n`).
-/

namespace OMA.R_arxiv_1806_07720_R1_H2_R1

open OMA.S_arxiv_1806_07720

/-- Two edges of a loose cycle that share a position are consecutive, and the shared
position is the last vertex of one and the first vertex of the other. -/
theorem shared_position {c m i i' j j' : ℕ} (hc : 2 ≤ c) (hi : i < m) (hi' : i' < m)
    (hj : j ≤ c) (hj' : j' ≤ c) (hne : i ≠ i')
    (h : (i * c + j) % (c * m) = (i' * c + j') % (c * m)) :
    (j = 0 ∧ j' = c) ∨ (j = c ∧ j' = 0) := by
  have bound : ∀ a b : ℕ, a < m → b ≤ c → a * c + b ≤ c * m := by
    intro a b ha hb
    have : (a + 1) * c ≤ m * c := Nat.mul_le_mul_right c ha
    nlinarith
  have hb := bound i j hi hj
  have hb' := bound i' j' hi' hj'
  -- reduce the two residues
  have red : ∀ a b : ℕ, a < m → b ≤ c → a * c + b ≤ c * m →
      ((a * c + b) % (c * m) = a * c + b ∧ a * c + b < c * m) ∨
      ((a * c + b) % (c * m) = 0 ∧ a * c + b = c * m) := by
    intro a b _ _ hle
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl ⟨Nat.mod_eq_of_lt hlt, hlt⟩
    · exact Or.inr ⟨by rw [heq, Nat.mod_self], heq⟩
  -- equal values with distinct quotients
  have eqcase : ∀ a a' b b' : ℕ, a < a' → b ≤ c → b' ≤ c → a * c + b = a' * c + b' →
      b = c ∧ b' = 0 := by
    intro a a' b b' haa hb hb' he
    have : (a + 1) * c ≤ a' * c := Nat.mul_le_mul_right c haa
    constructor <;> nlinarith
  have topcase : ∀ a b : ℕ, a < m → b ≤ c → a * c + b = c * m → b = c := by
    intro a b ha hb he
    have : (a + 1) * c ≤ m * c := Nat.mul_le_mul_right c ha
    nlinarith
  have zerocase : ∀ a b : ℕ, a * c + b = 0 → b = 0 := by
    intro a b he; omega
  rcases red i j hi hj hb with ⟨r1, l1⟩ | ⟨r1, e1⟩ <;>
    rcases red i' j' hi' hj' hb' with ⟨r2, l2⟩ | ⟨r2, e2⟩
  · rw [r1, r2] at h
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inr (eqcase i i' j j' hlt hj hj' h)
    · have := eqcase i' i j' j hlt hj' hj h.symm
      exact Or.inl ⟨this.2, this.1⟩
  · rw [r1, r2] at h
    exact Or.inl ⟨zerocase i j h, topcase i' j' hi' hj' e2⟩
  · rw [r1, r2] at h
    exact Or.inr ⟨topcase i j hi hj e1, zerocase i' j' h.symm⟩
  · exfalso
    apply hne
    have h1 : i * c + j = i' * c + j' := by rw [e1, e2]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := eqcase i i' j j' hlt hj hj' h1
      have t1 := topcase i' j' hi' hj' e2
      omega
    · have := eqcase i' i j' j hlt hj' hj h1.symm
      have t1 := topcase i j hi hj e1
      omega

/-- The classical lower bound: below `(k - 1) n + ⌊(m - 1) / 2⌋` vertices, colour a `k`-set
true exactly when all its vertices lie below `(k - 1) n - 1`. A true `n`-cycle would need
`(k - 1) n` distinct small vertices, and a false `m`-cycle needs a large vertex in each of its
`m` edges while each vertex lies in at most two edges, so `m ≤ 2 ⌊(m - 1) / 2⌋`. -/
theorem lower_bound {k n m N : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hN : N < (k - 1) * n + (m - 1) / 2) : ¬ RamseyProp k n m N := by
  classical
  have hLpos : 1 ≤ (k - 1) * n := by
    have : 1 * 1 ≤ (k - 1) * n := Nat.mul_le_mul (by omega) hn
    omega
  let col (e : Finset (Fin N)) : Bool := decide (∀ v ∈ e, v.val + 1 < (k - 1) * n)
  intro h
  rcases h col with ⟨f, inj, edges⟩ | ⟨f, inj, edges⟩
  · -- a true cycle uses (k - 1) n distinct vertices, all below (k - 1) n - 1
    have small (v : Fin ((k - 1) * n)) : (f v.val).val + 1 < (k - 1) * n := by
      have hq : v.val / (k - 1) < n := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have h1 := v.isLt
        have h2 : (k - 1) * n = n * (k - 1) := Nat.mul_comm _ _
        omega
      have red := edges (v.val / (k - 1)) hq
      have allSmall := of_decide_eq_true red
      apply allSmall (f v.val)
      apply Finset.mem_image.mpr
      refine ⟨v.val % (k - 1), Finset.mem_range.mpr (by
        have := Nat.mod_lt v.val (show 0 < k - 1 by omega); omega), ?_⟩
      congr 1
      rw [Nat.div_add_mod']
      exact Nat.mod_eq_of_lt v.isLt
    let enc (v : Fin ((k - 1) * n)) : Fin ((k - 1) * n - 1) :=
      ⟨(f v.val).val, by have := small v; omega⟩
    have inject : Function.Injective enc := by
      intro v w eq
      apply Fin.ext
      exact inj v.isLt w.isLt (Fin.ext (congrArg (fun z : Fin ((k - 1) * n - 1) => z.val) eq))
    have impossible := Fintype.card_le_of_injective enc inject
    simp only [Fintype.card_fin] at impossible
    omega
  · -- every false edge has a vertex at least (k - 1) n - 1
    have hit (i : Fin m) : ∃ j : Fin k,
        (k - 1) * n ≤ (f ((i.val * (k - 1) + j.val) % ((k - 1) * m))).val + 1 := by
      by_contra! none
      have c := edges i.val i.isLt
      have allSmall : ∀ v ∈ (Finset.range k).image
          (fun j => f ((i.val * (k - 1) + j) % ((k - 1) * m))), v.val + 1 < (k - 1) * n := by
        intro v hv
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        exact none ⟨j, Finset.mem_range.mp hj⟩
      have : col ((Finset.range k).image
          (fun j => f ((i.val * (k - 1) + j) % ((k - 1) * m)))) = true :=
        decide_eq_true allSmall
      rw [this] at c
      exact Bool.noConfusion c
    choose J hJ using hit
    let pos (i : Fin m) : ℕ := (i.val * (k - 1) + (J i).val) % ((k - 1) * m)
    have hJ' (i : Fin m) : (k - 1) * n ≤ (f (pos i)).val + 1 := hJ i
    let enc (i : Fin m) : Fin (N - ((k - 1) * n - 1)) × Bool :=
      (⟨(f (pos i)).val - ((k - 1) * n - 1), by have := (f (pos i)).isLt; have := hJ' i; omega⟩,
        decide ((J i).val = 0))
    have inject : Function.Injective enc := by
      intro i i' eq
      by_contra hne
      have hne' : i.val ≠ i'.val := fun e => hne (Fin.ext e)
      have e1 := congrArg Prod.fst eq
      have e2 := congrArg Prod.snd eq
      simp only [enc, Fin.mk.injEq] at e1 e2
      have hv : (f (pos i)).val = (f (pos i')).val := by
        have := hJ' i; have := hJ' i'; omega
      have hp : pos i = pos i' := by
        have hm : 0 < (k - 1) * m := Nat.mul_pos (by omega) (by have := i.isLt; omega)
        exact inj (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) (Fin.ext hv)
      have hsh := shared_position (c := k - 1) (m := m) (i := i.val) (i' := i'.val)
        (j := (J i).val) (j' := (J i').val) (by omega) i.isLt i'.isLt
        (by have := (J i).isLt; omega) (by have := (J i').isLt; omega) hne'
        (by simpa only [pos, Nat.mul_comm (k - 1) m] using hp)
      rcases hsh with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a, b] at e2; simp at e2; omega
      · rw [a, b] at e2; simp at e2; omega
    have card := Fintype.card_le_of_injective enc inject
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at card
    omega

/-- Upper bound for 3-uniform loose cycles, `m < n`. -/
def H1 : Prop :=
  ∀ n m : ℕ, 3 ≤ m → m < n → RamseyProp 3 n m (2 * n + (m - 1) / 2)

/-- Upper bound for 4-uniform loose cycles, `m < n`. -/
def H2 : Prop :=
  ∀ n m : ℕ, 3 ≤ m → m < n → RamseyProp 4 n m (3 * n + (m - 1) / 2)

/-- Upper bound for `k`-uniform loose cycles with `k ≥ 5`, `m < n`: the open core. -/
def H3 : Prop :=
  ∀ k n m : ℕ, 5 ≤ k → 3 ≤ m → m < n → RamseyProp k n m ((k - 1) * n + (m - 1) / 2)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1806_07720_R1.H2 := by
  intro h1 h2 h3 k n m hk hm hmn
  refine ⟨?_, ?_⟩
  · rcases (show k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with rfl | rfl | hk5
    · simpa using h1 n m hm hmn
    · simpa using h2 n m hm hmn
    · exact h3 k n m hk5 hm hmn
  · intro N hN
    by_contra hlt
    exact lower_bound hk (by omega) (by omega) (Nat.lt_of_not_le hlt) hN

end OMA.R_arxiv_1806_07720_R1_H2_R1
