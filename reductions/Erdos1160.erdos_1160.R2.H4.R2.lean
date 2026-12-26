import OMAReductions.R_Erdos1160_erdos_1160_R2

namespace OMA.R_Erdos1160_erdos_1160_R2_H4_R2

open OMA.R_Erdos1160_erdos_1160_R2 Erdos1160

/-- Odd composite base cases after stripping factors of two. -/
def H1 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → Odd n → ¬ n.Prime → 2 ^ (k - 1) < n → n < 2 ^ k →
    g n ≤ g (2 ^ k)

/-- The order-2p classification leaves only the dihedral class. -/
def H2 : Prop :=
  let residual (d : ℕ) :=
    let q := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
    ((q '' {G : FiniteGrp.{0} | Nat.card G = 2 * d}) \
      ((fun G : FiniteGrp.{0} => q (FiniteGrp.of (G × Multiplicative (ZMod 2)))) ''
        {G : FiniteGrp.{0} | Nat.card G = d})).ncard
  ∀ p : ℕ, p.Prime → Odd p → residual p ≤ 1

/-- Compare only classes without a direct C₂ factor at composite half-orders. -/
def H3 : Prop :=
  let residual (d : ℕ) :=
    let q := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
    ((q '' {G : FiniteGrp.{0} | Nat.card G = 2 * d}) \
      ((fun G : FiniteGrp.{0} => q (FiniteGrp.of (G × Multiplicative (ZMod 2)))) ''
        {G : FiniteGrp.{0} | Nat.card G = d})).ncard
  ∀ n k : ℕ, 2 ≤ k → ¬ n.Prime → 2 ^ (k - 1) < n → n < 2 ^ k →
    residual n ≤ residual (2 ^ k)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_R2.H4 := by
  intro ho hp hr
  let residual (d : ℕ) :=
    let q := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
    ((q '' {G : FiniteGrp.{0} | Nat.card G = 2 * d}) \
      ((fun G : FiniteGrp.{0} => q (FiniteGrp.of (G × Multiplicative (ZMod 2)))) ''
        {G : FiniteGrp.{0} | Nat.card G = d})).ncard
  -- Adapt the parent cancellation argument to count the complement exactly.
  have decomposition (n : ℕ) : residual n + g n = g (2 * n) := by
    let classes (k : ℕ) : Set (Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})) :=
      Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = k}
    let doubleClass : Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) →
        Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) :=
      Quotient.lift
        (fun G => Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
          (FiniteGrp.of (G × Multiplicative (ZMod 2))))
        (fun G H ⟨e⟩ => by
          apply Quotient.sound
          obtain ⟨eMul⟩ := mulEquiv_of_finiteGrp_iso e
          exact finiteGrp_iso_of_mulEquiv
            (eMul.prodCongr (MulEquiv.refl (Multiplicative (ZMod 2)))))
    have hmaps : Set.MapsTo doubleClass (classes n) (classes (2 * n)) := by
      rintro _ ⟨G, hG, rfl⟩
      refine ⟨FiniteGrp.of (G × Multiplicative (ZMod 2)), ?_, rfl⟩
      change Nat.card (G × Multiplicative (ZMod 2)) = 2 * n
      rw [Nat.card_prod, hG]
      have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      rw [h2, mul_comm]
    have hinj : Set.InjOn doubleClass (classes n) := by
      rintro _ ⟨G, _, rfl⟩ _ ⟨H, _, rfl⟩ heq
      have ⟨e⟩ := Quotient.exact heq
      obtain ⟨eMul⟩ := mulEquiv_of_finiteGrp_iso e
      obtain ⟨eGH⟩ := finite_group_prod_cancel eMul
      exact Quotient.sound (finiteGrp_iso_of_mulEquiv eGH)
    have sub : doubleClass '' classes n ⊆ classes (2 * n) := Set.image_subset_iff.mpr hmaps
    have h := Set.ncard_sdiff_add_ncard_of_subset sub (finite_groups_of_order _)
    rw [hinj.ncard_image] at h
    have im : doubleClass '' classes n =
        (fun G : FiniteGrp.{0} => Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
          (FiniteGrp.of (G × Multiplicative (ZMod 2)))) ''
          {G : FiniteGrp.{0} | Nat.card G = n} := by
      unfold classes
      rw [Set.image_image]
      rfl
    rw [im] at h
    exact h
  intro n m
  induction m generalizing n with
  | zero => simp
  | succ k ih =>
    rintro hm ⟨a, rfl⟩ hl hu
    have hk : 2 ≤ k := by omega
    rw [Nat.succ_sub_one] at hl
    rw [pow_succ] at hu
    have eq : 2 ^ k = 2 ^ (k - 1) * 2 := by
      conv => lhs; arg 2; rw [← Nat.sub_add_cancel (show 1 ≤ k by omega)]
      rw [pow_succ]
    have lo : 2 ^ (k - 1) < a := by omega
    have hi : a < 2 ^ k := by omega
    rw [← two_mul, ← decomposition]
    by_cases prime : a.Prime
    · have lower : 2 ≤ 2 ^ (k - 1) := by
        exact Nat.le_self_pow (by omega) 2
      have odd : Odd a := prime.odd_of_ne_two (by omega)
      exact le_trans (Nat.add_le_add (hp a prime odd) (g_prime_le_one prime))
        (two_le_g_two_pow (by omega))
    have base : g a ≤ g (2 ^ k) := by
      rcases Nat.even_or_odd a with he | odd
      · have big : 3 ≤ k := by
          by_contra! small
          have : k = 2 := by omega
          subst k
          norm_num at lo hi
          obtain ⟨b, hb⟩ := he
          omega
        exact ih a big he lo hi
      · exact ho a k hk odd prime lo hi
    rw [pow_succ', ← decomposition]
    exact Nat.add_le_add (hr a k hk prime lo hi) base

end OMA.R_Erdos1160_erdos_1160_R2_H4_R2
