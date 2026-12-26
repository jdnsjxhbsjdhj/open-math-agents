import OMAReductions.R_Erdos203_erdos_203_R2

namespace OMA.R_Erdos203_erdos_203_R2_H1_R1

/-- A finite rectangular cover with Hall's condition on candidate prime sets. -/
def H1 : Prop :=
  ∃ (D M n : ℕ) (a b u v : Fin n → ℕ) (S : Fin n → Finset ℕ),
    1 ≤ D ∧ 0 < M ∧ D ∣ M ∧
    (∀ i, 0 < a i ∧ a i ∣ M ∧ 0 < b i ∧ b i ∣ M) ∧
    (∀ i, ∀ p ∈ S i, Nat.Prime p ∧ ¬ p ∣ 6 ∧
      (2 : ZMod p) ^ a i = 1 ∧ (3 : ZMod p) ^ b i = 1 ∧
      (-(2 ^ u i * 3 ^ v i : ZMod p)) ^ ((p - 1) / D.gcd (p - 1)) = 1) ∧
    (∀ T : Finset (Fin n), T.card ≤ (T.biUnion S).card) ∧
    (∀ k l : Fin M,
      (∃ d : ℕ, Odd d ∧ 3 ≤ d ∧ d ∣ D ∧ d ∣ k.val ∧ d ∣ l.val) ∨
      (4 ∣ D ∧ k.val % 4 = 2 ∧ 4 ∣ l.val) ∨
      (∃ i, k.val ≡ u i [MOD a i] ∧ l.val ≡ v i [MOD b i]))

/-- In a cyclic group of order p-1 the D-th powers form the subgroup
of order (p-1)/gcd(D,p-1). Apply this to the inverse of -x. -/
def H2 : Prop :=
  ∀ (p D x : ℕ), Nat.Prime p → 1 ≤ D →
    (-(x : ZMod p)) ^ ((p - 1) / D.gcd (p - 1)) = 1 →
    ∃ r : ℕ, p ∣ x * r ^ D + 1

lemma period (p x a k u : ℕ) (h : k ≡ u [MOD a]) (hx : (x : ZMod p) ^ a = 1) :
    x ^ k ≡ x ^ u [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow]
  exact pow_eq_pow_of_modEq h hx

lemma lift_residue (M d x y : ℕ) (hd : d ∣ M) (h : x % M ≡ y [MOD d]) :
    x ≡ y [MOD d] :=
  (Nat.ModEq.of_dvd hd (Nat.mod_modEq x M).symm).trans h

theorem main : H1 → H2 → OMA.R_Erdos203_erdos_203_R2.H1 := by
  rintro ⟨D, M, n, a, b, u, v, S, hD, hM, hDM, hab, hel, hall, cov⟩ roots
  obtain ⟨p, hinj, hp⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' S).mp hall
  have good := fun i => hel i (p i) (hp i)
  have hr : ∀ i, ∃ r : ℕ, p i ∣ 2 ^ u i * 3 ^ v i * r ^ D + 1 := by
    intro i
    apply roots _ _ _ (good i).1 hD
    push_cast
    exact (good i).2.2.2.2
  choose r hr using hr
  refine ⟨D, n, p, a, b, u, v, r, hD, fun i => (good i).1, fun i => (good i).2.1,
    hinj, fun i => (hab i).1, fun i => (hab i).2.2.1, hr, ?_, ?_, ?_⟩
  · intro i k hk
    exact period _ _ _ _ _ hk (by simpa using (good i).2.2.1)
  · intro i l hl
    exact period _ _ _ _ _ hl (by simpa using (good i).2.2.2.1)
  · intro k l _
    have lift_dvd : ∀ d x : ℕ, d ∣ D → d ∣ x % M → d ∣ x := by
      intro d x hd hx
      exact Nat.modEq_zero_iff_dvd.mp (lift_residue M d x 0 (hd.trans hDM)
        (Nat.modEq_zero_iff_dvd.mpr hx))
    rcases cov ⟨k % M, Nat.mod_lt _ hM⟩ ⟨l % M, Nat.mod_lt _ hM⟩ with
      ⟨d, ho, h3, hd, hk, hl⟩ | ⟨hd, hk, hl⟩ | ⟨i, hk, hl⟩
    · exact Or.inl ⟨d, ho, h3, hd, lift_dvd d k hd hk, lift_dvd d l hd hl⟩
    · exact Or.inr (Or.inl ⟨hd, lift_residue M 4 k 2 (hd.trans hDM) hk, lift_dvd 4 l hd hl⟩)
    · exact Or.inr (Or.inr ⟨i, lift_residue M _ k _ (hab i).2.1 hk,
        lift_residue M _ l _ (hab i).2.2.2 hl⟩)

end OMA.R_Erdos203_erdos_203_R2_H1_R1
