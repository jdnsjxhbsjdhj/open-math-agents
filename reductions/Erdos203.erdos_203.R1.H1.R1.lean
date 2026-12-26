import OMAReductions.R_Erdos203_erdos_203_R1

namespace OMA.R_Erdos203_erdos_203_R1_H1_R1

-- Partition a finite square into blocks. Each candidate prime must give
-- constant power residues on its block and return to 1 at the boundary.
-- Only count candidates on unions of blocks, without choosing representatives.
def H1 : Prop :=
  ∃ (N n : ℕ) (c : Fin N × Fin N → Fin n) (t : Fin n → Finset ℕ),
    0 < N ∧ Function.Surjective c ∧
    (∀ s : Finset (Fin n), s.card ≤ (s.biUnion t).card) ∧
    ∀ (i : Fin n) (p : ℕ), p ∈ t i →
      p.Prime ∧ ¬ p ∣ 6 ∧
      2 ^ N ≡ 1 [MOD p] ∧ 3 ^ N ≡ 1 [MOD p] ∧
      ∀ x y : Fin N × Fin N, c x = i → c y = i →
        2 ^ x.1.val ≡ 2 ^ y.1.val [MOD p] ∧
        3 ^ x.2.val ≡ 3 ^ y.2.val [MOD p]

-- The kernel of exponentiation is determined by the multiplicative order.
def H2 : Prop :=
  ∀ (p g N : ℕ), p.Prime → 0 < N → g ^ N ≡ 1 [MOD p] →
    ∃ d : ℕ, 0 < d ∧ d ∣ N ∧
      ∀ u v : ℕ, g ^ u ≡ g ^ v [MOD p] ↔ u ≡ v [MOD d]

theorem main : H1 → H2 → OMA.R_Erdos203_erdos_203_R1.H1 := by
  rintro ⟨N, n, c, t, hN, hc, hall, ht⟩ kernel
  obtain ⟨p, hinj, hp⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have cert := fun i => ht i (p i) (hp i)
  choose r hr using hc
  choose a ha da ea using fun i =>
    kernel (p i) 2 N (cert i).1 hN (cert i).2.2.1
  choose b hb db eb using fun i =>
    kernel (p i) 3 N (cert i).1 hN (cert i).2.2.2.1
  refine ⟨n, p, a, b, fun i => (r i).1.val, fun i => (r i).2.val,
    fun i => (cert i).1, fun i => (cert i).2.1, hinj, ha, hb,
    fun i k => (ea i k _).mpr, fun i l => (eb i l _).mpr, ?_⟩
  intro k l
  let x : Fin N × Fin N := (⟨k % N, Nat.mod_lt k hN⟩, ⟨l % N, Nat.mod_lt l hN⟩)
  let i := c x
  obtain ⟨hk, hl⟩ := (cert i).2.2.2.2 x (r i) rfl (hr i)
  exact ⟨i, ((Nat.mod_modEq k N).symm.of_dvd (da i)).trans ((ea i _ _).mp hk),
    ((Nat.mod_modEq l N).symm.of_dvd (db i)).trans ((eb i _ _).mp hl)⟩

end OMA.R_Erdos203_erdos_203_R1_H1_R1
