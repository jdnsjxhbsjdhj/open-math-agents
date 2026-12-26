import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Reduction of `Kourovka.1.74.kourovka_1_74.variants.tarski_monster.R1.H1.R1.H1.R1.H1.R1.H1`: periods
stay nontrivial in a rank with relators of the second type (Klyachko, Olshanskii and Osin,
arXiv:1210.7895, Section 4; Olshanskii, Geometry of Defining Relations in Groups).
Credit: @bigdegenenergy

- `H1`: contiguity (graded Greendlinger lemma, the existence of a gamma-cell), rank `m + 1 > 1`: a
  word `x` that becomes trivial in rank `m + 1` contains, modulo rank `m`, a long arc `A ^ s` of a
  relator of rank `m + 1`, between two short side arcs `P`, `Q`.
- `H2`: smooth sections are almost geodesic, in rank `m > 0`: a word equal in rank `m` to a power
  `A ^ s` of a period of rank `m + 1` has length at least `s |A| / h`.
- `H3`: the case `m = 0`, which is classical small cancellation in the free group.
- `main`: `H1` and `H2` give `|x| > m + 1` for each `x` that dies in rank `m + 1`.
-/

namespace OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter FreeGroup

/-- Contiguity: a word that dies in rank `m + 1` contains a long arc of a relator. -/
def H1 : Prop :=
  ∀ᶠ h in atTop, ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ (dc : Subgroup (FreeGroup (Fin 2)) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → Prop)
      (per : Subgroup (FreeGroup (Fin 2)) → ℕ → FreeGroup (Fin 2) → Prop)
      (sec : Subgroup (FreeGroup (Fin 2)) → ℕ → Set (FreeGroup (Fin 2)))
      (rel : Set ℕ → ℕ → Subgroup (FreeGroup (Fin 2))),
      (∀ K A x y, dc K A x y ↔ ∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K) →
      (∀ K i A, per K i A ↔ A.norm = i ∧
        (∀ B, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord) →
      (∀ K i, sec K i = {w | ∃ A T, per K i A ∧
        (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
          (T.norm = S.norm ∧ Encodable.encode T.toWord ≤ Encodable.encode S.toWord)) ∧
        (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
            ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
          ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
            w = of 1 * A ^ (n + 1) *
              ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))}) →
      (∀ J, rel J 0 = ⊥) →
      (∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set (FreeGroup (Fin 2))) ∪
        {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
        {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)})) →
      ∀ (J : Set ℕ) (m : ℕ), m + 1 ∈ J → 0 < m →
        (∀ (I : Set ℕ), ∀ j < m, ∀ C, per (rel I j) (j + 1) C → C ∉ rel I m) →
        ∀ x ∈ rel J (m + 1), x ∉ rel J m → ∃ A, per (rel J m) (m + 1) A ∧
          ∃ (s : ℕ) (P Q W : FreeGroup (Fin 2)), n ≤ h * s ∧ P.norm ≤ d * (m + 1) ∧
            Q.norm ≤ d * (m + 1) ∧ W.norm ≤ x.norm ∧ W⁻¹ * (P * A ^ s * Q) ∈ rel J m

/-- Powers of a period of rank `m + 1` are almost geodesic in rank `m`. -/
def H2 : Prop :=
  ∀ᶠ h in atTop, ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ (dc : Subgroup (FreeGroup (Fin 2)) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → Prop)
      (per : Subgroup (FreeGroup (Fin 2)) → ℕ → FreeGroup (Fin 2) → Prop)
      (sec : Subgroup (FreeGroup (Fin 2)) → ℕ → Set (FreeGroup (Fin 2)))
      (rel : Set ℕ → ℕ → Subgroup (FreeGroup (Fin 2))),
      (∀ K A x y, dc K A x y ↔ ∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K) →
      (∀ K i A, per K i A ↔ A.norm = i ∧
        (∀ B, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord) →
      (∀ K i, sec K i = {w | ∃ A T, per K i A ∧
        (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
          (T.norm = S.norm ∧ Encodable.encode T.toWord ≤ Encodable.encode S.toWord)) ∧
        (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
            ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
          ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
            w = of 1 * A ^ (n + 1) *
              ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))}) →
      (∀ J, rel J 0 = ⊥) →
      (∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set (FreeGroup (Fin 2))) ∪
        {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
        {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)})) →
      ∀ (J : Set ℕ) (m : ℕ), 0 < m →
        (∀ (I : Set ℕ), ∀ j < m, ∀ C, per (rel I j) (j + 1) C → C ∉ rel I m) →
        ∀ A, per (rel J m) (m + 1) A → ∀ (s : ℕ) (Y : FreeGroup (Fin 2)),
          Y⁻¹ * A ^ s ∈ rel J m → s * (m + 1) ≤ h * Y.norm

/-- Rank one: small cancellation in the free group. -/
def H3 : Prop :=
  ∀ᶠ h in atTop, ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ (dc : Subgroup (FreeGroup (Fin 2)) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → Prop)
      (per : Subgroup (FreeGroup (Fin 2)) → ℕ → FreeGroup (Fin 2) → Prop)
      (sec : Subgroup (FreeGroup (Fin 2)) → ℕ → Set (FreeGroup (Fin 2)))
      (rel : Set ℕ → ℕ → Subgroup (FreeGroup (Fin 2))),
      (∀ K A x y, dc K A x y ↔ ∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K) →
      (∀ K i A, per K i A ↔ A.norm = i ∧
        (∀ B, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord) →
      (∀ K i, sec K i = {w | ∃ A T, per K i A ∧
        (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
          (T.norm = S.norm ∧ Encodable.encode T.toWord ≤ Encodable.encode S.toWord)) ∧
        (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
            ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
          ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
            w = of 1 * A ^ (n + 1) *
              ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))}) →
      (∀ J, rel J 0 = ⊥) →
      (∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set (FreeGroup (Fin 2))) ∪
        {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
        {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)})) →
      ∀ J : Set ℕ, 1 ∈ J → ∀ B, per ⊥ 1 B → B ∉ rel J 1

theorem main : H1 → H2 → H3 → OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3
  filter_upwards [h1, h2, h3] with h h1 h2 h3
  filter_upwards [h1, h2, h3] with d h1 h2 h3
  filter_upwards [h1, h2, h3, eventually_gt_atTop (h * (h * (1 + 2 * d)))] with n h1 h2 h3 hn
  filter_upwards [h1, h2, h3] with p h1 h2 h3
  intro hp dc per sec rel hD hP hS h0 hR J m hmJ ih j hj B hB hmem
  replace h1 := h1 hp dc per sec rel hD hP hS h0 hR
  replace h2 := h2 hp dc per sec rel hD hP hS h0 hR
  replace h3 := h3 hp dc per sec rel hD hP hS h0 hR
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain rfl : j = 0 := by omega
    rw [h0] at hB
    exact h3 J hmJ B hB hmem
  have hK := OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1.rel_normal h0 hR J m
  have hBn : B.norm = j + 1 := ((hP _ _ _).mp hB).1
  -- `B` is not trivial in rank `m`
  have hBm : B ∉ rel J m := by
    rcases Nat.lt_or_ge j m with hlt | hge
    · exact ih J j hlt B hB
    · obtain rfl : j = m := by omega
      intro hBm
      refine ((hP _ _ _).mp hB).2.1 1 (by simp) 0 ⟨1, ?_⟩
      simpa using hBm
  obtain ⟨A, hA, s, P, Q, W, hs, hPn, hQn, hWn, hWK⟩ := h1 J m hmJ hm ih B hmem hBm
  have h4 := h2 J m hm ih A hA s (P⁻¹ * W * Q⁻¹) (by
    have h5 := hK.conj_mem _ hWK Q
    have h6 : Q * (W⁻¹ * (P * A ^ s * Q)) * Q⁻¹ = (P⁻¹ * W * Q⁻¹)⁻¹ * A ^ s := by group
    rwa [h6] at h5)
  have h5 : (P⁻¹ * W * Q⁻¹).norm ≤ P.norm + W.norm + Q.norm := by
    have a := FreeGroup.norm_mul_le (P⁻¹ * W) Q⁻¹
    have b := FreeGroup.norm_mul_le P⁻¹ W
    rw [FreeGroup.norm_inv_eq] at a b
    omega
  have h6 : (P⁻¹ * W * Q⁻¹).norm ≤ (1 + 2 * d) * (m + 1) := by
    have : (1 + 2 * d) * (m + 1) = (m + 1) + 2 * (d * (m + 1)) := by ring
    omega
  have h7 : s * (m + 1) ≤ h * (1 + 2 * d) * (m + 1) := by
    calc s * (m + 1) ≤ h * (P⁻¹ * W * Q⁻¹).norm := h4
      _ ≤ h * ((1 + 2 * d) * (m + 1)) := Nat.mul_le_mul_left _ h6
      _ = _ := by ring
  have h8 : s ≤ h * (1 + 2 * d) := Nat.le_of_mul_le_mul_right h7 (Nat.succ_pos m)
  have h9 := Nat.mul_le_mul_left h h8
  omega

end OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1
