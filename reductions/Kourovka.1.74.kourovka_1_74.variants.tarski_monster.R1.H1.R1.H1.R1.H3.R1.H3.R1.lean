import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-!
Reduction of `Kourovka.1.74.kourovka_1_74.variants.tarski_monster.R1.H1.R1.H1.R1.H3.R1.H3`, after
Klyachko, Olshanskii and Osin (arXiv:1210.7895), Lemma 4.4, and Olshanskii, Theorem 19.3.
Credit: @bigdegenenergy

The construction is a list of specifications with one solution:
- `dc K A x y`: `y` is in the double coset of `x` for the cyclic subgroup of `A`, modulo `K`;
- `per K i A`: `A` is a period of rank `i` over the group with kernel `K` (it has length `i`, it is
  not conjugate to a power of a shorter word, and it has the least code in its class);
- `sec K i`: the relators `a A^n T A^(n+2) ... T A^(n+2h-2)` of the second type of rank `i`, where
  `T` is the shortest word of its double coset (least code for ties) and `|T| ≤ d |A|`;
- `rel J i`: the kernel of `F₂ → G(i, J)`; the supremum over `i` is the kernel of `F₂ → G(∞, J)`.

- `H1`: if a power `X ^ p` of a positive word is trivial in `G(i, J)`, then the cyclic word `X ^ p`
  contains a subword `B ^ 20` with `1 ≤ |B| ≤ i` (Olshanskii, Theorem 22.2).
- `H2`: there are binary cube-free words of each length (Thue).
- `main`: without periods of large rank, `G(∞, J) = G(i, J)` has exponent `p`; a cube-free word
  `X` longer than `20 i` then contradicts `H1`.
-/

namespace OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H3_R1_H3_R1

open Filter FreeGroup OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1

/-- A trivial power of a positive word contains a large power of a short word. -/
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
      ∀ (J : Finset ℕ) (i : ℕ) (X : List (Fin 2)), X ≠ [] →
        (X.map FreeGroup.of).prod ^ p ∈ rel (J : Set ℕ) i →
        ∃ B : List (Fin 2), B ≠ [] ∧ B.length ≤ i ∧
          (List.replicate 20 B).flatten <:+: (List.replicate (p + 1) X).flatten

/-- There are binary cube-free words of each length. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ X : List (Fin 2), X.length = m ∧
    ∀ i b : ℕ, 0 < b → i + 3 * b ≤ m → ∃ k < 2 * b, X[i + k]? ≠ X[i + k + b]?

lemma getElem_flatten_replicate {α : Type} (X : List α) (m j : ℕ) (hj : j < m * X.length) :
    (List.replicate m X).flatten[j]? = X[j % X.length]? := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons]
    rcases lt_or_ge j X.length with h | h
    · rw [List.getElem?_append_left h, Nat.mod_eq_of_lt h]
    · rw [List.getElem?_append_right h, ih _ (by rw [Nat.succ_mul] at hj; omega),
        ← Nat.mod_eq_sub_mod h]

theorem main : H1 → H2 →
    OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H3_R1.H3 := by
  classical
  intro h1 h2
  unfold OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H3_R1.H3
  filter_upwards [h1] with h h1
  filter_upwards [h1] with d h1
  filter_upwards [h1] with n h1
  filter_upwards [h1] with p h1
  intro hp dc per sec rel hD hP hS h0 hR J r
  by_contra hno
  push Not at hno
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ℕ, r ≤ i₀ := ⟨r, le_rfl⟩
  have hconst : ∀ i, i₀ ≤ i → rel (J : Set ℕ) i ≤ rel (J : Set ℕ) i₀ := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      have := rel_normal h0 hR (J : Set ℕ) i₀
      rw [hR]
      refine Subgroup.normalClosure_le_normal ?_
      rw [hS]
      rintro w ((hw | ⟨A, hA, -⟩) | ⟨-, A, -, hA, -⟩)
      · exact ih hw
      · exact absurd hA (hno i (by omega) A)
      · exact absurd hA (hno i (by omega) A)
  have hlim : (⨆ k, rel (J : Set ℕ) k) ≤ rel (J : Set ℕ) i₀ := by
    refine iSup_le fun i => ?_
    rcases le_total i₀ i with hi | hi
    · exact hconst i hi
    · exact monotone_nat_of_le_succ (rel_le_succ hR (J : Set ℕ)) hi
  obtain ⟨X, hXl, hX⟩ := h2 (20 * i₀ + 1)
  have hX0 : X ≠ [] := by
    rintro rfl
    simp at hXl
  obtain ⟨B, hB0, hBi, l, r', hlr⟩ := h1 hp dc per sec rel hD hP hS h0 hR J i₀ X hX0 (hlim (pow_mem_lim hP h0 hR _ _))
  have hb : 0 < B.length := List.length_pos_iff.mpr hB0
  have hlen : l.length + 20 * B.length + r'.length = (p + 1) * X.length := by
    have := congrArg List.length hlr
    simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
      smul_eq_mul] at this
    exact this
  -- the letters of the long power
  have hper : ∀ t, t < 20 * B.length →
      X[(l.length + t) % X.length]? = B[t % B.length]? := by
    intro t ht
    rw [← getElem_flatten_replicate X (p + 1) _ (by omega), ← hlr, List.append_assoc,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by
        simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
        exact ht), getElem_flatten_replicate B 20 t ht]
  have hs := Nat.mod_lt l.length (show 0 < X.length by omega)
  have hmod : ∀ t, (l.length + t) % X.length = (l.length % X.length + t) % X.length := by
    intro t
    rw [Nat.mod_add_mod]
  generalize l.length % X.length = s at hs hmod
  simp only [hmod] at hper
  rcases le_or_gt (s + 10 * B.length) X.length with hcase | hcase
  · obtain ⟨k, hk, hne⟩ := hX s B.length hb (by omega)
    apply hne
    have e1 := hper k (by omega)
    have e2 := hper (k + B.length) (by omega)
    rw [Nat.mod_eq_of_lt (by omega)] at e1 e2
    rw [Nat.add_mod_right] at e2
    rw [e1, add_assoc, e2]
  · obtain ⟨k, hk, hne⟩ := hX 0 B.length hb (by omega)
    apply hne
    have e1 := hper (X.length - s + k) (by omega)
    have e2 := hper (X.length - s + k + B.length) (by omega)
    rw [show s + (X.length - s + k) = k + X.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at e1
    rw [show s + (X.length - s + k + B.length) = k + B.length + X.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.add_mod_right] at e2
    rw [zero_add, e1, e2]

end OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H3_R1_H3_R1
