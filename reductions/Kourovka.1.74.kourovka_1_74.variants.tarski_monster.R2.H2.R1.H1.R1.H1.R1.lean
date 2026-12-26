import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1_H1_R1
import Mathlib

/-!
Reduction of `Kourovka.1.74.kourovka_1_74.variants.tarski_monster.R2.H2.R1.H1.R1.H1`,
contiguity in rank `m + 1 > 1` (Klyachko, Olshanskii and Osin, arXiv:1210.7895, Section 4;
Olshanskii, Geometry of Defining Relations in Groups, Sections 16 to 25).
Credit: @bigdegenenergy

The contiguity statement follows from a perimeter bound: a word that dies in rank `i` and not
before has length at least `n i / h`, and at least `p i / h` if rank `i` has only the relators
`A ^ p`. In the source: a cell of a reduced disc diagram has a perimeter that is at most a constant
times the perimeter of the diagram.
- `H1`: the step to a rank `m + 1 ∉ J`, `m > 0`;
- `H2`: the step to a rank `m + 1 ∈ J`, `m > 0`, for a word that does not die from the relators
  `A ^ p` alone; the bound of `H1` is a hypothesis;
- `H3`: rank one, classical small cancellation in the free group.
- `H1` and `H2` have the bound in all lower ranks, for all index sets, as a hypothesis. The word is
  a shortest word in its conjugacy class modulo rank `m`.
- `main`: induction on the rank gives the bound in each rank. Let `N = n` if `m + 1 ∈ J`, and
  `N = p` if not. Then the arc `A ^ (N / h + 1)`, with the side arc `Q = A⁻¹`, is as long as
  necessary, and `W = A ^ (N / h)` is not longer than `x`.
- This is the reduction of the twin leaf in the `R1` chain, extended to `m + 1 ∉ J`.
`H1` and `H2` are still deep statements about graded diagrams.
-/

namespace OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1_H1_R1_H1_R1

open Filter FreeGroup

/-- Perimeter bound, step to a rank with relators `A ^ p` only. -/
def H1 : Prop :=
  ∀ᶠ h in atTop, ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ (dc : Subgroup (FreeGroup (Fin 2)) → (A x y : FreeGroup (Fin 2)) → Prop)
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
      ∀ J (m : ℕ), 0 < m → m + 1 ∉ J →
        (∀ I, ∀ j < m, ∀ y ∈ rel I (j + 1), y ∉ rel I j →
          (j + 1 ∈ I → n * (j + 1) ≤ h * y.norm) ∧ (j + 1 ∉ I → p * (j + 1) ≤ h * y.norm)) →
        ∀ x ∈ rel J (m + 1), x ∉ rel J m →
          (∀ g y, g * x * g⁻¹ * y⁻¹ ∈ rel J m → x.norm ≤ y.norm) → p * (m + 1) ≤ h * x.norm

/-- Perimeter bound, step to a rank with relators of the second type. -/
def H2 : Prop :=
  ∀ᶠ h in atTop, ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ (dc : Subgroup (FreeGroup (Fin 2)) → (A x y : FreeGroup (Fin 2)) → Prop)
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
      ∀ J (m : ℕ), 0 < m → m + 1 ∈ J →
        (∀ I, ∀ j < m, ∀ y ∈ rel I (j + 1), y ∉ rel I j →
          (j + 1 ∈ I → n * (j + 1) ≤ h * y.norm) ∧ (j + 1 ∉ I → p * (j + 1) ≤ h * y.norm)) →
        (∀ I, m + 1 ∉ I → ∀ y ∈ rel I (m + 1), y ∉ rel I m → p * (m + 1) ≤ h * y.norm) →
        ∀ x ∈ rel J (m + 1), x ∉ rel (J \ {m + 1}) (m + 1) →
          (∀ g y, g * x * g⁻¹ * y⁻¹ ∈ rel J m → x.norm ≤ y.norm) → n * (m + 1) ≤ h * x.norm

/-- Perimeter bound in rank one: small cancellation in the free group. -/
def H3 : Prop :=
  ∀ᶠ h in atTop, ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ (dc : Subgroup (FreeGroup (Fin 2)) → (A x y : FreeGroup (Fin 2)) → Prop)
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
      ∀ J, ∀ x ∈ rel J 1, x ≠ 1 → (1 ∈ J → n ≤ h * x.norm) ∧ (1 ∉ J → p ≤ h * x.norm)

theorem main : H1 → H2 → H3 → OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with h h1 h2 h3 hh
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with d h1 h2 h3 hd
  filter_upwards [h1, h2, h3] with n h1 h2 h3
  filter_upwards [h1, h2, h3, eventually_ge_atTop n] with p h1 h2 h3 hnp
  intro hp dc per sec rel hD hP hS h0 hR J m hm _ x hx hxm
  replace h1 := h1 hp dc per sec rel hD hP hS h0 hR
  replace h2 := h2 hp dc per sec rel hD hP hS h0 hR
  replace h3 := h3 hp dc per sec rel hD hP hS h0 hR
  -- the perimeter bound in each rank
  have bound : ∀ (i : ℕ) (I : Set ℕ), ∀ y ∈ rel I (i + 1), y ∉ rel I i →
      (i + 1 ∈ I → n * (i + 1) ≤ h * y.norm) ∧ (i + 1 ∉ I → p * (i + 1) ≤ h * y.norm) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · intro I y hy hy0
      have a := h3 I y hy (by rintro rfl; exact hy0 (one_mem _))
      simpa using a
    have ih' : ∀ (I : Set ℕ), ∀ j < i, ∀ y ∈ rel I (j + 1), y ∉ rel I j →
        (j + 1 ∈ I → n * (j + 1) ≤ h * y.norm) ∧ (j + 1 ∉ I → p * (j + 1) ≤ h * y.norm) :=
      fun I j hj => ih j hj I
    -- pass to a shortest word in the conjugacy class modulo rank `i`
    have short : ∀ (I : Set ℕ), ∀ y ∈ rel I (i + 1), y ∉ rel I i →
        ∃ z ∈ rel I (i + 1), z ∉ rel I i ∧ z.norm ≤ y.norm ∧
          ∀ g u, g * z * g⁻¹ * u⁻¹ ∈ rel I i → z.norm ≤ u.norm := by
      classical
      intro I y hy hyi
      have hK := OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.rel_normal h0 hR I i
      have hL := OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.rel_normal h0 hR I (i + 1)
      have hKL := OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.rel_le_succ hR I i
      have hex : ∃ c : ℕ, ∃ z : FreeGroup (Fin 2),
          (∃ g : FreeGroup (Fin 2), g * y * g⁻¹ * z⁻¹ ∈ rel I i) ∧ z.norm = c :=
        ⟨_, y, OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.conjMod_refl _ _, rfl⟩
      obtain ⟨z, ⟨g, hg⟩, hz⟩ := Nat.find_spec hex
      refine ⟨z, ?_, ?_, ?_, ?_⟩
      · have a := (rel I (i + 1)).mul_mem ((rel I (i + 1)).inv_mem (hKL hg)) (hL.conj_mem _ hy g)
        have b : (g * y * g⁻¹ * z⁻¹)⁻¹ * (g * y * g⁻¹) = z := by group
        rwa [b] at a
      · intro hz'
        apply hyi
        have a := hK.conj_mem _ ((rel I i).mul_mem hg hz') g⁻¹
        have b : g⁻¹ * (g * y * g⁻¹ * z⁻¹ * z) * g⁻¹⁻¹ = y := by group
        rwa [b] at a
      · rw [hz]
        exact Nat.find_min' hex ⟨y, OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.conjMod_refl _ _, rfl⟩
      · intro g' u hu
        rw [hz]
        exact Nat.find_min' hex ⟨u, OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.conjMod_trans hK ⟨g, hg⟩ ⟨g', hu⟩, rfl⟩
    have first : ∀ (I : Set ℕ), i + 1 ∉ I → ∀ y ∈ rel I (i + 1), y ∉ rel I i →
        p * (i + 1) ≤ h * y.norm := by
      intro I hI y hy hyi
      obtain ⟨z, z1, z2, z3, z4⟩ := short I y hy hyi
      exact (h1 I i hi hI ih' z z1 z2 z4).trans (Nat.mul_le_mul_left h z3)
    intro I y hy hyi
    refine ⟨fun hI => ?_, fun hI => first I hI y hy hyi⟩
    obtain ⟨z, z1, z2, z3, z4⟩ := short I y hy hyi
    refine le_trans ?_ (Nat.mul_le_mul_left h z3)
    have hcongr : rel (I \ {i + 1}) i = rel I i := by
      refine OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.rel_congr h0 hR (r := i) (fun j hj => ?_) i le_rfl
      constructor
      · exact fun a => a.1
      · refine fun a => ⟨a, ?_⟩
        rintro rfl
        omega
    by_cases hz : z ∈ rel (I \ {i + 1}) (i + 1)
    · exact (Nat.mul_le_mul_right _ hnp).trans
        (first (I \ {i + 1}) (fun a => a.2 rfl) z hz (by rw [hcongr]; exact z2))
    · exact h2 I i hi hI ih' first z z1 hz z4
  -- there is a period of rank `m + 1`: without periods the rank adds no relators
  have hper : ∃ A, per (rel J m) (m + 1) A := by
    by_contra hno
    push Not at hno
    apply hxm
    have hK := OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.rel_normal h0 hR J m
    rw [hR] at hx
    refine Subgroup.normalClosure_le_normal ?_ hx
    rintro w ((hw | ⟨A, hA, -⟩) | ⟨-, hw⟩)
    · exact hw
    · exact absurd hA (hno A)
    · rw [hS] at hw
      obtain ⟨A, T, hA, -⟩ := hw
      exact absurd hA (hno A)
  obtain ⟨A, hA⟩ := hper
  have hAn : A.norm = m + 1 := ((hP _ _ _).mp hA).1
  obtain ⟨N, hN1, hN2, hb⟩ : ∃ N : ℕ, (m + 1 ∈ J → n ≤ N) ∧ (m + 1 ∉ J → p ≤ N) ∧
      N * (m + 1) ≤ h * x.norm := by
    by_cases hmJ : m + 1 ∈ J
    · exact ⟨n, fun _ => le_rfl, fun a => absurd hmJ a, (bound m J x hx hxm).1 hmJ⟩
    · exact ⟨p, fun a => absurd a hmJ, fun _ => le_rfl, (bound m J x hx hxm).2 hmJ⟩
  have hNs : N ≤ h * (N / h + 1) := (Nat.lt_mul_div_succ N (show 0 < h by omega)).le
  refine ⟨A, hA, N / h + 1, 1, A⁻¹, A ^ (N / h), fun a => (hN1 a).trans hNs,
    fun a => (hN2 a).trans hNs, by simp, ?_, ?_, ?_⟩
  · rw [FreeGroup.norm_inv_eq, hAn]
    exact Nat.le_mul_of_pos_left _ (by omega)
  · have a : ∀ k : ℕ, (A ^ k).norm ≤ k * (m + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ]
        have := FreeGroup.norm_mul_le (A ^ k) A
        rw [hAn] at this
        calc _ ≤ _ := this
          _ ≤ k * (m + 1) + (m + 1) := by omega
          _ = _ := by ring
    refine (a _).trans ?_
    refine Nat.le_of_mul_le_mul_left (?_ : h * _ ≤ h * _) (show 0 < h by omega)
    calc h * (N / h * (m + 1)) = h * (N / h) * (m + 1) := by ring
      _ ≤ N * (m + 1) := Nat.mul_le_mul_right _ (Nat.mul_div_le N h)
      _ ≤ _ := hb
  · have a : (A ^ (N / h))⁻¹ * (1 * A ^ (N / h + 1) * A⁻¹) = 1 := by
      rw [pow_succ]; group
    rw [a]
    exact one_mem _

end OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1_H1_R1_H1_R1
