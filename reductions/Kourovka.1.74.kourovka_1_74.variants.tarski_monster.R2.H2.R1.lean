import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2
import Mathlib

/-!
Reduction of `Kourovka.1.74.kourovka_1_74.variants.tarski_monster.R2.H2`, after Klyachko,
Olshanskii and Osin, On topologizable and non-topologizable groups (arXiv:1210.7895), Section 4.
Credit: @bigdegenenergy

The construction is a list of specifications with one solution:
- `dc K A x y`: `y` is in the double coset of `x` for the cyclic subgroup of `A`, modulo `K`;
- `per K i A`: `A` is a period of rank `i` over the group with kernel `K` (it has length `i`, it is
  not conjugate to a power of a shorter word, and it has the least code in its class);
- `sec K i`: the relators `a A^n T A^(n+2) ... T A^(n+2h-2)` of the second type of rank `i`, where
  `T` is the shortest word of its double coset (least code for ties) and `|T| ≤ d |A|`;
- `rel J i`: the kernel of `F₂ → G(i, J)`; the supremum over `i` is the kernel of `F₂ → G(∞, J)`.

The four hypotheses are the statements on graded diagrams that remain:
- `H1`: length bound. A word trivial in `G(∞, J)` is trivial in `G(i, J)` if its length is at most
  `i`, or if `J` has no rank above `i` and its length is at most `h (d + n + 2 h) (i + 1)`
  (Lemma 4.5 (b); Olshanskii, Lemma 23.16).
- `H2`: for cofinite `J`, two elements lie in one cyclic subgroup or generate `G(∞, J)`
  (Lemma 4.3 (c); Olshanskii, Lemma 39.6).
- `H3`: a relator of the second type of rank `i + 1` is not trivial in `G(i, J)`
  (Olshanskii, Corollary 25.1).
- `H4`: if a power `X ^ p` of a positive word is trivial in `G(i, J)`, then the cyclic word `X ^ p`
  contains a subword `B ^ 20` with `1 ≤ |B| ≤ i` (Olshanskii, Theorem 22.2).

`main` proves the rest: the exponent law, the uniform dependence on `J`, periods of arbitrarily
large rank (with the Thue-Morse word), new relations in large ranks, separating normal subgroups,
infinite groups for all `J` (Schreier: a kernel of finite index is finitely generated), cyclic
proper subgroups for cofinite `J`, and finite centralizers for finite `J`.
-/

namespace OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1

open Filter FreeGroup

/-- Length bound for graded diagrams. -/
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
      ∀ (J : Set ℕ) (i : ℕ) (x : FreeGroup (Fin 2)),
        (x.norm ≤ i ∨ (∀ j ∈ J, j ≤ i) ∧ x.norm ≤ h * (d + n + 2 * h) * (i + 1)) →
        x ∈ (⨆ k, rel J k) → x ∈ rel J i

/-- Two-generator property for cofinite `J`. -/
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
      ∀ (J : Set ℕ) (r : ℕ), (∀ i : ℕ, r < i → i ∈ J) → ∀ u v : FreeGroup (Fin 2),
        (∃ z : FreeGroup (Fin 2), u ∈ Subgroup.zpowers z ⊔ (⨆ k, rel J k) ∧
          v ∈ Subgroup.zpowers z ⊔ (⨆ k, rel J k)) ∨
        Subgroup.closure {u, v} ⊔ (⨆ k, rel J k) = ⊤

/-- Independence of the relators of the second type. -/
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
      ∀ (J : Finset ℕ) (i : ℕ), ∀ w ∈ sec (rel (J : Set ℕ) i) (i + 1), w ∉ rel (J : Set ℕ) i

/-- A trivial power of a positive word contains a large power of a short word. -/
def H4 : Prop :=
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

lemma pow_mem_of_conjMod {p : ℕ} {K L : Subgroup (FreeGroup (Fin 2))} (hL : L.Normal) (hKL : K ≤ L)
    {x y : FreeGroup (Fin 2)} (hxy : (∃ g : FreeGroup (Fin 2), g * x * g⁻¹ * y⁻¹ ∈ K)) (hy : y ^ p ∈ L) : x ^ p ∈ L := by
  obtain ⟨g, hg⟩ := hxy
  have h1 := hKL hg
  rw [← QuotientGroup.eq_one_iff] at h1 hy ⊢
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow] at h1 hy ⊢
  rw [mul_inv_eq_one] at h1
  rw [← h1, conj_pow] at hy
  simpa using hy

lemma conjMod_refl (K : Subgroup (FreeGroup (Fin 2))) (x : FreeGroup (Fin 2)) : (∃ g : FreeGroup (Fin 2), g * x * g⁻¹ * x⁻¹ ∈ K) :=
  ⟨1, by simp⟩

lemma conjMod_trans {K : Subgroup (FreeGroup (Fin 2))} (hK : K.Normal) {x y z : FreeGroup (Fin 2)}
    (h1 : (∃ g : FreeGroup (Fin 2), g * x * g⁻¹ * y⁻¹ ∈ K)) (h2 : (∃ g : FreeGroup (Fin 2), g * y * g⁻¹ * z⁻¹ ∈ K)) : (∃ g : FreeGroup (Fin 2), g * x * g⁻¹ * z⁻¹ ∈ K) := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  refine ⟨b * a, ?_⟩
  have h3 := K.mul_mem (hK.conj_mem _ ha b) hb
  have h4 : b * (a * x * a⁻¹ * y⁻¹) * b⁻¹ * (b * y * b⁻¹ * z⁻¹) = b * a * x * (b * a)⁻¹ * z⁻¹ := by
    group
  rwa [h4] at h3

lemma conjMod_inv {K : Subgroup (FreeGroup (Fin 2))} (hK : K.Normal) {x y : FreeGroup (Fin 2)}
    (h1 : (∃ g : FreeGroup (Fin 2), g * x * g⁻¹ * y⁻¹ ∈ K)) : (∃ g : FreeGroup (Fin 2), g * x⁻¹ * g⁻¹ * y⁻¹⁻¹ ∈ K) := by
  obtain ⟨a, ha⟩ := h1
  refine ⟨a, ?_⟩
  have h3 := hK.conj_mem _ (K.inv_mem ha) y⁻¹
  have h4 : y⁻¹ * (a * x * a⁻¹ * y⁻¹)⁻¹ * y⁻¹⁻¹ = a * x⁻¹ * a⁻¹ * y⁻¹⁻¹ := by group
  rwa [h4] at h3

lemma conjMod_symm {K : Subgroup (FreeGroup (Fin 2))} (hK : K.Normal) {x y : FreeGroup (Fin 2)}
    (h1 : (∃ g : FreeGroup (Fin 2), g * x * g⁻¹ * y⁻¹ ∈ K)) : (∃ g : FreeGroup (Fin 2), g * y * g⁻¹ * x⁻¹ ∈ K) := by
  obtain ⟨a, ha⟩ := h1
  refine ⟨a⁻¹, ?_⟩
  have h3 := hK.conj_mem _ (K.inv_mem ha) a⁻¹
  have h4 : a⁻¹ * (a * x * a⁻¹ * y⁻¹)⁻¹ * a⁻¹⁻¹ = a⁻¹ * y * a⁻¹⁻¹ * x⁻¹ := by group
  rwa [h4] at h3

section
variable {p : ℕ}
  {per : Subgroup (FreeGroup (Fin 2)) → ℕ → FreeGroup (Fin 2) → Prop}
  {sec : Subgroup (FreeGroup (Fin 2)) → ℕ → Set (FreeGroup (Fin 2))}
  {rel : Set ℕ → ℕ → Subgroup (FreeGroup (Fin 2))}

lemma rel_le_succ (hR : ∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set (FreeGroup (Fin 2))) ∪
        {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
        {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)}))
    (J : Set ℕ) (i : ℕ) : rel J i ≤ rel J (i + 1) := by
  intro x hx
  rw [hR]
  exact Subgroup.subset_normalClosure (Or.inl (Or.inl hx))

lemma rel_normal (h0 : ∀ J, rel J 0 = ⊥) (hR : ∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set (FreeGroup (Fin 2))) ∪
        {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
        {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)}))
    (J : Set ℕ) (i : ℕ) : (rel J i).Normal := by
  cases i with
  | zero => rw [h0]; infer_instance
  | succ i => rw [hR]; exact Subgroup.normalClosure_normal

lemma lim_normal (h0 : ∀ J, rel J 0 = ⊥) (hR : ∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set (FreeGroup (Fin 2))) ∪
        {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
        {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)}))
    (J : Set ℕ) : (⨆ i, rel J i).Normal := by
  constructor
  intro x hx g
  have hdir : Directed (· ≤ ·) (rel J) := (monotone_nat_of_le_succ (rel_le_succ hR J)).directed_le
  obtain ⟨i, hi⟩ := (Subgroup.mem_iSup_of_directed hdir).mp hx
  exact le_iSup (rel J) i ((rel_normal h0 hR J i).conj_mem x hi g)

/-- The exponent law in `G(∞, J)`. -/
lemma pow_mem_lim (hP : ∀ K i A, per K i A ↔ A.norm = i ∧
        (∀ B, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord)
    (h0 : ∀ J, rel J 0 = ⊥) (hR : ∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set (FreeGroup (Fin 2))) ∪
        {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
        {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)}))
    (J : Set ℕ) (x : FreeGroup (Fin 2)) : x ^ p ∈ ⨆ i, rel J i := by
  classical
  induction hm : x.norm using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    cases m with
    | zero =>
      rw [FreeGroup.norm_eq_zero.mp hm, one_pow]
      exact one_mem _
    | succ i =>
      have hK := rel_normal h0 hR J i
      have hL := lim_normal h0 hR J
      have hKL := le_iSup (rel J) i
      by_cases hs : ∃ B : FreeGroup (Fin 2), B.norm < i + 1 ∧
          ∃ k : ℤ, (∃ g : FreeGroup (Fin 2), g * x * g⁻¹ * (B ^ k)⁻¹ ∈ rel J i)
      · obtain ⟨B, hB, k, hk⟩ := hs
        refine pow_mem_of_conjMod hL hKL hk ?_
        have h1 : (B ^ k) ^ p = (B ^ p) ^ k := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
        rw [h1]
        exact zpow_mem (ih _ hB B rfl) k
      · replace hs : ∀ C : FreeGroup (Fin 2), C.norm < i + 1 → ∀ k : ℤ,
            ¬ ∃ g : FreeGroup (Fin 2), g * x * g⁻¹ * (C ^ k)⁻¹ ∈ rel J i :=
          fun C hC k hk => hs ⟨C, hC, k, hk⟩
        let Q : FreeGroup (Fin 2) → Prop := fun B => B.norm = i + 1 ∧
          ((∃ g : FreeGroup (Fin 2), g * x * g⁻¹ * B⁻¹ ∈ rel J i) ∨ (∃ g : FreeGroup (Fin 2), g * x * g⁻¹ * B⁻¹⁻¹ ∈ rel J i))
        have hex : ∃ c : ℕ, ∃ B, Q B ∧ Encodable.encode B.toWord = c := ⟨_, x, ⟨hm, Or.inl (conjMod_refl _ _)⟩, rfl⟩
        obtain ⟨B, ⟨hBn, hBx⟩, hBc⟩ := Nat.find_spec hex
        have hper : per (rel J i) (i + 1) B := by
          refine (hP _ _ _).mpr ⟨hBn, fun C hC k hk => ?_, fun C hC hBC => ?_⟩
          · rcases hBx with hx | hx
            · exact hs C hC k (conjMod_trans hK hx hk)
            · refine hs C hC (-k) (conjMod_trans hK hx ?_)
              rw [zpow_neg]
              exact conjMod_inv hK hk
          · rw [hBc]
            refine Nat.find_min' hex ⟨C, ⟨hC, ?_⟩, rfl⟩
            rcases hBx with hx | hx <;> rcases hBC with hy | hy
            · exact Or.inl (conjMod_trans hK hx hy)
            · exact Or.inr (conjMod_trans hK hx hy)
            · exact Or.inr (conjMod_trans hK hx (conjMod_inv hK hy))
            · exact Or.inl (by simpa using conjMod_trans hK hx (conjMod_inv hK hy))
        have hBp : B ^ p ∈ ⨆ i, rel J i := by
          refine le_iSup (rel J) (i + 1) ?_
          rw [hR]
          exact Subgroup.subset_normalClosure (Or.inl (Or.inr ⟨B, hper, rfl⟩))
        rcases hBx with hx | hx
        · exact pow_mem_of_conjMod hL hKL hx hBp
        · refine pow_mem_of_conjMod hL hKL hx ?_
          rw [inv_pow]
          exact inv_mem hBp

/-- Uniformity of the construction. -/
lemma rel_congr (h0 : ∀ J, rel J 0 = ⊥) (hR : ∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set (FreeGroup (Fin 2))) ∪
        {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
        {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)}))
    {I J : Set ℕ} {r : ℕ} (hIJ : ∀ i ≤ r, (i ∈ I ↔ i ∈ J)) :
    ∀ i ≤ r, rel I i = rel J i := by
  intro i
  induction i with
  | zero => intro _; rw [h0, h0]
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := hIJ (i + 1) hi
    rw [hR, hR, h1]
    simp only [h2]

/-- The natural map `G(∞, I) → G(∞, J)` for `I = J ∩ [1, r]`. -/
lemma lim_le (hP : ∀ K i A, per K i A ↔ A.norm = i ∧
        (∀ B, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord)
    (h0 : ∀ J, rel J 0 = ⊥) (hR : ∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set (FreeGroup (Fin 2))) ∪
        {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
        {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)}))
    {I J : Set ℕ} {r : ℕ} (hIr : ∀ i ∈ I, i ≤ r) (hIJ : ∀ i ≤ r, (i ∈ I ↔ i ∈ J)) :
    (⨆ i, rel I i) ≤ (⨆ i, rel J i) := by
  haveI := lim_normal h0 hR J
  refine iSup_le fun i => ?_
  induction i with
  | zero => rw [h0]; exact bot_le
  | succ i ih =>
    rw [hR]
    refine Subgroup.normalClosure_le_normal ?_
    rintro w ((hw | ⟨A, -, rfl⟩) | ⟨hi, hw⟩)
    · exact ih hw
    · exact pow_mem_lim hP h0 hR J A
    · have hir := hIr _ hi
      refine le_iSup (rel J) (i + 1) ?_
      rw [rel_congr h0 hR hIJ i (by omega)] at hw
      rw [hR]
      exact Subgroup.subset_normalClosure (Or.inr ⟨(hIJ _ hir).mp hi, hw⟩)

end

/-- The construction exists. -/
lemma system (h d n p : ℕ) : ∃ (dc : Subgroup (FreeGroup (Fin 2)) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → Prop)
      (per : Subgroup (FreeGroup (Fin 2)) → ℕ → FreeGroup (Fin 2) → Prop)
      (sec : Subgroup (FreeGroup (Fin 2)) → ℕ → Set (FreeGroup (Fin 2)))
      (rel : Set ℕ → ℕ → Subgroup (FreeGroup (Fin 2))),
      (∀ K A x y, dc K A x y ↔ ∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K) ∧
      (∀ K i A, per K i A ↔ A.norm = i ∧
        (∀ B, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord) ∧
      (∀ K i, sec K i = {w | ∃ A T, per K i A ∧
        (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
          (T.norm = S.norm ∧ Encodable.encode T.toWord ≤ Encodable.encode S.toWord)) ∧
        (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
            ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
          ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
            w = of 1 * A ^ (n + 1) *
              ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))}) ∧
      (∀ J, rel J 0 = ⊥) ∧
      (∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set (FreeGroup (Fin 2))) ∪
        {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
        {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)})) := by
  obtain ⟨dc, hD⟩ : ∃ dc : Subgroup (FreeGroup (Fin 2)) → FreeGroup (Fin 2) → FreeGroup (Fin 2) →
      FreeGroup (Fin 2) → Prop, ∀ K A x y, dc K A x y ↔ ∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K :=
    ⟨_, fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨per, hP⟩ : ∃ per : Subgroup (FreeGroup (Fin 2)) → ℕ → FreeGroup (Fin 2) → Prop,
      ∀ K i A, per K i A ↔ A.norm = i ∧
        (∀ B, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  obtain ⟨sec, hS⟩ : ∃ sec : Subgroup (FreeGroup (Fin 2)) → ℕ → Set (FreeGroup (Fin 2)),
      ∀ K i, sec K i = {w | ∃ A T, per K i A ∧
        (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
          (T.norm = S.norm ∧ Encodable.encode T.toWord ≤ Encodable.encode S.toWord)) ∧
        (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
            ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
          ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
            w = of 1 * A ^ (n + 1) *
              ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))} :=
    ⟨_, fun _ _ => rfl⟩
  exact ⟨dc, per, sec, fun J i => Nat.rec ⊥ (fun i K => Subgroup.normalClosure
    ((K : Set (FreeGroup (Fin 2))) ∪ {w | ∃ A, per K (i + 1) A ∧ w = A ^ p} ∪
      {w | i + 1 ∈ J ∧ w ∈ sec K (i + 1)})) i, hD, hP, hS, fun _ => rfl, fun _ _ => rfl⟩

lemma inDC_iff (K : Subgroup (FreeGroup (Fin 2))) [K.Normal] (A x y : FreeGroup (Fin 2)) :
    (∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K) ↔ ∃ k l : ℤ, (y : FreeGroup (Fin 2) ⧸ K) =
      (A : FreeGroup (Fin 2) ⧸ K) ^ k * (x : FreeGroup (Fin 2) ⧸ K) *
        (A : FreeGroup (Fin 2) ⧸ K) ^ l := by
  refine exists_congr fun k => exists_congr fun l => ?_
  rw [← QuotientGroup.eq]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_zpow]
  exact eq_comm

lemma norm_pow_le (A : FreeGroup (Fin 2)) (m : ℕ) : (A ^ m).norm ≤ m * A.norm := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (FreeGroup.norm_mul_le _ _).trans (by omega)

lemma norm_block_le {h d m : ℕ} (hh : 1 ≤ h) {A T : FreeGroup (Fin 2)} (c : Fin 2)
    (hA : 1 ≤ A.norm) (hT : T.norm ≤ d * A.norm) :
    (FreeGroup.of c * A ^ m *
      ((List.range (h - 1)).map (fun k => T * A ^ (m + 2 * (k + 1)))).prod).norm ≤ h * (d + m + 2 * h) * A.norm := by
  have h1 : ∀ q : ℕ, q ≤ h - 1 →
      (((List.range q).map (fun k => T * A ^ (m + 2 * (k + 1)))).prod).norm
        ≤ q * ((d + m + 2 * h) * A.norm) := by
    intro q
    induction q with
    | zero => intro _; simp
    | succ q ih =>
      intro hq
      rw [List.range_succ, List.map_append, List.prod_append]
      refine (FreeGroup.norm_mul_le _ _).trans ?_
      have h2 := ih (by omega)
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have h3 := FreeGroup.norm_mul_le T (A ^ (m + 2 * (q + 1)))
      have h4 := norm_pow_le A (m + 2 * (q + 1))
      have h5 : (m + 2 * (q + 1)) * A.norm ≤ (m + 2 * h) * A.norm :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
  have h2 := h1 (h - 1) le_rfl
  have h3 := norm_pow_le A m
  have h4 : (FreeGroup.of c * A ^ m).norm ≤ 1 + (A ^ m).norm := by
    refine (FreeGroup.norm_mul_le _ _).trans ?_
    rw [FreeGroup.norm_of]
  have h5 := FreeGroup.norm_mul_le (FreeGroup.of c * A ^ m)
    ((List.range (h - 1)).map (fun k => T * A ^ (m + 2 * (k + 1)))).prod
  obtain ⟨q, rfl⟩ : ∃ q, h = q + 1 := ⟨h - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h2 h5
  simp only [Nat.add_sub_cancel]
  nlinarith

lemma zpow_eq_fin {G : Type} [Group G] {p : ℕ} (hp : 0 < p) {a : G} (ha : a ^ p = 1) (k : ℤ) :
    ∃ m : Fin p, a ^ k = a ^ (m : ℕ) := by
  have h0 : (0 : ℤ) < p := by exact_mod_cast hp
  have h1 := Int.emod_nonneg k h0.ne'
  have h2 := Int.emod_lt_of_pos k h0
  refine ⟨⟨(k % p).toNat, by omega⟩, ?_⟩
  have h3 : a ^ k = a ^ (k % (p : ℤ)) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k p, zpow_add, zpow_mul, zpow_natCast a p, ha, one_zpow,
      mul_one]
  rw [h3, ← zpow_natCast]
  congr 1
  simp only
  omega

/-- The Thue-Morse word. -/
lemma thue_morse : ∃ tm : ℕ → Bool, (∀ j, tm (2 * j) = tm j) ∧ ∀ j, tm (2 * j + 1) = !tm j := by
  refine ⟨fun n => decide ((Nat.digits 2 n).sum % 2 = 1), fun j => ?_, fun j => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · rfl
    · have h := Nat.digits_add_two_add_one 0 (2 * j - 1)
      rw [show 2 * j - 1 + 1 = 2 * j by omega] at h
      simp only [Nat.zero_add] at h
      rw [show 2 * j % 2 = 0 by omega, show 2 * j / 2 = j by omega] at h
      simp only [h, List.sum_cons, Nat.zero_add]
  · have h := Nat.digits_add_two_add_one 0 (2 * j)
    simp only [Nat.zero_add] at h
    rw [show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega] at h
    simp only [h, List.sum_cons]
    rcases Nat.mod_two_eq_zero_or_one (Nat.digits 2 j).sum with h1 | h1
    · have h2 : (1 + (Nat.digits 2 j).sum) % 2 = 1 := by omega
      simp [h1, h2]
    · have h2 : (1 + (Nat.digits 2 j).sum) % 2 = 0 := by omega
      simp [h1, h2]

theorem bool_trans {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma no_cube {tm : ℕ → Bool} (hE : ∀ j, tm (2 * j) = tm j) (hO : ∀ j, tm (2 * j + 1) = !tm j) :
    ∀ p : ℕ, 0 < p → ∀ i : ℕ, ¬ ∀ k < 2 * p, tm (i + k) = tm (i + k + p) := by
  have hpr : ∀ m : ℕ, m % 2 = 0 → tm m ≠ tm (m + 1) := by
    intro m hm
    obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j := ⟨m / 2, by omega⟩
    rw [hE, hO]
    cases tm j <;> simp
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp i hc
    rcases Nat.even_or_odd p with ⟨q, hq⟩ | ⟨q, hq⟩
    · -- even period: halve
      have hq0 : 0 < q := by omega
      apply ih q (by omega) hq0 ((i + 1) / 2)
      intro k hk
      rcases Nat.even_or_odd i with ⟨a, ha⟩ | ⟨a, ha⟩
      · have h1 := hc (2 * k) (by omega)
        have e1 : i + 2 * k = 2 * ((i + 1) / 2 + k) := by omega
        have e2 : i + 2 * k + p = 2 * ((i + 1) / 2 + k + q) := by omega
        rw [e2, e1, hE, hE] at h1
        exact h1
      · have h1 := hc (2 * k + 1) (by omega)
        have e1 : i + (2 * k + 1) = 2 * ((i + 1) / 2 + k) := by omega
        have e2 : i + (2 * k + 1) + p = 2 * ((i + 1) / 2 + k + q) := by omega
        rw [e2, e1, hE, hE] at h1
        exact h1
    · rcases Nat.eq_zero_or_pos q with rfl | hq1
      · -- period 1
        have h0 := hc 0 (by omega)
        have h1 := hc 1 (by omega)
        rcases Nat.even_or_odd i with ⟨a, ha⟩ | ⟨a, ha⟩
        · exact hpr i (by omega) (by simpa [hq] using h0)
        · exact hpr (i + 1) (by omega) (by simpa [hq, add_assoc] using h1)
      · -- odd period at least 3: alternation, then a cube of period 2
        have halt : ∀ m, i + p ≤ m → m + 2 ≤ i + 3 * p → tm m ≠ tm (m + 1) := by
          intro m hm1 hm2
          rcases Nat.even_or_odd m with ⟨c, hc'⟩ | ⟨c, hc'⟩
          · exact hpr m (by omega)
          · have hA := hc (m - p - i) (by omega)
            have hB := hc (m - p - i + 1) (by omega)
            have e1 : i + (m - p - i) = m - p := by omega
            have e2 : i + (m - p - i) + p = m := by omega
            have e3 : i + (m - p - i + 1) = m - p + 1 := by omega
            have e4 : i + (m - p - i + 1) + p = m + 1 := by omega
            rw [e2, e1] at hA
            rw [e4, e3] at hB
            rw [← hA, ← hB]
            exact hpr (m - p) (by omega)
        apply ih 2 (by omega) (by norm_num) (i + p)
        intro k hk
        have h1 := halt (i + p + k) (by omega) (by omega)
        have h2 := halt (i + p + k + 1) (by omega) (by omega)
        exact bool_trans h1 h2

/-- There are binary cube-free words of each length. -/
lemma cube_free : ∀ m : ℕ, ∃ X : List (Fin 2), X.length = m ∧
    ∀ i b : ℕ, 0 < b → i + 3 * b ≤ m → ∃ k < 2 * b, X[i + k]? ≠ X[i + k + b]? := by
  intro m
  obtain ⟨tm, hE, hO⟩ := thue_morse
  have hget : ∀ j < m, ((List.range m).map (fun j => if tm j then (1 : Fin 2) else 0))[j]? =
      some (if tm j then (1 : Fin 2) else 0) := by
    intro j hj
    simp [hj]
  refine ⟨(List.range m).map (fun j => if tm j then (1 : Fin 2) else 0), by simp,
    fun i b hb hib => ?_⟩
  by_contra hall
  push Not at hall
  apply no_cube hE hO b hb i
  intro k hk
  have h1 := hall k hk
  rw [hget _ (by omega), hget _ (by omega)] at h1
  have h2 := Option.some_injective _ h1
  cases h3 : tm (i + k) <;> cases h4 : tm (i + k + b) <;> simp_all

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

/-- There are periods of arbitrarily large rank. -/
lemma large_periods
    {h d n p : ℕ}
    {dc : Subgroup (FreeGroup (Fin 2)) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → Prop}
    {per : Subgroup (FreeGroup (Fin 2)) → ℕ → FreeGroup (Fin 2) → Prop}
    {sec : Subgroup (FreeGroup (Fin 2)) → ℕ → Set (FreeGroup (Fin 2))}
    {rel : Set ℕ → ℕ → Subgroup (FreeGroup (Fin 2))}
    (hP : ∀ K i A, per K i A ↔ A.norm = i ∧
        (∀ B, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord)
    (hS : ∀ K i, sec K i = {w | ∃ A T, per K i A ∧
        (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
          (T.norm = S.norm ∧ Encodable.encode T.toWord ≤ Encodable.encode S.toWord)) ∧
        (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
            ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
          ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
            w = of 1 * A ^ (n + 1) *
              ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))})
    (h0 : ∀ J, rel J 0 = ⊥)
    (hR : ∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set (FreeGroup (Fin 2))) ∪
        {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
        {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)}))
    (h4 : ∀ (J : Finset ℕ) (i : ℕ) (X : List (Fin 2)), X ≠ [] →
        (X.map FreeGroup.of).prod ^ p ∈ rel (J : Set ℕ) i →
        ∃ B : List (Fin 2), B ≠ [] ∧ B.length ≤ i ∧
          (List.replicate 20 B).flatten <:+: (List.replicate (p + 1) X).flatten)
    (J : Finset ℕ) (r : ℕ) : ∃ i : ℕ, r ≤ i ∧
        ∃ A : FreeGroup (Fin 2), per (rel (J : Set ℕ) i) (i + 1) A := by
  classical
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
  obtain ⟨X, hXl, hX⟩ := cube_free (20 * i₀ + 1)
  have hX0 : X ≠ [] := by
    rintro rfl
    simp at hXl
  obtain ⟨B, hB0, hBi, l, r', hlr⟩ := h4 J i₀ X hX0 (hlim (pow_mem_lim hP h0 hR _ _))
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

/-- New relations: a rank of large index adds a relation. -/
lemma new_relation
    {h d n p : ℕ}
    {dc : Subgroup (FreeGroup (Fin 2)) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → Prop}
    {per : Subgroup (FreeGroup (Fin 2)) → ℕ → FreeGroup (Fin 2) → Prop}
    {sec : Subgroup (FreeGroup (Fin 2)) → ℕ → Set (FreeGroup (Fin 2))}
    {rel : Set ℕ → ℕ → Subgroup (FreeGroup (Fin 2))}
    (hD : ∀ K A x y, dc K A x y ↔ ∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K)
    (hP : ∀ K i A, per K i A ↔ A.norm = i ∧
        (∀ B, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord)
    (hS : ∀ K i, sec K i = {w | ∃ A T, per K i A ∧
        (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
          (T.norm = S.norm ∧ Encodable.encode T.toWord ≤ Encodable.encode S.toWord)) ∧
        (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
            ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
          ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
            w = of 1 * A ^ (n + 1) *
              ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))})
    (h0 : ∀ J, rel J 0 = ⊥)
    (hR : ∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set (FreeGroup (Fin 2))) ∪
        {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
        {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)}))
    (hp : p.Prime) (hh : 1 ≤ h) (hd : 1 ≤ d) (J : Finset ℕ)
    (h1 : ∀ i : ℕ, (∀ j ∈ J, j ≤ i) → ∀ x : FreeGroup (Fin 2),
        x.norm ≤ h * (d + n + 2 * h) * (i + 1) →
        x ∈ (⨆ k, rel (J : Set ℕ) k) → x ∈ rel (J : Set ℕ) i)
    (h2 : ∀ i : ℕ, ∀ w ∈ sec (rel (J : Set ℕ) i) (i + 1), w ∉ rel (J : Set ℕ) i)
    (h3 : ∀ r : ℕ, ∃ i : ℕ, r ≤ i ∧
        ∃ A : FreeGroup (Fin 2), per (rel (J : Set ℕ) i) (i + 1) A)
    (r : ℕ) : ∃ i : ℕ, r < i ∧
        (⨆ k, rel (insert i (J : Set ℕ)) k) ≠ ⨆ k, rel (J : Set ℕ) k := by
  classical
  have hN : ((⨆ k, rel (J : Set ℕ) k)).Normal := lim_normal h0 hR _
  let N : Subgroup (FreeGroup (Fin 2)) := (⨆ k, rel (J : Set ℕ) k)
  let G := FreeGroup (Fin 2) ⧸ N
  have hexp : ∀ x : FreeGroup (Fin 2), (x : G) ^ p = 1 := by
    intro x
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact pow_mem_lim hP h0 hR _ x
  have hJs : ∀ i, J.sup id ≤ i → ∀ j ∈ J, j ≤ i := fun i hi j hj =>
    (Finset.le_sup (f := id) hj).trans hi
  have hc : 2 ≤ h * (d + n + 2 * h) := by nlinarith
  -- a period of large rank is not a short power in the limit
  have hshort : ∀ i, J.sup id ≤ i → ∀ A, per (rel (J : Set ℕ) i) (i + 1) A →
      ∀ B : FreeGroup (Fin 2), ∀ k : ℕ, B.norm ≤ i → (B ^ k).norm ≤ i + 1 →
        (A : G) ≠ (B : G) ^ k := by
    intro i hi A hA B k hB hBk hAB
    rw [hP] at hA
    have h4 : A * (B ^ k)⁻¹ ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        QuotientGroup.mk_pow, mul_inv_eq_one]
      exact hAB
    have h5 : (A * (B ^ k)⁻¹).norm ≤ h * (d + n + 2 * h) * (i + 1) := by
      refine (FreeGroup.norm_mul_le _ _).trans ?_
      rw [FreeGroup.norm_inv_eq, hA.1]
      nlinarith
    have h6 := h1 i (hJs i hi) _ h5 h4
    exact hA.2.1 B (by omega) k ⟨1, by simpa using h6⟩
  -- the limit is infinite
  have hinf : Infinite G := by
    by_contra hfin
    have : Finite G := not_infinite_iff_finite.mp hfin
    letI : Fintype G := Fintype.ofFinite G
    let M : ℕ := Finset.univ.sup (fun g : G => (Quotient.out g).norm)
    obtain ⟨i, hi, A, hA⟩ := h3 (max (J.sup id) M)
    have hM : (Quotient.out (A : G)).norm ≤ M :=
      Finset.le_sup (f := fun g : G => (Quotient.out g).norm) (Finset.mem_univ (A : G))
    refine hshort i (by omega) A hA (Quotient.out (A : G)) 1 (by omega)
      (by rw [pow_one]; omega) ?_
    rw [pow_one]
    exact (QuotientGroup.out_eq' _).symm
  -- the first generator is nontrivial in the limit
  have ha1 : ((FreeGroup.of 0 : FreeGroup (Fin 2)) : G) ≠ 1 := by
    intro h0
    have htop : ∀ g : G, g ∈ Subgroup.zpowers ((FreeGroup.of 1 : FreeGroup (Fin 2)) : G) := by
      intro g
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
      have h4 : (⊤ : Subgroup (FreeGroup (Fin 2))) ≤ (Subgroup.zpowers
          ((FreeGroup.of 1 : FreeGroup (Fin 2)) : G)).comap (QuotientGroup.mk' N) := by
        rw [← FreeGroup.closure_range_of (Fin 2), Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · refine Subgroup.mem_comap.mpr ?_
          have h5 : QuotientGroup.mk' N (FreeGroup.of 0) = 1 := h0
          exact h5 ▸ one_mem _
        · exact Subgroup.mem_zpowers _
      exact h4 (Subgroup.mem_top x)
    have hfin : Finite G := by
      refine Finite.of_surjective
        (fun m : Fin p => ((FreeGroup.of 1 : FreeGroup (Fin 2)) : G) ^ (m : ℕ)) ?_
      intro g
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (htop g)
      obtain ⟨m, hm⟩ := zpow_eq_fin hp.pos (hexp (FreeGroup.of 1)) k
      exact ⟨m, by rw [← hk, hm]⟩
    exact not_finite G
  -- a finite set of elements that no pair of double cosets covers
  obtain ⟨E, hE⟩ := Infinite.exists_subset_card_eq G (2 * (p * p) + 1)
  let M : ℕ := E.sup (fun g : G => (Quotient.out g).norm)
  obtain ⟨i, hi, A, hA⟩ := h3 (max (max r (J.sup id)) (max M p))
  have hir : r ≤ i := by omega
  have hAn : A.norm = i + 1 := ((hP _ _ _).mp hA).1
  have hiJ : J.sup id ≤ i := by omega
  have hiM : M ≤ i := by omega
  have hip : p ≤ i := by omega
  have hK : (rel (J : Set ℕ) i).Normal := rel_normal h0 hR _ _
  have hKN : rel (J : Set ℕ) i ≤ N := le_iSup (rel (J : Set ℕ)) i
  let D : Finset G := Finset.univ.image (fun q : Bool × Fin p × Fin p =>
    (A : G) ^ (q.2.1 : ℕ) * (if q.1 then ((FreeGroup.of 0 : FreeGroup (Fin 2)) : G) else 1) *
      (A : G) ^ (q.2.2 : ℕ))
  have hDc : D.card ≤ 2 * (p * p) := by
    refine Finset.card_image_le.trans ?_
    simp [Fintype.card_prod]
  obtain ⟨g, hgE, hgD⟩ : ∃ g ∈ E, g ∉ D := by
    by_contra hall
    push Not at hall
    have := Finset.card_le_card (fun g hg => hall g hg : E ⊆ D)
    omega
  have hD1 : ∀ k l : ℤ, g ≠ (A : G) ^ k * (A : G) ^ l := by
    rintro k l rfl
    obtain ⟨m, hm⟩ := zpow_eq_fin hp.pos (hexp A) k
    obtain ⟨m', hm'⟩ := zpow_eq_fin hp.pos (hexp A) l
    exact hgD (Finset.mem_image.mpr ⟨(false, m, m'), Finset.mem_univ _, by simp [hm, hm']⟩)
  have hD2 : ∀ k l : ℤ, g ≠ (A : G) ^ k * ((FreeGroup.of 0 : FreeGroup (Fin 2)) : G) *
      (A : G) ^ l := by
    rintro k l rfl
    obtain ⟨m, hm⟩ := zpow_eq_fin hp.pos (hexp A) k
    obtain ⟨m', hm'⟩ := zpow_eq_fin hp.pos (hexp A) l
    exact hgD (Finset.mem_image.mpr ⟨(true, m, m'), Finset.mem_univ _, by simp [hm, hm']⟩)
  -- the double coset relation passes to the limit
  have hpass : ∀ x y : FreeGroup (Fin 2), dc (rel (J : Set ℕ) i) A x y →
      ∃ k l : ℤ, (y : G) = (A : G) ^ k * (x : G) * (A : G) ^ l := by
    intro x y hxy
    obtain ⟨k, l, hkl⟩ := (hD _ _ _ _).mp hxy
    exact (inDC_iff N A x y).mp ⟨k, l, hKN hkl⟩
  let T₀ : FreeGroup (Fin 2) := Quotient.out g
  have hT₀g : (T₀ : G) = g := QuotientGroup.out_eq' g
  have hT₀ : T₀.norm ≤ i :=
    (Finset.le_sup (f := fun g : G => (Quotient.out g).norm) hgE).trans hiM
  let f : FreeGroup (Fin 2) → ℕ ×ₗ ℕ := fun x => toLex (x.norm, Encodable.encode x.toWord)
  obtain ⟨T, hT, hTmin⟩ := (InvImage.wf f wellFounded_lt).has_min
    {x | dc (rel (J : Set ℕ) i) A T₀ x} ⟨T₀, (hD _ _ _ _).mpr ⟨0, 0, by simp⟩⟩
  have hTmin' : ∀ S : FreeGroup (Fin 2), dc (rel (J : Set ℕ) i) A T₀ S →
      T.norm < S.norm ∨ (T.norm = S.norm ∧ Encodable.encode T.toWord ≤ Encodable.encode S.toWord) := by
    intro S hS
    have h4 := hTmin S hS
    simp only [InvImage, f, Prod.Lex.toLex_lt_toLex] at h4
    omega
  obtain ⟨k₀, l₀, hT₀T⟩ := hpass _ _ hT
  rw [hT₀g] at hT₀T
  have hgT : g = (A : G) ^ (-k₀) * (T : G) * (A : G) ^ (-l₀) := by
    rw [hT₀T]
    group
  have hY : T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S : FreeGroup (Fin 2),
      dc (rel (J : Set ℕ) i) A T S → T.norm < S.norm ∨ (T.norm = S.norm ∧
        Encodable.encode T.toWord ≤ Encodable.encode S.toWord) := by
    refine ⟨?_, ?_, ?_⟩
    · intro hT1
      apply hD1 (-k₀) (-l₀)
      rw [hgT, hT1]
      simp
    · have h4 := hTmin' T₀ ((hD _ _ _ _).mpr ⟨0, 0, by simp⟩)
      rw [hAn]
      have h5 : 1 * (i + 1) ≤ d * (i + 1) := Nat.mul_le_mul_right _ hd
      omega
    · intro S hS
      apply hTmin'
      obtain ⟨k, l, hkl⟩ := ((hD _ _ _ _).trans (inDC_iff _ _ _ _)).mp hT
      obtain ⟨k', l', hkl'⟩ := ((hD _ _ _ _).trans (inDC_iff _ _ _ _)).mp hS
      rw [hD, inDC_iff]
      refine ⟨k' + k, l + l', ?_⟩
      rw [hkl', hkl, zpow_add, zpow_add]
      group
  have hcyc : ¬ ∃ k : ℤ, (A ^ k)⁻¹ * FreeGroup.of 0 ∈ rel (J : Set ℕ) i := by
    rintro ⟨k, hk⟩
    have h4 : ((FreeGroup.of 0 : FreeGroup (Fin 2)) : G) = (A : G) ^ k := by
      have := QuotientGroup.eq.mpr (hKN hk)
      rw [← this, QuotientGroup.mk_zpow]
    have hndvd : ¬ (p : ℤ) ∣ k := by
      rintro ⟨q, rfl⟩
      apply ha1
      rw [h4, zpow_mul, zpow_natCast, hexp, one_zpow]
    have hcop : IsCoprime (p : ℤ) k := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd
    obtain ⟨s, t, hst⟩ := hcop
    have h5 : (A : G) = ((FreeGroup.of 0 : FreeGroup (Fin 2)) : G) ^ t := by
      calc (A : G) = (A : G) ^ (s * p + t * k) := by rw [hst, zpow_one]
        _ = ((A : G) ^ (p : ℤ)) ^ s * ((A : G) ^ k) ^ t := by
          rw [zpow_add, mul_comm s, mul_comm t, zpow_mul, zpow_mul]
        _ = _ := by rw [zpow_natCast, hexp, one_zpow, one_mul, h4]
    obtain ⟨m, hm⟩ := zpow_eq_fin hp.pos (hexp (FreeGroup.of 0)) t
    refine hshort i hiJ A hA (FreeGroup.of 0) m ?_ ?_ (h5.trans hm)
    · rw [FreeGroup.norm_of]
      have := hp.two_le
      omega
    · refine (norm_pow_le _ _).trans ?_
      rw [FreeGroup.norm_of]
      have := m.2
      omega
  have hdc : ¬ dc (rel (J : Set ℕ) i) A (FreeGroup.of 0) T := by
    intro h4
    obtain ⟨k, l, hkl⟩ := hpass _ _ h4
    apply hD2 (-k₀ + k) (l + -l₀)
    rw [hgT, hkl, zpow_add, zpow_add]
    group
  have hw : FreeGroup.of 0 * A ^ n *
      ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod ∈
        sec (rel (J : Set ℕ) i) (i + 1) := by
    rw [hS]
    exact ⟨A, T, hA, hY, Or.inl ⟨hcyc, hdc, rfl⟩⟩
  refine ⟨i + 1, by omega, fun heq => ?_⟩
  refine h2 i _ hw (h1 i (hJs i hiJ) _ ?_ ?_)
  · have h4 := norm_block_le (m := n) hh 0 (by rw [hAn]; omega) hY.2.1
    rwa [hAn] at h4
  · rw [← heq]
    refine le_iSup (rel (insert (i + 1) (J : Set ℕ))) (i + 1) ?_
    have h4 : rel (insert (i + 1) (J : Set ℕ)) i = rel (J : Set ℕ) i := by
      refine rel_congr h0 hR (r := i) (fun j hj => ?_) i le_rfl
      simp only [Set.mem_insert_iff]
      constructor
      · rintro (h5 | h5)
        · omega
        · exact h5
      · exact Or.inr
    rw [hR, h4]
    exact Subgroup.subset_normalClosure (Or.inr ⟨Set.mem_insert _ _, hw⟩)

/-! ### From the kernels to the marked groups -/

section
variable {p : ℕ}

lemma two_gen_cases {N : Subgroup (FreeGroup (Fin 2))} [N.Normal] {u v : FreeGroup (Fin 2)}
    (h : (∃ z : FreeGroup (Fin 2), u ∈ Subgroup.zpowers z ⊔ N ∧ v ∈ Subgroup.zpowers z ⊔ N) ∨
      Subgroup.closure {u, v} ⊔ N = ⊤) :
    (∃ z : FreeGroup (Fin 2) ⧸ N, QuotientGroup.mk' N u ∈ Subgroup.zpowers z ∧
        QuotientGroup.mk' N v ∈ Subgroup.zpowers z) ∨
      Subgroup.closure {QuotientGroup.mk' N u, QuotientGroup.mk' N v} = ⊤ := by
  have hmapN : N.map (QuotientGroup.mk' N) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hx)
  rcases h with ⟨z, hu, hv⟩ | h
  · have hz : (Subgroup.zpowers z ⊔ N).map (QuotientGroup.mk' N) =
        Subgroup.zpowers (QuotientGroup.mk' N z) := by
      rw [Subgroup.map_sup, hmapN, sup_bot_eq, MonoidHom.map_zpowers]
    exact Or.inl ⟨_, hz ▸ Subgroup.mem_map_of_mem _ hu, hz ▸ Subgroup.mem_map_of_mem _ hv⟩
  · right
    have h3 := congrArg (Subgroup.map (QuotientGroup.mk' N)) h
    rw [Subgroup.map_sup, hmapN, sup_bot_eq, MonoidHom.map_closure, Set.image_pair,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)] at h3
    exact h3

/-- In a group of prime exponent, two elements of one cyclic subgroup are powers of each other. -/
lemma mem_zpowers_of_common {G : Type} [Group G] (hp : p.Prime) (hexp : ∀ g : G, g ^ p = 1)
    {x y z : G} (hx : x ≠ 1) (hxz : x ∈ Subgroup.zpowers z) (hyz : y ∈ Subgroup.zpowers z) :
    y ∈ Subgroup.zpowers x := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hord : ∀ g : G, g ≠ 1 → Nat.card (Subgroup.zpowers g) = p := fun g hg => by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (hexp g) hg
  have hz1 : z ≠ 1 := by
    rintro rfl
    exact hx (by simpa using hxz)
  haveI : Finite (Subgroup.zpowers z) :=
    Nat.finite_of_card_ne_zero (by rw [hord z hz1]; exact hp.ne_zero)
  have heq : Subgroup.zpowers x = Subgroup.zpowers z :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxz) (by rw [hord x hx, hord z hz1])
  rw [heq]
  exact hyz

/-- Two commuting elements of finite order that generate the group: the group is finite. -/
lemma finite_of_commuting_pair {G : Type} [Group G] (hp : 0 < p) (hexp : ∀ g : G, g ^ p = 1)
    {x y : G} (hxy : Commute y x) (htop : Subgroup.closure ({x, y} : Set G) = ⊤) : Finite G := by
  have key : ∀ g : G, ∃ a b : ℤ, g = x ^ a * y ^ b := by
    intro g
    have hg : g ∈ Subgroup.closure ({x, y} : Set G) := htop ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    | one => exact ⟨0, 0, by simp⟩
    | mul g g' _ _ h1 h2 =>
      obtain ⟨a, b, rfl⟩ := h1
      obtain ⟨c, e, rfl⟩ := h2
      refine ⟨a + c, b + e, ?_⟩
      rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (y ^ b), (hxy.zpow_zpow b c).eq]
      simp only [mul_assoc]
    | inv g _ h1 =>
      obtain ⟨a, b, rfl⟩ := h1
      refine ⟨-a, -b, ?_⟩
      rw [mul_inv_rev, ← zpow_neg, ← zpow_neg, (hxy.zpow_zpow (-b) (-a)).eq]
  refine Finite.of_surjective (fun m : Fin p × Fin p => x ^ (m.1 : ℕ) * y ^ (m.2 : ℕ)) ?_
  intro g
  obtain ⟨a, b, rfl⟩ := key g
  obtain ⟨m, hm⟩ := zpow_eq_fin hp (hexp x) a
  obtain ⟨m', hm'⟩ := zpow_eq_fin hp (hexp y) b
  exact ⟨(m, m'), by simp only [hm, hm']⟩

variable {L : Set ℕ → Subgroup (FreeGroup (Fin 2))}

/-- A finite set outside the kernel for finite `J` avoids a larger normal subgroup. -/
lemma residual (hN : ∀ J, (L J).Normal)
    (hbound : ∀ (J : Set ℕ) (r : ℕ) (x : FreeGroup (Fin 2)), x.norm ≤ r → x ∈ L J →
      x ∈ L {i | i ∈ J ∧ i ≤ r})
    (hle : ∀ (I J : Set ℕ) (r : ℕ), (∀ i ∈ I, i ≤ r) → (∀ i ≤ r, (i ∈ I ↔ i ∈ J)) → L I ≤ L J)
    (hnew : ∀ (J : Finset ℕ) (r : ℕ), ∃ i : ℕ, r < i ∧ L (insert i (J : Set ℕ)) ≠ L (J : Set ℕ))
    (J : Finset ℕ) (W : Finset (FreeGroup (Fin 2))) (hW : ∀ w ∈ W, w ∉ L (J : Set ℕ)) :
    ∃ M : Subgroup (FreeGroup (Fin 2)), M.Normal ∧ L (J : Set ℕ) < M ∧ ∀ w ∈ W, w ∉ M := by
  let r : ℕ := max (J.sup id) (W.sup FreeGroup.norm)
  have hJr : ∀ i ∈ J, i ≤ r := fun i hi => le_max_of_le_left (Finset.le_sup (f := id) hi)
  have hWr : ∀ w ∈ W, w.norm ≤ r := fun w hw => le_max_of_le_right (Finset.le_sup hw)
  obtain ⟨i, hi, hne⟩ := hnew J r
  refine ⟨L (insert i (J : Set ℕ)), hN _, ?_, ?_⟩
  · refine lt_of_le_of_ne (hle _ _ r (fun j hj => hJr j hj) fun j hj => ?_) hne.symm
    simp only [Set.mem_insert_iff, Finset.mem_coe]
    constructor
    · exact Or.inr
    · rintro (rfl | hj')
      · omega
      · exact hj'
  · intro w hw hmem
    apply hW w hw
    have h4 := hbound _ r w (hWr w hw) hmem
    have h5 : {j | j ∈ insert i (J : Set ℕ) ∧ j ≤ r} = (J : Set ℕ) := by
      ext j
      simp only [Set.mem_insert_iff, Finset.mem_coe, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨rfl | hj, hjr⟩
        · omega
        · exact hj
      · exact fun hj => ⟨Or.inr hj, hJr j hj⟩
    rwa [h5] at h4

/-- For finite `J` the group is infinite. -/
lemma infinite_finset (hN : ∀ J, (L J).Normal)
    (hres : ∀ (J : Finset ℕ) (W : Finset (FreeGroup (Fin 2))), (∀ w ∈ W, w ∉ L (J : Set ℕ)) →
      ∃ M : Subgroup (FreeGroup (Fin 2)), M.Normal ∧ L (J : Set ℕ) < M ∧ ∀ w ∈ W, w ∉ M)
    (J : Finset ℕ) : Infinite (FreeGroup (Fin 2) ⧸ L (J : Set ℕ)) := by
  classical
  by_contra hfin
  haveI : Finite (FreeGroup (Fin 2) ⧸ L (J : Set ℕ)) := not_infinite_iff_finite.mp hfin
  letI : Fintype (FreeGroup (Fin 2) ⧸ L (J : Set ℕ)) := Fintype.ofFinite _
  haveI := hN (J : Set ℕ)
  obtain ⟨M, -, hlt, hM⟩ := hres J ((Finset.univ.image
    (fun g : FreeGroup (Fin 2) ⧸ L (J : Set ℕ) => Quotient.out g)).filter
      (fun w => w ∉ L (J : Set ℕ))) (fun w hw => (Finset.mem_filter.mp hw).2)
  obtain ⟨x, hxM, hxL⟩ := SetLike.exists_of_lt hlt
  have h1 : x⁻¹ * Quotient.out (x : FreeGroup (Fin 2) ⧸ L (J : Set ℕ)) ∈ L (J : Set ℕ) := by
    rw [← QuotientGroup.eq]
    exact (QuotientGroup.out_eq' _).symm
  refine hM (Quotient.out (x : FreeGroup (Fin 2) ⧸ L (J : Set ℕ))) (Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun h2 => hxL ?_⟩) ?_
  · have h3 := mul_mem h2 (inv_mem h1)
    simpa using h3
  · have h3 := mul_mem hxM (hlt.le h1)
    simpa using h3

/-- For each `J` the group is infinite: a finite quotient has a finitely generated kernel, and
the length bound puts the generators in the kernel for a finite part of `J`. -/
lemma infinite_all
    (hbound : ∀ (J : Set ℕ) (r : ℕ) (x : FreeGroup (Fin 2)), x.norm ≤ r → x ∈ L J →
      x ∈ L {i | i ∈ J ∧ i ≤ r})
    (hle : ∀ (I J : Set ℕ) (r : ℕ), (∀ i ∈ I, i ≤ r) → (∀ i ≤ r, (i ∈ I ↔ i ∈ J)) → L I ≤ L J)
    (hinf : ∀ J : Finset ℕ, Infinite (FreeGroup (Fin 2) ⧸ L (J : Set ℕ)))
    (J : Set ℕ) : Infinite (FreeGroup (Fin 2) ⧸ L J) := by
  classical
  by_contra hfin
  haveI : Finite (FreeGroup (Fin 2) ⧸ L J) := not_infinite_iff_finite.mp hfin
  have hidx : (L J).index ≠ 0 := by
    rw [Subgroup.index]
    exact Nat.card_pos.ne'
  haveI : (L J).FiniteIndex := ⟨hidx⟩
  have hfg : (L J).FG := (Group.fg_iff_subgroup_fg _).mp inferInstance
  obtain ⟨S, hS⟩ := hfg
  let R : ℕ := S.sup FreeGroup.norm
  let J' : Finset ℕ := (Finset.range (R + 1)).filter (fun i => i ∈ J)
  have hJ' : (J' : Set ℕ) = {j | j ∈ J ∧ j ≤ R} := by
    ext j
    simp only [J', Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨b, by omega⟩
    · rintro ⟨a, b⟩
      exact ⟨by omega, a⟩
  have heq : L J = L (J' : Set ℕ) := by
    refine le_antisymm ?_ (hle _ _ R ?_ ?_)
    · rw [← hS, Subgroup.closure_le]
      intro x hx
      rw [hJ']
      exact hbound J R x (Finset.le_sup (f := FreeGroup.norm) hx)
        (hS ▸ Subgroup.subset_closure hx)
    · intro i hi
      rw [hJ'] at hi
      exact hi.2
    · intro i hi
      rw [hJ']
      exact ⟨fun a => a.1, fun a => ⟨a, hi⟩⟩
  have h2 := hinf J'
  rw [← heq] at h2
  exact not_finite (FreeGroup (Fin 2) ⧸ L J)

/-- For finite `J` the centralizer of a nontrivial element `u` consists of the powers of `u`.
Commuting `u, v` stay commuting for a cofinite `C` that agrees with `J` up to a large rank. The pair
property for `C` gives `v = u ^ m`, and the length bound brings this relation back to `J`. -/
lemma centralizer (hp : p.Prime) (hN : ∀ J, (L J).Normal)
    (hpow : ∀ (J : Set ℕ) (x : FreeGroup (Fin 2)), x ^ p ∈ L J)
    (hbound : ∀ (J : Set ℕ) (r : ℕ) (x : FreeGroup (Fin 2)), x.norm ≤ r → x ∈ L J →
      x ∈ L {i | i ∈ J ∧ i ≤ r})
    (hle : ∀ (I J : Set ℕ) (r : ℕ), (∀ i ∈ I, i ≤ r) → (∀ i ≤ r, (i ∈ I ↔ i ∈ J)) → L I ≤ L J)
    (hinf : ∀ J : Set ℕ, Infinite (FreeGroup (Fin 2) ⧸ L J))
    (hpair : ∀ (J : Set ℕ) (r : ℕ), (∀ i : ℕ, r < i → i ∈ J) → ∀ u v : FreeGroup (Fin 2),
        (∃ z : FreeGroup (Fin 2), u ∈ Subgroup.zpowers z ⊔ L J ∧ v ∈ Subgroup.zpowers z ⊔ L J) ∨
        Subgroup.closure {u, v} ⊔ L J = ⊤)
    (J : Finset ℕ) (u v : FreeGroup (Fin 2)) (hu : u ∉ L (J : Set ℕ))
    (huv : (u * v)⁻¹ * (v * u) ∈ L (J : Set ℕ)) :
    ∃ m : Fin p, (u ^ (m : ℕ))⁻¹ * v ∈ L (J : Set ℕ) := by
  let r : ℕ := max (J.sup id) (p * u.norm + v.norm)
  have hJr : ∀ i ∈ J, i ≤ r := fun i hi => le_max_of_le_left (Finset.le_sup (f := id) hi)
  have hr : p * u.norm + v.norm ≤ r := le_max_right _ _
  have hur : u.norm ≤ r := by
    have := hp.two_le
    nlinarith
  let C : Set ℕ := {i | i ∈ J ∨ r < i}
  have hCr : {j | j ∈ C ∧ j ≤ r} = (J : Set ℕ) := by
    ext j
    simp only [C, Finset.mem_coe, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hj | hj, hjr⟩
      · exact hj
      · omega
    · exact fun hj => ⟨Or.inl hj, hJr j hj⟩
  have hJC : L (J : Set ℕ) ≤ L C := by
    refine hle _ _ r (fun j hj => hJr j hj) fun j hj => ?_
    simp only [C, Finset.mem_coe, Set.mem_ofPred_eq]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · omega
  have hback : ∀ x : FreeGroup (Fin 2), x.norm ≤ r → x ∈ L C → x ∈ L (J : Set ℕ) := by
    intro x hx hxC
    have h4 := hbound C r x hx hxC
    rwa [hCr] at h4
  haveI := hN C
  have hexp : ∀ g : FreeGroup (Fin 2) ⧸ L C, g ^ p = 1 := by
    intro g
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hpow C x
  have hu1 : QuotientGroup.mk' (L C) u ≠ 1 := fun h =>
    hu (hback u hur ((QuotientGroup.eq_one_iff u).mp h))
  rcases two_gen_cases (hpair C r (fun i hi => Or.inr hi) u v) with ⟨z, h1, h2⟩ | htop
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_common hp hexp hu1 h1 h2)
    obtain ⟨m, hm⟩ := zpow_eq_fin hp.pos (hexp (QuotientGroup.mk' (L C) u)) k
    refine ⟨m, hback _ ?_ ?_⟩
    · refine (FreeGroup.norm_mul_le _ _).trans ?_
      rw [FreeGroup.norm_inv_eq]
      have h5 := norm_pow_le u (m : ℕ)
      have h6 : (m : ℕ) * u.norm ≤ p * u.norm := Nat.mul_le_mul_right _ m.2.le
      omega
    · rw [← QuotientGroup.eq, QuotientGroup.mk_pow]
      exact hm.symm.trans hk
  · exfalso
    have hcomm : Commute (QuotientGroup.mk' (L C) v) (QuotientGroup.mk' (L C) u) := by
      have h5 := QuotientGroup.eq.mpr (hJC huv)
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul] at h5
      exact h5.symm
    haveI := finite_of_commuting_pair hp.pos hexp hcomm htop
    haveI := hinf C
    exact not_finite (FreeGroup (Fin 2) ⧸ L C)

/-- The marked groups `F₂ / L J` have all the properties of the target. -/
lemma assemble (hp : p.Prime) (hN : ∀ J, (L J).Normal)
    (hpow : ∀ (J : Set ℕ) (x : FreeGroup (Fin 2)), x ^ p ∈ L J)
    (hbound : ∀ (J : Set ℕ) (r : ℕ) (x : FreeGroup (Fin 2)), x.norm ≤ r → x ∈ L J →
      x ∈ L {i | i ∈ J ∧ i ≤ r})
    (hle : ∀ (I J : Set ℕ) (r : ℕ), (∀ i ∈ I, i ≤ r) → (∀ i ≤ r, (i ∈ I ↔ i ∈ J)) → L I ≤ L J)
    (hnew : ∀ (J : Finset ℕ) (r : ℕ), ∃ i : ℕ, r < i ∧ L (insert i (J : Set ℕ)) ≠ L (J : Set ℕ))
    (hpair : ∀ (J : Set ℕ) (r : ℕ), (∀ i : ℕ, r < i → i ∈ J) → ∀ u v : FreeGroup (Fin 2),
        (∃ z : FreeGroup (Fin 2), u ∈ Subgroup.zpowers z ⊔ L J ∧ v ∈ Subgroup.zpowers z ⊔ L J) ∨
        Subgroup.closure {u, v} ⊔ L J = ⊤) :
    OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2.H2 := by
  classical
  have hres := residual hN hbound hle hnew
  have hinf := infinite_all hbound hle (infinite_finset hN hres)
  have hcut : ∀ (J : Set ℕ) (x : FreeGroup (Fin 2)), x ∈ L J ↔ x ∈ L {i | i ∈ J ∧ i ≤ x.norm} :=
    fun J x => ⟨hbound J _ x le_rfl, fun h => hle {i | i ∈ J ∧ i ≤ x.norm} J x.norm
      (fun i hi => hi.2) (fun i hi => ⟨fun a => a.1, fun a => ⟨a, hi⟩⟩) h⟩
  let S : (ℕ → Bool) → Set ℕ := fun J => {i | J i = true}
  haveI hNS : ∀ J, (L (S J)).Normal := fun J => hN _
  have hfinset : ∀ J : ℕ → Bool, (∃ N : ℕ, ∀ i ≥ N, J i = false) →
      ∃ A : Finset ℕ, S J = (A : Set ℕ) := by
    rintro J ⟨N, hJN⟩
    refine ⟨(Finset.range N).filter (fun i => J i = true), ?_⟩
    ext i
    simp only [S, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    by_contra hi
    rw [hJN i (by omega)] at h
    exact absurd h (by decide)
  have hexp : ∀ (J : ℕ → Bool) (g : FreeGroup (Fin 2) ⧸ L (S J)), g ^ p = 1 := by
    intro J g
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hpow _ x
  refine ⟨p, hp, fun J => FreeGroup (Fin 2) ⧸ L (S J), fun J => inferInstance,
    fun J => QuotientGroup.mk' (L (S J)), fun J => QuotientGroup.mk'_surjective _, hexp,
    fun J => hinf _, ?_, ?_, ?_⟩
  · intro w
    refine ⟨w.norm + 1, fun I J hIJ => ?_⟩
    have h1 : {i | i ∈ S I ∧ i ≤ w.norm} = {i | i ∈ S J ∧ i ≤ w.norm} := by
      ext i
      simp only [S, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, b⟩
        exact ⟨by rw [← hIJ i (by omega)]; exact a, b⟩
      · rintro ⟨a, b⟩
        exact ⟨by rw [hIJ i (by omega)]; exact a, b⟩
    have h2 : w ∈ L (S I) ↔ w ∈ L (S J) := by
      rw [hcut (S I) w, hcut (S J) w, h1]
    exact (QuotientGroup.eq_one_iff w).trans (h2.trans (QuotientGroup.eq_one_iff w).symm)
  · rintro J ⟨N, hJN⟩ H hH
    by_cases hbot : H = ⊥
    · exact ⟨1, by rw [hbot]; exact bot_le⟩
    obtain ⟨⟨x, hxH⟩, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hbot
    have hx1 : x ≠ 1 := fun h => hx (Subtype.ext h)
    refine ⟨x, fun y hy => ?_⟩
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective _ y
    rcases two_gen_cases (hpair (S J) N (fun i hi => hJN i hi.le) u v) with ⟨z, h1, h2⟩ | htop
    · exact mem_zpowers_of_common hp (hexp J) hx1 h1 h2
    · exfalso
      apply hH
      rw [eq_top_iff, ← htop, Subgroup.closure_le]
      rintro a (rfl | rfl)
      · exact hxH
      · exact hy
  · intro J hJ
    obtain ⟨A, hA⟩ := hfinset J hJ
    refine ⟨fun g hg => ?_, fun g hg => ?_⟩
    · obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ g
      have hu : u ∉ L (S J) := fun h => hg ((QuotientGroup.eq_one_iff u).mpr h)
      obtain ⟨M, hMn, hlt, hM⟩ := hres A {u} (by
        intro w hw
        rw [Finset.mem_singleton.mp hw, ← hA]
        exact hu)
      rw [← hA] at hlt
      refine ⟨M.map (QuotientGroup.mk' (L (S J))),
        hMn.map _ (QuotientGroup.mk'_surjective _), ?_, ?_⟩
      · intro h0
        obtain ⟨x, hxM, hxL⟩ := SetLike.exists_of_lt hlt
        have h1 : QuotientGroup.mk' (L (S J)) x ∈ M.map (QuotientGroup.mk' (L (S J))) :=
          Subgroup.mem_map_of_mem _ hxM
        rw [h0, Subgroup.mem_bot] at h1
        exact hxL ((QuotientGroup.eq_one_iff x).mp h1)
      · rintro ⟨m, hm, hmu⟩
        have h1 : m⁻¹ * u ∈ L (S J) := QuotientGroup.eq.mp hmu
        have h2 := mul_mem hm (hlt.le h1)
        rw [mul_inv_cancel_left] at h2
        exact hM u (Finset.mem_singleton_self u) h2
    · obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ g
      have hu : u ∉ L (S J) := fun h => hg ((QuotientGroup.eq_one_iff u).mpr h)
      have hsub : {x : FreeGroup (Fin 2) ⧸ L (S J) | x * QuotientGroup.mk' (L (S J)) u =
          QuotientGroup.mk' (L (S J)) u * x} ⊆
          Set.range (fun m : Fin p => QuotientGroup.mk' (L (S J)) u ^ (m : ℕ)) := by
        intro x hx
        obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective _ x
        have h1 : (u * v)⁻¹ * (v * u) ∈ L (S J) := by
          rw [← QuotientGroup.eq, QuotientGroup.mk_mul, QuotientGroup.mk_mul]
          exact Eq.symm hx
        rw [hA] at h1 hu
        obtain ⟨m, hm⟩ := centralizer hp hN hpow hbound hle hinf hpair A u v hu h1
        rw [← hA, ← QuotientGroup.eq, QuotientGroup.mk_pow] at hm
        exact ⟨m, hm⟩
      exact ((Set.finite_range _).subset hsub).to_subtype

end

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2.H2 := by
  classical
  intro h1 h2 h3 h4
  obtain ⟨h, h1, h2, h3, h4, hh⟩ :=
    (h1.and (h2.and (h3.and (h4.and (eventually_ge_atTop 1))))).exists
  obtain ⟨d, h1, h2, h3, h4, hd⟩ :=
    (h1.and (h2.and (h3.and (h4.and (eventually_ge_atTop 1))))).exists
  obtain ⟨n, h1, h2, h3, h4⟩ := (h1.and (h2.and (h3.and h4))).exists
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp (h1.and (h2.and (h3.and h4)))
  obtain ⟨p, hpp, hp⟩ := Nat.exists_infinite_primes p₀
  obtain ⟨h1, h2, h3, h4⟩ := hp₀ p hpp
  obtain ⟨dc, per, sec, rel, hD, hP, hS, h0, hR⟩ := system h d n p
  replace h1 := h1 hp dc per sec rel hD hP hS h0 hR
  replace h2 := h2 hp dc per sec rel hD hP hS h0 hR
  replace h3 := h3 hp dc per sec rel hD hP hS h0 hR
  replace h4 := h4 hp dc per sec rel hD hP hS h0 hR
  refine assemble (p := p) (L := fun J => ⨆ k, rel J k) hp (lim_normal h0 hR)
    (pow_mem_lim hP h0 hR) ?_ (fun I J r => lim_le hP h0 hR) ?_ h2
  · intro J r x hx hxJ
    have h5 := h1 J r x (Or.inl hx) hxJ
    rw [← rel_congr h0 hR (I := {i | i ∈ J ∧ i ≤ r}) (J := J) (r := r)
      (fun i hi => ⟨fun a => a.1, fun a => ⟨a, hi⟩⟩) r le_rfl] at h5
    exact le_iSup (rel {i | i ∈ J ∧ i ≤ r}) r h5
  · intro J r
    exact new_relation hD hP hS h0 hR hp hh hd J
      (fun i hi x hx => h1 (J : Set ℕ) i x (Or.inr ⟨fun j hj => hi j hj, hx⟩)) (h3 J)
      (large_periods hP hS h0 hR h4 J) r

end OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1
