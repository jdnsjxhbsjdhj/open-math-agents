import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1
import Mathlib

/-!
Reduction of `Kourovka.1.74.kourovka_1_74.variants.tarski_monster.R1.H1.R1.H1`, after Klyachko,
Olshanskii and Osin, On topologizable and non-topologizable groups (arXiv:1210.7895), Section 4.
Credit: @bigdegenenergy

The construction is a list of specifications with one solution:
- `dc K A x y`: `y` is in the double coset of `x` for the cyclic subgroup of `A`, modulo `K`;
- `per K i A`: `A` is a period of rank `i` over the group with kernel `K` (it has length `i`, it is
  not conjugate to a power of a shorter word, and it has the least code in its class);
- `sec K i`: the relators `a A^n T A^(n+2) ... T A^(n+2h-2)` of the second type of rank `i`, where
  `T` is the shortest word of its double coset (least code for ties) and `|T| ≤ d |A|`;
- `rel J i`: the kernel of `F₂ → G(i, J)`; the supremum over `i` is the kernel of `F₂ → G(∞, J)`.

- `H1`: Lemma 4.5 (b), the length bound of the graded diagrams (Olshanskii, Lemma 23.16).
- `H2`: Lemma 4.3 (c), for cofinite `J` each pair is cyclic or generates (Olshanskii, Lemma 39.6).
- `H3`: Lemma 4.7, a new rank of arbitrarily large index adds a new relation.
- `main` proves the rest: the exponent law `x ^ p = 1` in `G(∞, J)` (Lemma 4.3 (b)), the uniformity
  of the construction, the natural maps `G(∞, J ∩ [1, r]) → G(∞, J)` (Lemma 4.5 (a)), and the
  passage from cofinite `J` to finite `J`.

The parameters follow the lowest parameter principle: `h`, `d`, `n`, `p` are each large with
respect to the previous ones.
-/

namespace OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1

open Filter FreeGroup

/-- Length bound (source: Lemma 4.5 (b)): a word of length at most `r` that is trivial in
`G(∞, J)` is trivial in `G(∞, J ∩ [1, r])`. -/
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
      ∀ (J : Set ℕ) (r : ℕ) (x : FreeGroup (Fin 2)), x.norm ≤ r →
        x ∈ (⨆ k, rel J k) → x ∈ ⨆ k, rel {i | i ∈ J ∧ i ≤ r} k

/-- Two-generator property (source: Lemma 4.3 (c)): for cofinite `J`, two elements of `G(∞, J)`
lie in one cyclic subgroup or generate the group. -/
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

/-- New relations (source: Lemma 4.7): for finite `J` there are ranks `i` of arbitrarily large
index such that `G(∞, J ∪ {i})` differs from `G(∞, J)`. -/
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
      ∀ (J : Finset ℕ) (r : ℕ), ∃ i : ℕ, r < i ∧
        (⨆ k, rel (insert i (J : Set ℕ)) k) ≠ ⨆ k, rel (J : Set ℕ) k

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

theorem main : H1 → H2 → H3 →
    OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3
  obtain ⟨h, h1, h2, h3⟩ := (h1.and (h2.and h3)).exists
  obtain ⟨d, h1, h2, h3⟩ := (h1.and (h2.and h3)).exists
  obtain ⟨n, h1, h2, h3⟩ := (h1.and (h2.and h3)).exists
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp (h1.and (h2.and h3))
  obtain ⟨p, hpp, hp⟩ := Nat.exists_infinite_primes p₀
  obtain ⟨h1, h2, h3⟩ := hp₀ p hpp
  obtain ⟨dc, per, sec, rel, hD, hP, hS, h0, hR⟩ := system h d n p
  replace h1 := h1 hp dc per sec rel hD hP hS h0 hR
  replace h2 := h2 hp dc per sec rel hD hP hS h0 hR
  replace h3 := h3 hp dc per sec rel hD hP hS h0 hR
  clear hp₀
  refine ⟨p, Set.range (fun J : Finset ℕ => (⨆ k, rel (J : Set ℕ) k)), hp, ⟨_, ∅, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨J, rfl⟩
    exact ⟨lim_normal h0 hR _, pow_mem_lim hP h0 hR _⟩
  · rintro _ ⟨J, rfl⟩ W hW
    let r : ℕ := max (J.sup id) (W.sup FreeGroup.norm)
    have hJr : ∀ i ∈ J, i ≤ r := fun i hi => le_max_of_le_left (Finset.le_sup (f := id) hi)
    have hWr : ∀ w ∈ W, w.norm ≤ r := fun w hw => le_max_of_le_right (Finset.le_sup hw)
    obtain ⟨i, hi, hne⟩ := h3 J r
    refine ⟨(⨆ k, rel (insert i (J : Set ℕ)) k), lim_normal h0 hR _, ?_, ?_⟩
    · refine lt_of_le_of_ne (lim_le hP h0 hR (r := r) (fun j hj => hJr j hj) fun j hj => ?_) hne.symm
      simp only [Set.mem_insert_iff, Finset.mem_coe]
      constructor
      · exact Or.inr
      · rintro (rfl | hj')
        · omega
        · exact hj'
    · intro w hw hmem
      apply hW w hw
      have h4 := h1 _ r w (hWr w hw) hmem
      have h5 : {j | j ∈ insert i (J : Set ℕ) ∧ j ≤ r} = (J : Set ℕ) := by
        ext j
        simp only [Set.mem_insert_iff, Finset.mem_coe, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨rfl | hj, hjr⟩
          · omega
          · exact hj
        · exact fun hj => ⟨Or.inr hj, hJr j hj⟩
      rwa [h5] at h4
  · rintro _ ⟨J, rfl⟩ W hW u v
    let r : ℕ := max (J.sup id) (W.sup FreeGroup.norm)
    have hJr : ∀ i ∈ J, i ≤ r := fun i hi => le_max_of_le_left (Finset.le_sup (f := id) hi)
    have hWr : ∀ w ∈ W, w.norm ≤ r := fun w hw => le_max_of_le_right (Finset.le_sup hw)
    let C : Set ℕ := {i | i ∈ J ∨ r < i}
    have hCr : {j | j ∈ C ∧ j ≤ r} = (J : Set ℕ) := by
      ext j
      simp only [C, Finset.mem_coe, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hj | hj, hjr⟩
        · exact hj
        · omega
      · exact fun hj => ⟨Or.inl hj, hJr j hj⟩
    have hWC : ∀ w ∈ W, w ∉ (⨆ k, rel C k) := by
      intro w hw hmem
      apply hW w hw
      have h4 := h1 _ r w (hWr w hw) hmem
      rwa [hCr] at h4
    -- a finite truncation of `C` contains any two given elements of the kernel
    have key : ∀ m m' : FreeGroup (Fin 2), m ∈ (⨆ k, rel C k) → m' ∈ (⨆ k, rel C k) →
        ∃ J' : Finset ℕ, (⨆ k, rel (J : Set ℕ) k) ≤ (⨆ k, rel (J' : Set ℕ) k) ∧
          (∀ w ∈ W, w ∉ (⨆ k, rel (J' : Set ℕ) k)) ∧
          m ∈ (⨆ k, rel (J' : Set ℕ) k) ∧ m' ∈ (⨆ k, rel (J' : Set ℕ) k) := by
      intro m m' hm hm'
      let R : ℕ := max r (max m.norm m'.norm)
      have hrR : r ≤ R := le_max_left _ _
      have hmR : m.norm ≤ R := le_max_of_le_right (le_max_left _ _)
      have hmR' : m'.norm ≤ R := le_max_of_le_right (le_max_right _ _)
      let J' : Finset ℕ := (Finset.range (R + 1)).filter (fun i => i ∈ C)
      have hJ' : (J' : Set ℕ) = {j | j ∈ C ∧ j ≤ R} := by
        ext j
        simp only [J', Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨a, b⟩
          exact ⟨b, by omega⟩
        · rintro ⟨a, b⟩
          exact ⟨by omega, a⟩
      refine ⟨J', ?_, ?_, ?_, ?_⟩
      · refine lim_le hP h0 hR (r := r) (fun j hj => hJr j hj) fun j hj => ?_
        rw [hJ', ← hCr]
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨a, b⟩
          exact ⟨a, by omega⟩
        · rintro ⟨a, b⟩
          exact ⟨a, hj⟩
      · intro w hw hmem
        refine hWC w hw (lim_le hP h0 hR (r := R) ?_ ?_ hmem)
        · intro j hj
          rw [hJ'] at hj
          exact hj.2
        · intro j hj
          rw [hJ']
          exact ⟨fun a => a.1, fun a => ⟨a, hj⟩⟩
      · rw [hJ']
        exact h1 _ R m hmR hm
      · rw [hJ']
        exact h1 _ R m' hmR' hm'
    have := lim_normal h0 hR C
    rcases h2 C r (fun i hi => Or.inr hi) u v with ⟨z, hu, hv⟩ | htop
    · obtain ⟨a, ha, m, hm, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hu
      obtain ⟨b, hb, m', hm', rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hv
      obtain ⟨J', hle, hav, hmJ, hmJ'⟩ := key m m' hm hm'
      exact ⟨_, ⟨J', rfl⟩, hle, hav, Or.inl ⟨z, Subgroup.mul_mem_sup ha hmJ,
        Subgroup.mul_mem_sup hb hmJ'⟩⟩
    · have hgen : ∀ i : Fin 2, ∃ c ∈ Subgroup.closure {u, v}, ∃ m ∈ (⨆ k, rel C k),
          c * m = FreeGroup.of i := by
        intro i
        exact Subgroup.mem_sup_of_normal_right.mp (htop ▸ Subgroup.mem_top _)
      obtain ⟨a, ha, m, hm, hmu⟩ := hgen 0
      obtain ⟨b, hb, m', hm', hmv⟩ := hgen 1
      obtain ⟨J', hle, hav, hmJ, hmJ'⟩ := key m m' hm hm'
      refine ⟨_, ⟨J', rfl⟩, hle, hav, Or.inr ?_⟩
      rw [eq_top_iff, ← FreeGroup.closure_range_of (Fin 2), Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hmu ▸ Subgroup.mul_mem_sup ha hmJ
      · exact hmv ▸ Subgroup.mul_mem_sup hb hmJ'

end OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1
