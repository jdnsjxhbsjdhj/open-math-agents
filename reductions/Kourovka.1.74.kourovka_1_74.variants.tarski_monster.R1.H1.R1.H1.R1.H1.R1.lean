import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1
import Mathlib

/-!
Reduction of `Kourovka.1.74.kourovka_1_74.variants.tarski_monster.R1.H1.R1.H1.R1.H1`, the length
bound for `G(∞, J)` (Klyachko, Olshanskii and Osin, arXiv:1210.7895, Lemma 4.5 (b)).
Credit: @bigdegenenergy

The length bound follows from one fact: a period of rank `j + 1` is not trivial in a later rank.
Both leaves are one step of the induction on the rank, with the induction hypothesis for all index
sets:
- `H1`: the step to a rank `m + 1 ∈ J`, with relators of the first and of the second type;
- `H2`: the step to a rank `m + 1 ∉ J`, with the relators `A ^ p` only, and `m > 0`.
- `main` proves the rest: a word of length at most `r` is trivial in rank `r` or is conjugate in
  rank `r` to a power `B ^ k` of a period of rank at most `r` (`to_period`); if `p ∣ k` the word is
  trivial in rank `r`, and if not, then `B` is trivial in `G(∞, J)`, which the induction excludes.
  The step to rank `1 ∉ J` is proved with the exponent sum modulo `p`.
-/

namespace OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1

open Filter FreeGroup

/-- Periods stay nontrivial in a rank with relators of the second type. -/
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
      ∀ (J : Set ℕ) (m : ℕ), m + 1 ∈ J →
        (∀ (I : Set ℕ), ∀ j < m, ∀ C, per (rel I j) (j + 1) C → C ∉ rel I m) →
        ∀ j ≤ m, ∀ B, per (rel J j) (j + 1) B → B ∉ rel J (m + 1)

/-- Periods stay nontrivial in a rank with the relators `A ^ p` only. -/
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
      ∀ (J : Set ℕ) (m : ℕ), m + 1 ∉ J → 0 < m →
        (∀ (I : Set ℕ), ∀ j < m, ∀ C, per (rel I j) (j + 1) C → C ∉ rel I m) →
        ∀ j ≤ m, ∀ B, per (rel J j) (j + 1) B → B ∉ rel J (m + 1)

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

/-- A word of length at most `r` is trivial in rank `r`, or it is conjugate in rank `r` to a power
of a period of rank at most `r`. -/
lemma to_period (hP : ∀ K i A, per K i A ↔ A.norm = i ∧
        (∀ B, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord)
    (h0 : ∀ J, rel J 0 = ⊥) (hR : ∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set (FreeGroup (Fin 2))) ∪
        {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
        {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)}))
    (J : Set ℕ) (x : FreeGroup (Fin 2)) : ∀ r, x.norm ≤ r → x ∈ rel J r ∨
      ∃ j < r, ∃ B, per (rel J j) (j + 1) B ∧ ∃ k : ℤ, ∃ g, g * x * g⁻¹ * (B ^ k)⁻¹ ∈ rel J r := by
  classical
  have hmono : Monotone (rel J) := monotone_nat_of_le_succ (rel_le_succ hR J)
  induction hm : x.norm using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    intro r hr
    cases m with
    | zero =>
      rw [FreeGroup.norm_eq_zero.mp hm]
      exact Or.inl (one_mem _)
    | succ i =>
      have hK := rel_normal h0 hR J i
      have hN := rel_normal h0 hR J r
      have hKr : rel J i ≤ rel J r := hmono (by omega)
      by_cases hs : ∃ B : FreeGroup (Fin 2), B.norm < i + 1 ∧
          ∃ k : ℤ, (∃ g : FreeGroup (Fin 2), g * x * g⁻¹ * (B ^ k)⁻¹ ∈ rel J i)
      · obtain ⟨B, hB, k, g, hk⟩ := hs
        replace hk := hKr hk
        rcases ih _ hB B rfl r (by omega) with h | ⟨j, hj, C, hC, l, a, ha⟩
        · left
          have h1 := mul_mem hk (zpow_mem h k)
          rw [inv_mul_cancel_right] at h1
          have h2 := hN.conj_mem _ h1 g⁻¹
          have h3 : g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x := by group
          rwa [h3] at h2
        · right
          refine ⟨j, hj, C, hC, l * k, a * g, ?_⟩
          rw [← QuotientGroup.eq_one_iff] at hk ha ⊢
          simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow] at hk ha ⊢
          rw [mul_inv_eq_one] at hk ha ⊢
          rw [zpow_mul, ← ha, conj_zpow, ← hk]
          group
      · right
        replace hs : ∀ C : FreeGroup (Fin 2), C.norm < i + 1 → ∀ k : ℤ,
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
        refine ⟨i, by omega, B, hper, ?_⟩
        rcases hBx with ⟨g, hx⟩ | ⟨g, hx⟩
        · exact ⟨1, g, by rw [zpow_one]; exact hKr hx⟩
        · exact ⟨-1, g, by rw [zpow_neg, zpow_one]; exact hKr hx⟩

/-- A letter is not trivial in rank `1` if there are only relators `A ^ p`: exponent sum. -/
lemma rank_one (hp : p.Prime) (h0 : ∀ J, rel J 0 = ⊥) (hR : ∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set (FreeGroup (Fin 2))) ∪
        {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
        {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)}))
    (J : Set ℕ) (hJ : 1 ∉ J) (B : FreeGroup (Fin 2)) (hB : B.norm = 1) : B ∉ rel J 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  let φ : FreeGroup (Fin 2) →* Multiplicative (ZMod p) :=
    FreeGroup.lift (fun _ => Multiplicative.ofAdd 1)
  have hle : rel J 1 ≤ φ.ker := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, hR, h0]
    refine Subgroup.normalClosure_le_normal ?_
    rintro w ((hw | ⟨A, -, rfl⟩) | ⟨hi, -⟩)
    · have hw1 : w = 1 := by simpa using hw
      rw [hw1]
      exact one_mem _
    · change φ (A ^ p) = 1
      rw [map_pow]
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    · exact absurd hi hJ
  intro hmem
  have h1 : φ B = 1 := hle hmem
  obtain ⟨⟨i, b⟩, hb⟩ := List.length_eq_one_iff.mp hB
  have h2 : B = FreeGroup.mk [(i, b)] := by rw [← hb, FreeGroup.mk_toWord]
  rw [h2] at h1
  have h3 : (Multiplicative.ofAdd (1 : ZMod p)) = 1 := by
    cases b <;> simpa [φ] using h1
  exact one_ne_zero (Multiplicative.ofAdd.injective (h3.trans ofAdd_zero.symm))

end

theorem main : H1 → H2 → OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1.H1 := by
  classical
  intro h1 h2
  filter_upwards [h1, h2] with h h1 h2
  filter_upwards [h1, h2] with d h1 h2
  filter_upwards [h1, h2] with n h1 h2
  filter_upwards [h1, h2] with p h1 h2
  intro hp dc per sec rel hD hP hS h0 hR J r x hxr hx
  replace h1 := h1 hp dc per sec rel hD hP hS h0 hR
  replace h2 := h2 hp dc per sec rel hD hP hS h0 hR
  -- periods survive in all ranks
  have surv : ∀ (m : ℕ) (I : Set ℕ), ∀ j < m, ∀ C, per (rel I j) (j + 1) C → C ∉ rel I m := by
    intro m
    induction m with
    | zero => intro I j hj; omega
    | succ m ih =>
      intro I j hj C hC
      by_cases hm : m + 1 ∈ I
      · exact h1 I m hm ih j (by omega) C hC
      · rcases Nat.eq_zero_or_pos m with rfl | hpos
        · obtain rfl : j = 0 := by omega
          exact rank_one hp h0 hR I hm C ((hP _ _ _).mp hC).1
        · exact h2 I m hm hpos ih j (by omega) C hC
  have hmono : Monotone (rel J) := monotone_nat_of_le_succ (rel_le_succ hR J)
  have hL := lim_normal h0 hR J
  have hN := rel_normal h0 hR J r
  have hfin : x ∈ rel J r → x ∈ ⨆ k, rel {i | i ∈ J ∧ i ≤ r} k := by
    intro hxJ
    refine le_iSup (rel {i | i ∈ J ∧ i ≤ r}) r ?_
    rwa [rel_congr h0 hR (I := {i | i ∈ J ∧ i ≤ r}) (J := J) (r := r)
      (fun i hi => ⟨fun a => a.1, fun a => ⟨a, hi⟩⟩) r le_rfl]
  apply hfin
  rcases to_period hP h0 hR J x r hxr with hx' | ⟨j, hj, B, hB, k, g, hg⟩
  · exact hx'
  have hBp : B ^ p ∈ rel J r := by
    refine hmono (show j + 1 ≤ r by omega) ?_
    rw [hR]
    exact Subgroup.subset_normalClosure (Or.inl (Or.inr ⟨B, hB, rfl⟩))
  by_cases hpk : (p : ℤ) ∣ k
  · obtain ⟨l, rfl⟩ := hpk
    have h3 : B ^ ((p : ℤ) * l) ∈ rel J r := by
      rw [zpow_mul, zpow_natCast]
      exact zpow_mem hBp l
    have h4 := mul_mem hg h3
    rw [inv_mul_cancel_right] at h4
    have h5 := hN.conj_mem _ h4 g⁻¹
    have h6 : g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x := by group
    rwa [h6] at h5
  · exfalso
    have hrL : rel J r ≤ ⨆ k, rel J k := le_iSup (rel J) r
    have h3 : B ^ k ∈ ⨆ k, rel J k := by
      have h4 := mul_mem (inv_mem (hrL hg)) (hL.conj_mem _ hx g)
      have h5 : (g * x * g⁻¹ * (B ^ k)⁻¹)⁻¹ * (g * x * g⁻¹) = B ^ k := by group
      rwa [h5] at h4
    have hcop : IsCoprime (p : ℤ) k :=
      (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hpk
    obtain ⟨a, b, hab⟩ := hcop
    have h4 : B ∈ ⨆ k, rel J k := by
      have h5 := mul_mem (zpow_mem (hrL hBp) a) (zpow_mem h3 b)
      rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm (p : ℤ) a, mul_comm k b,
        hab, zpow_one] at h5
      exact h5
    obtain ⟨M, hM⟩ := (Subgroup.mem_iSup_of_directed hmono.directed_le).mp h4
    exact surv (max M (j + 1)) J j (by omega) B hB (hmono (le_max_left _ _) hM)

end OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1
