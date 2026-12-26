import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1
import Mathlib

/-!
Reduction of `Kourovka.1.74.kourovka_1_74.variants.tarski_monster.R2.H2.R1.H1`, the length bound for
`G(∞, J)` (Klyachko, Olshanskii and Osin, arXiv:1210.7895, Lemma 4.5 (b); Olshanskii, Geometry of
Defining Relations in Groups, Lemma 23.16).
Credit: @bigdegenenergy

- `H1`: contiguity (graded Greendlinger lemma, the existence of a gamma-cell), rank `m + 1 > 1`: a
  word `x` that becomes trivial in rank `m + 1` contains, modulo rank `m`, a long arc `A ^ s` of a
  relator of rank `m + 1`, between two short side arcs `P`, `Q`. The arc has at least `n / h`
  periods, and at least `p / h` periods if the rank has only the relators `A ^ p`.
- `H2`: smooth sections are almost geodesic, in rank `m > 0`: a word equal in rank `m` to a power
  `A ^ s` of a period of rank `m + 1` has length at least `s |A| / h`.
- `H3`: the case `m = 0`, which is classical small cancellation in the free group.
- `main`: a word that dies in rank `m + 1` is longer than `m + 1`, and it is longer than
  `h (d + n + 2 h) (m + 1)` if `m + 1 ∉ J`. By induction on the rank, periods survive in all ranks
  (the hypothesis of `H1` and `H2`). Then a descent on the rank gives both parts of the length bound.
-/

namespace OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1_H1_R1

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
      ∀ J (m : ℕ), 0 < m →
        (∀ I, ∀ j < m, ∀ C, per (rel I j) (j + 1) C → C ∉ rel I m) →
        ∀ x ∈ rel J (m + 1), x ∉ rel J m → ∃ A, per (rel J m) (m + 1) A ∧
          ∃ (s : ℕ) (P Q W : FreeGroup (Fin 2)), (m + 1 ∈ J → n ≤ h * s) ∧
            (m + 1 ∉ J → p ≤ h * s) ∧ P.norm ≤ d * (m + 1) ∧ Q.norm ≤ d * (m + 1) ∧
            W.norm ≤ x.norm ∧ W⁻¹ * (P * A ^ s * Q) ∈ rel J m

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
      ∀ (J : Set ℕ), ∀ x ∈ rel J 1, x ≠ 1 →
        1 < x.norm ∧ (1 ∉ J → h * (d + n + 2 * h) < x.norm)

theorem main : H1 → H2 → H3 → OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.H1 := by
  intro h1 h2 h3
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with h h1 h2 h3 hh
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with d h1 h2 h3 hd
  filter_upwards [h1, h2, h3, eventually_gt_atTop (h * (h * (1 + 2 * d)))] with n h1 h2 h3 hn
  filter_upwards [h1, h2, h3,
    eventually_gt_atTop (h * (h * (h * (d + n + 2 * h) + 2 * d)))] with p h1 h2 h3 hpn
  intro hp dc per sec rel hD hP hS h0 hR J i x hx hxL
  replace h1 := h1 hp dc per sec rel hD hP hS h0 hR
  replace h2 := h2 hp dc per sec rel hD hP hS h0 hR
  replace h3 := h3 hp dc per sec rel hD hP hS h0 hR
  have hC : 1 ≤ h * (d + n + 2 * h) := Nat.mul_pos hh (by omega)
  generalize h * (d + n + 2 * h) = c at *
  -- one step down in the rank
  have step : ∀ (m : ℕ),
      (∀ (I : Set ℕ), ∀ j < m, ∀ C, per (rel I j) (j + 1) C → C ∉ rel I m) →
      ∀ (I : Set ℕ) (y : FreeGroup (Fin 2)), y ∈ rel I (m + 1) →
        (y.norm ≤ m + 1 ∨ m + 1 ∉ I ∧ y.norm ≤ c * (m + 1)) → y ∈ rel I m := by
    intro m ih I y hy hyn
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · by_contra hy0
      obtain ⟨a, b⟩ := h3 I y hy (by rintro rfl; exact hy0 (one_mem _))
      rcases hyn with hyn | ⟨hI, hyn⟩
      · omega
      · have := b hI
        omega
    by_contra hym
    have hK := OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.rel_normal h0 hR I m
    obtain ⟨A, hA, s, P, Q, W, hs, hs', hPn, hQn, hWn, hWK⟩ := h1 I m hm ih y hy hym
    have h4 := h2 I m hm ih A hA s (P⁻¹ * W * Q⁻¹) (by
      have h5 := hK.conj_mem _ hWK Q
      have h6 : Q * (W⁻¹ * (P * A ^ s * Q)) * Q⁻¹ = (P⁻¹ * W * Q⁻¹)⁻¹ * A ^ s := by group
      rwa [h6] at h5)
    have h5 : (P⁻¹ * W * Q⁻¹).norm ≤ P.norm + W.norm + Q.norm := by
      have a := FreeGroup.norm_mul_le (P⁻¹ * W) Q⁻¹
      have b := FreeGroup.norm_mul_le P⁻¹ W
      rw [FreeGroup.norm_inv_eq] at a b
      omega
    -- the arc is short if the word is short
    have short : ∀ e : ℕ, y.norm ≤ e * (m + 1) → h * s ≤ h * (h * (e + 2 * d)) := by
      intro e he
      have h6 : (P⁻¹ * W * Q⁻¹).norm ≤ (e + 2 * d) * (m + 1) := by
        have : (e + 2 * d) * (m + 1) = e * (m + 1) + 2 * (d * (m + 1)) := by ring
        omega
      have h7 : s * (m + 1) ≤ h * (e + 2 * d) * (m + 1) := by
        calc s * (m + 1) ≤ h * (P⁻¹ * W * Q⁻¹).norm := h4
          _ ≤ h * ((e + 2 * d) * (m + 1)) := Nat.mul_le_mul_left _ h6
          _ = _ := by ring
      exact Nat.mul_le_mul_left h (Nat.le_of_mul_le_mul_right h7 (Nat.succ_pos m))
    by_cases hI : m + 1 ∈ I
    · have h6 := short 1 (by
        rcases hyn with hyn | ⟨hI', -⟩
        · omega
        · exact absurd hI hI')
      have h7 := hs hI
      omega
    · have h6 := short c (by
        rcases hyn with hyn | ⟨-, hyn⟩
        · exact hyn.trans (Nat.le_mul_of_pos_left _ hC)
        · exact hyn)
      have h7 := hs' hI
      omega
  -- periods survive in all ranks
  have surv : ∀ (m : ℕ) (I : Set ℕ), ∀ j < m, ∀ C, per (rel I j) (j + 1) C → C ∉ rel I m := by
    intro m
    induction m with
    | zero => intro I j hj; omega
    | succ m ih =>
      intro I j hj C hC hmem
      have hCn : C.norm = j + 1 := ((hP _ _ _).mp hC).1
      have hCm := step m ih I C hmem (Or.inl (by omega))
      rcases Nat.lt_or_ge j m with hlt | hge
      · exact ih I j hlt C hC hCm
      · obtain rfl : j = m := by omega
        refine ((hP _ _ _).mp hC).2.1 1 (by simp) 0 ⟨1, ?_⟩
        simpa using hCm
  -- descent
  have hmono : Monotone (rel J) :=
    monotone_nat_of_le_succ (OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.rel_le_succ hR J)
  obtain ⟨M, hM⟩ := (Subgroup.mem_iSup_of_directed hmono.directed_le).mp hxL
  have desc : ∀ k, x ∈ rel J (i + k) → x ∈ rel J i := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih =>
      intro hk
      refine ih (step (i + k) (surv _) J x hk ?_)
      rcases hx with hx | ⟨hJ, hx⟩
      · left; omega
      · right
        refine ⟨fun h => ?_, hx.trans (Nat.mul_le_mul_left _ (by omega))⟩
        have := hJ _ h
        omega
  exact desc M (hmono (by omega) hM)

end OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1_H1_R1
