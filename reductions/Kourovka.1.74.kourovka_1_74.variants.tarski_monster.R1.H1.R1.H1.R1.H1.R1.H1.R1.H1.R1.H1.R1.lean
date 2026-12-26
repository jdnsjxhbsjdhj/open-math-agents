import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Credit: @bigdegenenergy

namespace OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter FreeGroup

/-- The power of a word without a shorter conjugate has full free-group length. -/
def H1 : Prop :=
  ∀ (K : Subgroup (FreeGroup (Fin 2))) (A : FreeGroup (Fin 2)),
    (∀ B : FreeGroup (Fin 2), B.norm < A.norm → ∀ k : ℤ,
      ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) →
    ∀ q : ℕ, (A ^ q).norm = q * A.norm

/-- The perimeter estimate for reduced diagrams, expressed as bounded support for the
normal closure. Earlier relators lie in `K m`. Each new relator used has length at most
`h * x.norm`. Compare Klyachko, Olshanskii and Osin, Lemma 4.7, and Olshanskii, Lemma 23.16. -/
def H2 : Prop :=
  ∀ᶠ h in atTop, ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ᶠ p : ℕ in atTop, p.Prime →
    let F := FreeGroup (Fin 2)
    let dc (K : Subgroup F) (A x y : F) :=
      ∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K
    let per (K : Subgroup F) (i : ℕ) (A : F) :=
      A.norm = i ∧
        (∀ B : F, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B : F, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord
    let powers (K : Subgroup F) (i : ℕ) : Set F :=
      {w | ∃ A, per K i A ∧ w = A ^ p}
    let special (K : Subgroup F) (i : ℕ) : Set F :=
      {w | ∃ A T, per K i A ∧
        (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
          (T.norm = S.norm ∧ Encodable.encode T.toWord ≤ Encodable.encode S.toWord)) ∧
        (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
            ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
          ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
            w = of 1 * A ^ (n + 1) *
              ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))}
    ∀ (J : Set ℕ) (K : ℕ → Subgroup F), K 0 = ⊥ →
      (∀ i, K (i + 1) = Subgroup.normalClosure
        ((K i : Set F) ∪ powers (K i) (i + 1) ∪ {w | i + 1 ∈ J ∧ w ∈ special (K i) (i + 1)})) →
      ∀ (m : ℕ), 0 < m → m + 1 ∉ J → ∀ x ∈ K (m + 1),
        x ∈ Subgroup.normalClosure ((K m : Set F) ∪
          {w | w ∈ powers (K m) (m + 1) ∧ w.norm ≤ h * x.norm})

theorem main : H1 → H2 → OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro powerLength support
  filter_upwards [support] with h support
  filter_upwards [support] with d support
  filter_upwards [support] with n support
  filter_upwards [support] with p support
  intro hp dc per sec rel hD hP hS hzero hstep J m hm hmJ _ x hx hxm _
  have hs := support hp J (rel J)
  dsimp only at hs
  have hs := hs (hzero J) (by
    intro i
    rw [hstep, hS]
    simp only [hP, hD]) m hm hmJ x hx
  by_contra hn
  have hnormal : (rel J m).Normal := by
    cases m with
    | zero => rw [hzero]; infer_instance
    | succ m => rw [hstep]; exact Subgroup.normalClosure_normal
  apply hxm
  refine Subgroup.normalClosure_le_normal (N := rel J m) ?_ hs
  rintro w (hw | ⟨⟨A, hA, rfl⟩, hlen⟩)
  · exact hw
  · have hlenA := powerLength (rel J m) A (by simpa only [hA.1] using hA.2.1) p
    exact False.elim (hn (by rwa [hlenA, hA.1] at hlen))

end OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
