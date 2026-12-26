import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R2

-- For at least half the classes, construct extensions with a distinguished
-- kernel generator. The underlying groups in a family may be isomorphic.
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ S : Finset FiniteGrp.{0},
    S.Nonempty ∧ g (2 ^ m) ≤ 2 * S.card ∧
    (∀ A ∈ S, ∀ B ∈ S, Nonempty (A ≃* B) → A = B) ∧
    ∀ A ∈ S, Nat.card A = 2 ^ m ∧
      ∃ (G : Fin (6 * 2 ^ (m + 1) + 1) → FiniteGrp.{0}) (x : ∀ i, G i),
        (∀ i, Nat.card (G i) = 2 ^ (m + 1)) ∧
        (∀ i, ∃ f : G i →* A, Function.Surjective f ∧
          ∀ z, f z = 1 ↔ z = 1 ∨ z = x i) ∧
        ∀ i j, ∀ e : G i ≃* G j, e (x i) = x j → i = j

-- A list of representatives, obtainable by transporting multiplication
-- tables to Fin n and taking one representative of each isomorphism class.
def H2 : Prop :=
  ∀ n : ℕ, ∃ R : Fin (g n) → FiniteGrp.{0},
    (∀ j, Nat.card (R j) = n) ∧
    ∀ B : FiniteGrp.{0}, Nat.card B = n → ∃ j, Nonempty (B ≃* R j)

-- An isomorphism respecting the marks identifies the two quotients.
lemma quotient_iso (G G' A A' : FiniteGrp.{0}) (x : G) (y : G')
    (f : G →* A) (f' : G' →* A') (hf : Function.Surjective f)
    (hf' : Function.Surjective f') (hx : ∀ z, f z = 1 ↔ z = 1 ∨ z = x)
    (hy : ∀ z, f' z = 1 ↔ z = 1 ∨ z = y)
    (e : G ≃* G') (he : e x = y) : Nonempty (A ≃* A') := by
  let p := f'.comp e.toMonoidHom
  have hp : Function.Surjective p := hf'.comp e.surjective
  have hk : f.ker = p.ker := by
    ext z
    change f z = 1 ↔ f' (e z) = 1
    rw [hx, hy, ← he, ← map_one e, e.injective.eq_iff, e.injective.eq_iff]
  exact ⟨((QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hk)).trans
    (QuotientGroup.quotientKerEquivOfSurjective p hp)⟩

-- Encode a marked group by the index of a representative and the image
-- of the mark in that representative. There are at most n choices per class.
lemma count_marked (hreps : H2) (n : ℕ) (I : Type 1) (G : I → FiniteGrp.{0})
    (x : ∀ i, G i) (hG : ∀ i, Nat.card (G i) = n)
    (hsep : ∀ i j, ∀ e : G i ≃* G j, e (x i) = x j → i = j) :
    Nat.card I ≤ g n * n := by
  classical
  obtain ⟨R, hR, hcover⟩ := hreps n
  choose k hk using fun i => hcover (G i) (hG i)
  let u (i : I) : G i ≃* R (k i) := Classical.choice (hk i)
  let label (j : Fin (g n)) : R j ≃ Fin n := Finite.equivFinOfCardEq (hR j)
  let code (i : I) := (k i, label (k i) (u i (x i)))
  have same (i j : I) (a b : Fin (g n)) (v : G i ≃* R a) (w : G j ≃* R b)
      (hab : a = b) (h : label a (v (x i)) = label b (w (x j))) : i = j := by
    subst b
    apply hsep i j (v.trans w.symm)
    exact w.symm_apply_eq.mpr ((label a).injective h)
  have hinj : Function.Injective code := by
    intro i j h
    exact same i j (k i) (k j) (u i) (u j) (congrArg Prod.fst h) (congrArg Prod.snd h)
  simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_injective code hinj

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R2.H1 := by
  intro hext hreps
  obtain ⟨N, hN⟩ := eventually_atTop.1 hext
  have step (m : ℕ) (hm : N ≤ m) : 3 * g (2 ^ m) + 1 ≤ g (2 ^ (m + 1)) := by
    obtain ⟨S, hpos, hsize, hS, hfamily⟩ := hN m hm
    let n := 2 ^ (m + 1)
    choose G x hG hq hsep using fun A : S => (hfamily A.val A.property).2
    have bound : S.card * (6 * n + 1) ≤ g n * n := by
      rw [← Nat.card_eq_finsetCard S, ← Nat.card_fin (6 * n + 1), ← Nat.card_prod]
      refine count_marked hreps n (↥S × Fin (6 * n + 1))
        (fun p => G p.1 p.2) (fun p => x p.1 p.2) (fun p => hG p.1 p.2) ?_
      rintro ⟨A, i⟩ ⟨B, j⟩ e he
      obtain ⟨f, hf, hx⟩ := hq A i
      obtain ⟨f', hf', hy⟩ := hq B j
      have hAB : A = B := Subtype.ext (hS A.val A.property B.val B.property
        (quotient_iso _ _ _ _ _ _ f f' hf hf' hx hy e he))
      subst B
      exact Prod.ext rfl (hsep A i j e he)
    have hlt : 3 * g (2 ^ m) * n < g n * n := by
      calc
        _ ≤ (6 * S.card) * n := Nat.mul_le_mul_right n (by omega)
        _ < S.card * (6 * n + 1) := by
          have hp := card_pos.mpr hpos
          rw [mul_add, mul_one, ← mul_assoc, mul_comm S.card 6]
          omega
        _ ≤ _ := bound
    exact Nat.lt_of_mul_lt_mul_right hlt
  -- The strict surplus of one per step eventually absorbs the initial sum.
  let C := 2 * ∑ k ∈ range N, g (2 ^ k)
  have aux (m : ℕ) (hm : N ≤ m) :
      2 * ∑ k ∈ range m, g (2 ^ k) + m ≤ g (2 ^ m) + C + N := by
    induction m, hm using Nat.le_induction with
    | base => unfold C; omega
    | succ m hm ih =>
      rw [sum_range_succ]
      have h := step m hm
      omega
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R2.H1
  filter_upwards [eventually_ge_atTop (C + N)] with m hm
  have h := aux m (by omega)
  omega

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R2
