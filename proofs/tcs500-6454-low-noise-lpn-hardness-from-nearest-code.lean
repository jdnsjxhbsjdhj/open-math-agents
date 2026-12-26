import OMAStatements.S_tcs500_6454_low_noise_lpn_hardness_from_nearest_code
import Mathlib

namespace OMA.S_tcs500_6454_low_noise_lpn_hardness_from_nearest_code

private lemma hammingDist_eq_weight_sub {m : ℕ} (u v : Fin m → ZMod 2) :
    hammingDist u v = hammingWeight (u - v) := by
  unfold hammingDist hammingWeight
  congr 1
  ext i
  simp [sub_ne_zero]

private lemma hammingWeight_neg {m : ℕ} (v : Fin m → ZMod 2) :
    hammingWeight (-v) = hammingWeight v := by
  unfold hammingWeight
  congr 1
  ext i
  simp

private lemma hammingWeight_add_le {m : ℕ} (u v : Fin m → ZMod 2) :
    hammingWeight (u + v) ≤ hammingWeight u + hammingWeight v := by
  unfold hammingWeight
  calc
    (Finset.univ.filter fun i => (u + v) i ≠ 0).card
        ≤ ((Finset.univ.filter fun i => u i ≠ 0) ∪ (Finset.univ.filter fun i => v i ≠ 0)).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
            Finset.mem_union] at hi ⊢
          by_contra h
          push Not at h
          exact hi (by simp [h.1, h.2])
    _ ≤ (Finset.univ.filter fun i => u i ≠ 0).card +
          (Finset.univ.filter fun i => v i ≠ 0).card :=
          Finset.card_union_le _ _

private lemma hammingWeight_sub_le {m : ℕ} (u v : Fin m → ZMod 2) :
    hammingWeight (u - v) ≤ hammingWeight u + hammingWeight v := by
  rw [sub_eq_add_neg]
  calc
    hammingWeight (u + -v) ≤ hammingWeight u + hammingWeight (-v) := hammingWeight_add_le u (-v)
    _ = hammingWeight u + hammingWeight v := by rw [hammingWeight_neg]

private lemma hammingWeight_comp_perm {m : ℕ} (v : Fin m → ZMod 2) (σ : Equiv.Perm (Fin m)) :
    hammingWeight (v ∘ σ) = hammingWeight v := by
  unfold hammingWeight
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    simpa using hj

private lemma hammingDist_comp_perm {m : ℕ} (u v : Fin m → ZMod 2) (σ : Equiv.Perm (Fin m)) :
    hammingDist (u ∘ σ) (v ∘ σ) = hammingDist u v := by
  rw [hammingDist_eq_weight_sub, hammingDist_eq_weight_sub]
  exact hammingWeight_comp_perm (u - v) σ

private lemma randomizeMatrix_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (U : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ) (σ : Equiv.Perm (Fin m))
    (x : Fin n → ZMod 2) :
    (randomizeMatrix A U σ).mulVec x = (A.mulVec (U.val.mulVec x)) ∘ σ := by
  ext i
  simp only [randomizeMatrix, Matrix.mulVec, dotProduct, Function.comp_apply]
  change ∑ j, (A * U.val) (σ i) j * x j = ∑ k, A (σ i) k * (∑ j, U.val k j * x j)
  calc
    ∑ j, (A * U.val) (σ i) j * x j
        = ∑ j, (∑ k, A (σ i) k * U.val k j) * x j := by
          simp [Matrix.mul_apply]
    _ = ∑ j, ∑ k, A (σ i) k * (U.val k j * x j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    _ = ∑ k, ∑ j, A (σ i) k * (U.val k j * x j) := Finset.sum_comm
    _ = ∑ k, A (σ i) k * ∑ j, U.val k j * x j := by
          refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm

private lemma units_mulVec_injective {n : ℕ} (U : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ) :
    Function.Injective (U.val.mulVec) := by
  intro x₁ x₂ h
  have h1 : U.inv.mulVec (U.val.mulVec x₁) = U.inv.mulVec (U.val.mulVec x₂) := congrArg _ h
  simpa [Matrix.mulVec_mulVec, U.inv_mul] using h1

private lemma units_mulVec_surjective {n : ℕ} (U : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ) :
    Function.Surjective (U.val.mulVec) := by
  intro y
  refine ⟨U.inv.mulVec y, ?_⟩
  simp [Matrix.mulVec_mulVec]

private lemma low_noise_gap {m n t d : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (hdist : HasMinDist A d) (ht : 2 * t < d)
    (s : Fin n → ZMod 2) (e : Fin m → ZMod 2) (he : hammingWeight e ≤ t) :
    IsNearestCodeword A (A.mulVec s + e) s ∧
    ∀ x : Fin n → ZMod 2, x ≠ s →
      d - t ≤ hammingDist (A.mulVec x) (A.mulVec s + e) := by
  have hgap : ∀ x : Fin n → ZMod 2, x ≠ s →
      d - t ≤ hammingDist (A.mulVec x) (A.mulVec s + e) := by
    intro x hxs
    have hne : x - s ≠ 0 := sub_ne_zero.mpr hxs
    have hd : d ≤ hammingWeight (A.mulVec (x - s)) := hdist (x - s) hne
    have hsplit : A.mulVec (x - s) = (A.mulVec x - (A.mulVec s + e)) + e := by
      rw [Matrix.mulVec_sub]
      abel
    have htri : hammingWeight (A.mulVec (x - s)) ≤
        hammingWeight (A.mulVec x - (A.mulVec s + e)) + hammingWeight e := by
      rw [hsplit]
      exact hammingWeight_add_le _ _
    rw [hammingDist_eq_weight_sub]
    omega
  refine ⟨?_, hgap⟩
  intro x
  by_cases hxs : x = s
  · subst hxs; exact le_rfl
  · have hself : hammingDist (A.mulVec s) (A.mulVec s + e) = hammingWeight e := by
      rw [hammingDist_eq_weight_sub]
      have : A.mulVec s - (A.mulVec s + e) = -e := by abel
      rw [this, hammingWeight_neg]
    have hx := hgap x hxs
    omega

private lemma randomize_reduction {m n d : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (hdist : HasMinDist A d)
    (y : Fin m → ZMod 2) (r : Fin n → ZMod 2)
    (U : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ) (σ : Equiv.Perm (Fin m)) :
    HasMinDist (randomizeMatrix A U σ) d ∧
    ∀ s' : Fin n → ZMod 2,
      (IsNearestCodeword (randomizeMatrix A U σ) (randomizeTarget A U σ y r) s' ↔
        IsNearestCodeword A y (U.val.mulVec (s' - r))) ∧
      hammingDist ((randomizeMatrix A U σ).mulVec s') (randomizeTarget A U σ y r) =
        hammingDist (A.mulVec (U.val.mulVec (s' - r))) y := by
  have hdist_eq : ∀ x' : Fin n → ZMod 2,
      hammingDist ((randomizeMatrix A U σ).mulVec x') (randomizeTarget A U σ y r) =
        hammingDist (A.mulVec (U.val.mulVec (x' - r))) y := by
    intro x'
    rw [hammingDist_eq_weight_sub, hammingDist_eq_weight_sub]
    have hsub : (randomizeMatrix A U σ).mulVec x' - randomizeTarget A U σ y r =
        (A.mulVec (U.val.mulVec (x' - r)) - y) ∘ σ := by
      ext i
      have h1 := congrFun (randomizeMatrix_mulVec A U σ x') i
      have h2 := congrFun (randomizeMatrix_mulVec A U σ r) i
      have hlin : U.val.mulVec (x' - r) = U.val.mulVec x' - U.val.mulVec r :=
        Matrix.mulVec_sub _ _ _
      have hlinA : A.mulVec (U.val.mulVec x' - U.val.mulVec r) =
          A.mulVec (U.val.mulVec x') - A.mulVec (U.val.mulVec r) :=
        Matrix.mulVec_sub _ _ _
      simp only [Pi.sub_apply, randomizeTarget, Function.comp_apply] at h1 h2 ⊢
      rw [h1, h2, hlin, hlinA]
      simp only [Pi.sub_apply]
      ring
    rw [hsub]
    exact hammingWeight_comp_perm _ σ
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [randomizeMatrix_mulVec, hammingWeight_comp_perm]
    apply hdist
    intro hzero
    apply hx
    apply units_mulVec_injective U
    simpa using hzero
  · intro s'
    refine ⟨?_, hdist_eq s'⟩
    constructor
    · intro hnear x
      obtain ⟨z, hz⟩ := units_mulVec_surjective U x
      have hx' := hnear (z + r)
      rw [hdist_eq s', hdist_eq (z + r)] at hx'
      have hzr : z + r - r = z := by abel
      rw [hzr, hz] at hx'
      exact hx'
    · intro hnear x'
      rw [hdist_eq s', hdist_eq x']
      exact hnear (U.val.mulVec (x' - r))

private lemma card_hammingBall_eq {m t : ℕ} :
    Fintype.card {e : Fin m → ZMod 2 // hammingWeight e ≤ t} =
      ∑ k ∈ Finset.range (t + 1), Nat.choose m k := by
  have h1 : Fintype.card {e : Fin m → ZMod 2 // hammingWeight e ≤ t} =
      Fintype.card {S : Finset (Fin m) // S.card ≤ t} := by
    refine Fintype.card_congr
      { toFun := fun ⟨e, he⟩ => ⟨Finset.univ.filter fun i => e i ≠ 0, he⟩
        invFun := fun ⟨S, hS⟩ => ⟨fun i => if i ∈ S then 1 else 0, by
          unfold hammingWeight
          have : (Finset.univ.filter fun i => (if i ∈ S then (1 : ZMod 2) else 0) ≠ 0) = S := by
            ext i
            simp
          rw [this]
          exact hS⟩
        left_inv := fun ⟨e, _⟩ => by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (e i) with h0 | h1
          · simp [h0]
          · simp [h1]
        right_inv := fun ⟨S, _⟩ => by
          ext i
          simp }
  rw [h1]
  have h2 : Fintype.card {S : Finset (Fin m) // S.card ≤ t} =
      ((Finset.univ : Finset (Finset (Fin m))).filter fun S => S.card ≤ t).card := by
    rw [Fintype.card_subtype]
  rw [h2]
  have hset : ((Finset.univ : Finset (Finset (Fin m))).filter fun S => S.card ≤ t) =
      (Finset.range (t + 1)).biUnion (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin m))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hS
      exact ⟨S.card, Nat.lt_succ_of_le hS, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact Nat.lt_succ_iff.mp hk
  rw [hset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro S hS₁ hS₂
    rw [Finset.mem_powersetCard] at hS₁ hS₂
    exact hne (hS₁.2.symm.trans hS₂.2)

private lemma sphere_packing_bound {m n t d : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (hdist : HasMinDist A d) (ht : 2 * t < d) :
    2 ^ n * (∑ k ∈ Finset.range (t + 1), Nat.choose m k) ≤ 2 ^ m := by
  let f : (Fin n → ZMod 2) × {e : Fin m → ZMod 2 // hammingWeight e ≤ t} → (Fin m → ZMod 2) :=
    fun p => A.mulVec p.1 + p.2.1
  have hinj : Function.Injective f := by
    intro ⟨s₁, ⟨e₁, he₁⟩⟩ ⟨s₂, ⟨e₂, he₂⟩⟩ h
    change A.mulVec s₁ + e₁ = A.mulVec s₂ + e₂ at h
    have hdiff : A.mulVec (s₁ - s₂) = e₂ - e₁ := by
      rw [Matrix.mulVec_sub]
      ext i
      have hi := congrFun h i
      simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
      calc
        A.mulVec s₁ i - A.mulVec s₂ i
            = (A.mulVec s₁ i + e₁ i) - A.mulVec s₂ i - e₁ i := by ring
        _ = (A.mulVec s₂ i + e₂ i) - A.mulVec s₂ i - e₁ i := by rw [hi]
        _ = e₂ i - e₁ i := by ring
    have hs : s₁ = s₂ := by
      by_contra hne
      have hd : d ≤ hammingWeight (A.mulVec (s₁ - s₂)) := hdist (s₁ - s₂) (sub_ne_zero.mpr hne)
      rw [hdiff] at hd
      have hle : hammingWeight (e₂ - e₁) ≤ hammingWeight e₂ + hammingWeight e₁ :=
        hammingWeight_sub_le e₂ e₁
      omega
    subst hs
    have heq : e₁ = e₂ := add_left_cancel h
    subst heq
    rfl
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod, card_hammingBall_eq] at hcard
  simpa [Fintype.card_pi, Fintype.card_fin, ZMod.card] using hcard

end OMA.S_tcs500_6454_low_noise_lpn_hardness_from_nearest_code

theorem OMA.solution :
    type_of% @OMA.S_tcs500_6454_low_noise_lpn_hardness_from_nearest_code.main := by
  intro m n t d A hdist ht
  refine ⟨?_, ?_, ?_⟩
  · intro s e he
    exact OMA.S_tcs500_6454_low_noise_lpn_hardness_from_nearest_code.low_noise_gap A hdist ht s e he
  · intro y r U σ
    exact OMA.S_tcs500_6454_low_noise_lpn_hardness_from_nearest_code.randomize_reduction A hdist y r U σ
  · exact OMA.S_tcs500_6454_low_noise_lpn_hardness_from_nearest_code.sphere_packing_bound A hdist ht
