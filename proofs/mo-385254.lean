import OMAStatements.S_mo_385254
import Mathlib

open OMA.S_mo_385254 Polynomial

private lemma charPolyTuple_monic {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) :
    (charPolyTuple x).Monic :=
  monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i)

private lemma charPolyTuple_natDegree {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) :
    (charPolyTuple x).natDegree = n := by
  unfold charPolyTuple
  rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i)]
  simp

private lemma charPolyTuple_permAct {K : Type*} [Field K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → K) :
    charPolyTuple (permAct σ x) = charPolyTuple x := by
  unfold charPolyTuple permAct
  exact Equiv.prod_comp σ⁻¹ fun i => X - C (x i)

private lemma charPolyTuple_roots {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) :
    (charPolyTuple x).roots = Finset.univ.val.map x := by
  unfold charPolyTuple
  rw [roots_prod]
  · simp [roots_X_sub_C]
  · exact (charPolyTuple_monic x).ne_zero

private lemma exists_perm_of_map_eq {K : Type*} [DecidableEq K] {n : ℕ}
    (x y : Fin n → K)
    (h : Finset.univ.val.map x = Finset.univ.val.map y) :
    ∃ σ : Equiv.Perm (Fin n), permAct σ x = y := by
  have hcard : ∀ a : K, Fintype.card {i : Fin n // x i = a} = Fintype.card {i : Fin n // y i = a} := by
    intro a
    have hcount := congrArg (Multiset.count a) h
    simp only [Multiset.count_map] at hcount
    have hc : ∀ z : Fin n → K,
        (Finset.univ.val.filter (fun i => a = z i)).card = Fintype.card {i : Fin n // z i = a} := by
      intro z
      rw [Fintype.card_subtype]
      change (Finset.univ.filter (fun i => a = z i)).card = (Finset.univ.filter (fun i => z i = a)).card
      congr 1; ext i; simp [eq_comm]
    rw [← hc x, ← hc y]
    exact hcount
  let e : ∀ a : K, {i : Fin n // x i = a} ≃ {i : Fin n // y i = a} :=
    fun a => Fintype.equivOfCardEq (hcard a)
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv x).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv y))
  have hσ : ∀ i : Fin n, y (σ i) = x i := by
    intro i
    change y (e (x i) ⟨i, rfl⟩).val = x i
    exact (e (x i) ⟨i, rfl⟩).property
  refine ⟨σ, funext fun j => ?_⟩
  change x (σ⁻¹ j) = y j
  have := hσ (σ⁻¹ j)
  rw [show σ (σ⁻¹ j) = j from σ.apply_symm_apply j] at this
  exact this.symm

theorem OMA.solution : type_of% @OMA.S_mo_385254.main := by
  have hinv : ∀ (K : Type _) [Field K] (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin n → K),
      elemSymMap (permAct σ x) = elemSymMap x := by
    intro K _ n σ x
    funext k
    simp [elemSymMap, charPolyTuple_permAct]
  have hsep : ∀ (K : Type _) [Field K] (n : ℕ) (x y : Fin n → K),
      elemSymMap x = elemSymMap y ↔ ∃ σ : Equiv.Perm (Fin n), permAct σ x = y := by
    intro K _ n x y
    constructor
    · intro heq
      have hpoly : charPolyTuple x = charPolyTuple y := by
        ext k
        by_cases hk : k < n
        · exact congrFun heq ⟨k, hk⟩
        · by_cases heqn : k = n
          · subst heqn
            have h1 : (charPolyTuple x).coeff k = 1 := by
              calc (charPolyTuple x).coeff k
                  = (charPolyTuple x).coeff (charPolyTuple x).natDegree :=
                      congrArg (charPolyTuple x).coeff (charPolyTuple_natDegree x).symm
                _ = 1 := by rw [coeff_natDegree, (charPolyTuple_monic x).leadingCoeff]
            have h2 : (charPolyTuple y).coeff k = 1 := by
              calc (charPolyTuple y).coeff k
                  = (charPolyTuple y).coeff (charPolyTuple y).natDegree :=
                      congrArg (charPolyTuple y).coeff (charPolyTuple_natDegree y).symm
                _ = 1 := by rw [coeff_natDegree, (charPolyTuple_monic y).leadingCoeff]
            rw [h1, h2]
          · have hgt : n < k := by omega
            rw [coeff_eq_zero_of_natDegree_lt (by rw [charPolyTuple_natDegree]; exact hgt),
                coeff_eq_zero_of_natDegree_lt (by rw [charPolyTuple_natDegree]; exact hgt)]
      classical
      have hroots : Finset.univ.val.map x = Finset.univ.val.map y := by
        rw [← charPolyTuple_roots x, ← charPolyTuple_roots y, hpoly]
      exact exists_perm_of_map_eq x y hroots
    · rintro ⟨σ, rfl⟩
      exact (hinv K n σ x).symm
  have hsurj : ∀ (K : Type _) [Field K] [IsAlgClosed K] (n : ℕ),
      Function.Surjective (elemSymMap (K := K) (n := n)) := by
    intro K _ _ n c
    let P : Polynomial K := X ^ n + ∑ k : Fin n, C (c k) * X ^ k.val
    have hdeg_sum : (∑ k : Fin n, C (c k) * X ^ k.val).degree < (X ^ n : Polynomial K).degree := by
      rw [degree_X_pow]
      have hterm : ∀ k : Fin n, (C (c k) * X ^ k.val).degree < (n : WithBot ℕ) := by
        intro k
        calc (C (c k) * X ^ k.val).degree
            ≤ (C (c k)).degree + (X ^ k.val : Polynomial K).degree := degree_mul_le _ _
          _ ≤ 0 + (k.val : WithBot ℕ) := add_le_add degree_C_le (degree_X_pow_le _)
          _ = (k.val : WithBot ℕ) := zero_add _
          _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr k.isLt
      have hsum_le : ∀ s : Finset (Fin n),
          (∑ k ∈ s, C (c k) * X ^ k.val).degree < (n : WithBot ℕ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [WithBot.bot_lt_coe]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact lt_of_le_of_lt (degree_add_le _ _) (max_lt (hterm a) ih)
      exact hsum_le Finset.univ
    have hmon : P.Monic := (monic_X_pow n).add_of_left hdeg_sum
    have hdeg : P.natDegree = n := by
      have h := degree_add_eq_left_of_degree_lt hdeg_sum
      rw [degree_X_pow] at h
      exact natDegree_eq_of_degree_eq_some h
    have hsp : P.Splits := IsAlgClosed.splits P
    have hrcard : P.roots.card = n := by
      rw [← hdeg]
      exact (Polynomial.splits_iff_card_roots.mp hsp)
    let l : List K := P.roots.toList
    have hlen : l.length = n := by rw [Multiset.length_toList, hrcard]
    let x : Fin n → K := fun i => l.get (i.cast hlen.symm)
    have hmap : Finset.univ.val.map x = P.roots := by
      have h1 : (Finset.univ.val.map x) = (l : Multiset K) := by
        have hl : List.ofFn x = l := by
          apply List.ext_getElem
          · simp [hlen]
          · intro i h1 h2
            simp [x]
        have hf : (Finset.univ : Finset (Fin n)).val.map x = ((List.finRange n).map x : Multiset K) := by
          rfl
        rw [hf, ← List.ofFn_eq_map, hl]
      rw [h1, Multiset.coe_toList]
    have hPeq : charPolyTuple x = P := by
      have hfac := hsp.eq_prod_roots_of_monic hmon
      rw [hfac, ← hmap]
      unfold charPolyTuple
      rw [Multiset.map_map]
      rfl
    refine ⟨x, funext fun k => ?_⟩
    simp only [elemSymMap, hPeq, P, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul]
    rw [if_neg (by omega : ¬ k.val = n), zero_add]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have : k.val ≠ j.val := fun h => hjk (Fin.ext h.symm)
      simp [this]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  refine ⟨hinv, hsep, hsurj, ?_, ?_⟩
  · intro K _ _ n Y F hF
    let G : (Fin n → K) → Y := fun c => F (Classical.choose (hsurj K n c))
    have hG : G ∘ elemSymMap = F := by
      funext x
      let y : Fin n → K := Classical.choose (hsurj K n (elemSymMap x))
      have hc : elemSymMap y = elemSymMap x := Classical.choose_spec (hsurj K n (elemSymMap x))
      obtain ⟨σ, hσ⟩ := (hsep K n y x).mp hc
      change F y = F x
      rw [← hσ]
      exact (hF σ y).symm
    refine ⟨G, hG, fun G' hG' => funext fun c => ?_⟩
    obtain ⟨x, rfl⟩ := hsurj K n c
    have h1 := congrFun hG' x
    have h2 := congrFun hG x
    exact h1.trans h2.symm
  · intro n hn
    refine ⟨fun σ => rfl, ?_, fun σ hσ => ?_⟩
    · rw [Fintype.card_perm, Fintype.card_fin]
      exact le_trans hn (Nat.self_le_factorial n)
    · ext i
      have hi := congrFun hσ i
      change ((σ⁻¹ i).val : ℚ) = (i.val : ℚ) at hi
      have hval : (σ⁻¹ i).val = i.val := by exact_mod_cast hi
      have hinv_eq : σ⁻¹ i = i := Fin.ext hval
      have := congrArg σ hinv_eq
      change σ (σ⁻¹ i) = σ i at this
      rw [show σ (σ⁻¹ i) = i from σ.apply_symm_apply i] at this
      exact congrArg Fin.val this.symm
