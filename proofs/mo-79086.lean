import OMAStatements.S_mo_79086

section

open MvPolynomial Finset

def Tq {k : Type} [CommRing k] (c N : ℕ) : Subalgebra k (MvPolynomial (Fin 2) k) where
  carrier := {p | ∀ d ∈ p.support, d 1 ≤ (c * d 1 + N) * d 0}
  mul_mem' hp hq d hd := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 (support_mul _ _ hd)
    have := hp a ha
    have := hq b hb
    simp [add_mul, mul_add] at *
    omega
  add_mem' hp hq d hd := (mem_union.1 (support_add hd)).elim (hp d) (hq d)
  algebraMap_mem' _ d hd := by simp [mem_singleton.1 (support_monomial_subset hd)]

lemma twoq (k : Type) [CommRing k] [Nontrivial k] : ¬ (Algebra.adjoin k (Set.range fun m => (X 0 : MvPolynomial (Fin 2) k) * X 1 ^ m)).FG := by
  rintro ⟨t, ht⟩
  let N := t.sup (degreeOf 1)
  simpa [Tq, support_X_pow, -mem_support_iff] using Algebra.adjoin_le (S := Tq 0 N) (fun p hp d hd =>
    (Algebra.adjoin_le (S := Tq 1 0) (Set.range_subset_iff.2 fun m d hd => by simp_all [support_X_pow]) (ht ▸ Algebra.subset_adjoin hp) d hd).trans
      (Nat.mul_le_mul_right _ (by simpa using (monomial_le_degreeOf 1 hd).trans (le_sup hp)))) (ht.ge (Algebra.subset_adjoin ⟨N + 1, rfl⟩))

open Polynomial in
lemma keyq (k : Type) [CommRing k] (n : ℕ) (S : Subalgebra k (MvPolynomial (Fin n) k))
    (hS : ∀ i : Fin n, esymm (Fin n) k (i + 1) ∈ S) : Module.Finite S (MvPolynomial (Fin n) k) := by
  have hX (i : Fin n) : IsIntegral S (X i : MvPolynomial _ k) := by
    have : ∏ j, (Polynomial.X + Polynomial.C (X j : MvPolynomial (Fin n) k)) ∈ lifts (algebraMap S _) := by
      rw [prod_C_add_X_eq_sum_esymm]
      refine sum_mem fun j hj => mul_mem (C'_mem_lifts ?_) (X_pow_mem_lifts _ _)
      cases j
      exact ⟨1, by simp⟩
      exact ⟨⟨_, hS ⟨_, by simpa using hj⟩⟩, rfl⟩
    obtain ⟨q, hq, -, hm⟩ := lifts_and_natDegree_eq_and_monic this
      (monic_prod_of_monic _ _ fun j _ => monic_X_add_C _)
    exact .of_neg ⟨q, hm, by rw [← Polynomial.eval_map, hq, Polynomial.eval_prod, prod_eq_zero (mem_univ i) (by simp)]⟩
  exact @Algebra.IsIntegral.finite _ _ _ _ _ ⟨fun p => p.induction_on (fun a => isIntegral_algebraMap (x := algebraMap k S a))
    (fun _ _ => .add) fun _ i h => h.mul (hX i)⟩ (.of_restrictScalars_finiteType k S _)

theorem OMA.solution : type_of% @OMA.S_mo_79086.main := by
  refine ⟨fun k _ _ n hn h => transcendental_X (Polynomial k) (⟨0, hn⟩ : Fin n) (Algebra.IsAlgebraic.isAlgebraic _),
    @twoq, ?_⟩
  intro k _ n G _ ρ R invG
  have hle : R ≤ invG := Algebra.adjoin_le fun _ ⟨i, e⟩ g => e ▸ rename_esymm _ _ _ (ρ g)
  exact ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩, hle, keyq _ _ R fun i => Algebra.subset_adjoin ⟨i, rfl⟩,
    keyq _ _ invG fun i => hle (Algebra.subset_adjoin ⟨i, rfl⟩)⟩

end
