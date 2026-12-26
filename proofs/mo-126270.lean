import OMAStatements.S_mo_126270

open OMA.S_mo_126270

/-- The minimal dimensions with given Euler characteristic. -/
def minDim (z : ℤ) (i : ZMod 2) : ℕ := if i = 0 then z.toNat else (-z).toNat

lemma zmod2_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by
  revert i; decide

lemma minDim_zero (z : ℤ) : minDim z 0 = z.toNat := by simp [minDim]
lemma minDim_one (z : ℤ) : minDim z 1 = (-z).toNat := by simp [minDim]

lemma hexagon_of_ranks (k : Type) [Field k] (A B C x y w : ZMod 2 → ℕ)
    (hA : ∀ i, A i = x i + w (i + 1)) (hB : ∀ i, B i = x i + y i) (hC : ∀ i, C i = y i + w i) :
    ∃ (a : ∀ i, (Fin (A i) → k) →ₗ[k] (Fin (B i) → k))
      (b : ∀ i, (Fin (B i) → k) →ₗ[k] (Fin (C i) → k))
      (c : ∀ i, (Fin (C i) → k) →ₗ[k] (Fin (A (i + 1)) → k)),
      ∀ i, Function.Exact (a i) (b i) ∧ Function.Exact (b i) (c i) ∧
        Function.Exact (c i) (a (i + 1)) := by
  have h2 : ∀ i : ZMod 2, i + 1 + 1 = i := by decide
  have eA : ∀ i, Nonempty ((Fin (A i) → k) ≃ₗ[k] (Fin (x i) → k) × (Fin (w (i + 1)) → k)) :=
    fun i => FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp [hA])
  have eB : ∀ i, Nonempty ((Fin (B i) → k) ≃ₗ[k] (Fin (x i) → k) × (Fin (y i) → k)) :=
    fun i => FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp [hB])
  have eC : ∀ i, Nonempty ((Fin (C i) → k) ≃ₗ[k] (Fin (y i) → k) × (Fin (w i) → k)) :=
    fun i => FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp [hC])
  replace eA := fun i => (eA i).some
  replace eB := fun i => (eB i).some
  replace eC := fun i => (eC i).some
  -- the identification of the source of `a (i+1)` has to match the target of `c i`
  have hw : ∀ i, Nonempty ((Fin (w i) → k) ≃ₗ[k] (Fin (w (i + 1 + 1)) → k)) :=
    fun i => FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp [h2])
  have ew := fun i => (hw i).some
  refine ⟨fun i => (eB i).symm.toLinearMap ∘ₗ (LinearMap.inl k _ _ ∘ₗ LinearMap.fst k _ _) ∘ₗ
      (eA i).toLinearMap,
    fun i => (eC i).symm.toLinearMap ∘ₗ (LinearMap.inl k _ _ ∘ₗ LinearMap.snd k _ _) ∘ₗ
      (eB i).toLinearMap,
    fun i => (eA (i + 1)).symm.toLinearMap ∘ₗ
      (LinearMap.inr k _ _ ∘ₗ (ew i).toLinearMap ∘ₗ LinearMap.snd k _ _) ∘ₗ
      (eC i).toLinearMap, fun i => ⟨?_, ?_, ?_⟩⟩
  · intro v
    constructor
    · intro h
      have h1 : (eB i v).2 = 0 := by simpa using h
      refine ⟨(eA i).symm ((eB i v).1, 0), ?_⟩
      apply (eB i).injective
      ext <;> simp [h1]
    · rintro ⟨u, rfl⟩
      simp
  · intro v
    constructor
    · intro h
      have h1 : (eC i v).2 = 0 := by simpa using h
      refine ⟨(eB i).symm (0, (eC i v).1), ?_⟩
      apply (eC i).injective
      ext <;> simp [h1]
    · rintro ⟨u, rfl⟩
      simp
  · intro v
    constructor
    · intro h
      have h1 : (eA (i + 1) v).1 = 0 := by simpa using h
      refine ⟨(eC i).symm (0, (ew i).symm (eA (i + 1) v).2), ?_⟩
      apply (eA (i + 1)).injective
      ext <;> simp [h1]
    · rintro ⟨u, rfl⟩
      simp

lemma hexagon_minDim (k : Type) [Field k] (A B C : ZMod 2 → ℕ) (p q r : ℤ)
    (hA : ∀ i, A i = minDim p i) (hB : ∀ i, B i = minDim q i) (hC : ∀ i, C i = minDim r i)
    (h : p + r = q) :
    ∃ (a : ∀ i, (Fin (A i) → k) →ₗ[k] (Fin (B i) → k))
      (b : ∀ i, (Fin (B i) → k) →ₗ[k] (Fin (C i) → k))
      (c : ∀ i, (Fin (C i) → k) →ₗ[k] (Fin (A (i + 1)) → k)),
      ∀ i, Function.Exact (a i) (b i) ∧ Function.Exact (b i) (c i) ∧
        Function.Exact (c i) (a (i + 1)) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h01 : (0 : ZMod 2) + 1 = 1 := by decide
  -- ranks of the three families of maps
  refine hexagon_of_ranks k A B C (fun i => min (minDim p i) (minDim q i))
    (fun i => min (minDim q i) (minDim r i)) (fun i => min (minDim r i) (minDim p (i + 1)))
    ?_ ?_ ?_ <;>
  · intro i
    rcases zmod2_cases i with rfl | rfl <;>
      simp only [hA, hB, hC, h11, h01, minDim_zero, minDim_one] <;> omega

section
variable {K Γ : Type} [AddCommGroup Γ]

lemma value_apply (P : K → Γ →₀ ℤ) (t : Term K Γ) (g : Γ) :
    t.value P g = (if t.odd = 0 then (1 : ℤ) else -1) * P t.link (g - t.deg) := by
  have h : (P t.link).mapDomain (fun g => g + t.deg) g = P t.link (g - t.deg) := by
    have h1 := Finsupp.mapDomain_apply (f := fun g : Γ => g + t.deg)
      (add_left_injective t.deg) (P t.link) (g - t.deg)
    simpa using h1
  rw [Term.value, Finsupp.smul_apply, h, smul_eq_mul]

lemma dims_eq (P : K → Γ →₀ ℤ) (t : Term K Γ) (g : Γ) (i : ZMod 2) :
    t.dims (fun L g i => minDim (P L g) i) g i = minDim (t.value P g) i := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h01 : (0 : ZMod 2) + 1 = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [value_apply, Term.dims]
  rcases zmod2_cases t.odd with h | h <;> rcases zmod2_cases i with rfl | rfl <;>
    simp [h, h11, minDim_zero, minDim_one]

lemma finite_minDim (p : Γ →₀ ℤ) : FiniteTotal (fun g i => minDim (p g) i) := by
  refine ((p.support.finite_toSet).prod (Set.finite_univ (α := ZMod 2))).subset ?_
  rintro ⟨g, i⟩ h
  refine ⟨?_, trivial⟩
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  apply h
  simp [h0, minDim]

end

theorem OMA.solution : type_of% @OMA.S_mo_126270.main := by
  intro k _ K Γ _ P
  refine ⟨fun L g i => minDim (P L g) i, ?_, ?_, ?_, ?_⟩
  · intro L
    refine ⟨finite_minDim (P L), fun g => ?_⟩
    simp only [minDim_zero, minDim_one]
    omega
  · intro L L'
    constructor
    · intro h
      ext g
      have h0 := congrFun (congrFun h g) 0
      have h1 := congrFun (congrFun h g) 1
      simp only [minDim_zero, minDim_one] at h0 h1
      omega
    · intro h
      simp only [h]
  · intro r s t h g
    refine hexagon_minDim k _ _ _ (r.value P g) (s.value P g) (t.value P g)
      (dims_eq P r g) (dims_eq P s g) (dims_eq P t g) ?_
    rw [← h, Finsupp.add_apply]
  · intro n t h
    let S : ℕ → Γ →₀ ℤ := fun j => ∑ i : Fin n, if (i : ℕ) < j then (t i).value P else 0
    refine ⟨fun j g i => minDim (S j g) i, ?_, ?_, fun j => finite_minDim (S j), ?_⟩
    · funext g i
      simp [S, minDim]
    · have hS : S n = 0 := by
        rw [← h]
        exact Finset.sum_congr rfl fun i _ => if_pos i.2
      funext g i
      simp [hS, minDim]
    · intro j g
      have hS : S j + (t j).value P = S (j + 1) := by
        have h1 : ∀ i : Fin n, (if (i : ℕ) < (j : ℕ) + 1 then (t i).value P else 0) =
            (if (i : ℕ) < (j : ℕ) then (t i).value P else 0) +
              if i = j then (t i).value P else 0 := by
          intro i
          by_cases h2 : i = j
          · subst h2
            simp
          · have h3 : (i : ℕ) ≠ j := fun h => h2 (Fin.ext h)
            by_cases h4 : (i : ℕ) < j
            · rw [if_pos h4, if_pos (by omega), if_neg h2, add_zero]
            · rw [if_neg h4, if_neg (by omega), if_neg h2, add_zero]
        simp only [S, h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      refine hexagon_minDim k _ _ _ (S j g) (S (j + 1) g) ((t j).value P g)
        (fun _ => rfl) (fun _ => rfl) (dims_eq P (t j) g) ?_
      rw [← hS, Finsupp.add_apply]
