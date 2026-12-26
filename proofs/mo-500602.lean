import OMAStatements.S_mo_500602

open OMA.S_mo_500602

lemma dual_of {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] : ∃ (n : ℕ) (m : Fin n → M) (w : Fin n → Module.Dual R M),
      IsDualPair (LinearMap.id : Module.Dual R M →ₗ[R] M →ₗ[R] R) m w := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  have rep : ∀ x, ∑ i, g x i • f (Pi.single i 1) = x := by
    intro x
    have h : f (g x) = x := by
      have := LinearMap.congr_fun hfg x
      simpa using this
    conv_rhs => rw [← h, pi_eq_sum_univ' (g x)]
    simp [map_sum, map_smul]
  refine ⟨n, fun i => f (Pi.single i 1), fun i => (LinearMap.proj i).comp g, fun x => ?_, fun y => ?_⟩
  · simpa using rep x
  · apply LinearMap.ext
    intro x
    conv_rhs => rw [← rep x]
    simp [map_sum, map_smul, mul_comm]

lemma circle {R M N N' : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] (ev : N →ₗ[R] M →ₗ[R] R) (ev' : N' →ₗ[R] M →ₗ[R] R)
    (n n' : ℕ) (m : Fin n → M) (w : Fin n → N) (m' : Fin n' → M) (w' : Fin n' → N')
    (h : IsDualPair ev m w) (h' : IsDualPair ev' m' w') :
    ∑ i, ev (w i) (m i) = ∑ j, ev' (w' j) (m' j) := by
  calc ∑ i, ev (w i) (m i) = ∑ i, ∑ j, ev' (w' j) (m i) * ev (w i) (m' j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← h'.1 (m i)]
        simp [map_sum, map_smul]
    _ = ∑ j, ∑ i, ev' (w' j) (m i) * ev (w i) (m' j) := Finset.sum_comm
    _ = ∑ j, ev' (w' j) (m' j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_rhs => rw [← h.1 (m' j)]
        simp [map_sum, map_smul, mul_comm]

lemma finproj {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (ev : N →ₗ[R] M →ₗ[R] R) (n : ℕ) (m : Fin n → M) (w : Fin n → N) (h : IsDualPair ev m w) :
    Module.Finite R M ∧ Module.Projective R M := by
  let p : (Fin n → R) →ₗ[R] M := Fintype.linearCombination R m
  let s : M →ₗ[R] (Fin n → R) := LinearMap.pi fun i => ev (w i)
  have hps : p.comp s = LinearMap.id := by
    apply LinearMap.ext
    intro x
    simpa [p, s, Fintype.linearCombination_apply] using h.1 x
  have surj : Function.Surjective p := fun x => ⟨s x, LinearMap.congr_fun hps x⟩
  exact ⟨Module.Finite.of_surjective p surj, Module.Projective.of_split s p hps⟩

theorem OMA.solution : type_of% @OMA.S_mo_500602.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R M _ _ _
    constructor
    · rintro ⟨N, _, _, ev, n, m, w, h⟩
      exact finproj ev n m w h
    · rintro ⟨_, _⟩
      obtain ⟨n, m, w, h⟩ := dual_of (R := R) (M := M)
      exact ⟨Module.Dual R M, inferInstance, inferInstance, LinearMap.id, n, m, w, h⟩
  · intro R M N _ _ _ _ _ ev n m w h
    constructor
    · intro a b hab
      rw [← h.2 a, ← h.2 b, hab]
    · intro φ
      refine ⟨∑ i, φ (m i) • w i, LinearMap.ext fun x => ?_⟩
      conv_rhs => rw [← h.1 x]
      simp [map_sum, map_smul, mul_comm]
  · intro R M N N' _ _ _ _ _ _ _ ev ev' n n' m w m' w' h h'
    exact circle ev ev' n n' m w m' w' h h'
  · intro K M N _ _ _ _ _ ev n m w h
    have := (finproj ev n m w h).1
    let b := Module.finBasis K M
    have hb : IsDualPair (LinearMap.id : Module.Dual K M →ₗ[K] M →ₗ[K] K) b b.coord := by
      refine ⟨fun x => ?_, fun y => ?_⟩
      · simpa using b.sum_repr x
      · simpa using b.sum_dual_apply_smul_coord y
    rw [circle ev LinearMap.id n _ m w b b.coord h hb]
    simp
  · rintro K _ ⟨N, _, _, ev, n, m, w, h⟩
    have := (finproj ev n m w h).1
    exact Polynomial.not_finite (R := K) inferInstance
