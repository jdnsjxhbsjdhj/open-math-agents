import OMAStatements.S_mo_420771

open OMA.S_mo_420771

namespace OMA.P420771

open Polynomial Matrix

theorem charpoly_pow_eq {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {d : ℕ} (m : ℕ)
    (M N : Matrix (Fin d) (Fin d) K) (h : M ^ p ^ m = N ^ p ^ m) : M.charpoly = N.charpoly := by
  rcases isEmpty_or_nonempty (Fin d) with he | hne
  · exact congrArg _ (Subsingleton.elim _ _)
  · have key : ∀ A : Matrix (Fin d) (Fin d) K,
        matPolyEquiv (charmatrix A ^ p ^ m) = X ^ p ^ m - C (A ^ p ^ m) := by
      intro A
      rw [map_pow, matPolyEquiv_charmatrix, sub_pow_char_pow_of_commute, ← C_pow]
      exact (C A).commute_X
    have h1 : charmatrix M ^ p ^ m = charmatrix N ^ p ^ m := by
      apply matPolyEquiv.injective
      rw [key, key, h]
    have h2 : M.charpoly ^ p ^ m = N.charpoly ^ p ^ m := by
      unfold Matrix.charpoly
      rw [← Matrix.det_pow, ← Matrix.det_pow, h1]
    have h3 : iterateFrobenius K[X] p m M.charpoly = iterateFrobenius K[X] p m N.charpoly := by
      rw [iterateFrobenius_def, iterateFrobenius_def, h2]
    exact iterateFrobenius_inj K[X] p m h3

theorem end_charpoly {K : Type} [Field K] {d : ℕ} (f : Module.End K (Fin d → K)) :
    f.charpoly = (LinearMap.toMatrixAlgEquiv' f).charpoly :=
  (LinearMap.charpoly_toMatrix f (Pi.basisFun K (Fin d))).symm

theorem lift_mul {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {G : Type} [Group G]
    (θ : (AlgebraicClosure k)ˣ →* ℂˣ) {d : ℕ} (ρ : Representation k G (Fin d → k)) (x u : G)
    (hc : Commute x u) (hu : ∃ m : ℕ, u ^ p ^ m = 1) :
    brauerLift θ ρ (x * u) = brauerLift θ ρ x := by
  obtain ⟨m, hm⟩ := hu
  have h : (ρ (x * u)).charpoly = (ρ x).charpoly := by
    rw [end_charpoly, end_charpoly]
    apply charpoly_pow_eq p m
    rw [← map_pow, ← map_pow, ← map_pow, ← map_pow, hc.mul_pow, hm, mul_one]
  unfold brauerLift
  rw [h]

theorem lift_frob {k : Type} [Field k] [Fintype k] {G : Type} [Group G]
    (θ : (AlgebraicClosure k)ˣ →* ℂˣ) {d : ℕ} (ρ : Representation k G (Fin d → k)) (g : G) :
    brauerLift θ ρ (g ^ Fintype.card k) = brauerLift θ ρ g := by
  have h : (ρ (g ^ Fintype.card k)).charpoly = (ρ g).charpoly := by
    rw [end_charpoly, end_charpoly, map_pow, map_pow, FiniteField.Matrix.charpoly_pow_card]
  unfold brauerLift
  rw [h]

theorem trivial_of_char {H : Type} [Group H] [Finite H] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (W : Representation ℂ H V)
    (h : ∀ x, W.character x = W.character 1) (x : H) : W x = 1 := by
  have : Fintype H := Fintype.ofFinite H
  have hne : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have : Invertible (Nat.card H : ℂ) := invertibleOfNonzero hne
  have h1 := Representation.card_inv_mul_sum_char_eq_finrank W
  rw [Finset.sum_congr rfl (fun y _ => h y), Finset.sum_const, Finset.card_univ,
    Fintype.card_eq_nat_card, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul,
    Representation.char_one] at h1
  have h2 : Module.finrank ℂ W.invariants = Module.finrank ℂ V := by exact_mod_cast h1.symm
  have h3 : W.invariants = ⊤ := Submodule.eq_top_of_finrank_eq h2
  refine LinearMap.ext fun v => ?_
  have h4 : v ∈ W.invariants := by rw [h3]; trivial
  exact h4 x

theorem unipotent_trivial {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {G : Type}
    [Group G] [Finite G] (θ : (AlgebraicClosure k)ˣ →* ℂˣ) {V : Type} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (W : Representation ℂ G V)
    (hW : InBrauerSpan θ W.character) (u : G) (hu : ∃ m : ℕ, u ^ p ^ m = 1) : W u = 1 := by
  obtain ⟨r, d, ρ, c, hχ⟩ := hW
  have key : ∀ y : G, (∃ m : ℕ, y ^ p ^ m = 1) → W.character y = W.character 1 := by
    intro y hy
    rw [hχ, hχ]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := lift_mul θ (ρ i) 1 y (Commute.one_left y) hy
    rw [one_mul] at this
    rw [this]
  obtain ⟨m, hm⟩ := hu
  let W' : Representation ℂ (Subgroup.zpowers u) V := W.comp (Subgroup.zpowers u).subtype
  have h1 : ∀ x : Subgroup.zpowers u, W'.character x = W'.character 1 := by
    rintro ⟨x, hx⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    refine key (u ^ n) ⟨m, ?_⟩
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hm, _root_.one_zpow]
  exact trivial_of_char W' h1 ⟨u, Subgroup.mem_zpowers u⟩

end OMA.P420771

open OMA.P420771 in
theorem OMA.solution : type_of% @OMA.S_mo_420771.main := by
  intro p _ k _ _ G _ _ θ
  refine ⟨fun d ρ x u hc hu => lift_mul θ ρ x u hc hu, fun d ρ g => lift_frob θ ρ g,
    fun V _ _ _ W hW u hu => unipotent_trivial θ W hW u hu, ?_⟩
  intro hs hp V _ _ _ W hne hW
  obtain ⟨g, hg⟩ := hne
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' p hp
  have hu1 : W u = 1 := unipotent_trivial θ W hW u ⟨1, by rw [pow_one, ← hu, pow_orderOf_eq_one]⟩
  have hk : MonoidHom.ker W = ⊤ := by
    rcases (MonoidHom.normal_ker W).eq_bot_or_eq_top with h | h
    · exfalso
      have : u ∈ MonoidHom.ker W := hu1
      rw [h, Subgroup.mem_bot] at this
      rw [this, orderOf_one] at hu
      exact (Fact.out : p.Prime).one_lt.ne hu
    · exact h
  have : g ∈ MonoidHom.ker W := by rw [hk]; trivial
  exact hg this
