import OMAStatements.S_mo_173668
open OMA.S_mo_173668
open NumberField IsDedekindDomain Matrix.GeneralLinearGroup HilbertS

variable {F : Type} [Field F] [NumberField F]

private lemma prime_modulus {q : Place F} {a : (AF F)ˣ} (ha : AtPrime q a) :
    modulus a = (Ideal.absNorm q.asIdeal : ℂ)⁻¹ := by
  unfold modulus
  rw [finprod_eq_single _ q]
  · simp [ha.1]
  · intro v hv
    simp [ha.2 v hv]

private lemma collapse (K : Subgroup (G F)) (a : (AF F)ˣ) (y : G F) :
    (∃ u ∈ K, ∃ v ∈ K, y = u * scalar (Fin 2) a * v) ↔
    ∃ u ∈ K, y = u * scalar (Fin 2) a := by
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨u * v, K.mul_mem hu hv, by rw [mul_assoc, scalar_commute, mul_assoc]⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, 1, K.one_mem, (mul_one _).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_173668.main := by
  classical
  intro F _ _ _ k hk k₀ hmax hpar d K ψ ω m hm finiteOrder compatible f hf level central q a ha
  let x := scalar (Fin 2) a
  constructor
  · constructor
    · intro y
      simpa only [Finset.mem_singleton, exists_eq_left] using collapse K a y
    · intro r hr s hs _ _ _
      exact (Finset.mem_singleton.mp hr).trans (Finset.mem_singleton.mp hs).symm
  intro D hD θ
  have member : ∀ r ∈ D, ∃ u ∈ K, r = u * x := by
    intro r hr
    apply (collapse K a r).mp
    exact (hD.1 r).mpr ⟨r, hr, 1, K.one_mem, (one_mul _).symm⟩
  obtain ⟨r, hr, w, hw, hwr⟩ := (hD.1 x).mp
    ((collapse K a x).mpr ⟨1, K.one_mem, (one_mul _).symm⟩)
  have single : D = {r} := by
    ext s
    rw [Finset.mem_singleton]
    constructor
    · intro hs
      obtain ⟨u, hu, he⟩ := member s hs
      apply hD.2 s hs r hr (u * w) (K.mul_mem hu hw)
      rw [mul_assoc, ← hwr]
      exact he
    · rintro rfl
      exact hr
  have act : ∀ g, hecke D f g = (ψ a : ℂ) * f g := by
    intro g
    obtain ⟨u, hu, he⟩ := member r hr
    rw [hecke, single, Finset.sum_singleton, he, mul_inv_rev, ← mul_assoc,
      level _ _ (K.inv_mem hu)]
    dsimp only [x]
    rw [← map_inv, ← scalar_commute, central, map_inv, inv_inv]
  have hn : (Ideal.absNorm q.asIdeal : ℂ) ≠ 0 := by
    exact_mod_cast mt Ideal.absNorm_eq_zero_iff.mp q.ne_bot
  have hψ := compatible a
  rw [prime_modulus ha, inv_zpow, ← div_eq_mul_inv] at hψ
  have formula := (div_eq_iff (zpow_ne_zero (k₀ + 2*d - 2) hn)).mp hψ
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Function.ne_iff.mp hf
    have e : θ = (ψ a : ℂ) :=
      mul_right_cancel₀ (show f g ≠ 0 from hg) ((h g).symm.trans (act g))
    rw [e, hψ]
    exact ⟨formula, finiteOrder a⟩
  · rintro ⟨hθ, _⟩
    rw [hθ, ← formula]
    exact act
