import OMAStatements.S_mo_490405
import Mathlib

namespace OMA_Helpers
open Matrix OMA.S_mo_490405

theorem part1 (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (π : A →ₐ[ℂ] Module.End ℂ V) :
      ∃ (m n : ℕ) (e : V ≃ₗ[ℂ] (Fin m → ℂ) × (Fin 2 → Fin n → ℂ)),
        (∀ a v, e (π a v) = (a.1 • (e v).1, fun i => ∑ j, a.2 i j • (e v).2 j)) ∧
        Module.finrank ℂ V = m + 2 * n ∧
        (Function.Injective π → 3 ≤ Module.finrank ℂ V) := by
  let p : A := (1, 0)
  let E : Fin 2 → Fin 2 → A := fun i j => (0, Matrix.single i j 1)
  have mulv : ∀ a b v, π a (π b v) = π (a * b) v := fun a b v => by
    rw [map_mul]; rfl
  have hpp : p * p = p := by simp [p]
  have hpE : ∀ i j, p * E i j = 0 := fun i j => by simp [p, E]
  have hEp : ∀ i j, E i j * p = 0 := fun i j => by simp [p, E]
  have hEE : ∀ i j k, E i j * E j k = E i k := fun i j k => by simp [E]
  have hEE0 : ∀ i j k l, j ≠ k → E i j * E k l = 0 := fun i j k l h => by
    simp [E, h]
  have hone : p + (E 0 0 + E 1 1) = 1 := by
    refine Prod.ext (by simp [p, E]) ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [p, E]
  have hpa : ∀ a : A, p * a = a.1 • p := fun a => by
    refine Prod.ext (by simp [p]) (by simp [p])
  have hEa : ∀ (a : A) i, E 0 i * a = a.2 i 0 • E 0 0 + a.2 i 1 • E 0 1 := fun a i => by
    refine Prod.ext (by simp [E]) ?_
    ext k j
    fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [E, Matrix.mul_apply, Matrix.single_apply]
  let W := LinearMap.range (π p)
  let U := LinearMap.range (π (E 0 0))
  have hW : ∀ w : W, π p w = w := by
    rintro ⟨_, x, rfl⟩
    simp only [mulv, hpp]
  have hU : ∀ w : U, π (E 0 0) w = w := by
    rintro ⟨_, x, rfl⟩
    simp only [mulv, hEE]
  let f : V →ₗ[ℂ] W × (Fin 2 → U) :=
    (π p).rangeRestrict.prod (LinearMap.pi fun i =>
      (π (E 0 i)).codRestrict U fun v => ⟨π (E 0 i) v, by rw [mulv, hEE]⟩)
  have f1 : ∀ v, ((f v).1 : V) = π p v := fun v => rfl
  have f2 : ∀ v i, ((f v).2 i : V) = π (E 0 i) v := fun v i => rfl
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 := f1 v
    have h2 := f2 v 0
    have h3 := f2 v 1
    rw [hv] at h1 h2 h3
    have h4 : π (E 1 1) v = 0 := by
      rw [← hEE 1 0 1, ← mulv, ← h3]; simp
    have : π 1 v = 0 := by
      rw [← hone, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h4, ← h1, ← h2]
      simp
    simpa using this
  have hsurj : Function.Surjective f := by
    rintro ⟨w, u⟩
    refine ⟨w + (π (E 0 0) (u 0) + π (E 1 0) (u 1)), ?_⟩
    have z1 : ∀ i, π (E 0 i) (w : V) = 0 := fun i => by
      rw [← hW w, mulv, hEp]; simp
    refine Prod.ext (Subtype.ext ?_) (funext fun i => Subtype.ext ?_)
    · rw [f1]
      simp only [map_add, mulv, hpE, hW]
      simp
    · rw [f2]
      simp only [map_add, mulv, z1]
      fin_cases i
      · simp [hEE, hEE0, hU]
      · simp [hEE, hEE0, hU]
  let e0 : V ≃ₗ[ℂ] W × (Fin 2 → U) := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  let bW : W ≃ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ) := (Module.finBasis ℂ W).equivFun
  let bU : U ≃ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) := (Module.finBasis ℂ U).equivFun
  let e := e0.trans (bW.prodCongr (LinearEquiv.piCongrRight fun _ : Fin 2 => bU))
  have hfin : Module.finrank ℂ V = Module.finrank ℂ W + 2 * Module.finrank ℂ U := by
    rw [e0.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype, Fin.sum_univ_two, two_mul]
  refine ⟨Module.finrank ℂ W, Module.finrank ℂ U, e, ?_, hfin, ?_⟩
  · intro a v
    have g1 : (f (π a v)).1 = a.1 • (f v).1 := Subtype.ext (by
      rw [f1, mulv, hpa, map_smul]; rfl)
    have g2 : ∀ i, (f (π a v)).2 i = ∑ j, a.2 i j • (f v).2 j := fun i => Subtype.ext (by
      rw [f2, mulv, hEa, map_add, map_smul, map_smul, Fin.sum_univ_two]; rfl)
    refine Prod.ext ?_ (funext fun i => ?_)
    · change bW (f (π a v)).1 = a.1 • bW (f v).1
      rw [g1, map_smul]
    · change bU ((f (π a v)).2 i) = ∑ j, a.2 i j • bU ((f v).2 j)
      rw [g2, map_sum]; simp only [map_smul]
  · intro hπ
    have h1 : 0 < Module.finrank ℂ W := by
      rw [Nat.pos_iff_ne_zero]
      intro h
      have h' : π p = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)
      have := congrArg Prod.fst (hπ (h'.trans (map_zero π).symm))
      simp [p] at this
    have h2 : 0 < Module.finrank ℂ U := by
      rw [Nat.pos_iff_ne_zero]
      intro h
      have h' : π (E 0 0) = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)
      have := congrFun (congrFun (congrArg Prod.snd (hπ (h'.trans (map_zero π).symm))) 0) 0
      simp [E] at this
    omega

theorem part2 : (Function.Injective rep ∧ rep 1 = 1 ∧ (∀ a b, rep (a * b) = rep a * rep b) ∧
      (∀ a b, rep (a + b) = rep a + rep b) ∧ (∀ a, rep (star a) = (rep a)ᴴ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    unfold rep at h
    rw [fromBlocks_inj] at h
    refine Prod.ext ?_ h.2.2.2
    simpa using congrFun (congrFun h.1 0) 0
  · simp [rep]
  · intro a b
    simp [rep, fromBlocks_multiply, smul_smul, mul_comm]
  · intro a b
    simp [rep, fromBlocks_add, add_smul]
  · intro a
    simp [rep, fromBlocks_conjTranspose, star_eq_conjTranspose]

theorem part3 (m : ℂ) : (dirac m)ᴴ = dirac m ∧ gam * gam = 1 ∧ gam * dirac m = -(dirac m * gam) ∧
      ∀ a, gam * rep a = rep a * gam := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [dirac, fromBlocks_conjTranspose]
  · simp [gam, fromBlocks_multiply]
  · simp [gam, dirac, fromBlocks_multiply, fromBlocks_neg]
  · intro a; simp [gam, rep, fromBlocks_multiply]

theorem oneform (m : ℂ) (a b : A) : rep a * (dirac m * rep b - rep b * dirac m) =
    fromBlocks 0 (a.1 • ((yuk m)ᴴ * b.2 - b.1 • (yuk m)ᴴ)) (a.2 * (b.1 • yuk m - b.2 * yuk m)) 0 := by
  simp [rep, dirac, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

theorem part4 (m : ℂ) (hm : m ≠ 0) :
      (Submodule.span ℂ (Set.range fun p : A × A =>
          rep p.1 * (dirac m * rep p.2 - rep p.2 * dirac m)) : Set (Matrix Idx Idx ℂ))
        = {M | M.toBlocks₁₁ = 0 ∧ M.toBlocks₂₂ = 0} := by
  ext M
  constructor
  · intro h
    refine Submodule.span_induction (p := fun M _ => M.toBlocks₁₁ = 0 ∧ M.toBlocks₂₂ = 0)
      ?_ ?_ ?_ ?_ h
    · rintro _ ⟨p, rfl⟩
      dsimp only
      rw [oneform]
      simp
    · exact ⟨rfl, rfl⟩
    · rintro x y _ _ ⟨h1, h2⟩ ⟨h3, h4⟩
      constructor
      · change x.toBlocks₁₁ + y.toBlocks₁₁ = 0
        rw [h1, h3, add_zero]
      · change x.toBlocks₂₂ + y.toBlocks₂₂ = 0
        rw [h2, h4, add_zero]
    · rintro c x _ ⟨h1, h2⟩
      constructor
      · change c • x.toBlocks₁₁ = 0
        rw [h1, smul_zero]
      · change c • x.toBlocks₂₂ = 0
        rw [h2, smul_zero]
  · rintro ⟨h1, h2⟩
    have hs : (starRingEnd ℂ) m ≠ 0 := star_ne_zero.mpr hm
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j => if i = 1 then ((starRingEnd ℂ) m)⁻¹ * M.toBlocks₁₂ 0 j else 0
    let C : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j => if j = 1 then -(m⁻¹ * M.toBlocks₂₁ i 0) else 0
    have hB : (yuk m)ᴴ * B = M.toBlocks₁₂ := by
      ext i j
      fin_cases i
      simp [B, yuk, Matrix.mul_apply, hm]
    have hC : C * yuk m = -M.toBlocks₂₁ := by
      ext i j
      fin_cases j
      simp [C, yuk, Matrix.mul_apply]
      field_simp
    let q1 : A × A := ((1, 0), (0, B))
    let q2 : A × A := ((0, 1), (0, C))
    have key : M = rep q1.1 * (dirac m * rep q1.2 - rep q1.2 * dirac m) +
        rep q2.1 * (dirac m * rep q2.2 - rep q2.2 * dirac m) := by
      rw [oneform, oneform, fromBlocks_add]
      conv_lhs => rw [← fromBlocks_toBlocks M, h1, h2]
      simp [q1, q2, hB, hC]
    rw [key]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨q1, rfl⟩) (Submodule.subset_span ⟨q2, rfl⟩)

theorem part5 (m : ℂ) (hm : m ≠ 0) (a : A) :
      rep a * dirac m = dirac m * rep a ↔ a.2 0 1 = 0 ∧ a.2 1 0 = 0 ∧ a.2 1 1 = a.1 := by
  have h : rep a * dirac m = dirac m * rep a ↔
      a.1 • (yuk m)ᴴ = (yuk m)ᴴ * a.2 ∧ a.2 * yuk m = a.1 • yuk m := by
    simp [rep, dirac, fromBlocks_multiply, fromBlocks_inj]
  rw [h]
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := congrFun (congrFun h1 0) 0
    have e2 := congrFun (congrFun h2 0) 0
    have e3 := congrFun (congrFun h2 1) 0
    simp [yuk, Matrix.mul_apply, hm] at e1 e2 e3
    refine ⟨e2, e1, ?_⟩
    exact e3
  · rintro ⟨h1, h2, h3⟩
    constructor
    · ext i j
      fin_cases j <;> simp [yuk, Matrix.mul_apply, h2, h3, mul_comm]
    · ext i j
      fin_cases i <;> simp [yuk, Matrix.mul_apply, h1, h3]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_490405.main := by
  exact ⟨fun V _ _ _ π => OMA_Helpers.part1 V π, OMA_Helpers.part2, OMA_Helpers.part3,
    OMA_Helpers.part4, OMA_Helpers.part5⟩
