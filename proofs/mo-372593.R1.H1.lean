import OMAReductions.R_mo_372593_R1

-- Step mo-372593.R1.H1: hypothesis H1 of reduction mo-372593.R1
-- Credit: @chrisneeley

open OMA.S_mo_372593 Finset

section TopPower

variable {m : ℕ}

private abbrev V (m : ℕ) := ComplexCoordinates (m + 1)

private lemma update_fin2_0 {α : Type*} (a b c : α) :
    Function.update ![a, b] (0 : Fin 2) c = ![c, b] := by
  ext i; fin_cases i <;> rfl

private lemma update_fin2_1 {α : Type*} (a b c : α) :
    Function.update ![a, b] (1 : Fin 2) c = ![a, c] := by
  ext i; fin_cases i <;> rfl

private lemma omega_add_left (Ω : V m [⋀^Fin 2]→L[ℝ] ℝ) (u v w : V m) :
    Ω ![u + v, w] = Ω ![u, w] + Ω ![v, w] := by
  have h := Ω.map_update_add ![u, w] (0 : Fin 2) u v
  simpa [update_fin2_0] using h

private lemma omega_add_right (Ω : V m [⋀^Fin 2]→L[ℝ] ℝ) (u v w : V m) :
    Ω ![u, v + w] = Ω ![u, v] + Ω ![u, w] := by
  have h := Ω.map_update_add ![u, v] (1 : Fin 2) v w
  simpa [update_fin2_1] using h

private lemma omega_smul_left (Ω : V m [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ) (u w : V m) :
    Ω ![r • u, w] = r * Ω ![u, w] := by
  have h := Ω.map_update_smul ![u, w] (0 : Fin 2) r u
  simpa [update_fin2_0, smul_eq_mul] using h

private lemma omega_smul_right (Ω : V m [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ) (u w : V m) :
    Ω ![u, r • w] = r * Ω ![u, w] := by
  have h := Ω.map_update_smul ![u, w] (1 : Fin 2) r w
  simpa [update_fin2_1, smul_eq_mul] using h

private lemma omega_neg_right (Ω : V m [⋀^Fin 2]→L[ℝ] ℝ) (u w : V m) :
    Ω ![u, -w] = - Ω ![u, w] := by
  have h := omega_smul_right Ω (-1) u w
  simpa using h

private lemma omega_swap (Ω : V m [⋀^Fin 2]→L[ℝ] ℝ) (v w : V m) :
    Ω ![v, w] = - Ω ![w, v] := by
  have h := Ω.map_swap ![v, w] (by decide : (0 : Fin 2) ≠ 1)
  have hcomp : (![v, w] ∘ Equiv.swap (0 : Fin 2) 1) = ![w, v] := by
    ext i; fin_cases i <;> rfl
  change Ω (![v, w] ∘ Equiv.swap (0 : Fin 2) 1) = - Ω ![v, w] at h
  rw [hcomp] at h
  linarith

private lemma omega_self (Ω : V m [⋀^Fin 2]→L[ℝ] ℝ) (v : V m) :
    Ω ![v, v] = 0 := by
  have := omega_swap Ω v v; linarith

private lemma omega_J_left (Ω : V m [⋀^Fin 2]→L[ℝ] ℝ)
    (hJ : ∀ v w, Ω ![Complex.I • v, Complex.I • w] = Ω ![v, w]) (v w : V m) :
    Ω ![Complex.I • v, w] = - Ω ![v, Complex.I • w] := by
  have h1 := hJ v (Complex.I • w)
  have hI2 : Complex.I • (Complex.I • w) = -w := by
    ext t; simp [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  rw [hI2, omega_neg_right] at h1
  linarith

private noncomputable def topForm (Ω : V m [⋀^Fin 2]→L[ℝ] ℝ)
    (v : Fin (2 * m + 2) → V m) : ℝ :=
  ∑ σ : Equiv.Perm (Fin (2 * m + 2)), (Equiv.Perm.sign σ : ℝ) *
    ∏ k : Fin (m + 1), Ω ![v (σ ⟨2 * k.val, by omega⟩), v (σ ⟨2 * k.val + 1, by omega⟩)]

private lemma even_idx_ne_odd (k : Fin (m + 1)) :
    (⟨2 * k.val, by omega⟩ : Fin (2 * m + 2)) ≠ ⟨2 * k.val + 1, by omega⟩ := by
  intro h; have := congr_arg Fin.val h; dsimp at this; omega

private lemma topForm_update_add (Ω : V m [⋀^Fin 2]→L[ℝ] ℝ)
    (v : Fin (2 * m + 2) → V m) (i : Fin (2 * m + 2)) (x y : V m) :
    topForm Ω (Function.update v i (x + y)) =
      topForm Ω (Function.update v i x) + topForm Ω (Function.update v i y) := by
  unfold topForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mul_add]
  congr 1
  set j : Fin (2 * m + 2) := σ.symm i
  set k₀ : Fin (m + 1) := ⟨j.val / 2, by omega⟩
  have hne : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))).erase k₀,
      σ ⟨2 * k.val, by omega⟩ ≠ i ∧ σ ⟨2 * k.val + 1, by omega⟩ ≠ i := by
    intro k hk
    have hkk : k ≠ k₀ := Finset.ne_of_mem_erase hk
    constructor <;> intro heq
    · have hj : (⟨2 * k.val, by omega⟩ : Fin (2 * m + 2)) = j := by
        simpa [j] using congr_arg σ.symm heq
      apply hkk; ext; have := congr_arg Fin.val hj; dsimp [k₀] at this ⊢; omega
    · have hj : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m + 2)) = j := by
        simpa [j] using congr_arg σ.symm heq
      apply hkk; ext; have := congr_arg Fin.val hj; dsimp [k₀] at this ⊢; omega
  have hrest : ∀ z : V m,
      ∏ k ∈ Finset.univ.erase k₀,
        Ω ![Function.update v i z (σ ⟨2 * k.val, by omega⟩),
            Function.update v i z (σ ⟨2 * k.val + 1, by omega⟩)] =
      ∏ k ∈ Finset.univ.erase k₀,
        Ω ![v (σ ⟨2 * k.val, by omega⟩), v (σ ⟨2 * k.val + 1, by omega⟩)] := by
    intro z
    refine Finset.prod_congr rfl fun k hk => ?_
    obtain ⟨h1, h2⟩ := hne k hk
    simp [Function.update_of_ne h1, Function.update_of_ne h2]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
      hrest (x + y), hrest x, hrest y, ← add_mul]
  congr 1
  by_cases hpar : j.val % 2 = 0
  · have h0 : σ ⟨2 * k₀.val, by omega⟩ = i := by
      have : (⟨2 * k₀.val, by omega⟩ : Fin (2 * m + 2)) = j := by ext; dsimp [k₀]; omega
      rw [this]; exact σ.apply_symm_apply i
    have h1 : σ ⟨2 * k₀.val + 1, by omega⟩ ≠ i := by
      intro heq; exact even_idx_ne_odd k₀ (σ.injective (h0.trans heq.symm))
    simp only [h0, Function.update_self, Function.update_of_ne h1]
    exact omega_add_left Ω x y _
  · have h1 : σ ⟨2 * k₀.val + 1, by omega⟩ = i := by
      have : (⟨2 * k₀.val + 1, by omega⟩ : Fin (2 * m + 2)) = j := by ext; dsimp [k₀]; omega
      rw [this]; exact σ.apply_symm_apply i
    have h0 : σ ⟨2 * k₀.val, by omega⟩ ≠ i := by
      intro heq; exact even_idx_ne_odd k₀ (σ.injective (heq.trans h1.symm))
    simp only [h1, Function.update_self, Function.update_of_ne h0]
    exact omega_add_right Ω _ x y

private lemma topForm_update_smul (Ω : V m [⋀^Fin 2]→L[ℝ] ℝ)
    (v : Fin (2 * m + 2) → V m) (i : Fin (2 * m + 2)) (r : ℝ) (x : V m) :
    topForm Ω (Function.update v i (r • x)) = r * topForm Ω (Function.update v i x) := by
  unfold topForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  set j : Fin (2 * m + 2) := σ.symm i
  set k₀ : Fin (m + 1) := ⟨j.val / 2, by omega⟩
  have hne : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))).erase k₀,
      σ ⟨2 * k.val, by omega⟩ ≠ i ∧ σ ⟨2 * k.val + 1, by omega⟩ ≠ i := by
    intro k hk
    have hkk : k ≠ k₀ := Finset.ne_of_mem_erase hk
    constructor <;> intro heq
    · have hj : (⟨2 * k.val, by omega⟩ : Fin (2 * m + 2)) = j := by
        simpa [j] using congr_arg σ.symm heq
      apply hkk; ext; have := congr_arg Fin.val hj; dsimp [k₀] at this ⊢; omega
    · have hj : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m + 2)) = j := by
        simpa [j] using congr_arg σ.symm heq
      apply hkk; ext; have := congr_arg Fin.val hj; dsimp [k₀] at this ⊢; omega
  have hrest : ∀ z : V m,
      ∏ k ∈ Finset.univ.erase k₀,
        Ω ![Function.update v i z (σ ⟨2 * k.val, by omega⟩),
            Function.update v i z (σ ⟨2 * k.val + 1, by omega⟩)] =
      ∏ k ∈ Finset.univ.erase k₀,
        Ω ![v (σ ⟨2 * k.val, by omega⟩), v (σ ⟨2 * k.val + 1, by omega⟩)] := by
    intro z
    refine Finset.prod_congr rfl fun k hk => ?_
    obtain ⟨h1, h2⟩ := hne k hk
    simp [Function.update_of_ne h1, Function.update_of_ne h2]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
      hrest (r • x), hrest x]
  suffices hfac :
      Ω ![Function.update v i (r • x) (σ ⟨2 * k₀.val, by omega⟩),
          Function.update v i (r • x) (σ ⟨2 * k₀.val + 1, by omega⟩)] =
      r * Ω ![Function.update v i x (σ ⟨2 * k₀.val, by omega⟩),
              Function.update v i x (σ ⟨2 * k₀.val + 1, by omega⟩)] by
    rw [hfac]; ring
  by_cases hpar : j.val % 2 = 0
  · have h0 : σ ⟨2 * k₀.val, by omega⟩ = i := by
      have : (⟨2 * k₀.val, by omega⟩ : Fin (2 * m + 2)) = j := by ext; dsimp [k₀]; omega
      rw [this]; exact σ.apply_symm_apply i
    have h1 : σ ⟨2 * k₀.val + 1, by omega⟩ ≠ i := by
      intro heq; exact even_idx_ne_odd k₀ (σ.injective (h0.trans heq.symm))
    simp only [h0, Function.update_self, Function.update_of_ne h1]
    exact omega_smul_left Ω r x _
  · have h1 : σ ⟨2 * k₀.val + 1, by omega⟩ = i := by
      have : (⟨2 * k₀.val + 1, by omega⟩ : Fin (2 * m + 2)) = j := by ext; dsimp [k₀]; omega
      rw [this]; exact σ.apply_symm_apply i
    have h0 : σ ⟨2 * k₀.val, by omega⟩ ≠ i := by
      intro heq; exact even_idx_ne_odd k₀ (σ.injective (heq.trans h1.symm))
    simp only [h1, Function.update_self, Function.update_of_ne h0]
    exact omega_smul_right Ω r _ x

private lemma topForm_eq_zero_of_eq (Ω : V m [⋀^Fin 2]→L[ℝ] ℝ)
    (v : Fin (2 * m + 2) → V m) {i j : Fin (2 * m + 2)} (hij : i ≠ j) (hv : v i = v j) :
    topForm Ω v = 0 := by
  have hvswap : ∀ a, v ((Equiv.swap i j) a) = v a := by
    intro a
    by_cases ha1 : a = i
    · subst ha1; simp [hv]
    · by_cases ha2 : a = j
      · subst ha2; simp [hv]
      · simp [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
  have hneg : topForm Ω v = - topForm Ω v := by
    unfold topForm
    have hbij := Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i j))
      (fun σ : Equiv.Perm (Fin (2 * m + 2)) =>
        (Equiv.Perm.sign σ : ℝ) *
          ∏ k : Fin (m + 1), Ω ![v (σ ⟨2 * k.val, by omega⟩), v (σ ⟨2 * k.val + 1, by omega⟩)])
    calc ∑ σ : Equiv.Perm (Fin (2 * m + 2)), (Equiv.Perm.sign σ : ℝ) *
            ∏ k : Fin (m + 1), Ω ![v (σ ⟨2 * k.val, by omega⟩), v (σ ⟨2 * k.val + 1, by omega⟩)]
        = ∑ σ : Equiv.Perm (Fin (2 * m + 2)),
            (Equiv.Perm.sign ((Equiv.mulLeft (Equiv.swap i j)) σ) : ℝ) *
              ∏ k : Fin (m + 1), Ω ![v (((Equiv.mulLeft (Equiv.swap i j)) σ) ⟨2 * k.val, by omega⟩),
                v (((Equiv.mulLeft (Equiv.swap i j)) σ) ⟨2 * k.val + 1, by omega⟩)] := hbij.symm
      _ = ∑ σ : Equiv.Perm (Fin (2 * m + 2)),
            -((Equiv.Perm.sign σ : ℝ) *
              ∏ k : Fin (m + 1), Ω ![v (σ ⟨2 * k.val, by omega⟩), v (σ ⟨2 * k.val + 1, by omega⟩)]) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp only [Equiv.coe_mulLeft, map_mul, Equiv.Perm.sign_swap hij, Units.val_mul,
            Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one,
            Equiv.Perm.mul_apply, hvswap]
          ring
      _ = - ∑ σ : Equiv.Perm (Fin (2 * m + 2)), (Equiv.Perm.sign σ : ℝ) *
            ∏ k : Fin (m + 1), Ω ![v (σ ⟨2 * k.val, by omega⟩), v (σ ⟨2 * k.val + 1, by omega⟩)] := by
          rw [Finset.sum_neg_distrib]
  linarith

private lemma topForm_shear (Ω : V m [⋀^Fin 2]→L[ℝ] ℝ)
    (v : Fin (2 * m + 2) → V m) {i j : Fin (2 * m + 2)} (hij : i ≠ j) (r : ℝ) :
    topForm Ω (Function.update v i (v i + r • v j)) = topForm Ω v := by
  rw [topForm_update_add, topForm_update_smul]
  have h1 : Function.update v i (v i) = v := Function.update_eq_self i v
  have h2 : topForm Ω (Function.update v i (v j)) = 0 := by
    apply topForm_eq_zero_of_eq Ω _ hij
    simp [Function.update_self, Function.update_of_ne hij.symm]
  rw [h1, h2, mul_zero, add_zero]

private def pairVec (u : Fin (m + 1) → V m) : Fin (2 * m + 2) → V m :=
  fun i => if i.val % 2 = 0 then u ⟨i.val / 2, by omega⟩
           else Complex.I • u ⟨i.val / 2, by omega⟩

private lemma pairVec_even (u : Fin (m + 1) → V m) (k : Fin (m + 1)) :
    pairVec u ⟨2 * k.val, by omega⟩ = u k := by
  have hdiv : (2 * k.val) / 2 = k.val := by omega
  simp [pairVec, hdiv]

private lemma pairVec_odd (u : Fin (m + 1) → V m) (k : Fin (m + 1)) :
    pairVec u ⟨2 * k.val + 1, by omega⟩ = Complex.I • u k := by
  have hk : (2 * k.val + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * k.val + 1) / 2 = k.val := by omega
  simp [pairVec, hdiv]

private lemma topForm_pairVec_shear (Ω : V m [⋀^Fin 2]→L[ℝ] ℝ)
    (u : Fin (m + 1) → V m) {k j : Fin (m + 1)} (hkj : k ≠ j) (α β : ℝ) :
    topForm Ω (pairVec (Function.update u k (u k + α • u j + β • (Complex.I • u j)))) =
      topForm Ω (pairVec u) := by
  set k0 : Fin (2 * m + 2) := ⟨2 * k.val, by omega⟩
  set k1 : Fin (2 * m + 2) := ⟨2 * k.val + 1, by omega⟩
  set j0 : Fin (2 * m + 2) := ⟨2 * j.val, by omega⟩
  set j1 : Fin (2 * m + 2) := ⟨2 * j.val + 1, by omega⟩
  have hkj_val : k.val ≠ j.val := fun h => hkj (Fin.ext h)
  have hk0j0 : k0 ≠ j0 := by intro h; have := congr_arg Fin.val h; dsimp [k0, j0] at this; omega
  have hk0j1 : k0 ≠ j1 := by intro h; have := congr_arg Fin.val h; dsimp [k0, j1] at this; omega
  have hk1j0 : k1 ≠ j0 := by intro h; have := congr_arg Fin.val h; dsimp [k1, j0] at this; omega
  have hk1j1 : k1 ≠ j1 := by intro h; have := congr_arg Fin.val h; dsimp [k1, j1] at this; omega
  have hk0k1 : k0 ≠ k1 := by intro h; have := congr_arg Fin.val h; dsimp [k0, k1] at this; omega
  set v0 := pairVec u
  set v1 := Function.update v0 k0 (v0 k0 + α • v0 j0)
  set v2 := Function.update v1 k0 (v1 k0 + β • v1 j1)
  set v3 := Function.update v2 k1 (v2 k1 + (-β) • v2 j0)
  set v4 := Function.update v3 k1 (v3 k1 + α • v3 j1)
  have heq : pairVec (Function.update u k (u k + α • u j + β • (Complex.I • u j))) = v4 := by
    ext i : 1
    by_cases hi0 : i = k0
    · subst hi0
      simp only [v4, v3, v2, v1, v0, Function.update_of_ne hk0k1, Function.update_self,
        Function.update_of_ne hk0j1.symm, Function.update_of_ne hk0j0.symm]
      simp [k0, j0, j1, pairVec_even, pairVec_odd, Function.update_self]
    · by_cases hi1 : i = k1
      · subst hi1
        simp only [v4, v3, v2, v1, v0, Function.update_self, Function.update_of_ne hk0k1.symm,
          Function.update_of_ne hk0j1.symm, Function.update_of_ne hk0j0.symm,
          Function.update_of_ne hk1j1.symm]
        simp only [k1, j0, j1, pairVec_even, pairVec_odd, Function.update_self]
        ext t
        simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul]
        ring_nf
        simp [Complex.I_sq]
      · have hne_k : (⟨i.val / 2, by omega⟩ : Fin (m + 1)) ≠ k := by
          intro h
          have hv : i.val / 2 = k.val := congr_arg Fin.val h
          by_cases hp : i.val % 2 = 0
          · apply hi0; ext; dsimp [k0]; omega
          · apply hi1; ext; dsimp [k1]; omega
        simp only [v4, v3, v2, v1, v0, Function.update_of_ne hi1, Function.update_of_ne hi0]
        simp [pairVec, Function.update_of_ne hne_k]
  rw [heq]
  calc topForm Ω v4 = topForm Ω v3 := topForm_shear Ω v3 hk1j1 α
    _ = topForm Ω v2 := topForm_shear Ω v2 hk1j0 (-β)
    _ = topForm Ω v1 := topForm_shear Ω v1 hk0j1 β
    _ = topForm Ω v0 := topForm_shear Ω v0 hk0j0 α

private lemma linearIndependent_std :
    LinearIndependent ℂ (fun k : Fin (m + 1) => (Pi.single k (1 : ℂ) : V m)) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  have h := congr_fun hf i
  simpa [Finset.sum_apply, Pi.single_apply] using h

private lemma linearIndependent_update_add_complex {u : Fin (m + 1) → V m}
    (hu : LinearIndependent ℂ u) {k j : Fin (m + 1)} (hkj : k ≠ j) (c : ℂ) :
    LinearIndependent ℂ (Function.update u k (u k + c • u j)) := by
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro f hf
  have hsum : ∑ i : Fin (m + 1), (if i = j then f j + f k * c else f i) • u i = 0 := by
    have : ∑ i : Fin (m + 1), f i • Function.update u k (u k + c • u j) i =
        ∑ i : Fin (m + 1), (if i = j then f j + f k * c else f i) • u i := by
      have hk_in : k ∈ (Finset.univ : Finset (Fin (m + 1))) := Finset.mem_univ k
      have hj_in : j ∈ (Finset.univ : Finset (Fin (m + 1))).erase k :=
        Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hk_in, ← Finset.add_sum_erase _ _ hk_in]
      rw [← Finset.add_sum_erase _ _ hj_in, ← Finset.add_sum_erase _ _ hj_in]
      simp only [Function.update_self, Function.update_of_ne hkj.symm, if_neg hkj,
        smul_add, smul_smul]
      have hrest : ∑ x ∈ (Finset.univ.erase k).erase j,
          f x • Function.update u k (u k + c • u j) x =
          ∑ x ∈ (Finset.univ.erase k).erase j,
          (if x = j then f j + f k * c else f x) • u x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxj : x ≠ j := Finset.ne_of_mem_erase hx
        have hxk : x ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        simp [Function.update_of_ne hxk, if_neg hxj]
      rw [hrest]; simp only [if_true, add_smul]
      abel
    rw [← this, hf]
  have hzero := hu _ hsum
  intro i
  by_cases hij : i = j
  · subst hij
    have hk0 : f k = 0 := by simpa [if_neg hkj] using hzero k
    have hj0 : f i + f k * c = 0 := by simpa using hzero i
    rw [hk0, zero_mul, add_zero] at hj0
    exact hj0
  · simpa [if_neg hij] using hzero i

private lemma gram_schmidt_step (Ω : V m [⋀^Fin 2]→L[ℝ] ℝ)
    (hJ : ∀ v w, Ω ![Complex.I • v, Complex.I • w] = Ω ![v, w])
    (hpos : ∀ v, v ≠ 0 → 0 < Ω ![v, Complex.I • v]) :
    ∀ r : ℕ, r ≤ m + 1 →
      ∃ u : Fin (m + 1) → V m,
        LinearIndependent ℂ u ∧
        topForm Ω (pairVec u) = topForm Ω (pairVec (fun k => Pi.single k (1 : ℂ))) ∧
        (∀ a b : Fin (m + 1), a.val < r → b.val < r → a ≠ b →
          Ω ![u a, u b] = 0 ∧ Ω ![u a, Complex.I • u b] = 0) := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨fun k => Pi.single k (1 : ℂ), linearIndependent_std, rfl, fun a _ ha => by omega⟩
  | succ r ih =>
    intro hr
    obtain ⟨u0, hli0, htop0, horth0⟩ := ih (by omega)
    set k : Fin (m + 1) := ⟨r, by omega⟩
    have inner : ∀ t : ℕ, t ≤ r →
        ∃ u : Fin (m + 1) → V m,
          LinearIndependent ℂ u ∧
          topForm Ω (pairVec u) = topForm Ω (pairVec u0) ∧
          (∀ i : Fin (m + 1), i ≠ k → u i = u0 i) ∧
          (∀ a : Fin (m + 1), a.val < t →
            Ω ![u k, u a] = 0 ∧ Ω ![u k, Complex.I • u a] = 0) := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨u0, hli0, rfl, fun _ _ => rfl, fun a ha => by omega⟩
      | succ t iht =>
        intro ht
        obtain ⟨u, hli, htop, hfix, horth⟩ := iht (by omega)
        set j : Fin (m + 1) := ⟨t, by omega⟩
        have hkj : k ≠ j := by intro h; have := congr_arg Fin.val h; dsimp [k, j] at this; omega
        have huj_ne : u j ≠ 0 := hli.ne_zero j
        have hdiag : 0 < Ω ![u j, Complex.I • u j] := hpos (u j) huj_ne
        set d : ℝ := Ω ![u j, Complex.I • u j]
        set α : ℝ := - Ω ![u k, Complex.I • u j] / d
        set β : ℝ := Ω ![u k, u j] / d
        set u' : Fin (m + 1) → V m :=
          Function.update u k (u k + α • u j + β • (Complex.I • u j))
        have hsmul_eq : u k + α • u j + β • (Complex.I • u j) =
            u k + ((α : ℂ) + (β : ℂ) * Complex.I) • u j := by
          ext s; simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]; ring
        refine ⟨u', ?_, ?_, ?_, ?_⟩
        · rw [show u' = Function.update u k (u k + ((α : ℂ) + (β : ℂ) * Complex.I) • u j) by
            simp [u', hsmul_eq]]
          exact linearIndependent_update_add_complex hli hkj _
        · rw [topForm_pairVec_shear Ω u hkj α β, htop]
        · intro i hi
          rw [show u' i = u i from Function.update_of_ne hi _ u, hfix i hi]
        · intro a ha
          have hak : a ≠ k := by intro h; have := congr_arg Fin.val h; dsimp [k] at this; omega
          have hua : u' a = u a := Function.update_of_ne hak _ u
          have huk : u' k = u k + α • u j + β • (Complex.I • u j) := Function.update_self k _ u
          rw [hua, huk]
          by_cases haj : a = j
          · subst haj
            have h1 : Ω ![u k + α • u j + β • (Complex.I • u j), u j] = 0 := by
              rw [omega_add_left, omega_add_left, omega_smul_left, omega_smul_left,
                  omega_self, omega_J_left Ω hJ]
              have hd : d ≠ 0 := hdiag.ne'
              change Ω ![u k, u j] + α * 0 + β * -d = 0
              dsimp only [β]
              field_simp [hd]
              ring
            have h2 : Ω ![u k + α • u j + β • (Complex.I • u j), Complex.I • u j] = 0 := by
              rw [omega_add_left, omega_add_left, omega_smul_left, omega_smul_left,
                  omega_self]
              have hd : d ≠ 0 := hdiag.ne'
              change Ω ![u k, Complex.I • u j] + α * d + β * 0 = 0
              dsimp only [α]
              field_simp [hd]
              ring
            exact ⟨h1, h2⟩
          · have ha_lt : a.val < t := by
              have : a.val ≠ t := fun h => haj (Fin.ext h)
              omega
            obtain ⟨hka1, hka2⟩ := horth a ha_lt
            have hjk : j ≠ k := hkj.symm
            have hja0 := horth0 j a (by dsimp [j]; omega) (by omega) (Ne.symm haj)
            rw [← hfix j hjk, ← hfix a hak] at hja0
            have h1 : Ω ![u k + α • u j + β • (Complex.I • u j), u a] = 0 := by
              rw [omega_add_left, omega_add_left, omega_smul_left, omega_smul_left,
                  omega_J_left Ω hJ, hka1, hja0.1, hja0.2]
              ring
            have h2 : Ω ![u k + α • u j + β • (Complex.I • u j), Complex.I • u a] = 0 := by
              rw [omega_add_left, omega_add_left, omega_smul_left, omega_smul_left,
                  hJ (u j) (u a), hka2, hja0.1, hja0.2]
              ring
            exact ⟨h1, h2⟩
    obtain ⟨u, hli, htop, hfix, horth⟩ := inner r le_rfl
    refine ⟨u, hli, htop.trans htop0, ?_⟩
    intro a b ha hb hab
    by_cases hak : a = k
    · subst hak
      have hblt : b.val < r := by
        have : b.val ≠ r := fun h => hab (Fin.ext h.symm)
        omega
      exact horth b hblt
    · by_cases hbk : b = k
      · subst hbk
        have halt : a.val < r := by
          have : a.val ≠ r := fun h => hab (Fin.ext h)
          omega
        obtain ⟨h1, h2⟩ := horth a halt
        constructor
        · rw [omega_swap, h1, neg_zero]
        · rw [omega_swap, omega_J_left Ω hJ, h2, neg_zero, neg_zero]
      · have halt : a.val < r := by
          have : a.val ≠ r := fun h => hak (Fin.ext h)
          omega
        have hblt : b.val < r := by
          have : b.val ≠ r := fun h => hbk (Fin.ext h)
          omega
        rw [hfix a hak, hfix b hbk]
        exact horth0 a b halt hblt hab

private def blockPerm (π : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin (2 * m + 2)) where
  toFun i := ⟨2 * (π ⟨i.val / 2, by omega⟩).val + i.val % 2, by omega⟩
  invFun i := ⟨2 * (π.symm ⟨i.val / 2, by omega⟩).val + i.val % 2, by omega⟩
  left_inv i := by
    ext; dsimp
    have h1 : (2 * (π ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2 = (π ⟨i.val / 2, by omega⟩).val := by omega
    have h2 : (2 * (π ⟨i.val / 2, by omega⟩).val + i.val % 2) % 2 = i.val % 2 := by omega
    have h3 : (⟨(2 * (π ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2, by omega⟩ : Fin (m + 1)) =
        π ⟨i.val / 2, by omega⟩ := Fin.ext h1
    rw [h3, Equiv.symm_apply_apply, h2]; dsimp; omega
  right_inv i := by
    ext; dsimp
    have h1 : (2 * (π.symm ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2 = (π.symm ⟨i.val / 2, by omega⟩).val := by omega
    have h2 : (2 * (π.symm ⟨i.val / 2, by omega⟩).val + i.val % 2) % 2 = i.val % 2 := by omega
    have h3 : (⟨(2 * (π.symm ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2, by omega⟩ : Fin (m + 1)) =
        π.symm ⟨i.val / 2, by omega⟩ := Fin.ext h1
    rw [h3, Equiv.apply_symm_apply, h2]; dsimp; omega

private def blockPermHom : Equiv.Perm (Fin (m + 1)) →* Equiv.Perm (Fin (2 * m + 2)) where
  toFun := blockPerm
  map_one' := by
    ext i
    change 2 * (i.val / 2) + i.val % 2 = i.val
    omega
  map_mul' π₁ π₂ := by
    ext i; dsimp [blockPerm]
    have h1 : (2 * (π₂ ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2 = (π₂ ⟨i.val / 2, by omega⟩).val := by omega
    have h2 : (2 * (π₂ ⟨i.val / 2, by omega⟩).val + i.val % 2) % 2 = i.val % 2 := by omega
    have h3 : (⟨(2 * (π₂ ⟨i.val / 2, by omega⟩).val + i.val % 2) / 2, by omega⟩ : Fin (m + 1)) =
        π₂ ⟨i.val / 2, by omega⟩ := Fin.ext h1
    rw [h3, h2]; rfl

private lemma swap_fin_val {N : ℕ} (a b i : Fin N) :
    (Equiv.swap a b i).val = if i.val = a.val then b.val else if i.val = b.val then a.val else i.val := by
  by_cases h1 : i = a
  · subst h1; simp
  · by_cases h2 : i = b
    · subst h2; simp [Fin.ext_iff] at h1 ⊢; simp [h1]
    · have h1v : i.val ≠ a.val := fun h => h1 (Fin.ext h)
      have h2v : i.val ≠ b.val := fun h => h2 (Fin.ext h)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, if_neg h1v, if_neg h2v]

private lemma sign_blockPerm (π : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm.sign (blockPerm π) = 1 := by
  change (Equiv.Perm.sign.comp blockPermHom) π = 1
  induction π using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
    rw [map_mul, ih, mul_one]
    change Equiv.Perm.sign (blockPerm (Equiv.swap x y)) = 1
    set x0 : Fin (2 * m + 2) := ⟨2 * x.val, by omega⟩
    set y0 : Fin (2 * m + 2) := ⟨2 * y.val, by omega⟩
    set x1 : Fin (2 * m + 2) := ⟨2 * x.val + 1, by omega⟩
    set y1 : Fin (2 * m + 2) := ⟨2 * y.val + 1, by omega⟩
    have hx0y0 : x0 ≠ y0 := by intro h; apply hxy; ext; have := congr_arg Fin.val h; dsimp [x0, y0] at this; omega
    have hx1y1 : x1 ≠ y1 := by intro h; apply hxy; ext; have := congr_arg Fin.val h; dsimp [x1, y1] at this; omega
    have heq : blockPerm (Equiv.swap x y) = Equiv.swap x0 y0 * Equiv.swap x1 y1 := by
      ext i
      change 2 * (Equiv.swap x y ⟨i.val / 2, by omega⟩).val + i.val % 2 =
        (Equiv.swap x0 y0 (Equiv.swap x1 y1 i)).val
      rw [swap_fin_val, swap_fin_val, swap_fin_val]
      dsimp [x0, y0, x1, y1]
      split_ifs <;> omega
    rw [heq, map_mul, Equiv.Perm.sign_swap hx0y0, Equiv.Perm.sign_swap hx1y1]
    decide

private def flipSwap (k : Fin (m + 1)) : Equiv.Perm (Fin (2 * m + 2)) :=
  Equiv.swap ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩

private lemma flipSwap_val (k : Fin (m + 1)) (i : Fin (2 * m + 2)) :
    (flipSwap k i).val =
      if i.val = 2 * k.val then 2 * k.val + 1
      else if i.val = 2 * k.val + 1 then 2 * k.val
      else i.val := by
  exact swap_fin_val _ _ i

private def flipPermAux (f : Fin (m + 1) → Bool) : ℕ → Equiv.Perm (Fin (2 * m + 2))
  | 0 => 1
  | n + 1 =>
      if h : n < m + 1 then
        (if f ⟨n, h⟩ then flipSwap ⟨n, h⟩ else 1) * flipPermAux f n
      else flipPermAux f n

private lemma flipPermAux_val (f : Fin (m + 1) → Bool) :
    ∀ (n : ℕ) (i : Fin (2 * m + 2)),
      (flipPermAux f n i).val =
        if i.val / 2 < n ∧ f ⟨i.val / 2, by omega⟩ then
          2 * (i.val / 2) + (1 - i.val % 2)
        else i.val := by
  intro n
  induction n with
  | zero => intro i; simp [flipPermAux]
  | succ n ih =>
    intro i
    dsimp [flipPermAux]
    by_cases hn : n < m + 1
    · rw [dif_pos hn, Equiv.Perm.mul_apply]
      set y := flipPermAux f n i
      have hy : y.val = if i.val / 2 < n ∧ f ⟨i.val / 2, by omega⟩ then
          2 * (i.val / 2) + (1 - i.val % 2) else i.val := ih i
      by_cases hfn : f ⟨n, hn⟩ = true
      · rw [if_pos hfn, flipSwap_val]
        by_cases hlt : i.val / 2 < n
        · have hy1 : y.val ≠ 2 * n := by split_ifs at hy <;> omega
          have hy2 : y.val ≠ 2 * n + 1 := by split_ifs at hy <;> omega
          rw [if_neg hy1, if_neg hy2, hy]
          have hlt' : i.val / 2 < n + 1 := by omega
          simp [hlt, hlt']
        · have hy_eq : y.val = i.val := by simp [hlt] at hy; exact hy
          rw [hy_eq]
          by_cases heq : i.val / 2 = n
          · have hfin : (⟨i.val / 2, by omega⟩ : Fin (m + 1)) = ⟨n, hn⟩ := Fin.ext heq
            have hcond : i.val / 2 < n + 1 ∧ f ⟨i.val / 2, by omega⟩ = true := ⟨by omega, by rw [hfin]; exact hfn⟩
            rw [if_pos hcond]
            dsimp only [Fin.val_mk]
            split_ifs <;> omega
          · have hnot : ¬ (i.val / 2 < n + 1) := by omega
            have h1 : i.val ≠ 2 * n := by omega
            have h2 : i.val ≠ 2 * n + 1 := by omega
            rw [if_neg h1, if_neg h2, if_neg (by simp [hnot])]
      · rw [if_neg hfn, Equiv.Perm.one_apply, hy]
        by_cases heq : i.val / 2 = n
        · have hfin : (⟨i.val / 2, by omega⟩ : Fin (m + 1)) = ⟨n, hn⟩ := Fin.ext heq
          have hfi : f ⟨i.val / 2, by omega⟩ ≠ true := by rw [hfin]; exact hfn
          simp [heq, hfn]
        · have hiff : i.val / 2 < n ↔ i.val / 2 < n + 1 := by omega
          simp [hiff]
    · rw [dif_neg hn, ih]
      have hiff : i.val / 2 < n ↔ i.val / 2 < n + 1 := by omega
      simp [hiff]

private lemma sign_flipPermAux (f : Fin (m + 1) → Bool) :
    ∀ n : ℕ, n ≤ m + 1 →
      (Equiv.Perm.sign (flipPermAux f n) : ℝ) =
        ∏ k ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun k => k.val < n),
          if f k then (-1 : ℝ) else 1 := by
  intro n
  induction n with
  | zero => intro _; simp [flipPermAux]
  | succ n ih =>
    intro hn
    have hlt : n < m + 1 := by omega
    dsimp [flipPermAux]
    rw [dif_pos hlt, map_mul, Units.val_mul, Int.cast_mul, ih (by omega)]
    have hfilt : (Finset.univ : Finset (Fin (m + 1))).filter (fun k => k.val < n + 1) =
        insert ⟨n, hlt⟩ ((Finset.univ : Finset (Fin (m + 1))).filter (fun k => k.val < n)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    have hnotmem : (⟨n, hlt⟩ : Fin (m + 1)) ∉
        (Finset.univ : Finset (Fin (m + 1))).filter (fun k => k.val < n) := by simp
    rw [hfilt, Finset.prod_insert hnotmem]
    congr 1
    by_cases hf : f ⟨n, hlt⟩ = true
    · simp [hf, flipSwap, Equiv.Perm.sign_swap (even_idx_ne_odd ⟨n, hlt⟩)]
    · simp [hf]

private def flipPerm (f : Fin (m + 1) → Bool) : Equiv.Perm (Fin (2 * m + 2)) :=
  flipPermAux f (m + 1)

private lemma flipPerm_val (f : Fin (m + 1) → Bool) (i : Fin (2 * m + 2)) :
    (flipPerm f i).val =
      if f ⟨i.val / 2, by omega⟩ then 2 * (i.val / 2) + (1 - i.val % 2) else i.val := by
  unfold flipPerm
  rw [flipPermAux_val]
  have h : i.val / 2 < m + 1 := by omega
  simp [h]

private lemma sign_flipPerm (f : Fin (m + 1) → Bool) :
    (Equiv.Perm.sign (flipPerm f) : ℝ) = ∏ k : Fin (m + 1), if f k then (-1 : ℝ) else 1 := by
  unfold flipPerm
  rw [sign_flipPermAux f (m + 1) le_rfl]
  have h : (Finset.univ : Finset (Fin (m + 1))).filter (fun k => k.val < m + 1) = Finset.univ := by
    ext k; simp; have := k.isLt; omega
  rw [h]

end TopPower

theorem OMA.solution : OMA.R_mo_372593_R1.H1 := by
  intro m Ω hJ hpos
  let b : Fin (2 * m + 2) → ComplexCoordinates (m + 1) :=
    fun i => if i.val % 2 = 0 then basisVector (.inl ⟨i.val / 2, by omega⟩)
             else basisVector (.inr ⟨i.val / 2, by omega⟩)
  change 0 < topForm Ω b
  have hb : b = pairVec (fun k => Pi.single k (1 : ℂ)) := by
    ext i t
    dsimp [b, pairVec]
    split_ifs
    · rfl
    · simp [basisVector, Pi.single_apply]
  rw [hb]
  obtain ⟨u, hli, htop, horth⟩ := gram_schmidt_step Ω hJ hpos (m + 1) le_rfl
  rw [← htop]
  unfold topForm
  apply Finset.sum_pos'
  · intro σ _
    by_cases hpair : ∀ k : Fin (m + 1),
        (σ ⟨2 * k.val, by omega⟩).val / 2 = (σ ⟨2 * k.val + 1, by omega⟩).val / 2
    · let πfun : Fin (m + 1) → Fin (m + 1) := fun k => ⟨(σ ⟨2 * k.val, by omega⟩).val / 2, by omega⟩
      have hπ_inj : Function.Injective πfun := by
        intro k₁ k₂ heq
        have hval : (σ ⟨2 * k₁.val, by omega⟩).val / 2 = (σ ⟨2 * k₂.val, by omega⟩).val / 2 :=
          congr_arg Fin.val heq
        have h1 := hpair k₁
        have h2 := hpair k₂
        set a := (σ ⟨2 * k₁.val, by omega⟩).val
        set b' := (σ ⟨2 * k₁.val + 1, by omega⟩).val
        set c := (σ ⟨2 * k₂.val, by omega⟩).val
        set d := (σ ⟨2 * k₂.val + 1, by omega⟩).val
        have hab : a ≠ b' := fun h => even_idx_ne_odd k₁ (σ.injective (Fin.ext h))
        have hcd : c ≠ d := fun h => even_idx_ne_odd k₂ (σ.injective (Fin.ext h))
        have hac_or_ad : a = c ∨ a = d := by omega
        rcases hac_or_ad with hac | had
        · have := σ.injective (Fin.ext hac)
          ext; have := congr_arg Fin.val this; dsimp at this; omega
        · have := σ.injective (Fin.ext had)
          have := congr_arg Fin.val this; dsimp at this; omega
      let π : Equiv.Perm (Fin (m + 1)) := Equiv.ofBijective πfun (Finite.injective_iff_bijective.mp hπ_inj)
      let f : Fin (m + 1) → Bool := fun k => decide ((σ ⟨2 * k.val, by omega⟩).val % 2 = 1)
      have hσ : σ = blockPerm π * flipPerm f := by
        ext i
        set k : Fin (m + 1) := ⟨i.val / 2, by omega⟩
        have hpk := hpair k
        have hne_val : (σ ⟨2 * k.val, by omega⟩).val ≠ (σ ⟨2 * k.val + 1, by omega⟩).val :=
          fun h => even_idx_ne_odd k (σ.injective (Fin.ext h))
        change (σ i).val = 2 * (π ⟨(flipPerm f i).val / 2, by omega⟩).val + (flipPerm f i).val % 2
        have hfv := flipPerm_val f i
        have hdiv : (flipPerm f i).val / 2 = k.val := by
          dsimp [k]; split_ifs at hfv <;> omega
        have hfin : (⟨(flipPerm f i).val / 2, by omega⟩ : Fin (m + 1)) = k := Fin.ext hdiv
        rw [hfin]
        have hπk : (π k).val = (σ ⟨2 * k.val, by omega⟩).val / 2 := rfl
        rw [hπk]
        have hfk : f ⟨i.val / 2, by omega⟩ = decide ((σ ⟨2 * k.val, by omega⟩).val % 2 = 1) := rfl
        rw [hfk] at hfv
        by_cases hip : i.val % 2 = 0
        · have hi : i = ⟨2 * k.val, by omega⟩ := by ext; dsimp [k]; omega
          have hsi : (σ i).val = (σ ⟨2 * k.val, by omega⟩).val := congr_arg (fun x => (σ x).val) hi
          rw [hsi]
          by_cases hmod : (σ ⟨2 * k.val, by omega⟩).val % 2 = 1
          · rw [if_pos (by simp [hmod])] at hfv; omega
          · rw [if_neg (by simp [hmod])] at hfv; omega
        · have hi : i = ⟨2 * k.val + 1, by omega⟩ := by ext; dsimp [k]; omega
          have hsi : (σ i).val = (σ ⟨2 * k.val + 1, by omega⟩).val := congr_arg (fun x => (σ x).val) hi
          rw [hsi]
          by_cases hmod : (σ ⟨2 * k.val, by omega⟩).val % 2 = 1
          · rw [if_pos (by simp [hmod])] at hfv; omega
          · rw [if_neg (by simp [hmod])] at hfv; omega
      have hsign : (Equiv.Perm.sign σ : ℝ) = ∏ k : Fin (m + 1), if f k then (-1 : ℝ) else 1 := by
        rw [hσ, map_mul, sign_blockPerm, one_mul, sign_flipPerm]
      rw [hsign, ← Finset.prod_mul_distrib]
      refine Finset.prod_nonneg fun k _ => ?_
      have hpk := hpair k
      have hne_val : (σ ⟨2 * k.val, by omega⟩).val ≠ (σ ⟨2 * k.val + 1, by omega⟩).val :=
        fun h => even_idx_ne_odd k (σ.injective (Fin.ext h))
      have hposk : 0 < Ω ![u (π k), Complex.I • u (π k)] := hpos _ (hli.ne_zero (π k))
      by_cases hmod : (σ ⟨2 * k.val, by omega⟩).val % 2 = 1
      · have h0 : σ ⟨2 * k.val, by omega⟩ = ⟨2 * (π k).val + 1, by omega⟩ := by
          ext; dsimp [π, πfun]; omega
        have h1 : σ ⟨2 * k.val + 1, by omega⟩ = ⟨2 * (π k).val, by omega⟩ := by
          ext; dsimp [π, πfun]; omega
        rw [h0, h1, pairVec_odd, pairVec_even, omega_swap]
        simp [f, hmod]; linarith
      · have h0 : σ ⟨2 * k.val, by omega⟩ = ⟨2 * (π k).val, by omega⟩ := by
          ext; dsimp [π, πfun]; omega
        have h1 : σ ⟨2 * k.val + 1, by omega⟩ = ⟨2 * (π k).val + 1, by omega⟩ := by
          ext; dsimp [π, πfun]; omega
        rw [h0, h1, pairVec_even, pairVec_odd]
        simp [f, hmod]; linarith
    · push Not at hpair
      obtain ⟨k, hk⟩ := hpair
      set a : Fin (m + 1) := ⟨(σ ⟨2 * k.val, by omega⟩).val / 2, by omega⟩
      set b' : Fin (m + 1) := ⟨(σ ⟨2 * k.val + 1, by omega⟩).val / 2, by omega⟩
      have hab : a ≠ b' := fun h => hk (congr_arg Fin.val h)
      obtain ⟨h1, h2⟩ := horth a b' a.isLt b'.isLt hab
      have hzero : Ω ![pairVec u (σ ⟨2 * k.val, by omega⟩),
          pairVec u (σ ⟨2 * k.val + 1, by omega⟩)] = 0 := by
        dsimp [pairVec]
        split_ifs
        · exact h1
        · exact h2
        · rw [omega_J_left Ω hJ, h2, neg_zero]
        · rw [hJ, h1]
      have hprod0 : ∏ j : Fin (m + 1),
          Ω ![pairVec u (σ ⟨2 * j.val, by omega⟩), pairVec u (σ ⟨2 * j.val + 1, by omega⟩)] = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) hzero
      rw [hprod0, mul_zero]
  · refine ⟨1, Finset.mem_univ 1, ?_⟩
    simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply,
      pairVec_even, pairVec_odd]
    exact Finset.prod_pos fun k _ => hpos (u k) (hli.ne_zero k)
