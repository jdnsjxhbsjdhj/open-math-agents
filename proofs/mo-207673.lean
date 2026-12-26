import OMAStatements.S_mo_207673
import Mathlib

open OMA.S_mo_207673

namespace OMA_Helpers

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℤ

lemma toR2_mul (a b : SL2) : toR2 (a * b) = toR2 a * toR2 b := by
  ext i j
  simp [toR2, Matrix.mul_apply]

lemma embed_mul (a b : Matrix (Fin 2) (Fin 2) ℝ) : embed (a * b) = embed a * embed b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embed, Matrix.mul_apply, Fin.sum_univ_succ]

lemma det2 (γ : SL2) : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
  have h := γ.2
  rwa [Matrix.det_fin_two] at h

lemma exists_rep (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    ∃ γ : SL2, γ ∈ CongruenceSubgroup.Gamma0 N ∧ dmod N γ = u := by
  obtain ⟨a, b, h⟩ := Nat.isCoprime_iff_coprime.mpr (ZMod.val_coe_unit_coprime u)
  have hdet : (!![a, -b; (N : ℤ), ((u : ZMod N).val : ℤ)]).det = 1 := by
    rw [Matrix.det_fin_two_of]; linarith
  obtain ⟨γ, hγ⟩ : ∃ γ : SL2, γ.1 = !![a, -b; (N : ℤ), ((u : ZMod N).val : ℤ)] :=
    ⟨⟨_, hdet⟩, rfl⟩
  refine ⟨γ, ?_, ?_⟩
  · rw [CongruenceSubgroup.Gamma0_mem, hγ]; simp
  · unfold dmod
    rw [hγ]; simp

lemma embed_lift (γ : SL2) : ∃ δ : Matrix.SpecialLinearGroup (Fin 3) ℤ,
    toR3 δ = embed (toR2 γ) := by
  refine ⟨⟨!![γ.1 0 0, γ.1 0 1, 0; γ.1 1 0, γ.1 1 1, 0; 0, 0, 1], ?_⟩, ?_⟩
  · have h := det2 γ
    simp [Matrix.det_fin_three]
    linarith
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [toR3, toR2, embed]

lemma eta_lift (N : ℕ) [NeZero N] (γ : SL2) (hγ : γ ∈ CongruenceSubgroup.Gamma1 N) :
    ∃ δ : Matrix.SpecialLinearGroup (Fin 3) ℤ,
      toR3 δ * eta N = eta N * embed (toR2 γ) := by
  rw [CongruenceSubgroup.Gamma1_mem] at hγ
  obtain ⟨-, h1, h0⟩ := hγ
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp h0
  have h1' : ((γ.1 1 1 - 1 : ℤ) : ZMod N) = 0 := by
    push_cast
    exact sub_eq_zero.mpr h1
  obtain ⟨d, hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp h1'
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hc' : ((γ.1 1 0 : ℤ) : ℝ) = N * c := by exact_mod_cast hc
  have hd' : ((γ.1 1 1 : ℤ) : ℝ) = N * d + 1 := by
    have : γ.1 1 1 = N * d + 1 := by linarith
    exact_mod_cast this
  refine ⟨⟨!![γ.1 0 0, γ.1 0 1, 0; γ.1 1 0, γ.1 1 1, 0; c, d, 1], ?_⟩, ?_⟩
  · have h := det2 γ
    simp [Matrix.det_fin_three]
    linarith
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toR3, toR2, embed, eta, Matrix.mul_apply, Fin.sum_univ_succ, hc', hd'] <;>
      field_simp

lemma dmod_mul (N : ℕ) (a b : SL2) (ha : a ∈ CongruenceSubgroup.Gamma0 N) :
    dmod N (a * b) = dmod N a * dmod N b := by
  rw [CongruenceSubgroup.Gamma0_mem] at ha
  simp [dmod, Matrix.mul_apply, Fin.sum_univ_two, ha]

lemma mem_one (N : ℕ) (a : SL2) (ha : a ∈ CongruenceSubgroup.Gamma0 N) (h : dmod N a = 1) :
    a ∈ CongruenceSubgroup.Gamma1 N := by
  rw [CongruenceSubgroup.Gamma0_mem] at ha
  rw [CongruenceSubgroup.Gamma1_mem]
  have hd := congrArg (Int.cast : ℤ → ZMod N) (det2 a)
  have h' : ((a.1 1 1 : ℤ) : ZMod N) = 1 := h
  push_cast at hd
  rw [h', ha] at hd
  exact ⟨by simpa using hd, h', ha⟩

lemma dmod_one (N : ℕ) : dmod N 1 = 1 := by simp [dmod]

lemma gamma1_le (N : ℕ) (a : SL2) (ha : a ∈ CongruenceSubgroup.Gamma1 N) :
    a ∈ CongruenceSubgroup.Gamma0 N ∧ dmod N a = 1 := by
  rw [CongruenceSubgroup.Gamma1_mem] at ha
  exact ⟨CongruenceSubgroup.Gamma0_mem.mpr ha.2.2, ha.2.1⟩

lemma dmod_unit (N : ℕ) (a : SL2) (ha : a ∈ CongruenceSubgroup.Gamma0 N) :
    ∃ v : (ZMod N)ˣ, (v : ZMod N) = dmod N a := by
  have h : dmod N a * dmod N a⁻¹ = 1 := by
    rw [← dmod_mul N a _ ha, mul_inv_cancel, dmod_one]
  exact ⟨Units.mkOfMulEqOne _ _ h, rfl⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_207673.main := by
  intro N _ χ
  refine ⟨exists_rep N, ?_⟩
  intro F g hF hg
  have A : ∀ (γ : SL2) m, F (embed (toR2 γ * m)) = F (embed m) := by
    intro γ m
    obtain ⟨δ, hδ⟩ := embed_lift γ
    rw [embed_mul, ← hδ, hF]
  have B : ∀ γ ∈ CongruenceSubgroup.Gamma1 N, ∀ m, g (toR2 γ * m) = g m := by
    intro γ hγ m
    obtain ⟨h0, h1⟩ := gamma1_le N γ hγ
    rw [hg γ h0, h1, map_one, one_mul]
  have C : ∀ γ ∈ CongruenceSubgroup.Gamma1 N, ∀ m,
      F (eta N * embed (toR2 γ * m)) = F (eta N * embed m) := by
    intro γ hγ m
    obtain ⟨δ, hδ⟩ := eta_lift N γ hγ
    rw [embed_mul, ← Matrix.mul_assoc, ← hδ, Matrix.mul_assoc, hF]
  have D : χ ≠ 1 → ∃ γ ∈ CongruenceSubgroup.Gamma0 N, χ (dmod N γ) ≠ 1 := by
    intro h
    obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp h
    obtain ⟨γ, h0, h1⟩ := exists_rep N u
    exact ⟨γ, h0, by rwa [h1]⟩
  have key : ∀ c z : ℂ, c ≠ 1 → c * z = z → z = 0 := by
    intro c z hc h
    have : (c - 1) * z = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc)
  refine ⟨A, B, ?_, ?_, C, ?_⟩
  · intro h m hm
    obtain ⟨γ, h0, h1⟩ := D h
    have := hm γ h0
    rw [A, hg γ h0] at this
    exact key _ _ h1 (by linear_combination this)
  · intro h I hI
    obtain ⟨γ, h0, h1⟩ := D h
    have := hI (fun m => F (embed m) * g m)
      (fun δ hδ m => by simp only [A, B δ hδ]) γ h0
    have e : (fun m => F (embed (toR2 γ * m)) * g (toR2 γ * m)) =
        χ (dmod N γ) • (fun m => F (embed m) * g m) := by
      funext m
      simp only [A, hg γ h0, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, map_smul, smul_eq_mul] at this
    exact key _ _ h1 this
  · intro rep hrep γ h0 m
    obtain ⟨v, hv⟩ := dmod_unit N γ h0
    have step : ∀ u : (ZMod N)ˣ, F (eta N * embed (toR2 (rep u) * (toR2 γ * m))) =
        F (eta N * embed (toR2 (rep (u * v)) * m)) := by
      intro u
      have hinv := inv_mem (hrep (u * v)).1
      have hmul := mul_mem (hrep u).1 h0
      have h1 : rep u * γ * (rep (u * v))⁻¹ ∈ CongruenceSubgroup.Gamma1 N := by
        apply mem_one N _ (mul_mem hmul hinv)
        have e : dmod N (rep (u * v)) * dmod N (rep (u * v))⁻¹ = 1 := by
          rw [← dmod_mul N _ _ (hrep (u * v)).1, mul_inv_cancel, dmod_one]
        rw [dmod_mul N _ _ hmul, dmod_mul N _ _ (hrep u).1, (hrep u).2, ← hv,
          ← Units.val_mul, ← (hrep (u * v)).2, e]
      rw [← C _ h1 (toR2 (rep (u * v)) * m), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← toR2_mul, ← toR2_mul, inv_mul_cancel_right]
    have T : χ (v : ZMod N) * twisted N χ F rep (toR2 γ * m) = twisted N χ F rep m := by
      unfold twisted
      rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulRight v)
        (fun u : (ZMod N)ˣ => χ (u : ZMod N) * F (eta N * embed (toR2 (rep u) * m)))]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [step u]
      simp only [Equiv.coe_mulRight, Units.val_mul, map_mul]
      ring
    rw [hg γ h0, ← hv, ← T]
    ring
