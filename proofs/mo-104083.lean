import OMAStatements.S_mo_104083
import Mathlib

open OMA.S_mo_104083

theorem OMA.solution : type_of% @OMA.S_mo_104083.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ n A _ _ _ mul hndL hndR
    have hdim : ∀ i : Fin (2 * n + 1),
        Module.finrank k (A i) = Module.finrank k (A ⟨2 * n - i.1, by omega⟩) := by
      intro i
      let j : Fin (2 * n + 1) := ⟨2 * n - i.1, by omega⟩
      have hij : i.1 + j.1 = 2 * n := by dsimp [j]; omega
      let L : A i →ₗ[k] Module.Dual k (A j) := mul i j hij
      let R : A j →ₗ[k] Module.Dual k (A i) := (mul i j hij).flip
      have hLinj : Function.Injective L := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro x hx
        rw [LinearMap.mem_ker] at hx
        exact hndL i j hij x (fun y => LinearMap.congr_fun hx y)
      have hRinj : Function.Injective R := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro y hy
        rw [LinearMap.mem_ker] at hy
        exact hndR i j hij y (fun x => LinearMap.congr_fun hy x)
      have h1 : Module.finrank k (A i) ≤ Module.finrank k (A j) := by
        have := LinearMap.finrank_le_finrank_of_injective hLinj
        rwa [Subspace.dual_finrank_eq] at this
      have h2 : Module.finrank k (A j) ≤ Module.finrank k (A i) := by
        have := LinearMap.finrank_le_finrank_of_injective hRinj
        rwa [Subspace.dual_finrank_eq] at this
      exact le_antisymm h1 h2
    refine ⟨hdim, ?_⟩
    intro h0
    have h := hdim ⟨2 * n, by omega⟩
    have heq : (⟨2 * n - 2 * n, by omega⟩ : Fin (2 * n + 1)) = ⟨0, by omega⟩ := by
      apply Fin.ext; simp
    rw [heq, h0] at h
    exact h
  · intro G _ _ φ
    ext g
    have hpow : φ (g ^ Fintype.card G) = 1 := by
      rw [pow_card_eq_one, map_one]
    rw [map_pow] at hpow
    have hadd : (Fintype.card G : ℕ) • Multiplicative.toAdd (φ g) = 0 := by
      simpa using congrArg Multiplicative.toAdd hpow
    rw [nsmul_eq_mul] at hadd
    have hcard_ne : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h0 : Multiplicative.toAdd (φ g) = 0 := (mul_eq_zero.mp hadd).resolve_left hcard_ne
    exact Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)
  · intro p hp
    have hprime : p.Prime := hp.out
    have hq_triv : ∀ φ : Multiplicative (ZMod p) →* Multiplicative ℚ, φ = 1 := by
      intro φ; apply MonoidHom.ext; intro g
      have hpow : φ (g ^ p) = 1 := by
        have hg1 : g ^ p = 1 := by
          apply Multiplicative.toAdd.injective
          change p • Multiplicative.toAdd g = 0
          rw [nsmul_eq_mul]
          simp [ZMod.natCast_self]
        rw [hg1, map_one]
      rw [map_pow] at hpow
      have hadd : (p : ℚ) * Multiplicative.toAdd (φ g) = 0 := by
        simpa [nsmul_eq_mul] using congrArg Multiplicative.toAdd hpow
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
      exact Multiplicative.toAdd.injective (by simpa using (mul_eq_zero.mp hadd).resolve_left hp_ne)
    have hfp_ne : ∃ ψ : Multiplicative (ZMod p) →* Multiplicative (ZMod p),
        ψ = MonoidHom.id _ ∧ ψ ≠ 1 := by
      refine ⟨MonoidHom.id _, rfl, ?_⟩
      intro h
      have h1 := congrArg Multiplicative.toAdd (congrArg (fun f : Multiplicative (ZMod p) →* Multiplicative (ZMod p) => f (Multiplicative.ofAdd 1)) h)
      simp at h1
    have hpoly : (Polynomial.X - 1 : Polynomial (ZMod p)) * normPoly p = Polynomial.X ^ p - 1 := by
      unfold normPoly
      exact geom_sum_mul (Polynomial.X : Polynomial (ZMod p)) p |>.symm |> fun h => by
        rw [mul_comm]; exact h.symm
    have haug1 : augEval p (Polynomial.X - 1) = 0 := by
      simp [augEval]
    have haugN : augEval p (normPoly p) = 0 := by
      unfold augEval normPoly
      simp
    have haug_all : ∀ m : ℕ, augEval p (if Even m then Polynomial.X - 1 else normPoly p) = 0 := by
      intro m; split_ifs <;> [exact haug1; exact haugN]
    have hbij : Function.Bijective (scaleHom p) := by
      refine ⟨?_, ?_⟩
      · intro c1 c2 hc
        have := congrArg Multiplicative.toAdd
          (congrArg (fun f : Multiplicative (ZMod p) →* Multiplicative (ZMod p) =>
            f (Multiplicative.ofAdd 1)) hc)
        simpa [scaleHom] using this
      · intro ψ
        let c : ZMod p := Multiplicative.toAdd (ψ (Multiplicative.ofAdd 1))
        refine ⟨c, ?_⟩
        apply MonoidHom.ext; intro x
        apply Multiplicative.toAdd.injective
        change c * Multiplicative.toAdd x = Multiplicative.toAdd (ψ x)
        have hnat : ∀ n : ℕ,
            Multiplicative.toAdd (ψ (Multiplicative.ofAdd (n : ZMod p))) = (n : ZMod p) * c := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
            have hadd : Multiplicative.ofAdd ((n + 1 : ℕ) : ZMod p) =
                Multiplicative.ofAdd (n : ZMod p) * Multiplicative.ofAdd (1 : ZMod p) := by
              apply Multiplicative.toAdd.injective; push_cast; rfl
            rw [hadd, map_mul, toAdd_mul, ih]
            change (n : ZMod p) * c + c = ((n + 1 : ℕ) : ZMod p) * c
            push_cast; ring
        have hx : Multiplicative.toAdd x = ((Multiplicative.toAdd x).val : ZMod p) := by
          exact (ZMod.natCast_zmod_val _).symm
        have hof : x = Multiplicative.ofAdd ((Multiplicative.toAdd x).val : ZMod p) := by
          apply Multiplicative.toAdd.injective; exact hx
        rw [hof, hnat]
        simp [mul_comm]
    exact ⟨hq_triv, hfp_ne, hpoly, haug1, haugN, haug_all, hbij⟩
