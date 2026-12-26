import OMAStatements.S_mo_79195
import Mathlib

open OMA.S_mo_79195

private lemma choose_gt_mul_succ : ∀ n d : ℕ, 2 ≤ n → 2 ≤ d → d * n + 1 < (n + d).choose d := by
  intro n d hn hd
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hn hd
  induction a generalizing b with
  | zero =>
    simp only [add_zero]
    induction b with
    | zero => decide
    | succ b ih =>
      have hpas : (2 + (2 + (b + 1))).choose (2 + (b + 1)) =
          (2 + (2 + b)).choose (2 + b) + (2 + (2 + b)).choose (2 + (b + 1)) := by
        have h1 : 2 + (2 + (b + 1)) = (2 + (2 + b)) + 1 := by omega
        have h2 : 2 + (b + 1) = (2 + b) + 1 := by omega
        rw [h1, h2, Nat.choose_succ_succ]
      have hlin : (2 + (2 + b)).choose (2 + (b + 1)) = 2 + (2 + b) := by
        rw [show 2 + (b + 1) = (2 + (2 + b)) - 1 by omega,
          ← Nat.choose_symm (by omega : 2 + (2 + b) - 1 ≤ 2 + (2 + b))]
        have : 2 + (2 + b) - (2 + (2 + b) - 1) = 1 := by omega
        rw [this, Nat.choose_one_right]
      omega
  | succ a ih =>
    have hpas : (2 + (a + 1) + (2 + b)).choose (2 + b) =
        (2 + a + (2 + b)).choose (1 + b) + (2 + a + (2 + b)).choose (2 + b) := by
      have h1 : 2 + (a + 1) + (2 + b) = (2 + a + (2 + b)) + 1 := by omega
      have h2 : 2 + b = (1 + b) + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ]
    have hge : 2 + b ≤ (2 + a + (2 + b)).choose (1 + b) := by
      have hle : (2 + (2 + b)).choose (1 + b) ≤ (2 + a + (2 + b)).choose (1 + b) :=
        Nat.choose_le_choose (1 + b) (by omega)
      have hstep : ∀ k : ℕ, 2 + k ≤ (4 + k).choose (1 + k) := by
        intro k; induction k with
        | zero => decide
        | succ k ihk =>
          have : (4 + (k + 1)).choose (1 + (k + 1)) =
              (4 + k).choose (1 + k) + (4 + k).choose (2 + k) := by
            rw [show 4 + (k + 1) = (4 + k) + 1 by omega,
              show 1 + (k + 1) = (1 + k) + 1 by omega, Nat.choose_succ_succ,
              show (1 + k).succ = 2 + k by omega]
          have hp : 1 ≤ (4 + k).choose (2 + k) := Nat.choose_pos (by omega)
          omega
      have h := hstep b
      rw [show 4 + b = 2 + (2 + b) by omega] at h
      omega
    have hih := ih b
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_79195.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ V _ _ c s
    constructor
    · intro hne hs; apply hne; rw [hs, smul_zero]
    · intro hne hcs
      apply hne
      have := congrArg (fun v : V => c⁻¹ • v) hcs
      simpa [smul_smul] using this
  · intro k _ V _ _ hdim
    haveI : FiniteDimensional k V := Module.finite_of_finrank_pos (by omega)
    refine ⟨fun x y => ?_⟩
    let span_x : Submodule k V := Submodule.span k {x.rep}
    have htop : span_x = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton x.rep_nonzero).trans hdim.symm)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by rw [htop]; trivial : y.rep ∈ span_x)
    have hcne : c ≠ 0 := fun h0 => y.rep_nonzero (by rw [← hc, h0, zero_smul])
    rw [← x.mk_rep, ← y.mk_rep, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 c⁻¹ (inv_ne_zero hcne), by
      have h := congrArg (fun v : V => c⁻¹ • v) hc
      simpa [smul_smul, inv_mul_cancel₀ hcne] using h.symm⟩
  · intro C CH _ _ cl
    exact ⟨fun _ => rfl, rfl, fun _ _ _ _ h1 h2 => by
      change cl (_ + _) = cl (_ + _)
      rw [map_add, map_add, h1, h2]⟩
  · intro d
    unfold linSysDim
    have : (1 + d).choose d = d + 1 := by
      rw [← Nat.choose_symm (by omega : d ≤ 1 + d), show 1 + d - d = 1 by omega, Nat.choose_one_right]
      omega
    omega
  · intro n
    unfold linSysDim
    rw [Nat.choose_one_right]
    omega
  · intro n d hn hd
    have h := choose_gt_mul_succ n d hn hd
    exact ⟨h, by unfold linSysDim; omega⟩
  · decide
