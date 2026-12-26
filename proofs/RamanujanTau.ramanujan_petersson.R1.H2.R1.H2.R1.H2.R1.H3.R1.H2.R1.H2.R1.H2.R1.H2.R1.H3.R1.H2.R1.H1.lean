import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

-- Credit: @bigdegenenergy

namespace OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

private lemma natCast_ne_zero_of_lt {p n : ℕ} [Fact p.Prime] (hn0 : 0 < n) (hnp : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h
  have hle : p ≤ n := Nat.le_of_dvd hn0 hdvd
  omega

private lemma singular_param_bijective {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    let S : Finset (ZMod p × ZMod p) :=
      Finset.univ.filter (fun ab => (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 : ZMod p) = 0)
    let φ : ZMod p → ZMod p × ZMod p := fun c => (-3 * c ^ 2, 2 * c ^ 3)
    Function.Injective φ ∧ S = Finset.univ.image φ := by
  intro S φ
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (p := p) (n := 2) (by omega) (by omega)
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (p := p) (n := 3) (by omega) (by omega)
  have h27_ne : (27 : ZMod p) ≠ 0 := by
    have h27 : (27 : ZMod p) = (3 : ZMod p) ^ 3 := by norm_num
    rw [h27]
    exact pow_ne_zero 3 h3_ne
  constructor
  · intro c₁ c₂ heq
    have h1 : -3 * c₁ ^ 2 = -3 * c₂ ^ 2 := congrArg Prod.fst heq
    have h2 : 2 * c₁ ^ 3 = 2 * c₂ ^ 3 := congrArg Prod.snd heq
    have hsq : c₁ ^ 2 = c₂ ^ 2 := mul_left_cancel₀ (neg_ne_zero.mpr h3_ne) h1
    have hcu : c₁ ^ 3 = c₂ ^ 3 := mul_left_cancel₀ h2_ne h2
    by_cases hc₁ : c₁ = 0
    · subst hc₁
      have : c₂ ^ 2 = 0 := by simpa using hsq.symm
      exact (sq_eq_zero_iff.mp this).symm
    · have hc₁sq : c₁ ^ 2 ≠ 0 := pow_ne_zero 2 hc₁
      have hmul : c₁ * c₁ ^ 2 = c₂ * c₁ ^ 2 := by
        calc c₁ * c₁ ^ 2 = c₁ ^ 3 := by ring
          _ = c₂ ^ 3 := hcu
          _ = c₂ * c₂ ^ 2 := by ring
          _ = c₂ * c₁ ^ 2 := by rw [hsq]
      exact mul_right_cancel₀ hc₁sq hmul
  · ext ⟨a, b⟩
    simp only [S, φ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hdisc
      by_cases ha : a = 0
      · subst ha
        have hb2 : b ^ 2 = 0 := by
          have : (27 : ZMod p) * b ^ 2 = 0 := by simpa using hdisc
          exact (mul_eq_zero.mp this).resolve_left h27_ne
        have hb : b = 0 := sq_eq_zero_iff.mp hb2
        subst hb
        exact ⟨0, by simp⟩
      · have h2a : (2 : ZMod p) * a ≠ 0 := mul_ne_zero h2_ne ha
        refine ⟨-3 * b * (2 * a)⁻¹, Prod.ext ?_ ?_⟩
        · have h2a2 : ((2 : ZMod p) * a) ^ 2 ≠ 0 := pow_ne_zero 2 h2a
          apply mul_right_cancel₀ h2a2
          have hinv : (-3 * b * (2 * a)⁻¹) ^ 2 * (2 * a) ^ 2 = (-3 * b) ^ 2 := by
            rw [← mul_pow, mul_assoc, inv_mul_cancel₀ h2a, mul_one]
          calc -3 * (-3 * b * (2 * a)⁻¹) ^ 2 * (2 * a) ^ 2
              = -3 * ((-3 * b * (2 * a)⁻¹) ^ 2 * (2 * a) ^ 2) := by ring
            _ = -3 * (-3 * b) ^ 2 := by rw [hinv]
            _ = a * (2 * a) ^ 2 - (4 * a ^ 3 + 27 * b ^ 2) := by ring
            _ = a * (2 * a) ^ 2 := by rw [hdisc, sub_zero]
        · have h2a3 : ((2 : ZMod p) * a) ^ 3 ≠ 0 := pow_ne_zero 3 h2a
          apply mul_right_cancel₀ h2a3
          have hinv : (-3 * b * (2 * a)⁻¹) ^ 3 * (2 * a) ^ 3 = (-3 * b) ^ 3 := by
            rw [← mul_pow, mul_assoc, inv_mul_cancel₀ h2a, mul_one]
          calc 2 * (-3 * b * (2 * a)⁻¹) ^ 3 * (2 * a) ^ 3
              = 2 * ((-3 * b * (2 * a)⁻¹) ^ 3 * (2 * a) ^ 3) := by ring
            _ = 2 * (-3 * b) ^ 3 := by rw [hinv]
            _ = b * (2 * a) ^ 3 - 2 * b * (4 * a ^ 3 + 27 * b ^ 2) := by ring
            _ = b * (2 * a) ^ 3 := by rw [hdisc, mul_zero, sub_zero]
    · rintro ⟨c, hce⟩
      have ha : -3 * c ^ 2 = a := congrArg Prod.fst hce
      have hb : 2 * c ^ 3 = b := congrArg Prod.snd hce
      rw [← ha, ← hb]
      ring

private lemma trace_cusp_eq_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + 0 * x + 0) = 0 := by
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hpt : ∀ x : ZMod p,
      quadraticChar (ZMod p) (x ^ 3 + 0 * x + 0) = quadraticChar (ZMod p) x := by
    intro x
    have hx3 : x ^ 3 + 0 * x + 0 = x ^ 2 * x := by ring
    rw [hx3, map_mul]
    by_cases hx : x = 0
    · simp [hx]
    · rw [quadraticChar_sq_one' hx, one_mul]
  simp_rw [hpt]
  exact quadraticChar_sum_zero hrc

private lemma trace_node_sq_eq_one {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {c : ZMod p} (hc : c ≠ 0) :
    (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (-3 * c ^ 2) * x + 2 * c ^ 3)) ^ 2 = 1 := by
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (p := p) (n := 3) (by omega) (by omega)
  have hsum_shift : ∑ x : ZMod p, quadraticChar (ZMod p) (x + 2 * c) = 0 := by
    rw [Fintype.sum_equiv (Equiv.addRight (2 * c))
      (fun x => quadraticChar (ZMod p) (x + 2 * c))
      (fun y => quadraticChar (ZMod p) y) (fun _ => rfl)]
    exact quadraticChar_sum_zero hrc
  have hpt : ∀ x : ZMod p,
      quadraticChar (ZMod p) (x ^ 3 + (-3 * c ^ 2) * x + 2 * c ^ 3) =
        if x = c then 0 else quadraticChar (ZMod p) (x + 2 * c) := by
    intro x
    have hfac : x ^ 3 + (-3 * c ^ 2) * x + 2 * c ^ 3 = (x - c) ^ 2 * (x + 2 * c) := by ring
    rw [hfac, map_mul]
    by_cases hxc : x = c
    · simp [hxc]
    · rw [if_neg hxc, quadraticChar_sq_one' (sub_ne_zero.mpr hxc), one_mul]
  have heval :
      ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (-3 * c ^ 2) * x + 2 * c ^ 3) =
        -quadraticChar (ZMod p) (3 * c) := by
    simp_rw [hpt]
    have hsplit :
        (∑ x : ZMod p, if x = c then (0 : ℤ) else quadraticChar (ZMod p) (x + 2 * c)) +
          quadraticChar (ZMod p) (c + 2 * c) =
        ∑ x : ZMod p, quadraticChar (ZMod p) (x + 2 * c) := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun x : ZMod p => if x = c then (0 : ℤ) else quadraticChar (ZMod p) (x + 2 * c))
        (Finset.mem_univ c)
      have h2 := Finset.add_sum_erase Finset.univ
        (fun x : ZMod p => quadraticChar (ZMod p) (x + 2 * c))
        (Finset.mem_univ c)
      have herase :
          ∑ x ∈ Finset.univ.erase c,
              (if x = c then (0 : ℤ) else quadraticChar (ZMod p) (x + 2 * c)) =
          ∑ x ∈ Finset.univ.erase c, quadraticChar (ZMod p) (x + 2 * c) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [if_neg (Finset.ne_of_mem_erase hx)]
      simp only [if_true, zero_add] at h1
      rw [← h1, herase]
      linarith
    have hc3 : c + 2 * c = 3 * c := by ring
    rw [hc3, hsum_shift] at hsplit
    linarith
  rw [heval, neg_sq]
  exact quadraticChar_sq_one (mul_ne_zero h3_ne hc)

end OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro p _ hp5
  dsimp only
  let t : ZMod p → ZMod p → ℤ := fun a b =>
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b)
  let P10 : ℤ → ℤ := fun u =>
    u ^ 10 - 9 * (p : ℤ) * u ^ 8 + 28 * (p : ℤ) ^ 2 * u ^ 6 -
    35 * (p : ℤ) ^ 3 * u ^ 4 + 15 * (p : ℤ) ^ 4 * u ^ 2 - (p : ℤ) ^ 5
  let S : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun ab => (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 : ZMod p) = 0)
  let φ : ZMod p → ZMod p × ZMod p := fun c => (-3 * c ^ 2, 2 * c ^ 3)
  obtain ⟨hφ_inj, hS_eq⟩ :=
    OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.singular_param_bijective
      (p := p) hp5
  have hsum_eq :
      (∑ a : ZMod p, ∑ b : ZMod p,
          if (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) = 0 then P10 (t a b) else 0) =
      ∑ c : ZMod p, P10 (t (-3 * c ^ 2) (2 * c ^ 3)) := by
    let F : ZMod p × ZMod p → ℤ := fun ab => P10 (t ab.1 ab.2)
    change (∑ a : ZMod p, ∑ b : ZMod p,
        if (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) = 0 then F (a, b) else 0) =
      ∑ c : ZMod p, F (φ c)
    calc (∑ a : ZMod p, ∑ b : ZMod p,
            if (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) = 0 then F (a, b) else 0)
        = ∑ ab : ZMod p × ZMod p,
            if (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 : ZMod p) = 0 then F ab else 0 :=
          (Fintype.sum_prod_type (fun ab : ZMod p × ZMod p =>
            if (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 : ZMod p) = 0 then F ab else 0)).symm
      _ = ∑ ab ∈ S, F ab := by
          rw [← Finset.sum_filter]
      _ = ∑ ab ∈ Finset.univ.image φ, F ab := by
          dsimp only [S, φ]
          rw [hS_eq]
      _ = ∑ c : ZMod p, F (φ c) := by
          rw [Finset.sum_image (fun a _ b _ h => hφ_inj h)]
  rw [hsum_eq]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
  have hzero : P10 (t (-3 * (0 : ZMod p) ^ 2) (2 * (0 : ZMod p) ^ 3)) = -((p : ℤ) ^ 5) := by
    have ht0 : t (-3 * (0 : ZMod p) ^ 2) (2 * (0 : ZMod p) ^ 3) = 0 := by
      dsimp [t]
      simpa using
        OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.trace_cusp_eq_zero
          (p := p) hp5
    rw [ht0]
    dsimp [P10]
    ring
  have hnonzero : ∀ c ∈ Finset.univ.erase (0 : ZMod p),
      P10 (t (-3 * c ^ 2) (2 * c ^ 3)) =
        1 - 9 * (p : ℤ) + 28 * (p : ℤ) ^ 2 - 35 * (p : ℤ) ^ 3 +
          15 * (p : ℤ) ^ 4 - (p : ℤ) ^ 5 := by
    intro c hc
    have hc0 : c ≠ 0 := Finset.ne_of_mem_erase hc
    have hsq : (t (-3 * c ^ 2) (2 * c ^ 3)) ^ 2 = 1 :=
      OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.trace_node_sq_eq_one
        (p := p) hp5 hc0
    set u : ℤ := t (-3 * c ^ 2) (2 * c ^ 3)
    have h10 : u ^ 10 = (u ^ 2) ^ 5 := by ring
    have h8 : u ^ 8 = (u ^ 2) ^ 4 := by ring
    have h6 : u ^ 6 = (u ^ 2) ^ 3 := by ring
    have h4 : u ^ 4 = (u ^ 2) ^ 2 := by ring
    dsimp [P10]
    rw [h10, h8, h6, h4, hsq]
    ring
  rw [hzero, Finset.sum_congr rfl hnonzero, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : ZMod p)).card : ℤ) = (p : ℤ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    have hp1 : 1 ≤ p := by omega
    rw [Nat.cast_sub hp1, Nat.cast_one]
  rw [hcard]
