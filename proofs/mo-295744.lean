import OMAStatements.S_mo_295744
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_295744 ComplexConjugate

noncomputable abbrev e (x : ZMod 9) : ℂ := ZMod.stdAddChar x

def W (a b c : ZMod 3) : ZMod 9 := ((a.val * (b.val + c.val - (b + c).val) : ℤ) : ZMod 9)

lemma omega_eq (a b c : ZMod 3) : omega a b c = e (W a b c) := rfl
lemma e_add (x y : ZMod 9) : e (x + y) = e x * e y := AddChar.map_add_eq_mul _ _ _
lemma e_zero : e 0 = 1 := AddChar.map_zero_eq_one _
lemma e_inj {x y : ZMod 9} (h : e x = e y) : x = y := ZMod.injective_stdAddChar h
lemma e_conj (x : ZMod 9) : conj (e x) = e (-x) := (AddChar.map_neg_eq_conj _ _).symm
lemma sum3 (f : ZMod 3 → ℂ) : ∑ g, f g = f 0 + f 1 + f 2 := Fin.sum_univ_three f
lemma prod3 (f : ZMod 3 → ℂ) : ∏ g, f g = f 0 * f 1 * f 2 := Fin.prod_univ_three f

lemma z_rel : 1 + e 3 + e 3 ^ 2 = 0 := by
  have h3 : e 3 ^ 3 = 1 := by
    rw [pow_succ, pow_two, ← e_add, ← e_add, ← e_zero]
    congr 1
  have h1 : e 3 - 1 ≠ 0 := by
    intro h
    have h' : e 3 = e 0 := by rw [e_zero]; exact sub_eq_zero.mp h
    exact absurd (e_inj h') (by decide)
  apply mul_left_cancel₀ h1
  linear_combination h3

lemma prod_omega (g : ZMod 3) : ∏ j : ZMod 3, omega g (j * g) g = e (if g = 0 then 0 else 3) := by
  rw [prod3]
  simp only [omega_eq, ← e_add]
  congr 1
  revert g
  decide +kernel

lemma lens_eq : lens omega = (1 / 3) * (1 + 2 * e 3) := by
  unfold lens
  simp only [prod_omega]
  rw [sum3, if_pos rfl, if_neg (by decide), if_neg (by decide), e_zero]
  ring

lemma lens_sq : lens omega ^ 2 = -1 / 3 := by
  rw [lens_eq]
  linear_combination (4 / 9) * z_rel

lemma lens_conj : conj (lens omega) ≠ lens omega := by
  intro h
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp h
  have h2 := lens_sq
  rw [hr] at h2
  have h3 : r ^ 2 = -1 / 3 := by exact_mod_cast h2
  nlinarith [sq_nonneg r]

lemma not_equiv : ¬ ∃ (u : ZMod 3 ≃+ ZMod 3) (β : ZMod 3 → ZMod 3 → ℂ), (∀ a b, β a b ≠ 0) ∧
    ∀ a b c, omega (u a) (u b) (u c) =
      conj (omega a b c) * (β b c * β a (b + c)) / (β (a + b) c * β a b) := by
  rintro ⟨u, β, hβ, h⟩
  have h0 := h 1 0 1
  have h1 := h 1 1 1
  have h2 := h 1 2 1
  have u0 : u 0 = 0 := map_zero u
  have u2 : u 2 = u 1 + u 1 := by rw [← map_add]; rfl
  have u1 : u 1 ≠ 0 := by
    intro hu
    have : (1 : ZMod 3) = 0 := u.injective (hu.trans u0.symm)
    exact absurd this (by decide)
  have key : omega (u 1) (u 0) (u 1) * omega (u 1) (u 1) (u 1) * omega (u 1) (u 2) (u 1) = e 3 := by
    rw [u0, u2]
    simp only [omega_eq, ← e_add]
    congr 1
    revert u1
    generalize u 1 = v
    revert v
    decide +kernel
  have key2 : conj (omega 1 0 1) * conj (omega 1 1 1) * conj (omega 1 2 1) = e (-3) := by
    simp only [omega_eq, e_conj, ← e_add]
    congr 1
  rw [h0, h1, h2] at key
  rw [show (0 : ZMod 3) + 1 = 1 from rfl, show (1 : ZMod 3) + 0 = 1 from rfl,
    show (1 : ZMod 3) + 1 = 2 from rfl, show (2 : ZMod 3) + 1 = 0 from rfl,
    show (1 : ZMod 3) + 2 = 0 from rfl] at key
  have b1 := hβ 0 1
  have b2 := hβ 1 0
  have b3 := hβ 1 1
  have b4 := hβ 1 2
  have b5 := hβ 2 1
  have : e (-3) = e 3 := by
    rw [← key2, ← key]
    field_simp
  exact absurd (e_inj this) (by decide)

lemma part1 (A : Type) [Fintype A] (d : A → ℝ) (θ : A → ℂ) (h : MirrorSymmetric d θ) :
    conj (gauss d θ) = gauss d θ := by
  obtain ⟨σ, hσ⟩ := h
  unfold gauss
  rw [map_sum, ← Equiv.sum_comp σ (fun a => (d a : ℂ) ^ 2 * θ a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(hσ a).1, (hσ a).2]
  simp

lemma part1b (G : ℂ) (hG : conj G = G) (D : ℝ) (c : ℤ) (hD : 0 < D)
    (h : G = D * Complex.exp (2 * Real.pi * Complex.I * c / 8)) : 4 ∣ c := by
  have him : G.im = 0 := Complex.conj_eq_iff_im.mp hG
  have e1 : (2 * Real.pi * Complex.I * c / 8 : ℂ) = ((Real.pi * c / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, e1, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at him
  have hs := (mul_eq_zero.mp him).resolve_left hD.ne'
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
  have hp := Real.pi_ne_zero
  have : (c : ℝ) = 4 * n := by
    apply mul_left_cancel₀ hp
    linear_combination -4 * hn
  exact ⟨n, by exact_mod_cast this⟩

lemma theta9_eq (x : ZMod 9) : theta9 x = e (x ^ 2) := rfl

lemma braid9 (a b : ZMod 9) : braiding theta9 a b = e (2 * a * b) := by
  unfold braiding
  simp only [theta9_eq, e_conj, ← e_add]
  congr 1
  ring

lemma metric9 : IsMetric theta9 := by
  refine ⟨fun a => AddChar.norm_apply _ _, fun a => by simp [theta9_eq], fun a b c => ?_, fun a h => ?_⟩
  · simp only [braid9, ← e_add]
    congr 1
    ring
  · have h1 := h 1
    rw [braid9, ← e_zero] at h1
    have h2 := e_inj h1
    clear h h1
    revert h2
    revert a
    decide +kernel

lemma lag9 : HasLagrangian theta9 := by
  refine ⟨AddSubgroup.zmultiples 3, fun a ha => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
    rw [theta9_eq, ← e_zero]
    congr 1
    rw [zsmul_eq_mul, mul_pow, show (3 : ZMod 9) ^ 2 = 0 from rfl, mul_zero]
  · rw [Nat.card_zmultiples, Nat.card_zmod]
    have : addOrderOf (3 : ZMod 9) = 3 := addOrderOf_eq_prime (by decide) (by decide)
    rw [this]
    norm_num

lemma gauss9 : gauss (fun _ => 1) theta9 = 3 := by
  unfold gauss
  have hs (f : ZMod 9 → ℂ) : ∑ g, f g = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
    refine (Fin.sum_univ_castSucc (n := 8) f).trans ?_
    rw [Fin.sum_univ_eight]
    rfl
  rw [hs]
  simp only [theta9_eq]
  rw [show (0 : ZMod 9) ^ 2 = 0 from rfl, show (1 : ZMod 9) ^ 2 = 1 from rfl,
    show (2 : ZMod 9) ^ 2 = 1 + 3 from rfl, show (3 : ZMod 9) ^ 2 = 0 from rfl,
    show (4 : ZMod 9) ^ 2 = 1 + (3 + 3) from rfl, show (5 : ZMod 9) ^ 2 = 1 + (3 + 3) from rfl,
    show (6 : ZMod 9) ^ 2 = 0 from rfl, show (7 : ZMod 9) ^ 2 = 1 + 3 from rfl,
    show (8 : ZMod 9) ^ 2 = 1 from rfl]
  simp only [e_add, e_zero, Complex.ofReal_one]
  linear_combination 2 * e 1 * z_rel

lemma nomirror9 : ¬ MirrorSymmetric (fun _ => 1) theta9 := by
  rintro ⟨σ, h⟩
  have h1 := (h 1).2
  rw [theta9_eq, theta9_eq, e_conj] at h1
  have h2 := e_inj h1
  revert h2
  generalize σ 1 = v
  revert v
  decide +kernel

def t (x : ZMod 2 × ZMod 2) : ℤ := if x = 0 then 1 else -1
lemma theta4_eq (x : ZMod 2 × ZMod 2) : theta4 x = (t x : ℂ) := rfl
lemma braid4 (a b : ZMod 2 × ZMod 2) : braiding theta4 a b = ((t (a + b) * t a * t b : ℤ) : ℂ) := by
  simp [braiding, theta4_eq]

lemma metric4 : IsMetric theta4 := by
  refine ⟨fun a => ?_, fun a => ?_, fun a b c => ?_, fun a h => ?_⟩
  · rw [theta4_eq]; unfold t; split_ifs <;> simp
  · rw [theta4_eq, theta4_eq]; congr 1; revert a; decide +kernel
  · rw [braid4, braid4, braid4, ← Int.cast_mul]; congr 1; revert a b c; decide +kernel
  · have h' : ∀ b, t (a + b) * t a * t b = 1 := fun b => by
      have := h b
      rw [braid4] at this
      exact_mod_cast this
    clear h
    revert h'
    revert a
    decide +kernel

lemma t_one : ∀ a, t a = 1 → a = 0 := by decide +kernel

lemma nolag4 : ¬ HasLagrangian theta4 := by
  rintro ⟨L, h, hc⟩
  have : L = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    have h1 := h a ha
    rw [theta4_eq] at h1
    exact AddSubgroup.mem_bot.mpr (t_one a (by exact_mod_cast h1))
  subst this
  simp at hc

lemma gauss4 : gauss (fun _ => 1) theta4 = -2 := by
  unfold gauss
  simp only [theta4_eq, Complex.ofReal_one, one_pow, one_mul]
  rw [← Int.cast_sum, show ∑ i, t i = -2 by decide +kernel]
  norm_num

lemma mirror4 : MirrorSymmetric (fun _ => 1) theta4 :=
  ⟨Equiv.refl _, fun a => ⟨rfl, by simp [theta4_eq]⟩⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_295744.main := by
  refine ⟨fun A _ d θ h => ⟨part1 A d θ h, fun D c hD hG => part1b _ (part1 A d θ h) D c hD hG⟩,
    ⟨fun a b c d => ?_, fun a b => ?_, not_equiv⟩, ⟨lens_sq, lens_conj⟩,
    ⟨metric9, lag9, gauss9, nomirror9⟩, ⟨metric4, nolag4, gauss4, mirror4⟩⟩
  · simp only [omega_eq, ← e_add]
    congr 1
    revert a b c d
    decide +kernel
  · simp only [omega_eq, ← e_zero]
    refine ⟨congrArg e ?_, congrArg e ?_, congrArg e ?_⟩ <;> revert a b <;> decide +kernel
