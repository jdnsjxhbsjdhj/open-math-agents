import OMAStatements.S_mo_507391
import Mathlib

open OMA.S_mo_507391

namespace OMA507391

lemma part1 (R : Type u) [CommRing R] (L : R) :
    ((∃ X Y : R, X ≠ Y ∧ X * L = Y * L) ↔ annIdeal L ≠ ⊥) ∧
    (∀ (S : Type u) [CommRing S] (φ : R →+* S),
      (∀ y : S, φ L * y = 0 → y = 0) → annIdeal L ≤ RingHom.ker φ) ∧
    (∀ x : R, algebraMap R (Localization.Away L) x = 0 ↔ ∃ n : ℕ, L ^ n * x = 0) ∧
    (annIdeal L ≤ RingHom.ker (algebraMap R (Localization.Away L))) ∧
    (annIdeal L = RingHom.ker (algebraMap R (Localization.Away L)) ↔
      annIdeal (L ^ 2) = annIdeal L) := by
  have hloc : ∀ x : R, algebraMap R (Localization.Away L) x = 0 ↔ ∃ n : ℕ, L ^ n * x = 0 := by
    intro x
    rw [IsLocalization.map_eq_zero_iff (Submonoid.powers L)]
    constructor
    · rintro ⟨⟨_, n, rfl⟩, hn⟩; exact ⟨n, hn⟩
    · rintro ⟨n, hn⟩; exact ⟨⟨L ^ n, n, rfl⟩, hn⟩
  have hle : annIdeal L ≤ RingHom.ker (algebraMap R (Localization.Away L)) := fun x hx =>
    (hloc x).mpr ⟨1, by rw [pow_one]; exact hx⟩
  refine ⟨?_, ?_, hloc, hle, ?_⟩
  · constructor
    · rintro ⟨X, Y, hne, hmul⟩ hbot
      have hmem : X - Y ∈ annIdeal L := by
        change L * (X - Y) = 0
        linear_combination hmul
      rw [hbot, Ideal.mem_bot] at hmem
      exact hne (sub_eq_zero.mp hmem)
    · intro hne
      have hne' : ∃ x ∈ annIdeal L, x ≠ 0 := by
        by_contra h; push Not at h
        exact hne (le_antisymm (fun x hx => by rw [Ideal.mem_bot]; exact h x hx) bot_le)
      obtain ⟨x, hx, hx0⟩ := hne'
      refine ⟨x, 0, hx0, ?_⟩
      change x * L = 0 * L
      rw [zero_mul, mul_comm]; exact hx
  · intro S _ φ hreg x hx
    rw [RingHom.mem_ker]
    exact hreg (φ x) (by rw [← map_mul, show L * x = 0 from hx, map_zero])
  · constructor
    · intro heq
      apply le_antisymm
      · intro x hx
        have hmem : x ∈ RingHom.ker (algebraMap R (Localization.Away L)) :=
          (hloc x).mpr ⟨2, hx⟩
        rwa [← heq] at hmem
      · intro x hx
        change L ^ 2 * x = 0
        rw [pow_two, mul_assoc, show L * x = 0 from hx, mul_zero]
    · intro hstab
      apply le_antisymm hle
      intro x hx
      obtain ⟨n, hn⟩ := (hloc x).mp hx
      have hind : ∀ m : ℕ, L ^ m * x = 0 → L * x = 0 := by
        intro m
        induction m with
        | zero => intro h; rw [pow_zero, one_mul] at h; rw [h, mul_zero]
        | succ m ih =>
          cases m with
          | zero => intro h; simpa using h
          | succ k =>
            intro h
            have hmem : L ^ k * x ∈ annIdeal (L ^ 2) := by
              change L ^ 2 * (L ^ k * x) = 0
              calc L ^ 2 * (L ^ k * x) = L ^ (k + 1 + 1) * x := by
                    rw [show k + 1 + 1 = 2 + k by omega, pow_add, mul_assoc]
                _ = 0 := h
            rw [hstab] at hmem
            apply ih
            change L ^ (k + 1) * x = 0
            rw [pow_succ', mul_assoc]; exact hmem
      exact hind n hn

lemma part2 :
    zdL ≠ 0 ∧ zdE ≠ 0 ∧ zdL * zdE = 0 ∧ annIdeal zdL = Ideal.span {zdE} ∧
    algebraMap ZDMot (Localization.Away zdL) zdE = 0 ∧
    Ideal.Quotient.mk (Ideal.span {zdL}) zdE ≠ 0 ∧
    ∀ q : ℤ, ∃ φ : ZDMot →+* ℤ, φ zdL = q ∧ φ zdE = 0 := by
  let I : Ideal (MvPolynomial (Fin 2) ℤ) :=
    Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℤ))
  have hmul : zdL * zdE = 0 := by
    change Ideal.Quotient.mk I (MvPolynomial.X 0 * MvPolynomial.X 1) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hreal : ∀ q : ℤ, ∃ φ : ZDMot →+* ℤ, φ zdL = q ∧ φ zdE = 0 := fun q => by
    let ev : MvPolynomial (Fin 2) ℤ →+* ℤ := MvPolynomial.eval ![q, 0]
    have hker : ∀ r ∈ I, ev r = 0 := by
      intro r hr
      refine Submodule.span_induction ?_ (map_zero ev)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hr
      rintro _ rfl; simp [ev]
    exact ⟨Ideal.Quotient.lift I ev hker,
      by change Ideal.Quotient.lift I ev hker (Ideal.Quotient.mk I (MvPolynomial.X 0)) = q; rw [Ideal.Quotient.lift_mk]; simp [ev],
      by change Ideal.Quotient.lift I ev hker (Ideal.Quotient.mk I (MvPolynomial.X 1)) = 0; rw [Ideal.Quotient.lift_mk]; simp [ev]⟩
  have hLne : zdL ≠ 0 := fun h => by
    obtain ⟨φ, hφL, _⟩ := hreal 1
    rw [h, map_zero] at hφL; omega
  have hEvE : ∃ ψ : ZDMot →+* ℤ, ψ zdL = 0 ∧ ψ zdE = 1 := by
    let ev : MvPolynomial (Fin 2) ℤ →+* ℤ := MvPolynomial.eval ![0, 1]
    have hker : ∀ r ∈ I, ev r = 0 := by
      intro r hr
      refine Submodule.span_induction ?_ (map_zero ev)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hr
      rintro _ rfl; simp [ev]
    exact ⟨Ideal.Quotient.lift I ev hker,
      by change Ideal.Quotient.lift I ev hker (Ideal.Quotient.mk I (MvPolynomial.X 0)) = 0; rw [Ideal.Quotient.lift_mk]; simp [ev],
      by change Ideal.Quotient.lift I ev hker (Ideal.Quotient.mk I (MvPolynomial.X 1)) = 1; rw [Ideal.Quotient.lift_mk]; simp [ev]⟩
  have hEne : zdE ≠ 0 := fun h => by
    obtain ⟨ψ, _, hψE⟩ := hEvE
    rw [h, map_zero] at hψE; omega
  have hEquot : Ideal.Quotient.mk (Ideal.span {zdL}) zdE ≠ 0 := fun h => by
    obtain ⟨ψ, hψL, hψE⟩ := hEvE
    have hmem : zdE ∈ Ideal.span {zdL} := Ideal.Quotient.eq_zero_iff_mem.mp h
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    have := congrArg ψ hc
    rw [map_mul, hψL, zero_mul] at this
    rw [this] at hψE; omega
  have hann : annIdeal zdL = Ideal.span {zdE} := by
    apply le_antisymm
    · intro x hx
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hmem : MvPolynomial.X 0 * p ∈ I :=
        Ideal.Quotient.eq_zero_iff_mem.mp hx
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
      have hmul_eq : MvPolynomial.X 0 * p = MvPolynomial.X 0 * (MvPolynomial.X 1 * q) := by
        rw [hq]; ring
      have hp_eq : p = MvPolynomial.X 1 * q := mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) hmul_eq
      rw [Ideal.mem_span_singleton]
      refine ⟨Ideal.Quotient.mk I q, ?_⟩
      change Ideal.Quotient.mk I p = Ideal.Quotient.mk I (MvPolynomial.X 1 * q)
      rw [hp_eq]
    · rw [Ideal.span_singleton_le_iff_mem]
      exact hmul
  have hloc0 : algebraMap ZDMot (Localization.Away zdL) zdE = 0 :=
    ((part1 ZDMot zdL).2.2.1 zdE).mpr ⟨1, by simpa using hmul⟩
  exact ⟨hLne, hEne, hmul, hann, hloc0, hEquot, hreal⟩

end OMA507391

theorem OMA.solution : type_of% @OMA.S_mo_507391.main :=
  ⟨OMA507391.part1, OMA507391.part2⟩
