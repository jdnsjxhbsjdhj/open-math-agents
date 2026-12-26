import OMAStatements.S_mo_335098
import Mathlib

namespace OMA_Helpers

theorem prod_nth {f : ℕ} (hf : 0 < f) {ζ : ℂ} (h : IsPrimitiveRoot ζ f) (y : ℂ) :
    ∏ u ∈ Polynomial.nthRootsFinset f (1 : ℂ), (1 - u * y) = 1 - y ^ f := by
  have := h.pow_sub_pow_eq_prod_sub_mul 1 y hf
  rw [one_pow] at this
  exact this.symm

theorem part1 (f : ℕ) (hf : 0 < f) (ζ : ℂ) (h : IsPrimitiveRoot ζ f) :
    ∏ j ∈ Finset.range f, (1 - Polynomial.C (ζ ^ j) * Polynomial.X) =
      1 - Polynomial.X ^ f := by
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  rw [← prod_nth hf h x]
  refine Finset.prod_nbij (fun j => ζ ^ j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _
    rw [Polynomial.mem_nthRootsFinset hf, ← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
  · intro i hi j hj hij
    exact h.pow_inj (by simpa using hi) (by simpa using hj) hij
  · intro u hu
    have hu' : u ^ f = 1 := (Polynomial.mem_nthRootsFinset hf (1 : ℂ)).1 (by simpa using hu)
    haveI : NeZero f := ⟨hf.ne'⟩
    obtain ⟨i, hi, e⟩ := h.eq_pow_of_pow_eq_one hu'
    exact ⟨i, by simpa using hi, e⟩

theorem part2 {G : Type} [CommGroup G] [Finite G] [Fintype (G →* ℂˣ)] (g : G) (a : ℂ) :
    ∏ χ : G →* ℂˣ, (1 - Polynomial.C ((χ g : ℂ) * a) * Polynomial.X) =
      (1 - Polynomial.C (a ^ orderOf g) * Polynomial.X ^ orderOf g) ^
        (Nat.card G / orderOf g) := by
  classical
  have hf : 0 < orderOf g := orderOf_pos g
  haveI : NeZero (orderOf g) := ⟨hf.ne'⟩
  haveI : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let ev : (G →* ℂˣ) →* ℂˣ := MonoidHom.eval g
  have hev : ∀ χ, ev χ = χ g := fun _ => rfl
  have hle : ev.range ≤ rootsOfUnity (orderOf g) ℂ := by
    rintro _ ⟨χ, rfl⟩
    rw [mem_rootsOfUnity, hev, ← map_pow, pow_orderOf_eq_one, map_one]
  have hcR : Nat.card (rootsOfUnity (orderOf g) ℂ) = orderOf g :=
    Complex.card_rootsOfUnity _
  have hdvd : orderOf g ∣ Nat.card ev.range := by
    apply orderOf_dvd_of_pow_eq_one
    by_contra hne
    obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hne
    apply hχ
    have h1 : (⟨ev χ, χ, rfl⟩ : ev.range) ^ Nat.card ev.range = 1 := pow_card_eq_one'
    have h2 := congrArg Subtype.val h1
    rw [map_pow]
    simpa [hev] using h2
  have hr : ev.range = rootsOfUnity (orderOf g) ℂ := by
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [hcR]
    exact Nat.le_of_dvd Nat.card_pos hdvd
  have himg : ∀ u, u ∈ Finset.univ.image ev ↔ u ^ orderOf g = 1 := by
    intro u
    rw [← mem_rootsOfUnity, ← hr]
    simp
  have hci : (Finset.univ.image ev).card = orderOf g := by
    rw [← hcR]
    exact (Nat.subtype_card _ (fun u => (himg u).trans (mem_rootsOfUnity _ u).symm)).symm
  set c := (Finset.univ.filter (fun χ => ev χ = 1)).card with hc
  have hfib : ∀ u ∈ Finset.univ.image ev, (Finset.univ.filter (fun χ => ev χ = u)).card = c := by
    intro u hu
    apply MonoidHom.card_fiber_eq_of_mem_range ev
    · simpa using hu
    · exact ⟨1, map_one ev⟩
  have hcard : Nat.card G = orderOf g * c := by
    rw [← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ, Nat.card_eq_fintype_card,
      ← Finset.card_univ, Finset.card_eq_sum_card_image ev, Finset.sum_congr rfl hfib,
      Finset.sum_const, hci, smul_eq_mul]
  rw [hcard, Nat.mul_div_cancel_left _ hf]
  have h3 := Finset.prod_comp (s := Finset.univ)
    (fun u : ℂˣ => (1 - Polynomial.C ((u : ℂ) * a) * Polynomial.X)) ev
  refine h3.trans ?_
  rw [Finset.prod_congr rfl (fun u hu => by rw [hfib u hu]), Finset.prod_pow]
  congr 1
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  rw [← mul_pow, ← prod_nth hf (Complex.isPrimitiveRoot_exp _ hf.ne') (a * x)]
  refine Finset.prod_nbij (fun u => (u : ℂ)) ?_ ?_ ?_ (fun _ _ => by ring)
  · intro u hu
    rw [Polynomial.mem_nthRootsFinset hf, ← Units.val_pow_eq_pow_val, (himg u).1 hu,
      Units.val_one]
  · intro u _ v _ huv
    exact Units.ext huv
  · intro u hu
    have hu' : u ^ orderOf g = 1 :=
      (Polynomial.mem_nthRootsFinset hf (1 : ℂ)).1 (by simpa using hu)
    refine ⟨Units.ofPowEqOne u _ hu' hf.ne', ?_, rfl⟩
    exact (himg _).2 (Units.ext (by simpa using hu'))

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_335098.main := by
  refine ⟨OMA_Helpers.part1, ?_, ?_⟩
  · intro n _ g d α f
    classical
    haveI : Finite (Multiplicative (ZMod n) →* ℂˣ) := inferInstance
    letI : Fintype (Multiplicative (ZMod n) →* ℂˣ) := Fintype.ofFinite _
    have hn : Nat.card (Multiplicative (ZMod n)) = n := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    refine ⟨Finset.univ, fun _ => Finset.mem_univ _, ?_, ?_⟩
    · haveI : NeZero (Monoid.exponent (Multiplicative (ZMod n))) :=
        ⟨Monoid.exponent_ne_zero_of_finite⟩
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, hn]
    · rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [OMA_Helpers.part2 g (α i), hn]
  · intro d α
    refine ⟨?_, ?_⟩
    · rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by ring
    · rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [Polynomial.C_pow]; ring
