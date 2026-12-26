import OMAStatements.S_mo_254603

open PowerSeries

private theorem edge {A : Type} [CommRing A] (n : ℕ) (f g : PowerSeries A)
    (h : ∀ k < n, coeff k f = 0) :
    coeff n (f * g) = coeff n f * constantCoeff g := by
  rw [coeff_mul, Finset.sum_eq_single (n, 0)]
  · simp [coeff_zero_eq_constantCoeff]
  · intro p hp hne
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hk : p.1 < n := by
      by_contra! hh
      have h1 : p.1 = n := by omega
      have h2 : p.2 = 0 := by omega
      exact hne (Prod.ext h1 h2)
    simp [h _ hk]
  · simp

private theorem power_delta {A : Type} [CommRing A] (n e : ℕ)
    (a b : PowerSeries A) (ha : constantCoeff a = 1) (hb : constantCoeff b = 1)
    (h : ∀ k < n, coeff k a = coeff k b) :
    coeff n (a ^ e) - coeff n (b ^ e) = (e : A) * (coeff n a - coeff n b) := by
  induction e generalizing n with
  | zero => simp
  | succ e ih =>
    have hf (k : ℕ) (hk : k < n) : coeff k (a ^ e - b ^ e) = 0 := by
      rw [map_sub, ih k (fun j hj => h j (lt_trans hj hk)), h k hk]
      simp
    have hg (k : ℕ) (hk : k < n) : coeff k (a - b) = 0 := by
      simp [h k hk]
    have he : a ^ (e + 1) - b ^ (e + 1) =
        (a ^ e - b ^ e) * a + (a - b) * b ^ e := by
      simp only [pow_succ]
      ring
    rw [← map_sub, he, map_add, edge n _ _ hf, edge n _ _ hg, map_sub, ih n h,
      map_sub, ha, map_pow, hb, one_pow, Nat.cast_succ]
    ring

private noncomputable def rootCoeff {A : Type} [CommRing A] (e : ℕ)
    (u : Aˣ) (v : PowerSeries A) (n : ℕ) : A :=
  if n = 0 then 1 else
    (↑u⁻¹ : A) * (coeff n v -
      coeff n ((PowerSeries.mk (fun k => if hk : k < n then rootCoeff e u v k else 0)) ^ e))
termination_by n

private theorem roots {A : Type} [CommRing A] (e : ℕ)
    (hu : IsUnit (e : A)) (v : PowerSeries A) (hv : constantCoeff v = 1) :
    ∃! w : PowerSeries A, constantCoeff w = 1 ∧ w ^ e = v := by
  obtain ⟨u, hu⟩ := hu
  let w := PowerSeries.mk (rootCoeff e u v)
  have hw : constantCoeff w = 1 := by
    change constantCoeff (PowerSeries.mk _) = _
    simp only [constantCoeff_mk]
    rw [rootCoeff]
    simp
  have hp : w ^ e = v := by
    ext n
    by_cases hn : n = 0
    · subst n
      simp [coeff_zero_eq_constantCoeff, hw, hv]
    · let p : PowerSeries A := PowerSeries.mk
          (fun k => if k < n then rootCoeff e u v k else 0)
      have hn' : 0 < n := Nat.pos_of_ne_zero hn
      have hp0 : constantCoeff p = 1 := by
        simpa [p, w, hn'] using hw
      have hlow (k : ℕ) (hk : k < n) : coeff k w = coeff k p := by
        simp [w, p, hk]
      have hpn : coeff n p = 0 := by simp [p]
      have hwn : coeff n w = (↑u⁻¹ : A) * (coeff n v - coeff n (p ^ e)) := by
        change coeff n (PowerSeries.mk _) = _
        rw [coeff_mk, rootCoeff]
        simp [hn, p]
      have h := power_delta n e w p hw hp0 hlow
      rw [hpn, sub_zero, hwn, ← hu, Units.mul_inv_cancel_left] at h
      simpa only [sub_add_cancel] using congrArg (fun x => x + coeff n (p ^ e)) h
  refine ⟨w, ⟨hw, hp⟩, ?_⟩
  intro z hz
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := power_delta n e z w hz.1 hw ih
    rw [hz.2, hp, sub_self, ← hu] at he
    exact sub_eq_zero.mp ((Units.mul_right_inj u).mp (he.symm.trans (mul_zero _).symm))

theorem OMA.solution : type_of% @OMA.S_mo_254603.main := by
  refine ⟨fun A _ e _ he v hv => roots e he v hv, ?_, ?_, ?_, ?_⟩
  · intro A _ e u v t s _ he hv ht
    obtain ⟨w, ⟨hw, hwe⟩, _⟩ := roots e he v hv
    refine ⟨s * w, ?_, w, hw, rfl⟩
    rw [mul_pow, hwe, ← ht]
    ring
  · intro A _ e w1 w2 _ he h1 h2 h
    obtain ⟨w, _, hu⟩ := roots e he (w2 ^ e) (by simp [h2])
    exact (hu w1 ⟨h1, h⟩).trans (hu w2 ⟨h2, rfl⟩).symm
  · rintro ⟨w, hw⟩
    have h := congrArg (coeff 1) hw
    rw [pow_two, coeff_mul] at h
    simp [Finset.Nat.antidiagonal_succ, coeff_X, mul_comm] at h
    have hz : (2 : ZMod 2) = 0 := by decide
    rw [← two_mul, hz, zero_mul] at h
    exact zero_ne_one h
  · intro M e _ _ h
    have hd : (e : ℤ) ∣ (M : ℤ) := by exact_mod_cast h
    simpa using (IsLocalization.Away.isUnit_of_dvd (S := Localization.Away (M : ℤ)) (M : ℤ) hd)
