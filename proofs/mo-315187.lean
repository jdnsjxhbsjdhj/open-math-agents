import OMAStatements.S_mo_315187

open OMA.S_mo_315187

namespace O271A

variable {p : ℕ} [Fact p.Prime]

theorem dvd_iff_residue (c : ℤ_[p]) :
    (p : ℤ_[p]) ∣ c ↔ IsLocalRing.residue ℤ_[p] c = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

theorem map_ne_zero_of (f : PowerSeries ℤ_[p]) (l : ℕ) (hl : ¬ (p : ℤ_[p]) ∣ PowerSeries.coeff l f) :
    f.map (IsLocalRing.residue ℤ_[p]) ≠ 0 := by
  intro h
  apply hl
  rw [dvd_iff_residue, ← PowerSeries.coeff_map, h, map_zero]

theorem free_rank (f : PowerSeries ℤ_[p]) (l : ℕ) (hl : ¬ (p : ℤ_[p]) ∣ PowerSeries.coeff l f)
    (hlt : ∀ n < l, (p : ℤ_[p]) ∣ PowerSeries.coeff n f) :
    Module.Free ℤ_[p] (PowerSeries ℤ_[p] ⧸ Ideal.span {f}) ∧
      Module.finrank ℤ_[p] (PowerSeries ℤ_[p] ⧸ Ideal.span {f}) = l ∧
      Module.Finite ℤ_[p] (PowerSeries ℤ_[p] ⧸ Ideal.span {f}) := by
  have hg := map_ne_zero_of f l hl
  have H := PowerSeries.isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit hg
  set P := f.weierstrassDistinguished hg
  let e := H.algEquivQuotient
  let pb := AdjoinRoot.powerBasis' H.isDistinguishedAt.monic
  let b0 : Module.Basis (Fin P.natDegree) ℤ_[p] (Polynomial ℤ_[p] ⧸ Ideal.span {P}) := pb.basis
  let b := b0.map e.toLinearEquiv
  have hdeg : P.natDegree = l := by
    rw [H.natDegree_eq_toNat_order_map]
    have : (f.map (IsLocalRing.residue ℤ_[p])).order = l := by
      rw [PowerSeries.order_eq_nat]
      refine ⟨?_, fun i hi => ?_⟩
      · rw [PowerSeries.coeff_map]; exact fun h => hl ((dvd_iff_residue _).mpr h)
      · rw [PowerSeries.coeff_map]; exact (dvd_iff_residue _).mp (hlt i hi)
    rw [this]; rfl
  refine ⟨Module.Free.of_basis b, ?_, Module.Finite.of_basis b⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin, hdeg]

theorem not_finite (f : PowerSeries ℤ_[p]) (hf : ∀ n, (p : ℤ_[p]) ∣ PowerSeries.coeff n f) :
    ¬ Module.Finite ℤ_[p] (PowerSeries ℤ_[p] ⧸ Ideal.span {f}) := by
  intro hfin
  have hint : Algebra.IsIntegral ℤ_[p] (PowerSeries ℤ_[p] ⧸ Ideal.span {f}) := inferInstance
  obtain ⟨q, hqm, hq⟩ := hint.isIntegral (Ideal.Quotient.mk (Ideal.span {f}) PowerSeries.X)
  have h1 : Polynomial.eval₂ (algebraMap ℤ_[p] (PowerSeries ℤ_[p] ⧸ Ideal.span {f}))
      (Ideal.Quotient.mk (Ideal.span {f}) PowerSeries.X) q =
      Ideal.Quotient.mk (Ideal.span {f}) (q : PowerSeries ℤ_[p]) := by
    rw [← Polynomial.eval₂_C_X_eq_coe, Polynomial.hom_eval₂]
    rfl
  rw [h1, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hq
  obtain ⟨h, hh⟩ := hq
  have hf0 : f.map (IsLocalRing.residue ℤ_[p]) = 0 := by
    ext n
    rw [PowerSeries.coeff_map, map_zero]
    exact (dvd_iff_residue _).mp (hf n)
  have h2 := congrArg (PowerSeries.map (IsLocalRing.residue ℤ_[p])) hh
  rw [map_mul, hf0, mul_zero, ← Polynomial.polynomial_map_coe] at h2
  have h3 : q.map (IsLocalRing.residue ℤ_[p]) = 0 := by
    exact_mod_cast h2.symm
  exact (hqm.map (IsLocalRing.residue ℤ_[p])).ne_zero h3

theorem structure_thm (f : PowerSeries ℤ_[p]) (hf : f ≠ 0) :
    ∃ (μ : ℕ) (P : Polynomial ℤ_[p]) (U : PowerSeries ℤ_[p]),
      P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧ IsUnit U ∧
      f = (p : PowerSeries ℤ_[p]) ^ μ * ((P : PowerSeries ℤ_[p]) * U) := by
  have hex : ∃ m, ∃ n, ¬ (p : ℤ_[p]) ^ (m + 1) ∣ PowerSeries.coeff n f := by
    obtain ⟨n, hn⟩ : ∃ n, PowerSeries.coeff n f ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hf (PowerSeries.ext fun n => by simpa using hc n)
    have hfin := FiniteMultiplicity.of_not_isUnit (PadicInt.prime_p (p := p)).not_isUnit hn
    obtain ⟨m, hm⟩ := hfin
    exact ⟨m, n, hm⟩
  classical
  let μ := Nat.find hex
  have hdiv : ∀ n, (p : ℤ_[p]) ^ μ ∣ PowerSeries.coeff n f := by
    intro n
    rcases Nat.eq_zero_or_pos μ with h0 | hpos
    · rw [h0, pow_zero]; exact one_dvd _
    · obtain ⟨k, hk⟩ : ∃ k, μ = k + 1 := ⟨μ - 1, by omega⟩
      have hmin := Nat.find_min hex (show k < μ by omega)
      push Not at hmin
      rw [hk]; exact hmin n
  let g : PowerSeries ℤ_[p] := PowerSeries.mk fun n => (hdiv n).choose
  have hfg : f = (p : PowerSeries ℤ_[p]) ^ μ * g := by
    ext n
    rw [show (p : PowerSeries ℤ_[p]) ^ μ = PowerSeries.C ((p : ℤ_[p]) ^ μ) by simp,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact (hdiv n).choose_spec
  obtain ⟨n0, hn0⟩ := Nat.find_spec hex
  have hgn : ¬ (p : ℤ_[p]) ∣ PowerSeries.coeff n0 g := by
    rintro ⟨c, hc⟩
    apply hn0
    refine ⟨c, ?_⟩
    rw [(hdiv n0).choose_spec, show PowerSeries.coeff n0 g = (hdiv n0).choose from
      PowerSeries.coeff_mk _ _] at *
    rw [hc, pow_succ]; ring
  have hg := map_ne_zero_of g n0 hgn
  have H := PowerSeries.isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit hg
  exact ⟨μ, _, _, H.isDistinguishedAt, H.isUnit, by rw [hfg, ← H.eq_mul]⟩

end O271A

open O271A in
theorem OMA.solution : type_of% @OMA.S_mo_315187.main := by
  intro p _ f
  refine ⟨⟨fun hfin => ?_, fun ⟨l, hl⟩ => ?_⟩, fun l hl hlt => ?_, structure_thm f⟩
  · by_contra hc
    exact not_finite f (fun n => by by_contra h; exact hc ⟨n, h⟩) hfin
  · classical
    have hex : ∃ l, ¬ (p : ℤ_[p]) ∣ PowerSeries.coeff l f := ⟨l, hl⟩
    exact (free_rank f (Nat.find hex) (Nat.find_spec hex)
      (fun n hn => by have := Nat.find_min hex hn; push Not at this; exact this)).2.2
  · exact ⟨(free_rank f l hl hlt).1, (free_rank f l hl hlt).2.1⟩
