import OMAStatements.S_mo_427639
import Mathlib

section

open IsDedekindDomain FiniteAdeleRing OMA.S_mo_427639

theorem omaVR (v : HeightOneSpectrum ℤ) (k : ℚ) :
    Valued.v (algebraMap ℚ (v.adicCompletion ℚ) k) = v.valuation ℚ k :=
  v.valuedAdicCompletion_eq_valuation' k

theorem omaAP (N : ℕ) (v : HeightOneSpectrum ℤ) (x : v.adicCompletion ℚ) (hx : Valued.v x ≤ 1) :
    ∃ n : ℤ, Valued.v (x - n) ≤ WithZero.exp (-N : ℤ) := by
  obtain ⟨c, hc⟩ := v.valuedAdicCompletion_surjective ℚ (WithZero.exp (-N : ℤ))
  obtain ⟨k, hk⟩ := (v.denseRange_algebraMap ℚ).exists_mem_open
    ((Valued.isOpen_valuationSubring _).preimage ((continuous_sub_left x).div_const c)) ⟨x, by simp⟩
  have h : Valued.v (x - algebraMap ℚ _ k) ≤ WithZero.exp (-N : ℤ) := by
    rw [← hc, ← div_le_one₀ (by simp [hc]), ← map_div₀]; exact hk
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer (x := k) (by
    rw [← omaVR, ← sub_sub_cancel x (algebraMap ℚ _ k)]
    exact Valuation.map_sub_le _ hx (h.trans ((WithZero.exp_le_exp (b := 0)).2 (by omega))))
    (Units.mk0 (WithZero.exp (-N : ℤ)) WithZero.exp_ne_zero)
  refine ⟨a, ?_⟩
  rw [← sub_sub_sub_cancel_right x _ (algebraMap ℚ _ k),
    ← map_intCast (algebraMap ℚ (v.adicCompletion ℚ))]
  exact Valuation.map_sub_le _ h (by rw [← map_sub, omaVR]; exact ha.le)

theorem omaMZ (u : 𝔸ᶠ[ℤ, ℚ]ˣ) :
    u ∈ zhatUnits ↔ ∀ v : HeightOneSpectrum ℤ, Valued.v (u.1 v) = 1 := by
  have key (v : HeightOneSpectrum ℤ) : Valued.v (u.1 v) * Valued.v ((u⁻¹).1 v) = 1 := by
    rw [← map_mul]
    exact (congrArg (fun x : 𝔸ᶠ[ℤ, ℚ] => Valued.v (x v)) u.val_inv).trans (map_one _)
  exact ⟨fun h v => le_antisymm (h v).1 (le_of_le_mul_of_le_one_left (key v).ge (h v).2),
    fun h v => ⟨(h v).le, le_of_mul_le_of_one_le_right (key v).le (h v).ge⟩⟩

theorem omaEG (v : HeightOneSpectrum ℤ) : ∃ g : ℚ, g ≠ 0 ∧
    v.valuation ℚ g = WithZero.exp (-1 : ℤ) ∧
    ∀ w : HeightOneSpectrum ℤ, w ≠ v → w.valuation ℚ g = 1 := by
  obtain ⟨g, hg : v.asIdeal = Ideal.span {g}⟩ := (IsPrincipalIdealRing.principal v.asIdeal).principal
  have hg0 : g ≠ 0 := fun h => v.ne_bot (by simp [hg, h])
  exact ⟨algebraMap ℤ ℚ g, by simpa using hg0,
    (v.valuation_of_algebraMap g).trans (v.intValuation_singleton hg0 hg),
    fun w hw => w.valuation_eq_one_iff_notMem.2 fun hm => hw (HeightOneSpectrum.ext
      (v.isMaximal.eq_of_le w.isPrime.ne_top (by rwa [hg, Ideal.span_singleton_le_iff_mem]))).symm⟩

theorem omaER (u : 𝔸ᶠ[ℤ, ℚ]ˣ) : ∃ q : ℚˣ, ∀ v : HeightOneSpectrum ℤ,
    Valued.v (u.1 v) * v.valuation ℚ q = 1 := by
  obtain ⟨h0, hfin⟩ := isUnit_iff.1 u.isUnit
  choose g hg0 hg1 hg2 using omaEG
  refine ⟨Units.mk0 (∏ v ∈ (Filter.eventually_cofinite.1 hfin).toFinset,
    g v ^ WithZero.log (Valued.v (u.1 v)))
    (Finset.prod_ne_zero_iff.2 fun v _ => zpow_ne_zero _ (hg0 v)), fun w => ?_⟩
  have hw0 : Valued.v (u.1 w) ≠ 0 := (Valuation.ne_zero_iff _).2 (h0 w)
  rw [Units.val_mk0, map_prod, Finset.prod_eq_single w]
  · rw [map_zpow₀, hg1, ← WithZero.exp_zsmul]
    simp [hw0]
  · intro v _ hv
    rw [map_zpow₀, hg2 v w hv.symm, one_zpow]
  · intro hw
    simp at hw
    simp [hw]

theorem omaRU (q : ℚˣ) (h : ∀ v : HeightOneSpectrum ℤ, v.valuation ℚ q = 1) :
    q = 1 ∨ q = -1 := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one ℚ _ fun v => (h v).le
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := ℤ) ℚ (q⁻¹ : ℚˣ)
    fun v => by simp [h v]
  have hab : a * b = 1 :=
    (algebraMap ℤ ℚ).injective_int (by rw [map_mul, ha, hb, map_one, Units.mul_inv])
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with rfl | rfl <;> simp [Units.ext_iff, ← ha]

theorem omaVI (v : HeightOneSpectrum ℤ) (n : ℤ) :
    Valued.v (n : v.adicCompletion ℚ) = v.intValuation n := by
  rw [← map_intCast (algebraMap ℚ (v.adicCompletion ℚ)), omaVR]
  exact v.valuation_of_algebraMap n

theorem omaML {v : HeightOneSpectrum ℤ} {a b : v.adicCompletion ℚ} {n m : ℤ} {e}
    (ha : Valued.v a = 1) (hn : Valued.v (a - n) ≤ e) (hm : Valued.v (b - m) ≤ e) :
    Valued.v (a * b - ↑(n * m)) ≤ e := by
  rw [Int.cast_mul, show a * b - n * m = a * (b - m) + m * (a - n) by ring]
  exact Valuation.map_add_le _ (by rwa [map_mul, ha, one_mul])
    (by rw [map_mul, omaVI]; exact (mul_le_of_le_one_left' (v.intValuation_le_one _)).trans hn)

variable (p : ℕ) (hp : Nat.Prime p) (N : ℕ)

theorem omaVIL (n : ℤ) :
    Valued.v (n : (primePlace p hp).adicCompletion ℚ) ≤ WithZero.exp (-N : ℤ) ↔
      (n : ZMod (p ^ N)) = 0 := by
  rw [omaVI, HeightOneSpectrum.intValuation_le_pow_iff_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [primePlace, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem omaAU (x : (primePlace p hp).adicCompletion ℚ) (n m : ℤ)
    (hn : Valued.v (x - n) ≤ WithZero.exp (-N : ℤ)) :
    Valued.v (x - m) ≤ WithZero.exp (-N : ℤ) ↔ (n : ZMod (p ^ N)) = m := by
  rw [← sub_eq_zero, ← Int.cast_sub, ← omaVIL p hp N, Int.cast_sub]
  constructor <;> intro h
  · rw [← sub_sub_sub_cancel_left _ _ x]; exact Valuation.map_sub_le _ h hn
  · rw [← sub_add_sub_cancel x ↑n]; exact Valuation.map_add_le _ hn h

theorem omaEP : ∃ φ : zhatUnits →* (ZMod (p ^ N))ˣ, ∀ (z : zhatUnits) (n : ℤ),
    Valued.v (z.1.1 (primePlace p hp) - n) ≤ WithZero.exp (-N : ℤ) ↔ (φ z).1 = n := by
  have hz (z : zhatUnits) := (omaMZ z.1).1 z.2 (primePlace p hp)
  choose f hf using fun z : zhatUnits => omaAP N _ _ (hz z).le
  exact ⟨MonoidHom.toHomUnits
    { toFun := fun z => (f z : ZMod (p ^ N))
      map_one' := by simpa using (omaAU p hp N 1 _ 1 (hf 1)).1 (by simp)
      map_mul' := fun z w => by
        rw [← Int.cast_mul, ← omaAU p hp N _ _ _ (hf (z * w))]
        exact omaML (hz z) (hf z) (hf w) }, fun z n => omaAU p hp N _ _ _ (hf z)⟩

theorem omaEI (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) : ∃ z : zhatUnits, z.1.1 (primePlace p hp) = n := by
  classical
  let g : ∀ v : HeightOneSpectrum ℤ, v.adicCompletion ℚ := fun v =>
    if v = primePlace p hp then n else 1
  have hg (v : HeightOneSpectrum ℤ) : Valued.v (g v) = 1 := by
    simp only [g]; split_ifs with h
    · subst h; rw [omaVI]
      exact HeightOneSpectrum.intValuation_eq_one_iff.2 (mt Ideal.mem_span_singleton.1 hn)
    · exact map_one _
  let a : 𝔸ᶠ[ℤ, ℚ] := ⟨g, .of_forall fun v => (hg v).le⟩
  have ha : IsUnit a :=
    isUnit_iff.2 ⟨fun v => ne_zero_of_map ((hg v).trans_ne one_ne_zero), .of_forall hg⟩
  exact ⟨⟨ha.unit, (omaMZ _).2 hg⟩, if_pos rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_427639.main := by
  intro p hp N hN
  have := NeZero.of_pos hp.pos
  obtain ⟨φ, hφ⟩ := omaEP p hp N
  have hV (z : zhatUnits) : z.1 ∈ levelSubgroup p hp N ↔ φ z = 1 := by
    have := hφ z 1
    simp only [Int.cast_one, Units.val_eq_one] at this
    exact ⟨fun h => this.1 h.2, fun h => ⟨z.2, this.2 h⟩⟩
  have hneg : (-1 : 𝔸ᶠ[ℤ, ℚ]ˣ) ∈ zhatUnits := (omaMZ _).2 fun v => by
    show Valued.v (-1 : v.adicCompletion ℚ) = 1; simp
  have hφneg : φ ⟨-1, hneg⟩ = -1 := Units.ext (by
    simpa using (hφ ⟨-1, hneg⟩ (-1)).1 (by
      show Valued.v ((-1 : (primePlace p hp).adicCompletion ℚ) - _) ≤ _; simp))
  have hφs : Function.Surjective φ := fun a => by
    obtain ⟨z, hz⟩ := omaEI p hp (a.1.val : ℤ) (mt Int.natCast_dvd_natCast.1
      (hp.coprime_iff_not_dvd.1 ((ZMod.val_coe_unit_coprime a).coprime_dvd_right
        (dvd_pow_self p (by omega))).symm))
    exact ⟨z, Units.ext (by simpa using (hφ z (a.1.val : ℤ)).1 (by simp [hz]))⟩
  let f := (QuotientGroup.mk' (levelSubgroup p hp N ⊔ qUnits)).comp zhatUnits.subtype
  let g := (QuotientGroup.mk' (Subgroup.zpowers (-1 : (ZMod (p ^ N))ˣ))).comp φ
  have hf : Function.Surjective f := by
    rintro ⟨u⟩
    obtain ⟨q, hq⟩ := omaER u
    exact ⟨⟨u * Units.map (algebraMap ℚ 𝔸ᶠ[ℤ, ℚ]).toMonoidHom q, (omaMZ _).2 fun v =>
      (map_mul Valued.v (u.1 v) (algebraMap ℚ _ q)).trans (by rw [omaVR]; exact hq v)⟩,
      QuotientGroup.mk_mul_of_mem u (Subgroup.mem_sup_right (⟨q, rfl⟩ : _ ∈ qUnits))⟩
  have hker : f.ker = g.ker := by
    ext z
    rw [show z ∈ f.ker ↔ _ from QuotientGroup.eq_one_iff z.1,
      show z ∈ g.ker ↔ _ from QuotientGroup.eq_one_iff (φ z), Subgroup.mem_sup]
    refine ⟨?_, fun h => ?_⟩
    swap
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h
      let y : zhatUnits := ⟨-1, hneg⟩ ^ k
      refine ⟨(z * y⁻¹).1, (hV _).2 (by rw [map_mul, map_inv, map_zpow, hφneg, hk, mul_inv_cancel]),
        y.1, ?_, congrArg Subtype.val (inv_mul_cancel_right z y)⟩
      exact zpow_mem (⟨-1, by ext1; simp⟩ : (-1 : 𝔸ᶠ[ℤ, ℚ]ˣ) ∈ qUnits) k
    rintro ⟨x, hx, y, ⟨q, hq⟩, hxy⟩
    have hyz : y ∈ zhatUnits := (mul_mem_cancel_left hx.1).1 (hxy ▸ z.2)
    subst hq
    obtain rfl : z = ⟨x, hx.1⟩ * ⟨_, hyz⟩ := Subtype.ext hxy.symm
    rw [map_mul, (hV ⟨x, hx.1⟩).1 hx, one_mul]
    rcases omaRU q fun v => (omaVR v q).symm.trans ((omaMZ _).1 hyz v) with rfl | rfl
    · rw [show (⟨_, hyz⟩ : zhatUnits) = 1 from Subtype.ext (map_one _), map_one]
      exact one_mem _
    · rw [show (⟨_, hyz⟩ : zhatUnits) = ⟨-1, hneg⟩ from Subtype.ext (by ext1; simp), hφneg]
      exact Subgroup.mem_zpowers _
  let E := (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective g ((QuotientGroup.mk'_surjective _).comp hφs)))
  refine ⟨⟨E⟩, fun ⟨e⟩ => ?_⟩
  have := Nat.card_le_card_of_surjective _
    ((e.surjective.comp E.symm.surjective).comp QuotientGroup.mk_surjective)
  rw [Nat.card_zmod, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at this
  exact (this.trans_lt (Nat.totient_lt _ (Nat.one_lt_pow (by omega) hp.one_lt))).false

end
