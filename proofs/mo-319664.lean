import OMAStatements.S_mo_319664

open OMA.S_mo_319664

namespace OMA.P319664

/-! ### Vectors of full order over ZMod (p^m) -/

theorem not_unit_dvd {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (c : ZMod (p ^ m)) (hc : ¬ IsUnit c) :
    ∃ q : ZMod (p ^ m), c = (p : ZMod (p ^ m)) * q := by
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have h1 : ¬ IsUnit ((c.val : ℕ) : ZMod (p ^ m)) := by rwa [ZMod.natCast_zmod_val]
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp hm, not_not] at h1
  obtain ⟨q, hq⟩ := h1
  refine ⟨(q : ZMod (p ^ m)), ?_⟩
  rw [← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]

theorem unimodular {p m : ℕ} (hp : p.Prime) (a b : ZMod (p ^ m))
    (h : ∀ k : ℕ, (k : ZMod (p ^ m)) * a = 0 → (k : ZMod (p ^ m)) * b = 0 → p ^ m ∣ k) :
    ∃ r s : ZMod (p ^ m), r * a + s * b = 1 := by
  by_cases ha : IsUnit a
  · obtain ⟨u, hu⟩ := ha.exists_left_inv
    exact ⟨u, 0, by rw [hu, zero_mul, add_zero]⟩
  by_cases hb : IsUnit b
  · obtain ⟨u, hu⟩ := hb.exists_left_inv
    exact ⟨0, u, by rw [hu, zero_mul, zero_add]⟩
  exfalso
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact ha (isUnit_of_subsingleton a)
  · obtain ⟨q, hq⟩ := not_unit_dvd hp hm a ha
    obtain ⟨q', hq'⟩ := not_unit_dvd hp hm b hb
    have hpm : ((p ^ (m - 1) : ℕ) : ZMod (p ^ m)) * (p : ZMod (p ^ m)) = 0 := by
      rw [← Nat.cast_mul, ← pow_succ, Nat.sub_add_cancel hm]
      exact ZMod.natCast_self _
    have h1 := h (p ^ (m - 1)) (by rw [hq, ← mul_assoc, hpm, zero_mul])
      (by rw [hq', ← mul_assoc, hpm, zero_mul])
    have h2 : p ^ (m - 1) < p ^ m := Nat.pow_lt_pow_right hp.one_lt (by omega)
    exact absurd (Nat.le_of_dvd (pow_pos hp.pos _) h1) (not_le.2 h2)

/-- A complement of a cyclic subgroup of full order in the product of two cyclic groups of order p^m. -/
theorem compl {p m : ℕ} (hp : p.Prime) {T : Type} [AddCommGroup T]
    (e : T ≃+ ZMod (p ^ m) × ZMod (p ^ m)) (dT : T) (hd : ∀ k : ℕ, k • dT = 0 → p ^ m ∣ k) :
    ∃ t0 : T, (∀ t : T, ∃ c j : ℕ, t = c • t0 + j • dT) ∧
      ∀ (k : ℕ) (j : ℤ), k • t0 = j • dT → p ^ m ∣ k := by
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  obtain ⟨a, b, hab⟩ : ∃ a b, e dT = (a, b) := ⟨(e dT).1, (e dT).2, rfl⟩
  have hk : ∀ k : ℕ, (k : ZMod (p ^ m)) * a = 0 → (k : ZMod (p ^ m)) * b = 0 → p ^ m ∣ k := by
    intro k h1 h2
    apply hd
    apply e.injective
    rw [map_nsmul, hab, map_zero]
    simp only [Prod.smul_mk, nsmul_eq_mul, h1, h2]
    rfl
  obtain ⟨r, s, hrs⟩ := unimodular hp a b hk
  refine ⟨e.symm (s, -r), ?_, ?_⟩
  · intro t
    obtain ⟨x, y, hxy⟩ : ∃ x y, e t = (x, y) := ⟨(e t).1, (e t).2, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ZMod (p ^ m), c = b * x - a * y := ⟨_, rfl⟩
    have hprop : b * (x - c * s) = a * (y + c * r) := by
      rw [hc]; linear_combination (-(b * x - a * y)) * hrs
    obtain ⟨w, hw⟩ : ∃ w : ZMod (p ^ m), w = r * (x - c * s) + s * (y + c * r) := ⟨_, rfl⟩
    refine ⟨c.val, w.val, ?_⟩
    apply e.injective
    rw [map_add, map_nsmul, map_nsmul, AddEquiv.apply_symm_apply, hab, hxy]
    simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, nsmul_eq_mul, ZMod.natCast_zmod_val]
    constructor
    · rw [hw]; linear_combination (-(x - c * s)) * hrs + s * hprop
    · rw [hw]; linear_combination (-(y + c * r)) * hrs - r * hprop
  · intro k j hkj
    have h2 := congrArg e hkj
    rw [map_nsmul, map_zsmul, AddEquiv.apply_symm_apply, hab] at h2
    simp only [Prod.smul_mk, Prod.mk.injEq, nsmul_eq_mul, zsmul_eq_mul] at h2
    obtain ⟨h3, h4⟩ := h2
    have h5 : (k : ZMod (p ^ m)) = 0 := by
      linear_combination (-(k : ZMod (p ^ m))) * hrs + b * h3 - a * h4
    exact (ZMod.natCast_eq_zero_iff k (p ^ m)).1 h5

/-! ### Level p^m -/

variable {E : Type} [AddCommGroup E]

theorem mem_tors {N : ℕ} {x : E} : x ∈ tors E N ↔ N • x = 0 := by
  simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]

theorem div_pow {p : ℕ} (hdiv : ∀ x : E, ∃ y : E, p • y = x) (m : ℕ) (x : E) : ∃ y : E, p ^ m • y = x := by
  induction m generalizing x with
  | zero => exact ⟨x, by rw [pow_zero, one_smul]⟩
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih x
    obtain ⟨z, hz⟩ := hdiv y
    exact ⟨z, by rw [pow_succ, mul_smul, hz, hy]⟩

theorem mk_self_eq_zero (d : E) : QuotientAddGroup.mk' (AddSubgroup.zmultiples d) d = 0 := by
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.mem_zmultiples d

theorem level {p : ℕ} (hp : p.Prime) (hdiv : ∀ x : E, ∃ y : E, p • y = x) (m : ℕ)
    (he : Nonempty (tors E (p ^ m) ≃+ ZMod (p ^ m) × ZMod (p ^ m))) (d : E) (hd : addOrderOf d = p ^ m) :
    (∃ d' : E ⧸ AddSubgroup.zmultiples d, addOrderOf d' = p ^ m ∧
        dualLevel E (p ^ m) (AddSubgroup.zmultiples d) = AddSubgroup.zmultiples d') ∧
      ∃ ψ : (E ⧸ AddSubgroup.zmultiples d) ⧸ dualLevel E (p ^ m) (AddSubgroup.zmultiples d) ≃+ E,
        (∀ x : E, ψ (QuotientAddGroup.mk' _ (QuotientAddGroup.mk' (AddSubgroup.zmultiples d) x)) = p ^ m • x) ∧
        (dualLevel (E ⧸ AddSubgroup.zmultiples d) (p ^ m)
          (dualLevel E (p ^ m) (AddSubgroup.zmultiples d))).map ψ.toAddMonoidHom =
            AddSubgroup.zmultiples d := by
  obtain ⟨e⟩ := he
  have hdN : p ^ m • d = 0 := by rw [← hd]; exact addOrderOf_nsmul_eq_zero d
  have hdmem : d ∈ tors E (p ^ m) := mem_tors.2 hdN
  have hDT : AddSubgroup.zmultiples d ≤ tors E (p ^ m) := AddSubgroup.zmultiples_le.2 hdmem
  constructor
  · obtain ⟨t0, h1, h2⟩ := compl hp e ⟨d, hdmem⟩ (by
      intro k hk
      rw [← hd]
      apply addOrderOf_dvd_of_nsmul_eq_zero
      have h := congrArg Subtype.val hk
      rwa [AddSubgroup.coe_nsmul] at h)
    refine ⟨QuotientAddGroup.mk' _ (t0 : E), ?_, ?_⟩
    · apply Nat.dvd_antisymm
      · apply addOrderOf_dvd_of_nsmul_eq_zero
        rw [← map_nsmul, mem_tors.1 t0.2, map_zero]
      · have h3 := addOrderOf_nsmul_eq_zero (QuotientAddGroup.mk' (AddSubgroup.zmultiples d) (t0 : E))
        rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
          AddSubgroup.mem_zmultiples_iff] at h3
        obtain ⟨j, hj⟩ := h3
        apply h2 _ j
        apply Subtype.ext
        rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zsmul]
        exact hj.symm
    · apply le_antisymm
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨c, j, hcj⟩ := h1 ⟨t, ht⟩
        have ht' : t = c • (t0 : E) + j • d := by
          have h := congrArg Subtype.val hcj
          rwa [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul] at h
        rw [ht', map_add, map_nsmul, map_nsmul, mk_self_eq_zero, smul_zero, add_zero]
        exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) c
      · rw [AddSubgroup.zmultiples_le]
        exact AddSubgroup.mem_map_of_mem _ t0.2
  · have hsurj : Function.Surjective (nsmulAddMonoidHom (p ^ m) : E →+ E) := fun x => by
      obtain ⟨y, hy⟩ := div_pow hdiv m x
      exact ⟨y, hy⟩
    obtain ⟨ψ, hψ⟩ : ∃ ψ : (E ⧸ AddSubgroup.zmultiples d) ⧸ dualLevel E (p ^ m) (AddSubgroup.zmultiples d) ≃+ E,
        ∀ x : E, ψ (QuotientAddGroup.mk' _ (QuotientAddGroup.mk' (AddSubgroup.zmultiples d) x)) = p ^ m • x :=
      ⟨(QuotientAddGroup.quotientQuotientEquivQuotient (AddSubgroup.zmultiples d) (tors E (p ^ m)) hDT).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective (nsmulAddMonoidHom (p ^ m) : E →+ E) hsurj), fun x => rfl⟩
    refine ⟨ψ, hψ, ?_⟩
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples d) z
      show ψ (QuotientAddGroup.mk' _ (QuotientAddGroup.mk' (AddSubgroup.zmultiples d) x)) ∈ _
      rw [hψ]
      have h := mem_tors.1 hz
      rwa [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h
    · intro hy
      obtain ⟨x, hx⟩ := div_pow hdiv m y
      refine ⟨QuotientAddGroup.mk' _ (QuotientAddGroup.mk' (AddSubgroup.zmultiples d) x), ⟨_, ?_, rfl⟩, ?_⟩
      · refine SetLike.mem_coe.2 (mem_tors.2 ?_)
        rw [← map_nsmul, hx, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        exact hy
      · show ψ (QuotientAddGroup.mk' _ (QuotientAddGroup.mk' (AddSubgroup.zmultiples d) x)) = y
        rw [hψ, hx]

/-! ### The tower -/

theorem tower_pow {p : ℕ} (d : ℕ → E) (hstep : ∀ m, p • d (m + 1) = d m) :
    ∀ k j : ℕ, p ^ k • d (j + k) = d j := by
  intro k
  induction k with
  | zero => intro j; rw [pow_zero, one_smul, add_zero]
  | succ k ih =>
    intro j
    rw [pow_succ, mul_smul, ← add_assoc, hstep, ih]

theorem tower_order {p : ℕ} (hp : p.Prime) (d : ℕ → E) (h0 : d 0 = 0) (hstep : ∀ m, p • d (m + 1) = d m)
    (h1 : d 1 ≠ 0) (m : ℕ) : addOrderOf (d m) = p ^ m := by
  have hm : p ^ m • d m = 0 := by
    have h := tower_pow d hstep m 0
    rwa [zero_add, h0] at h
  obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow hp).1 (addOrderOf_dvd_of_nsmul_eq_zero hm)
  rcases Nat.lt_or_ge j m with hlt | hge
  · exfalso
    apply h1
    have h2 : p ^ (m - 1) • d m = 0 := by
      apply addOrderOf_dvd_iff_nsmul_eq_zero.1
      rw [hj']
      exact pow_dvd_pow p (by omega)
    have h3 := tower_pow d hstep (m - 1) 1
    rw [show 1 + (m - 1) = m by omega] at h3
    rw [← h3, h2]
  · rw [hj', le_antisymm hj hge]

theorem tower_map {p : ℕ} (hdiv : ∀ x : E, ∃ y : E, p • y = x) (d : ℕ → E)
    (hstep : ∀ m, p • d (m + 1) = d m) (m : ℕ) :
    ∃ F : E ⧸ AddSubgroup.zmultiples (d (m + 1)) →+ E ⧸ AddSubgroup.zmultiples (d m),
      (∀ x : E, F (QuotientAddGroup.mk' _ x) = QuotientAddGroup.mk' _ (p • x)) ∧ Function.Surjective F ∧
      F.ker = dualLevel E p (AddSubgroup.zmultiples (d (m + 1))) := by
  have hle : AddSubgroup.zmultiples (d (m + 1)) ≤
      (AddSubgroup.zmultiples (d m)).comap (nsmulAddMonoidHom p : E →+ E) := by
    rw [AddSubgroup.zmultiples_le, AddSubgroup.mem_comap, nsmulAddMonoidHom_apply, hstep]
    exact AddSubgroup.mem_zmultiples _
  obtain ⟨F, hF⟩ : ∃ F : E ⧸ AddSubgroup.zmultiples (d (m + 1)) →+ E ⧸ AddSubgroup.zmultiples (d m),
      ∀ x : E, F (QuotientAddGroup.mk' _ x) = QuotientAddGroup.mk' _ (p • x) :=
    ⟨QuotientAddGroup.map _ _ (nsmulAddMonoidHom p : E →+ E) hle, fun x => rfl⟩
  refine ⟨F, hF, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    obtain ⟨z, rfl⟩ := hdiv x
    exact ⟨QuotientAddGroup.mk' _ z, hF z⟩
  · ext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
    rw [AddMonoidHom.mem_ker, hF, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨x - k • d (m + 1), ?_, ?_⟩
      · refine SetLike.mem_coe.2 (mem_tors.2 ?_)
        rw [smul_sub, ← hk, smul_comm p k, hstep, sub_self]
      · rw [map_sub, sub_eq_self, map_zsmul, mk_self_eq_zero, smul_zero]
    · rintro ⟨t, ht, hx⟩
      have h3 : x - t ∈ AddSubgroup.zmultiples (d (m + 1)) := by
        rw [← QuotientAddGroup.eq_zero_iff, ← QuotientAddGroup.mk'_apply, map_sub, hx, sub_self]
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h3
      refine ⟨k, ?_⟩
      have h4 : p • x = p • (x - t) := by rw [smul_sub, mem_tors.1 ht, sub_zero]
      rw [h4, ← hk, smul_comm p k, hstep]

end OMA.P319664

open OMA.P319664 in
theorem OMA.solution : type_of% @OMA.S_mo_319664.main := by
  intro p hp E _ hdiv
  exact ⟨fun m he d hd => level hp hdiv m he d hd,
    fun d h0 hstep h1 m => ⟨tower_order hp d h0 hstep h1 m, tower_map hdiv d hstep m⟩⟩
