import OMAStatements.S_mo_427352
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_427352.main := by
  intro p q a b hpq
  have hc : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.mpr hpq
  obtain ⟨u, v, huv⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · let φ : ℤ × ℤ →+ ℤ :=
      { toFun := fun z => p * z.2 - q * z.1
        map_zero' := by simp
        map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add]; ring }
    let D : ℤ := OMA.S_mo_427352.slopeDet (p, q) (a, b)
    have hD : D = p * b - q * a := rfl
    let f : ℤ × ℤ →+ ℤ ⧸ AddSubgroup.zmultiples D :=
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples D)).comp φ
    have hf : Function.Surjective f := by
      intro z
      obtain ⟨n, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
      refine ⟨(-(v * n), u * n), ?_⟩
      have h : φ (-(v * n), u * n) = n := by
        change p * (u * n) - q * (-(v * n)) = n
        linear_combination n * huv
      change QuotientAddGroup.mk' _ (φ _) = _
      rw [h]
    have hk : AddSubgroup.closure ({(p, q), (a, b)} : Set (ℤ × ℤ)) = f.ker := by
      ext ⟨x, y⟩
      have h1 : (x, y) ∈ f.ker ↔ ∃ n : ℤ, n * D = p * y - q * x := by
        rw [AddMonoidHom.mem_ker]
        change ((φ (x, y) : ℤ) : ℤ ⧸ AddSubgroup.zmultiples D) = 0 ↔ _
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
        simp only [smul_eq_mul]
        rfl
      rw [h1, AddSubgroup.mem_closure_pair]
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq, hD]
      constructor
      · rintro ⟨m, n, rfl, rfl⟩
        exact ⟨n, by ring⟩
      · rintro ⟨n, hn⟩
        refine ⟨u * (x - n * a) + v * (y - n * b), n, ?_, ?_⟩
        · linear_combination (x - n * a) * huv - v * hn
        · linear_combination (y - n * b) * huv + u * hn
    exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f hf)⟩
  · change p ∣ p * b - q * a ↔ p ∣ a
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨u * a + v * b - v * c, by linear_combination (-a) * huv - v * hc⟩
    · rintro ⟨c, rfl⟩
      exact ⟨b - q * c, by ring⟩
  · rintro k rfl hab
    refine ⟨?_, ?_⟩
    · rw [← Int.isCoprime_iff_gcd_eq_one] at hab ⊢
      exact hab.of_mul_left_right
    · change p * b - q * (p * k) = _
      ring
  · intro a' b' h h'
    change p * b - q * a = 1 at h
    change p * b' - q * a' = 1 at h'
    refine ⟨u * (a' - a) + v * (b' - b), ?_, ?_⟩
    · linear_combination (-(a' - a)) * huv - v * (h' - h)
    · linear_combination (-(b' - b)) * huv + u * (h' - h)
