import OMAStatements.S_mo_143462

open OMA.S_mo_143462

namespace OMA.P143462

variable {K : Type} [Field K] (q : Kˣ) (n : ℕ)

theorem pow_of_mem {u : Kˣ} (h : (QuotientGroup.mk u : TateGroup q) ∈ Tors q n) : ∃ k : ℤ, u ^ n = q ^ k := by
  have hx : (QuotientGroup.mk u : TateGroup q) ^ n = 1 := h
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hx
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hx
  exact ⟨k, hk.symm⟩

theorem mem_tors {u : Kˣ} {k : ℤ} (hu : u ^ n = q ^ k) : (QuotientGroup.mk u : TateGroup q) ∈ Tors q n := by
  show (QuotientGroup.mk u : TateGroup q) ^ n = 1
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hu]
  exact Subgroup.zpow_mem_zpowers q k

theorem exists_lift (x : Tors q n) :
    ∃ (u : Kˣ) (k : ℤ), (x : TateGroup q) = QuotientGroup.mk u ∧ u ^ n = q ^ k := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (x : TateGroup q)
  have hmem : (QuotientGroup.mk u : TateGroup q) ∈ Tors q n := by
    rw [hu]
    exact x.2
  obtain ⟨k, hk⟩ := pow_of_mem q n hmem
  exact ⟨u, k, hu.symm, hk⟩

theorem key (hq : ∀ m : ℤ, q ^ m = 1 → m = 0) {u u' : Kˣ} {k k' : ℤ}
    (h : (QuotientGroup.mk u : TateGroup q) = QuotientGroup.mk u') (hu : u ^ n = q ^ k)
    (hu' : u' ^ n = q ^ k') : (k : ZMod n) = (k' : ZMod n) := by
  rw [QuotientGroup.eq] at h
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 h
  have hu'' : u' = u * q ^ j := by rw [hj, mul_inv_cancel_left]
  have h1 : q ^ (k + j * n - k') = 1 := by
    rw [zpow_sub, zpow_add, zpow_mul, zpow_natCast, ← hu, ← hu', hu'', mul_pow, mul_inv_cancel]
  have h2 := hq _ h1
  have h3 : k' = k + j * n := by linarith
  rw [h3]
  push_cast
  rw [ZMod.natCast_self, mul_zero, add_zero]

/-- The map to Z/n: the exponent k of a representative u with u^n = q^k. -/
noncomputable def piFun (x : Tors q n) : Multiplicative (ZMod n) :=
  Multiplicative.ofAdd (((exists_lift q n x).choose_spec.choose : ℤ) : ZMod n)

theorem piFun_eq (hq : ∀ m : ℤ, q ^ m = 1 → m = 0) (x : Tors q n) (u : Kˣ) (k : ℤ)
    (hx : (x : TateGroup q) = QuotientGroup.mk u) (hu : u ^ n = q ^ k) :
    piFun q n x = Multiplicative.ofAdd (k : ZMod n) := by
  unfold piFun
  have hs := (exists_lift q n x).choose_spec.choose_spec
  rw [key q n hq (hs.1.symm.trans hx) hs.2 hu]

theorem piFun_mul (hq : ∀ m : ℤ, q ^ m = 1 → m = 0) (x y : Tors q n) :
    piFun q n (x * y) = piFun q n x * piFun q n y := by
  obtain ⟨u, k, hx, hu⟩ := exists_lift q n x
  obtain ⟨v, l, hy, hv⟩ := exists_lift q n y
  have hxy : ((x * y : Tors q n) : TateGroup q) = QuotientGroup.mk (u * v) := by
    rw [Subgroup.coe_mul, hx, hy]
    rfl
  have huv : (u * v) ^ n = q ^ (k + l) := by rw [mul_pow, hu, hv, zpow_add]
  rw [piFun_eq q n hq x u k hx hu, piFun_eq q n hq y v l hy hv, piFun_eq q n hq (x * y) (u * v) (k + l) hxy huv,
    Int.cast_add, ofAdd_add]

/-- The homomorphism from the torsion subgroup to Z/n. -/
noncomputable def piHom (hq : ∀ m : ℤ, q ^ m = 1 → m = 0) : Tors q n →* Multiplicative (ZMod n) :=
  MonoidHom.mk' (piFun q n) (piFun_mul q n hq)

theorem piHom_eq (hq : ∀ m : ℤ, q ^ m = 1 → m = 0) (x : Tors q n) (u : Kˣ) (k : ℤ)
    (hx : (x : TateGroup q) = QuotientGroup.mk u) (hu : u ^ n = q ^ k) :
    piHom q n hq x = Multiplicative.ofAdd (k : ZMod n) :=
  piFun_eq q n hq x u k hx hu

theorem piHom_surj (hq : ∀ m : ℤ, q ^ m = 1 → m = 0) (hroot : ∀ a : Kˣ, ∃ b : Kˣ, b ^ n = a) :
    Function.Surjective (piHom q n hq) := by
  intro c
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd c)
  obtain ⟨b, hb⟩ := hroot q
  have hu : (b ^ k) ^ n = q ^ k := by
    rw [← hb, ← zpow_natCast (b ^ k) n, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  refine ⟨⟨QuotientGroup.mk (b ^ k), mem_tors q n hu⟩, ?_⟩
  rw [piHom_eq q n hq _ (b ^ k) k rfl hu, hk]
  rfl

theorem root_inj (hn : 0 < n) (hq : ∀ m : ℤ, q ^ m = 1 → m = 0) {w : Kˣ} (hw : w ^ n = 1)
    (h : w ∈ Subgroup.zpowers q) : w = 1 := by
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 h
  have h1 : q ^ (j * n) = 1 := by rw [zpow_mul, zpow_natCast, hj, hw]
  have h2 := hq _ h1
  have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hn.ne'
  have h3 : j = 0 := (mul_eq_zero.1 h2).resolve_right hn'
  rw [← hj, h3, zpow_zero]

theorem ker_iff (hq : ∀ m : ℤ, q ^ m = 1 → m = 0) (x : Tors q n) :
    piHom q n hq x = 1 ↔ ∃ ζ : Kˣ, ζ ^ n = 1 ∧ (x : TateGroup q) = QuotientGroup.mk ζ := by
  constructor
  · intro h
    obtain ⟨u, k, hx, hu⟩ := exists_lift q n x
    rw [piHom_eq q n hq x u k hx hu] at h
    have h0 : ((k : ℤ) : ZMod n) = 0 := h
    obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k n).1 h0
    refine ⟨u * q ^ (-j), ?_, ?_⟩
    · rw [mul_pow, hu, hj, ← zpow_natCast (q ^ (-j)) n, ← zpow_mul, ← zpow_add]
      have h1 : (n : ℤ) * j + -j * n = 0 := by ring
      rw [h1, zpow_zero]
    · rw [hx, QuotientGroup.eq, inv_mul_cancel_left]
      exact Subgroup.zpow_mem_zpowers q (-j)
  · rintro ⟨ζ, hζ, hx⟩
    have hu : ζ ^ n = q ^ (0 : ℤ) := by rw [hζ, zpow_zero]
    rw [piHom_eq q n hq x ζ 0 hx hu, Int.cast_zero]
    rfl

theorem card_tors (hn : 0 < n) (hq : ∀ m : ℤ, q ^ m = 1 → m = 0) (hroot : ∀ a : Kˣ, ∃ b : Kˣ, b ^ n = a) :
    Nat.card (Tors q n) = n * Nat.card {ζ : Kˣ // ζ ^ n = 1} := by
  have hmem : ∀ ζ : {ζ : Kˣ // ζ ^ n = 1}, (QuotientGroup.mk ζ.1 : TateGroup q) ∈ Tors q n := by
    intro ζ
    have hu : ζ.1 ^ n = q ^ (0 : ℤ) := by rw [ζ.2, zpow_zero]
    exact mem_tors q n hu
  let f : {ζ : Kˣ // ζ ^ n = 1} → (piHom q n hq).ker := fun ζ =>
    ⟨⟨QuotientGroup.mk ζ.1, hmem ζ⟩, (ker_iff q n hq _).2 ⟨ζ.1, ζ.2, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro ζ ξ h
      have h1 : (QuotientGroup.mk ζ.1 : TateGroup q) = QuotientGroup.mk ξ.1 :=
        congrArg (fun z : (piHom q n hq).ker => ((z : Tors q n) : TateGroup q)) h
      rw [QuotientGroup.eq] at h1
      have h2 : (ζ.1⁻¹ * ξ.1) ^ n = 1 := by rw [mul_pow, inv_pow, ζ.2, ξ.2, inv_one, one_mul]
      have h3 := root_inj q n hn hq h2 h1
      exact Subtype.ext (inv_mul_eq_one.1 h3)
    · intro z
      obtain ⟨ζ, hζ, hx⟩ := (ker_iff q n hq z.1).1 z.2
      exact ⟨⟨ζ, hζ⟩, Subtype.ext (Subtype.ext hx.symm)⟩
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (piHom q n hq).ker
  have h2 : Nat.card (Tors q n ⧸ (piHom q n hq).ker) = n := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (piHom q n hq) (piHom_surj q n hq hroot)).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [h1, h2, Nat.card_eq_of_bijective f hf]

theorem galois (hq : ∀ m : ℤ, q ^ m = 1 → m = 0) (σ : K ≃+* K) (hσ : σ (q : K) = (q : K)) (x : Tors q n) (u : Kˣ)
    (hx : (x : TateGroup q) = QuotientGroup.mk u) :
    (∃ ζ : Kˣ, ζ ^ n = 1 ∧ Units.map (σ : K →* K) u = ζ * u) ∧
      ∃ y : Tors q n, (y : TateGroup q) = QuotientGroup.mk (Units.map (σ : K →* K) u) ∧
        piHom q n hq y = piHom q n hq x := by
  have hmem : (QuotientGroup.mk u : TateGroup q) ∈ Tors q n := by
    rw [← hx]
    exact x.2
  obtain ⟨k, hk⟩ := pow_of_mem q n hmem
  have hσq : Units.map (σ : K →* K) q = q := Units.ext hσ
  have hσu : (Units.map (σ : K →* K) u) ^ n = q ^ k := by
    rw [← map_pow, hk, map_zpow, hσq]
  refine ⟨⟨Units.map (σ : K →* K) u * u⁻¹, ?_, ?_⟩, ⟨⟨QuotientGroup.mk (Units.map (σ : K →* K) u), mem_tors q n hσu⟩, rfl, ?_⟩⟩
  · rw [mul_pow, inv_pow, hσu, hk, mul_inv_cancel]
  · rw [inv_mul_cancel_right]
  · rw [piHom_eq q n hq _ (Units.map (σ : K →* K) u) k rfl hσu, piHom_eq q n hq x u k hx hk]

end OMA.P143462

open OMA.P143462 in
theorem OMA.solution : type_of% @OMA.S_mo_143462.main := by
  intro K _ q n hn hq hroot
  refine ⟨piHom q n hq, piHom_eq q n hq, piHom_surj q n hq hroot, ker_iff q n hq, ?_, card_tors q n hn hq hroot,
    galois q n hq⟩
  intro ζ hζ h
  exact root_inj q n hn hq hζ ((QuotientGroup.eq_one_iff ζ).1 h)
