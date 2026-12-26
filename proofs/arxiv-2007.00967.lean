import OMAStatements.S_arxiv_2007_00967

-- Credit: @GusEllerm

/-!
# Disproof of Gheri's conjecture (`arxiv-2007.00967`)

We refute `OMA.S_arxiv_2007_00967.main` using the finite special unitary group
`SU_5(4)` over `GF(16)` at the prime `p = 5`:

* `|GU_5(4)| = 4^10 * (4+1)(4^2-1)(4^3+1)(4^4-1)(4^5+1) = 1336098816000000`,
* `|SU_5(4)| = |GU_5(4)| / 5 = 267219763200000 = 5^5 * 85510324224`, so `sylowOrder 5 SU_5(4) = 3125`,
* a Sylow 5-subgroup `P = T ⋊ ⟨s⟩` has normalizer of order at most `625 * 20 = 12500`, giving
  `Nat.card (Sylow 5 SU_5(4)) ≥ 21377581056`,
* every 5-element of `SU_5(4)` satisfies `g^5 = 1`, hence is unitarily diagonalizable over `GF(16)`
  with eigenvalues in `μ_5` of product `1`; bounding the 26 conjugacy classes gives
  `numPElements 5 SU_5(4) ≤ 458955653125`,
* finally `458955653125^5 < 3125^5 * 21377581056^4`, refuting
  `(numPElements 5 G : ℝ) / (sylowOrder 5 G : ℝ) ≥ (Nat.card (Sylow 5 G) : ℝ) ^ (1 - 1 / 5)`.
-/

namespace OMA.Disproof_arxiv_2007_00967

open scoped BigOperators Pointwise
open Matrix Finset

noncomputable section
open Classical

/- ## Section 1: The finite field `GF(16)`, Frobenius involution `σ`, `U1`, and `F4` -/

abbrev F : Type := GaloisField 2 4

private instance : Fintype F := Fintype.ofFinite F

private lemma card_F : Fintype.card F = 16 := by
  have h := GaloisField.card 2 4 (by norm_num)
  rw [Nat.card_eq_fintype_card] at h
  simpa using h

private lemma charTwo_two : (2 : F) = 0 :=
  CharP.cast_eq_zero F 2

private lemma add_self_F (x : F) : x + x = 0 := by
  calc x + x = (2 : F) * x := by ring
    _ = 0 * x := by rw [charTwo_two]
    _ = 0 := zero_mul x

private lemma neg_eq_F (x : F) : -x = x :=
  neg_eq_of_add_eq_zero_left (add_self_F x)

private lemma add_eq_zero_iff_F (x y : F) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have := eq_neg_of_add_eq_zero_left h
    rwa [neg_eq_F] at this
  · rintro rfl
    exact add_self_F x

private lemma five_eq_one_F : (5 : F) = 1 := by
  have h : (5 : F) = (2 : F) * (2 : F) + 1 := by norm_num
  rw [h, charTwo_two]
  ring

/-- The involutive Frobenius automorphism `x ↦ x^4` on `GF(16)`. -/
def σ : F →+* F :=
  (frobenius F 2).comp (frobenius F 2)

private lemma σ_apply (x : F) : σ x = x ^ 4 := by
  simp only [σ, RingHom.coe_comp, Function.comp_apply, frobenius_def]
  ring

private lemma σ_σ (x : F) : σ (σ x) = x := by
  rw [σ_apply, σ_apply]
  have h : (x ^ 4) ^ 4 = x ^ 16 := by ring
  rw [h, ← card_F]
  exact FiniteField.pow_card x

private lemma σ_inj : Function.Injective σ :=
  Function.LeftInverse.injective σ_σ

private lemma card_F_units : Fintype.card Fˣ = 15 := by
  rw [Fintype.card_units, card_F]

/-- The subgroup of 5th roots of unity in `Fˣ`, i.e., elements of norm 1 (`u * σ u = 1`). -/
def U1 : Subgroup Fˣ :=
  MonoidHom.ker (powMonoidHom 5 : Fˣ →* Fˣ)

private lemma exists_prim_fifth_unit : ∃ ωu : Fˣ, orderOf ωu = 5 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = 15 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, card_F_units]
  refine ⟨g ^ 3, ?_⟩
  rw [orderOf_pow' g (by norm_num : (3 : ℕ) ≠ 0), hord]
  norm_num

def ωu : Fˣ := Classical.choose exists_prim_fifth_unit

private lemma orderOf_ωu : orderOf ωu = 5 := Classical.choose_spec exists_prim_fifth_unit

def ω : F := (ωu : F)

private lemma ω_ne_zero : ω ≠ 0 := ωu.ne_zero

private lemma ω_pow_five : ω ^ 5 = 1 := by
  have h : ωu ^ 5 = 1 := by
    rw [← orderOf_ωu]
    exact pow_orderOf_eq_one ωu
  have hval := congrArg Units.val h
  simpa [ω] using hval

private lemma ω_pow_eq_one_iff (k : ℕ) : ω ^ k = 1 ↔ 5 ∣ k := by
  have h : ω ^ k = 1 ↔ ωu ^ k = 1 := by
    constructor
    · intro hk; ext; simpa [ω] using hk
    · intro hk; simpa [ω] using congrArg Units.val hk
  rw [h, ← orderOf_dvd_iff_pow_eq_one, orderOf_ωu]

private lemma ω_pow_inj : Function.Injective (fun k : Fin 5 => ω ^ k.val) := by
  intro a b hab
  have h' : ωu ^ a.val = ωu ^ b.val := by ext; simpa [ω] using hab
  have heq : a.val % orderOf ωu = b.val % orderOf ωu := pow_inj_mod.mp h'
  rw [orderOf_ωu] at heq
  ext
  rwa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at heq

private lemma σ_ω_pow (k : ℕ) : σ (ω ^ k) = (ω ^ k)⁻¹ := by
  rw [σ_apply]
  apply eq_inv_of_mul_eq_one_left
  calc (ω ^ k) ^ 4 * ω ^ k = (ω ^ 5) ^ k := by ring
    _ = 1 ^ k := by rw [ω_pow_five]
    _ = 1 := one_pow k

private lemma mem_U1_iff_exists_fin5 (u : Fˣ) : u ∈ U1 ↔ ∃ k : Fin 5, u = ωu ^ k.val := by
  constructor
  · intro hu
    have hsub : (Finset.univ.image (fun k : Fin 5 => ωu ^ k.val)) ⊆
        Finset.univ.filter (fun x : Fˣ => x ^ 5 = 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      calc (ωu ^ k.val) ^ 5 = (ωu ^ 5) ^ k.val := by rw [← pow_mul, mul_comm, pow_mul]
        _ = 1 := by
          have : ωu ^ 5 = 1 := by rw [← orderOf_ωu]; exact pow_orderOf_eq_one ωu
          rw [this, one_pow]
    have hcard_le : (Finset.univ.filter (fun x : Fˣ => x ^ 5 = 1)).card ≤ 5 := by
      let P : Polynomial F := Polynomial.X ^ 5 - 1
      have hPne : P ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : Polynomial F => p.coeff 5) h0
        simp [P, Polynomial.coeff_one] at hc
      have hdeg : P.natDegree ≤ 5 := by
        calc (Polynomial.X ^ 5 - (1 : Polynomial F)).natDegree
            ≤ max (Polynomial.X ^ 5 : Polynomial F).natDegree (1 : Polynomial F).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ 5 := by simp
      have hinj : (Finset.univ.filter (fun x : Fˣ => x ^ 5 = 1)).card ≤
          (P.roots.toFinset).card := by
        refine Finset.card_le_card_of_injOn (fun x : Fˣ => (x : F)) ?_ ?_
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
          simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_one]
          have : (x : F) ^ 5 = 1 := by simpa using congrArg Units.val hx.2
          rw [this, sub_self]
        · intro x _ y _ hxy
          exact Units.ext hxy
      exact hinj.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg))
    have hcard_img : (Finset.univ.image (fun k : Fin 5 => ωu ^ k.val)).card = 5 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact ω_pow_inj (by simpa [ω] using congrArg Units.val hab)
    have heq : Finset.univ.image (fun k : Fin 5 => ωu ^ k.val) =
        Finset.univ.filter (fun x : Fˣ => x ^ 5 = 1) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : u ∈ Finset.univ.image (fun k : Fin 5 => ωu ^ k.val) := by
      rw [heq, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hu⟩
    rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    change (ωu ^ k.val) ^ 5 = 1
    have h5 : ωu ^ 5 = 1 := by rw [← orderOf_ωu]; exact pow_orderOf_eq_one ωu
    rw [← pow_mul, mul_comm, pow_mul, h5, one_pow]

private def u1Equiv : Fin 5 ≃ U1 :=
  Equiv.ofBijective
    (fun k => ⟨ωu ^ k.val, (mem_U1_iff_exists_fin5 _).mpr ⟨k, rfl⟩⟩)
    ⟨fun a b h => ω_pow_inj (by
        have := congrArg (fun x : U1 => (x.1 : F)) h
        simpa [ω] using this),
     fun ⟨u, hu⟩ => by
       obtain ⟨k, rfl⟩ := (mem_U1_iff_exists_fin5 u).mp hu
       exact ⟨k, rfl⟩⟩

private lemma card_U1 : Fintype.card U1 = 5 := by
  rw [← Fintype.card_congr u1Equiv, Fintype.card_fin]

private lemma sum_ω_pow (r : ℕ) :
    (∑ k : Fin 5, ω ^ (r * k.val)) = if 5 ∣ r then 1 else 0 := by
  split_ifs with hr
  · have hterm : ∀ k : Fin 5, ω ^ (r * k.val) = 1 := fun k =>
      (ω_pow_eq_one_iff _).mpr (dvd_mul_of_dvd_left hr _)
    simp [hterm, five_eq_one_F]
  · have hne : ω ^ r ≠ 1 := mt (ω_pow_eq_one_iff r).mp hr
    have hmul : (ω ^ r - 1) * ∑ k : Fin 5, ω ^ (r * k.val) = 0 := by
      have hgeom : (∑ k : Fin 5, (ω ^ r) ^ k.val) * (ω ^ r - 1) = (ω ^ r) ^ 5 - 1 := by
        rw [Fin.sum_univ_eq_sum_range]
        exact geom_sum_mul (ω ^ r) 5
      have hrew : (∑ k : Fin 5, ω ^ (r * k.val)) = ∑ k : Fin 5, (ω ^ r) ^ k.val := by
        congr 1; ext k; rw [pow_mul]
      rw [mul_comm, hrew, hgeom, ← pow_mul, mul_comm r 5, pow_mul, ω_pow_five, one_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

private lemma card_F4_le : Fintype.card {x : F // σ x = x} ≤ 4 := by
  let P : Polynomial F := Polynomial.X ^ 4 - Polynomial.X
  have hPne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial F => p.coeff 4) h0
    simp [P, Polynomial.coeff_X] at hc
  have hdeg : P.natDegree ≤ 4 := by
    calc (Polynomial.X ^ 4 - Polynomial.X : Polynomial F).natDegree
        ≤ max (Polynomial.X ^ 4 : Polynomial F).natDegree (Polynomial.X : Polynomial F).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ 4 := by simp
  have hinj : Fintype.card {x : F // σ x = x} ≤ (P.roots.toFinset).card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun x : {x : F // σ x = x} => x.1) ?_ ?_
    · intro x _
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      have hx := x.2
      rw [σ_apply] at hx
      rw [hx, sub_self]
    · intro x _ y _ hxy
      exact Subtype.ext hxy
  exact hinj.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg))

private lemma card_norm_range :
    Fintype.card (powMonoidHom 5 : Fˣ →* Fˣ).range = 3 := by
  have heq := Fintype.card_congr (QuotientGroup.quotientKerEquivRange (powMonoidHom 5 : Fˣ →* Fˣ)).toEquiv
  have hmul := Subgroup.card_mul_index U1
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_U1, card_F_units] at hmul
  have hidx : Fintype.card (Fˣ ⧸ (powMonoidHom 5 : Fˣ →* Fˣ).ker) = U1.index := by
    rw [← Nat.card_eq_fintype_card]; rfl
  rw [← heq, hidx]
  omega

private lemma mem_norm_range_fixed (y : Fˣ) (hy : y ∈ (powMonoidHom 5 : Fˣ →* Fˣ).range) :
    σ (y : F) = (y : F) := by
  rcases hy with ⟨x, rfl⟩
  change σ ((x : F) ^ 5) = (x : F) ^ 5
  rw [σ_apply]
  have h1 : ((x : F) ^ 5) ^ 4 = (x : F) ^ 16 * (x : F) ^ 4 := by ring
  rw [h1, ← card_F, FiniteField.pow_card]
  ring

private lemma exists_norm_eq {c : F} (hc0 : c ≠ 0) (hc : σ c = c) :
    ∃ x : F, σ x * x = c := by
  let S : Finset F := Finset.univ.filter (fun x : F => σ x = x)
  let T : Finset F :=
    insert 0 (Finset.univ.image (fun y : (powMonoidHom 5 : Fˣ →* Fˣ).range => (y.1 : F)))
  have hTsub : T ⊆ S := by
    intro a ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact map_zero σ
    · rcases Finset.mem_image.mp ha' with ⟨y, _, rfl⟩
      exact mem_norm_range_fixed y.1 y.2
  have h0not : (0 : F) ∉ Finset.univ.image (fun y : (powMonoidHom 5 : Fˣ →* Fˣ).range => (y.1 : F)) := by
    intro h
    rcases Finset.mem_image.mp h with ⟨y, _, hy⟩
    exact y.1.ne_zero hy
  have hTcard : T.card = 4 := by
    rw [Finset.card_insert_of_notMem h0not, Finset.card_image_of_injective]
    · rw [Finset.card_univ, card_norm_range]
    · intro a b hab; exact Subtype.ext (Units.ext hab)
  have hScard : S.card ≤ 4 := by
    simpa [S, Fintype.card_subtype] using card_F4_le
  have hTS : T = S := Finset.eq_of_subset_of_card_le hTsub (by omega)
  have hcT : c ∈ T := by
    rw [hTS, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hc⟩
  rcases Finset.mem_insert.mp hcT with rfl | hc'
  · exact absurd rfl hc0
  · rcases Finset.mem_image.mp hc' with ⟨⟨y, ⟨x, rfl⟩⟩, _, rfl⟩
    refine ⟨(x : F), ?_⟩
    rw [σ_apply]
    change (x : F) ^ 4 * (x : F) = (x : F) ^ 5
    ring

private lemma card_F4_nonzero : Fintype.card {c : F // c ≠ 0 ∧ σ c = c} = 3 := by
  let e : {c : F // c ≠ 0 ∧ σ c = c} ≃ (powMonoidHom 5 : Fˣ →* Fˣ).range :=
    Equiv.ofBijective
      (fun c => ⟨Units.mk0 c.1 c.2.1, by
        obtain ⟨x, hx⟩ := exists_norm_eq c.2.1 c.2.2
        have hx0 : x ≠ 0 := by
          rintro rfl; simp at hx; exact c.2.1 hx.symm
        refine ⟨Units.mk0 x hx0, ?_⟩
        ext
        change x ^ 5 = c.1
        rw [← hx, σ_apply]; ring⟩)
      ⟨fun a b h => Subtype.ext (by simpa using congrArg (fun z => (z.1 : F)) h),
       fun y => ⟨⟨(y.1 : F), y.1.ne_zero, mem_norm_range_fixed y.1 y.2⟩, by
         ext; rfl⟩⟩
  rw [Fintype.card_congr e, card_norm_range]

private lemma card_norm_fiber_zero :
    Fintype.card {x : F // σ x * x = 0} = 1 := by
  have h : ∀ x : F, σ x * x = 0 ↔ x = 0 := by
    intro x
    rw [σ_apply]
    constructor
    · intro hx
      have : x ^ 5 = 0 := by calc x ^ 5 = x ^ 4 * x := by ring
        _ = 0 := hx
      exact eq_zero_of_pow_eq_zero this
    · rintro rfl; ring
  rw [Fintype.card_congr (Equiv.subtypeEquivRight h)]
  exact Fintype.card_unique

private lemma card_norm_fiber_nonzero {c : F} (hc0 : c ≠ 0) (hc : σ c = c) :
    Fintype.card {x : F // σ x * x = c} = 5 := by
  obtain ⟨x0, hx0⟩ := exists_norm_eq hc0 hc
  have hx0_ne : x0 ≠ 0 := by
    rintro rfl; simp at hx0; exact hc0 hx0.symm
  let e : U1 ≃ {x : F // σ x * x = c} :=
    Equiv.ofBijective
      (fun u => ⟨x0 * (u.1 : F), by
        rw [map_mul]
        have hu1 : σ (u.1 : F) * (u.1 : F) = 1 := by
          rw [σ_apply]
          have h5 : (u.1 : F) ^ 5 = 1 := by simpa using congrArg Units.val u.2
          calc (u.1 : F) ^ 4 * (u.1 : F) = (u.1 : F) ^ 5 := by ring
            _ = 1 := h5
        calc σ x0 * σ (u.1 : F) * (x0 * (u.1 : F))
            = (σ x0 * x0) * (σ (u.1 : F) * (u.1 : F)) := by ring
          _ = c * 1 := by rw [hx0, hu1]
          _ = c := mul_one c⟩)
      ⟨fun a b h => by
         have hab : x0 * (a.1 : F) = x0 * (b.1 : F) := congrArg Subtype.val h
         exact Subtype.ext (Units.ext (mul_left_cancel₀ hx0_ne hab)),
       fun ⟨x, hx⟩ => by
         have hxne : x ≠ 0 := by rintro rfl; simp at hx; exact hc0 hx.symm
         let u : Fˣ := Units.mk0 (x * x0⁻¹) (mul_ne_zero hxne (inv_ne_zero hx0_ne))
         have hu : u ∈ U1 := by
           change u ^ 5 = 1
           ext
           change (x * x0⁻¹) ^ 5 = 1
           have h1 : x ^ 5 = c := by rw [← hx, σ_apply]; ring
           have h2 : x0 ^ 5 = c := by rw [← hx0, σ_apply]; ring
           rw [mul_pow, inv_pow, h1, h2, mul_inv_cancel₀ hc0]
         refine ⟨⟨u, hu⟩, ?_⟩
         ext
         change x0 * (x * x0⁻¹) = x
         field_simp [hx0_ne]⟩
  rw [← Fintype.card_congr e, card_U1]

private lemma exists_not_fixed_σ : ∃ α : F, σ α ≠ α := by
  by_contra h
  push Not at h
  have h16 : Fintype.card F ≤ 4 := by
    have e : F ≃ {x : F // σ x = x} :=
      ⟨fun x => ⟨x, h x⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e]
    exact card_F4_le
  rw [card_F] at h16
  omega

/- ## Section 2: Hermitian form, vector counts, Gram–Schmidt, `GU n`, and `SU 5` -/

def herm {n : ℕ} (v w : Fin n → F) : F :=
  ∑ i, σ (v i) * w i

private lemma herm_conj_symm {n : ℕ} (v w : Fin n → F) : σ (herm v w) = herm w v := by
  simp only [herm, map_sum, map_mul, σ_σ, mul_comm]

private lemma herm_self_fixed {n : ℕ} (v : Fin n → F) : σ (herm v v) = herm v v :=
  herm_conj_symm v v

private lemma herm_add_right {n : ℕ} (u v w : Fin n → F) :
    herm u (v + w) = herm u v + herm u w := by
  simp [herm, mul_add, Finset.sum_add_distrib]

private lemma herm_add_left {n : ℕ} (u v w : Fin n → F) :
    herm (u + v) w = herm u w + herm v w := by
  simp [herm, map_add, add_mul, Finset.sum_add_distrib]

private lemma herm_smul_right {n : ℕ} (c : F) (v w : Fin n → F) :
    herm v (c • w) = c * herm v w := by
  simp only [herm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1; ext i; ring

private lemma herm_smul_left {n : ℕ} (c : F) (v w : Fin n → F) :
    herm (c • v) w = σ c * herm v w := by
  simp only [herm, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  congr 1; ext i; ring

private lemma herm_sum_right {n : ℕ} {ι : Type*} (s : Finset ι) (u : Fin n → F)
    (f : ι → Fin n → F) : herm u (∑ i ∈ s, f i) = ∑ i ∈ s, herm u (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [herm]
  | cons a s ha ih =>
    rw [Finset.sum_cons, herm_add_right, ih, Finset.sum_cons]

private lemma herm_zero_right {n : ℕ} (v : Fin n → F) : herm v 0 = 0 := by
  simp [herm]

private lemma herm_zero_left {n : ℕ} (v : Fin n → F) : herm 0 v = 0 := by
  simp [herm]

private lemma herm_neg_right {n : ℕ} (v w : Fin n → F) : herm v (-w) = herm v w := by
  simp [herm, neg_eq_F]

private lemma herm_sub_right {n : ℕ} (u v w : Fin n → F) :
    herm u (v - w) = herm u v + herm u w := by
  rw [sub_eq_add_neg, herm_add_right, herm_neg_right]

private lemma herm_eq_zero_of_forall {n : ℕ} {v : Fin n → F}
    (hv : ∀ w, herm v w = 0) : v = 0 := by
  ext i
  have h := hv (Pi.single i 1)
  simp only [herm, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at h
  exact σ_inj (by rw [h]; exact (map_zero σ).symm)

private def N0 (n : ℕ) : ℕ :=
  Fintype.card {v : Fin n → F // herm v v = 0}

private def N1 (n : ℕ) : ℕ :=
  Fintype.card {v : Fin n → F // herm v v = 1}

private lemma N0_zero : N0 0 = 1 := by
  have h : ∀ v : Fin 0 → F, herm v v = 0 := fun _ => by simp [herm]
  rw [N0, Fintype.card_congr (Equiv.subtypeEquivRight (fun v => ⟨fun _ => trivial, fun _ => h v⟩))]
  simp

private lemma N0_succ_rec (n : ℕ) : N0 (n + 1) + 4 * N0 n = 5 * 16 ^ n := by
  let e1 : {v : Fin (n + 1) → F // herm v v = 0} ≃
      Σ v' : Fin n → F, {x : F // σ x * x = herm v' v'} :=
    { toFun := fun ⟨v, hv⟩ =>
        ⟨fun i => v i.succ, ⟨v 0, by
          rw [herm, Fin.sum_univ_succ] at hv
          exact (add_eq_zero_iff_F _ _).mp hv⟩⟩
      invFun := fun ⟨v', ⟨x, hx⟩⟩ =>
        ⟨Fin.cons x v', by
          rw [herm, Fin.sum_univ_succ]
          exact (add_eq_zero_iff_F _ _).mpr hx⟩
      left_inv := fun ⟨v, _⟩ => by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      right_inv := fun ⟨v', ⟨x, _⟩⟩ => by
        ext <;> simp }
  have hcard : N0 (n + 1) = ∑ v' : Fin n → F, Fintype.card {x : F // σ x * x = herm v' v'} := by
    rw [N0, Fintype.card_congr e1, Fintype.card_sigma]
  have hterm : ∀ v' : Fin n → F,
      Fintype.card {x : F // σ x * x = herm v' v'} = if herm v' v' = 0 then 1 else 5 := by
    intro v'
    split_ifs with h0
    · rw [h0]; exact card_norm_fiber_zero
    · exact card_norm_fiber_nonzero h0 (herm_self_fixed v')
  rw [hcard]
  simp_rw [hterm]
  have hsplit : (∑ v' : Fin n → F, if herm v' v' = 0 then (1 : ℕ) else 5) +
      4 * (Finset.univ.filter (fun v' : Fin n → F => herm v' v' = 0)).card =
      ∑ _v' : Fin n → F, 5 := by
    have h4 : 4 * (Finset.univ.filter (fun v' : Fin n → F => herm v' v' = 0)).card =
        ∑ v' : Fin n → F, if herm v' v' = 0 then (4 : ℕ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h4, ← Finset.sum_add_distrib]
    congr 1; ext v'; split_ifs <;> omega
  have hN0 : (Finset.univ.filter (fun v' : Fin n → F => herm v' v' = 0)).card = N0 n := by
    rw [N0, Fintype.card_subtype]
  have htot : (∑ _v' : Fin n → F, (5 : ℕ)) = 5 * 16 ^ n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_F, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  rw [hN0, htot] at hsplit
  exact hsplit

private lemma card_herm_eq_N1 (n : ℕ) {c : F} (hc0 : c ≠ 0) (hc : σ c = c) :
    Fintype.card {v : Fin n → F // herm v v = c} = N1 n := by
  obtain ⟨l0, hl0⟩ := exists_norm_eq hc0 hc
  have hl0_ne : l0 ≠ 0 := by rintro rfl; simp at hl0; exact hc0 hl0.symm
  let e : {v : Fin n → F // herm v v = 1} ≃ {v : Fin n → F // herm v v = c} :=
    { toFun := fun ⟨v, hv⟩ => ⟨l0 • v, by
        rw [herm_smul_left, herm_smul_right, hv, mul_one, hl0]⟩
      invFun := fun ⟨v, hv⟩ => ⟨l0⁻¹ • v, by
        rw [herm_smul_left, herm_smul_right, hv, map_inv₀]
        have : (σ l0)⁻¹ * (l0⁻¹ * c) = (σ l0 * l0)⁻¹ * c := by ring
        rw [this, hl0, inv_mul_cancel₀ hc0]⟩
      left_inv := fun ⟨v, _⟩ => by ext i; simp [hl0_ne]
      right_inv := fun ⟨v, _⟩ => by ext i; simp [hl0_ne] }
  rw [N1, Fintype.card_congr e]

private lemma N0_add_three_N1 (n : ℕ) : N0 n + 3 * N1 n = 16 ^ n := by
  have htot : Fintype.card (Fin n → F) = 16 ^ n := by
    rw [Fintype.card_fun, card_F, Fintype.card_fin]
  have hpart : Fintype.card (Fin n → F) =
      N0 n + Fintype.card {v : Fin n → F // herm v v ≠ 0} := by
    rw [N0]
    have hc := Fintype.card_subtype_compl (fun v : Fin n → F => herm v v = 0)
    have hle : Fintype.card {v : Fin n → F // herm v v = 0} ≤ Fintype.card (Fin n → F) :=
      Fintype.card_subtype_le _
    have hne : Fintype.card {v : Fin n → F // herm v v ≠ 0} =
        Fintype.card {v : Fin n → F // ¬ herm v v = 0} := rfl
    omega
  let e : {v : Fin n → F // herm v v ≠ 0} ≃
      Σ c : {c : F // c ≠ 0 ∧ σ c = c}, {v : Fin n → F // herm v v = c.1} :=
    { toFun := fun ⟨v, hv⟩ => ⟨⟨herm v v, hv, herm_self_fixed v⟩, ⟨v, rfl⟩⟩
      invFun := fun ⟨c, ⟨v, hv⟩⟩ => ⟨v, hv ▸ c.2.1⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, rfl⟩⟩ => rfl }
  have hnz : Fintype.card {v : Fin n → F // herm v v ≠ 0} = 3 * N1 n := by
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hconst : ∀ c : {c : F // c ≠ 0 ∧ σ c = c},
        Fintype.card {v : Fin n → F // herm v v = c.1} = N1 n :=
      fun c => card_herm_eq_N1 n c.2.1 c.2.2
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, card_F4_nonzero, smul_eq_mul]
  rw [htot, hnz] at hpart
  exact hpart.symm

private lemma N1_vals :
    N1 1 = 5 ∧ N1 2 = 60 ∧ N1 3 = 1040 ∧ N1 4 = 16320 ∧ N1 5 = 262400 := by
  have h0 := N0_zero
  have r0 := N0_succ_rec 0
  have r1 := N0_succ_rec 1
  have r2 := N0_succ_rec 2
  have r3 := N0_succ_rec 3
  have r4 := N0_succ_rec 4
  have s1 := N0_add_three_N1 1
  have s2 := N0_add_three_N1 2
  have s3 := N0_add_three_N1 3
  have s4 := N0_add_three_N1 4
  have s5 := N0_add_three_N1 5
  norm_num at r0 r1 r2 r3 r4 s1 s2 s3 s4 s5
  omega

/-- Non-degeneracy of the Hermitian form on a subspace `W ≤ (Fin n → F)`. -/
private def NondegOn {n : ℕ} (W : Submodule F (Fin n → F)) : Prop :=
  ∀ u ∈ W, (∀ w ∈ W, herm u w = 0) → u = 0

private lemma exists_unit_vec {n : ℕ} {W : Submodule F (Fin n → F)}
    (hnd : NondegOn W) (hpos : 0 < Module.finrank F W) :
    ∃ u ∈ W, herm u u = 1 := by
  have hne : ∃ u ∈ W, herm u u ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ u ∈ W, ∀ w ∈ W, herm u w = 0 := by
      intro u hu w hw
      have h1 : herm u w + σ (herm u w) = 0 := by
        have hsum := hall (u + w) (W.add_mem hu hw)
        rw [herm_add_left, herm_add_right, herm_add_right, hall u hu, hall w hw,
          zero_add, add_zero, ← herm_conj_symm u w] at hsum
        exact hsum
      have hsym : σ (herm u w) = herm u w := ((add_eq_zero_iff_F _ _).mp h1).symm
      obtain ⟨α, hα⟩ := exists_not_fixed_σ
      have h2 : herm u (α • w) + σ (herm u (α • w)) = 0 := by
        have hsum := hall (u + α • w) (W.add_mem hu (W.smul_mem α hw))
        rw [herm_add_left, herm_add_right, herm_add_right, hall u hu,
          hall (α • w) (W.smul_mem α hw), zero_add, add_zero, ← herm_conj_symm u (α • w)] at hsum
        exact hsum
      rw [herm_smul_right, map_mul, hsym] at h2
      have h3 : (α + σ α) * herm u w = 0 := by linear_combination h2
      have hαne : α + σ α ≠ 0 := by
        intro hz
        exact hα ((add_eq_zero_iff_F _ _).mp hz).symm
      exact (mul_eq_zero.mp h3).resolve_left hαne
    have hWbot : W = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      exact hnd u hu (hzero u hu)
    rw [hWbot, finrank_bot] at hpos
    omega
  obtain ⟨u, huW, hu0⟩ := hne
  obtain ⟨l0, hl0⟩ := exists_norm_eq (inv_ne_zero hu0) (by rw [map_inv₀, herm_self_fixed])
  refine ⟨l0 • u, W.smul_mem l0 huW, ?_⟩
  rw [herm_smul_left, herm_smul_right]
  calc σ l0 * (l0 * herm u u) = (σ l0 * l0) * herm u u := by ring
    _ = (herm u u)⁻¹ * herm u u := by rw [hl0]
    _ = 1 := inv_mul_cancel₀ hu0

private lemma exists_onb {n : ℕ} : ∀ (k : ℕ) (W : Submodule F (Fin n → F)),
    NondegOn W → Module.finrank F W = k →
    ∃ b : Fin k → Fin n → F, (∀ i, b i ∈ W) ∧
      (∀ i j, herm (b i) (b j) = if i = j then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    intro W _ _
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro W hnd hdim
    obtain ⟨u, huW, hu1⟩ := exists_unit_vec hnd (by omega)
    let W' : Submodule F (Fin n → F) :=
      { carrier := {w : Fin n → F | w ∈ W ∧ herm u w = 0}
        add_mem' := fun ha hb => ⟨W.add_mem ha.1 hb.1, by rw [herm_add_right, ha.2, hb.2, add_zero]⟩
        zero_mem' := ⟨W.zero_mem, herm_zero_right u⟩
        smul_mem' := fun c _ ha => ⟨W.smul_mem c ha.1, by rw [herm_smul_right, ha.2, mul_zero]⟩ }
    have hdecomp : ∀ w ∈ W, w - herm u w • u ∈ W' := by
      intro w hw
      refine ⟨W.sub_mem hw (W.smul_mem _ huW), ?_⟩
      rw [herm_sub_right, herm_smul_right, hu1, mul_one, add_self_F]
    have hnd' : NondegOn W' := by
      intro x hxW' hxperp
      apply hnd x hxW'.1
      intro w hw
      have hw' := hxperp (w - herm u w • u) (hdecomp w hw)
      rw [herm_sub_right, herm_smul_right] at hw'
      have hxu : herm x u = 0 := by
        have := congrArg σ hxW'.2
        rwa [herm_conj_symm, map_zero] at this
      rw [hxu, mul_zero, add_zero] at hw'
      exact hw'
    have hsup : (Submodule.span F {u}) ⊔ W' = W := by
      apply le_antisymm
      · refine sup_le ?_ (fun w hw => hw.1)
        rw [Submodule.span_singleton_le_iff_mem]
        exact huW
      · intro w hw
        have h1 : herm u w • u ∈ Submodule.span F {u} :=
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
        have h2 : w - herm u w • u ∈ W' := hdecomp w hw
        have hsum : herm u w • u + (w - herm u w • u) = w := add_sub_cancel _ _
        rw [← hsum]
        exact Submodule.add_mem_sup h1 h2
    have hinf : (Submodule.span F {u}) ⊓ W' = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x ⟨hx1, hx2⟩
      rcases Submodule.mem_span_singleton.mp hx1 with ⟨c, rfl⟩
      have h0 := hx2.2
      rw [herm_smul_right, hu1, mul_one] at h0
      simp [h0]
    have hu_ne : u ≠ 0 := by
      rintro rfl; rw [herm_zero_left] at hu1; exact zero_ne_one hu1
    have hdim_u : Module.finrank F (Submodule.span F {u}) = 1 :=
      finrank_span_singleton hu_ne
    have hdim_add := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F {u}) W'
    rw [hsup, hinf, finrank_bot, add_zero, hdim, hdim_u] at hdim_add
    have hdim' : Module.finrank F W' = k := by omega
    obtain ⟨b', hb'W', hb'onb⟩ := ih W' hnd' hdim'
    refine ⟨Fin.cons u b', ?_, ?_⟩
    · intro i
      refine Fin.cases huW (fun j => (hb'W' j).1) i
    · intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · simpa using hu1
        · intro j'
          simp only [Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
          exact (hb'W' j').2
      · intro i'
        refine Fin.cases ?_ ?_ j
        · simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte]
          have := congrArg σ (hb'W' i').2
          rwa [herm_conj_symm, map_zero] at this
        · intro j'
          simp only [Fin.cons_succ, Fin.succ_inj]
          exact hb'onb i' j'

/-- Conjugate transpose of a matrix over `GF(16)` with respect to `σ`. -/
def conjTrans {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => σ (A j i)

private lemma conjTrans_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    conjTrans A i j = σ (A j i) := rfl

private lemma conjTrans_one {n : ℕ} : conjTrans (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [conjTrans_apply]
  · simp [conjTrans_apply, hij, Ne.symm hij]

private lemma conjTrans_conjTrans {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    conjTrans (conjTrans A) = A := by
  ext i j
  simp [conjTrans_apply, σ_σ]

private lemma conjTrans_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    conjTrans (A * B) = conjTrans B * conjTrans A := by
  ext i j
  simp only [conjTrans_apply, Matrix.mul_apply, map_sum, map_mul, mul_comm]

private lemma conjTrans_mul_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (conjTrans A * B) i j = herm (fun k => A k i) (fun k => B k j) := rfl

private lemma det_conjTrans {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    (conjTrans A).det = σ A.det := by
  have h : conjTrans A = σ.mapMatrix A.transpose := by ext i j; rfl
  rw [h, ← RingHom.map_det, Matrix.det_transpose]

/-- The finite unitary group `GU_n(4)`. -/
abbrev GU (n : ℕ) : Type :=
  {A : Matrix (Fin n) (Fin n) F // conjTrans A * A = 1}

private lemma GU.ext {n : ℕ} {A B : GU n} (h : A.1 = B.1) : A = B := Subtype.ext h

instance (n : ℕ) : Fintype (GU n) :=
  Subtype.fintype _

instance (n : ℕ) : Group (GU n) where
  mul A B := ⟨A.1 * B.1, by
    rw [conjTrans_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (conjTrans A.1), A.2,
      Matrix.one_mul, B.2]⟩
  mul_assoc A B C := GU.ext (Matrix.mul_assoc A.1 B.1 C.1)
  one := ⟨1, by rw [conjTrans_one, Matrix.one_mul]⟩
  one_mul A := GU.ext (Matrix.one_mul A.1)
  mul_one A := GU.ext (Matrix.mul_one A.1)
  inv A := ⟨conjTrans A.1, by
    rw [conjTrans_conjTrans]
    exact mul_eq_one_comm.mp A.2⟩
  inv_mul_cancel A := GU.ext A.2

private lemma GU_mul_val {n : ℕ} (A B : GU n) : (A * B).1 = A.1 * B.1 := rfl
private lemma GU_one_val {n : ℕ} : (1 : GU n).1 = 1 := rfl
private lemma GU_inv_val {n : ℕ} (A : GU n) : (A⁻¹).1 = conjTrans A.1 := rfl

private lemma GU_pow_val {n : ℕ} (A : GU n) (k : ℕ) : (A ^ k).1 = A.1 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, GU_mul_val, ih]

private lemma GU_herm_mulVec {n : ℕ} (A : GU n) (v w : Fin n → F) :
    herm (A.1.mulVec v) (A.1.mulVec w) = herm v w := by
  simp only [herm, Matrix.mulVec, dotProduct, map_sum, map_mul]
  calc ∑ i, (∑ j, σ (A.1 i j) * σ (v j)) * ∑ k, A.1 i k * w k
      = ∑ j, ∑ k, (∑ i, σ (A.1 i j) * A.1 i k) * (σ (v j) * w k) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1; ext j
        rw [Finset.sum_comm]
        congr 1; ext k
        congr 1; ext i; ring
    _ = ∑ j, ∑ k, (if j = k then 1 else 0) * (σ (v j) * w k) := by
        congr 1; ext j; congr 1; ext k
        have hjk := congrFun (congrFun A.2 j) k
        simp only [Matrix.mul_apply, conjTrans_apply, Matrix.one_apply] at hjk
        rw [hjk]
    _ = ∑ j, σ (v j) * w j := by simp

private lemma card_GU_zero : Fintype.card (GU 0) = 1 := by
  let _ : Unique (GU 0) :=
    { default := 1
      uniq := fun A => GU.ext (by ext i; exact i.elim0) }
  exact Fintype.card_unique

private lemma exists_GU_with_col0 {n : ℕ} (v : Fin (n + 1) → F) (hv : herm v v = 1) :
    ∃ A : GU (n + 1), ∀ i, A.1 i 0 = v i := by
  let W : Submodule F (Fin (n + 1) → F) :=
    { carrier := {w | herm v w = 0}
      add_mem' := fun ha hb => by change herm v (_ + _) = 0; rw [herm_add_right, ha, hb, add_zero]
      zero_mem' := herm_zero_right v
      smul_mem' := fun c _ ha => by change herm v (c • _) = 0; rw [herm_smul_right, ha, mul_zero] }
  have hdecomp : ∀ w : Fin (n + 1) → F, w - herm v w • v ∈ W := by
    intro w
    change herm v (w - herm v w • v) = 0
    rw [herm_sub_right, herm_smul_right, hv, mul_one, add_self_F]
  have hnd : NondegOn W := by
    intro x hx hxperp
    apply herm_eq_zero_of_forall
    intro w
    have hw' := hxperp (w - herm v w • v) (hdecomp w)
    rw [herm_sub_right, herm_smul_right] at hw'
    have hxv : herm x v = 0 := by
      have := congrArg σ hx
      rwa [herm_conj_symm, map_zero] at this
    rw [hxv, mul_zero, add_zero] at hw'
    exact hw'
  have hsup : (Submodule.span F {v}) ⊔ W = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have h1 : herm v w • v ∈ Submodule.span F {v} :=
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
    have h2 : w - herm v w • v ∈ W := hdecomp w
    rw [← add_sub_cancel (herm v w • v) w]
    exact Submodule.add_mem_sup h1 h2
  have hinf : (Submodule.span F {v}) ⊓ W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hx1, hx2⟩
    rcases Submodule.mem_span_singleton.mp hx1 with ⟨c, rfl⟩
    change herm v (c • v) = 0 at hx2
    rw [herm_smul_right, hv, mul_one] at hx2
    simp [hx2]
  have hvne : v ≠ 0 := by rintro rfl; rw [herm_zero_left] at hv; exact zero_ne_one hv
  have hdim_add := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F {v}) W
  rw [hsup, hinf, finrank_bot, add_zero, finrank_top, Module.finrank_pi, Fintype.card_fin,
    finrank_span_singleton hvne] at hdim_add
  obtain ⟨b, hbW, hbonb⟩ := exists_onb n W hnd (by omega)
  let cols : Fin (n + 1) → Fin (n + 1) → F := Fin.cons v b
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) F := Matrix.of fun i j => cols j i
  have hM : conjTrans M * M = 1 := by
    ext j k
    rw [conjTrans_mul_apply, Matrix.one_apply]
    change herm (cols j) (cols k) = if j = k then 1 else 0
    refine Fin.cases ?_ ?_ j
    · refine Fin.cases ?_ ?_ k
      · simpa [cols] using hv
      · intro k'
        simp only [cols, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero k').symm, ↓reduceIte]
        exact hbW k'
    · intro j'
      refine Fin.cases ?_ ?_ k
      · simp only [cols, Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte]
        have := congrArg σ (hbW j')
        rwa [herm_conj_symm, map_zero] at this
      · intro k'
        simp only [cols, Fin.cons_succ, Fin.succ_inj]
        exact hbonb j' k'
  exact ⟨⟨M, hM⟩, fun i => rfl⟩

private lemma card_GU_succ (n : ℕ) :
    Fintype.card (GU (n + 1)) = N1 (n + 1) * Fintype.card (GU n) := by
  let col0 : GU (n + 1) → {v : Fin (n + 1) → F // herm v v = 1} :=
    fun A => ⟨fun i => A.1 i 0, by
      have h00 := congrFun (congrFun A.2 0) 0
      simpa [conjTrans_mul_apply] using h00⟩
  let e1 : GU (n + 1) ≃ Σ v : {v : Fin (n + 1) → F // herm v v = 1},
      {A : GU (n + 1) // col0 A = v} :=
    (Equiv.sigmaFiberEquiv col0).symm
  rw [Fintype.card_congr e1, Fintype.card_sigma, N1]
  have hfiber : ∀ v : {v : Fin (n + 1) → F // herm v v = 1},
      Fintype.card {A : GU (n + 1) // col0 A = v} = Fintype.card (GU n) := by
    intro v
    obtain ⟨U, hU⟩ := exists_GU_with_col0 v.1 v.2
    let e0 : Fin (n + 1) → F := Pi.single 0 1
    let toBlock : {A : GU (n + 1) // col0 A = v} → GU n := fun ⟨A, hA⟩ =>
      let B := U⁻¹ * A
      ⟨Matrix.of fun i j => B.1 i.succ j.succ, by
        have hBcol0 : ∀ i, B.1 i 0 = e0 i := by
          intro i
          change (conjTrans U.1 * A.1) i 0 = e0 i
          have hAcol : ∀ k, A.1 k 0 = U.1 k 0 := fun k => by
            rw [hU k]; exact congrFun (congrArg Subtype.val hA) k
          calc (conjTrans U.1 * A.1) i 0
              = ∑ k, σ (U.1 k i) * A.1 k 0 := rfl
            _ = ∑ k, σ (U.1 k i) * U.1 k 0 := by congr 1; ext k; rw [hAcol k]
            _ = (conjTrans U.1 * U.1) i 0 := rfl
            _ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i 0 := by rw [U.2]
            _ = e0 i := by simp [Matrix.one_apply, e0, Pi.single_apply]
        have hBrow0 : ∀ j : Fin n, B.1 0 j.succ = 0 := by
          intro j
          have h0j := congrFun (congrFun B.2 0) j.succ
          rw [conjTrans_mul_apply, herm, Fin.sum_univ_succ] at h0j
          simp only [hBcol0, e0, Pi.single_eq_same, map_one, one_mul,
            Pi.single_eq_of_ne (Fin.succ_ne_zero _), map_zero, zero_mul, Finset.sum_const_zero,
            add_zero, Matrix.one_apply, (Fin.succ_ne_zero j).symm, ↓reduceIte] at h0j
          exact h0j
        ext i j
        have hij := congrFun (congrFun B.2 i.succ) j.succ
        rw [Matrix.mul_apply, Fin.sum_univ_succ] at hij
        simp only [conjTrans_apply, hBrow0, map_zero, zero_mul, zero_add,
          Matrix.one_apply, Fin.succ_inj] at hij
        simpa [Matrix.mul_apply, conjTrans_apply, Matrix.one_apply] using hij⟩
    let fromBlock : GU n → {A : GU (n + 1) // col0 A = v} := fun C =>
      let Bmat : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
        Matrix.of fun i j =>
          Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => C.1 i' j') j) i
      let B : GU (n + 1) := ⟨Bmat, by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ ?_ i
        · refine Fin.cases ?_ ?_ j
          · simp [Bmat, conjTrans_apply]
          · intro j'; simp [Bmat, conjTrans_apply, (Fin.succ_ne_zero j').symm]
        · intro i'
          refine Fin.cases ?_ ?_ j
          · simp [Bmat, conjTrans_apply]
          · intro j'
            have hij := congrFun (congrFun C.2 i') j'
            simpa [Bmat, conjTrans_apply, Matrix.mul_apply, Matrix.one_apply] using hij⟩
      ⟨U * B, by
        ext i
        change (U.1 * B.1) i 0 = v.1 i
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp [B, Bmat, hU]⟩
    have hbij : Function.Bijective toBlock := by
      refine ⟨?_, ?_⟩
      · intro ⟨A1, hA1⟩ ⟨A2, hA2⟩ hEq
        have hB12 : U⁻¹ * A1 = U⁻¹ * A2 := by
          apply GU.ext
          ext i j
          have hcol : ∀ (A : GU (n + 1)), col0 A = v → ∀ r, (U⁻¹ * A).1 r 0 = e0 r := by
            intro A hA r
            change (conjTrans U.1 * A.1) r 0 = e0 r
            have hAcol : ∀ k, A.1 k 0 = U.1 k 0 := fun k => by
              rw [hU k]; exact congrFun (congrArg Subtype.val hA) k
            calc (conjTrans U.1 * A.1) r 0
                = ∑ k, σ (U.1 k r) * A.1 k 0 := rfl
              _ = ∑ k, σ (U.1 k r) * U.1 k 0 := by congr 1; ext k; rw [hAcol k]
              _ = (conjTrans U.1 * U.1) r 0 := rfl
              _ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) r 0 := by rw [U.2]
              _ = e0 r := by simp [Matrix.one_apply, e0, Pi.single_apply]
          have hrow : ∀ (A : GU (n + 1)), col0 A = v → ∀ c : Fin n, (U⁻¹ * A).1 0 c.succ = 0 := by
            intro A hA c
            have h0c := congrFun (congrFun (U⁻¹ * A).2 0) c.succ
            rw [conjTrans_mul_apply, herm, Fin.sum_univ_succ] at h0c
            simp only [hcol A hA, e0, Pi.single_eq_same, map_one, one_mul,
              Pi.single_eq_of_ne (Fin.succ_ne_zero _), map_zero, zero_mul, Finset.sum_const_zero,
              add_zero, Matrix.one_apply, (Fin.succ_ne_zero c).symm, ↓reduceIte] at h0c
            exact h0c
          refine Fin.cases ?_ ?_ j
          · rw [hcol A1 hA1, hcol A2 hA2]
          · intro j'
            refine Fin.cases ?_ ?_ i
            · rw [hrow A1 hA1, hrow A2 hA2]
            · intro i'
              exact congrFun (congrFun (congrArg Subtype.val hEq) i') j'
        exact Subtype.ext (mul_left_cancel hB12)
      · intro C
        refine ⟨fromBlock C, ?_⟩
        apply GU.ext
        ext i j
        dsimp only [toBlock, fromBlock]
        rw [inv_mul_cancel_left]
        rfl
    exact Fintype.card_congr (Equiv.ofBijective toBlock hbij)
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private def guCard : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | 2 => 300
  | 3 => 312000
  | 4 => 5091840000
  | _ => 1336098816000000

private lemma card_GU_eq (k : ℕ) (hk : k ≤ 5) : Fintype.card (GU k) = guCard k := by
  have ⟨h1, h2, h3, h4, h5⟩ := N1_vals
  have c0 := card_GU_zero
  have c1 := card_GU_succ 0
  have c2 := card_GU_succ 1
  have c3 := card_GU_succ 2
  have c4 := card_GU_succ 3
  have c5 := card_GU_succ 4
  rw [h1, c0] at c1
  rw [h2, c1] at c2
  rw [h3, c2] at c3
  rw [h4, c3] at c4
  rw [h5, c4] at c5
  interval_cases k <;> simp [guCard, c0, c1, c2, c3, c4, c5]

/-- The determinant homomorphism `GU n →* U1`. -/
def detHom (n : ℕ) : GU n →* U1 where
  toFun A :=
    have hdet : A.1.det ^ 5 = 1 := by
      have h1 : (conjTrans A.1 * A.1).det = 1 := by rw [A.2, Matrix.det_one]
      rw [Matrix.det_mul, det_conjTrans, σ_apply] at h1
      calc A.1.det ^ 5 = A.1.det ^ 4 * A.1.det := by ring
        _ = 1 := h1
    have hne : A.1.det ≠ 0 := fun h0 => by rw [h0] at hdet; simp at hdet
    ⟨Units.mk0 A.1.det hne, by ext; exact hdet⟩
  map_one' := by ext; simp [GU_one_val]
  map_mul' A B := by ext; simp [GU_mul_val, Matrix.det_mul]

private lemma detHom_val {n : ℕ} (A : GU n) : ((detHom n A).1 : F) = A.1.det := rfl

/-- The special unitary group `SU_5(4)` as a subgroup of `GU_5(4)`. -/
abbrev SU5 : Type := (detHom 5).ker

private lemma SU5_det_eq_one (A : SU5) : A.1.1.det = 1 := by
  have h : detHom 5 A.1 = 1 := A.2
  exact congrArg (fun u : U1 => (u.1 : F)) h

private lemma detHom5_surjective : Function.Surjective (detHom 5) := by
  intro u
  let M : Matrix (Fin 5) (Fin 5) F := Matrix.diagonal (fun i : Fin 5 => if i = 0 then (u.1 : F) else 1)
  have hu5 : (u.1 : F) ^ 5 = 1 := by simpa using congrArg Units.val u.2
  have hM : conjTrans M * M = 1 := by
    ext i j
    simp only [Matrix.mul_apply, conjTrans_apply, M, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, Finset.sum_eq_single i]
      · simp only [Matrix.diagonal_apply_eq]
        split_ifs with h0
        · rw [σ_apply]; calc (u.1 : F) ^ 4 * (u.1 : F) = (u.1 : F) ^ 5 := by ring
            _ = 1 := hu5
        · simp
      · intro b _ hbi; simp [Matrix.diagonal_apply_ne _ hbi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro b _
      by_cases hbi : b = i
      · subst hbi; simp [Matrix.diagonal_apply_ne _ hij]
      · simp [Matrix.diagonal_apply_ne _ hbi]
  refine ⟨⟨M, hM⟩, Subtype.ext (Units.ext ?_)⟩
  rw [detHom_val, Matrix.det_diagonal]
  simp

private lemma card_SU5 : Fintype.card SU5 = 267219763200000 := by
  have hidx := Subgroup.card_mul_index (detHom 5).ker
  have hquot := Fintype.card_congr (QuotientGroup.quotientKerEquivOfSurjective (detHom 5) detHom5_surjective).toEquiv
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hidx
  have h5 : (detHom 5).ker.index = 5 := by
    have : Nat.card (GU 5 ⧸ (detHom 5).ker) = (detHom 5).ker.index := rfl
    rw [← this, Nat.card_eq_fintype_card, hquot, card_U1]
  rw [h5, card_GU_eq 5 (le_refl 5)] at hidx
  simp only [guCard] at hidx
  change Fintype.card (detHom 5).ker = 267219763200000
  omega

private lemma sylowOrder_SU5 : OMA.S_arxiv_2007_00967.sylowOrder 5 SU5 = 3125 := by
  unfold OMA.S_arxiv_2007_00967.sylowOrder
  rw [Nat.card_eq_fintype_card, card_SU5]
  have hfac : (267219763200000 : ℕ) = 5 ^ 5 * 85510324224 := by norm_num
  rw [hfac, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.Prime.factorization_pow (by norm_num), Finsupp.single_eq_same]
  have hndvd : ¬ 5 ∣ 85510324224 := by norm_num
  have hz : (85510324224 : ℕ).factorization 5 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hndvd
  rw [hz, add_zero]
  norm_num

/- ## Section 3: Sylow 5-subgroup `P` of `SU_5(4)` and lower bound on `Nat.card (Sylow 5 SU5)` -/

private instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Canonical map `ℕ → Fin 5` modulo 5. -/
private def toF5 (n : ℕ) : Fin 5 := ⟨n % 5, Nat.mod_lt _ (by norm_num)⟩

private lemma toF5_zero : toF5 0 = 0 := rfl
private lemma toF5_one : toF5 1 = 1 := rfl
private lemma toF5_five : toF5 5 = 0 := rfl
private lemma toF5_add (a b : ℕ) : toF5 (a + b) = toF5 a + toF5 b := by
  ext; simp [toF5, Fin.val_add, Nat.add_mod]
private lemma toF5_mul (a b : ℕ) : toF5 (a * b) = toF5 a * toF5 b := by
  ext; simp [toF5, Fin.val_mul, Nat.mul_mod]
private lemma toF5_val (i : Fin 5) : toF5 i.val = i := by
  ext; exact Nat.mod_eq_of_lt i.isLt

/-- Diagonal matrix in `GU 5` with entries `ω ^ (d i)`. -/
private def diagGU (d : Fin 5 → Fin 5) : GU 5 :=
  ⟨Matrix.diagonal (fun i => ω ^ (d i).val), by
    ext i j
    simp only [Matrix.mul_apply, conjTrans_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, Finset.sum_eq_single i]
      · simp only [↓reduceIte, σ_ω_pow]
        exact inv_mul_cancel₀ (pow_ne_zero _ ω_ne_zero)
      · intro b _ hbi; simp [hbi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro b _
      by_cases hbi : b = i
      · subst hbi; simp [hij]
      · simp [hbi]⟩

private lemma diagGU_det (d : Fin 5 → Fin 5) :
    (diagGU d).1.det = ω ^ (∑ i : Fin 5, (d i).val) := by
  change (Matrix.diagonal (fun i : Fin 5 => ω ^ (d i).val)).det = _
  rw [Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]

private def diagSU (d : Fin 5 → Fin 5) (hd : (∑ i : Fin 5, (d i).val) % 5 = 0) : SU5 :=
  ⟨diagGU d, by
    change detHom 5 (diagGU d) = 1
    ext
    change (diagGU d).1.det = 1
    rw [diagGU_det, ω_pow_eq_one_iff]
    exact Nat.dvd_of_mod_eq_zero hd⟩

/-- Permutation matrix `permGU π` with entry `(i, j)` equal to `1` iff `i = π j`. -/
private def permGU (π : Equiv.Perm (Fin 5)) : GU 5 :=
  ⟨Matrix.of fun i j => if i = π j then 1 else 0, by
    ext i j
    simp only [Matrix.mul_apply, conjTrans_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, π.injective.ne hij]
    · intro b _ hbi
      have : ¬ (b = π i) := hbi
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

private lemma permGU_mul (π₁ π₂ : Equiv.Perm (Fin 5)) :
    permGU (π₁ * π₂) = permGU π₁ * permGU π₂ := by
  apply GU.ext
  ext i j
  rw [GU_mul_val, Matrix.mul_apply]
  simp only [permGU, Matrix.of_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (π₂ j)]
  · simp only [↓reduceIte, mul_one]; by_cases h : i = π₁ (π₂ j) <;> simp [h]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma permGU_one : permGU 1 = 1 := by
  apply GU.ext
  ext i j
  rw [GU_one_val, Matrix.one_apply]
  rfl

private lemma permGU_pow (π : Equiv.Perm (Fin 5)) (k : ℕ) :
    permGU (π ^ k) = (permGU π) ^ k := by
  induction k with
  | zero => simpa using permGU_one
  | succ k ih => rw [pow_succ, pow_succ, permGU_mul, ih]

private def cycle5 : Equiv.Perm (Fin 5) :=
  ⟨fun i => i + 1, fun i => i - 1, fun i => add_sub_cancel_right i 1, fun i => sub_add_cancel i 1⟩

private lemma cycle5_pow_apply (k : ℕ) (i : Fin 5) : (cycle5 ^ k) i = i + toF5 k := by
  induction k with
  | zero => simp [toF5_zero]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, toF5_add, toF5_one]
    exact add_assoc i (toF5 k) 1

private lemma cycle5_pow_five : cycle5 ^ 5 = 1 := by
  ext i
  rw [cycle5_pow_apply, toF5_five, add_zero]
  rfl

private lemma permGU_cycle5_det : (permGU cycle5).1.det = 1 := by
  have h1 : (permGU cycle5).1 = (Equiv.Perm.permMatrix F cycle5).transpose := by
    ext i j
    simp [permGU, Equiv.Perm.permMatrix, Matrix.transpose_apply, eq_comm]
  rw [h1, Matrix.det_transpose, Matrix.det_permutation]
  have : ∀ s : ℤˣ, ((s : ℤ) : F) = 1 := by
    intro s
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp
    · simp [neg_eq_F]
  exact this _

private def shiftSU : SU5 :=
  ⟨permGU cycle5, by
    change detHom 5 (permGU cycle5) = 1
    apply Subtype.ext; apply Units.ext
    exact permGU_cycle5_det⟩

private lemma shiftSU_pow_five : shiftSU ^ 5 = 1 := by
  apply Subtype.ext
  change (permGU cycle5) ^ 5 = 1
  rw [← permGU_pow, cycle5_pow_five, permGU_one]

/-- The diagonal 5-torus `T ≤ SU5` of order `5^4 = 625`. -/
private def diagSub : Subgroup SU5 where
  carrier := {A : SU5 | ∀ i j : Fin 5, i ≠ j → A.1.1 i j = 0}
  one_mem' i j hij := by
    change (1 : Matrix (Fin 5) (Fin 5) F) i j = 0
    exact Matrix.one_apply_ne hij
  mul_mem' {A B} hA hB i j hij := by
    change (A.1.1 * B.1.1) i j = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : i = k
    · subst hik; rw [hB i j hij, mul_zero]
    · rw [hA i k hik, zero_mul]
  inv_mem' {A} hA i j hij := by
    change σ (A.1.1 j i) = 0
    rw [hA j i hij.symm, map_zero]

private lemma diagSub_mem_diag_pow (A : SU5) (hA : A ∈ diagSub) (i : Fin 5) :
    ∃ k : Fin 5, A.1.1 i i = ω ^ k.val := by
  have h1 := congrFun (congrFun A.1.2 i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  rw [Finset.sum_eq_single i] at h1
  · rw [conjTrans_apply, σ_apply] at h1
    have h5 : (A.1.1 i i) ^ 5 = 1 := by
      calc (A.1.1 i i) ^ 5 = (A.1.1 i i) ^ 4 * A.1.1 i i := by ring
        _ = 1 := h1
    have hne : A.1.1 i i ≠ 0 := fun h0 => by rw [h0] at h5; simp at h5
    obtain ⟨k, hk⟩ := (mem_U1_iff_exists_fin5 (Units.mk0 (A.1.1 i i) hne)).mp (by ext; exact h5)
    exact ⟨k, by simpa [ω] using congrArg Units.val hk⟩
  · intro b _ hbi
    rw [hA b i hbi, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma card_diagSub : Fintype.card diagSub = 625 := by
  let D4 := Fin 4 → Fin 5
  let toT : D4 → diagSub := fun f =>
    let d : Fin 5 → Fin 5 := fun i =>
      if h : i.val < 4 then f ⟨i.val, h⟩
      else ⟨(5 - (∑ j : Fin 4, (f j).val) % 5) % 5, Nat.mod_lt _ (by norm_num)⟩
    have hd : (∑ i : Fin 5, (d i).val) % 5 = 0 := by
      have hsum : (∑ i : Fin 5, (d i).val) =
          (∑ j : Fin 4, (f j).val) + (5 - (∑ j : Fin 4, (f j).val) % 5) % 5 := by
        simp [Fin.sum_univ_five, Fin.sum_univ_four, d]
      rw [hsum]
      omega
    ⟨diagSU d hd, fun i j hij => by
      change Matrix.diagonal (fun k => ω ^ (d k).val) i j = 0
      exact Matrix.diagonal_apply_ne _ hij⟩
  have hbij : Function.Bijective toT := by
    refine ⟨?_, ?_⟩
    · intro f1 f2 hf
      ext j
      have hij := congrFun (congrFun (congrArg (fun x : diagSub => x.1.1.1) hf) ⟨j.val, by omega⟩)
        ⟨j.val, by omega⟩
      simp only [toT, diagSU, diagGU, Matrix.diagonal_apply_eq, j.isLt, ↓reduceDIte] at hij
      exact congrArg Fin.val (ω_pow_inj hij)
    · intro ⟨A, hA⟩
      have hdiag : ∀ i : Fin 5, ∃ k : Fin 5, A.1.1 i i = ω ^ k.val := diagSub_mem_diag_pow A hA
      choose d hd using hdiag
      have hsum5 : (∑ i : Fin 5, (d i).val) % 5 = 0 := by
        have hdet := SU5_det_eq_one A
        have hAeq : A.1.1 = Matrix.diagonal (fun i => ω ^ (d i).val) := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp [hd i]
          · simp [hA i j hij, Matrix.diagonal_apply_ne _ hij]
        rw [hAeq, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, ω_pow_eq_one_iff] at hdet
        exact Nat.mod_eq_zero_of_dvd hdet
      refine ⟨fun j => d ⟨j.val, by omega⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext; apply GU.ext
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [toT, diagSU, diagGU, Matrix.diagonal_apply_eq, hd i]
        by_cases hi : i.val < 4
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          have hi4 : i = 4 := by ext; omega
          subst hi4
          have h4 : (d 4).val = (5 - (∑ j : Fin 4, (d ⟨j.val, by omega⟩).val) % 5) % 5 := by
            have h5 : (∑ r : Fin 5, (d r).val) =
                (∑ j : Fin 4, (d ⟨j.val, by omega⟩).val) + (d 4).val := by
              simp [Fin.sum_univ_five, Fin.sum_univ_four]
            have hlt := (d 4).isLt
            omega
          rw [← h4]
      · simp [toT, diagSU, diagGU, Matrix.diagonal_apply_ne _ hij, hA i j hij]
  rw [← Fintype.card_congr (Equiv.ofBijective toT hbij)]
  simp [D4]

private lemma diagSub_comm (A B : diagSub) : A * B = B * A := by
  apply Subtype.ext; apply Subtype.ext; apply GU.ext
  ext i j
  change (A.1.1.1 * B.1.1.1) i j = (B.1.1.1 * A.1.1.1) i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · exact mul_comm _ _
    · intro b _ hbi; rw [B.2 i b (Ne.symm hbi), zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro b _ hbi; rw [A.2 i b (Ne.symm hbi), zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro k _; by_cases hik : i = k
      · subst hik; rw [A.2 i j hij, mul_zero]
      · rw [B.2 i k hik, zero_mul]
    · intro k _; by_cases hik : i = k
      · subst hik; rw [B.2 i j hij, mul_zero]
      · rw [A.2 i k hik, zero_mul]

private lemma shiftSU_conj_diag (A : SU5) (hA : A ∈ diagSub) (k : ℕ) :
    shiftSU ^ k * A * (shiftSU ^ k)⁻¹ ∈ diagSub := by
  intro i j hij
  change ((permGU cycle5 ^ k).1 * A.1.1 * conjTrans (permGU cycle5 ^ k).1) i j = 0
  rw [← permGU_pow]
  simp only [Matrix.mul_apply, permGU, conjTrans_apply, Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro b _
  by_cases hbj : j = (cycle5 ^ k) b
  · rw [if_pos hbj, map_one, mul_one]
    apply Finset.sum_eq_zero
    intro a _
    by_cases hai : i = (cycle5 ^ k) a
    · have hab : a ≠ b := by
        rintro rfl; exact hij (hai.trans hbj.symm)
      rw [if_pos hai, one_mul, hA a b hab]
    · rw [if_neg hai, zero_mul]
  · rw [if_neg hbj, map_zero, mul_zero]

/-- The Sylow 5-subgroup `P_sub = diagSub ⋊ ⟨shiftSU⟩` of `SU5`, of order `3125`. -/
private def P_sub : Subgroup SU5 where
  carrier := {X : SU5 | ∃ A ∈ diagSub, ∃ k : Fin 5, X = A * shiftSU ^ k.val}
  one_mem' := ⟨1, diagSub.one_mem, 0, by simp⟩
  mul_mem' := by
    rintro X Y ⟨A, hA, k, rfl⟩ ⟨B, hB, m, rfl⟩
    refine ⟨A * (shiftSU ^ k.val * B * (shiftSU ^ k.val)⁻¹),
      diagSub.mul_mem hA (shiftSU_conj_diag B hB k.val),
      ⟨(k.val + m.val) % 5, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    have hpow : shiftSU ^ (k.val + m.val) = shiftSU ^ ((k.val + m.val) % 5) := by
      conv_lhs => rw [← Nat.div_add_mod (k.val + m.val) 5]
      rw [pow_add, pow_mul, shiftSU_pow_five, one_pow, one_mul]
    rw [← hpow, pow_add]
    group
  inv_mem' := by
    rintro X ⟨A, hA, k, rfl⟩
    have hinv_pow : (shiftSU ^ k.val)⁻¹ = shiftSU ^ ((5 - k.val) % 5) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add]
      have h5 : 5 ∣ k.val + (5 - k.val) % 5 := by omega
      rcases h5 with ⟨q, hq⟩
      rw [hq, pow_mul, shiftSU_pow_five, one_pow]
    refine ⟨(shiftSU ^ k.val)⁻¹ * A⁻¹ * shiftSU ^ k.val, ?_,
      ⟨(5 - k.val) % 5, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    · rw [hinv_pow]
      have hback : (shiftSU ^ ((5 - k.val) % 5))⁻¹ = shiftSU ^ k.val := by
        rw [← hinv_pow, inv_inv]
      rw [← hback]
      exact shiftSU_conj_diag A⁻¹ (diagSub.inv_mem hA) ((5 - k.val) % 5)
    · rw [← hinv_pow]
      group

private lemma card_P_sub : Fintype.card P_sub = 3125 := by
  let f : diagSub × Fin 5 → P_sub :=
    fun ⟨A, k⟩ => ⟨A.1 * shiftSU ^ k.val, ⟨A.1, A.2, k, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨A1, hA1⟩, k1⟩ ⟨⟨A2, hA2⟩, k2⟩ hEq
      have hM : A1 * shiftSU ^ k1.val = A2 * shiftSU ^ k2.val := congrArg Subtype.val hEq
      have hdiag : A2⁻¹ * A1 = shiftSU ^ k2.val * (shiftSU ^ k1.val)⁻¹ := by
        calc A2⁻¹ * A1 = A2⁻¹ * (A1 * shiftSU ^ k1.val) * (shiftSU ^ k1.val)⁻¹ := by group
          _ = A2⁻¹ * (A2 * shiftSU ^ k2.val) * (shiftSU ^ k1.val)⁻¹ := by rw [hM]
          _ = shiftSU ^ k2.val * (shiftSU ^ k1.val)⁻¹ := by group
      have hk : k1 = k2 := by
        have hmem : shiftSU ^ k2.val * (shiftSU ^ k1.val)⁻¹ ∈ diagSub := by
          rw [← hdiag]; exact diagSub.mul_mem (diagSub.inv_mem hA2) hA1
        have hpow : (shiftSU ^ k2.val * (shiftSU ^ k1.val)⁻¹).1 = permGU (cycle5 ^ k2.val * (cycle5 ^ k1.val)⁻¹) := by
          change (permGU cycle5 ^ k2.val) * (permGU cycle5 ^ k1.val)⁻¹ = _
          rw [← permGU_pow, ← permGU_pow, permGU_mul]
          congr 1
          apply inv_eq_of_mul_eq_one_right
          rw [← permGU_mul, mul_inv_cancel, permGU_one]
        by_contra hne
        let π := cycle5 ^ k2.val * (cycle5 ^ k1.val)⁻¹
        have hπ0 : π 0 ≠ 0 := by
          intro h0
          have h1 : (cycle5 ^ k2.val) 0 = (cycle5 ^ k1.val) 0 := by
            have hinv : (cycle5 ^ k2.val) ((cycle5 ^ k1.val)⁻¹ 0) = 0 := h0
            have h2 : (cycle5 ^ k1.val)⁻¹ 0 = (cycle5 ^ k2.val)⁻¹ 0 :=
              ((Equiv.symm_apply_eq (cycle5 ^ k2.val)).mpr hinv.symm).symm
            have h3 : (cycle5 ^ k1.val) ((cycle5 ^ k2.val)⁻¹ 0) = 0 := by
              rw [← h2]; simp
            have h4 : (cycle5 ^ k2.val)⁻¹ ((cycle5 ^ k1.val) 0) = 0 := by
              have hcomm : (cycle5 ^ k2.val)⁻¹ * (cycle5 ^ k1.val) = (cycle5 ^ k1.val) * (cycle5 ^ k2.val)⁻¹ := by
                rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg, ← _root_.zpow_add,
                  ← _root_.zpow_add, add_comm]
              have hc := congrArg (fun f : Equiv.Perm (Fin 5) => f 0) hcomm
              change (cycle5 ^ k2.val)⁻¹ ((cycle5 ^ k1.val) 0) = (cycle5 ^ k1.val) ((cycle5 ^ k2.val)⁻¹ 0) at hc
              rw [hc, h3]
            have h5 := congrArg (cycle5 ^ k2.val) h4
            simpa using h5.symm
          rw [cycle5_pow_apply, cycle5_pow_apply, zero_add, zero_add, toF5_val, toF5_val] at h1
          exact hne h1.symm
        have hzero := hmem (π 0) 0 hπ0
        rw [hpow] at hzero
        have h1 : (permGU π).1 (π 0) 0 = 1 := by simp [permGU]
        rw [h1] at hzero
        exact one_ne_zero hzero
      subst hk
      have hA : A1 = A2 := mul_right_cancel hM
      subst hA
      rfl
    · rintro ⟨X, ⟨A, hA, k, rfl⟩⟩
      exact ⟨(⟨A, hA⟩, k), rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f hbij), Fintype.card_prod, card_diagSub, Fintype.card_fin]

private lemma diagSub_le_P_sub : diagSub ≤ P_sub :=
  fun A hA => ⟨A, hA, 0, by simp⟩

/-- Every element of `P_sub` has 5th power equal to `1`. -/
private lemma P_sub_pow_five (X : SU5) (hX : X ∈ P_sub) : X ^ 5 = 1 := by
  rcases hX with ⟨A, hA, k, rfl⟩
  have hdiag : ∀ i : Fin 5, ∃ d : Fin 5, A.1.1 i i = ω ^ d.val := diagSub_mem_diag_pow A hA
  choose d hd using hdiag
  have hAeq : A.1.1 = Matrix.diagonal (fun i => ω ^ (d i).val) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hd i]
    · simp [hA i j hij, Matrix.diagonal_apply_ne _ hij]
  have hsum5 : 5 ∣ ∑ i : Fin 5, (d i).val := by
    have hdet := SU5_det_eq_one A
    rw [hAeq, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, ω_pow_eq_one_iff] at hdet
    exact hdet
  have hstep : ∀ m : ℕ, ∀ i j : Fin 5,
      ((A * shiftSU ^ k.val) ^ m).1.1 i j =
        if i = (cycle5 ^ (m * k.val)) j then
          ∏ r ∈ Finset.range m, ω ^ (d (i - toF5 (r * k.val))).val
        else 0 := by
    intro m
    induction m with
    | zero =>
      intro i j
      change (1 : Matrix (Fin 5) (Fin 5) F) i j = _
      simp [Matrix.one_apply]
    | succ m ih =>
      intro i j
      rw [pow_succ']
      change ((A.1.1 * (permGU cycle5 ^ k.val).1) * ((A * shiftSU ^ k.val) ^ m).1.1) i j = _
      rw [← permGU_pow]
      simp only [Matrix.mul_apply, hAeq, Matrix.diagonal_apply, permGU, Matrix.of_apply]
      have hmul1 : ∀ b : Fin 5,
          (∑ x : Fin 5, (if i = x then ω ^ (d i).val else 0) * (if x = (cycle5 ^ k.val) b then 1 else 0)) =
            if i = (cycle5 ^ k.val) b then ω ^ (d i).val else 0 := by
        intro b
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]; split_ifs <;> simp
        · intro x _ hxi; simp [Ne.symm hxi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hmul1, ih]
      let b0 : Fin 5 := i - k
      have hb0_iff : ∀ b : Fin 5, i = (cycle5 ^ k.val) b ↔ b = b0 := by
        intro b
        rw [cycle5_pow_apply, toF5_val]
        constructor
        · intro h; simp [b0, h]
        · rintro rfl; simp [b0]
      rw [Finset.sum_eq_single b0]
      · rw [if_pos ((hb0_iff b0).mpr rfl)]
        have hcond : b0 = (cycle5 ^ (m * k.val)) j ↔ i = (cycle5 ^ ((m + 1) * k.val)) j := by
          rw [cycle5_pow_apply, cycle5_pow_apply, add_mul, one_mul, toF5_add, toF5_val]
          simp only [b0, sub_eq_iff_eq_add, add_assoc]
        by_cases hc : i = (cycle5 ^ ((m + 1) * k.val)) j
        · rw [if_pos (hcond.mpr hc), if_pos hc, Finset.prod_range_succ', mul_comm]
          congr 1
          · apply Finset.prod_congr rfl
            intro r _
            congr 2
            simp only [b0]
            rw [add_mul, one_mul, toF5_add, toF5_val, sub_sub, add_comm k]
          · simp [toF5_zero]
        · rw [if_neg (mt hcond.mp hc), if_neg hc, mul_zero]
      · intro b _ hb
        rw [if_neg (mt (hb0_iff b).mp hb), zero_mul]
      · intro h; exact absurd (Finset.mem_univ b0) h
  apply Subtype.ext; apply GU.ext
  ext i j
  change ((A * shiftSU ^ k.val) ^ 5).1.1 i j = (1 : Matrix (Fin 5) (Fin 5) F) i j
  rw [hstep 5 i j, Matrix.one_apply]
  have h5k : cycle5 ^ (5 * k.val) = 1 := by
    rw [pow_mul, cycle5_pow_five, one_pow]
  rw [h5k, Equiv.Perm.one_apply]
  split_ifs with hij
  · by_cases hk0 : k = 0
    · subst hk0
      simp only [Fin.val_zero, mul_zero, toF5_zero, sub_zero, Finset.prod_const, Finset.card_range]
      rw [← pow_mul, mul_comm, pow_mul, ω_pow_five, one_pow]
    · have hfin : (∏ r ∈ Finset.range 5, ω ^ (d (i - toF5 (r * k.val))).val) =
          ∏ r : Fin 5, ω ^ (d (i - toF5 (r.val * k.val))).val :=
        (Fin.prod_univ_eq_prod_range (fun r => ω ^ (d (i - toF5 (r * k.val))).val) 5).symm
      rw [hfin]
      let e : Fin 5 ≃ Fin 5 :=
        Equiv.ofBijective (fun r : Fin 5 => i - toF5 (r.val * k.val))
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => by
            have h1 : toF5 (a.val * k.val) = toF5 (b.val * k.val) :=
              sub_right_injective hab
            have h2 : (a.val * k.val) % 5 = (b.val * k.val) % 5 := congrArg Fin.val h1
            have hk_lt := k.isLt
            have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
            have ha_lt := a.isLt; have hb_lt := b.isLt
            ext
            have : (a.val : ZMod 5) * (k.val : ZMod 5) = (b.val : ZMod 5) * (k.val : ZMod 5) := by
              rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
              exact h2
            have hk_ne : (k.val : ZMod 5) ≠ 0 := by
              rw [Ne, ZMod.natCast_eq_zero_iff]; omega
            have hab_z : (a.val : ZMod 5) = (b.val : ZMod 5) := mul_right_cancel₀ hk_ne this
            rw [ZMod.natCast_eq_natCast_iff'] at hab_z
            omega, rfl⟩)
      rw [Fintype.prod_equiv e (fun r => ω ^ (d (i - toF5 (r.val * k.val))).val)
        (fun x => ω ^ (d x).val) (fun _ => rfl),
        Finset.prod_pow_eq_pow_sum, (ω_pow_eq_one_iff _).mpr hsum5]
  · rfl

private abbrev normP : Subgroup SU5 := Subgroup.normalizer (P_sub : Set SU5)
private abbrev normDiag : Subgroup SU5 := Subgroup.normalizer (diagSub : Set SU5)

/-- `diagSub` is characteristic in `P_sub`: every normalizer element of `P_sub` normalizes `diagSub`. -/
private lemma normalizer_P_le_normalizer_diag : normP ≤ normDiag := by
  intro x hx
  have hQ_le : ∀ A ∈ diagSub, x * A * x⁻¹ ∈ P_sub := fun A hA =>
    (hx A).mp (diagSub_le_P_sub hA)
  have hsub : ∀ A ∈ diagSub, x * A * x⁻¹ ∈ diagSub := by
    by_contra hnot
    push Not at hnot
    obtain ⟨A0, hA0, hg_not⟩ := hnot
    let g := x * A0 * x⁻¹
    have hgP : g ∈ P_sub := hQ_le A0 hA0
    rcases hgP with ⟨D0, hD0, k0, hg_eq⟩
    have hk0_ne : k0 ≠ 0 := by
      rintro rfl
      simp only [Fin.val_zero, pow_zero, mul_one] at hg_eq
      exact hg_not (show x * A0 * x⁻¹ ∈ diagSub by change g ∈ diagSub; rw [hg_eq]; exact hD0)
    have hcomm_scalar : ∀ B ∈ diagSub, x * B * x⁻¹ ∈ diagSub →
        ∀ i : Fin 5, (x * B * x⁻¹).1.1 i i = (x * B * x⁻¹).1.1 0 0 := by
      intro B hB hB'
      let Y := x * B * x⁻¹
      have hYg : Y * g = g * Y := by
        have hAB : B * A0 = A0 * B := congrArg Subtype.val (diagSub_comm ⟨B, hB⟩ ⟨A0, hA0⟩)
        calc Y * g = x * (B * A0) * x⁻¹ := by simp only [Y, g]; group
          _ = x * (A0 * B) * x⁻¹ := by rw [hAB]
          _ = g * Y := by simp only [Y, g]; group
      have hshift_eq : ∀ i : Fin 5, Y.1.1 (i + k0) (i + k0) = Y.1.1 i i := by
        intro i
        have hent := congrFun (congrFun (congrArg (fun z : SU5 => z.1.1) hYg) (i + k0)) i
        rw [hg_eq] at hent
        have hlhs : (Y * (D0 * shiftSU ^ k0.val)).1.1 (i + k0) i =
            Y.1.1 (i + k0) (i + k0) * D0.1.1 (i + k0) (i + k0) := by
          change (Y.1.1 * (D0.1.1 * (permGU cycle5 ^ k0.val).1)) (i + k0) i = _
          rw [← permGU_pow, Matrix.mul_apply, Finset.sum_eq_single (i + k0)]
          · rw [Matrix.mul_apply, Finset.sum_eq_single (i + k0)]
            · simp [permGU, cycle5_pow_apply, toF5_val]
            · intro b _ hb; rw [hD0 _ b (Ne.symm hb), zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b _ hb; rw [hB' _ b (Ne.symm hb), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hrhs : (D0 * shiftSU ^ k0.val * Y).1.1 (i + k0) i =
            D0.1.1 (i + k0) (i + k0) * Y.1.1 i i := by
          change ((D0.1.1 * (permGU cycle5 ^ k0.val).1) * Y.1.1) (i + k0) i = _
          rw [← permGU_pow, Matrix.mul_apply, Finset.sum_eq_single i]
          · rw [Matrix.mul_apply, Finset.sum_eq_single (i + k0)]
            · simp [permGU, cycle5_pow_apply, toF5_val]
            · intro b _ hb; rw [hD0 _ b (Ne.symm hb), zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b _ hb; rw [hB' b i hb, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hlhs, hrhs] at hent
        have hDne : D0.1.1 (i + k0) (i + k0) ≠ 0 := by
          obtain ⟨d, hd⟩ := diagSub_mem_diag_pow D0 hD0 (i + k0)
          rw [hd]; exact pow_ne_zero _ ω_ne_zero
        exact mul_right_cancel₀ hDne (by rw [hent, mul_comm])
      have hmul_step : ∀ r : ℕ, Y.1.1 (toF5 (r * k0.val)) (toF5 (r * k0.val)) = Y.1.1 0 0 := by
        intro r
        induction r with
        | zero => simp [toF5_zero]
        | succ r ih =>
          rw [add_mul, one_mul, toF5_add, toF5_val, hshift_eq, ih]
      intro i
      have hsurj : ∃ r : ℕ, toF5 (r * k0.val) = i := by
        have hk_ne : (k0.val : ZMod 5) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          have := k0.isLt
          have hpos : 0 < k0.val := Nat.pos_of_ne_zero (fun h => hk0_ne (Fin.ext h))
          omega
        let r_z : ZMod 5 := (i.val : ZMod 5) * (k0.val : ZMod 5)⁻¹
        refine ⟨r_z.val, ?_⟩
        have hEqZ : ((r_z.val * k0.val : ℕ) : ZMod 5) = (i.val : ZMod 5) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hk_ne]
        rw [ZMod.natCast_eq_natCast_iff'] at hEqZ
        ext
        simpa [toF5, Nat.mod_eq_of_lt i.isLt] using hEqZ
      obtain ⟨r, rfl⟩ := hsurj
      exact hmul_step r
    have hshift_of : ∀ B : diagSub, ∃ k : Fin 5, ∃ D ∈ diagSub, x * B.1 * x⁻¹ = D * shiftSU ^ k.val :=
      fun B => by
        obtain ⟨D, hD, k, hk⟩ := hQ_le B.1 B.2
        exact ⟨k, D, hD, hk⟩
    choose kOf DOf hDOf hEqOf using hshift_of
    have hcard_le : Fintype.card diagSub ≤ ∑ k : Fin 5, (Finset.univ.filter (fun B : diagSub => kOf B = k)).card := by
      rw [← Finset.card_univ]
      have : (Finset.univ : Finset diagSub) = Finset.biUnion Finset.univ (fun k : Fin 5 => Finset.univ.filter (fun B => kOf B = k)) := by
        ext B; simp
      conv_lhs => rw [this]
      exact Finset.card_biUnion_le
    have hfiber_le : ∀ k : Fin 5, (Finset.univ.filter (fun B : diagSub => kOf B = k)).card ≤ 5 := by
      intro k
      by_cases hne : (Finset.univ.filter (fun B : diagSub => kOf B = k)).Nonempty
      · obtain ⟨B0, hB0⟩ := hne
        rw [Finset.mem_filter] at hB0
        have hdiag_diff : ∀ B : diagSub, kOf B = k → x * (B.1 * B0.1⁻¹) * x⁻¹ ∈ diagSub := by
          intro B hBk
          have h1 := hEqOf B
          have h2 := hEqOf B0
          rw [hBk] at h1; rw [hB0.2] at h2
          have hprod : x * (B.1 * B0.1⁻¹) * x⁻¹ = DOf B * (DOf B0)⁻¹ := by
            calc x * (B.1 * B0.1⁻¹) * x⁻¹ = (x * B.1 * x⁻¹) * (x * B0.1 * x⁻¹)⁻¹ := by group
              _ = (DOf B * shiftSU ^ k.val) * (DOf B0 * shiftSU ^ k.val)⁻¹ := by rw [h1, h2]
              _ = DOf B * (DOf B0)⁻¹ := by group
          rw [hprod]
          exact diagSub.mul_mem (hDOf B) (diagSub.inv_mem (hDOf B0))
        have hinj : Set.InjOn (fun B : diagSub => (x * (B.1 * B0.1⁻¹) * x⁻¹).1.1 0 0)
            (Finset.univ.filter (fun B : diagSub => kOf B = k)) := by
          intro B1 hB1 B2 hB2 h00
          dsimp only at h00
          rw [Finset.mem_coe, Finset.mem_filter] at hB1 hB2
          have hd1 := hdiag_diff B1 hB1.2
          have hd2 := hdiag_diff B2 hB2.2
          have hsc1 := hcomm_scalar (B1.1 * B0.1⁻¹) (diagSub.mul_mem B1.2 (diagSub.inv_mem B0.2)) hd1
          have hsc2 := hcomm_scalar (B2.1 * B0.1⁻¹) (diagSub.mul_mem B2.2 (diagSub.inv_mem B0.2)) hd2
          have heqM : x * (B1.1 * B0.1⁻¹) * x⁻¹ = x * (B2.1 * B0.1⁻¹) * x⁻¹ := by
            refine Subtype.ext (Subtype.ext ?_)
            ext i j
            by_cases hij : i = j
            · subst hij; rw [hsc1 i, hsc2 i, h00]
            · rw [hd1 i j hij, hd2 i j hij]
          have h12 : B1.1 * B0.1⁻¹ = B2.1 * B0.1⁻¹ := mul_left_cancel (mul_right_cancel heqM)
          exact Subtype.ext (mul_right_cancel h12)
        calc (Finset.univ.filter (fun B : diagSub => kOf B = k)).card
            ≤ (Finset.univ.image (fun r : Fin 5 => ω ^ r.val)).card := by
              refine Finset.card_le_card_of_injOn
                (fun B : diagSub => (x * (B.1 * B0.1⁻¹) * x⁻¹).1.1 0 0) ?_ hinj
              intro B hB
              rw [Finset.mem_coe, Finset.mem_filter] at hB
              obtain ⟨r, hr⟩ := diagSub_mem_diag_pow _ (hdiag_diff B hB.2) 0
              exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩)
          _ ≤ 5 := (Finset.card_image_le).trans (by simp)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        omega
    have h25 : Fintype.card diagSub ≤ 25 :=
      hcard_le.trans ((Finset.sum_le_sum (fun k _ => hfiber_le k)).trans (by norm_num))
    rw [card_diagSub] at h25
    omega
  intro A
  constructor
  · intro hA
    exact hsub A hA
  · intro hA
    have hinj : Function.Injective (fun B : diagSub => (⟨x * B.1 * x⁻¹, hsub B.1 B.2⟩ : diagSub)) := by
      intro B1 B2 h
      have h1 : x * B1.1 * x⁻¹ = x * B2.1 * x⁻¹ := congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
    obtain ⟨B, hB⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨x * A * x⁻¹, hA⟩
    have hAB : x * B.1 * x⁻¹ = x * A * x⁻¹ := congrArg Subtype.val hB
    have hEq : B.1 = A := mul_left_cancel (mul_right_cancel hAB)
    exact hEq ▸ B.2

/-- Every matrix in `normDiag` is monomial: each column has a unique nonzero entry,
giving a permutation `π ∈ Equiv.Perm (Fin 5)`. -/
private lemma normalizer_diag_monomial (x : SU5) (hx : x ∈ normDiag) :
    ∃ π : Equiv.Perm (Fin 5), ∀ i j : Fin 5, x.1.1 i j ≠ 0 ↔ i = π j := by
  have hcol_uniq : ∀ j i1 i2 : Fin 5, x.1.1 i1 j ≠ 0 → x.1.1 i2 j ≠ 0 → i1 = i2 := by
    intro j i1 i2 h1 h2
    by_contra hne
    let d : Fin 5 → Fin 5 := fun i => if i = i1 then 1 else if i = i2 then 4 else 0
    have hd : (∑ i : Fin 5, (d i).val) % 5 = 0 := by
      have hsum : (∑ i : Fin 5, (d i).val) = 5 := by
        rw [Finset.sum_eq_add i1 i2 hne]
        · simp [d, Ne.symm hne]
        · intro c _ hc; simp [d, hc.1, hc.2]
        · intro h; exact absurd (Finset.mem_univ i1) h
        · intro h; exact absurd (Finset.mem_univ i2) h
      rw [hsum]
    let t : SU5 := diagSU d hd
    have ht : t ∈ diagSub := fun a b hab => Matrix.diagonal_apply_ne _ hab
    have hconj : x⁻¹ * t * x ∈ diagSub := by
      have h' : x * (x⁻¹ * t * x) * x⁻¹ ∈ diagSub := by
        have : x * (x⁻¹ * t * x) * x⁻¹ = t := by group
        rwa [this]
      exact (hx (x⁻¹ * t * x)).mpr h'
    have hmul : t.1.1 * x.1.1 = x.1.1 * (x⁻¹ * t * x).1.1 := by
      have : t * x = x * (x⁻¹ * t * x) := by group
      exact congrArg (fun z : SU5 => z.1.1) this
    have hent : ∀ i : Fin 5, t.1.1 i i * x.1.1 i j = (x⁻¹ * t * x).1.1 j j * x.1.1 i j := by
      intro i
      have h := congrFun (congrFun hmul i) j
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single i, Finset.sum_eq_single j] at h
      · rw [h, mul_comm]
      · intro b _ hbj; rw [hconj b j hbj, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro b _ hbi; rw [ht i b (Ne.symm hbi), zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have he1 : t.1.1 i1 i1 = (x⁻¹ * t * x).1.1 j j := mul_right_cancel₀ h1 (hent i1)
    have he2 : t.1.1 i2 i2 = (x⁻¹ * t * x).1.1 j j := mul_right_cancel₀ h2 (hent i2)
    have h12 : t.1.1 i1 i1 = t.1.1 i2 i2 := he1.trans he2.symm
    have hne' : i2 ≠ i1 := Ne.symm hne
    simp only [t, diagSU, diagGU, Matrix.diagonal_apply_eq, d, ↓reduceIte, hne'] at h12
    have h14 := ω_pow_inj h12
    exact absurd (congrArg Fin.val h14) (by norm_num)
  have hcol_ex : ∀ j : Fin 5, ∃ i : Fin 5, x.1.1 i j ≠ 0 := by
    intro j
    by_contra hall
    push Not at hall
    have hjj := congrFun (congrFun x.1.2 j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hjj
    simp [hall] at hjj
  choose f hf using hcol_ex
  have hfinj : Function.Injective f := by
    intro j1 j2 hfj
    by_contra hne
    have h0 := congrFun (congrFun x.1.2 j1) j2
    rw [Matrix.mul_apply, Matrix.one_apply_ne hne] at h0
    rw [Finset.sum_eq_single (f j1)] at h0
    · rw [conjTrans_apply, hfj] at h0
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact hf j1 (σ_inj (by rw [hfj, h1, map_zero]))
      · exact hf j2 h2
    · intro i _ hi
      have : x.1.1 i j1 = 0 := by
        by_contra hnz; exact hi (hcol_uniq j1 i (f j1) hnz (hf j1))
      simp [conjTrans_apply, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩), ?_⟩
  intro i j
  constructor
  · intro hnz; exact hcol_uniq j i (f j) hnz (hf j)
  · rintro rfl; exact hf j

/-- The permutation associated to an element of `normDiag`. -/
private def normPerm (x : normDiag) : Equiv.Perm (Fin 5) :=
  Classical.choose (normalizer_diag_monomial x.1 x.2)

private lemma normPerm_spec (x : normDiag) (i j : Fin 5) :
    x.1.1.1 i j ≠ 0 ↔ i = normPerm x j :=
  Classical.choose_spec (normalizer_diag_monomial x.1 x.2) i j

private lemma normPerm_mul (x y : normDiag) :
    normPerm (x * y) = normPerm x * normPerm y := by
  refine Equiv.ext fun j => ?_
  have hnz : (x * y).1.1.1 (normPerm x (normPerm y j)) j ≠ 0 := by
    change (x.1.1.1 * y.1.1.1) (normPerm x (normPerm y j)) j ≠ 0
    rw [Matrix.mul_apply, Finset.sum_eq_single (normPerm y j)]
    · exact mul_ne_zero ((normPerm_spec x _ _).mpr rfl) ((normPerm_spec y _ _).mpr rfl)
    · intro k _ hk
      have : y.1.1.1 k j = 0 := by
        by_contra h; exact hk ((normPerm_spec y k j).mp h)
      rw [this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ((normPerm_spec (x * y) _ j).mp hnz).symm

private def normPermHom : normDiag →* Equiv.Perm (Fin 5) where
  toFun := normPerm
  map_one' := by
    refine Equiv.ext fun j => ?_
    have h1 : (1 : normDiag).1.1.1 j j ≠ 0 := by
      change (1 : Matrix (Fin 5) (Fin 5) F) j j ≠ 0
      simp
    exact ((normPerm_spec 1 j j).mp h1).symm
  map_mul' := normPerm_mul

private lemma shiftSU_mem_normalizer_diag : shiftSU ∈ normDiag := fun A => by
  constructor
  · intro hA
    simpa using shiftSU_conj_diag A hA 1
  · intro hA
    have h := shiftSU_conj_diag (shiftSU * A * shiftSU⁻¹) hA 4
    have h4 : shiftSU ^ 4 = shiftSU⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      exact shiftSU_pow_five
    have heq : shiftSU ^ 4 * (shiftSU * A * shiftSU⁻¹) * (shiftSU ^ 4)⁻¹ = A := by
      rw [h4]; group
    rwa [heq] at h

private lemma normPermHom_shiftSU :
    normPermHom ⟨shiftSU, shiftSU_mem_normalizer_diag⟩ = cycle5 := by
  refine Equiv.ext fun j => ?_
  have h1 : (⟨shiftSU, shiftSU_mem_normalizer_diag⟩ : normDiag).1.1.1 (cycle5 j) j ≠ 0 := by
    simp [shiftSU, permGU]
  exact ((normPerm_spec ⟨shiftSU, shiftSU_mem_normalizer_diag⟩ (cycle5 j) j).mp h1).symm

/-- Algebraic proof that at most 20 permutations in `S_5` normalize `⟨cycle5⟩`:
any such `π` satisfies `π (i + 1) = π i + k` with `k ∈ {1,2,3,4}`, so `π` is uniquely
determined by `(π 0, k)`. -/
private lemma card_cycle5_normalizer_le :
    Fintype.card {π : Equiv.Perm (Fin 5) // ∃ k : Fin 5, π * cycle5 * π⁻¹ = cycle5 ^ k.val} ≤ 20 := by
  let S := {π : Equiv.Perm (Fin 5) // ∃ k : Fin 5, π * cycle5 * π⁻¹ = cycle5 ^ k.val}
  have hk_ne_zero : ∀ π : S, ∀ k : Fin 5, π.1 * cycle5 * π.1⁻¹ = cycle5 ^ k.val → k ≠ 0 := by
    intro π k hk h0
    subst h0
    simp only [Fin.val_zero, pow_zero] at hk
    have hc1 : cycle5 = 1 := by
      calc cycle5 = π.1⁻¹ * (π.1 * cycle5 * π.1⁻¹) * π.1 := by group
        _ = π.1⁻¹ * 1 * π.1 := by rw [hk]
        _ = 1 := by group
    have h01 := congrArg (fun f : Equiv.Perm (Fin 5) => f 0) hc1
    simp [cycle5] at h01
  have hdet : ∀ (π : Equiv.Perm (Fin 5)) (k : Fin 5),
      π * cycle5 * π⁻¹ = cycle5 ^ k.val →
      ∀ r : ℕ, π (toF5 r) = π 0 + toF5 r * k := by
    intro π k hk r
    induction r with
    | zero => simp [toF5_zero]
    | succ r ih =>
      have hstep : ∀ i : Fin 5, π (i + 1) = π i + k := by
        intro i
        have h := congrArg (fun f : Equiv.Perm (Fin 5) => f (π i)) hk
        simp only [Equiv.Perm.mul_apply, cycle5_pow_apply, toF5_val] at h
        have hinv : π⁻¹ (π i) = i := Equiv.symm_apply_apply π i
        rw [hinv] at h
        simpa [cycle5] using h
      rw [toF5_add, toF5_one, hstep, ih, add_mul, one_mul, add_assoc]
  let toPair : S → Fin 5 × {k : Fin 5 // k ≠ 0} := fun π =>
    let k := Classical.choose π.2
    ⟨π.1 0, ⟨k, hk_ne_zero π k (Classical.choose_spec π.2)⟩⟩
  have hinj : Function.Injective toPair := by
    intro a b hab
    have h0 : a.1 0 = b.1 0 := congrArg Prod.fst hab
    have hk : Classical.choose a.2 = Classical.choose b.2 := congrArg (fun p => p.2.1) hab
    apply Subtype.ext
    refine Equiv.ext fun i => ?_
    rw [← toF5_val i, hdet a.1 _ (Classical.choose_spec a.2) i.val,
      hdet b.1 _ (Classical.choose_spec b.2) i.val, h0, hk]
  calc Fintype.card S
      ≤ Fintype.card (Fin 5 × {k : Fin 5 // k ≠ 0}) := Fintype.card_le_of_injective toPair hinj
    _ = 20 := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_fin]

private lemma card_normalizer_P_sub_le : Fintype.card normP ≤ 12500 := by
  let incl : normP →* normDiag :=
    Subgroup.inclusion normalizer_P_le_normalizer_diag
  let φ : normP →* Equiv.Perm (Fin 5) := normPermHom.comp incl
  have hker_le : Fintype.card φ.ker ≤ 625 := by
    rw [← card_diagSub]
    refine Fintype.card_le_of_injective (fun z : φ.ker => (⟨z.1.1, fun i j hij => by
      by_contra hnz
      have heq := (normPerm_spec (incl z.1) i j).mp hnz
      have h1 : normPerm (incl z.1) = 1 := z.2
      rw [h1, Equiv.Perm.one_apply] at heq
      exact hij heq⟩ : diagSub)) ?_
    intro a b h
    dsimp only at h
    have hval : a.1.1 = b.1.1 := congrArg (fun z : diagSub => z.1) h
    exact Subtype.ext (Subtype.ext hval)
  have himg_sub : ∀ x : normP,
      ∃ k : Fin 5, φ x * cycle5 * (φ x)⁻¹ = cycle5 ^ k.val := by
    intro x
    have hshiftP : shiftSU ∈ P_sub := ⟨1, diagSub.one_mem, 1, by simp⟩
    have hconjP : x.1 * shiftSU * x.1⁻¹ ∈ P_sub := (x.2 shiftSU).mp hshiftP
    rcases hconjP with ⟨A, hA, k, hEq⟩
    have hAN : A ∈ normDiag := Subgroup.le_normalizer hA
    have hAP : normPermHom ⟨A, hAN⟩ = 1 := by
      refine Equiv.ext fun j => ?_
      obtain ⟨d, hd⟩ := diagSub_mem_diag_pow A hA j
      have hnz : A.1.1 j j ≠ 0 := by rw [hd]; exact pow_ne_zero _ ω_ne_zero
      exact ((normPerm_spec ⟨A, hAN⟩ j j).mp hnz).symm
    have hLHS : normPermHom (incl x * ⟨shiftSU, shiftSU_mem_normalizer_diag⟩ * (incl x)⁻¹) =
        φ x * cycle5 * (φ x)⁻¹ := by
      rw [map_mul, map_mul, map_inv, normPermHom_shiftSU]
      rfl
    have hRHS : normPermHom (⟨A, hAN⟩ * ⟨shiftSU, shiftSU_mem_normalizer_diag⟩ ^ k.val) =
        cycle5 ^ k.val := by
      rw [map_mul, map_pow, hAP, one_mul, normPermHom_shiftSU]
    have hEqN : incl x * ⟨shiftSU, shiftSU_mem_normalizer_diag⟩ * (incl x)⁻¹ =
        ⟨A, hAN⟩ * ⟨shiftSU, shiftSU_mem_normalizer_diag⟩ ^ k.val := by
      apply Subtype.ext; exact hEq
    refine ⟨k, ?_⟩
    rw [← hLHS, hEqN, hRHS]
  have hrange_le : Fintype.card φ.range ≤ 20 := by
    calc Fintype.card φ.range
        ≤ Fintype.card {π : Equiv.Perm (Fin 5) // ∃ k : Fin 5, π * cycle5 * π⁻¹ = cycle5 ^ k.val} :=
          Fintype.card_le_of_injective
            (fun y : φ.range => ⟨y.1, by rcases y.2 with ⟨x, hx⟩; exact hx ▸ himg_sub x⟩)
            (fun a b h => by
              dsimp only at h
              have hval : a.1 = b.1 :=
                congrArg (fun z : {π : Equiv.Perm (Fin 5) // ∃ k : Fin 5, π * cycle5 * π⁻¹ = cycle5 ^ k.val} => z.1) h
              exact Subtype.ext hval)
      _ ≤ 20 := card_cycle5_normalizer_le
  have hmul := Subgroup.card_mul_index φ.ker
  have hquot := Fintype.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hmul
  have hidx : φ.ker.index = Fintype.card φ.range := by
    have : Nat.card (normP ⧸ φ.ker) = φ.ker.index := rfl
    rw [← this, Nat.card_eq_fintype_card, hquot]
  rw [hidx] at hmul
  calc Fintype.card normP
      = Fintype.card φ.ker * Fintype.card φ.range := hmul.symm
    _ ≤ 625 * 20 := Nat.mul_le_mul hker_le hrange_le
    _ = 12500 := by norm_num

private def P_sylow : Sylow 5 SU5 :=
  Sylow.ofCard P_sub (by
    rw [Nat.card_eq_fintype_card, card_P_sub, Nat.card_eq_fintype_card, card_SU5]
    have hfac : (267219763200000 : ℕ) = 5 ^ 5 * 85510324224 := by norm_num
    rw [hfac, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow (by norm_num), Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 85510324224), add_zero]
    norm_num)

private lemma card_Sylow_SU5_ge : 21377581056 ≤ Nat.card (Sylow 5 SU5) := by
  have hcard : Nat.card (Sylow 5 SU5) = (Subgroup.normalizer (P_sylow : Set SU5)).index :=
    Sylow.card_eq_index_normalizer P_sylow
  have hmul := Subgroup.card_mul_index (Subgroup.normalizer (P_sylow : Set SU5))
  have hPeq : (P_sylow : Set SU5) = (P_sub : Set SU5) := rfl
  rw [hPeq] at hcard hmul
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_SU5] at hmul
  have hle := card_normalizer_P_sub_le
  rw [hcard]
  nlinarith

/- ## Section 4: Upper bound on `numPElements 5 SU5` via unitary diagonalization -/

/-- Every 5-element of `SU5` satisfies `g ^ 5 = 1`. -/
private lemma pElement_pow_five (g : SU5) (hg : ∃ k : ℕ, orderOf g = 5 ^ k) : g ^ 5 = 1 := by
  obtain ⟨k, hk⟩ := hg
  have hpg : IsPGroup 5 (Subgroup.zpowers g) := by
    rw [IsPGroup.iff_card]
    refine ⟨k, ?_⟩
    rw [Nat.card_zpowers, hk]
  obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq SU5 Q P_sylow
  have hgQ : g ∈ (Q : Subgroup SU5) := hQ (Subgroup.mem_zpowers g)
  have hconjP : x * g * x⁻¹ ∈ P_sub := by
    have hmem : x * g * x⁻¹ ∈ x • Q := ⟨g, hgQ, rfl⟩
    rw [hx] at hmem
    exact hmem
  have h5 : (x * g * x⁻¹) ^ 5 = 1 := P_sub_pow_five _ hconjP
  rw [conj_pow] at h5
  calc g ^ 5 = x⁻¹ * (x * g ^ 5 * x⁻¹) * x := by group
    _ = x⁻¹ * 1 * x := by rw [h5]
    _ = 1 := by group

/-- Every `g : SU5` with `g ^ 5 = 1` is `GU 5`-conjugate to `diagGU ev` for some monotone
`ev : Fin 5 → Fin 5` with `(∑ i, (ev i).val) % 5 = 0`. -/
private lemma exists_GU_conj_diag_of_pow_five (g : SU5) (hg5 : g ^ 5 = 1) :
    ∃ ev : Fin 5 → Fin 5, Monotone ev ∧ (∑ i : Fin 5, (ev i).val) % 5 = 0 ∧
      ∃ U : GU 5, U * diagGU ev * U⁻¹ = g.1 := by
  have hgM5 : g.1.1 ^ 5 = 1 := by
    have h : (g.1 ^ 5).1 = (1 : GU 5).1 := congrArg (fun z : SU5 => z.1.1) hg5
    rwa [GU_pow_val, GU_one_val] at h
  -- Eigenspaces `E l = ker(g - ω^l I)`
  let E : Fin 5 → Submodule F (Fin 5 → F) := fun l =>
    { carrier := {v : Fin 5 → F | g.1.1.mulVec v = (ω ^ l.val) • v}
      add_mem' := fun {u w} hu hw => by
        change g.1.1.mulVec (u + w) = (ω ^ l.val) • (u + w)
        rw [Matrix.mulVec_add, hu, hw, smul_add]
      zero_mem' := by simp
      smul_mem' := fun c {v} hv => by
        change g.1.1.mulVec (c • v) = (ω ^ l.val) • (c • v)
        rw [Matrix.mulVec_smul, hv, smul_comm] }
  -- Idempotent projections `proj l v = ∑ r : Fin 5, (ω ^ (r * l))⁻¹ • (g^r) v` (since 5 = 1 in F!)
  let proj : Fin 5 → (Fin 5 → F) → (Fin 5 → F) := fun l v =>
    ∑ r : Fin 5, (ω ^ (r.val * l.val))⁻¹ • (g.1.1 ^ r.val).mulVec v
  have hproj_mem : ∀ l v, proj l v ∈ E l := by
    intro l v
    change g.1.1.mulVec (proj l v) = (ω ^ l.val) • proj l v
    simp only [proj, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum, smul_smul]
    rw [← Fintype.sum_equiv cycle5
      (fun r => (ω ^ (r.val * l.val))⁻¹ • g.1.1.mulVec ((g.1.1 ^ r.val).mulVec v))
      (fun r => (ω ^ l.val * (ω ^ (r.val * l.val))⁻¹) • (g.1.1 ^ r.val).mulVec v)]
    intro r
    have hpow : g.1.1.mulVec ((g.1.1 ^ r.val).mulVec v) = (g.1.1 ^ (cycle5 r).val).mulVec v := by
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      by_cases hr : r.val + 1 < 5
      · have hc : (cycle5 r).val = r.val + 1 := by
          change (r + 1).val = r.val + 1
          rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt hr]
        rw [hc]
      · have hr4 : r.val = 4 := by omega
        have hc : (cycle5 r).val = 0 := by
          change (r + 1).val = 0
          rw [Fin.val_add, Fin.val_one, hr4]
        rw [hr4, hc, pow_zero, hgM5]
    have hcoeff : (ω ^ (r.val * l.val))⁻¹ = ω ^ l.val * (ω ^ ((cycle5 r).val * l.val))⁻¹ := by
      have h1 : ω ^ ((r.val + 1) * l.val) = ω ^ ((cycle5 r).val * l.val) := by
        by_cases hr : r.val + 1 < 5
        · have hc : (cycle5 r).val = r.val + 1 := by
            change (r + 1).val = r.val + 1
            rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt hr]
          rw [hc]
        · have hr4 : r.val = 4 := by omega
          have hc : (cycle5 r).val = 0 := by
            change (r + 1).val = 0
            rw [Fin.val_add, Fin.val_one, hr4]
          rw [hr4, hc, zero_mul, pow_zero, pow_mul, ω_pow_five, one_pow]
      rw [← h1, add_mul, one_mul, pow_add, mul_inv]
      have hne : ω ^ l.val ≠ 0 := pow_ne_zero _ ω_ne_zero
      field_simp [hne]
    rw [hpow, hcoeff]
  have hsum_proj : ∀ v, ∑ l : Fin 5, proj l v = v := by
    intro v
    simp only [proj]
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin 5,
        (∑ l : Fin 5, (ω ^ (r.val * l.val))⁻¹ • (g.1.1 ^ r.val).mulVec v) =
          if r = 0 then v else 0 := by
      intro r
      rw [← Finset.sum_smul]
      have hcoeff : (∑ l : Fin 5, (ω ^ (r.val * l.val))⁻¹) = if r = 0 then 1 else 0 := by
        have hrew : ∀ l : Fin 5, (ω ^ (r.val * l.val))⁻¹ = ω ^ ((5 - r.val) * l.val) := by
          intro l
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_add, ← add_mul]
          have hr : r.val + (5 - r.val) = 5 := by omega
          rw [hr, pow_mul, ω_pow_five, one_pow]
        simp_rw [hrew, sum_ω_pow]
        have hdvd : 5 ∣ (5 - r.val) ↔ r = 0 := by
          have := r.isLt
          constructor
          · intro h; ext; omega
          · rintro rfl; simp
        simp [hdvd]
      rw [hcoeff]
      split_ifs with hr
      · subst hr; simp
      · simp
    simp_rw [hinner]
    simp
  have hproj_eigen : ∀ μ l : Fin 5, ∀ w ∈ E l, proj μ w = if μ = l then w else 0 := by
    intro μ l w hw
    have hpow_w : ∀ r : ℕ, (g.1.1 ^ r).mulVec w = (ω ^ (r * l.val)) • w := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hw, smul_smul,
          add_mul, one_mul, pow_add]
    simp only [proj, hpow_w, smul_smul, ← Finset.sum_smul]
    have hcoeff : (∑ r : Fin 5, (ω ^ (r.val * μ.val))⁻¹ * ω ^ (r.val * l.val)) =
        if μ = l then 1 else 0 := by
      have hrew : ∀ r : Fin 5, (ω ^ (r.val * μ.val))⁻¹ * ω ^ (r.val * l.val) =
          ω ^ ((5 - μ.val + l.val) * r.val) := by
        intro r
        have hinv : (ω ^ (r.val * μ.val))⁻¹ = ω ^ ((5 - μ.val) * r.val) := by
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_add, mul_comm r.val μ.val, ← add_mul]
          have hμ : μ.val + (5 - μ.val) = 5 := by omega
          rw [hμ, pow_mul, ω_pow_five, one_pow]
        rw [hinv, ← pow_add, mul_comm r.val l.val, ← add_mul]
      simp_rw [hrew, sum_ω_pow]
      have hdvd : 5 ∣ (5 - μ.val + l.val) ↔ μ = l := by
        have hμ := μ.isLt; have hl := l.isLt
        constructor
        · intro h; ext; omega
        · rintro rfl; rw [show 5 - μ.val + μ.val = 5 by omega]
      simp [hdvd]
    rw [hcoeff]
    split_ifs <;> simp
  -- Pairwise orthogonality of eigenspaces
  have horth : ∀ l μ : Fin 5, l ≠ μ → ∀ u ∈ E l, ∀ w ∈ E μ, herm u w = 0 := by
    intro l μ hne u hu w hw
    have h1 := GU_herm_mulVec g.1 u w
    rw [hu, hw, herm_smul_left, herm_smul_right, σ_ω_pow] at h1
    have h2 : ((ω ^ l.val)⁻¹ * ω ^ μ.val - 1) * herm u w = 0 := by linear_combination h1
    have hfac : (ω ^ l.val)⁻¹ * ω ^ μ.val - 1 ≠ 0 := by
      intro hz
      have heq : (ω ^ l.val)⁻¹ * ω ^ μ.val = 1 := sub_eq_zero.mp hz
      have hωeq : ω ^ μ.val = ω ^ l.val := by
        calc ω ^ μ.val = ω ^ l.val * ((ω ^ l.val)⁻¹ * ω ^ μ.val) := by
              rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ω_ne_zero), one_mul]
          _ = ω ^ l.val * 1 := by rw [heq]
          _ = ω ^ l.val := mul_one _
      exact hne (ω_pow_inj hωeq).symm
    exact (mul_eq_zero.mp h2).resolve_left hfac
  -- Non-degeneracy of each eigenspace
  have hnondeg : ∀ l : Fin 5, NondegOn (E l) := by
    intro l u hu hperp
    apply herm_eq_zero_of_forall
    intro v
    rw [← hsum_proj v, herm_sum_right]
    apply Finset.sum_eq_zero
    intro μ _
    by_cases h : l = μ
    · subst h; exact hperp _ (hproj_mem l v)
    · exact horth l μ h u hu _ (hproj_mem μ v)
  -- Sum of dimensions of eigenspaces is 5 via the explicit linear equivalence `F^5 ≃ₗ[F] ∀ l, E l`
  have hsum_dim : ∑ l : Fin 5, Module.finrank F (E l) = 5 := by
    let e : (Fin 5 → F) ≃ₗ[F] (∀ l : Fin 5, E l) :=
      { toFun := fun v l => ⟨proj l v, hproj_mem l v⟩
        map_add' := fun u w => by
          ext l i; simp [proj, Matrix.mulVec_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          ext l i; simp [proj, Matrix.mulVec_smul, smul_comm c, Finset.smul_sum]
        invFun := fun f => ∑ l : Fin 5, (f l).1
        left_inv := fun v => hsum_proj v
        right_inv := fun f => by
          ext μ i
          have hproj_sum : proj μ (∑ l : Fin 5, (f l).1) = ∑ l : Fin 5, proj μ (f l).1 := by
            simp only [proj, Matrix.mulVec_sum, Finset.smul_sum]
            rw [Finset.sum_comm]
          have hval : proj μ (∑ l : Fin 5, (f l).1) = (f μ).1 := by
            rw [hproj_sum]
            rw [Finset.sum_eq_single μ]
            · rw [hproj_eigen μ μ (f μ).1 (f μ).2, if_pos rfl]
            · intro l _ hl; rw [hproj_eigen μ l (f l).1 (f l).2, if_neg (Ne.symm hl)]
            · intro h; exact absurd (Finset.mem_univ μ) h
          exact congrFun hval i }
    have hdim := LinearEquiv.finrank_eq e
    rw [Module.finrank_pi, Fintype.card_fin, Module.finrank_pi_fintype] at hdim
    exact hdim.symm
  -- Orthonormal basis in each `E l`
  have honb_all : ∀ l : Fin 5, ∃ b : Fin (Module.finrank F (E l)) → Fin 5 → F,
      (∀ j, b j ∈ E l) ∧ (∀ j1 j2, herm (b j1) (b j2) = if j1 = j2 then 1 else 0) :=
    fun l => exists_onb (Module.finrank F (E l)) (E l) (hnondeg l) rfl
  choose b hbE hbonb using honb_all
  -- Concatenate bases in monotone order of `l : Fin 5` via partial sums!
  let m : Fin 5 → ℕ := fun l => Module.finrank F (E l)
  let pfx : Fin 5 → ℕ := fun l => ∑ μ ∈ Finset.univ.filter (fun μ : Fin 5 => μ < l), m μ
  have hpfx_lt : ∀ (l : Fin 5) (j : Fin (m l)), pfx l + j.val < 5 := by
    intro l j
    have hdisj : Disjoint (Finset.univ.filter (fun μ : Fin 5 => μ < l)) {l} := by
      simp
    have hsub : insert l (Finset.univ.filter (fun μ : Fin 5 => μ < l)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hle : m l + pfx l ≤ 5 := by
      calc m l + pfx l = ∑ μ ∈ insert l (Finset.univ.filter (fun μ : Fin 5 => μ < l)), m μ := by
            rw [Finset.sum_insert (by simp)]
        _ ≤ ∑ μ : Fin 5, m μ := Finset.sum_le_sum_of_subset hsub
        _ = 5 := hsum_dim
    have := j.isLt
    omega
  let toFin5 : (Σ l : Fin 5, Fin (m l)) → Fin 5 :=
    fun ⟨l, j⟩ => ⟨pfx l + j.val, hpfx_lt l j⟩
  have htoFin5_mono : ∀ (p q : Σ l : Fin 5, Fin (m l)),
      p.1 < q.1 → (toFin5 p).val < (toFin5 q).val := by
    rintro ⟨l1, j1⟩ ⟨l2, j2⟩ hlt
    change pfx l1 + j1.val < pfx l2 + j2.val
    have hsub : insert l1 (Finset.univ.filter (fun μ : Fin 5 => μ < l1)) ⊆
        Finset.univ.filter (fun μ : Fin 5 => μ < l2) := by
      intro μ hμ
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hμ with rfl | hμ'
      · exact hlt
      · exact lt_trans (Finset.mem_filter.mp hμ').2 hlt
    have hle : m l1 + pfx l1 ≤ pfx l2 := by
      calc m l1 + pfx l1 = ∑ μ ∈ insert l1 (Finset.univ.filter (fun μ : Fin 5 => μ < l1)), m μ := by
            rw [Finset.sum_insert (by simp)]
        _ ≤ ∑ μ ∈ Finset.univ.filter (fun μ : Fin 5 => μ < l2), m μ :=
            Finset.sum_le_sum_of_subset hsub
    have := j1.isLt
    omega
  have htoFin5_inj : Function.Injective toFin5 := by
    rintro ⟨l1, j1⟩ ⟨l2, j2⟩ hEq
    have hval : (toFin5 ⟨l1, j1⟩).val = (toFin5 ⟨l2, j2⟩).val := congrArg Fin.val hEq
    rcases lt_trichotomy l1 l2 with hlt | rfl | hgt
    · exact absurd hval (ne_of_lt (htoFin5_mono ⟨l1, j1⟩ ⟨l2, j2⟩ hlt))
    · have hj : j1.val = j2.val := by
        change pfx l1 + j1.val = pfx l1 + j2.val at hval
        omega
      cases Fin.ext hj; rfl
    · exact absurd hval.symm (ne_of_lt (htoFin5_mono ⟨l2, j2⟩ ⟨l1, j1⟩ hgt))
  have hcard_sig : Fintype.card (Σ l : Fin 5, Fin (m l)) = 5 := by
    rw [Fintype.card_sigma]
    simpa [m] using hsum_dim
  let idxEquiv : (Σ l : Fin 5, Fin (m l)) ≃ Fin 5 :=
    Equiv.ofBijective toFin5 ((Fintype.bijective_iff_injective_and_card toFin5).mpr
      ⟨htoFin5_inj, by rw [hcard_sig, Fintype.card_fin]⟩)
  let ev : Fin 5 → Fin 5 := fun i => (idxEquiv.symm i).1
  have hev_mono : Monotone ev := by
    intro i j hij
    by_contra hlt
    push Not at hlt
    have hval := htoFin5_mono (idxEquiv.symm j) (idxEquiv.symm i) hlt
    have h1 : toFin5 (idxEquiv.symm j) = j := idxEquiv.apply_symm_apply j
    have h2 : toFin5 (idxEquiv.symm i) = i := idxEquiv.apply_symm_apply i
    rw [h1, h2] at hval
    exact absurd hval (not_lt.mpr hij)
  -- Build unitary matrix `U` whose `j`-th column is `b (idxEquiv.symm j).1 (idxEquiv.symm j).2`
  let cols : Fin 5 → Fin 5 → F := fun j => b (idxEquiv.symm j).1 (idxEquiv.symm j).2
  let Umat : Matrix (Fin 5) (Fin 5) F := Matrix.of fun i j => cols j i
  have hUunit : conjTrans Umat * Umat = 1 := by
    ext j1 j2
    rw [conjTrans_mul_apply, Matrix.one_apply]
    change herm (cols j1) (cols j2) = if j1 = j2 then 1 else 0
    have hp : (idxEquiv.symm j1).1 = (idxEquiv.symm j2).1 →
        herm (cols j1) (cols j2) = if j1 = j2 then 1 else 0 := by
      intro hlam
      rcases h1 : idxEquiv.symm j1 with ⟨l1, k1⟩
      rcases h2 : idxEquiv.symm j2 with ⟨l2, k2⟩
      simp only [h1, h2] at hlam
      subst hlam
      have hcol1 : cols j1 = b l1 k1 := by
        dsimp only [cols]; generalize idxEquiv.symm j1 = p1 at h1 ⊢; subst h1; rfl
      have hcol2 : cols j2 = b l1 k2 := by
        dsimp only [cols]; generalize idxEquiv.symm j2 = p2 at h2 ⊢; subst h2; rfl
      rw [hcol1, hcol2, hbonb l1 k1 k2]
      have hiff : k1 = k2 ↔ j1 = j2 := by
        constructor
        · rintro rfl
          have : idxEquiv.symm j1 = idxEquiv.symm j2 := by rw [h1, h2]
          exact idxEquiv.symm.injective this
        · rintro rfl
          have : (⟨l1, k1⟩ : Σ l : Fin 5, Fin (m l)) = ⟨l1, k2⟩ := h1.symm.trans h2
          exact eq_of_heq (Sigma.ext_iff.mp this).2
      simp [hiff]
    by_cases hlam : (idxEquiv.symm j1).1 = (idxEquiv.symm j2).1
    · exact hp hlam
    · have hne : j1 ≠ j2 := fun h => hlam (by rw [h])
      rw [if_neg hne]
      exact horth _ _ hlam _ (hbE _ _) _ (hbE _ _)
  let U : GU 5 := ⟨Umat, hUunit⟩
  have hUconj : U * diagGU ev * U⁻¹ = g.1 := by
    -- Equivalently `g.1.1 * Umat = Umat * (diagGU ev).1`
    have hmul : g.1.1 * Umat = Umat * (diagGU ev).1 := by
      ext i j
      have hcol : g.1.1.mulVec (cols j) = (ω ^ (ev j).val) • cols j :=
        hbE (idxEquiv.symm j).1 (idxEquiv.symm j).2
      have hlhs : (g.1.1 * Umat) i j = g.1.1.mulVec (cols j) i := rfl
      have hrhs : (Umat * (diagGU ev).1) i j = Umat i j * ω ^ (ev j).val := by
        change (Umat * Matrix.diagonal (fun k => ω ^ (ev k).val)) i j = _
        rw [Matrix.mul_diagonal]
      rw [hlhs, hcol, Pi.smul_apply, smul_eq_mul, hrhs, mul_comm]
      rfl
    have hGU : g.1 * U = U * diagGU ev := GU.ext hmul
    calc U * diagGU ev * U⁻¹ = (g.1 * U) * U⁻¹ := by rw [← hGU]
      _ = g.1 := mul_inv_cancel_right g.1 U
  have hsum_ev : (∑ i : Fin 5, (ev i).val) % 5 = 0 := by
    have hdet : (diagGU ev).1.det = 1 := by
      have h1 : (U * diagGU ev * U⁻¹).1.det = g.1.1.det := by rw [hUconj]
      rw [GU_mul_val, GU_mul_val, Matrix.det_mul, Matrix.det_mul, SU5_det_eq_one g] at h1
      have hUdet : U.1.det * (U⁻¹).1.det = 1 := by
        rw [← Matrix.det_mul, ← GU_mul_val, mul_inv_cancel, GU_one_val, Matrix.det_one]
      calc (diagGU ev).1.det = (U.1.det * (U⁻¹).1.det) * (diagGU ev).1.det := by rw [hUdet, one_mul]
        _ = U.1.det * (diagGU ev).1.det * (U⁻¹).1.det := by ring
        _ = 1 := h1
    rw [diagGU_det, ω_pow_eq_one_iff] at hdet
    exact Nat.mod_eq_zero_of_dvd hdet
  exact ⟨ev, hev_mono, hsum_ev, U, hUconj⟩

/-- Block-diagonal centralizer bound: the `GU 5`-conjugacy class of `diagGU ev` has size at most
`|GU 5| / ∏ l, |GU (m l)|`. -/
private lemma card_conjClass_diagGU_le (ev : Fin 5 → Fin 5) :
    Fintype.card {X : GU 5 // ∃ U : GU 5, U * diagGU ev * U⁻¹ = X} ≤
      1336098816000000 / ∏ l : Fin 5, guCard (Finset.univ.filter (fun i : Fin 5 => ev i = l)).card := by
  let D := diagGU ev
  let m : Fin 5 → ℕ := fun l => (Finset.univ.filter (fun i : Fin 5 => ev i = l)).card
  let Orb := {X : GU 5 // ∃ U : GU 5, U * D * U⁻¹ = X}
  let Stab := {U : GU 5 // U * D * U⁻¹ = D}
  -- Orbit-stabilizer: `|Orb| * |Stab| = |GU 5|`
  have horb_stab : Fintype.card Orb * Fintype.card Stab = Fintype.card (GU 5) := by
    let act : GU 5 → Orb := fun U => ⟨U * D * U⁻¹, ⟨U, rfl⟩⟩
    let e := (Equiv.sigmaFiberEquiv act).symm
    have htot := Fintype.card_congr e
    rw [Fintype.card_sigma] at htot
    have hfib : ∀ X : Orb, Fintype.card {U : GU 5 // act U = X} = Fintype.card Stab := by
      intro X
      obtain ⟨U0, hU0⟩ := X.2
      let f : {U : GU 5 // act U = X} ≃ Stab :=
        { toFun := fun ⟨U, hU⟩ => ⟨U0⁻¹ * U, by
            have h1 : U * D * U⁻¹ = U0 * D * U0⁻¹ := (congrArg Subtype.val hU).trans hU0.symm
            calc (U0⁻¹ * U) * D * (U0⁻¹ * U)⁻¹ = U0⁻¹ * (U * D * U⁻¹) * U0 := by group
              _ = U0⁻¹ * (U0 * D * U0⁻¹) * U0 := by rw [h1]
              _ = D := by group⟩
          invFun := fun ⟨V, hV⟩ => ⟨U0 * V, Subtype.ext (by
            calc (U0 * V) * D * (U0 * V)⁻¹ = U0 * (V * D * V⁻¹) * U0⁻¹ := by group
              _ = U0 * D * U0⁻¹ := by rw [hV]
              _ = X.1 := hU0)⟩
          left_inv := fun ⟨U, _⟩ => Subtype.ext (mul_inv_cancel_left U0 U)
          right_inv := fun ⟨V, _⟩ => Subtype.ext (inv_mul_cancel_left U0 V) }
      exact Fintype.card_congr f
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at htot
    exact htot.symm
  -- Inject `∀ l : Fin 5, GU (m l)` into `Stab` as block-diagonal matrices!
  let idx : ∀ l : Fin 5, {i : Fin 5 // ev i = l} ≃ Fin (m l) :=
    fun l => Fintype.equivFinOfCardEq (by simp [m, Fintype.card_subtype])
  let blockMat : (∀ l : Fin 5, GU (m l)) → Matrix (Fin 5) (Fin 5) F := fun f =>
    Matrix.of fun i j =>
      if h : ev i = ev j then
        (f (ev i)).1 (idx (ev i) ⟨i, rfl⟩) (idx (ev i) ⟨j, h.symm⟩)
      else 0
  have hblock_unit : ∀ f : ∀ l : Fin 5, GU (m l), conjTrans (blockMat f) * blockMat f = 1 := by
    intro f
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hev : ev i = ev j
    · -- Only `k` with `ev k = ev i` contributes
      have hsum : (∑ k : Fin 5, conjTrans (blockMat f) i k * blockMat f k j) =
          ∑ k : {k : Fin 5 // ev k = ev i},
            σ ((f (ev i)).1 (idx (ev i) k) (idx (ev i) ⟨i, rfl⟩)) *
              (f (ev i)).1 (idx (ev i) k) (idx (ev i) ⟨j, hev.symm⟩) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 5 => ev k = ev i)]
        have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin 5 => ¬ ev k = ev i),
            conjTrans (blockMat f) i k * blockMat f k j = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hne : ev k ≠ ev i := (Finset.mem_filter.mp hk).2
          simp [conjTrans_apply, blockMat, hne]
        rw [hzero, add_zero]
        rw [← Finset.sum_coe_sort (Finset.univ.filter (fun k : Fin 5 => ev k = ev i))]
        let eSub : {k // k ∈ Finset.univ.filter (fun k : Fin 5 => ev k = ev i)} ≃
            {k : Fin 5 // ev k = ev i} :=
          Equiv.subtypeEquivRight (fun k => by simp)
        rw [Fintype.sum_equiv eSub _
          (fun k : {k : Fin 5 // ev k = ev i} =>
            σ ((f (ev i)).1 (idx (ev i) k) (idx (ev i) ⟨i, rfl⟩)) *
              (f (ev i)).1 (idx (ev i) k) (idx (ev i) ⟨j, hev.symm⟩))]
        intro k
        have hki : ev k.1 = ev i := (Finset.mem_filter.mp k.2).2
        have hkj : ev k.1 = ev j := hki.trans hev
        simp only [eSub, conjTrans_apply, blockMat, Matrix.of_apply, hki, hev, ↓reduceDIte]
        have hpair : ∀ (l' : Fin 5) (hl : l' = ev i)
            (x y z : {k : Fin 5 // ev k = l'}) (x' y' z' : {k : Fin 5 // ev k = ev i}),
            x.1 = x'.1 → y.1 = y'.1 → z.1 = z'.1 →
            σ ((f l').1 (idx l' x) (idx l' y)) * (f l').1 (idx l' x) (idx l' z) =
              σ ((f (ev i)).1 (idx (ev i) x') (idx (ev i) y')) *
                (f (ev i)).1 (idx (ev i) x') (idx (ev i) z') := by
          intro l' hl x y z x' y' z' hx hy hz
          subst hl
          have : x = x' := Subtype.ext hx
          have : y = y' := Subtype.ext hy
          have : z = z' := Subtype.ext hz
          subst_vars; rfl
        exact hpair (ev k.1) hki ⟨k.1, rfl⟩ ⟨i, hki.symm⟩ ⟨j, hkj.symm⟩
          ⟨k.1, hki⟩ ⟨i, rfl⟩ ⟨j, hev.symm⟩ rfl rfl rfl
      rw [hsum]
      rw [Fintype.sum_equiv (idx (ev i)) _
        (fun a : Fin (m (ev i)) =>
          σ ((f (ev i)).1 a (idx (ev i) ⟨i, rfl⟩)) *
            (f (ev i)).1 a (idx (ev i) ⟨j, hev.symm⟩))
        (fun _ => rfl)]
      have hunit := congrFun (congrFun (f (ev i)).2 (idx (ev i) ⟨i, rfl⟩)) (idx (ev i) ⟨j, hev.symm⟩)
      simp only [Matrix.mul_apply, conjTrans_apply, Matrix.one_apply] at hunit
      rw [hunit]
      have hiff : idx (ev i) ⟨i, rfl⟩ = idx (ev i) ⟨j, hev.symm⟩ ↔ i = j := by
        constructor
        · intro h; exact congrArg Subtype.val ((idx (ev i)).injective h)
        · rintro rfl; rfl
      simp [hiff]
    · have hij : i ≠ j := fun h => hev (by rw [h])
      rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hki : ev k = ev i
      · have hkj : ev k ≠ ev j := fun h => hev (hki.symm.trans h)
        simp [conjTrans_apply, blockMat, hkj]
      · simp [conjTrans_apply, blockMat, hki]
  have hblock_comm : ∀ f : ∀ l : Fin 5, GU (m l),
      (⟨blockMat f, hblock_unit f⟩ : GU 5) * D * (⟨blockMat f, hblock_unit f⟩ : GU 5)⁻¹ = D := by
    intro f
    have hmul : blockMat f * D.1 = D.1 * blockMat f := by
      ext i j
      change (blockMat f * Matrix.diagonal (fun k => ω ^ (ev k).val)) i j =
        (Matrix.diagonal (fun k => ω ^ (ev k).val) * blockMat f) i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [blockMat, Matrix.of_apply]
      split_ifs with h
      · have hω : ω ^ (ev j).val = ω ^ (ev i).val := by rw [h]
        rw [hω, mul_comm]
      · simp
    let B : GU 5 := ⟨blockMat f, hblock_unit f⟩
    have hGU : B * D = D * B := GU.ext hmul
    calc B * D * B⁻¹ = (D * B) * B⁻¹ := by rw [hGU]
      _ = D := mul_inv_cancel_right D B
  let embed : (∀ l : Fin 5, GU (m l)) → Stab := fun f =>
    ⟨⟨blockMat f, hblock_unit f⟩, hblock_comm f⟩
  have hembed_inj : Function.Injective embed := by
    intro f1 f2 hf
    funext l
    apply GU.ext
    ext a b
    let i := (idx l).symm a
    let j := (idx l).symm b
    have hij := congrFun (congrFun (congrArg (fun z : Stab => z.1.1) hf) i.1) j.1
    have hevi : ev i.1 = l := i.2
    have hevj : ev j.1 = l := j.2
    have heq : ev i.1 = ev j.1 := hevi.trans hevj.symm
    simp only [embed, blockMat, Matrix.of_apply, heq, ↓reduceDIte] at hij
    have hcast : ∀ (f : ∀ μ : Fin 5, GU (m μ)) (l' : Fin 5) (hl : l' = l)
        (x y : {k : Fin 5 // ev k = l'}) (hx : x.1 = i.1) (hy : y.1 = j.1),
        (f l').1 (idx l' x) (idx l' y) = (f l).1 a b := by
      intro f l' hl x y hx hy
      subst hl
      have hx' : x = (idx l').symm a := Subtype.ext hx
      have hy' : y = (idx l').symm b := Subtype.ext hy
      rw [hx', hy', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h1 := hcast f1 (ev i.1) hevi ⟨i.1, rfl⟩ ⟨j.1, heq.symm⟩ rfl rfl
    have h2 := hcast f2 (ev i.1) hevi ⟨i.1, rfl⟩ ⟨j.1, heq.symm⟩ rfl rfl
    rwa [h1, h2] at hij
  have hstab_ge : ∏ l : Fin 5, guCard (m l) ≤ Fintype.card Stab := by
    have hprod : Fintype.card (∀ l : Fin 5, GU (m l)) = ∏ l : Fin 5, guCard (m l) := by
      rw [Fintype.card_pi]
      apply Finset.prod_congr rfl
      intro l _
      exact card_GU_eq (m l) ((Finset.card_filter_le _ _).trans (by simp))
    rw [← hprod]
    exact Fintype.card_le_of_injective embed hembed_inj
  have hpos : 0 < ∏ l : Fin 5, guCard (m l) := by
    apply Finset.prod_pos
    intro l _
    have hm : m l ≤ 5 := (Finset.card_filter_le _ _).trans (by simp)
    interval_cases m l <;> simp [guCard]
  rw [card_GU_eq 5 (le_refl 5)] at horb_stab
  simp only [guCard] at horb_stab
  exact Nat.le_div_iff_mul_le hpos |>.mpr (by
    calc Fintype.card Orb * ∏ l : Fin 5, guCard (m l)
        ≤ Fintype.card Orb * Fintype.card Stab := Nat.mul_le_mul_left _ hstab_ge
      _ = 1336098816000000 := horb_stab)

/-- The exact 26 monotone 5-tuples in `Fin 5` with sum divisible by `5`. -/
private def mkEv (a b c d e : Fin 5) : Fin 5 → Fin 5
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e

private def validTuples : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(0,0,0,0,0), (1,1,1,1,1), (2,2,2,2,2), (3,3,3,3,3), (4,4,4,4,4),
   (0,1,2,3,4),
   (0,0,0,1,4), (0,0,0,2,3),
   (0,1,1,1,2), (1,1,1,3,4),
   (0,2,2,2,4), (1,2,2,2,3),
   (0,1,3,3,3), (2,3,3,3,4),
   (0,3,4,4,4), (1,2,4,4,4),
   (0,1,1,4,4), (0,2,2,3,3),
   (0,0,1,2,2), (1,3,3,4,4),
   (0,0,2,4,4), (1,1,2,3,3),
   (0,0,1,1,3), (2,2,3,4,4),
   (0,0,3,3,4), (1,1,2,2,4)]

private lemma mem_validTuples_of_mono_sum (a b c d e : Fin 5)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hsum : (a.val + b.val + c.val + d.val + e.val) % 5 = 0) :
    (a, b, c, d, e) ∈ validTuples := by
  revert a b c d e
  decide

private def evOfTuple (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : Fin 5 → Fin 5 :=
  mkEv t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

private def tupleBound (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : ℕ :=
  1336098816000000 / ∏ l : Fin 5, guCard (Finset.univ.filter (fun i : Fin 5 => evOfTuple t i = l)).card

private lemma sum_validTuples_bound :
    (validTuples.map tupleBound).sum = 458955653125 := by
  decide

private lemma numPElements_SU5_le :
    OMA.S_arxiv_2007_00967.numPElements 5 SU5 ≤ 458955653125 := by
  unfold OMA.S_arxiv_2007_00967.numPElements
  rw [Nat.card_eq_fintype_card]
  -- Embed `{g : SU5 // ∃ k, orderOf g = 5 ^ k}` into the union of the 26 `GU 5`-orbits
  let S_orb (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : Finset (GU 5) :=
    Finset.univ.filter (fun X : GU 5 => ∃ U : GU 5, U * diagGU (evOfTuple t) * U⁻¹ = X)
  have hcover : ∀ g : {g : SU5 // ∃ k : ℕ, orderOf g = 5 ^ k},
      g.1.1 ∈ validTuples.toFinset.biUnion S_orb := by
    intro ⟨g, hg⟩
    have hg5 := pElement_pow_five g hg
    obtain ⟨ev, hmono, hsum, U, hU⟩ := exists_GU_conj_diag_of_pow_five g hg5
    let t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 := (ev 0, ev 1, ev 2, ev 3, ev 4)
    have hsum' : ((ev 0).val + (ev 1).val + (ev 2).val + (ev 3).val + (ev 4).val) % 5 = 0 := by
      simpa [Fin.sum_univ_five, add_assoc] using hsum
    have ht : t ∈ validTuples :=
      mem_validTuples_of_mono_sum (ev 0) (ev 1) (ev 2) (ev 3) (ev 4)
        (hmono (by decide)) (hmono (by decide)) (hmono (by decide)) (hmono (by decide)) hsum'
    have hev_eq : evOfTuple t = ev := by
      funext i; fin_cases i <;> rfl
    rw [Finset.mem_biUnion]
    refine ⟨t, List.mem_toFinset.mpr ht, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, U, hev_eq.symm ▸ hU⟩
  have hcard1 : Fintype.card {g : SU5 // ∃ k : ℕ, orderOf g = 5 ^ k} ≤
      (validTuples.toFinset.biUnion S_orb).card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun g => g.1.1) (fun g _ => hcover g) ?_
    intro g1 _ g2 _ hEq
    exact Subtype.ext (Subtype.ext hEq)
  have hcard2 : (validTuples.toFinset.biUnion S_orb).card ≤
      ∑ t ∈ validTuples.toFinset, (S_orb t).card := Finset.card_biUnion_le
  have hcard3 : ∑ t ∈ validTuples.toFinset, (S_orb t).card ≤
      ∑ t ∈ validTuples.toFinset, tupleBound t := by
    apply Finset.sum_le_sum
    intro t _
    have h := card_conjClass_diagGU_le (evOfTuple t)
    simpa [S_orb, tupleBound, Fintype.card_subtype] using h
  have hnodup : validTuples.Nodup := by decide
  have hcard4 : ∑ t ∈ validTuples.toFinset, tupleBound t = (validTuples.map tupleBound).sum := by
    rw [List.sum_toFinset _ hnodup]
  have hsum := sum_validTuples_bound
  omega

/- ## Section 5: Final refutation of `OMA.S_arxiv_2007_00967.main` -/

theorem disproof_aux : ¬ (type_of% @OMA.S_arxiv_2007_00967.main) := by
  intro hmain
  have h := hmain 5 (by norm_num) SU5
  rw [sylowOrder_SU5] at h
  have hnum_le : (OMA.S_arxiv_2007_00967.numPElements 5 SU5 : ℝ) ≤ 458955653125 := by
    exact_mod_cast numPElements_SU5_le
  have hn5_ge : (21377581056 : ℝ) ≤ (Nat.card (Sylow 5 SU5) : ℝ) := by
    exact_mod_cast card_Sylow_SU5_ge
  have hexp : (1 : ℝ) - 1 / ((5 : ℕ) : ℝ) = (4 : ℝ) / 5 := by norm_num
  rw [hexp] at h
  have hbase_le : (21377581056 : ℝ) ^ ((4 : ℝ) / 5) ≤
      (Nat.card (Sylow 5 SU5) : ℝ) ^ ((4 : ℝ) / 5) :=
    Real.rpow_le_rpow (by norm_num) hn5_ge (by norm_num)
  have hdiv_le : (OMA.S_arxiv_2007_00967.numPElements 5 SU5 : ℝ) / (3125 : ℝ) ≤
      (458955653125 : ℝ) / (3125 : ℝ) := by
    linarith
  have hineq : (21377581056 : ℝ) ^ ((4 : ℝ) / 5) ≤ (458955653125 : ℝ) / (3125 : ℝ) :=
    hbase_le.trans (h.trans hdiv_le)
  have hpow5 : ((21377581056 : ℝ) ^ ((4 : ℝ) / 5)) ^ (5 : ℕ) ≤
      ((458955653125 : ℝ) / (3125 : ℝ)) ^ (5 : ℕ) :=
    pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hineq 5
  have hlhs_simp : ((21377581056 : ℝ) ^ ((4 : ℝ) / 5)) ^ (5 : ℕ) = (21377581056 : ℝ) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hlhs_simp] at hpow5
  norm_num at hpow5

end

end OMA.Disproof_arxiv_2007_00967

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2007_00967.main) :=
  OMA.Disproof_arxiv_2007_00967.disproof_aux
