import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `H4`: invariance of the 2-infinity Selmer corank across an explicit
Velu 2-isogeny (with reduced model `E0`) for every nonzero quadratic twist,
assuming finite 2-torsion of the Tate-Shafarevich group.
-/

open EllipticCurveRank WeierstrassCurve CategoryTheory ContinuousCohomology
open scoped Classical

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2_H1_R1_H1_R1_H4

/- ### Section 1: Pure group-theoretic invariance under 2-isogeny -/

private lemma rank_le_of_two_comp {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (ψ : B →+ A) (hψφ : ∀ x, ψ (φ x) = (2 : ℕ) • x) :
    Module.rank ℤ A ≤ Module.rank ℤ B := by
  rw [Module.rank]
  refine ciSup_le' fun ⟨s, hs⟩ ↦ ?_
  have hli : LinearIndependent ℤ (fun x : s ↦ φ x.1) := by
    have hs' : LinearIndependent ℤ (fun x : s ↦ (x : A)) := hs
    rw [linearIndependent_iff'] at hs' ⊢
    intro t g hsum i hi
    have h2 : ∑ j ∈ t, ((2 : ℤ) * g j) • (j : A) = 0 := by
      have hmap := congrArg ψ hsum
      rw [map_zero, map_sum] at hmap
      rw [← hmap]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm (2 : ℤ), mul_smul, map_zsmul, hψφ, two_nsmul, two_smul]
    have h0 := hs' t (fun j ↦ (2 : ℤ) * g j) h2 i hi
    omega
  exact hli.cardinal_le_rank

private lemma finrank_eq_of_isogeny {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (ψ : B →+ A)
    (hψφ : ∀ x, ψ (φ x) = (2 : ℕ) • x) (hφψ : ∀ y, φ (ψ y) = (2 : ℕ) • y) :
    Module.finrank ℤ A = Module.finrank ℤ B := by
  have hr : Module.rank ℤ A = Module.rank ℤ B :=
    le_antisymm (rank_le_of_two_comp φ ψ hψφ) (rank_le_of_two_comp ψ φ hφψ)
  simp only [Module.finrank, hr]

private def divSubgroup (S : Type*) [AddCommGroup S] : AddSubgroup S where
  carrier := {x : S | ∀ j : ℕ, ∃ y : S, (2 ^ j : ℕ) • y = x}
  zero_mem' j := ⟨0, nsmul_zero _⟩
  add_mem' {a b} ha hb j := by
    obtain ⟨x, hx⟩ := ha j
    obtain ⟨y, hy⟩ := hb j
    exact ⟨x + y, by rw [nsmul_add, hx, hy]⟩
  neg_mem' {a} ha j := by
    obtain ⟨x, hx⟩ := ha j
    exact ⟨-x, by rw [smul_neg, hx]⟩

private lemma divSubgroup_two_surj {S : Type*} [AddCommGroup S]
    (hfin : Finite {x : S // (2 : ℕ) • x = 0}) (x : divSubgroup S) :
    ∃ y : divSubgroup S, (2 : ℕ) • y = x := by
  let A : Set S := {y : S | (2 : ℕ) • y = x.1}
  obtain ⟨y₀, hy₀⟩ := x.2 1
  have hy₀A : y₀ ∈ A := by
    show (2 : ℕ) • y₀ = x.1
    simpa using hy₀
  have hAfin : A.Finite := by
    have hinj : Function.Injective (fun y : A ↦ (⟨y.1 - y₀, by
        rw [nsmul_sub, y.2, hy₀A, sub_self]⟩ : {z : S // (2 : ℕ) • z = 0})) := by
      intro a b hab
      ext
      have hsub : a.1 - y₀ = b.1 - y₀ := congrArg Subtype.val hab
      exact sub_left_inj.mp hsub
    exact Finite.of_injective _ hinj
  let B : ℕ → Set S := fun n ↦ {y ∈ A | ∃ z : S, (2 ^ n : ℕ) • z = y}
  have hBsubA : ∀ n, B n ⊆ A := fun _ _ h ↦ h.1
  have hBfin : ∀ n, (B n).Finite := fun n ↦ hAfin.subset (hBsubA n)
  have hBne : ∀ n, (B n).Nonempty := fun n ↦ by
    obtain ⟨z, hz⟩ := x.2 (n + 1)
    refine ⟨(2 ^ n : ℕ) • z, ?_, z, rfl⟩
    show (2 : ℕ) • ((2 ^ n : ℕ) • z) = x.1
    rw [← mul_nsmul', mul_comm, ← pow_succ]
    exact hz
  have hBanti : Antitone B := by
    intro m n hmn y ⟨hyA, z, hz⟩
    refine ⟨hyA, (2 ^ (n - m) : ℕ) • z, ?_⟩
    rw [← mul_nsmul', ← pow_add, Nat.add_sub_of_le hmn]
    exact hz
  have hrange : (Set.range fun n ↦ (B n).ncard).Nonempty := ⟨(B 0).ncard, 0, rfl⟩
  obtain ⟨m, hm_mem, hm_min⟩ := WellFounded.has_min Nat.lt_wfRel.wf _ hrange
  obtain ⟨N, hN⟩ := hm_mem
  have hBstab : ∀ n, N ≤ n → B n = B N := fun n hNn ↦ by
    have hsub : B n ⊆ B N := hBanti hNn
    have hle : (B N).ncard ≤ (B n).ncard := by
      by_contra hlt
      push Not at hlt
      dsimp only at hN
      rw [hN] at hlt
      exact hm_min ((B n).ncard) ⟨n, rfl⟩ hlt
    exact Set.eq_of_subset_of_ncard_le hsub hle (hBfin N)
  obtain ⟨y, hyN⟩ := hBne N
  refine ⟨⟨y, fun j ↦ ?_⟩, Subtype.ext hyN.1⟩
  have hyM : y ∈ B (max j N) := by rw [hBstab (max j N) (le_max_right j N)]; exact hyN
  exact (hBanti (le_max_left j N) hyM).2

private lemma card_div2_torsion_eq_of_isogeny {S₁ S₂ : Type*}
    [AddCommGroup S₁] [AddCommGroup S₂]
    (Φ : S₁ →+ S₂) (Ψ : S₂ →+ S₁)
    (hΨΦ : ∀ x, Ψ (Φ x) = (2 : ℕ) • x) (hΦΨ : ∀ y, Φ (Ψ y) = (2 : ℕ) • y)
    (hfin₁ : Finite {x : S₁ // (2 : ℕ) • x = 0})
    (hfin₂ : Finite {x : S₂ // (2 : ℕ) • x = 0}) :
    Nat.card {x : S₁ // (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : S₁, (2 ^ j : ℕ) • y = x} =
    Nat.card {x : S₂ // (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : S₂, (2 ^ j : ℕ) • y = x} := by
  let D₁ := divSubgroup S₁
  let D₂ := divSubgroup S₂
  let φ : D₁ →+ D₂ := (Φ.comp D₁.subtype).codRestrict D₂ fun x j ↦ by
    obtain ⟨z, hz⟩ := x.2 j
    exact ⟨Φ z, by rw [← map_nsmul, hz]; rfl⟩
  let ψ : D₂ →+ D₁ := (Ψ.comp D₂.subtype).codRestrict D₁ fun y j ↦ by
    obtain ⟨z, hz⟩ := y.2 j
    exact ⟨Ψ z, by rw [← map_nsmul, hz]; rfl⟩
  have hψφ : ∀ x : D₁, ψ (φ x) = (2 : ℕ) • x := fun x ↦ Subtype.ext (hΨΦ x.1)
  have hφψ : ∀ y : D₂, φ (ψ y) = (2 : ℕ) • y := fun y ↦ Subtype.ext (hΦΨ y.1)
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    obtain ⟨z, hz⟩ := divSubgroup_two_surj hfin₂ y
    exact ⟨ψ z, by rw [hφψ, hz]⟩
  let U₁ : AddSubgroup D₁ := (nsmulAddMonoidHom (2 : ℕ) : D₁ →+ D₁).ker
  let U₂ : AddSubgroup D₂ := (nsmulAddMonoidHom (2 : ℕ) : D₂ →+ D₂).ker
  have hU₁_equiv : {x : S₁ // (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : S₁, (2 ^ j : ℕ) • y = x} ≃ U₁ :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, Subtype.ext x.2.1⟩
      invFun := fun u ↦ ⟨u.1.1, congrArg Subtype.val u.2, u.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hU₂_equiv : {x : S₂ // (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : S₂, (2 ^ j : ℕ) • y = x} ≃ U₂ :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, Subtype.ext x.2.1⟩
      invFun := fun u ↦ ⟨u.1.1, congrArg Subtype.val u.2, u.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr hU₁_equiv, Nat.card_congr hU₂_equiv]
  have _ : Finite U₁ := Finite.of_injective
    (fun u : U₁ ↦ (⟨u.1.1, congrArg Subtype.val u.2⟩ : {x : S₁ // (2 : ℕ) • x = 0}))
    (fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun p : {x : S₁ // (2 : ℕ) • x = 0} ↦ p.1) h)))
  have _ : Finite U₂ := Finite.of_injective
    (fun u : U₂ ↦ (⟨u.1.1, congrArg Subtype.val u.2⟩ : {x : S₂ // (2 : ℕ) • x = 0}))
    (fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun p : {x : S₂ // (2 : ℕ) • x = 0} ↦ p.1) h)))
  let K : AddSubgroup D₁ := φ.ker
  have hK2 : ∀ k : D₁, k ∈ K → (2 : ℕ) • k = 0 := fun k hk ↦ by
    rw [← hψφ k, hk, map_zero]
  let φ₂ : U₁ →+ U₂ := (φ.comp U₁.subtype).codRestrict U₂ fun u ↦ by
    show (2 : ℕ) • φ u.1 = 0
    rw [← map_nsmul]
    have hu : (2 : ℕ) • u.1 = 0 := u.2
    rw [hu, map_zero]
  have hK_equiv_ker : K ≃ φ₂.ker :=
    { toFun := fun k ↦ ⟨⟨k.1, hK2 k.1 k.2⟩, Subtype.ext k.2⟩
      invFun := fun k ↦ ⟨k.1.1, congrArg Subtype.val k.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have _ : Finite K := Finite.of_injective _ hK_equiv_ker.injective
  have hδ_well : ∀ (y : U₂) (x₁ x₂ : D₁), φ x₁ = y.1 → φ x₂ = y.1 →
      (2 : ℕ) • x₁ = (2 : ℕ) • x₂ := fun y x₁ x₂ h₁ h₂ ↦ by
    have hdiff : x₁ - x₂ ∈ K := by
      show φ (x₁ - x₂) = 0
      rw [map_sub, h₁, h₂, sub_self]
    have h0 := hK2 _ hdiff
    rw [nsmul_sub, sub_eq_zero] at h0
    exact h0
  let δ : U₂ →+ K :=
    { toFun := fun y ↦
        ⟨(2 : ℕ) • (hφ_surj y.1).choose, by
          show φ ((2 : ℕ) • (hφ_surj y.1).choose) = 0
          rw [map_nsmul, (hφ_surj y.1).choose_spec]
          exact y.2⟩
      map_zero' := Subtype.ext (by
        have h0 := hδ_well 0 (hφ_surj 0).choose 0 (hφ_surj 0).choose_spec (map_zero φ)
        simpa using h0)
      map_add' := fun y₁ y₂ ↦ Subtype.ext (by
        have hsum : φ ((hφ_surj y₁.1).choose + (hφ_surj y₂.1).choose) = (y₁ + y₂).1 := by
          rw [map_add, (hφ_surj y₁.1).choose_spec, (hφ_surj y₂.1).choose_spec]; rfl
        have heq := hδ_well (y₁ + y₂) _ _ (hφ_surj (y₁ + y₂).1).choose_spec hsum
        simpa [nsmul_add] using heq) }
  have hδ_surj : Function.Surjective δ := fun k ↦ by
    obtain ⟨x, hx⟩ := divSubgroup_two_surj hfin₁ k.1
    have hy2 : (2 : ℕ) • φ x = 0 := by rw [← map_nsmul, hx]; exact k.2
    refine ⟨⟨φ x, hy2⟩, Subtype.ext ?_⟩
    exact (hδ_well ⟨φ x, hy2⟩ _ x (hφ_surj (φ x)).choose_spec rfl).trans hx
  have hrange_eq_ker : φ₂.range = δ.ker := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      show δ (φ₂ u) = 0
      apply Subtype.ext
      have heq := hδ_well (φ₂ u) _ u.1 (hφ_surj (φ u.1)).choose_spec rfl
      exact heq.trans u.2
    · intro hy
      have h2x : (2 : ℕ) • (hφ_surj y.1).choose = 0 := congrArg Subtype.val hy
      exact ⟨⟨(hφ_surj y.1).choose, h2x⟩, Subtype.ext (hφ_surj y.1).choose_spec⟩
  have h1 : Nat.card U₁ = Nat.card φ₂.ker * Nat.card φ₂.range := by
    have hq := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ₂).toEquiv
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ₂.ker
    rw [hq, mul_comm] at hlag
    exact hlag
  have h2 : Nat.card U₂ = Nat.card δ.ker * Nat.card K := by
    have hq := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective δ hδ_surj).toEquiv
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup δ.ker
    rw [hq, mul_comm] at hlag
    exact hlag
  rw [h1, h2, ← Nat.card_congr hK_equiv_ker, hrange_eq_ker, mul_comm]

/- ### Section 2: Short and translated Weierstrass models over a field of char 0 -/

private def shortModel {K : Type*} [Field K] (A B : K) : Affine K :=
  ⟨0, 0, 0, A, B⟩

private def transModel {K : Type*} [Field K] (a b : K) : Affine K :=
  ⟨0, a, 0, b, 0⟩

private lemma transModel_eq_iff {K : Type*} [Field K] {a b x y : K} :
    (transModel a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := by
  rw [Affine.equation_iff]
  simp only [transModel, zero_mul, add_zero]

private lemma transModel_nonsingular_of_eq {K : Type*} [Field K] [CharZero K]
    {a b x y : K} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x) :
    (transModel a b).Nonsingular x y := by
  rw [Affine.nonsingular_iff', transModel_eq_iff]
  refine ⟨heq, ?_⟩
  simp only [transModel, zero_mul, add_zero, zero_sub]
  by_cases hy : y = 0
  · left
    intro hdx
    rw [hy, zero_pow (by decide : 2 ≠ 0)] at heq
    have hx : x * (x ^ 2 + a * x + b) = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp hx with rfl | hq
    · apply hb; linear_combination -hdx
    · have hba : b * (a ^ 2 - 4 * b) = 0 := by
        linear_combination -a ^ 2 * hq + (a * x + a ^ 2 - 2 * b) * (3 * hq + hdx)
      exact hd ((mul_eq_zero.mp hba).resolve_left hb)
  · right
    intro hdy
    exact hy ((mul_eq_zero.mp hdy).resolve_left two_ne_zero)

private lemma shortModel_nonsingular_shift {K : Type*} [Field K]
    {A B e x y : K} (he : e ^ 3 + A * e + B = 0)
    (h : (shortModel A B).Nonsingular x y) :
    (transModel (3 * e) (3 * e ^ 2 + A)).Nonsingular (x - e) y := by
  rw [Affine.nonsingular_iff', Affine.equation_iff] at h ⊢
  simp only [shortModel, transModel, zero_mul, add_zero, zero_sub] at h ⊢
  constructor
  · linear_combination h.1 + he
  · rcases h.2 with h1 | h2
    · left; convert h1 using 1; ring
    · right; exact h2

private lemma transModel_nonsingular_unshift {K : Type*} [Field K]
    {A B e x y : K} (he : e ^ 3 + A * e + B = 0)
    (h : (transModel (3 * e) (3 * e ^ 2 + A)).Nonsingular x y) :
    (shortModel A B).Nonsingular (x + e) y := by
  rw [Affine.nonsingular_iff', Affine.equation_iff] at h ⊢
  simp only [shortModel, transModel, zero_mul, add_zero, zero_sub] at h ⊢
  constructor
  · linear_combination h.1 - he
  · rcases h.2 with h1 | h2
    · left; convert h1 using 1; ring
    · right; exact h2

private def shiftPoint {K : Type*} [Field K] {A B e : K} (he : e ^ 3 + A * e + B = 0) :
    (shortModel A B).Point → (transModel (3 * e) (3 * e ^ 2 + A)).Point
  | .zero => .zero
  | .some x y h => .some (x - e) y (shortModel_nonsingular_shift he h)

private def unshiftPoint {K : Type*} [Field K] {A B e : K} (he : e ^ 3 + A * e + B = 0) :
    (transModel (3 * e) (3 * e ^ 2 + A)).Point → (shortModel A B).Point
  | .zero => .zero
  | .some x y h => .some (x + e) y (transModel_nonsingular_unshift he h)

private lemma shift_slope {K : Type*} [Field K] [DecidableEq K]
    (A B e x₁ x₂ y₁ y₂ : K) :
    (transModel (3 * e) (3 * e ^ 2 + A)).slope (x₁ - e) (x₂ - e) y₁ y₂ =
      (shortModel A B).slope x₁ x₂ y₁ y₂ := by
  simp only [Affine.slope, Affine.negY, shortModel, transModel, zero_mul, sub_zero,
    sub_left_inj]
  split_ifs
  · rfl
  · congr 1; ring
  · congr 1; ring

private lemma shift_add {K : Type*} [Field K] [DecidableEq K]
    {A B e : K} (he : e ^ 3 + A * e + B = 0) (P Q : (shortModel A B).Point) :
    shiftPoint he (P + Q) = shiftPoint he P + shiftPoint he Q := by
  cases P with
  | zero => rfl
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => rfl
    | some x₂ y₂ h₂ =>
      have hex : (x₁ - e = x₂ - e ∧ y₁ = (transModel (3 * e) (3 * e ^ 2 + A)).negY (x₂ - e) y₂) ↔
          (x₁ = x₂ ∧ y₁ = (shortModel A B).negY x₂ y₂) := by
        simp [Affine.negY, shortModel, transModel]
      by_cases hv : x₁ = x₂ ∧ y₁ = (shortModel A B).negY x₂ y₂
      · obtain ⟨hx, hy⟩ := hex.mpr hv
        simp only [Affine.Point.add_of_Y_eq hv.1 hv.2, shiftPoint,
          Affine.Point.add_of_Y_eq hx hy]
        rfl
      · have hv' : ¬ (x₁ - e = x₂ - e ∧
            y₁ = (transModel (3 * e) (3 * e ^ 2 + A)).negY (x₂ - e) y₂) := fun h ↦ hv (hex.mp h)
        simp only [Affine.Point.add_some hv, shiftPoint, Affine.Point.add_some hv',
          Affine.Point.some.injEq]
        constructor
        · simp only [Affine.addX]
          rw [shift_slope]
          simp only [shortModel, transModel]
          ring
        · simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX]
          rw [shift_slope]
          simp only [shortModel, transModel]
          ring

private def shiftEquiv {K : Type*} [Field K] [DecidableEq K]
    {A B e : K} (he : e ^ 3 + A * e + B = 0) :
    (shortModel A B).Point ≃+ (transModel (3 * e) (3 * e ^ 2 + A)).Point where
  toFun := shiftPoint he
  invFun := unshiftPoint he
  left_inv P := by cases P <;> simp [shiftPoint, unshiftPoint]
  right_inv Q := by cases Q <;> simp [shiftPoint, unshiftPoint]
  map_add' := shift_add he

private lemma scaleShort_nonsingular {K : Type*} [Field K]
    {A B C D u x y : K} (hu : u ≠ 0) (hC : C = u ^ 4 * A) (hD : D = u ^ 6 * B)
    (h : (shortModel A B).Nonsingular x y) :
    (shortModel C D).Nonsingular (u ^ 2 * x) (u ^ 3 * y) := by
  rw [Affine.nonsingular_iff', Affine.equation_iff] at h ⊢
  simp only [shortModel, zero_mul, add_zero, zero_sub] at h ⊢
  rw [hC, hD]
  constructor
  · linear_combination u ^ 6 * h.1
  · rcases h.2 with h1 | h2
    · left; convert mul_ne_zero (pow_ne_zero 4 hu) h1 using 1; ring
    · right; convert mul_ne_zero (pow_ne_zero 3 hu) h2 using 1; ring

private def scaleShortPoint {K : Type*} [Field K]
    {A B C D u : K} (hu : u ≠ 0) (hC : C = u ^ 4 * A) (hD : D = u ^ 6 * B) :
    (shortModel A B).Point → (shortModel C D).Point
  | .zero => .zero
  | .some x y h => .some (u ^ 2 * x) (u ^ 3 * y) (scaleShort_nonsingular hu hC hD h)

private lemma scaleShort_slope {K : Type*} [Field K] [DecidableEq K]
    {A B C D u : K} (hu : u ≠ 0) (hC : C = u ^ 4 * A) (x₁ x₂ y₁ y₂ : K) :
    (shortModel C D).slope (u ^ 2 * x₁) (u ^ 2 * x₂) (u ^ 3 * y₁) (u ^ 3 * y₂) =
      u * (shortModel A B).slope x₁ x₂ y₁ y₂ := by
  have hx : (u ^ 2 * x₁ = u ^ 2 * x₂) ↔ (x₁ = x₂) :=
    ⟨mul_left_cancel₀ (pow_ne_zero 2 hu), congrArg (fun x ↦ u ^ 2 * x)⟩
  have hy : (u ^ 3 * y₁ = (shortModel C D).negY (u ^ 2 * x₂) (u ^ 3 * y₂)) ↔
      (y₁ = (shortModel A B).negY x₂ y₂) := by
    simp only [Affine.negY, shortModel, zero_mul, sub_zero, ← mul_neg]
    exact ⟨mul_left_cancel₀ (pow_ne_zero 3 hu), congrArg (fun y ↦ u ^ 3 * y)⟩
  simp only [Affine.slope, hx, hy]
  split_ifs
  · ring
  · simp only [shortModel, Affine.negY, mul_zero, zero_mul, add_zero, sub_zero, hC]
    field_simp [hu]
  · field_simp [hu]

private def scaleShortEquiv {K : Type*} [Field K] [DecidableEq K]
    {A B C D u : K} (hu : u ≠ 0) (hC : C = u ^ 4 * A) (hD : D = u ^ 6 * B) :
    (shortModel A B).Point ≃+ (shortModel C D).Point where
  toFun := scaleShortPoint hu hC hD
  invFun := scaleShortPoint (inv_ne_zero hu) (by rw [hC]; field_simp [hu])
    (by rw [hD]; field_simp [hu])
  left_inv P := by
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [scaleShortPoint, Affine.Point.some.injEq]
      constructor <;> field_simp [hu]
  right_inv Q := by
    cases Q with
    | zero => rfl
    | some x y h =>
      simp only [scaleShortPoint, Affine.Point.some.injEq]
      constructor <;> field_simp [hu]
  map_add' P Q := by
    cases P with
    | zero => rfl
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => rfl
      | some x₂ y₂ h₂ =>
        have hex : (u ^ 2 * x₁ = u ^ 2 * x₂ ∧
            u ^ 3 * y₁ = (shortModel C D).negY (u ^ 2 * x₂) (u ^ 3 * y₂)) ↔
            (x₁ = x₂ ∧ y₁ = (shortModel A B).negY x₂ y₂) := by
          simp only [Affine.negY, shortModel, zero_mul, sub_zero, ← mul_neg]
          exact and_congr
            ⟨mul_left_cancel₀ (pow_ne_zero 2 hu), congrArg (fun x ↦ u ^ 2 * x)⟩
            ⟨mul_left_cancel₀ (pow_ne_zero 3 hu), congrArg (fun y ↦ u ^ 3 * y)⟩
        by_cases hv : x₁ = x₂ ∧ y₁ = (shortModel A B).negY x₂ y₂
        · obtain ⟨hx, hy⟩ := hex.mpr hv
          simp only [Affine.Point.add_of_Y_eq hv.1 hv.2, scaleShortPoint,
            Affine.Point.add_of_Y_eq hx hy]
          rfl
        · have hv' := fun h ↦ hv (hex.mp h)
          simp only [Affine.Point.add_some hv, scaleShortPoint, Affine.Point.add_some hv',
            Affine.Point.some.injEq]
          constructor <;> simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY] <;>
            rw [scaleShort_slope (B := B) (D := D) hu hC] <;>
            simp only [shortModel, zero_mul, add_zero, sub_zero] <;> ring

private lemma scaleTrans_nonsingular {K : Type*} [Field K]
    {a b a' b' u x y : K} (hu : u ≠ 0) (ha : a' = u ^ 2 * a) (hb : b' = u ^ 4 * b)
    (h : (transModel a b).Nonsingular x y) :
    (transModel a' b').Nonsingular (u ^ 2 * x) (u ^ 3 * y) := by
  rw [Affine.nonsingular_iff', Affine.equation_iff] at h ⊢
  simp only [transModel, zero_mul, add_zero, zero_sub] at h ⊢
  rw [ha, hb]
  constructor
  · linear_combination u ^ 6 * h.1
  · rcases h.2 with h1 | h2
    · left; convert mul_ne_zero (pow_ne_zero 4 hu) h1 using 1; ring
    · right; convert mul_ne_zero (pow_ne_zero 3 hu) h2 using 1; ring

private def scaleTransPoint {K : Type*} [Field K]
    {a b a' b' u : K} (hu : u ≠ 0) (ha : a' = u ^ 2 * a) (hb : b' = u ^ 4 * b) :
    (transModel a b).Point → (transModel a' b').Point
  | .zero => .zero
  | .some x y h => .some (u ^ 2 * x) (u ^ 3 * y) (scaleTrans_nonsingular hu ha hb h)

private lemma scaleTrans_slope {K : Type*} [Field K] [DecidableEq K]
    {a b a' b' u : K} (hu : u ≠ 0) (ha : a' = u ^ 2 * a) (hb : b' = u ^ 4 * b)
    (x₁ x₂ y₁ y₂ : K) :
    (transModel a' b').slope (u ^ 2 * x₁) (u ^ 2 * x₂) (u ^ 3 * y₁) (u ^ 3 * y₂) =
      u * (transModel a b).slope x₁ x₂ y₁ y₂ := by
  have hx : (u ^ 2 * x₁ = u ^ 2 * x₂) ↔ (x₁ = x₂) :=
    ⟨mul_left_cancel₀ (pow_ne_zero 2 hu), congrArg (fun x ↦ u ^ 2 * x)⟩
  have hy : (u ^ 3 * y₁ = (transModel a' b').negY (u ^ 2 * x₂) (u ^ 3 * y₂)) ↔
      (y₁ = (transModel a b).negY x₂ y₂) := by
    simp only [Affine.negY, transModel, zero_mul, sub_zero, ← mul_neg]
    exact ⟨mul_left_cancel₀ (pow_ne_zero 3 hu), congrArg (fun y ↦ u ^ 3 * y)⟩
  simp only [Affine.slope, hx, hy]
  split_ifs
  · ring
  · simp only [transModel, Affine.negY, zero_mul, sub_zero, ha, hb]
    field_simp [hu]
  · field_simp [hu]

private def scaleTransEquiv {K : Type*} [Field K] [DecidableEq K]
    {a b a' b' u : K} (hu : u ≠ 0) (ha : a' = u ^ 2 * a) (hb : b' = u ^ 4 * b) :
    (transModel a b).Point ≃+ (transModel a' b').Point where
  toFun := scaleTransPoint hu ha hb
  invFun := scaleTransPoint (inv_ne_zero hu) (by rw [ha]; field_simp [hu])
    (by rw [hb]; field_simp [hu])
  left_inv P := by
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [scaleTransPoint, Affine.Point.some.injEq]
      constructor <;> field_simp [hu]
  right_inv Q := by
    cases Q with
    | zero => rfl
    | some x y h =>
      simp only [scaleTransPoint, Affine.Point.some.injEq]
      constructor <;> field_simp [hu]
  map_add' P Q := by
    cases P with
    | zero => rfl
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => rfl
      | some x₂ y₂ h₂ =>
        have hex : (u ^ 2 * x₁ = u ^ 2 * x₂ ∧
            u ^ 3 * y₁ = (transModel a' b').negY (u ^ 2 * x₂) (u ^ 3 * y₂)) ↔
            (x₁ = x₂ ∧ y₁ = (transModel a b).negY x₂ y₂) := by
          simp only [Affine.negY, transModel, zero_mul, sub_zero, ← mul_neg]
          exact and_congr
            ⟨mul_left_cancel₀ (pow_ne_zero 2 hu), congrArg (fun x ↦ u ^ 2 * x)⟩
            ⟨mul_left_cancel₀ (pow_ne_zero 3 hu), congrArg (fun y ↦ u ^ 3 * y)⟩
        by_cases hv : x₁ = x₂ ∧ y₁ = (transModel a b).negY x₂ y₂
        · obtain ⟨hx, hy⟩ := hex.mpr hv
          simp only [Affine.Point.add_of_Y_eq hv.1 hv.2, scaleTransPoint,
            Affine.Point.add_of_Y_eq hx hy]
          rfl
        · have hv' := fun h ↦ hv (hex.mp h)
          simp only [Affine.Point.add_some hv, scaleTransPoint, Affine.Point.add_some hv',
            Affine.Point.some.injEq]
          constructor <;> simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY] <;>
            rw [scaleTrans_slope hu ha hb] <;>
            simp only [transModel, zero_mul, add_zero, sub_zero, ha] <;> ring

/- ### Section 3: Explicit Velu 2-isogeny on `transModel a b` -/

private lemma velu_eq {K : Type*} [Field K] {a b x y : K} (hx : x ≠ 0)
    (heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x) :
    (y * (1 - b / x ^ 2)) ^ 2 =
      (x + a + b / x) ^ 3 + (-2 * a) * (x + a + b / x) ^ 2 + (a ^ 2 - 4 * b) * (x + a + b / x) := by
  field_simp [hx]
  linear_combination (x ^ 2 - b) ^ 2 * heq

private lemma velu_nonsingular {K : Type*} [Field K] [CharZero K]
    {a b x y : K} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) (hx : x ≠ 0)
    (h : (transModel a b).Nonsingular x y) :
    (transModel (-2 * a) (a ^ 2 - 4 * b)).Nonsingular (x + a + b / x) (y * (1 - b / x ^ 2)) := by
  have heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := transModel_eq_iff.mp h.1
  have hd' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    convert mul_ne_zero (show (16 : K) ≠ 0 by norm_num) hb using 1; ring
  exact transModel_nonsingular_of_eq hd hd' (velu_eq hx heq)

private def veluPoint {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {a b : K} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (transModel a b).Point → (transModel (-2 * a) (a ^ 2 - 4 * b)).Point
  | .zero => .zero
  | .some x y h =>
    if hx : x = 0 then .zero
    else .some (x + a + b / x) (y * (1 - b / x ^ 2)) (velu_nonsingular hb hd hx h)

private lemma velu_neg {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {a b : K} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) (P : (transModel a b).Point) :
    veluPoint hb hd (-P) = -veluPoint hb hd P := by
  cases P with
  | zero => rfl
  | some x y h =>
    change veluPoint hb hd (.some x ((transModel a b).negY x y) _) = _
    simp only [Affine.negY, transModel, zero_mul, sub_zero, veluPoint]
    split_ifs with hx
    · rfl
    · change Affine.Point.some _ _ _ =
        Affine.Point.some _ ((transModel (-2 * a) (a ^ 2 - 4 * b)).negY _ _) _
      simp [Affine.negY, transModel]

private lemma velu_add_kernel {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {a b : K} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (h0 : (transModel a b).Nonsingular 0 0) (Q : (transModel a b).Point) :
    veluPoint hb hd (.some 0 0 h0 + Q) = veluPoint hb hd Q := by
  cases Q with
  | zero =>
    change veluPoint hb hd (.some 0 0 h0 + 0) = 0
    rw [add_zero]
    simp [veluPoint]; rfl
  | some x y h =>
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := by
        have heq := transModel_eq_iff.mp h.1
        exact sq_eq_zero_iff.mp (by linear_combination heq)
      subst hy
      have hv : (0 : K) = 0 ∧ (0 : K) = (transModel a b).negY 0 0 := by
        simp [Affine.negY, transModel]
      simp [Affine.Point.add_of_Y_eq hv.1 hv.2, veluPoint]
    · have hv : ¬ ((0 : K) = x ∧ (0 : K) = (transModel a b).negY x y) :=
        fun h' ↦ hx h'.1.symm
      rw [Affine.Point.add_some hv]
      have heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := transModel_eq_iff.mp h.1
      have hslope : (transModel a b).slope 0 x 0 y = y / x := by
        simp [Affine.slope, Ne.symm hx]
      have hx3 : (transModel a b).addX 0 x ((transModel a b).slope 0 x 0 y) = b / x := by
        rw [Affine.addX, hslope]
        simp only [transModel, zero_mul, add_zero, sub_zero]
        field_simp [hx]
        linear_combination heq
      have hy3 : (transModel a b).addY 0 x 0 ((transModel a b).slope 0 x 0 y) =
          -y * b / x ^ 2 := by
        rw [Affine.addY, Affine.negAddY, Affine.negY, hx3, hslope]
        simp only [transModel, zero_mul, add_zero, sub_zero]
        field_simp [hx]
      have hx3_ne : (transModel a b).addX 0 x ((transModel a b).slope 0 x 0 y) ≠ 0 := by
        rw [hx3]; exact div_ne_zero hb hx
      simp only [veluPoint, dif_neg hx3_ne, dif_neg hx, Affine.Point.some.injEq]
      rw [hx3, hy3]
      constructor
      · field_simp [hb, hx]; ring
      · field_simp [hb, hx]; ring

private lemma velu_line_identity {K : Type*} [Field K]
    {a b x y s c : K} (hx : x ≠ 0) (hc : c ≠ 0)
    (heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x) (hline : y = s * x + c) :
    y * (1 - b / x ^ 2) = (s - b / c) * (x + a + b / x) + (c - a * s + b * s ^ 2 / c) := by
  have hpoly : x ^ 3 + a * x ^ 2 + b * x = (s * x + c) ^ 2 := by
    rw [← heq, hline]
  rw [hline]
  field_simp [hx, hc]
  linear_combination b * hpoly

private lemma velu_sum_X {K : Type*} [Field K]
    {a b x₁ x₂ x₃ s c : K} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0) (hc : c ≠ 0)
    (h1 : x₁ + x₂ + x₃ = s ^ 2 - a)
    (h2 : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = b - 2 * s * c)
    (h3 : x₁ * x₂ * x₃ = c ^ 2) :
    (x₁ + a + b / x₁) + (x₂ + a + b / x₂) + (x₃ + a + b / x₃) = (s - b / c) ^ 2 + 2 * a := by
  field_simp [hx₁, hx₂, hx₃, hc]
  linear_combination c ^ 2 * x₁ * x₂ * x₃ * h1 + b * c ^ 2 * h2 - (b ^ 2 - 2 * b * s * c) * h3

private lemma velu_double_aux {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {a b x y : K} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) (hx : x ≠ 0)
    (h : (transModel a b).Nonsingular x y) :
    veluPoint hb hd (.some x y h + .some x y h) =
      veluPoint hb hd (.some x y h) + veluPoint hb hd (.some x y h) := by
  have heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := transModel_eq_iff.mp h.1
  by_cases hy : y = 0
  · have hv : x = x ∧ y = (transModel a b).negY x y := by
      simp [Affine.negY, transModel, hy]
    rw [Affine.Point.add_of_Y_eq hv.1 hv.2]
    simp only [veluPoint, dif_neg hx]
    have hv' : x + a + b / x = x + a + b / x ∧
        y * (1 - b / x ^ 2) = (transModel (-2 * a) (a ^ 2 - 4 * b)).negY
          (x + a + b / x) (y * (1 - b / x ^ 2)) := by
      simp [Affine.negY, transModel, hy]
    rw [Affine.Point.add_of_Y_eq hv'.1 hv'.2]
    rfl
  · have hv : ¬ (x = x ∧ y = (transModel a b).negY x y) := by
      simp only [Affine.negY, transModel, zero_mul, sub_zero, true_and]
      intro hyn
      apply hy
      have h2 : (2 : K) * y = 0 := by linear_combination hyn
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [Affine.Point.add_some hv]
    set s := (transModel a b).slope x x y y
    have hs : s = (3 * x ^ 2 + 2 * a * x + b) / (2 * y) := by
      have hyn : y ≠ (transModel a b).negY x y := fun h' ↦ hv ⟨rfl, h'⟩
      dsimp only [s]
      rw [Affine.slope, if_pos rfl, if_neg hyn]
      simp only [Affine.negY, transModel, zero_mul, sub_zero]
      congr 1; ring
    set c := y - s * x
    have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
    have hc_eq : 2 * y * c = -(x ^ 3 - b * x) := by
      dsimp only [c]; rw [hs]
      field_simp [h2y]
      linear_combination 2 * heq
    have hx3_def : (transModel a b).addX x x s = s ^ 2 - a - 2 * x := by
      simp only [Affine.addX, transModel, zero_mul, add_zero]; ring
    have hvieta3 : x * x * (s ^ 2 - a - 2 * x) = c ^ 2 := by
      dsimp only [c]; rw [hs]
      field_simp [h2y]
      linear_combination (-4 * y ^ 2) * heq
    by_cases hY : 1 - b / x ^ 2 = 0
    · have hbx : x ^ 2 = b := by
        field_simp [hx] at hY
        linear_combination hY
      have hc0 : c = 0 := by
        have h2yc : 2 * y * c = 0 := by rw [hc_eq]; linear_combination -x * hbx
        exact (mul_eq_zero.mp h2yc).resolve_left h2y
      have hx30 : (transModel a b).addX x x ((transModel a b).slope x x y y) = 0 := by
        change (transModel a b).addX x x s = 0
        rw [hx3_def]
        have hsq : x * x * (s ^ 2 - a - 2 * x) = 0 := by rw [hvieta3, hc0]; ring
        exact (mul_eq_zero.mp hsq).resolve_left (mul_ne_zero hx hx)
      simp only [veluPoint, dif_pos hx30, dif_neg hx]
      have hv' : x + a + b / x = x + a + b / x ∧
          y * (1 - b / x ^ 2) = (transModel (-2 * a) (a ^ 2 - 4 * b)).negY
            (x + a + b / x) (y * (1 - b / x ^ 2)) := by
        simp [Affine.negY, transModel, hY]
      rw [Affine.Point.add_of_Y_eq hv'.1 hv'.2]
      rfl
    · have hbx : x ^ 2 ≠ b := fun h' ↦ hY (by rw [← h', div_self (pow_ne_zero 2 hx), sub_self])
      have hc_ne : c ≠ 0 := by
        intro hc0
        have : -(x ^ 3 - b * x) = 0 := by rw [← hc_eq, hc0, mul_zero]
        have : x * (x ^ 2 - b) = 0 := by linear_combination -this
        exact hbx (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hx))
      have hx3_ne : (transModel a b).addX x x s ≠ 0 := by
        rw [hx3_def]
        intro h0
        have : c ^ 2 = 0 := by rw [← hvieta3, h0, mul_zero]
        exact hc_ne (sq_eq_zero_iff.mp this)
      have hx3_ne' : (transModel a b).addX x x ((transModel a b).slope x x y y) ≠ 0 := hx3_ne
      have hY_ne : y * (1 - b / x ^ 2) ≠ 0 := mul_ne_zero hy hY
      have hv' : ¬ (x + a + b / x = x + a + b / x ∧
          y * (1 - b / x ^ 2) = (transModel (-2 * a) (a ^ 2 - 4 * b)).negY
            (x + a + b / x) (y * (1 - b / x ^ 2))) := by
        simp only [Affine.negY, transModel, zero_mul, sub_zero, true_and]
        intro hyn
        apply hY_ne
        have h2 : (2 : K) * (y * (1 - b / x ^ 2)) = 0 := by linear_combination hyn
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      simp only [veluPoint, dif_neg hx3_ne', dif_neg hx]
      rw [Affine.Point.add_some hv', Affine.Point.some.injEq]
      set x₃ := (transModel a b).addX x x s
      set y₃ := (transModel a b).addY x x y s
      have hX_slope : (transModel (-2 * a) (a ^ 2 - 4 * b)).slope
          (x + a + b / x) (x + a + b / x) (y * (1 - b / x ^ 2)) (y * (1 - b / x ^ 2)) =
          s - b / c := by
        have hyn : y * (1 - b / x ^ 2) ≠ (transModel (-2 * a) (a ^ 2 - 4 * b)).negY
            (x + a + b / x) (y * (1 - b / x ^ 2)) := fun h' ↦ hv' ⟨rfl, h'⟩
        rw [Affine.slope, if_pos rfl, if_neg hyn]
        simp only [Affine.negY, transModel, zero_mul, sub_zero]
        have hnum : y * (1 - b / x ^ 2) - -(y * (1 - b / x ^ 2)) = 2 * y * (1 - b / x ^ 2) := by
          ring
        rw [hnum]
        have hden : 2 * y * (1 - b / x ^ 2) ≠ 0 := mul_ne_zero h2y hY
        rw [div_eq_iff hden]
        have hc2 : c = -(x * (x ^ 2 - b)) / (2 * y) := by
          rw [eq_div_iff h2y]; linear_combination hc_eq
        have hxb_ne : x ^ 2 - b ≠ 0 := sub_ne_zero.mpr hbx
        rw [hs, hc2]
        field_simp [hx, h2y, hxb_ne]
        linear_combination -4 * b * heq
      have hvieta2 : x * x + x * x₃ + x₃ * x = b - 2 * s * c := by
        rw [hx3_def]; dsimp only [c]; rw [hs]
        field_simp [h2y]
        ring
      have hsumX := velu_sum_X (a := a) (b := b) (s := s) hx hx hx3_ne hc_ne
        (by rw [hx3_def]; ring)
        hvieta2 (by rw [hx3_def]; exact hvieta3)
      have hline1 := velu_line_identity (a := a) (b := b) (s := s) hx hc_ne heq
        (by dsimp only [c]; ring)
      have heq3 : y₃ ^ 2 = x₃ ^ 3 + a * x₃ ^ 2 + b * x₃ :=
        transModel_eq_iff.mp ((transModel a b).nonsingular_add h h hv).1
      have hline3 : (-y₃) * (1 - b / x₃ ^ 2) =
          (s - b / c) * (x₃ + a + b / x₃) + (c - a * s + b * s ^ 2 / c) := by
        refine velu_line_identity hx3_ne hc_ne (by simpa using heq3) ?_
        dsimp only [y₃, Affine.addY, Affine.negAddY, Affine.negY, x₃, transModel, c]
        ring
      constructor
      · rw [hX_slope]
        simp only [Affine.addX, transModel, zero_mul, add_zero]
        linear_combination hsumX
      · have hX3 : (transModel (-2 * a) (a ^ 2 - 4 * b)).addX (x + a + b / x) (x + a + b / x)
            (s - b / c) = x₃ + a + b / x₃ := by
          simp only [Affine.addX, transModel, zero_mul, add_zero]
          linear_combination -hsumX
        rw [hX_slope]
        simp only [Affine.addY, Affine.negAddY, Affine.negY]
        rw [hX3]
        simp only [transModel, zero_mul, sub_zero]
        linear_combination -hline3 + hline1

private lemma velu_add {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {a b : K} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (P Q : (transModel a b).Point) :
    veluPoint hb hd (P + Q) = veluPoint hb hd P + veluPoint hb hd Q := by
  have h0 : (transModel a b).Nonsingular 0 0 :=
    transModel_nonsingular_of_eq hb hd (by ring)
  cases P with
  | zero =>
    change veluPoint hb hd (0 + Q) = 0 + veluPoint hb hd Q
    rw [zero_add, zero_add]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change veluPoint hb hd (.some x₁ y₁ h₁ + 0) = veluPoint hb hd (.some x₁ y₁ h₁) + 0
      rw [add_zero, add_zero]
    | some x₂ y₂ h₂ =>
      by_cases hx₁ : x₁ = 0
      · subst hx₁
        have hy₁ : y₁ = 0 := sq_eq_zero_iff.mp (by linear_combination transModel_eq_iff.mp h₁.1)
        subst hy₁
        have hk : veluPoint hb hd (.some 0 0 h₁) = 0 := by simp [veluPoint]; rfl
        rw [hk, zero_add]
        exact velu_add_kernel hb hd h₁ (.some x₂ y₂ h₂)
      by_cases hx₂ : x₂ = 0
      · subst hx₂
        have hy₂ : y₂ = 0 := sq_eq_zero_iff.mp (by linear_combination transModel_eq_iff.mp h₂.1)
        subst hy₂
        have hk : veluPoint hb hd (.some 0 0 h₂) = 0 := by simp [veluPoint]; rfl
        rw [hk, add_zero, add_comm]
        exact velu_add_kernel hb hd h₂ (.some x₁ y₁ h₁)
      by_cases hxeq : x₁ = x₂
      · subst hxeq
        have heq1 := transModel_eq_iff.mp h₁.1
        have heq2 := transModel_eq_iff.mp h₂.1
        have hy : y₁ = y₂ ∨ y₁ = -y₂ := sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm)
        rcases hy with rfl | rfl
        · exact velu_double_aux hb hd hx₁ h₁
        · have hv : x₁ = x₁ ∧ -y₂ = (transModel a b).negY x₁ y₂ := by
            simp [Affine.negY, transModel]
          rw [Affine.Point.add_of_Y_eq hv.1 hv.2]
          simp only [veluPoint, dif_neg hx₁]
          have hv' : x₁ + a + b / x₁ = x₁ + a + b / x₁ ∧
              -y₂ * (1 - b / x₁ ^ 2) = (transModel (-2 * a) (a ^ 2 - 4 * b)).negY
                (x₁ + a + b / x₁) (y₂ * (1 - b / x₁ ^ 2)) := by
            simp [Affine.negY, transModel]
          rw [Affine.Point.add_of_Y_eq hv'.1 hv'.2]
          rfl
      · have hv : ¬ (x₁ = x₂ ∧ y₁ = (transModel a b).negY x₂ y₂) := fun h ↦ hxeq h.1
        have heq1 : y₁ ^ 2 = x₁ ^ 3 + a * x₁ ^ 2 + b * x₁ := transModel_eq_iff.mp h₁.1
        have heq2 : y₂ ^ 2 = x₂ ^ 3 + a * x₂ ^ 2 + b * x₂ := transModel_eq_iff.mp h₂.1
        by_cases hprod : x₁ * x₂ = b
        · have hT : Affine.Point.some 0 0 h0 + Affine.Point.some x₁ y₁ h₁ =
              .some (b / x₁) (-y₁ * b / x₁ ^ 2)
                (transModel_nonsingular_of_eq hb hd
                  (by rw [div_pow, mul_pow, neg_sq, heq1]; field_simp [hx₁]; ring)) := by
            have hv0 : ¬ ((0 : K) = x₁ ∧ (0 : K) = (transModel a b).negY x₁ y₁) :=
              fun h ↦ hx₁ h.1.symm
            rw [Affine.Point.add_some hv0, Affine.Point.some.injEq]
            have hsl : (transModel a b).slope 0 x₁ 0 y₁ = y₁ / x₁ := by
              simp [Affine.slope, Ne.symm hx₁]
            have hax : (transModel a b).addX 0 x₁ (y₁ / x₁) = b / x₁ := by
              simp only [Affine.addX, transModel, zero_mul, add_zero, sub_zero]
              field_simp [hx₁]; linear_combination heq1
            refine ⟨by rw [hsl, hax], ?_⟩
            rw [Affine.addY, Affine.negAddY, Affine.negY, hsl, hax]
            simp only [transModel, zero_mul, add_zero, sub_zero]
            field_simp [hx₁]
          have hx2eq : x₂ = b / x₁ := (eq_div_iff hx₁).mpr (by linear_combination hprod)
          have hy2sq : y₂ ^ 2 = (-y₁ * b / x₁ ^ 2) ^ 2 := by
            rw [heq2, hx2eq]
            simp only [div_pow, mul_pow, neg_sq]
            rw [heq1]
            field_simp [hx₁]; ring
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2sq with hy2 | hy2
          · have hQ : Affine.Point.some x₂ y₂ h₂ =
                Affine.Point.some 0 0 h0 + Affine.Point.some x₁ y₁ h₁ := by
              rw [hT, Affine.Point.some.injEq]; exact ⟨hx2eq, hy2⟩
            rw [hQ, add_left_comm, velu_add_kernel hb hd h0, velu_add_kernel hb hd h0]
            exact velu_double_aux hb hd hx₁ h₁
          · have hQ : Affine.Point.some x₂ y₂ h₂ =
                -(Affine.Point.some 0 0 h0 + Affine.Point.some x₁ y₁ h₁) := by
              rw [hT]
              change Affine.Point.some x₂ y₂ h₂ =
                Affine.Point.some (b / x₁) ((transModel a b).negY (b / x₁) (-y₁ * b / x₁ ^ 2)) _
              rw [Affine.Point.some.injEq]
              refine ⟨hx2eq, ?_⟩
              simp [Affine.negY, transModel, hy2]
            have hT2 : Affine.Point.some 0 0 h0 + Affine.Point.some 0 0 h0 = 0 := by
              have hv00 : (0 : K) = 0 ∧ (0 : K) = (transModel a b).negY 0 0 := by
                simp [Affine.negY, transModel]
              exact Affine.Point.add_of_Y_eq hv00.1 hv00.2
            have hTneg : -(Affine.Point.some 0 0 h0) = Affine.Point.some 0 0 h0 := by
              apply neg_eq_iff_add_eq_zero.mpr; exact hT2
            rw [hQ, neg_add, hTneg, add_comm (Affine.Point.some 0 0 h0), ← add_assoc,
              add_neg_cancel, zero_add, add_comm (-Affine.Point.some x₁ y₁ h₁),
              velu_add_kernel hb hd h0, velu_neg, add_neg_cancel]
            simp [veluPoint]; rfl
        · have hXne : x₁ + a + b / x₁ ≠ x₂ + a + b / x₂ := by
            intro hX
            apply hprod
            have h1 : (x₁ - x₂) * (x₁ * x₂ - b) = 0 := by
              field_simp [hx₁, hx₂] at hX
              linear_combination hX
            exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hxeq))
          rw [Affine.Point.add_some hv]
          set s := (transModel a b).slope x₁ x₂ y₁ y₂
          have hs : s = (y₁ - y₂) / (x₁ - x₂) := by
            simp [s, hxeq]
          set c := y₁ - s * x₁
          have hline1 : y₁ = s * x₁ + c := by dsimp only [c]; ring
          have hline2 : y₂ = s * x₂ + c := by
            dsimp only [c]; rw [hs]
            have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hxeq
            field_simp [hdx]; ring
          set x₃ := (transModel a b).addX x₁ x₂ s
          set y₃ := (transModel a b).addY x₁ x₂ y₁ s
          have hsum_x : x₁ + x₂ + x₃ = s ^ 2 - a := by
            dsimp only [x₃, Affine.addX, transModel]; ring
          have hdiff_eq : (x₁ - x₂) * (x₁ * x₂ + x₂ * x₃ + x₃ * x₁ - (b - 2 * s * c)) = 0 := by
            have hp1 : x₁ ^ 3 + (a - s ^ 2) * x₁ ^ 2 + (b - 2 * s * c) * x₁ - c ^ 2 = 0 := by
              linear_combination -heq1 + (y₁ + s * x₁ + c) * hline1
            have hp2 : x₂ ^ 3 + (a - s ^ 2) * x₂ ^ 2 + (b - 2 * s * c) * x₂ - c ^ 2 = 0 := by
              linear_combination -heq2 + (y₂ + s * x₂ + c) * hline2
            linear_combination -(hp1 - hp2) + (x₁ ^ 2 - x₂ ^ 2) * hsum_x
          have hvieta2 : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = b - 2 * s * c :=
            sub_eq_zero.mp ((mul_eq_zero.mp hdiff_eq).resolve_left (sub_ne_zero.mpr hxeq))
          have hvieta3 : x₁ * x₂ * x₃ = c ^ 2 := by
            have hp1 : x₁ ^ 3 + (a - s ^ 2) * x₁ ^ 2 + (b - 2 * s * c) * x₁ - c ^ 2 = 0 := by
              linear_combination -heq1 + (y₁ + s * x₁ + c) * hline1
            linear_combination hp1 - x₁ ^ 2 * hsum_x + x₁ * hvieta2
          have hc_ne : c ≠ 0 := by
            intro hc0
            have h1' : y₁ = s * x₁ := by linear_combination hline1 + hc0
            have h2' : y₂ = s * x₂ := by linear_combination hline2 + hc0
            have hq1 : x₁ ^ 2 + (a - s ^ 2) * x₁ + b = 0 := by
              have : x₁ * (x₁ ^ 2 + (a - s ^ 2) * x₁ + b) = 0 := by
                linear_combination -heq1 + (y₁ + s * x₁) * h1'
              exact (mul_eq_zero.mp this).resolve_left hx₁
            have hq2 : x₂ ^ 2 + (a - s ^ 2) * x₂ + b = 0 := by
              have : x₂ * (x₂ ^ 2 + (a - s ^ 2) * x₂ + b) = 0 := by
                linear_combination -heq2 + (y₂ + s * x₂) * h2'
              exact (mul_eq_zero.mp this).resolve_left hx₂
            have hprod0 : (x₁ - x₂) * (x₁ * x₂ - b) = 0 := by
              linear_combination x₂ * hq1 - x₁ * hq2
            exact hprod (sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left (sub_ne_zero.mpr hxeq)))
          have hx3_ne : x₃ ≠ 0 := by
            intro hx30
            have : c ^ 2 = 0 := by rw [← hvieta3, hx30, mul_zero]
            exact hc_ne (sq_eq_zero_iff.mp this)
          have hx3_ne' : (transModel a b).addX x₁ x₂ ((transModel a b).slope x₁ x₂ y₁ y₂) ≠ 0 :=
            hx3_ne
          have hv' : ¬ (x₁ + a + b / x₁ = x₂ + a + b / x₂ ∧
              y₁ * (1 - b / x₁ ^ 2) = (transModel (-2 * a) (a ^ 2 - 4 * b)).negY
                (x₂ + a + b / x₂) (y₂ * (1 - b / x₂ ^ 2))) := fun h ↦ hXne h.1
          simp only [veluPoint, dif_neg hx3_ne', dif_neg hx₁, dif_neg hx₂]
          rw [Affine.Point.add_some hv', Affine.Point.some.injEq]
          have hL1 := velu_line_identity hx₁ hc_ne heq1 hline1
          have hL2 := velu_line_identity hx₂ hc_ne heq2 hline2
          have heq3 : y₃ ^ 2 = x₃ ^ 3 + a * x₃ ^ 2 + b * x₃ :=
            transModel_eq_iff.mp ((transModel a b).nonsingular_add h₁ h₂ hv).1
          have hL3 : (-y₃) * (1 - b / x₃ ^ 2) =
              (s - b / c) * (x₃ + a + b / x₃) + (c - a * s + b * s ^ 2 / c) := by
            refine velu_line_identity hx3_ne hc_ne (by simpa using heq3) ?_
            dsimp only [y₃, Affine.addY, Affine.negAddY, Affine.negY, x₃, transModel, c]
            ring
          have hX_slope : (transModel (-2 * a) (a ^ 2 - 4 * b)).slope
              (x₁ + a + b / x₁) (x₂ + a + b / x₂) (y₁ * (1 - b / x₁ ^ 2)) (y₂ * (1 - b / x₂ ^ 2)) =
              s - b / c := by
            simp only [Affine.slope, if_neg hXne]
            rw [div_eq_iff (sub_ne_zero.mpr hXne)]
            linear_combination hL1 - hL2
          have hsumX := velu_sum_X hx₁ hx₂ hx3_ne hc_ne hsum_x hvieta2 hvieta3
          constructor
          · change x₃ + a + b / x₃ = _
            rw [hX_slope]
            simp only [Affine.addX, transModel, zero_mul, add_zero]
            linear_combination hsumX
          · change y₃ * (1 - b / x₃ ^ 2) = _
            have hX3 : (transModel (-2 * a) (a ^ 2 - 4 * b)).addX
                (x₁ + a + b / x₁) (x₂ + a + b / x₂) (s - b / c) = x₃ + a + b / x₃ := by
              simp only [Affine.addX, transModel, zero_mul, add_zero]
              linear_combination -hsumX
            rw [hX_slope]
            simp only [Affine.addY, Affine.negAddY, Affine.negY]
            rw [hX3]
            simp only [transModel, zero_mul, sub_zero]
            linear_combination -hL3 + hL1

private def veluHom {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {a b : K} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (transModel a b).Point →+ (transModel (-2 * a) (a ^ 2 - 4 * b)).Point where
  toFun := veluPoint hb hd
  map_zero' := rfl
  map_add' := velu_add hb hd

private lemma velu_comp_velu {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {a b : K} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (P : (transModel a b).Point) :
    let hd' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
      convert mul_ne_zero (show (16 : K) ≠ 0 by norm_num) hb using 1; ring
    veluPoint hd hd' (veluPoint hb hd P) =
      scaleTransPoint (u := (2 : K)) two_ne_zero (by ring) (by ring) ((2 : ℕ) • P) := by
  intro hd'
  rw [two_nsmul]
  cases P with
  | zero => rfl
  | some x y h =>
    have heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := transModel_eq_iff.mp h.1
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := sq_eq_zero_iff.mp (by linear_combination heq)
      subst hy
      have hv : (0 : K) = 0 ∧ (0 : K) = (transModel a b).negY 0 0 := by
        simp [Affine.negY, transModel]
      simp [Affine.Point.add_of_Y_eq hv.1 hv.2, veluPoint, scaleTransPoint]
    · by_cases hy : y = 0
      · have hX0 : x + a + b / x = 0 := by
          have hx0 : x * (x ^ 2 + a * x + b) = 0 := by linear_combination -heq + y * hy
          have hq : x ^ 2 + a * x + b = 0 := (mul_eq_zero.mp hx0).resolve_left hx
          field_simp [hx]
          linear_combination hq
        have hv : x = x ∧ y = (transModel a b).negY x y := by
          simp [Affine.negY, transModel, hy]
        rw [Affine.Point.add_of_Y_eq hv.1 hv.2]
        simp [veluPoint, dif_neg hx, dif_pos hX0, scaleTransPoint]
      · have hX_eq : x + a + b / x = y ^ 2 / x ^ 2 := by
          field_simp [hx]; linear_combination -heq
        have hX_ne : x + a + b / x ≠ 0 := by
          rw [hX_eq]; exact div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
        have hv : ¬ (x = x ∧ y = (transModel a b).negY x y) := by
          simp only [Affine.negY, transModel, zero_mul, sub_zero, true_and]
          intro hyn
          apply hy
          have h2 : (2 : K) * y = 0 := by linear_combination hyn
          exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
        rw [Affine.Point.add_some hv]
        have hs : (transModel a b).slope x x y y = (3 * x ^ 2 + 2 * a * x + b) / (2 * y) := by
          have hyn : y ≠ (transModel a b).negY x y := fun h' ↦ hv ⟨rfl, h'⟩
          rw [Affine.slope, if_pos rfl, if_neg hyn]
          simp only [Affine.negY, transModel, zero_mul, sub_zero]
          congr 1; ring
        simp only [veluPoint, dif_neg hx, dif_neg hX_ne, scaleTransPoint, Affine.Point.some.injEq]
        constructor
        · rw [hX_eq, hs]
          simp only [Affine.addX, transModel, zero_mul, add_zero]
          field_simp [hx, hy]
          linear_combination (3 * a * x ^ 2 + b * x + 9 * x ^ 3 + y ^ 2) * heq
        · rw [hX_eq, hs]
          simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, transModel,
            zero_mul, add_zero, sub_zero]
          field_simp [hx, hy]
          linear_combination (-8 * a ^ 2 * x ^ 3 - 5 * a * b * x ^ 2 - 27 * a * x ^ 4 -
            b ^ 2 * x - 4 * b * x ^ 3 - b * y ^ 2 - 27 * x ^ 5 + 9 * x ^ 2 * y ^ 2) * heq

private def veluDualHom {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {a b : K} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (transModel (-2 * a) (a ^ 2 - 4 * b)).Point →+ (transModel a b).Point :=
  let hd' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    convert mul_ne_zero (show (16 : K) ≠ 0 by norm_num) hb using 1; ring
  ((scaleTransEquiv (u := (2 : K)) two_ne_zero (by ring) (by ring)).symm.toAddMonoidHom).comp
    (veluHom hd hd')

private lemma veluDual_comp_velu {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {a b : K} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) (P : (transModel a b).Point) :
    veluDualHom hb hd (veluHom hb hd P) = (2 : ℕ) • P := by
  let hd' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    convert mul_ne_zero (show (16 : K) ≠ 0 by norm_num) hb using 1; ring
  change (scaleTransEquiv (u := (2 : K)) two_ne_zero (by ring) (by ring)).symm
    (veluPoint hd hd' (veluPoint hb hd P)) = (2 : ℕ) • P
  rw [velu_comp_velu hb hd P]
  exact (scaleTransEquiv (u := (2 : K)) two_ne_zero (by ring) (by ring)).left_inv ((2 : ℕ) • P)

private lemma velu_comp_veluDual {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {a b : K} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (Q : (transModel (-2 * a) (a ^ 2 - 4 * b)).Point) :
    veluHom hb hd (veluDualHom hb hd Q) = (2 : ℕ) • Q := by
  let hd' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    convert mul_ne_zero (show (16 : K) ≠ 0 by norm_num) hb using 1; ring
  have hcomm : ∀ R : (transModel (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b))).Point,
      veluPoint hb hd ((scaleTransEquiv (u := (2 : K)) two_ne_zero (by ring) (by ring)).symm R) =
      (scaleTransEquiv (u := (2 : K)) two_ne_zero (by ring) (by ring)).symm
        (veluPoint hd' (by convert mul_ne_zero (show (16 : K) ≠ 0 by norm_num) hd using 1; ring) R) := by
    intro R
    cases R with
    | zero => rfl
    | some x y h =>
      have h2K : (2 : K) ≠ 0 := two_ne_zero
      have h2inv : ((2 : K)⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero h2K)
      have ha1 : a = (2 : K)⁻¹ ^ 2 * (-2 * (-2 * a)) := by
        rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 2 h2K)]; ring
      have hb1 : b = (2 : K)⁻¹ ^ 4 * ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) := by
        rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 4 h2K)]; ring
      have ha2 : -2 * a = (2 : K)⁻¹ ^ 2 * (-2 * (-2 * (-2 * a))) := by
        rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 2 h2K)]; ring
      have hb2 : a ^ 2 - 4 * b =
          (2 : K)⁻¹ ^ 4 * ((-2 * (-2 * a)) ^ 2 - 4 * ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b))) := by
        rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 4 h2K)]; ring
      have hd'' : (-2 * (-2 * a)) ^ 2 - 4 * ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) ≠ 0 := by
        convert mul_ne_zero (show (16 : K) ≠ 0 by norm_num) hd using 1; ring
      change veluPoint hb hd (scaleTransPoint (inv_ne_zero h2K) ha1 hb1 (.some x y h)) =
        scaleTransPoint (inv_ne_zero h2K) ha2 hb2 (veluPoint hd' hd'' (.some x y h))
      by_cases hx : x = 0
      · subst hx; simp [scaleTransPoint, veluPoint]
      · have hx' : (2 : K)⁻¹ ^ 2 * x ≠ 0 := mul_ne_zero h2inv hx
        simp only [scaleTransPoint, veluPoint, dif_neg hx, dif_neg hx', Affine.Point.some.injEq]
        constructor <;> field_simp [hx, h2K] <;> ring
  change veluPoint hb hd ((scaleTransEquiv (u := (2 : K)) two_ne_zero (by ring) (by ring)).symm
    (veluPoint hd hd' Q)) = (2 : ℕ) • Q
  rw [hcomm, velu_comp_velu hd hd' Q]
  exact (scaleTransEquiv (u := (2 : K)) two_ne_zero (by ring) (by ring)).left_inv ((2 : ℕ) • Q)

/- ### Section 4: Assembling the explicit 2-isogeny and Galois equivariance -/

private def pointCastEquiv {K : Type*} [Field K] [DecidableEq K]
    {W₁ W₂ : Affine K} (hW : W₁ = W₂) : W₁.Point ≃+ W₂.Point :=
  hW ▸ AddEquiv.refl W₁.Point

private lemma pointCastEquiv_apply {K : Type*} [Field K] [DecidableEq K]
    {W₁ W₂ : Affine K} (hW : W₁ = W₂) (P : W₁.Point) :
    pointCastEquiv hW P = hW ▸ P := by
  cases hW; rfl

private lemma pointCastEquiv_symm_apply {K : Type*} [Field K] [DecidableEq K]
    {W₁ W₂ : Affine K} (hW : W₁ = W₂) (Q : W₂.Point) :
    (pointCastEquiv hW).symm Q = hW.symm ▸ Q := by
  cases hW; rfl

private lemma velu_hd_t {K : Type*} [Field K] {A e : K} (hd : 3 * e ^ 2 + 4 * A ≠ 0) :
    (3 * e) ^ 2 - 4 * (3 * e ^ 2 + A) ≠ 0 := by
  convert neg_ne_zero.mpr hd using 1; ring

private lemma velu_he₀ {K : Type*} [Field K] (A e : K) :
    (-2 * e) ^ 3 + (-15 * e ^ 2 - 4 * A) * (-2 * e) + (-22 * e ^ 3 - 8 * A * e) = 0 := by
  ring

private lemma velu_ht_eq {K : Type*} [Field K] (A e : K) :
    transModel (-2 * (3 * e)) ((3 * e) ^ 2 - 4 * (3 * e ^ 2 + A)) =
      transModel (3 * (-2 * e)) (3 * (-2 * e) ^ 2 + (-15 * e ^ 2 - 4 * A)) := by
  congr 1 <;> ring

private def buildPhi {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (A B A₀ B₀ e g : K) (hg : g ≠ 0)
    (he : e ^ 3 + A * e + B = 0)
    (hb : 3 * e ^ 2 + A ≠ 0)
    (hd : 3 * e ^ 2 + 4 * A ≠ 0)
    (hA₀ : g ^ 4 * A₀ = -15 * e ^ 2 - 4 * A)
    (hB₀ : g ^ 6 * B₀ = -22 * e ^ 3 - 8 * A * e) :
    (shortModel A B).Point →+ (shortModel A₀ B₀).Point :=
  (scaleShortEquiv (A := A₀) (B := B₀) (C := -15 * e ^ 2 - 4 * A)
    (D := -22 * e ^ 3 - 8 * A * e) hg hA₀.symm hB₀.symm).symm.toAddMonoidHom.comp
    ((shiftEquiv (A := -15 * e ^ 2 - 4 * A) (B := -22 * e ^ 3 - 8 * A * e)
      (velu_he₀ A e)).symm.toAddMonoidHom.comp
      ((pointCastEquiv (velu_ht_eq A e)).toAddMonoidHom.comp
        ((veluHom (a := 3 * e) (b := 3 * e ^ 2 + A) hb (velu_hd_t hd)).comp
          (shiftEquiv (A := A) (B := B) he).toAddMonoidHom)))

private def buildPsi {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (A B A₀ B₀ e g : K) (hg : g ≠ 0)
    (he : e ^ 3 + A * e + B = 0)
    (hb : 3 * e ^ 2 + A ≠ 0)
    (hd : 3 * e ^ 2 + 4 * A ≠ 0)
    (hA₀ : g ^ 4 * A₀ = -15 * e ^ 2 - 4 * A)
    (hB₀ : g ^ 6 * B₀ = -22 * e ^ 3 - 8 * A * e) :
    (shortModel A₀ B₀).Point →+ (shortModel A B).Point :=
  (shiftEquiv (A := A) (B := B) he).symm.toAddMonoidHom.comp
    ((veluDualHom (a := 3 * e) (b := 3 * e ^ 2 + A) hb (velu_hd_t hd)).comp
      ((pointCastEquiv (velu_ht_eq A e)).symm.toAddMonoidHom.comp
        ((shiftEquiv (A := -15 * e ^ 2 - 4 * A) (B := -22 * e ^ 3 - 8 * A * e)
          (velu_he₀ A e)).toAddMonoidHom.comp
          (scaleShortEquiv (A := A₀) (B := B₀) (C := -15 * e ^ 2 - 4 * A)
            (D := -22 * e ^ 3 - 8 * A * e) hg hA₀.symm hB₀.symm).toAddMonoidHom)))

private lemma buildPsi_comp_buildPhi {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (A B A₀ B₀ e g : K) (hg : g ≠ 0)
    (he : e ^ 3 + A * e + B = 0)
    (hb : 3 * e ^ 2 + A ≠ 0)
    (hd : 3 * e ^ 2 + 4 * A ≠ 0)
    (hA₀ : g ^ 4 * A₀ = -15 * e ^ 2 - 4 * A)
    (hB₀ : g ^ 6 * B₀ = -22 * e ^ 3 - 8 * A * e)
    (P : (shortModel A B).Point) :
    buildPsi A B A₀ B₀ e g hg he hb hd hA₀ hB₀
      (buildPhi A B A₀ B₀ e g hg he hb hd hA₀ hB₀ P) = (2 : ℕ) • P := by
  simp only [buildPhi, buildPsi, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_coe, AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]
  rw [veluDual_comp_velu hb (velu_hd_t hd), map_nsmul, AddEquiv.symm_apply_apply]

private lemma buildPhi_comp_buildPsi {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (A B A₀ B₀ e g : K) (hg : g ≠ 0)
    (he : e ^ 3 + A * e + B = 0)
    (hb : 3 * e ^ 2 + A ≠ 0)
    (hd : 3 * e ^ 2 + 4 * A ≠ 0)
    (hA₀ : g ^ 4 * A₀ = -15 * e ^ 2 - 4 * A)
    (hB₀ : g ^ 6 * B₀ = -22 * e ^ 3 - 8 * A * e)
    (Q : (shortModel A₀ B₀).Point) :
    buildPhi A B A₀ B₀ e g hg he hb hd hA₀ hB₀
      (buildPsi A B A₀ B₀ e g hg he hb hd hA₀ hB₀ Q) = (2 : ℕ) • Q := by
  simp only [buildPhi, buildPsi, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_coe, AddEquiv.apply_symm_apply]
  rw [velu_comp_veluDual hb (velu_hd_t hd), map_nsmul, map_nsmul, map_nsmul,
    AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

private lemma shortModel_baseChange {K : Type*} [Field K] [Algebra ℚ K] (A B : ℚ) :
    (shortModel A B).baseChange K =
      shortModel (algebraMap ℚ K A) (algebraMap ℚ K B) := by
  ext <;> simp [shortModel]

private def PointRel {K : Type*} [Field K] {W : Affine K} (σ : K →+* K) :
    W.Point → W.Point → Prop
  | .zero, .zero => True
  | .some x₁ y₁ _, .some x₂ y₂ _ => x₂ = σ x₁ ∧ y₂ = σ y₁
  | _, _ => False

private lemma PointRel_cast {K : Type*} [Field K] [DecidableEq K]
    {W₁ W₂ : Affine K} (hW : W₁ = W₂) {σ : K →+* K} {P P' : W₁.Point}
    (h : PointRel σ P P') :
    PointRel σ (pointCastEquiv hW P) (pointCastEquiv hW P') := by
  cases hW; exact h

private lemma PointRel_cast_symm {K : Type*} [Field K] [DecidableEq K]
    {W₁ W₂ : Affine K} (hW : W₁ = W₂) {σ : K →+* K} {Q Q' : W₂.Point}
    (h : PointRel σ Q Q') :
    PointRel σ ((pointCastEquiv hW).symm Q) ((pointCastEquiv hW).symm Q') := by
  cases hW; exact h

private lemma PointRel_shift {K : Type*} [Field K] {A B e : K}
    (he : e ^ 3 + A * e + B = 0) {σ : K →+* K} (hσe : σ e = e)
    {P P' : (shortModel A B).Point} (h : PointRel σ P P') :
    PointRel σ (shiftPoint he P) (shiftPoint he P') := by
  cases P <;> cases P'
  · trivial
  · exact h.elim
  · exact h.elim
  · obtain ⟨rfl, rfl⟩ := h
    simp [PointRel, shiftPoint, map_sub, hσe]

private lemma PointRel_unshift {K : Type*} [Field K] {A B e : K}
    (he : e ^ 3 + A * e + B = 0) {σ : K →+* K} (hσe : σ e = e)
    {P P' : (transModel (3 * e) (3 * e ^ 2 + A)).Point} (h : PointRel σ P P') :
    PointRel σ (unshiftPoint he P) (unshiftPoint he P') := by
  cases P <;> cases P'
  · trivial
  · exact h.elim
  · exact h.elim
  · obtain ⟨rfl, rfl⟩ := h
    simp [PointRel, unshiftPoint, map_add, hσe]

private lemma PointRel_scaleShort {K : Type*} [Field K] {A B C D u : K}
    (hu : u ≠ 0) (hC : C = u ^ 4 * A) (hD : D = u ^ 6 * B)
    {σ : K →+* K} (hσu : σ u = u)
    {P P' : (shortModel A B).Point} (h : PointRel σ P P') :
    PointRel σ (scaleShortPoint hu hC hD P) (scaleShortPoint hu hC hD P') := by
  cases P <;> cases P'
  · trivial
  · exact h.elim
  · exact h.elim
  · obtain ⟨rfl, rfl⟩ := h
    simp [PointRel, scaleShortPoint, map_mul, map_pow, hσu]

private lemma PointRel_scaleTrans {K : Type*} [Field K] {a b a' b' u : K}
    (hu : u ≠ 0) (ha : a' = u ^ 2 * a) (hb : b' = u ^ 4 * b)
    {σ : K →+* K} (hσu : σ u = u)
    {P P' : (transModel a b).Point} (h : PointRel σ P P') :
    PointRel σ (scaleTransPoint hu ha hb P) (scaleTransPoint hu ha hb P') := by
  cases P <;> cases P'
  · trivial
  · exact h.elim
  · exact h.elim
  · obtain ⟨rfl, rfl⟩ := h
    simp [PointRel, scaleTransPoint, map_mul, map_pow, hσu]

private lemma PointRel_velu {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {a b : K} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    {σ : K →+* K} (hσa : σ a = a) (hσb : σ b = b)
    {P P' : (transModel a b).Point} (h : PointRel σ P P') :
    PointRel σ (veluPoint hb hd P) (veluPoint hb hd P') := by
  cases P with
  | zero =>
    cases P' with
    | zero => trivial
    | some _ _ _ => exact h.elim
  | some x y hx =>
    cases P' with
    | zero => exact h.elim
    | some x' y' hx' =>
      obtain ⟨rfl, rfl⟩ := h
      simp only [veluPoint]
      by_cases h0 : x = 0
      · have h0' : σ x = 0 := by rw [h0, map_zero]
        simp [dif_pos h0, PointRel]
      · have h0' : σ x ≠ 0 := fun h1 ↦ h0 (σ.injective (by rw [h1, map_zero]))
        simp only [dif_neg h0, dif_neg h0', PointRel]
        constructor <;> simp [map_add, map_sub, map_mul, map_div₀, map_pow, hσa, hσb]

private lemma PointRel_scaleShort_symm {K : Type*} [Field K] [DecidableEq K]
    {A B C D u : K} (hu : u ≠ 0) (hC : C = u ^ 4 * A) (hD : D = u ^ 6 * B)
    {σ : K →+* K} (hσu : σ u = u)
    {P P' : (shortModel C D).Point} (h : PointRel σ P P') :
    PointRel σ ((scaleShortEquiv hu hC hD).symm P) ((scaleShortEquiv hu hC hD).symm P') :=
  PointRel_scaleShort (inv_ne_zero hu) (by rw [hC]; field_simp [hu])
    (by rw [hD]; field_simp [hu]) (by simp [map_inv₀, hσu]) h

private lemma PointRel_veluDual {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {a b : K} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    {σ : K →+* K} (hσa : σ a = a) (hσb : σ b = b)
    {P P' : (transModel (-2 * a) (a ^ 2 - 4 * b)).Point} (h : PointRel σ P P') :
    PointRel σ (veluDualHom hb hd P) (veluDualHom hb hd P') := by
  have hd' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    convert mul_ne_zero (show (16 : K) ≠ 0 by norm_num) hb using 1; ring
  have hv := PointRel_velu hd hd'
    (by simp [map_neg, map_mul, map_ofNat, hσa])
    (by simp [map_sub, map_mul, map_pow, map_ofNat, hσa, hσb]) h
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  exact PointRel_scaleTrans (inv_ne_zero h2K)
    (by rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 2 h2K)]; ring)
    (by rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 4 h2K)]; ring)
    (by simp [map_inv₀, map_ofNat]) hv

private lemma PointRel_buildPhi {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {A B A₀ B₀ e g : K} (hg : g ≠ 0)
    (he : e ^ 3 + A * e + B = 0) (hb : 3 * e ^ 2 + A ≠ 0) (hd : 3 * e ^ 2 + 4 * A ≠ 0)
    (hA₀ : g ^ 4 * A₀ = -15 * e ^ 2 - 4 * A) (hB₀ : g ^ 6 * B₀ = -22 * e ^ 3 - 8 * A * e)
    {σ : K →+* K} (hσA : σ A = A) (hσe : σ e = e) (hσg : σ g = g)
    {P P' : (shortModel A B).Point} (h : PointRel σ P P') :
    PointRel σ (buildPhi A B A₀ B₀ e g hg he hb hd hA₀ hB₀ P)
      (buildPhi A B A₀ B₀ e g hg he hb hd hA₀ hB₀ P') := by
  have h1 := PointRel_shift he hσe h
  have h2 := PointRel_velu hb (velu_hd_t hd)
    (by simp [map_mul, map_ofNat, hσe])
    (by simp [map_add, map_mul, map_pow, map_ofNat, hσe, hσA]) h1
  have h3 := PointRel_cast (velu_ht_eq A e) h2
  have h4 := PointRel_unshift (velu_he₀ A e) (by simp [map_neg, map_mul, map_ofNat, hσe]) h3
  exact PointRel_scaleShort_symm hg hA₀.symm hB₀.symm hσg h4

private lemma PointRel_buildPsi {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {A B A₀ B₀ e g : K} (hg : g ≠ 0)
    (he : e ^ 3 + A * e + B = 0) (hb : 3 * e ^ 2 + A ≠ 0) (hd : 3 * e ^ 2 + 4 * A ≠ 0)
    (hA₀ : g ^ 4 * A₀ = -15 * e ^ 2 - 4 * A) (hB₀ : g ^ 6 * B₀ = -22 * e ^ 3 - 8 * A * e)
    {σ : K →+* K} (hσA : σ A = A) (hσe : σ e = e) (hσg : σ g = g)
    {Q Q' : (shortModel A₀ B₀).Point} (h : PointRel σ Q Q') :
    PointRel σ (buildPsi A B A₀ B₀ e g hg he hb hd hA₀ hB₀ Q)
      (buildPsi A B A₀ B₀ e g hg he hb hd hA₀ hB₀ Q') := by
  have h1 := PointRel_scaleShort hg hA₀.symm hB₀.symm hσg h
  have h2 := PointRel_shift (velu_he₀ A e) (by simp [map_neg, map_mul, map_ofNat, hσe]) h1
  have h3 := PointRel_cast_symm (velu_ht_eq A e) h2
  have h4 := PointRel_veluDual hb (velu_hd_t hd)
    (by simp [map_mul, map_ofNat, hσe])
    (by simp [map_add, map_mul, map_pow, map_ofNat, hσe, hσA]) h3
  exact PointRel_unshift he hσe h4

private lemma PointRel_galois_map {K : Type*} [Field K] [Algebra ℚ K]
    (W : Affine ℚ) (σ : K →ₐ[ℚ] K) (P : (W.baseChange K).Point) :
    PointRel σ.toRingHom P (Affine.Point.map (W' := W) σ P) := by
  cases P with
  | zero => trivial
  | some x y h => exact ⟨rfl, rfl⟩

private lemma eq_galois_map_of_PointRel {K : Type*} [Field K] [Algebra ℚ K]
    (W : Affine ℚ) (σ : K →ₐ[ℚ] K)
    {P Q : (W.baseChange K).Point}
    (h : PointRel σ.toRingHom P Q) :
    Q = Affine.Point.map (W' := W) σ P := by
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some _ _ _ => exact h.elim
  | some x y hx =>
    cases Q with
    | zero => exact h.elim
    | some x' y' hx' =>
      obtain ⟨rfl, rfl⟩ := h
      rfl

private lemma buildIsogenyPair_galois {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (A B A₀ B₀ e g : ℚ) (hg : g ≠ 0)
    (he : e ^ 3 + A * e + B = 0)
    (hb : 3 * e ^ 2 + A ≠ 0)
    (hd : 3 * e ^ 2 + 4 * A ≠ 0)
    (hA₀ : g ^ 4 * A₀ = -15 * e ^ 2 - 4 * A)
    (hB₀ : g ^ 6 * B₀ = -22 * e ^ 3 - 8 * A * e) :
    ∃ (Φ : ((shortModel A B).baseChange K).Point →+ ((shortModel A₀ B₀).baseChange K).Point)
      (Ψ : ((shortModel A₀ B₀).baseChange K).Point →+ ((shortModel A B).baseChange K).Point),
      (∀ P, Ψ (Φ P) = (2 : ℕ) • P) ∧
      (∀ Q, Φ (Ψ Q) = (2 : ℕ) • Q) ∧
      (∀ (σ : K →ₐ[ℚ] K) (P : ((shortModel A B).baseChange K).Point),
        Φ (Affine.Point.map (W' := shortModel A B) σ P) =
          Affine.Point.map (W' := shortModel A₀ B₀) σ (Φ P)) ∧
      (∀ (σ : K →ₐ[ℚ] K) (Q : ((shortModel A₀ B₀).baseChange K).Point),
        Ψ (Affine.Point.map (W' := shortModel A₀ B₀) σ Q) =
          Affine.Point.map (W' := shortModel A B) σ (Ψ Q)) := by
  let ι := algebraMap ℚ K
  have hι_hg : ι g ≠ 0 := (map_ne_zero_iff ι (RingHom.injective ι)).mpr hg
  have hι_he : (ι e) ^ 3 + ι A * ι e + ι B = 0 := by
    have h := congrArg ι he
    simp only [map_add, map_mul, map_pow, map_zero] at h
    exact h
  have hι_hb : 3 * (ι e) ^ 2 + ι A ≠ 0 := by
    intro h0; apply hb
    exact (RingHom.injective ι) (by simpa [map_add, map_mul, map_pow, map_ofNat] using h0)
  have hι_hd : 3 * (ι e) ^ 2 + 4 * ι A ≠ 0 := by
    intro h0; apply hd
    exact (RingHom.injective ι) (by simpa [map_add, map_mul, map_pow, map_ofNat] using h0)
  have hι_hA₀ : (ι g) ^ 4 * ι A₀ = -15 * (ι e) ^ 2 - 4 * ι A := by
    have h := congrArg ι hA₀
    simp only [map_pow, map_mul, map_sub, map_neg, map_ofNat] at h
    linear_combination h
  have hι_hB₀ : (ι g) ^ 6 * ι B₀ = -22 * (ι e) ^ 3 - 8 * ι A * ι e := by
    have h := congrArg ι hB₀
    simp only [map_pow, map_mul, map_sub, map_neg, map_ofNat] at h
    linear_combination h
  let hW₁ : (shortModel A B).baseChange K = shortModel (ι A) (ι B) := shortModel_baseChange A B
  let hW₂ : (shortModel A₀ B₀).baseChange K = shortModel (ι A₀) (ι B₀) :=
    shortModel_baseChange A₀ B₀
  let φ0 := buildPhi (ι A) (ι B) (ι A₀) (ι B₀) (ι e) (ι g)
    hι_hg hι_he hι_hb hι_hd hι_hA₀ hι_hB₀
  let ψ0 := buildPsi (ι A) (ι B) (ι A₀) (ι B₀) (ι e) (ι g)
    hι_hg hι_he hι_hb hι_hd hι_hA₀ hι_hB₀
  let Φ : ((shortModel A B).baseChange K).Point →+ ((shortModel A₀ B₀).baseChange K).Point :=
    (pointCastEquiv hW₂).symm.toAddMonoidHom.comp
      (φ0.comp (pointCastEquiv hW₁).toAddMonoidHom)
  let Ψ : ((shortModel A₀ B₀).baseChange K).Point →+ ((shortModel A B).baseChange K).Point :=
    (pointCastEquiv hW₁).symm.toAddMonoidHom.comp
      (ψ0.comp (pointCastEquiv hW₂).toAddMonoidHom)
  refine ⟨Φ, Ψ, ?_, ?_, ?_, ?_⟩
  · intro P
    simp only [Φ, Ψ, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, AddEquiv.apply_symm_apply]
    rw [buildPsi_comp_buildPhi, map_nsmul, AddEquiv.symm_apply_apply]
  · intro Q
    simp only [Φ, Ψ, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, AddEquiv.apply_symm_apply]
    rw [buildPhi_comp_buildPsi, map_nsmul, AddEquiv.symm_apply_apply]
  · intro σ P
    have hσ : ∀ q : ℚ, σ.toRingHom (ι q) = ι q := fun q ↦ σ.commutes q
    apply eq_galois_map_of_PointRel (shortModel A₀ B₀) σ
    exact PointRel_cast_symm hW₂ (PointRel_buildPhi hι_hg hι_he hι_hb hι_hd hι_hA₀ hι_hB₀
      (hσ A) (hσ e) (hσ g) (PointRel_cast hW₁ (PointRel_galois_map (shortModel A B) σ P)))
  · intro σ Q
    have hσ : ∀ q : ℚ, σ.toRingHom (ι q) = ι q := fun q ↦ σ.commutes q
    apply eq_galois_map_of_PointRel (shortModel A B) σ
    exact PointRel_cast_symm hW₁ (PointRel_buildPsi hι_hg hι_he hι_hb hι_hd hι_hA₀ hι_hB₀
      (hσ A) (hσ e) (hσ g) (PointRel_cast hW₂ (PointRel_galois_map (shortModel A₀ B₀) σ Q)))

private lemma continuousCohomology_map_add
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y : TopRep ℤ G} (f₁ f₂ : TopRep.res (ContinuousMonoidHom.id G : G →* G) X ⟶ Y) (n : ℕ) :
    ContinuousCohomology.map (ContinuousMonoidHom.id G) (f₁ + f₂) n =
      ContinuousCohomology.map (ContinuousMonoidHom.id G) f₁ n +
      ContinuousCohomology.map (ContinuousMonoidHom.id G) f₂ n := by
  have hres : ∀ i : ℕ, resolutionMap (ContinuousMonoidHom.id G) (f₁ + f₂) i =
      resolutionMap (ContinuousMonoidHom.id G) f₁ i +
      resolutionMap (ContinuousMonoidHom.id G) f₂ i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [resolutionMap_succ, resolutionMap_succ, resolutionMap_succ, ih]
      ext
      rfl
  have hco : cochainsMap (ContinuousMonoidHom.id G) (f₁ + f₂) =
      cochainsMap (ContinuousMonoidHom.id G) f₁ +
      cochainsMap (ContinuousMonoidHom.id G) f₂ := by
    ext i v
    exact Subtype.ext (congr($(hres (i + 1)).hom v.1))
  dsimp only [ContinuousCohomology.map]
  rw [hco, HomologicalComplex.homologyMap_add]

private lemma map_id_comp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y Z : TopRep ℤ G} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    CategoryStruct.comp
      (ContinuousCohomology.map (ContinuousMonoidHom.id G) f n)
      (ContinuousCohomology.map (ContinuousMonoidHom.id G) g n) =
    ContinuousCohomology.map (ContinuousMonoidHom.id G) (CategoryStruct.comp f g) n := by
  dsimp only [ContinuousCohomology.map]
  rw [← HomologicalComplex.homologyMap_comp]
  congr 1
  have hres : ∀ i : ℕ, ∀ (v : X.resolutionX i),
      (resolutionMap (ContinuousMonoidHom.id G) g i).hom
        ((resolutionMap (ContinuousMonoidHom.id G) f i).hom v) =
      (resolutionMap (ContinuousMonoidHom.id G) (CategoryStruct.comp f g) i).hom v := by
    intro i
    induction i with
    | zero => intro v; rfl
    | succ i ih =>
      intro F
      ext x
      exact ih (F x)
  ext i v
  exact Subtype.ext (hres (i + 1) v.1)

private lemma map_id_comp_eq_two
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y : TopRep ℤ G} (f : X ⟶ Y) (g : Y ⟶ X) (h : CategoryStruct.comp f g = 𝟙 X + 𝟙 X)
    (n : ℕ) (x : continuousCohomology n X) :
    (ContinuousCohomology.map (ContinuousMonoidHom.id G) g n).hom
      ((ContinuousCohomology.map (ContinuousMonoidHom.id G) f n).hom x) = (2 : ℕ) • x := by
  have hcomp : CategoryStruct.comp
      (ContinuousCohomology.map (ContinuousMonoidHom.id G) f n)
      (ContinuousCohomology.map (ContinuousMonoidHom.id G) g n) =
      ContinuousCohomology.map (ContinuousMonoidHom.id G) (𝟙 X + 𝟙 X) n :=
    (map_id_comp f g n).trans
      (congrArg (fun u : X ⟶ X ↦ ContinuousCohomology.map (ContinuousMonoidHom.id G) u n) h)
  have hadd : ContinuousCohomology.map (ContinuousMonoidHom.id G) (𝟙 X + 𝟙 X) n =
      ContinuousCohomology.map (ContinuousMonoidHom.id G) (𝟙 X) n +
      ContinuousCohomology.map (ContinuousMonoidHom.id G) (𝟙 X) n :=
    continuousCohomology_map_add (X := X) (Y := X) (𝟙 X) (𝟙 X) n
  have happ := congr($(hcomp).hom x)
  change (ContinuousCohomology.map (ContinuousMonoidHom.id G) g n).hom
      ((ContinuousCohomology.map (ContinuousMonoidHom.id G) f n).hom x) =
    (ContinuousCohomology.map (ContinuousMonoidHom.id G) (𝟙 X + 𝟙 X) n).hom x at happ
  rw [happ, hadd, ContinuousCohomology.map_id, two_nsmul]
  rfl

private lemma map_res_comm
    {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (ψ : H →ₜ* G) {X Y : TopRep ℤ G} {X' Y' : TopRep ℤ H}
    (f : X ⟶ Y) (f' : X' ⟶ Y')
    (g₁ : TopRep.res (ψ : H →* G) X ⟶ X') (g₂ : TopRep.res (ψ : H →* G) Y ⟶ Y')
    (hcomm : ∀ v : X, g₂.hom (f.hom v) = f'.hom (g₁.hom v)) (n : ℕ) :
    CategoryStruct.comp
      (ContinuousCohomology.map (ContinuousMonoidHom.id G) f n)
      (ContinuousCohomology.map ψ g₂ n) =
    CategoryStruct.comp
      (ContinuousCohomology.map ψ g₁ n)
      (ContinuousCohomology.map (ContinuousMonoidHom.id H) f' n) := by
  have hres : ∀ i : ℕ, ∀ (v : X.resolutionX i),
      (resolutionMap ψ g₂ i).hom ((resolutionMap (ContinuousMonoidHom.id G) f i).hom v) =
      (resolutionMap (ContinuousMonoidHom.id H) f' i).hom ((resolutionMap ψ g₁ i).hom v) := by
    intro i
    induction i with
    | zero => exact hcomm
    | succ i ih =>
      intro F
      ext x
      exact ih (F (ψ x))
  have hco :
      CategoryStruct.comp (cochainsMap (ContinuousMonoidHom.id G) f) (cochainsMap ψ g₂) =
      CategoryStruct.comp (cochainsMap ψ g₁) (cochainsMap (ContinuousMonoidHom.id H) f') := by
    ext i v
    exact Subtype.ext (hres (i + 1) v.1)
  exact (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    ((congrArg (fun u ↦ HomologicalComplex.homologyMap u n) hco).trans
      (HomologicalComplex.homologyMap_comp _ _ n))

private lemma map_mem_tateShafarevich (W₁ W₂ : Affine ℚ)
    (f : W₁.galoisRepresentation ⟶ W₂.galoisRepresentation)
    (x : continuousCohomology 1 W₁.galoisRepresentation)
    (hx : x ∈ W₁.tateShafarevich) :
    (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)) f 1).hom x ∈
      W₂.tateShafarevich := by
  have hnat : ∀ {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      (ψ : H →ₜ* Field.absoluteGaloisGroup ℚ),
      (ContinuousCohomology.map ψ (𝟙 _) 1).hom x = 0 →
      (ContinuousCohomology.map ψ (𝟙 _) 1).hom
        ((ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)) f 1).hom x) = 0 := by
    intro H _ _ _ ψ h0
    have heq := map_res_comm ψ f ((TopRep.resFunctor (ψ : H →* _)).map f)
      (𝟙 (TopRep.res (ψ : H →* _) W₁.galoisRepresentation))
      (𝟙 (TopRep.res (ψ : H →* _) W₂.galoisRepresentation)) (fun _ ↦ rfl) 1
    have happ := congr($(heq).hom x)
    change (ContinuousCohomology.map ψ (𝟙 _) 1).hom
        ((ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)) f 1).hom x) =
      (ContinuousCohomology.map (ContinuousMonoidHom.id H)
        ((TopRep.resFunctor (ψ : H →* _)).map f) 1).hom
        ((ContinuousCohomology.map ψ (𝟙 _) 1).hom x) at happ
    rw [happ, h0, map_zero]
  refine ⟨(ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr fun v ↦
      hnat _ ((ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp hx.1 v),
    (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr fun v ↦
      hnat _ ((ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp hx.2 v)⟩

private noncomputable def mkTopRepHom (W₁ W₂ : Affine ℚ)
    (Φ : (W₁.baseChange (AlgebraicClosure ℚ)).Point →+ (W₂.baseChange (AlgebraicClosure ℚ)).Point)
    (hΦ : ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : (W₁.baseChange (AlgebraicClosure ℚ)).Point),
      Φ (Affine.Point.map (W' := W₁) σ.toAlgHom P) =
        Affine.Point.map (W' := W₂) σ.toAlgHom (Φ P)) :
    W₁.galoisRepresentation ⟶ W₂.galoisRepresentation :=
  TopRep.ofHom (ρ := W₁.galoisRepresentation.ρ) (σ := W₂.galoisRepresentation.ρ)
    { toLinearMap := Φ.toIntLinearMap
      cont := continuous_bot
      isIntertwining' := fun σ ↦ by
        ext P
        exact hΦ σ P }

end OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2_H1_R1_H1_R1_H4

open OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2_H1_R1_H1_R1_H4 in
theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2_H1_R1_H1_R1.H4 := by
  intro E E₀ e g hg he hA₀ hB₀ d hd hfin₁ hfin₂
  have hB : E.B = -e ^ 3 - E.A * e := by linarith
  have hΔE : 4 * E.A ^ 3 + 27 * E.B ^ 2 = (3 * e ^ 2 + E.A) ^ 2 * (3 * e ^ 2 + 4 * E.A) := by
    rw [hB]; ring
  have hΔ_ne := E.Δ_ne_zero
  rw [hΔE] at hΔ_ne
  have hbZ : 3 * e ^ 2 + E.A ≠ 0 := by intro h0; apply hΔ_ne; rw [h0]; ring
  have hdZ : 3 * e ^ 2 + 4 * E.A ≠ 0 := by intro h0; apply hΔ_ne; rw [h0]; ring
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hgQ : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  let A₁ : ℚ := (d : ℚ) ^ 2 * E.A
  let B₁ : ℚ := (d : ℚ) ^ 3 * E.B
  let A₂ : ℚ := (d : ℚ) ^ 2 * E₀.A
  let B₂ : ℚ := (d : ℚ) ^ 3 * E₀.B
  let e₁ : ℚ := (d : ℚ) * e
  have he₁ : e₁ ^ 3 + A₁ * e₁ + B₁ = 0 := by
    have heQ : (e : ℚ) ^ 3 + (E.A : ℚ) * e + E.B = 0 := by exact_mod_cast he
    dsimp only [e₁, A₁, B₁]
    linear_combination (d : ℚ) ^ 3 * heQ
  have hb₁ : 3 * e₁ ^ 2 + A₁ ≠ 0 := by
    have hbQ : (3 : ℚ) * (e : ℚ) ^ 2 + E.A ≠ 0 := by exact_mod_cast hbZ
    have hfac : 3 * e₁ ^ 2 + A₁ = (d : ℚ) ^ 2 * (3 * (e : ℚ) ^ 2 + E.A) := by
      dsimp only [e₁, A₁]; ring
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero 2 hdQ) hbQ
  have hd₁ : 3 * e₁ ^ 2 + 4 * A₁ ≠ 0 := by
    have hdQ' : (3 : ℚ) * (e : ℚ) ^ 2 + 4 * E.A ≠ 0 := by exact_mod_cast hdZ
    have hfac : 3 * e₁ ^ 2 + 4 * A₁ = (d : ℚ) ^ 2 * (3 * (e : ℚ) ^ 2 + 4 * E.A) := by
      dsimp only [e₁, A₁]; ring
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero 2 hdQ) hdQ'
  have hA₀' : (g : ℚ) ^ 4 * A₂ = -15 * e₁ ^ 2 - 4 * A₁ := by
    have hQ : (g : ℚ) ^ 4 * E₀.A = -15 * (e : ℚ) ^ 2 - 4 * E.A := by exact_mod_cast hA₀
    dsimp only [A₂, e₁, A₁]
    linear_combination (d : ℚ) ^ 2 * hQ
  have hB₀' : (g : ℚ) ^ 6 * B₂ = -22 * e₁ ^ 3 - 8 * A₁ * e₁ := by
    have hQ : (g : ℚ) ^ 6 * E₀.B = -22 * (e : ℚ) ^ 3 - 8 * E.A * e := by exact_mod_cast hB₀
    dsimp only [B₂, e₁, A₁]
    linear_combination (d : ℚ) ^ 3 * hQ
  have hrank : Module.finrank ℤ (E.quadraticTwist d).Point =
      Module.finrank ℤ (E₀.quadraticTwist d).Point :=
    finrank_eq_of_isogeny
      (buildPhi A₁ B₁ A₂ B₂ e₁ (g : ℚ) hgQ he₁ hb₁ hd₁ hA₀' hB₀')
      (buildPsi A₁ B₁ A₂ B₂ e₁ (g : ℚ) hgQ he₁ hb₁ hd₁ hA₀' hB₀')
      (buildPsi_comp_buildPhi A₁ B₁ A₂ B₂ e₁ (g : ℚ) hgQ he₁ hb₁ hd₁ hA₀' hB₀')
      (buildPhi_comp_buildPsi A₁ B₁ A₂ B₂ e₁ (g : ℚ) hgQ he₁ hb₁ hd₁ hA₀' hB₀')
  have hsha : Nat.card {x : (E.quadraticTwist d).tateShafarevich //
        (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : (E.quadraticTwist d).tateShafarevich, (2 ^ j : ℕ) • y = x} =
      Nat.card {x : (E₀.quadraticTwist d).tateShafarevich //
        (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : (E₀.quadraticTwist d).tateShafarevich, (2 ^ j : ℕ) • y = x} := by
    obtain ⟨Φ_pt, Ψ_pt, hΨΦ_pt, hΦΨ_pt, hΦ_gal, hΨ_gal⟩ :=
      buildIsogenyPair_galois (K := AlgebraicClosure ℚ) A₁ B₁ A₂ B₂ e₁ (g : ℚ) hgQ he₁ hb₁ hd₁ hA₀' hB₀'
    let f : (shortModel A₁ B₁).galoisRepresentation ⟶ (shortModel A₂ B₂).galoisRepresentation :=
      mkTopRepHom (shortModel A₁ B₁) (shortModel A₂ B₂) Φ_pt (fun σ ↦ hΦ_gal σ.toAlgHom)
    let g_rep : (shortModel A₂ B₂).galoisRepresentation ⟶ (shortModel A₁ B₁).galoisRepresentation :=
      mkTopRepHom (shortModel A₂ B₂) (shortModel A₁ B₁) Ψ_pt (fun σ ↦ hΨ_gal σ.toAlgHom)
    have hfg : CategoryStruct.comp f g_rep = 𝟙 _ + 𝟙 _ := by
      ext P
      exact (hΨΦ_pt P).trans (two_nsmul P)
    have hgf : CategoryStruct.comp g_rep f = 𝟙 _ + 𝟙 _ := by
      ext Q
      exact (hΦΨ_pt Q).trans (two_nsmul Q)
    let Φ_H1 : continuousCohomology 1 (shortModel A₁ B₁).galoisRepresentation →+
        continuousCohomology 1 (shortModel A₂ B₂).galoisRepresentation :=
      (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)) f 1).hom.toAddMonoidHom
    let Ψ_H1 : continuousCohomology 1 (shortModel A₂ B₂).galoisRepresentation →+
        continuousCohomology 1 (shortModel A₁ B₁).galoisRepresentation :=
      (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)) g_rep 1).hom.toAddMonoidHom
    have hΨΦ_H1 : ∀ x, Ψ_H1 (Φ_H1 x) = (2 : ℕ) • x :=
      map_id_comp_eq_two f g_rep hfg 1
    have hΦΨ_H1 : ∀ y, Φ_H1 (Ψ_H1 y) = (2 : ℕ) • y :=
      map_id_comp_eq_two g_rep f hgf 1
    let Φ_sha : (shortModel A₁ B₁).tateShafarevich →+ (shortModel A₂ B₂).tateShafarevich :=
      (Φ_H1.comp (shortModel A₁ B₁).tateShafarevich.subtype).codRestrict _
        fun x ↦ map_mem_tateShafarevich _ _ f x.1 x.2
    let Ψ_sha : (shortModel A₂ B₂).tateShafarevich →+ (shortModel A₁ B₁).tateShafarevich :=
      (Ψ_H1.comp (shortModel A₂ B₂).tateShafarevich.subtype).codRestrict _
        fun y ↦ map_mem_tateShafarevich _ _ g_rep y.1 y.2
    exact card_div2_torsion_eq_of_isogeny Φ_sha Ψ_sha
      (fun x ↦ Subtype.ext (hΨΦ_H1 x.1)) (fun y ↦ Subtype.ext (hΦΨ_H1 y.1)) hfin₁ hfin₂
  dsimp only
  rw [hrank, hsha]
