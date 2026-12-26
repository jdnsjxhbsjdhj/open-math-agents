import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2

/-!
Reduction R1 of EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R2.H3

Eliminates the existential Selmer function and the parity-flipping involution by instantiating
the canonical 5-Selmer rank via the exact sequence

  0 -> E(Q)/5E(Q) -> Sel_5(E) -> Sha(E)[5] -> 0

using the Tate-Shafarevich group from FormalConjecturesForMathlib.

Unconditionally proved inside this file:
1. heightLE_finite: RatEllipticCurve.heightLE H is finite for every H : N.
2. card_eq_five_pow_of_five_smul_eq_zero: every finite abelian group killed by 5 has cardinality
   a power of 5 (via its ZMod 5 vector space structure).
3. five_pow_sel5Rank_eq: when E(Q)/5E(Q) and Sha(E)[5] are finite, 5 ^ sel5Rank E = sel5Card E
   and Nat.card (E(Q)/5E(Q)) <= 5 ^ sel5Rank E.
4. exists_parity_involution_of_counts: on any finite set T, if both P and not P hold on at least k
   elements, there exists a subset F of T of size 2 * k and a P-flipping involution on F.
5. main: reduces R2.H3 to four standard theorems:
   - H1: Weak Mordell-Weil theorem for 5 over Q.
   - H2: Finiteness of the 5-torsion subgroup Sha(E)[5].
   - H3: Bhargava-Shankar Theorem 1 (5-Selmer average at most 6 on the volume scale).
   - H4: Bhargava-Shankar Theorem 6 with Dokchitser-Dokchitser 5-parity (odd and even 5-Selmer
         ranks each have lower density at least 0.27505 on the volume scale).
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Finset Filter
open scoped BigOperators

lemma heightLE_finite (H : ℕ) : (heightLE H).Finite := by
  let f : RatEllipticCurve → ℤ × ℤ := fun E => (E.A, E.B)
  have hinj : Function.Injective f := by
    intro E₁ E₂ h
    cases E₁
    cases E₂
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  let S : Set (ℤ × ℤ) := Set.Icc (-(H : ℤ)) H ×ˢ Set.Icc (-(H : ℤ)) H
  have hS : S.Finite := (Set.finite_Icc (-(H : ℤ)) H).prod (Set.finite_Icc (-(H : ℤ)) H)
  have himg : (f '' heightLE H) ⊆ S := by
    rintro _ ⟨E, hE, rfl⟩
    have hA3 : 4 * E.A.natAbs ^ 3 ≤ H := (le_max_left _ _).trans hE
    have hB2 : 27 * E.B.natAbs ^ 2 ≤ H := (le_max_right _ _).trans hE
    have hA : E.A.natAbs ≤ H := by
      have ha1 : E.A.natAbs ≤ E.A.natAbs ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) _
      omega
    have hB : E.B.natAbs ≤ H := by
      have hb1 : E.B.natAbs ≤ E.B.natAbs ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
      omega
    dsimp [f]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact (hS.subset himg).of_finite_image hinj.injOn

lemma card_eq_five_pow_of_five_smul_eq_zero (G : Type*) [AddCommGroup G] [Finite G]
    (h5 : ∀ x : G, (5 : ℕ) • x = 0) :
    ∃ d : ℕ, Nat.card G = 5 ^ d := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Module (ZMod 5) G := AddCommGroup.zmodModule h5
  exact ⟨Module.finrank (ZMod 5) G, (FiniteField.pow_finrank_eq_natCard 5 G).symm⟩

lemma five_pow_sel5Rank_eq (E : RatEllipticCurve)
    (hQ : Finite (E.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id :
        E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)))
    (hS : Finite {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0}) :
    let Q := E.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id :
        E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)
    let sel5Card := Nat.card Q * Nat.card {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0}
    5 ^ Nat.log 5 sel5Card = sel5Card ∧ Nat.card Q ≤ 5 ^ Nat.log 5 sel5Card := by
  intro Q sel5Card
  have : Finite Q := hQ
  let N : Submodule ℤ E.toWeierstrass.Point :=
    LinearMap.range ((5 : ℤ) • LinearMap.id :
      E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)
  have h5Q : ∀ y : Q, (5 : ℕ) • y = 0 := by
    intro y
    obtain ⟨g, rfl⟩ := N.mkQ_surjective y
    change (5 : ℕ) • N.mkQ g = 0
    rw [← natCast_zsmul, ← N.mkQ.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨g, rfl⟩
  let S : AddSubgroup E.toWeierstrass.tateShafarevich :=
    { carrier := {x : E.toWeierstrass.tateShafarevich | (5 : ℕ) • x = 0}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change (5 : ℕ) • a = 0 at ha
        change (5 : ℕ) • b = 0 at hb
        change (5 : ℕ) • (a + b) = 0
        rw [smul_add, ha, hb, add_zero]
      neg_mem' := by
        intro a ha
        change (5 : ℕ) • a = 0 at ha
        change (5 : ℕ) • (-a) = 0
        rw [smul_neg, ha, neg_zero] }
  have : Finite S := hS
  have h5S : ∀ x : S, (5 : ℕ) • x = 0 := by
    intro x
    apply Subtype.ext
    exact x.2
  obtain ⟨a, ha⟩ := card_eq_five_pow_of_five_smul_eq_zero Q h5Q
  obtain ⟨b, hb⟩ := card_eq_five_pow_of_five_smul_eq_zero S h5S
  have hS_eq : Nat.card {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0} =
      Nat.card S := rfl
  have hcard : sel5Card = 5 ^ (a + b) := by
    dsimp [sel5Card]
    rw [hS_eq, ha, hb, pow_add]
  have hlog : Nat.log 5 sel5Card = a + b := by
    rw [hcard]
    exact Nat.log_pow (by decide : 1 < 5) (a + b)
  have hpow : 5 ^ Nat.log 5 sel5Card = sel5Card := by
    rw [hlog, hcard]
  have hle : Nat.card Q ≤ 5 ^ Nat.log 5 sel5Card := by
    rw [hpow]
    dsimp [sel5Card]
    rw [hS_eq, hb]
    have hpos : 1 ≤ 5 ^ b := Nat.one_le_pow b 5 (by decide)
    exact Nat.le_mul_of_pos_right _ hpos
  exact ⟨hpow, hle⟩

lemma exists_parity_involution_of_counts {α : Type*} [DecidableEq α]
    (T : Finset α) (P : α → Prop) [DecidablePred P] (k : ℕ)
    (hpos : k ≤ (T.filter P).card)
    (hneg : k ≤ (T.filter fun x => ¬ P x).card) :
    ∃ (F : Finset α) (τ : α → α),
      F ⊆ T ∧
      (∀ x ∈ F, τ x ∈ F) ∧
      (∀ x ∈ F, τ (τ x) = x) ∧
      (∀ x ∈ F, P (τ x) ↔ ¬ P x) ∧
      F.card = 2 * k := by
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hpos
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hneg
  have hAP : ∀ x ∈ A, P x := fun x hx => (Finset.mem_filter.mp (hAsub hx)).2
  have hBP : ∀ x ∈ B, ¬ P x := fun x hx => (Finset.mem_filter.mp (hBsub hx)).2
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact hBP x hxB (hAP x hxA)
  have hcard_eq : Fintype.card A = Fintype.card B := by
    simp [hAcard, hBcard]
  let e : A ≃ B := Fintype.equivOfCardEq hcard_eq
  let F : Finset α := A ∪ B
  let τ : α → α := fun x =>
    if hxA : x ∈ A then (e ⟨x, hxA⟩).1
    else if hxB : x ∈ B then (e.symm ⟨x, hxB⟩).1
    else x
  refine ⟨F, τ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · exact (Finset.mem_filter.mp (hAsub hxA)).1
    · exact (Finset.mem_filter.mp (hBsub hxB)).1
  · intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · have hτ : τ x = (e ⟨x, hxA⟩).1 := by simp [τ, hxA]
      rw [hτ]
      exact Finset.mem_union_right A (e ⟨x, hxA⟩).2
    · have hxnA : x ∉ A := fun h => hBP x hxB (hAP x h)
      have hτ : τ x = (e.symm ⟨x, hxB⟩).1 := by simp [τ, hxnA, hxB]
      rw [hτ]
      exact Finset.mem_union_left B (e.symm ⟨x, hxB⟩).2
  · intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · have hτ : τ x = (e ⟨x, hxA⟩).1 := by simp [τ, hxA]
      have hyB : (e ⟨x, hxA⟩).1 ∈ B := (e ⟨x, hxA⟩).2
      have hynA : (e ⟨x, hxA⟩).1 ∉ A := fun h => hBP _ hyB (hAP _ h)
      rw [hτ]
      simp [τ, hynA, hyB]
    · have hxnA : x ∉ A := fun h => hBP x hxB (hAP x h)
      have hτ : τ x = (e.symm ⟨x, hxB⟩).1 := by simp [τ, hxnA, hxB]
      have hyA : (e.symm ⟨x, hxB⟩).1 ∈ A := (e.symm ⟨x, hxB⟩).2
      rw [hτ]
      simp [τ, hyA]
  · intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · have hτ : τ x = (e ⟨x, hxA⟩).1 := by simp [τ, hxA]
      rw [hτ]
      exact ⟨fun h => absurd h (hBP _ (e ⟨x, hxA⟩).2), fun h => absurd (hAP x hxA) h⟩
    · have hxnA : x ∉ A := fun h => hBP x hxB (hAP x h)
      have hτ : τ x = (e.symm ⟨x, hxB⟩).1 := by simp [τ, hxnA, hxB]
      rw [hτ]
      exact ⟨fun _ => hBP x hxB, fun _ => hAP _ (e.symm ⟨x, hxB⟩).2⟩
  · rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard]
    omega

/-- Weak Mordell-Weil Theorem for 5 over Q: E(Q)/5E(Q) is finite for every E. -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve,
    Finite (E.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id :
        E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point))

/-- Finiteness of the 5-torsion subgroup Sha(E)[5] for every E. -/
def H2 : Prop :=
  ∀ E : RatEllipticCurve, Finite {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0}

/-- Bhargava-Shankar Theorem 1 on the volume scale: the total 5-Selmer size over heightLE H
is at most (6 + eps) * (2^(4/3) * 3^(-3/2) / zeta(10)) * H^(5/6). -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    let sel5Card : RatEllipticCurve → ℕ := fun E =>
      Nat.card (E.toWeierstrass.Point ⧸
        LinearMap.range ((5 : ℤ) • LinearMap.id :
          E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) *
      Nat.card {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0}
    (∑ᶠ E : heightLE H, (sel5Card E.1 : ℝ)) ≤
      (6 + ε) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) / (riemannZeta 10).re) *
        (H : ℝ) ^ (5 / 6 : ℝ)

/-- Bhargava-Shankar Theorem 6 and Dokchitser-Dokchitser 5-parity on the volume scale:
both odd and even 5-Selmer ranks occur on at least
(0.27505 - eps) * (2^(4/3) * 3^(-3/2) / zeta(10)) * H^(5/6) curves in heightLE H. -/
def H4 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    let sel5Rank : RatEllipticCurve → ℕ := fun E =>
      Nat.log 5 (Nat.card (E.toWeierstrass.Point ⧸
        LinearMap.range ((5 : ℤ) • LinearMap.id :
          E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) *
        Nat.card {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0})
    (0.27505 - ε) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) / (riemannZeta 10).re) *
      (H : ℝ) ^ (5 / 6 : ℝ) ≤ ({E ∈ heightLE H | Odd (sel5Rank E)}.ncard : ℝ) ∧
    (0.27505 - ε) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) / (riemannZeta 10).re) *
      (H : ℝ) ^ (5 / 6 : ℝ) ≤ ({E ∈ heightLE H | Even (sel5Rank E)}.ncard : ℝ)

theorem main :
    H1 → H2 → H3 → H4 →
      OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2.H3 := by
  classical
  intro hQ hS hmean hpar
  let sel5Card : RatEllipticCurve → ℕ := fun E =>
    Nat.card (E.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id :
        E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) *
    Nat.card {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0}
  let sel5Rank : RatEllipticCurve → ℕ := fun E => Nat.log 5 (sel5Card E)
  let c : ℝ := (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) / (riemannZeta 10).re
  refine ⟨sel5Rank, ?_, ?_⟩
  · intro E
    exact ⟨hQ E, (five_pow_sel5Rank_eq E (hQ E) (hS E)).2⟩
  · intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    filter_upwards [hmean ε hε, hpar (ε / 2) hε2] with H hHmean hHpar T hT
    have hfin : (heightLE H).Finite := heightLE_finite H
    have hTeq : T = hfin.toFinset := by
      ext E
      rw [← Finset.mem_coe, hT, Set.Finite.mem_toFinset]
    have hsum_eq : (∑ E ∈ T, (5 : ℝ) ^ sel5Rank E) =
        ∑ᶠ E : heightLE H, (sel5Card E.1 : ℝ) := by
      have hterm : ∀ E ∈ T, (5 : ℝ) ^ sel5Rank E = (sel5Card E : ℝ) := by
        intro E _
        exact_mod_cast (five_pow_sel5Rank_eq E (hQ E) (hS E)).1
      rw [Finset.sum_congr rfl hterm, hTeq]
      rw [finsum_set_coe_eq_finsum_mem (f := fun E => (sel5Card E : ℝ)),
        finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine ⟨?_, ?_⟩
    · rw [hsum_eq]
      exact hHmean
    · obtain ⟨hodd_card, heven_card⟩ := hHpar
      have hOset : (T.filter fun E => Odd (sel5Rank E) : Set RatEllipticCurve) =
          {E ∈ heightLE H | Odd (sel5Rank E)} := by
        ext E
        simp [← hT]
      have hEset : (T.filter fun E => ¬ Odd (sel5Rank E) : Set RatEllipticCurve) =
          {E ∈ heightLE H | Even (sel5Rank E)} := by
        ext E
        simp [← hT, Nat.not_odd_iff_even]
      have hOcard : (T.filter fun E => Odd (sel5Rank E)).card =
          {E ∈ heightLE H | Odd (sel5Rank E)}.ncard := by
        rw [← hOset, Set.ncard_coe_finset]
      have hEcard : (T.filter fun E => ¬ Odd (sel5Rank E)).card =
          {E ∈ heightLE H | Even (sel5Rank E)}.ncard := by
        rw [← hEset, Set.ncard_coe_finset]
      let k : ℕ := min (T.filter fun E => Odd (sel5Rank E)).card
        (T.filter fun E => ¬ Odd (sel5Rank E)).card
      obtain ⟨F, τ, hFT, hτmem, hτinv, hτflip, hFcard⟩ :=
        exists_parity_involution_of_counts T (fun E => Odd (sel5Rank E)) k
          (min_le_left _ _) (min_le_right _ _)
      refine ⟨F, τ, hFT, hτmem, hτinv, hτflip, ?_⟩
      have hkR : (0.27505 - ε / 2) * c * (H : ℝ) ^ (5 / 6 : ℝ) ≤ (k : ℝ) := by
        dsimp [k]
        rw [Nat.cast_min, le_min_iff]
        rw [hOcard, hEcard]
        exact ⟨hodd_card, heven_card⟩
      have hFcardR : (F.card : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hFcard
      rw [hFcardR]
      change (0.5501 - ε) * c * (H : ℝ) ^ (5 / 6 : ℝ) ≤ 2 * (k : ℝ)
      linarith

end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1
