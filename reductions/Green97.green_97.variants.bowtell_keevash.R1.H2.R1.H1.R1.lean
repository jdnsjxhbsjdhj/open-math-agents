import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Decoupled Core-Absorber, Fractional-Matching Nibble, and Cover-Down Reduction for
`OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1.H1`.

Splits the reserve `A` of size `s = n / (Nat.log 2 n)^2` into a tiny inner absorber core `B`
of size `s_abs = n / (Nat.log 2 n)^50` (`<< Δ = n / (Nat.log 2 n)^40`) and a disjoint outer
reserve `E` of size `s - s_abs` containing the outer cover-down shell `U`:

- `H1`: Existence of an inner zero-defect absorber core `(B, V)` of size `s_abs = n / L^50`
  with cover-down shell `V ⊆ B` of degree at least `12 * k_nib` (`k_nib = n / L^200`),
  without any outer `Δ`-regularity constraint.
- `H2`: Probabilistic existence of a disjoint outer reserve `(E, U, D)` avoiding any given
  core `B` of size `s_abs`, achieving `Δ`-regularity of `V \ (E ∪ B)`, outer cover-down
  degree `≥ 12 * k` into `U`, and bounded fractional perfect matchings (`≤ L^7 / n`) on
  `E \ S` for every equal-size deletion `S ⊆ U` of size at most `3 * k`.
- `H3`: Weighted Pippenger-Spencer nibble in the 4-partite linear toroidal hypergraph:
  any equal-size subhypergraph admitting a fractional perfect matching with max edge weight
  `≤ L^7 / n` has a toroidal matching leaving at most `k_nib = n / L^200` vertices per part.
- `H4`: Deterministic greedy cover-down into `V ⊆ B` and zero-defect completion to a full
  toroidal queens permutation for every `n ≡ 1, 5 (mod 6)`.
-/

namespace OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1

open Filter Topology Finset Green97
open scoped BigOperators

private lemma image_card_of_inj {α β : Type*} [DecidableEq β] (Q : Finset α) (f : α → β)
    (hinj : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → f p ≠ f q) : (Q.image f).card = Q.card := by
  refine Finset.card_image_of_injOn ?_
  intro p hp q hq hEq
  by_contra hne
  exact hinj p hp q hq hne hEq

private lemma shell_inter_card {α : Type*} [Fintype α] [DecidableEq α]
    (A U I : Finset α) (hUA : U ⊆ A) (hcov : ∀ x ∉ A, x ∈ I)
    (havoid : ∀ x ∈ I, x ∉ A \ U) :
    (I ∩ U).card + (Fintype.card α - A.card) = I.card := by
  have hpart : I = (I ∩ U) ∪ (Finset.univ \ A) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro hx
      by_cases hxA : x ∈ A
      · left
        refine ⟨hx, ?_⟩
        by_contra hxU
        exact havoid x hx (Finset.mem_sdiff.mpr ⟨hxA, hxU⟩)
      · right; exact hxA
    · rintro (⟨hx, _⟩ | hxA)
      · exact hx
      · exact hcov x hxA
  have hdisj : Disjoint (I ∩ U) (Finset.univ \ A) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (hUA (Finset.mem_inter.mp hx1).2)
  have hcard_sdiff : (Finset.univ \ A).card = Fintype.card α - A.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  conv_rhs => rw [hpart]
  rw [Finset.card_union_of_disjoint hdisj, hcard_sdiff]

def H1 : Prop :=
  ∀ᶠ n : ℕ in toroidalDegrees,
  let s := n / (Nat.log 2 n) ^ 50; let k := n / (Nat.log 2 n) ^ 200
  let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
  ∃ (BR BC VR VC : Finset (Fin n)) (BM BP VM VP : Finset (ZMod n)),
  VR ⊆ BR ∧ VC ⊆ BC ∧ VM ⊆ BM ∧ VP ⊆ BP ∧
  BR.card = s ∧ BC.card = s ∧ BM.card = s ∧ BP.card = s ∧
  (∀ r ∉ BR, 12 * k ≤ (univ.filter fun c ↦ c ∈ VC ∧ dm (r, c) ∈ VM ∧ dp (r, c) ∈ VP).card) ∧
  (∀ c ∉ BC, 12 * k ≤ (univ.filter fun r ↦ r ∈ VR ∧ dm (r, c) ∈ VM ∧ dp (r, c) ∈ VP).card) ∧
  (∀ m ∉ BM, 12 * k ≤ (univ.filter fun p ↦ dm p = m ∧ p.1 ∈ VR ∧ p.2 ∈ VC ∧ dp p ∈ VP).card) ∧
  (∀ u ∉ BP, 12 * k ≤ (univ.filter fun p ↦ dp p = u ∧ p.1 ∈ VR ∧ p.2 ∈ VC ∧ dm p ∈ VM).card) ∧
  ∀ (XR XC : Finset (Fin n)) (XM XP : Finset (ZMod n)),
  BR \ VR ⊆ XR → XR ⊆ BR → BC \ VC ⊆ XC → XC ⊆ BC →
  BM \ VM ⊆ XM → XM ⊆ BM → BP \ VP ⊆ XP → XP ⊆ BP →
  s - 3 * k ≤ XR.card → XR.card = XC.card → XR.card = XM.card → XR.card = XP.card →
  (∑ m ∈ XM, m) = (∑ c ∈ XC, (c.val : ZMod n)) - (∑ r ∈ XR, (r.val : ZMod n)) →
  (∑ u ∈ XP, u) = (∑ c ∈ XC, (c.val : ZMod n)) + (∑ r ∈ XR, (r.val : ZMod n)) →
  (∑ m ∈ XM, m ^ 2) + (∑ u ∈ XP, u ^ 2) =
    2 * ((∑ r ∈ XR, (r.val : ZMod n) ^ 2) + (∑ c ∈ XC, (c.val : ZMod n) ^ 2)) →
  ∃ M : Finset (Fin n × Fin n),
  (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
  M.image Prod.fst = XR ∧ M.image Prod.snd = XC ∧ M.image dm = XM ∧ M.image dp = XP

def H2 : Prop :=
  ∀ᶠ n : ℕ in toroidalDegrees,
  let L := Nat.log 2 n; let s := n / L ^ 2; let k := n / L ^ 8; let Δ := n / L ^ 40; let t := n / L ^ 50
  let F := Finset (Fin n); let G := Finset (ZMod n); let P := Fin n × Fin n
  let dm (p : P) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp (p : P) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
  ∀ (B1 B2 : F) (B3 B4 : G), B1.card = t → B2.card = t → B3.card = t → B4.card = t →
  ∃ (E1 E2 U1 U2 : F) (E3 E4 U3 U4 : G) (D : ℕ),
  let A1 := E1 ∪ B1; let A2 := E2 ∪ B2; let A3 := E3 ∪ B3; let A4 := E4 ∪ B4
  let av (p : P) := p.1 ∉ A1 ∧ p.2 ∉ A2 ∧ dm p ∉ A3 ∧ dp p ∉ A4
  let ok (d : ℕ) := D ≤ d + Δ ∧ d ≤ D + Δ
  Disjoint E1 B1 ∧ Disjoint E2 B2 ∧ Disjoint E3 B3 ∧ Disjoint E4 B4 ∧
  U1 ⊆ E1 ∧ U2 ⊆ E2 ∧ U3 ⊆ E3 ∧ U4 ⊆ E4 ∧
  E1.card = s - t ∧ E2.card = s - t ∧ E3.card = s - t ∧ E4.card = s - t ∧ n - 3 * s ≤ D ∧ D ≤ n ∧
  (∀ r ∉ A1, ok (univ.filter (av ⟨r, ·⟩)).card) ∧ (∀ c ∉ A2, ok (univ.filter (av ⟨·, c⟩)).card) ∧
  (∀ m ∉ A3, ok (univ.filter fun p ↦ av p ∧ dm p = m).card) ∧
  (∀ u ∉ A4, ok (univ.filter fun p ↦ av p ∧ dp p = u).card) ∧
  (∀ r ∉ A1, 12 * k ≤ (univ.filter fun c ↦ c ∈ U2 ∧ dm (r, c) ∈ U3 ∧ dp (r, c) ∈ U4).card) ∧
  (∀ c ∉ A2, 12 * k ≤ (univ.filter fun r ↦ r ∈ U1 ∧ dm (r, c) ∈ U3 ∧ dp (r, c) ∈ U4).card) ∧
  (∀ m ∉ A3, 12 * k ≤ (univ.filter fun p ↦ dm p = m ∧ p.1 ∈ U1 ∧ p.2 ∈ U2 ∧ dp p ∈ U4).card) ∧
  (∀ u ∉ A4, 12 * k ≤ (univ.filter fun p ↦ dp p = u ∧ p.1 ∈ U1 ∧ p.2 ∈ U2 ∧ dm p ∈ U3).card) ∧
  ∀ (S1 S2 : F) (S3 S4 : G), S1 ⊆ U1 → S2 ⊆ U2 → S3 ⊆ U3 → S4 ⊆ U4 →
  S1.card = S2.card → S1.card = S3.card → S1.card = S4.card → S1.card ≤ 3 * k →
  let X1 := E1 \ S1; let X2 := E2 \ S2; let X3 := E3 \ S3; let X4 := E4 \ S4
  ∃ w : P → ℝ, (∀ p, 0 ≤ w p ∧ w p ≤ (L : ℝ) ^ 7 / n) ∧
  (∀ p, ¬ (p.1 ∈ X1 ∧ p.2 ∈ X2 ∧ dm p ∈ X3 ∧ dp p ∈ X4) → w p = 0) ∧
  (∀ r ∈ X1, ∑ c, w (r, c) = 1) ∧ (∀ c ∈ X2, ∑ r, w (r, c) = 1) ∧
  (∀ m ∈ X3, ∑ p ∈ univ.filter (dm · = m), w p = 1) ∧ (∀ u ∈ X4, ∑ p ∈ univ.filter (dp · = u), w p = 1)

def H3 : Prop :=
  ∀ᶠ n : ℕ in toroidalDegrees,
  let L := Nat.log 2 n; let k := n / L ^ 200
  let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
  ∀ (XR XC : Finset (Fin n)) (XM XP : Finset (ZMod n)),
  XR.card = XC.card → XR.card = XM.card → XR.card = XP.card →
  (∃ w : Fin n × Fin n → ℝ, (∀ p, 0 ≤ w p ∧ w p ≤ (L : ℝ) ^ 7 / n) ∧
  (∀ p, ¬ (p.1 ∈ XR ∧ p.2 ∈ XC ∧ dm p ∈ XM ∧ dp p ∈ XP) → w p = 0) ∧
  (∀ r ∈ XR, ∑ c, w (r, c) = 1) ∧ (∀ c ∈ XC, ∑ r, w (r, c) = 1) ∧
  (∀ m ∈ XM, ∑ p ∈ univ.filter (dm · = m), w p = 1) ∧
  (∀ u ∈ XP, ∑ p ∈ univ.filter (dp · = u), w p = 1)) →
  ∃ M : Finset (Fin n × Fin n),
  (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
  (∀ p ∈ M, p.1 ∈ XR ∧ p.2 ∈ XC ∧ dm p ∈ XM ∧ dp p ∈ XP) ∧ XR.card ≤ M.card + k

def H4 : Prop :=
  ∀ (n s k : ℕ) (B1 B2 V1 V2 : Finset (Fin n)) (B3 B4 V3 V4 : Finset (ZMod n)),
  let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
  (n % 6 = 1 ∨ n % 6 = 5) → V1 ⊆ B1 → V2 ⊆ B2 → V3 ⊆ B3 → V4 ⊆ B4 →
  B1.card = s → B2.card = s → B3.card = s → B4.card = s →
  (∀ r ∉ B1, 12 * k ≤ (univ.filter fun c ↦ c ∈ V2 ∧ dm (r, c) ∈ V3 ∧ dp (r, c) ∈ V4).card) →
  (∀ c ∉ B2, 12 * k ≤ (univ.filter fun r ↦ r ∈ V1 ∧ dm (r, c) ∈ V3 ∧ dp (r, c) ∈ V4).card) →
  (∀ m ∉ B3, 12 * k ≤ (univ.filter fun p ↦ dm p = m ∧ p.1 ∈ V1 ∧ p.2 ∈ V2 ∧ dp p ∈ V4).card) →
  (∀ u ∉ B4, 12 * k ≤ (univ.filter fun p ↦ dp p = u ∧ p.1 ∈ V1 ∧ p.2 ∈ V2 ∧ dm p ∈ V3).card) →
  (∀ (X1 X2 : Finset (Fin n)) (X3 X4 : Finset (ZMod n)),
  B1 \ V1 ⊆ X1 → X1 ⊆ B1 → B2 \ V2 ⊆ X2 → X2 ⊆ B2 →
  B3 \ V3 ⊆ X3 → X3 ⊆ B3 → B4 \ V4 ⊆ X4 → X4 ⊆ B4 →
  s - 3 * k ≤ X1.card → X1.card = X2.card → X1.card = X3.card → X1.card = X4.card →
  (∑ m ∈ X3, m) = (∑ c ∈ X2, (c.val : ZMod n)) - (∑ r ∈ X1, (r.val : ZMod n)) →
  (∑ u ∈ X4, u) = (∑ c ∈ X2, (c.val : ZMod n)) + (∑ r ∈ X1, (r.val : ZMod n)) →
  (∑ m ∈ X3, m ^ 2) + (∑ u ∈ X4, u ^ 2) =
    2 * ((∑ r ∈ X1, (r.val : ZMod n) ^ 2) + (∑ c ∈ X2, (c.val : ZMod n) ^ 2)) →
  ∃ M : Finset (Fin n × Fin n),
  (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
  M.image Prod.fst = X1 ∧ M.image Prod.snd = X2 ∧ M.image dm = X3 ∧ M.image dp = X4) →
  ∀ M : Finset (Fin n × Fin n),
  (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) →
  (∀ p ∈ M, p.1 ∉ B1 ∧ p.2 ∉ B2 ∧ dm p ∉ B3 ∧ dp p ∉ B4) → n ≤ M.card + s + k →
  ∃ σ : Equiv.Perm (Fin n), IsToroidalQueens σ ∧ ∀ p ∈ M, σ p.1 = p.2

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  have hmod : ∀ᶠ n : ℕ in toroidalDegrees, n % 6 = 1 ∨ n % 6 = 5 :=
    Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ h ↦ h)
  have hge4 : ∀ᶠ n : ℕ in toroidalDegrees, 4 ≤ n :=
    Filter.Eventually.filter_mono inf_le_left (eventually_ge_atTop 4)
  filter_upwards [h1, h2, h3, hmod, hge4] with n h1n h2n h3n hmodn hn4
  dsimp only at h1n h2n h3n ⊢
  set L := Nat.log 2 n
  set s := n / L ^ 2
  set k := n / L ^ 8
  set Δ := n / L ^ 40
  set s_abs := n / L ^ 50
  set k_nib := n / L ^ 200
  let dm : Fin n × Fin n → ZMod n := fun p ↦ (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp : Fin n × Fin n → ZMod n := fun p ↦ (p.2.val : ZMod n) + (p.1.val : ZMod n)
  have hL2 : 2 ≤ L := by
    have h := Nat.log_mono_right (b := 2) (show 2 ^ 2 ≤ n by omega)
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h
  have hs_abs_le_s : s_abs ≤ s := by
    refine Nat.div_le_div_left ?_ (by positivity)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hs_le_n : s ≤ n := Nat.div_le_self n _
  rcases h1n with ⟨BR, BC, VR, VC, BM, BP, VM, VP,
    hVR, hVC, hVM, hVP, hBR, hBC, hBM, hBP,
    hBcovR, hBcovC, hBcovM, hBcovP, hBabs⟩
  rcases h2n BR BC BM BP hBR hBC hBM hBP with
    ⟨A0R, A0C, UR, UC, A0M, A0P, UM, UP, D,
     hDisjR, hDisjC, hDisjM, hDisjP,
     hURA0, hUCA0, hUMA0, hUPA0,
     hA0R, hA0C, hA0M, hA0P,
     hDlo, hDhi, hdegR, hdegC, hdegM, hdegP,
     hcovR, hcovC, hcovM, hcovP, hfrac⟩
  let AR := A0R ∪ BR
  let AC := A0C ∪ BC
  let AM := A0M ∪ BM
  let AP := A0P ∪ BP
  have hAR_card : AR.card = s := by
    rw [Finset.card_union_of_disjoint hDisjR, hA0R, hBR]; omega
  have hAC_card : AC.card = s := by
    rw [Finset.card_union_of_disjoint hDisjC, hA0C, hBC]; omega
  have hAM_card : AM.card = s := by
    rw [Finset.card_union_of_disjoint hDisjM, hA0M, hBM]; omega
  have hAP_card : AP.card = s := by
    rw [Finset.card_union_of_disjoint hDisjP, hA0P, hBP]; omega
  have hUR_AR : UR ⊆ AR := Finset.Subset.trans hURA0 Finset.subset_union_left
  have hUC_AC : UC ⊆ AC := Finset.Subset.trans hUCA0 Finset.subset_union_left
  have hUM_AM : UM ⊆ AM := Finset.Subset.trans hUMA0 Finset.subset_union_left
  have hUP_AP : UP ⊆ AP := Finset.Subset.trans hUPA0 Finset.subset_union_left
  refine ⟨AR, AC, UR, UC, AM, AP, UM, UP, D,
    hUR_AR, hUC_AC, hUM_AM, hUP_AP,
    hAR_card, hAC_card, hAM_card, hAP_card,
    hDlo, hDhi, hdegR, hdegC, hdegM, hdegP,
    hcovR, hcovC, hcovM, hcovP, ?_⟩
  intro Q hQm hQav hQr hQc hQdm hQdp hQcard
  classical
  have : NeZero n := ⟨by omega⟩
  let IR := Q.image Prod.fst
  let IC := Q.image Prod.snd
  let IM := Q.image dm
  let IP := Q.image dp
  have hIR_card : IR.card = Q.card :=
    image_card_of_inj Q Prod.fst (fun p hp q hq hne ↦ (hQm p hp q hq hne).1)
  have hIC_card : IC.card = Q.card :=
    image_card_of_inj Q Prod.snd (fun p hp q hq hne ↦ (hQm p hp q hq hne).2.1)
  have hIM_card : IM.card = Q.card :=
    image_card_of_inj Q dm (fun p hp q hq hne ↦ (hQm p hp q hq hne).2.2.1)
  have hIP_card : IP.card = Q.card :=
    image_card_of_inj Q dp (fun p hp q hq hne ↦ (hQm p hp q hq hne).2.2.2)
  let SR := IR ∩ UR
  let SC := IC ∩ UC
  let SM := IM ∩ UM
  let SP := IP ∩ UP
  have hSR_eq : SR.card + (n - s) = Q.card := by
    have h := shell_inter_card AR UR IR hUR_AR
      (fun r hr ↦ by rcases hQr r hr with ⟨q, hq, rfl⟩; exact Finset.mem_image_of_mem _ hq)
      (fun r hr ↦ by rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩; exact (hQav q hq).1)
    simpa [Fintype.card_fin, hAR_card, hIR_card] using h
  have hSC_eq : SC.card + (n - s) = Q.card := by
    have h := shell_inter_card AC UC IC hUC_AC
      (fun c hc ↦ by rcases hQc c hc with ⟨q, hq, rfl⟩; exact Finset.mem_image_of_mem _ hq)
      (fun c hc ↦ by rcases Finset.mem_image.mp hc with ⟨q, hq, rfl⟩; exact (hQav q hq).2.1)
    simpa [Fintype.card_fin, hAC_card, hIC_card] using h
  have hSM_eq : SM.card + (n - s) = Q.card := by
    have h := shell_inter_card AM UM IM hUM_AM
      (fun m hm ↦ by rcases hQdm m hm with ⟨q, hq, rfl⟩; exact Finset.mem_image_of_mem _ hq)
      (fun m hm ↦ by rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩; exact (hQav q hq).2.2.1)
    simpa [ZMod.card, hAM_card, hIM_card] using h
  have hSP_eq : SP.card + (n - s) = Q.card := by
    have h := shell_inter_card AP UP IP hUP_AP
      (fun u hu ↦ by rcases hQdp u hu with ⟨q, hq, rfl⟩; exact Finset.mem_image_of_mem _ hq)
      (fun u hu ↦ by rcases Finset.mem_image.mp hu with ⟨q, hq, rfl⟩; exact (hQav q hq).2.2.2)
    simpa [ZMod.card, hAP_card, hIP_card] using h
  have hSR_SC : SR.card = SC.card := by omega
  have hSR_SM : SR.card = SM.card := by omega
  have hSR_SP : SR.card = SP.card := by omega
  have hSR_le : SR.card ≤ 3 * k := by omega
  have hSR_sub : SR ⊆ UR := Finset.inter_subset_right
  have hSC_sub : SC ⊆ UC := Finset.inter_subset_right
  have hSM_sub : SM ⊆ UM := Finset.inter_subset_right
  have hSP_sub : SP ⊆ UP := Finset.inter_subset_right
  have hfracS := hfrac SR SC SM SP hSR_sub hSC_sub hSM_sub hSP_sub hSR_SC hSR_SM hSR_SP hSR_le
  have hX0R_card : (A0R \ SR).card = (s - s_abs) - SR.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.Subset.trans hSR_sub hURA0), hA0R]
  have hX0C_card : (A0C \ SC).card = (s - s_abs) - SC.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.Subset.trans hSC_sub hUCA0), hA0C]
  have hX0M_card : (A0M \ SM).card = (s - s_abs) - SM.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.Subset.trans hSM_sub hUMA0), hA0M]
  have hX0P_card : (A0P \ SP).card = (s - s_abs) - SP.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.Subset.trans hSP_sub hUPA0), hA0P]
  rcases h3n (A0R \ SR) (A0C \ SC) (A0M \ SM) (A0P \ SP)
    (by omega) (by omega) (by omega) hfracS with ⟨M, hMm, hMin, hMcard⟩
  have hSR_le_A0 : SR.card ≤ s - s_abs := by
    calc SR.card ≤ A0R.card := Finset.card_le_card (Finset.Subset.trans hSR_sub hURA0)
      _ = s - s_abs := hA0R
  have hQM_disj_coords : ∀ p ∈ M, ∀ q ∈ Q,
      p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q := by
    intro p hp q hq
    rcases hMin p hp with ⟨hpR, hpC, hpM, hpP⟩
    rcases Finset.mem_sdiff.mp hpR with ⟨hpA0R, hpSR⟩
    rcases Finset.mem_sdiff.mp hpC with ⟨hpA0C, hpSC⟩
    rcases Finset.mem_sdiff.mp hpM with ⟨hpA0M, hpSM⟩
    rcases Finset.mem_sdiff.mp hpP with ⟨hpA0P, hpSP⟩
    rcases hQav q hq with ⟨hqR, hqC, hqM, hqP⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hEq
      have hqUR : q.1 ∈ UR := by
        by_contra hnot
        exact hqR (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hEq ▸ hpA0R), hnot⟩)
      exact hpSR (Finset.mem_inter.mpr ⟨hEq ▸ Finset.mem_image_of_mem _ hq, hEq ▸ hqUR⟩)
    · intro hEq
      have hqUC : q.2 ∈ UC := by
        by_contra hnot
        exact hqC (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hEq ▸ hpA0C), hnot⟩)
      exact hpSC (Finset.mem_inter.mpr ⟨hEq ▸ Finset.mem_image_of_mem _ hq, hEq ▸ hqUC⟩)
    · intro hEq
      have hqA0M : dm q ∈ A0M := by rw [← hEq]; exact hpA0M
      have hqUM : dm q ∈ UM := by
        by_contra hnot
        exact hqM (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hqA0M, hnot⟩)
      have hpIM : dm p ∈ IM := by rw [hEq]; exact Finset.mem_image_of_mem _ hq
      have hpUM : dm p ∈ UM := by rw [hEq]; exact hqUM
      exact hpSM (Finset.mem_inter.mpr ⟨hpIM, hpUM⟩)
    · intro hEq
      have hqA0P : dp q ∈ A0P := by rw [← hEq]; exact hpA0P
      have hqUP : dp q ∈ UP := by
        by_contra hnot
        exact hqP (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hqA0P, hnot⟩)
      have hpIP : dp p ∈ IP := by rw [hEq]; exact Finset.mem_image_of_mem _ hq
      have hpUP : dp p ∈ UP := by rw [hEq]; exact hqUP
      exact hpSP (Finset.mem_inter.mpr ⟨hpIP, hpUP⟩)
  have hDisjQM : Disjoint Q M := by
    rw [Finset.disjoint_left]
    intro p hpQ hpM
    exact (hQM_disj_coords p hpM p hpQ).1 rfl
  have hQM_match : ∀ p ∈ Q ∪ M, ∀ q ∈ Q ∪ M, p ≠ q →
      p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q := by
    intro p hp q hq hne
    rcases Finset.mem_union.mp hp with hpQ | hpM <;>
    rcases Finset.mem_union.mp hq with hqQ | hqM
    · exact hQm p hpQ q hqQ hne
    · have h := hQM_disj_coords q hqM p hpQ
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
    · exact hQM_disj_coords p hpM q hqQ
    · exact hMm p hpM q hqM hne
  have hQM_avoidB : ∀ p ∈ Q ∪ M, p.1 ∉ BR ∧ p.2 ∉ BC ∧ dm p ∉ BM ∧ dp p ∉ BP := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpQ | hpM
    · rcases hQav p hpQ with ⟨h1, h2, h3, h4⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hB
        exact h1 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hB,
          fun hU ↦ Finset.disjoint_left.mp hDisjR (hURA0 hU) hB⟩)
      · intro hB
        exact h2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hB,
          fun hU ↦ Finset.disjoint_left.mp hDisjC (hUCA0 hU) hB⟩)
      · intro hB
        exact h3 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hB,
          fun hU ↦ Finset.disjoint_left.mp hDisjM (hUMA0 hU) hB⟩)
      · intro hB
        exact h4 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hB,
          fun hU ↦ Finset.disjoint_left.mp hDisjP (hUPA0 hU) hB⟩)
    · rcases hMin p hpM with ⟨hpR, hpC, hpM', hpP⟩
      exact ⟨Finset.disjoint_left.mp hDisjR (Finset.mem_sdiff.mp hpR).1,
        Finset.disjoint_left.mp hDisjC (Finset.mem_sdiff.mp hpC).1,
        Finset.disjoint_left.mp hDisjM (Finset.mem_sdiff.mp hpM').1,
        Finset.disjoint_left.mp hDisjP (Finset.mem_sdiff.mp hpP).1⟩
  have hQM_card : n ≤ (Q ∪ M).card + s_abs + k_nib := by
    rw [Finset.card_union_of_disjoint hDisjQM]
    omega
  rcases h4 n s_abs k_nib BR BC VR VC BM BP VM VP hmodn
    hVR hVC hVM hVP hBR hBC hBM hBP
    hBcovR hBcovC hBcovM hBcovP hBabs
    (Q ∪ M) hQM_match hQM_avoidB hQM_card with ⟨σ, hσ, hσQM⟩
  exact ⟨σ, hσ, fun q hq ↦ hσQM q (Finset.mem_union_left M hq)⟩

end OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1
