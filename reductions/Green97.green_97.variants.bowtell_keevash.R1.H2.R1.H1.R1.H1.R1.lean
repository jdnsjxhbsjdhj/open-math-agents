import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Algebraic Lattice Decomposition, Cover-Down Shell, and Signed-Matching Absorber Reduction for
`OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1.H1`.

Splits the existence of an inner zero-defect absorber core `(B, V)` of size `s = n / L^50` with
cover-down degree at least `12 * k` (`k = n / L^200`) into three modular components:

- `H1`: Deterministic algebraic lattice decomposition for every odd `n`: any equal-size four-part
  tuple `(SR, SC, SM, SP)` satisfying the three toroidal modular equations admits an integral
  signed edge weighting `φ : Fin n × Fin n → ℤ` with boundary `(1_SR, 1_SC, 1_SM, 1_SP)` and
  `L^1` norm at most `256 * SR.card * (Nat.log 2 n + 1)`.
- `H2`: Probabilistic existence of a cover-down shell `(VR, VC, VM, VP)` of size `v = n / L^60`
  whose cover-down degree into `V` is at least `12 * k` from every vertex in all four parts.
- `H3`: Combinatorial signed-matching absorber extension: any shell `V` of size `v = n / L^60`
  extends to a zero-defect superset `B ⊇ V` of size `s = n / L^50` such that for every deletion
  `S ⊆ V` of size at most `3 * k` admitting a bounded-norm integral signed edge weighting
  `φ` (`L^1` norm at most `256 * S.card * (L + 1)`), `B \ S` admits a perfect toroidal matching.
-/

namespace OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1

open Filter Topology Finset Green97
open scoped BigOperators

private lemma sdiff_subset_of_sdiff_subset {α : Type*} [DecidableEq α]
    {B V X : Finset α} (hBVX : B \ V ⊆ X) : B \ X ⊆ V := by
  intro x hx
  rcases Finset.mem_sdiff.mp hx with ⟨hxB, hxX⟩
  by_contra hxV
  exact hxX (hBVX (Finset.mem_sdiff.mpr ⟨hxB, hxV⟩))

private lemma sdiff_sdiff_of_subset {α : Type*} [DecidableEq α]
    {B X : Finset α} (hXB : X ⊆ B) : B \ (B \ X) = X := by
  ext x
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨_, hnot⟩
    by_contra hx
    exact hnot ⟨by assumption, hx⟩
  · intro hx
    exact ⟨hXB hx, fun h ↦ h.2 hx⟩

private lemma sum_sdiff_sub {α β : Type*} [DecidableEq α] [AddCommGroup β]
    {B X : Finset α} (hXB : X ⊆ B) (f : α → β) :
    ∑ x ∈ B \ X, f x = (∑ x ∈ B, f x) - ∑ x ∈ X, f x := by
  have h := Finset.sum_sdiff (f := f) hXB
  exact eq_sub_of_add_eq h

/-- Deterministic algebraic lattice decomposition for odd `n` with `O(t * (log2 n + 1))` L1 norm. -/
def H1 : Prop :=
  ∀ (n : ℕ) (SR SC : Finset (Fin n)) (SM SP : Finset (ZMod n)),
    let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
    Odd n →
    SR.card = SC.card → SR.card = SM.card → SR.card = SP.card →
    (∑ m ∈ SM, m) = (∑ c ∈ SC, (c.val : ZMod n)) - (∑ r ∈ SR, (r.val : ZMod n)) →
    (∑ u ∈ SP, u) = (∑ c ∈ SC, (c.val : ZMod n)) + (∑ r ∈ SR, (r.val : ZMod n)) →
    (∑ m ∈ SM, m ^ 2) + (∑ u ∈ SP, u ^ 2) =
      2 * ((∑ r ∈ SR, (r.val : ZMod n) ^ 2) + (∑ c ∈ SC, (c.val : ZMod n) ^ 2)) →
    ∃ φ : Fin n × Fin n → ℤ,
      (∀ r : Fin n, ∑ c : Fin n, φ (r, c) = if r ∈ SR then 1 else 0) ∧
      (∀ c : Fin n, ∑ r : Fin n, φ (r, c) = if c ∈ SC then 1 else 0) ∧
      (∀ m : ZMod n, ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ dm p = m), φ p =
        if m ∈ SM then 1 else 0) ∧
      (∀ u : ZMod n, ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ dp p = u), φ p =
        if u ∈ SP then 1 else 0) ∧
      ∑ p : Fin n × Fin n, (φ p).natAbs ≤ 256 * SR.card * (Nat.log 2 n + 1)

/-- Probabilistic existence of a cover-down shell `V` of size `n / L^60` with degree `≥ 12 * k`. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in toroidalDegrees,
    let L := Nat.log 2 n
    let v := n / L ^ 60
    let k := n / L ^ 200
    let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
    ∃ (VR VC : Finset (Fin n)) (VM VP : Finset (ZMod n)),
      VR.card = v ∧ VC.card = v ∧ VM.card = v ∧ VP.card = v ∧
      (∀ r : Fin n, 12 * k ≤ (univ.filter fun c ↦ c ∈ VC ∧ dm (r, c) ∈ VM ∧ dp (r, c) ∈ VP).card) ∧
      (∀ c : Fin n, 12 * k ≤ (univ.filter fun r ↦ r ∈ VR ∧ dm (r, c) ∈ VM ∧ dp (r, c) ∈ VP).card) ∧
      (∀ m : ZMod n, 12 * k ≤ (univ.filter fun p ↦ dm p = m ∧ p.1 ∈ VR ∧ p.2 ∈ VC ∧ dp p ∈ VP).card) ∧
      (∀ u : ZMod n, 12 * k ≤ (univ.filter fun p ↦ dp p = u ∧ p.1 ∈ VR ∧ p.2 ∈ VC ∧ dm p ∈ VM).card)

/-- Combinatorial signed-matching absorber extension of any shell `V` of size `n / L^60`. -/
def H3 : Prop :=
  ∀ᶠ n : ℕ in toroidalDegrees,
    let L := Nat.log 2 n
    let s := n / L ^ 50
    let v := n / L ^ 60
    let k := n / L ^ 200
    let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
    ∀ (VR VC : Finset (Fin n)) (VM VP : Finset (ZMod n)),
      VR.card = v → VC.card = v → VM.card = v → VP.card = v →
      ∃ (BR BC : Finset (Fin n)) (BM BP : Finset (ZMod n)),
        VR ⊆ BR ∧ VC ⊆ BC ∧ VM ⊆ BM ∧ VP ⊆ BP ∧
        BR.card = s ∧ BC.card = s ∧ BM.card = s ∧ BP.card = s ∧
        (∑ m ∈ BM, m) = (∑ c ∈ BC, (c.val : ZMod n)) - (∑ r ∈ BR, (r.val : ZMod n)) ∧
        (∑ u ∈ BP, u) = (∑ c ∈ BC, (c.val : ZMod n)) + (∑ r ∈ BR, (r.val : ZMod n)) ∧
        (∑ m ∈ BM, m ^ 2) + (∑ u ∈ BP, u ^ 2) =
          2 * ((∑ r ∈ BR, (r.val : ZMod n) ^ 2) + (∑ c ∈ BC, (c.val : ZMod n) ^ 2)) ∧
        ∀ (SR SC : Finset (Fin n)) (SM SP : Finset (ZMod n)),
          SR ⊆ VR → SC ⊆ VC → SM ⊆ VM → SP ⊆ VP →
          SR.card ≤ 3 * k → SR.card = SC.card → SR.card = SM.card → SR.card = SP.card →
          (∃ φ : Fin n × Fin n → ℤ,
            (∀ r : Fin n, ∑ c : Fin n, φ (r, c) = if r ∈ SR then 1 else 0) ∧
            (∀ c : Fin n, ∑ r : Fin n, φ (r, c) = if c ∈ SC then 1 else 0) ∧
            (∀ m : ZMod n, ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ dm p = m), φ p =
              if m ∈ SM then 1 else 0) ∧
            (∀ u : ZMod n, ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ dp p = u), φ p =
              if u ∈ SP then 1 else 0) ∧
            ∑ p : Fin n × Fin n, (φ p).natAbs ≤ 256 * SR.card * (L + 1)) →
          ∃ M : Finset (Fin n × Fin n),
            (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
            M.image Prod.fst = BR \ SR ∧ M.image Prod.snd = BC \ SC ∧
            M.image dm = BM \ SM ∧ M.image dp = BP \ SP

theorem main : H1 → H2 → H3 →
    OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3
  have hmod : ∀ᶠ n : ℕ in toroidalDegrees, n % 6 = 1 ∨ n % 6 = 5 :=
    Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ h ↦ h)
  filter_upwards [h2, h3, hmod] with n h2n h3n hmodn
  dsimp only at h2n h3n ⊢
  have hodd : Odd n := by
    rcases hmodn with h | h <;> exact ⟨n / 2, by omega⟩
  rcases h2n with ⟨VR, VC, VM, VP, hVRc, hVCc, hVMc, hVPc, hcovR, hcovC, hcovM, hcovP⟩
  rcases h3n VR VC VM VP hVRc hVCc hVMc hVPc with
    ⟨BR, BC, BM, BP, hVRB, hVCB, hVMB, hVPB, hBRc, hBCc, hBMc, hBPc,
     hBsumM, hBsumP, hBquad, hBabs⟩
  refine ⟨BR, BC, VR, VC, BM, BP, VM, VP,
    hVRB, hVCB, hVMB, hVPB, hBRc, hBCc, hBMc, hBPc,
    fun r _ ↦ hcovR r, fun c _ ↦ hcovC c, fun m _ ↦ hcovM m, fun u _ ↦ hcovP u, ?_⟩
  intro XR XC XM XP hBRVX hXRB hBCVX hXCB hBMVX hXMB hBPVX hXPB
    hXlo hXRC hXRM hXRP hXsumM hXsumP hXquad
  set SR := BR \ XR
  set SC := BC \ XC
  set SM := BM \ XM
  set SP := BP \ XP
  have hSRV : SR ⊆ VR := sdiff_subset_of_sdiff_subset hBRVX
  have hSCV : SC ⊆ VC := sdiff_subset_of_sdiff_subset hBCVX
  have hSMV : SM ⊆ VM := sdiff_subset_of_sdiff_subset hBMVX
  have hSPV : SP ⊆ VP := sdiff_subset_of_sdiff_subset hBPVX
  have hSR_card : SR.card = BR.card - XR.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hXRB]
  have hSC_card : SC.card = BC.card - XC.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hXCB]
  have hSM_card : SM.card = BM.card - XM.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hXMB]
  have hSP_card : SP.card = BP.card - XP.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hXPB]
  have hXR_le : XR.card ≤ BR.card := Finset.card_le_card hXRB
  have hSR_le : SR.card ≤ 3 * (n / (Nat.log 2 n) ^ 200) := by omega
  have hSR_SC : SR.card = SC.card := by omega
  have hSR_SM : SR.card = SM.card := by omega
  have hSR_SP : SR.card = SP.card := by omega
  have hSsumM : (∑ m ∈ SM, m) = (∑ c ∈ SC, (c.val : ZMod n)) - (∑ r ∈ SR, (r.val : ZMod n)) := by
    rw [sum_sdiff_sub hXMB, sum_sdiff_sub hXCB, sum_sdiff_sub hXRB, hBsumM, hXsumM]
    ring
  have hSsumP : (∑ u ∈ SP, u) = (∑ c ∈ SC, (c.val : ZMod n)) + (∑ r ∈ SR, (r.val : ZMod n)) := by
    rw [sum_sdiff_sub hXPB, sum_sdiff_sub hXCB, sum_sdiff_sub hXRB, hBsumP, hXsumP]
    ring
  have hSquad : (∑ m ∈ SM, m ^ 2) + (∑ u ∈ SP, u ^ 2) =
      2 * ((∑ r ∈ SR, (r.val : ZMod n) ^ 2) + (∑ c ∈ SC, (c.val : ZMod n) ^ 2)) := by
    rw [sum_sdiff_sub hXMB, sum_sdiff_sub hXPB, sum_sdiff_sub hXRB, sum_sdiff_sub hXCB]
    have h1 : (∑ m ∈ BM, m ^ 2) - (∑ m ∈ XM, m ^ 2) + ((∑ u ∈ BP, u ^ 2) - (∑ u ∈ XP, u ^ 2)) =
        ((∑ m ∈ BM, m ^ 2) + (∑ u ∈ BP, u ^ 2)) - ((∑ m ∈ XM, m ^ 2) + (∑ u ∈ XP, u ^ 2)) := by
      ring
    rw [h1, hBquad, hXquad]
    ring
  have hφ := h1 n SR SC SM SP hodd hSR_SC hSR_SM hSR_SP hSsumM hSsumP hSquad
  rcases hBabs SR SC SM SP hSRV hSCV hSMV hSPV hSR_le hSR_SC hSR_SM hSR_SP hφ with
    ⟨M, hMm, hMR, hMC, hMM, hMP⟩
  refine ⟨M, hMm, ?_, ?_, ?_, ?_⟩
  · rwa [sdiff_sdiff_of_subset hXRB] at hMR
  · rwa [sdiff_sdiff_of_subset hXCB] at hMC
  · rwa [sdiff_sdiff_of_subset hXMB] at hMM
  · rwa [sdiff_sdiff_of_subset hXPB] at hMP

end OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1
