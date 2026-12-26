import OMAReductions.R_oeis_a374140_R1_H2_R1_H2_R1

/-!
# Proof of `oeis-a374140.R1.H2.R1.H2.R1.H1`

We express the degree-3 off-baseline permanent contribution `mass v` via the
ordered 3-matching sum `M3(W_v)`, expand `M3` into a 7-term symmetric-matrix
polynomial by two-stage inclusion-exclusion over `Fin n`, and prove `M3(W_id) ≤ M3(W_t)`
for all `n > 305` using prefix dominance and Abel summation on the Toeplitz diagonals.
-/

namespace OMA.P_oeis_a374140_R1_H2_R1_H2_R1_H1

open OMA.S_oeis_a374140 Finset

/-- Ordered 3-matching sum of a nonnegative matrix `W`. -/
def M3 {n : ℕ} (W : Fin n → Fin n → ℕ) : ℕ :=
  ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
    if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then
      ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
        if j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ then
          W i₁ j₁ * W i₂ j₂ * W i₃ j₃
        else 0
    else 0

/-- Relating ordered distinct triples to 3-element subsets. -/
private lemma triple_sum_eq_six_mul_card3 {n : ℕ} (f : Fin n → ℕ) :
    (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
      if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then f i₁ * f i₂ * f i₃ else 0) =
    6 * ∑ s ∈ (univ : Finset (Fin n)).powerset.filter (fun s => s.card = 3),
      ∏ i ∈ s, f i := by
  have h1 :
      (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
        if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then f i₁ * f i₂ * f i₃ else 0) =
      ∑ i₁ : Fin n, ∑ i₂ ∈ univ.erase i₁, ∑ i₃ ∈ (univ.erase i₁).erase i₂,
        f i₁ * f i₂ * f i₃ := by
    refine sum_congr rfl fun i₁ _ => ?_
    have hfilt : (univ.filter fun i₂ : Fin n => i₁ ≠ i₂) = univ.erase i₁ := by
      ext x; simp [ne_comm]
    calc
      (∑ i₂ : Fin n, ∑ i₃ : Fin n,
        if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then f i₁ * f i₂ * f i₃ else 0)
        = ∑ i₂ : Fin n, if i₁ ≠ i₂ then
            ∑ i₃ : Fin n, if i₁ ≠ i₃ ∧ i₂ ≠ i₃ then f i₁ * f i₂ * f i₃ else 0 else 0 := by
          refine sum_congr rfl fun i₂ _ => ?_
          by_cases h12 : i₁ ≠ i₂ <;> simp [h12]
      _ = ∑ i₂ ∈ univ.erase i₁,
            ∑ i₃ : Fin n, if i₁ ≠ i₃ ∧ i₂ ≠ i₃ then f i₁ * f i₂ * f i₃ else 0 := by
          rw [← sum_filter, hfilt]
      _ = ∑ i₂ ∈ univ.erase i₁, ∑ i₃ ∈ (univ.erase i₁).erase i₂, f i₁ * f i₂ * f i₃ := by
          refine sum_congr rfl fun i₂ _ => ?_
          rw [← sum_filter]
          congr 1
          ext x; simp [ne_comm, and_comm]
  rw [h1]
  have hcard3 : ∀ s ∈ (univ : Finset (Fin n)).powerset.filter (fun s => s.card = 3),
      6 * (∏ i ∈ s, f i) =
      ∑ i₁ ∈ s, ∑ i₂ ∈ s.erase i₁, ∑ i₃ ∈ (s.erase i₁).erase i₂,
        f i₁ * f i₂ * f i₃ := by
    intro s hs
    have hsc : s.card = 3 := (mem_filter.mp hs).2
    have step1 : ∀ i₁ ∈ s, ∀ i₂ ∈ s.erase i₁,
        (∑ i₃ ∈ (s.erase i₁).erase i₂, f i₁ * f i₂ * f i₃) = ∏ i ∈ s, f i := by
      intro i₁ hi₁ i₂ hi₂
      have hc2 : ((s.erase i₁).erase i₂).card = 1 := by
        rw [card_erase_of_mem hi₂, card_erase_of_mem hi₁, hsc]
      obtain ⟨i₃, hi₃⟩ := card_eq_one.mp hc2
      rw [hi₃, sum_singleton]
      have h3m : i₃ ∈ (s.erase i₁).erase i₂ := hi₃ ▸ mem_singleton_self i₃
      have h21 : i₂ ≠ i₁ := (mem_erase.mp hi₂).1
      have h32 : i₃ ≠ i₂ := (mem_erase.mp h3m).1
      have h31 : i₃ ≠ i₁ := (mem_erase.mp (mem_erase.mp h3m).2).1
      have hseq : s = {i₁, i₂, i₃} := by
        have h1e : s.erase i₁ = insert i₂ {i₃} := by
          rw [← hi₃, insert_erase hi₂]
        rw [← insert_erase hi₁, h1e]
      rw [hseq, prod_insert, prod_insert, prod_singleton]
      · ring
      · simp [h32.symm]
      · simp [h21.symm, h31.symm]
    have step2 : ∀ i₁ ∈ s,
        (∑ i₂ ∈ s.erase i₁, ∑ i₃ ∈ (s.erase i₁).erase i₂, f i₁ * f i₂ * f i₃) =
          2 * ∏ i ∈ s, f i := by
      intro i₁ hi₁
      rw [sum_congr rfl (step1 i₁ hi₁), sum_const, card_erase_of_mem hi₁, hsc, Nat.nsmul_eq_mul]
    rw [sum_congr rfl step2, sum_const, hsc, Nat.nsmul_eq_mul, ← mul_assoc]
    rfl
  rw [mul_sum, sum_congr rfl hcard3]
  let S3 := (univ : Finset (Fin n)).powerset.filter (fun s => s.card = 3)
  have hswap :
      (∑ s ∈ S3, ∑ i₁ ∈ s, ∑ i₂ ∈ s.erase i₁, ∑ i₃ ∈ (s.erase i₁).erase i₂,
        f i₁ * f i₂ * f i₃) =
      ∑ i₁ : Fin n, ∑ i₂ ∈ univ.erase i₁, ∑ i₃ ∈ (univ.erase i₁).erase i₂,
        ∑ s ∈ S3, if i₁ ∈ s ∧ i₂ ∈ s.erase i₁ ∧ i₃ ∈ (s.erase i₁).erase i₂
          then f i₁ * f i₂ * f i₃ else 0 := by
    have hinner : ∀ s ∈ S3,
        (∑ i₁ ∈ s, ∑ i₂ ∈ s.erase i₁, ∑ i₃ ∈ (s.erase i₁).erase i₂, f i₁ * f i₂ * f i₃) =
        ∑ i₁ : Fin n, ∑ i₂ ∈ univ.erase i₁, ∑ i₃ ∈ (univ.erase i₁).erase i₂,
          if i₁ ∈ s ∧ i₂ ∈ s.erase i₁ ∧ i₃ ∈ (s.erase i₁).erase i₂
            then f i₁ * f i₂ * f i₃ else 0 := by
      intro s _
      rw [← sum_subset (subset_univ s) (by
        intro x _ hx
        refine sum_eq_zero fun y _ => sum_eq_zero fun z _ => ?_
        simp [hx])]
      refine sum_congr rfl fun i₁ hi₁ => ?_
      rw [← sum_subset (erase_subset_erase i₁ (subset_univ s)) (by
        intro y _ hy
        refine sum_eq_zero fun z _ => ?_
        simp [hy])]
      refine sum_congr rfl fun i₂ hi₂ => ?_
      rw [← sum_subset (erase_subset_erase i₂ (erase_subset_erase i₁ (subset_univ s))) (by
        intro z _ hz
        simp [hz])]
      refine sum_congr rfl fun i₃ hi₃ => ?_
      simp [hi₁, hi₂, hi₃]
    rw [sum_congr rfl hinner]
    rw [sum_comm]
    refine sum_congr rfl fun i₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i₂ _ => ?_
    rw [sum_comm]
  rw [hswap]
  refine sum_congr rfl fun i₁ _ => sum_congr rfl fun i₂ hi₂ => sum_congr rfl fun i₃ hi₃ => ?_
  have h21 : i₂ ≠ i₁ := (mem_erase.mp hi₂).1
  have h32 : i₃ ≠ i₂ := (mem_erase.mp hi₃).1
  have h31 : i₃ ≠ i₁ := (mem_erase.mp (mem_erase.mp hi₃).2).1
  let s0 : Finset (Fin n) := {i₁, i₂, i₃}
  have hs0_mem : s0 ∈ S3 := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [h32.symm]
    · simp [h21.symm, h31.symm]
  rw [sum_eq_single s0]
  · simp [s0, h21, h31, h32]
  · intro s hs hne
    rw [if_neg]
    rintro ⟨h1s, h2s, h3s⟩
    apply hne
    have hsub : s0 ⊆ s := by
      intro x hx
      simp only [s0, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact h1s
      · exact (mem_erase.mp h2s).2
      · exact (mem_erase.mp (mem_erase.mp h3s).2).2
    have hcard_eq : s0.card = s.card := by
      rw [(mem_filter.mp hs0_mem).2, (mem_filter.mp hs).2]
    exact (eq_of_subset_of_card_le hsub hcard_eq.ge).symm
  · intro h; exact absurd hs0_mem h

/-- Averaging a product of 3 distinct matrix entries over all permutations. -/
private lemma avg_three {n : ℕ} (W : Fin n → Fin n → ℕ)
    {i₁ i₂ i₃ : Fin n} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    n * (n - 1) * (n - 2) *
      (∑ σ : Equiv.Perm (Fin n), W i₁ (σ i₁) * W i₂ (σ i₂) * W i₃ (σ i₃)) =
    Fintype.card (Equiv.Perm (Fin n)) *
      (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
        if j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ then W i₁ j₁ * W i₂ j₂ * W i₃ j₃ else 0) := by
  let C (j₁ j₂ j₃ : Fin n) : ℕ :=
    ∑ σ : Equiv.Perm (Fin n), if σ i₁ = j₁ ∧ σ i₂ = j₂ ∧ σ i₃ = j₃ then 1 else 0
  have uniform (j₁ j₂ j₃ : Fin n) :
      C j₁ j₂ j₃ = if j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ then C i₁ i₂ i₃ else 0 := by
    by_cases h : j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃
    · rcases h with ⟨hj12, hj13, hj23⟩
      rw [if_pos ⟨hj12, hj13, hj23⟩]
      let s₁ := Equiv.swap i₁ j₁
      have hs1 : s₁ i₁ = j₁ := Equiv.swap_apply_left _ _
      have hs12 : j₁ ≠ s₁ i₂ := hs1 ▸ s₁.injective.ne h12
      let s₂ := Equiv.swap (s₁ i₂) j₂
      let τ₁₂ := s₁.trans s₂
      have hτ12_1 : τ₁₂ i₁ = j₁ := by
        change s₂ (s₁ i₁) = j₁
        rw [hs1, Equiv.swap_apply_of_ne_of_ne hs12 hj12]
      have hτ12_2 : τ₁₂ i₂ = j₂ := Equiv.swap_apply_left _ _
      have hτ12_31 : j₁ ≠ τ₁₂ i₃ := hτ12_1 ▸ τ₁₂.injective.ne h13
      have hτ12_32 : j₂ ≠ τ₁₂ i₃ := hτ12_2 ▸ τ₁₂.injective.ne h23
      let s₃ := Equiv.swap (τ₁₂ i₃) j₃
      let τ := τ₁₂.trans s₃
      have hτ1 : τ i₁ = j₁ := by
        change s₃ (τ₁₂ i₁) = j₁
        rw [hτ12_1, Equiv.swap_apply_of_ne_of_ne hτ12_31 hj13]
      have hτ2 : τ i₂ = j₂ := by
        change s₃ (τ₁₂ i₂) = j₂
        rw [hτ12_2, Equiv.swap_apply_of_ne_of_ne hτ12_32 hj23]
      have hτ3 : τ i₃ = j₃ := Equiv.swap_apply_left _ _
      unfold C
      rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
      change (∑ σ : Equiv.Perm (Fin n),
        if τ (σ i₁) = j₁ ∧ τ (σ i₂) = j₂ ∧ τ (σ i₃) = j₃ then 1 else 0) = _
      simp_rw [← hτ1, ← hτ2, ← hτ3, τ.injective.eq_iff]
    · rw [if_neg h]
      refine sum_eq_zero fun σ _ => if_neg ?_
      rintro ⟨e1, e2, e3⟩
      apply h
      refine ⟨?_, ?_, ?_⟩
      · intro he; exact h12 (σ.injective (e1.trans (he.trans e2.symm)))
      · intro he; exact h13 (σ.injective (e1.trans (he.trans e3.symm)))
      · intro he; exact h23 (σ.injective (e2.trans (he.trans e3.symm)))
  have total (u : Fin n → Fin n → Fin n → ℕ) :
      (∑ σ : Equiv.Perm (Fin n), u (σ i₁) (σ i₂) (σ i₃)) =
      C i₁ i₂ i₃ *
        ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
          if j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ then u j₁ j₂ j₃ else 0 := by
    calc
      (∑ σ : Equiv.Perm (Fin n), u (σ i₁) (σ i₂) (σ i₃))
        = ∑ σ : Equiv.Perm (Fin n), ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
            if σ i₁ = j₁ ∧ σ i₂ = j₂ ∧ σ i₃ = j₃ then u j₁ j₂ j₃ else 0 := by
          refine sum_congr rfl fun σ _ => ?_
          simp [ite_and, sum_ite_irrel]
      _ = ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, C j₁ j₂ j₃ * u j₁ j₂ j₃ := by
          rw [sum_comm]
          refine sum_congr rfl fun j₁ _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun j₂ _ => ?_
          rw [sum_comm]
          simp only [C, sum_mul, ite_mul, one_mul, zero_mul]
      _ = _ := by
          simp only [mul_sum]
          refine sum_congr rfl fun j₁ _ => sum_congr rfl fun j₂ _ => sum_congr rfl fun j₃ _ => ?_
          rw [uniform]
          split <;> simp
  have count := total (fun _ _ _ => 1)
  have size :
      (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
        if j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ then (1 : ℕ) else 0) = n * (n - 1) * (n - 2) := by
    have hstep : ∀ j₁ : Fin n,
        (∑ j₂ : Fin n, ∑ j₃ : Fin n,
          if j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ then (1 : ℕ) else 0) = (n - 1) * (n - 2) := by
      intro j₁
      calc
        (∑ j₂ : Fin n, ∑ j₃ : Fin n,
          if j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ then (1 : ℕ) else 0)
          = ∑ j₂ ∈ univ.erase j₁, ∑ j₃ ∈ (univ.erase j₁).erase j₂, (1 : ℕ) := by
            have h1 : (univ.filter fun j₂ : Fin n => j₁ ≠ j₂) = univ.erase j₁ := by
              ext x; simp [ne_comm]
            calc
              (∑ j₂ : Fin n, ∑ j₃ : Fin n,
                if j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ then (1 : ℕ) else 0)
                = ∑ j₂ : Fin n, if j₁ ≠ j₂ then
                    ∑ j₃ : Fin n, if j₁ ≠ j₃ ∧ j₂ ≠ j₃ then (1 : ℕ) else 0 else 0 := by
                  refine sum_congr rfl fun j₂ _ => ?_
                  by_cases h12' : j₁ ≠ j₂ <;> simp [h12']
              _ = ∑ j₂ ∈ univ.erase j₁,
                    ∑ j₃ : Fin n, if j₁ ≠ j₃ ∧ j₂ ≠ j₃ then (1 : ℕ) else 0 := by
                  rw [← sum_filter, h1]
              _ = ∑ j₂ ∈ univ.erase j₁, ∑ j₃ ∈ (univ.erase j₁).erase j₂, (1 : ℕ) := by
                  refine sum_congr rfl fun j₂ _ => ?_
                  rw [← sum_filter]
                  congr 1; ext x; simp [ne_comm, and_comm]
        _ = ∑ j₂ ∈ univ.erase j₁, (n - 2) := by
            refine sum_congr rfl fun j₂ hj₂ => ?_
            simp [card_erase_of_mem hj₂, card_erase_of_mem (mem_univ j₁)]
            omega
        _ = (n - 1) * (n - 2) := by
            simp [card_erase_of_mem (mem_univ j₁)]
    simp_rw [hstep]
    simp [mul_assoc]
  rw [size] at count
  simp only [sum_const, card_univ, smul_eq_mul, mul_one] at count
  rw [total (fun j₁ j₂ j₃ => W i₁ j₁ * W i₂ j₂ * W i₃ j₃), count]
  ring

/-- Connecting `mass` to `M3`. -/
lemma mass_eq_M3 {n : ℕ} (W : Fin n → Fin n → ℕ) :
    n * (n - 1) * (n - 2) *
      (6 * ∑ σ : Equiv.Perm (Fin n),
        ∑ s ∈ (univ : Finset (Fin n)).powerset.filter (fun s => s.card = 3),
          ∏ i ∈ s, W i (σ i)) =
    Fintype.card (Equiv.Perm (Fin n)) * M3 W := by
  have h1 :
      (6 * ∑ σ : Equiv.Perm (Fin n),
        ∑ s ∈ (univ : Finset (Fin n)).powerset.filter (fun s => s.card = 3),
          ∏ i ∈ s, W i (σ i)) =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
        if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then
          ∑ σ : Equiv.Perm (Fin n), W i₁ (σ i₁) * W i₂ (σ i₂) * W i₃ (σ i₃)
        else 0 := by
    rw [mul_sum]
    simp_rw [← triple_sum_eq_six_mul_card3]
    rw [sum_comm]
    refine sum_congr rfl fun i₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i₂ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i₃ _ => ?_
    by_cases h : i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ <;> simp [h]
  rw [h1]
  unfold M3
  simp_rw [mul_sum]
  refine sum_congr rfl fun i₁ _ => sum_congr rfl fun i₂ _ => sum_congr rfl fun i₃ _ => ?_
  by_cases h : i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃
  · rcases h with ⟨h12, h13, h23⟩
    rw [if_pos ⟨h12, h13, h23⟩, if_pos ⟨h12, h13, h23⟩]
    exact avg_three W h12 h13 h23
  · simp [h]

/-- Move an inner sum across three outer sums over `Fin n`. -/
private lemma sum_comm3 {n : ℕ} (G : Fin n → Fin n → Fin n → Fin n → ℤ) :
    (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ j : Fin n, G i₁ i₂ i₃ j) =
      ∑ j : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, G i₁ i₂ i₃ j := by
  calc
    (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ j : Fin n, G i₁ i₂ i₃ j)
      = ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j : Fin n, ∑ i₃ : Fin n, G i₁ i₂ i₃ j :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i₁ : Fin n, ∑ j : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, G i₁ i₂ i₃ j :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ j : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, G i₁ i₂ i₃ j :=
        sum_comm

/-- Indicator of 3 pairwise distinct elements in `ℤ`. -/
private def ind3 {n : ℕ} (a b c : Fin n) : ℤ :=
  if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0

private lemma ind3_eq {n : ℕ} (a b c : Fin n) :
    ind3 a b c =
      1 - (if a = b then 1 else 0) - (if a = c then 1 else 0) - (if b = c then 1 else 0) +
        2 * (if a = b ∧ b = c then 1 else 0) := by
  unfold ind3
  by_cases hab : a = b
  · subst hab
    by_cases hbc : a = c
    · subst hbc; simp
    · simp [hbc]
  · by_cases hac : a = c
    · subst hac; simp [hab, ne_comm]
    · by_cases hbc : b = c
      · subst hbc; simp [hab]
      · simp [hab, hac, hbc]

private lemma ind3_swap23 {n : ℕ} (a b c : Fin n) : ind3 a c b = ind3 a b c := by
  unfold ind3
  by_cases hab : a = b
  · subst hab
    by_cases hbc : a = c
    · subst hbc; simp
    · simp [hbc]
  · by_cases hac : a = c
    · subst hac; simp [hab, ne_comm]
    · by_cases hbc : b = c
      · subst hbc; simp [hab]
      · simp [hab, hac, hbc, ne_comm]

private lemma ind3_swap12 {n : ℕ} (a b c : Fin n) : ind3 a b c = ind3 b a c := by
  unfold ind3
  by_cases hab : a = b
  · subst hab; simp
  · by_cases hac : a = c
    · subst hac; simp [hab, ne_comm]
    · by_cases hbc : b = c
      · subst hbc; simp [hab, ne_comm]
      · simp [hab, hac, hbc, ne_comm]

/-- Two-stage inclusion-exclusion for `M3` of a symmetric integer matrix. -/
private lemma M3_int_eq_poly {n : ℕ} (W : Fin n → Fin n → ℤ) (hsym : ∀ i j, W i j = W j i) :
    let R := fun i : Fin n => ∑ j : Fin n, W i j
    let Q := fun i : Fin n => ∑ j : Fin n, (W i j) ^ 2
    let S := ∑ i : Fin n, R i
    let P2 := ∑ i : Fin n, Q i
    let P3 := ∑ i : Fin n, ∑ j : Fin n, (W i j) ^ 3
    let R2 := ∑ i : Fin n, (R i) ^ 2
    let R3 := ∑ i : Fin n, (R i) ^ 3
    let RQ := ∑ i : Fin n, R i * Q i
    let WRR := ∑ i : Fin n, ∑ j : Fin n, W i j * R i * R j
    (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
      ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
        ind3 i₁ i₂ i₃ * ind3 j₁ j₂ j₃ * (W i₁ j₁ * W i₂ j₂ * W i₃ j₃)) =
      S ^ 3 - 6 * S * R2 + 4 * R3 + 3 * S * P2 + 6 * WRR - 12 * RQ + 4 * P3 := by
  intro R Q S P2 P3 R2 R3 RQ WRR
  let T (a b : Fin n) : ℤ := ∑ i : Fin n, W i a * W i b
  let U (a b c : Fin n) : ℤ := ∑ i : Fin n, W i a * W i b * W i c
  have hcol (j : Fin n) : (∑ i : Fin n, W i j) = R j := by
    refine sum_congr rfl fun i _ => hsym i j
  have hT_diag (j : Fin n) : T j j = Q j := by
    refine sum_congr rfl fun i _ => by rw [hsym i j, sq]
  have hT_sym (a b : Fin n) : T a b = T b a := by
    refine sum_congr rfl fun i _ => mul_comm _ _
  have hT_sum_right (a : Fin n) : (∑ b : Fin n, T a b) = ∑ i : Fin n, W i a * R i := by
    simp only [T]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => by rw [← mul_sum]
  have hT_sum_all : (∑ a : Fin n, ∑ b : Fin n, T a b) = R2 := by
    simp_rw [hT_sum_right]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul]
    change R i * R i = (R i) ^ 2
    rw [sq]
  have hT_sum_R : (∑ a : Fin n, ∑ b : Fin n, T a b * R a) = WRR := by
    have h1 : ∀ a : Fin n, (∑ b : Fin n, T a b * R a) = ∑ i : Fin n, W i a * R i * R a := by
      intro a
      rw [← sum_mul, hT_sum_right, sum_mul]
    simp_rw [h1]
    rw [sum_comm]
  -- Stage 1: sum over i₁, i₂, i₃ for fixed j₁, j₂, j₃
  have stage1 (j₁ j₂ j₃ : Fin n) :
      (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
        ind3 i₁ i₂ i₃ * (W i₁ j₁ * W i₂ j₂ * W i₃ j₃)) =
      R j₁ * R j₂ * R j₃ - T j₁ j₂ * R j₃ - T j₁ j₃ * R j₂ - T j₂ j₃ * R j₁ +
        2 * U j₁ j₂ j₃ := by
    simp_rw [ind3_eq, add_mul, sub_mul, one_mul, sum_add_distrib, sum_sub_distrib]
    have t1 : (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, W i₁ j₁ * W i₂ j₂ * W i₃ j₃) =
        R j₁ * R j₂ * R j₃ := by
      calc
        (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, W i₁ j₁ * W i₂ j₂ * W i₃ j₃)
          = ∑ i₁ : Fin n, ∑ i₂ : Fin n, W i₁ j₁ * W i₂ j₂ * R j₃ :=
            sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [← mul_sum, hcol]
        _ = ∑ i₁ : Fin n, (W i₁ j₁ * R j₂) * R j₃ :=
            sum_congr rfl fun _ _ => by rw [← sum_mul, ← mul_sum, hcol]
        _ = R j₁ * R j₂ * R j₃ := by rw [← sum_mul, ← sum_mul, hcol]
    have t2 : (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
        (if i₁ = i₂ then (1 : ℤ) else 0) * (W i₁ j₁ * W i₂ j₂ * W i₃ j₃)) = T j₁ j₂ * R j₃ := by
      simp_rw [ite_mul, one_mul, zero_mul]
      calc
        (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
          if i₁ = i₂ then W i₁ j₁ * W i₂ j₂ * W i₃ j₃ else 0)
          = ∑ i₁ : Fin n, ∑ i₂ : Fin n,
              if i₁ = i₂ then W i₁ j₁ * W i₂ j₂ * R j₃ else 0 := by
            refine sum_congr rfl fun i₁ _ => sum_congr rfl fun i₂ _ => ?_
            by_cases h : i₁ = i₂
            · simp [h, ← mul_sum, hcol]
            · simp [h]
        _ = ∑ i₁ : Fin n, W i₁ j₁ * W i₁ j₂ * R j₃ := by
            refine sum_congr rfl fun i₁ _ => by simp
        _ = T j₁ j₂ * R j₃ := by simp [T, sum_mul]
    have t3 : (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
        (if i₁ = i₃ then (1 : ℤ) else 0) * (W i₁ j₁ * W i₂ j₂ * W i₃ j₃)) = T j₁ j₃ * R j₂ := by
      simp_rw [ite_mul, one_mul, zero_mul]
      calc
        (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
          if i₁ = i₃ then W i₁ j₁ * W i₂ j₂ * W i₃ j₃ else 0)
          = ∑ i₁ : Fin n, ∑ i₂ : Fin n, W i₁ j₁ * W i₂ j₂ * W i₁ j₃ := by
            refine sum_congr rfl fun i₁ _ => sum_congr rfl fun i₂ _ => by simp
        _ = ∑ i₁ : Fin n, (W i₁ j₁ * W i₁ j₃) * R j₂ := by
            refine sum_congr rfl fun i₁ _ => ?_
            rw [← hcol j₂, mul_sum]
            refine sum_congr rfl fun i₂ _ => by ring
        _ = T j₁ j₃ * R j₂ := by simp [T, sum_mul]
    have t4 : (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
        (if i₂ = i₃ then (1 : ℤ) else 0) * (W i₁ j₁ * W i₂ j₂ * W i₃ j₃)) = T j₂ j₃ * R j₁ := by
      simp_rw [ite_mul, one_mul, zero_mul]
      calc
        (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
          if i₂ = i₃ then W i₁ j₁ * W i₂ j₂ * W i₃ j₃ else 0)
          = ∑ i₁ : Fin n, ∑ i₂ : Fin n, W i₁ j₁ * W i₂ j₂ * W i₂ j₃ := by
            refine sum_congr rfl fun i₁ _ => sum_congr rfl fun i₂ _ => by simp
        _ = ∑ i₁ : Fin n, W i₁ j₁ * T j₂ j₃ := by
            refine sum_congr rfl fun i₁ _ => ?_
            simp only [T, mul_sum, mul_assoc]
        _ = T j₂ j₃ * R j₁ := by rw [← sum_mul, hcol, mul_comm]
    have t5 : (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
        2 * (if i₁ = i₂ ∧ i₂ = i₃ then (1 : ℤ) else 0) * (W i₁ j₁ * W i₂ j₂ * W i₃ j₃)) =
        2 * U j₁ j₂ j₃ := by
      have h5 : ∀ i₁ i₂ i₃ : Fin n,
          2 * (if i₁ = i₂ ∧ i₂ = i₃ then (1 : ℤ) else 0) * (W i₁ j₁ * W i₂ j₂ * W i₃ j₃) =
          if i₁ = i₂ then (if i₂ = i₃ then 2 * (W i₁ j₁ * W i₂ j₂ * W i₃ j₃) else 0) else 0 := by
        intro i₁ i₂ i₃
        by_cases h1 : i₁ = i₂ <;> by_cases h2 : i₂ = i₃ <;> simp [h1, h2]
      simp_rw [h5]
      simp [U, mul_sum]
    rw [t1, t2, t3, t4, t5]
  -- Swap sums so i's are inner
  have hswap :
      (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
        ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
          ind3 i₁ i₂ i₃ * ind3 j₁ j₂ j₃ * (W i₁ j₁ * W i₂ j₂ * W i₃ j₃)) =
      ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
        ind3 j₁ j₂ j₃ *
          (R j₁ * R j₂ * R j₃ - T j₁ j₂ * R j₃ - T j₁ j₃ * R j₂ - T j₂ j₃ * R j₁ +
            2 * U j₁ j₂ j₃) := by
    have hre : ∀ i₁ i₂ i₃ j₁ j₂ j₃ : Fin n,
        ind3 i₁ i₂ i₃ * ind3 j₁ j₂ j₃ * (W i₁ j₁ * W i₂ j₂ * W i₃ j₃) =
        ind3 j₁ j₂ j₃ * (ind3 i₁ i₂ i₃ * (W i₁ j₁ * W i₂ j₂ * W i₃ j₃)) := by
      intros; ring
    simp_rw [hre]
    calc
      (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
        ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
          ind3 j₁ j₂ j₃ * (ind3 i₁ i₂ i₃ * (W i₁ j₁ * W i₂ j₂ * W i₃ j₃)))
        = ∑ j₁ : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
            ∑ j₂ : Fin n, ∑ j₃ : Fin n,
              ind3 j₁ j₂ j₃ * (ind3 i₁ i₂ i₃ * (W i₁ j₁ * W i₂ j₂ * W i₃ j₃)) :=
          sum_comm3 _
      _ = ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
            ∑ j₃ : Fin n,
              ind3 j₁ j₂ j₃ * (ind3 i₁ i₂ i₃ * (W i₁ j₁ * W i₂ j₂ * W i₃ j₃)) :=
          sum_congr rfl fun _ _ => sum_comm3 _
      _ = ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
            ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
              ind3 j₁ j₂ j₃ * (ind3 i₁ i₂ i₃ * (W i₁ j₁ * W i₂ j₂ * W i₃ j₃)) :=
          sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm3 _
      _ = _ := by
          refine sum_congr rfl fun j₁ _ => sum_congr rfl fun j₂ _ => sum_congr rfl fun j₃ _ => ?_
          simp_rw [← mul_sum, stage1]
  -- Stage 2: evaluate the 3 distinct sum types over j₁, j₂, j₃
  have sR : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
      ind3 j₁ j₂ j₃ * (R j₁ * R j₂ * R j₃)) = S ^ 3 - 3 * S * R2 + 2 * R3 := by
    simp_rw [ind3_eq, add_mul, sub_mul, one_mul, sum_add_distrib, sum_sub_distrib]
    have a1 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, R j₁ * R j₂ * R j₃) = S ^ 3 := by
      calc
        (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, R j₁ * R j₂ * R j₃)
          = ∑ j₁ : Fin n, ∑ j₂ : Fin n, R j₁ * R j₂ * S :=
            sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [← mul_sum]
        _ = ∑ j₁ : Fin n, (R j₁ * S) * S :=
            sum_congr rfl fun _ _ => by rw [← sum_mul, ← mul_sum]
        _ = S ^ 3 := by rw [← sum_mul, ← sum_mul]; change S * S * S = S ^ 3; ring
    have a2 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
        (if j₁ = j₂ then (1 : ℤ) else 0) * (R j₁ * R j₂ * R j₃)) = S * R2 := by
      simp_rw [ite_mul, one_mul, zero_mul]
      have h : ∀ j₁ j₂ : Fin n, (∑ j₃ : Fin n, if j₁ = j₂ then R j₁ * R j₂ * R j₃ else 0) =
          if j₁ = j₂ then R j₁ * R j₂ * S else 0 := by
        intro j₁ j₂; by_cases e : j₁ = j₂ <;> simp [e, ← mul_sum, S]
      simp_rw [h]; simp [R2, sq, ← sum_mul, mul_comm]
    have a3 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
        (if j₁ = j₃ then (1 : ℤ) else 0) * (R j₁ * R j₂ * R j₃)) = S * R2 := by
      simp_rw [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
      have h : ∀ j₁ : Fin n, (∑ j₂ : Fin n, R j₁ * R j₂ * R j₁) = R j₁ ^ 2 * S := by
        intro j₁; simp only [S, mul_sum]; refine sum_congr rfl fun j₂ _ => by ring
      simp_rw [h]
      rw [← sum_mul]
      change R2 * S = S * R2
      ring
    have a4 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
        (if j₂ = j₃ then (1 : ℤ) else 0) * (R j₁ * R j₂ * R j₃)) = S * R2 := by
      simp_rw [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
      have h : ∀ j₁ : Fin n, (∑ j₂ : Fin n, R j₁ * R j₂ * R j₂) = R j₁ * R2 := by
        intro j₁; simp only [R2, mul_sum, sq, mul_assoc]
      simp_rw [h]
      rw [← sum_mul]
    have a5 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
        2 * (if j₁ = j₂ ∧ j₂ = j₃ then (1 : ℤ) else 0) * (R j₁ * R j₂ * R j₃)) = 2 * R3 := by
      have h : ∀ j₁ j₂ j₃ : Fin n,
          2 * (if j₁ = j₂ ∧ j₂ = j₃ then (1 : ℤ) else 0) * (R j₁ * R j₂ * R j₃) =
          if j₁ = j₂ then (if j₂ = j₃ then 2 * (R j₁ * R j₂ * R j₃) else 0) else 0 := by
        intro j₁ j₂ j₃; by_cases h1 : j₁ = j₂ <;> by_cases h2 : j₂ = j₃ <;> simp [h1, h2]
      simp_rw [h]; simp [R3, mul_sum, pow_three, mul_assoc]
    rw [a1, a2, a3, a4, a5]; ring
  have sTR : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
      ind3 j₁ j₂ j₃ * (T j₁ j₂ * R j₃)) = S * R2 - S * P2 - 2 * WRR + 2 * RQ := by
    simp_rw [ind3_eq, add_mul, sub_mul, one_mul, sum_add_distrib, sum_sub_distrib]
    have b1 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, T j₁ j₂ * R j₃) = S * R2 := by
      calc
        (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, T j₁ j₂ * R j₃)
          = ∑ j₁ : Fin n, ∑ j₂ : Fin n, T j₁ j₂ * S :=
            sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [← mul_sum]
        _ = (∑ j₁ : Fin n, ∑ j₂ : Fin n, T j₁ j₂) * S := by simp_rw [← sum_mul]
        _ = S * R2 := by rw [hT_sum_all, mul_comm]
    have b2 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
        (if j₁ = j₂ then (1 : ℤ) else 0) * (T j₁ j₂ * R j₃)) = S * P2 := by
      simp_rw [ite_mul, one_mul, zero_mul]
      have h : ∀ j₁ j₂ : Fin n, (∑ j₃ : Fin n, if j₁ = j₂ then T j₁ j₂ * R j₃ else 0) =
          if j₁ = j₂ then T j₁ j₂ * S else 0 := by
        intro j₁ j₂; by_cases e : j₁ = j₂ <;> simp [e, ← mul_sum, S]
      simp_rw [h]; simp [hT_diag, P2, ← sum_mul, mul_comm]
    have b3 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
        (if j₁ = j₃ then (1 : ℤ) else 0) * (T j₁ j₂ * R j₃)) = WRR := by
      simp_rw [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
      exact hT_sum_R
    have b4 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
        (if j₂ = j₃ then (1 : ℤ) else 0) * (T j₁ j₂ * R j₃)) = WRR := by
      simp_rw [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
      rw [sum_comm]
      have h : (∑ j₂ : Fin n, ∑ j₁ : Fin n, T j₁ j₂ * R j₂) =
          ∑ j₂ : Fin n, ∑ j₁ : Fin n, T j₂ j₁ * R j₂ :=
        sum_congr rfl fun j₂ _ => sum_congr rfl fun j₁ _ => by rw [hT_sym]
      rw [h, hT_sum_R]
    have b5 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
        2 * (if j₁ = j₂ ∧ j₂ = j₃ then (1 : ℤ) else 0) * (T j₁ j₂ * R j₃)) = 2 * RQ := by
      have h : ∀ j₁ j₂ j₃ : Fin n,
          2 * (if j₁ = j₂ ∧ j₂ = j₃ then (1 : ℤ) else 0) * (T j₁ j₂ * R j₃) =
          if j₁ = j₂ then (if j₂ = j₃ then 2 * (T j₁ j₂ * R j₃) else 0) else 0 := by
        intro j₁ j₂ j₃; by_cases h1 : j₁ = j₂ <;> by_cases h2 : j₂ = j₃ <;> simp [h1, h2]
      simp_rw [h]; simp [hT_diag, RQ, mul_sum, mul_comm]
    rw [b1, b2, b3, b4, b5]; ring
  have sTR2 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
      ind3 j₁ j₂ j₃ * (T j₁ j₃ * R j₂)) = S * R2 - S * P2 - 2 * WRR + 2 * RQ := by
    rw [← sTR]
    refine sum_congr rfl fun j₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j₂ _ => sum_congr rfl fun j₃ _ => by rw [ind3_swap23]
  have sTR3 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
      ind3 j₁ j₂ j₃ * (T j₂ j₃ * R j₁)) = S * R2 - S * P2 - 2 * WRR + 2 * RQ := by
    rw [← sTR2]
    rw [sum_comm]
    refine sum_congr rfl fun j₂ _ => sum_congr rfl fun j₁ _ => sum_congr rfl fun j₃ _ => by
      rw [ind3_swap12]
  have sU : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
      ind3 j₁ j₂ j₃ * U j₁ j₂ j₃) = R3 - 3 * RQ + 2 * P3 := by
    simp_rw [ind3_eq, add_mul, sub_mul, one_mul, sum_add_distrib, sum_sub_distrib]
    have c1 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, U j₁ j₂ j₃) = R3 := by
      simp only [U]
      calc
        (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, ∑ i : Fin n, W i j₁ * W i j₂ * W i j₃)
          = ∑ i : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, W i j₁ * W i j₂ * W i j₃ :=
            sum_comm3 _
        _ = R3 := by
            refine sum_congr rfl fun i _ => ?_
            calc
              (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, W i j₁ * W i j₂ * W i j₃)
                = ∑ j₁ : Fin n, ∑ j₂ : Fin n, W i j₁ * W i j₂ * R i :=
                  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [← mul_sum]
              _ = ∑ j₁ : Fin n, (W i j₁ * R i) * R i :=
                  sum_congr rfl fun _ _ => by rw [← sum_mul, ← mul_sum]
              _ = (R i) ^ 3 := by rw [← sum_mul, ← sum_mul]; change R i * R i * R i = (R i) ^ 3; ring
    have c2 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
        (if j₁ = j₂ then (1 : ℤ) else 0) * U j₁ j₂ j₃) = RQ := by
      simp_rw [ite_mul, one_mul, zero_mul]
      have h : ∀ j₁ j₂ : Fin n, (∑ j₃ : Fin n, if j₁ = j₂ then U j₁ j₂ j₃ else 0) =
          if j₁ = j₂ then ∑ i : Fin n, W i j₁ * W i j₂ * R i else 0 := by
        intro j₁ j₂; by_cases e : j₁ = j₂
        · simp only [e, if_true, U]; rw [sum_comm]
          refine sum_congr rfl fun i _ => by rw [← mul_sum]
        · simp [e]
      simp_rw [h, sum_ite_eq, mem_univ, if_true]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp only [Q, mul_sum, sq]; refine sum_congr rfl fun j _ => by ring
    have c3 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
        (if j₁ = j₃ then (1 : ℤ) else 0) * U j₁ j₂ j₃) = RQ := by
      simp_rw [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true, U]
      have h : ∀ j₁ : Fin n, (∑ j₂ : Fin n, ∑ i : Fin n, W i j₁ * W i j₂ * W i j₁) =
          ∑ i : Fin n, W i j₁ ^ 2 * R i := by
        intro j₁; rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
        simp only [R, mul_sum, sq]; refine sum_congr rfl fun j₂ _ => by ring
      simp_rw [h]; rw [sum_comm]
      refine sum_congr rfl fun i _ => by simp only [Q, mul_sum]; refine sum_congr rfl fun j _ => by ring
    have c4 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
        (if j₂ = j₃ then (1 : ℤ) else 0) * U j₁ j₂ j₃) = RQ := by
      simp_rw [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true, U]
      have h : ∀ j₁ : Fin n, (∑ j₂ : Fin n, ∑ i : Fin n, W i j₁ * W i j₂ * W i j₂) =
          ∑ i : Fin n, W i j₁ * Q i := by
        intro j₁; rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
        simp only [Q, mul_sum, sq, mul_assoc]
      simp_rw [h]; rw [sum_comm]
      refine sum_congr rfl fun i _ => by rw [← sum_mul]
    have c5 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
        2 * (if j₁ = j₂ ∧ j₂ = j₃ then (1 : ℤ) else 0) * U j₁ j₂ j₃) = 2 * P3 := by
      have h : ∀ j₁ j₂ j₃ : Fin n,
          2 * (if j₁ = j₂ ∧ j₂ = j₃ then (1 : ℤ) else 0) * U j₁ j₂ j₃ =
          if j₁ = j₂ then (if j₂ = j₃ then 2 * U j₁ j₂ j₃ else 0) else 0 := by
        intro j₁ j₂ j₃; by_cases h1 : j₁ = j₂ <;> by_cases h2 : j₂ = j₃ <;> simp [h1, h2]
      simp_rw [h]
      have hcollapse : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
          if j₁ = j₂ then (if j₂ = j₃ then 2 * U j₁ j₂ j₃ else 0) else 0) =
          ∑ j₁ : Fin n, 2 * U j₁ j₁ j₁ := by
        refine sum_congr rfl fun j₁ _ => ?_
        have hinner : ∀ j₂ : Fin n,
            (∑ j₃ : Fin n, if j₁ = j₂ then (if j₂ = j₃ then 2 * U j₁ j₂ j₃ else 0) else 0) =
            if j₁ = j₂ then 2 * U j₁ j₂ j₂ else 0 := by
          intro j₂; by_cases e : j₁ = j₂ <;> simp [e]
        simp_rw [hinner]
        simp
      rw [hcollapse]
      dsimp only [U, P3]
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [c1, c2, c3, c4, c5]; ring
  rw [hswap]
  have h2U : ∀ j₁ j₂ j₃ : Fin n,
      ind3 j₁ j₂ j₃ * (2 * U j₁ j₂ j₃) = 2 * (ind3 j₁ j₂ j₃ * U j₁ j₂ j₃) := by
    intros; ring
  simp_rw [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, h2U, ← mul_sum]
  rw [sR, sTR, sTR2, sTR3, sU]
  ring

/-- Prefix dominance in `ℤ` for any monotone function `g`. -/
private lemma prefix_compare_int {n : ℕ} (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)))
    (r : ℕ) (hr : r ≤ n - 1) (g : ℕ → ℤ) (hg : Monotone g) :
    ∑ d ∈ Icc 1 r, g d ≤ ∑ d ∈ Icc 1 r, g (t d) := by
  let S := Icc 1 r
  let T := S.image t
  have sub : (S : Set ℕ) ⊆ Set.Icc 1 (n - 1) := by
    intro d hd
    obtain ⟨hl, hu⟩ := mem_Icc.mp hd
    exact ⟨hl, hu.trans hr⟩
  have inj := ht.injOn.mono sub
  have hc : (S \ T).card = (T \ S).card :=
    card_sdiff_eq_card_sdiff_iff.mpr (card_image_of_injOn inj).symm
  rw [← sum_image inj]
  have hST : ∑ d ∈ S \ T, g d ≤ ∑ d ∈ T \ S, g d := by
    calc
      ∑ d ∈ S \ T, g d ≤ ∑ _d ∈ S \ T, g r :=
        sum_le_sum fun d hd => hg (mem_Icc.mp (mem_sdiff.mp hd).1).2
      _ = ∑ _d ∈ T \ S, g r := by rw [sum_const, sum_const, hc]
      _ ≤ ∑ d ∈ T \ S, g d := by
        refine sum_le_sum fun d hd => hg ?_
        obtain ⟨htd, hsd⟩ := mem_sdiff.mp hd
        obtain ⟨a, ha, rfl⟩ := mem_image.mp htd
        exact le_of_not_ge fun h => hsd (mem_Icc.mpr ⟨(ht.mapsTo (sub ha)).1, h⟩)
  have h1 := sum_sdiff (s₁ := S ∩ T) (s₂ := S) inter_subset_left (f := g)
  have h2 := sum_sdiff (s₁ := S ∩ T) (s₂ := T) inter_subset_right (f := g)
  have hs1 : S \ (S ∩ T) = S \ T := by ext x; simp
  have hs2 : T \ (S ∩ T) = T \ S := by ext x; simp
  rw [hs1] at h1; rw [hs2] at h2
  linarith

/-- Quadratic prefix increment bounded by `2 * n` times linear prefix increment. -/
private lemma prefix_sq_diff_le {n : ℕ} (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)))
    (r : ℕ) (hr : r ≤ n - 1) :
    ∑ d ∈ Icc 1 r, ((((t d - 1 : ℕ) : ℤ) ^ 2) - (((d - 1 : ℕ) : ℤ) ^ 2)) ≤
      2 * (n : ℤ) * ∑ d ∈ Icc 1 r, ((((t d - 1 : ℕ) : ℤ)) - (((d - 1 : ℕ) : ℤ))) := by
  let S := Icc 1 r
  let T := S.image t
  have sub : (S : Set ℕ) ⊆ Set.Icc 1 (n - 1) := by
    intro d hd
    obtain ⟨hl, hu⟩ := mem_Icc.mp hd
    exact ⟨hl, hu.trans hr⟩
  have inj := ht.injOn.mono sub
  have hc : (S \ T).card = (T \ S).card :=
    card_sdiff_eq_card_sdiff_iff.mpr (card_image_of_injOn inj).symm
  let f1 (x : ℕ) : ℤ := ((x - 1 : ℕ) : ℤ)
  let f2 (x : ℕ) : ℤ := ((x - 1 : ℕ) : ℤ) ^ 2
  have hdiff (f : ℕ → ℤ) :
      (∑ d ∈ S, (f (t d) - f d)) = (∑ x ∈ T \ S, f x) - ∑ y ∈ S \ T, f y := by
    rw [sum_sub_distrib, ← sum_image inj]
    have h1 := sum_sdiff (s₁ := S ∩ T) (s₂ := S) inter_subset_left (f := f)
    have h2 := sum_sdiff (s₁ := S ∩ T) (s₂ := T) inter_subset_right (f := f)
    have hs1 : S \ (S ∩ T) = S \ T := by ext x; simp
    have hs2 : T \ (S ∩ T) = T \ S := by ext x; simp
    rw [hs1] at h1; rw [hs2] at h2
    linarith
  change (∑ d ∈ S, (f2 (t d) - f2 d)) ≤ 2 * (n : ℤ) * ∑ d ∈ S, (f1 (t d) - f1 d)
  rw [hdiff f2, hdiff f1]
  have hTS : ∀ x ∈ T \ S, f2 x - (r : ℤ) ^ 2 ≤ 2 * (n : ℤ) * (f1 x - (r : ℤ)) := by
    intro x hx
    obtain ⟨htx, hsx⟩ := mem_sdiff.mp hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp htx
    have hm := ht.mapsTo (sub ha)
    have hgt : r < t a := lt_of_not_ge fun h => hsx (mem_Icc.mpr ⟨hm.1, h⟩)
    have h1 : (r : ℤ) ≤ f1 (t a) := by
      dsimp [f1]; omega
    have h2 : f1 (t a) ≤ (n : ℤ) := by
      dsimp [f1]; have := hm.2; omega
    have hrn : (r : ℤ) ≤ (n : ℤ) := by omega
    change f1 (t a) ^ 2 - (r : ℤ) ^ 2 ≤ 2 * (n : ℤ) * (f1 (t a) - (r : ℤ))
    nlinarith
  have hST : ∀ y ∈ S \ T, (r : ℤ) ^ 2 - f2 y ≤ 2 * (n : ℤ) * ((r : ℤ) - f1 y) := by
    intro y hy
    have hys := mem_Icc.mp (mem_sdiff.mp hy).1
    have h1 : 0 ≤ f1 y := by dsimp [f1]; omega
    have h2 : f1 y ≤ (r : ℤ) := by dsimp [f1]; omega
    have hrn : (r : ℤ) ≤ (n : ℤ) := by omega
    change (r : ℤ) ^ 2 - f1 y ^ 2 ≤ 2 * (n : ℤ) * ((r : ℤ) - f1 y)
    nlinarith
  have s1 := sum_le_sum hTS
  have s2 := sum_le_sum hST
  simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at s1 s2
  rw [hc] at s2
  linarith

/-- Splitting a Toeplitz row sum into left and right prefix sums. -/
private lemma row_split_int {n : ℕ} (i : Fin n) (w : ℕ → ℤ) (h0 : w 0 = 0) :
    (∑ j : Fin n, w (Nat.dist i.val j.val)) =
      (∑ d ∈ Icc 1 i.val, w d) + ∑ d ∈ Icc 1 (n - 1 - i.val), w d := by
  have zero (r : ℕ) : ∑ d ∈ Icc 1 r, w d = ∑ d ∈ Icc 0 r, w d := by
    refine sum_subset (fun d hd => mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hd).2⟩) fun d hd hn => ?_
    simp only [mem_Icc] at hd hn
    rw [show d = 0 by omega, h0]
  rw [zero (n - 1 - i.val), ← sum_filter_add_sum_filter_not _ (fun j : Fin n => j.val < i.val)]
  congr 1
  · refine sum_bij (fun j _ => i.val - j.val) ?_ ?_ ?_ ?_
    · intro j hj; have := (mem_filter.mp hj).2; exact mem_Icc.mpr (by omega)
    · intro j hj k hk he; simp only [mem_filter] at hj hk; exact Fin.ext (by omega)
    · intro d hd
      rw [mem_Icc] at hd
      refine ⟨⟨i.val - d, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩ <;> dsimp <;> omega
    · intro j hj
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (le_of_lt (mem_filter.mp hj).2)]
  · refine sum_bij (fun j _ => j.val - i.val) ?_ ?_ ?_ ?_
    · intro j hj; exact mem_Icc.mpr (by omega)
    · intro j hj k hk he; simp only [mem_filter] at hj hk; exact Fin.ext (by omega)
    · intro d hd
      rw [mem_Icc] at hd
      refine ⟨⟨i.val + d, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩ <;> dsimp <;> omega
    · intro j hj
      rw [Nat.dist_eq_sub_of_le (Nat.le_of_not_gt (mem_filter.mp hj).2)]

/-- Grouping a symmetric Toeplitz weighted matrix sum by diagonal distance `d ∈ Icc 1 (n - 1)`. -/
private lemma sum_toeplitz_by_dist {n : ℕ} (f : Fin n → Fin n → ℤ) (w : ℕ → ℤ)
    (hsym : ∀ i j, f i j = f j i) :
    (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else w (Nat.dist i.val j.val) * f i j) =
    ∑ d ∈ Icc 1 (n - 1), w d *
      (2 * ∑ i ∈ range (n - d),
        if h1 : i < n then if h2 : i + d < n then f ⟨i, h1⟩ ⟨i + d, h2⟩ else 0 else 0) := by
  have split_ij :
      (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else w (Nat.dist i.val j.val) * f i j) =
      2 * ∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then w (j.val - i.val) * f i j else 0 := by
    have hpart : ∀ i j : Fin n,
        (if i = j then (0 : ℤ) else w (Nat.dist i.val j.val) * f i j) =
        (if i.val < j.val then w (j.val - i.val) * f i j else 0) +
        (if j.val < i.val then w (i.val - j.val) * f i j else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [if_neg hij, if_pos hlt, if_neg (not_lt.mpr hlt.le), add_zero,
            Nat.dist_eq_sub_of_le hlt.le]
        · rw [if_neg hij, if_neg (not_lt.mpr hgt.le), if_pos hgt, zero_add,
            Nat.dist_comm, Nat.dist_eq_sub_of_le hgt.le]
    simp_rw [hpart, sum_add_distrib]
    have hflip :
        (∑ i : Fin n, ∑ j : Fin n, if j.val < i.val then w (i.val - j.val) * f i j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then w (j.val - i.val) * f i j else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [hsym j i]
    rw [hflip, two_mul]
  rw [split_ij]
  have hgroup :
      (∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then w (j.val - i.val) * f i j else 0) =
      ∑ d ∈ Icc 1 (n - 1), w d *
        (∑ i ∈ range (n - d),
          if h1 : i < n then if h2 : i + d < n then f ⟨i, h1⟩ ⟨i + d, h2⟩ else 0 else 0) := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then w (j.val - i.val) * f i j else 0)
        = ∑ i : Fin n, ∑ d ∈ Icc 1 (n - 1),
            if h2 : i.val + d < n then w d * f i ⟨i.val + d, h2⟩ else 0 := by
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_filter]
          have hdite :
              (∑ d ∈ Icc 1 (n - 1), if h2 : i.val + d < n then w d * f i ⟨i.val + d, h2⟩ else 0) =
              ∑ d ∈ (Icc 1 (n - 1)).filter (fun d => i.val + d < n),
                if h2 : i.val + d < n then w d * f i ⟨i.val + d, h2⟩ else 0 := by
            symm
            refine sum_subset (filter_subset _ _) fun d hd hnd => ?_
            rw [mem_filter] at hnd
            exact dif_neg fun h => hnd ⟨hd, h⟩
          rw [hdite]
          refine sum_bij (fun j _ => j.val - i.val) ?_ ?_ ?_ ?_
          · intro j hj
            have hlt := (mem_filter.mp hj).2
            exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), by omega⟩
          · intro j hj k hk he
            have h1 := (mem_filter.mp hj).2
            have h2 := (mem_filter.mp hk).2
            exact Fin.ext (by omega)
          · intro d hd
            obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
            rw [mem_Icc] at hd1
            refine ⟨⟨i.val + d, hd2⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩ <;> dsimp <;> omega
          · intro j hj
            have hlt := (mem_filter.mp hj).2
            have hlt2 : i.val + (j.val - i.val) < n := by omega
            rw [dif_pos hlt2]
            have hfeq : (⟨i.val + (j.val - i.val), hlt2⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
            rw [hfeq]
      _ = ∑ d ∈ Icc 1 (n - 1), ∑ i : Fin n,
            if h2 : i.val + d < n then w d * f i ⟨i.val + d, h2⟩ else 0 := sum_comm
      _ = ∑ d ∈ Icc 1 (n - 1), w d *
            ∑ i ∈ range (n - d),
              if h1 : i < n then if h2 : i + d < n then f ⟨i, h1⟩ ⟨i + d, h2⟩ else 0 else 0 := by
          refine sum_congr rfl fun d hd => ?_
          rw [mul_sum]
          have hdite :
              (∑ i : Fin n, if h2 : i.val + d < n then w d * f i ⟨i.val + d, h2⟩ else 0) =
              ∑ i ∈ (univ : Finset (Fin n)).filter (fun i => i.val + d < n),
                if h2 : i.val + d < n then w d * f i ⟨i.val + d, h2⟩ else 0 := by
            symm
            refine sum_subset (filter_subset _ _) fun i hi hni => ?_
            rw [mem_filter] at hni
            exact dif_neg fun h => hni ⟨hi, h⟩
          rw [hdite]
          refine sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
          · intro i hi
            have := (mem_filter.mp hi).2
            exact mem_range.mpr (by omega)
          · intro i _ k _ he; exact Fin.ext he
          · intro i hi
            rw [mem_range] at hi
            refine ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
          · intro i hi
            have hlt : i.val + d < n := (mem_filter.mp hi).2
            simp [i.isLt, hlt]
  rw [hgroup, mul_sum]
  refine sum_congr rfl fun d _ => by ring

/-- Abel summation on `Icc 1 (n - 1)` when `P 0 = 0` and `P (n - 1) = 0`. -/
private lemma abel_sum_zero_ends {m : ℕ} (hm : 1 ≤ m) (c P : ℕ → ℤ)
    (hP0 : P 0 = 0) (hPm : P m = 0) :
    (∑ d ∈ Icc 1 m, c d * (P d - P (d - 1))) =
      ∑ r ∈ Icc 1 (m - 1), (c r - c (r + 1)) * P r := by
  have hsplit : (∑ d ∈ Icc 1 m, c d * (P d - P (d - 1))) =
      (∑ d ∈ Icc 1 m, c d * P d) - ∑ d ∈ Icc 1 m, c d * P (d - 1) := by
    simp_rw [mul_sub, sum_sub_distrib]
  rw [hsplit]
  have h1 : (∑ d ∈ Icc 1 m, c d * P d) = ∑ r ∈ Icc 1 (m - 1), c r * P r := by
    have hm_eq : Icc 1 m = insert m (Icc 1 (m - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hm_eq, sum_insert (by simp; omega), hPm, mul_zero, zero_add]
  have h2 : (∑ d ∈ Icc 1 m, c d * P (d - 1)) = ∑ r ∈ Icc 1 (m - 1), c (r + 1) * P r := by
    have hshift : (∑ d ∈ Icc 1 m, c d * P (d - 1)) =
        ∑ r ∈ Icc 0 (m - 1), c (r + 1) * P r := by
      refine sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
      · intro d hd; rw [mem_Icc] at hd ⊢; omega
      · intro a ha b hb he; rw [mem_Icc] at ha hb; omega
      · intro r hr; rw [mem_Icc] at hr
        exact ⟨r + 1, mem_Icc.mpr (by omega), by omega⟩
      · intro d hd; rw [mem_Icc] at hd
        rw [Nat.sub_add_cancel hd.1]
    rw [hshift]
    have h0_eq : Icc 0 (m - 1) = insert 0 (Icc 1 (m - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [h0_eq, sum_insert (by simp), hP0, mul_zero, zero_add]
  rw [h1, h2, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => by ring

/-- Exact closed form `3 * ∑_{d=1}^{n-1} 2*(n - d)*(d - 1) = n*(n - 1)*(n - 2)`. -/
private lemma sum_lin_id (n : ℕ) :
    2 * (∑ d ∈ range n, (d : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast; ring

private lemma sum_toeplitz_id_total (n : ℕ) :
    3 * (∑ d ∈ Icc 1 (n - 1), ((d - 1 : ℕ) : ℤ) * (2 * ((n - d : ℕ) : ℤ))) =
      (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  cases n with
  | zero => simp
  | succ m =>
    have hrew :
        (∑ d ∈ Icc 1 m, ((d - 1 : ℕ) : ℤ) * (2 * ((m + 1 - d : ℕ) : ℤ))) =
        2 * ∑ k ∈ range m, (k : ℤ) * ((m - k : ℕ) : ℤ) := by
      rw [mul_sum]
      refine sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
      · intro d hd; rw [mem_Icc] at hd; exact mem_range.mpr (by omega)
      · intro a ha b hb he; rw [mem_Icc] at ha hb; omega
      · intro k hk; rw [mem_range] at hk
        exact ⟨k + 1, mem_Icc.mpr (by omega), by omega⟩
      · intro d hd; rw [mem_Icc] at hd
        have heq : m + 1 - d = m - (d - 1) := by omega
        rw [heq]; ring
    rw [show m + 1 - 1 = m by omega, hrew]
    have hind : ∀ k : ℕ,
        6 * (∑ i ∈ range k, (i : ℤ) * ((k - i : ℕ) : ℤ)) =
          ((k : ℤ) + 1) * (k : ℤ) * ((k : ℤ) - 1) := by
      intro k
      induction k with
      | zero => simp
      | succ r ih =>
        rw [sum_range_succ]
        have hlast : (r : ℤ) * ((r + 1 - r : ℕ) : ℤ) = (r : ℤ) := by simp
        have hstep : ∀ i ∈ range r,
            (i : ℤ) * ((r + 1 - i : ℕ) : ℤ) = (i : ℤ) * ((r - i : ℕ) : ℤ) + (i : ℤ) := by
          intro i hi
          rw [mem_range] at hi
          have hsub : ((r + 1 - i : ℕ) : ℤ) = ((r - i : ℕ) : ℤ) + 1 := by omega
          rw [hsub]; ring
        rw [sum_congr rfl hstep, sum_add_distrib, hlast]
        have hlin := sum_lin_id r
        push_cast at ih hlin ⊢
        linarith
    have hm := hind m
    push_cast at hm ⊢
    linarith

/-- Adjacent row sum difference bound for the identity Toeplitz matrix. -/
private lemma row_id_step_le {n : ℕ} (_hn : 2 ≤ n) (k : ℕ) (hk : k + 1 < n) :
    let a := fun i : Fin n => ∑ j : Fin n, ((toep n id i j - 1 : ℕ) : ℤ)
    a ⟨k + 1, hk⟩ - a ⟨k, by omega⟩ ≤ (n : ℤ) := by
  intro a
  have hrow (i : Fin n) :
      a i = (∑ d ∈ Icc 1 i.val, ((d - 1 : ℕ) : ℤ)) +
            ∑ d ∈ Icc 1 (n - 1 - i.val), ((d - 1 : ℕ) : ℤ) := by
    let w : ℕ → ℤ := fun d => if d = 0 then 0 else ((d - 1 : ℕ) : ℤ)
    have strip (r : ℕ) : ∑ d ∈ Icc 1 r, w d = ∑ d ∈ Icc 1 r, ((d - 1 : ℕ) : ℤ) :=
      sum_congr rfl fun d hd => if_neg (by have := (mem_Icc.mp hd).1; omega)
    rw [← strip, ← strip, ← row_split_int i w rfl]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h; simp [w, toep]
    · have hd : Nat.dist i.val j.val ≠ 0 := by
        intro he; unfold Nat.dist at he; exact h (Fin.ext (by omega))
      simp [w, toep, h, hd]
  rw [hrow ⟨k + 1, hk⟩, hrow ⟨k, by omega⟩]
  dsimp only
  have hleft :
      (∑ d ∈ Icc 1 (k + 1), ((d - 1 : ℕ) : ℤ)) =
      (∑ d ∈ Icc 1 k, ((d - 1 : ℕ) : ℤ)) + (k : ℤ) := by
    have heq : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [heq, sum_insert (by simp)]
    simp [add_comm]
  have hright :
      (∑ d ∈ Icc 1 (n - 1 - k), ((d - 1 : ℕ) : ℤ)) =
      (∑ d ∈ Icc 1 (n - 1 - (k + 1)), ((d - 1 : ℕ) : ℤ)) + ((n - 1 - k - 1 : ℕ) : ℤ) := by
    have heq : Icc 1 (n - 1 - k) = insert (n - 1 - k) (Icc 1 (n - 1 - (k + 1))) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [heq, sum_insert (by simp; omega)]
    ring
  rw [hleft, hright]
  omega

/-- Main core inequality `M3(W_id) ≤ M3(W_t)` for `305 < n`. -/
lemma M3_id_le {n : ℕ} (hn : 305 < n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1))) :
    M3 (fun i j : Fin n => toep n id i j - 1) ≤ M3 (fun i j : Fin n => toep n t i j - 1) := by
  let Wnat (v : ℕ → ℕ) (i j : Fin n) : ℕ := toep n v i j - 1
  let W (v : ℕ → ℕ) (i j : Fin n) : ℤ := (Wnat v i j : ℤ)
  have hsym (v : ℕ → ℕ) (i j : Fin n) : W v i j = W v j i := by
    simp [W, Wnat, toep, Nat.dist_comm i.val j.val, eq_comm]
  have hM3_cast (v : ℕ → ℕ) :
      (M3 (Wnat v) : ℤ) =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
        ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
          ind3 i₁ i₂ i₃ * ind3 j₁ j₂ j₃ * (W v i₁ j₁ * W v i₂ j₂ * W v i₃ j₃) := by
    unfold M3
    push_cast
    refine sum_congr rfl fun i₁ _ => sum_congr rfl fun i₂ _ => sum_congr rfl fun i₃ _ => ?_
    by_cases hi : i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃
    · rw [if_pos hi]
      refine sum_congr rfl fun j₁ _ => sum_congr rfl fun j₂ _ => sum_congr rfl fun j₃ _ => ?_
      by_cases hj : j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃
      · simp [ind3, hi, hj, W]
      · simp [ind3, hi, hj]
    · rw [if_neg hi]
      symm
      refine sum_eq_zero fun j₁ _ => sum_eq_zero fun j₂ _ => sum_eq_zero fun j₃ _ => ?_
      simp [ind3, hi]
  rw [← Int.ofNat_le, hM3_cast id, hM3_cast t,
    M3_int_eq_poly (W id) (hsym id), M3_int_eq_poly (W t) (hsym t)]
  set a : Fin n → ℤ := fun i => ∑ j : Fin n, W id i j
  set b : Fin n → ℤ := fun i => ∑ j : Fin n, W t i j
  set Qa : Fin n → ℤ := fun i => ∑ j : Fin n, (W id i j) ^ 2
  set Qb : Fin n → ℤ := fun i => ∑ j : Fin n, (W t i j) ^ 2
  set Sa : ℤ := ∑ i : Fin n, a i
  set Sb : ℤ := ∑ i : Fin n, b i
  set P2a : ℤ := ∑ i : Fin n, Qa i
  set P2b : ℤ := ∑ i : Fin n, Qb i
  set P3a : ℤ := ∑ i : Fin n, ∑ j : Fin n, (W id i j) ^ 3
  set P3b : ℤ := ∑ i : Fin n, ∑ j : Fin n, (W t i j) ^ 3
  set R2a : ℤ := ∑ i : Fin n, (a i) ^ 2
  set R2b : ℤ := ∑ i : Fin n, (b i) ^ 2
  set R3a : ℤ := ∑ i : Fin n, (a i) ^ 3
  set R3b : ℤ := ∑ i : Fin n, (b i) ^ 3
  set RQa : ℤ := ∑ i : Fin n, a i * Qa i
  set RQb : ℤ := ∑ i : Fin n, b i * Qb i
  set WRRa : ℤ := ∑ i : Fin n, ∑ j : Fin n, W id i j * a i * a j
  set WRRb : ℤ := ∑ i : Fin n, ∑ j : Fin n, W t i j * b i * b j
  -- Helper: split row sum of g(W v i j)
  have hrow_split (v : ℕ → ℕ) (g : ℕ → ℤ) (hg0 : g 0 = 0) (i : Fin n) :
      (∑ j : Fin n, g (Wnat v i j)) =
      (∑ d ∈ Icc 1 i.val, g (v d - 1)) + ∑ d ∈ Icc 1 (n - 1 - i.val), g (v d - 1) := by
    let w : ℕ → ℤ := fun d => if d = 0 then 0 else g (v d - 1)
    have strip (r : ℕ) : ∑ d ∈ Icc 1 r, w d = ∑ d ∈ Icc 1 r, g (v d - 1) :=
      sum_congr rfl fun d hd => if_neg (by have := (mem_Icc.mp hd).1; omega)
    rw [← strip, ← strip, ← row_split_int i w rfl]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h; simp [w, Wnat, toep, hg0]
    · have hd : Nat.dist i.val j.val ≠ 0 := by
        intro he; unfold Nat.dist at he; exact h (Fin.ext (by omega))
      simp [w, Wnat, toep, h, hd]
  -- Entrywise bounds
  have hW_nonneg (v : ℕ → ℕ) (i j : Fin n) : 0 ≤ W v i j := Int.natCast_nonneg _
  have hW_le (v : ℕ → ℕ) (hv : Set.BijOn v (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)))
      (i j : Fin n) : W v i j ≤ (n : ℤ) := by
    dsimp [W, Wnat, toep]
    by_cases h : i = j
    · simp [h]
    · rw [if_neg h]
      have hd : Nat.dist i.val j.val ∈ Set.Icc 1 (n - 1) := by
        rw [Set.mem_Icc]; unfold Nat.dist
        have : i.val ≠ j.val := fun e => h (Fin.ext e)
        constructor <;> omega
      have hle := (hv.mapsTo hd).2
      omega
  have ha_nonneg (i : Fin n) : 0 ≤ a i := sum_nonneg fun j _ => hW_nonneg id i j
  have hb_nonneg (i : Fin n) : 0 ≤ b i := sum_nonneg fun j _ => hW_nonneg t i j
  have ha_le (i : Fin n) : a i ≤ (n : ℤ) ^ 2 := by
    calc
      a i = ∑ j : Fin n, W id i j := rfl
      _ ≤ ∑ _j : Fin n, (n : ℤ) := sum_le_sum fun j _ => hW_le id (Set.bijOn_id _) i j
      _ = (n : ℤ) ^ 2 := by simp [sq]
  have hb_le (i : Fin n) : b i ≤ (n : ℤ) ^ 2 := by
    calc
      b i = ∑ j : Fin n, W t i j := rfl
      _ ≤ ∑ _j : Fin n, (n : ℤ) := sum_le_sum fun j _ => hW_le t ht i j
      _ = (n : ℤ) ^ 2 := by simp [sq]
  have hQb_le (i : Fin n) : Qb i ≤ (n : ℤ) ^ 3 := by
    calc
      Qb i = ∑ j : Fin n, (W t i j) ^ 2 := rfl
      _ ≤ ∑ _j : Fin n, (n : ℤ) ^ 2 := by
        refine sum_le_sum fun j _ => ?_
        have h1 := hW_nonneg t i j
        have h2 := hW_le t ht i j
        nlinarith
      _ = (n : ℤ) ^ 3 := by simp; ring
  -- Row-wise dominance: a i ≤ b i, Qa i ≤ Qb i, P3a ≤ P3b
  have hab (i : Fin n) : a i ≤ b i := by
    change (∑ j : Fin n, ((Wnat id i j : ℕ) : ℤ)) ≤ ∑ j : Fin n, ((Wnat t i j : ℕ) : ℤ)
    rw [hrow_split id (fun x => (x : ℤ)) rfl i, hrow_split t (fun x => (x : ℤ)) rfl i]
    have hmon : Monotone (fun x : ℕ => ((x - 1 : ℕ) : ℤ)) := fun x y hxy => by dsimp only; omega
    exact add_le_add (prefix_compare_int t ht i.val (by omega) _ hmon)
      (prefix_compare_int t ht (n - 1 - i.val) (by omega) _ hmon)
  have hQab (i : Fin n) : Qa i ≤ Qb i := by
    change (∑ j : Fin n, ((Wnat id i j : ℕ) : ℤ) ^ 2) ≤ ∑ j : Fin n, ((Wnat t i j : ℕ) : ℤ) ^ 2
    rw [hrow_split id (fun x => (x : ℤ) ^ 2) (by simp) i,
      hrow_split t (fun x => (x : ℤ) ^ 2) (by simp) i]
    have hmon : Monotone (fun x : ℕ => ((x - 1 : ℕ) : ℤ) ^ 2) := fun x y hxy => by
      dsimp only
      exact pow_le_pow_left₀ (Int.natCast_nonneg _) (by omega) 2
    exact add_le_add (prefix_compare_int t ht i.val (by omega) _ hmon)
      (prefix_compare_int t ht (n - 1 - i.val) (by omega) _ hmon)
  have hP3_le : P3a ≤ P3b := by
    refine sum_le_sum fun i _ => ?_
    change (∑ j : Fin n, ((Wnat id i j : ℕ) : ℤ) ^ 3) ≤ ∑ j : Fin n, ((Wnat t i j : ℕ) : ℤ) ^ 3
    rw [hrow_split id (fun x => (x : ℤ) ^ 3) (by simp) i,
      hrow_split t (fun x => (x : ℤ) ^ 3) (by simp) i]
    have hmon : Monotone (fun x : ℕ => ((x - 1 : ℕ) : ℤ) ^ 3) := fun x y hxy => by
      dsimp only
      exact pow_le_pow_left₀ (Int.natCast_nonneg _) (by omega) 3
    exact add_le_add (prefix_compare_int t ht i.val (by omega) _ hmon)
      (prefix_compare_int t ht (n - 1 - i.val) (by omega) _ hmon)
  have hSa_nonneg : 0 ≤ Sa := sum_nonneg fun i _ => ha_nonneg i
  have hSb_ge : Sa ≤ Sb := sum_le_sum fun i _ => hab i
  have hP2a_nonneg : 0 ≤ P2a := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have hP2_le : P2a ≤ P2b := sum_le_sum fun i _ => hQab i
  have hR3_le : R3a ≤ R3b :=
    sum_le_sum fun i _ => pow_le_pow_left₀ (ha_nonneg i) (hab i) 3
  have hSP2_le : Sa * P2a ≤ Sb * P2b :=
    mul_le_mul hSb_ge hP2_le hP2a_nonneg (le_trans hSa_nonneg hSb_ge)
  -- Quadratic row-sum difference bound
  have hQ_diff (i : Fin n) : Qb i - Qa i ≤ 2 * (n : ℤ) * (b i - a i) := by
    have hQb_eq : Qb i = (∑ d ∈ Icc 1 i.val, ((t d - 1 : ℕ) : ℤ) ^ 2) +
        ∑ d ∈ Icc 1 (n - 1 - i.val), ((t d - 1 : ℕ) : ℤ) ^ 2 :=
      hrow_split t (fun x => (x : ℤ) ^ 2) (by simp) i
    have hQa_eq : Qa i = (∑ d ∈ Icc 1 i.val, ((d - 1 : ℕ) : ℤ) ^ 2) +
        ∑ d ∈ Icc 1 (n - 1 - i.val), ((d - 1 : ℕ) : ℤ) ^ 2 :=
      hrow_split id (fun x => (x : ℤ) ^ 2) (by simp) i
    have hb_eq : b i = (∑ d ∈ Icc 1 i.val, ((t d - 1 : ℕ) : ℤ)) +
        ∑ d ∈ Icc 1 (n - 1 - i.val), ((t d - 1 : ℕ) : ℤ) :=
      hrow_split t (fun x => (x : ℤ)) rfl i
    have ha_eq : a i = (∑ d ∈ Icc 1 i.val, ((d - 1 : ℕ) : ℤ)) +
        ∑ d ∈ Icc 1 (n - 1 - i.val), ((d - 1 : ℕ) : ℤ) :=
      hrow_split id (fun x => (x : ℤ)) rfl i
    rw [hQb_eq, hQa_eq, hb_eq, ha_eq]
    have hL := prefix_sq_diff_le t ht i.val (by omega)
    have hR := prefix_sq_diff_le t ht (n - 1 - i.val) (by omega)
    simp only [sum_sub_distrib] at hL hR
    linarith
  -- Bound 12 * (RQb - RQa) ≤ 36 * n^3 * (Sb - Sa)
  have hRQ_diff : RQb - RQa ≤ 3 * (n : ℤ) ^ 3 * (Sb - Sa) := by
    have hterm (i : Fin n) : b i * Qb i - a i * Qa i ≤ 3 * (n : ℤ) ^ 3 * (b i - a i) := by
      have h1 : b i * Qb i - a i * Qa i = (b i - a i) * Qb i + a i * (Qb i - Qa i) := by ring
      rw [h1]
      have hd : 0 ≤ b i - a i := sub_nonneg.mpr (hab i)
      have hq1 : (b i - a i) * Qb i ≤ (b i - a i) * (n : ℤ) ^ 3 :=
        mul_le_mul_of_nonneg_left (hQb_le i) hd
      have hq2 : a i * (Qb i - Qa i) ≤ (n : ℤ) ^ 2 * (2 * (n : ℤ) * (b i - a i)) := by
        calc
          a i * (Qb i - Qa i) ≤ a i * (2 * (n : ℤ) * (b i - a i)) :=
            mul_le_mul_of_nonneg_left (hQ_diff i) (ha_nonneg i)
          _ ≤ (n : ℤ) ^ 2 * (2 * (n : ℤ) * (b i - a i)) :=
            mul_le_mul_of_nonneg_right (ha_le i) (by positivity)
      linarith
    have hsum := sum_le_sum fun i (_ : i ∈ univ) => hterm i
    simp only [sum_sub_distrib, ← mul_sum] at hsum
    exact hsum
  -- Exact value and lower bound on Sa
  have hS_dist (v : ℕ → ℕ) :
      (∑ i : Fin n, ∑ j : Fin n, W v i j) =
      ∑ d ∈ Icc 1 (n - 1), ((v d - 1 : ℕ) : ℤ) * (2 * ((n - d : ℕ) : ℤ)) := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n, W v i j) =
        ∑ i : Fin n, ∑ j : Fin n,
          if i = j then (0 : ℤ) else ((v (Nat.dist i.val j.val) - 1 : ℕ) : ℤ) * 1 := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst h; simp [W, Wnat, toep]
      · simp [W, Wnat, toep, h]
    rw [h1, sum_toeplitz_by_dist (fun _ _ => (1 : ℤ)) (fun d => ((v d - 1 : ℕ) : ℤ)) (fun _ _ => rfl)]
    refine sum_congr rfl fun d hd => ?_
    congr 1; congr 1
    have hones :
        (∑ i ∈ range (n - d),
          if h1 : i < n then if h2 : i + d < n then (1 : ℤ) else 0 else 0) =
        ∑ _i ∈ range (n - d), (1 : ℤ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [dif_pos (by omega), dif_pos (by omega)]
    rw [hones]; simp
  have hSa_exact : 3 * Sa = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
    change 3 * (∑ i : Fin n, ∑ j : Fin n, W id i j) = _
    rw [hS_dist id]
    exact sum_toeplitz_id_total n
  have hSa_lb : 100 * (n : ℤ) ^ 2 ≤ Sa := by
    have hnZ : (306 : ℤ) ≤ (n : ℤ) := by omega
    nlinarith only [hnZ, hSa_exact]
  -- Prefix sums P r = ∑_{d=1}^r ((t d - 1) - (d - 1))
  let P (r : ℕ) : ℤ := ∑ d ∈ Icc 1 r, (((t d - 1 : ℕ) : ℤ) - ((d - 1 : ℕ) : ℤ))
  have hP0 : P 0 = 0 := by simp [P]
  have hP_nonneg (r : ℕ) (hr : r ≤ n - 1) : 0 ≤ P r := by
    dsimp [P]
    rw [sum_sub_distrib, sub_nonneg]
    exact prefix_compare_int t ht r hr (fun x => ((x - 1 : ℕ) : ℤ)) (fun x y hxy => by dsimp only; omega)
  have hP_top : P (n - 1) = 0 := by
    dsimp [P]
    rw [sum_sub_distrib, sub_eq_zero]
    have himg : (Icc 1 (n - 1)).image t = Icc 1 (n - 1) := by
      ext y
      simp only [mem_image, mem_Icc]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ht.mapsTo hx
      · intro hy; obtain ⟨x, hx, rfl⟩ := ht.surjOn hy; exact ⟨x, hx, rfl⟩
    let g : ℕ → ℤ := fun x => ((x - 1 : ℕ) : ℤ)
    change (∑ d ∈ Icc 1 (n - 1), g (t d)) = ∑ d ∈ Icc 1 (n - 1), g d
    rw [← sum_image (fun x hx y hy h => ht.injOn (mem_Icc.mp hx) (mem_Icc.mp hy) h), himg]
  have hP_step (d : ℕ) (hd : 1 ≤ d) :
      ((t d - 1 : ℕ) : ℤ) - ((d - 1 : ℕ) : ℤ) = P d - P (d - 1) := by
    dsimp [P]
    have heq : Icc 1 d = insert d (Icc 1 (d - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [heq, sum_insert (by simp; omega)]
    ring
  have hDelta_P : Sb - Sa = 2 * ∑ r ∈ Icc 1 (n - 2), P r := by
    change (∑ i : Fin n, ∑ j : Fin n, W t i j) - (∑ i : Fin n, ∑ j : Fin n, W id i j) = _
    rw [hS_dist t, hS_dist id, ← sum_sub_distrib]
    simp only [id_eq]
    have hrew :
        (∑ d ∈ Icc 1 (n - 1),
          (((t d - 1 : ℕ) : ℤ) * (2 * ((n - d : ℕ) : ℤ)) -
            ((d - 1 : ℕ) : ℤ) * (2 * ((n - d : ℕ) : ℤ)))) =
        ∑ d ∈ Icc 1 (n - 1), (2 * ((n - d : ℕ) : ℤ)) * (P d - P (d - 1)) := by
      refine sum_congr rfl fun d hd => ?_
      rw [← hP_step d (mem_Icc.mp hd).1]; ring
    rw [hrew]
    have hab_s := abel_sum_zero_ends (by omega : 1 ≤ n - 1)
      (fun d => 2 * ((n - d : ℕ) : ℤ)) P hP0 hP_top
    rw [hab_s, show n - 1 - 1 = n - 2 by omega, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have hr2 := (mem_Icc.mp hr).2
    have hsub : 2 * ((n - r : ℕ) : ℤ) - 2 * ((n - (r + 1) : ℕ) : ℤ) = 2 := by omega
    rw [hsub]
  -- Bound WRRa - WRRb ≤ n^4 * (Sb - Sa) via Abel summation
  have hWRR_diff : WRRa - WRRb ≤ (n : ℤ) ^ 4 * (Sb - Sa) := by
    have hmono : ∑ i : Fin n, ∑ j : Fin n, W t i j * a i * a j ≤ WRRb := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have h1 := hW_nonneg t i j
      have h2 := ha_nonneg i
      have h3 := ha_nonneg j
      have h4 := hab i
      have h5 := hab j
      have hmul : a i * a j ≤ b i * b j := mul_le_mul h4 h5 h3 (le_trans h2 h4)
      calc
        W t i j * a i * a j = W t i j * (a i * a j) := by ring
        _ ≤ W t i j * (b i * b j) := mul_le_mul_of_nonneg_left hmul h1
        _ = W t i j * b i * b j := by ring
    let c (d : ℕ) : ℤ :=
      2 * ∑ i ∈ range (n - d),
        if h1 : i < n then if h2 : i + d < n then a ⟨i, h1⟩ * a ⟨i + d, h2⟩ else 0 else 0
    have hWRR_dist (v : ℕ → ℕ) :
        (∑ i : Fin n, ∑ j : Fin n, W v i j * a i * a j) =
        ∑ d ∈ Icc 1 (n - 1), ((v d - 1 : ℕ) : ℤ) * c d := by
      have h1 : (∑ i : Fin n, ∑ j : Fin n, W v i j * a i * a j) =
          ∑ i : Fin n, ∑ j : Fin n,
            if i = j then (0 : ℤ)
            else ((v (Nat.dist i.val j.val) - 1 : ℕ) : ℤ) * (a i * a j) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        by_cases h : i = j
        · subst h; simp [W, Wnat, toep]
        · simp [W, Wnat, toep, h, mul_assoc]
      rw [h1, sum_toeplitz_by_dist (fun i j => a i * a j) (fun d => ((v d - 1 : ℕ) : ℤ))
        (fun i j => mul_comm _ _)]
    have hE :
        WRRa - (∑ i : Fin n, ∑ j : Fin n, W t i j * a i * a j) =
        ∑ r ∈ Icc 1 (n - 2), (c (r + 1) - c r) * P r := by
      dsimp only [WRRa]
      rw [hWRR_dist id, hWRR_dist t, ← sum_sub_distrib]
      simp only [id_eq]
      have hrew :
          (∑ d ∈ Icc 1 (n - 1),
            (((d - 1 : ℕ) : ℤ) * c d - ((t d - 1 : ℕ) : ℤ) * c d)) =
          -(∑ d ∈ Icc 1 (n - 1), c d * (P d - P (d - 1))) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun d hd => ?_
        rw [← hP_step d (mem_Icc.mp hd).1]; ring
      rw [hrew, abel_sum_zero_ends (by omega : 1 ≤ n - 1) c P hP0 hP_top,
        show n - 1 - 1 = n - 2 by omega, ← sum_neg_distrib]
      refine sum_congr rfl fun r _ => by ring
    have hc_diff (r : ℕ) (hr : r ∈ Icc 1 (n - 2)) : c (r + 1) - c r ≤ 2 * (n : ℤ) ^ 4 := by
      have hr1 := (mem_Icc.mp hr).1
      have hr2 := (mem_Icc.mp hr).2
      have hsub : n - r = (n - (r + 1)) + 1 := by omega
      dsimp only [c]
      rw [hsub, sum_range_succ]
      have hlast_nn : 0 ≤ (if h1 : n - (r + 1) < n then
          if h2 : n - (r + 1) + r < n then
            a ⟨n - (r + 1), h1⟩ * a ⟨n - (r + 1) + r, h2⟩ else 0 else 0) := by
        split_ifs
        · exact mul_nonneg (ha_nonneg _) (ha_nonneg _)
        · exact le_rfl
        · exact le_rfl
      have hdiff_le :
          (∑ i ∈ range (n - (r + 1)),
            if h1 : i < n then if h2 : i + (r + 1) < n then
              a ⟨i, h1⟩ * a ⟨i + (r + 1), h2⟩ else 0 else 0) -
          (∑ i ∈ range (n - (r + 1)),
            if h1 : i < n then if h2 : i + r < n then
              a ⟨i, h1⟩ * a ⟨i + r, h2⟩ else 0 else 0) ≤ (n : ℤ) ^ 4 := by
        rw [← sum_sub_distrib]
        calc
          _ ≤ ∑ _i ∈ range (n - (r + 1)), (n : ℤ) ^ 3 := by
            refine sum_le_sum fun i hi => ?_
            rw [mem_range] at hi
            have hi1 : i < n := by omega
            have hi2 : i + (r + 1) < n := by omega
            have hi3 : i + r < n := by omega
            simp only [dif_pos hi1, dif_pos hi2, dif_pos hi3]
            have hstep : a ⟨i + (r + 1), hi2⟩ - a ⟨i + r, hi3⟩ ≤ (n : ℤ) :=
              row_id_step_le (by omega) (i + r) hi2
            have ha1 := ha_nonneg ⟨i, hi1⟩
            have ha2 := ha_le ⟨i, hi1⟩
            calc
              a ⟨i, hi1⟩ * a ⟨i + (r + 1), hi2⟩ - a ⟨i, hi1⟩ * a ⟨i + r, hi3⟩
                = a ⟨i, hi1⟩ * (a ⟨i + (r + 1), hi2⟩ - a ⟨i + r, hi3⟩) := by ring
              _ ≤ a ⟨i, hi1⟩ * (n : ℤ) := mul_le_mul_of_nonneg_left hstep ha1
              _ ≤ (n : ℤ) ^ 2 * (n : ℤ) := mul_le_mul_of_nonneg_right ha2 (by omega)
              _ = (n : ℤ) ^ 3 := by ring
          _ = ((n - (r + 1) : ℕ) : ℤ) * (n : ℤ) ^ 3 := by simp
          _ ≤ (n : ℤ) * (n : ℤ) ^ 3 := by
            exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
          _ = (n : ℤ) ^ 4 := by ring
      linarith
    have hsum_E :
        ∑ r ∈ Icc 1 (n - 2), (c (r + 1) - c r) * P r ≤
        (n : ℤ) ^ 4 * (Sb - Sa) := by
      rw [hDelta_P]
      calc
        ∑ r ∈ Icc 1 (n - 2), (c (r + 1) - c r) * P r
          ≤ ∑ r ∈ Icc 1 (n - 2), (2 * (n : ℤ) ^ 4) * P r := by
            refine sum_le_sum fun r hr => ?_
            exact mul_le_mul_of_nonneg_right (hc_diff r hr)
              (hP_nonneg r (by have := (mem_Icc.mp hr).2; omega))
        _ = (n : ℤ) ^ 4 * (2 * ∑ r ∈ Icc 1 (n - 2), P r) := by
            rw [← mul_sum]; ring
    linarith only [hmono, hE, hsum_E]
  -- Leading positive gain: (Sb^3 - Sa^3) - 6*(Sb*R2b - Sa*R2a) ≥ Sa^2 * (Sb - Sa)
  have hR2b_le : R2b ≤ (n : ℤ) ^ 2 * Sb := by
    calc
      R2b = ∑ i : Fin n, b i * b i := by refine sum_congr rfl fun i _ => sq _
      _ ≤ ∑ i : Fin n, (n : ℤ) ^ 2 * b i :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb_le i) (hb_nonneg i)
      _ = (n : ℤ) ^ 2 * Sb := by rw [← mul_sum]
  have hR2_diff : R2b - R2a ≤ 2 * (n : ℤ) ^ 2 * (Sb - Sa) := by
    have h : R2b - R2a = ∑ i : Fin n, (b i - a i) * (b i + a i) := by
      dsimp only [R2b, R2a]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => by ring
    rw [h]
    calc
      ∑ i : Fin n, (b i - a i) * (b i + a i)
        ≤ ∑ i : Fin n, (b i - a i) * (2 * (n : ℤ) ^ 2) := by
          refine sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (by linarith only [hb_le i, ha_le i]) (sub_nonneg.mpr (hab i))
      _ = 2 * (n : ℤ) ^ 2 * (Sb - Sa) := by
          rw [← sum_mul, sum_sub_distrib]; ring
  have hSR2_diff : Sb * R2b - Sa * R2a ≤ (n : ℤ) ^ 2 * (Sb + 2 * Sa) * (Sb - Sa) := by
    have hsplit : Sb * R2b - Sa * R2a = (Sb - Sa) * R2b + Sa * (R2b - R2a) := by ring
    rw [hsplit]
    have h1 : (Sb - Sa) * R2b ≤ (Sb - Sa) * ((n : ℤ) ^ 2 * Sb) :=
      mul_le_mul_of_nonneg_left hR2b_le (sub_nonneg.mpr hSb_ge)
    have h2 : Sa * (R2b - R2a) ≤ Sa * (2 * (n : ℤ) ^ 2 * (Sb - Sa)) :=
      mul_le_mul_of_nonneg_left hR2_diff hSa_nonneg
    linarith only [h1, h2]
  have hlead :
      (Sb ^ 3 - Sa ^ 3) - 6 * (Sb * R2b - Sa * R2a) ≥ Sa ^ 2 * (Sb - Sa) := by
    have hcube : Sb ^ 3 - Sa ^ 3 = (Sb - Sa) * (Sb ^ 2 + Sb * Sa + Sa ^ 2) := by ring
    have hcoeff : 6 * (n : ℤ) ^ 2 * (Sb + 2 * Sa) + Sa ^ 2 ≤ Sb ^ 2 + Sb * Sa + Sa ^ 2 := by
      nlinarith only [hSa_lb, hSb_ge, hSa_nonneg]
    have hmul : (6 * (n : ℤ) ^ 2 * (Sb + 2 * Sa) + Sa ^ 2) * (Sb - Sa) ≤
        (Sb ^ 2 + Sb * Sa + Sa ^ 2) * (Sb - Sa) :=
      mul_le_mul_of_nonneg_right hcoeff (sub_nonneg.mpr hSb_ge)
    linarith only [hcube, hSR2_diff, hmul]
  -- Combine all 7 terms!
  have hbig : 6 * (n : ℤ) ^ 4 + 36 * (n : ℤ) ^ 3 ≤ Sa ^ 2 := by
    have hnZ : (306 : ℤ) ≤ (n : ℤ) := by omega
    have h1 : 100 * (n : ℤ) ^ 2 ≤ Sa := hSa_lb
    have h2 : 10000 * (n : ℤ) ^ 4 ≤ Sa ^ 2 := by
      have hsq : (100 * (n : ℤ) ^ 2) * (100 * (n : ℤ) ^ 2) ≤ Sa * Sa :=
        mul_le_mul h1 h1 (by positivity) (le_trans (by positivity) h1)
      have hl : (100 * (n : ℤ) ^ 2) * (100 * (n : ℤ) ^ 2) = 10000 * (n : ℤ) ^ 4 := by ring
      have hr : Sa * Sa = Sa ^ 2 := by ring
      linarith only [hsq, hl, hr]
    have h3 : 36 * (n : ℤ) ^ 3 ≤ (n : ℤ) ^ 4 := by
      have hmul : (36 : ℤ) * (n : ℤ) ^ 3 ≤ (n : ℤ) * (n : ℤ) ^ 3 :=
        mul_le_mul_of_nonneg_right (by omega) (by positivity)
      have hr : (n : ℤ) * (n : ℤ) ^ 3 = (n : ℤ) ^ 4 := by ring
      linarith only [hmul, hr]
    have h4 : 0 ≤ (n : ℤ) ^ 4 := by positivity
    linarith only [h2, h3, h4]
  have hcomb : (6 * (n : ℤ) ^ 4 + 36 * (n : ℤ) ^ 3) * (Sb - Sa) ≤ Sa ^ 2 * (Sb - Sa) :=
    mul_le_mul_of_nonneg_right hbig (sub_nonneg.mpr hSb_ge)
  linarith only [hlead, hR3_le, hSP2_le, hWRR_diff, hRQ_diff, hP3_le, hcomb]

end OMA.P_oeis_a374140_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a374140_R1_H2_R1_H2_R1.H1 := by
  intro n hn t ht
  dsimp only
  have hpos : 0 < n * (n - 1) * (n - 2) * 6 := by
    have h1 : 0 < n := by omega
    have h2 : 0 < n - 1 := by omega
    have h3 : 0 < n - 2 := by omega
    positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  have hL := OMA.P_oeis_a374140_R1_H2_R1_H2_R1_H1.mass_eq_M3
    (fun i j : Fin n => OMA.S_oeis_a374140.toep n id i j - 1)
  have hR := OMA.P_oeis_a374140_R1_H2_R1_H2_R1_H1.mass_eq_M3
    (fun i j : Fin n => OMA.S_oeis_a374140.toep n t i j - 1)
  have hmul_assoc : ∀ x : ℕ, n * (n - 1) * (n - 2) * 6 * x = n * (n - 1) * (n - 2) * (6 * x) :=
    fun _ => by ring
  rw [hmul_assoc, hmul_assoc, hL, hR]
  exact Nat.mul_le_mul_left _ (OMA.P_oeis_a374140_R1_H2_R1_H2_R1_H1.M3_id_le hn t ht)
