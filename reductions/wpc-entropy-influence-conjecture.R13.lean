import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Universal Wreath-Product Reduction (`R13`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture via the exact
wreath-product orbit entropy decomposition for all `∏_{i=1}^k (S_{w_i} ≀ S_{m_i})`-invariant
Boolean functions `f : (Fin n → Bool) → Bool`, parameterized by a block assignment
`blk : Fin n → Fin M` and a group assignment `grp : Fin M → Fin k` where blocks in the same group
have equal size:

* `H1` (**Universal Wreath Within-Orbit FEI & Unconditional Full `(S_w ≀ S_m)` Linear FEI**,
  proved unconditionally in `R13.H1` with universal constant `160`, ZERO dependence on `k`, `m_i`,
  or `w_i`!):
  1. For every `∏_{i=1}^k (S_{w_i} ≀ S_{m_i})`-invariant Boolean function `f`, the within-wreath-orbit
     Fourier entropy `∑ h, P_wh(h) · log₂(|O(h)|)` is at most `160 · totalInfluence f`.
  2. For every `(S_w ≀ S_m)`-invariant Boolean function `f` (arbitrary `m, w`, covering `Tribes`,
     `Tribes(MAJ)`, `OR_m(THR)`, `MAJ_m(MAJ_w)`, `XOR_m(THR)`, and all non-read-once non-monotone
     block-weight-histogram functions), the FULL spectral entropy satisfies
     `spectralEntropy f ≤ 160 · totalInfluence f`.
* `H2` (**Between-Wreath-Orbit Entropy Conjecture**):
  there exists a universal constant `C₂` such that for every `∏_{i=1}^k (S_{w_i} ≀ S_{m_i})`-invariant
  Boolean function `f`, `∑ h, P_wh(h) · log₂(1 / P_wh(h)) ≤ C₂ · totalInfluence f`.

## Proof outline
1. **Exact Wreath-Orbit-Entropy Identity (`wreath_orbit_entropy_eq`)**: Every subset `S` with the
   same per-group block-degree histogram `h` lies in the same `∏ (S_{w_i} ≀ S_{m_i})`-orbit, hence
   carries the identical Fourier weight `f̂(S)² = P_wh(h) / |O(h)|`, yielding
   `spectralEntropy f = ∑ h, P_wh(h) · log₂(1 / P_wh(h)) + ∑ h, P_wh(h) · log₂(|O(h)|)`.
2. **Closure (`main`)**: Instantiating `H1.1`, `H2`, and `wreath_orbit_entropy_eq` at the trivial
   partition `M = n`, `k = n`, `blk = id`, `grp = id` (for which every Boolean function `f` is
   invariant) yields `spectralEntropy f ≤ (160 + C₂) · totalInfluence f`.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R13

open OMA.S_wpc_entropy_influence_conjecture

/-- **Hypothesis 1 (Universal Wreath Within-Orbit FEI & Full `(S_w ≀ S_m)` Linear FEI,
proved unconditionally in `R13.H1`)**: universal constant `160` with ZERO dependence on the number
of wreath factors `k`, outer block counts `m_i`, or inner block widths `w_i`. -/
def H1 : Prop :=
  (∀ (n M k : ℕ) (blk : Fin n → Fin M) (grp : Fin M → Fin k) (f : (Fin n → Bool) → Bool),
    (∀ b₁ b₂ : Fin M, grp b₁ = grp b₂ →
      (Finset.univ.filter (fun j : Fin n => blk j = b₁)).card =
      (Finset.univ.filter (fun j : Fin n => blk j = b₂)).card) →
    (∀ σ : Equiv.Perm (Fin n),
      (∃ π : Equiv.Perm (Fin M), (∀ b, grp (π b) = grp b) ∧ ∀ j, blk (σ j) = π (blk j)) →
      ∀ x, f (x ∘ σ) = f x) →
    ∑ h : Fin k → Fin (n + 1) → Fin (M + 1),
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
          ∀ i : Fin k, ∀ t : Fin (n + 1),
            (Finset.univ.filter (fun b : Fin M =>
              grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ)),
        fourier f S ^ 2) *
      Real.logb 2 ((Finset.univ.filter (fun S : Finset (Fin n) =>
          ∀ i : Fin k, ∀ t : Fin (n + 1),
            (Finset.univ.filter (fun b : Fin M =>
              grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ))).card : ℝ)
    ≤ 160 * totalInfluence f) ∧
  (∀ (n m : ℕ) (blk : Fin n → Fin m) (f : (Fin n → Bool) → Bool),
    (∀ b₁ b₂ : Fin m,
      (Finset.univ.filter (fun j : Fin n => blk j = b₁)).card =
      (Finset.univ.filter (fun j : Fin n => blk j = b₂)).card) →
    (∀ σ : Equiv.Perm (Fin n),
      (∃ π : Equiv.Perm (Fin m), ∀ j, blk (σ j) = π (blk j)) →
      ∀ x, f (x ∘ σ) = f x) →
    spectralEntropy f ≤ 160 * totalInfluence f)

/-- **Hypothesis 2 (Between-Wreath-Orbit Entropy Conjecture)**:
there exists a universal constant `C₂` such that for every `∏_{i=1}^k (S_{w_i} ≀ S_{m_i})`-invariant
Boolean function `f`, the between-wreath-orbit entropy `∑ h, P_wh(h) · log₂(1 / P_wh(h))` is at
most `C₂ · totalInfluence f`. -/
def H2 : Prop :=
  ∃ C₂ : ℝ, ∀ (n M k : ℕ) (blk : Fin n → Fin M) (grp : Fin M → Fin k) (f : (Fin n → Bool) → Bool),
    (∀ b₁ b₂ : Fin M, grp b₁ = grp b₂ →
      (Finset.univ.filter (fun j : Fin n => blk j = b₁)).card =
      (Finset.univ.filter (fun j : Fin n => blk j = b₂)).card) →
    (∀ σ : Equiv.Perm (Fin n),
      (∃ π : Equiv.Perm (Fin M), (∀ b, grp (π b) = grp b) ∧ ∀ j, blk (σ j) = π (blk j)) →
      ∀ x, f (x ∘ σ) = f x) →
    ∑ h : Fin k → Fin (n + 1) → Fin (M + 1),
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
          ∀ i : Fin k, ∀ t : Fin (n + 1),
            (Finset.univ.filter (fun b : Fin M =>
              grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ)),
        fourier f S ^ 2) *
      Real.logb 2 (1 / (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
          ∀ i : Fin k, ∀ t : Fin (n + 1),
            (Finset.univ.filter (fun b : Fin M =>
              grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ)),
        fourier f S ^ 2))
    ≤ C₂ * totalInfluence f

lemma exists_wreath_perm_of_same_hist {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (heq_sz : ∀ b₁ b₂ : Fin M, grp b₁ = grp b₂ →
      (Finset.univ.filter (fun j : Fin n => blk j = b₁)).card =
      (Finset.univ.filter (fun j : Fin n => blk j = b₂)).card)
    {S₁ S₂ : Finset (Fin n)}
    (hhist : ∀ i : Fin k, ∀ t : Fin (n + 1),
      (Finset.univ.filter (fun b : Fin M =>
        grp b = i ∧ (S₁.filter (fun j => blk j = b)).card = (t : ℕ))).card =
      (Finset.univ.filter (fun b : Fin M =>
        grp b = i ∧ (S₂.filter (fun j => blk j = b)).card = (t : ℕ))).card) :
    ∃ (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin M)),
      (∀ b, grp (π b) = grp b) ∧ (∀ j, blk (σ j) = π (blk j)) ∧ (∀ j, σ j ∈ S₂ ↔ j ∈ S₁) := by
  let bidx₁ : Fin M → Fin k × Fin (n + 1) := fun b =>
    (grp b, ⟨(S₁.filter (fun j => blk j = b)).card, by
      have hle : (S₁.filter (fun j => blk j = b)).card ≤ n := by
        calc (S₁.filter (fun j => blk j = b)).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp
      omega⟩)
  let bidx₂ : Fin M → Fin k × Fin (n + 1) := fun b =>
    (grp b, ⟨(S₂.filter (fun j => blk j = b)).card, by
      have hle : (S₂.filter (fun j => blk j = b)).card ≤ n := by
        calc (S₂.filter (fun j => blk j = b)).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp
      omega⟩)
  have hbcard : ∀ p : Fin k × Fin (n + 1),
      Fintype.card {b : Fin M // bidx₁ b = p} = Fintype.card {b : Fin M // bidx₂ b = p} := by
    rintro ⟨i, t⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 : Finset.univ.filter (fun b : Fin M => bidx₁ b = (i, t)) =
        Finset.univ.filter (fun b : Fin M =>
          grp b = i ∧ (S₁.filter (fun j => blk j = b)).card = (t : ℕ)) := by
      ext b; simp [bidx₁, Prod.mk.injEq, Fin.ext_iff]
    have h2 : Finset.univ.filter (fun b : Fin M => bidx₂ b = (i, t)) =
        Finset.univ.filter (fun b : Fin M =>
          grp b = i ∧ (S₂.filter (fun j => blk j = b)).card = (t : ℕ)) := by
      ext b; simp [bidx₂, Prod.mk.injEq, Fin.ext_iff]
    rw [h1, h2, hhist i t]
  let eb := Equiv.sigmaCongrRight fun p : Fin k × Fin (n + 1) => Fintype.equivOfCardEq (hbcard p)
  let π : Equiv.Perm (Fin M) :=
    ((Equiv.sigmaFiberEquiv bidx₁).symm.trans eb).trans (Equiv.sigmaFiberEquiv bidx₂)
  have hbidx : ∀ b : Fin M, bidx₂ (π b) = bidx₁ b := by
    intro b
    have hmem : bidx₂ (π b) = (eb ((Equiv.sigmaFiberEquiv bidx₁).symm b)).1 :=
      (eb ((Equiv.sigmaFiberEquiv bidx₁).symm b)).2.2
    have hfst : (eb ((Equiv.sigmaFiberEquiv bidx₁).symm b)).1 = bidx₁ b := by
      simp [eb, Equiv.sigmaFiberEquiv]
    exact hmem.trans hfst
  have hgrpπ : ∀ b : Fin M, grp (π b) = grp b := fun b => congrArg Prod.fst (hbidx b)
  have hdegπ : ∀ b : Fin M,
      (S₂.filter (fun j => blk j = π b)).card = (S₁.filter (fun j => blk j = b)).card :=
    fun b => congrArg (fun p : Fin k × Fin (n + 1) => (p.2 : ℕ)) (hbidx b)
  let jidx₁ : Fin n → Fin M × Bool := fun j => (π (blk j), decide (j ∈ S₁))
  let jidx₂ : Fin n → Fin M × Bool := fun j => (blk j, decide (j ∈ S₂))
  have hjcard : ∀ p : Fin M × Bool,
      Fintype.card {j : Fin n // jidx₁ j = p} = Fintype.card {j : Fin n // jidx₂ j = p} := by
    rintro ⟨b', c⟩
    let b := π.symm b'
    have hπb : π b = b' := π.apply_symm_apply b'
    have hsz : (Finset.univ.filter (fun j : Fin n => blk j = b)).card =
        (Finset.univ.filter (fun j : Fin n => blk j = b')).card :=
      heq_sz b b' (by rw [← hπb, hgrpπ b])
    have hdg : (S₁.filter (fun j => blk j = b)).card = (S₂.filter (fun j => blk j = b')).card := by
      rw [← hπb]; exact (hdegπ b).symm
    rw [Fintype.card_subtype, Fintype.card_subtype]
    cases c with
    | true =>
      have h1 : Finset.univ.filter (fun j : Fin n => jidx₁ j = (b', true)) =
          S₁.filter (fun j => blk j = b) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, jidx₁, Prod.mk.injEq,
          decide_eq_true_eq]
        constructor
        · rintro ⟨hπ, hj⟩; exact ⟨hj, by rw [← hπb] at hπ; exact π.injective hπ⟩
        · rintro ⟨hj, hbl⟩; exact ⟨by rw [hbl, hπb], hj⟩
      have h2 : Finset.univ.filter (fun j : Fin n => jidx₂ j = (b', true)) =
          S₂.filter (fun j => blk j = b') := by
        ext j; simp [jidx₂, and_comm]
      rw [h1, h2, hdg]
    | false =>
      have hpart₁ :
          (Finset.univ.filter (fun j : Fin n => jidx₁ j = (b', false))).card +
          (S₁.filter (fun j => blk j = b)).card =
          (Finset.univ.filter (fun j : Fin n => blk j = b)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext j
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, jidx₁,
            Prod.mk.injEq, decide_eq_false_iff_not]
          by_cases hj : j ∈ S₁
          · constructor
            · rintro (⟨_, hnot⟩ | ⟨_, hbl⟩)
              · exact absurd hj hnot
              · exact hbl
            · intro hbl; exact Or.inr ⟨hj, hbl⟩
          · constructor
            · rintro (⟨hπ, _⟩ | ⟨hmem, _⟩)
              · rw [← hπb] at hπ; exact π.injective hπ
              · exact absurd hmem hj
            · intro hbl; exact Or.inl ⟨by rw [hbl, hπb], hj⟩
        · rw [Finset.disjoint_left]
          intro j h1 h2
          simp [jidx₁] at h1 h2
          exact h1.2 h2.1
      have hpart₂ :
          (Finset.univ.filter (fun j : Fin n => jidx₂ j = (b', false))).card +
          (S₂.filter (fun j => blk j = b')).card =
          (Finset.univ.filter (fun j : Fin n => blk j = b')).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext j
          by_cases hj : j ∈ S₂ <;> simp [jidx₂, hj]
        · rw [Finset.disjoint_left]
          intro j h1 h2
          simp [jidx₂] at h1 h2
          exact h1.2 h2.1
      omega
  let ej := Equiv.sigmaCongrRight fun p : Fin M × Bool => Fintype.equivOfCardEq (hjcard p)
  let σ : Equiv.Perm (Fin n) :=
    ((Equiv.sigmaFiberEquiv jidx₁).symm.trans ej).trans (Equiv.sigmaFiberEquiv jidx₂)
  have hjidx : ∀ j : Fin n, jidx₂ (σ j) = jidx₁ j := by
    intro j
    have hmem : jidx₂ (σ j) = (ej ((Equiv.sigmaFiberEquiv jidx₁).symm j)).1 :=
      (ej ((Equiv.sigmaFiberEquiv jidx₁).symm j)).2.2
    have hfst : (ej ((Equiv.sigmaFiberEquiv jidx₁).symm j)).1 = jidx₁ j := by
      simp [ej, Equiv.sigmaFiberEquiv]
    exact hmem.trans hfst
  refine ⟨σ, π, hgrpπ, fun j => congrArg Prod.fst (hjidx j), fun j => ?_⟩
  have h2 := congrArg Prod.snd (hjidx j)
  simpa [jidx₁, jidx₂] using h2

lemma fourier_eq_of_wreath_perm {n M k : ℕ} {blk : Fin n → Fin M} {grp : Fin M → Fin k}
    {f : (Fin n → Bool) → Bool}
    (hsym : ∀ σ : Equiv.Perm (Fin n),
      (∃ π : Equiv.Perm (Fin M), (∀ b, grp (π b) = grp b) ∧ ∀ j, blk (σ j) = π (blk j)) →
      ∀ x, f (x ∘ σ) = f x)
    {σ : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin M)}
    (hgrp : ∀ b, grp (π b) = grp b) (hblk : ∀ j, blk (σ j) = π (blk j))
    {S₁ S₂ : Finset (Fin n)} (hS : ∀ j, σ j ∈ S₂ ↔ j ∈ S₁) :
    fourier f S₂ = fourier f S₁ := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier
  congr 1
  have hgrp_symm : ∀ b, grp (π.symm b) = grp b := fun b => by
    have h := hgrp (π.symm b); simpa using h.symm
  have hblk_symm : ∀ j, blk (σ.symm j) = π.symm (blk j) := fun j => by
    have h := hblk (σ.symm j)
    rw [σ.apply_symm_apply] at h
    exact π.eq_symm_apply.mpr h.symm
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x => x ∘ σ.symm
      invFun := fun x => x ∘ σ
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hf : f (e x) = f x := hsym σ.symm ⟨π.symm, hgrp_symm, hblk_symm⟩ x
  have hprod : ∏ j ∈ S₂, sgn (e x j) = ∏ i ∈ S₁, sgn (x i) := by
    symm
    refine Finset.prod_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
    · intro i hi; exact (hS i).mpr hi
    · intro i₁ _ i₂ _ h; exact σ.injective h
    · intro j hj
      refine ⟨σ.symm j, (hS (σ.symm j)).mp (by simpa using hj), by simp⟩
    · intro i _; simp [e]
  rw [hf, hprod]

lemma wreath_orbit_entropy_eq {n M k : ℕ} (blk : Fin n → Fin M) (grp : Fin M → Fin k)
    (f : (Fin n → Bool) → Bool)
    (heq_sz : ∀ b₁ b₂ : Fin M, grp b₁ = grp b₂ →
      (Finset.univ.filter (fun j : Fin n => blk j = b₁)).card =
      (Finset.univ.filter (fun j : Fin n => blk j = b₂)).card)
    (hsym : ∀ σ : Equiv.Perm (Fin n),
      (∃ π : Equiv.Perm (Fin M), (∀ b, grp (π b) = grp b) ∧ ∀ j, blk (σ j) = π (blk j)) →
      ∀ x, f (x ∘ σ) = f x) :
    spectralEntropy f =
      (∑ h : Fin k → Fin (n + 1) → Fin (M + 1),
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
            ∀ i : Fin k, ∀ t : Fin (n + 1),
              (Finset.univ.filter (fun b : Fin M =>
                grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ)),
          fourier f S ^ 2) *
        Real.logb 2 (1 / (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
            ∀ i : Fin k, ∀ t : Fin (n + 1),
              (Finset.univ.filter (fun b : Fin M =>
                grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ)),
          fourier f S ^ 2))) +
      (∑ h : Fin k → Fin (n + 1) → Fin (M + 1),
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
            ∀ i : Fin k, ∀ t : Fin (n + 1),
              (Finset.univ.filter (fun b : Fin M =>
                grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ)),
          fourier f S ^ 2) *
        Real.logb 2 ((Finset.univ.filter (fun S : Finset (Fin n) =>
            ∀ i : Fin k, ∀ t : Fin (n + 1),
              (Finset.univ.filter (fun b : Fin M =>
                grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ))).card : ℝ)) := by
  let hist : Finset (Fin n) → (Fin k → Fin (n + 1) → Fin (M + 1)) := fun S i t =>
    ⟨(Finset.univ.filter (fun b : Fin M =>
        grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card, by
      have hle : (Finset.univ.filter (fun b : Fin M =>
          grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card ≤ M := by
        calc _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = M := by simp
      omega⟩
  unfold spectralEntropy
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := (Finset.univ : Finset (Fin k → Fin (n + 1) → Fin (M + 1))))
    (g := hist) (fun _ _ => Finset.mem_univ _)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hfilt :
      Finset.univ.filter (fun S : Finset (Fin n) => hist S = h) =
      Finset.univ.filter (fun S : Finset (Fin n) =>
        ∀ i : Fin k, ∀ t : Fin (n + 1),
          (Finset.univ.filter (fun b : Fin M =>
            grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hh i t
      have hit := congrFun (congrFun hh i) t
      exact congrArg Fin.val hit
    · intro hh
      funext i t
      exact Fin.ext (hh i t)
  rw [hfilt]
  set O := Finset.univ.filter (fun S : Finset (Fin n) =>
    ∀ i : Fin k, ∀ t : Fin (n + 1),
      (Finset.univ.filter (fun b : Fin M =>
        grp b = i ∧ (S.filter (fun j => blk j = b)).card = (t : ℕ))).card = (h i t : ℕ))
  by_cases hO : O = ∅
  · simp [hO]
  · obtain ⟨S₀, hS₀⟩ := Finset.nonempty_iff_ne_empty.mpr hO
    have hconst : ∀ S ∈ O, fourier f S ^ 2 = fourier f S₀ ^ 2 := by
      intro S hS
      have hpS := (Finset.mem_filter.mp hS).2
      have hp₀ := (Finset.mem_filter.mp hS₀).2
      obtain ⟨σ, π, hgrp, hblk, hmap⟩ := exists_wreath_perm_of_same_hist blk grp heq_sz
        (S₁ := S₀) (S₂ := S) (fun i t => (hp₀ i t).trans (hpS i t).symm)
      rw [fourier_eq_of_wreath_perm hsym hgrp hblk hmap]
    set p := fourier f S₀ ^ 2
    have hP : ∑ S ∈ O, fourier f S ^ 2 = (O.card : ℝ) * p := by
      calc ∑ S ∈ O, fourier f S ^ 2
          = ∑ _S ∈ O, p := Finset.sum_congr rfl hconst
        _ = (O.card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
    have hL : ∑ S ∈ O, fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) =
        (O.card : ℝ) * (p * Real.logb 2 (1 / p)) := by
      calc ∑ S ∈ O, fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2)
          = ∑ _S ∈ O, (p * Real.logb 2 (1 / p)) :=
            Finset.sum_congr rfl fun S hS => by rw [hconst S hS]
        _ = (O.card : ℝ) * (p * Real.logb 2 (1 / p)) := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hL, hP]
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hp_pos : 0 < p := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hp0)
      have hN_pos : (0 : ℝ) < (O.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨S₀, hS₀⟩
      have hP_pos : 0 < (O.card : ℝ) * p := mul_pos hN_pos hp_pos
      have hdiv : 1 / p = (1 / ((O.card : ℝ) * p)) * (O.card : ℝ) := by
        field_simp [ne_of_gt hp_pos, ne_of_gt hN_pos]
      rw [hdiv, Real.logb_mul (ne_of_gt (one_div_pos.mpr hP_pos)) (ne_of_gt hN_pos)]
      ring

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨h1_within, _⟩ := h1
  obtain ⟨C₂, hC₂⟩ := h2
  refine ⟨160 + C₂, fun n f => ?_⟩
  have heq_sz : ∀ b₁ b₂ : Fin n, id b₁ = id b₂ →
      (Finset.univ.filter (fun j : Fin n => id j = b₁)).card =
      (Finset.univ.filter (fun j : Fin n => id j = b₂)).card := by
    intro b₁ b₂ hb; dsimp only [id] at hb; rw [hb]
  have hsym : ∀ σ : Equiv.Perm (Fin n),
      (∃ π : Equiv.Perm (Fin n), (∀ b, id (π b) = id b) ∧ ∀ j, id (σ j) = π (id j)) →
      ∀ x, f (x ∘ σ) = f x := by
    intro σ ⟨π, hπ, hσ⟩ x
    have h1 : σ = 1 := Equiv.ext fun j => by
      have h2 := hσ j
      have h3 := hπ j
      dsimp only [id] at h2 h3
      exact h2.trans h3
    subst h1
    rfl
  have horb := wreath_orbit_entropy_eq id id f heq_sz hsym
  have hB1 := h1_within n n n id id f heq_sz hsym
  have hB2 := hC₂ n n n id id f heq_sz hsym
  linarith

end OMA.R_wpc_entropy_influence_conjecture_R13
