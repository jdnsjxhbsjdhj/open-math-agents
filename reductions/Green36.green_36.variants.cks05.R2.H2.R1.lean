import OMAReductions.R_Green36_green_36_variants_cks05_R2

/-!
# Balanced-antichain threshold reduction and tensor-power split for Green's Problem 36 (CKS05)

Credit: @emirhanbakir

We unconditionally prove the simultaneous double product property (SDPP) bounds for all
`2 / 11 ≤ ε < 1 / 2` using a balanced-antichain construction in
`(Fin (7 * t) → ZMod 4) × (Fin (9 * t) → ZMod 5)` with `n = (16 * t).choose (8 * t)`.
The remaining range `0 < ε < 2 / 11` is split into:
- `H1`: general SDPP tensor-power amplification (a single finite seed of size `n ≥ 2` yields
  arbitrarily large sizes with the same `ε` and the matching group-order lower bound),
- `H2`: existence of a single finite SDPP seed (`n ≥ 2`) for each `0 < ε < 2 / 11`.
-/

namespace OMA.R_Green36_green_36_variants_cks05_R2_H2_R1

open Filter
open scoped Pointwise

private lemma prod_add_prod {α β : Type*} [Add α] [Add β]
    [DecidableEq α] [DecidableEq β] [DecidableEq (α × β)]
    (s₁ t₁ : Finset α) (s₂ t₂ : Finset β) :
    (s₁ ×ˢ s₂) + (t₁ ×ˢ t₂) = (s₁ + t₁) ×ˢ (s₂ + t₂) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_add, Finset.mem_product]
  constructor
  · rintro ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, ⟨b₁, b₂⟩, ⟨hb₁, hb₂⟩, hxy⟩
    cases hxy
    exact ⟨⟨a₁, ha₁, b₁, hb₁, rfl⟩, ⟨a₂, ha₂, b₂, hb₂, rfl⟩⟩
  · rintro ⟨⟨a₁, ha₁, b₁, hb₁, rfl⟩, ⟨a₂, ha₂, b₂, hb₂, rfl⟩⟩
    exact ⟨(a₁, a₂), ⟨ha₁, ha₂⟩, (b₁, b₂), ⟨hb₁, hb₂⟩, rfl⟩

private lemma piFinset_add_piFinset {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Add α] [DecidableEq α] (S T : ι → Finset α) :
    Fintype.piFinset S + Fintype.piFinset T = Fintype.piFinset (fun i => S i + T i) := by
  ext x
  simp only [Finset.mem_add, Fintype.mem_piFinset]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩ i
    exact ⟨a i, ha i, b i, hb i, rfl⟩
  · intro hx
    have h' : ∀ i, ∃ p : α × α, p.1 ∈ S i ∧ p.2 ∈ T i ∧ p.1 + p.2 = x i := by
      intro i
      obtain ⟨a, ha, b, hb, hab⟩ := hx i
      exact ⟨(a, b), ha, hb, hab⟩
    choose p hp1 hp2 hp3 using h'
    refine ⟨fun i => (p i).1, hp1, fun i => (p i).2, hp2, ?_⟩
    funext i
    exact hp3 i

private lemma zmod_zero_add_erase (m : ℕ) [NeZero m] :
    ({0} : Finset (ZMod m)) + Finset.univ.erase (0 : ZMod m) = Finset.univ.erase 0 := by
  ext x
  simp [Finset.mem_add]

private lemma zmod_erase_add_zero (m : ℕ) [NeZero m] :
    Finset.univ.erase (0 : ZMod m) + ({0} : Finset (ZMod m)) = Finset.univ.erase 0 := by
  ext x
  simp [Finset.mem_add]

private lemma zmod_zero_add_zero (m : ℕ) [NeZero m] :
    ({0} : Finset (ZMod m)) + ({0} : Finset (ZMod m)) = {0} := by
  ext x
  simp

private lemma balanced_antichain_sdpp (t : ℕ) :
    ∃ (A B : Fin ((16 * t).choose (8 * t)) →
        Finset ((Fin (7 * t) → ZMod 4) × (Fin (9 * t) → ZMod 5))),
      (∀ i, (A i).card * (B i).card = 3 ^ (7 * t) * 4 ^ (9 * t)) ∧
      Green36.SimultaneousDoubleProduct A B := by
  classical
  have h16 : 7 * t + 9 * t = 16 * t := by omega
  let I : Finset (Finset (Fin (7 * t + 9 * t))) :=
    (Finset.univ : Finset (Fin (7 * t + 9 * t))).powersetCard (8 * t)
  have hIcard : Fintype.card I = (16 * t).choose (8 * t) := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, h16]
  let e : Fin ((16 * t).choose (8 * t)) ≃ I := (Fintype.equivFinOfCardEq hIcard).symm
  let A4 (u : Finset (Fin (7 * t + 9 * t))) : Finset (Fin (7 * t) → ZMod 4) :=
    Fintype.piFinset (fun c => if Fin.castAdd (9 * t) c ∈ u then Finset.univ.erase 0 else {0})
  let A5 (u : Finset (Fin (7 * t + 9 * t))) : Finset (Fin (9 * t) → ZMod 5) :=
    Fintype.piFinset (fun c => if Fin.natAdd (7 * t) c ∈ u then Finset.univ.erase 0 else {0})
  let B4 (u : Finset (Fin (7 * t + 9 * t))) : Finset (Fin (7 * t) → ZMod 4) :=
    Fintype.piFinset (fun c => if Fin.castAdd (9 * t) c ∈ u then {0} else Finset.univ.erase 0)
  let B5 (u : Finset (Fin (7 * t + 9 * t))) : Finset (Fin (9 * t) → ZMod 5) :=
    Fintype.piFinset (fun c => if Fin.natAdd (7 * t) c ∈ u then {0} else Finset.univ.erase 0)
  let A (i : Fin ((16 * t).choose (8 * t))) :
      Finset ((Fin (7 * t) → ZMod 4) × (Fin (9 * t) → ZMod 5)) :=
    A4 (e i).1 ×ˢ A5 (e i).1
  let B (i : Fin ((16 * t).choose (8 * t))) :
      Finset ((Fin (7 * t) → ZMod 4) × (Fin (9 * t) → ZMod 5)) :=
    B4 (e i).1 ×ˢ B5 (e i).1
  have hABcard (u : Finset (Fin (7 * t + 9 * t))) :
      (A4 u ×ˢ A5 u).card * (B4 u ×ˢ B5 u).card = 3 ^ (7 * t) * 4 ^ (9 * t) := by
    have h4 : (A4 u).card * (B4 u).card = 3 ^ (7 * t) := by
      simp only [A4, B4, Fintype.card_piFinset, ← Finset.prod_mul_distrib]
      have hterm : ∀ c : Fin (7 * t),
          (if Fin.castAdd (9 * t) c ∈ u then Finset.univ.erase (0 : ZMod 4) else {0}).card *
          (if Fin.castAdd (9 * t) c ∈ u then ({0} : Finset (ZMod 4)) else Finset.univ.erase 0).card = 3 := by
        intro c
        by_cases hc : Fin.castAdd (9 * t) c ∈ u
        · simp [hc]
        · simp [hc]
      simp [hterm]
    have h5 : (A5 u).card * (B5 u).card = 4 ^ (9 * t) := by
      simp only [A5, B5, Fintype.card_piFinset, ← Finset.prod_mul_distrib]
      have hterm : ∀ c : Fin (9 * t),
          (if Fin.natAdd (7 * t) c ∈ u then Finset.univ.erase (0 : ZMod 5) else {0}).card *
          (if Fin.natAdd (7 * t) c ∈ u then ({0} : Finset (ZMod 5)) else Finset.univ.erase 0).card = 4 := by
        intro c
        by_cases hc : Fin.natAdd (7 * t) c ∈ u
        · simp [hc]
        · simp [hc]
      simp [hterm]
    rw [Finset.card_product, Finset.card_product]
    calc
      (A4 u).card * (A5 u).card * ((B4 u).card * (B5 u).card)
          = ((A4 u).card * (B4 u).card) * ((A5 u).card * (B5 u).card) := by ring
      _ = 3 ^ (7 * t) * 4 ^ (9 * t) := by rw [h4, h5]
  let decEqG : DecidableEq ((Fin (7 * t) → ZMod 4) × (Fin (9 * t) → ZMod 5)) := Classical.decEq _
  have hsum_diag (u : Finset (Fin (7 * t + 9 * t))) :
      ((A4 u ×ˢ A5 u) + (B4 u ×ˢ B5 u)).card = 3 ^ (7 * t) * 4 ^ (9 * t) := by
    rw [prod_add_prod, Finset.card_product]
    have h4 : (A4 u + B4 u).card = 3 ^ (7 * t) := by
      simp only [A4, B4, piFinset_add_piFinset, Fintype.card_piFinset]
      have hterm : ∀ c : Fin (7 * t),
          ((if Fin.castAdd (9 * t) c ∈ u then Finset.univ.erase (0 : ZMod 4) else {0}) +
           (if Fin.castAdd (9 * t) c ∈ u then ({0} : Finset (ZMod 4)) else Finset.univ.erase 0)).card = 3 := by
        intro c
        by_cases hc : Fin.castAdd (9 * t) c ∈ u
        · simp [hc, zmod_erase_add_zero]
        · simp [hc, zmod_zero_add_erase]
      simp [hterm]
    have h5 : (A5 u + B5 u).card = 4 ^ (9 * t) := by
      simp only [A5, B5, piFinset_add_piFinset, Fintype.card_piFinset]
      have hterm : ∀ c : Fin (9 * t),
          ((if Fin.natAdd (7 * t) c ∈ u then Finset.univ.erase (0 : ZMod 5) else {0}) +
           (if Fin.natAdd (7 * t) c ∈ u then ({0} : Finset (ZMod 5)) else Finset.univ.erase 0)).card = 4 := by
        intro c
        by_cases hc : Fin.natAdd (7 * t) c ∈ u
        · simp [hc, zmod_erase_add_zero]
        · simp [hc, zmod_zero_add_erase]
      simp [hterm]
    rw [h4, h5]
  refine ⟨A, B, fun i => hABcard (e i).1, ?_, ?_⟩
  · intro i
    dsimp only [A, B]
    rw [hsum_diag, hABcard]
  · intro i j k hik
    dsimp only [A, B]
    set u := (e i).1
    set v := (e j).1
    set w := (e k).1
    have huw : u ≠ w := by
      intro h
      exact hik (e.injective (Subtype.ext h))
    have hucard : u.card = 8 * t := (Finset.mem_powersetCard.mp (e i).2).2
    have hwcard : w.card = 8 * t := (Finset.mem_powersetCard.mp (e k).2).2
    have hnot_sub : ¬ w ⊆ u := by
      intro hsub
      exact huw (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨r, hrw, hru⟩ := Finset.not_subset.mp hnot_sub
    rw [prod_add_prod, prod_add_prod, Finset.disjoint_left]
    intro x hxi hxk
    rw [Finset.mem_product] at hxi hxk
    by_cases hr7 : r.val < 7 * t
    · let c : Fin (7 * t) := ⟨r.val, hr7⟩
      have hrc : Fin.castAdd (9 * t) c = r := Fin.ext rfl
      have h1 := hxi.1
      have h2 := hxk.1
      simp only [A4, B4, piFinset_add_piFinset, Fintype.mem_piFinset] at h1 h2
      have hx1 := h1 c
      have hx2 := h2 c
      rw [hrc] at hx1 hx2
      by_cases hrv : r ∈ v
      · simp only [hru, hrv, hrw, ↓reduceIte, zmod_zero_add_zero, zmod_erase_add_zero,
          Finset.mem_singleton, Finset.mem_erase] at hx1 hx2
        exact hx2.1 hx1
      · simp only [hru, hrv, hrw, ↓reduceIte, zmod_zero_add_erase, zmod_zero_add_zero,
          Finset.mem_singleton, Finset.mem_erase] at hx1 hx2
        exact hx1.1 hx2
    · let c : Fin (9 * t) := ⟨r.val - 7 * t, by omega⟩
      have hrc : Fin.natAdd (7 * t) c = r := Fin.ext (by dsimp [c]; omega)
      have h1 := hxi.2
      have h2 := hxk.2
      simp only [A5, B5, piFinset_add_piFinset, Fintype.mem_piFinset] at h1 h2
      have hx1 := h1 c
      have hx2 := h2 c
      rw [hrc] at hx1 hx2
      by_cases hrv : r ∈ v
      · simp only [hru, hrv, hrw, ↓reduceIte, zmod_zero_add_zero, zmod_erase_add_zero,
          Finset.mem_singleton, Finset.mem_erase] at hx1 hx2
        exact hx2.1 hx1
      · simp only [hru, hrv, hrw, ↓reduceIte, zmod_zero_add_erase, zmod_zero_add_zero,
          Finset.mem_singleton, Finset.mem_erase] at hx1 hx2
        exact hx1.1 hx2

private lemma choose_le_two_pow_local (t : ℕ) :
    (16 * t).choose (8 * t) ≤ 2 ^ (16 * t) := by
  rw [← Nat.sum_range_choose (16 * t)]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))

private lemma two_pow_le_mul_choose_local (t : ℕ) :
    2 ^ (16 * t) ≤ (16 * t + 1) * (16 * t).choose (8 * t) := by
  rw [← Nat.sum_range_choose (16 * t)]
  have hmid : (16 * t) / 2 = 8 * t := by omega
  calc
    ∑ k ∈ Finset.range (16 * t + 1), (16 * t).choose k
        ≤ ∑ _k ∈ Finset.range (16 * t + 1), (16 * t).choose (8 * t) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          rw [← hmid]
          exact Nat.choose_le_middle k (16 * t)
    _ = (16 * t + 1) * (16 * t).choose (8 * t) := by
          simp

private lemma eventually_poly_mul_five_pow_le_two_pow :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, (16 * t + 1) ^ 24 * 5 ^ (99 * t) ≤ 2 ^ (230 * t) := by
  let r : ℝ := (2 : ℝ) ^ (230 : ℕ) / (5 : ℝ) ^ (99 : ℕ)
  have h5_pos : (0 : ℝ) < (5 : ℝ) ^ (99 : ℕ) := by positivity
  have hr : 1 < r := by
    rw [one_lt_div h5_pos]
    norm_num
  have htend : Tendsto (fun t : ℕ => (t : ℝ) ^ (24 : ℕ) / r ^ t) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 24 hr
  have hev : ∀ᶠ t : ℕ in atTop, (t : ℝ) ^ (24 : ℕ) / r ^ t < 1 / (17 : ℝ) ^ (24 : ℕ) :=
    htend.eventually (gt_mem_nhds (by positivity))
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 1 t₀, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_left 1 t₀) ht
  have htt0 : t₀ ≤ t := le_trans (le_max_right 1 t₀) ht
  have hlt := ht₀ t htt0
  have hr_pos : 0 < r ^ t := pow_pos (by linarith) t
  have h17_pos : (0 : ℝ) < (17 : ℝ) ^ (24 : ℕ) := by positivity
  have hstep1 : (17 : ℝ) ^ (24 : ℕ) * (t : ℝ) ^ (24 : ℕ) ≤ r ^ t := by
    have hmul : (t : ℝ) ^ (24 : ℕ) < (1 / (17 : ℝ) ^ (24 : ℕ)) * r ^ t :=
      (div_lt_iff₀ hr_pos).mp hlt
    have hmul2 : (17 : ℝ) ^ (24 : ℕ) * (t : ℝ) ^ (24 : ℕ) < r ^ t := by
      have := mul_lt_mul_of_pos_left hmul h17_pos
      field_simp at this ⊢
      linarith
    exact le_of_lt hmul2
  have hlin : (16 * t + 1 : ℝ) ≤ 17 * (t : ℝ) := by
    have ht1R : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    linarith
  have hpoly : (16 * t + 1 : ℝ) ^ (24 : ℕ) ≤ r ^ t := by
    calc
      (16 * t + 1 : ℝ) ^ (24 : ℕ) ≤ (17 * (t : ℝ)) ^ (24 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hlin 24
      _ = (17 : ℝ) ^ (24 : ℕ) * (t : ℝ) ^ (24 : ℕ) := mul_pow 17 (t : ℝ) 24
      _ ≤ r ^ t := hstep1
  have hrpow : r ^ t = (2 : ℝ) ^ (230 * t) / (5 : ℝ) ^ (99 * t) := by
    simp only [r, div_pow, ← pow_mul]
  rw [hrpow, le_div_iff₀ (by positivity)] at hpoly
  exact_mod_cast hpoly

private lemma range_ge_two_elevenths :
    ∀ ε : ℝ, 2 / 11 ≤ ε → ∃ᶠ n in atTop,
      ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
        (n : ℝ) ^ (2 - ε) ≤ Nat.card H ∧ Nat.card H ≤ (n : ℝ) ^ (2 + ε) ∧
        (∀ i, (n : ℝ) ^ (2 - ε) ≤ (A i).card * (B i).card) ∧
        Green36.SimultaneousDoubleProduct A B := by
  intro ε hε
  obtain ⟨t₀, ht₀⟩ := eventually_poly_mul_five_pow_le_two_pow
  rw [frequently_atTop]
  intro N
  let t := max (max 1 t₀) N
  have ht1 : 1 ≤ t := le_trans (le_max_left 1 t₀) (le_max_left _ _)
  have htt0 : t₀ ≤ t := le_trans (le_max_right 1 t₀) (le_max_left _ _)
  have htN : N ≤ t := le_max_right _ _
  let n := (16 * t).choose (8 * t)
  have hn_ge_t : t ≤ n := by
    have hmid : (16 * t) / 2 = 8 * t := by omega
    calc
      t ≤ 16 * t := by omega
      _ = (16 * t).choose 1 := (Nat.choose_one_right (16 * t)).symm
      _ ≤ (16 * t).choose ((16 * t) / 2) := Nat.choose_le_middle 1 (16 * t)
      _ = n := by rw [hmid]
  have hnN : N ≤ n := le_trans htN hn_ge_t
  have hn1 : 1 ≤ n := le_trans ht1 hn_ge_t
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnR0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  let G := (Fin (7 * t) → ZMod 4) × (Fin (9 * t) → ZMod 5)
  obtain ⟨A, B, hcards, hsdpp⟩ := balanced_antichain_sdpp t
  have hGcard : Nat.card G = 4 ^ (7 * t) * 5 ^ (9 * t) := by
    simp [G]
  have hlow_nat : n ^ 20 ≤ (3 ^ (7 * t) * 4 ^ (9 * t)) ^ 11 := by
    have hle : n ≤ 2 ^ (16 * t) := choose_le_two_pow_local t
    have hconst : 2 ^ 320 ≤ 3 ^ 77 * 4 ^ 99 := by
      have h122 : 2 ^ 122 ≤ 3 ^ 77 := by norm_num
      have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
      calc
        2 ^ 320 = 2 ^ 122 * (2 ^ 2) ^ 99 := by rw [← pow_mul, ← pow_add]
        _ = 2 ^ 122 * 4 ^ 99 := by rw [← h4]
        _ ≤ 3 ^ 77 * 4 ^ 99 := Nat.mul_le_mul_right _ h122
    calc
      n ^ 20 ≤ (2 ^ (16 * t)) ^ 20 := Nat.pow_le_pow_left hle 20
      _ = (2 ^ 320) ^ t := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ (3 ^ 77 * 4 ^ 99) ^ t := Nat.pow_le_pow_left hconst t
      _ = (3 ^ (7 * t) * 4 ^ (9 * t)) ^ 11 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        congr 2 <;> ring
  have hlow_real : (n : ℝ) ^ (2 - ε) ≤ ((3 ^ (7 * t) * 4 ^ (9 * t) : ℕ) : ℝ) := by
    have h1 : (n : ℝ) ^ (2 - ε) ≤ (n : ℝ) ^ ((20 : ℝ) / 11) :=
      Real.rpow_le_rpow_of_exponent_le hnR1 (by linarith)
    have h2 : (n : ℝ) ^ ((20 : ℝ) / 11) ≤ ((3 ^ (7 * t) * 4 ^ (9 * t) : ℕ) : ℝ) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : (11 : ℕ) ≠ 0) (by positivity) ?_
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((20 : ℝ) / 11)) 11, ← Real.rpow_mul hnR0]
      have hexp : ((20 : ℝ) / 11) * (11 : ℕ) = (20 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      exact_mod_cast hlow_nat
    exact le_trans h1 h2
  have hup_nat : (4 ^ (7 * t) * 5 ^ (9 * t)) ^ 11 ≤ n ^ 24 := by
    have h2pow : 2 ^ (16 * t) ≤ (16 * t + 1) * n := two_pow_le_mul_choose_local t
    have hpoly : (16 * t + 1) ^ 24 * 5 ^ (99 * t) ≤ 2 ^ (230 * t) := ht₀ t htt0
    have hpos : 0 < (16 * t + 1) ^ 24 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc
      (16 * t + 1) ^ 24 * (4 ^ (7 * t) * 5 ^ (9 * t)) ^ 11
          = (4 ^ (7 * t)) ^ 11 * ((16 * t + 1) ^ 24 * 5 ^ (99 * t)) := by
            rw [mul_pow, ← pow_mul (5 : ℕ) (9 * t) 11]
            have h99 : 9 * t * 11 = 99 * t := by ring
            rw [h99]
            ring
      _ ≤ (4 ^ (7 * t)) ^ 11 * 2 ^ (230 * t) := Nat.mul_le_mul_left _ hpoly
      _ = (2 ^ (16 * t)) ^ 24 := by
            have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
            rw [h4, ← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
            congr 1
            ring
      _ ≤ ((16 * t + 1) * n) ^ 24 := Nat.pow_le_pow_left h2pow 24
      _ = (16 * t + 1) ^ 24 * n ^ 24 := mul_pow _ _ 24
  have hup_real : (Nat.card G : ℝ) ≤ (n : ℝ) ^ (2 + ε) := by
    have h1 : (Nat.card G : ℝ) ≤ (n : ℝ) ^ ((24 : ℝ) / 11) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : (11 : ℕ) ≠ 0) (by positivity) ?_
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((24 : ℝ) / 11)) 11, ← Real.rpow_mul hnR0]
      have hexp : ((24 : ℝ) / 11) * (11 : ℕ) = (24 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast, hGcard]
      exact_mod_cast hup_nat
    have h2 : (n : ℝ) ^ ((24 : ℝ) / 11) ≤ (n : ℝ) ^ (2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hnR1 (by linarith)
    exact le_trans h1 h2
  have hlow_G : (n : ℝ) ^ (2 - ε) ≤ (Nat.card G : ℝ) := by
    have h34 : 3 ^ (7 * t) * 4 ^ (9 * t) ≤ 4 ^ (7 * t) * 5 ^ (9 * t) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _) (Nat.pow_le_pow_left (by norm_num) _)
    refine le_trans hlow_real ?_
    rw [hGcard]
    exact_mod_cast h34
  refine ⟨n, hnN, G, inferInstance, inferInstance, A, B, hlow_G, hup_real, ?_, hsdpp⟩
  intro i
  have hi : ((A i).card : ℝ) * ((B i).card : ℝ) = ((3 ^ (7 * t) * 4 ^ (9 * t) : ℕ) : ℝ) := by
    exact_mod_cast hcards i
  rw [hi]
  exact hlow_real

/-- Tensor-power amplification for SDPP: any single finite SDPP seed of size `n ≥ 2`
with exponent error `ε > 0` amplifies to arbitrarily large sizes with the same `ε`
and automatically satisfies the matching group-order lower bound. -/
def H1 : Prop :=
  ∀ (ε : ℝ) (n : ℕ), 0 < ε → 2 ≤ n →
    (∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
      Nat.card H ≤ (n : ℝ) ^ (2 + ε) ∧
      (∀ i, (n : ℝ) ^ (2 - ε) ≤ (A i).card * (B i).card) ∧
      Green36.SimultaneousDoubleProduct A B) →
    ∃ᶠ m in atTop,
      ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin m → Finset H),
        (m : ℝ) ^ (2 - ε) ≤ Nat.card H ∧ Nat.card H ≤ (m : ℝ) ^ (2 + ε) ∧
        (∀ i, (m : ℝ) ^ (2 - ε) ≤ (A i).card * (B i).card) ∧
        Green36.SimultaneousDoubleProduct A B

/-- Single finite SDPP seed below the balanced-antichain threshold `2 / 11`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 2 / 11 →
    ∃ (n : ℕ) (_ : 2 ≤ n) (H : Type) (_ : AddCommGroup H) (_ : Finite H)
        (A B : Fin n → Finset H),
      Nat.card H ≤ (n : ℝ) ^ (2 + ε) ∧
      (∀ i, (n : ℝ) ^ (2 - ε) ≤ (A i).card * (B i).card) ∧
      Green36.SimultaneousDoubleProduct A B

theorem main : H1 → H2 → OMA.R_Green36_green_36_variants_cks05_R2.H2 := by
  intro h1 h2 ε hε _hεhalf
  by_cases hlt : ε < 2 / 11
  · obtain ⟨n, hn, H, hAdd, hFin, A, B, hcard, hAB, hsdpp⟩ := h2 ε hε hlt
    exact h1 ε n hε hn ⟨H, hAdd, hFin, A, B, hcard, hAB, hsdpp⟩
  · exact range_ge_two_elevenths ε (le_of_not_gt hlt)

end OMA.R_Green36_green_36_variants_cks05_R2_H2_R1
