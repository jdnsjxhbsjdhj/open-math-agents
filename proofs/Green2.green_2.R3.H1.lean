import OMAReductions.R_Green2_green_2_R3

/-!
# Shifted dyadic alignment for `Green2.green_2.R3.H1`

We prove `OMA.R_Green2_green_2_R3.H1` in pure `ℕ`/`ℤ` arithmetic:
1. Split `A \ {0}` by sign and pick the larger half `B ⊆ ℕ_{>0}`, so `A.card ≤ 3 * B.card`
   and every restricted-sum-avoiding subset of `B` has cardinality at most `k`.
2. With `N = 2 ^ e` (`3 * A.card ≤ N`, `2 ≤ A.card`, so `8 ≤ N` and `2 * B.card < N - 2`),
   each `y ∈ B` forbids at most `2` shifts `s ∈ [2, N)` from satisfying the dyadic-boundary gap
   condition for `c = N + s`. Thus some `c = N + s` works simultaneously for all `y ∈ B`.
3. Define shifted dyadic levels `lvl y = Nat.log 2 (2 * N * y / c)`. Within each residue class
   modulo `e`, picking the maximum element of each nonempty level produces a restricted-sum-avoiding
   subset of `B`, so there are at most `k * e` nonempty levels `L = B.image lvl`.
4. Align each `y ∈ B` to `φ y = 2 ^ (Mmax - lvl y) * y`, set `S = B.image φ`, and assign each
   `z ∈ S` its largest level rank `f z = sup {rank (lvl y) | y ∈ B, φ y = z}`.
-/

namespace Green2R3H1

open Finset
open scoped Classical

/- ### Part 1: Sign split and restricted-sum-avoiding bound on positive integers -/

private lemma card_le_of_sum_avoiding {A W : Finset ℤ} {k : ℕ}
    (hM : Green2.maxRestrictedSumAvoidingSubsetSize A ≤ k)
    (hWA : W ⊆ A) (havoid : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → x + y ∉ A) :
    W.card ≤ k := by
  have hmem : W ∈ A.powerset.filter fun S => Disjoint S.restrictedSumset A := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hWA, Finset.disjoint_left.mpr fun z hz => ?_⟩
    rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_offDiag.mp hxy with ⟨hx, hy, hne⟩
    exact havoid x hx y hy hne
  exact (Finset.le_sup (f := Finset.card) hmem).trans hM

private lemma exists_pos_half {A : Finset ℤ} (hA : 2 ≤ A.card) {k : ℕ}
    (hM : Green2.maxRestrictedSumAvoidingSubsetSize A ≤ k) :
    ∃ B : Finset ℕ,
      (∀ n ∈ B, 0 < n) ∧
      B.card ≤ A.card ∧
      A.card ≤ 3 * B.card ∧
      (∀ W ⊆ B, (∀ x ∈ W, ∀ y ∈ W, x ≠ y → x + y ∉ B) → W.card ≤ k) := by
  let AposZ := A.filter fun a : ℤ => 0 < a
  let AnegZ := A.filter fun a : ℤ => a < 0
  let Apos : Finset ℕ := AposZ.image Int.toNat
  let Aneg : Finset ℕ := AnegZ.image fun a => (-a).toNat
  have hpos_inj : Set.InjOn Int.toNat (AposZ : Set ℤ) := by
    intro a ha b hb hab
    have ha0 : 0 < a := (Finset.mem_filter.mp ha).2
    have hb0 : 0 < b := (Finset.mem_filter.mp hb).2
    have h1 : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha0.le
    have h2 : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb0.le
    rw [← h1, ← h2, hab]
  have hneg_inj : Set.InjOn (fun a : ℤ => (-a).toNat) (AnegZ : Set ℤ) := by
    intro a ha b hb hab
    have ha0 : a < 0 := (Finset.mem_filter.mp ha).2
    have hb0 : b < 0 := (Finset.mem_filter.mp hb).2
    have h1 : (((-a).toNat : ℕ) : ℤ) = -a := Int.toNat_of_nonneg (by omega)
    have h2 : (((-b).toNat : ℕ) : ℤ) = -b := Int.toNat_of_nonneg (by omega)
    dsimp only at hab
    have : -a = -b := by rw [← h1, ← h2, hab]
    omega
  have hcard_pos : Apos.card = AposZ.card := Finset.card_image_of_injOn hpos_inj
  have hcard_neg : Aneg.card = AnegZ.card := Finset.card_image_of_injOn hneg_inj
  have hcover : A ⊆ AposZ ∪ AnegZ ∪ {0} := by
    intro a ha
    simp only [AposZ, AnegZ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · exact Or.inl (Or.inr ⟨ha, hlt⟩)
    · exact Or.inr rfl
    · exact Or.inl (Or.inl ⟨ha, hgt⟩)
  have hsum : A.card ≤ Apos.card + Aneg.card + 1 := by
    calc A.card
        ≤ (AposZ ∪ AnegZ ∪ {0}).card := Finset.card_le_card hcover
      _ ≤ (AposZ ∪ AnegZ).card + ({0} : Finset ℤ).card := Finset.card_union_le _ _
      _ ≤ AposZ.card + AnegZ.card + 1 := by
          have := Finset.card_union_le AposZ AnegZ
          simp only [Finset.card_singleton]
          omega
      _ = Apos.card + Aneg.card + 1 := by rw [hcard_pos, hcard_neg]
  rcases le_total Aneg.card Apos.card with hge | hle
  · refine ⟨Apos, ?_, ?_, by omega, ?_⟩
    · intro n hn
      rcases Finset.mem_image.mp hn with ⟨a, ha, rfl⟩
      have ha0 : 0 < a := (Finset.mem_filter.mp ha).2
      omega
    · rw [hcard_pos]
      exact Finset.card_le_card (Finset.filter_subset _ A)
    · intro W hW havoid
      let WZ : Finset ℤ := W.image Nat.cast
      have hWZ_card : WZ.card = W.card :=
        Finset.card_image_of_injective W Nat.cast_injective
      have hWZ_sub : WZ ⊆ A := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨n, hn, rfl⟩
        rcases Finset.mem_image.mp (hW hn) with ⟨a, ha, rfl⟩
        have haA : a ∈ A := (Finset.mem_filter.mp ha).1
        have ha0 : 0 < a := (Finset.mem_filter.mp ha).2
        rwa [Int.toNat_of_nonneg ha0.le]
      rw [← hWZ_card]
      apply card_le_of_sum_avoiding hM hWZ_sub
      intro x hx y hy hne hxyA
      rcases Finset.mem_image.mp hx with ⟨nx, hnx, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨ny, hny, rfl⟩
      have hnx_pos : 0 < nx := by
        rcases Finset.mem_image.mp (hW hnx) with ⟨a, ha, rfl⟩
        have ha0 : 0 < a := (Finset.mem_filter.mp ha).2
        omega
      have hny_pos : 0 < ny := by
        rcases Finset.mem_image.mp (hW hny) with ⟨a, ha, rfl⟩
        have ha0 : 0 < a := (Finset.mem_filter.mp ha).2
        omega
      have hneN : nx ≠ ny := fun h => hne (congrArg Nat.cast h)
      apply havoid nx hnx ny hny hneN
      refine Finset.mem_image.mpr ⟨(nx : ℤ) + (ny : ℤ), Finset.mem_filter.mpr ⟨hxyA, by omega⟩, ?_⟩
      omega
  · refine ⟨Aneg, ?_, ?_, by omega, ?_⟩
    · intro n hn
      rcases Finset.mem_image.mp hn with ⟨a, ha, rfl⟩
      have ha0 : a < 0 := (Finset.mem_filter.mp ha).2
      omega
    · rw [hcard_neg]
      exact Finset.card_le_card (Finset.filter_subset _ A)
    · intro W hW havoid
      let WZ : Finset ℤ := W.image fun n : ℕ => -(n : ℤ)
      have hneg_cast_inj : Function.Injective (fun n : ℕ => -(n : ℤ)) := by
        intro a b hab
        have : (a : ℤ) = (b : ℤ) := neg_inj.mp hab
        exact Nat.cast_injective this
      have hWZ_card : WZ.card = W.card := Finset.card_image_of_injective W hneg_cast_inj
      have hWZ_sub : WZ ⊆ A := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨n, hn, rfl⟩
        rcases Finset.mem_image.mp (hW hn) with ⟨a, ha, rfl⟩
        have haA : a ∈ A := (Finset.mem_filter.mp ha).1
        have ha0 : a < 0 := (Finset.mem_filter.mp ha).2
        have hEq : -(((-a).toNat : ℕ) : ℤ) = a := by
          rw [Int.toNat_of_nonneg (by omega)]; ring
        rwa [hEq]
      rw [← hWZ_card]
      apply card_le_of_sum_avoiding hM hWZ_sub
      intro x hx y hy hne hxyA
      rcases Finset.mem_image.mp hx with ⟨nx, hnx, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨ny, hny, rfl⟩
      have hnx_pos : 0 < nx := by
        rcases Finset.mem_image.mp (hW hnx) with ⟨a, ha, rfl⟩
        have ha0 : a < 0 := (Finset.mem_filter.mp ha).2
        omega
      have hny_pos : 0 < ny := by
        rcases Finset.mem_image.mp (hW hny) with ⟨a, ha, rfl⟩
        have ha0 : a < 0 := (Finset.mem_filter.mp ha).2
        omega
      have hneN : nx ≠ ny := fun h => hne (congrArg (fun n : ℕ => -(n : ℤ)) h)
      apply havoid nx hnx ny hny hneN
      refine Finset.mem_image.mpr
        ⟨-(nx : ℤ) + -(ny : ℤ), Finset.mem_filter.mpr ⟨hxyA, by omega⟩, ?_⟩
      omega

/- ### Part 2: Choosing a gap-free shifted dyadic boundary `c = N + s` -/

private lemma exists_good_shift {B : Finset ℕ} {N : ℕ}
    (hBpos : ∀ y ∈ B, 0 < y) (hN8 : 8 ≤ N) (h2B : 2 * B.card < N - 2) :
    ∃ c : ℕ, N + 2 ≤ c ∧ c < 2 * N ∧
      ∀ y ∈ B, ∀ m : ℕ, N * y < c * 2 ^ m → N ^ 2 * y ≤ (N - 1) * c * 2 ^ m := by
  let Bad : ℕ → Finset ℕ := fun y =>
    (Finset.Ico 2 N).filter fun s =>
      ∃ m : ℕ, (N - 1) * (N + s) * 2 ^ m < N ^ 2 * y ∧ N * y < (N + s) * 2 ^ m
  have hbad_le : ∀ y ∈ B, (Bad y).card ≤ 2 := by
    intro y hy
    have hy0 : 0 < y := hBpos y hy
    set d : ℕ := Nat.log 2 y
    have hdl : 2 ^ d ≤ y := Nat.pow_log_le_self 2 hy0.ne'
    have hdu : y < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) y
    have hm_eq : ∀ s ∈ Bad y,
        (N - 1) * (N + s) * 2 ^ d < N ^ 2 * y ∧ N * y < (N + s) * 2 ^ d := by
      intro s hs
      have hsIco := (Finset.mem_filter.mp hs).1
      have hs2 : 2 ≤ s := (Finset.mem_Ico.mp hsIco).1
      have hsN : s < N := (Finset.mem_Ico.mp hsIco).2
      obtain ⟨m, hm1, hm2⟩ := (Finset.mem_filter.mp hs).2
      have hmd : m = d := by
        rcases lt_trichotomy m d with hlt | heq | hgt
        · exfalso
          have hpow : 2 ^ (m + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hlt
          have h1 : (N + s) * 2 ^ m < 2 * N * 2 ^ m :=
            Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
          have h2 : 2 * N * 2 ^ m = N * 2 ^ (m + 1) := by rw [pow_succ]; ring
          have h3 : N * 2 ^ (m + 1) ≤ N * 2 ^ d := Nat.mul_le_mul_left N hpow
          have h4 : N * 2 ^ d ≤ N * y := Nat.mul_le_mul_left N hdl
          omega
        · exact heq
        · exfalso
          have hpow : 2 ^ (d + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hgt
          have h1 : N ^ 2 ≤ (N - 1) * (N + 2) := by
            have : (N - 1) * (N + 2) + 2 = N ^ 2 + N := by
              zify [show 1 ≤ N by omega]; ring
            omega
          have h2 : (N - 1) * (N + 2) ≤ (N - 1) * (N + s) :=
            Nat.mul_le_mul_left (N - 1) (by omega)
          have h3 : N ^ 2 * 2 ^ (d + 1) ≤ (N - 1) * (N + s) * 2 ^ m :=
            Nat.mul_le_mul (h1.trans h2) hpow
          have h4 : N ^ 2 * y < N ^ 2 * 2 ^ (d + 1) :=
            Nat.mul_lt_mul_of_pos_left hdu (by nlinarith)
          omega
      subst hmd
      exact ⟨hm1, hm2⟩
    have hclose : ∀ s₁ ∈ Bad y, ∀ s₂ ∈ Bad y, s₁ ≤ s₂ → s₂ ≤ s₁ + 1 := by
      intro s₁ hs₁ s₂ hs₂ hle
      by_contra hfar
      push Not at hfar
      have hs₂N : s₂ < N := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs₂).1).2
      have h1 := (hm_eq s₁ hs₁).2
      have h2 := (hm_eq s₂ hs₂).1
      have hgap : N * (N + s₁) ≤ (N - 1) * (N + s₂) := by
        zify [show 1 ≤ N by omega]
        nlinarith
      have hmul1 : N ^ 2 * y < N * (N + s₁) * 2 ^ d := by
        have := Nat.mul_lt_mul_of_pos_left h1 (by omega : 0 < N)
        simpa [sq, mul_assoc] using this
      have hmul2 : N * (N + s₁) * 2 ^ d ≤ (N - 1) * (N + s₂) * 2 ^ d :=
        Nat.mul_le_mul_right (2 ^ d) hgap
      omega
    by_cases hne : (Bad y).Nonempty
    · let s₀ := (Bad y).min' hne
      have hs₀ : s₀ ∈ Bad y := Finset.min'_mem _ hne
      have hsub : Bad y ⊆ {s₀, s₀ + 1} := by
        intro s hs
        have hle : s₀ ≤ s := Finset.min'_le _ s hs
        have hup : s ≤ s₀ + 1 := hclose s₀ hs₀ s hs hle
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hunion_lt : (B.biUnion Bad).card < (Finset.Ico 2 N).card := by
    calc (B.biUnion Bad).card
        ≤ ∑ y ∈ B, (Bad y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ B, 2 := Finset.sum_le_sum hbad_le
      _ = 2 * B.card := by simp [mul_comm]
      _ < N - 2 := h2B
      _ = (Finset.Ico 2 N).card := by rw [Nat.card_Ico]
  have hsub_union : B.biUnion Bad ⊆ Finset.Ico 2 N :=
    Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
  have hsdiff_ne : (Finset.Ico 2 N \ B.biUnion Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle : (Finset.Ico 2 N).card ≤ (B.biUnion Bad).card := by
      have := Finset.sdiff_eq_empty_iff_subset.mp hemp
      exact Finset.card_le_card this
    omega
  obtain ⟨s, hs⟩ := hsdiff_ne
  have hsIco : s ∈ Finset.Ico 2 N := (Finset.mem_sdiff.mp hs).1
  have hsNot : s ∉ B.biUnion Bad := (Finset.mem_sdiff.mp hs).2
  have hs2 : 2 ≤ s := (Finset.mem_Ico.mp hsIco).1
  have hsN : s < N := (Finset.mem_Ico.mp hsIco).2
  refine ⟨N + s, by omega, by omega, ?_⟩
  intro y hy m hlt
  by_contra hgt
  push Not at hgt
  apply hsNot
  exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨hsIco, ⟨m, hgt, hlt⟩⟩⟩

/- ### Part 3: Shifted dyadic levels and main alignment proof -/

private lemma lvl_spec {N c y : ℕ} (hc0 : 0 < c) (hc2N : c < 2 * N) (hy : 0 < y) :
    let m := Nat.log 2 (2 * N * y / c)
    c * 2 ^ m ≤ 2 * N * y ∧ 2 * N * y < c * 2 ^ (m + 1) := by
  intro m
  have hq : 0 < 2 * N * y / c := by
    rw [Nat.div_pos_iff]
    exact ⟨hc0, by nlinarith⟩
  have hlo : 2 ^ m ≤ 2 * N * y / c := Nat.pow_log_le_self 2 hq.ne'
  have hhi : 2 * N * y / c < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) _
  exact ⟨(Nat.le_div_iff_mul_le hc0).mp hlo |> fun h => by simpa [mul_comm] using h,
    (Nat.div_lt_iff_lt_mul hc0).mp hhi |> fun h => by simpa [mul_comm] using h⟩

private lemma lvl_eq_of_bounds {N c y m : ℕ} (hc0 : 0 < c)
    (hlo : c * 2 ^ m ≤ 2 * N * y) (hhi : 2 * N * y < c * 2 ^ (m + 1)) :
    Nat.log 2 (2 * N * y / c) = m := by
  have hlo' : 2 ^ m ≤ 2 * N * y / c :=
    (Nat.le_div_iff_mul_le hc0).mpr (by simpa [mul_comm] using hlo)
  have hhi' : 2 * N * y / c < 2 ^ (m + 1) :=
    (Nat.div_lt_iff_lt_mul hc0).mpr (by simpa [mul_comm] using hhi)
  have h1 : m ≤ Nat.log 2 (2 * N * y / c) :=
    Nat.le_log_of_pow_le (by decide) hlo'
  have h2 : Nat.log 2 (2 * N * y / c) < m + 1 :=
    Nat.log_lt_of_lt_pow (by have : 0 < 2 ^ m := Nat.pow_pos (by decide); omega) hhi'
  omega

private theorem h1_proof : OMA.R_Green2_green_2_R3.H1 := by
  intro A hA e k he h3A hM
  obtain ⟨B, hBpos, hBA, hA3B, hBavoid⟩ := exists_pos_half hA hM
  set N : ℕ := 2 ^ e
  have hN8 : 8 ≤ N := by
    have h6 : 6 ≤ 2 ^ e := by omega
    have he3 : 3 ≤ e := by
      by_contra hlt
      push Not at hlt
      interval_cases e <;> norm_num at h6
    exact (show (8 : ℕ) = 2 ^ 3 by norm_num) ▸ Nat.pow_le_pow_right (by decide) he3
  have h2B : 2 * B.card < N - 2 := by
    by_cases hA2 : A.card = 2
    · omega
    · omega
  obtain ⟨c, hc_lo, hc_hi, hc_gap⟩ := exists_good_shift hBpos hN8 h2B
  have hc0 : 0 < c := by omega
  let lvl : ℕ → ℕ := fun y => Nat.log 2 (2 * N * y / c)
  have hlvl_spec : ∀ y ∈ B, c * 2 ^ lvl y ≤ 2 * N * y ∧ 2 * N * y < c * 2 ^ (lvl y + 1) :=
    fun y hy => lvl_spec hc0 hc_hi (hBpos y hy)
  -- Property A: same-level sums land at level m + 1
  have hlvl_add : ∀ x ∈ B, ∀ y ∈ B, lvl x = lvl y → lvl (x + y) = lvl x + 1 := by
    intro x hx y hy heq
    set m := lvl x
    have hx_b := hlvl_spec x hx
    have hy_b := hlvl_spec y hy
    rw [← heq] at hy_b
    have hlo : c * 2 ^ (m + 1) ≤ 2 * N * (x + y) := by
      rw [pow_succ]; linarith [hx_b.1, hy_b.1]
    have hhi : 2 * N * (x + y) < c * 2 ^ (m + 1 + 1) := by
      rw [pow_succ (2 : ℕ) (m + 1)]; linarith [hx_b.2, hy_b.2]
    exact lvl_eq_of_bounds hc0 hlo hhi
  -- Property B: gap-separated levels cannot sum into B when top element is max of its level
  have hlvl_far : ∀ x ∈ B, ∀ y ∈ B, lvl x + e ≤ lvl y →
      (∀ z ∈ B, lvl z = lvl y → z ≤ y) → x + y ∉ B := by
    intro x hx y hy hfar hmax hxyB
    set m₁ := lvl x
    set m₂ := lvl y
    have hx_b := hlvl_spec x hx
    have hy_b := hlvl_spec y hy
    have h1 : 2 * N ^ 2 * x < c * 2 ^ (m₂ + 1) := by
      have hmul := Nat.mul_lt_mul_of_pos_left hx_b.2 (by omega : 0 < N)
      have hpow : 2 ^ (m₁ + 1) * N ≤ 2 ^ (m₂ + 1) := by
        dsimp only [N]
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      calc 2 * N ^ 2 * x = N * (2 * N * x) := by ring
        _ < N * (c * 2 ^ (m₁ + 1)) := hmul
        _ = c * (2 ^ (m₁ + 1) * N) := by ring
        _ ≤ c * 2 ^ (m₂ + 1) := Nat.mul_le_mul_left c hpow
    have h2 : 2 * N ^ 2 * y ≤ (N - 1) * c * 2 ^ (m₂ + 1) := by
      have hNy : N * y < c * 2 ^ m₂ := by
        have : c * 2 ^ (m₂ + 1) = 2 * (c * 2 ^ m₂) := by rw [pow_succ]; ring
        linarith [hy_b.2]
      have hg := hc_gap y hy m₂ hNy
      have : (N - 1) * c * 2 ^ (m₂ + 1) = 2 * ((N - 1) * c * 2 ^ m₂) := by rw [pow_succ]; ring
      linarith
    have hsum_lt : 2 * N * (x + y) < c * 2 ^ (m₂ + 1) := by
      have htot : N * (2 * N * (x + y)) < N * (c * 2 ^ (m₂ + 1)) := by
        have hN1 : (N - 1) * c * 2 ^ (m₂ + 1) + c * 2 ^ (m₂ + 1) = N * (c * 2 ^ (m₂ + 1)) := by
          zify [show 1 ≤ N by omega]; ring
        linarith
      exact Nat.lt_of_mul_lt_mul_left htot
    have hsum_ge : c * 2 ^ m₂ ≤ 2 * N * (x + y) := by
      have : 2 * N * y ≤ 2 * N * (x + y) := Nat.mul_le_mul_left _ (Nat.le_add_left y x)
      exact hy_b.1.trans this
    have hlvl_xy : lvl (x + y) = m₂ := lvl_eq_of_bounds hc0 hsum_ge hsum_lt
    have hle := hmax (x + y) hxyB hlvl_xy
    have hx0 := hBpos x hx
    omega
  -- Bound the number of nonempty levels L = B.image lvl by k * e
  let L : Finset ℕ := B.image lvl
  have hL_card : L.card ≤ k * e := by
    have hpart : L.card = ∑ r ∈ Finset.range e, (L.filter fun m => m % e = r).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext m
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun hm => ⟨m % e, Nat.mod_lt m he, hm, rfl⟩, fun ⟨_, _, hm, _⟩ => hm⟩
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro m hm₁ hm₂
        exact hne ((Finset.mem_filter.mp hm₁).2.symm.trans (Finset.mem_filter.mp hm₂).2)
    have hres_le : ∀ r ∈ Finset.range e, (L.filter fun m => m % e = r).card ≤ k := by
      intro r _
      let Lr := L.filter fun m => m % e = r
      have hDne : ∀ m ∈ Lr, (B.filter fun y => lvl y = m).Nonempty := by
        intro m hm
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hm).1 with ⟨y, hy, rfl⟩
        exact ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
      let rep : ℕ → ℕ := fun m =>
        if h : (B.filter fun y => lvl y = m).Nonempty then
          (B.filter fun y => lvl y = m).max' h
        else 0
      have hrep_mem : ∀ m ∈ Lr, rep m ∈ B ∧ lvl (rep m) = m ∧
          ∀ z ∈ B, lvl z = m → z ≤ rep m := by
        intro m hm
        have hne := hDne m hm
        have hdef : rep m = (B.filter fun y => lvl y = m).max' hne := dif_pos hne
        rw [hdef]
        have hmem := Finset.max'_mem (B.filter fun y => lvl y = m) hne
        refine ⟨(Finset.mem_filter.mp hmem).1, (Finset.mem_filter.mp hmem).2, fun z hz hzm => ?_⟩
        exact Finset.le_max' _ z (Finset.mem_filter.mpr ⟨hz, hzm⟩)
      let Wr := Lr.image rep
      have hWr_card : Wr.card = Lr.card := by
        apply Finset.card_image_of_injOn
        intro m₁ hm₁ m₂ hm₂ heq
        have h1 := (hrep_mem m₁ hm₁).2.1
        have h2 := (hrep_mem m₂ hm₂).2.1
        rw [← h1, ← h2, heq]
      have hWr_sub : Wr ⊆ B := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
        exact (hrep_mem m hm).1
      rw [← hWr_card]
      apply hBavoid Wr hWr_sub
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨m₁, hm₁, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨m₂, hm₂, rfl⟩
      have hmne : m₁ ≠ m₂ := fun h => hxy (congrArg rep h)
      have hmod₁ : m₁ % e = r := (Finset.mem_filter.mp hm₁).2
      have hmod₂ : m₂ % e = r := (Finset.mem_filter.mp hm₂).2
      have h1 := hrep_mem m₁ hm₁
      have h2 := hrep_mem m₂ hm₂
      rcases lt_or_gt_of_ne hmne with hlt | hgt
      · have hfar : lvl (rep m₁) + e ≤ lvl (rep m₂) := by
          rw [h1.2.1, h2.2.1]
          have hd₁ := Nat.div_add_mod m₁ e
          have hd₂ := Nat.div_add_mod m₂ e
          have hq : m₁ / e < m₂ / e := by
            by_contra hle
            push Not at hle
            nlinarith
          nlinarith
        exact hlvl_far (rep m₁) h1.1 (rep m₂) h2.1 hfar (by rw [h2.2.1]; exact h2.2.2)
      · have hfar : lvl (rep m₂) + e ≤ lvl (rep m₁) := by
          rw [h1.2.1, h2.2.1]
          have hd₁ := Nat.div_add_mod m₁ e
          have hd₂ := Nat.div_add_mod m₂ e
          have hq : m₂ / e < m₁ / e := by
            by_contra hle
            push Not at hle
            nlinarith
          nlinarith
        rw [Nat.add_comm]
        exact hlvl_far (rep m₂) h2.1 (rep m₁) h1.1 hfar (by rw [h1.2.1]; exact h1.2.2)
    rw [hpart]
    calc ∑ r ∈ Finset.range e, (L.filter fun m => m % e = r).card
        ≤ ∑ _r ∈ Finset.range e, k := Finset.sum_le_sum hres_le
      _ = k * e := by simp [mul_comm]
  -- Align B to S via φ y = 2 ^ (Mmax - lvl y) * y and rank = #{m' ∈ L | m' < m}
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hLne : L.Nonempty := hBne.image lvl
  let Mmax : ℕ := L.max' hLne
  let rank : ℕ → ℕ := fun m => (L.filter fun m' => m' < m).card
  have hrank_lt : ∀ m ∈ L, rank m < L.card := by
    intro m hm
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ L, fun heq => ?_⟩
    have : m ∈ L.filter fun m' => m' < m := heq.symm ▸ hm
    exact (lt_irrefl m) (Finset.mem_filter.mp this).2
  have hrank_strict : ∀ m₁ ∈ L, ∀ m₂ ∈ L, m₁ < m₂ → rank m₁ < rank m₂ := by
    intro m₁ hm₁ m₂ _ hlt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hlt⟩, fun heq => ?_⟩
    have : m₁ ∈ L.filter fun m' => m' < m₁ :=
      heq.symm ▸ Finset.mem_filter.mpr ⟨hm₁, hlt⟩
    exact (lt_irrefl m₁) (Finset.mem_filter.mp this).2
  let φ : ℕ → ℤ := fun y => ((2 ^ (Mmax - lvl y) * y : ℕ) : ℤ)
  let S : Finset ℤ := B.image φ
  let f : ℤ → ℕ := fun z => (B.filter fun y => φ y = z).sup fun y => rank (lvl y)
  refine ⟨S, f, ?_, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans hBA
  · have hfib_le : ∀ z ∈ S, (B.filter fun y => φ y = z).card ≤ k * e := by
      intro z _
      have hinj : Set.InjOn lvl ((B.filter fun y => φ y = z) : Set ℕ) := by
        intro y₁ hy₁ y₂ hy₂ heq
        have h1 : φ y₁ = φ y₂ :=
          (Finset.mem_filter.mp hy₁).2.trans (Finset.mem_filter.mp hy₂).2.symm
        have hnat : 2 ^ (Mmax - lvl y₁) * y₁ = 2 ^ (Mmax - lvl y₂) * y₂ :=
          Nat.cast_injective h1
        rw [heq] at hnat
        exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hnat
      have hmaps : ∀ y ∈ B.filter fun y => φ y = z, lvl y ∈ L :=
        fun y hy => Finset.mem_image_of_mem lvl (Finset.mem_filter.mp hy).1
      exact (Finset.card_le_card_of_injOn lvl hmaps hinj).trans hL_card
    have hB_le : B.card ≤ S.card * (k * e) := by
      have hEq : B.card = ∑ z ∈ S, (B.filter fun y => φ y = z).card :=
        Finset.card_eq_sum_card_fiberwise fun y hy => Finset.mem_image_of_mem φ hy
      rw [hEq]
      calc ∑ z ∈ S, (B.filter fun y => φ y = z).card
          ≤ ∑ _z ∈ S, (k * e) := Finset.sum_le_sum hfib_le
        _ = S.card * (k * e) := by simp
    nlinarith
  · intro z hz
    have hne : (B.filter fun y => φ y = z).Nonempty := by
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      exact ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
    obtain ⟨y, hy, hfy⟩ := Finset.exists_mem_eq_sup _ hne (fun y => rank (lvl y))
    rw [show f z = rank (lvl y) from hfy]
    exact (hrank_lt (lvl y) (Finset.mem_image_of_mem lvl (Finset.mem_filter.mp hy).1)).trans_le hL_card
  · intro W hWS i hWi hsafe
    by_cases hWne : W.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hWne
      have hx₀S : x₀ ∈ S := hWS hx₀
      have hfib₀ : (B.filter fun y => φ y = x₀).Nonempty := by
        rcases Finset.mem_image.mp hx₀S with ⟨y, hy, rfl⟩
        exact ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
      obtain ⟨y₀, hy₀, hfy₀⟩ := Finset.exists_mem_eq_sup _ hfib₀ (fun y => rank (lvl y))
      set m := lvl y₀
      have hmL : m ∈ L := Finset.mem_image_of_mem lvl (Finset.mem_filter.mp hy₀).1
      have hrm : rank m = i := by
        have := hWi x₀ hx₀
        change (B.filter fun y => φ y = x₀).sup (fun y => rank (lvl y)) = i at this
        omega
      let W' := B.filter fun y => lvl y = m ∧ φ y ∈ W
      have hW_le : W.card ≤ W'.card := by
        have hsurj : W ⊆ W'.image φ := by
          intro x hx
          have hfib : (B.filter fun y => φ y = x).Nonempty := by
            rcases Finset.mem_image.mp (hWS hx) with ⟨y, hy, rfl⟩
            exact ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
          obtain ⟨y, hy, hfy⟩ := Finset.exists_mem_eq_sup _ hfib (fun y => rank (lvl y))
          have hyB : y ∈ B := (Finset.mem_filter.mp hy).1
          have hφy : φ y = x := (Finset.mem_filter.mp hy).2
          have hry : rank (lvl y) = i := by
            have := hWi x hx
            change (B.filter fun y => φ y = x).sup (fun y => rank (lvl y)) = i at this
            omega
          have hly : lvl y = m := by
            have hlyL : lvl y ∈ L := Finset.mem_image_of_mem lvl hyB
            rcases lt_trichotomy (lvl y) m with hlt | heq | hgt
            · exfalso; have := hrank_strict _ hlyL _ hmL hlt; omega
            · exact heq
            · exfalso; have := hrank_strict _ hmL _ hlyL hgt; omega
          exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyB, hly, hφy ▸ hx⟩, hφy⟩
        exact (Finset.card_le_card hsurj).trans Finset.card_image_le
      refine hW_le.trans (hBavoid W' (Finset.filter_subset _ B) ?_)
      intro y₁ hy₁ y₂ hy₂ hyne hsumB
      have hy₁B : y₁ ∈ B := (Finset.mem_filter.mp hy₁).1
      have hy₂B : y₂ ∈ B := (Finset.mem_filter.mp hy₂).1
      have hl₁ : lvl y₁ = m := (Finset.mem_filter.mp hy₁).2.1
      have hl₂ : lvl y₂ = m := (Finset.mem_filter.mp hy₂).2.1
      have hx₁W : φ y₁ ∈ W := (Finset.mem_filter.mp hy₁).2.2
      have hx₂W : φ y₂ ∈ W := (Finset.mem_filter.mp hy₂).2.2
      have hxne : φ y₁ ≠ φ y₂ := by
        intro heq
        have hnat : 2 ^ (Mmax - lvl y₁) * y₁ = 2 ^ (Mmax - lvl y₂) * y₂ :=
          Nat.cast_injective heq
        rw [hl₁, hl₂] at hnat
        exact hyne (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hnat)
      have hl_sum : lvl (y₁ + y₂) = m + 1 := by
        have := hlvl_add y₁ hy₁B y₂ hy₂B (hl₁.trans hl₂.symm)
        rwa [hl₁] at this
      have hm1L : m + 1 ∈ L := hl_sum ▸ Finset.mem_image_of_mem lvl hsumB
      have hm1le : m + 1 ≤ Mmax := Finset.le_max' L (m + 1) hm1L
      have hmid : φ y₁ + φ y₂ = 2 * φ (y₁ + y₂) := by
        dsimp only [φ]
        rw [hl₁, hl₂, hl_sum]
        have hexp : Mmax - m = (Mmax - (m + 1)) + 1 := by omega
        rw [hexp, pow_succ]
        push_cast
        ring
      have hzS : φ (y₁ + y₂) ∈ S := Finset.mem_image_of_mem φ hsumB
      have hfz_le : f (φ (y₁ + y₂)) ≤ i := hsafe (φ y₁) hx₁W (φ y₂) hx₂W hxne (φ (y₁ + y₂)) hzS hmid
      have hfz_ge : rank (m + 1) ≤ f (φ (y₁ + y₂)) := by
        have hmem : y₁ + y₂ ∈ B.filter fun y => φ y = φ (y₁ + y₂) :=
          Finset.mem_filter.mpr ⟨hsumB, rfl⟩
        have hsup := Finset.le_sup (f := fun y => rank (lvl y)) hmem
        rwa [hl_sum] at hsup
      have hgt : i < rank (m + 1) := by
        rw [← hrm]
        exact hrank_strict m hmL (m + 1) hm1L (Nat.lt_succ_self m)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hWne]
      simp

end Green2R3H1

theorem OMA.solution : OMA.R_Green2_green_2_R3.H1 :=
  Green2R3H1.h1_proof
