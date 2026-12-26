import FormalConjectures.ErdosProblems.«357»

-- Reduction Erdos357.erdos_357.variants.monotone.parts.i.R3 of Erdős Problem 357 — i
-- Credit: @Ethant35

/-!
# A nonzero-frequency test for convex sequences

Author: Ethan

Distinct intervals make the prefix sums a Sidon set. A long dense example
would give a dyadic segment whose Fourier fourth moment away from zero
has a deficit of at least L^4. A deficit of at most half that size suffices.
-/

namespace OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R3

open Finset Filter Asymptotics Erdos357

/-- Finite Fourier orthogonality for the fourth moment, with the no-wrap condition
that turns congruence of pair sums into equality over the integers. -/
def H1 : Prop :=
  ∀ L q : ℕ, 0 < q → ∀ p : Fin L → ℤ, (∀ i, 0 ≤ p i ∧ 2 * p i < (q : ℤ)) →
    (∑ r ∈ range q, ‖∑ i : Fin L, Complex.exp
          (2 * Real.pi * Complex.I * (r : ℂ) * (p i : ℂ) / (q : ℂ))‖ ^ 4) =
      (q : ℝ) * ∑ i : Fin L, ∑ j : Fin L, ∑ u : Fin L, ∑ v : Fin L,
        if p i + p j = p u + p v then (1 : ℝ) else 0

/-- A sufficient spectral estimate for convex sequences. Only dyadic lengths and
moduli are needed, and all consecutive gaps are comparable to the length.
There is no restriction on additive coincidences in this hypothesis. -/
def H2 : Prop :=
  ∀ b : ℕ, ∀ᶠ s : ℕ in atTop,
    let L : ℕ := 2 ^ s
    let q : ℕ := 8 * 2 ^ b * L ^ 2
    ∀ p a : Fin L → ℤ, StrictMono a →
      (∀ i, (L : ℤ) ≤ a i ∧ a i ≤ ((2 ^ b * L : ℕ) : ℤ)) →
      (∀ i j : Fin L, i.val + 1 = j.val → p j - p i = a i) →
      2 * (q : ℝ) * (L : ℝ) ^ 2 - (L : ℝ) ^ 4 / 2 ≤
        ∑ r ∈ (range q).erase 0, ‖∑ i : Fin L, Complex.exp
          (2 * Real.pi * Complex.I * (r : ℂ) * (p i : ℂ) / (q : ℂ))‖ ^ 4

lemma strict_of_distinct {k : ℕ} {a : Fin k → ℤ} (hm : Monotone a)
    (hd : HasDistinctSums a) : StrictMono a := by
  apply hm.strictMono_of_injective
  intro i j hij
  apply singleton_inj.mp
  apply hd
  · simp only [Set.mem_ofPred_eq, coe_singleton]
    exact Set.ordConnected_singleton
  · simp only [Set.mem_ofPred_eq, coe_singleton]
    exact Set.ordConnected_singleton
  · simpa using hij

lemma term_lower {k : ℕ} {a : Fin k → ℤ} (hm : StrictMono a)
    (ha : ∀ i, 1 ≤ a i) (i : Fin k) : (i.val : ℤ) + 1 ≤ a i := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.induction with
    | zero => simpa using ha 0
    | succ i ih =>
      have ht := hm (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at *
      omega

lemma prefix_difference {k : ℕ} (a : Fin k → ℤ) {i j : Fin k} (hij : i ≤ j) :
    (∑ t ∈ Iio j, a t) - (∑ t ∈ Iio i, a t) = ∑ t ∈ Ico i j, a t := by
  have he : Iio j \ Iio i = Ico i j := by
    ext t
    simp [and_comm]
  rw [← sum_sdiff_eq_sub (Iio_subset_Iio hij), he]

lemma prefix_pairs {k : ℕ} {a : Fin k → ℤ} (ha : ∀ i, 1 ≤ a i)
    (hd : HasDistinctSums a) :
    let p (i : Fin k) := ∑ t ∈ Iio i, a t
    ∀ i j u v : Fin k, p i + p j = p u + p v →
      (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
  intro p
  have hmono : StrictMono p := by
    intro i j hij
    apply sub_pos.1
    unfold p
    rw [prefix_difference a hij.le]
    exact sum_pos (fun t _ => ha t) (nonempty_Ico.2 hij)
  have aux {i j u v : Fin k} (h : p i + p j = p u + p v) (hi : i < u) :
      i = v ∧ j = u := by
    have hu := hmono hi
    have hv : v < j := hmono.lt_iff_lt.mp (by linarith)
    have hs : p u - p i = p j - p v := by linarith
    unfold p at hs
    rw [prefix_difference a hi.le, prefix_difference a hv.le] at hs
    have he : Ico i u = Ico v j := by
      refine hd ?_ ?_ hs
      · rw [Set.mem_ofPred_eq, coe_Ico]; exact Set.ordConnected_Ico
      · rw [Set.mem_ofPred_eq, coe_Ico]; exact Set.ordConnected_Ico
    have heq : i = v := by
      have h₁ : i ∈ Ico v j := he ▸ mem_Ico.mpr ⟨le_rfl, hi⟩
      have h₂ : v ∈ Ico i u := he.symm ▸ mem_Ico.mpr ⟨le_rfl, hv⟩
      exact le_antisymm (mem_Ico.1 h₂).1 (mem_Ico.1 h₁).1
    refine ⟨heq, hmono.injective ?_⟩
    rw [heq] at h
    linarith
  intro i j u v h
  rcases lt_trichotomy i u with hi | hi | hi
  · exact Or.inr (aux h hi)
  · exact Or.inl ⟨hi, hmono.injective (by rw [hi] at h; linarith)⟩
  · obtain ⟨hu, hv⟩ := aux h.symm hi
    exact Or.inr ⟨hv.symm, hu.symm⟩

/-- For a Sidon set there are at most two completions for each ordered pair. -/
lemma energy_bound {L : ℕ} {p : Fin L → ℤ}
    (hp : ∀ i j u v, p i + p j = p u + p v → (i = u ∧ j = v) ∨ (i = v ∧ j = u)) :
    (∑ i : Fin L, ∑ j : Fin L, ∑ u : Fin L, ∑ v : Fin L,
      if p i + p j = p u + p v then (1 : ℝ) else 0) ≤ 2 * (L : ℝ) ^ 2 := by
  have hpair (i j : Fin L) :
      (∑ u : Fin L, ∑ v : Fin L, if p i + p j = p u + p v then (1 : ℝ) else 0) ≤ 2 := by
    calc
      _ ≤ ∑ u : Fin L, ∑ v : Fin L,
          ((if i = u then if j = v then (1 : ℝ) else 0 else 0) +
           (if j = u then if i = v then (1 : ℝ) else 0 else 0)) := by
        apply sum_le_sum
        intro u _
        apply sum_le_sum
        intro v _
        by_cases h : p i + p j = p u + p v
        · rcases hp i j u v h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            split_ifs <;> first | contradiction | norm_num
        · rw [if_neg h]
          split_ifs <;> norm_num
      _ = 2 := by
        simp only [sum_add_distrib, ← ite_sum_zero]
        simp
        norm_num
  calc
    _ ≤ ∑ _i : Fin L, ∑ _j : Fin L, (2 : ℝ) := sum_le_sum fun i _ => sum_le_sum fun j _ => hpair i j
    _ = _ := by simp; ring

lemma deficit {L q : ℕ} (hL : 0 < L) (hq : 0 < q) (horth : H1) (p : Fin L → ℤ)
    (hr : ∀ i, 0 ≤ p i ∧ 2 * p i < (q : ℤ))
    (hp : ∀ i j u v, p i + p j = p u + p v → (i = u ∧ j = v) ∨ (i = v ∧ j = u)) :
    (∑ r ∈ (range q).erase 0, ‖∑ i : Fin L, Complex.exp
          (2 * Real.pi * Complex.I * (r : ℂ) * (p i : ℂ) / (q : ℂ))‖ ^ 4) <
      2 * (q : ℝ) * (L : ℝ) ^ 2 - (L : ℝ) ^ 4 / 2 := by
  let F (r : ℕ) := ‖∑ i : Fin L, Complex.exp
          (2 * Real.pi * Complex.I * (r : ℂ) * (p i : ℂ) / (q : ℂ))‖ ^ 4
  have hz : F 0 = (L : ℝ) ^ 4 := by simp [F]
  have hu : ∑ r ∈ range q, F r ≤ (q : ℝ) * (2 * (L : ℝ) ^ 2) :=
    (horth L q hq p hr).trans_le (mul_le_mul_of_nonneg_left (energy_bound hp) (by positivity))
  rw [← add_sum_erase _ F (mem_range.2 hq), hz] at hu
  change (∑ r ∈ (range q).erase 0, F r) < _
  linarith [show 0 < (L : ℝ) ^ 4 by positivity]

/-- Extract the middle dyadic block, so that every gap is at least L. -/
lemma dyadic_bound (horth : H1) (hhigh : H2) (b : ℕ) :
    ∀ᶠ s : ℕ in atTop,
      ∀ n k : ℕ, n ≤ 2 ^ b * 2 ^ s → 2 ^ s + 2 ^ s ≤ k →
        ∀ a : Fin k → ℤ, Set.range a ⊆ Set.Icc 1 n → Monotone a → ¬ HasDistinctSums a := by
  filter_upwards [hhigh b] with s hs
  intro n k hn hk a ha hm hd
  let L : ℕ := 2 ^ s
  let q : ℕ := 8 * 2 ^ b * L ^ 2
  have hL : 0 < L := by unfold L; positivity
  have hq : 0 < q := by unfold q; positivity
  have hpos (i : Fin k) : 1 ≤ a i := (ha ⟨i, rfl⟩).1
  have hinc := strict_of_distinct hm hd
  let e : Fin L → Fin k := fun i => ⟨L + i.val, by change L + L ≤ k at hk; omega⟩
  have he : StrictMono e := fun i j hij =>
    show L + i.val < L + j.val from Nat.add_lt_add_left hij L
  let p (i : Fin L) := ∑ t ∈ Iio (e i), a t
  let g (i : Fin L) := a (e i)
  have hgr (i : Fin L) : (L : ℤ) ≤ g i ∧ g i ≤ ((2 ^ b * L : ℕ) : ℤ) := by
    refine ⟨?_, ((ha ⟨e i, rfl⟩).2.trans (by exact_mod_cast hn))⟩
    have ht := term_lower hinc hpos (e i)
    change (L : ℤ) ≤ a (e i)
    have hi : (e i).val = L + i.val := rfl
    omega
  have hgap (i j : Fin L) (hij : i.val + 1 = j.val) : p j - p i = g i := by
    have heij : (e i).val + 1 = (e j).val := by simp [e, hij, Nat.add_assoc]
    have hset : Ico (e i) (e j) = {e i} := by
      ext t
      simp only [mem_Ico, mem_singleton]
      omega
    unfold p g
    rw [prefix_difference a (by omega), hset, sum_singleton]
  have hr (i : Fin L) : 0 ≤ p i ∧ 2 * p i < (q : ℤ) := by
    refine ⟨sum_nonneg fun t _ => (by linarith [hpos t]), ?_⟩
    have hsize : (Iio (e i)).card ≤ 2 * L := by
      rw [Fin.card_Iio]
      change L + i.val ≤ 2 * L
      omega
    have hbound : p i ≤ ((2 * L * (2 ^ b * L) : ℕ) : ℤ) := by
      calc
        _ ≤ ∑ _t ∈ Iio (e i), (n : ℤ) := sum_le_sum fun t _ => (ha ⟨t, rfl⟩).2
        _ = (((Iio (e i)).card * n : ℕ) : ℤ) := by simp
        _ ≤ _ := by exact_mod_cast Nat.mul_le_mul hsize hn
    have hlt : 2 * (2 * L * (2 ^ b * L)) < q := by
      unfold q
      have hpos' : 0 < 2 ^ b * L ^ 2 := by positivity
      nlinarith
    exact (mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℤ) ≤ 2)).trans_lt
      (by exact_mod_cast hlt)
  have hp : ∀ i j u v, p i + p j = p u + p v → (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
    intro i j u v h
    rcases prefix_pairs hpos hd (e i) (e j) (e u) (e v) h with h' | h'
    · exact Or.inl ⟨he.injective h'.1, he.injective h'.2⟩
    · exact Or.inr ⟨he.injective h'.1, he.injective h'.2⟩
  exact (deficit hL hq horth p hr hp).not_ge (hs p g (hinc.comp he) hgr hgap)

lemma eventual_bound (horth : H1) (hhigh : H2) (M : ℕ) (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, h n ≤ n / M := by
  let b := M * 4
  have hb : M * 4 ≤ 2 ^ b := Nat.lt_two_pow_self.le
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (dyadic_bound horth hhigh b)
  filter_upwards [eventually_ge_atTop (M * (2 * 2 ^ s₀))] with n hn
  unfold Erdos357.h
  apply csSup_le'
  rintro k ⟨a, ha, hm, hd⟩
  apply (Nat.le_div_iff_mul_le hM).2
  by_contra! hc
  rw [mul_comm] at hc
  have hk : 2 * 2 ^ s₀ < k := Nat.lt_of_mul_lt_mul_left (hn.trans_lt hc)
  have hk2 : 2 ^ s₀ ≤ k / 2 := by omega
  have hkpos : k / 2 ≠ 0 := by
    have : 0 < 2 ^ s₀ := by positivity
    omega
  let s := Nat.log 2 (k / 2)
  have hs : s₀ ≤ s := by
    have hlog := Nat.log_mono_right (b := 2) hk2
    rwa [Nat.log_pow (by decide : 1 < 2)] at hlog
  have hlo : 2 ^ s ≤ k / 2 := Nat.pow_log_le_self 2 hkpos
  have hhi : k / 2 < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  rw [pow_succ] at hhi
  have hnk : n ≤ 2 ^ b * 2 ^ s := by
    calc
      n ≤ M * k := hc.le
      _ ≤ M * (4 * 2 ^ s) := Nat.mul_le_mul_left _ (by omega)
      _ = M * 4 * 2 ^ s := (mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hb
  exact hs₀ s hs n k hnk (by omega) a ha hm hd

theorem main : H1 → H2 → type_of% @Erdos357.erdos_357.variants.monotone.parts.i := by
  intro horth hhigh
  apply isLittleO_iff.2
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc
  filter_upwards [eventual_bound horth hhigh (m + 1) (by omega)] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hmul : (h n : ℝ) * ((m : ℝ) + 1) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.le_div_iff_mul_le (by omega : 0 < m + 1)).1 hn
  calc
    _ ≤ (n : ℝ) / ((m : ℝ) + 1) := (le_div_iff₀ (by positivity)).2 hmul
    _ = 1 / ((m : ℝ) + 1) * n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hm.le (by positivity)

end OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R3
