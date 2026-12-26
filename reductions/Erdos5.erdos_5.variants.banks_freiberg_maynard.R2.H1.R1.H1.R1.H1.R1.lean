import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.banks_freiberg_maynard.R2.H1.R1.H1.R1.H1.R1 of step
-- Erdos5.erdos_5.variants.banks_freiberg_maynard.R2.H1.R1.H1.R1.H1
-- Port by namespace rename of the accepted reduction
-- Erdos5.erdos_5.variants.banks_freiberg_maynard.R1.H1.R2.H1.R1; the target statement is
-- word for word the same.
-- Source: W. D. Banks, T. Freiberg, J. Maynard, On limit points of the sequence of
-- normalized prime gaps, Proc. London Math. Soc. 113 (2016) 515-539, arXiv:1404.5094.
-- Credit: @bigdegenenergy

/-!
The step is the two occupied blocks form of Theorem 4.3 (i) of the paper (m = 1, nine blocks
of size K). H1 and H2 below are word for word H1 and H2 of
reductions/Erdos5.erdos_5.variants.banks_freiberg_maynard.R1.H1.R1.H1.R1.lean, so one proof of
each leaf closes both trees.

* `H1` is the analytic input: Lemma 4.1 (exceptional modulus Z) with Theorem 4.2 (the modified
  Bombieri-Vinogradov theorem for smooth multiples coprime to Z).
* `H2` is the sieve input: the Maynard-Tao sieve of Section 4.2, conditional on the estimate of
  `H1` for the given Z.

`main` first combines them into Theorem 4.3 (i) for tuples indexed by `Fin k` with a colouring
in nine classes of equal size (`thm43`, the gluing of the reduction above). It then takes
k = 9 K with K = 16 (k₀ + 1), colours `Fin 9 × Fin K` by the first coordinate, turns the
admissibility witness v into the shift p - v % p, combines the residues r p into one residue b
by the Chinese remainder theorem, and orders the two primes so that their blocks increase.
-/

open Filter Real

namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1_H1_R1

/-- BFM Lemma 4.1 + Theorem 4.2: an exceptional prime `Z` (or `Z = 1`), of size at least
`c log log N`, outside whose multiples Bombieri-Vinogradov holds for smooth multiples. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ C : ℝ, 0 < C →
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      ∃ (K : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
        ∃ Z : ℕ, (Z = 1 ∨ (Z.Prime ∧ c * log (log (N : ℝ)) ≤ (Z : ℝ))) ∧
          (∀ q₀ : ℕ, Squarefree q₀ → (q₀ : ℝ) < (N : ℝ) ^ ε →
            (∀ p ∈ q₀.primeFactors, (p : ℝ) < (N : ℝ) ^ (ε / log (log (N : ℝ)))) →
            ∀ x : ℕ, N ≤ x → x ≤ 3 * N →
              ∃ M : ℕ → ℝ,
                (∀ q ∈ (Finset.range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter
                    (fun q => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z),
                  ∀ a : ℕ, Nat.Coprime a q →
                    |(∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q),
                        ArithmeticFunction.vonMangoldt n) -
                      (∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt n) / (q.totient : ℝ)|
                      ≤ M q) ∧
                (∑ q ∈ (Finset.range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter
                    (fun q => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z), M q) ≤
                  K * (N : ℝ) / ((q₀.totient : ℝ) * (log (N : ℝ)) ^ C))

/-- BFM Section 4.2: the Maynard-Tao sieve (Theorem 4.3 (i), m = 1) for any `Z` of size at least
`c log log N` that satisfies the modified Bombieri-Vinogradov estimate with modulus bound
`N ^ (2ε)`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 144 ∣ k →
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ 0 < C ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ K : ℝ,
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ,
          (Z = 1 ∨ (Z.Prime ∧ c * log (log (N : ℝ)) ≤ (Z : ℝ))) →
          (∀ q₀ : ℕ, Squarefree q₀ → (q₀ : ℝ) < (N : ℝ) ^ (2 * ε) →
            (∀ p ∈ q₀.primeFactors, (p : ℝ) < (N : ℝ) ^ ((2 * ε) / log (log (N : ℝ)))) →
            ∀ x : ℕ, N ≤ x → x ≤ 3 * N →
              ∃ M : ℕ → ℝ,
                (∀ q ∈ (Finset.range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter
                    (fun q => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z),
                  ∀ a : ℕ, Nat.Coprime a q →
                    |(∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q),
                        ArithmeticFunction.vonMangoldt n) -
                      (∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt n) / (q.totient : ℝ)|
                      ≤ M q) ∧
                (∑ q ∈ (Finset.range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter
                    (fun q => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z), M q) ≤
                  K * (N : ℝ) / ((q₀.totient : ℝ) * (log (N : ℝ)) ^ C)) →
          ∀ (h : Fin k → ℕ) (col : Fin k → Fin 9) (b : ℕ),
            Function.Injective h → (∀ i, h i ≤ N) →
            (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ i, ¬ p ∣ h i + r) →
            (∀ i j, i < j → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (h j : ℤ) - (h i : ℤ) →
              (p : ℝ) ≤ ε * log (N : ℝ)) →
            (∀ a : Fin 9, 9 * (Finset.univ.filter fun i => col i = a).card = k) →
            (∀ p : ℕ, p.Prime → (p : ℝ) ≤ ε * log (N : ℝ) → p ≠ Z → ∀ i, ¬ p ∣ b + h i) →
            ∃ n : ℕ, N < n ∧ n ≤ 2 * N ∧
              (∀ p : ℕ, p.Prime → (p : ℝ) ≤ ε * log (N : ℝ) → p ≠ Z → n ≡ b [MOD p]) ∧
              ∃ i j, col i ≠ col j ∧ (n + h i).Prime ∧ (n + h j).Prime

/-- Theorem 4.3 (i) with m = 1, from `H1` and `H2` (the gluing of the reduction quoted above). -/
lemma thm43 (h1 : H1) (h2 : H2) :
  ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 144 ∣ k →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ Z : ℕ, (Z = 1 ∨ (Z.Prime ∧ c * log (log (N : ℝ)) ≤ (Z : ℝ))) ∧
          ∀ (h : Fin k → ℕ) (col : Fin k → Fin 9) (b : ℕ),
            Function.Injective h → (∀ i, h i ≤ N) →
            (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ i, ¬ p ∣ h i + r) →
            (∀ i j, i < j → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (h j : ℤ) - (h i : ℤ) →
              (p : ℝ) ≤ ε * log (N : ℝ)) →
            (∀ a : Fin 9, 9 * (Finset.univ.filter fun i => col i = a).card = k) →
            (∀ p : ℕ, p.Prime → (p : ℝ) ≤ ε * log (N : ℝ) → p ≠ Z → ∀ i, ¬ p ∣ b + h i) →
            ∃ n : ℕ, N < n ∧ n ≤ 2 * N ∧
              (∀ p : ℕ, p.Prime → (p : ℝ) ≤ ε * log (N : ℝ) → p ≠ Z → n ≡ b [MOD p]) ∧
              ∃ i j, col i ≠ col j ∧ (n + h i).Prime ∧ (n + h j).Prime := by
  obtain ⟨c, hc, h1⟩ := h1
  obtain ⟨k₀, hk⟩ := h2 c hc
  refine ⟨c, hc, k₀, fun k hk0 hk144 => ?_⟩
  obtain ⟨δ, C, hδ0, hδ1, hC, ε₀, hε₀, hs⟩ := hk k hk0 hk144
  obtain ⟨ε₁, hε₁, hb⟩ := h1 δ hδ0 hδ1 C hC
  refine ⟨min ε₀ (ε₁ / 2), lt_min hε₀ (half_pos hε₁), fun ε hε hεlt => ?_⟩
  have hεa : ε < ε₀ := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hεb : ε < ε₁ / 2 := lt_of_lt_of_le hεlt (min_le_right _ _)
  obtain ⟨K, N₁, hN₁⟩ := hb (2 * ε) (by linarith) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hs ε hε hεa K
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  obtain ⟨Z, hZ, hBV⟩ := hN₁ N (le_trans (le_max_left _ _) hN)
  exact ⟨Z, hZ, hN₂ N (le_trans (le_max_right _ _) hN) Z hZ hBV⟩

/-- An admissibility witness `v` (no `h a` is `v` mod `p`) gives the shift `p - v % p`. -/
lemma shift_of_class {ι : Type*} (h : ι → ℕ) (p v : ℕ) (hp : p.Prime)
    (hv : ∀ a, ¬ Nat.ModEq p (h a) v) : ∀ a, ¬ p ∣ h a + (p - v % p) := by
  intro a hx
  apply hv a
  have hv' : v % p < p := Nat.mod_lt _ hp.pos
  have h0 : h a + (p - v % p) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hx
  have h1 := h0.add_right (v % p)
  have e1 : h a + (p - v % p) + v % p = h a + p := by omega
  rw [e1, zero_add] at h1
  have h2 : h a + p ≡ h a [MOD p] := by simp [Nat.ModEq, Nat.add_mod_right]
  exact h2.symm.trans (h1.trans (Nat.mod_modEq v p))

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1.H1 := by
  classical
  intro h1 h2
  unfold OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1.H1
  obtain ⟨c, hc, k₀, hT⟩ := thm43 h1 h2
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 16 * (k₀ + 1) := ⟨_, rfl⟩
  let e : Fin 9 × Fin q ≃ Fin (9 * q) := finProdFinEquiv
  let col : Fin (9 * q) → Fin 9 := fun i => (e.symm i).1
  have hfib : ∀ a : Fin 9, 9 * (Finset.univ.filter fun i => col i = a).card = 9 * q := by
    intro a
    congr 1
    have h3 : (Finset.univ.filter fun i => col i = a).card
        = (Finset.univ.filter fun p : Fin 9 × Fin q => p.1 = a).card :=
      Finset.card_bijective e.symm e.symm.bijective (by simp [col])
    have h4 : (Finset.univ.filter fun p : Fin 9 × Fin q => p.1 = a)
        = ({a} : Finset (Fin 9)) ×ˢ (Finset.univ : Finset (Fin q)) := by
      ext ⟨p1, p2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, and_true]
    rw [h3, h4, Finset.card_product]
    simp
  obtain ⟨ε₀, hε₀, hT⟩ := hT (9 * q) (by omega) (by subst hq; omega)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min ε₀ 1 / 2 := ⟨_, rfl⟩
  have hm : 0 < min ε₀ 1 := lt_min hε₀ one_pos
  have hεpos : 0 < ε := by rw [hε]; exact half_pos hm
  have hεlt : ε < ε₀ := by
    have h3 := min_le_left ε₀ 1
    linarith
  have hε1 : ε ≤ 1 := by
    have h3 := min_le_right ε₀ 1
    linarith
  obtain ⟨N₀, hT⟩ := hT ε hεpos hεlt
  refine ⟨q, by omega, ε, c, hεpos, hε1, hc, ?_⟩
  refine Filter.eventually_atTop.mpr ⟨max N₀ 1, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨Z, hZ, hT⟩ := hT N hN0
  refine ⟨Z, hZ, ?_⟩
  dsimp only
  intro h hinj hle hadm hsm r hr
  let h' : Fin (9 * q) → ℕ := fun i => h (e.symm i)
  have hinj' : Function.Injective h' := hinj.comp e.symm.injective
  have hle' : ∀ i, h' i ≤ N := fun i => hle _
  have hadm' : ∀ p : ℕ, p.Prime → ∃ s : ℕ, ∀ i, ¬ p ∣ h' i + s := by
    intro p hp
    obtain ⟨v, hv⟩ := hadm p hp
    exact ⟨p - v % p, fun i => shift_of_class h p v hp hv (e.symm i)⟩
  have hsm' : ∀ i j, i < j → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (h' j : ℤ) - (h' i : ℤ) →
      (p : ℝ) ≤ ε * log (N : ℝ) := by
    intro i j hij p hp hd
    have hne : h' i ≠ h' j := fun heq => (ne_of_lt hij) (hinj' heq)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hd' : (p : ℤ) ∣ ((h' j - h' i : ℕ) : ℤ) := by
        rw [Nat.cast_sub hlt.le]; exact hd
      exact hsm (e.symm i) (e.symm j) hlt p hp (Int.natCast_dvd_natCast.mp hd')
    · have hd2 : (p : ℤ) ∣ (h' i : ℤ) - (h' j : ℤ) := by
        have := dvd_neg.mpr hd
        rwa [neg_sub] at this
      have hd' : (p : ℤ) ∣ ((h' i - h' j : ℕ) : ℤ) := by
        rw [Nat.cast_sub hlt.le]; exact hd2
      exact hsm (e.symm j) (e.symm i) hlt p hp (Int.natCast_dvd_natCast.mp hd')
  have poslog : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN1)
  have hyN : ε * log (N : ℝ) ≤ N :=
    calc ε * log (N : ℝ) ≤ log N := mul_le_of_le_one_left poslog hε1
      _ ≤ N := Real.log_le_self (by positivity)
  let t : Finset ℕ := (Finset.range (N + 1)).filter
    fun p => p.Prime ∧ (p : ℝ) ≤ ε * log (N : ℝ) ∧ p ≠ Z
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset r id t
    (fun p hp => (Finset.mem_filter.mp hp).2.1.ne_zero)
    (fun p hp p' hp' hne => (Nat.coprime_primes (Finset.mem_filter.mp hp).2.1
      (Finset.mem_filter.mp hp').2.1).mpr hne)
  have hb' : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ ε * log (N : ℝ) → p ≠ Z → b ≡ r p [MOD p] := by
    intro p hp hpy hpZ
    refine hb p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp, hpy, hpZ⟩)
    have h3 : (p : ℝ) ≤ N := hpy.trans hyN
    exact Nat.lt_succ_of_le (by exact_mod_cast h3)
  have hres : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ ε * log (N : ℝ) → p ≠ Z →
      ∀ i, ¬ p ∣ b + h' i := by
    intro p hp hpy hpZ i hdvd
    exact hr (e.symm i) p ⟨hp, hpZ, hpy⟩
      ((((hb' p hp hpy hpZ).add_right (h' i)).dvd_iff dvd_rfl).mp hdvd)
  obtain ⟨n, hnN, hn2N, hncong, i, j, hcol, hpi, hpj⟩ :=
    hT h' col b hinj' hle' hadm' hsm' hfib hres
  refine ⟨n, hnN, hn2N, fun p hp => (hncong p hp.1 hp.2.2 hp.2.1).trans
    (hb' p hp.1 hp.2.2 hp.2.1), ?_⟩
  rcases lt_or_gt_of_ne hcol with hlt | hlt
  · exact ⟨e.symm i, e.symm j, hlt, hpi, hpj⟩
  · exact ⟨e.symm j, e.symm i, hlt, hpj, hpi⟩

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1_H1_R1
