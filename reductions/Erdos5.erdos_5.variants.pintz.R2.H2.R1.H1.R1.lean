import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.pintz.R2.H2.R1.H1.R1 of step
-- Erdos5.erdos_5.variants.pintz.R2.H2.R1.H1
-- Credit: @bigdegenenergy
-- H1 and H2 are word for word the hypotheses of
-- Erdos5.erdos_5.variants.pintz.R1.H1.R2.H1.R1 (modified Bombieri-Vinogradov with an
-- exceptional modulus, and the coloured Maynard-Tao sieve), so one proof closes both trees.

/-!
The one-offset-per-place sieve from the coloured Maynard-Tao sieve. Take k = 9 t
offsets, coloured by the first coordinate of Fin 9 x Fin t; two primes of different
colours are two primes. The residues r p are merged into one residue b by the
Chinese remainder theorem, and admissibility and smoothness are translated.
-/

open Filter Real
open scoped Topology
namespace OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1

/-- Modified Bombieri-Vinogradov with one exceptional modulus Z. -/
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

/-- Coloured Maynard-Tao sieve (BFM Theorem 4.3 (i), m = 1). -/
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

lemma adm_conv {k p : ℕ} (hp : p.Prime) (h : Fin k → ℕ) (v : ℕ)
    (hv : ∀ a, ¬ Nat.ModEq p (h a) v) : ∃ r : ℕ, ∀ i, ¬ p ∣ h i + r := by
  refine ⟨p - v % p, fun i hd => hv i ?_⟩
  have hlt : v % p < p := Nat.mod_lt _ hp.pos
  have h1 : Nat.ModEq p (h i + (p - v % p)) (v % p + (p - v % p)) := by
    have e : v % p + (p - v % p) = p := by omega
    rw [e]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
  exact (Nat.ModEq.add_right_cancel' _ h1).trans (Nat.mod_modEq v p)

lemma col_card (t : ℕ) (a : Fin 9) :
    9 * (Finset.univ.filter fun i : Fin (9 * t) => (finProdFinEquiv.symm i).1 = a).card
      = 9 * t := by
  congr 1
  have e : (Finset.univ.filter fun i : Fin (9 * t) => (finProdFinEquiv.symm i).1 = a).map
      finProdFinEquiv.symm.toEmbedding = ({a} : Finset (Fin 9)) ×ˢ (Finset.univ : Finset (Fin t)) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding, Finset.mem_product, Finset.mem_singleton, and_true]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      exact ⟨finProdFinEquiv x, by simpa using hx, by simp⟩
  rw [← Finset.card_map finProdFinEquiv.symm.toEmbedding, e, Finset.card_product]
  simp

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1.H1 := by
  classical
  intro ebv mt _bv
  obtain ⟨c, hc, ebv⟩ := ebv
  obtain ⟨k₀, hk₀⟩ := mt c hc
  let t : ℕ := 16 * (k₀ + 1)
  have hk : k₀ ≤ 9 * t := by omega
  have h144 : 144 ∣ 9 * t := ⟨k₀ + 1, by omega⟩
  obtain ⟨δ, C, hδ, hδ2, hC, ε₀, hε₀, sv⟩ := hk₀ (9 * t) hk h144
  obtain ⟨ε₁, hε₁, bvε⟩ := ebv δ hδ hδ2 C hC
  refine ⟨9 * t, min (ε₀ / 2) (min (ε₁ / 4) 1), lt_min (by linarith) (lt_min (by linarith) one_pos),
    fun ε hε hεle => ⟨c, hc, ?_⟩⟩
  have hεa : ε < ε₀ := by linarith [min_le_left (ε₀ / 2) (min (ε₁ / 4) 1)]
  have hεb : 2 * ε < ε₁ := by
    linarith [min_le_right (ε₀ / 2) (min (ε₁ / 4) 1), min_le_left (ε₁ / 4) (1 : ℝ)]
  have hε1 : ε ≤ 1 := by
    linarith [min_le_right (ε₀ / 2) (min (ε₁ / 4) 1), min_le_right (ε₁ / 4) (1 : ℝ)]
  obtain ⟨K, N₁, hN₁⟩ := bvε (2 * ε) (by linarith) hεb
  obtain ⟨N₂, hN₂⟩ := sv ε hε hεa K
  filter_upwards [eventually_ge_atTop (max 1 (max N₁ N₂))] with N hN
  obtain ⟨Z, exc, bvc⟩ := hN₁ N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  refine ⟨Z, exc, fun h inj hle adm sm r safe => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have smallN : ∀ p : ℕ, (p : ℝ) ≤ ε * log N → p ≤ N := by
    intro p hp
    have poslog : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN1)
    have : (p : ℝ) ≤ N :=
      calc (p : ℝ) ≤ ε * log N := hp
           _ ≤ log N := mul_le_of_le_one_left poslog hε1
           _ ≤ N := Real.log_le_self (by positivity)
    exact_mod_cast this
  let T : Finset ℕ := (Finset.range (N + 1)).filter
    (fun p => p.Prime ∧ p ≠ Z ∧ (p : ℝ) ≤ ε * log N)
  have memT : ∀ p, (p.Prime ∧ p ≠ Z ∧ (p : ℝ) ≤ ε * log N) → p ∈ T := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := smallN p hp.2.2; omega), hp⟩
  let crt := Nat.chineseRemainderOfFinset r id T
    (fun p hp => (Finset.mem_filter.mp hp).2.1.ne_zero)
    (fun p hp q hq hpq => (Nat.coprime_primes (Finset.mem_filter.mp hp).2.1
      (Finset.mem_filter.mp hq).2.1).mpr hpq)
  let b : ℕ := crt.1
  have hb : ∀ p, (p.Prime ∧ p ≠ Z ∧ (p : ℝ) ≤ ε * log N) → Nat.ModEq p b (r p) :=
    fun p hp => crt.2 p (memT p hp)
  let col : Fin (9 * t) → Fin 9 := fun i => (finProdFinEquiv.symm i).1
  obtain ⟨n, hn1, hn2, hcong, i, j, hij, pi, pj⟩ := hN₂ N
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)) Z exc bvc h col b inj hle
    (fun p hp => by
      obtain ⟨v, hv⟩ := adm p hp
      exact adm_conv hp h v hv)
    (fun i j hij p hp hd => by
      rcases lt_trichotomy (h i) (h j) with hl | he | hg
      · exact sm i j hl p hp (Int.natCast_dvd_natCast.mp (by rw [Nat.cast_sub hl.le]; exact hd))
      · exact absurd (inj he) hij.ne
      · exact sm j i hg p hp (Int.natCast_dvd_natCast.mp
          (by rw [Nat.cast_sub hg.le]; exact dvd_sub_comm.mp hd)))
    (fun a => col_card t a)
    (fun p hp hpe hpZ i hd => by
      have hs : p.Prime ∧ p ≠ Z ∧ (p : ℝ) ≤ ε * log N := ⟨hp, hpZ, hpe⟩
      apply safe i p hs
      exact (((hb p hs).add_right (h i)).dvd_iff (dvd_refl p)).mp hd)
  refine ⟨n, hn1, hn2, fun p hp => (hcong p hp.1 hp.2.2 hp.2.1).trans (hb p hp), ?_⟩
  have hne : i ≠ j := fun e => hij (by rw [e])
  rcases lt_or_gt_of_ne hne with hl | hg
  · exact ⟨i, j, hl, pi, pj⟩
  · exact ⟨j, i, hg, pj, pi⟩

end OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1
