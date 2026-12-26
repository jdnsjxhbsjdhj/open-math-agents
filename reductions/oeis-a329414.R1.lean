import OMAStatements.S_oeis_a329414

/-!
# A329414 via isolated positions and scaled prefix counts

Hasler's conjecture for the sequence of Angelini and Falcoz
(https://oeis.org/A329414). The statement is by Sudharsan Rajendiran.

Call a position isolated if its term makes no prime sum with a different
term within distance five. Replacing an isolated term can be checked
against the *entire* original continuation, including the next five places.
We do not assume that a legal finite prefix is extendible.

The desk notes of @jh005479-sudo and @wzwzwz9394 discuss insertions
and growth estimates. Here the finite bound charges isolated positions
to small values, primes, or the *number* of terms above a cutoff.
The sizes of those outliers are unrestricted. In particular the second
hypothesis asks for no bound on the mean or the maximum.
-/

-- Credit: @moussan
namespace OMA.R_oeis_a329414_R1
open OMA.S_oeis_a329414 Finset Classical

/-- A positive fraction of isolated positions along arbitrarily long prefixes. -/
def H1 : Prop :=
  ∀ s : ℕ → ℕ, IsLexEarliest s → ∃ D : ℕ, 0 < D ∧ ∀ N : ℕ, ∃ n ≥ N,
    n < D * ((range n).filter fun i =>
      ∀ j : ℕ, j ≤ i+5 → i ≤ j+5 → i ≠ j → ¬ (s i + s j).Prime).card

/-- Tightness of the empirical distributions of s(i)/n. The extra five
indices account for windows crossing the right boundary. -/
def H2 : Prop :=
  ∀ s : ℕ → ℕ, IsLexEarliest s → ∀ d : ℕ, 0 < d → ∃ C N : ℕ, ∀ n ≥ N,
    d * ((range (n+5)).filter fun i => C*n < s i).card < n

lemma replace_one {s : ℕ → ℕ} (hs : IsValid s) {m i : ℕ} (hm : 0 < m)
    (missing : ∀ j, s j ≠ m)
    (old : ∀ j, j ≤ i+5 → i ≤ j+5 → i ≠ j → ¬ (s i + s j).Prime)
    (new : ∀ j, j ≤ i+5 → i ≤ j+5 → i ≠ j → ¬ (m + s j).Prime) :
    IsValid (Function.update s i m) := by
  refine ⟨?_,?_,?_⟩
  · intro k
    by_cases h : k = i
    · subst k
      simpa using hm
    · rw [Function.update_of_ne h]
      exact hs.1 k
  · intro j k eq
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · exact hk.symm
      rw [Function.update_self,Function.update_of_ne hk] at eq
      exact (missing k eq.symm).elim
    rw [Function.update_of_ne hj] at eq
    by_cases hk : k = i
    · subst k
      rw [Function.update_self] at eq
      exact (missing j eq).elim
    rw [Function.update_of_ne hk] at eq
    exact hs.2.1 eq
  · intro k
    rw [← hs.2.2 k]
    unfold primeSums
    apply congrArg Finset.card
    ext ⟨x,y⟩
    simp only [mem_filter,mem_product,mem_range]
    refine and_congr_right fun h => and_congr_right fun hxy => ?_
    by_cases hx : k+x = i
    · have hy : k+y ≠ i := by omega
      rw [hx,Function.update_self,Function.update_of_ne hy]
      exact iff_of_false (new _ (by omega) (by omega) (Ne.symm hy))
        (old _ (by omega) (by omega) (Ne.symm hy))
    rw [Function.update_of_ne hx]
    by_cases hy : k+y = i
    · rw [hy,Function.update_self,add_comm (s (k+x)) m,add_comm (s (k+x)) (s i)]
      exact iff_of_false (new _ (by omega) (by omega) (Ne.symm hx))
        (old _ (by omega) (by omega) (Ne.symm hx))
    rw [Function.update_of_ne hy]

lemma blocked {s : ℕ → ℕ} (hs : IsLexEarliest s) {m i : ℕ} (hm : 0 < m)
    (missing : ∀ j, s j ≠ m)
    (old : ∀ j, j ≤ i+5 → i ≤ j+5 → i ≠ j → ¬ (s i + s j).Prime)
    (hi : m ≤ s i) :
    ∃ j, j ≤ i+5 ∧ i ≤ j+5 ∧ i ≠ j ∧ (m + s j).Prime := by
  by_contra! new
  apply hs.2 _ (replace_one hs.1 hm missing old new)
  refine ⟨i,fun j hj => Function.update_of_ne hj.ne _ _,?_⟩
  rw [Function.update_self]
  exact lt_of_le_of_ne hi (missing i).symm

/-- A finite bound valid for any cutoff X, with no growth hypothesis. -/
theorem isolation_bound {s : ℕ → ℕ} (hs : IsLexEarliest s) {m : ℕ}
    (hm : 0 < m) (missing : ∀ j, s j ≠ m) (n X : ℕ) :
    ((range n).filter fun i =>
      ∀ j : ℕ, j ≤ i+5 → i ≤ j+5 → i ≠ j → ¬ (s i + s j).Prime).card ≤
      m + (Nat.primeCounting (m+X) + ((range (n+5)).filter fun j => X < s j).card) * 11 := by
  let A := (range n).filter fun i => s i < m
  let B := (range (n+5)).filter fun j => s j ≤ X ∧ (m+s j).Prime
  let C := (range (n+5)).filter fun j => X < s j
  have small : A.card ≤ (range m).card := by
    apply card_le_card_of_injOn s
    · exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
    · exact hs.1.2.1.injOn
  rw [card_range] at small
  have primes : B.card ≤ (m+X).primesLE.card := by
    apply card_le_card_of_injOn (fun j => m+s j)
    · intro j hj
      obtain ⟨_,h,p⟩ := mem_filter.mp hj
      exact Nat.mem_primesLE.mpr ⟨Nat.add_le_add_left h _,p⟩
    · intro j _ k _ e
      exact hs.1.2.1 (Nat.add_left_cancel e)
  rw [Nat.primesLE_card_eq_primeCounting] at primes
  let cover := ((B ∪ C) ×ˢ range 11).image fun p => p.1 + p.2 - 5
  have size : cover.card ≤ (Nat.primeCounting (m+X) + C.card) * 11 := by
    apply card_image_le.trans
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ ((card_union_le _ _).trans (Nat.add_le_add_right primes _))
  refine le_trans (b := (A ∪ cover).card) (card_le_card ?_)
    ((card_union_le _ _).trans (Nat.add_le_add small size))
  intro i hi
  obtain ⟨h,old⟩ := mem_filter.mp hi
  by_cases lo : s i < m
  · exact mem_union_left _ (mem_filter.mpr ⟨h,lo⟩)
  obtain ⟨j,hj,le,_,pr⟩ := blocked hs hm missing old (le_of_not_gt lo)
  have lt := mem_range.mp h
  have jn : j ∈ range (n+5) := mem_range.mpr (by omega)
  have bad : j ∈ B ∪ C := by
    rcases le_or_gt (s j) X with a|a
    · exact mem_union_left _ (mem_filter.mpr ⟨jn,a,pr⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨jn,a⟩)
  apply mem_union_right
  exact mem_image.mpr ⟨(j,i+5-j),mem_product.mpr ⟨bad,mem_range.mpr (by omega)⟩,
    by dsimp only; omega⟩

open Filter Topology

-- Prime density lemma by @CubeJerry.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1197e69323f59f651971af5bb869fa8f8f4bbe5a/proofs/oeis-a352824.lean#L550-L565 (via LTS Wiki)
lemma prime_density_zero :
    Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hup := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  have hlim := hlog.const_div_atTop (Real.log 4 + 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Filter.Eventually.of_forall fun n => by positivity
  · filter_upwards [hup, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    simp only [Nat.floor_natCast] at hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    apply (div_le_iff₀ hnR).2
    calc
      (Nat.primeCounting n : ℝ) ≤ (Real.log 4 + 1) * n / Real.log n := hn
      _ = ((Real.log 4 + 1) / Real.log n) * n := by ring

lemma sparse (D C : ℕ) (hD : 0 < D) (hC : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, D * Nat.primeCounting (C*n) < n := by
  have pos : (0 : ℝ) < 1 / ((D : ℝ) * C) := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 (prime_density_zero.eventually (gt_mem_nhds pos))
  refine ⟨N+1,?_⟩
  intro n hn
  have ge : n ≤ C*n := Nat.le_mul_of_pos_left n hC
  have gt : 0 < C*n := by omega
  have h : (Nat.primeCounting (C*n) : ℝ) / ((C*n : ℕ) : ℝ) < 1 / ((D : ℝ) * C) :=
    hN (C*n) (by omega)
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at h
  have b : Nat.primeCounting (C*n) * (D*C) < C*n := by exact_mod_cast h
  rw [show Nat.primeCounting (C*n) * (D*C) = C * (D * Nat.primeCounting (C*n)) by ring] at b
  exact Nat.lt_of_mul_lt_mul_left b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329414.main := by
  intro isolated tight s hs m hm
  by_contra! missing
  obtain ⟨D,hd,large⟩ := isolated s hs
  obtain ⟨C,N,outliers⟩ := tight s hs (33*D) (by omega)
  obtain ⟨M,few⟩ := sparse (33*D) (C+1) (by omega) (by omega)
  obtain ⟨n,hn,many⟩ := large (N+M+m+3*D*m+1)
  have h1 := outliers n (by omega)
  have h2 := few n (by omega)
  have p : m+C*n ≤ (C+1)*n := by rw [add_mul,one_mul]; omega
  have h3 := Nat.mul_le_mul_left (33*D) (Nat.monotone_primeCounting p)
  have h4 := Nat.mul_le_mul_left D (isolation_bound hs hm missing n (C*n))
  have h5 : 3*D*m < n := by omega
  linarith only [many,h1,h2,h3,h4,h5]

end OMA.R_oeis_a329414_R1
