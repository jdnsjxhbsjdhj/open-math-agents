import OMAStatements.S_quadratic_two_way_capacity_additive_gaussian_noise
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Credit: @manolosake

A route through finite blocks of unrestricted output size at fixed error.
The number of output pairs k may grow with the block length. No single-pair
cost bound or monotonicity in the channel parameter is assumed. The last
hypothesis is necessary, as shown by the extraction lemma below.

Use 8q independent blocks. The decoder targets at most 2kq pairs and can
spend 6kq syndrome bits. Separate the binomial tail for more than q bad
blocks from the collision term for the radius-q list over an alphabet of
size 4^k. The operational coding step and the optical construction remain
obligations. The first two estimates alone do not implement a decoder.
-/

namespace OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R2

open Filter OMA.S_quadratic_two_way_capacity_additive_gaussian_noise

/-- Uniform upper tail for independent blocks of error probability p. -/
def H1 : Prop :=
  ∀ (q : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 / 10 →
    (∑ i ∈ Finset.range (8*q+1), if q < i then
        p^i * (1-p)^(8*q-i) * ((8*q).choose i : ℝ) else 0) ≤ (49 / 50 : ℝ)^q

/-- The radius-q list divided by the number of available syndromes. -/
def H2 : Prop :=
  ∀ (k q : ℕ), 0 < k →
    (∑ i ∈ Finset.range (q+1), ((4 : ℝ)^k - 1)^i * ((8*q).choose i : ℝ)) /
      ((64 : ℝ)^k)^q ≤ (31 / 32 : ℝ)^q

/-- Finite operational coding lemma. The error target is a tail plus
a collision bound. All channel calls, including padding, are charged. -/
def H3 : Prop :=
  ∀ (δ : ℝ) (n k : ℕ), 0 < δ → δ < 1 → 0 < n → 0 < k →
    (∃ f : Amplitude → ℝ, Protocol (1-δ) (2^k) n f ∧ (9 : ℝ) / 10 ≤ f initial) →
    ∀ (q N r : ℕ), 0 < q → 8*q*n ≤ N → r ≤ 2*k*q →
      ∃ (g : Amplitude → ℝ) (p : ℝ), Protocol (1-δ) (2^r) N g ∧
        0 ≤ p ∧ p ≤ 1/10 ∧ g initial ≤ 1 ∧
        1 - (∑ i ∈ Finset.range (8*q+1), if q < i then
            p^i * (1-p)^(8*q-i) * ((8*q).choose i : ℝ) else 0) -
          (∑ i ∈ Finset.range (q+1), ((4 : ℝ)^k - 1)^i * ((8*q).choose i : ℝ)) /
            ((64 : ℝ)^k)^q ≤ g initial

/-- One finite block at each margin suffices. There is no upper bound
on its length and the fidelity threshold is fixed independently of k. -/
def H4 : Prop :=
  ∃ c δ₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ c * δ^2 * n ≤ k ∧
        ∃ f : Amplitude → ℝ, Protocol (1-δ) (2^k) n f ∧ (9 : ℝ)/10 ≤ f initial

/-- In the converse direction extract a finite block directly from the
operational supremum, even if the supremum is infinite or unattained. -/
lemma extract_block (δ a : ℝ) (ha : 0 < a) (h : ENNReal.ofReal a < capacity δ) :
    ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ a * n ≤ k ∧
      ∃ f : Amplitude → ℝ, Protocol (1-δ) (2^k) n f ∧ (9 : ℝ)/10 ≤ f initial := by
  obtain ⟨_, ⟨R, ⟨_, f, valid, limit⟩, rfl⟩, hR⟩ := lt_sSup_iff.mp h
  have gap : 0 < R - a :=
    sub_pos.mpr ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.le).mp hR)
  have hf : ∀ᶠ n in atTop, (9 : ℝ)/10 < f n initial :=
    limit.eventually (lt_mem_nhds (by norm_num : (9 : ℝ)/10 < 1))
  have hl : ∀ᶠ n : ℕ in atTop, 1 / (R-a) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨n, hn, hfid, hlong⟩ := ((eventually_gt_atTop (0 : ℕ)).and (hf.and hl)).exists
  have bound : a * n < (⌊(n : ℝ) * R⌋₊ : ℝ) := by
    linarith only [Nat.lt_floor_add_one ((n : ℝ)*R), (div_lt_iff₀ gap).mp hlong]
  exact ⟨n, _, hn, Nat.cast_pos.mp (lt_trans (mul_pos ha (Nat.cast_pos.mpr hn)) bound),
    bound.le, f n, valid n, hfid.le⟩

/-- A quadratic capacity lower bound forces H4 with half its constant.
The rate used to extract each block may depend on the noise margin. -/
lemma necessary (c δ₀ : ℝ) (hc : 0 < c) (hδ₀ : 0 < δ₀) (htop : δ₀ < 1)
    (rate : ∀ δ : ℝ, 0 < δ → δ < δ₀ → ENNReal.ofReal (c * δ^2) ≤ capacity δ) : H4 := by
  refine ⟨c/2, δ₀, by positivity, hδ₀, htop, ?_⟩
  intro δ hδ hsmall
  apply extract_block δ (c/2 * δ^2) (by positivity)
  refine lt_of_lt_of_le ?_ (rate δ hδ hsmall)
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
  linarith only [show 0 < c * δ^2 by positivity]

private lemma filler (t : ℝ) (d n : ℕ) : ∃ f, Protocol t d n f := by
  induction n with
  | zero => exact ⟨_, .finish⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    exact ⟨_, .transmit f hf⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_quadratic_two_way_capacity_additive_gaussian_noise.main := by
  intro tail volume coding blocks
  obtain ⟨c, δ₀, hc, hδ₀, htop, atMargin⟩ := blocks
  refine ⟨c/8, δ₀, by positivity, hδ₀, htop, ?_⟩
  intro δ hδ hsmall
  obtain ⟨n,k,hn,hk,cost,source⟩ := atMargin δ hδ hsmall
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let R : ℝ := k / (8 * (n : ℝ))
  have hR : 0 ≤ R := by unfold R; positivity
  have lower : c/8 * δ^2 ≤ R := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (n : ℝ))).mpr
    linarith only [cost]
  refine (ENNReal.ofReal_le_ofReal lower).trans ?_
  suffices rate : Achievable δ R from le_sSup ⟨R, rate, rfl⟩
  let q : ℕ → ℕ := fun N => N / (8*n)
  have den : 0 < 8*n := by omega
  have tend : Tendsto q atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    exact (eventually_ge_atTop (b*(8*n))).mono fun N hN => (Nat.le_div_iff_mul_le den).mpr hN
  have atN : ∀ N : ℕ, ∃ g, Protocol (1-δ) (2^⌊(N : ℝ)*R⌋₊) N g ∧
      (0 < q N → 1 - (49/50 : ℝ)^(q N) - (31/32 : ℝ)^(q N) ≤ g initial ∧
        g initial ≤ 1) := by
    intro N
    by_cases hq : 0 < q N
    · have fit : 8 * q N * n ≤ N := by
        rw [show 8 * q N * n = q N * (8*n) by ring]
        exact Nat.div_mul_le_self _ _
      have size : N ≤ 2 * q N * (8*n) := by
        have h := Nat.lt_mul_div_succ N den
        rw [Nat.mul_comm] at h
        exact le_trans h.le (Nat.mul_le_mul_right _ (show q N + 1 ≤ 2 * q N by omega))
      have out : ⌊(N : ℝ)*R⌋₊ ≤ 2*k*q N := by
        apply Nat.floor_le_of_le
        have hsize : (N : ℝ) ≤ 2 * (q N : ℝ) * (8 * (n : ℝ)) := by exact_mod_cast size
        unfold R
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        push_cast
        linarith only [mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg (α := ℝ) k)]
      obtain ⟨g,p,legal,hp,hp',upper,lower'⟩ :=
        coding δ n k hδ (hsmall.trans htop) hn hk source (q N) N _ hq fit out
      refine ⟨g, legal, fun _ => ⟨?_, upper⟩⟩
      exact (sub_le_sub (sub_le_sub_left (tail _ p hp hp') 1) (volume k (q N) hk)).trans lower'
    · obtain ⟨g,hg⟩ := filler (1-δ) (2^⌊(N : ℝ)*R⌋₊) N
      exact ⟨g, hg, fun hpos => (hq hpos).elim⟩
  choose g legal good using atN
  refine ⟨hR, g, legal, ?_⟩
  have tail0 := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 49/50) (by norm_num)).comp tend
  have vol0 := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 31/32) (by norm_num)).comp tend
  have both := ((tendsto_const_nhds (x := (1 : ℝ))).sub tail0).sub vol0
  rw [sub_zero, sub_zero] at both
  have ok := (tend.eventually (eventually_gt_atTop 0)).mono fun N hN => good N hN
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' both tendsto_const_nhds
    (ok.mono fun _ h => h.1) (ok.mono fun _ h => h.2)

end OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R2
