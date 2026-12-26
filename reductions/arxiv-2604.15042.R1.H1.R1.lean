import OMAReductions.R_arxiv_2604_15042_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

-- Reduction arxiv-2604.15042.R1.H1.R1 of step arxiv-2604.15042.R1.H1
-- Credit: @marksbuild

/-!
# Lau's short intervals: quantitative exceptional set and localized estimates

For the precise varying length in the parent and fixed C ≥ 1 we prove
unconditionally that, for large X, at most 40X/(C log X) endpoints in
[X,2X) can violate its first moment bound. See density for explicit
thresholds and almostAll for the density-zero formulation.

The proof selects primes through the fourth root whose reciprocal sum S
lies between log log X - 4 and log log X. In sums over translates of a
fixed window, distinct primes cost just one rounding error per pair of
positions by coprimality. For equal primes only congruent positions can
interact. This gives a variance bound XhS + E² + 2hSE where E = h times
the number of selected primes. The comparison of lengths lets us use a
common suffix length h throughout a dyadic interval.

The two remaining hypotheses ask for uniform LOCAL bounds on fractional
parts. For each endpoint N, take all K+1 intervals obtained by cutting K
positions from the two ends of the window, in all possible proportions.
Split the primes above H and up to the fourth root of N into two bands at
exp(sqrt(log N)). For each band measure the positive part of the sum of
changes in the fractional parts of r/p from left to right. We ask for a
bound on its mean square over the K+1 choices of cut. Neither hypothesis
uses the prime factors of any integer in the window.

The theorem globalEnergy bounds the corresponding sum over a full
initial segment. The difficulty left is the localization. If the full
window has a low count, EVERY shortened interval has positive total
deficit even after discarding all the primes through H. This is proved
in localLoss and obstruction. The sufficient conditions may be stronger
than the parent statement.

The analytic part of the prime reciprocal lower bound adapts the
credited proof by PrimordialAA via the LTS Wiki. The harmonic-product
argument uses division by a single prime at each induction step.
-/

namespace OMA.R_arxiv_2604_15042_R1_H1_R1

open Finset Filter Real OMA.S_arxiv_2604_15042

/-- Local mean square of positive fractional-part drift in the lower band. -/
def H1 : Prop :=
  ∃ c : ℝ, ∀ C : ℝ, c ≤ C → ∀ᶠ N : ℕ in atTop,
    let L := logLog (N:ℝ)
    let H := ⌊C*log (N:ℝ)*√L⌋₊
    let K := ⌊(H:ℝ)/(L+1)⌋₊
    let h := H-K
    let T := ⌊exp (√(log (N:ℝ)))⌋₊
    let B := (Ioc H N.sqrt.sqrt).filter Nat.Prime
    let E := fun P : Finset ℕ => ∑ j ∈ range (K+1),
      let r := N-H+j
      (max 0 (∑ p ∈ P, ((((r+h)%p:ℕ):ℝ) - ((r%p:ℕ):ℝ))/p))^2
    E (B.filter (· ≤ T)) ≤ (K+1:ℝ)*(H^2*√L/16)

/-- Local mean square of positive fractional-part drift in the upper band. -/
def H2 : Prop :=
  ∃ c : ℝ, ∀ C : ℝ, c ≤ C → ∀ᶠ N : ℕ in atTop,
    let L := logLog (N:ℝ)
    let H := ⌊C*log (N:ℝ)*√L⌋₊
    let K := ⌊(H:ℝ)/(L+1)⌋₊
    let h := H-K
    let T := ⌊exp (√(log (N:ℝ)))⌋₊
    let B := (Ioc H N.sqrt.sqrt).filter Nat.Prime
    let E := fun P : Finset ℕ => ∑ j ∈ range (K+1),
      let r := N-H+j
      (max 0 (∑ p ∈ P, ((((r+h)%p:ℕ):ℝ) - ((r%p:ℕ):ℝ))/p))^2
    E (B.filter (T < ·)) ≤ (K+1:ℝ)*(H^2*√L/16)

/-- Adding a prime p to S costs at most a factor 1/(1-1/p):
the numbers divisible by p map back into the new set by division. -/
lemma harmonicProduct (N : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    let A := fun T : Finset ℕ => (Icc 1 N).filter (fun n => n.primeFactors ⊆ T)
    ∑ n ∈ A S, (1:ℝ)/n ≤ ∏ p ∈ S, (1-(p:ℝ)⁻¹)⁻¹ := by
  intro A
  induction S using Finset.induction_on with
  | empty =>
    have inc : A ∅ ⊆ {1} := by
      intro n hn
      obtain ⟨hl,hd⟩ := mem_filter.mp hn
      have h := (mem_Icc.mp hl).1
      rw [mem_singleton]
      by_contra hne
      exact notMem_empty _ (hd (Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime hne,Nat.minFac_dvd _,by omega⟩))
    apply (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by positivity)).trans
    simp
  | @insert p S hp ih =>
    let T := A (insert p S)
    have hpr := hs p (mem_insert_self _ _)
    have fer : (1:ℝ) < p := by exact_mod_cast hpr.one_lt
    have hu : 0 < 1-(p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ fer)
    have sub : T.filter (fun n => ¬ p ∣ n) ⊆ A S := by
      intro n hn
      obtain ⟨hm,hnd⟩ := mem_filter.mp hn
      obtain ⟨hl,hd⟩ := mem_filter.mp hm
      refine mem_filter.mpr ⟨hl,fun q hq => ?_⟩
      rcases mem_insert.mp (hd hq) with rfl|h
      · exact False.elim (hnd (Nat.dvd_of_mem_primeFactors hq))
      · exact h
    let D := T.filter (fun n => p ∣ n)
    have inc : (D.image (· / p)) ⊆ T := by
      intro m hm
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
      obtain ⟨hm,hd⟩ := mem_filter.mp hn
      obtain ⟨hl,hf⟩ := mem_filter.mp hm
      obtain ⟨l,u⟩ := mem_Icc.mp hl
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd l hd) hpr.pos,
        (Nat.div_le_self _ _).trans u⟩,fun d ht => ?_⟩
      exact hf (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors ht,
        dvd_trans (Nat.dvd_of_mem_primeFactors ht) (Nat.div_dvd_of_dvd hd),by omega⟩)
    have inj : Set.InjOn (· / p) (D : Set ℕ) := by
      intro a ha b hb eq
      change a / p = b / p at eq
      rw [← Nat.div_mul_cancel (mem_filter.mp ha).2,eq,Nat.div_mul_cancel (mem_filter.mp hb).2]
    have divsum : ∑ n ∈ D, (1:ℝ)/n ≤ (p:ℝ)⁻¹ * ∑ n ∈ T, (1:ℝ)/n := by
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (1:ℝ)/n) inc
          (fun _ _ _ => by positivity)) (by positivity : 0 ≤ (p:ℝ)⁻¹))
      rw [sum_image inj,mul_sum]
      apply le_of_eq
      refine sum_congr rfl fun n hn => ?_
      have eq : (n:ℝ) = (p:ℝ) * ((n/p : ℕ):ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (mem_filter.mp hn).2).symm
      change (1:ℝ)/n = (p:ℝ)⁻¹ * (1/((n/p:ℕ):ℝ))
      rw [eq,one_div,mul_inv,one_div]
    have rest := (sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (1:ℝ)/n)
      sub (fun _ _ _ => by positivity)).trans (ih (fun q hq => hs q (mem_insert_of_mem hq)))
    rw [prod_insert hp,← div_eq_inv_mul,le_div_iff₀ hu]
    have split := sum_filter_add_sum_filter_not T (fun n => p ∣ n) (fun n => (1:ℝ)/n)
    change (∑ n ∈ T, (1:ℝ)/n) * _ ≤ _
    unfold D at divsum
    linarith

-- The analytic estimate below is adapted from PrimordialAA.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f03d2a93344003b71dd3cf0ddc6d2e871ce0b9d2/proofs/mse-4818235.lean#L190-L270 (via LTS Wiki)
lemma sum_inv_prime_ge (N : ℕ) (hN : 2 ≤ N) :
    Real.log (Real.log ((N : ℝ) + 1)) - 1 ≤
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  let P := (Finset.Icc 1 N).filter Nat.Prime
  have h1 : Real.log ((N : ℝ) + 1) ≤ ∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹ := by
    have he : (Icc 1 N).filter (fun n => n.primeFactors ⊆ P) = Icc 1 N := by
      refine filter_true_of_mem fun n hn q hq => ?_
      have hpr := Nat.prime_of_mem_primeFactors hq
      obtain ⟨l,u⟩ := mem_Icc.mp hn
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le,
        (Nat.le_of_dvd l (Nat.dvd_of_mem_primeFactors hq)).trans u⟩,hpr⟩
    have prod := harmonicProduct N P (fun p hp => (mem_filter.mp hp).2)
    dsimp only at prod
    rw [he] at prod
    have harm := log_add_one_le_harmonic N
    rw [harmonic_eq_sum_Icc] at harm
    push_cast at harm
    simp only [one_div] at prod
    exact harm.trans prod
  have h2 : ∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹ ≤
      Real.exp (∑ p ∈ P, ((1 : ℝ) / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
      have : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
      positivity
    · intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have heq : (1 - (p : ℝ)⁻¹)⁻¹ = 1 + 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [heq]
      linarith [Real.add_one_le_exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))]
  have hsum_val : ∀ K : ℕ, 2 ≤ K →
      ∑ k ∈ Finset.Icc 2 K, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 - 1 / (K : ℝ) := by
    intro K hK
    induction K with
    | zero => omega
    | succ K ihK =>
      by_cases hK2 : 2 ≤ K
      · have hI : Finset.Icc 2 (K + 1) = insert (K + 1) (Finset.Icc 2 K) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ihK hK2]
        push_cast; ring
      · have hK1 : K = 1 := by omega
        subst hK1; norm_num
  have htail : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    have hPsub : P ⊆ Finset.Icc 2 N := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.2.two_le, hp.1.2⟩
    have htel : ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 := by
      have hterm : ∀ k ∈ Finset.Icc 2 N,
          (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
        intro k hk
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hk0 : (k : ℝ) ≠ 0 := by linarith
        have hkm1 : (k : ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [Finset.sum_congr rfl hterm, hsum_val N hN]
      have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      linarith
    calc ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun k hk _ => by
            have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
            positivity)
      _ ≤ 1 := htel
  rw [Finset.sum_add_distrib] at h2
  have h3 : Real.log ((N : ℝ) + 1) ≤ Real.exp (∑ p ∈ P, (1 : ℝ) / (p : ℝ) + 1) :=
    le_trans h1 (le_trans h2 (Real.exp_le_exp.mpr (by linarith)))
  have hlogpos : 0 < Real.log ((N : ℝ) + 1) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have h4 := Real.log_le_log hlogpos h3
  rw [Real.log_exp] at h4
  linarith

/-- Select only enough primes to cover a prescribed mass. -/
lemma thin (P : Finset ℕ) (u : ℕ → ℝ) (hu : ∀ p ∈ P, u p ≤ 1) (a : ℝ)
    (ha : 0 ≤ a) (hs : a ≤ ∑ p ∈ P, u p) :
    ∃ T ⊆ P, a ≤ ∑ p ∈ T, u p ∧ ∑ p ∈ T, u p ≤ a+1 := by
  induction P using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,hs,by simp; linarith⟩
  | @insert p P h ih =>
    by_cases h' : a ≤ ∑ q ∈ P, u q
    · obtain ⟨T,ht,l,v⟩ := ih (fun q hq => hu q (mem_insert_of_mem hq)) h'
      exact ⟨T,ht.trans (subset_insert _ _),l,v⟩
    · refine ⟨_,Subset.rfl,hs,?_⟩
      rw [sum_insert h]
      linarith [hu p (mem_insert_self _ _)]

lemma fourth (X : ℕ) :
    let Y := X.sqrt.sqrt
    Y^4 ≤ X ∧ X < (Y+1)^4 := by
  intro Y
  have lo : Y^2 ≤ X.sqrt := by rw [sq]; exact Nat.sqrt_le _
  have hi : X.sqrt < (Y+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  constructor
  · rw [show 4 = 2*2 by rfl,pow_mul,sq]
    exact (Nat.mul_le_mul lo lo).trans (Nat.sqrt_le _)
  · rw [show 4 = 2*2 by rfl,pow_mul,sq]
    have h : X.sqrt+1 ≤ (Y+1)^2 := hi
    exact (Nat.lt_succ_sqrt X).trans_le (Nat.mul_le_mul h h)

lemma primeMass (X : ℕ) (hx : 16 ≤ X) :
    logLog (X:ℝ)-4 ≤ ∑ p ∈ (Icc 1 X.sqrt.sqrt).filter Nat.Prime, 1/(p:ℝ) := by
  let Y := X.sqrt.sqrt
  have hy : 2 ≤ Y := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hx)
  let A := (Icc 1 Y).filter Nat.Prime
  have lower := sum_inv_prime_ge Y hy
  have h1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have he : (X:ℝ) < ((Y:ℝ)+1)^4 := by exact_mod_cast (fourth X).2
  have u := Real.log_le_log (Real.log_pos h1)
    (Real.log_le_log (by linarith : 0 < (X:ℝ)) he.le)
  rw [Real.log_pow] at u
  push_cast at u
  rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0)
    (ne_of_gt (Real.log_pos (by linarith [show (2:ℝ) ≤ Y by exact_mod_cast hy])))] at u
  have ha : logLog (X:ℝ) - 4 ≤ ∑ p ∈ A, 1/(p:ℝ) := by
    dsimp only [logLog,A]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  exact ha

lemma sample (X : ℕ) (hx : 16 ≤ X) (hl : 4 ≤ logLog (X:ℝ)) :
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ P.card ≤ X.sqrt.sqrt ∧
      logLog (X:ℝ) - 4 ≤ ∑ p ∈ P, 1/(p:ℝ) ∧
      ∑ p ∈ P, 1/(p:ℝ) ≤ logLog (X:ℝ) := by
  let Y := X.sqrt.sqrt
  let A := (Icc 1 Y).filter Nat.Prime
  have ha : logLog (X:ℝ) - 4 ≤ ∑ p ∈ A, 1/(p:ℝ) := primeMass X hx
  have hu : ∀ p ∈ A, 1/(p:ℝ) ≤ 1 := by
    intro p hp
    rw [one_div]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (mem_filter.mp hp).2.one_le)
  obtain ⟨P,hp,l,v⟩ := thin A _ hu _ (by linarith) ha
  have card : P.card ≤ Y := by
    have := card_le_card (hp.trans (filter_subset _ _))
    simpa [Nat.card_Icc] using this
  exact ⟨P,fun p h => (mem_filter.mp (hp h)).2,card,l,by linarith⟩

/-- A set lying in one residue class has at most one point per full
or partial block. The lemma does not require the class to be nonempty. -/
lemma spacing (X m : ℕ) (_hm : 0 < m) (A : Finset ℕ) (sub : A ⊆ range X)
    (cong : ∀ a ∈ A, ∀ b ∈ A, a ≡ b [MOD m]) :
    (A.card : ℝ) ≤ (X:ℝ)/m + 1 := by
  have hc : A.card ≤ (range (X/m + 1)).card := by
    refine card_le_card_of_injOn (fun a => a/m) ?_ ?_
    · intro a ha
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (sub ha)).le))
    · intro a ha b hb eq
      change a/m = b/m at eq
      have e : a%m = b%m := cong a ha b hb
      exact (Nat.mod_add_div a m).symm.trans (by rw [eq,e,Nat.mod_add_div])
  rw [card_range] at hc
  have h : (A.card:ℝ) ≤ ((X/m:ℕ):ℝ) + 1 := by exact_mod_cast hc
  exact h.trans (add_le_add_left Nat.cast_div_le _)

lemma residueSum (H p i : ℕ) (hp : 0 < p) :
    (∑ j ∈ range H, if i ≡ j [MOD p] then (1:ℝ) else 0) ≤ (H:ℝ)/p+1 := by
  rw [sum_boole]
  exact spacing H p hp _ (filter_subset _ _) (fun _ ha _ hb =>
    (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

lemma first (X p i : ℕ) (hp : 0 < p) :
    (X:ℝ)/p-1 ≤ ∑ r ∈ range X, if p ∣ r+1+i then (1:ℝ) else 0 := by
  rw [sum_boole]
  have low := OMA.R_arxiv_2604_15042_R1.card_multiples_Ioc_ge i X p hp
  have card : X/p ≤ ((range X).filter (fun r => p ∣ r+1+i)).card := by
    apply low.trans
    refine card_le_card_of_injOn (fun t => t-i-1) ?_ ?_
    · intro t ht
      obtain ⟨hl,hd⟩ := mem_filter.mp ht
      obtain ⟨l,u⟩ := mem_Ioc.mp hl
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),by dsimp; rwa [show t-i-1+1+i=t by omega]⟩
    · intro a ha b hb e
      have la := (mem_Ioc.mp (mem_filter.mp ha).1).1
      have lb := (mem_Ioc.mp (mem_filter.mp hb).1).1
      dsimp at e
      omega
  apply le_trans _ (Nat.cast_le.mpr card)
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity : (0:ℝ) < p)]
  exact_mod_cast (show X ≤ (X/p+1)*p by
    rw [add_mul,one_mul]; exact (Nat.lt_div_mul_add hp).le)

lemma secondPair (X p q i j : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (∑ r ∈ range X,
      (if p ∣ r+1+i then (1:ℝ) else 0) * (if q ∣ r+1+j then (1:ℝ) else 0))
    ≤ 1 + (if p = q then (X:ℝ)/p * (if i ≡ j [MOD p] then 1 else 0) else (X:ℝ)/p/q) := by
  let A := (range X).filter fun r => p ∣ r+1+i ∧ q ∣ r+1+j
  have eq : (∑ r ∈ range X,
      (if p ∣ r+1+i then (1:ℝ) else 0) * (if q ∣ r+1+j then (1:ℝ) else 0)) = A.card := by
    simp only [A,← sum_boole]
    refine sum_congr rfl fun r _ => ?_
    by_cases h : p ∣ r+1+i <;> simp [h]
  rw [eq]
  have cp : ∀ a ∈ A, ∀ b ∈ A, a ≡ b [MOD p] := by
    intro a ha b hb
    apply Nat.ModEq.add_right_cancel' 1
    apply Nat.ModEq.add_right_cancel' i
    exact (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp ha).2.1).trans
      (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hb).2.1).symm
  split_ifs with same c
  · rw [mul_one]
    rw [add_comm]
    exact spacing X p hp.pos A (filter_subset _ _) cp
  · have empty : A = ∅ := by
      apply eq_empty_of_forall_notMem
      intro r hr
      obtain ⟨_,u,v⟩ := mem_filter.mp hr
      rw [← same] at v
      exact c (Nat.ModEq.add_left_cancel' (r+1) ((Nat.modEq_zero_iff_dvd.mpr u).trans
        (Nat.modEq_zero_iff_dvd.mpr v).symm))
    rw [empty,card_empty,Nat.cast_zero]
    positivity
  · rw [add_comm,div_div]
    have cq : ∀ a ∈ A, ∀ b ∈ A, a ≡ b [MOD q] := by
      intro a ha b hb
      apply Nat.ModEq.add_right_cancel' 1
      apply Nat.ModEq.add_right_cancel' j
      exact (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp ha).2.2).trans
        (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hb).2.2).symm
    have h := spacing X (p*q) (Nat.mul_pos hp.pos hq.pos) A (filter_subset _ _)
      (fun a ha b hb => (Nat.modEq_and_modEq_iff_modEq_mul
        ((Nat.coprime_primes hp hq).mpr same)).mp ⟨cp a ha b hb,cq a ha b hb⟩)
    simpa only [Nat.cast_mul] using h

lemma columnFirst (X H p : ℕ) (hp : Nat.Prime p) :
    let F := fun r : ℕ => ∑ i ∈ range H, if p ∣ r+1+i then (1:ℝ) else 0
    (H:ℝ)*((X:ℝ)/p-1) ≤ ∑ r ∈ range X, F r := by
  intro F
  dsimp only [F]
  rw [sum_comm]
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s := range H) (fun i _ => first X p i hp.pos)

lemma columnSecond (X H p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) :
    let F := fun a r : ℕ => ∑ i ∈ range H, if a ∣ r+1+i then (1:ℝ) else 0
    ∑ r ∈ range X, F p r * F q r ≤
      (H:ℝ)^2 * ((X:ℝ) * (1/(p:ℝ)) * (1/(q:ℝ)) + 1) +
        (if p = q then (X:ℝ) * H * (1/(p:ℝ)) else 0) := by
  intro F
  dsimp only [F]
  simp only [sum_mul_sum]
  rw [sum_comm]
  have term (i : ℕ) :
      ∑ j ∈ range H, ∑ r ∈ range X,
       (if p ∣ r+1+i then (1:ℝ) else 0) * (if q ∣ r+1+j then (1:ℝ) else 0)
      ≤ (H:ℝ) * 1 +
       (if p = q then (X:ℝ)/p * ((H:ℝ)/p + 1) else H * ((X:ℝ)/p/q)) := by
    refine (sum_le_sum (fun j _ => secondPair X p q i j hp hq)).trans ?_
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    by_cases h : p = q
    · simp only [if_pos h,← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (residueSum H p i hp.pos) (by positivity))
    · simp [h]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  refine (sum_le_sum (s := range H) (fun i _ => term i)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  by_cases h : p = q
  · subst q; rw [if_pos rfl,if_pos rfl]; apply le_of_eq; ring
  · rw [if_neg h,if_neg h]; apply le_of_eq; ring

lemma moments (X H : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    let S := ∑ p ∈ P, 1/(p:ℝ)
    let W := fun r : ℕ => ∑ p ∈ P, ∑ i ∈ range H, if p ∣ r+1+i then (1:ℝ) else 0
    (X:ℝ)*H*S - (H:ℝ)*P.card ≤ ∑ r ∈ range X, W r ∧
    ∑ r ∈ range X, (W r)^2 ≤ (X:ℝ)*((H:ℝ)*S)^2 + (X:ℝ)*H*S + ((H:ℝ)*P.card)^2 := by
  intro S W
  constructor
  · dsimp only [W]
    rw [sum_comm]
    refine le_trans ?_ (sum_le_sum (s := P) (fun p h => columnFirst X H p (hp p h)))
    simp only [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
      show ∀ p : ℕ, (X:ℝ)/p = X*(1/(p:ℝ)) from fun p => by ring]
    dsimp only [S]
    ring_nf
    exact le_rfl
  · dsimp only [W]
    simp only [sq,sum_mul_sum P P]
    rw [sum_comm]
    conv_lhs => arg 2; ext p; rw [sum_comm]
    refine (sum_le_sum (s := P) (fun p h => sum_le_sum (s := P)
      (fun q k => columnSecond X H p q (hp p h) (hp q k)))).trans ?_
    have row : ∀ p ∈ P, (∑ q ∈ P, ((H:ℝ)^2 * ((X:ℝ)*(1/(p:ℝ))*(1/(q:ℝ))+1) +
        (if p = q then (X:ℝ)*H*(1/(p:ℝ)) else 0))) =
      (H:ℝ)^2 * ((X:ℝ)*S*(1/(p:ℝ))+P.card) + (X:ℝ)*H*(1/(p:ℝ)) := by
      intro p h
      rw [sum_add_distrib,← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,
        sum_ite_eq,if_pos h]
      dsimp only [S]
      ring
    rw [sum_congr rfl row,sum_add_distrib,← mul_sum,sum_add_distrib,← mul_sum,sum_const,
      nsmul_eq_mul,← mul_sum]
    dsimp only [S]
    apply le_of_eq
    ring

lemma deviation (X : ℕ) (W : ℕ → ℝ) (M E : ℝ) (hm : 0 ≤ M)
    (lo : X*M-E ≤ ∑ r ∈ range X, W r)
    (hi : ∑ r ∈ range X, (W r)^2 ≤ X*M^2 + X*M + E^2) :
    ∑ r ∈ range X, (W r-M)^2 ≤ X*M + E^2 + 2*M*E := by
  simp_rw [show ∀ x : ℝ, (x-M)^2 = x^2+M^2-2*M*x by intro x; ring]
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  linarith [mul_le_mul_of_nonneg_left lo hm]

/-- Short-interval variance for an arbitrary finite sample of primes.
In particular, the floor errors here depend on the sample size, not
on a product of the primes. -/
theorem variance (X H : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    let S := ∑ p ∈ P, 1/(p:ℝ)
    let W := fun r : ℕ => ∑ p ∈ P, ∑ i ∈ range H, if p ∣ r+1+i then (1:ℝ) else 0
    ∑ r ∈ range X, (W r-H*S)^2 ≤ (X:ℝ)*(H*S) + ((H:ℝ)*P.card)^2 +
      2*(H*S)*(H*P.card) := by
  intro S W
  obtain ⟨hl,hu⟩ := moments X H P hp
  have hs : 0 ≤ S := sum_nonneg (fun _ _ => by positivity)
  apply deviation X W _ _ (by positivity)
  · rwa [← mul_assoc]
  · rwa [← mul_assoc (X:ℝ) (H:ℝ) S]

lemma inner (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (r H a b : ℕ)
    (lo : a ≤ r) (hi : r+H ≤ b) :
    (∑ p ∈ P, ∑ i ∈ range H, if p ∣ r+1+i then (1:ℝ) else 0)
      ≤ ∑ n ∈ Ioc a b, (n.primeFactors.card : ℝ) := by
  rw [sum_comm]
  let f := fun i : ℕ => r+1+i
  have sub : (range H).image f ⊆ Ioc a b := by
    intro n hn
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hn
    have := mem_range.mp hi'
    exact mem_Ioc.mpr (by dsimp [f]; omega)
  have inj : Function.Injective f := by
    intro i j h
    exact Nat.add_left_cancel h
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f := fun n : ℕ => (n.primeFactors.card : ℝ)) sub (fun _ _ _ => by positivity))
  rw [sum_image inj.injOn]
  apply sum_le_sum
  intro i _
  rw [sum_boole]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p h
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  exact Nat.mem_primeFactors.mpr ⟨hp p h1,h2,by dsimp [f]; omega⟩

lemma sampleVariance (X h : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hc : P.card ≤ X.sqrt.sqrt) (hh : h*h ≤ X)
    (L : ℝ) (hl : 1 ≤ L) (hs : ∑ p ∈ P, 1/(p:ℝ) ≤ L) :
    let S := ∑ p ∈ P, 1/(p:ℝ)
    let W := fun r : ℕ => ∑ p ∈ P, ∑ i ∈ range h, if p ∣ r+1+i then (1:ℝ) else 0
    ∑ r ∈ range (2*X), (W r-h*S)^2 ≤ 5*X*h*L := by
  intro S W
  have small : S ≤ P.card := by
    have m : ∀ p ∈ P, 1/(p:ℝ) ≤ 1 := fun p h => by
      rw [one_div]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (hp p h).one_le)
    simpa [S] using sum_le_sum m
  have hh' : h ≤ X.sqrt := Nat.le_sqrt.mpr hh
  have k : h*(P.card*P.card) ≤ X :=
    (Nat.mul_le_mul hh' ((Nat.mul_le_mul hc hc).trans (Nat.sqrt_le _))).trans (Nat.sqrt_le X)
  have e : ((h:ℝ)*P.card)^2 ≤ X*(h:ℝ) := by
    have t : (h:ℝ) * (P.card*(P.card:ℝ)) ≤ X := by exact_mod_cast k
    nlinarith [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α := ℝ) h)]
  refine (variance (2*X) h P hp).trans ?_
  push_cast
  change 2*(X:ℝ)*(h*S) + ((h:ℝ)*P.card)^2 + 2*(h*S)*(h*P.card) ≤ _
  calc
    _ ≤ 2*(X:ℝ)*(h*L) + (h*P.card : ℝ)^2 + 2*(h*P.card : ℝ)*(h*P.card) := by
      change S ≤ L at hs
      gcongr
    _ ≤ 5*X*h*L := by
      nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (X:ℝ)*h)]

lemma quarter (L : ℝ) (hl : 65536 ≤ L) :
    16 ≤ L^((1:ℝ)/4) ∧ (L^((1:ℝ)/4))^2 = Real.sqrt L ∧ L^((1:ℝ)/4) ≤ L := by
  have l : 1 ≤ L := by linarith
  have p : 0 ≤ L := by linarith
  have eq : (L^((1:ℝ)/4))^4 = L := by
    rw [← Real.rpow_mul_natCast p]
    norm_num
  have a : 16 ≤ L^((1:ℝ)/4) := by
    by_contra! h
    have := pow_lt_pow_left₀ h (by positivity) (by decide : 4 ≠ 0)
    rw [eq] at this
    norm_num at this
    linarith
  refine ⟨a,?_,?_⟩
  · rw [← Real.rpow_mul_natCast p,Real.sqrt_eq_rpow]
    norm_num
  · simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le l (show (1:ℝ)/4 ≤ 1 by norm_num))

lemma scale (C : ℝ) (X : ℕ) (hC : 1 ≤ C) (hx : 16 ≤ X)
    (logx : 64*C ≤ log (X:ℝ)) (high : 65536 ≤ logLog (X:ℝ)) :
    let L := logLog (X:ℝ)
    let h := ⌊C*log (X:ℝ)*√L⌋₊
    0 < h ∧ h*h ≤ X ∧ C*log (X:ℝ)*√L ≤ 2*h ∧
      8*(L+1) ≤ log (X:ℝ) := by
  intro L h
  let z := log (X:ℝ)
  change 64*C ≤ z at logx
  change 65536 ≤ L at high
  have hc : 0 < C := by linarith
  have hz : 64 ≤ z := by linarith
  have hz0 : 0 < z := by linarith
  have hx0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hl : 1 ≤ L := by linarith
  have hp : 1 ≤ √L := by
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by nlinarith)
  have hL : L ≤ z-1 := Real.log_le_sub_one_of_pos hz0
  have hf : C*z*√L < (h:ℝ)+1 := Nat.lt_floor_add_one _
  have g : (1:ℝ)*64*1 ≤ C*z*√L := by gcongr
  have h1 : (1:ℝ) ≤ h := by linarith
  refine ⟨by exact_mod_cast h1,?_,by change C*z*√L ≤ _; linarith,?_⟩
  · have hs : √L ≤ z := (Real.sqrt_le_left hz0.le).mpr (by nlinarith)
    have l8 : z/8 ≤ exp (z/8) := by linarith [add_one_le_exp (z/8)]
    have hb : ((z/8)^4)^2 ≤ X := by
      rw [← pow_mul]
      refine (pow_le_pow_left₀ (by positivity) l8 8).trans ?_
      rw [← exp_nat_mul]
      norm_num
      rw [show 8*(z/8) = z by ring,exp_log hx0]
    have hzz : 4096*C ≤ z^2 := by nlinarith
    have hu : (h:ℝ) ≤ (z/8)^4 := by
      calc
        _ ≤ C*z*√L := Nat.floor_le (by positivity)
        _ ≤ C*z*z := by gcongr
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hzz (sq_nonneg z)]
    have hsq := (pow_le_pow_left₀ (Nat.cast_nonneg h) hu 2).trans hb
    rw [sq] at hsq
    exact_mod_cast hsq
  · have hl2 : (L/2+1)^2 ≤ z := by
      refine (pow_le_pow_left₀ (by linarith) (add_one_le_exp (L/2)) 2).trans ?_
      rw [← exp_nat_mul]
      norm_num
      rw [show 2*(L/2)=L by ring]
      exact (exp_log hz0).le
    change 8*(L+1) ≤ z
    nlinarith

lemma logstep (X N : ℕ) (hx : 16 ≤ X) (hn : X ≤ N) (hn' : N ≤ 2*X) :
    let z := log (X:ℝ)
    let L := logLog (X:ℝ)
    z ≤ log (N:ℝ) ∧ log (N:ℝ) ≤ z+1 ∧ L ≤ logLog (N:ℝ) ∧ logLog (N:ℝ) ≤ L+1/z := by
  intro z L
  have x1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have x0 : (0:ℝ) < X := by linarith
  have h1 : z ≤ log (N:ℝ) := log_le_log x0 (by exact_mod_cast hn)
  have h2 : log (N:ℝ) ≤ z+1 := by
    have t : log (N:ℝ) ≤ log (2*(X:ℝ)) :=
      log_le_log (by linarith [show (X:ℝ) ≤ N by exact_mod_cast hn]) (by exact_mod_cast hn')
    rw [log_mul (by norm_num) x0.ne'] at t
    dsimp [z]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have z0 : 0 < z := log_pos x1
  refine ⟨h1,h2,log_le_log z0 h1,?_⟩
  have t := log_le_sub_one_of_pos (by positivity : 0 < (z+1)/z)
  rw [log_div (by positivity) z0.ne',add_div,div_self z0.ne'] at t
  change log (log N) ≤ log z+1/z
  linarith [log_le_log (z0.trans_le h1) h2]

lemma lengthBound (C z w L T : ℝ) (hc : 1 ≤ C) (hl : 1 ≤ L)
    (hz : 8*(L+1) ≤ z) (hw : z ≤ w) (hw' : w ≤ z+1)
    (ht : L ≤ T) (ht' : T ≤ L+1/z) :
    let h := ⌊C*z*√L⌋₊
    let H := ⌊C*w*√T⌋₊
    h ≤ H ∧ ((H:ℝ)-h)*(L+1) ≤ h := by
  intro h H
  have hc0 : 0 < C := by linarith
  have hz1 : 1 ≤ z := by linarith
  have hz0 : 0 < z := by linarith
  have hl0 : 0 < L := by linarith
  have ht0 : 0 < T := by linarith
  have hw0 : 0 < w := by linarith
  have lo : C*z*√L ≤ C*w*√T := by gcongr
  refine ⟨Nat.floor_mono lo,?_⟩
  have hs : √T ≤ √L*(1+1/z) := by
    apply (sqrt_le_left (by positivity)).mpr
    rw [mul_pow,sq_sqrt hl0.le]
    have hn : 0 ≤ 1/z := by positivity
    have hu : 1+1/z ≤ (1+1/z)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hu hl0.le]
  have h1 : (1:ℝ) ≤ √L := (Real.le_sqrt (by norm_num) hl0.le).mpr (by nlinarith)
  have hc1 : 1 ≤ C*√L := by nlinarith
  have lg : 1/z ≤ 1 := by exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hz1 |>.trans (by norm_num)
  have hu : (H:ℝ) ≤ C*z*√L + 3*(C*√L) := by
    calc
      _ ≤ C*w*√T := Nat.floor_le (by positivity)
      _ ≤ C*(z+1)*(√L*(1+1/z)) := by gcongr
      _ = C*z*√L+(2+1/z)*(C*√L) := by field_simp; ring
      _ ≤ _ := by gcongr; linarith
  have hf : C*z*√L < (h:ℝ)+1 := Nat.lt_floor_add_one _
  have gap : (H:ℝ)-h ≤ 4*(C*√L) := by linarith
  calc
    _ ≤ 4*(C*√L)*(L+1) := by gcongr
    _ ≤ C*z*√L/2 := by nlinarith [mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ C*√L)]
    _ ≤ h := by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 2 ≤ z) (by positivity : 0 ≤ C*√L),
      show 2 ≤ z by linarith]

lemma compareTarget (C : ℝ) (X N : ℕ) (hC : 1 ≤ C) (hx : 16 ≤ X)
    (logx : 64*C ≤ log (X:ℝ)) (high : 65536 ≤ logLog (X:ℝ))
    (hn : X ≤ N) (hn' : N ≤ 2*X) :
    let L := logLog (X:ℝ)
    let T := logLog (N:ℝ)
    let h := ⌊C*log (X:ℝ)*√L⌋₊
    let H := ⌊C*log (N:ℝ)*√T⌋₊
    h ≤ H ∧ (H:ℝ)*(T-T^((1:ℝ)/4)) ≤ h*(L-L^((1:ℝ)/4)+2) := by
  intro L T h H
  have hl : 1 ≤ L := by change 65536 ≤ L at high; linarith
  obtain ⟨z1,z2,l1,l2⟩ := logstep X N hx hn hn'
  have hz : 8*(L+1) ≤ log X := (scale C X hC hx logx high).2.2.2
  obtain ⟨le,gap⟩ := lengthBound C (log X) (log N) L T hC hl hz z1 z2 l1 l2
  change h ≤ H at le
  change ((H:ℝ)-h)*(L+1) ≤ h at gap
  have frac : 1/log (X:ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by linarith : 0 < log (X:ℝ))]
    linarith
  have tt : T ≤ L+1 := l2.trans (add_le_add_right frac _)
  have root : L^((1:ℝ)/4) ≤ T^((1:ℝ)/4) :=
    rpow_le_rpow (by linarith) l1 (by norm_num)
  have low : 0 ≤ L^((1:ℝ)/4) := (by linarith [(quarter L high).1])
  have le' : (h:ℝ) ≤ H := by exact_mod_cast le
  refine ⟨le,?_⟩
  linarith [mul_le_mul_of_nonneg_left (sub_le_sub tt root) (Nat.cast_nonneg (α := ℝ) H),
    mul_le_mul_of_nonneg_right le' low]

lemma cancelDensity (k h L X z t : ℝ) (hk : 0 ≤ k) (hh : 0 < h) (hl : 0 < L)
    (ht : t^2 = √L) (hf : z*√L ≤ 2*h)
    (hv : k*(h*(t/2))^2 ≤ 5*X*h*L) :
    k*z ≤ 40*X := by
  apply le_of_mul_le_mul_right _ (mul_pos hh hl)
  calc
    _ = k*h*(z*√L)*√L := by
      rw [mul_assoc (k*h),mul_assoc z,← sq,sq_sqrt hl.le]
      ring
    _ ≤ k*h*(2*h)*√L := by gcongr
    _ = 8*(k*(h*(t/2))^2) := by rw [← ht]; ring
    _ ≤ _ := by linarith

/-- An unconditional bound for exactly the varying windows of H1, valid
for any set B of exceptional endpoints in [X,2X). In particular the
proportion of failures tends to zero at rate O(1/(C log X)). -/
theorem density (C : ℝ) (X : ℕ) (hC : 1 ≤ C) (hx : 16 ≤ X)
    (logx : 64*C ≤ log (X:ℝ)) (high : 65536 ≤ logLog (X:ℝ))
    (B : Finset ℕ) (sub : B ⊆ Ico X (2*X))
    (bad : ∀ N ∈ B,
      let H := ⌊C*log (N:ℝ)*√(logLog (N:ℝ))⌋₊
      ∑ n ∈ Ioc (N-H) N, (n.primeFactors.card : ℝ) <
        (H:ℝ)*(logLog (N:ℝ)-(logLog (N:ℝ))^((1:ℝ)/4))) :
    (B.card:ℝ)*(C*log (X:ℝ)) ≤ 40*X := by
  let L := logLog (X:ℝ)
  let t := L^((1:ℝ)/4)
  let h := ⌊C*log (X:ℝ)*√L⌋₊
  obtain ⟨pos,sq',hf,_⟩ := scale C X hC hx logx high
  change 0 < h at pos
  change h*h ≤ X at sq'
  have hx' : h ≤ X := (Nat.le_mul_of_pos_left h pos).trans sq'
  obtain ⟨P,hp,hk,low,top⟩ := sample X hx (by linarith)
  let S := ∑ p ∈ P, 1/(p:ℝ)
  let W := fun r : ℕ => ∑ p ∈ P, ∑ i ∈ range h, if p ∣ r+1+i then (1:ℝ) else 0
  let F := fun r : ℕ => (W r-h*S)^2
  have ht : 16 ≤ t := (quarter L high).1
  have low' : L-4 ≤ S := low
  have hv : ∑ r ∈ range (2*X), F r ≤ 5*X*h*L :=
    sampleVariance X h P hp hk sq' L (by dsimp only [L]; linarith) top
  have lower : ∀ N ∈ B, ((h:ℝ)*(t/2))^2 ≤ F (N-h) := by
    intro N hN
    obtain ⟨l,u⟩ := mem_Ico.mp (sub hN)
    let T := logLog (N:ℝ)
    let H := ⌊C*log (N:ℝ)*√T⌋₊
    obtain ⟨le,comp⟩ := compareTarget C X N hC hx logx high l u.le
    change h ≤ H at le
    change (H:ℝ)*(T-T^((1:ℝ)/4)) ≤ h*(L-t+2) at comp
    have one : W (N-h) ≤ ∑ n ∈ Ioc (N-H) N, (n.primeFactors.card : ℝ) :=
      inner P hp (N-h) h (N-H) N (by omega) (by omega)
    have two : W (N-h) < (h:ℝ)*(L-t+2) := (one.trans_lt (bad N hN)).trans_le comp
    have three : (h:ℝ)*(t/2) ≤ (h:ℝ)*S-W (N-h) := by
      have z : L-t+2+t/2 ≤ S := by linarith
      linarith [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) h)]
    dsimp only [F]
    rw [sub_sq_comm]
    have ht0 : 0 ≤ t := by linarith
    exact pow_le_pow_left₀ (by positivity) three _
  have inc : B.image (· - h) ⊆ range (2*X) := by
    intro n hn
    obtain ⟨N,hN,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr ((Nat.sub_le _ _).trans_lt (mem_Ico.mp (sub hN)).2)
  have inj : Set.InjOn (· - h) (B : Set ℕ) := by
    intro i hi j hj eq
    have li := (mem_Ico.mp (sub hi)).1
    have lj := (mem_Ico.mp (sub hj)).1
    change i-h = j-h at eq
    omega
  have lb : (B.card:ℝ)*((h:ℝ)*(t/2))^2 ≤ ∑ r ∈ range (2*X), F r := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := F) inc (fun _ _ _ => sq_nonneg _))
    rw [sum_image inj]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum lower
  exact cancelDensity _ _ L _ _ t (by positivity) (by exact_mod_cast pos)
    (by dsimp only [L]; linarith) (quarter L high).2.1 hf (lb.trans hv)

lemma largeEnough (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, 16 ≤ X ∧ 64*C ≤ log (X:ℝ) ∧ 65536 ≤ logLog (X:ℝ) := by
  have t : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact (eventually_ge_atTop (16:ℕ)).and
    ((t.eventually (eventually_ge_atTop _)).and
    ((tendsto_log_atTop.comp t).eventually (eventually_ge_atTop _)))

theorem almostAll (C : ℝ) (hc : 1 ≤ C) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ B : Finset ℕ, B ⊆ Ico X (2*X) →
      (∀ N ∈ B,
        let H := ⌊C*log (N:ℝ)*√(logLog (N:ℝ))⌋₊
        ∑ n ∈ Ioc (N-H) N, (n.primeFactors.card : ℝ) <
          (H:ℝ)*(logLog (N:ℝ)-(logLog (N:ℝ))^((1:ℝ)/4))) →
      (B.card:ℝ) < ε*X := by
  have t : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [largeEnough C,t.eventually (eventually_gt_atTop (40/ε))] with X h u
  obtain ⟨x,l,g⟩ := h
  intro B hB hb
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hc' : 0 < C := by linarith
  have hl : 0 < log (X:ℝ) := by linarith
  have huge : 40 < ε*log (X:ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp u
  apply lt_of_mul_lt_mul_right _ (mul_nonneg hc'.le hl.le)
  calc
    _ ≤ (40:ℝ)*X := density C X hc x l g B hB hb
    _ < ε*log X*X := mul_lt_mul_of_pos_right huge hx
    _ ≤ ε*X*(C*log X) := by
      rw [mul_right_comm ε]
      gcongr
      exact le_mul_of_one_le_left hl.le hc

lemma toothStep (r p : ℕ) (hp : 0 < p) :
    (((((r+1)%p:ℕ):ℝ) - ((r%p:ℕ):ℝ))/p) =
      1/(p:ℝ) - (if p ∣ r+1 then (1:ℝ) else 0) := by
  have ep : (r+1)%p = (r%p+1)%p := (Nat.mod_modEq r p).add_right 1 |>.symm
  have bd := Nat.mod_lt r hp
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  by_cases q : r%p+1 = p
  · have e : (r+1)%p = 0 := by rw [ep,q,Nat.mod_self]
    have z : ((r%p:ℕ):ℝ)+1 = p := by exact_mod_cast q
    rw [if_pos (Nat.dvd_of_mod_eq_zero e),e,Nat.cast_zero]
    field_simp
    linarith
  · have e : (r+1)%p = r%p+1 := ep.trans (Nat.mod_eq_of_lt (by omega))
    have no : ¬ p ∣ r+1 := by
      intro h
      have := Nat.mod_eq_zero_of_dvd h
      omega
    rw [if_neg no,e,Nat.cast_add,Nat.cast_one]
    ring

lemma tooth (r h p : ℕ) (hp : 0 < p) :
    ((((r+h)%p:ℕ):ℝ) - ((r%p:ℕ):ℝ))/p =
      (h:ℝ)*(1/(p:ℝ)) - ∑ i ∈ range h, if p ∣ r+1+i then (1:ℝ) else 0 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,Nat.cast_succ,← add_assoc,show r+1+h = r+h+1 by omega]
    have hs := toothStep (r+h) p hp
    rw [sub_div] at hs ih ⊢
    linarith

lemma toothBound (r h p : ℕ) (hp : 0 < p) :
    ((((r+h)%p:ℕ):ℝ) - ((r%p:ℕ):ℝ))/p ≤ 1 := by
  rw [div_le_iff₀ (by positivity : 0 < (p:ℝ)),one_mul]
  exact (sub_le_self _ (by positivity)).trans (by exact_mod_cast (Nat.mod_lt (r+h) hp).le)

/-- The signed sum of changes in the fractional parts is exactly the
deficit of the interval from the periodic mean. -/
lemma deficit (r h : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    (∑ p ∈ P, ((((r+h)%p:ℕ):ℝ) - ((r%p:ℕ):ℝ))/p) =
      h*(∑ p ∈ P, 1/(p:ℝ)) -
      ∑ p ∈ P, ∑ i ∈ range h, if p ∣ r+1+i then (1:ℝ) else 0 := by
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun p h' => tooth r h p (hp p h').pos

/-- Only the positive part is relevant to lower deviations. -/
lemma globalEnergy (X h : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    let S := ∑ p ∈ P, 1/(p:ℝ)
    ∑ r ∈ range X, (max 0 (∑ p ∈ P, ((((r+h)%p:ℕ):ℝ) - ((r%p:ℕ):ℝ))/p))^2 ≤
      (X:ℝ)*(h*S) + ((h:ℝ)*P.card)^2 + 2*(h*S)*(h*P.card) := by
  intro S
  refine le_trans ?_ (variance X h P hp)
  apply sum_le_sum
  intro r _
  rw [deficit r h P hp,sub_sq_comm]
  dsimp only
  rw [max_def]
  split <;> first | exact le_rfl | rw [zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _

lemma removeSmall (N H T r h : ℕ) :
    let A := (Icc 1 N.sqrt.sqrt).filter Nat.Prime
    let B := (Ioc H N.sqrt.sqrt).filter Nat.Prime
    let D := fun P : Finset ℕ => ∑ p ∈ P, ((((r+h)%p:ℕ):ℝ) - ((r%p:ℕ):ℝ))/p
    D A ≤ H + max 0 (D (B.filter (· ≤ T))) + max 0 (D (B.filter (T < ·))) := by
  intro A B D
  have sm : D (A.filter (· ≤ H)) ≤ H := by
    have sub : A.filter (· ≤ H) ⊆ Icc 1 H := by
      intro p hp
      obtain ⟨hl,hu⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hl).1).1,hu⟩
    have card : (A.filter (· ≤ H)).card ≤ H := by
      simpa using card_le_card sub
    have bound := sum_le_sum (s := A.filter (· ≤ H)) (fun p hp =>
      toothBound r h p (mem_filter.mp (mem_filter.mp hp).1).2.pos)
    rw [sum_const,nsmul_eq_mul,mul_one] at bound
    exact bound.trans (Nat.cast_le.mpr card)
  have cut : A.filter (fun p => ¬ p ≤ H) = B := by
    ext p
    simp only [A,B,mem_filter,mem_Icc,mem_Ioc]
    by_cases h : p.Prime
    · simp [h]; omega
    · simp [h]
  have split : D (A.filter (· ≤ H)) + D B = D A := by
    rw [← cut]
    exact sum_filter_add_sum_filter_not A _ _
  have split' : D (B.filter (· ≤ T)) + D (B.filter (T < ·)) = D B := by
    rw [show B.filter (T < ·) = B.filter (fun p => ¬ p ≤ T) by
      ext p; simp]
    exact sum_filter_add_sum_filter_not B _ _
  linarith [le_max_right (0:ℝ) (D (B.filter (· ≤ T))),
    le_max_right (0:ℝ) (D (B.filter (T < ·)))]

lemma loss (H K : ℕ) (L S t w : ℝ) (hl : 1 ≤ L) (hs : L-4 ≤ S)
    (ht : 16 ≤ t) (hk : K = ⌊(H:ℝ)/(L+1)⌋₊)
    (bad : w < (H:ℝ)*(L-t)) :
    (H:ℝ)+(H:ℝ)*t/2 < ((H-K:ℕ):ℝ)*S-w := by
  have hp : 0 < L+1 := by linarith
  have hK : (K:ℝ)*(L+1) ≤ H := by
    rw [← le_div_iff₀ hp,hk]
    exact Nat.floor_le (by positivity)
  have h0 := Nat.cast_nonneg (α := ℝ) K
  have h1 := Nat.cast_nonneg (α := ℝ) H
  have le : K ≤ H := by
    exact_mod_cast (show (K:ℝ) ≤ H by nlinarith)
  rw [Nat.cast_sub le]
  have low := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr (Nat.cast_le.mpr le))
  nlinarith [mul_le_mul_of_nonneg_left ht h1]

lemma localLoss (N H K T j : ℕ) (hx : 16 ≤ N) (high : 65536 ≤ logLog (N:ℝ))
    (le : H ≤ N) (hk : K = ⌊(H:ℝ)/(logLog (N:ℝ)+1)⌋₊) (hj : j ≤ K)
    (bad : ∑ n ∈ Ioc (N-H) N, (n.primeFactors.card : ℝ) <
      H*(logLog (N:ℝ)-(logLog (N:ℝ))^((1:ℝ)/4))) :
    let h := H-K
    let r := N-H+j
    let B := (Ioc H N.sqrt.sqrt).filter Nat.Prime
    let D := fun P : Finset ℕ => max 0 (∑ p ∈ P, ((((r+h)%p:ℕ):ℝ) - ((r%p:ℕ):ℝ))/p)
    (H:ℝ)^2*√(logLog (N:ℝ))/8 <
      (D (B.filter (· ≤ T)))^2 + (D (B.filter (T < ·)))^2 := by
  intro h r B D
  let L := logLog (N:ℝ)
  let t := L^((1:ℝ)/4)
  let A := (Icc 1 N.sqrt.sqrt).filter Nat.Prime
  let S := ∑ p ∈ A, 1/(p:ℝ)
  let W := ∑ p ∈ A, ∑ i ∈ range h, if p ∣ r+1+i then (1:ℝ) else 0
  have hA : ∀ p ∈ A, Nat.Prime p := fun p hp => (mem_filter.mp hp).2
  have kl : K ≤ H := by
    have z : (K:ℝ) ≤ H := by
      rw [hk]
      have ht : 1 ≤ logLog (N:ℝ) := by linarith
      refine (Nat.floor_le (by positivity)).trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Nat.cast_nonneg (α := ℝ) H]
    exact_mod_cast z
  have few : W < (H:ℝ)*(L-t) := (inner A hA r h (N-H) N
    (by dsimp only [r]; omega) (by dsimp only [h,r]; omega)).trans_lt bad
  have sum := loss H K L S t W (by dsimp [L]; linarith) (primeMass N hx)
    (quarter L high).1 hk few
  have exc : (H:ℝ)*t/2 < D (B.filter (· ≤ T)) + D (B.filter (T < ·)) := by
    have u := removeSmall N H T r h
    dsimp only at u
    rw [deficit r h A hA] at u
    change (h:ℝ)*S-W ≤ H+D (B.filter (· ≤ T))+D (B.filter (T < ·)) at u
    change (H:ℝ)+H*t/2 < (h:ℝ)*S-W at sum
    linarith
  have h0 : 0 ≤ t := by linarith [(quarter L high).1]
  have sq := pow_lt_pow_left₀ exc (by positivity) (by decide : 2 ≠ 0)
  rw [div_pow,mul_pow,show t^2 = √(logLog (N:ℝ)) from (quarter L high).2.1] at sq
  nlinarith [sq_nonneg (D (B.filter (· ≤ T))-D (B.filter (T < ·)))]

/-- Failure forces excess energy in at least one of the two bands,
even after averaging over all shorter windows inside the given one. -/
theorem obstruction (C : ℝ) (N : ℕ) (hc : 1 ≤ C) (hx : 16 ≤ N)
    (logx : 64*C ≤ log (N:ℝ)) (high : 65536 ≤ logLog (N:ℝ)) :
    let L := logLog (N:ℝ)
    let H := ⌊C*log (N:ℝ)*√L⌋₊
    let K := ⌊(H:ℝ)/(L+1)⌋₊
    let h := H-K
    let T := ⌊exp (√(log (N:ℝ)))⌋₊
    let B := (Ioc H N.sqrt.sqrt).filter Nat.Prime
    let E := fun P : Finset ℕ => ∑ j ∈ range (K+1),
      let r := N-H+j
      (max 0 (∑ p ∈ P, ((((r+h)%p:ℕ):ℝ) - ((r%p:ℕ):ℝ))/p))^2
    (∑ n ∈ Ioc (N-H) N, (n.primeFactors.card : ℝ) < H*(L-L^((1:ℝ)/4))) →
    (K+1:ℝ)*(H^2*√L/16) < E (B.filter (· ≤ T)) ∨
    (K+1:ℝ)*(H^2*√L/16) < E (B.filter (T < ·)) := by
  intro L H K h T B E bad
  obtain ⟨pos,sq',_⟩ := scale C N hc hx logx high
  have le : H ≤ N := (Nat.le_mul_of_pos_left H pos).trans sq'
  have s : (K+1:ℝ)*((H:ℝ)^2*√L/8) < E (B.filter (· ≤ T)) + E (B.filter (T < ·)) := by
    dsimp only [E]
    rw [← sum_add_distrib]
    have comp := Finset.sum_lt_sum_of_nonempty (s := range (K+1))
      (by simp) (fun j hj => localLoss N H K T j hx high le rfl
        (Nat.le_of_lt_succ (mem_range.mp hj)) bad)
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at comp
    exact comp
  by_contra! no
  linarith

theorem main : H1 → H2 → OMA.R_arxiv_2604_15042_R1.H1 := by
  rintro ⟨c1,h1⟩ ⟨c2,h2⟩
  refine ⟨max 1 (max c1 c2),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro C hc
  obtain ⟨hc1,hc2⟩ := max_le_iff.mp hc
  have good := (largeEnough C).and ((h1 C (max_le_iff.mp hc2).1).and
    (h2 C (max_le_iff.mp hc2).2))
  obtain ⟨N0,h0⟩ := eventually_atTop.mp good
  refine ⟨N0,(h0 N0 le_rfl).1.1,?_⟩
  intro N hN H
  obtain ⟨⟨hx,logx,high⟩,lo,hi⟩ := h0 N hN
  by_contra! bad
  exact (obstruction C N hc1 hx logx high bad).elim lo.not_gt hi.not_gt

end OMA.R_arxiv_2604_15042_R1_H1_R1
