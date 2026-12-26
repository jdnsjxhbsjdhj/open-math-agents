import OMAReductions.R_Erdos1180_erdos_1180_variants_optimal_R1_H2_R1
/-! Counting reciprocal sums indexed by sets of primes. -/
open Finset Filter Real
open scoped Pointwise

namespace ReciprocalCount

private def den (s : Finset ℕ) := ∏ i ∈ s, i
private def num (s : Finset ℕ) := ∑ i ∈ s, den (s.erase i)
private def val (p : ℕ) (s : Finset ℕ) := ∑ i ∈ s, (i : ZMod p)⁻¹

private lemma recover {s t : Finset ℕ} {N : ℕ}
    (hs : s ⊆ N.primesLE) (ht : t ⊆ N.primesLE)
    (e : num s * den t = num t * den s) : s ⊆ t := by
  intro q hq
  have h := (Nat.mem_primesLE.mp (hs hq)).2
  have hd : q ∣ den s := dvd_prod_of_mem (fun i => i) hq
  have hm : q ∣ num s * den t := e.symm ▸ (dvd_mul_of_dvd_right hd (num t))
  have aux {u : Finset ℕ} (hu : u ⊆ N.primesLE) (d : q ∣ den u) : q ∈ u := by
    unfold den at d
    rw [h.prime.dvd_finsetProd_iff] at d
    obtain ⟨i, hi, di⟩ := d
    rwa [(Nat.prime_dvd_prime_iff_eq h (Nat.mem_primesLE.mp (hu hi)).2).mp di]
  rcases h.dvd_mul.mp hm with d | d
  · have rest : q ∣ ∑ i ∈ s.erase q, den (s.erase i) := by
      apply dvd_sum
      intro i hi
      exact dvd_prod_of_mem (fun j => j) (mem_erase.mpr ⟨(mem_erase.mp hi).1.symm, hq⟩)
    unfold num at d
    rw [← sum_erase_add _ _ hq] at d
    exact False.elim (notMem_erase q s (aux ((erase_subset q s).trans hs)
      ((Nat.dvd_add_right rest).mp d)))
  · exact aux ht d

private lemma count {p N k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hN : k < N) (hn : N < p) (hb : N^(2*k) ≤ p) :
    N.primeCounting.choose k ≤
      (k • ((Icc 1 N).filter (fun n => n.Coprime p)).image
        (fun n : ℕ => (n : ZMod p)⁻¹)).card := by
  have : Fact p.Prime := ⟨hp⟩
  have small {i : ℕ} (hi : i ∈ N.primesLE) : ¬ p ∣ i := by
    obtain ⟨a,b⟩ := Nat.mem_primesLE.mp hi
    exact Nat.not_dvd_of_pos_of_lt b.pos (a.trans_lt hn)
  have cross {s : Finset ℕ} (hs : s ⊆ N.primesLE) :
      (num s : ZMod p) = val p s * (den s : ZMod p) := by
    unfold num val
    rw [Nat.cast_sum, sum_mul]
    apply sum_congr rfl
    intro i hi
    have nz : (i : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact small (hs hi)
    unfold den
    rw [← prod_erase_mul s (fun j => j) hi, Nat.cast_mul, mul_comm _ (i : ZMod p),
      inv_mul_cancel_left₀ nz]
  have bound {s t : Finset ℕ} (hs : s ⊆ N.primesLE) (cs : s.card = k)
      (ht : t ⊆ N.primesLE) (ct : t.card = k) : num s * den t < p := by
    have D {u : Finset ℕ} (hu : u ⊆ N.primesLE) : den u ≤ N^u.card :=
      prod_le_pow_card u _ N fun i hi => (Nat.mem_primesLE.mp (hu hi)).1
    have A : num s ≤ k * N^(k-1) := by
      calc
        _ ≤ ∑ _i ∈ s, N^(k-1) := by
          apply sum_le_sum
          intro i hi
          simpa [card_erase_of_mem hi, cs] using D ((erase_subset i s).trans hs)
        _ = _ := by simp [cs]
    calc
      _ ≤ k * N^(k-1) * N^k := Nat.mul_le_mul A (ct ▸ D ht)
      _ < N * N^(k-1) * N^k := by have := hk.trans hN; gcongr
      _ = N^(2*k) := by rw [← pow_succ', ← pow_add, show k-1+1+k = 2*k by omega]
      _ ≤ _ := hb
  rw [← Nat.primesLE_card_eq_primeCounting, ← card_powersetCard]
  apply card_le_card_of_injOn (val p)
  · intro s hmem
    obtain ⟨hs,cs⟩ := mem_powersetCard.mp hmem
    rw [← cs]
    clear cs hmem
    induction s using Finset.induction_on with
    | empty => simp [val]
    | @insert i s hi ih =>
      have hi' := hs (mem_insert_self i s)
      obtain ⟨a,b⟩ := Nat.mem_primesLE.mp hi'
      rw [card_insert_of_notMem hi, add_nsmul, one_nsmul, add_comm]
      unfold val
      rw [sum_insert hi]
      exact add_mem_add (mem_image_of_mem _ (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨b.one_le,a⟩, (hp.coprime_iff_not_dvd.mpr (small hi')).symm⟩))
        (ih ((subset_insert i s).trans hs))
  · intro s hs t ht e
    obtain ⟨hs,cs⟩ := mem_powersetCard.mp hs
    obtain ⟨ht,ct⟩ := mem_powersetCard.mp ht
    have eq : num s * den t = num t * den s := by
      apply Nat.ModEq.eq_of_lt_of_lt _ (bound hs cs ht ct) (bound ht ct hs cs)
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul, cross hs, cross ht, e]
      ring
    exact Subset.antisymm (recover hs ht eq) (recover ht hs eq.symm)

private lemma logs (c r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, c * log x ≤ x^r := by
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound (show 0 < c⁻¹ by positivity),
    eventually_ge_atTop (1 : ℝ)] with x h hx
  simp only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hx),
    abs_of_nonneg (rpow_nonneg (by linarith : 0 ≤ x) r)] at h
  exact (le_inv_mul_iff₀ hc).mp h

private lemma many (k : ℕ) (hk : 0 < k) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, (x^(1-η))^k ≤ (Nat.choose (Nat.primeCounting ⌊x⌋₊) k : ℝ) := by
  have hf : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  filter_upwards [logs (8 * k.factorial) η (by positivity) hη,
    logs (8 * ((k : ℝ) + 2)) 1 (by positivity) one_pos,
    eventually_ge_atTop (2 : ℝ)] with x h g hx
  rw [rpow_one] at g
  have xp : 0 < x := by linarith
  have hl : log (x+2) ≤ 2 * log x := by
    have := Real.log_le_log (by linarith : 0 < x+2) (show x+2 ≤ x^2 by nlinarith)
    simpa [log_pow] using this
  have hm := mul_le_mul_of_nonneg_left h (rpow_nonneg xp.le (1-η))
  rw [← rpow_add xp, sub_add_cancel, rpow_one] at hm
  let n := Nat.primeCounting ⌊x⌋₊
  have hn : (k.factorial : ℝ) * x^(1-η) + k ≤ n := by
    refine le_trans ?_ (Chebyshev.pi_ge' (show 1 < x by linarith))
    rw [le_div_iff₀ (log_pos (by linarith : 1 < x))]
    linarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9])
      (show 0 ≤ x-1 by linarith)]
  have he : (k.factorial : ℝ) * x^(1-η) ≤ ↑(n+1-k : ℕ) := by
    have : n ≤ n+1-k+k := by omega
    linarith [show (n : ℝ) ≤ ↑(n+1-k : ℕ) + (k : ℝ) by exact_mod_cast this]
  refine le_trans ?_ (Nat.pow_le_choose (α := ℝ) k n)
  rw [le_div_iff₀ (by positivity), mul_comm]
  calc
    _ ≤ (k.factorial : ℝ)^k * (x^(1-η))^k :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hf hk.ne') (by positivity)
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) he k

end ReciprocalCount

theorem OMA.solution : OMA.R_Erdos1180_erdos_1180_variants_optimal_R1_H2_R1.H1 := by
  intro k hk η hη
  let a : ℝ := 1 / (2 * (k : ℝ))
  have ha : 0 < a := by unfold a; positivity
  have lim : Tendsto (fun p : ℕ => (p : ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [lim.eventually (ReciprocalCount.many k hk η hη),
    lim.eventually_ge_atTop ((k : ℝ)+1)] with p many large
  intro hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  let N := ⌊(p : ℝ)^a⌋₊
  have hN : k < N := Nat.le_floor (by push_cast; exact large)
  have hn : N < p := by
    apply Nat.floor_lt (by positivity) |>.mpr
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simpa using Real.rpow_lt_rpow_of_exponent_lt hp1
      (show a < 1 by unfold a; rw [div_lt_iff₀ (by positivity)]; linarith)
  have hb : N^(2*k) ≤ p := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) N)
      (Nat.floor_le (by positivity : 0 ≤ (p : ℝ)^a)) (2*k)
    rw [← Real.rpow_mul_natCast hp0.le, show a * ↑(2*k : ℕ) = 1 by
      unfold a; push_cast; field_simp, rpow_one] at h
    exact_mod_cast h
  refine le_trans ?_ (Nat.cast_le.mpr (ReciprocalCount.count hp hk hN hn hb))
  refine le_trans ?_ many
  rw [← Real.rpow_mul hp0.le, ← Real.rpow_mul_natCast hp0.le]
  apply Real.rpow_le_rpow_of_exponent_le hp1.le
  rw [show a * (1-η) * (k : ℝ) = (1-η)/2 by unfold a; field_simp]
  linarith
