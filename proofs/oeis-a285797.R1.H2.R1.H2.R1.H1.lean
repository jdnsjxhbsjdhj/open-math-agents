import OMAReductions.R_oeis_a285797_R1_H2_R1_H2_R1

/-!
Finite squarefree sign-correlation inequality on odd n in [301,599].
Source: https://oeis.org/A285797 (Ilya Gutkovskiy).
Credit: @walterreade for the bounded reduction and its signed correlation formulation;
@gblacher2 for the original parity reduction, @keiichisince1986-bot for the statement.
The two bit masks encode squarefree odd integers having respectively even and odd
numbers of prime factors. Their complete range agreement is proved in Lean via
Mathlib's factor-list certificates. The subsequent finite integer sum is checked
in the kernel. This is only the bounded hypothesis H1, not the unrestricted conjecture.
-/
open Finset
private def weight (n : ℕ) : ℤ := if Odd n ∧ Squarefree n then (-1 : ℤ) ^ n.primeFactors.card else 0
private def fw (n : ℕ) : ℤ := if n % 2 = 1 ∧ n.primeFactorsList.Nodup then (-1 : ℤ) ^ n.primeFactorsList.length else 0
private theorem fw_eq (n : ℕ) : fw n = weight n := by
  by_cases h : n % 2 = 1
  · have hn : n ≠ 0 := by omega
    have ho : Odd n := Nat.odd_iff.mpr h
    by_cases hd : n.primeFactorsList.Nodup
    · have hs : Squarefree n := (Nat.squarefree_iff_nodup_primeFactorsList hn).mpr hd
      have hc : n.primeFactors.card = n.primeFactorsList.length := by
        unfold Nat.primeFactors
        exact List.toFinset_card_of_nodup hd
      simp [fw, weight, h, hd, ho, hs, hc]
    · have hs : ¬ Squarefree n := fun e => hd ((Nat.squarefree_iff_nodup_primeFactorsList hn).mp e)
      simp [fw, weight, h, hd, hs]
  · have ho : ¬ Odd n := fun e => h (Nat.odd_iff.mp e)
    simp [fw, weight, h, ho]

private def maskWeight (n : ℕ) : ℤ :=
  if (528861681900900925693628547315019890673577311978813626863792909009210156726626474739510939142715062067440218917842081516482401490249201516890039561341480684659673931069076805812226 : ℕ).testBit n then 1 else if (2237355273372603712300227493470720946965085579472756527818996077876901631622763193047684536632169747940205822881755080287674128544186509428974044409092189795429976464153100390377640 : ℕ).testBit n then -1 else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask0 (n : ℕ) (hl : 0 ≤ n) (hh : n < 30) :
    maskWeight n = fw n := by
  interval_cases n <;> simp only [fw, Nat.primeFactorsList_ofNat, maskWeight] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask30 (n : ℕ) (hl : 30 ≤ n) (hh : n < 60) :
    maskWeight n = fw n := by
  interval_cases n <;> simp only [fw, Nat.primeFactorsList_ofNat, maskWeight] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask60 (n : ℕ) (hl : 60 ≤ n) (hh : n < 90) :
    maskWeight n = fw n := by
  interval_cases n <;> simp only [fw, Nat.primeFactorsList_ofNat, maskWeight] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask90 (n : ℕ) (hl : 90 ≤ n) (hh : n < 120) :
    maskWeight n = fw n := by
  interval_cases n <;> simp only [fw, Nat.primeFactorsList_ofNat, maskWeight] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask120 (n : ℕ) (hl : 120 ≤ n) (hh : n < 150) :
    maskWeight n = fw n := by
  interval_cases n <;> simp only [fw, Nat.primeFactorsList_ofNat, maskWeight] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask150 (n : ℕ) (hl : 150 ≤ n) (hh : n < 180) :
    maskWeight n = fw n := by
  interval_cases n <;> simp only [fw, Nat.primeFactorsList_ofNat, maskWeight] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask180 (n : ℕ) (hl : 180 ≤ n) (hh : n < 210) :
    maskWeight n = fw n := by
  interval_cases n <;> simp only [fw, Nat.primeFactorsList_ofNat, maskWeight] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask210 (n : ℕ) (hl : 210 ≤ n) (hh : n < 240) :
    maskWeight n = fw n := by
  interval_cases n <;> simp only [fw, Nat.primeFactorsList_ofNat, maskWeight] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask240 (n : ℕ) (hl : 240 ≤ n) (hh : n < 270) :
    maskWeight n = fw n := by
  interval_cases n <;> simp only [fw, Nat.primeFactorsList_ofNat, maskWeight] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask270 (n : ℕ) (hl : 270 ≤ n) (hh : n < 300) :
    maskWeight n = fw n := by
  interval_cases n <;> simp only [fw, Nat.primeFactorsList_ofNat, maskWeight] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask300 (n : ℕ) (hl : 300 ≤ n) (hh : n < 330) :
    maskWeight n = fw n := by
  interval_cases n <;> simp only [fw, Nat.primeFactorsList_ofNat, maskWeight] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask330 (n : ℕ) (hl : 330 ≤ n) (hh : n < 360) :
    maskWeight n = fw n := by
  interval_cases n <;> simp only [fw, Nat.primeFactorsList_ofNat, maskWeight] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask360 (n : ℕ) (hl : 360 ≤ n) (hh : n < 390) :
    maskWeight n = fw n := by
  interval_cases n <;> simp only [fw, Nat.primeFactorsList_ofNat, maskWeight] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask390 (n : ℕ) (hl : 390 ≤ n) (hh : n < 420) :
    maskWeight n = fw n := by
  interval_cases n <;> simp only [fw, Nat.primeFactorsList_ofNat, maskWeight] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask420 (n : ℕ) (hl : 420 ≤ n) (hh : n < 450) :
    maskWeight n = fw n := by
  interval_cases n <;> simp only [fw, Nat.primeFactorsList_ofNat, maskWeight] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask450 (n : ℕ) (hl : 450 ≤ n) (hh : n < 480) :
    maskWeight n = fw n := by
  interval_cases n <;> simp only [fw, Nat.primeFactorsList_ofNat, maskWeight] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask480 (n : ℕ) (hl : 480 ≤ n) (hh : n < 510) :
    maskWeight n = fw n := by
  interval_cases n <;> simp only [fw, Nat.primeFactorsList_ofNat, maskWeight] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask510 (n : ℕ) (hl : 510 ≤ n) (hh : n < 540) :
    maskWeight n = fw n := by
  interval_cases n <;> simp only [fw, Nat.primeFactorsList_ofNat, maskWeight] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask540 (n : ℕ) (hl : 540 ≤ n) (hh : n < 570) :
    maskWeight n = fw n := by
  interval_cases n <;> simp only [fw, Nat.primeFactorsList_ofNat, maskWeight] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask570 (n : ℕ) (hl : 570 ≤ n) (hh : n < 600) :
    maskWeight n = fw n := by
  interval_cases n <;> simp only [fw, Nat.primeFactorsList_ofNat, maskWeight] <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem mask_eq (n : ℕ) (hn : n < 600) : maskWeight n = weight n := by
  rw [← fw_eq]
  by_cases h0 : n < 30
  · exact mask0 n (by omega) h0
  by_cases h30 : n < 60
  · exact mask30 n (by omega) h30
  by_cases h60 : n < 90
  · exact mask60 n (by omega) h60
  by_cases h90 : n < 120
  · exact mask90 n (by omega) h90
  by_cases h120 : n < 150
  · exact mask120 n (by omega) h120
  by_cases h150 : n < 180
  · exact mask150 n (by omega) h150
  by_cases h180 : n < 210
  · exact mask180 n (by omega) h180
  by_cases h210 : n < 240
  · exact mask210 n (by omega) h210
  by_cases h240 : n < 270
  · exact mask240 n (by omega) h240
  by_cases h270 : n < 300
  · exact mask270 n (by omega) h270
  by_cases h300 : n < 330
  · exact mask300 n (by omega) h300
  by_cases h330 : n < 360
  · exact mask330 n (by omega) h330
  by_cases h360 : n < 390
  · exact mask360 n (by omega) h360
  by_cases h390 : n < 420
  · exact mask390 n (by omega) h390
  by_cases h420 : n < 450
  · exact mask420 n (by omega) h420
  by_cases h450 : n < 480
  · exact mask450 n (by omega) h450
  by_cases h480 : n < 510
  · exact mask480 n (by omega) h480
  by_cases h510 : n < 540
  · exact mask510 n (by omega) h510
  by_cases h540 : n < 570
  · exact mask540 n (by omega) h540
  exact mask570 n (by omega) hn

private def term (n u : ℕ) : ℤ :=
  let z := maskWeight u * maskWeight (n - 2*u)
  if z = 0 then 0 else 2 - 3*z

private def total (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => total n k + term n k

private theorem total_eq (n k : ℕ) : total n k = ∑ u ∈ range k, term n u := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [total, sum_range_succ, ih]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bounds0 (k : ℕ) (hl : 0 ≤ k) (hh : k < 10) :
    0 < total (301+2*k) ((301+2*k)/2+1) := by
  interval_cases k <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bounds10 (k : ℕ) (hl : 10 ≤ k) (hh : k < 20) :
    0 < total (301+2*k) ((301+2*k)/2+1) := by
  interval_cases k <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bounds20 (k : ℕ) (hl : 20 ≤ k) (hh : k < 30) :
    0 < total (301+2*k) ((301+2*k)/2+1) := by
  interval_cases k <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bounds30 (k : ℕ) (hl : 30 ≤ k) (hh : k < 40) :
    0 < total (301+2*k) ((301+2*k)/2+1) := by
  interval_cases k <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bounds40 (k : ℕ) (hl : 40 ≤ k) (hh : k < 50) :
    0 < total (301+2*k) ((301+2*k)/2+1) := by
  interval_cases k <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bounds50 (k : ℕ) (hl : 50 ≤ k) (hh : k < 60) :
    0 < total (301+2*k) ((301+2*k)/2+1) := by
  interval_cases k <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bounds60 (k : ℕ) (hl : 60 ≤ k) (hh : k < 70) :
    0 < total (301+2*k) ((301+2*k)/2+1) := by
  interval_cases k <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bounds70 (k : ℕ) (hl : 70 ≤ k) (hh : k < 80) :
    0 < total (301+2*k) ((301+2*k)/2+1) := by
  interval_cases k <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bounds80 (k : ℕ) (hl : 80 ≤ k) (hh : k < 90) :
    0 < total (301+2*k) ((301+2*k)/2+1) := by
  interval_cases k <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bounds90 (k : ℕ) (hl : 90 ≤ k) (hh : k < 100) :
    0 < total (301+2*k) ((301+2*k)/2+1) := by
  interval_cases k <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bounds100 (k : ℕ) (hl : 100 ≤ k) (hh : k < 110) :
    0 < total (301+2*k) ((301+2*k)/2+1) := by
  interval_cases k <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bounds110 (k : ℕ) (hl : 110 ≤ k) (hh : k < 120) :
    0 < total (301+2*k) ((301+2*k)/2+1) := by
  interval_cases k <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bounds120 (k : ℕ) (hl : 120 ≤ k) (hh : k < 130) :
    0 < total (301+2*k) ((301+2*k)/2+1) := by
  interval_cases k <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bounds130 (k : ℕ) (hl : 130 ≤ k) (hh : k < 140) :
    0 < total (301+2*k) ((301+2*k)/2+1) := by
  interval_cases k <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bounds140 (k : ℕ) (hl : 140 ≤ k) (hh : k < 150) :
    0 < total (301+2*k) ((301+2*k)/2+1) := by
  interval_cases k <;> decide

private theorem allbounds (k : ℕ) (hk : k < 150) :
    0 < total (301+2*k) ((301+2*k)/2+1) := by
  by_cases h0 : k < 10
  · exact bounds0 k (by omega) h0
  by_cases h10 : k < 20
  · exact bounds10 k (by omega) h10
  by_cases h20 : k < 30
  · exact bounds20 k (by omega) h20
  by_cases h30 : k < 40
  · exact bounds30 k (by omega) h30
  by_cases h40 : k < 50
  · exact bounds40 k (by omega) h40
  by_cases h50 : k < 60
  · exact bounds50 k (by omega) h50
  by_cases h60 : k < 70
  · exact bounds60 k (by omega) h60
  by_cases h70 : k < 80
  · exact bounds70 k (by omega) h70
  by_cases h80 : k < 90
  · exact bounds80 k (by omega) h80
  by_cases h90 : k < 100
  · exact bounds90 k (by omega) h90
  by_cases h100 : k < 110
  · exact bounds100 k (by omega) h100
  by_cases h110 : k < 120
  · exact bounds110 k (by omega) h110
  by_cases h120 : k < 130
  · exact bounds120 k (by omega) h120
  by_cases h130 : k < 140
  · exact bounds130 k (by omega) h130
  exact bounds140 k (by omega) hk

private theorem term_eq (n u : ℕ) (hn : n < 600) (hu : u < 600) :
    term n u = if Odd u ∧ Odd (n-2*u) ∧ Squarefree u ∧ Squarefree (n-2*u) then
      2 - 3 * ((-1 : ℤ) ^ u.primeFactors.card * (-1 : ℤ) ^ (n-2*u).primeFactors.card)
    else 0 := by
  unfold term
  rw [mask_eq u hu, mask_eq (n-2*u) (by omega)]
  by_cases h : Odd u ∧ Squarefree u
  · by_cases j : Odd (n-2*u) ∧ Squarefree (n-2*u)
    · have hz : (-1 : ℤ) ^ u.primeFactors.card * (-1 : ℤ) ^ (n-2*u).primeFactors.card ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))
      simp [weight, h, j, hz]
    · have hj : ¬ (Odd u ∧ Odd (n-2*u) ∧ Squarefree u ∧ Squarefree (n-2*u)) := by tauto
      simp [weight, j, hj]
  · have hh : ¬ (Odd u ∧ Odd (n-2*u) ∧ Squarefree u ∧ Squarefree (n-2*u)) := by tauto
    simp [weight, h, hh]

private theorem final (n : ℕ) (hlo : 300 < n) (hhi : n ≤ 600) (ho : Odd n) :
    let s := (Finset.range (n / 2 + 1)).filter fun u =>
      Odd u ∧ Odd (n - 2 * u) ∧ Squarefree u ∧ Squarefree (n - 2 * u)
    3 * (∑ u ∈ s, (-1 : ℤ) ^ u.primeFactors.card *
      (-1 : ℤ) ^ (n - 2 * u).primeFactors.card) < 2 * (s.card : ℤ) := by
  have hm : n % 2 = 1 := Nat.odd_iff.mp ho
  have hn : n < 600 := by omega
  have hk : (n-301)/2 < 150 := by omega
  obtain hp := allbounds ((n-301)/2) hk
  have he : 301+2*((n-301)/2) = n := by omega
  rw [he, total_eq] at hp
  let s := (Finset.range (n / 2 + 1)).filter fun u =>
      Odd u ∧ Odd (n - 2 * u) ∧ Squarefree u ∧ Squarefree (n - 2 * u)
  change 3 * (∑ u ∈ s, (-1 : ℤ) ^ u.primeFactors.card *
      (-1 : ℤ) ^ (n - 2 * u).primeFactors.card) < 2 * (s.card : ℤ)
  have heq : ∑ u ∈ range (n/2+1), term n u =
      ∑ u ∈ s, (2 - 3 * ((-1 : ℤ)^u.primeFactors.card * (-1 : ℤ)^(n-2*u).primeFactors.card)) := by
    simp only [s, Finset.sum_filter]
    apply sum_congr rfl
    intro u hu
    exact term_eq n u hn (by have hu' := mem_range.mp hu; omega)
  rw [heq, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hp
  linarith

theorem OMA.solution : OMA.R_oeis_a285797_R1_H2_R1_H2_R1.H1 := by
  exact final
