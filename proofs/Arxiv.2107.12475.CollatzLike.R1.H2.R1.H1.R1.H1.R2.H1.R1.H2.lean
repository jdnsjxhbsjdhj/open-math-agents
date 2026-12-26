import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R1.H1.R2.H1.R1.H2.

We settle the infinite 3-adic valuation families around n = 2 (1 <= w <= 1594000)
and n = 8 (1 <= w <= 1594000) for all v >= 9 using first- and second-order 3-adic
valuation lifting (valDigit2_2nd_le120, valDigit8_2nd_le120) with modular fallback mod 3 ^ 63.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H2

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1
  (digitTwo digitModPow valDigit2_2nd_le120 valDigit8_2nd_le120)

private def C2_120 : ℕ := 609351618462866137993606445585064867237271889375207477239
private def D2_120 : ℕ := 961580236976229999880452953485759711994578827108184605146
private def C8_120 : ℕ := 1261287283420377412914036097742445668824412741718405308875
private def D8_120 : ℕ := 442784969388058838300874819762050216782873598636877111710

private def C2_10 : ℕ := 50770
private def INV2_10 : ℕ := 3502
private def C2_35 : ℕ := 20498747159554111
private def C2_70 : ℕ := 134919816416333302919215642774993
private def D2_35 : ℕ := 37211961404372687

private def C8_10 : ℕ := 1585
private def INV8_10 : ℕ := 1900
private def C8_35 : ℕ := 11099645637470722
private def C8_70 : ℕ := 1125401735665606582883085179342005
private def D8_35 : ℕ := 30082910226865739

private def M35 : ℕ := 50031545098999707
private def M63 : ℕ := 1144561273430837494885949696427
private def M70 : ℕ := 2503155504993241601315571986085849

private theorem M35_eq : (3 : ℕ) ^ 35 = M35 := by unfold M35; decide +kernel
private theorem M63_eq : (3 : ℕ) ^ 63 = M63 := by unfold M63; decide +kernel
private theorem M70_eq : (3 : ℕ) ^ 70 = M70 := by unfold M70; decide +kernel

private theorem c2_mod10 : C2_120 % 59049 = C2_10 := by unfold C2_120 C2_10; decide +kernel
private theorem inv2_mul : (INV2_10 * C2_10) % 59049 = 1 := by unfold INV2_10 C2_10; decide +kernel
private theorem c2_mod35 : C2_120 % M35 = C2_35 := by unfold C2_120 M35 C2_35; decide +kernel
private theorem c2_mod70 : C2_120 % M70 = C2_70 := by unfold C2_120 M70 C2_70; decide +kernel
private theorem d2_mod35 : D2_120 % M35 = D2_35 := by unfold D2_120 M35 D2_35; decide +kernel

private theorem c8_mod10 : C8_120 % 59049 = C8_10 := by unfold C8_120 C8_10; decide +kernel
private theorem inv8_mul : (INV8_10 * C8_10) % 59049 = 1 := by unfold INV8_10 C8_10; decide +kernel
private theorem c8_mod35 : C8_120 % M35 = C8_35 := by unfold C8_120 M35 C8_35; decide +kernel
private theorem c8_mod70 : C8_120 % M70 = C8_70 := by unfold C8_120 M70 C8_70; decide +kernel
private theorem d8_mod35 : D8_120 % M35 = D8_35 := by unfold D8_120 M35 D8_35; decide +kernel

private def hasTwo : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, m => (m % 3 == 2) || hasTwo k (m / 3)

private theorem hasTwoSound (k m : ℕ) (h : hasTwo k m = true) :
    ∃ i < k, m / 3 ^ i % 3 = 2 := by
  induction k generalizing m with
  | zero => simp [hasTwo] at h
  | succ k ih =>
    rw [hasTwo, Bool.or_eq_true_iff] at h
    rcases h with h | h
    · exact ⟨0, by omega, by simpa using h⟩
    · obtain ⟨i, hi, hd⟩ := ih _ h
      refine ⟨i + 1, by omega, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact hd

private def binToTer : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, b => (b % 2) + 3 * binToTer k (b / 2)

private def terToBin : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, y => (y % 3) + 2 * terToBin k (y / 3)

private theorem binToTer_terToBin :
    ∀ (k y : ℕ), y < 3 ^ k → hasTwo k y = false →
      terToBin k y < 2 ^ k ∧ binToTer k (terToBin k y) = y
  | 0, y, hy, _ => by
    have h0 : y = 0 := by simpa using hy
    subst h0
    simp [terToBin, binToTer]
  | k + 1, y, hy, hno => by
    simp only [hasTwo, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    have hd : y % 3 < 2 := by omega
    have hy' : y / 3 < 3 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ] using hy
    obtain ⟨hb, hrec⟩ := binToTer_terToBin k (y / 3) hy' hno.2
    refine ⟨?_, ?_⟩
    · simp only [terToBin, pow_succ]
      omega
    · simp only [terToBin, binToTer]
      have hmod : (y % 3 + 2 * terToBin k (y / 3)) % 2 = y % 3 := by omega
      have hdiv : (y % 3 + 2 * terToBin k (y / 3)) / 2 = terToBin k (y / 3) := by omega
      rw [hmod, hdiv, hrec]
      omega

private def firstTwo : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => if x % 3 == 2 then 0 else 1 + firstTwo k (x / 3)

private theorem firstTwo_sound :
    ∀ (k x : ℕ), firstTwo k x < k → x / 3 ^ (firstTwo k x) % 3 = 2
  | 0, _, h => by omega
  | k + 1, x, h => by
    unfold firstTwo at h ⊢
    cases h2 : (x % 3 == 2) with
    | true =>
      simp only [↓reduceIte, pow_zero, Nat.div_one]
      exact beq_iff_eq.mp h2
    | false =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have ih := firstTwo_sound k (x / 3) (by omega)
      rw [Nat.add_comm 1, pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih

private def powMod (m b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, n =>
    let t := powMod m b fuel (n / 2)
    ((t * t) % m * (if n % 2 = 0 then 1 else b % m)) % m

private theorem powMod_eq (m b fuel n : ℕ) (h : n < 2 ^ fuel) :
    powMod m b fuel n = b ^ n % m := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [hn, powMod]
  | succ fuel ih =>
    have hf : n / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
    rw [powMod, ih _ hf]
    have hbit : (if n % 2 = 0 then 1 else b % m) ≡ b ^ (n % 2) [MOD m] := by
      rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hh | hh
      · simp [hh, Nat.ModEq.refl]
      · simp [hh, Nat.mod_modEq]
    have hsq : ((b ^ (n / 2) % m) * (b ^ (n / 2) % m)) % m ≡
        b ^ (n / 2) * b ^ (n / 2) [MOD m] :=
      (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _))
    have hmul : (((b ^ (n / 2) % m) * (b ^ (n / 2) % m)) % m *
        (if n % 2 = 0 then 1 else b % m)) ≡
        b ^ (n / 2) * b ^ (n / 2) * b ^ (n % 2) [MOD m] :=
      hsq.mul hbit
    have hexp : b ^ (n / 2) * b ^ (n / 2) * b ^ (n % 2) = b ^ n := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hexp] at hmul
    exact hmul

private theorem cube_next (v v' a b : ℕ) (hv : v' = v + 1) (ha : a = 4 ^ (3 ^ v) % M63)
    (hb : b = ((a * a) % M63 * a) % M63) : b = 4 ^ (3 ^ v') % M63 := by
  subst hv
  rw [hb, ha]
  have hpow : 4 ^ (3 ^ (v + 1)) = 4 ^ (3 ^ v) * 4 ^ (3 ^ v) * 4 ^ (3 ^ v) := by
    rw [← pow_add, ← pow_add]; congr 1; rw [pow_succ]; ring
  rw [hpow]
  have h1 : ((4 ^ (3 ^ v) % M63) * (4 ^ (3 ^ v) % M63)) % M63 ≡
      4 ^ (3 ^ v) * 4 ^ (3 ^ v) [MOD M63] :=
    (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _))
  exact h1.mul (Nat.mod_modEq _ _)

private def bv0 : ℕ := 4
private def bv1 : ℕ := 64
private def bv2 : ℕ := 262144
private def bv3 : ℕ := 18014398509481984
private def bv4 : ℕ := 464870763678955025668562519167
private def bv5 : ℕ := 1144422539278574465867920462405
private def bv6 : ℕ := 284424241028513984967073166128
private def bv7 : ℕ := 341879646741220253902344665734
private def bv8 : ℕ := 811377775012333174326669233071
private def bv9 : ℕ := 777973491147161182415380430257
private def bv10 : ℕ := 443354880844749677895913536379
private def bv11 : ℕ := 971421300814770179839682947639
private def bv12 : ℕ := 118319610012069565513188439570
private def bv13 : ℕ := 866652440983117928785108661131
private def bv14 : ℕ := 947513223052186250100596615488
private def bv15 : ℕ := 552354904923434518624590309166
private def bv16 : ℕ := 785866816057638399499442184121
private def bv17 : ℕ := 1011188024980910219045118997369
private def bv18 : ℕ := 302421579736747637319063670603
private def bv19 : ℕ := 852099061284565228510128015391
private def bv20 : ℕ := 392420523697425862944569372521
private def bv21 : ℕ := 778392853533140766993870995161
private def bv22 : ℕ := 1034482649428865894194978276735
private def bv23 : ℕ := 553674935198289980592820022905
private def bv24 : ℕ := 459731882986013026682471035144
private def bv25 : ℕ := 868610806355864298157059071152
private def bv26 : ℕ := 299691382509694847229890297806
private def bv27 : ℕ := 745907740263077024465183188270
private def bv28 : ℕ := 859225555395163418375160218494
private def bv29 : ℕ := 472249138516418813915523806497
private def bv30 : ℕ := 780880041421013389032154921474
private def bv31 : ℕ := 53517577401365177324565371566
private def bv32 : ℕ := 160552732204095531973696114696
private def bv33 : ℕ := 481658196612286595921088344086
private def bv34 : ℕ := 300413316406022292877315335829

private theorem bv0_eq : bv0 = 4 ^ (3 ^ 0) % M63 := by unfold bv0 M63; decide +kernel
private theorem bv1_eq : bv1 = 4 ^ (3 ^ 1) % M63 :=
  cube_next 0 1 bv0 bv1 rfl bv0_eq (by unfold bv0 bv1 M63; decide +kernel)
private theorem bv2_eq : bv2 = 4 ^ (3 ^ 2) % M63 :=
  cube_next 1 2 bv1 bv2 rfl bv1_eq (by unfold bv1 bv2 M63; decide +kernel)
private theorem bv3_eq : bv3 = 4 ^ (3 ^ 3) % M63 :=
  cube_next 2 3 bv2 bv3 rfl bv2_eq (by unfold bv2 bv3 M63; decide +kernel)
private theorem bv4_eq : bv4 = 4 ^ (3 ^ 4) % M63 :=
  cube_next 3 4 bv3 bv4 rfl bv3_eq (by unfold bv3 bv4 M63; decide +kernel)
private theorem bv5_eq : bv5 = 4 ^ (3 ^ 5) % M63 :=
  cube_next 4 5 bv4 bv5 rfl bv4_eq (by unfold bv4 bv5 M63; decide +kernel)
private theorem bv6_eq : bv6 = 4 ^ (3 ^ 6) % M63 :=
  cube_next 5 6 bv5 bv6 rfl bv5_eq (by unfold bv5 bv6 M63; decide +kernel)
private theorem bv7_eq : bv7 = 4 ^ (3 ^ 7) % M63 :=
  cube_next 6 7 bv6 bv7 rfl bv6_eq (by unfold bv6 bv7 M63; decide +kernel)
private theorem bv8_eq : bv8 = 4 ^ (3 ^ 8) % M63 :=
  cube_next 7 8 bv7 bv8 rfl bv7_eq (by unfold bv7 bv8 M63; decide +kernel)
private theorem bv9_eq : bv9 = 4 ^ (3 ^ 9) % M63 :=
  cube_next 8 9 bv8 bv9 rfl bv8_eq (by unfold bv8 bv9 M63; decide +kernel)
private theorem bv10_eq : bv10 = 4 ^ (3 ^ 10) % M63 :=
  cube_next 9 10 bv9 bv10 rfl bv9_eq (by unfold bv9 bv10 M63; decide +kernel)
private theorem bv11_eq : bv11 = 4 ^ (3 ^ 11) % M63 :=
  cube_next 10 11 bv10 bv11 rfl bv10_eq (by unfold bv10 bv11 M63; decide +kernel)
private theorem bv12_eq : bv12 = 4 ^ (3 ^ 12) % M63 :=
  cube_next 11 12 bv11 bv12 rfl bv11_eq (by unfold bv11 bv12 M63; decide +kernel)
private theorem bv13_eq : bv13 = 4 ^ (3 ^ 13) % M63 :=
  cube_next 12 13 bv12 bv13 rfl bv12_eq (by unfold bv12 bv13 M63; decide +kernel)
private theorem bv14_eq : bv14 = 4 ^ (3 ^ 14) % M63 :=
  cube_next 13 14 bv13 bv14 rfl bv13_eq (by unfold bv13 bv14 M63; decide +kernel)
private theorem bv15_eq : bv15 = 4 ^ (3 ^ 15) % M63 :=
  cube_next 14 15 bv14 bv15 rfl bv14_eq (by unfold bv14 bv15 M63; decide +kernel)
private theorem bv16_eq : bv16 = 4 ^ (3 ^ 16) % M63 :=
  cube_next 15 16 bv15 bv16 rfl bv15_eq (by unfold bv15 bv16 M63; decide +kernel)
private theorem bv17_eq : bv17 = 4 ^ (3 ^ 17) % M63 :=
  cube_next 16 17 bv16 bv17 rfl bv16_eq (by unfold bv16 bv17 M63; decide +kernel)
private theorem bv18_eq : bv18 = 4 ^ (3 ^ 18) % M63 :=
  cube_next 17 18 bv17 bv18 rfl bv17_eq (by unfold bv17 bv18 M63; decide +kernel)
private theorem bv19_eq : bv19 = 4 ^ (3 ^ 19) % M63 :=
  cube_next 18 19 bv18 bv19 rfl bv18_eq (by unfold bv18 bv19 M63; decide +kernel)
private theorem bv20_eq : bv20 = 4 ^ (3 ^ 20) % M63 :=
  cube_next 19 20 bv19 bv20 rfl bv19_eq (by unfold bv19 bv20 M63; decide +kernel)
private theorem bv21_eq : bv21 = 4 ^ (3 ^ 21) % M63 :=
  cube_next 20 21 bv20 bv21 rfl bv20_eq (by unfold bv20 bv21 M63; decide +kernel)
private theorem bv22_eq : bv22 = 4 ^ (3 ^ 22) % M63 :=
  cube_next 21 22 bv21 bv22 rfl bv21_eq (by unfold bv21 bv22 M63; decide +kernel)
private theorem bv23_eq : bv23 = 4 ^ (3 ^ 23) % M63 :=
  cube_next 22 23 bv22 bv23 rfl bv22_eq (by unfold bv22 bv23 M63; decide +kernel)
private theorem bv24_eq : bv24 = 4 ^ (3 ^ 24) % M63 :=
  cube_next 23 24 bv23 bv24 rfl bv23_eq (by unfold bv23 bv24 M63; decide +kernel)
private theorem bv25_eq : bv25 = 4 ^ (3 ^ 25) % M63 :=
  cube_next 24 25 bv24 bv25 rfl bv24_eq (by unfold bv24 bv25 M63; decide +kernel)
private theorem bv26_eq : bv26 = 4 ^ (3 ^ 26) % M63 :=
  cube_next 25 26 bv25 bv26 rfl bv25_eq (by unfold bv25 bv26 M63; decide +kernel)
private theorem bv27_eq : bv27 = 4 ^ (3 ^ 27) % M63 :=
  cube_next 26 27 bv26 bv27 rfl bv26_eq (by unfold bv26 bv27 M63; decide +kernel)
private theorem bv28_eq : bv28 = 4 ^ (3 ^ 28) % M63 :=
  cube_next 27 28 bv27 bv28 rfl bv27_eq (by unfold bv27 bv28 M63; decide +kernel)
private theorem bv29_eq : bv29 = 4 ^ (3 ^ 29) % M63 :=
  cube_next 28 29 bv28 bv29 rfl bv28_eq (by unfold bv28 bv29 M63; decide +kernel)
private theorem bv30_eq : bv30 = 4 ^ (3 ^ 30) % M63 :=
  cube_next 29 30 bv29 bv30 rfl bv29_eq (by unfold bv29 bv30 M63; decide +kernel)
private theorem bv31_eq : bv31 = 4 ^ (3 ^ 31) % M63 :=
  cube_next 30 31 bv30 bv31 rfl bv30_eq (by unfold bv30 bv31 M63; decide +kernel)
private theorem bv32_eq : bv32 = 4 ^ (3 ^ 32) % M63 :=
  cube_next 31 32 bv31 bv32 rfl bv31_eq (by unfold bv31 bv32 M63; decide +kernel)
private theorem bv33_eq : bv33 = 4 ^ (3 ^ 33) % M63 :=
  cube_next 32 33 bv32 bv33 rfl bv32_eq (by unfold bv32 bv33 M63; decide +kernel)
private theorem bv34_eq : bv34 = 4 ^ (3 ^ 34) % M63 :=
  cube_next 33 34 bv33 bv34 rfl bv33_eq (by unfold bv33 bv34 M63; decide +kernel)

private def bTable : List ℕ := [bv9, bv10, bv11, bv12, bv13, bv14, bv15, bv16, bv17, bv18, bv19, bv20, bv21, bv22, bv23, bv24, bv25, bv26, bv27, bv28, bv29, bv30, bv31, bv32, bv33, bv34]

private def BasesValid : ℕ → List ℕ → Prop
  | _, [] => True
  | v, b :: rest => b = 4 ^ (3 ^ v) % M63 ∧ BasesValid (v + 1) rest

private theorem basesValid_cons (v v' b : ℕ) (rest : List ℕ) (hv : v' = v + 1)
    (hb : b = 4 ^ (3 ^ v) % M63) (hrest : BasesValid v' rest) : BasesValid v (b :: rest) := by
  subst hv; exact ⟨hb, hrest⟩

private theorem bTable_valid : BasesValid 9 bTable := by
  unfold bTable
  exact
  basesValid_cons 9 10 bv9 _ rfl bv9_eq <|
  basesValid_cons 10 11 bv10 _ rfl bv10_eq <|
  basesValid_cons 11 12 bv11 _ rfl bv11_eq <|
  basesValid_cons 12 13 bv12 _ rfl bv12_eq <|
  basesValid_cons 13 14 bv13 _ rfl bv13_eq <|
  basesValid_cons 14 15 bv14 _ rfl bv14_eq <|
  basesValid_cons 15 16 bv15 _ rfl bv15_eq <|
  basesValid_cons 16 17 bv16 _ rfl bv16_eq <|
  basesValid_cons 17 18 bv17 _ rfl bv17_eq <|
  basesValid_cons 18 19 bv18 _ rfl bv18_eq <|
  basesValid_cons 19 20 bv19 _ rfl bv19_eq <|
  basesValid_cons 20 21 bv20 _ rfl bv20_eq <|
  basesValid_cons 21 22 bv21 _ rfl bv21_eq <|
  basesValid_cons 22 23 bv22 _ rfl bv22_eq <|
  basesValid_cons 23 24 bv23 _ rfl bv23_eq <|
  basesValid_cons 24 25 bv24 _ rfl bv24_eq <|
  basesValid_cons 25 26 bv25 _ rfl bv25_eq <|
  basesValid_cons 26 27 bv26 _ rfl bv26_eq <|
  basesValid_cons 27 28 bv27 _ rfl bv27_eq <|
  basesValid_cons 28 29 bv28 _ rfl bv28_eq <|
  basesValid_cons 29 30 bv29 _ rfl bv29_eq <|
  basesValid_cons 30 31 bv30 _ rfl bv30_eq <|
  basesValid_cons 31 32 bv31 _ rfl bv31_eq <|
  basesValid_cons 32 33 bv32 _ rfl bv32_eq <|
  basesValid_cons 33 34 bv33 _ rfl bv33_eq <|
  basesValid_cons 34 35 bv34 _ rfl bv34_eq <|
  trivial

private theorem firstOrder_from_mod (C C' D v w k i : ℕ)
    (hC : C % 3 ^ k = C' % 3 ^ k) (hi : i < k) (hiv : i < v + 1)
    (hdig : (C' * w) / 3 ^ i % 3 = 2) :
    (C * w + 3 ^ (v + 1) * D * w ^ 2) / 3 ^ i % 3 = 2 := by
  have h1 : C ≡ C' [MOD 3 ^ (i + 1)] :=
    (show C ≡ C' [MOD 3 ^ k] from hC).of_dvd (Nat.pow_dvd_pow 3 (by omega))
  have h2 : C * w ≡ C' * w [MOD 3 ^ (i + 1)] := h1.mul (Nat.ModEq.refl w)
  have hz : 3 ^ (v + 1) * D * w ^ 2 ≡ 0 [MOD 3 ^ (i + 1)] := by
    rw [mul_assoc]
    simpa only [zero_mul] using
      (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 3 (by omega : i + 1 ≤ v + 1))).mul
        (Nat.ModEq.refl (D * w ^ 2))
  have hsum : C * w + 3 ^ (v + 1) * D * w ^ 2 ≡ C' * w [MOD 3 ^ (i + 1)] := by
    simpa only [add_zero] using h2.add hz
  rw [digitModPow _ (i + 1) i (by omega), hsum, ← digitModPow _ (i + 1) i (by omega)]
  exact hdig

private theorem secondOrder_from_mod (C C70 D D35 v w i : ℕ)
    (hC : C % M70 = C70) (hD : D % M35 = D35)
    (hv : v < 35) (hi : i < v)
    (hdig : (C70 * w / 3 ^ (v + 1) + (D35 * w % M35) * w % M35) / 3 ^ i % 3 = 2) :
    (C * w + 3 ^ (v + 1) * D * w ^ 2) / 3 ^ (v + 1 + i) % 3 = 2 := by
  have hdw : (D35 * w % M35) * w % M35 ≡ D * w ^ 2 [MOD 3 ^ (i + 1)] := by
    have hd1 : D35 ≡ D [MOD 3 ^ 35] := by
      change D35 % 3 ^ 35 = D % 3 ^ 35; rw [M35_eq, ← hD, Nat.mod_mod]
    have hd2 : D35 * w % M35 ≡ D * w [MOD 3 ^ 35] := by
      have h0 : D35 * w % M35 ≡ D35 * w [MOD 3 ^ 35] := by
        rw [M35_eq]; exact Nat.mod_modEq _ _
      exact h0.trans (hd1.mul (Nat.ModEq.refl w))
    have hd3 : (D35 * w % M35) * w % M35 ≡ D * w * w [MOD 3 ^ 35] := by
      have h0 : (D35 * w % M35) * w % M35 ≡ (D35 * w % M35) * w [MOD 3 ^ 35] := by
        rw [M35_eq]; exact Nat.mod_modEq _ _
      exact h0.trans (hd2.mul (Nat.ModEq.refl w))
    rw [show D * w * w = D * w ^ 2 by ring] at hd3
    exact hd3.of_dvd (Nat.pow_dvd_pow 3 (by omega))
  have hstep1 : (C70 * w / 3 ^ (v + 1) + D * w ^ 2) / 3 ^ i % 3 = 2 := by
    have hsum : C70 * w / 3 ^ (v + 1) + (D35 * w % M35) * w % M35 ≡
        C70 * w / 3 ^ (v + 1) + D * w ^ 2 [MOD 3 ^ (i + 1)] :=
      (Nat.ModEq.refl _).add hdw
    rw [digitModPow _ (i + 1) i (by omega), ← hsum, ← digitModPow _ (i + 1) i (by omega)]
    exact hdig
  have hdiv_add : C70 * w / 3 ^ (v + 1) + D * w ^ 2 =
      (C70 * w + 3 ^ (v + 1) * D * w ^ 2) / 3 ^ (v + 1) := by
    rw [mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
  rw [hdiv_add, Nat.div_div_eq_div_mul, ← pow_add] at hstep1
  have hc70 : C ≡ C70 [MOD 3 ^ (v + 1 + i + 1)] := by
    have h0 : C ≡ C70 [MOD 3 ^ 70] := by
      change C % 3 ^ 70 = C70 % 3 ^ 70; rw [M70_eq, hC, ← hC, Nat.mod_mod]
    exact h0.of_dvd (Nat.pow_dvd_pow 3 (by omega))
  have htot : C * w + 3 ^ (v + 1) * D * w ^ 2 ≡
      C70 * w + 3 ^ (v + 1) * D * w ^ 2 [MOD 3 ^ (v + 1 + i + 1)] :=
    (hc70.mul (Nat.ModEq.refl w)).add (Nat.ModEq.refl _)
  rw [digitModPow _ (v + 1 + i + 1) (v + 1 + i) (by omega), htot,
    ← digitModPow _ (v + 1 + i + 1) (v + 1 + i) (by omega)]
  exact hstep1

private def checkVs (m w cw dw2 : ℕ) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => true
  | _, _, _, [] => false
  | steps + 1, v0, pow3, base :: rest =>
    (hasTwo v0 (cw / pow3 + dw2) || hasTwo 63 ((m * powMod M63 base 21 w) % M63)) &&
      checkVs m w cw dw2 steps (v0 + 1) (pow3 * 3) rest

private theorem checkVs_sound (s m C C70 D D35 w : ℕ)
    (hm : m = 2 ^ s) (hlt : w < 2 ^ 21)
    (hC : C % M70 = C70) (hD : D % M35 = D35)
    (hval : ∀ v i : ℕ, 9 ≤ v → i < min (2 * v + 1) 120 →
      (C * w + 3 ^ (v + 1) * D * w ^ 2) / 3 ^ i % 3 = 2 →
      2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w)))) :
    ∀ (steps v0 pow3 : ℕ) (bs : List ℕ) (v : ℕ),
      9 ≤ v0 → v0 + steps ≤ 35 → pow3 = 3 ^ (v0 + 1) → BasesValid v0 bs →
      v0 ≤ v → v < v0 + steps →
      checkVs m w (C70 * w) ((D35 * w % M35) * w % M35) steps v0 pow3 bs = true →
      2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w)))
  | 0, _, _, _, _, _, _, _, _, hlo, hhi, _ => by omega
  | _ + 1, _, _, [], _, _, _, _, _, _, _, hok => by simp [checkVs] at hok
  | steps + 1, v0, pow3, base :: rest, v, hv9, h35, hpow3, ⟨hbase, hrest⟩, hlo, hhi, hok => by
    simp only [checkVs, Bool.and_eq_true, Bool.or_eq_true] at hok
    by_cases heq : v = v0
    · subst heq
      rcases hok.1 with h2nd | hmod
      · obtain ⟨i, hi, hdig⟩ := hasTwoSound v _ h2nd
        rw [hpow3] at hdig
        have hd := secondOrder_from_mod C C70 D D35 v w i hC hD (by omega) hi hdig
        exact hval v (v + 1 + i) hv9 (by omega) hd
      · have hpow : 2 ^ (s + 2 * (3 ^ v * w)) = m * (4 ^ (3 ^ v)) ^ w := by
          rw [pow_add, pow_mul, pow_mul, hm]; norm_num
        have hmod_eq : (m * powMod M63 base 21 w) % M63 =
            2 ^ (s + 2 * (3 ^ v * w)) % M63 := by
          rw [powMod_eq M63 base 21 w hlt, hbase, hpow]
          have hp : (4 ^ (3 ^ v) % M63) ^ w ≡ (4 ^ (3 ^ v)) ^ w [MOD M63] :=
            (Nat.mod_modEq _ _).pow w
          exact (Nat.ModEq.refl m).mul ((Nat.mod_modEq _ _).trans hp)
        obtain ⟨i, hi, hdig⟩ := hasTwoSound 63 _ hmod
        apply digitTwo (i := i)
        rw [digitModPow _ 63 i hi, M63_eq, ← hmod_eq]
        exact hdig
    · have hpow3' : pow3 * 3 = 3 ^ (v0 + 1 + 1) := by rw [hpow3]; ring
      exact checkVs_sound s m C C70 D D35 w hm hlt hC hD hval steps (v0 + 1) (pow3 * 3) rest v
        (by omega) (by omega) hpow3' hrest (by omega) (by omega) hok.2

private def checkW (m wLo C35 C70 D35 w : ℕ) : Bool :=
  if w ≤ wLo then true
  else if 1594000 < w then true
  else
    let p := firstTwo 35 (C35 * w)
    decide (p < 35) && checkVs m w (C70 * w) ((D35 * w % M35) * w % M35) (p - 9) 9 59049 bTable

private theorem checkW_sound (s m wLo C C35 C70 D D35 v w : ℕ)
    (hm : m = 2 ^ s) (hC35 : C % M35 = C35) (hC70 : C % M70 = C70) (hD35 : D % M35 = D35)
    (hval : ∀ v i : ℕ, 9 ≤ v → i < min (2 * v + 1) 120 →
      (C * w + 3 ^ (v + 1) * D * w ^ 2) / 3 ^ i % 3 = 2 →
      2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w))))
    (hv : 9 ≤ v) (hlo : wLo < w) (hhi : w ≤ 1594000)
    (hok : checkW m wLo C35 C70 D35 w = true) :
    2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w))) := by
  have h1 : ¬ (w ≤ wLo) := by omega
  have h2 : ¬ (1594000 < w) := by omega
  simp only [checkW, h1, h2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
  set p := firstTwo 35 (C35 * w)
  rcases hok with ⟨hp, hvs⟩
  by_cases hvp : p ≤ v
  · have hCeq : C % 3 ^ 35 = C35 % 3 ^ 35 := by rw [M35_eq, hC35, ← hC35, Nat.mod_mod]
    have hdig := firstOrder_from_mod C C35 D v w 35 p hCeq hp (by omega)
      (firstTwo_sound 35 (C35 * w) hp)
    exact hval v p hv (by omega) hdig
  · exact checkVs_sound s m C C70 D D35 w hm (by omega) hC70 hD35 hval (p - 9) 9 59049 bTable v
      le_rfl (by omega) (by norm_num) bTable_valid hv (by omega) hvs

private def checkRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | start, len + 1 => f start && checkRange f (start + 1) len

private theorem checkRange_sound (f : ℕ → Bool) :
    ∀ (len start x : ℕ), checkRange f start len = true →
      start ≤ x → x < start + len → f x = true
  | 0, _, _, _, hlo, hhi => by omega
  | len + 1, start, x, h, hlo, hhi => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : x = start
    · subst heq; exact h.1
    · exact checkRange_sound f len (start + 1) x h.2 (by omega) (by omega)

private def checkB (m wLo INV10 C35 C70 D35 b : ℕ) : Bool :=
  let r := (INV10 * (1 + 3 * binToTer 9 b)) % 59049
  checkRange (fun q => checkW m wLo C35 C70 D35 (r + q * 59049)) 0 27

private def checkB2 (b : ℕ) : Bool := checkB 4 0 INV2_10 C2_35 C2_70 D2_35 b
private def checkB8 (b : ℕ) : Bool := checkB 256 0 INV8_10 C8_35 C8_70 D8_35 b

private theorem c2_0 : checkRange checkB2 0 16 = true := by decide +kernel
private theorem c2_1 : checkRange checkB2 16 16 = true := by decide +kernel
private theorem c2_2 : checkRange checkB2 32 16 = true := by decide +kernel
private theorem c2_3 : checkRange checkB2 48 16 = true := by decide +kernel
private theorem c2_4 : checkRange checkB2 64 16 = true := by decide +kernel
private theorem c2_5 : checkRange checkB2 80 16 = true := by decide +kernel
private theorem c2_6 : checkRange checkB2 96 16 = true := by decide +kernel
private theorem c2_7 : checkRange checkB2 112 16 = true := by decide +kernel
private theorem c2_8 : checkRange checkB2 128 16 = true := by decide +kernel
private theorem c2_9 : checkRange checkB2 144 16 = true := by decide +kernel
private theorem c2_10 : checkRange checkB2 160 16 = true := by decide +kernel
private theorem c2_11 : checkRange checkB2 176 16 = true := by decide +kernel
private theorem c2_12 : checkRange checkB2 192 16 = true := by decide +kernel
private theorem c2_13 : checkRange checkB2 208 16 = true := by decide +kernel
private theorem c2_14 : checkRange checkB2 224 16 = true := by decide +kernel
private theorem c2_15 : checkRange checkB2 240 16 = true := by decide +kernel
private theorem c2_16 : checkRange checkB2 256 16 = true := by decide +kernel
private theorem c2_17 : checkRange checkB2 272 16 = true := by decide +kernel
private theorem c2_18 : checkRange checkB2 288 16 = true := by decide +kernel
private theorem c2_19 : checkRange checkB2 304 16 = true := by decide +kernel
private theorem c2_20 : checkRange checkB2 320 16 = true := by decide +kernel
private theorem c2_21 : checkRange checkB2 336 16 = true := by decide +kernel
private theorem c2_22 : checkRange checkB2 352 16 = true := by decide +kernel
private theorem c2_23 : checkRange checkB2 368 16 = true := by decide +kernel
private theorem c2_24 : checkRange checkB2 384 16 = true := by decide +kernel
private theorem c2_25 : checkRange checkB2 400 16 = true := by decide +kernel
private theorem c2_26 : checkRange checkB2 416 16 = true := by decide +kernel
private theorem c2_27 : checkRange checkB2 432 16 = true := by decide +kernel
private theorem c2_28 : checkRange checkB2 448 16 = true := by decide +kernel
private theorem c2_29 : checkRange checkB2 464 16 = true := by decide +kernel
private theorem c2_30 : checkRange checkB2 480 16 = true := by decide +kernel
private theorem c2_31 : checkRange checkB2 496 16 = true := by decide +kernel

private theorem c8_0 : checkRange checkB8 0 16 = true := by decide +kernel
private theorem c8_1 : checkRange checkB8 16 16 = true := by decide +kernel
private theorem c8_2 : checkRange checkB8 32 16 = true := by decide +kernel
private theorem c8_3 : checkRange checkB8 48 16 = true := by decide +kernel
private theorem c8_4 : checkRange checkB8 64 16 = true := by decide +kernel
private theorem c8_5 : checkRange checkB8 80 16 = true := by decide +kernel
private theorem c8_6 : checkRange checkB8 96 16 = true := by decide +kernel
private theorem c8_7 : checkRange checkB8 112 16 = true := by decide +kernel
private theorem c8_8 : checkRange checkB8 128 16 = true := by decide +kernel
private theorem c8_9 : checkRange checkB8 144 16 = true := by decide +kernel
private theorem c8_10 : checkRange checkB8 160 16 = true := by decide +kernel
private theorem c8_11 : checkRange checkB8 176 16 = true := by decide +kernel
private theorem c8_12 : checkRange checkB8 192 16 = true := by decide +kernel
private theorem c8_13 : checkRange checkB8 208 16 = true := by decide +kernel
private theorem c8_14 : checkRange checkB8 224 16 = true := by decide +kernel
private theorem c8_15 : checkRange checkB8 240 16 = true := by decide +kernel
private theorem c8_16 : checkRange checkB8 256 16 = true := by decide +kernel
private theorem c8_17 : checkRange checkB8 272 16 = true := by decide +kernel
private theorem c8_18 : checkRange checkB8 288 16 = true := by decide +kernel
private theorem c8_19 : checkRange checkB8 304 16 = true := by decide +kernel
private theorem c8_20 : checkRange checkB8 320 16 = true := by decide +kernel
private theorem c8_21 : checkRange checkB8 336 16 = true := by decide +kernel
private theorem c8_22 : checkRange checkB8 352 16 = true := by decide +kernel
private theorem c8_23 : checkRange checkB8 368 16 = true := by decide +kernel
private theorem c8_24 : checkRange checkB8 384 16 = true := by decide +kernel
private theorem c8_25 : checkRange checkB8 400 16 = true := by decide +kernel
private theorem c8_26 : checkRange checkB8 416 16 = true := by decide +kernel
private theorem c8_27 : checkRange checkB8 432 16 = true := by decide +kernel
private theorem c8_28 : checkRange checkB8 448 16 = true := by decide +kernel
private theorem c8_29 : checkRange checkB8 464 16 = true := by decide +kernel
private theorem c8_30 : checkRange checkB8 480 16 = true := by decide +kernel
private theorem c8_31 : checkRange checkB8 496 16 = true := by decide +kernel

private theorem checkB2_all (b : ℕ) (hb : b < 512) : checkB2 b = true := by
  by_cases h0 : b < 16
  · exact checkRange_sound checkB2 16 0 b c2_0 (by omega) (by omega)
  by_cases h1 : b < 32
  · exact checkRange_sound checkB2 16 16 b c2_1 (by omega) (by omega)
  by_cases h2 : b < 48
  · exact checkRange_sound checkB2 16 32 b c2_2 (by omega) (by omega)
  by_cases h3 : b < 64
  · exact checkRange_sound checkB2 16 48 b c2_3 (by omega) (by omega)
  by_cases h4 : b < 80
  · exact checkRange_sound checkB2 16 64 b c2_4 (by omega) (by omega)
  by_cases h5 : b < 96
  · exact checkRange_sound checkB2 16 80 b c2_5 (by omega) (by omega)
  by_cases h6 : b < 112
  · exact checkRange_sound checkB2 16 96 b c2_6 (by omega) (by omega)
  by_cases h7 : b < 128
  · exact checkRange_sound checkB2 16 112 b c2_7 (by omega) (by omega)
  by_cases h8 : b < 144
  · exact checkRange_sound checkB2 16 128 b c2_8 (by omega) (by omega)
  by_cases h9 : b < 160
  · exact checkRange_sound checkB2 16 144 b c2_9 (by omega) (by omega)
  by_cases h10 : b < 176
  · exact checkRange_sound checkB2 16 160 b c2_10 (by omega) (by omega)
  by_cases h11 : b < 192
  · exact checkRange_sound checkB2 16 176 b c2_11 (by omega) (by omega)
  by_cases h12 : b < 208
  · exact checkRange_sound checkB2 16 192 b c2_12 (by omega) (by omega)
  by_cases h13 : b < 224
  · exact checkRange_sound checkB2 16 208 b c2_13 (by omega) (by omega)
  by_cases h14 : b < 240
  · exact checkRange_sound checkB2 16 224 b c2_14 (by omega) (by omega)
  by_cases h15 : b < 256
  · exact checkRange_sound checkB2 16 240 b c2_15 (by omega) (by omega)
  by_cases h16 : b < 272
  · exact checkRange_sound checkB2 16 256 b c2_16 (by omega) (by omega)
  by_cases h17 : b < 288
  · exact checkRange_sound checkB2 16 272 b c2_17 (by omega) (by omega)
  by_cases h18 : b < 304
  · exact checkRange_sound checkB2 16 288 b c2_18 (by omega) (by omega)
  by_cases h19 : b < 320
  · exact checkRange_sound checkB2 16 304 b c2_19 (by omega) (by omega)
  by_cases h20 : b < 336
  · exact checkRange_sound checkB2 16 320 b c2_20 (by omega) (by omega)
  by_cases h21 : b < 352
  · exact checkRange_sound checkB2 16 336 b c2_21 (by omega) (by omega)
  by_cases h22 : b < 368
  · exact checkRange_sound checkB2 16 352 b c2_22 (by omega) (by omega)
  by_cases h23 : b < 384
  · exact checkRange_sound checkB2 16 368 b c2_23 (by omega) (by omega)
  by_cases h24 : b < 400
  · exact checkRange_sound checkB2 16 384 b c2_24 (by omega) (by omega)
  by_cases h25 : b < 416
  · exact checkRange_sound checkB2 16 400 b c2_25 (by omega) (by omega)
  by_cases h26 : b < 432
  · exact checkRange_sound checkB2 16 416 b c2_26 (by omega) (by omega)
  by_cases h27 : b < 448
  · exact checkRange_sound checkB2 16 432 b c2_27 (by omega) (by omega)
  by_cases h28 : b < 464
  · exact checkRange_sound checkB2 16 448 b c2_28 (by omega) (by omega)
  by_cases h29 : b < 480
  · exact checkRange_sound checkB2 16 464 b c2_29 (by omega) (by omega)
  by_cases h30 : b < 496
  · exact checkRange_sound checkB2 16 480 b c2_30 (by omega) (by omega)
  exact checkRange_sound checkB2 16 496 b c2_31 (by omega) (by omega)

private theorem checkB8_all (b : ℕ) (hb : b < 512) : checkB8 b = true := by
  by_cases h0 : b < 16
  · exact checkRange_sound checkB8 16 0 b c8_0 (by omega) (by omega)
  by_cases h1 : b < 32
  · exact checkRange_sound checkB8 16 16 b c8_1 (by omega) (by omega)
  by_cases h2 : b < 48
  · exact checkRange_sound checkB8 16 32 b c8_2 (by omega) (by omega)
  by_cases h3 : b < 64
  · exact checkRange_sound checkB8 16 48 b c8_3 (by omega) (by omega)
  by_cases h4 : b < 80
  · exact checkRange_sound checkB8 16 64 b c8_4 (by omega) (by omega)
  by_cases h5 : b < 96
  · exact checkRange_sound checkB8 16 80 b c8_5 (by omega) (by omega)
  by_cases h6 : b < 112
  · exact checkRange_sound checkB8 16 96 b c8_6 (by omega) (by omega)
  by_cases h7 : b < 128
  · exact checkRange_sound checkB8 16 112 b c8_7 (by omega) (by omega)
  by_cases h8 : b < 144
  · exact checkRange_sound checkB8 16 128 b c8_8 (by omega) (by omega)
  by_cases h9 : b < 160
  · exact checkRange_sound checkB8 16 144 b c8_9 (by omega) (by omega)
  by_cases h10 : b < 176
  · exact checkRange_sound checkB8 16 160 b c8_10 (by omega) (by omega)
  by_cases h11 : b < 192
  · exact checkRange_sound checkB8 16 176 b c8_11 (by omega) (by omega)
  by_cases h12 : b < 208
  · exact checkRange_sound checkB8 16 192 b c8_12 (by omega) (by omega)
  by_cases h13 : b < 224
  · exact checkRange_sound checkB8 16 208 b c8_13 (by omega) (by omega)
  by_cases h14 : b < 240
  · exact checkRange_sound checkB8 16 224 b c8_14 (by omega) (by omega)
  by_cases h15 : b < 256
  · exact checkRange_sound checkB8 16 240 b c8_15 (by omega) (by omega)
  by_cases h16 : b < 272
  · exact checkRange_sound checkB8 16 256 b c8_16 (by omega) (by omega)
  by_cases h17 : b < 288
  · exact checkRange_sound checkB8 16 272 b c8_17 (by omega) (by omega)
  by_cases h18 : b < 304
  · exact checkRange_sound checkB8 16 288 b c8_18 (by omega) (by omega)
  by_cases h19 : b < 320
  · exact checkRange_sound checkB8 16 304 b c8_19 (by omega) (by omega)
  by_cases h20 : b < 336
  · exact checkRange_sound checkB8 16 320 b c8_20 (by omega) (by omega)
  by_cases h21 : b < 352
  · exact checkRange_sound checkB8 16 336 b c8_21 (by omega) (by omega)
  by_cases h22 : b < 368
  · exact checkRange_sound checkB8 16 352 b c8_22 (by omega) (by omega)
  by_cases h23 : b < 384
  · exact checkRange_sound checkB8 16 368 b c8_23 (by omega) (by omega)
  by_cases h24 : b < 400
  · exact checkRange_sound checkB8 16 384 b c8_24 (by omega) (by omega)
  by_cases h25 : b < 416
  · exact checkRange_sound checkB8 16 400 b c8_25 (by omega) (by omega)
  by_cases h26 : b < 432
  · exact checkRange_sound checkB8 16 416 b c8_26 (by omega) (by omega)
  by_cases h27 : b < 448
  · exact checkRange_sound checkB8 16 432 b c8_27 (by omega) (by omega)
  by_cases h28 : b < 464
  · exact checkRange_sound checkB8 16 448 b c8_28 (by omega) (by omega)
  by_cases h29 : b < 480
  · exact checkRange_sound checkB8 16 464 b c8_29 (by omega) (by omega)
  by_cases h30 : b < 496
  · exact checkRange_sound checkB8 16 480 b c8_30 (by omega) (by omega)
  exact checkRange_sound checkB8 16 496 b c8_31 (by omega) (by omega)

private theorem solve_family (s m wLo C C10 INV10 C35 C70 D D35 : ℕ)
    (hm : m = 2 ^ s) (hC10 : C % 59049 = C10) (hInv : (INV10 * C10) % 59049 = 1)
    (hC10_3 : C10 % 3 = 1)
    (hC35 : C % M35 = C35) (hC70 : C % M70 = C70) (hD35 : D % M35 = D35)
    (hval : ∀ v w i : ℕ, 9 ≤ v → i < min (2 * v + 1) 120 →
      (C * w + 3 ^ (v + 1) * D * w ^ 2) / 3 ^ i % 3 = 2 →
      2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w))))
    (hall : ∀ b < 512, checkB m wLo INV10 C35 C70 D35 b = true)
    (v w : ℕ) (hv : 9 ≤ v) (hlo : wLo < w) (hhi : w ≤ 1594000) (hw3 : w % 3 ≠ 0) :
    2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w))) := by
  let y := (C10 * w) % 59049
  cases hht : hasTwo 10 y with
  | true =>
    obtain ⟨i, hi, hdig⟩ := hasTwoSound 10 y hht
    have hy : y = (C10 * w) % 3 ^ 10 := by dsimp only [y]; rw [show (3 : ℕ) ^ 10 = 59049 by norm_num]
    rw [hy, ← digitModPow (C10 * w) 10 i hi] at hdig
    have hCeq : C % 3 ^ 10 = C10 % 3 ^ 10 := by
      rw [show (3 : ℕ) ^ 10 = 59049 by norm_num, hC10, ← hC10, Nat.mod_mod]
    exact hval v w i hv (by omega) (firstOrder_from_mod C C10 D v w 10 i hCeq hi (by omega) hdig)
  | false =>
    rw [hasTwo, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hht
    have hy3 : y % 3 = 1 := by
      have hm3 : y % 3 = (C10 * w) % 3 := by
        dsimp only [y]
        exact Nat.mod_mod_of_dvd (C10 * w) ⟨19683, by norm_num⟩
      have hmul : (C10 * w) % 3 = (1 * (w % 3)) % 3 := by
        rw [Nat.mul_mod, hC10_3]
      omega
    have hy_lt : y < 3 ^ 10 := by
      dsimp only [y]
      exact Nat.mod_lt _ (by decide)
    have hyd_lt : y / 3 < 3 ^ 9 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ] using hy_lt
    obtain ⟨hb_lt, hbrec⟩ := binToTer_terToBin 9 (y / 3) hyd_lt hht.2
    let b := terToBin 9 (y / 3)
    have hb512 : b < 512 := by simpa using hb_lt
    have hy_eq : 1 + 3 * binToTer 9 b = y := by
      dsimp only [b]
      rw [hbrec]
      omega
    have hr_eq : (INV10 * (1 + 3 * binToTer 9 b)) % 59049 = w % 59049 := by
      rw [hy_eq]
      dsimp only [y]
      change INV10 * ((C10 * w) % 59049) ≡ w [MOD 59049]
      have h1 : INV10 * ((C10 * w) % 59049) ≡ INV10 * (C10 * w) [MOD 59049] :=
        (Nat.ModEq.refl INV10).mul (Nat.mod_modEq _ _)
      have h2 : INV10 * C10 ≡ 1 [MOD 59049] := by
        change (INV10 * C10) % 59049 = 1 % 59049
        rw [hInv]
      have h3 : (INV10 * C10) * w ≡ 1 * w [MOD 59049] := h2.mul (Nat.ModEq.refl w)
      rw [← mul_assoc] at h1
      simpa only [one_mul] using h1.trans h3
    have hcb := hall b hb512
    dsimp only [checkB] at hcb
    rw [hr_eq] at hcb
    have hq_lt : w / 59049 < 27 := by omega
    have hw_ok := checkRange_sound (fun q => checkW m wLo C35 C70 D35 (w % 59049 + q * 59049))
      27 0 (w / 59049) hcb (Nat.zero_le _) (by omega)
    have hw_eq : w % 59049 + (w / 59049) * 59049 = w := by omega
    rw [hw_eq] at hw_ok
    exact checkW_sound s m wLo C C35 C70 D D35 v w hm hC35 hC70 hD35 (fun v' i' hv' => hval v' w i' hv') hv hlo hhi hw_ok

theorem main :
    OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1.H2 := by
  constructor
  · intro v w hv hlo hhi hw3
    exact solve_family 2 4 0 C2_120 C2_10 INV2_10 C2_35 C2_70 D2_120 D2_35
      (by norm_num) c2_mod10 inv2_mul (by unfold C2_10; decide) c2_mod35 c2_mod70 d2_mod35
      (fun v' w' i' hv' hi' hd' => valDigit2_2nd_le120 v' w' i' (by omega) hi' hd')
      checkB2_all v w hv (by omega) hhi hw3
  · intro v w hv hlo hhi hw3
    exact solve_family 8 256 0 C8_120 C8_10 INV8_10 C8_35 C8_70 D8_120 D8_35
      (by norm_num) c8_mod10 inv8_mul (by unfold C8_10; decide) c8_mod35 c8_mod70 d8_mod35
      (fun v' w' i' hv' hi' hd' => valDigit8_2nd_le120 v' w' i' (by omega) hi' hd')
      checkB8_all v w hv (by omega) hhi hw3

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H2

theorem OMA.solution :
    OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1.H2 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H2.main
