import OMAReductions.R_oeis_a198245_R1_H2_R1

-- Step oeis-a198245.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a198245.R1.H2.R1
-- Credit: @mattdax
-- The witness is the third term of OEIS A198245, https://oeis.org/A198245.

namespace QuarterSum

/-- Take `k` steps, starting at index `i + 1`, from a denominator and numerator modulo 2946901. -/
private def run : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, p, s => (p, s)
  | k + 1, i, p, s =>
      let j := i + 1
      run k j (p * j * j % 2946901) ((s * j * j + p) % 2946901)

private lemma prime : Nat.Prime 2946901 := by norm_num

private lemma coprime {j : ℕ} (hj : 0 < j) (hlt : j < 2946901) : j.Coprime 2946901 :=
  (Nat.coprime_of_lt_prime hj.ne' hlt prime).symm

private def total (i : ℕ) : ZMod 2946901 :=
  ∑ j ∈ Finset.Icc 1 i, ((j : ZMod 2946901)⁻¹) ^ 2

/-- The accumulated numerator is the denominator times the sum through `i`. -/
private def Valid (i p s : ℕ) : Prop := (p : ZMod 2946901) * total i = s

private lemma Valid.step {i p s : ℕ} (h : Valid i p s) (hlt : i + 1 < 2946901) :
    Valid (i + 1) (p * (i + 1) * (i + 1) % 2946901)
      ((s * (i + 1) * (i + 1) + p) % 2946901) := by
  let j : ZMod 2946901 := (i + 1 : ℕ)
  have hj : j * j⁻¹ = 1 := ZMod.coe_mul_inv_eq_one _ (coprime (Nat.succ_pos i) hlt)
  have hadd : total (i + 1) = total i + (j⁻¹) ^ 2 :=
    Finset.sum_Icc_succ_top (Nat.succ_pos i) (fun a ↦ ((a : ZMod 2946901)⁻¹) ^ 2)
  unfold Valid at h ⊢
  rw [hadd, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  calc
    _ = p * total i * j * j + p * (j * j⁻¹) ^ 2 := by dsimp [j]; ring
    _ = _ := by rw [h, hj, one_pow, mul_one]

private lemma Valid.advance {i p s p' s' : ℕ} (h : Valid i p s) (k : ℕ)
    (hr : run k i p s = (p', s')) (hlt : i + k < 2946901) : Valid (i + k) p' s' := by
  induction k generalizing i p s with
  | zero =>
    simp only [run, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact h
  | succ k ih =>
    rw [run] at hr
    rw [show i + (k + 1) = i + 1 + k by omega]
    exact ih (h.step (by omega)) hr (by omega)

/- The kernel checks 89 blocks of 8192 steps and a final block of 7637. -/
private lemma block01 : Valid 40960 770964 610274 := by
  have h : Valid 0 1 0 := by simp [Valid, total]
  have h : Valid 8192 721525 2289863 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 16384 1749003 1526116 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 24576 1417285 1203245 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 32768 2913000 30947 := h.advance 8192 (by decide +kernel) (by decide)
  exact h.advance 8192 (by decide +kernel) (by decide)

private lemma block02 : Valid 81920 1892930 2870392 := by
  have h : Valid 49152 1965668 2485502 := block01.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 57344 1339606 2810724 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 65536 100688 1691493 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 73728 2515897 2502561 := h.advance 8192 (by decide +kernel) (by decide)
  exact h.advance 8192 (by decide +kernel) (by decide)

private lemma block03 : Valid 122880 1558483 730679 := by
  have h : Valid 90112 405290 2140488 := block02.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 98304 400644 1290700 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 106496 618165 2235912 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 114688 2357123 1160907 := h.advance 8192 (by decide +kernel) (by decide)
  exact h.advance 8192 (by decide +kernel) (by decide)

private lemma block04 : Valid 163840 1455365 707997 := by
  have h : Valid 131072 2810170 2202828 := block03.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 139264 2715626 2250467 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 147456 2679122 2061344 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 155648 1058020 114278 := h.advance 8192 (by decide +kernel) (by decide)
  exact h.advance 8192 (by decide +kernel) (by decide)

private lemma block05 : Valid 204800 2577402 2273803 := by
  have h : Valid 172032 1580510 699291 := block04.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 180224 1347932 1918697 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 188416 810703 1155397 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 196608 1287271 1731444 := h.advance 8192 (by decide +kernel) (by decide)
  exact h.advance 8192 (by decide +kernel) (by decide)

private lemma block06 : Valid 245760 813459 584506 := by
  have h : Valid 212992 618736 1464752 := block05.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 221184 1341624 2836155 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 229376 1417202 2576959 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 237568 182855 1052401 := h.advance 8192 (by decide +kernel) (by decide)
  exact h.advance 8192 (by decide +kernel) (by decide)

private lemma block07 : Valid 286720 977359 85114 := by
  have h : Valid 253952 2317979 2176772 := block06.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 262144 973155 2847705 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 270336 2219371 2494855 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 278528 1304904 402040 := h.advance 8192 (by decide +kernel) (by decide)
  exact h.advance 8192 (by decide +kernel) (by decide)

private lemma block08 : Valid 327680 2767438 1014826 := by
  have h : Valid 294912 591945 343396 := block07.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 303104 2366531 1228718 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 311296 27572 2314782 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 319488 2590980 2626965 := h.advance 8192 (by decide +kernel) (by decide)
  exact h.advance 8192 (by decide +kernel) (by decide)

private lemma block09 : Valid 368640 2065888 495192 := by
  have h : Valid 335872 1340618 2328349 := block08.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 344064 2907203 640252 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 352256 2819174 2066378 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 360448 692285 2253847 := h.advance 8192 (by decide +kernel) (by decide)
  exact h.advance 8192 (by decide +kernel) (by decide)

private lemma block10 : Valid 409600 1107846 1361623 := by
  have h : Valid 376832 2939206 100483 := block09.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 385024 2376648 2848810 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 393216 470093 781130 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 401408 1804718 2473846 := h.advance 8192 (by decide +kernel) (by decide)
  exact h.advance 8192 (by decide +kernel) (by decide)

private lemma block11 : Valid 450560 746607 2812438 := by
  have h : Valid 417792 1228067 2694325 := block10.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 425984 591043 982270 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 434176 1932951 2003275 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 442368 2711207 1754610 := h.advance 8192 (by decide +kernel) (by decide)
  exact h.advance 8192 (by decide +kernel) (by decide)

private lemma block12 : Valid 491520 2467677 2820917 := by
  have h : Valid 458752 1272584 1894815 := block11.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 466944 1857262 414795 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 475136 277422 77309 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 483328 1426839 38223 := h.advance 8192 (by decide +kernel) (by decide)
  exact h.advance 8192 (by decide +kernel) (by decide)

private lemma block13 : Valid 532480 2495514 1655437 := by
  have h : Valid 499712 2096294 2616310 := block12.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 507904 1333480 1564512 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 516096 632758 488663 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 524288 2021525 2295890 := h.advance 8192 (by decide +kernel) (by decide)
  exact h.advance 8192 (by decide +kernel) (by decide)

private lemma block14 : Valid 573440 1940813 379281 := by
  have h : Valid 540672 2123875 1925710 := block13.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 548864 997635 708664 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 557056 251081 1102544 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 565248 1306835 610113 := h.advance 8192 (by decide +kernel) (by decide)
  exact h.advance 8192 (by decide +kernel) (by decide)

private lemma block15 : Valid 614400 268725 544960 := by
  have h : Valid 581632 1107642 1257468 := block14.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 589824 175855 1355787 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 598016 428874 864844 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 606208 1836529 2819087 := h.advance 8192 (by decide +kernel) (by decide)
  exact h.advance 8192 (by decide +kernel) (by decide)

private lemma block16 : Valid 655360 732427 1797401 := by
  have h : Valid 622592 1099403 2022336 := block15.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 630784 1522831 486080 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 638976 2303899 233855 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 647168 2647435 1311587 := h.advance 8192 (by decide +kernel) (by decide)
  exact h.advance 8192 (by decide +kernel) (by decide)

private lemma block17 : Valid 696320 2286698 1059228 := by
  have h : Valid 663552 252748 1847500 := block16.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 671744 2335461 1307681 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 679936 635051 497983 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 688128 1142963 790712 := h.advance 8192 (by decide +kernel) (by decide)
  exact h.advance 8192 (by decide +kernel) (by decide)

private lemma checked : Valid 736725 983162 0 := by
  have h : Valid 704512 705782 333920 := block17.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 712704 2342840 1016876 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 720896 2641875 1804112 := h.advance 8192 (by decide +kernel) (by decide)
  have h : Valid 729088 328346 591615 := h.advance 8192 (by decide +kernel) (by decide)
  exact h.advance 7637 (by decide +kernel) (by decide)

private lemma vanishes : total 736725 = 0 := by
  have hu := (ZMod.isUnit_iff_coprime 983162 2946901).mpr (by decide)
  apply hu.mul_right_eq_zero.mp
  rw [← Nat.cast_zero]
  exact checked

end QuarterSum

theorem OMA.solution : OMA.R_oeis_a198245_R1_H2_R1.H1 := by
  intro B hB
  refine ⟨2946901, by decide, ⟨1473450, by decide⟩,
    QuarterSum.prime.coprime_factorial_of_lt (by omega), ?_⟩
  have hall : ∀ j ∈ Finset.Icc 1 (2946901 / 4), j.Coprime 2946901 := by
    intro j hj
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hj
    exact QuarterSum.coprime hlo (by omega)
  rw [Finset.filter_eq_self.mpr hall]
  exact QuarterSum.vanishes
