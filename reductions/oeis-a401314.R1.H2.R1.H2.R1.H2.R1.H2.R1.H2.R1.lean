import OMAReductions.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1750 (cases in [1601, 1750]). -/

namespace OMA.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_1601 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1601) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3202 = 862) (by decide : step^[15] 862 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_1602 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1602) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3204 = 35) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1603 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1603) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3206 = 143) (by decide : step^[15] 143 = 154)) (by decide : step^[14] 154 = 2))⟩
private theorem exists_1604 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1604) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3208 = 143) (by decide : step^[15] 143 = 154)) (by decide : step^[14] 154 = 2))⟩
private theorem exists_1605 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1605) = 2 :=
  ⟨11, by decide⟩
private theorem exists_1606 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1606) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3212 = 286) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1607 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1607) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3214 = 1718) (by decide : step^[15] 1718 = 459)) (by decide : step^[15] 459 = 250)) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1608 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1608) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3216 = 143) (by decide : step^[15] 143 = 154)) (by decide : step^[14] 154 = 2))⟩
private theorem exists_1609 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1609) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3218 = 3442) (by decide : step^[15] 3442 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1610 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1610) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3220 = 286) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1611 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1611) = 2 :=
  ⟨11, by decide⟩
private theorem exists_1612 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1612) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3224 = 1726) (by decide : step^[15] 1726 = 154)) (by decide : step^[14] 154 = 2))⟩
private theorem exists_1613 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1613) = 2 :=
  ⟨12, by decide⟩
private theorem exists_1614 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1614) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3228 = 1724) (by decide : step^[15] 1724 = 1842)) (by decide : step^[15] 1842 = 41)) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1615 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1615) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3230 = 575) (by decide : step^[15] 575 = 14762)) (by decide : step^[15] 14762 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1616 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1616) = 2 :=
  ⟨11, by decide⟩
private theorem exists_1617 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1617) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3234 = 866) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1618 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1618) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3236 = 864) (by decide : step^[15] 864 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1619 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1619) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3238 = 288) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1620 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1620) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3240 = 3462) (by decide : step^[15] 3462 = 3706)) (by decide : step^[15] 3706 = 330)) (by decide : step^[15] 330 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1621 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1621) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3242 = 6) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1622 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1622) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3244 = 434) (by decide : step^[15] 434 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1623 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1623) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3246 = 72) (by decide : step^[15] 72 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1624 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1624) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3248 = 867) (by decide : step^[15] 867 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1625 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1625) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3250 = 72) (by decide : step^[15] 72 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1626 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1626) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3252 = 72) (by decide : step^[15] 72 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1627 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1627) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3254 = 3478) (by decide : step^[15] 3478 = 1862)) (by decide : step^[15] 1862 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1628 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1628) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3256 = 18) (by decide : step^[12] 18 = 2))⟩
private theorem exists_1629 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1629) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3258 = 74) (by decide : step^[13] 74 = 2))⟩
private theorem exists_1630 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1630) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3260 = 83590) (by decide : step^[15] 83590 = 44638)) (by decide : step^[15] 44638 = 11918)) (by decide : step^[15] 11918 = 12730)) (by decide : step^[15] 12730 = 2267)) (by decide : step^[15] 2267 = 4846)) (by decide : step^[15] 4846 = 863)) (by decide : step^[15] 863 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1631 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1631) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3262 = 290) (by decide : step^[15] 290 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1632 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1632) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3264 = 872) (by decide : step^[15] 872 = 467)) (by decide : step^[15] 467 = 250)) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1633 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1633) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3266 = 36) (by decide : step^[15] 36 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1634 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1634) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3268 = 3491) (by decide : step^[15] 3491 = 1864)) (by decide : step^[15] 1864 = 998)) (by decide : step^[15] 998 = 89)) (by decide : step^[15] 89 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1635 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1635) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3270 = 74) (by decide : step^[13] 74 = 2))⟩
private theorem exists_1636 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1636) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3272 = 36) (by decide : step^[15] 36 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1637 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1637) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3274 = 74) (by decide : step^[13] 74 = 2))⟩
private theorem exists_1638 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1638) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3276 = 146) (by decide : step^[15] 146 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1639 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1639) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3278 = 7006) (by decide : step^[15] 7006 = 7486)) (by decide : step^[15] 7486 = 15992)) (by decide : step^[15] 15992 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1640 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1640) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3280 = 5258) (by decide : step^[15] 5258 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1641 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1641) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3282 = 7018) (by decide : step^[15] 7018 = 314)) (by decide : step^[15] 314 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1642 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1642) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3284 = 7016) (by decide : step^[15] 7016 = 1874)) (by decide : step^[15] 1874 = 2004)) (by decide : step^[15] 2004 = 51394)) (by decide : step^[15] 51394 = 1143)) (by decide : step^[15] 1143 = 58642)) (by decide : step^[15] 58642 = 62626)) (by decide : step^[15] 62626 = 66886)) (by decide : step^[15] 66886 = 11906)) (by decide : step^[15] 11906 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1643 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1643) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3286 = 878) (by decide : step^[15] 878 = 78)) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1644 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1644) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3288 = 1762) (by decide : step^[15] 1762 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1645 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1645) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3290 = 293) (by decide : step^[15] 293 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1646 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1646) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3292 = 1762) (by decide : step^[15] 1762 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1647 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1647) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3294 = 146) (by decide : step^[15] 146 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1648 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1648) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3296 = 1761) (by decide : step^[15] 1761 = 3766)) (by decide : step^[15] 3766 = 2012)) (by decide : step^[15] 2012 = 1078)) (by decide : step^[15] 1078 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1649 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1649) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3298 = 6) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1650 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1650) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3300 = 1763) (by decide : step^[15] 1763 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1651 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1651) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3302 = 73) (by decide : step^[15] 73 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1652 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1652) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3304 = 73) (by decide : step^[15] 73 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1653 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1653) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3306 = 296) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1654 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1654) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3308 = 74) (by decide : step^[13] 74 = 2))⟩
private theorem exists_1655 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1655) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3310 = 24) (by decide : step^[14] 24 = 2))⟩
private theorem exists_1656 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1656) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3312 = 1769) (by decide : step^[15] 1769 = 945)) (by decide : step^[15] 945 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1657 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1657) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3314 = 147) (by decide : step^[15] 147 = 158)) (by decide : step^[15] 158 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1658 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1658) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3316 = 3542) (by decide : step^[15] 3542 = 1894)) (by decide : step^[15] 1894 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1659 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1659) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3318 = 74) (by decide : step^[13] 74 = 2))⟩
private theorem exists_1660 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1660) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3320 = 296) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1661 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1661) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3322 = 3554) (by decide : step^[15] 3554 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1662 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1662) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3324 = 21310) (by decide : step^[15] 21310 = 22758)) (by decide : step^[15] 22758 = 506)) (by decide : step^[15] 506 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1663 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1663) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3326 = 7107) (by decide : step^[15] 7107 = 7594)) (by decide : step^[15] 7594 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1664 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1664) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3328 = 444) (by decide : step^[15] 444 = 5710)) (by decide : step^[15] 5710 = 12202)) (by decide : step^[15] 12202 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1665 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1665) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3330 = 1781) (by decide : step^[15] 1781 = 45682)) (by decide : step^[15] 45682 = 24394)) (by decide : step^[15] 24394 = 26062)) (by decide : step^[15] 26062 = 27833)) (by decide : step^[15] 27833 = 29726)) (by decide : step^[15] 29726 = 5291)) (by decide : step^[15] 5291 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1666 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1666) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3332 = 3562) (by decide : step^[15] 3562 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1667 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1667) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3334 = 6) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1668 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1668) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3336 = 6) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1669 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1669) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3338 = 898) (by decide : step^[15] 898 = 970)) (by decide : step^[15] 970 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1670 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1670) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3340 = 1786) (by decide : step^[15] 1786 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1671 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1671) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3342 = 74) (by decide : step^[13] 74 = 2))⟩
private theorem exists_1672 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1672) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3344 = 74) (by decide : step^[13] 74 = 2))⟩
private theorem exists_1673 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1673) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3346 = 1788) (by decide : step^[15] 1788 = 478)) (by decide : step^[15] 478 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1674 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1674) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3348 = 3576) (by decide : step^[15] 3576 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1675 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1675) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3350 = 149) (by decide : step^[15] 149 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1676 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1676) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3352 = 74) (by decide : step^[13] 74 = 2))⟩
private theorem exists_1677 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1677) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3354 = 12) (by decide : step^[14] 12 = 2))⟩
private theorem exists_1678 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1678) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3356 = 896) (by decide : step^[15] 896 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1679 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1679) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3358 = 3590) (by decide : step^[15] 3590 = 962)) (by decide : step^[15] 962 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1680 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1680) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3360 = 9) (by decide : step^[12] 9 = 2))⟩
private theorem exists_1681 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1681) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3362 = 38) (by decide : step^[13] 38 = 2))⟩
private theorem exists_1682 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1682) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3364 = 299) (by decide : step^[15] 299 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1683 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1683) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3366 = 12) (by decide : step^[14] 12 = 2))⟩
private theorem exists_1684 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1684) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3368 = 3599) (by decide : step^[15] 3599 = 92266)) (by decide : step^[15] 92266 = 85)) (by decide : step^[15] 85 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1685 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1685) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3370 = 12) (by decide : step^[14] 12 = 2))⟩
private theorem exists_1686 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1686) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3372 = 1802) (by decide : step^[15] 1802 = 1942)) (by decide : step^[15] 1942 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1687 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1687) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3374 = 12) (by decide : step^[14] 12 = 2))⟩
private theorem exists_1688 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1688) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3376 = 902) (by decide : step^[15] 902 = 1942)) (by decide : step^[15] 1942 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1689 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1689) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3378 = 150) (by decide : step^[7] 150 = 2))⟩
private theorem exists_1690 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1690) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3380 = 7222) (by decide : step^[15] 7222 = 15430)) (by decide : step^[15] 15430 = 114)) (by decide : step^[15] 114 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1691 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1691) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3382 = 3614) (by decide : step^[15] 3614 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1692 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1692) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3384 = 12) (by decide : step^[14] 12 = 2))⟩
private theorem exists_1693 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1693) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3386 = 75) (by decide : step^[7] 75 = 2))⟩
private theorem exists_1694 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1694) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3388 = 1810) (by decide : step^[15] 1810 = 968)) (by decide : step^[15] 968 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1695 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1695) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3390 = 7244) (by decide : step^[15] 7244 = 3869)) (by decide : step^[15] 3869 = 1034)) (by decide : step^[15] 1034 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1696 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1696) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3392 = 10874) (by decide : step^[15] 10874 = 968)) (by decide : step^[15] 968 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1697 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1697) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3394 = 75) (by decide : step^[7] 75 = 2))⟩
private theorem exists_1698 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1698) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3396 = 1814) (by decide : step^[15] 1814 = 3886)) (by decide : step^[15] 3886 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1699 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1699) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3398 = 303) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1700 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1700) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3400 = 1817) (by decide : step^[15] 1817 = 7774)) (by decide : step^[15] 7774 = 346)) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1701 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1701) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3402 = 303) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1702 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1702) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3404 = 909) (by decide : step^[15] 909 = 46654)) (by decide : step^[15] 46654 = 99646)) (by decide : step^[15] 99646 = 212822)) (by decide : step^[15] 212822 = 56818)) (by decide : step^[15] 56818 = 2528)) (by decide : step^[15] 2528 = 338)) (by decide : step^[15] 338 = 728)) (by decide : step^[15] 728 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1703 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1703) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3406 = 151) (by decide : step^[15] 151 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1704 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1704) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3408 = 21850) (by decide : step^[15] 21850 = 121)) (by decide : step^[15] 121 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1705 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1705) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3410 = 7289) (by decide : step^[15] 7289 = 7786)) (by decide : step^[15] 7786 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1706 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1706) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3412 = 174958) (by decide : step^[15] 174958 = 31139)) (by decide : step^[15] 31139 = 399046)) (by decide : step^[15] 399046 = 61)) (by decide : step^[15] 61 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1707 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1707) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3414 = 456) (by decide : step^[15] 456 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1708 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1708) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3416 = 458) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1709 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1709) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3418 = 1834) (by decide : step^[15] 1834 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1710 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1710) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3420 = 152) (by decide : step^[15] 152 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1711 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1711) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3422 = 3658) (by decide : step^[15] 3658 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1712 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1712) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3424 = 1834) (by decide : step^[15] 1834 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1713 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1713) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3426 = 1) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1714 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1714) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3428 = 305) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1715 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1715) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3430 = 6) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1716 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1716) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3432 = 3670) (by decide : step^[15] 3670 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1717 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1717) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3434 = 77) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1718 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1718) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3436 = 6) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1719 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1719) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3438 = 1838) (by decide : step^[15] 1838 = 41)) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1720 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1720) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3440 = 1837) (by decide : step^[15] 1837 = 981)) (by decide : step^[15] 981 = 6298)) (by decide : step^[15] 6298 = 562)) (by decide : step^[15] 562 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_1721 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1721) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3442 = 922) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1722 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1722) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3444 = 1839) (by decide : step^[15] 1839 = 1966)) (by decide : step^[15] 1966 = 4210)) (by decide : step^[15] 4210 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1723 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1723) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3446 = 153) (by decide : step^[15] 153 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1724 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1724) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3448 = 77) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1725 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1725) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3450 = 154) (by decide : step^[14] 154 = 2))⟩
private theorem exists_1726 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1726) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3452 = 1844) (by decide : step^[15] 1844 = 3941)) (by decide : step^[15] 3941 = 4211)) (by decide : step^[15] 4211 = 4498)) (by decide : step^[15] 4498 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1727 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1727) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3454 = 3690) (by decide : step^[15] 3690 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1728 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1728) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3456 = 38) (by decide : step^[13] 38 = 2))⟩
private theorem exists_1729 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1729) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3458 = 77) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1730 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1730) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3460 = 11090) (by decide : step^[15] 11090 = 11846)) (by decide : step^[15] 11846 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1731 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1731) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3462 = 3706) (by decide : step^[15] 3706 = 330)) (by decide : step^[15] 330 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1732 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1732) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3464 = 3706) (by decide : step^[15] 3706 = 330)) (by decide : step^[15] 330 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1733 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1733) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3466 = 6) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1734 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1734) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3468 = 3705) (by decide : step^[15] 3705 = 7918)) (by decide : step^[15] 7918 = 706)) (by decide : step^[15] 706 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1735 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1735) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3470 = 77) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1736 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1736) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3472 = 38) (by decide : step^[13] 38 = 2))⟩
private theorem exists_1737 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1737) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3474 = 310) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1738 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1738) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3476 = 3713) (by decide : step^[15] 3713 = 3968)) (by decide : step^[15] 3968 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1739 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1739) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3478 = 1862) (by decide : step^[15] 1862 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1740 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1740) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3480 = 1862) (by decide : step^[15] 1862 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_1741 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1741) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3482 = 26) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1742 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1742) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3484 = 930) (by decide : step^[15] 930 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1743 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1743) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3486 = 14902) (by decide : step^[15] 14902 = 31832)) (by decide : step^[15] 31832 = 4250)) (by decide : step^[15] 4250 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1744 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1744) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3488 = 6) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1745 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1745) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3490 = 1870) (by decide : step^[15] 1870 = 41)) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1746 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1746) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3492 = 155) (by decide : step^[15] 155 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1747 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1747) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3494 = 311) (by decide : step^[15] 311 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1748 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1748) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3496 = 155) (by decide : step^[15] 155 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1749 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1749) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3498 = 322) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1750 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1750) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3500 = 1) (by decide : step^[2] 1 = 2))⟩

private theorem block_1601_1625 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1625) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1601
  · exact exists_1602
  · exact exists_1603
  · exact exists_1604
  · exact exists_1605
  · exact exists_1606
  · exact exists_1607
  · exact exists_1608
  · exact exists_1609
  · exact exists_1610
  · exact exists_1611
  · exact exists_1612
  · exact exists_1613
  · exact exists_1614
  · exact exists_1615
  · exact exists_1616
  · exact exists_1617
  · exact exists_1618
  · exact exists_1619
  · exact exists_1620
  · exact exists_1621
  · exact exists_1622
  · exact exists_1623
  · exact exists_1624
  · exact exists_1625
private theorem block_1626_1650 (n : ℕ) (hlo : 1626 ≤ n) (hhi : n ≤ 1650) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1626
  · exact exists_1627
  · exact exists_1628
  · exact exists_1629
  · exact exists_1630
  · exact exists_1631
  · exact exists_1632
  · exact exists_1633
  · exact exists_1634
  · exact exists_1635
  · exact exists_1636
  · exact exists_1637
  · exact exists_1638
  · exact exists_1639
  · exact exists_1640
  · exact exists_1641
  · exact exists_1642
  · exact exists_1643
  · exact exists_1644
  · exact exists_1645
  · exact exists_1646
  · exact exists_1647
  · exact exists_1648
  · exact exists_1649
  · exact exists_1650
private theorem block_1651_1675 (n : ℕ) (hlo : 1651 ≤ n) (hhi : n ≤ 1675) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1651
  · exact exists_1652
  · exact exists_1653
  · exact exists_1654
  · exact exists_1655
  · exact exists_1656
  · exact exists_1657
  · exact exists_1658
  · exact exists_1659
  · exact exists_1660
  · exact exists_1661
  · exact exists_1662
  · exact exists_1663
  · exact exists_1664
  · exact exists_1665
  · exact exists_1666
  · exact exists_1667
  · exact exists_1668
  · exact exists_1669
  · exact exists_1670
  · exact exists_1671
  · exact exists_1672
  · exact exists_1673
  · exact exists_1674
  · exact exists_1675
private theorem block_1676_1700 (n : ℕ) (hlo : 1676 ≤ n) (hhi : n ≤ 1700) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1676
  · exact exists_1677
  · exact exists_1678
  · exact exists_1679
  · exact exists_1680
  · exact exists_1681
  · exact exists_1682
  · exact exists_1683
  · exact exists_1684
  · exact exists_1685
  · exact exists_1686
  · exact exists_1687
  · exact exists_1688
  · exact exists_1689
  · exact exists_1690
  · exact exists_1691
  · exact exists_1692
  · exact exists_1693
  · exact exists_1694
  · exact exists_1695
  · exact exists_1696
  · exact exists_1697
  · exact exists_1698
  · exact exists_1699
  · exact exists_1700
private theorem block_1701_1725 (n : ℕ) (hlo : 1701 ≤ n) (hhi : n ≤ 1725) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1701
  · exact exists_1702
  · exact exists_1703
  · exact exists_1704
  · exact exists_1705
  · exact exists_1706
  · exact exists_1707
  · exact exists_1708
  · exact exists_1709
  · exact exists_1710
  · exact exists_1711
  · exact exists_1712
  · exact exists_1713
  · exact exists_1714
  · exact exists_1715
  · exact exists_1716
  · exact exists_1717
  · exact exists_1718
  · exact exists_1719
  · exact exists_1720
  · exact exists_1721
  · exact exists_1722
  · exact exists_1723
  · exact exists_1724
  · exact exists_1725
private theorem block_1726_1750 (n : ℕ) (hlo : 1726 ≤ n) (hhi : n ≤ 1750) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1726
  · exact exists_1727
  · exact exists_1728
  · exact exists_1729
  · exact exists_1730
  · exact exists_1731
  · exact exists_1732
  · exact exists_1733
  · exact exists_1734
  · exact exists_1735
  · exact exists_1736
  · exact exists_1737
  · exact exists_1738
  · exact exists_1739
  · exact exists_1740
  · exact exists_1741
  · exact exists_1742
  · exact exists_1743
  · exact exists_1744
  · exact exists_1745
  · exact exists_1746
  · exact exists_1747
  · exact exists_1748
  · exact exists_1749
  · exact exists_1750

private theorem of_range (n : ℕ) (hlo : 1601 ≤ n) (hN : n ≤ 1750) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  rcases Nat.lt_or_ge n 1626 with h1626 | h1626
  · exact block_1601_1625 n hlo (Nat.lt_succ_iff.mp h1626)
  rcases Nat.lt_or_ge n 1651 with h1651 | h1651
  · exact block_1626_1650 n h1626 (Nat.lt_succ_iff.mp h1651)
  rcases Nat.lt_or_ge n 1676 with h1676 | h1676
  · exact block_1651_1675 n h1651 (Nat.lt_succ_iff.mp h1676)
  rcases Nat.lt_or_ge n 1701 with h1701 | h1701
  · exact block_1676_1700 n h1676 (Nat.lt_succ_iff.mp h1701)
  rcases Nat.lt_or_ge n 1726 with h1726 | h1726
  · exact block_1701_1725 n h1701 (Nat.lt_succ_iff.mp h1726)
  exact block_1726_1750 n h1726 hN

def H1 : Prop := ∀ n : ℕ, 1600 < n → n ≤ 1750 → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2

def H2 : Prop := ∀ n : ℕ, 1750 < n → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1601 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1750
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a401314_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
