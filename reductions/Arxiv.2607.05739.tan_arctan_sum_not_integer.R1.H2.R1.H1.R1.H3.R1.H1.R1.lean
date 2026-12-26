import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Crossing exclusion for the 28 even half-period crossings 29 <= k <= 56.

The parent leaf asks that exp(k pi - c) never sits within 1/n^5 of
n + 1/2 + 5/(24(n+1/2)) - 89/(1152(n+1/2)^3), where n is its floor.
Numerically the fractional part of exp(k pi - c) stays at least 0.037 away
from 1/2 for every such k (closest: k = 40), so the leaf is true. A proof
needs about 80 correct digits of k pi - c, because exp(56 pi - c) has 77 digits.

The work splits into three independent numerical certificates:
  * H1: an 83-digit enclosure of the phase constant c (c = -Im log Gamma(1+i)
    = 0.30164032046753319788...), defined by the same defect series as the parent;
  * H2: an 88-digit enclosure of pi (Machin);
  * H3: for each k, explicit naturals n0, fl, fu such that the logarithms of
    n0 + fl/1000 and n0 + fu/1000 bracket the rational enclosure of k pi - c,
    with the bracket inside (n0, n0 + 1) and at least 1/100 away from n0 + 1/2.
    H3 involves only logarithms of explicit rationals. Witness (k, n0, fl, fu):
      (29, 2728434514670008403420969168485817598586, 267, 278)
      (30, 63137864472644943823865524593840637181990, 438, 449)
      (31, 1461053915251550797968434682107795736938101, 750, 761)
      (32, 33809799572754868008976541824312707081804327, 948, 959)
      (33, 782382179888992250974416346328542575757944659, 627, 638)
      (34, 18104865546174987743451021349737741531454029073, 287, 298)
      (35, 418959128761830755230593930918734638606719138264, 389, 400)
      (36, 9695004424374518104106956562309874098101314208995, 404, 415)
      (37, 224349117457885828758579882694742381596977990220936, 921, 932)
      (38, 5191593969528229481548487900637780287379937276848877, 643, 654)
      (39, 120137080323043180750457658011634704818438097089872254, 325, 336)
      (40, 2780055249555056615744493002961925728371599123159509598, 457, 468)
      (41, 64332404032098030796494140474480855994120451681669587692, 176, 187)
      (42, 1488696388034550241280395947227396312636212402637531036057, 356, 367)
      (43, 34449465539036224683967246856722986320942579167912836857854, 178, 189)
      (44, 797184493402358873683880581042750933157550347797954017095781, 567, 578)
      (45, 18447401333441839767232695669932052264108019175547017146511626, 942, 953)
      (46, 426885644130700044797522880255764100896100660050931150451703129, 39, 50)
      (47, 9878429480174523323109858864657427914739692625194159054609821293, 712, 723)
      (48, 228593700295304135856380962643023440714005904780914625762704974096, 620, 631)
      (49, 5289816556323296626355936363223888671525705711663845776656767648145, 779, 790)
      (50, 122410019013664313339800588570420008504537909425476925872954836644325, 444, 455)
      (51, 2832652625167872016831719539304281475924223698125822910574882468891293, 577, 588)
      (52, 65549543734445032137807206325736379894486169397213788571467183392655329, 407, 418)
      (53, 1516861843777714647572294671241724671983473825430802056831409735622956524, 13, 24)
      (54, 35101233693250939811703724413083458998068067106374657696909418683399569489, 982, 993)
      (55, 812266859926875474507771808959105676106337871360724858495286183557818778265, 742, 753)
      (56, 18796417741360597740045402244804919638148810060682357420886958619943751434333, 625, 636)
The main theorem pins the floor n = n0 and contradicts the closeness hypothesis.
-/

namespace ArctanCrossTable

open Arxiv.«2607.05739»

theorem row_excl (k n0 fl fu : ℕ) (c : ℝ)
    (hc : (30164032046753319788753165779689654065989977394376523694074400538306058143950295339 : ℝ) / 10 ^ 83 ≤ c ∧
      c ≤ (30164032046753319788753165779689654065989977394376523694074400538306058143950295340 : ℝ) / 10 ^ 83)
    (hpi : (31415926535897932384626433832795028841971693993751058209749445923078164062862089986280348 : ℝ) / 10 ^ 88 ≤ Real.pi ∧
      Real.pi ≤ (31415926535897932384626433832795028841971693993751058209749445923078164062862089986280349 : ℝ) / 10 ^ 88)
    (hn0 : 1000 ≤ n0) (hfl : 0 < fl) (hfu : fu < 1000) (hgap : fu < 490 ∨ 510 < fl)
    (hL : Real.log ((n0 : ℝ) + (fl : ℝ) / 1000) <
      (k : ℝ) * (31415926535897932384626433832795028841971693993751058209749445923078164062862089986280348 : ℝ) / 10 ^ 88 -
        (30164032046753319788753165779689654065989977394376523694074400538306058143950295340 : ℝ) / 10 ^ 83)
    (hU : (k : ℝ) * (31415926535897932384626433832795028841971693993751058209749445923078164062862089986280349 : ℝ) / 10 ^ 88 -
        (30164032046753319788753165779689654065989977394376523694074400538306058143950295339 : ℝ) / 10 ^ 83 <
      Real.log ((n0 : ℝ) + (fu : ℝ) / 1000))
    (hq : |Real.exp ((k : ℝ) * Real.pi - c) - ((⌊Real.exp ((k : ℝ) * Real.pi - c)⌋₊ : ℝ) + 1 / 2 + 5 / (24 * ((⌊Real.exp ((k : ℝ) * Real.pi - c)⌋₊ : ℝ) + 1 / 2)) -
      89 / (1152 * ((⌊Real.exp ((k : ℝ) * Real.pi - c)⌋₊ : ℝ) + 1 / 2) ^ 3))| < 1 / (⌊Real.exp ((k : ℝ) * Real.pi - c)⌋₊ : ℝ) ^ 5) : False := by
  set t := Real.exp ((k : ℝ) * Real.pi - c) with ht
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hkp1 := mul_le_mul_of_nonneg_left hpi.1 hk0
  have hkp2 := mul_le_mul_of_nonneg_left hpi.2 hk0
  obtain ⟨hc1, hc2⟩ := hc
  have hxlo : Real.log ((n0 : ℝ) + (fl : ℝ) / 1000) < (k : ℝ) * Real.pi - c := by
    linarith only [hL, hkp1, hc2]
  have hxhi : (k : ℝ) * Real.pi - c < Real.log ((n0 : ℝ) + (fu : ℝ) / 1000) := by
    linarith only [hU, hkp2, hc1]
  have hLpos : (0 : ℝ) < (n0 : ℝ) + (fl : ℝ) / 1000 := by positivity
  have hUpos : (0 : ℝ) < (n0 : ℝ) + (fu : ℝ) / 1000 := by positivity
  have htL : (n0 : ℝ) + (fl : ℝ) / 1000 < t := (Real.log_lt_iff_lt_exp hLpos).mp hxlo
  have htU : t < (n0 : ℝ) + (fu : ℝ) / 1000 := (Real.lt_log_iff_exp_lt hUpos).mp hxhi
  have hfl0 : (0 : ℝ) ≤ fl := Nat.cast_nonneg _
  have hfuR : (fu : ℝ) ≤ 999 := by exact_mod_cast (show fu ≤ 999 by omega)
  have hfloor : ⌊t⌋₊ = n0 := by
    rw [Nat.floor_eq_iff (Real.exp_pos _).le]
    constructor <;> linarith only [htL, htU, hfl0, hfuR]
  rw [hfloor] at hq
  have hn0R : (1000 : ℝ) ≤ n0 := by exact_mod_cast hn0
  have hv : (1000 : ℝ) ≤ (n0 : ℝ) + 1 / 2 := by linarith only [hn0R]
  have ha0 : 0 ≤ 5 / (24 * ((n0 : ℝ) + 1 / 2)) := by positivity
  have ha : 5 / (24 * ((n0 : ℝ) + 1 / 2)) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hv]
  have hb0 : 0 ≤ 89 / (1152 * ((n0 : ℝ) + 1 / 2) ^ 3) := by positivity
  have hv3 : (n0 : ℝ) + 1 / 2 ≤ ((n0 : ℝ) + 1 / 2) ^ 3 :=
    le_self_pow₀ (by linarith only [hv]) (by norm_num)
  have hb : 89 / (1152 * ((n0 : ℝ) + 1 / 2) ^ 3) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hv, hv3]
  have hn5 : (n0 : ℝ) ≤ (n0 : ℝ) ^ 5 := le_self_pow₀ (by linarith only [hn0R]) (by norm_num)
  have he : 1 / (n0 : ℝ) ^ 5 ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hn0R, hn5]
  obtain ⟨hq1, hq2⟩ := abs_lt.mp hq
  rcases hgap with hg | hg
  · have hg' : (fu : ℝ) ≤ 489 := by exact_mod_cast (show fu ≤ 489 by omega)
    linarith only [hq1, htU, hg', ha0, hb, he]
  · have hg' : (511 : ℝ) ≤ fl := by exact_mod_cast (show 511 ≤ fl by omega)
    linarith only [hq2, htL, hg', ha, hb0, he]

end ArctanCrossTable

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1

open Arxiv.«2607.05739»

/-- 83-digit enclosure of the phase constant c of the parent leaf. -/
def H1 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  (30164032046753319788753165779689654065989977394376523694074400538306058143950295339 : ℝ) / 10 ^ 83 ≤ c ∧
    c ≤ (30164032046753319788753165779689654065989977394376523694074400538306058143950295340 : ℝ) / 10 ^ 83

/-- 88-digit enclosure of pi. -/
def H2 : Prop :=
  (31415926535897932384626433832795028841971693993751058209749445923078164062862089986280348 : ℝ) / 10 ^ 88 ≤ Real.pi ∧
    Real.pi ≤ (31415926535897932384626433832795028841971693993751058209749445923078164062862089986280349 : ℝ) / 10 ^ 88

/-- Logarithm brackets of the rational enclosure of k pi - c, away from n0 + 1/2. -/
def H3 : Prop :=
  ∀ k : ℕ, 29 ≤ k → k ≤ 56 → ∃ n0 fl fu : ℕ,
    1000 ≤ n0 ∧ 0 < fl ∧ fu < 1000 ∧ (fu < 490 ∨ 510 < fl) ∧
    Real.log ((n0 : ℝ) + (fl : ℝ) / 1000) <
      (k : ℝ) * (31415926535897932384626433832795028841971693993751058209749445923078164062862089986280348 : ℝ) / 10 ^ 88 -
        (30164032046753319788753165779689654065989977394376523694074400538306058143950295340 : ℝ) / 10 ^ 83 ∧
    (k : ℝ) * (31415926535897932384626433832795028841971693993751058209749445923078164062862089986280349 : ℝ) / 10 ^ 88 -
        (30164032046753319788753165779689654065989977394376523694074400538306058143950295339 : ℝ) / 10 ^ 83 <
      Real.log ((n0 : ℝ) + (fu : ℝ) / 1000)

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro hc hpi hlog
  intro k hk1 hk2 t n _ hq
  obtain ⟨n0, fl, fu, hn0, hfl, hfu, hgap, hL, hU⟩ := hlog k hk1 hk2
  exact ArctanCrossTable.row_excl k n0 fl fu _ hc hpi hn0 hfl hfu hgap hL hU hq

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1
