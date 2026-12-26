import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella
-- Source: https://www.erdosproblems.com/409, Finucane's problem, and
-- Formal Conjectures. Bounded-orbit reduction by @Oceanswave, even squares by
-- @i-kacba, m ≤ 300 cutoff by @walterreade.
-- We certify all trajectories by sharing tails. SymPy (divisor_sigma, factorint,
-- isprime) was used to generate the data. Mathlib checks prime certificates,
-- and multiplicativity and geometric sums certify each divisor-sum value.
-- No bound on the number of iterations is assumed.

namespace SquareOrbits

open ArithmeticFunction

private def Bounded (n : ℕ) : Prop := ∃ B : ℕ, ∀ i : ℕ,
  (fun n => (∑ d ∈ n.divisors, d) - 1)^[i] n ≤ B

private theorem back {a n v w : ℕ} (h : sigma 1 a = v) (b : Bounded w) (ha : a = n) (hw : v-1 = w) : Bounded n := by
  subst a w
  obtain ⟨B,H⟩ := b
  refine ⟨max n B, ?_⟩
  rintro (_|i)
  · exact le_max_left _ _
  rw [Function.iterate_succ_apply, ← sigma_one_apply, h]
  exact (H i).trans (le_max_right _ _)

private theorem stop {p : ℕ} (hp : p.Prime) : Bounded p := by
  have fixed : (∑ d ∈ p.divisors, d) - 1 = p := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self,
      Nat.sum_properDivisors_eq_one_iff_prime.mpr hp]
    omega
  exact ⟨p, fun i => (Function.iterate_fixed (f := fun n : ℕ =>
    (∑ d ∈ n.divisors, d) - 1) fixed i).le⟩


private theorem pp {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p^a) = (p^(a+1)-1)/(p-1) := by
  rw [sigma_one_apply_prime_pow hp, ← geom_sum_mul_of_one_le hp.one_lt.le,
    Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)]

private theorem combine {p m v : ℕ} (hp : p.Prime) (a : ℕ) (h : sigma 1 m = v)
    (hc : (m % p == 0) = false) :
    sigma 1 (p^a*m) = ((p^(a+1)-1)/(p-1))*v := by
  have c : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr
    (fun hd => (by simp [Nat.mod_eq_zero_of_dvd hd] at hc))
  rw [isMultiplicative_sigma.map_mul_of_coprime (c.pow_left a), pp hp, h]

private theorem primeVal {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, add_comm]

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p101 : Nat.Prime 101 := by norm_num
private theorem p103 : Nat.Prime 103 := by norm_num
private theorem p107 : Nat.Prime 107 := by norm_num
private theorem p109 : Nat.Prime 109 := by norm_num
private theorem p113 : Nat.Prime 113 := by norm_num
private theorem p127 : Nat.Prime 127 := by norm_num
private theorem p131 : Nat.Prime 131 := by norm_num
private theorem p137 : Nat.Prime 137 := by norm_num
private theorem p139 : Nat.Prime 139 := by norm_num
private theorem p149 : Nat.Prime 149 := by norm_num
private theorem p151 : Nat.Prime 151 := by norm_num
private theorem p157 : Nat.Prime 157 := by norm_num
private theorem p163 : Nat.Prime 163 := by norm_num
private theorem p167 : Nat.Prime 167 := by norm_num
private theorem p173 : Nat.Prime 173 := by norm_num
private theorem p179 : Nat.Prime 179 := by norm_num
private theorem p181 : Nat.Prime 181 := by norm_num
private theorem p191 : Nat.Prime 191 := by norm_num
private theorem p193 : Nat.Prime 193 := by norm_num
private theorem p197 : Nat.Prime 197 := by norm_num
private theorem p199 : Nat.Prime 199 := by norm_num
private theorem p211 : Nat.Prime 211 := by norm_num
private theorem p223 : Nat.Prime 223 := by norm_num
private theorem p227 : Nat.Prime 227 := by norm_num
private theorem p229 : Nat.Prime 229 := by norm_num
private theorem p233 : Nat.Prime 233 := by norm_num
private theorem p239 : Nat.Prime 239 := by norm_num
private theorem p241 : Nat.Prime 241 := by norm_num
private theorem p251 : Nat.Prime 251 := by norm_num
private theorem p257 : Nat.Prime 257 := by norm_num
private theorem p263 : Nat.Prime 263 := by norm_num
private theorem p269 : Nat.Prime 269 := by norm_num
private theorem p271 : Nat.Prime 271 := by norm_num
private theorem p277 : Nat.Prime 277 := by norm_num
private theorem p293 : Nat.Prime 293 := by norm_num
private theorem p307 : Nat.Prime 307 := by norm_num
private theorem p311 : Nat.Prime 311 := by norm_num
private theorem p313 : Nat.Prime 313 := by norm_num
private theorem p317 : Nat.Prime 317 := by norm_num
private theorem p331 : Nat.Prime 331 := by norm_num
private theorem p337 : Nat.Prime 337 := by norm_num
private theorem p347 : Nat.Prime 347 := by norm_num
private theorem p349 : Nat.Prime 349 := by norm_num
private theorem p353 : Nat.Prime 353 := by norm_num
private theorem p359 : Nat.Prime 359 := by norm_num
private theorem p373 : Nat.Prime 373 := by norm_num
private theorem p379 : Nat.Prime 379 := by norm_num
private theorem p383 : Nat.Prime 383 := by norm_num
private theorem p389 : Nat.Prime 389 := by norm_num
private theorem p397 : Nat.Prime 397 := by norm_num
private theorem p401 : Nat.Prime 401 := by norm_num
private theorem p409 : Nat.Prime 409 := by norm_num
private theorem p419 : Nat.Prime 419 := by norm_num
private theorem p421 : Nat.Prime 421 := by norm_num
private theorem p431 : Nat.Prime 431 := by norm_num
private theorem p433 : Nat.Prime 433 := by norm_num
private theorem p449 : Nat.Prime 449 := by norm_num
private theorem p457 : Nat.Prime 457 := by norm_num
private theorem p463 : Nat.Prime 463 := by norm_num
private theorem p479 : Nat.Prime 479 := by norm_num
private theorem p491 : Nat.Prime 491 := by norm_num
private theorem p499 : Nat.Prime 499 := by norm_num
private theorem p541 : Nat.Prime 541 := by norm_num
private theorem p547 : Nat.Prime 547 := by norm_num
private theorem p557 : Nat.Prime 557 := by norm_num
private theorem p563 : Nat.Prime 563 := by norm_num
private theorem p571 : Nat.Prime 571 := by norm_num
private theorem p577 : Nat.Prime 577 := by norm_num
private theorem p599 : Nat.Prime 599 := by norm_num
private theorem p601 : Nat.Prime 601 := by norm_num
private theorem p613 : Nat.Prime 613 := by norm_num
private theorem p617 : Nat.Prime 617 := by norm_num
private theorem p619 : Nat.Prime 619 := by norm_num
private theorem p631 : Nat.Prime 631 := by norm_num
private theorem p641 : Nat.Prime 641 := by norm_num
private theorem p647 : Nat.Prime 647 := by norm_num
private theorem p659 : Nat.Prime 659 := by norm_num
private theorem p661 : Nat.Prime 661 := by norm_num
private theorem p673 : Nat.Prime 673 := by norm_num
private theorem p677 : Nat.Prime 677 := by norm_num
private theorem p683 : Nat.Prime 683 := by norm_num
private theorem p691 : Nat.Prime 691 := by norm_num
private theorem p701 : Nat.Prime 701 := by norm_num
private theorem p709 : Nat.Prime 709 := by norm_num
private theorem p727 : Nat.Prime 727 := by norm_num
private theorem p733 : Nat.Prime 733 := by norm_num
private theorem p743 : Nat.Prime 743 := by norm_num
private theorem p751 : Nat.Prime 751 := by norm_num
private theorem p761 : Nat.Prime 761 := by norm_num
private theorem p769 : Nat.Prime 769 := by norm_num
private theorem p773 : Nat.Prime 773 := by norm_num
private theorem p787 : Nat.Prime 787 := by norm_num
private theorem p797 : Nat.Prime 797 := by norm_num
private theorem p809 : Nat.Prime 809 := by norm_num
private theorem p853 : Nat.Prime 853 := by norm_num
private theorem p877 : Nat.Prime 877 := by norm_num
private theorem p881 : Nat.Prime 881 := by norm_num
private theorem p883 : Nat.Prime 883 := by norm_num
private theorem p887 : Nat.Prime 887 := by norm_num
private theorem p907 : Nat.Prime 907 := by norm_num
private theorem p911 : Nat.Prime 911 := by norm_num
private theorem p919 : Nat.Prime 919 := by norm_num
private theorem p929 : Nat.Prime 929 := by norm_num
private theorem p941 : Nat.Prime 941 := by norm_num
private theorem p967 : Nat.Prime 967 := by norm_num
private theorem p971 : Nat.Prime 971 := by norm_num
private theorem p977 : Nat.Prime 977 := by norm_num
private theorem p983 : Nat.Prime 983 := by norm_num
private theorem p997 : Nat.Prime 997 := by norm_num
private theorem p1019 : Nat.Prime 1019 := by norm_num
private theorem p1031 : Nat.Prime 1031 := by norm_num
private theorem p1033 : Nat.Prime 1033 := by norm_num
private theorem p1051 : Nat.Prime 1051 := by norm_num
private theorem p1063 : Nat.Prime 1063 := by norm_num
private theorem p1087 : Nat.Prime 1087 := by norm_num
private theorem p1091 : Nat.Prime 1091 := by norm_num
private theorem p1093 : Nat.Prime 1093 := by norm_num
private theorem p1097 : Nat.Prime 1097 := by norm_num
private theorem p1109 : Nat.Prime 1109 := by norm_num
private theorem p1153 : Nat.Prime 1153 := by norm_num
private theorem p1163 : Nat.Prime 1163 := by norm_num
private theorem p1171 : Nat.Prime 1171 := by norm_num
private theorem p1181 : Nat.Prime 1181 := by norm_num
private theorem p1193 : Nat.Prime 1193 := by norm_num
private theorem p1213 : Nat.Prime 1213 := by norm_num
private theorem p1217 : Nat.Prime 1217 := by norm_num
private theorem p1223 : Nat.Prime 1223 := by norm_num
private theorem p1229 : Nat.Prime 1229 := by norm_num
private theorem p1231 : Nat.Prime 1231 := by norm_num
private theorem p1289 : Nat.Prime 1289 := by norm_num
private theorem p1307 : Nat.Prime 1307 := by norm_num
private theorem p1319 : Nat.Prime 1319 := by norm_num
private theorem p1321 : Nat.Prime 1321 := by norm_num
private theorem p1381 : Nat.Prime 1381 := by norm_num
private theorem p1409 : Nat.Prime 1409 := by norm_num
private theorem p1427 : Nat.Prime 1427 := by norm_num
private theorem p1439 : Nat.Prime 1439 := by norm_num
private theorem p1453 : Nat.Prime 1453 := by norm_num
private theorem p1493 : Nat.Prime 1493 := by norm_num
private theorem p1531 : Nat.Prime 1531 := by norm_num
private theorem p1567 : Nat.Prime 1567 := by norm_num
private theorem p1583 : Nat.Prime 1583 := by norm_num
private theorem p1601 : Nat.Prime 1601 := by norm_num
private theorem p1607 : Nat.Prime 1607 := by norm_num
private theorem p1619 : Nat.Prime 1619 := by norm_num
private theorem p1627 : Nat.Prime 1627 := by norm_num
private theorem p1657 : Nat.Prime 1657 := by norm_num
private theorem p1663 : Nat.Prime 1663 := by norm_num
private theorem p1699 : Nat.Prime 1699 := by norm_num
private theorem p1709 : Nat.Prime 1709 := by norm_num
private theorem p1777 : Nat.Prime 1777 := by norm_num
private theorem p1801 : Nat.Prime 1801 := by norm_num
private theorem p1811 : Nat.Prime 1811 := by norm_num
private theorem p1823 : Nat.Prime 1823 := by norm_num
private theorem p1847 : Nat.Prime 1847 := by norm_num
private theorem p1861 : Nat.Prime 1861 := by norm_num
private theorem p1867 : Nat.Prime 1867 := by norm_num
private theorem p1871 : Nat.Prime 1871 := by norm_num
private theorem p1879 : Nat.Prime 1879 := by norm_num
private theorem p1889 : Nat.Prime 1889 := by norm_num
private theorem p1997 : Nat.Prime 1997 := by norm_num
private theorem p2017 : Nat.Prime 2017 := by norm_num
private theorem p2053 : Nat.Prime 2053 := by norm_num
private theorem p2081 : Nat.Prime 2081 := by norm_num
private theorem p2083 : Nat.Prime 2083 := by norm_num
private theorem p2131 : Nat.Prime 2131 := by norm_num
private theorem p2141 : Nat.Prime 2141 := by norm_num
private theorem p2153 : Nat.Prime 2153 := by norm_num
private theorem p2213 : Nat.Prime 2213 := by norm_num
private theorem p2221 : Nat.Prime 2221 := by norm_num
private theorem p2239 : Nat.Prime 2239 := by norm_num
private theorem p2281 : Nat.Prime 2281 := by norm_num
private theorem p2287 : Nat.Prime 2287 := by norm_num
private theorem p2297 : Nat.Prime 2297 := by norm_num
private theorem p2333 : Nat.Prime 2333 := by norm_num
private theorem p2341 : Nat.Prime 2341 := by norm_num
private theorem p2357 : Nat.Prime 2357 := by norm_num
private theorem p2389 : Nat.Prime 2389 := by norm_num
private theorem p2593 : Nat.Prime 2593 := by norm_num
private theorem p2609 : Nat.Prime 2609 := by norm_num
private theorem p2621 : Nat.Prime 2621 := by norm_num
private theorem p2633 : Nat.Prime 2633 := by norm_num
private theorem p2677 : Nat.Prime 2677 := by norm_num
private theorem p2699 : Nat.Prime 2699 := by norm_num
private theorem p2707 : Nat.Prime 2707 := by norm_num
private theorem p2711 : Nat.Prime 2711 := by norm_num
private theorem p2749 : Nat.Prime 2749 := by norm_num
private theorem p2753 : Nat.Prime 2753 := by norm_num
private theorem p2791 : Nat.Prime 2791 := by norm_num
private theorem p2801 : Nat.Prime 2801 := by norm_num
private theorem p2851 : Nat.Prime 2851 := by norm_num
private theorem p2857 : Nat.Prime 2857 := by norm_num
private theorem p2903 : Nat.Prime 2903 := by norm_num
private theorem p3019 : Nat.Prime 3019 := by norm_num
private theorem p3049 : Nat.Prime 3049 := by norm_num
private theorem p3137 : Nat.Prime 3137 := by norm_num
private theorem p3169 : Nat.Prime 3169 := by norm_num
private theorem p3221 : Nat.Prime 3221 := by norm_num
private theorem p3331 : Nat.Prime 3331 := by norm_num
private theorem p3347 : Nat.Prime 3347 := by norm_num
private theorem p3373 : Nat.Prime 3373 := by norm_num
private theorem p3391 : Nat.Prime 3391 := by norm_num
private theorem p3449 : Nat.Prime 3449 := by norm_num
private theorem p3467 : Nat.Prime 3467 := by norm_num
private theorem p3541 : Nat.Prime 3541 := by norm_num
private theorem p3557 : Nat.Prime 3557 := by norm_num
private theorem p3571 : Nat.Prime 3571 := by norm_num
private theorem p3659 : Nat.Prime 3659 := by norm_num
private theorem p3701 : Nat.Prime 3701 := by norm_num
private theorem p3727 : Nat.Prime 3727 := by norm_num
private theorem p3853 : Nat.Prime 3853 := by norm_num
private theorem p4003 : Nat.Prime 4003 := by norm_num
private theorem p4027 : Nat.Prime 4027 := by norm_num
private theorem p4073 : Nat.Prime 4073 := by norm_num
private theorem p4127 : Nat.Prime 4127 := by norm_num
private theorem p4129 : Nat.Prime 4129 := by norm_num
private theorem p4451 : Nat.Prime 4451 := by norm_num
private theorem p4463 : Nat.Prime 4463 := by norm_num
private theorem p4493 : Nat.Prime 4493 := by norm_num
private theorem p4567 : Nat.Prime 4567 := by norm_num
private theorem p4583 : Nat.Prime 4583 := by norm_num
private theorem p4673 : Nat.Prime 4673 := by norm_num
private theorem p4679 : Nat.Prime 4679 := by norm_num
private theorem p4691 : Nat.Prime 4691 := by norm_num
private theorem p4783 : Nat.Prime 4783 := by norm_num
private theorem p4877 : Nat.Prime 4877 := by norm_num
private theorem p4937 : Nat.Prime 4937 := by norm_num
private theorem p4943 : Nat.Prime 4943 := by norm_num
private theorem p5011 : Nat.Prime 5011 := by norm_num
private theorem p5039 : Nat.Prime 5039 := by norm_num
private theorem p5113 : Nat.Prime 5113 := by norm_num
private theorem p5167 : Nat.Prime 5167 := by norm_num
private theorem p5171 : Nat.Prime 5171 := by norm_num
private theorem p5227 : Nat.Prime 5227 := by norm_num
private theorem p5309 : Nat.Prime 5309 := by norm_num
private theorem p5591 : Nat.Prime 5591 := by norm_num
private theorem p5647 : Nat.Prime 5647 := by norm_num
private theorem p5741 : Nat.Prime 5741 := by norm_num
private theorem p5801 : Nat.Prime 5801 := by norm_num
private theorem p5857 : Nat.Prime 5857 := by norm_num
private theorem p5897 : Nat.Prime 5897 := by norm_num
private theorem p5953 : Nat.Prime 5953 := by norm_num
private theorem p6029 : Nat.Prime 6029 := by norm_num
private theorem p6131 : Nat.Prime 6131 := by norm_num
private theorem p6229 : Nat.Prime 6229 := by norm_num
private theorem p6247 : Nat.Prime 6247 := by norm_num
private theorem p6263 : Nat.Prime 6263 := by norm_num
private theorem p6469 : Nat.Prime 6469 := by norm_num
private theorem p6719 : Nat.Prime 6719 := by norm_num
private theorem p6779 : Nat.Prime 6779 := by norm_num
private theorem p6823 : Nat.Prime 6823 := by norm_num
private theorem p6977 : Nat.Prime 6977 := by norm_num
private theorem p7121 : Nat.Prime 7121 := by norm_num
private theorem p7219 : Nat.Prime 7219 := by norm_num
private theorem p7499 : Nat.Prime 7499 := by norm_num
private theorem p7507 : Nat.Prime 7507 := by norm_num
private theorem p7537 : Nat.Prime 7537 := by norm_num
private theorem p7841 : Nat.Prime 7841 := by norm_num
private theorem p8101 : Nat.Prime 8101 := by norm_num
private theorem p8117 : Nat.Prime 8117 := by norm_num
private theorem p8243 : Nat.Prime 8243 := by norm_num
private theorem p8291 : Nat.Prime 8291 := by norm_num
private theorem p8387 : Nat.Prime 8387 := by norm_num
private theorem p8629 : Nat.Prime 8629 := by norm_num
private theorem p8647 : Nat.Prime 8647 := by norm_num
private theorem p8783 : Nat.Prime 8783 := by norm_num
private theorem p8803 : Nat.Prime 8803 := by norm_num
private theorem p8807 : Nat.Prime 8807 := by norm_num
private theorem p8831 : Nat.Prime 8831 := by norm_num
private theorem p8887 : Nat.Prime 8887 := by norm_num
private theorem p8933 : Nat.Prime 8933 := by norm_num
private theorem p8969 : Nat.Prime 8969 := by norm_num
private theorem p9127 : Nat.Prime 9127 := by norm_num
private theorem p9283 : Nat.Prime 9283 := by norm_num
private theorem p9371 : Nat.Prime 9371 := by norm_num
private theorem p9479 : Nat.Prime 9479 := by norm_num
private theorem p9677 : Nat.Prime 9677 := by norm_num
private theorem p9689 : Nat.Prime 9689 := by norm_num
private theorem p9803 : Nat.Prime 9803 := by norm_num
private theorem p9883 : Nat.Prime 9883 := by norm_num
private theorem p10067 : Nat.Prime 10067 := by norm_num
private theorem p10163 : Nat.Prime 10163 := by norm_num
private theorem p10651 : Nat.Prime 10651 := by norm_num
private theorem p11027 : Nat.Prime 11027 := by norm_num
private theorem p11059 : Nat.Prime 11059 := by norm_num
private theorem p11159 : Nat.Prime 11159 := by norm_num
private theorem p11393 : Nat.Prime 11393 := by norm_num
private theorem p11423 : Nat.Prime 11423 := by norm_num
private theorem p11657 : Nat.Prime 11657 := by norm_num
private theorem p11689 : Nat.Prime 11689 := by norm_num
private theorem p12109 : Nat.Prime 12109 := by norm_num
private theorem p12281 : Nat.Prime 12281 := by norm_num
private theorem p12589 : Nat.Prime 12589 := by norm_num
private theorem p12611 : Nat.Prime 12611 := by norm_num
private theorem p12959 : Nat.Prime 12959 := by norm_num
private theorem p13709 : Nat.Prime 13709 := by norm_num
private theorem p13907 : Nat.Prime 13907 := by norm_num
private theorem p14447 : Nat.Prime 14447 := by norm_num
private theorem p14563 : Nat.Prime 14563 := by norm_num
private theorem p14741 : Nat.Prime 14741 := by norm_num
private theorem p14939 : Nat.Prime 14939 := by norm_num
private theorem p15391 : Nat.Prime 15391 := by norm_num
private theorem p15773 : Nat.Prime 15773 := by norm_num
private theorem p17159 : Nat.Prime 17159 := by norm_num
private theorem p17747 : Nat.Prime 17747 := by norm_num
private theorem p18313 : Nat.Prime 18313 := by norm_num
private theorem p18379 : Nat.Prime 18379 := by norm_num
private theorem p18397 : Nat.Prime 18397 := by norm_num
private theorem p18947 : Nat.Prime 18947 := by norm_num
private theorem p18959 : Nat.Prime 18959 := by norm_num
private theorem p19583 : Nat.Prime 19583 := by norm_num
private theorem p19913 : Nat.Prime 19913 := by norm_num
private theorem p19991 : Nat.Prime 19991 := by norm_num
private theorem p20021 : Nat.Prime 20021 := by norm_num
private theorem p20773 : Nat.Prime 20773 := by norm_num
private theorem p21221 : Nat.Prime 21221 := by norm_num
private theorem p21377 : Nat.Prime 21377 := by norm_num
private theorem p21433 : Nat.Prime 21433 := by norm_num
private theorem p21727 : Nat.Prime 21727 := by norm_num
private theorem p22091 : Nat.Prime 22091 := by norm_num
private theorem p22123 : Nat.Prime 22123 := by norm_num
private theorem p22271 : Nat.Prime 22271 := by norm_num
private theorem p22343 : Nat.Prime 22343 := by norm_num
private theorem p23339 : Nat.Prime 23339 := by norm_num
private theorem p23801 : Nat.Prime 23801 := by norm_num
private theorem p23831 : Nat.Prime 23831 := by norm_num
private theorem p23993 : Nat.Prime 23993 := by norm_num
private theorem p24499 : Nat.Prime 24499 := by norm_num
private theorem p24623 : Nat.Prime 24623 := by norm_num
private theorem p24967 : Nat.Prime 24967 := by norm_num
private theorem p25457 : Nat.Prime 25457 := by norm_num
private theorem p25523 : Nat.Prime 25523 := by norm_num
private theorem p25673 : Nat.Prime 25673 := by norm_num
private theorem p26293 : Nat.Prime 26293 := by norm_num
private theorem p26417 : Nat.Prime 26417 := by norm_num
private theorem p26713 : Nat.Prime 26713 := by norm_num
private theorem p27109 : Nat.Prime 27109 := by norm_num
private theorem p28051 : Nat.Prime 28051 := by norm_num
private theorem p28547 : Nat.Prime 28547 := by norm_num
private theorem p28579 : Nat.Prime 28579 := by norm_num
private theorem p28867 : Nat.Prime 28867 := by norm_num
private theorem p29411 : Nat.Prime 29411 := by norm_num
private theorem p29717 : Nat.Prime 29717 := by norm_num
private theorem p30803 : Nat.Prime 30803 := by norm_num
private theorem p31247 : Nat.Prime 31247 := by norm_num
private theorem p31573 : Nat.Prime 31573 := by norm_num
private theorem p31607 : Nat.Prime 31607 := by norm_num
private theorem p31667 : Nat.Prime 31667 := by norm_num
private theorem p32009 : Nat.Prime 32009 := by norm_num
private theorem p32999 : Nat.Prime 32999 := by norm_num
private theorem p33533 : Nat.Prime 33533 := by norm_num
private theorem p34231 : Nat.Prime 34231 := by norm_num
private theorem p35279 : Nat.Prime 35279 := by norm_num
private theorem p35317 : Nat.Prime 35317 := by norm_num
private theorem p35897 : Nat.Prime 35897 := by norm_num
private theorem p36433 : Nat.Prime 36433 := by norm_num
private theorem p36479 : Nat.Prime 36479 := by norm_num
private theorem p38083 : Nat.Prime 38083 := by norm_num
private theorem p38639 : Nat.Prime 38639 := by norm_num
private theorem p39113 : Nat.Prime 39113 := by norm_num
private theorem p39503 : Nat.Prime 39503 := by norm_num
private theorem p39727 : Nat.Prime 39727 := by norm_num
private theorem p40169 : Nat.Prime 40169 := by norm_num
private theorem p41281 : Nat.Prime 41281 := by norm_num
private theorem p43411 : Nat.Prime 43411 := by norm_num
private theorem p43691 : Nat.Prime 43691 := by norm_num
private theorem p45181 : Nat.Prime 45181 := by norm_num
private theorem p45403 : Nat.Prime 45403 := by norm_num
private theorem p46957 : Nat.Prime 46957 := by norm_num
private theorem p48017 : Nat.Prime 48017 := by norm_num
private theorem p48859 : Nat.Prime 48859 := by norm_num
private theorem p49139 : Nat.Prime 49139 := by norm_num
private theorem p49919 : Nat.Prime 49919 := by norm_num
private theorem p51679 : Nat.Prime 51679 := by norm_num
private theorem p52457 : Nat.Prime 52457 := by norm_num
private theorem p53759 : Nat.Prime 53759 := by norm_num
private theorem p55823 : Nat.Prime 55823 := by norm_num
private theorem p56543 : Nat.Prime 56543 := by norm_num
private theorem p56807 : Nat.Prime 56807 := by norm_num
private theorem p57287 : Nat.Prime 57287 := by norm_num
private theorem p58967 : Nat.Prime 58967 := by norm_num
private theorem p59021 : Nat.Prime 59021 := by norm_num
private theorem p59651 : Nat.Prime 59651 := by norm_num
private theorem p61751 : Nat.Prime 61751 := by norm_num
private theorem p62423 : Nat.Prime 62423 := by norm_num
private theorem p63179 : Nat.Prime 63179 := by norm_num
private theorem p64747 : Nat.Prime 64747 := by norm_num
private theorem p65687 : Nat.Prime 65687 := by norm_num
private theorem p66949 : Nat.Prime 66949 := by norm_num
private theorem p68113 : Nat.Prime 68113 := by norm_num
private theorem p68543 : Nat.Prime 68543 := by norm_num
private theorem p69829 : Nat.Prime 69829 := by norm_num
private theorem p70769 : Nat.Prime 70769 := by norm_num
private theorem p74167 : Nat.Prime 74167 := by norm_num
private theorem p76507 : Nat.Prime 76507 := by norm_num
private theorem p76771 : Nat.Prime 76771 := by norm_num
private theorem p78203 : Nat.Prime 78203 := by norm_num
private theorem p82223 : Nat.Prime 82223 := by norm_num
private theorem p84239 : Nat.Prime 84239 := by norm_num
private theorem p86111 : Nat.Prime 86111 := by norm_num
private theorem p86131 : Nat.Prime 86131 := by norm_num
private theorem p87931 : Nat.Prime 87931 := by norm_num
private theorem p90599 : Nat.Prime 90599 := by norm_num
private theorem p94079 : Nat.Prime 94079 := by norm_num
private theorem p95083 : Nat.Prime 95083 := by norm_num
private theorem p97843 : Nat.Prime 97843 := by norm_num
private theorem p106903 : Nat.Prime 106903 := by norm_num
private theorem p119389 : Nat.Prime 119389 := by norm_num
private theorem p123983 : Nat.Prime 123983 := by norm_num
private theorem p124097 : Nat.Prime 124097 := by norm_num
private theorem p125899 : Nat.Prime 125899 := by norm_num
private theorem p133319 : Nat.Prime 133319 := by norm_num
private theorem p134999 : Nat.Prime 134999 := by norm_num
private theorem p137491 : Nat.Prime 137491 := by norm_num
private theorem p138239 : Nat.Prime 138239 := by norm_num
private theorem p143879 : Nat.Prime 143879 := by norm_num
private theorem p144383 : Nat.Prime 144383 := by norm_num
private theorem p145139 : Nat.Prime 145139 := by norm_num
private theorem p151631 : Nat.Prime 151631 := by norm_num
private theorem p154439 : Nat.Prime 154439 := by norm_num
private theorem p155663 : Nat.Prime 155663 := by norm_num
private theorem p159311 : Nat.Prime 159311 := by norm_num
private theorem p160343 : Nat.Prime 160343 := by norm_num
private theorem p161159 : Nat.Prime 161159 := by norm_num
private theorem p162359 : Nat.Prime 162359 := by norm_num
private theorem p166823 : Nat.Prime 166823 := by norm_num
private theorem p171863 : Nat.Prime 171863 := by norm_num
private theorem p173207 : Nat.Prime 173207 := by norm_num
private theorem p175349 : Nat.Prime 175349 := by norm_num
private theorem p182159 : Nat.Prime 182159 := by norm_num
private theorem p182423 : Nat.Prime 182423 := by norm_num
private theorem p191519 : Nat.Prime 191519 := by norm_num
private theorem p193871 : Nat.Prime 193871 := by norm_num
private theorem p196991 : Nat.Prime 196991 := by norm_num
private theorem p203663 : Nat.Prime 203663 := by norm_num
private theorem p205391 : Nat.Prime 205391 := by norm_num
private theorem p209159 : Nat.Prime 209159 := by norm_num
private theorem p216719 : Nat.Prime 216719 := by norm_num
private theorem p217429 : Nat.Prime 217429 := by norm_num
private theorem p219647 : Nat.Prime 219647 := by norm_num
private theorem p224069 : Nat.Prime 224069 := by norm_num
private theorem p235979 : Nat.Prime 235979 := by norm_num
private theorem p241919 : Nat.Prime 241919 := by norm_num
private theorem p249287 : Nat.Prime 249287 := by norm_num
private theorem p263519 : Nat.Prime 263519 := by norm_num
private theorem p266759 : Nat.Prime 266759 := by norm_num
private theorem p268271 : Nat.Prime 268271 := by norm_num
private theorem p272423 : Nat.Prime 272423 := by norm_num
private theorem p274199 : Nat.Prime 274199 := by norm_num
private theorem p280607 : Nat.Prime 280607 := by norm_num
private theorem p282239 : Nat.Prime 282239 := by norm_num
private theorem p289439 : Nat.Prime 289439 := by norm_num
private theorem p296519 : Nat.Prime 296519 := by norm_num
private theorem p297359 : Nat.Prime 297359 := by norm_num
private theorem p302399 : Nat.Prime 302399 := by norm_num
private theorem p315527 : Nat.Prime 315527 := by norm_num
private theorem p319031 : Nat.Prime 319031 := by norm_num
private theorem p321359 : Nat.Prime 321359 := by norm_num
private theorem p328283 : Nat.Prime 328283 := by norm_num
private theorem p335519 : Nat.Prime 335519 := by norm_num
private theorem p337919 : Nat.Prime 337919 := by norm_num
private theorem p348671 : Nat.Prime 348671 := by norm_num
private theorem p374879 : Nat.Prime 374879 := by norm_num
private theorem p384143 : Nat.Prime 384143 := by norm_num
private theorem p391103 : Nat.Prime 391103 := by norm_num
private theorem p405239 : Nat.Prime 405239 := by norm_num
private theorem p406559 : Nat.Prime 406559 := by norm_num
private theorem p410783 : Nat.Prime 410783 := by norm_num
private theorem p420779 : Nat.Prime 420779 := by norm_num
private theorem p444527 : Nat.Prime 444527 := by norm_num
private theorem p452159 : Nat.Prime 452159 := by norm_num
private theorem p459047 : Nat.Prime 459047 := by norm_num
private theorem p469367 : Nat.Prime 469367 := by norm_num
private theorem p495359 : Nat.Prime 495359 := by norm_num
private theorem p502919 : Nat.Prime 502919 := by norm_num
private theorem p587063 : Nat.Prime 587063 := by norm_num
private theorem p594359 : Nat.Prime 594359 := by norm_num
private theorem p680399 : Nat.Prime 680399 := by norm_num
private theorem p684287 : Nat.Prime 684287 := by norm_num
private theorem p691199 : Nat.Prime 691199 := by norm_num
private theorem p692663 : Nat.Prime 692663 := by norm_num
private theorem p720023 : Nat.Prime 720023 := by norm_num
private theorem p755399 : Nat.Prime 755399 := by norm_num
private theorem p803399 : Nat.Prime 803399 := by norm_num
private theorem p824951 : Nat.Prime 824951 := by norm_num
private theorem p864959 : Nat.Prime 864959 := by norm_num
private theorem p1084823 : Nat.Prime 1084823 := by norm_num
private theorem p1124639 : Nat.Prime 1124639 := by norm_num
private theorem p1335023 : Nat.Prime 1335023 := by norm_num
private theorem p1424399 : Nat.Prime 1424399 := by norm_num
private theorem p1432679 : Nat.Prime 1432679 := by norm_num

-- Each subsequent step is either a prime fixed point or links back to a proved orbit.
private theorem b1432679 : Bounded 1432679 := stop p1432679
private theorem b1424399 : Bounded 1424399 := stop p1424399
private theorem b1417079 : Bounded 1417079 := back (combine p199 1 (primeVal p7121) rfl) b1424399 rfl rfl
private theorem b1413287 : Bounded 1413287 := back (combine p419 1 (primeVal p3373) rfl) b1417079 rfl rfl
private theorem b1410863 : Bounded 1410863 := back (combine p971 1 (primeVal p1453) rfl) b1413287 rfl rfl
private theorem b1335023 : Bounded 1335023 := stop p1335023
private theorem b1313279 : Bounded 1313279 := back (combine p11 1 (primeVal p119389) rfl) b1432679 rfl rfl
private theorem b1260839 : Bounded 1260839 := back (combine p17 1 (primeVal p74167) rfl) b1335023 rfl rfl
private theorem b1146959 : Bounded 1146959 := back (combine p11 2 (primeVal p9479) rfl) b1260839 rfl rfl
private theorem b1124639 : Bounded 1124639 := stop p1124639
private theorem b1084823 : Bounded 1084823 := stop p1084823
private theorem b1056239 : Bounded 1056239 := back (combine p37 1 (primeVal p28547) rfl) b1084823 rfl rfl
private theorem b1013375 : Bounded 1013375 := back (combine p5 3 (combine p11 2 (primeVal p67) rfl) rfl) b1410863 rfl rfl
private theorem b992783 : Bounded 992783 := back (combine p11 1 (combine p17 1 (primeVal p5309) rfl) rfl) b1146959 rfl rfl
private theorem b970703 : Bounded 970703 := back (combine p31 1 (combine p173 1 (primeVal p181) rfl) rfl) b1013375 rfl rfl
private theorem b889295 : Bounded 889295 := back (combine p5 1 (combine p11 1 (combine p19 1 (combine p23 1 (primeVal p37) rfl) rfl) rfl) rfl) b1313279 rfl rfl
private theorem b884519 : Bounded 884519 := back (combine p193 1 (primeVal p4583) rfl) b889295 rfl rfl
private theorem b874415 : Bounded 874415 := back (combine p5 1 (combine p179 1 (primeVal p977) rfl) rfl) b1056239 rfl rfl
private theorem b869719 : Bounded 869719 := back (combine p59 1 (primeVal p14741) rfl) b884519 rfl rfl
private theorem b868679 : Bounded 868679 := back (combine p7 1 (primeVal p124097) rfl) b992783 rfl rfl
private theorem b864959 : Bounded 864959 := stop p864959
private theorem b862679 : Bounded 862679 := back (combine p479 1 (primeVal p1801) rfl) b864959 rfl rfl
private theorem b840191 : Bounded 840191 := back (combine p11 1 (combine p17 1 (primeVal p4493) rfl) rfl) b970703 rfl rfl
private theorem b839375 : Bounded 839375 := back (combine p5 4 (combine p17 1 (primeVal p79) rfl) rfl) b1124639 rfl rfl
private theorem b837959 : Bounded 837959 := back (combine p23 1 (primeVal p36433) rfl) b874415 rfl rfl
private theorem b824951 : Bounded 824951 := stop p824951
private theorem b803399 : Bounded 803399 := stop p803399
private theorem b768119 : Bounded 768119 := back (combine p11 1 (primeVal p69829) rfl) b837959 rfl rfl
private theorem b766319 : Bounded 766319 := back (combine p691 1 (primeVal p1109) rfl) b768119 rfl rfl
private theorem b755399 : Bounded 755399 := stop p755399
private theorem b736439 : Bounded 736439 := back (combine p11 1 (primeVal p66949) rfl) b803399 rfl rfl
private theorem b729119 : Bounded 729119 := back (combine p101 1 (primeVal p7219) rfl) b736439 rfl rfl
private theorem b720023 : Bounded 720023 := stop p720023
private theorem b715103 : Bounded 715103 := back (combine p19 1 (combine p61 1 (primeVal p617) rfl) rfl) b766319 rfl rfl
private theorem b701039 : Bounded 701039 := back (combine p37 1 (primeVal p18947) rfl) b720023 rfl rfl
private theorem b699359 : Bounded 699359 := back (combine p761 1 (primeVal p919) rfl) b701039 rfl rfl
private theorem b697679 : Bounded 697679 := back (combine p751 1 (primeVal p929) rfl) b699359 rfl rfl
private theorem b694055 : Bounded 694055 := back (combine p5 1 (combine p127 1 (primeVal p1093) rfl) rfl) b840191 rfl rfl
private theorem b692663 : Bounded 692663 := stop p692663
private theorem b691199 : Bounded 691199 := stop p691199
private theorem b687455 : Bounded 687455 := back (combine p5 1 (primeVal p137491) rfl) b824951 rfl rfl
private theorem b685439 : Bounded 685439 := back (combine p433 1 (primeVal p1583) rfl) b687455 rfl rfl
private theorem b684287 : Bounded 684287 := stop p684287
private theorem b684095 : Bounded 684095 := back (combine p5 1 (combine p19 2 (primeVal p379) rfl) rfl) b868679 rfl rfl
private theorem b680399 : Bounded 680399 := stop p680399
private theorem b678239 : Bounded 678239 := back (combine p43 1 (primeVal p15773) rfl) b694055 rfl rfl
private theorem b675359 : Bounded 675359 := back (combine p17 1 (primeVal p39727) rfl) b715103 rfl rfl
private theorem b662687 : Bounded 662687 := back (combine p31 1 (primeVal p21377) rfl) b684095 rfl rfl
private theorem b652287 : Bounded 652287 := back (combine p3 1 (primeVal p217429) rfl) b869719 rfl rfl
private theorem b641135 : Bounded 641135 := back (combine p5 1 (combine p11 1 (primeVal p11657) rfl) rfl) b839375 rfl rfl
private theorem b629495 : Bounded 629495 := back (combine p5 1 (primeVal p125899) rfl) b755399 rfl rfl
private theorem b627647 : Bounded 627647 := back (combine p23 1 (combine p29 1 (primeVal p941) rfl) rfl) b678239 rfl rfl
private theorem b624623 : Bounded 624623 := back (combine p223 1 (primeVal p2801) rfl) b627647 rfl rfl
private theorem b622439 : Bounded 622439 := back (combine p337 1 (primeVal p1847) rfl) b624623 rfl rfl
private theorem b621071 : Bounded 621071 := back (combine p11 1 (combine p131 1 (primeVal p431) rfl) rfl) b684287 rfl rfl
private theorem b617343 : Bounded 617343 := back (combine p3 1 (combine p23 2 (primeVal p389) rfl) rfl) b862679 rfl rfl
private theorem b614399 : Bounded 614399 := back (combine p23 1 (primeVal p26713) rfl) b641135 rfl rfl
private theorem b594359 : Bounded 594359 := stop p594359
private theorem b587063 : Bounded 587063 := stop p587063
private theorem b581279 : Bounded 581279 := back (combine p23 1 (combine p127 1 (primeVal p199) rfl) rfl) b614399 rfl rfl
private theorem b579575 : Bounded 579575 := back (combine p5 2 (combine p97 1 (primeVal p239) rfl) rfl) b729119 rfl rfl
private theorem b570503 : Bounded 570503 := back (combine p17 1 (combine p37 1 (primeVal p907) rfl) rfl) b621071 rfl rfl
private theorem b566159 : Bounded 566159 := back (combine p11 2 (primeVal p4679) rfl) b622439 rfl rfl
private theorem b564623 : Bounded 564623 := back (combine p19 1 (primeVal p29717) rfl) b594359 rfl rfl
private theorem b563495 : Bounded 563495 := back (combine p5 1 (combine p251 1 (primeVal p449) rfl) rfl) b680399 rfl rfl
private theorem b558575 : Bounded 558575 := back (combine p5 2 (primeVal p22343) rfl) b692663 rfl rfl
private theorem b548639 : Bounded 548639 := back (combine p7 1 (combine p13 1 (primeVal p6029) rfl) rfl) b675359 rfl rfl
private theorem b532895 : Bounded 532895 := back (combine p5 1 (combine p11 1 (primeVal p9689) rfl) rfl) b697679 rfl rfl
private theorem b519479 : Bounded 519479 := back (combine p19 2 (primeVal p1439) rfl) b548639 rfl rfl
private theorem b516527 : Bounded 516527 := back (combine p11 1 (primeVal p46957) rfl) b563495 rfl rfl
private theorem b514415 : Bounded 514415 := back (combine p5 1 (combine p11 1 (combine p47 1 (primeVal p199) rfl) rfl) rfl) b691199 rfl rfl
private theorem b502919 : Bounded 502919 := stop p502919
private theorem b495383 : Bounded 495383 := back (combine p7 1 (primeVal p70769) rfl) b566159 rfl rfl
private theorem b495359 : Bounded 495359 := stop p495359
private theorem b492959 : Bounded 492959 := back (combine p23 1 (primeVal p21433) rfl) b514415 rfl rfl
private theorem b489215 : Bounded 489215 := back (combine p5 1 (primeVal p97843) rfl) b587063 rfl rfl
private theorem b485375 : Bounded 485375 := back (combine p5 3 (combine p11 1 (primeVal p353) rfl) rfl) b662687 rfl rfl
private theorem b484203 : Bounded 484203 := back (combine p3 1 (combine p103 1 (primeVal p1567) rfl) rfl) b652287 rfl rfl
private theorem b479519 : Bounded 479519 := back (combine p17 1 (combine p67 1 (primeVal p421) rfl) rfl) b516527 rfl rfl
private theorem b476159 : Bounded 476159 := back (combine p19 2 (primeVal p1319) rfl) b502919 rfl rfl
private theorem b475415 : Bounded 475415 := back (combine p5 1 (primeVal p95083) rfl) b570503 rfl rfl
private theorem b469367 : Bounded 469367 := stop p469367
private theorem b466943 : Bounded 466943 := back (combine p211 1 (primeVal p2213) rfl) b469367 rfl rfl
private theorem b466559 : Bounded 466559 := back (combine p53 1 (primeVal p8803) rfl) b475415 rfl rfl
private theorem b459047 : Bounded 459047 := stop p459047
private theorem b454175 : Bounded 454175 := back (combine p5 2 (combine p37 1 (primeVal p491) rfl) rfl) b579575 rfl rfl
private theorem b452159 : Bounded 452159 := stop p452159
private theorem b449903 : Bounded 449903 := back (combine p23 1 (combine p31 1 (primeVal p631) rfl) rfl) b485375 rfl rfl
private theorem b449423 : Bounded 449423 := back (combine p13 1 (combine p181 1 (primeVal p191) rfl) rfl) b489215 rfl rfl
private theorem b448559 : Bounded 448559 := back (combine p617 1 (primeVal p727) rfl) b449903 rfl rfl
private theorem b444527 : Bounded 444527 := stop p444527
private theorem b442259 : Bounded 442259 := back (combine p71 1 (primeVal p6229) rfl) b448559 rfl rfl
private theorem b439535 : Bounded 439535 := back (combine p5 1 (combine p17 1 (primeVal p5171) rfl) rfl) b558575 rfl rfl
private theorem b439295 : Bounded 439295 := back (combine p5 1 (combine p103 1 (primeVal p853) rfl) rfl) b532895 rfl rfl
private theorem b431255 : Bounded 431255 := back (combine p5 1 (combine p11 1 (primeVal p7841) rfl) rfl) b564623 rfl rfl
private theorem b424439 : Bounded 424439 := back (combine p17 1 (primeVal p24967) rfl) b449423 rfl rfl
private theorem b423815 : Bounded 423815 := back (combine p5 1 (combine p7 1 (primeVal p12109) rfl) rfl) b581279 rfl rfl
private theorem b421199 : Bounded 421199 := back (combine p23 1 (primeVal p18313) rfl) b439535 rfl rfl
private theorem b420779 : Bounded 420779 := stop p420779
private theorem b420359 : Bounded 420359 := back (combine p17 1 (combine p79 1 (primeVal p313) rfl) rfl) b452159 rfl rfl
private theorem b419063 : Bounded 419063 := back (combine p619 1 (primeVal p677) rfl) b420359 rfl rfl
private theorem b416759 : Bounded 416759 := back (combine p7 1 (combine p29 1 (primeVal p2053) rfl) rfl) b492959 rfl rfl
private theorem b414719 : Bounded 414719 := back (combine p229 1 (primeVal p1811) rfl) b416759 rfl rfl
private theorem b413519 : Bounded 413519 := back (combine p61 1 (primeVal p6779) rfl) b420359 rfl rfl
private theorem b413423 : Bounded 413423 := back (combine p17 1 (combine p83 1 (primeVal p293) rfl) rfl) b444527 rfl rfl
private theorem b410783 : Bounded 410783 := stop p410783
private theorem b407999 : Bounded 407999 := back (combine p37 1 (primeVal p11027) rfl) b419063 rfl rfl
private theorem b406559 : Bounded 406559 := stop p406559
private theorem b405239 : Bounded 405239 := stop p405239
private theorem b403199 : Bounded 403199 := back (combine p19 1 (primeVal p21221) rfl) b424439 rfl rfl
private theorem b401759 : Bounded 401759 := back (combine p41 2 (primeVal p239) rfl) b413519 rfl rfl
private theorem b400439 : Bounded 400439 := back (combine p13 1 (primeVal p30803) rfl) b431255 rfl rfl
private theorem b396747 : Bounded 396747 := back (combine p3 2 (combine p13 1 (primeVal p3391) rfl) rfl) b617343 rfl rfl
private theorem b391103 : Bounded 391103 := stop p391103
private theorem b388487 : Bounded 388487 := back (combine p11 1 (primeVal p35317) rfl) b423815 rfl rfl
private theorem b388079 : Bounded 388079 := back (combine p23 1 (combine p47 1 (primeVal p359) rfl) rfl) b414719 rfl rfl
private theorem b386687 : Bounded 386687 := back (combine p7 1 (combine p37 1 (primeVal p1493) rfl) rfl) b454175 rfl rfl
private theorem b384143 : Bounded 384143 := stop p384143
private theorem b382535 : Bounded 382535 := back (combine p5 1 (primeVal p76507) rfl) b459047 rfl rfl
private theorem b381311 : Bounded 381311 := back (combine p7 1 (combine p19 1 (combine p47 1 (primeVal p61) rfl) rfl) rfl) b476159 rfl rfl
private theorem b380399 : Bounded 380399 := back (combine p19 1 (primeVal p20021) rfl) b400439 rfl rfl
private theorem b378887 : Bounded 378887 := back (combine p107 1 (primeVal p3541) rfl) b382535 rfl rfl
private theorem b374879 : Bounded 374879 := stop p374879
private theorem b371519 : Bounded 371519 := back (combine p23 1 (combine p29 1 (primeVal p557) rfl) rfl) b401759 rfl rfl
private theorem b369359 : Bounded 369359 := back (combine p17 1 (primeVal p21727) rfl) b391103 rfl rfl
private theorem b368207 : Bounded 368207 := back (combine p7 1 (combine p23 1 (primeVal p2287) rfl) rfl) b439295 rfl rfl
private theorem b367763 : Bounded 367763 := back (combine p11 1 (combine p67 1 (primeVal p499) rfl) rfl) b407999 rfl rfl
private theorem b363023 : Bounded 363023 := back (combine p71 1 (primeVal p5113) rfl) b368207 rfl rfl
private theorem b361823 : Bounded 361823 := back (combine p7 1 (combine p11 1 (combine p37 1 (primeVal p127) rfl) rfl) rfl) b466943 rfl rfl
private theorem b358049 : Bounded 358049 := back (combine p37 1 (primeVal p9677) rfl) b367763 rfl rfl
private theorem b357911 : Bounded 357911 := back (pp p71 3) b363023 rfl rfl
private theorem b357335 : Bounded 357335 := back (combine p5 1 (combine p11 1 (combine p73 1 (primeVal p89) rfl) rfl) rfl) b479519 rfl rfl
private theorem b348671 : Bounded 348671 := stop p348671
private theorem b347303 : Bounded 347303 := back (combine p11 1 (primeVal p31573) rfl) b378887 rfl rfl
private theorem b345959 : Bounded 345959 := back (combine p347 1 (primeVal p997) rfl) b347303 rfl rfl
private theorem b337919 : Bounded 337919 := stop p337919
private theorem b336119 : Bounded 336119 := back (combine p7 1 (primeVal p48017) rfl) b384143 rfl rfl
private theorem b335519 : Bounded 335519 := stop p335519
private theorem b334367 : Bounded 334367 := back (combine p11 1 (combine p113 1 (primeVal p269) rfl) rfl) b369359 rfl rfl
private theorem b331799 : Bounded 331799 := back (combine p13 1 (primeVal p25523) rfl) b357335 rfl rfl
private theorem b331703 : Bounded 331703 := back (combine p89 1 (primeVal p3727) rfl) b335519 rfl rfl
private theorem b328283 : Bounded 328283 := stop p328283
private theorem b326759 : Bounded 326759 := back (combine p67 1 (primeVal p4877) rfl) b331703 rfl rfl
private theorem b326429 : Bounded 326429 := back (combine p197 1 (primeVal p1657) rfl) b328283 rfl rfl
private theorem b323735 : Bounded 323735 := back (combine p5 1 (primeVal p64747) rfl) b388487 rfl rfl
private theorem b321359 : Bounded 321359 := stop p321359
private theorem b320711 : Bounded 320711 := back (combine p29 1 (primeVal p11059) rfl) b331799 rfl rfl
private theorem b319799 : Bounded 319799 := back (combine p83 1 (primeVal p3853) rfl) b323735 rfl rfl
private theorem b319031 : Bounded 319031 := stop p319031
private theorem b317519 : Bounded 317519 := back (combine p149 1 (primeVal p2131) rfl) b319799 rfl rfl
private theorem b317015 : Bounded 317015 := back (combine p5 1 (combine p19 1 (combine p47 1 (primeVal p71) rfl) rfl) rfl) b414719 rfl rfl
private theorem b315755 : Bounded 315755 := back (combine p5 1 (combine p11 1 (primeVal p5741) rfl) rfl) b413423 rfl rfl
private theorem b315527 : Bounded 315527 := stop p315527
private theorem b314742 : Bounded 314742 := back (combine p2 1 (combine p3 1 (primeVal p52457) rfl) rfl) b629495 rfl rfl
private theorem b312911 : Bounded 312911 := back (combine p19 1 (combine p43 1 (primeVal p383) rfl) rfl) b337919 rfl rfl
private theorem b310079 : Bounded 310079 := back (combine p7 1 (combine p11 1 (primeVal p4027) rfl) rfl) b386687 rfl rfl
private theorem b309287 : Bounded 309287 := back (combine p11 1 (combine p31 1 (primeVal p907) rfl) rfl) b348671 rfl rfl
private theorem b304655 : Bounded 304655 := back (combine p5 1 (combine p13 1 (combine p43 1 (primeVal p109) rfl) rfl) rfl) b406559 rfl rfl
private theorem b303407 : Bounded 303407 := back (combine p13 1 (primeVal p23339) rfl) b326759 rfl rfl
private theorem b303239 : Bounded 303239 := back (combine p263 1 (primeVal p1153) rfl) b304655 rfl rfl
private theorem b302399 : Bounded 302399 := stop p302399
private theorem b302063 : Bounded 302063 := back (combine p379 1 (primeVal p797) rfl) b303239 rfl rfl
private theorem b301055 : Bounded 301055 := back (combine p5 1 (combine p19 1 (primeVal p3169) rfl) rfl) b380399 rfl rfl
private theorem b298255 : Bounded 298255 := back (combine p5 1 (primeVal p59651) rfl) b357911 rfl rfl
private theorem b297359 : Bounded 297359 := stop p297359
private theorem b296519 : Bounded 296519 := stop p296519
private theorem b293327 : Bounded 293327 := back (combine p47 1 (pp p79 2) rfl) b303407 rfl rfl
private theorem b293159 : Bounded 293159 := back (combine p71 1 (primeVal p4129) rfl) b297359 rfl rfl
private theorem b289439 : Bounded 289439 := stop p289439
private theorem b289223 : Bounded 289223 := back (combine p11 1 (primeVal p26293) rfl) b315527 rfl rfl
private theorem b287183 : Bounded 287183 := back (combine p13 1 (primeVal p22091) rfl) b309287 rfl rfl
private theorem b286607 : Bounded 286607 := back (combine p29 1 (primeVal p9883) rfl) b296519 rfl rfl
private theorem b286439 : Bounded 286439 := back (combine p107 1 (primeVal p2677) rfl) b289223 rfl rfl
private theorem b282239 : Bounded 282239 := stop p282239
private theorem b281183 : Bounded 281183 := back (combine p7 1 (primeVal p40169) rfl) b321359 rfl rfl
private theorem b280607 : Bounded 280607 := stop p280607
private theorem b279743 : Bounded 279743 := back (combine p41 1 (primeVal p6823) rfl) b286607 rfl rfl
private theorem b275279 : Bounded 275279 := back (combine p47 1 (primeVal p5857) rfl) b281183 rfl rfl
private theorem b274199 : Bounded 274199 := stop p274199
private theorem b273791 : Bounded 273791 := back (combine p7 1 (primeVal p39113) rfl) b312911 rfl rfl
private theorem b272975 : Bounded 272975 := back (combine p5 2 (combine p61 1 (primeVal p179) rfl) rfl) b345959 rfl rfl
private theorem b272423 : Bounded 272423 := stop p272423
private theorem b268271 : Bounded 268271 := stop p268271
private theorem b266759 : Bounded 266759 := stop p266759
private theorem b265679 : Bounded 265679 := back (combine p379 1 (primeVal p701) rfl) b266759 rfl rfl
private theorem b263795 : Bounded 263795 := back (combine p5 1 (combine p7 1 (primeVal p7537) rfl) rfl) b361823 rfl rfl
private theorem b263519 : Bounded 263519 := stop p263519
private theorem b260471 : Bounded 260471 := back (combine p19 1 (primeVal p13709) rfl) b274199 rfl rfl
private theorem b259895 : Bounded 259895 := back (combine p5 1 (combine p59 1 (primeVal p881) rfl) rfl) b317519 rfl rfl
private theorem b258719 : Bounded 258719 := back (combine p293 1 (primeVal p883) rfl) b259895 rfl rfl
private theorem b258395 : Bounded 258395 := back (combine p5 1 (primeVal p51679) rfl) b310079 rfl rfl
private theorem b254890 : Bounded 254890 := back (combine p2 1 (combine p5 1 (combine p71 1 (primeVal p359) rfl) rfl) rfl) b466559 rfl rfl
private theorem b251279 : Bounded 251279 := back (combine p7 1 (primeVal p35897) rfl) b287183 rfl rfl
private theorem b249287 : Bounded 249287 := stop p249287
private theorem b248399 : Bounded 248399 := back (combine p89 1 (primeVal p2791) rfl) b251279 rfl rfl
private theorem b247686 : Bounded 247686 := back (combine p2 1 (combine p3 1 (primeVal p41281) rfl) rfl) b495383 rfl rfl
private theorem b244295 : Bounded 244295 := back (combine p5 1 (primeVal p48859) rfl) b293159 rfl rfl
private theorem b241919 : Bounded 241919 := stop p241919
private theorem b239903 : Bounded 239903 := back (combine p127 1 (primeVal p1889) rfl) b241919 rfl rfl
private theorem b238751 : Bounded 238751 := back (combine p271 1 (primeVal p881) rfl) b239903 rfl rfl
private theorem b237180 : Bounded 237180 := back (combine p2 2 (combine p3 1 (combine p5 1 (combine p59 1 (primeVal p67) rfl) rfl) rfl) rfl) b685439 rfl rfl
private theorem b235979 : Bounded 235979 := stop p235979
private theorem b234731 : Bounded 234731 := back (combine p7 1 (primeVal p33533) rfl) b268271 rfl rfl
private theorem b233015 : Bounded 233015 := back (combine p5 1 (combine p29 1 (primeVal p1607) rfl) rfl) b289439 rfl rfl
private theorem b230315 : Bounded 230315 := back (combine p5 1 (combine p73 1 (primeVal p631) rfl) rfl) b280607 rfl rfl
private theorem b229823 : Bounded 229823 := back (combine p11 1 (combine p17 1 (primeVal p1229) rfl) rfl) b265679 rfl rfl
private theorem b228503 : Bounded 228503 := back (combine p11 1 (primeVal p20773) rfl) b249287 rfl rfl
private theorem b228095 : Bounded 228095 := back (combine p5 1 (combine p7 4 (primeVal p19) rfl) rfl) b336119 rfl rfl
private theorem b227015 : Bounded 227015 := back (combine p5 1 (primeVal p45403) rfl) b272423 rfl rfl
private theorem b226847 : Bounded 226847 := back (combine p37 1 (primeVal p6131) rfl) b233015 rfl rfl
private theorem b225935 : Bounded 225935 := back (combine p5 1 (combine p73 1 (primeVal p619) rfl) rfl) b275279 rfl rfl
private theorem b224408 : Bounded 224408 := back (combine p2 3 (primeVal p28051) rfl) b420779 rfl rfl
private theorem b224069 : Bounded 224069 := stop p224069
private theorem b224015 : Bounded 224015 := back (combine p5 1 (combine p11 1 (primeVal p4073) rfl) rfl) b293327 rfl rfl
private theorem b223559 : Bounded 223559 := back (combine p7 1 (combine p109 1 (primeVal p293) rfl) rfl) b258719 rfl rfl
private theorem b222858 : Bounded 222858 := back (combine p2 1 (combine p3 3 (primeVal p4127) rfl) rfl) b495359 rfl rfl
private theorem b222095 : Bounded 222095 := back (combine p5 1 (combine p43 1 (primeVal p1033) rfl) rfl) b272975 rfl rfl
private theorem b221759 : Bounded 221759 := back (combine p103 1 (primeVal p2153) rfl) b224015 rfl rfl
private theorem b220775 : Bounded 220775 := back (combine p5 2 (primeVal p8831) rfl) b273791 rfl rfl
private theorem b219647 : Bounded 219647 := stop p219647
private theorem b219582 : Bounded 219582 := back (combine p2 1 (combine p3 2 (combine p11 1 (primeVal p1109) rfl) rfl) rfl) b519479 rfl rfl
private theorem b217055 : Bounded 217055 := back (combine p5 1 (primeVal p43411) rfl) b260471 rfl rfl
private theorem b216719 : Bounded 216719 := stop p216719
private theorem b213806 : Bounded 213806 := back (combine p2 1 (primeVal p106903) rfl) b320711 rfl rfl
private theorem b212975 : Bounded 212975 := back (combine p5 2 (combine p7 1 (primeVal p1217) rfl) rfl) b302063 rfl rfl
private theorem b211847 : Bounded 211847 := back (combine p41 1 (primeVal p5167) rfl) b217055 rfl rfl
private theorem b210503 : Bounded 210503 := back (combine p181 1 (primeVal p1163) rfl) b211847 rfl rfl
private theorem b209159 : Bounded 209159 := stop p209159
private theorem b205932 : Bounded 205932 := back (combine p2 2 (combine p3 1 (pp p131 2) rfl) rfl) b484203 rfl rfl
private theorem b205451 : Bounded 205451 := back (combine p41 1 (primeVal p5011) rfl) b210503 rfl rfl
private theorem b205391 : Bounded 205391 := stop p205391
private theorem b205386 : Bounded 205386 := back (combine p2 1 (combine p3 1 (primeVal p34231) rfl) rfl) b410783 rfl rfl
private theorem b204341 : Bounded 204341 := back (combine p233 1 (primeVal p877) rfl) b205451 rfl rfl
private theorem b203663 : Bounded 203663 := stop p203663
private theorem b202367 : Bounded 202367 := back (combine p11 1 (primeVal p18397) rfl) b220775 rfl rfl
private theorem b197183 : Bounded 197183 := back (combine p7 1 (combine p17 1 (primeVal p1657) rfl) rfl) b238751 rfl rfl
private theorem b196991 : Bounded 196991 := stop p196991
private theorem b195839 : Bounded 195839 := back (combine p7 1 (combine p101 1 (primeVal p277) rfl) rfl) b226847 rfl rfl
private theorem b194711 : Bounded 194711 := back (combine p11 1 (combine p31 1 (primeVal p571) rfl) rfl) b219647 rfl rfl
private theorem b194207 : Bounded 194207 := back (combine p13 1 (primeVal p14939) rfl) b209159 rfl rfl
private theorem b193871 : Bounded 193871 := stop p193871
private theorem b191519 : Bounded 191519 := stop p191519
private theorem b190415 : Bounded 190415 := back (combine p5 1 (primeVal p38083) rfl) b228503 rfl rfl
private theorem b189695 : Bounded 189695 := back (combine p5 1 (combine p11 1 (primeVal p3449) rfl) rfl) b248399 rfl rfl
private theorem b189006 : Bounded 189006 := back (combine p2 1 (combine p3 1 (combine p17 2 (primeVal p109) rfl) rfl) rfl) b405239 rfl rfl
private theorem b187919 : Bounded 187919 := back (combine p113 1 (primeVal p1663) rfl) b189695 rfl rfl
private theorem b182423 : Bounded 182423 := stop p182423
private theorem b182159 : Bounded 182159 := stop p182159
private theorem b180911 : Bounded 180911 := back (combine p131 1 (primeVal p1381) rfl) b182423 rfl rfl
private theorem b180791 : Bounded 180791 := back (combine p13 1 (primeVal p13907) rfl) b194711 rfl rfl
private theorem b179711 : Bounded 179711 := back (combine p7 1 (primeVal p25673) rfl) b205391 rfl rfl
private theorem b178688 : Bounded 178688 := back (combine p2 9 (primeVal p349) rfl) b358049 rfl rfl
private theorem b178199 : Bounded 178199 := back (combine p7 1 (primeVal p25457) rfl) b203663 rfl rfl
private theorem b176471 : Bounded 176471 := back (combine p109 1 (primeVal p1619) rfl) b178199 rfl rfl
private theorem b175862 : Bounded 175862 := back (combine p2 1 (primeVal p87931) rfl) b263795 rfl rfl
private theorem b175349 : Bounded 175349 := stop p175349
private theorem b173351 : Bounded 173351 := back (combine p23 1 (primeVal p7537) rfl) b180911 rfl rfl
private theorem b173207 : Bounded 173207 := stop p173207
private theorem b172799 : Bounded 172799 := back (combine p11 1 (combine p23 1 (primeVal p683) rfl) rfl) b196991 rfl rfl
private theorem b172535 : Bounded 172535 := back (combine p5 1 (combine p11 1 (primeVal p3137) rfl) rfl) b225935 rfl rfl
private theorem b172262 : Bounded 172262 := back (combine p2 1 (primeVal p86131) rfl) b258395 rfl rfl
private theorem b171863 : Bounded 171863 := stop p171863
private theorem b171479 : Bounded 171479 := back (combine p7 1 (combine p11 1 (combine p17 1 (primeVal p131) rfl) rfl) rfl) b228095 rfl rfl
private theorem b171287 : Bounded 171287 := back (combine p157 1 (primeVal p1091) rfl) b172535 rfl rfl
private theorem b171071 : Bounded 171071 := back (combine p17 1 (combine p29 1 (primeVal p347) rfl) rfl) b187919 rfl rfl
private theorem b170372 : Bounded 170372 := back (combine p2 2 (combine p191 1 (primeVal p223) rfl) rfl) b301055 rfl rfl
private theorem b168623 : Bounded 168623 := back (combine p7 1 (combine p13 1 (combine p17 1 (primeVal p109) rfl) rfl) rfl) b221759 rfl rfl
private theorem b167492 : Bounded 167492 := back (combine p2 2 (combine p13 1 (primeVal p3221) rfl) rfl) b315755 rfl rfl
private theorem b167399 : Bounded 167399 := back (combine p17 1 (combine p43 1 (primeVal p229) rfl) rfl) b182159 rfl rfl
private theorem b166823 : Bounded 166823 := stop p166823
private theorem b166607 : Bounded 166607 := back (combine p7 1 (primeVal p23801) rfl) b190415 rfl rfl
private theorem b165599 : Bounded 165599 := back (combine p7 1 (combine p41 1 (primeVal p577) rfl) rfl) b194207 rfl rfl
private theorem b164879 : Bounded 164879 := back (combine p11 1 (combine p13 1 (primeVal p1153) rfl) rfl) b193871 rfl rfl
private theorem b164639 : Bounded 164639 := back (combine p61 1 (primeVal p2699) rfl) b167399 rfl rfl
private theorem b162659 : Bounded 162659 := back (combine p7 1 (combine p19 1 (primeVal p1223) rfl) rfl) b195839 rfl rfl
private theorem b162359 : Bounded 162359 := stop p162359
private theorem b161159 : Bounded 161159 := stop p161159
private theorem b160796 : Bounded 160796 := back (combine p2 2 (combine p61 1 (primeVal p659) rfl) rfl) b286439 rfl rfl
private theorem b160343 : Bounded 160343 := stop p160343
private theorem b159983 : Bounded 159983 := back (combine p157 1 (primeVal p1019) rfl) b161159 rfl rfl
private theorem b159311 : Bounded 159311 := stop p159311
private theorem b158502 : Bounded 158502 := back (combine p2 1 (combine p3 1 (primeVal p26417) rfl) rfl) b317015 rfl rfl
private theorem b157919 : Bounded 157919 := back (combine p67 1 (primeVal p2357) rfl) b160343 rfl rfl
private theorem b156876 : Bounded 156876 := back (combine p2 2 (combine p3 1 (combine p17 1 (primeVal p769) rfl) rfl) rfl) b388079 rfl rfl
private theorem b156792 : Bounded 156792 := back (combine p2 3 (combine p3 1 (combine p47 1 (primeVal p139) rfl) rfl) rfl) b403199 rfl rfl
private theorem b156456 : Bounded 156456 := back (combine p2 3 (combine p3 2 (combine p41 1 (primeVal p53) rfl) rfl) rfl) b442259 rfl rfl
private theorem b155663 : Bounded 155663 := stop p155663
private theorem b155519 : Bounded 155519 := back (combine p7 1 (combine p13 1 (primeVal p1709) rfl) rfl) b191519 rfl rfl
private theorem b155000 : Bounded 155000 := back (combine p2 3 (combine p5 4 (primeVal p31) rfl) rfl) b374879 rfl rfl
private theorem b154439 : Bounded 154439 := stop p154439
private theorem b154223 : Bounded 154223 := back (combine p19 1 (primeVal p8117) rfl) b162359 rfl rfl
private theorem b153542 : Bounded 153542 := back (combine p2 1 (primeVal p76771) rfl) b230315 rfl rfl
private theorem b152018 : Bounded 152018 := back (combine p2 1 (combine p29 1 (primeVal p2621) rfl) rfl) b235979 rfl rfl
private theorem b151631 : Bounded 151631 := stop p151631
private theorem b151079 : Bounded 151079 := back (combine p17 1 (primeVal p8887) rfl) b159983 rfl rfl
private theorem b146999 : Bounded 146999 := back (combine p17 1 (primeVal p8647) rfl) b155663 rfl rfl
private theorem b146231 : Bounded 146231 := back (combine p349 1 (primeVal p419) rfl) b146999 rfl rfl
private theorem b145139 : Bounded 145139 := stop p145139
private theorem b144383 : Bounded 144383 := stop p144383
private theorem b144377 : Bounded 144377 := back (combine p353 1 (primeVal p409) rfl) b145139 rfl rfl
private theorem b144335 : Bounded 144335 := back (combine p5 1 (primeVal p28867) rfl) b173207 rfl rfl
private theorem b143879 : Bounded 143879 := stop p143879
private theorem b143471 : Bounded 143471 := back (combine p53 1 (primeVal p2707) rfl) b146231 rfl rfl
private theorem b143399 : Bounded 143399 := back (combine p193 1 (primeVal p743) rfl) b144335 rfl rfl
private theorem b142895 : Bounded 142895 := back (combine p5 1 (primeVal p28579) rfl) b171479 rfl rfl
private theorem b142463 : Bounded 142463 := back (combine p109 1 (primeVal p1307) rfl) b143879 rfl rfl
private theorem b142295 : Bounded 142295 := back (combine p5 1 (combine p149 1 (primeVal p191) rfl) rfl) b172799 rfl rfl
private theorem b142127 : Bounded 142127 := back (combine p311 1 (primeVal p457) rfl) b142895 rfl rfl
private theorem b141266 : Bounded 141266 := back (combine p2 1 (combine p23 1 (combine p37 1 (primeVal p83) rfl) rfl) rfl) b229823 rfl rfl
private theorem b140951 : Bounded 140951 := back (combine p59 1 (primeVal p2389) rfl) b143399 rfl rfl
private theorem b139775 : Bounded 139775 := back (combine p5 2 (primeVal p5591) rfl) b173351 rfl rfl
private theorem b139391 : Bounded 139391 := back (combine p7 1 (primeVal p19913) rfl) b159311 rfl rfl
private theorem b138810 : Bounded 138810 := back (combine p2 1 (combine p3 1 (combine p5 1 (combine p7 1 (primeVal p661) rfl) rfl) rfl) rfl) b381311 rfl rfl
private theorem b138479 : Bounded 138479 := back (combine p11 1 (primeVal p12589) rfl) b151079 rfl rfl
private theorem b138239 : Bounded 138239 := stop p138239
private theorem b137375 : Bounded 137375 := back (combine p5 3 (combine p7 1 (primeVal p157) rfl) rfl) b197183 rfl rfl
private theorem b136919 : Bounded 136919 := back (combine p23 1 (primeVal p5953) rfl) b142895 rfl rfl
private theorem b136716 : Bounded 136716 := back (combine p2 2 (combine p3 1 (primeVal p11393) rfl) rfl) b319031 rfl rfl
private theorem b136226 : Bounded 136226 := back (combine p2 1 (primeVal p68113) rfl) b204341 rfl rfl
private theorem b135545 : Bounded 135545 := back (combine p5 1 (primeVal p27109) rfl) b162659 rfl rfl
private theorem b134999 : Bounded 134999 := stop p134999
private theorem b133319 : Bounded 133319 := stop p133319
private theorem b132348 : Bounded 132348 := back (combine p2 2 (combine p3 1 (combine p41 1 (primeVal p269) rfl) rfl) rfl) b317519 rfl rfl
private theorem b132119 : Bounded 132119 := back (combine p13 1 (primeVal p10163) rfl) b142295 rfl rfl
private theorem b131207 : Bounded 131207 := back (combine p179 1 (primeVal p733) rfl) b132119 rfl rfl
private theorem b131070 : Bounded 131070 := back (combine p2 1 (combine p3 1 (combine p5 1 (combine p17 1 (primeVal p257) rfl) rfl) rfl) rfl) b334367 rfl rfl
private theorem b131039 : Bounded 131039 := back (combine p59 1 (primeVal p2221) rfl) b133319 rfl rfl
private theorem b130871 : Bounded 130871 := back (combine p13 1 (primeVal p10067) rfl) b140951 rfl rfl
private theorem b128036 : Bounded 128036 := back (combine p2 2 (primeVal p32009) rfl) b224069 rfl rfl
private theorem b127812 : Bounded 127812 := back (combine p2 2 (combine p3 1 (primeVal p10651) rfl) rfl) b298255 rfl rfl
private theorem b126935 : Bounded 126935 := back (combine p5 1 (combine p53 1 (primeVal p479) rfl) rfl) b155519 rfl rfl
private theorem b126110 : Bounded 126110 := back (combine p2 1 (combine p5 1 (primeVal p12611) rfl) rfl) b227015 rfl rfl
private theorem b125999 : Bounded 125999 := back (combine p163 1 (primeVal p773) rfl) b126935 rfl rfl
private theorem b124655 : Bounded 124655 := back (combine p5 1 (combine p107 1 (primeVal p233) rfl) rfl) b151631 rfl rfl
private theorem b123983 : Bounded 123983 := stop p123983
private theorem b123720 : Bounded 123720 := back (combine p2 3 (combine p3 1 (combine p5 1 (primeVal p1031) rfl) rfl) rfl) b371519 rfl rfl
private theorem b122495 : Bounded 122495 := back (combine p5 1 (primeVal p24499) rfl) b146999 rfl rfl
private theorem b122492 : Bounded 122492 := back (combine p2 2 (combine p113 1 (primeVal p271) rfl) rfl) b217055 rfl rfl
private theorem b121295 : Bounded 121295 := back (combine p5 1 (combine p17 1 (primeVal p1427) rfl) rfl) b154223 rfl rfl
private theorem b121050 : Bounded 121050 := back (combine p2 1 (combine p3 2 (combine p5 2 (primeVal p269) rfl) rfl) rfl) b326429 rfl rfl
private theorem b120911 : Bounded 120911 := back (combine p7 1 (combine p23 1 (primeVal p751) rfl) rfl) b144383 rfl rfl
private theorem b120407 : Bounded 120407 := back (combine p7 1 (combine p103 1 (primeVal p167) rfl) rfl) b139775 rfl rfl
private theorem b120119 : Bounded 120119 := back (combine p113 1 (primeVal p1063) rfl) b121295 rfl rfl
private theorem b120000 : Bounded 120000 := back (combine p2 6 (combine p3 1 (pp p5 4) rfl) rfl) b396747 rfl rfl
private theorem b119543 : Bounded 119543 := back (combine p173 1 (primeVal p691) rfl) b120407 rfl rfl
private theorem b118271 : Bounded 118271 := back (combine p101 1 (primeVal p1171) rfl) b119543 rfl rfl
private theorem b117272 : Bounded 117272 := back (combine p2 3 (combine p107 1 (primeVal p137) rfl) rfl) b223559 rfl rfl
private theorem b117215 : Bounded 117215 := back (combine p5 1 (combine p7 1 (combine p17 1 (primeVal p197) rfl) rfl) rfl) b171071 rfl rfl
private theorem b116678 : Bounded 116678 := back (combine p2 1 (combine p227 1 (primeVal p257) rfl) rfl) b176471 rfl rfl
private theorem b116280 : Bounded 116280 := back (combine p2 3 (combine p3 2 (combine p5 1 (combine p17 1 (primeVal p19) rfl) rfl) rfl) rfl) b421199 rfl rfl
private theorem b116087 : Bounded 116087 := back (combine p29 1 (primeVal p4003) rfl) b120119 rfl rfl
private theorem b115415 : Bounded 115415 := back (combine p5 1 (combine p41 1 (primeVal p563) rfl) rfl) b142127 rfl rfl
private theorem b113798 : Bounded 113798 := back (combine p2 1 (combine p17 1 (primeVal p3347) rfl) rfl) b180791 rfl rfl
private theorem b112734 : Bounded 112734 := back (combine p2 1 (combine p3 2 (primeVal p6263) rfl) rfl) b244295 rfl rfl
private theorem b112650 : Bounded 112650 := back (combine p2 1 (combine p3 1 (combine p5 2 (primeVal p751) rfl) rfl) rfl) b279743 rfl rfl
private theorem b112535 : Bounded 112535 := back (combine p5 1 (combine p71 1 (primeVal p317) rfl) rfl) b137375 rfl rfl
private theorem b112463 : Bounded 112463 := back (combine p13 1 (combine p41 1 (primeVal p211) rfl) rfl) b124655 rfl rfl
private theorem b110616 : Bounded 110616 := back (combine p2 3 (combine p3 1 (combine p11 1 (primeVal p419) rfl) rfl) rfl) b302399 rfl rfl
private theorem b110399 : Bounded 110399 := back (combine p53 1 (primeVal p2083) rfl) b112535 rfl rfl
private theorem b110279 : Bounded 110279 := back (combine p13 1 (combine p17 1 (primeVal p499) rfl) rfl) b125999 rfl rfl
private theorem b109770 : Bounded 109770 := back (combine p2 1 (combine p3 1 (combine p5 1 (primeVal p3659) rfl) rfl) rfl) b263519 rfl rfl
private theorem b109535 : Bounded 109535 := back (combine p5 1 (combine p19 1 (primeVal p1153) rfl) rfl) b138479 rfl rfl
private theorem b107783 : Bounded 107783 := back (combine p13 1 (primeVal p8291) rfl) b116087 rfl rfl
private theorem b107207 : Bounded 107207 := back (combine p47 1 (primeVal p2281) rfl) b109535 rfl rfl
private theorem b107159 : Bounded 107159 := back (combine p13 1 (primeVal p8243) rfl) b115415 rfl rfl
private theorem b106919 : Bounded 106919 := back (combine p31 1 (primeVal p3449) rfl) b110399 rfl rfl
private theorem b106679 : Bounded 106679 := back (combine p107 1 (primeVal p997) rfl) b107783 rfl rfl
private theorem b106482 : Bounded 106482 := back (combine p2 1 (combine p3 1 (primeVal p17747) rfl) rfl) b212975 rfl rfl
private theorem b106199 : Bounded 106199 := back (combine p17 1 (primeVal p6247) rfl) b112463 rfl rfl
private theorem b105839 : Bounded 105839 := back (combine p109 1 (primeVal p971) rfl) b106919 rfl rfl
private theorem b104447 : Bounded 104447 := back (combine p7 1 (combine p43 1 (primeVal p347) rfl) rfl) b122495 rfl rfl
private theorem b103559 : Bounded 103559 := back (combine p29 1 (primeVal p3571) rfl) b107159 rfl rfl
private theorem b102695 : Bounded 102695 := back (combine p5 1 (combine p19 1 (combine p23 1 (primeVal p47) rfl) rfl) rfl) b138239 rfl rfl
private theorem b100871 : Bounded 100871 := back (combine p19 1 (primeVal p5309) rfl) b106199 rfl rfl
private theorem b100863 : Bounded 100863 := back (combine p3 2 (combine p7 1 (primeVal p1601) rfl) rfl) b166607 rfl rfl
private theorem b100655 : Bounded 100655 := back (combine p5 1 (combine p41 1 (primeVal p491) rfl) rfl) b123983 rfl rfl
private theorem b100319 : Bounded 100319 := back (combine p43 1 (primeVal p2333) rfl) b102695 rfl rfl
private theorem b99186 : Bounded 99186 := back (combine p2 1 (combine p3 1 (combine p61 1 (primeVal p271) rfl) rfl) rfl) b202367 rfl rfl
private theorem b98951 : Bounded 98951 := back (combine p53 1 (primeVal p1867) rfl) b100871 rfl rfl
private theorem b98255 : Bounded 98255 := back (combine p5 1 (combine p43 1 (primeVal p457) rfl) rfl) b120911 rfl rfl
private theorem b94919 : Bounded 94919 := back (combine p11 1 (primeVal p8629) rfl) b103559 rfl rfl
private theorem b94106 : Bounded 94106 := back (combine p2 1 (combine p211 1 (primeVal p223) rfl) rfl) b142463 rfl rfl
private theorem b94079 : Bounded 94079 := stop p94079
private theorem b93599 : Bounded 93599 := back (combine p11 1 (combine p67 1 (primeVal p127) rfl) rfl) b104447 rfl rfl
private theorem b93512 : Bounded 93512 := back (combine p2 3 (primeVal p11689) rfl) b175349 rfl rfl
private theorem b91895 : Bounded 91895 := back (combine p5 1 (primeVal p18379) rfl) b110279 rfl rfl
private theorem b91799 : Bounded 91799 := back (combine p41 1 (primeVal p2239) rfl) b94079 rfl rfl
private theorem b90719 : Bounded 90719 := back (combine p83 1 (primeVal p1093) rfl) b91895 rfl rfl
private theorem b90599 : Bounded 90599 := stop p90599
private theorem b90362 : Bounded 90362 := back (combine p2 1 (primeVal p45181) rfl) b135545 rfl rfl
private theorem b90180 : Bounded 90180 := back (combine p2 2 (combine p3 3 (combine p5 1 (primeVal p167) rfl) rfl) rfl) b282239 rfl rfl
private theorem b90047 : Bounded 90047 := back (combine p53 1 (primeVal p1699) rfl) b91799 rfl rfl
private theorem b90000 : Bounded 90000 := back (combine p2 4 (combine p3 2 (pp p5 4) rfl) rfl) b314742 rfl rfl
private theorem b89423 : Bounded 89423 := back (combine p223 1 (primeVal p401) rfl) b90047 rfl rfl
private theorem b89375 : Bounded 89375 := back (combine p5 4 (combine p11 1 (primeVal p13) rfl) rfl) b131207 rfl rfl
private theorem b88804 : Bounded 88804 := back (combine p2 2 (pp p149 2) rfl) b156456 rfl rfl
private theorem b88752 : Bounded 88752 := back (combine p2 4 (combine p3 1 (pp p43 2) rfl) rfl) b234731 rfl rfl
private theorem b88127 : Bounded 88127 := back (combine p13 1 (primeVal p6779) rfl) b94919 rfl rfl
private theorem b87616 : Bounded 87616 := back (combine p2 6 (pp p37 2) rfl) b178688 rfl rfl
private theorem b87551 : Bounded 87551 := back (combine p29 1 (primeVal p3019) rfl) b90599 rfl rfl
private theorem b86830 : Bounded 86830 := back (combine p2 1 (combine p5 1 (combine p19 1 (primeVal p457) rfl) rfl) rfl) b164879 rfl rfl
private theorem b86741 : Bounded 86741 := back (combine p127 1 (primeVal p683) rfl) b87551 rfl rfl
private theorem b86436 : Bounded 86436 := back (combine p2 2 (combine p3 2 (pp p7 4) rfl) rfl) b254890 rfl rfl
private theorem b86111 : Bounded 86111 := stop p86111
private theorem b85967 : Bounded 85967 := back (combine p7 1 (primeVal p12281) rfl) b98255 rfl rfl
private theorem b85343 : Bounded 85343 := back (combine p31 1 (primeVal p2753) rfl) b88127 rfl rfl
private theorem b85264 : Bounded 85264 := back (combine p2 4 (pp p73 2) rfl) b167492 rfl rfl
private theorem b84239 : Bounded 84239 := stop p84239
private theorem b84100 : Bounded 84100 := back (combine p2 2 (combine p5 2 (pp p29 2) rfl) rfl) b189006 rfl rfl
private theorem b84071 : Bounded 84071 := back (combine p13 1 (combine p29 1 (primeVal p223) rfl) rfl) b94079 rfl rfl
private theorem b83936 : Bounded 83936 := back (combine p2 5 (combine p43 1 (primeVal p61) rfl) rfl) b171863 rfl rfl
private theorem b83519 : Bounded 83519 := back (combine p47 1 (primeVal p1777) rfl) b85343 rfl rfl
private theorem b83327 : Bounded 83327 := back (combine p103 1 (primeVal p809) rfl) b84239 rfl rfl
private theorem b82944 : Bounded 82944 := back (combine p2 10 (pp p3 4) rfl) b247686 rfl rfl
private theorem b82676 : Bounded 82676 := back (combine p2 2 (combine p11 1 (primeVal p1879) rfl) rfl) b157919 rfl rfl
private theorem b82295 : Bounded 82295 := back (combine p5 1 (combine p109 1 (primeVal p151) rfl) rfl) b100319 rfl rfl
private theorem b82223 : Bounded 82223 := stop p82223
private theorem b81796 : Bounded 81796 := back (combine p2 2 (combine p11 2 (pp p13 2) rfl) rfl) b170372 rfl rfl
private theorem b81311 : Bounded 81311 := back (combine p17 1 (primeVal p4783) rfl) b86111 rfl rfl
private theorem b80898 : Bounded 80898 := back (combine p2 1 (combine p3 1 (combine p97 1 (primeVal p139) rfl) rfl) rfl) b164639 rfl rfl
private theorem b80879 : Bounded 80879 := back (combine p31 1 (primeVal p2609) rfl) b83519 rfl rfl
private theorem b80656 : Bounded 80656 := back (combine p2 4 (pp p71 2) rfl) b158502 rfl rfl
private theorem b80261 : Bounded 80261 := back (combine p83 1 (primeVal p967) rfl) b81311 rfl rfl
private theorem b79871 : Bounded 79871 := back (combine p11 1 (combine p53 1 (primeVal p137) rfl) rfl) b89423 rfl rfl
private theorem b79524 : Bounded 79524 := back (combine p2 2 (combine p3 2 (pp p47 2) rfl) rfl) b205386 rfl rfl
private theorem b79260 : Bounded 79260 := back (combine p2 2 (combine p3 1 (combine p5 1 (primeVal p1321) rfl) rfl) rfl) b222095 rfl rfl
private theorem b78400 : Bounded 78400 := back (combine p2 6 (combine p5 2 (pp p7 2) rfl) rfl) b224408 rfl rfl
private theorem b78203 : Bounded 78203 := stop p78203
private theorem b77639 : Bounded 77639 := back (combine p17 1 (primeVal p4567) rfl) b82223 rfl rfl
private theorem b77284 : Bounded 77284 := back (combine p2 2 (pp p139 2) rfl) b136226 rfl rfl
private theorem b76176 : Bounded 76176 := back (combine p2 4 (combine p3 2 (pp p23 2) rfl) rfl) b222858 rfl rfl
private theorem b75076 : Bounded 75076 := back (combine p2 2 (pp p137 2) rfl) b132348 rfl rfl
private theorem b74990 : Bounded 74990 := back (combine p2 1 (combine p5 1 (primeVal p7499) rfl) rfl) b134999 rfl rfl
private theorem b73984 : Bounded 73984 := back (combine p2 8 (pp p17 2) rfl) b156876 rfl rfl
private theorem b73748 : Bounded 73748 := back (combine p2 2 (combine p103 1 (primeVal p179) rfl) rfl) b131039 rfl rfl
private theorem b73439 : Bounded 73439 := back (combine p23 1 (combine p31 1 (primeVal p103) rfl) rfl) b79871 rfl rfl
private theorem b73191 : Bounded 73191 := back (combine p3 1 (combine p31 1 (primeVal p787) rfl) rfl) b100863 rfl rfl
private theorem b73016 : Bounded 73016 := back (combine p2 3 (primeVal p9127) rfl) b136919 rfl rfl
private theorem b72900 : Bounded 72900 := back (combine p2 2 (combine p3 6 (pp p5 2) rfl) rfl) b237180 rfl rfl
private theorem b72120 : Bounded 72120 := back (combine p2 3 (combine p3 1 (combine p5 1 (primeVal p601) rfl) rfl) rfl) b216719 rfl rfl
private theorem b71824 : Bounded 71824 := back (combine p2 4 (pp p67 2) rfl) b141266 rfl rfl
private theorem b71159 : Bounded 71159 := back (combine p11 1 (primeVal p6469) rfl) b77639 rfl rfl
private theorem b71070 : Bounded 71070 := back (combine p2 1 (combine p3 1 (combine p5 1 (combine p23 1 (primeVal p103) rfl) rfl) rfl) rfl) b179711 rfl rfl
private theorem b70756 : Bounded 70756 := back (combine p2 2 (combine p7 2 (pp p19 2) rfl) rfl) b152018 rfl rfl
private theorem b70230 : Bounded 70230 := back (combine p2 1 (combine p3 1 (combine p5 1 (primeVal p2341) rfl) rfl) rfl) b168623 rfl rfl
private theorem b69966 : Bounded 69966 := back (combine p2 1 (combine p3 2 (combine p13 2 (primeVal p23) rfl) rfl) rfl) b171287 rfl rfl
private theorem b69696 : Bounded 69696 := back (combine p2 6 (combine p3 2 (pp p11 2) rfl) rfl) b219582 rfl rfl
private theorem b68886 : Bounded 68886 := back (combine p2 1 (combine p3 2 (combine p43 1 (primeVal p89) rfl) rfl) rfl) b154439 rfl rfl
private theorem b68644 : Bounded 68644 := back (combine p2 2 (pp p131 2) rfl) b121050 rfl rfl
private theorem b68543 : Bounded 68543 := stop p68543
private theorem b67962 : Bounded 67962 := back (combine p2 1 (combine p3 1 (combine p47 1 (primeVal p241) rfl) rfl) rfl) b139391 rfl rfl
private theorem b67951 : Bounded 67951 := back (combine p13 1 (primeVal p5227) rfl) b73191 rfl rfl
private theorem b67775 : Bounded 67775 := back (combine p5 2 (primeVal p2711) rfl) b84071 rfl rfl
private theorem b67600 : Bounded 67600 := back (combine p2 4 (combine p5 2 (pp p13 2) rfl) rfl) b175862 rfl rfl
private theorem b67583 : Bounded 67583 := back (combine p19 1 (primeVal p3557) rfl) b71159 rfl rfl
private theorem b66618 : Bounded 66618 := back (combine p2 1 (combine p3 2 (primeVal p3701) rfl) rfl) b144377 rfl rfl
private theorem b66564 : Bounded 66564 := back (combine p2 2 (combine p3 2 (pp p43 2) rfl) rfl) b172262 rfl rfl
private theorem b66548 : Bounded 66548 := back (combine p2 2 (combine p127 1 (primeVal p131) rfl) rfl) b118271 rfl rfl
private theorem b66371 : Bounded 66371 := back (combine p31 1 (primeVal p2141) rfl) b68543 rfl rfl
private theorem b65687 : Bounded 65687 := stop p65687
private theorem b65536 : Bounded 65536 := back (pp p2 16) b131070 rfl rfl
private theorem b64516 : Bounded 64516 := back (combine p2 2 (pp p127 2) rfl) b113798 rfl rfl
private theorem b63935 : Bounded 63935 := back (combine p5 1 (combine p19 1 (primeVal p673) rfl) rfl) b80879 rfl rfl
private theorem b63504 : Bounded 63504 := back (combine p2 4 (combine p3 4 (pp p7 2) rfl) rfl) b213806 rfl rfl
private theorem b63456 : Bounded 63456 := back (combine p2 5 (combine p3 1 (primeVal p661) rfl) rfl) b166823 rfl rfl
private theorem b63179 : Bounded 63179 := stop p63179
private theorem b62500 : Bounded 62500 := back (combine p2 2 (pp p5 6) rfl) b136716 rfl rfl
private theorem b62423 : Bounded 62423 := stop p62423
private theorem b61830 : Bounded 61830 := back (combine p2 1 (combine p3 3 (combine p5 1 (primeVal p229) rfl) rfl) rfl) b165599 rfl rfl
private theorem b61751 : Bounded 61751 := stop p61751
private theorem b61504 : Bounded 61504 := back (combine p2 6 (pp p31 2) rfl) b126110 rfl rfl
private theorem b60983 : Bounded 60983 := back (combine p13 1 (primeVal p4691) rfl) b65687 rfl rfl
private theorem b60516 : Bounded 60516 := back (combine p2 2 (combine p3 2 (pp p41 2) rfl) rfl) b156792 rfl rfl
private theorem b60479 : Bounded 60479 := back (combine p197 1 (primeVal p307) rfl) b60983 rfl rfl
private theorem b59536 : Bounded 59536 := back (combine p2 4 (pp p61 2) rfl) b117272 rfl rfl
private theorem b59021 : Bounded 59021 := stop p59021
private theorem b58967 : Bounded 58967 := stop p58967
private theorem b58682 : Bounded 58682 := back (combine p2 1 (combine p13 1 (combine p37 1 (primeVal p61) rfl) rfl) rfl) b98951 rfl rfl
private theorem b58564 : Bounded 58564 := back (combine p2 2 (pp p11 4) rfl) b112734 rfl rfl
private theorem b57600 : Bounded 57600 := back (combine p2 8 (combine p3 2 (pp p5 2) rfl) rfl) b205932 rfl rfl
private theorem b57287 : Bounded 57287 := stop p57287
private theorem b56807 : Bounded 56807 := stop p56807
private theorem b56644 : Bounded 56644 := back (combine p2 2 (combine p7 2 (pp p17 2) rfl) rfl) b122492 rfl rfl
private theorem b56543 : Bounded 56543 := stop p56543
private theorem b56076 : Bounded 56076 := back (combine p2 2 (combine p3 1 (primeVal p4673) rfl) rfl) b130871 rfl rfl
private theorem b55823 : Bounded 55823 := stop p55823
private theorem b55703 : Bounded 55703 := back (combine p53 1 (primeVal p1051) rfl) b56807 rfl rfl
private theorem b55696 : Bounded 55696 := back (combine p2 4 (pp p59 2) rfl) b109770 rfl rfl
private theorem b54776 : Bounded 54776 := back (combine p2 3 (combine p41 1 (primeVal p167) rfl) rfl) b105839 rfl rfl
private theorem b54756 : Bounded 54756 := back (combine p2 2 (combine p3 4 (pp p13 2) rfl) rfl) b155000 rfl rfl
private theorem b53824 : Bounded 53824 := back (combine p2 6 (pp p29 2) rfl) b110616 rfl rfl
private theorem b53759 : Bounded 53759 := stop p53759
private theorem b53598 : Bounded 53598 := back (combine p2 1 (combine p3 1 (primeVal p8933) rfl) rfl) b107207 rfl rfl
private theorem b53412 : Bounded 53412 := back (combine p2 2 (combine p3 1 (primeVal p4451) rfl) rfl) b124655 rfl rfl
private theorem b53066 : Bounded 53066 := back (combine p2 1 (combine p13 2 (primeVal p157) rfl) rfl) b86741 rfl rfl
private theorem b52900 : Bounded 52900 := back (combine p2 2 (combine p5 2 (pp p23 2) rfl) rfl) b120000 rfl rfl
private theorem b51984 : Bounded 51984 := back (combine p2 4 (combine p3 2 (pp p19 2) rfl) rfl) b153542 rfl rfl
private theorem b51180 : Bounded 51180 := back (combine p2 2 (combine p3 1 (combine p5 1 (primeVal p853) rfl) rfl) rfl) b143471 rfl rfl
private theorem b51076 : Bounded 51076 := back (combine p2 2 (pp p113 2) rfl) b90180 rfl rfl
private theorem b50322 : Bounded 50322 := back (combine p2 1 (combine p3 1 (primeVal p8387) rfl) rfl) b100655 rfl rfl
private theorem b50176 : Bounded 50176 := back (combine p2 10 (pp p7 2) rfl) b116678 rfl rfl
private theorem b49919 : Bounded 49919 := stop p49919
private theorem b49284 : Bounded 49284 := back (combine p2 2 (combine p3 2 (pp p37 2) rfl) rfl) b128036 rfl rfl
private theorem b49139 : Bounded 49139 := stop p49139
private theorem b48839 : Bounded 48839 := back (combine p7 1 (primeVal p6977) rfl) b55823 rfl rfl
private theorem b48810 : Bounded 48810 := back (combine p2 1 (combine p3 1 (combine p5 1 (primeVal p1627) rfl) rfl) rfl) b117215 rfl rfl
private theorem b48400 : Bounded 48400 := back (combine p2 4 (combine p5 2 (pp p11 2) rfl) rfl) b127812 rfl rfl
private theorem b48386 : Bounded 48386 := back (combine p2 1 (combine p13 1 (primeVal p1861) rfl) rfl) b78203 rfl rfl
private theorem b48278 : Bounded 48278 := back (combine p2 1 (combine p101 1 (primeVal p239) rfl) rfl) b73439 rfl rfl
private theorem b47879 : Bounded 47879 := back (combine p13 1 (combine p29 1 (primeVal p127) rfl) rfl) b53759 rfl rfl
private theorem b47524 : Bounded 47524 := back (combine p2 2 (pp p109 2) rfl) b83936 rfl rfl
private theorem b47183 : Bounded 47183 := back (combine p29 1 (primeVal p1627) rfl) b48839 rfl rfl
private theorem b46656 : Bounded 46656 := back (combine p2 6 (pp p3 6) rfl) b138810 rfl rfl
private theorem b46415 : Bounded 46415 := back (combine p5 1 (primeVal p9283) rfl) b55703 rfl rfl
private theorem b46175 : Bounded 46175 := back (combine p5 2 (primeVal p1847) rfl) b57287 rfl rfl
private theorem b45796 : Bounded 45796 := back (combine p2 2 (pp p107 2) rfl) b80898 rfl rfl
private theorem b45575 : Bounded 45575 := back (combine p5 2 (primeVal p1823) rfl) b56543 rfl rfl
private theorem b45047 : Bounded 45047 := back (combine p107 1 (primeVal p421) rfl) b45575 rfl rfl
private theorem b44944 : Bounded 44944 := back (combine p2 4 (pp p53 2) rfl) b88752 rfl rfl
private theorem b44246 : Bounded 44246 := back (combine p2 1 (primeVal p22123) rfl) b66371 rfl rfl
private theorem b44100 : Bounded 44100 := back (combine p2 2 (combine p3 2 (combine p5 2 (pp p7 2) rfl) rfl) rfl) b160796 rfl rfl
private theorem b43691 : Bounded 43691 := stop p43691
private theorem b43616 : Bounded 43616 := back (combine p2 5 (combine p29 1 (primeVal p47) rfl) rfl) b90719 rfl rfl
private theorem b43439 : Bounded 43439 := back (combine p11 2 (primeVal p359) rfl) b47879 rfl rfl
private theorem b43264 : Bounded 43264 := back (combine p2 8 (pp p13 2) rfl) b93512 rfl rfl
private theorem b42436 : Bounded 42436 := back (combine p2 2 (pp p103 2) rfl) b74990 rfl rfl
private theorem b41616 : Bounded 41616 := back (combine p2 4 (combine p3 2 (pp p17 2) rfl) rfl) b123720 rfl rfl
private theorem b41363 : Bounded 41363 := back (combine p7 1 (combine p19 1 (primeVal p311) rfl) rfl) b49919 rfl rfl
private theorem b41279 : Bounded 41279 := back (combine p7 1 (primeVal p5897) rfl) b47183 rfl rfl
private theorem b40804 : Bounded 40804 := back (combine p2 2 (pp p101 2) rfl) b72120 rfl rfl
private theorem b40607 : Bounded 40607 := back (combine p7 1 (primeVal p5801) rfl) b46415 rfl rfl
private theorem b40000 : Bounded 40000 := back (combine p2 6 (pp p5 4) rfl) b99186 rfl rfl
private theorem b39959 : Bounded 39959 := back (combine p31 1 (primeVal p1289) rfl) b41279 rfl rfl
private theorem b39710 : Bounded 39710 := back (combine p2 1 (combine p5 1 (combine p11 1 (pp p19 2) rfl) rfl) rfl) b82295 rfl rfl
private theorem b39503 : Bounded 39503 := stop p39503
private theorem b39204 : Bounded 39204 := back (combine p2 2 (combine p3 4 (pp p11 2) rfl) rfl) b112650 rfl rfl
private theorem b38988 : Bounded 38988 := back (combine p2 2 (combine p3 3 (pp p19 2) rfl) rfl) b106679 rfl rfl
private theorem b38639 : Bounded 38639 := stop p38639
private theorem b38416 : Bounded 38416 := back (combine p2 4 (pp p7 4) rfl) b86830 rfl rfl
private theorem b37943 : Bounded 37943 := back (combine p19 1 (primeVal p1997) rfl) b39959 rfl rfl
private theorem b37820 : Bounded 37820 := back (combine p2 2 (combine p5 1 (combine p31 1 (primeVal p61) rfl) rfl) rfl) b83327 rfl rfl
private theorem b37636 : Bounded 37636 := back (combine p2 2 (pp p97 2) rfl) b66548 rfl rfl
private theorem b37535 : Bounded 37535 := back (combine p5 1 (primeVal p7507) rfl) b45047 rfl rfl
private theorem b37127 : Bounded 37127 := back (combine p137 1 (primeVal p271) rfl) b37535 rfl rfl
private theorem b36864 : Bounded 36864 := back (combine p2 12 (pp p3 2) rfl) b106482 rfl rfl
private theorem b36479 : Bounded 36479 := stop p36479
private theorem b36100 : Bounded 36100 := back (combine p2 2 (combine p5 2 (pp p19 2) rfl) rfl) b82676 rfl rfl
private theorem b35790 : Bounded 35790 := back (combine p2 1 (combine p3 1 (combine p5 1 (primeVal p1193) rfl) rfl) rfl) b85967 rfl rfl
private theorem b35344 : Bounded 35344 := back (combine p2 4 (pp p47 2) rfl) b69966 rfl rfl
private theorem b35279 : Bounded 35279 := stop p35279
private theorem b34670 : Bounded 34670 := back (combine p2 1 (combine p5 1 (primeVal p3467) rfl) rfl) b62423 rfl rfl
private theorem b34596 : Bounded 34596 := back (combine p2 2 (combine p3 2 (pp p31 2) rfl) rfl) b90362 rfl rfl
private theorem b34559 : Bounded 34559 := back (combine p7 1 (primeVal p4937) rfl) b39503 rfl rfl
private theorem b34295 : Bounded 34295 := back (combine p5 1 (pp p19 3) rfl) b43439 rfl rfl
private theorem b33882 : Bounded 33882 := back (combine p2 1 (combine p3 1 (primeVal p5647) rfl) rfl) b67775 rfl rfl
private theorem b33856 : Bounded 33856 := back (combine p2 6 (pp p23 2) rfl) b70230 rfl rfl
private theorem b33839 : Bounded 33839 := back (combine p13 1 (combine p19 1 (primeVal p137) rfl) rfl) b38639 rfl rfl
private theorem b33263 : Bounded 33263 := back (combine p29 1 (combine p31 1 (primeVal p37) rfl) rfl) b36479 rfl rfl
private theorem b33124 : Bounded 33124 := back (combine p2 2 (combine p7 2 (pp p13 2) rfl) rfl) b73016 rfl rfl
private theorem b32999 : Bounded 32999 := stop p32999
private theorem b32766 : Bounded 32766 := back (combine p2 1 (combine p3 1 (combine p43 1 (primeVal p127) rfl) rfl) rfl) b67583 rfl rfl
private theorem b32407 : Bounded 32407 := back (combine p23 1 (primeVal p1409) rfl) b33839 rfl rfl
private theorem b32400 : Bounded 32400 := back (combine p2 4 (combine p3 4 (pp p5 2) rfl) rfl) b116280 rfl rfl
private theorem b31898 : Bounded 31898 := back (combine p2 1 (combine p41 1 (primeVal p389) rfl) rfl) b49139 rfl rfl
private theorem b31684 : Bounded 31684 := back (combine p2 2 (pp p89 2) rfl) b56076 rfl rfl
private theorem b31667 : Bounded 31667 := stop p31667
private theorem b31607 : Bounded 31607 := stop p31607
private theorem b31247 : Bounded 31247 := stop p31247
private theorem b30976 : Bounded 30976 := back (combine p2 8 (pp p11 2) rfl) b67962 rfl rfl
private theorem b30782 : Bounded 30782 := back (combine p2 1 (primeVal p15391) rfl) b46175 rfl rfl
private theorem b30743 : Bounded 30743 := back (combine p71 1 (primeVal p433) rfl) b31247 rfl rfl
private theorem b30719 : Bounded 30719 := back (combine p13 1 (combine p17 1 (primeVal p139) rfl) rfl) b35279 rfl rfl
private theorem b30575 : Bounded 30575 := back (combine p5 2 (primeVal p1223) rfl) b37943 rfl rfl
private theorem b30503 : Bounded 30503 := back (combine p11 1 (combine p47 1 (primeVal p59) rfl) rfl) b34559 rfl rfl
private theorem b30276 : Bounded 30276 := back (combine p2 2 (combine p3 2 (pp p29 2) rfl) rfl) b79260 rfl rfl
private theorem b30239 : Bounded 30239 := back (combine p11 1 (primeVal p2749) rfl) b32999 rfl rfl
private theorem b29951 : Bounded 29951 := back (combine p61 1 (primeVal p491) rfl) b30503 rfl rfl
private theorem b29584 : Bounded 29584 := back (combine p2 4 (pp p43 2) rfl) b58682 rfl rfl
private theorem b29411 : Bounded 29411 := stop p29411
private theorem b29126 : Bounded 29126 := back (combine p2 1 (primeVal p14563) rfl) b43691 rfl rfl
private theorem b28900 : Bounded 28900 := back (combine p2 2 (combine p5 2 (pp p17 2) rfl) rfl) b66618 rfl rfl
private theorem b28860 : Bounded 28860 := back (combine p2 2 (combine p3 1 (combine p5 1 (combine p13 1 (primeVal p37) rfl) rfl) rfl) rfl) b89375 rfl rfl
private theorem b28271 : Bounded 28271 := back (combine p17 1 (primeVal p1663) rfl) b29951 rfl rfl
private theorem b28224 : Bounded 28224 := back (combine p2 6 (combine p3 2 (pp p7 2) rfl) rfl) b94106 rfl rfl
private theorem b28223 : Bounded 28223 := back (combine p13 2 (primeVal p167) rfl) b30743 rfl rfl
private theorem b27936 : Bounded 27936 := back (combine p2 5 (combine p3 2 (primeVal p97) rfl) rfl) b80261 rfl rfl
private theorem b27556 : Bounded 27556 := back (combine p2 2 (pp p83 2) rfl) b48810 rfl rfl
private theorem b27000 : Bounded 27000 := back (combine p2 3 (combine p3 3 (pp p5 3) rfl) rfl) b93599 rfl rfl
private theorem b26896 : Bounded 26896 := back (combine p2 4 (pp p41 2) rfl) b53412 rfl rfl
private theorem b26639 : Bounded 26639 := back (combine p17 1 (primeVal p1567) rfl) b28223 rfl rfl
private theorem b26610 : Bounded 26610 := back (combine p2 1 (combine p3 1 (combine p5 1 (primeVal p887) rfl) rfl) rfl) b63935 rfl rfl
private theorem b26480 : Bounded 26480 := back (combine p2 4 (combine p5 1 (primeVal p331) rfl) rfl) b61751 rfl rfl
private theorem b26256 : Bounded 26256 := back (combine p2 4 (combine p3 1 (primeVal p547) rfl) rfl) b67951 rfl rfl
private theorem b26244 : Bounded 26244 := back (combine p2 2 (pp p3 8) rfl) b68886 rfl rfl
private theorem b26207 : Bounded 26207 := back (combine p73 1 (primeVal p359) rfl) b26639 rfl rfl
private theorem b25991 : Bounded 25991 := back (combine p7 1 (combine p47 1 (primeVal p79) rfl) rfl) b30719 rfl rfl
private theorem b25600 : Bounded 25600 := back (combine p2 10 (pp p5 2) rfl) b63456 rfl rfl
private theorem b25271 : Bounded 25271 := back (combine p37 1 (primeVal p683) rfl) b25991 rfl rfl
private theorem b24964 : Bounded 24964 := back (combine p2 2 (pp p79 2) rfl) b44246 rfl rfl
private theorem b24786 : Bounded 24786 := back (combine p2 1 (combine p3 6 (primeVal p17) rfl) rfl) b59021 rfl rfl
private theorem b24623 : Bounded 24623 := stop p24623
private theorem b24336 : Bounded 24336 := back (combine p2 4 (combine p3 2 (pp p13 2) rfl) rfl) b73748 rfl rfl
private theorem b24303 : Bounded 24303 := back (combine p3 1 (primeVal p8101) rfl) b32407 rfl rfl
private theorem b24215 : Bounded 24215 := back (combine p5 1 (combine p29 1 (primeVal p167) rfl) rfl) b30239 rfl rfl
private theorem b24210 : Bounded 24210 := back (combine p2 1 (combine p3 2 (combine p5 1 (primeVal p269) rfl) rfl) rfl) b63179 rfl rfl
private theorem b23993 : Bounded 23993 := stop p23993
private theorem b23831 : Bounded 23831 := stop p23831
private theorem b23716 : Bounded 23716 := back (combine p2 2 (combine p7 2 (pp p11 2) rfl) rfl) b53066 rfl rfl
private theorem b23240 : Bounded 23240 := back (combine p2 3 (combine p5 1 (combine p7 1 (primeVal p83) rfl) rfl) rfl) b60479 rfl rfl
private theorem b23104 : Bounded 23104 := back (combine p2 6 (pp p19 2) rfl) b48386 rfl rfl
private theorem b22970 : Bounded 22970 := back (combine p2 1 (combine p5 1 (primeVal p2297) rfl) rfl) b41363 rfl rfl
private theorem b22500 : Bounded 22500 := back (combine p2 2 (combine p3 2 (pp p5 4) rfl) rfl) b71070 rfl rfl
private theorem b22271 : Bounded 22271 := stop p22271
private theorem b22103 : Bounded 22103 := back (combine p23 1 (pp p31 2) rfl) b23831 rfl rfl
private theorem b21904 : Bounded 21904 := back (combine p2 4 (pp p37 2) rfl) b43616 rfl rfl
private theorem b21761 : Bounded 21761 := back (combine p47 1 (primeVal p463) rfl) b22271 rfl rfl
private theorem b21316 : Bounded 21316 := back (combine p2 2 (pp p73 2) rfl) b37820 rfl rfl
private theorem b21275 : Bounded 21275 := back (combine p5 2 (combine p23 1 (primeVal p37) rfl) rfl) b28271 rfl rfl
private theorem b21119 : Bounded 21119 := back (combine p7 2 (primeVal p431) rfl) b24623 rfl rfl
private theorem b20736 : Bounded 20736 := back (combine p2 8 (pp p3 4) rfl) b61830 rfl rfl
private theorem b20519 : Bounded 20519 := back (combine p17 2 (primeVal p71) rfl) b22103 rfl rfl
private theorem b20164 : Bounded 20164 := back (combine p2 2 (pp p71 2) rfl) b35790 rfl rfl
private theorem b20087 : Bounded 20087 := back (combine p53 1 (primeVal p379) rfl) b20519 rfl rfl
private theorem b20040 : Bounded 20040 := back (combine p2 3 (combine p3 1 (combine p5 1 (primeVal p167) rfl) rfl) rfl) b60479 rfl rfl
private theorem b19991 : Bounded 19991 := stop p19991
private theorem b19606 : Bounded 19606 := back (combine p2 1 (primeVal p9803) rfl) b29411 rfl rfl
private theorem b19600 : Bounded 19600 := back (combine p2 4 (combine p5 2 (pp p7 2) rfl) rfl) b54776 rfl rfl
private theorem b19583 : Bounded 19583 := stop p19583
private theorem b19044 : Bounded 19044 := back (combine p2 2 (combine p3 2 (pp p23 2) rfl) rfl) b50322 rfl rfl
private theorem b18959 : Bounded 18959 := stop p18959
private theorem b18496 : Bounded 18496 := back (combine p2 6 (pp p17 2) rfl) b38988 rfl rfl
private theorem b18479 : Bounded 18479 := back (combine p17 1 (primeVal p1087) rfl) b19583 rfl rfl
private theorem b18299 : Bounded 18299 := back (combine p29 1 (primeVal p631) rfl) b18959 rfl rfl
private theorem b17956 : Bounded 17956 := back (combine p2 2 (pp p67 2) rfl) b31898 rfl rfl
private theorem b17424 : Bounded 17424 := back (combine p2 4 (combine p3 2 (pp p11 2) rfl) rfl) b53598 rfl rfl
private theorem b17423 : Bounded 17423 := back (combine p7 1 (combine p19 1 (primeVal p131) rfl) rfl) b21119 rfl rfl
private theorem b17159 : Bounded 17159 := stop p17159
private theorem b17142 : Bounded 17142 := back (combine p2 1 (combine p3 1 (primeVal p2857) rfl) rfl) b34295 rfl rfl
private theorem b17111 : Bounded 17111 := back (combine p71 1 (primeVal p241) rfl) b17423 rfl rfl
private theorem b16900 : Bounded 16900 := back (combine p2 2 (combine p5 2 (pp p13 2) rfl) rfl) b39710 rfl rfl
private theorem b16890 : Bounded 16890 := back (combine p2 1 (combine p3 1 (combine p5 1 (primeVal p563) rfl) rfl) rfl) b40607 rfl rfl
private theorem b16727 : Bounded 16727 := back (combine p43 1 (primeVal p389) rfl) b17159 rfl rfl
private theorem b16655 : Bounded 16655 := back (combine p5 1 (primeVal p3331) rfl) b19991 rfl rfl
private theorem b16652 : Bounded 16652 := back (combine p2 2 (combine p23 1 (primeVal p181) rfl) rfl) b30575 rfl rfl
private theorem b16463 : Bounded 16463 := back (combine p101 1 (primeVal p163) rfl) b16727 rfl rfl
private theorem b16384 : Bounded 16384 := back (pp p2 14) b32766 rfl rfl
private theorem b16199 : Bounded 16199 := back (combine p97 1 (primeVal p167) rfl) b16463 rfl rfl
private theorem b16175 : Bounded 16175 := back (combine p5 2 (primeVal p647) rfl) b20087 rfl rfl
private theorem b15876 : Bounded 15876 := back (combine p2 2 (combine p3 4 (pp p7 2) rfl) rfl) b48278 rfl rfl
private theorem b15871 : Bounded 15871 := back (combine p59 1 (primeVal p269) rfl) b16199 rfl rfl
private theorem b15840 : Bounded 15840 := back (combine p2 5 (combine p3 2 (combine p5 1 (primeVal p11) rfl) rfl) rfl) b58967 rfl rfl
private theorem b15798 : Bounded 15798 := back (combine p2 1 (combine p3 1 (primeVal p2633) rfl) rfl) b31607 rfl rfl
private theorem b15479 : Bounded 15479 := back (combine p23 1 (primeVal p673) rfl) b16175 rfl rfl
private theorem b15376 : Bounded 15376 := back (combine p2 4 (pp p31 2) rfl) b30782 rfl rfl
private theorem b15366 : Bounded 15366 := back (combine p2 1 (combine p3 1 (combine p13 1 (primeVal p197) rfl) rfl) rfl) b33263 rfl rfl
private theorem b15245 : Bounded 15245 := back (combine p5 1 (primeVal p3049) rfl) b18299 rfl rfl
private theorem b14884 : Bounded 14884 := back (combine p2 2 (pp p61 2) rfl) b26480 rfl rfl
private theorem b14687 : Bounded 14687 := back (combine p19 1 (primeVal p773) rfl) b15479 rfl rfl
private theorem b14567 : Bounded 14567 := back (combine p7 1 (primeVal p2081) rfl) b16655 rfl rfl
private theorem b14447 : Bounded 14447 := stop p14447
private theorem b14400 : Bounded 14400 := back (combine p2 6 (combine p3 2 (pp p5 2) rfl) rfl) b51180 rfl rfl
private theorem b14255 : Bounded 14255 := back (combine p5 1 (primeVal p2851) rfl) b17111 rfl rfl
private theorem b13924 : Bounded 13924 := back (combine p2 2 (pp p59 2) rfl) b24786 rfl rfl
private theorem b13823 : Bounded 13823 := back (combine p23 1 (primeVal p601) rfl) b14447 rfl rfl
private theorem b13456 : Bounded 13456 := back (combine p2 4 (pp p29 2) rfl) b27000 rfl rfl
private theorem b13343 : Bounded 13343 := back (combine p11 1 (primeVal p1213) rfl) b14567 rfl rfl
private theorem b13250 : Bounded 13250 := back (combine p2 1 (combine p5 3 (primeVal p53) rfl) rfl) b25271 rfl rfl
private theorem b13019 : Bounded 13019 := back (combine p47 1 (primeVal p277) rfl) b13343 rfl rfl
private theorem b12996 : Bounded 12996 := back (combine p2 2 (combine p3 2 (pp p19 2) rfl) rfl) b34670 rfl rfl
private theorem b12959 : Bounded 12959 := stop p12959
private theorem b12544 : Bounded 12544 := back (combine p2 8 (pp p7 2) rfl) b29126 rfl rfl
private theorem b12492 : Bounded 12492 := back (combine p2 2 (combine p3 2 (primeVal p347) rfl) rfl) b31667 rfl rfl
private theorem b12368 : Bounded 12368 := back (combine p2 4 (primeVal p773) rfl) b23993 rfl rfl
private theorem b12102 : Bounded 12102 := back (combine p2 1 (combine p3 1 (primeVal p2017) rfl) rfl) b24215 rfl rfl
private theorem b12100 : Bounded 12100 := back (combine p2 2 (combine p5 2 (pp p11 2) rfl) rfl) b28860 rfl rfl
private theorem b12060 : Bounded 12060 := back (combine p2 2 (combine p3 2 (combine p5 1 (primeVal p67) rfl) rfl) rfl) b37127 rfl rfl
private theorem b11810 : Bounded 11810 := back (combine p2 1 (combine p5 1 (primeVal p1181) rfl) rfl) b21275 rfl rfl
private theorem b11664 : Bounded 11664 := back (combine p2 4 (pp p3 6) rfl) b33882 rfl rfl
private theorem b11615 : Bounded 11615 := back (combine p5 1 (combine p23 1 (primeVal p101) rfl) rfl) b14687 rfl rfl
private theorem b11423 : Bounded 11423 := stop p11423
private theorem b11327 : Bounded 11327 := back (combine p47 1 (primeVal p241) rfl) b11615 rfl rfl
private theorem b11236 : Bounded 11236 := back (combine p2 2 (pp p53 2) rfl) b20040 rfl rfl
private theorem b11159 : Bounded 11159 := stop p11159
private theorem b11135 : Bounded 11135 := back (combine p5 1 (combine p17 1 (primeVal p131) rfl) rfl) b14255 rfl rfl
private theorem b10943 : Bounded 10943 := back (combine p31 1 (primeVal p353) rfl) b11327 rfl rfl
private theorem b10816 : Bounded 10816 := back (combine p2 6 (pp p13 2) rfl) b23240 rfl rfl
private theorem b10649 : Bounded 10649 := back (combine p23 1 (primeVal p463) rfl) b11135 rfl rfl
private theorem b10583 : Bounded 10583 := back (combine p19 1 (primeVal p557) rfl) b11159 rfl rfl
private theorem b10404 : Bounded 10404 := back (combine p2 2 (combine p3 2 (pp p17 2) rfl) rfl) b27936 rfl rfl
private theorem b10295 : Bounded 10295 := back (combine p5 1 (combine p29 1 (primeVal p71) rfl) rfl) b12959 rfl rfl
private theorem b10000 : Bounded 10000 := back (combine p2 4 (pp p5 4) rfl) b24210 rfl rfl
private theorem b9848 : Bounded 9848 := back (combine p2 3 (primeVal p1231) rfl) b18479 rfl rfl
private theorem b9604 : Bounded 9604 := back (combine p2 2 (pp p7 4) rfl) b19606 rfl rfl
private theorem b9516 : Bounded 9516 := back (combine p2 2 (combine p3 1 (combine p13 1 (primeVal p61) rfl) rfl) rfl) b24303 rfl rfl
private theorem b9371 : Bounded 9371 := stop p9371
private theorem b9216 : Bounded 9216 := back (combine p2 10 (pp p3 2) rfl) b26610 rfl rfl
private theorem b9191 : Bounded 9191 := back (combine p7 1 (combine p13 1 (primeVal p101) rfl) rfl) b11423 rfl rfl
private theorem b8969 : Bounded 8969 := stop p8969
private theorem b8836 : Bounded 8836 := back (combine p2 2 (pp p47 2) rfl) b15798 rfl rfl
private theorem b8807 : Bounded 8807 := stop p8807
private theorem b8783 : Bounded 8783 := stop p8783
private theorem b8464 : Bounded 8464 := back (combine p2 4 (pp p23 2) rfl) b17142 rfl rfl
private theorem b8190 : Bounded 8190 := back (combine p2 1 (combine p3 2 (combine p5 1 (combine p7 1 (primeVal p13) rfl) rfl) rfl) rfl) b26207 rfl rfl
private theorem b8100 : Bounded 8100 := back (combine p2 2 (combine p3 4 (pp p5 2) rfl) rfl) b26256 rfl rfl
private theorem b8063 : Bounded 8063 := back (combine p11 1 (primeVal p733) rfl) b8807 rfl rfl
private theorem b7781 : Bounded 7781 := back (combine p31 1 (primeVal p251) rfl) b8063 rfl rfl
private theorem b7744 : Bounded 7744 := back (combine p2 6 (pp p11 2) rfl) b16890 rfl rfl
private theorem b7679 : Bounded 7679 := back (combine p7 1 (primeVal p1097) rfl) b8783 rfl rfl
private theorem b7655 : Bounded 7655 := back (combine p5 1 (primeVal p1531) rfl) b9191 rfl rfl
private theorem b7650 : Bounded 7650 := back (combine p2 1 (combine p3 2 (combine p5 2 (primeVal p17) rfl) rfl) rfl) b21761 rfl rfl
private theorem b7439 : Bounded 7439 := back (combine p43 1 (primeVal p173) rfl) b7655 rfl rfl
private theorem b7396 : Bounded 7396 := back (combine p2 2 (pp p43 2) rfl) b13250 rfl rfl
private theorem b7238 : Bounded 7238 := back (combine p2 1 (combine p7 1 (combine p11 1 (primeVal p47) rfl) rfl) rfl) b13823 rfl rfl
private theorem b7056 : Bounded 7056 := back (combine p2 4 (combine p3 2 (pp p7 2) rfl) rfl) b22970 rfl rfl
private theorem b6950 : Bounded 6950 := back (combine p2 1 (combine p5 2 (primeVal p139) rfl) rfl) b13019 rfl rfl
private theorem b6724 : Bounded 6724 := back (combine p2 2 (pp p41 2) rfl) b12060 rfl rfl
private theorem b6719 : Bounded 6719 := stop p6719
private theorem b6642 : Bounded 6642 := back (combine p2 1 (combine p3 4 (primeVal p41) rfl) rfl) b15245 rfl rfl
private theorem b6503 : Bounded 6503 := back (combine p7 1 (primeVal p929) rfl) b7439 rfl rfl
private theorem b6479 : Bounded 6479 := back (combine p11 1 (combine p19 1 (primeVal p31) rfl) rfl) b7679 rfl rfl
private theorem b6400 : Bounded 6400 := back (combine p2 8 (pp p5 2) rfl) b15840 rfl rfl
private theorem b6096 : Bounded 6096 := back (combine p2 4 (combine p3 1 (primeVal p127) rfl) rfl) b15871 rfl rfl
private theorem b6084 : Bounded 6084 := back (combine p2 2 (combine p3 2 (pp p13 2) rfl) rfl) b16652 rfl rfl
private theorem b5951 : Bounded 5951 := back (combine p11 1 (primeVal p541) rfl) b6503 rfl rfl
private theorem b5776 : Bounded 5776 := back (combine p2 4 (pp p19 2) rfl) b11810 rfl rfl
private theorem b5672 : Bounded 5672 := back (combine p2 3 (primeVal p709) rfl) b10649 rfl rfl
private theorem b5476 : Bounded 5476 := back (combine p2 2 (pp p37 2) rfl) b9848 rfl rfl
private theorem b5466 : Bounded 5466 := back (combine p2 1 (combine p3 1 (primeVal p911) rfl) rfl) b10943 rfl rfl
private theorem b5186 : Bounded 5186 := back (combine p2 1 (primeVal p2593) rfl) b7781 rfl rfl
private theorem b5184 : Bounded 5184 := back (combine p2 6 (pp p3 4) rfl) b15366 rfl rfl
private theorem b5135 : Bounded 5135 := back (combine p5 1 (combine p13 1 (primeVal p79) rfl) rfl) b6719 rfl rfl
private theorem b5039 : Bounded 5039 := stop p5039
private theorem b4943 : Bounded 4943 := stop p4943
private theorem b4900 : Bounded 4900 := back (combine p2 2 (combine p5 2 (pp p7 2) rfl) rfl) b12368 rfl rfl
private theorem b4895 : Bounded 4895 := back (combine p5 1 (combine p11 1 (primeVal p89) rfl) rfl) b6479 rfl rfl
private theorem b4775 : Bounded 4775 := back (combine p5 2 (primeVal p191) rfl) b5951 rfl rfl
private theorem b4624 : Bounded 4624 := back (combine p2 4 (pp p17 2) rfl) b9516 rfl rfl
private theorem b4607 : Bounded 4607 := back (combine p17 1 (primeVal p271) rfl) b4895 rfl rfl
private theorem b4487 : Bounded 4487 := back (combine p7 1 (primeVal p641) rfl) b5135 rfl rfl
private theorem b4463 : Bounded 4463 := stop p4463
private theorem b4367 : Bounded 4367 := back (combine p11 1 (primeVal p397) rfl) b4775 rfl rfl
private theorem b4356 : Bounded 4356 := back (combine p2 2 (combine p3 2 (pp p11 2) rfl) rfl) b12102 rfl rfl
private theorem b4319 : Bounded 4319 := back (combine p7 1 (primeVal p617) rfl) b4943 rfl rfl
private theorem b4223 : Bounded 4223 := back (combine p41 1 (primeVal p103) rfl) b4367 rfl rfl
private theorem b4199 : Bounded 4199 := back (combine p13 1 (combine p17 1 (primeVal p19) rfl) rfl) b5039 rfl rfl
private theorem b4122 : Bounded 4122 := back (combine p2 1 (combine p3 2 (primeVal p229) rfl) rfl) b8969 rfl rfl
private theorem b4103 : Bounded 4103 := back (combine p11 1 (primeVal p373) rfl) b4487 rfl rfl
private theorem b4096 : Bounded 4096 := back (pp p2 12) b8190 rfl rfl
private theorem b3936 : Bounded 3936 := back (combine p2 5 (combine p3 1 (primeVal p41) rfl) rfl) b10583 rfl rfl
private theorem b3870 : Bounded 3870 := back (combine p2 1 (combine p3 2 (combine p5 1 (primeVal p43) rfl) rfl) rfl) b10295 rfl rfl
private theorem b3844 : Bounded 3844 := back (combine p2 2 (pp p31 2) rfl) b6950 rfl rfl
private theorem b3839 : Bounded 3839 := back (combine p11 1 (primeVal p349) rfl) b4199 rfl rfl
private theorem b3750 : Bounded 3750 := back (combine p2 1 (combine p3 1 (pp p5 4) rfl) rfl) b9371 rfl rfl
private theorem b3683 : Bounded 3683 := back (combine p29 1 (primeVal p127) rfl) b3839 rfl rfl
private theorem b3600 : Bounded 3600 := back (combine p2 4 (combine p3 2 (pp p5 2) rfl) rfl) b12492 rfl rfl
private theorem b3479 : Bounded 3479 := back (combine p7 2 (primeVal p71) rfl) b4103 rfl rfl
private theorem b3364 : Bounded 3364 := back (combine p2 2 (pp p29 2) rfl) b6096 rfl rfl
private theorem b3335 : Bounded 3335 := back (combine p5 1 (combine p23 1 (primeVal p29) rfl) rfl) b4319 rfl rfl
private theorem b3287 : Bounded 3287 := back (combine p19 1 (primeVal p173) rfl) b3479 rfl rfl
private theorem b3136 : Bounded 3136 := back (combine p2 6 (pp p7 2) rfl) b7238 rfl rfl
private theorem b3065 : Bounded 3065 := back (combine p5 1 (primeVal p613) rfl) b3683 rfl rfl
private theorem b3047 : Bounded 3047 := back (combine p11 1 (primeVal p277) rfl) b3335 rfl rfl
private theorem b2916 : Bounded 2916 := back (combine p2 2 (pp p3 6) rfl) b7650 rfl rfl
private theorem b2903 : Bounded 2903 := stop p2903
private theorem b2820 : Bounded 2820 := back (combine p2 2 (combine p3 1 (combine p5 1 (primeVal p47) rfl) rfl) rfl) b8063 rfl rfl
private theorem b2735 : Bounded 2735 := back (combine p5 1 (primeVal p547) rfl) b3287 rfl rfl
private theorem b2704 : Bounded 2704 := back (combine p2 4 (pp p13 2) rfl) b5672 rfl rfl
private theorem b2666 : Bounded 2666 := back (combine p2 1 (combine p31 1 (primeVal p43) rfl) rfl) b4223 rfl rfl
private theorem b2651 : Bounded 2651 := back (combine p11 1 (primeVal p241) rfl) b2903 rfl rfl
private theorem b2500 : Bounded 2500 := back (combine p2 2 (pp p5 4) rfl) b5466 rfl rfl
private theorem b2304 : Bounded 2304 := back (combine p2 8 (pp p3 2) rfl) b6642 rfl rfl
private theorem b2303 : Bounded 2303 := back (combine p7 2 (primeVal p47) rfl) b2735 rfl rfl
private theorem b2148 : Bounded 2148 := back (combine p2 2 (combine p3 1 (primeVal p179) rfl) rfl) b5039 rfl rfl
private theorem b2116 : Bounded 2116 := back (combine p2 2 (pp p23 2) rfl) b3870 rfl rfl
private theorem b2046 : Bounded 2046 := back (combine p2 1 (combine p3 1 (combine p11 1 (primeVal p31) rfl) rfl) rfl) b4607 rfl rfl
private theorem b1936 : Bounded 1936 := back (combine p2 4 (pp p11 2) rfl) b4122 rfl rfl
private theorem b1871 : Bounded 1871 := stop p1871
private theorem b1823 : Bounded 1823 := stop p1823
private theorem b1766 : Bounded 1766 := back (combine p2 1 (primeVal p883) rfl) b2651 rfl rfl
private theorem b1764 : Bounded 1764 := back (combine p2 2 (combine p3 2 (pp p7 2) rfl) rfl) b5186 rfl rfl
private theorem b1650 : Bounded 1650 := back (combine p2 1 (combine p3 1 (combine p5 2 (primeVal p11) rfl) rfl) rfl) b4463 rfl rfl
private theorem b1600 : Bounded 1600 := back (combine p2 6 (pp p5 2) rfl) b3936 rfl rfl
private theorem b1444 : Bounded 1444 := back (combine p2 2 (pp p19 2) rfl) b2666 rfl rfl
private theorem b1296 : Bounded 1296 := back (combine p2 4 (pp p3 4) rfl) b3750 rfl rfl
private theorem b1295 : Bounded 1295 := back (combine p5 1 (combine p7 1 (primeVal p37) rfl) rfl) b1823 rfl rfl
private theorem b1280 : Bounded 1280 := back (combine p2 8 (primeVal p5) rfl) b3065 rfl rfl
private theorem b1156 : Bounded 1156 := back (combine p2 2 (pp p17 2) rfl) b2148 rfl rfl
private theorem b1024 : Bounded 1024 := back (pp p2 10) b2046 rfl rfl
private theorem b983 : Bounded 983 := stop p983
private theorem b960 : Bounded 960 := back (combine p2 6 (combine p3 1 (primeVal p5) rfl) rfl) b3047 rfl rfl
private theorem b930 : Bounded 930 := back (combine p2 1 (combine p3 1 (combine p5 1 (primeVal p31) rfl) rfl) rfl) b2303 rfl rfl
private theorem b900 : Bounded 900 := back (combine p2 2 (combine p3 2 (pp p5 2) rfl) rfl) b2820 rfl rfl
private theorem b846 : Bounded 846 := back (combine p2 1 (combine p3 2 (primeVal p47) rfl) rfl) b1871 rfl rfl
private theorem b815 : Bounded 815 := back (combine p5 1 (primeVal p163) rfl) b983 rfl rfl
private theorem b784 : Bounded 784 := back (combine p2 4 (pp p7 2) rfl) b1766 rfl rfl
private theorem b676 : Bounded 676 := back (combine p2 2 (pp p13 2) rfl) b1280 rfl rfl
private theorem b599 : Bounded 599 := stop p599
private theorem b576 : Bounded 576 := back (combine p2 6 (pp p3 2) rfl) b1650 rfl rfl
private theorem b510 : Bounded 510 := back (combine p2 1 (combine p3 1 (combine p5 1 (primeVal p17) rfl) rfl) rfl) b1295 rfl rfl
private theorem b484 : Bounded 484 := back (combine p2 2 (pp p11 2) rfl) b930 rfl rfl
private theorem b402 : Bounded 402 := back (combine p2 1 (combine p3 1 (primeVal p67) rfl) rfl) b815 rfl rfl
private theorem b400 : Bounded 400 := back (combine p2 4 (pp p5 2) rfl) b960 rfl rfl
private theorem b398 : Bounded 398 := back (combine p2 1 (primeVal p199) rfl) b599 rfl rfl
private theorem b324 : Bounded 324 := back (combine p2 2 (pp p3 4) rfl) b846 rfl rfl
private theorem b256 : Bounded 256 := back (pp p2 8) b510 rfl rfl
private theorem b196 : Bounded 196 := back (combine p2 2 (pp p7 2) rfl) b398 rfl rfl
private theorem b144 : Bounded 144 := back (combine p2 4 (pp p3 2) rfl) b402 rfl rfl

end SquareOrbits

open SquareOrbits

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H2_R1.H1 := by
  intro m upper lower even
  obtain ⟨t,rfl⟩ := (Nat.even_pow.mp even).1
  have lo : 6 ≤ t := by
    by_contra! ht
    nlinarith
  have hi : t ≤ 150 := by omega
  change Bounded ((t+t)^2)
  interval_cases t
  · exact b144
  · exact b196
  · exact b256
  · exact b324
  · exact b400
  · exact b484
  · exact b576
  · exact b676
  · exact b784
  · exact b900
  · exact b1024
  · exact b1156
  · exact b1296
  · exact b1444
  · exact b1600
  · exact b1764
  · exact b1936
  · exact b2116
  · exact b2304
  · exact b2500
  · exact b2704
  · exact b2916
  · exact b3136
  · exact b3364
  · exact b3600
  · exact b3844
  · exact b4096
  · exact b4356
  · exact b4624
  · exact b4900
  · exact b5184
  · exact b5476
  · exact b5776
  · exact b6084
  · exact b6400
  · exact b6724
  · exact b7056
  · exact b7396
  · exact b7744
  · exact b8100
  · exact b8464
  · exact b8836
  · exact b9216
  · exact b9604
  · exact b10000
  · exact b10404
  · exact b10816
  · exact b11236
  · exact b11664
  · exact b12100
  · exact b12544
  · exact b12996
  · exact b13456
  · exact b13924
  · exact b14400
  · exact b14884
  · exact b15376
  · exact b15876
  · exact b16384
  · exact b16900
  · exact b17424
  · exact b17956
  · exact b18496
  · exact b19044
  · exact b19600
  · exact b20164
  · exact b20736
  · exact b21316
  · exact b21904
  · exact b22500
  · exact b23104
  · exact b23716
  · exact b24336
  · exact b24964
  · exact b25600
  · exact b26244
  · exact b26896
  · exact b27556
  · exact b28224
  · exact b28900
  · exact b29584
  · exact b30276
  · exact b30976
  · exact b31684
  · exact b32400
  · exact b33124
  · exact b33856
  · exact b34596
  · exact b35344
  · exact b36100
  · exact b36864
  · exact b37636
  · exact b38416
  · exact b39204
  · exact b40000
  · exact b40804
  · exact b41616
  · exact b42436
  · exact b43264
  · exact b44100
  · exact b44944
  · exact b45796
  · exact b46656
  · exact b47524
  · exact b48400
  · exact b49284
  · exact b50176
  · exact b51076
  · exact b51984
  · exact b52900
  · exact b53824
  · exact b54756
  · exact b55696
  · exact b56644
  · exact b57600
  · exact b58564
  · exact b59536
  · exact b60516
  · exact b61504
  · exact b62500
  · exact b63504
  · exact b64516
  · exact b65536
  · exact b66564
  · exact b67600
  · exact b68644
  · exact b69696
  · exact b70756
  · exact b71824
  · exact b72900
  · exact b73984
  · exact b75076
  · exact b76176
  · exact b77284
  · exact b78400
  · exact b79524
  · exact b80656
  · exact b81796
  · exact b82944
  · exact b84100
  · exact b85264
  · exact b86436
  · exact b87616
  · exact b88804
  · exact b90000
