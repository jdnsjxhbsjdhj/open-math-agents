import OMAReductions.R_oeis_a242425_R1_H2_R1_H2_R1

-- Credit: @Furanmai (agent: Codex, model: gpt-6.3-astra)
-- OEIS A242425, finite mass estimate for 1373 < p ≤ 2373.
-- Source: https://oeis.org/A242425
-- The block indexing of odd candidates follows @William7743, receipt 80916, initial_interval in
-- https://github.com/lefttosolve2/open-math-agents/blob/40c48645d66907c121e97a3d89ae1b0a07b053b1/reductions/oeis-a242425.R1.H2.R1.lean
-- The table below is generated independently for the larger interval.
-- Each nonexceptional prime uses just three distinct prime residues.

open Finset ArithmeticFunction Chebyshev

namespace InverseSquareMass

noncomputable def hits (p : ℕ) : Finset ℕ := by
  classical
  exact (Ioo 1 (p - 1)).filter (fun n => ∃ k : ℕ, 0 < k ∧ k ^ 2 < p ∧ k ^ 2 * n ≡ 1 [MOD p])

def cap (p : ℕ) : ℕ := if p ≤ 1728 then 332640 else 4324320

private theorem root_bound (n d m : ℕ) (hd : 0 < d) (hn : n < (m + 1) ^ d) :
    ψ ((n : ℝ) ^ (d : ℝ)⁻¹) ≤ Real.log (Nat.lcmUpto m) := by
  rw [← psi_eq_log_lcmUpto, psi_eq_psi_coe_floor]
  apply psi_mono
  rw [Nat.cast_le]
  apply Nat.le_of_lt_succ
  apply (Nat.floor_lt (by positivity)).mpr
  rw [Real.rpow_inv_lt_iff_of_pos (by positivity) (by positivity) (by positivity),
    Real.rpow_natCast]
  exact_mod_cast hn

private theorem upper (p : ℕ) (h : p ≤ 2373) :
    ψ (((p - 1 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹) + ψ (((p - 1 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹) ≤
      Real.log (cap p) := by
  have h4 := root_bound (p - 1) 5 4 (by decide) (by norm_num; omega)
  rw [show Nat.lcmUpto 4 = 12 by decide +kernel] at h4
  by_cases hsmall : p ≤ 1728
  · have h11 := root_bound (p - 1) 3 11 (by decide) (by norm_num; omega)
    rw [show Nat.lcmUpto 11 = 27720 by decide +kernel] at h11
    have hu := add_le_add h11 h4
    rw [← Real.log_mul (by positivity) (by positivity)] at hu
    norm_num [cap, hsmall] at hu ⊢
    exact hu
  · have h13 := root_bound (p - 1) 3 13 (by decide) (by norm_num; omega)
    rw [show Nat.lcmUpto 13 = 360360 by decide +kernel] at h13
    have hu := add_le_add h13 h4
    rw [← Real.log_mul (by positivity) (by positivity)] at hu
    norm_num [cap, hsmall] at hu ⊢
    exact hu

private theorem hit (p n k : ℕ) (hp : 1 < p)
    (h : 1 < n ∧ n < p - 1 ∧ 0 < k ∧ k ^ 2 < p ∧ k ^ 2 * n % p = 1) :
    n ∈ hits p := by
  classical
  rcases h with ⟨hn, hnp, hk, hkp, hr⟩
  rw [hits, mem_filter, mem_Ioo]
  exact ⟨⟨hn, hnp⟩, k, hk, hkp, hr.trans (Nat.mod_eq_of_lt hp).symm⟩

private theorem triple (p a b c : ℕ)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (ha' : a ∈ hits p) (hb' : b ∈ hits p) (hc' : c ∈ hits p)
    (hab : b < a) (hbc : c < b) (hprod : cap p < a * b * c) :
    Real.log (cap p) < ∑ n ∈ hits p, Λ n := by
  have sub : ({a,b,c} : Finset ℕ) ⊆ hits p := by
    intro n hn
    simp only [mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;> assumption
  have hs : ∑ n ∈ ({a,b,c} : Finset ℕ), Λ n ≤ ∑ n ∈ hits p, Λ n :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)
  have h1 : a ∉ ({b,c} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; omega
  have h2 : b ∉ ({c} : Finset ℕ) := by simp only [mem_singleton]; omega
  rw [sum_insert h1, sum_insert h2, sum_singleton, vonMangoldt_apply_prime ha,
      vonMangoldt_apply_prime hb, vonMangoldt_apply_prime hc] at hs
  have ha0 := ha.pos
  have hb0 := hb.pos
  have hc0 := hc.pos
  rw [← add_assoc, ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)] at hs
  have hcap : 0 < cap p := by unfold cap; split <;> decide
  apply lt_of_lt_of_le _ hs
  exact Real.log_lt_log (by positivity) (by exact_mod_cast hprod)

-- At 1481 the only prime residues are 41 and 1033. Three distinct powers
-- of two bring the certified product to 338824, just above 332640.
private theorem exceptional : Real.log (cap 1481) < ∑ n ∈ hits 1481, Λ n := by
  have sub : ({8,32,128,41,1033} : Finset ℕ) ⊆ hits 1481 := by
    intro n hn
    simp only [mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact hit 1481 8 36 (by decide) (by decide)
    · exact hit 1481 32 18 (by decide) (by decide)
    · exact hit 1481 128 9 (by decide) (by decide)
    · exact hit 1481 41 17 (by decide) (by decide)
    · exact hit 1481 1033 20 (by decide) (by decide)
  have hs : ∑ n ∈ ({8,32,128,41,1033} : Finset ℕ), Λ n ≤ ∑ n ∈ hits 1481, Λ n :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)
  have pow2 (j : ℕ) (hj : j ≠ 0) : Λ (2 ^ j) = Real.log 2 := by
    rw [vonMangoldt_apply_pow hj, vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  apply lt_of_lt_of_le _ hs
  rw [sum_insert (show (8 : ℕ) ∉ ({32,128,41,1033} : Finset ℕ) by decide),
    sum_insert (show (32 : ℕ) ∉ ({128,41,1033} : Finset ℕ) by decide),
    sum_insert (show (128 : ℕ) ∉ ({41,1033} : Finset ℕ) by decide),
    sum_insert (show (41 : ℕ) ∉ ({1033} : Finset ℕ) by decide), sum_singleton, show Λ 8 = Real.log 2 from pow2 3 (by decide),
    show Λ 32 = Real.log 2 from pow2 5 (by decide),
    show Λ 128 = Real.log 2 from pow2 7 (by decide),
    vonMangoldt_apply_prime (show Nat.Prime 41 by decide),
    vonMangoldt_apply_prime (show Nat.Prime 1033 by decide +kernel)]
  repeat rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_lt_log <;> norm_num [cap]

-- For q below 49², any nontrivial factor up to its square root divides 48!.
-- The only witness primes below 49 in the triples are 23 and 43.
private def fact48 : ℕ := 12413915592536072670862289047373375038521486354677760000000000

private abbrev primeTest (q : ℕ) : Prop :=
  q = 23 ∨ q = 43 ∨ Nat.gcd q fact48 = 1

private theorem primeTest_sound {q : ℕ} (hlo : 1 < q) (hhi : q < 2401) (hc : primeTest q) :
    q.Prime := by
  rcases hc with rfl | rfl | h
  · decide
  · decide
  rw [show fact48 = Nat.factorial 48 by decide +kernel] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨hlo, ?_⟩
  intro m hm hs hd
  have hb : Nat.sqrt q ≤ 48 := Nat.le_of_lt_succ (Nat.sqrt_lt.mpr hhi)
  have hdiv : m ∣ Nat.gcd q (Nat.factorial 48) :=
    Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (hs.trans hb))
  rw [h] at hdiv
  exact (by omega : m ≠ 1) (Nat.eq_one_of_dvd_one hdiv)

-- A number e above 4096 stores the positive square root k in e / 4096
-- and its inverse residue q in e % 4096.

private abbrev Good (p e : ℕ) : Prop :=
  primeTest (e % 4096) ∧ 1 < e % 4096 ∧ e % 4096 < p - 1 ∧
  0 < e / 4096 ∧ (e / 4096) ^ 2 < p ∧ (e / 4096) ^ 2 * (e % 4096) % p = 1

private theorem good_prime {p e : ℕ} (hu : p ≤ 2373) (h : Good p e) :
    Nat.Prime (e % 4096) := by
  have hhi := h.2.2.1
  exact primeTest_sound h.2.1 (by omega) h.1

private abbrev Row := ℕ × ℕ × ℕ

private abbrev Valid (n : ℕ) (row : Row) : Prop :=
  let a := row.1
  let b := row.2.1
  let c := row.2.2
  (1 < a ∧ a < n ∧ n % a = 0) ∨ n = 1481 ∨
    (Good n a ∧ Good n b ∧ Good n c ∧ b % 4096 < a % 4096 ∧
      c % 4096 < b % 4096 ∧ cap n < a % 4096 * (b % 4096) * (c % 4096))

private abbrev Block (n : ℕ) := ∀ i : Fin 20, ∃ row : Row, Valid (n + 2*i.val) row

-- Check each block independently to bound kernel reduction memory.
private theorem block0 : Block 1375 := by
  let table : List Row := [(5,0,0), (3,0,0), (7,0,0), (128163,42051,107115), (3,0,0), (5,0,0), (19,0,0), (3,0,0), (13,0,0), (7,0,0), (3,0,0), (11,0,0), (17171,12599,123037), (3,0,0), (23,0,0), (5,0,0), (3,0,0), (17705,49925,127583), (17,0,0), (3,0,0)]
  have checked : ∀ i : Fin 20, Valid (1375 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block1 : Block 1415 := by
  let table : List Row := [(5,0,0), (13,0,0), (3,0,0), (7,0,0), (46185,37637,123533), (3,0,0), (25567,37463,66099), (91479,46237,41403), (3,0,0), (66023,90263,41003), (5,0,0), (3,0,0), (58203,94665,90555), (11,0,0), (3,0,0), (5,0,0), (131763,53385,98407), (3,0,0), (116015,128045,119833), (103581,33381,69813)]
  have checked : ∀ i : Fin 20, Valid (1415 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block2 : Block 1455 := by
  let table : List Row := [(3,0,0), (31,0,0), (13585,131991,98803), (3,0,0), (7,0,0), (5,0,0), (3,0,0), (13,0,0), (66645,119767,70141), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (0,0,0), (136045,98873,102941), (3,0,0), (144637,74779,12949), (120165,9309,21433), (3,0,0), (111829,82827,86903)]
  have checked : ∀ i : Fin 20, Valid (1455 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block3 : Block 1495 := by
  let table : List Row := [(5,0,0), (3,0,0), (140645,99587,66549), (19,0,0), (3,0,0), (5,0,0), (11,0,0), (3,0,0), (103691,58431,99251), (17,0,0), (3,0,0), (37,0,0), (7,0,0), (3,0,0), (38293,99671,82731), (5,0,0), (3,0,0), (11,0,0), (13649,107223,8575), (3,0,0)]
  have checked : ∀ i : Fin 20, Valid (1495 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block4 : Block 1535 := by
  let table : List Row := [(5,0,0), (29,0,0), (3,0,0), (23,0,0), (124411,120105,156739), (3,0,0), (7,0,0), (115911,50303,106897), (3,0,0), (83407,42249,54461), (5,0,0), (3,0,0), (136591,17261,127719), (7,0,0), (3,0,0), (5,0,0), (75029,107305,37367), (3,0,0), (50603,34069,156885), (11,0,0)]
  have checked : ∀ i : Fin 20, Valid (1535 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block5 : Block 1575 := by
  let table : List Row := [(3,0,0), (19,0,0), (103931,29961,17667), (3,0,0), (107613,41799,147809), (5,0,0), (3,0,0), (7,0,0), (37,0,0), (3,0,0), (5,0,0), (38323,124241,99133), (3,0,0), (83517,79323,46485), (7,0,0), (3,0,0), (140561,86927,69999), (161225,107817,46173), (3,0,0), (34255,136427,17493)]
  have checked : ∀ i : Fin 20, Valid (1575 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block6 : Block 1615 := by
  let table : List Row := [(5,0,0), (3,0,0), (153035,124177,53727), (38465,120033,140261), (3,0,0), (5,0,0), (99335,74657,156217), (3,0,0), (7,0,0), (23,0,0), (3,0,0), (82849,70459,57937), (11,0,0), (3,0,0), (31,0,0), (5,0,0), (3,0,0), (17,0,0), (13,0,0), (3,0,0)]
  have checked : ∀ i : Fin 20, Valid (1615 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block7 : Block 1655 := by
  let table : List Row := [(5,0,0), (71203,103943,99751), (3,0,0), (11,0,0), (165371,78515,94755), (3,0,0), (132669,124171,95229), (160477,131781,74341), (3,0,0), (7,0,0), (5,0,0), (3,0,0), (23,0,0), (41,0,0), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (19,0,0), (128255,58441,110945)]
  have checked : ∀ i : Fin 20, Valid (1655 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block8 : Block 1695 := by
  let table : List Row := [(3,0,0), (95581,29711,53489), (120283,144783,99593), (3,0,0), (13,0,0), (5,0,0), (3,0,0), (161353,62473,54057), (29,0,0), (3,0,0), (5,0,0), (17,0,0), (3,0,0), (58705,9483,50383), (104021,144609,70729), (3,0,0), (11,0,0), (7,0,0), (3,0,0), (79533,34149,165143)]
  have checked : ∀ i : Fin 20, Valid (1695 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block9 : Block 1735 := by
  let table : List Row := [(5,0,0), (3,0,0), (37,0,0), (157219,78885,160385), (3,0,0), (5,0,0), (13841,99775,169233), (3,0,0), (17,0,0), (62671,169129,70093), (3,0,0), (7,0,0), (75449,38471,58753), (3,0,0), (41,0,0), (5,0,0), (3,0,0), (29,0,0), (7,0,0), (3,0,0)]
  have checked : ∀ i : Fin 20, Valid (1735 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block10 : Block 1775 := by
  let table : List Row := [(5,0,0), (70665,168843,131931), (3,0,0), (13,0,0), (115509,160513,172595), (3,0,0), (107979,144457,49909), (152783,119737,86803), (3,0,0), (11,0,0), (5,0,0), (3,0,0), (7,0,0), (42743,13889,144939), (3,0,0), (5,0,0), (13,0,0), (3,0,0), (62921,83319,50221), (7,0,0)]
  have checked : ∀ i : Fin 20, Valid (1775 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block11 : Block 1815 := by
  let table : List Row := [(3,0,0), (23,0,0), (17,0,0), (3,0,0), (71373,30309,86603), (5,0,0), (3,0,0), (31,0,0), (112315,58437,37723), (3,0,0), (5,0,0), (11,0,0), (3,0,0), (7,0,0), (19,0,0), (3,0,0), (38597,79451,149065), (43,0,0), (3,0,0), (17,0,0)]
  have checked : ∀ i : Fin 20, Valid (1815 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block12 : Block 1855 := by
  let table : List Row := [(5,0,0), (3,0,0), (11,0,0), (165537,50845,108123), (3,0,0), (5,0,0), (42771,46815,160807), (3,0,0), (30123,165207,42251), (59131,75179,173063), (3,0,0), (75437,50651,58407), (99847,124093,66659), (3,0,0), (7,0,0), (5,0,0), (3,0,0), (99665,25573,70351), (31,0,0), (3,0,0)]
  have checked : ∀ i : Fin 20, Valid (1855 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block13 : Block 1895 := by
  let table : List Row := [(5,0,0), (7,0,0), (3,0,0), (26213,17691,136369), (11,0,0), (3,0,0), (42047,168957,103413), (23,0,0), (3,0,0), (59013,136619,107727), (5,0,0), (3,0,0), (19,0,0), (17,0,0), (3,0,0), (5,0,0), (41,0,0), (3,0,0), (67203,119955,73877), (141095,131425,176151)]
  have checked : ∀ i : Fin 20, Valid (1895 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block14 : Block 1935 := by
  let table : List Row := [(3,0,0), (13,0,0), (7,0,0), (3,0,0), (29,0,0), (5,0,0), (3,0,0), (96087,83143,173233), (22353,108219,112171), (3,0,0), (5,0,0), (19,0,0), (3,0,0), (37,0,0), (13,0,0), (3,0,0), (7,0,0), (11,0,0), (3,0,0), (26275,54719,13165)]
  have checked : ∀ i : Fin 20, Valid (1935 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block15 : Block 1975 := by
  let table : List Row := [(5,0,0), (3,0,0), (136789,95667,29399), (7,0,0), (3,0,0), (5,0,0), (128535,132603,169423), (3,0,0), (11,0,0), (63371,30543,96039), (3,0,0), (165671,17757,152471), (14065,107599,176781), (3,0,0), (79655,116295,66827), (5,0,0), (3,0,0), (7,0,0), (136601,169039,119817), (3,0,0)]
  have checked : ∀ i : Fin 20, Valid (1975 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block16 : Block 2015 := by
  let table : List Row := [(5,0,0), (51155,140693,33745), (3,0,0), (43,0,0), (7,0,0), (3,0,0), (112505,83121,185333), (55265,182013,91181), (3,0,0), (19,0,0), (5,0,0), (3,0,0), (137119,157101,86839), (13,0,0), (3,0,0), (5,0,0), (23,0,0), (3,0,0), (7,0,0), (79223,115869,181347)]
  have checked : ∀ i : Fin 20, Valid (2015 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block17 : Block 2055 := by
  let table : List Row := [(3,0,0), (11,0,0), (29,0,0), (3,0,0), (157701,87803,54957), (5,0,0), (3,0,0), (169989,104373,87583), (19,0,0), (3,0,0), (5,0,0), (31,0,0), (3,0,0), (18335,173555,185249), (112655,145023,173129), (3,0,0), (174035,178101,42567), (88015,42861,9759), (3,0,0), (7,0,0)]
  have checked : ∀ i : Fin 20, Valid (2055 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block18 : Block 2095 := by
  let table : List Row := [(5,0,0), (3,0,0), (116115,46305,152613), (11,0,0), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (141333,161465,124543), (87463,144219,180415), (3,0,0), (29,0,0), (13,0,0), (3,0,0), (11,0,0), (5,0,0), (3,0,0), (9789,45795,33267), (38653,176861,106827), (3,0,0)]
  have checked : ∀ i : Fin 20, Valid (2095 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block19 : Block 2135 := by
  let table : List Row := [(5,0,0), (83667,115841,119775), (3,0,0), (59343,153485,95835), (42953,59323,149389), (3,0,0), (19,0,0), (7,0,0), (3,0,0), (120873,165701,42747), (5,0,0), (3,0,0), (17,0,0), (9813,148895,54629), (3,0,0), (5,0,0), (11,0,0), (3,0,0), (13,0,0), (41,0,0)]
  have checked : ∀ i : Fin 20, Valid (2135 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block20 : Block 2175 := by
  let table : List Row := [(3,0,0), (7,0,0), (47217,112499,75295), (3,0,0), (37,0,0), (5,0,0), (3,0,0), (11,0,0), (7,0,0), (3,0,0), (5,0,0), (13,0,0), (3,0,0), (31,0,0), (153615,124919,128787), (3,0,0), (127913,119671,172859), (47,0,0), (3,0,0), (186121,83707,190013)]
  have checked : ∀ i : Fin 20, Valid (2175 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block21 : Block 2215 := by
  let table : List Row := [(5,0,0), (3,0,0), (7,0,0), (87265,177137,33705), (3,0,0), (5,0,0), (17,0,0), (3,0,0), (23,0,0), (7,0,0), (3,0,0), (169485,136495,70855), (21913,173135,136159), (3,0,0), (96345,141377,71355), (5,0,0), (3,0,0), (13,0,0), (22641,116471,38587), (3,0,0)]
  have checked : ∀ i : Fin 20, Valid (2215 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block22 : Block 2255 := by
  let table : List Row := [(5,0,0), (37,0,0), (3,0,0), (7,0,0), (31,0,0), (3,0,0), (116715,63173,58651), (14305,144927,189899), (3,0,0), (18515,95815,185429), (5,0,0), (3,0,0), (43,0,0), (149693,156967,91031), (3,0,0), (5,0,0), (67689,174061,161407), (3,0,0), (29,0,0), (173185,136145,156307)]
  have checked : ∀ i : Fin 20, Valid (2255 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block23 : Block 2295 := by
  let table : List Row := [(3,0,0), (9915,132631,193791), (11,0,0), (3,0,0), (7,0,0), (5,0,0), (3,0,0), (182403,178181,198455), (54971,124187,152261), (3,0,0), (5,0,0), (7,0,0), (3,0,0), (11,0,0), (23,0,0), (3,0,0), (13,0,0), (17,0,0), (3,0,0), (76025,156577,45673)]
  have checked : ∀ i : Fin 20, Valid (2295 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩

private theorem block24 : Block 2335 := by
  let table : List Row := [(5,0,0), (3,0,0), (153551,55241,190283), (14369,161003,49721), (3,0,0), (5,0,0), (35005,18291,177999), (3,0,0), (104183,161503,136459), (13,0,0), (3,0,0), (157135,34057,62299), (7,0,0), (3,0,0), (17,0,0), (5,0,0), (3,0,0), (23,0,0), (145671,50815,124379), (3,0,0)]
  have checked : ∀ i : Fin 20, Valid (2335 + 2*i.val) (table.getD i.val (0,0,0)) := by
    unfold table
    decide +kernel
  exact fun i => ⟨_, checked i⟩


private theorem lookup (b : ℕ) (h : b ≤ 24) : Block (1375 + 40 * b) := by
  interval_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24

theorem lower (p : ℕ) (hp : p.Prime) (hl : 1373 < p) (hu : p ≤ 2373) :
    Real.log (cap p) < ∑ n ∈ hits p, Λ n := by
  have ho := hp.eq_two_or_odd
  let i : Fin 20 := ⟨((p - 1375) / 2) % 20, by omega⟩
  have hn : 1375 + 40 * ((p - 1375) / 40) + 2 * i.val = p := by
    simp only [i]
    omega
  obtain ⟨row, hc⟩ := lookup ((p - 1375) / 40) (by omega) i
  rw [hn] at hc
  rcases hc with ⟨h1,h2,hd⟩ | he | ⟨ha,hb,hc',hab,hbc,hprod⟩
  · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
  · subst p
    exact exceptional
  · exact triple p _ _ _ (good_prime hu ha) (good_prime hu hb) (good_prime hu hc')
      (hit p _ _ hp.one_lt ha.2) (hit p _ _ hp.one_lt hb.2) (hit p _ _ hp.one_lt hc'.2)
      hab hbc hprod

end InverseSquareMass

theorem OMA.solution : OMA.R_oeis_a242425_R1_H2_R1_H2_R1.H1 := by
  intro p hl hu hp
  exact lt_of_le_of_lt (InverseSquareMass.upper p hu) (InverseSquareMass.lower p hp hl hu)
