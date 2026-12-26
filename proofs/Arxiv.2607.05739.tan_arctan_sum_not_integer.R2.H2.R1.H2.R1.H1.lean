import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Certified 84-digit exclusion of all half-periods 57 <= k <= 113 (2^128 <= n < 2^256).

This proves OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1.H1,
extending the verified non-integrality range of tan(arctan 1 + ... + arctan n)
across all unsigned 256-bit integers (2^128 <= n < 2^256).

Method:
1. Pure-integer alternating series at scale 10^84 with Machin formula gives an 81-digit enclosure of pi.
2. Order-14 rational telescoping accelerates the phaseDefect tail from M = 1200 with error <= 4 * 10^-84.
3. Chunked pure-integer arctan sums for k = 2..1200 and 90-term pure-integer log series give an
   80-digit enclosure of the phase constant c.
4. For each k in [57, 113], an explicit integer pair (l_k, l_k + 1) straddles k * pi / 2 - c on
   the logarithmic scale; monotonicity of log(x + 1/2) + 1/(3 * x^2) excludes every candidate.
-/

namespace OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H1

open Arxiv.«2607.05739» Finset Filter
open scoped Topology

private def S : ℕ := 10 ^ 84

private lemma nat_div_le_real (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma real_div_le_nat_div_add_one (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((a / b : ℕ) : ℝ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h : a < (a / b + 1) * b := by
    have := Nat.div_add_mod a b
    have := Nat.mod_lt a hb
    nlinarith
  have h' : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast h
  linarith

-- Section 1: Pure-integer alternating arctan series and pi enclosure

private def evalAtan (k pairs : ℕ) : ℤ × ℤ :=
  let st : ℕ × ℕ × ℕ := Nat.rec (k, 0, 0) (fun n acc =>
    let pw := acc.1
    let k2 := k * k
    let d0 := (4 * n + 1) * pw
    let pw1 := pw * k2
    let d1 := (4 * n + 3) * pw1
    (pw1 * k2, acc.2.1 + S / d0, acc.2.2 + S / d1)) pairs
  let last := S / ((4 * pairs + 1) * st.1)
  ((st.2.1 : ℤ) - (st.2.2 : ℤ) - (pairs : ℤ),
    (st.2.1 : ℤ) + (pairs : ℤ) - (st.2.2 : ℤ) + (last : ℤ) + 1)

private lemma evalAtan_spec (k pairs : ℕ) (hk : 2 ≤ k) :
    ((evalAtan k pairs).1 : ℝ) ≤ (S : ℝ) * Real.arctan (1 / (k : ℝ)) ∧
    (S : ℝ) * Real.arctan (1 / (k : ℝ)) ≤ ((evalAtan k pairs).2 : ℝ) := by
  let step : ℕ → ℕ × ℕ × ℕ := Nat.rec (k, 0, 0) (fun n acc =>
    let pw := acc.1
    let k2 := k * k
    let d0 := (4 * n + 1) * pw
    let pw1 := pw * k2
    let d1 := (4 * n + 3) * pw1
    (pw1 * k2, acc.2.1 + S / d0, acc.2.2 + S / d1))
  have hspec (n : ℕ) :
      (step n).1 = k ^ (4 * n + 1) ∧
      (step n).2.1 = ∑ i ∈ range n, S / ((4 * i + 1) * k ^ (4 * i + 1)) ∧
      (step n).2.2 = ∑ i ∈ range n, S / ((4 * i + 3) * k ^ (4 * i + 3)) := by
    induction n with
    | zero => simp [step]
    | succ n ih =>
      obtain ⟨hpw, hev, hod⟩ := ih
      change ((step n).1 * (k * k) * (k * k) = _) ∧
        ((step n).2.1 + S / ((4 * n + 1) * (step n).1) = _) ∧
        ((step n).2.2 + S / ((4 * n + 3) * ((step n).1 * (k * k))) = _)
      rw [hpw, hev, hod, sum_range_succ, sum_range_succ]
      refine ⟨by ring, rfl, ?_⟩
      congr 2; ring
  let x : ℝ := 1 / (k : ℝ)
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hx : 0 < x := by dsimp [x]; positivity
  have h1 : x < 1 := (div_lt_one (by linarith : (0 : ℝ) < k)).mpr hk1
  let f (i : ℕ) := x ^ (2 * i + 1) / (2 * i + 1 : ℕ)
  have ha : Antitone f := by
    intro i j hij; dsimp only [f]
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · exact pow_le_pow_of_le_one hx.le h1.le (by omega)
    · exact_mod_cast (show 2 * i + 1 ≤ 2 * j + 1 by omega)
  have hconv : Tendsto (fun n => ∑ i ∈ range n, (-1) ^ i * f i) atTop (𝓝 (Real.arctan x)) := by
    simpa only [f, ← mul_div_assoc] using
      (Real.hasSum_arctan (by simpa [Real.norm_eq_abs, abs_of_pos hx] using h1)).tendsto_sum_nat
  have hlo := ha.alternating_series_le_tendsto hconv pairs
  have hhi := ha.tendsto_le_alternating_series hconv pairs
  have hpair (n : ℕ) : ∑ i ∈ range (2 * n), (-1) ^ i * f i =
      (∑ i ∈ range n, f (2 * i)) - (∑ i ∈ range n, f (2 * i + 1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, sum_range_succ]
      simp [pow_mul, pow_succ]; ring
  have hf_eq (m : ℕ) : (S : ℝ) * f m = (S : ℝ) / (((2 * m + 1) * k ^ (2 * m + 1) : ℕ) : ℝ) := by
    dsimp only [f, x]; push_cast; rw [one_div_pow, div_div, mul_comm ((k : ℝ) ^ (2 * m + 1))]; ring
  have hSpos : (0 : ℝ) ≤ (S : ℝ) := by positivity
  obtain ⟨hpw, hev, hod⟩ := hspec pairs
  have hev_lo : ((step pairs).2.1 : ℝ) ≤ ∑ i ∈ range pairs, (S : ℝ) * f (2 * i) := by
    rw [hev, Nat.cast_sum]; apply sum_le_sum; intro i _; rw [hf_eq (2 * i)]
    simpa only [show 2 * (2 * i) + 1 = 4 * i + 1 by omega] using
      nat_div_le_real S ((4 * i + 1) * k ^ (4 * i + 1)) (by positivity)
  have hev_hi : ∑ i ∈ range pairs, (S : ℝ) * f (2 * i) ≤ ((step pairs).2.1 : ℝ) + pairs := by
    rw [hev, Nat.cast_sum]
    have : (∑ i ∈ range pairs, ((S / ((4 * i + 1) * k ^ (4 * i + 1)) : ℕ) : ℝ)) + (pairs : ℝ) =
        ∑ i ∈ range pairs, (((S / ((4 * i + 1) * k ^ (4 * i + 1)) : ℕ) : ℝ) + 1) := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [this]; apply sum_le_sum; intro i _; rw [hf_eq (2 * i)]
    simpa only [show 2 * (2 * i) + 1 = 4 * i + 1 by omega] using
      real_div_le_nat_div_add_one S ((4 * i + 1) * k ^ (4 * i + 1)) (by positivity)
  have hod_lo : ((step pairs).2.2 : ℝ) ≤ ∑ i ∈ range pairs, (S : ℝ) * f (2 * i + 1) := by
    rw [hod, Nat.cast_sum]; apply sum_le_sum; intro i _; rw [hf_eq (2 * i + 1)]
    simpa only [show 2 * (2 * i + 1) + 1 = 4 * i + 3 by omega] using
      nat_div_le_real S ((4 * i + 3) * k ^ (4 * i + 3)) (by positivity)
  have hod_hi : ∑ i ∈ range pairs, (S : ℝ) * f (2 * i + 1) ≤ ((step pairs).2.2 : ℝ) + pairs := by
    rw [hod, Nat.cast_sum]
    have : (∑ i ∈ range pairs, ((S / ((4 * i + 3) * k ^ (4 * i + 3)) : ℕ) : ℝ)) + (pairs : ℝ) =
        ∑ i ∈ range pairs, (((S / ((4 * i + 3) * k ^ (4 * i + 3)) : ℕ) : ℝ) + 1) := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [this]; apply sum_le_sum; intro i _; rw [hf_eq (2 * i + 1)]
    simpa only [show 2 * (2 * i + 1) + 1 = 4 * i + 3 by omega] using
      real_div_le_nat_div_add_one S ((4 * i + 3) * k ^ (4 * i + 3)) (by positivity)
  have hlast : (S : ℝ) * f (2 * pairs) ≤ ((S / ((4 * pairs + 1) * (step pairs).1) : ℕ) : ℝ) + 1 := by
    rw [hf_eq (2 * pairs), hpw]
    simpa only [show 2 * (2 * pairs) + 1 = 4 * pairs + 1 by omega] using
      real_div_le_nat_div_add_one S ((4 * pairs + 1) * k ^ (4 * pairs + 1)) (by positivity)
  have hlo' : (S : ℝ) * ((∑ i ∈ range pairs, f (2 * i)) - ∑ i ∈ range pairs, f (2 * i + 1)) ≤
      (S : ℝ) * Real.arctan x := by
    rw [← hpair]; exact mul_le_mul_of_nonneg_left hlo hSpos
  have hhi' : (S : ℝ) * Real.arctan x ≤
      (S : ℝ) * ((∑ i ∈ range pairs, f (2 * i)) - (∑ i ∈ range pairs, f (2 * i + 1)) + f (2 * pairs)) := by
    have hsum : ∑ i ∈ range (2 * pairs + 1), (-1) ^ i * f i =
        (∑ i ∈ range pairs, f (2 * i)) - (∑ i ∈ range pairs, f (2 * i + 1)) + f (2 * pairs) := by
      rw [sum_range_succ, hpair]; simp [pow_mul]
    rw [← hsum]; exact mul_le_mul_of_nonneg_left hhi hSpos
  rw [mul_sub, mul_sum, mul_sum] at hlo'
  rw [mul_add, mul_sub, mul_sum, mul_sum] at hhi'
  unfold evalAtan
  change ((((step pairs).2.1 : ℤ) - ((step pairs).2.2 : ℤ) - (pairs : ℤ) : ℤ) : ℝ) ≤ (S : ℝ) * Real.arctan x ∧
    (S : ℝ) * Real.arctan x ≤ ((((step pairs).2.1 : ℤ) + (pairs : ℤ) - ((step pairs).2.2 : ℤ) +
      ((S / ((4 * pairs + 1) * (step pairs).1) : ℕ) : ℤ) + 1 : ℤ) : ℝ)
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  exact ⟨((sub_le_sub hev_lo hod_hi).trans hlo').trans_eq' (by ring),
    hhi'.trans ((add_le_add (sub_le_sub hev_hi hod_lo) hlast).trans_eq (by ring))⟩

private theorem evalAtan_5 : evalAtan 5 32 = (197395559849880758370049765194790293447585103787852101517688940241033969978243785703, 197395559849880758370049765194790293447585103787852101517688940241033969978243785768) := by
  dsimp -iota only [evalAtan, S]; decide +kernel
private theorem evalAtan_239 : evalAtan 239 10 = (4184076002074723864538214959285452741048065307631950827019612887181778341422893264, 4184076002074723864538214959285452741048065307631950827019612887181778341422893285) := by
  dsimp -iota only [evalAtan, S]; decide +kernel

private theorem pi_bounds :
    (3141592653589793238462643383279502884197169399375105820974944592307816406286208998108 : ℝ) ≤ (S : ℝ) * Real.pi ∧
    (S : ℝ) * Real.pi ≤ (3141592653589793238462643383279502884197169399375105820974944592307816406286208999232 : ℝ) := by
  have h5 := evalAtan_spec 5 32 (by decide)
  have h239 := evalAtan_spec 239 10 (by decide)
  rw [evalAtan_5] at h5
  rw [evalAtan_239] at h239
  have hmach := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have hpi : (S : ℝ) * Real.pi =
      16 * ((S : ℝ) * Real.arctan (1 / (5 : ℝ))) - 4 * ((S : ℝ) * Real.arctan (1 / (239 : ℝ))) := by
    have h1 : (5 : ℝ)⁻¹ = 1 / (5 : ℝ) := by ring
    have h2 : (239 : ℝ)⁻¹ = 1 / (239 : ℝ) := by ring
    rw [h1, h2] at hmach
    linarith [congrArg (fun z : ℝ => 4 * (S : ℝ) * z) hmach]
  rw [hpi]
  norm_num at h5 h239 ⊢
  constructor <;> linarith

-- Section 2: Chunked anchor sum sum_{k=2}^{1200} arctan(1/k)

private def pairsFor (k : ℕ) : ℕ :=
  if k ≤ 2 then 71
  else if k ≤ 3 then 45
  else if k ≤ 5 then 36
  else if k ≤ 10 then 28
  else if k ≤ 30 then 21
  else if k ≤ 100 then 15
  else if k ≤ 300 then 11
  else 9

private def chunkAtan (start cnt : ℕ) : ℤ × ℤ :=
  Nat.rec (0, 0) (fun i acc =>
    let b := evalAtan (start + i) (pairsFor (start + i))
    (acc.1 + b.1, acc.2 + b.2)) cnt

private lemma chunkAtan_spec (start cnt : ℕ) (hs : 2 ≤ start) :
    ((chunkAtan start cnt).1 : ℝ) ≤
      ∑ i ∈ range cnt, (S : ℝ) * Real.arctan (1 / ((start + i : ℕ) : ℝ)) ∧
    ∑ i ∈ range cnt, (S : ℝ) * Real.arctan (1 / ((start + i : ℕ) : ℝ)) ≤
      ((chunkAtan start cnt).2 : ℝ) := by
  induction cnt with
  | zero => simp [chunkAtan]
  | succ m ih =>
    have hb := evalAtan_spec (start + m) (pairsFor (start + m)) (by omega)
    change (((chunkAtan start m).1 + (evalAtan (start + m) (pairsFor (start + m))).1 : ℤ) : ℝ) ≤ _ ∧
      _ ≤ (((chunkAtan start m).2 + (evalAtan (start + m) (pairsFor (start + m))).2 : ℤ) : ℝ)
    rw [sum_range_succ, Int.cast_add, Int.cast_add]
    exact ⟨add_le_add ih.1 hb.1, add_le_add ih.2 hb.2⟩

private theorem anchorChunk_0 : chunkAtan 2 120 = (4316170531969795262697196710319229824483593768034449075705561323876943154481461738145, 4316170531969795262697196710319229824483593768034449075705561323876943154481461742323) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, S]; decide +kernel
private theorem anchorChunk_1 : chunkAtan 122 120 = (686944670271096598791884396357546503969382667280887050123738556556548838384780382002, 686944670271096598791884396357546503969382667280887050123738556556548838384780384762) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, S]; decide +kernel
private theorem anchorChunk_2 : chunkAtan 242 120 = (403390590619848670751264892764719893568913744678734767761776183239969171322664356376, 403390590619848670751264892764719893568913744678734767761776183239969171322664358892) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, S]; decide +kernel
private theorem anchorChunk_3 : chunkAtan 362 120 = (286643494045198237716171740816268329547437722379905415686463166394620284740180604861, 286643494045198237716171740816268329547437722379905415686463166394620284740180607141) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, S]; decide +kernel
private theorem anchorChunk_4 : chunkAtan 482 120 = (222519981399123532260695512671737573818346119322629004435502059449236468841605470262, 222519981399123532260695512671737573818346119322629004435502059449236468841605472542) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, S]; decide +kernel
private theorem anchorChunk_5 : chunkAtan 602 120 = (181905667186883385279699888998151579156506753252090994050051936490583502304238844277, 181905667186883385279699888998151579156506753252090994050051936490583502304238846557) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, S]; decide +kernel
private theorem anchorChunk_6 : chunkAtan 722 120 = (153853529414122793543039280632689368572328562442488590865908264602233477922718343439, 153853529414122793543039280632689368572328562442488590865908264602233477922718345719) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, S]; decide +kernel
private theorem anchorChunk_7 : chunkAtan 842 120 = (133308482544096125041574965661481859315529139016582224671929635681900284747237532724, 133308482544096125041574965661481859315529139016582224671929635681900284747237535004) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, S]; decide +kernel
private theorem anchorChunk_8 : chunkAtan 962 120 = (117609633130102209277146727541185844089210547699989859341499425741077526286907304096, 117609633130102209277146727541185844089210547699989859341499425741077526286907306376) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, S]; decide +kernel
private theorem anchorChunk_9 : chunkAtan 1082 119 = (104389136706516304967747547446475759363213453114413394537861748673256621584418482347, 104389136706516304967747547446475759363213453114413394537861748673256621584418484608) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, S]; decide +kernel

private theorem angleSum_1200_bounds :
    (7392133880684231429942082509029362256933754827065946832424028448783323432187765308056 : ℝ) ≤ (S : ℝ) * angleSum 1200 ∧
    (S : ℝ) * angleSum 1200 ≤ (7392133880684231429942082509029362256933754827065946832424028448783323432187765333733 : ℝ) := by
  let g (k : ℕ) : ℝ := (S : ℝ) * Real.arctan (1 / (k : ℝ))
  have hIcc : (S : ℝ) * angleSum 1200 = g 1 + ∑ i ∈ range 1199, g (2 + i) := by
    unfold angleSum
    rw [mul_sum]
    have hins : Icc 1 1200 = insert 1 (Icc 2 1200) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hins, sum_insert (by simp)]
    have h2 : ∑ x ∈ Icc 2 1200, g x = ∑ i ∈ range 1199, g (2 + i) := by
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, show 1200 + 1 - 2 = 1199 by decide]
    exact congrArg (g 1 + ·) h2
  have hsplit : ∑ i ∈ range 1199, g (2 + i) =
      (∑ i ∈ range 120, g (2 + i)) +
      (∑ i ∈ range 120, g (122 + i)) +
      (∑ i ∈ range 120, g (242 + i)) +
      (∑ i ∈ range 120, g (362 + i)) +
      (∑ i ∈ range 120, g (482 + i)) +
      (∑ i ∈ range 120, g (602 + i)) +
      (∑ i ∈ range 120, g (722 + i)) +
      (∑ i ∈ range 120, g (842 + i)) +
      (∑ i ∈ range 120, g (962 + i)) +
      (∑ i ∈ range 119, g (1082 + i)) := by
    have s0 := sum_range_add (fun i => g (2 + i)) 120 1079
    have s1 := sum_range_add (fun i => g (122 + i)) 120 959
    have s2 := sum_range_add (fun i => g (242 + i)) 120 839
    have s3 := sum_range_add (fun i => g (362 + i)) 120 719
    have s4 := sum_range_add (fun i => g (482 + i)) 120 599
    have s5 := sum_range_add (fun i => g (602 + i)) 120 479
    have s6 := sum_range_add (fun i => g (722 + i)) 120 359
    have s7 := sum_range_add (fun i => g (842 + i)) 120 239
    have s8 := sum_range_add (fun i => g (962 + i)) 120 119
    simp only [show ∀ a b i : ℕ, a + (b + i) = (a + b) + i by intros; omega] at s0 s1 s2 s3 s4 s5 s6 s7 s8
    linarith
  have c0 := chunkAtan_spec 2 120 (by decide); rw [anchorChunk_0] at c0
  have c1 := chunkAtan_spec 122 120 (by decide); rw [anchorChunk_1] at c1
  have c2 := chunkAtan_spec 242 120 (by decide); rw [anchorChunk_2] at c2
  have c3 := chunkAtan_spec 362 120 (by decide); rw [anchorChunk_3] at c3
  have c4 := chunkAtan_spec 482 120 (by decide); rw [anchorChunk_4] at c4
  have c5 := chunkAtan_spec 602 120 (by decide); rw [anchorChunk_5] at c5
  have c6 := chunkAtan_spec 722 120 (by decide); rw [anchorChunk_6] at c6
  have c7 := chunkAtan_spec 842 120 (by decide); rw [anchorChunk_7] at c7
  have c8 := chunkAtan_spec 962 120 (by decide); rw [anchorChunk_8] at c8
  have c9 := chunkAtan_spec 1082 119 (by decide); rw [anchorChunk_9] at c9
  have hg1 : g 1 = (S : ℝ) * Real.pi / 4 := by
    dsimp only [g]; norm_num [Real.arctan_one]; ring
  obtain ⟨hplo, hphi⟩ := pi_bounds
  rw [hIcc, hg1, hsplit]
  dsimp only [g]
  norm_num at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 ⊢
  constructor <;> linarith only [hplo, hphi, c0.1, c0.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c5.1, c5.2, c6.1, c6.2, c7.1, c7.2, c8.1, c8.2, c9.1, c9.2]

-- Section 3: Order-14 rational telescoping bound on the phaseDefect tail from M = 1200

private noncomputable def teleG (y : ℝ) : ℝ :=
  (5 : ℝ) / 24 * ((2 * y / (2 - y)) ^ 2 - (2 * y / (2 + y)) ^ 2) +
  (-19 : ℝ) / 192 * ((2 * y / (2 - y)) ^ 4 - (2 * y / (2 + y)) ^ 4) +
  (755 : ℝ) / 8064 * ((2 * y / (2 - y)) ^ 6 - (2 * y / (2 + y)) ^ 6) +
  (-2537 : ℝ) / 18432 * ((2 * y / (2 - y)) ^ 8 - (2 * y / (2 + y)) ^ 8) +
  (6585 : ℝ) / 22528 * ((2 * y / (2 - y)) ^ 10 - (2 * y / (2 + y)) ^ 10) +
  (-895973 : ℝ) / 1032192 * ((2 * y / (2 - y)) ^ 12 - (2 * y / (2 + y)) ^ 12) +
  (7249855 : ℝ) / 2064384 * ((2 * y / (2 - y)) ^ 14 - (2 * y / (2 + y)) ^ 14) +
  (-19741633 : ℝ) / 1048576 * ((2 * y / (2 - y)) ^ 16 - (2 * y / (2 + y)) ^ 16) +
  (81597358195 : ℝ) / 627572736 * ((2 * y / (2 - y)) ^ 18 - (2 * y / (2 + y)) ^ 18) +
  (-16380537581029 : ℝ) / 14533263360 * ((2 * y / (2 - y)) ^ 20 - (2 * y / (2 + y)) ^ 20) +
  (76359492893315 : ℝ) / 6366953472 * ((2 * y / (2 - y)) ^ 22 - (2 * y / (2 + y)) ^ 22) +
  (-433282628663911 : ℝ) / 2818572288 * ((2 * y / (2 - y)) ^ 24 - (2 * y / (2 + y)) ^ 24) +
  (770466476759639195 : ℝ) / 329772957696 * ((2 * y / (2 - y)) ^ 26 - (2 * y / (2 + y)) ^ 26) +
  (-936777680706996979 : ℝ) / 22548578304 * ((2 * y / (2 - y)) ^ 28 - (2 * y / (2 + y)) ^ 28)

private noncomputable def teleT (t : ℝ) : ℝ :=
  (5 : ℝ) / 24 / (t + 1 / 2) ^ 2 +
  (-19 : ℝ) / 192 / (t + 1 / 2) ^ 4 +
  (755 : ℝ) / 8064 / (t + 1 / 2) ^ 6 +
  (-2537 : ℝ) / 18432 / (t + 1 / 2) ^ 8 +
  (6585 : ℝ) / 22528 / (t + 1 / 2) ^ 10 +
  (-895973 : ℝ) / 1032192 / (t + 1 / 2) ^ 12 +
  (7249855 : ℝ) / 2064384 / (t + 1 / 2) ^ 14 +
  (-19741633 : ℝ) / 1048576 / (t + 1 / 2) ^ 16 +
  (81597358195 : ℝ) / 627572736 / (t + 1 / 2) ^ 18 +
  (-16380537581029 : ℝ) / 14533263360 / (t + 1 / 2) ^ 20 +
  (76359492893315 : ℝ) / 6366953472 / (t + 1 / 2) ^ 22 +
  (-433282628663911 : ℝ) / 2818572288 / (t + 1 / 2) ^ 24 +
  (770466476759639195 : ℝ) / 329772957696 / (t + 1 / 2) ^ 26 +
  (-936777680706996979 : ℝ) / 22548578304 / (t + 1 / 2) ^ 28

private lemma teleTerm_hasDerivAt (m : ℕ) (hm : 1 ≤ m) {y : ℝ} (h2m : 2 - y ≠ 0) (h2p : 2 + y ≠ 0) :
    HasDerivAt (fun z : ℝ => (2 * z / (2 - z)) ^ (2 * m) - (2 * z / (2 + z)) ^ (2 * m))
      ((2 * m : ℝ) * (2 * y) ^ (2 * m - 1) * 4 *
        (1 / (2 - y) ^ (2 * m + 1) - 1 / (2 + y) ^ (2 * m + 1))) y := by
  have hnum : HasDerivAt (fun z : ℝ => 2 * z) 2 y := by
    simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
  have hd1 : HasDerivAt (fun z : ℝ => 2 * z / (2 - z)) (4 / (2 - y) ^ 2) y := by
    have hsub : HasDerivAt (fun z : ℝ => 2 - z) (-1) y := (hasDerivAt_id y).const_sub 2
    convert hnum.div hsub h2m using 1 <;> first | rfl | skip
    field_simp [h2m]; ring
  have hd2 : HasDerivAt (fun z : ℝ => 2 * z / (2 + z)) (4 / (2 + y) ^ 2) y := by
    have hadd : HasDerivAt (fun z : ℝ => 2 + z) 1 y := (hasDerivAt_id y).const_add 2
    convert hnum.div hadd h2p using 1 <;> first | rfl | skip
    field_simp [h2p]; ring
  have hp1 := hd1.pow (2 * m)
  have hp2 := hd2.pow (2 * m)
  convert hp1.sub hp2 using 1 <;> first | rfl | skip
  have hpow_m : (2 - y) ^ (2 * m - 1) * (2 - y) ^ 2 = (2 - y) ^ (2 * m + 1) := by
    rw [← pow_add]; congr 1; omega
  have hpow_p : (2 + y) ^ (2 * m - 1) * (2 + y) ^ 2 = (2 + y) ^ (2 * m + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [div_pow, div_pow]
  have h1 : (2 * y) ^ (2 * m - 1) / (2 - y) ^ (2 * m - 1) * (4 / (2 - y) ^ 2) =
      (2 * y) ^ (2 * m - 1) * 4 * (1 / (2 - y) ^ (2 * m + 1)) := by
    rw [div_mul_div_comm, hpow_m]; ring
  have h2 : (2 * y) ^ (2 * m - 1) / (2 + y) ^ (2 * m - 1) * (4 / (2 + y) ^ 2) =
      (2 * y) ^ (2 * m - 1) * 4 * (1 / (2 + y) ^ (2 * m + 1)) := by
    rw [div_mul_div_comm, hpow_p]; ring
  rw [mul_assoc ((2 * m : ℕ) : ℝ), h1, mul_assoc ((2 * m : ℕ) : ℝ), h2]
  push_cast; ring

private lemma nonneg_on_small {f g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hz : f 0 = 0)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) a, HasDerivAt f (g x) x)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) a, 0 ≤ g x)
    {x : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a) : 0 ≤ f x := by
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) a)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hpos y (interior_subset hy))
  simpa only [hz] using mono (show (0 : ℝ) ∈ Set.Icc 0 a from ⟨le_rfl, ha.le⟩) ⟨hx, hxa⟩ hx

private lemma inv_pow_sub_inv_pow (k : ℕ) {y : ℝ} (h2m : 2 - y ≠ 0) (h2p : 2 + y ≠ 0) :
    1 / (2 - y) ^ k - 1 / (2 + y) ^ k = ((2 + y) ^ k - (2 - y) ^ k) / (4 - y ^ 2) ^ k := by
  rw [show (4 : ℝ) - y ^ 2 = (2 - y) * (2 + y) by ring, mul_pow]
  field_simp [h2m, h2p]

private lemma odd_diff_1 (y : ℝ) : (2 + y) ^ 3 - (2 - y) ^ 3 = 2 * y * ((12 : ℝ) + (1 : ℝ) * (y ^ 2)) := by ring
private lemma odd_diff_2 (y : ℝ) : (2 + y) ^ 5 - (2 - y) ^ 5 = 2 * y * ((80 : ℝ) + (40 : ℝ) * (y ^ 2) + (1 : ℝ) * (y ^ 2) ^ 2) := by ring
private lemma odd_diff_3 (y : ℝ) : (2 + y) ^ 7 - (2 - y) ^ 7 = 2 * y * ((448 : ℝ) + (560 : ℝ) * (y ^ 2) + (84 : ℝ) * (y ^ 2) ^ 2 + (1 : ℝ) * (y ^ 2) ^ 3) := by ring
private lemma odd_diff_4 (y : ℝ) : (2 + y) ^ 9 - (2 - y) ^ 9 = 2 * y * ((2304 : ℝ) + (5376 : ℝ) * (y ^ 2) + (2016 : ℝ) * (y ^ 2) ^ 2 + (144 : ℝ) * (y ^ 2) ^ 3 + (1 : ℝ) * (y ^ 2) ^ 4) := by ring
private lemma odd_diff_5 (y : ℝ) : (2 + y) ^ 11 - (2 - y) ^ 11 = 2 * y * ((11264 : ℝ) + (42240 : ℝ) * (y ^ 2) + (29568 : ℝ) * (y ^ 2) ^ 2 + (5280 : ℝ) * (y ^ 2) ^ 3 + (220 : ℝ) * (y ^ 2) ^ 4 + (1 : ℝ) * (y ^ 2) ^ 5) := by ring
private lemma odd_diff_6 (y : ℝ) : (2 + y) ^ 13 - (2 - y) ^ 13 = 2 * y * ((53248 : ℝ) + (292864 : ℝ) * (y ^ 2) + (329472 : ℝ) * (y ^ 2) ^ 2 + (109824 : ℝ) * (y ^ 2) ^ 3 + (11440 : ℝ) * (y ^ 2) ^ 4 + (312 : ℝ) * (y ^ 2) ^ 5 + (1 : ℝ) * (y ^ 2) ^ 6) := by ring
private lemma odd_diff_7 (y : ℝ) : (2 + y) ^ 15 - (2 - y) ^ 15 = 2 * y * ((245760 : ℝ) + (1863680 : ℝ) * (y ^ 2) + (3075072 : ℝ) * (y ^ 2) ^ 2 + (1647360 : ℝ) * (y ^ 2) ^ 3 + (320320 : ℝ) * (y ^ 2) ^ 4 + (21840 : ℝ) * (y ^ 2) ^ 5 + (420 : ℝ) * (y ^ 2) ^ 6 + (1 : ℝ) * (y ^ 2) ^ 7) := by ring
private lemma odd_diff_8 (y : ℝ) : (2 + y) ^ 17 - (2 - y) ^ 17 = 2 * y * ((1114112 : ℝ) + (11141120 : ℝ) * (y ^ 2) + (25346048 : ℝ) * (y ^ 2) ^ 2 + (19914752 : ℝ) * (y ^ 2) ^ 3 + (6223360 : ℝ) * (y ^ 2) ^ 4 + (792064 : ℝ) * (y ^ 2) ^ 5 + (38080 : ℝ) * (y ^ 2) ^ 6 + (544 : ℝ) * (y ^ 2) ^ 7 + (1 : ℝ) * (y ^ 2) ^ 8) := by ring
private lemma odd_diff_9 (y : ℝ) : (2 + y) ^ 19 - (2 - y) ^ 19 = 2 * y * ((4980736 : ℝ) + (63504384 : ℝ) * (y ^ 2) + (190513152 : ℝ) * (y ^ 2) ^ 2 + (206389248 : ℝ) * (y ^ 2) ^ 3 + (94595072 : ℝ) * (y ^ 2) ^ 4 + (19348992 : ℝ) * (y ^ 2) ^ 5 + (1736448 : ℝ) * (y ^ 2) ^ 6 + (62016 : ℝ) * (y ^ 2) ^ 7 + (684 : ℝ) * (y ^ 2) ^ 8 + (1 : ℝ) * (y ^ 2) ^ 9) := by ring
private lemma odd_diff_10 (y : ℝ) : (2 + y) ^ 21 - (2 - y) ^ 21 = 2 * y * ((22020096 : ℝ) + (348651520 : ℝ) * (y ^ 2) + (1333592064 : ℝ) * (y ^ 2) ^ 2 + (1905131520 : ℝ) * (y ^ 2) ^ 3 + (1203937280 : ℝ) * (y ^ 2) ^ 4 + (361181184 : ℝ) * (y ^ 2) ^ 5 + (52093440 : ℝ) * (y ^ 2) ^ 6 + (3472896 : ℝ) * (y ^ 2) ^ 7 + (95760 : ℝ) * (y ^ 2) ^ 8 + (840 : ℝ) * (y ^ 2) ^ 9 + (1 : ℝ) * (y ^ 2) ^ 10) := by ring
private lemma odd_diff_11 (y : ℝ) : (2 + y) ^ 23 - (2 - y) ^ 23 = 2 * y * ((96468992 : ℝ) + (1857028096 : ℝ) * (y ^ 2) + (8820883456 : ℝ) * (y ^ 2) ^ 2 + (16066609152 : ℝ) * (y ^ 2) ^ 3 + (13388840960 : ℝ) * (y ^ 2) ^ 4 + (5538111488 : ℝ) * (y ^ 2) ^ 5 + (1171523584 : ℝ) * (y ^ 2) ^ 6 + (125520384 : ℝ) * (y ^ 2) ^ 7 + (6460608 : ℝ) * (y ^ 2) ^ 8 + (141680 : ℝ) * (y ^ 2) ^ 9 + (1012 : ℝ) * (y ^ 2) ^ 10 + (1 : ℝ) * (y ^ 2) ^ 11) := by ring
private lemma odd_diff_12 (y : ℝ) : (2 + y) ^ 25 - (2 - y) ^ 25 = 2 * y * ((419430400 : ℝ) + (9646899200 : ℝ) * (y ^ 2) + (55710842880 : ℝ) * (y ^ 2) ^ 2 + (126012620800 : ℝ) * (y ^ 2) ^ 3 + (133888409600 : ℝ) * (y ^ 2) ^ 4 + (73030041600 : ℝ) * (y ^ 2) ^ 5 + (21300428800 : ℝ) * (y ^ 2) ^ 6 + (3347210240 : ℝ) * (y ^ 2) ^ 7 + (276883200 : ℝ) * (y ^ 2) ^ 8 + (11334400 : ℝ) * (y ^ 2) ^ 9 + (202400 : ℝ) * (y ^ 2) ^ 10 + (1200 : ℝ) * (y ^ 2) ^ 11 + (1 : ℝ) * (y ^ 2) ^ 12) := by ring
private lemma odd_diff_13 (y : ℝ) : (2 + y) ^ 27 - (2 - y) ^ 27 = 2 * y * ((1811939328 : ℝ) + (49073356800 : ℝ) * (y ^ 2) + (338606161920 : ℝ) * (y ^ 2) ^ 2 + (931166945280 : ℝ) * (y ^ 2) ^ 3 + (1228623052800 : ℝ) * (y ^ 2) ^ 4 + (854451486720 : ℝ) * (y ^ 2) ^ 5 + (328635187200 : ℝ) * (y ^ 2) ^ 6 + (71204290560 : ℝ) * (y ^ 2) ^ 7 + (8638755840 : ℝ) * (y ^ 2) ^ 8 + (568339200 : ℝ) * (y ^ 2) ^ 9 + (18944640 : ℝ) * (y ^ 2) ^ 10 + (280800 : ℝ) * (y ^ 2) ^ 11 + (1404 : ℝ) * (y ^ 2) ^ 12 + (1 : ℝ) * (y ^ 2) ^ 13) := by ring
private lemma odd_diff_14 (y : ℝ) : (2 + y) ^ 29 - (2 - y) ^ 29 = 2 * y * ((7784628224 : ℝ) + (245215789056 : ℝ) * (y ^ 2) + (1992378286080 : ℝ) * (y ^ 2) ^ 2 + (6546385797120 : ℝ) * (y ^ 2) ^ 3 + (10501493882880 : ℝ) * (y ^ 2) ^ 4 + (9069471989760 : ℝ) * (y ^ 2) ^ 5 + (4447529533440 : ℝ) * (y ^ 2) ^ 6 + (1270722723840 : ℝ) * (y ^ 2) ^ 7 + (212565749760 : ℝ) * (y ^ 2) ^ 8 + (20510730240 : ℝ) * (y ^ 2) ^ 9 + (1098789120 : ℝ) * (y ^ 2) ^ 10 + (30401280 : ℝ) * (y ^ 2) ^ 11 + (380016 : ℝ) * (y ^ 2) ^ 12 + (1624 : ℝ) * (y ^ 2) ^ 13 + (1 : ℝ) * (y ^ 2) ^ 14) := by ring

private def teleQ (u : ℝ) : ℝ :=
  (208100253625120923528906985911091200 : ℝ) + (2289353035906291566323833860796710912 : ℝ) * u + (9323073914062206641583866152243691520 : ℝ) * u ^ 2 + (19087444572481654959029062391599988736 : ℝ) * u ^ 3 + (22142727005864031095827449232984375296 : ℝ) * u ^ 4 + (15353528754285798749632047550953947136 : ℝ) * u ^ 5 + (6499933621914991408816814582725410816 : ℝ) * u ^ 6 + (1684555873683500302364637069674151936 : ℝ) * u ^ 7 + (264257461335173120835924991765057536 : ℝ) * u ^ 8 + (24450687615826712171913082683119616 : ℝ) * u ^ 9 + (1274920191954653325730155020603136 : ℝ) * u ^ 10 + (34680132268150006292840024970496 : ℝ) * u ^ 11 + (429103550237133461152968737936 : ℝ) * u ^ 12 + (1823582230865201125131513320 : ℝ) * u ^ 13 + (1120185232310344735669087 : ℝ) * u ^ 14

private lemma tele14_poly_u (u : ℝ) :
    (908523 : ℝ) * (5 * u * (4 - u) ^ 28 - (1 + u) * (
      (20 : ℝ) / 3 * u ^ 1 * ((12 : ℝ) + (1 : ℝ) * u) * (4 - u) ^ 26 +
      (-76 : ℝ) / 3 * u ^ 2 * ((80 : ℝ) + (40 : ℝ) * u + (1 : ℝ) * u ^ 2) * (4 - u) ^ 24 +
      (3020 : ℝ) / 21 * u ^ 3 * ((448 : ℝ) + (560 : ℝ) * u + (84 : ℝ) * u ^ 2 + (1 : ℝ) * u ^ 3) * (4 - u) ^ 22 +
      (-10148 : ℝ) / 9 * u ^ 4 * ((2304 : ℝ) + (5376 : ℝ) * u + (2016 : ℝ) * u ^ 2 + (144 : ℝ) * u ^ 3 + (1 : ℝ) * u ^ 4) * (4 - u) ^ 20 +
      (131700 : ℝ) / 11 * u ^ 5 * ((11264 : ℝ) + (42240 : ℝ) * u + (29568 : ℝ) * u ^ 2 + (5280 : ℝ) * u ^ 3 + (220 : ℝ) * u ^ 4 + (1 : ℝ) * u ^ 5) * (4 - u) ^ 18 +
      (-3583892 : ℝ) / 21 * u ^ 6 * ((53248 : ℝ) + (292864 : ℝ) * u + (329472 : ℝ) * u ^ 2 + (109824 : ℝ) * u ^ 3 + (11440 : ℝ) * u ^ 4 + (312 : ℝ) * u ^ 5 + (1 : ℝ) * u ^ 6) * (4 - u) ^ 16 +
      (28999420 : ℝ) / 9 * u ^ 7 * ((245760 : ℝ) + (1863680 : ℝ) * u + (3075072 : ℝ) * u ^ 2 + (1647360 : ℝ) * u ^ 3 + (320320 : ℝ) * u ^ 4 + (21840 : ℝ) * u ^ 5 + (420 : ℝ) * u ^ 6 + (1 : ℝ) * u ^ 7) * (4 - u) ^ 14 +
      (-78966532 : ℝ) / 1 * u ^ 8 * ((1114112 : ℝ) + (11141120 : ℝ) * u + (25346048 : ℝ) * u ^ 2 + (19914752 : ℝ) * u ^ 3 + (6223360 : ℝ) * u ^ 4 + (792064 : ℝ) * u ^ 5 + (38080 : ℝ) * u ^ 6 + (544 : ℝ) * u ^ 7 + (1 : ℝ) * u ^ 8) * (4 - u) ^ 12 +
      (326389432780 : ℝ) / 133 * u ^ 9 * ((4980736 : ℝ) + (63504384 : ℝ) * u + (190513152 : ℝ) * u ^ 2 + (206389248 : ℝ) * u ^ 3 + (94595072 : ℝ) * u ^ 4 + (19348992 : ℝ) * u ^ 5 + (1736448 : ℝ) * u ^ 6 + (62016 : ℝ) * u ^ 7 + (684 : ℝ) * u ^ 8 + (1 : ℝ) * u ^ 9) * (4 - u) ^ 10 +
      (-65522150324116 : ℝ) / 693 * u ^ 10 * ((22020096 : ℝ) + (348651520 : ℝ) * u + (1333592064 : ℝ) * u ^ 2 + (1905131520 : ℝ) * u ^ 3 + (1203937280 : ℝ) * u ^ 4 + (361181184 : ℝ) * u ^ 5 + (52093440 : ℝ) * u ^ 6 + (3472896 : ℝ) * u ^ 7 + (95760 : ℝ) * u ^ 8 + (840 : ℝ) * u ^ 9 + (1 : ℝ) * u ^ 10) * (4 - u) ^ 8 +
      (305437971573260 : ℝ) / 69 * u ^ 11 * ((96468992 : ℝ) + (1857028096 : ℝ) * u + (8820883456 : ℝ) * u ^ 2 + (16066609152 : ℝ) * u ^ 3 + (13388840960 : ℝ) * u ^ 4 + (5538111488 : ℝ) * u ^ 5 + (1171523584 : ℝ) * u ^ 6 + (125520384 : ℝ) * u ^ 7 + (6460608 : ℝ) * u ^ 8 + (141680 : ℝ) * u ^ 9 + (1012 : ℝ) * u ^ 10 + (1 : ℝ) * u ^ 11) * (4 - u) ^ 6 +
      (-1733130514655644 : ℝ) / 7 * u ^ 12 * ((419430400 : ℝ) + (9646899200 : ℝ) * u + (55710842880 : ℝ) * u ^ 2 + (126012620800 : ℝ) * u ^ 3 + (133888409600 : ℝ) * u ^ 4 + (73030041600 : ℝ) * u ^ 5 + (21300428800 : ℝ) * u ^ 6 + (3347210240 : ℝ) * u ^ 7 + (276883200 : ℝ) * u ^ 8 + (11334400 : ℝ) * u ^ 9 + (202400 : ℝ) * u ^ 10 + (1200 : ℝ) * u ^ 11 + (1 : ℝ) * u ^ 12) * (4 - u) ^ 4 +
      (3081865907038556780 : ℝ) / 189 * u ^ 13 * ((1811939328 : ℝ) + (49073356800 : ℝ) * u + (338606161920 : ℝ) * u ^ 2 + (931166945280 : ℝ) * u ^ 3 + (1228623052800 : ℝ) * u ^ 4 + (854451486720 : ℝ) * u ^ 5 + (328635187200 : ℝ) * u ^ 6 + (71204290560 : ℝ) * u ^ 7 + (8638755840 : ℝ) * u ^ 8 + (568339200 : ℝ) * u ^ 9 + (18944640 : ℝ) * u ^ 10 + (280800 : ℝ) * u ^ 11 + (1404 : ℝ) * u ^ 12 + (1 : ℝ) * u ^ 13) * (4 - u) ^ 2 +
      (-3747110722827987916 : ℝ) / 3 * u ^ 14 * ((7784628224 : ℝ) + (245215789056 : ℝ) * u + (1992378286080 : ℝ) * u ^ 2 + (6546385797120 : ℝ) * u ^ 3 + (10501493882880 : ℝ) * u ^ 4 + (9069471989760 : ℝ) * u ^ 5 + (4447529533440 : ℝ) * u ^ 6 + (1270722723840 : ℝ) * u ^ 7 + (212565749760 : ℝ) * u ^ 8 + (20510730240 : ℝ) * u ^ 9 + (1098789120 : ℝ) * u ^ 10 + (30401280 : ℝ) * u ^ 11 + (380016 : ℝ) * u ^ 12 + (1624 : ℝ) * u ^ 13 + (1 : ℝ) * u ^ 14)
    )) = u ^ 15 * teleQ u := by
  unfold teleQ; ring

private lemma tele14_local_bound {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 100) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    0 ≤ d x - teleG x ∧ d x - teleG x ≤ (25682071622 : ℝ) * x ^ 31 := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let e (y : ℝ) := d y - teleG y
  let v (y : ℝ) := y ^ 30 * teleQ (y ^ 2) / ((908523 : ℝ) * (4 - y ^ 2) ^ 29 * (1 + y ^ 2))
  have hd (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) (1 / 100)) : HasDerivAt e (v y) y := by
    obtain ⟨h0, h1⟩ := hy
    have h2m : 2 - y ≠ 0 := by linarith
    have h2p : 2 + y ≠ 0 := by linarith
    have h4 : 4 - y ^ 2 ≠ 0 := by nlinarith
    have h1s : 1 + y ^ 2 ≠ 0 := by positivity
    have hd_g : HasDerivAt teleG (
      (5 : ℝ) / 24 * ((2 * (1 : ℕ) : ℝ) * (2 * y) ^ 1 * 4 * (1 / (2 - y) ^ 3 - 1 / (2 + y) ^ 3)) +
      (-19 : ℝ) / 192 * ((2 * (2 : ℕ) : ℝ) * (2 * y) ^ 3 * 4 * (1 / (2 - y) ^ 5 - 1 / (2 + y) ^ 5)) +
      (755 : ℝ) / 8064 * ((2 * (3 : ℕ) : ℝ) * (2 * y) ^ 5 * 4 * (1 / (2 - y) ^ 7 - 1 / (2 + y) ^ 7)) +
      (-2537 : ℝ) / 18432 * ((2 * (4 : ℕ) : ℝ) * (2 * y) ^ 7 * 4 * (1 / (2 - y) ^ 9 - 1 / (2 + y) ^ 9)) +
      (6585 : ℝ) / 22528 * ((2 * (5 : ℕ) : ℝ) * (2 * y) ^ 9 * 4 * (1 / (2 - y) ^ 11 - 1 / (2 + y) ^ 11)) +
      (-895973 : ℝ) / 1032192 * ((2 * (6 : ℕ) : ℝ) * (2 * y) ^ 11 * 4 * (1 / (2 - y) ^ 13 - 1 / (2 + y) ^ 13)) +
      (7249855 : ℝ) / 2064384 * ((2 * (7 : ℕ) : ℝ) * (2 * y) ^ 13 * 4 * (1 / (2 - y) ^ 15 - 1 / (2 + y) ^ 15)) +
      (-19741633 : ℝ) / 1048576 * ((2 * (8 : ℕ) : ℝ) * (2 * y) ^ 15 * 4 * (1 / (2 - y) ^ 17 - 1 / (2 + y) ^ 17)) +
      (81597358195 : ℝ) / 627572736 * ((2 * (9 : ℕ) : ℝ) * (2 * y) ^ 17 * 4 * (1 / (2 - y) ^ 19 - 1 / (2 + y) ^ 19)) +
      (-16380537581029 : ℝ) / 14533263360 * ((2 * (10 : ℕ) : ℝ) * (2 * y) ^ 19 * 4 * (1 / (2 - y) ^ 21 - 1 / (2 + y) ^ 21)) +
      (76359492893315 : ℝ) / 6366953472 * ((2 * (11 : ℕ) : ℝ) * (2 * y) ^ 21 * 4 * (1 / (2 - y) ^ 23 - 1 / (2 + y) ^ 23)) +
      (-433282628663911 : ℝ) / 2818572288 * ((2 * (12 : ℕ) : ℝ) * (2 * y) ^ 23 * 4 * (1 / (2 - y) ^ 25 - 1 / (2 + y) ^ 25)) +
      (770466476759639195 : ℝ) / 329772957696 * ((2 * (13 : ℕ) : ℝ) * (2 * y) ^ 25 * 4 * (1 / (2 - y) ^ 27 - 1 / (2 + y) ^ 27)) +
      (-936777680706996979 : ℝ) / 22548578304 * ((2 * (14 : ℕ) : ℝ) * (2 * y) ^ 27 * 4 * (1 / (2 - y) ^ 29 - 1 / (2 + y) ^ 29))
    ) y := by
      unfold teleG
      exact ((((((((((((((teleTerm_hasDerivAt 1 (by decide) h2m h2p).const_mul _
        ).add ((teleTerm_hasDerivAt 2 (by decide) h2m h2p).const_mul _)
        ).add ((teleTerm_hasDerivAt 3 (by decide) h2m h2p).const_mul _)
        ).add ((teleTerm_hasDerivAt 4 (by decide) h2m h2p).const_mul _)
        ).add ((teleTerm_hasDerivAt 5 (by decide) h2m h2p).const_mul _)
        ).add ((teleTerm_hasDerivAt 6 (by decide) h2m h2p).const_mul _)
        ).add ((teleTerm_hasDerivAt 7 (by decide) h2m h2p).const_mul _)
        ).add ((teleTerm_hasDerivAt 8 (by decide) h2m h2p).const_mul _)
        ).add ((teleTerm_hasDerivAt 9 (by decide) h2m h2p).const_mul _)
        ).add ((teleTerm_hasDerivAt 10 (by decide) h2m h2p).const_mul _)
        ).add ((teleTerm_hasDerivAt 11 (by decide) h2m h2p).const_mul _)
        ).add ((teleTerm_hasDerivAt 12 (by decide) h2m h2p).const_mul _)
        ).add ((teleTerm_hasDerivAt 13 (by decide) h2m h2p).const_mul _)
        ).add ((teleTerm_hasDerivAt 14 (by decide) h2m h2p).const_mul _)
    have hd_d := ArctanR2H2Phase.phaseDefect_hasDerivAt h0 (by linarith : y ≤ 1)
    refine (hd_d.sub hd_g).congr_deriv ?_
    simp only [inv_pow_sub_inv_pow _ h2m h2p,
      odd_diff_1, odd_diff_2, odd_diff_3, odd_diff_4, odd_diff_5, odd_diff_6, odd_diff_7, odd_diff_8, odd_diff_9, odd_diff_10, odd_diff_11, odd_diff_12, odd_diff_13, odd_diff_14]
    let u : ℝ := y ^ 2
    have hu_eq : y ^ 2 = u := rfl
    have h4u : 4 - u ≠ 0 := h4
    have h1u : 1 + u ≠ 0 := h1s
    have hterm_simp : ∀ (a : ℝ) (m : ℕ) (_hm : 1 ≤ m) (p : ℝ),
        a * ((2 * (m : ℕ) : ℝ) * (2 * y) ^ (2 * m - 1) * 4 * (2 * y * p / (4 - u) ^ (2 * m + 1))) =
          (a * (2 * (m : ℕ) : ℝ) * 4 * 2 ^ (2 * m)) * u ^ m * p / (4 - u) ^ (2 * m + 1) := by
      intro a m hm p
      have hpow : (2 * y) ^ (2 * m - 1) * (2 * y) = 2 ^ (2 * m) * u ^ m := by
        cases m with
        | zero => omega
        | succ m =>
          rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, ← pow_succ, mul_pow]
          rw [show 2 * (m + 1) = 2 * m + 2 by omega, show (y : ℝ) ^ (2 * m + 2) = (y ^ 2) ^ (m + 1) by ring, hu_eq]
      calc
        a * ((2 * (m : ℕ) : ℝ) * (2 * y) ^ (2 * m - 1) * 4 * (2 * y * p / (4 - u) ^ (2 * m + 1)))
            = a * (2 * (m : ℕ) : ℝ) * 4 * ((2 * y) ^ (2 * m - 1) * (2 * y)) * p / (4 - u) ^ (2 * m + 1) := by ring
        _ = _ := by rw [hpow]; ring
    have hclear : ∀ (c : ℝ) (k : ℕ) (_hk : k ≤ 29),
        c / (4 - u) ^ k * ((4 - u) ^ 29 * (1 + u)) = (1 + u) * (c * (4 - u) ^ (29 - k)) := by
      intro c k hk
      have hpow : (4 - u) ^ 29 = (4 - u) ^ k * (4 - u) ^ (29 - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
      rw [hpow]; field_simp [h4u]
    have hmain_clear : 5 * u / ((4 - u) * (1 + u)) * ((4 - u) ^ 29 * (1 + u)) = 5 * u * (4 - u) ^ 28 := by
      have hpow : (4 - u) ^ 29 = (4 - u) * (4 - u) ^ 28 := by ring
      rw [hpow]; field_simp [h4u, h1u]
    dsimp only [v]
    have hy30 : y ^ 30 = u ^ 15 := by dsimp only [u]; ring
    rw [hy30]
    simp only [hu_eq]
    rw [hterm_simp _ 1 (by decide)]
    rw [hterm_simp _ 2 (by decide)]
    rw [hterm_simp _ 3 (by decide)]
    rw [hterm_simp _ 4 (by decide)]
    rw [hterm_simp _ 5 (by decide)]
    rw [hterm_simp _ 6 (by decide)]
    rw [hterm_simp _ 7 (by decide)]
    rw [hterm_simp _ 8 (by decide)]
    rw [hterm_simp _ 9 (by decide)]
    rw [hterm_simp _ 10 (by decide)]
    rw [hterm_simp _ 11 (by decide)]
    rw [hterm_simp _ 12 (by decide)]
    rw [hterm_simp _ 13 (by decide)]
    rw [hterm_simp _ 14 (by decide)]
    have hden_ne : ((908523 : ℝ) * (4 - u) ^ 29 * (1 + u)) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 29 h4u)) h1u
    rw [eq_div_iff hden_ne]
    rw [show (908523 : ℝ) * (4 - u) ^ 29 * (1 + u) = (4 - u) ^ 29 * (1 + u) * (908523 : ℝ) by ring]
    rw [← mul_assoc, sub_mul, hmain_clear]
    simp only [add_mul]
    rw [hclear _ 3 (by decide)]
    rw [hclear _ 5 (by decide)]
    rw [hclear _ 7 (by decide)]
    rw [hclear _ 9 (by decide)]
    rw [hclear _ 11 (by decide)]
    rw [hclear _ 13 (by decide)]
    rw [hclear _ 15 (by decide)]
    rw [hclear _ 17 (by decide)]
    rw [hclear _ 19 (by decide)]
    rw [hclear _ 21 (by decide)]
    rw [hclear _ 23 (by decide)]
    rw [hclear _ 25 (by decide)]
    rw [hclear _ 27 (by decide)]
    rw [hclear _ 29 (by decide)]
    have hpoly := tele14_poly_u u
    rw [← hpoly]
    simp only [← mul_add]
    norm_num
    ring
  have hb (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) (1 / 100)) : 0 ≤ v y ∧ v y ≤ (796144220282 : ℝ) * y ^ 30 := by
    obtain ⟨h0, h1⟩ := hy
    have hu0 : 0 ≤ y ^ 2 := sq_nonneg y
    have hu1 : y ^ 2 ≤ 1 / 10000 := by nlinarith
    have h4lo : (39999 / 10000 : ℝ) ≤ 4 - y ^ 2 := by linarith
    have hden_lo : (908523 : ℝ) * (39999 / 10000 : ℝ) ^ 29 ≤ (908523 : ℝ) * (4 - y ^ 2) ^ 29 * (1 + y ^ 2) := by
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 39999 / 10000) h4lo 29
      have h1le : (1 : ℝ) ≤ 1 + y ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 908523),
        pow_nonneg (show 0 ≤ 4 - y ^ 2 by linarith) 29]
    have hden_pos : (0 : ℝ) < (908523 : ℝ) * (4 - y ^ 2) ^ 29 * (1 + y ^ 2) := by
      have : (0 : ℝ) < (908523 : ℝ) * (39999 / 10000 : ℝ) ^ 29 := by positivity
      linarith
    have hQ_lo : 0 ≤ teleQ (y ^ 2) := by unfold teleQ; positivity
    have hQ_hi : teleQ (y ^ 2) ≤ (208329282178540352306329814142909172 : ℝ) := by
      unfold teleQ
      have hp1 : (y ^ 2) ^ 1 ≤ (1 / 10000 : ℝ) ^ 1 := pow_le_pow_left₀ hu0 hu1 1
      have hp2 : (y ^ 2) ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ hu0 hu1 2
      have hp3 : (y ^ 2) ^ 3 ≤ (1 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ hu0 hu1 3
      have hp4 : (y ^ 2) ^ 4 ≤ (1 / 10000 : ℝ) ^ 4 := pow_le_pow_left₀ hu0 hu1 4
      have hp5 : (y ^ 2) ^ 5 ≤ (1 / 10000 : ℝ) ^ 5 := pow_le_pow_left₀ hu0 hu1 5
      have hp6 : (y ^ 2) ^ 6 ≤ (1 / 10000 : ℝ) ^ 6 := pow_le_pow_left₀ hu0 hu1 6
      have hp7 : (y ^ 2) ^ 7 ≤ (1 / 10000 : ℝ) ^ 7 := pow_le_pow_left₀ hu0 hu1 7
      have hp8 : (y ^ 2) ^ 8 ≤ (1 / 10000 : ℝ) ^ 8 := pow_le_pow_left₀ hu0 hu1 8
      have hp9 : (y ^ 2) ^ 9 ≤ (1 / 10000 : ℝ) ^ 9 := pow_le_pow_left₀ hu0 hu1 9
      have hp10 : (y ^ 2) ^ 10 ≤ (1 / 10000 : ℝ) ^ 10 := pow_le_pow_left₀ hu0 hu1 10
      have hp11 : (y ^ 2) ^ 11 ≤ (1 / 10000 : ℝ) ^ 11 := pow_le_pow_left₀ hu0 hu1 11
      have hp12 : (y ^ 2) ^ 12 ≤ (1 / 10000 : ℝ) ^ 12 := pow_le_pow_left₀ hu0 hu1 12
      have hp13 : (y ^ 2) ^ 13 ≤ (1 / 10000 : ℝ) ^ 13 := pow_le_pow_left₀ hu0 hu1 13
      have hp14 : (y ^ 2) ^ 14 ≤ (1 / 10000 : ℝ) ^ 14 := pow_le_pow_left₀ hu0 hu1 14
      linarith
    dsimp only [v]
    constructor
    · exact div_nonneg (mul_nonneg (pow_nonneg h0 30) hQ_lo) hden_pos.le
    · rw [div_le_iff₀ hden_pos]
      have hnum_le : (208329282178540352306329814142909172 : ℝ) ≤ (796144220282 : ℝ) * ((908523 : ℝ) * (39999 / 10000 : ℝ) ^ 29) := by norm_num
      have hcoeff : teleQ (y ^ 2) ≤ (796144220282 : ℝ) * ((908523 : ℝ) * (4 - y ^ 2) ^ 29 * (1 + y ^ 2)) := by
        linarith only [hQ_hi, hnum_le, hden_lo]
      nlinarith [mul_le_mul_of_nonneg_left hcoeff (pow_nonneg h0 30)]
  have hz : e 0 = 0 := by norm_num [e, teleG, d]
  constructor
  · exact nonneg_on_small (by norm_num) hz hd (fun y hy => (hb y hy).1) hx hx1
  · apply sub_nonneg.mp
    apply nonneg_on_small (by norm_num : (0 : ℝ) < 1 / 100)
      (f := fun y => (25682071622 : ℝ) * y ^ 31 - e y)
      (g := fun y => (25682071622 : ℝ) * (31 * y ^ 30) - v y)
      (by norm_num [hz]) _ _ hx hx1
    · intro y hy
      have hpow : HasDerivAt (fun z : ℝ => (25682071622 : ℝ) * z ^ 31) ((25682071622 : ℝ) * (31 * y ^ 30)) y := by
        convert (hasDerivAt_pow 31 y).const_mul (25682071622 : ℝ) using 1 <;> rfl
      exact hpow.sub (hd y hy)
    · intro y hy
      have hle := (hb y hy).2
      have hnn := pow_nonneg hy.1 30
      linarith

private lemma teleG_eq_sub_teleT (t : ℝ) (ht : 0 ≤ t) :
    teleG (1 / (t + 1)) = teleT t - teleT (t + 1) := by
  have ht1 : (0 : ℝ) < t + 1 := by linarith
  have h1 : 2 * (1 / (t + 1)) / (2 - 1 / (t + 1)) = 1 / (t + 1 / 2) := by
    have h2a : 2 - 1 / (t + 1) ≠ 0 := by
      have : 1 / (t + 1) ≤ 1 := (div_le_one ht1).mpr (by linarith); linarith
    rw [div_eq_div_iff h2a (by linarith)]; field_simp [ht1.ne']; ring
  have h2 : 2 * (1 / (t + 1)) / (2 + 1 / (t + 1)) = 1 / (t + 1 + 1 / 2) := by
    have h2b : 2 + 1 / (t + 1) ≠ 0 := by positivity
    rw [div_eq_div_iff h2b (by linarith)]; field_simp [ht1.ne']
  unfold teleG teleT
  simp only [h1, h2, one_div_pow]
  ring

private lemma teleT_tendsto_zero : Tendsto (fun N : ℕ => teleT ((1200 : ℝ) + N)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun N : ℕ => (1200 : ℝ) + (N : ℝ) + 1 / 2) atTop atTop :=
    (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  have hterm (c : ℝ) (k : ℕ) (hk : k ≠ 0) :
      Tendsto (fun N : ℕ => c / ((1200 : ℝ) + (N : ℝ) + 1 / 2) ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hk).comp hbase)
  have h0 := ((((((((((((((hterm ((5 : ℝ) / 24) 2 (by decide))
    ).add (hterm ((-19 : ℝ) / 192) 4 (by decide))
    ).add (hterm ((755 : ℝ) / 8064) 6 (by decide))
    ).add (hterm ((-2537 : ℝ) / 18432) 8 (by decide))
    ).add (hterm ((6585 : ℝ) / 22528) 10 (by decide))
    ).add (hterm ((-895973 : ℝ) / 1032192) 12 (by decide))
    ).add (hterm ((7249855 : ℝ) / 2064384) 14 (by decide))
    ).add (hterm ((-19741633 : ℝ) / 1048576) 16 (by decide))
    ).add (hterm ((81597358195 : ℝ) / 627572736) 18 (by decide))
    ).add (hterm ((-16380537581029 : ℝ) / 14533263360) 20 (by decide))
    ).add (hterm ((76359492893315 : ℝ) / 6366953472) 22 (by decide))
    ).add (hterm ((-433282628663911 : ℝ) / 2818572288) 24 (by decide))
    ).add (hterm ((770466476759639195 : ℝ) / 329772957696) 26 (by decide))
    ).add (hterm ((-936777680706996979 : ℝ) / 22548578304) 28 (by decide))
  have h0' : Tendsto (fun N : ℕ => teleT ((1200 : ℝ) + N)) atTop (𝓝 (0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0)) := h0
  simpa only [add_zero] using h0'

private lemma pow31_step {u : ℝ} (hu : 0 < u) :
    (1 / (u + 1)) ^ 31 ≤ 1 / (30 * u ^ 30) - 1 / (30 * (u + 1) ^ 30) := by
  have hdiff : 30 * u ^ 29 ≤ (u + 1) ^ 30 - u ^ 30 := by
    have hind : ∀ n : ℕ, (n : ℝ) * u ^ (n - 1) ≤ (u + 1) ^ n - u ^ n := by
      intro n; induction n with
      | zero => norm_num
      | succ n ih =>
        cases n with
        | zero => norm_num
        | succ m =>
          simp only [Nat.add_sub_cancel] at ih ⊢
          have h1 : (u + 1) ^ (m + 2) - u ^ (m + 2) =
              (u + 1) * ((u + 1) ^ (m + 1) - u ^ (m + 1)) + u ^ (m + 1) := by ring
          have h2 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ u + 1)
          have h3 : (m + 1 : ℝ) * u ^ m * u = (m + 1 : ℝ) * u ^ (m + 1) := by ring
          have hnn : (0 : ℝ) ≤ (m + 1 : ℝ) * u ^ m := by positivity
          push_cast at ih h2 h3 ⊢; nlinarith only [h1, h2, h3, hnn]
    simpa using hind 30
  have hstep1 : 30 * u ^ 30 ≤ ((u + 1) ^ 30 - u ^ 30) * (u + 1) := by
    have h1 : 30 * u ^ 29 * (u + 1) ≤ ((u + 1) ^ 30 - u ^ 30) * (u + 1) :=
      mul_le_mul_of_nonneg_right hdiff (by linarith)
    nlinarith [pow_nonneg hu.le 29]
  have hpos1 : (0 : ℝ) < (u + 1) ^ 31 := by positivity
  rw [one_div_pow, div_sub_div _ _ (by positivity) (by positivity)]
  rw [div_le_div_iff₀ hpos1 (by positivity)]
  have hpow31 : (u + 1) ^ 31 = (u + 1) ^ 30 * (u + 1) := by ring
  rw [hpow31]
  nlinarith [pow_nonneg (show 0 ≤ u + 1 by linarith) 30]

private lemma tail_of_tele {f T : ℕ → ℝ} {C_e C_tail : ℝ} {M : ℕ}
    (hM : 1 ≤ M) (hCe : 0 ≤ C_e) (hCt : C_e / 30 ≤ C_tail)
    (hsum : Summable f)
    (hstep : ∀ k : ℕ, 0 ≤ f k - (T k - T (k + 1)) ∧
      f k - (T k - T (k + 1)) ≤ C_e * (1 / ((M : ℝ) + (k : ℝ) + 1)) ^ 31)
    (hT0 : Tendsto T atTop (𝓝 0)) :
    T 0 ≤ ∑' k : ℕ, f k ∧ ∑' k : ℕ, f k ≤ T 0 + C_tail / (M : ℝ) ^ 30 := by
  have hfin (N : ℕ) :
      T 0 - T N ≤ ∑ k ∈ range N, f k ∧
      ∑ k ∈ range N, f k ≤ T 0 - T N + C_tail / (M : ℝ) ^ 30 - C_tail / ((M : ℝ) + (N : ℝ)) ^ 30 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      obtain ⟨hs0, hs1⟩ := hstep N
      have hMN : (0 : ℝ) < (M : ℝ) + (N : ℝ) := by
        have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        linarith
      have hp := pow31_step hMN
      have hmul : C_e * (1 / ((M : ℝ) + (N : ℝ) + 1)) ^ 31 ≤
          C_tail / ((M : ℝ) + (N : ℝ)) ^ 30 - C_tail / ((M : ℝ) + (N : ℝ) + 1) ^ 30 := by
        have h1 := mul_le_mul_of_nonneg_left hp hCe
        have hdiff_nn : 0 ≤ 1 / ((M : ℝ) + (N : ℝ)) ^ 30 - 1 / ((M : ℝ) + (N : ℝ) + 1) ^ 30 := by
          apply sub_nonneg.mpr
          apply one_div_le_one_div_of_le (by positivity)
          exact pow_le_pow_left₀ hMN.le (by linarith) 30
        have h3_gen (A B : ℝ) : C_e * (1 / (30 * A) - 1 / (30 * B)) = (C_e / 30) * (1 / A - 1 / B) := by ring
        have h3 := h3_gen (((M : ℝ) + (N : ℝ)) ^ 30) (((M : ℝ) + (N : ℝ) + 1) ^ 30)
        have h4 := mul_le_mul_of_nonneg_right hCt hdiff_nn
        have h5_gen (A B : ℝ) : C_tail * (1 / A - 1 / B) = C_tail / A - C_tail / B := by ring
        have h5 := h5_gen (((M : ℝ) + (N : ℝ)) ^ 30) (((M : ℝ) + (N : ℝ) + 1) ^ 30)
        exact h1.trans (h3.trans_le (h4.trans_eq h5))
      have hcast : (M : ℝ) + ((N + 1 : ℕ) : ℝ) = (M : ℝ) + (N : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      set E0 : ℝ := C_tail / (M : ℝ) ^ 30
      set EN : ℝ := C_tail / ((M : ℝ) + (N : ℝ)) ^ 30
      set EN1 : ℝ := C_tail / ((M : ℝ) + (N : ℝ) + 1) ^ 30
      have hlo_step : T 0 - T (N + 1) ≤ (∑ k ∈ range N, f k) + f N := by
        linarith only [ih.1, hs0]
      have hhi_step : (∑ k ∈ range N, f k) + f N ≤ T 0 - T (N + 1) + E0 - EN1 := by
        have hstep_hi : f N - (T N - T (N + 1)) ≤ EN - EN1 := hs1.trans hmul
        linarith only [ih.2, hstep_hi]
      exact ⟨hlo_step, hhi_step⟩
  have herr_zero : Tendsto (fun N : ℕ => C_tail / ((M : ℝ) + (N : ℝ)) ^ 30) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (M : ℝ) + (N : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 30 ≠ 0)).comp h1)
  have htsum := hsum.hasSum.tendsto_sum_nat
  have hlo_lim : Tendsto (fun N : ℕ => T 0 - T N) atTop (𝓝 (T 0)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hT0
  have hhi_lim : Tendsto (fun N : ℕ => T 0 - T N + C_tail / (M : ℝ) ^ 30 -
      C_tail / ((M : ℝ) + (N : ℝ)) ^ 30) atTop (𝓝 (T 0 + C_tail / (M : ℝ) ^ 30)) := by
    have h := ((((tendsto_const_nhds (x := T 0)).sub hT0).add
      (tendsto_const_nhds (x := C_tail / (M : ℝ) ^ 30))).sub herr_zero)
    simpa only [sub_zero, add_zero] using h
  exact ⟨le_of_tendsto_of_tendsto hlo_lim htsum (Eventually.of_forall fun N => (hfin N).1),
    le_of_tendsto_of_tendsto htsum hhi_lim (Eventually.of_forall fun N => (hfin N).2)⟩

private theorem tail_1200_bounds :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    teleT 1200 ≤ ∑' k : ℕ, d (1 / (((1200 + k : ℕ) : ℝ) + 1)) ∧
    ∑' k : ℕ, d (1 / (((1200 + k : ℕ) : ℝ) + 1)) ≤ teleT 1200 + (856069055 : ℝ) / (1200 : ℝ) ^ 30 := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  have hsum : Summable (fun k : ℕ => d (1 / (((1200 + k : ℕ) : ℝ) + 1))) := by
    have h := (ArctanR2H2Phase.phaseDefect_summable).comp_injective (add_left_injective 1200)
    simpa only [Function.comp_def, Nat.add_comm] using h
  have hstep (k : ℕ) :
      0 ≤ d (1 / (((1200 + k : ℕ) : ℝ) + 1)) - (teleT ((1200 : ℝ) + k) - teleT ((1200 : ℝ) + ((k + 1 : ℕ) : ℝ))) ∧
      d (1 / (((1200 + k : ℕ) : ℝ) + 1)) - (teleT ((1200 : ℝ) + k) - teleT ((1200 : ℝ) + ((k + 1 : ℕ) : ℝ))) ≤
        (25682071622 : ℝ) * (1 / ((1200 : ℝ) + (k : ℝ) + 1)) ^ 31 := by
    have hx0 : (0 : ℝ) ≤ 1 / (((1200 + k : ℕ) : ℝ) + 1) := by positivity
    have hx1 : 1 / (((1200 + k : ℕ) : ℝ) + 1) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast; linarith
    have hloc := tele14_local_bound hx0 hx1
    dsimp only at hloc
    have htele := teleG_eq_sub_teleT ((1200 : ℝ) + (k : ℝ)) (by positivity)
    have harg : (((1200 + k : ℕ) : ℝ) + 1) = (1200 : ℝ) + (k : ℝ) + 1 := by push_cast; ring
    have harg2 : (1200 : ℝ) + ((k + 1 : ℕ) : ℝ) = (1200 : ℝ) + (k : ℝ) + 1 := by push_cast; ring
    have htele' : teleG (1 / ((1200 : ℝ) + (k : ℝ) + 1)) =
        teleT ((1200 : ℝ) + (k : ℝ)) - teleT ((1200 : ℝ) + ((k + 1 : ℕ) : ℝ)) := by
      rw [harg2]; exact htele
    rw [harg] at hloc ⊢
    rw [htele'] at hloc
    exact hloc
  have hres := tail_of_tele (T := fun k : ℕ => teleT ((1200 : ℝ) + (k : ℝ)))
    (C_e := 25682071622) (C_tail := 856069055) (M := 1200)
    (by decide) (by norm_num) (by norm_num) hsum hstep teleT_tendsto_zero
  simpa only [Nat.cast_zero, add_zero, Nat.cast_ofNat] using hres

private theorem teleT_1200_bounds :
    (144555390321050371998917923365801016269154992095766403853143337021709680011468 : ℝ) ≤ (S : ℝ) * teleT 1200 ∧
    (S : ℝ) * teleT 1200 ≤ (144555390321050371998917923365801016269154992095766403853143337021709680011482 : ℝ) := by
  have pos_bound (P Q q : ℕ) (hQ : 0 < Q) (hq : S * P / Q = q) :
      (q : ℝ) ≤ (S : ℝ) * ((P : ℝ) / (Q : ℝ)) ∧ (S : ℝ) * ((P : ℝ) / (Q : ℝ)) ≤ (q : ℝ) + 1 := by
    rw [← mul_div_assoc, ← Nat.cast_mul]
    exact ⟨by rw [← hq]; exact nat_div_le_real (S * P) Q hQ,
      by rw [← hq]; exact real_div_le_nat_div_add_one (S * P) Q hQ⟩
  have hq1 : S * 20 / 138355224 = 144555437964525286013052893470795146846063434511153695215729620733366742986155 := by dsimp only [S]; decide +kernel
  have hb1 := pos_bound 20 138355224 144555437964525286013052893470795146846063434511153695215729620733366742986155 (by decide) hq1
  have ht1 : (S : ℝ) * ((5 : ℝ) / 24 / ((1200 : ℝ) + 1 / 2) ^ 2) =
      (S : ℝ) * ((20 : ℝ) / (138355224 : ℝ)) := by norm_num
  have hq2 : S * 304 / 6380722669363392 = 47643506190863837871385412539740882470621366734288316441432458708183823 := by dsimp only [S]; decide +kernel
  have hb2 := pos_bound 304 6380722669363392 47643506190863837871385412539740882470621366734288316441432458708183823 (by decide) hq2
  have ht2 : (S : ℝ) * ((-19 : ℝ) / 192 / ((1200 : ℝ) + 1 / 2) ^ 4) =
      -((S : ℝ) * ((304 : ℝ) / (6380722669363392 : ℝ))) := by norm_num
  have hq3 : S * 48320 / 1544911049852887565729664 = 31276881607262255124416029967461663244912616787180821425186989121 := by dsimp only [S]; decide +kernel
  have hb3 := pos_bound 48320 1544911049852887565729664 31276881607262255124416029967461663244912616787180821425186989121 (by decide) hq3
  have ht3 : (S : ℝ) * ((755 : ℝ) / 8064 / ((1200 : ℝ) + 1 / 2) ^ 6) =
      (S : ℝ) * ((48320 : ℝ) / (1544911049852887565729664 : ℝ)) := by norm_num
  have hq4 : S * 649472 / 20356810891663945352699274872832 = 31904407986909034384587785722222765776820601320398025335299 := by dsimp only [S]; decide +kernel
  have hb4 := pos_bound 649472 20356810891663945352699274872832 31904407986909034384587785722222765776820601320398025335299 (by decide) hq4
  have ht4 : (S : ℝ) * ((-2537 : ℝ) / 18432 / ((1200 : ℝ) + 1 / 2) ^ 8) =
      -((S : ℝ) * ((649472 : ℝ) / (20356810891663945352699274872832 : ℝ))) := by norm_num
  have hq5 : S * 6743040 / 143431400181758582462783050816438294528 = 47012299897059576999145303907352053488093466567316423 := by dsimp only [S]; decide +kernel
  have hb5 := pos_bound 6743040 143431400181758582462783050816438294528 47012299897059576999145303907352053488093466567316423 (by decide) hq5
  have ht5 : (S : ℝ) * ((6585 : ℝ) / 22528 / ((1200 : ℝ) + 1 / 2) ^ 10) =
      (S : ℝ) * ((6743040 : ℝ) / (143431400181758582462783050816438294528 : ℝ)) := by norm_num
  have hq6 : S * 3669905408 / 37884923046945257927434293985576887777598881792 = 96869812918780952706318592640468085773158971619 := by dsimp only [S]; decide +kernel
  have hb6 := pos_bound 3669905408 37884923046945257927434293985576887777598881792 96869812918780952706318592640468085773158971619 (by decide) hq6
  have ht6 : (S : ℝ) * ((-895973 : ℝ) / 1032192 / ((1200 : ℝ) + 1 / 2) ^ 12) =
      -((S : ℝ) * ((3669905408 : ℝ) / (37884923046945257927434293985576887777598881792 : ℝ))) := by norm_num
  have hq7 : S * 118781624320 / 436798084531906139690662290804695256474379622706806784 = 271937145620251765194634854255482735799890 := by dsimp only [S]; decide +kernel
  have hb7 := pos_bound 118781624320 436798084531906139690662290804695256474379622706806784 271937145620251765194634854255482735799890 (by decide) hq7
  have ht7 : (S : ℝ) * ((7249855 : ℝ) / 2064384 / ((1200 : ℝ) + 1 / 2) ^ 14) =
      (S : ℝ) * ((118781624320 : ℝ) / (436798084531906139690662290804695256474379622706806784 : ℝ)) := by norm_num
  have hq8 : S * 1293787660288 / 1279011573083234055108505226510830739920640062658957437566976 = 1011552739252504295796467855303523701 := by dsimp only [S]; decide +kernel
  have hb8 := pos_bound 1293787660288 1279011573083234055108505226510830739920640062658957437566976 1011552739252504295796467855303523701 (by decide) hq8
  have ht8 : (S : ℝ) * ((-19741633 : ℝ) / 1048576 / ((1200 : ℝ) + 1 / 2) ^ 16) =
      -((S : ℝ) * ((1293787660288 : ℝ) / (1279011573083234055108505226510830739920640062658957437566976 : ℝ))) := by norm_num
  have hq9 : S * 21390257866670080 / 4412888446519797757327954273919475840854659583683067666283559175847936 = 4847223791378501559333265591552 := by dsimp only [S]; decide +kernel
  have hb9 := pos_bound 21390257866670080 4412888446519797757327954273919475840854659583683067666283559175847936 4847223791378501559333265591552 (by decide) hq9
  have ht9 : (S : ℝ) * ((81597358195 : ℝ) / 627572736 / ((1200 : ℝ) + 1 / 2) ^ 18) =
      (S : ℝ) * ((21390257866670080 : ℝ) / (4412888446519797757327954273919475840854659583683067666283559175847936 : ℝ)) := by norm_num
  have hq10 : S * 17176238574565064704 / 589123496891039037776129325028837790979331803472490639625790337737601958543360 = 29155582259422059686042094 := by dsimp only [S]; decide +kernel
  have hb10 := pos_bound 17176238574565064704 589123496891039037776129325028837790979331803472490639625790337737601958543360 29155582259422059686042094 (by decide) hq10
  have ht10 : (S : ℝ) * ((-16380537581029 : ℝ) / 14533263360 / ((1200 : ℝ) + 1 / 2) ^ 20) =
      -((S : ℝ) * ((17176238574565064704 : ℝ) / (589123496891039037776129325028837790979331803472490639625790337737601958543360 : ℝ))) := by norm_num
  have hq11 : S * 320274926480402677760 / 1487850164800420017680951743014820760082575011043245767076649573141742984550334595072 = 215260201636879413187 := by dsimp only [S]; decide +kernel
  have hb11 := pos_bound 320274926480402677760 1487850164800420017680951743014820760082575011043245767076649573141742984550334595072 215260201636879413187 (by decide) hq11
  have ht11 : (S : ℝ) * ((76359492893315 : ℝ) / 6366953472 / ((1200 : ℝ) + 1 / 2) ^ 22) =
      (S : ℝ) * ((320274926480402677760 : ℝ) / (1487850164800420017680951743014820760082575011043245767076649573141742984550334595072 : ℝ)) := by norm_num
  have hq12 : S * 7269276250142226251776 / 3797003688552814724327600191214866221521803607504177055432389296523614336351068709441241088 = 1914477005133705 := by dsimp only [S]; decide +kernel
  have hb12 := pos_bound 7269276250142226251776 3797003688552814724327600191214866221521803607504177055432389296523614336351068709441241088 1914477005133705 (by decide) hq12
  have ht12 : (S : ℝ) * ((-433282628663911 : ℝ) / 2818572288 / ((1200 : ℝ) + 1 / 2) ^ 24) =
      -((S : ℝ) * ((7269276250142226251776 : ℝ) / (3797003688552814724327600191214866221521803607504177055432389296523614336351068709441241088 : ℝ))) := by norm_num
  have hq13 : S * 51705130005421787426324480 / 2561009567310435720447361447460131285017328450126211425020042110131669528627884337928902399645188096 = 20189354489 := by dsimp only [S]; decide +kernel
  have hb13 := pos_bound 51705130005421787426324480 2561009567310435720447361447460131285017328450126211425020042110131669528627884337928902399645188096 20189354489 (by decide) hq13
  have ht13 : (S : ℝ) * ((770466476759639195 : ℝ) / 329772957696 / ((1200 : ℝ) + 1 / 2) ^ 26) =
      (S : ℝ) * ((51705130005421787426324480 : ℝ) / (2561009567310435720447361447460131285017328450126211425020042110131669528627884337928902399645188096 : ℝ)) := by norm_num
  have hq14 : S * 251464343891205136448487424 / 1009484479633556728319362032114845284923020859255797179430219745403703154208790171567649537256545639727104 = 249101 := by dsimp only [S]; decide +kernel
  have hb14 := pos_bound 251464343891205136448487424 1009484479633556728319362032114845284923020859255797179430219745403703154208790171567649537256545639727104 249101 (by decide) hq14
  have ht14 : (S : ℝ) * ((-936777680706996979 : ℝ) / 22548578304 / ((1200 : ℝ) + 1 / 2) ^ 28) =
      -((S : ℝ) * ((251464343891205136448487424 : ℝ) / (1009484479633556728319362032114845284923020859255797179430219745403703154208790171567649537256545639727104 : ℝ))) := by norm_num
  unfold teleT
  simp only [mul_add]
  rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14]
  constructor <;> linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2, hb5.1, hb5.2, hb6.1, hb6.2, hb7.1, hb7.2, hb8.1, hb8.2, hb9.1, hb9.2, hb10.1, hb10.2, hb11.1, hb11.2, hb12.1, hb12.2, hb13.1, hb13.2, hb14.1, hb14.2]

-- Section 4: Pure-integer 90-term logarithmic series at scale 10^84

private def logLoop (p q N : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  Nat.rec ((S * p) / q, (S * p) / q + 1, 0, 0)
    (fun i acc =>
      let d := 2 * i + 1
      ((acc.1 * (p * p)) / (q * q), (acc.2.1 * (p * p)) / (q * q) + 1,
        acc.2.2.1 + acc.1 / d, acc.2.2.2 + acc.2.1 / d + 1)) N

private lemma log_div_nat_bounds (p q : ℕ) (hq : 0 < q) (h3 : 3 * p ≤ q) {N : ℕ} (hN : N = 90) :
    let st := logLoop p q N
    let x : ℝ := (p : ℝ) / (q : ℝ)
    ((2 * st.2.2.1 : ℕ) : ℝ) ≤ (S : ℝ) * Real.log ((1 + x) / (1 - x)) ∧
    (S : ℝ) * Real.log ((1 + x) / (1 - x)) ≤ ((2 * st.2.2.2 + 1 : ℕ) : ℝ) := by
  let x : ℝ := (p : ℝ) / (q : ℝ)
  have hloop (M : ℕ) :
      ((logLoop p q M).1 : ℝ) ≤ (S : ℝ) * x ^ (2 * M + 1) ∧
      (S : ℝ) * x ^ (2 * M + 1) ≤ ((logLoop p q M).2.1 : ℝ) ∧
      ((logLoop p q M).2.2.1 : ℝ) ≤ ∑ i ∈ range M, (S : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) ∧
      ∑ i ∈ range M, (S : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) ≤ ((logLoop p q M).2.2.2 : ℝ) := by
    induction M with
    | zero =>
      change ((S * p / q : ℕ) : ℝ) ≤ (S : ℝ) * x ^ 1 ∧
        (S : ℝ) * x ^ 1 ≤ ((S * p / q + 1 : ℕ) : ℝ) ∧
        ((0 : ℕ) : ℝ) ≤ ∑ i ∈ range 0, (S : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) ∧
        ∑ i ∈ range 0, (S : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) ≤ ((0 : ℕ) : ℝ)
      simp only [range_zero, sum_empty, Nat.cast_zero, pow_one]
      refine ⟨?_, ?_, le_rfl, le_rfl⟩
      · simpa only [x, Nat.cast_mul, mul_div_assoc] using nat_div_le_real (S * p) q hq
      · simpa only [x, Nat.cast_mul, mul_div_assoc, Nat.cast_add, Nat.cast_one] using
          real_div_le_nat_div_add_one (S * p) q hq
    | succ n ih =>
      obtain ⟨hu, hv, hsl, hsh⟩ := ih
      set st := logLoop p q n
      have hq2 : 0 < q * q := Nat.mul_pos hq hq
      have hx2 : x ^ 2 = ((p * p : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) := by
        dsimp only [x]; push_cast; ring
      have hpow : x ^ (2 * (n + 1) + 1) = x ^ (2 * n + 1) * x ^ 2 := by ring
      have hu' : (((st.1 * (p * p)) / (q * q) : ℕ) : ℝ) ≤ (S : ℝ) * x ^ (2 * (n + 1) + 1) := by
        calc (((st.1 * (p * p)) / (q * q) : ℕ) : ℝ)
            ≤ ((st.1 * (p * p) : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) := nat_div_le_real _ _ hq2
          _ = (st.1 : ℝ) * x ^ 2 := by rw [hx2]; push_cast; ring
          _ ≤ ((S : ℝ) * x ^ (2 * n + 1)) * x ^ 2 := mul_le_mul_of_nonneg_right hu (sq_nonneg x)
          _ = (S : ℝ) * x ^ (2 * (n + 1) + 1) := by rw [hpow, mul_assoc]
      have hv' : (S : ℝ) * x ^ (2 * (n + 1) + 1) ≤ (((st.2.1 * (p * p)) / (q * q) + 1 : ℕ) : ℝ) := by
        calc (S : ℝ) * x ^ (2 * (n + 1) + 1)
            = ((S : ℝ) * x ^ (2 * n + 1)) * x ^ 2 := by rw [hpow, mul_assoc]
          _ ≤ (st.2.1 : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_right hv (sq_nonneg x)
          _ = ((st.2.1 * (p * p) : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) := by rw [hx2]; push_cast; ring
          _ ≤ (((st.2.1 * (p * p)) / (q * q) : ℕ) : ℝ) + 1 := real_div_le_nat_div_add_one _ _ hq2
          _ = (((st.2.1 * (p * p)) / (q * q) + 1 : ℕ) : ℝ) := by push_cast; rfl
      have hd : 0 < 2 * n + 1 := by omega
      have htl : ((st.1 / (2 * n + 1) : ℕ) : ℝ) ≤ (S : ℝ) * (x ^ (2 * n + 1) / (2 * n + 1 : ℕ)) := by
        calc ((st.1 / (2 * n + 1) : ℕ) : ℝ)
            ≤ (st.1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := nat_div_le_real _ _ hd
          _ ≤ ((S : ℝ) * x ^ (2 * n + 1)) / ((2 * n + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hu (by positivity)
          _ = (S : ℝ) * (x ^ (2 * n + 1) / (2 * n + 1 : ℕ)) := by rw [mul_div_assoc]
      have hth : (S : ℝ) * (x ^ (2 * n + 1) / (2 * n + 1 : ℕ)) ≤ ((st.2.1 / (2 * n + 1) : ℕ) : ℝ) + 1 := by
        calc (S : ℝ) * (x ^ (2 * n + 1) / (2 * n + 1 : ℕ))
            = ((S : ℝ) * x ^ (2 * n + 1)) / ((2 * n + 1 : ℕ) : ℝ) := by rw [mul_div_assoc]
          _ ≤ (st.2.1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hv (by positivity)
          _ ≤ ((st.2.1 / (2 * n + 1) : ℕ) : ℝ) + 1 := real_div_le_nat_div_add_one _ _ hd
      change (((st.1 * (p * p)) / (q * q) : ℕ) : ℝ) ≤ _ ∧
        _ ≤ (((st.2.1 * (p * p)) / (q * q) + 1 : ℕ) : ℝ) ∧
        ((st.2.2.1 + st.1 / (2 * n + 1) : ℕ) : ℝ) ≤ _ ∧
        _ ≤ ((st.2.2.2 + st.2.1 / (2 * n + 1) + 1 : ℕ) : ℝ)
      refine ⟨hu', hv', ?_, ?_⟩
      · rw [sum_range_succ]
        have hc : ((st.2.2.1 + st.1 / (2 * n + 1) : ℕ) : ℝ) =
            (st.2.2.1 : ℝ) + ((st.1 / (2 * n + 1) : ℕ) : ℝ) := by push_cast; rfl
        rw [hc]; linarith only [hsl, htl]
      · rw [sum_range_succ]
        have hc : ((st.2.2.2 + st.2.1 / (2 * n + 1) + 1 : ℕ) : ℝ) =
            (st.2.2.2 : ℝ) + (((st.2.1 / (2 * n + 1) : ℕ) : ℝ) + 1) := by push_cast; ring
        rw [hc]; linarith only [hsh, hth]
  have h0 : 0 ≤ x := by dsimp [x]; positivity
  have hx3 : x ≤ 1 / 3 := by
    dsimp [x]; rw [div_le_div_iff₀ (by exact_mod_cast hq) (by norm_num)]
    have : (3 * p : ℝ) ≤ (q : ℝ) := by exact_mod_cast h3
    linarith
  have hx1 : x < 1 := by linarith
  have lo := Real.sum_range_le_log_div h0 hx1 N
  have hi := Real.log_div_le_sum_range_add h0 hx1 N
  have den : (8 : ℝ) / 9 ≤ 1 - x ^ 2 := by nlinarith
  have rem : x ^ (2 * N + 1) / (1 - x ^ 2) ≤ (1 / 3 : ℝ) ^ (2 * N + 1) / (8 / 9) :=
    div_le_div₀ (by norm_num) (pow_le_pow_left₀ h0 hx3 (2 * N + 1)) (by norm_num) den
  have small : (S : ℝ) * (2 * ((1 / 3 : ℝ) ^ (2 * N + 1) / (8 / 9))) ≤ 1 := by
    rw [hN]; unfold S; norm_num
  obtain ⟨_, _, hsl, hsh⟩ := hloop N
  have hSpos : (0 : ℝ) ≤ (S : ℝ) := by positivity
  have lo' := mul_le_mul_of_nonneg_left lo hSpos
  have hi' := mul_le_mul_of_nonneg_left hi hSpos
  have hsum_eq : (S : ℝ) * (2 * ∑ i ∈ range N, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) =
      2 * ∑ i ∈ range N, (S : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) := by
    rw [← mul_assoc, mul_comm (S : ℝ) 2, mul_assoc, mul_sum]
    congr 1; apply sum_congr rfl; intro i _; push_cast; rfl
  dsimp only
  have hc1 : ((2 * (logLoop p q N).2.2.1 : ℕ) : ℝ) = 2 * ((logLoop p q N).2.2.1 : ℝ) := by push_cast; rfl
  have hc2 : ((2 * (logLoop p q N).2.2.2 + 1 : ℕ) : ℝ) = 2 * ((logLoop p q N).2.2.2 : ℝ) + 1 := by push_cast; rfl
  rw [hc1, hc2]
  constructor
  · linarith only [lo', hsl, hsum_eq]
  · have hrem : (S : ℝ) * (2 * (x ^ (2 * N + 1) / (1 - x ^ 2))) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rem (by norm_num : (0 : ℝ) ≤ 2)) hSpos
      linarith only [this, small]
    linarith only [hi', hsh, hsum_eq, hrem,
      mul_add (S : ℝ) (2 * ∑ i ∈ range N, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1))
        (2 * (x ^ (2 * N + 1) / (1 - x ^ 2)))]

private theorem log2_val : (2 * (logLoop 1 3 90).2.2.1, 2 * (logLoop 1 3 90).2.2.2 + 1) = (693147180559945309417232121458176568075500134360255254120680009493393621969694715522, 693147180559945309417232121458176568075500134360255254120680009493393621969694715707) := by
  dsimp -iota only [logLoop, S]; decide +kernel

private def logHalfEval (n N : ℕ) : ℕ × ℕ :=
  let k := n.log2
  let pw := 2 ^ (k + 1)
  let p := 2 * n + 1 - pw
  let q := 2 * n + 1 + pw
  let st := logLoop p q N
  (k * 693147180559945309417232121458176568075500134360255254120680009493393621969694715522 + 2 * st.2.2.1, k * 693147180559945309417232121458176568075500134360255254120680009493393621969694715707 + 2 * st.2.2.2 + 1)

private lemma logHalfEval_spec {n N : ℕ} (hn : 1 ≤ n) (hN : N = 90) :
    ((logHalfEval n N).1 : ℝ) ≤ (S : ℝ) * Real.log ((n : ℝ) + 1 / 2) ∧
    (S : ℝ) * Real.log ((n : ℝ) + 1 / 2) ≤ ((logHalfEval n N).2 : ℝ) := by
  have hl2_raw : (693147180559945309417232121458176568075500134360255254120680009493393621969694715522 : ℝ) ≤ (S : ℝ) * Real.log 2 ∧
      (S : ℝ) * Real.log 2 ≤ 693147180559945309417232121458176568075500134360255254120680009493393621969694715707 := by
    have aux2 (M : ℕ) (hM : M = 90)
        (hval : (2 * (logLoop 1 3 M).2.2.1, 2 * (logLoop 1 3 M).2.2.2 + 1) =
          (693147180559945309417232121458176568075500134360255254120680009493393621969694715522,
           693147180559945309417232121458176568075500134360255254120680009493393621969694715707)) :
        (693147180559945309417232121458176568075500134360255254120680009493393621969694715522 : ℝ) ≤ (S : ℝ) * Real.log 2 ∧
        (S : ℝ) * Real.log 2 ≤ 693147180559945309417232121458176568075500134360255254120680009493393621969694715707 := by
      have h := log_div_nat_bounds 1 3 (by decide) (by decide) hM
      have htwo : (1 + ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) / (1 - ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 2 := by norm_num
      have h1 := congrArg Prod.fst hval
      have h2 := congrArg Prod.snd hval
      dsimp only at h h1 h2
      rw [h1, h2, htwo] at h
      simpa only [Nat.cast_ofNat] using h
    exact aux2 90 rfl log2_val
  let k := n.log2
  let pw := 2 ^ (k + 1)
  have hlo : 2 ^ k ≤ n := (Nat.le_log2 (by omega)).mp le_rfl
  have hhi : n < 2 ^ (k + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self k)
  have hpw2 : pw = 2 * 2 ^ k := by dsimp only [pw]; rw [pow_succ]; ring
  have hpw_le : pw ≤ 2 * n + 1 := by omega
  have h2n_le : 2 * n + 1 ≤ 2 * pw := by omega
  let p := 2 * n + 1 - pw
  let q := 2 * n + 1 + pw
  have hq : 0 < q := by dsimp only [q]; omega
  have h3 : 3 * p ≤ q := by dsimp only [p, q]; omega
  have hx := log_div_nat_bounds p q hq h3 hN
  dsimp only at hx
  have hfrac : (1 + (p : ℝ) / (q : ℝ)) / (1 - (p : ℝ) / (q : ℝ)) =
      ((n : ℝ) + 1 / 2) / (2 : ℝ) ^ k := by
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hpR : (p : ℝ) = 2 * (n : ℝ) + 1 - (2 : ℝ) ^ (k + 1) := by
      have : (p : ℝ) + (pw : ℝ) = (2 * n + 1 : ℕ) := by exact_mod_cast Nat.sub_add_cancel hpw_le
      dsimp only [pw] at this; push_cast at this; linarith
    have hqEq : (q : ℝ) = 2 * (n : ℝ) + 1 + (2 : ℝ) ^ (k + 1) := by
      dsimp only [q, pw]; push_cast; ring
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have h2k1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
    have hqp_add : (q : ℝ) + (p : ℝ) = 2 * (2 * (n : ℝ) + 1) := by linarith
    have hqp_sub : (q : ℝ) - (p : ℝ) = 4 * (2 : ℝ) ^ k := by linarith
    have h1p : 1 + (p : ℝ) / (q : ℝ) = ((q : ℝ) + (p : ℝ)) / (q : ℝ) := by field_simp [hqR]
    have h1m : 1 - (p : ℝ) / (q : ℝ) = ((q : ℝ) - (p : ℝ)) / (q : ℝ) := by field_simp [hqR]
    rw [h1p, h1m, div_div_div_cancel_right₀ hqR, hqp_add, hqp_sub]
    field_simp [h2k]; ring
  rw [hfrac, Real.log_div (by positivity) (by positivity), Real.log_pow, mul_sub] at hx
  have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hmul_lo := mul_le_mul_of_nonneg_left hl2_raw.1 hkR
  have hmul_hi := mul_le_mul_of_nonneg_left hl2_raw.2 hkR
  have hrearr : (S : ℝ) * ((k : ℝ) * Real.log 2) = (k : ℝ) * ((S : ℝ) * Real.log 2) := by ring
  rw [hrearr] at hx
  set st := logLoop p q N
  change ((k * 693147180559945309417232121458176568075500134360255254120680009493393621969694715522 + 2 * st.2.2.1 : ℕ) : ℝ) ≤
      (S : ℝ) * Real.log ((n : ℝ) + 1 / 2) ∧
    (S : ℝ) * Real.log ((n : ℝ) + 1 / 2) ≤
      ((k * 693147180559945309417232121458176568075500134360255254120680009493393621969694715707 + 2 * st.2.2.2 + 1 : ℕ) : ℝ)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hx hmul_lo hmul_hi ⊢
  constructor
  · have ha := add_le_add hmul_lo hx.1; rwa [add_sub_cancel] at ha
  · have hb := add_le_add hmul_hi hx.2; rw [add_sub_cancel] at hb; linarith only [hb]

private def logRowCheck (row : ℕ × ℕ × ℕ) : Bool :=
  let res := logHalfEval row.1 90
  decide (1 ≤ row.1 ∧ res.1 == row.2.1 ∧ res.2 == row.2.2)

private def logChunk0 : List (ℕ × ℕ × ℕ) := [
  (1200, 7090493415661307911004178852314542350472838783967189499716880590256925829038582354666, 7090493415661307911004178852314542350472838783967189499716880590256925829038582356703),
  (567185811010398024530626749364361119359, 89233750306841574098297804765668935658958240843700118104397336146491108013523587312528, 89233750306841574098297804765668935658958240843700118104397336146491108013523587336395),
  (567185811010398024530626749364361119360, 89233750306841574098297804765668935658960003934349756494840385049497956130964131005076, 89233750306841574098297804765668935658960003934349756494840385049497956130964131028941),
  (2728434514670008403420969168485817598585, 90804546633636470717529126457308687101057729560476426578199271674641442789497830441046, 90804546633636470717529126457308687101057729560476426578199271674641442789497830465466),
  (2728434514670008403420969168485817598586, 90804546633636470717529126457308687101058096071013741396399103586426722521036792567296, 90804546633636470717529126457308687101058096071013741396399103586426722521036792591714),
  (13125072518265252364652948033489451447255, 92375342960431367336760448148948438543156573230780920760615761542219958424631698947212, 92375342960431367336760448148948438543156573230780920760615761542219958424631698972010),
  (13125072518265252364652948033489451447256, 92375342960431367336760448148948438543156649420836145855137230799139711022426517729378, 92375342960431367336760448148948438543156649420836145855137230799139711022426517754170),
  (63137864472644943823865524593840637181989, 93946139287226263955991769840588189985255167258696471626194878482234254415572883275396, 93946139287226263955991769840588189985255167258696471626194878482234254415572883300558),
  (63137864472644943823865524593840637181990, 93946139287226263955991769840588189985255183097052873959997744486362479457984807752094, 93946139287226263955991769840588189985255183097052873959997744486362479457984807777258),
  (303723268928114373027775770783328545481494, 95516935614021160575223091532227941427353766450907242265834758639875470543677203650590, 95516935614021160575223091532227941427353766450907242265834758639875470543677203676124)
]
private theorem logChunk0_ok : logChunk0.all logRowCheck = true := by
  dsimp -iota only [logChunk0, logRowCheck, logHalfEval, logLoop, S]; decide +kernel
private def logChunk1 : List (ℕ × ℕ × ℕ) := [
  (303723268928114373027775770783328545481495, 95516935614021160575223091532227941427353769743378061275363228821896849596392267998790, 95516935614021160575223091532227941427353769743378061275363228821896849596392268024324),
  (1461053915251550797968434682107795736938101, 97087731940816057194454413223867692869452351432027125223892484950708175687863932992876, 97087731940816057194454413223867692869452351432027125223892484950708175687863933018965),
  (1461053915251550797968434682107795736938102, 97087731940816057194454413223867692869452352116464564226839351603015716769581394567252, 97087731940816057194454413223867692869452352116464564226839351603015716769581394593339),
  (7028366811688452939371549909313704206579256, 98658528267610953813685734915507444311550936212202049680093441161370919735366606961792, 98658528267610953813685734915507444311550936212202049680093441161370919735366606988247),
  (7028366811688452939371549909313704206579257, 98658528267610953813685734915507444311550936354482614538626480937245315054743857196020, 98658528267610953813685734915507444311550936354482614538626480937245315054743857222475),
  (33809799572754868008976541824312707081804327, 100229324594405850432917056607147195753649520992633186723265020097165969961984117968696, 100229324594405850432917056607147195753649520992633186723265020097165969961984117995523),
  (33809799572754868008976541824312707081804328, 100229324594405850432917056607147195753649521022210410269003970866683827945728077849874, 100229324594405850432917056607147195753649521022210410269003970866683827945728077876697),
  (162641276099709302830837737220273342349147954, 101800120921200747052148378298786947195748105703154014592391781754873511931003106305318, 101800120921200747052148378298786947195748105703154014592391781754873511931003106332517),
  (162641276099709302830837737220273342349147955, 101800120921200747052148378298786947195748105709302515292711774827949106252383544052224, 101800120921200747052148378298786947195748105709302515292711774827949106252383544079419),
  (782382179888992250974416346328542575757944659, 103370917247995643671379699990426698637846690405265364222120310805027661690824709180510, 103370917247995643671379699990426698637846690405265364222120310805027661690824709208258)
]
private theorem logChunk1_ok : logChunk1.all logRowCheck = true := by
  dsimp -iota only [logChunk1, logRowCheck, logHalfEval, logLoop, S]; decide +kernel
private def logChunk2 : List (ℕ × ℕ × ℕ) := [
  (782382179888992250974416346328542575757944660, 103370917247995643671379699990426698637846690406543511942895193869728087246759384068096, 103370917247995643671379699990426698637846690406543511942895193869728087246759384095848),
  (3763631779626362066876153854557016042849589562, 104941713574790540290611021682066450079945275104859499575642533412537163434377758020898, 104941713574790540290611021682066450079945275104859499575642533412537163434377758049016),
  (3763631779626362066876153854557016042849589563, 104941713574790540290611021682066450079945275105125200382350908029420607767073322774760, 104941713574790540290611021682066450079945275105125200382350908029420607767073322802880),
  (18104865546174987743451021349737741531454029072, 106512509901585436909842343373706201522043859804766059028793217737609665311911741677432, 106512509901585436909842343373706201522043859804766059028793217737609665311911741705926),
  (18104865546174987743451021349737741531454029073, 106512509901585436909842343373706201522043859804821292799927810330680053390832737487148, 106512509901585436909842343373706201522043859804821292799927810330680053390832737515638),
  (87093046195293685988765131822773776640759049184, 108083306228380333529073665065345952964142444504489801516134123849152616733768263696758, 108083306228380333529073665065345952964142444504489801516134123849152616733768263725618),
  (87093046195293685988765131822773776640759049185, 108083306228380333529073665065345952964142444504501283489077837899312244990044596194386, 108083306228380333529073665065345952964142444504501283489077837899312244990044596223244),
  (418959128761830755230593930918734638606719138263, 109654102555175230148304986756985704406241029204182804073751865910313242881302267713598, 109654102555175230148304986756985704406241029204182804073751865910313242881302267743015),
  (418959128761830755230593930918734638606719138264, 109654102555175230148304986756985704406241029204185190941423076097669290782003367537888, 109654102555175230148304986756985704406241029204185190941423076097669290782003367567303),
  (2015393412457737143950862819837119035191381767860, 111224898881970126767536308448625455848339613903872208297291676427486953137558044209516, 111224898881970126767536308448625455848339613903872208297291676427486953137558044239303)
]
private theorem logChunk2_ok : logChunk2.all logRowCheck = true := by
  dsimp -iota only [logChunk2, logRowCheck, logHalfEval, logLoop, S]; decide +kernel
private def logChunk3 : List (ℕ × ℕ × ℕ) := [
  (2015393412457737143950862819837119035191381767861, 111224898881970126767536308448625455848339613903872704478331972930901211648864094621048, 111224898881970126767536308448625455848339613903872704478331972930901211648864094650835),
  (9695004424374518104106956562309874098101314208994, 112795695208765023386767630140265207290438198603559950543429655243512150667098725167288, 112795695208765023386767630140265207290438198603559950543429655243512150667098725197449),
  (9695004424374518104106956562309874098101314208995, 112795695208765023386767630140265207290438198603560053689334105360964868494215177701504, 112795695208765023386767630140265207290438198603560053689334105360964868494215177731663),
  (46637599491812628559095345916841934793182568094865, 114366491535559920005998951831904958732536783303247586496197917550097457735472358245462, 114366491535559920005998951831904958732536783303247586496197917550097457735472358275991),
  (46637599491812628559095345916841934793182568094866, 114366491535559920005998951831904958732536783303247607938124836956680982642541609059206, 114366491535559920005998951831904958732536783303247607938124836956680982642541609089735),
  (224349117457885828758579882694742381596977990220936, 115937287862354816625230273523544710174635368002935148238811113582746769004772551382172, 115937287862354816625230273523544710174635368002935148238811113582746769004772551413252),
  (224349117457885828758579882694742381596977990220937, 115937287862354816625230273523544710174635368002935152696149797732984732946437440262086, 115937287862354816625230273523544710174635368002935152696149797732984732946437440293168),
  (1079226354970698673807586618570360947510702551808683, 117508084189149713244461595215184461616733952702622702913365791435752774409185944592314, 117508084189149713244461595215184461616733952702622702913365791435752774409185944623768),
  (1079226354970698673807586618570360947510702551808684, 117508084189149713244461595215184461616733952702622703839955468748766786545195800116794, 117508084189149713244461595215184461616733952702622703839955468748766786545195800148246),
  (5191593969528229481548487900637780287379937276848877, 119078880515944609863692916906824213058832537402310255931550396992506675663464551888292, 119078880515944609863692916906824213058832537402310255931550396992506675663464551920110)
]
private theorem logChunk3_ok : logChunk3.all logRowCheck = true := by
  dsimp -iota only [logChunk3, logRowCheck, logHalfEval, logLoop, S]; decide +kernel
private def logChunk4 : List (ℕ × ℕ × ℕ) := [
  (5191593969528229481548487900637780287379937276848878, 119078880515944609863692916906824213058832537402310256124169466563325211442577674401538, 119078880515944609863692916906824213058832537402310256124169466563325211442577674433360),
  (24974045361571671025466033433085739956605779438657641, 120649676842739506482924238598463964500931122101997808862440413988668875946822912668370, 120649676842739506482924238598463964500931122101997808862440413988668875946822912700745),
  (24974045361571671025466033433085739956605779438657642, 120649676842739506482924238598463964500931122101997808902481984568128567602724911553248, 120649676842739506482924238598463964500931122101997808902481984568128567602724911585625),
  (120137080323043180750457658011634704818438097089872253, 122220473169534403102155560290103715943029706801685361774166861096249577516098539318542, 122220473169534403102155560290103715943029706801685361774166861096249577516098539351289),
  (120137080323043180750457658011634704818438097089872254, 122220473169534403102155560290103715943029706801685361782490685824726790244287093854056, 122220473169534403102155560290103715943029706801685361782490685824726790244287093886805),
  (577916707509216843136874781573125649513234724045186742, 123791269496329299721386881981743467385128291501372914689943155744248050155475310543578, 123791269496329299721386881981743467385128291501372914689943155744248050155475310576693),
  (577916707509216843136874781573125649513234724045186743, 123791269496329299721386881981743467385128291501372914691673508902421888911243962293300, 123791269496329299721386881981743467385128291501372914691673508902421888911243962326415),
  (2780055249555056615744493002961925728371599123159509597, 125362065823124196340618203673383218827226876201060467601710861707865340253958480142858, 125362065823124196340618203673383218827226876201060467601710861707865340253958480176343),
  (2780055249555056615744493002961925728371599123159509598, 125362065823124196340618203673383218827226876201060467602070566789323720765021342884500, 125362065823124196340618203673383218827226876201060467602070566789323720765021342917987),
  (13373392895818585852122712656391029482844961249046748959, 126932862149919092959849525365022970269325460900748020512480238255895497701368139079726, 126932862149919092959849525365022970269325460900748020512480238255895497701368139113764)
]
private theorem logChunk4_ok : logChunk4.all logRowCheck = true := by
  dsimp -iota only [logChunk4, logRowCheck, logHalfEval, logLoop, S]; decide +kernel
private def logChunk5 : List (ℕ × ℕ × ℕ) := [
  (13373392895818585852122712656391029482844961249046748960, 126932862149919092959849525365022970269325460900748020512555013595840282144540929982246, 126932862149919092959849525365022970269325460900748020512555013595840282144540930016288),
  (64332404032098030796494140474480855994120451681669587691, 128503658476713989579080847056662721711424045600435573423021393392207510102420999383746, 128503658476713989579080847056662721711424045600435573423021393392207510102420999418154),
  (64332404032098030796494140474480855994120451681669587692, 128503658476713989579080847056662721711424045600435573423036937658196716096830435249648, 128503658476713989579080847056662721711424045600435573423036937658196716096830435284058),
  (309469574459531763822024474838653066140811733318655651961, 130074454803508886198312168748302473153522630300123126333517550062869731279871255512934, 130074454803508886198312168748302473153522630300123126333517550062869731279871255547714),
  (309469574459531763822024474838653066140811733318655651962, 130074454803508886198312168748302473153522630300123126333520781398298250978971082836782, 130074454803508886198312168748302473153522630300123126333520781398298250978971082871562),
  (1488696388034550241280395947227396312636212402637531036056, 131645251130303782817543490439942224595621214999810679244006350486392366709735171010132, 131645251130303782817543490439942224595621214999810679244006350486392366709735171045286),
  (1488696388034550241280395947227396312636212402637531036057, 131645251130303782817543490439942224595621214999810679244007022215032294592473753660232, 131645251130303782817543490439942224595621214999810679244007022215032294592473753695384),
  (7161340301765022116838768702615254962373812877301782408836, 133216047457098679436774812131581976037719799699498232154494303641713494965406613620038, 133216047457098679436774812131581976037719799699498232154494303641713494965406613655747),
  (7161340301765022116838768702615254962373812877301782408837, 133216047457098679436774812131581976037719799699498232154494443280378585847160654655068, 133216047457098679436774812131581976037719799699498232154494443280378585847160654690777),
  (34449465539036224683967246856722986320942579167912836857853, 134786843783893576056006133823221727479818384399185785064981853619411384168474669707454, 134786843783893576056006133823221727479818384399185785064981853619411384168474669743533)
]
private theorem logChunk5_ok : logChunk5.all logRowCheck = true := by
  dsimp -iota only [logChunk5, logRowCheck, logHalfEval, logLoop, S]; decide +kernel
private def logChunk6 : List (ℕ × ℕ × ℕ) := [
  (34449465539036224683967246856722986320942579167912836857854, 134786843783893576056006133823221727479818384399185785064981882647437925446899840120936, 134786843783893576056006133823221727479818384399185785064981882647437925446899840157013),
  (165718374761879114431092002167610384916191185374271115743003, 136357640110688472675237455514861478921916969098873337975469340062915797942509952478108, 136357640110688472675237455514861478921916969098873337975469340062915797942509952514555),
  (165718374761879114431092002167610384916191185374271115743004, 136357640110688472675237455514861478921916969098873337975469346097249657642141465821892, 136357640110688472675237455514861478921916969098873337975469346097249657642141465858335),
  (797184493402358873683880581042750933157550347797954017095781, 137928436437483369294468777206501230364015553798560890885956817965503992993128135023674, 137928436437483369294468777206501230364015553798560890885956817965503992993128135060489),
  (797184493402358873683880581042750933157550347797954017095782, 137928436437483369294468777206501230364015553798560890885956819219918759306545482811572, 137928436437483369294468777206501230364015553798560890885956819219918759306545482848395),
  (3834837973968369970921985223664622532745480280386218225731845, 139499232764278265913700098898140981806114138498248443796444290189410149274558711012086, 139499232764278265913700098898140981806114138498248443796444290189410149274558711049458),
  (3834837973968369970921985223664622532745480280386218225731846, 139499232764278265913700098898140981806114138498248443796444290450177359463931909922862, 139499232764278265913700098898140981806114138498248443796444290450177359463931909960232),
  (18447401333441839767232695669932052264108019175547017146511626, 141070029091073162532931420589780733248212723197935996706931762624217100814544459790308, 141070029091073162532931420589780733248212723197935996706931762624217100814544459828056),
  (18447401333441839767232695669932052264108019175547017146511627, 141070029091073162532931420589780733248212723197935996706931762678425277994881444418134, 141070029091073162532931420589780733248212723197935996706931762678425277994881444455874),
  (88740806852112037162270913370892821989398432820599184388734282, 142640825417868059152162742281420484690311307897623549617419234935974028981926536629404, 142640825417868059152162742281420484690311307897623549617419234935974028981926536667516)
]
private theorem logChunk6_ok : logChunk6.all logRowCheck = true := by
  dsimp -iota only [logChunk6, logRowCheck, logHalfEval, logLoop, S]; decide +kernel
private def logChunk7 : List (ℕ × ℕ × ℕ) := [
  (88740806852112037162270913370892821989398432820599184388734283, 142640825417868059152162742281420484690311307897623549617419234947242801888922028217580, 142640825417868059152162742281420484690311307897623549617419234947242801888922028255694),
  (426885644130700044797522880255764100896100660050931150451703128, 144211621744662955771394063973060236132409892597311102527906707239501070093364860282372, 144211621744662955771394063973060236132409892597311102527906707239501070093364860321039),
  (426885644130700044797522880255764100896100660050931150451703129, 144211621744662955771394063973060236132409892597311102527906707241843617831264026799474, 144211621744662955771394063973060236132409892597311102527906707241843617831264026838139),
  (2053523735349557092322714955334325618588617234530124522713900348, 145782418071457852390625385664699987574508477296998655438394179536447901631258170011904, 145782418071457852390625385664699987574508477296998655438394179536447901631258170050941),
  (2053523735349557092322714955334325618588617234530124522713900349, 145782418071457852390625385664699987574508477296998655438394179536934869462594084393636, 145782418071457852390625385664699987574508477296998655438394179536934869462594084432679),
  (9878429480174523323109858864657427914739692625194159054609821293, 147353214398252749009856707356339739016607061996686208348881651833062321307049214664540, 147353214398252749009856707356339739016607061996686208348881651833062321307049214703951),
  (9878429480174523323109858864657427914739692625194159054609821294, 147353214398252749009856707356339739016607061996686208348881651833163551973523773825710, 147353214398252749009856707356339739016607061996686208348881651833163551973523773865115),
  (47519961573840861150262522577368395775885199533051652671490526744, 148924010725047645629088029047979490458705646696373761259369124129232240643309944178902, 148924010725047645629088029047979490458705646696373761259369124129232240643309944218681),
  (47519961573840861150262522577368395775885199533051652671490526745, 148924010725047645629088029047979490458705646696373761259369124129253284431370380813886, 148924010725047645629088029047979490458705646696373761259369124129253284431370380853663),
  (228593700295304135856380962643023440714005904780914625762704974096, 150494807051842542248319350739619241900804231396061314169856596425391579206004698516862, 150494807051842542248319350739619241900804231396061314169856596425391579206004698557198)
]
private theorem logChunk7_ok : logChunk7.all logRowCheck = true := by
  dsimp -iota only [logChunk7, logRowCheck, logHalfEval, logLoop, S]; decide +kernel
private def logChunk8 : List (ℕ × ℕ × ℕ) := [
  (228593700295304135856380962643023440714005904780914625762704974097, 150494807051842542248319350739619241900804231396061314169856596425395953779751517306182, 150494807051842542248319350739619241900804231396061314169856596425395953779751517346514),
  (1099644824701733172768346359157676888291751592893194032016150685547, 152065603378637438867550672431258993342902816095748867080344068721545675771640799107548, 152065603378637438867550672431258993342902816095748867080344068721545675771640799148248),
  (1099644824701733172768346359157676888291751592893194032016150685548, 152065603378637438867550672431258993342902816095748867080344068721546585156178002962656, 152065603378637438867550672431258993342902816095748867080344068721546585156178003003354),
  (5289816556323296626355936363223888671525705711663845776656767648145, 153636399705432335486781994122898744785001400795436419990831541017699889632814935697800, 153636399705432335486781994122898744785001400795436419990831541017699889632814935738878),
  (5289816556323296626355936363223888671525705711663845776656767648146, 153636399705432335486781994122898744785001400795436419990831541017700078675287269568884, 153636399705432335486781994122898744785001400795436419990831541017700078675287269609954),
  (25446542893649247557910910718777965373156866273469005219487483348222, 155207196032227232106013315814538496227099985495123972901319013313853847161148868932656, 155207196032227232106013315814538496227099985495123972901319013313853847161148868974102),
  (25446542893649247557910910718777965373156866273469005219487483348223, 155207196032227232106013315814538496227099985495123972901319013313853886459217929998408, 155207196032227232106013315814538496227099985495123972901319013313853886459217930039850),
  (122410019013664313339800588570420008504537909425476925872954836644324, 156777992359022128725244637506178247669198570194811525811806485610007751977913823651052, 156777992359022128725244637506178247669198570194811525811806485610007751977913823693051),
  (122410019013664313339800588570420008504537909425476925872954836644325, 156777992359022128725244637506178247669198570194811525811806485610007760147179771468384, 156777992359022128725244637506178247669198570194811525811806485610007760147179771510381),
  (588850627668770804735669602481064651501909150179175016312330737428515, 158348788685817025344475959197817999111297154894499078722293957906161667290575451013968, 158348788685817025344475959197817999111297154894499078722293957906161667290575451056335)
]
private theorem logChunk8_ok : logChunk8.all logRowCheck = true := by
  dsimp -iota only [logChunk8, logRowCheck, logHalfEval, logLoop, S]; decide +kernel
private def logChunk9 : List (ℕ × ℕ × ℕ) := [
  (588850627668770804735669602481064651501909150179175016312330737428516, 158348788685817025344475959197817999111297154894499078722293957906161668988798995342940, 158348788685817025344475959197817999111297154894499078722293957906161668988798995385309),
  (2832652625167872016831719539304281475924223698125822910574882468891293, 159919585012611921963707280889457750553395739594186631632781430202315576110185744635396, 159919585012611921963707280889457750553395739594186631632781430202315576110185744678137),
  (2832652625167872016831719539304281475924223698125822910574882468891294, 159919585012611921963707280889457750553395739594186631632781430202315576463211735579398, 159919585012611921963707280889457750553395739594186631632781430202315576463211735622137),
  (13626411381502172940789811737690602745283702216220658914594420971133315, 161490381339406818582938602581097501995494324293874184543268902498469484321170613578604, 161490381339406818582938602581097501995494324293874184543268902498469484321170613621713),
  (13626411381502172940789811737690602745283702216220658914594420971133316, 161490381339406818582938602581097501995494324293874184543268902498469484394557507016848, 161490381339406818582938602581097501995494324293874184543268902498469484394557507059957),
  (65549543734445032137807206325736379894486169397213788571467183392655328, 163061177666201715202169924272737253437592908993561737453756374794623392531515906669136, 163061177666201715202169924272737253437592908993561737453756374794623392531515906712800),
  (65549543734445032137807206325736379894486169397213788571467183392655329, 163061177666201715202169924272737253437592908993561737453756374794623392546771542986776, 163061177666201715202169924272737253437592908993561737453756374794623392546771543030438),
  (315324597467146914511843273234263415240751307314343148374870945013690846, 164631973992996611821401245964377004879691493693249290364243847090777300746541044000294, 164631973992996611821401245964377004879691493693249290364243847090777300746541044044326),
  (315324597467146914511843273234263415240751307314343148374870945013690847, 164631973992996611821401245964377004879691493693249290364243847090777300749712379214960, 164631973992996611821401245964377004879691493693249290364243847090777300749712379258996),
  (1516861843777714647572294671241724671983473825430802056831409735622956523, 166202770319791508440632567656016756321790078392936843274731319386931208951388032033594, 166202770319791508440632567656016756321790078392936843274731319386931208951388032077998)
]
private theorem logChunk9_ok : logChunk9.all logRowCheck = true := by
  dsimp -iota only [logChunk9, logRowCheck, logHalfEval, logLoop, S]; decide +kernel
private def logChunk10 : List (ℕ × ℕ × ℕ) := [
  (1516861843777714647572294671241724671983473825430802056831409735622956524, 166202770319791508440632567656016756321790078392936843274731319386931208952047287854486, 166202770319791508440632567656016756321790078392936843274731319386931208952047287898888),
  (7296829589542095152255893471423506257875643943038407466467887707902393034, 167773566646586405059863889347656507763888663092624396185218791683085117154742886839534, 167773566646586405059863889347656507763888663092624396185218791683085117154742886884491),
  (7296829589542095152255893471423506257875643943038407466467887707902393035, 167773566646586405059863889347656507763888663092624396185218791683085117154879932660288, 167773566646586405059863889347656507763888663092624396185218791683085117154879932705243),
  (35101233693250939811703724413083458998068067106374657696909418683399569489, 169344362973381301679095211039296259205987247792311949095706263979239025358001904849000, 169344362973381301679095211039296259205987247792311949095706263979239025358001904894329),
  (35101233693250939811703724413083458998068067106374657696909418683399569490, 169344362973381301679095211039296259205987247792311949095706263979239025358030393876160, 169344362973381301679095211039296259205987247792311949095706263979239025358030393921489),
  (168853690725362538682867918110639343363625920306879635234908337054076932366, 170915159300176198298326532730936010648085832491999502006193736275392933561156263287596, 170915159300176198298326532730936010648085832491999502006193736275392933561156263333291),
  (168853690725362538682867918110639343363625920306879635234908337054076932367, 170915159300176198298326532730936010648085832491999502006193736275392933561162185574488, 170915159300176198298326532730936010648085832491999502006193736275392933561162185620187),
  (812266859926875474507771808959105676106337871360724858495286183557818778265, 172485955626971094917557854422575762090184417191687054916681208571546841764301687540398, 172485955626971094917557854422575762090184417191687054916681208571546841764301687586461),
  (812266859926875474507771808959105676106337871360724858495286183557818778266, 172485955626971094917557854422575762090184417191687054916681208571546841764302918662886, 172485955626971094917557854422575762090184417191687054916681208571546841764302918708953),
  (3907391356985986082112696535121385600948470924228481925178496219176408835980, 174056751953765991536789176114215513532283001891374607827168680867700749967445091157230, 174056751953765991536789176114215513532283001891374607827168680867700749967445091203850)
]
private theorem logChunk10_ok : logChunk10.all logRowCheck = true := by
  dsimp -iota only [logChunk10, logRowCheck, logHalfEval, logLoop, S]; decide +kernel
private def logChunk11 : List (ℕ × ℕ × ℕ) := [
  (3907391356985986082112696535121385600948470924228481925178496219176408835981, 174056751953765991536789176114215513532283001891374607827168680867700749967445347082452, 174056751953765991536789176114215513532283001891374607827168680867700749967445347129074),
  (18796417741360597740045402244804919638148810060682357420886958619943751434333, 175627548280560888156020497805855264974381586591062160737656153163854658170588194008598, 175627548280560888156020497805855264974381586591062160737656153163854658170588194055592),
  (18796417741360597740045402244804919638148810060682357420886958619943751434334, 175627548280560888156020497805855264974381586591062160737656153163854658170588247210224, 175627548280560888156020497805855264974381586591062160737656153163854658170588247257220),
  (90419742387990998835352718649705644826153755668078390417366079729425743142452, 177198344607355784775251819497495016416480171290749713648143625460008566373731297822248, 177198344607355784775251819497495016416480171290749713648143625460008566373731297869610),
  (90419742387990998835352718649705644826153755668078390417366079729425743142453, 177198344607355784775251819497495016416480171290749713648143625460008566373731308881778, 177198344607355784775251819497495016416480171290749713648143625460008566373731308929142)
]
private theorem logChunk11_ok : logChunk11.all logRowCheck = true := by
  dsimp -iota only [logChunk11, logRowCheck, logHalfEval, logLoop, S]; decide +kernel

private def allLogRows : List (ℕ × ℕ × ℕ) :=
  logChunk0 ++ logChunk1 ++ logChunk2 ++ logChunk3 ++ logChunk4 ++ logChunk5 ++ logChunk6 ++ logChunk7 ++ logChunk8 ++ logChunk9 ++ logChunk10 ++ logChunk11

private theorem allLogRows_ok : allLogRows.all logRowCheck = true := by
  unfold allLogRows
  simp only [List.all_append, Bool.and_eq_true, logChunk0_ok, logChunk1_ok, logChunk2_ok, logChunk3_ok, logChunk4_ok, logChunk5_ok, logChunk6_ok, logChunk7_ok, logChunk8_ok, logChunk9_ok, logChunk10_ok, logChunk11_ok, and_self]

private lemma log_of_mem {n lo hi : ℕ} (h : (n, lo, hi) ∈ allLogRows) :
    (lo : ℝ) ≤ (S : ℝ) * Real.log ((n : ℝ) + 1 / 2) ∧
    (S : ℝ) * Real.log ((n : ℝ) + 1 / 2) ≤ (hi : ℝ) := by
  have hc := List.all_eq_true.mp allLogRows_ok (n, lo, hi) h
  unfold logRowCheck at hc; dsimp only at hc
  rcases of_decide_eq_true hc with ⟨hn1, hlo, hhi⟩
  have hs := logHalfEval_spec hn1 rfl
  rw [eq_of_beq hlo, eq_of_beq hhi] at hs
  exact hs

-- Section 5: 80-digit enclosure of phaseConst c

private theorem phaseConst_bounds :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    (301640320467533197887531657796896540659899773943765236940744005383060581439502939867 : ℝ) ≤ (S : ℝ) * c ∧ (S : ℝ) * c ≤ (301640320467533197887531657796896540659899773943765236940744005383060581439502967599 : ℝ) := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  have hsplit := ArctanR2H2Phase.phaseConst_eq_sub_tsum 1200
  change c = angleSum 1200 - Real.log ((1200 : ℝ) + 1 / 2) -
    ∑' k : ℕ, d (1 / (((1200 + k : ℕ) : ℝ) + 1)) at hsplit
  obtain ⟨ha_lo, ha_hi⟩ := angleSum_1200_bounds
  obtain ⟨hlog_lo, hlog_hi⟩ := log_of_mem (n := 1200) (lo := 7090493415661307911004178852314542350472838783967189499716880590256925829038582354666) (hi := 7090493415661307911004178852314542350472838783967189499716880590256925829038582356703)
    (by unfold allLogRows logChunk0; simp)
  obtain ⟨ht_lo, ht_hi⟩ := tail_1200_bounds
  obtain ⟨hT_lo, hT_hi⟩ := teleT_1200_bounds
  have hsc : (0 : ℝ) ≤ (S : ℝ) := by positivity
  have htsum_lo := mul_le_mul_of_nonneg_left ht_lo hsc
  have htsum_hi := mul_le_mul_of_nonneg_left ht_hi hsc
  have herr : (S : ℝ) * ((856069055 : ℝ) / (1200 : ℝ) ^ 30) ≤ (4 : ℝ) := by
    unfold S; push_cast; norm_num
  have hmul : (S : ℝ) * c = (S : ℝ) * angleSum 1200 - (S : ℝ) * Real.log ((1200 : ℝ) + 1 / 2) -
      (S : ℝ) * ∑' k : ℕ, d (1 / (((1200 + k : ℕ) : ℝ) + 1)) := by
    rw [hsplit]; ring
  rw [mul_add] at htsum_hi
  push_cast at hlog_lo hlog_hi
  constructor <;> linarith only [hmul, ha_lo, ha_hi, hlog_lo, hlog_hi, htsum_lo, htsum_hi, hT_lo, hT_hi, herr]

-- Section 6: Monotonicity and certified exclusion of 57 <= k <= 113

private lemma log_plus_inv_sq_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (a + 1 / 2) + 1 / (3 * a ^ 2) ≤ Real.log (b + 1 / 2) + 1 / (3 * b ^ 2) := by
  let f (x : ℝ) := Real.log (x + 1 / 2) + 1 / (3 * x ^ 2)
  let g (x : ℝ) := 1 / (x + 1 / 2) - 2 / (3 * x ^ 3)
  have hd : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivAt f (g x) x := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := hx
    have hx0 : x ≠ 0 := by linarith
    have hhalf : x + 1 / 2 ≠ 0 := by linarith
    have h1 : HasDerivAt (fun z : ℝ => Real.log (z + 1 / 2)) (1 / (x + 1 / 2)) x := by
      simpa using ((hasDerivAt_id x).add_const (1 / 2 : ℝ)).log hhalf
    have h2 : HasDerivAt (fun z : ℝ => 1 / (3 * z ^ 2)) (-(2 / (3 * x ^ 3))) x := by
      have hden : HasDerivAt (fun z : ℝ => 3 * z ^ 2) (6 * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul (3 : ℝ) using 1 <;> first | rfl | skip
        norm_num; ring
      convert (hasDerivAt_const x (1 : ℝ)).div hden (by positivity : 3 * x ^ 2 ≠ 0) using 1 <;> first | rfl | skip
      field_simp [hx0]; ring
    convert h1.add h2 using 1 <;> rfl
  have hg : ∀ x ∈ Set.Ici (1 : ℝ), 0 ≤ g x := by
    intro x hx; have hx1 : (1 : ℝ) ≤ x := hx; dsimp only [g]
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    have hx3 : x ^ 3 ≥ x := by nlinarith [sq_nonneg x]
    nlinarith
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1 : ℝ))
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hg x (interior_subset hx))
    ha (ha.trans hab) hab

private def straddleTable : List (ℕ × ℕ × ℕ × ℕ) := [
  (57, 567185811010398024530626749364361119359, 89233750306841574098297804765668935658958240843700118104397336146491108013523587336395, 89233750306841574098297804765668935658960003934349756494840385049497956130964131005076),
  (58, 2728434514670008403420969168485817598585, 90804546633636470717529126457308687101057729560476426578199271674641442789497830465466, 90804546633636470717529126457308687101058096071013741396399103586426722521036792567296),
  (59, 13125072518265252364652948033489451447255, 92375342960431367336760448148948438543156573230780920760615761542219958424631698972010, 92375342960431367336760448148948438543156649420836145855137230799139711022426517729378),
  (60, 63137864472644943823865524593840637181989, 93946139287226263955991769840588189985255167258696471626194878482234254415572883300558, 93946139287226263955991769840588189985255183097052873959997744486362479457984807752094),
  (61, 303723268928114373027775770783328545481494, 95516935614021160575223091532227941427353766450907242265834758639875470543677203676124, 95516935614021160575223091532227941427353769743378061275363228821896849596392267998790),
  (62, 1461053915251550797968434682107795736938101, 97087731940816057194454413223867692869452351432027125223892484950708175687863933018965, 97087731940816057194454413223867692869452352116464564226839351603015716769581394567252),
  (63, 7028366811688452939371549909313704206579256, 98658528267610953813685734915507444311550936212202049680093441161370919735366606988247, 98658528267610953813685734915507444311550936354482614538626480937245315054743857196020),
  (64, 33809799572754868008976541824312707081804327, 100229324594405850432917056607147195753649520992633186723265020097165969961984117995523, 100229324594405850432917056607147195753649521022210410269003970866683827945728077849874),
  (65, 162641276099709302830837737220273342349147954, 101800120921200747052148378298786947195748105703154014592391781754873511931003106332517, 101800120921200747052148378298786947195748105709302515292711774827949106252383544052224),
  (66, 782382179888992250974416346328542575757944659, 103370917247995643671379699990426698637846690405265364222120310805027661690824709208258, 103370917247995643671379699990426698637846690406543511942895193869728087246759384068096),
  (67, 3763631779626362066876153854557016042849589562, 104941713574790540290611021682066450079945275104859499575642533412537163434377758049016, 104941713574790540290611021682066450079945275105125200382350908029420607767073322774760),
  (68, 18104865546174987743451021349737741531454029072, 106512509901585436909842343373706201522043859804766059028793217737609665311911741705926, 106512509901585436909842343373706201522043859804821292799927810330680053390832737487148),
  (69, 87093046195293685988765131822773776640759049184, 108083306228380333529073665065345952964142444504489801516134123849152616733768263725618, 108083306228380333529073665065345952964142444504501283489077837899312244990044596194386),
  (70, 418959128761830755230593930918734638606719138263, 109654102555175230148304986756985704406241029204182804073751865910313242881302267743015, 109654102555175230148304986756985704406241029204185190941423076097669290782003367537888),
  (71, 2015393412457737143950862819837119035191381767860, 111224898881970126767536308448625455848339613903872208297291676427486953137558044239303, 111224898881970126767536308448625455848339613903872704478331972930901211648864094621048),
  (72, 9695004424374518104106956562309874098101314208994, 112795695208765023386767630140265207290438198603559950543429655243512150667098725197449, 112795695208765023386767630140265207290438198603560053689334105360964868494215177701504),
  (73, 46637599491812628559095345916841934793182568094865, 114366491535559920005998951831904958732536783303247586496197917550097457735472358275991, 114366491535559920005998951831904958732536783303247607938124836956680982642541609059206),
  (74, 224349117457885828758579882694742381596977990220936, 115937287862354816625230273523544710174635368002935148238811113582746769004772551413252, 115937287862354816625230273523544710174635368002935152696149797732984732946437440262086),
  (75, 1079226354970698673807586618570360947510702551808683, 117508084189149713244461595215184461616733952702622702913365791435752774409185944623768, 117508084189149713244461595215184461616733952702622703839955468748766786545195800116794),
  (76, 5191593969528229481548487900637780287379937276848877, 119078880515944609863692916906824213058832537402310255931550396992506675663464551920110, 119078880515944609863692916906824213058832537402310256124169466563325211442577674401538),
  (77, 24974045361571671025466033433085739956605779438657641, 120649676842739506482924238598463964500931122101997808862440413988668875946822912700745, 120649676842739506482924238598463964500931122101997808902481984568128567602724911553248),
  (78, 120137080323043180750457658011634704818438097089872253, 122220473169534403102155560290103715943029706801685361774166861096249577516098539351289, 122220473169534403102155560290103715943029706801685361782490685824726790244287093854056),
  (79, 577916707509216843136874781573125649513234724045186742, 123791269496329299721386881981743467385128291501372914689943155744248050155475310576693, 123791269496329299721386881981743467385128291501372914691673508902421888911243962293300),
  (80, 2780055249555056615744493002961925728371599123159509597, 125362065823124196340618203673383218827226876201060467601710861707865340253958480176343, 125362065823124196340618203673383218827226876201060467602070566789323720765021342884500),
  (81, 13373392895818585852122712656391029482844961249046748959, 126932862149919092959849525365022970269325460900748020512480238255895497701368139113764, 126932862149919092959849525365022970269325460900748020512555013595840282144540929982246),
  (82, 64332404032098030796494140474480855994120451681669587691, 128503658476713989579080847056662721711424045600435573423021393392207510102420999418154, 128503658476713989579080847056662721711424045600435573423036937658196716096830435249648),
  (83, 309469574459531763822024474838653066140811733318655651961, 130074454803508886198312168748302473153522630300123126333517550062869731279871255547714, 130074454803508886198312168748302473153522630300123126333520781398298250978971082836782),
  (84, 1488696388034550241280395947227396312636212402637531036056, 131645251130303782817543490439942224595621214999810679244006350486392366709735171045286, 131645251130303782817543490439942224595621214999810679244007022215032294592473753660232),
  (85, 7161340301765022116838768702615254962373812877301782408836, 133216047457098679436774812131581976037719799699498232154494303641713494965406613655747, 133216047457098679436774812131581976037719799699498232154494443280378585847160654655068),
  (86, 34449465539036224683967246856722986320942579167912836857853, 134786843783893576056006133823221727479818384399185785064981853619411384168474669743533, 134786843783893576056006133823221727479818384399185785064981882647437925446899840120936),
  (87, 165718374761879114431092002167610384916191185374271115743003, 136357640110688472675237455514861478921916969098873337975469340062915797942509952514555, 136357640110688472675237455514861478921916969098873337975469346097249657642141465821892),
  (88, 797184493402358873683880581042750933157550347797954017095781, 137928436437483369294468777206501230364015553798560890885956817965503992993128135060489, 137928436437483369294468777206501230364015553798560890885956819219918759306545482811572),
  (89, 3834837973968369970921985223664622532745480280386218225731845, 139499232764278265913700098898140981806114138498248443796444290189410149274558711049458, 139499232764278265913700098898140981806114138498248443796444290450177359463931909922862),
  (90, 18447401333441839767232695669932052264108019175547017146511626, 141070029091073162532931420589780733248212723197935996706931762624217100814544459828056, 141070029091073162532931420589780733248212723197935996706931762678425277994881444418134),
  (91, 88740806852112037162270913370892821989398432820599184388734282, 142640825417868059152162742281420484690311307897623549617419234935974028981926536667516, 142640825417868059152162742281420484690311307897623549617419234947242801888922028217580),
  (92, 426885644130700044797522880255764100896100660050931150451703128, 144211621744662955771394063973060236132409892597311102527906707239501070093364860321039, 144211621744662955771394063973060236132409892597311102527906707241843617831264026799474),
  (93, 2053523735349557092322714955334325618588617234530124522713900348, 145782418071457852390625385664699987574508477296998655438394179536447901631258170050941, 145782418071457852390625385664699987574508477296998655438394179536934869462594084393636),
  (94, 9878429480174523323109858864657427914739692625194159054609821293, 147353214398252749009856707356339739016607061996686208348881651833062321307049214703951, 147353214398252749009856707356339739016607061996686208348881651833163551973523773825710),
  (95, 47519961573840861150262522577368395775885199533051652671490526744, 148924010725047645629088029047979490458705646696373761259369124129232240643309944218681, 148924010725047645629088029047979490458705646696373761259369124129253284431370380813886),
  (96, 228593700295304135856380962643023440714005904780914625762704974096, 150494807051842542248319350739619241900804231396061314169856596425391579206004698557198, 150494807051842542248319350739619241900804231396061314169856596425395953779751517306182),
  (97, 1099644824701733172768346359157676888291751592893194032016150685547, 152065603378637438867550672431258993342902816095748867080344068721545675771640799148248, 152065603378637438867550672431258993342902816095748867080344068721546585156178002962656),
  (98, 5289816556323296626355936363223888671525705711663845776656767648145, 153636399705432335486781994122898744785001400795436419990831541017699889632814935738878, 153636399705432335486781994122898744785001400795436419990831541017700078675287269568884),
  (99, 25446542893649247557910910718777965373156866273469005219487483348222, 155207196032227232106013315814538496227099985495123972901319013313853847161148868974102, 155207196032227232106013315814538496227099985495123972901319013313853886459217929998408),
  (100, 122410019013664313339800588570420008504537909425476925872954836644324, 156777992359022128725244637506178247669198570194811525811806485610007751977913823693051, 156777992359022128725244637506178247669198570194811525811806485610007760147179771468384),
  (101, 588850627668770804735669602481064651501909150179175016312330737428515, 158348788685817025344475959197817999111297154894499078722293957906161667290575451056335, 158348788685817025344475959197817999111297154894499078722293957906161668988798995342940),
  (102, 2832652625167872016831719539304281475924223698125822910574882468891293, 159919585012611921963707280889457750553395739594186631632781430202315576110185744678137, 159919585012611921963707280889457750553395739594186631632781430202315576463211735579398),
  (103, 13626411381502172940789811737690602745283702216220658914594420971133315, 161490381339406818582938602581097501995494324293874184543268902498469484321170613621713, 161490381339406818582938602581097501995494324293874184543268902498469484394557507016848),
  (104, 65549543734445032137807206325736379894486169397213788571467183392655328, 163061177666201715202169924272737253437592908993561737453756374794623392531515906712800, 163061177666201715202169924272737253437592908993561737453756374794623392546771542986776),
  (105, 315324597467146914511843273234263415240751307314343148374870945013690846, 164631973992996611821401245964377004879691493693249290364243847090777300746541044044326, 164631973992996611821401245964377004879691493693249290364243847090777300749712379214960),
  (106, 1516861843777714647572294671241724671983473825430802056831409735622956523, 166202770319791508440632567656016756321790078392936843274731319386931208951388032077998, 166202770319791508440632567656016756321790078392936843274731319386931208952047287854486),
  (107, 7296829589542095152255893471423506257875643943038407466467887707902393034, 167773566646586405059863889347656507763888663092624396185218791683085117154742886884491, 167773566646586405059863889347656507763888663092624396185218791683085117154879932660288),
  (108, 35101233693250939811703724413083458998068067106374657696909418683399569489, 169344362973381301679095211039296259205987247792311949095706263979239025358001904894329, 169344362973381301679095211039296259205987247792311949095706263979239025358030393876160),
  (109, 168853690725362538682867918110639343363625920306879635234908337054076932366, 170915159300176198298326532730936010648085832491999502006193736275392933561156263333291, 170915159300176198298326532730936010648085832491999502006193736275392933561162185574488),
  (110, 812266859926875474507771808959105676106337871360724858495286183557818778265, 172485955626971094917557854422575762090184417191687054916681208571546841764301687586461, 172485955626971094917557854422575762090184417191687054916681208571546841764302918662886),
  (111, 3907391356985986082112696535121385600948470924228481925178496219176408835980, 174056751953765991536789176114215513532283001891374607827168680867700749967445091203850, 174056751953765991536789176114215513532283001891374607827168680867700749967445347082452),
  (112, 18796417741360597740045402244804919638148810060682357420886958619943751434333, 175627548280560888156020497805855264974381586591062160737656153163854658170588194055592, 175627548280560888156020497805855264974381586591062160737656153163854658170588247210224),
  (113, 90419742387990998835352718649705644826153755668078390417366079729425743142452, 177198344607355784775251819497495016416480171290749713648143625460008566373731297869610, 177198344607355784775251819497495016416480171290749713648143625460008566373731308881778)
]

private def straddleRowOk (row : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let k := row.1
  let l := row.2.1
  let lhi := row.2.2.1
  let rlo := row.2.2.2
  let eps : ℤ := (S / (3 * l * l) + 1 : ℕ)
  decide (1 ≤ l ∧
    2 * ((lhi : ℤ) + eps + 301640320467533197887531657796896540659899773943765236940744005383060581439502967599) < (k : ℤ) * 3141592653589793238462643383279502884197169399375105820974944592307816406286208998108 ∧
    (k : ℤ) * 3141592653589793238462643383279502884197169399375105820974944592307816406286208999232 < 2 * ((rlo : ℤ) + 301640320467533197887531657796896540659899773943765236940744005383060581439502939867))

private theorem straddleTable_ok : straddleTable.all straddleRowOk = true := by
  dsimp -iota only [straddleTable, straddleRowOk, S]; decide +kernel

private theorem straddle_mem_logs :
    straddleTable.all (fun row =>
      allLogRows.any (fun p => p.1 == row.2.1 && p.2.2 == row.2.2.1) &&
      allLogRows.any (fun p => p.1 == row.2.1 + 1 && p.2.1 == row.2.2.2)) = true := by
  decide +kernel

private theorem straddle_covers :
    ∀ k : ℕ, 57 ≤ k → k ≤ 113 → ∃ row ∈ straddleTable, row.1 = k := by
  have h : (List.range 57).all (fun i => straddleTable.any (fun row => row.1 == 57 + i)) = true := by
    decide +kernel
  intro k hk1 hk2
  have hi : k - 57 ∈ List.range 57 := List.mem_range.mpr (by omega)
  have hany := List.all_eq_true.mp h (k - 57) hi
  obtain ⟨row, hmem, heq⟩ := List.any_eq_true.mp hany
  exact ⟨row, hmem, by have := eq_of_beq heq; omega⟩

theorem exclude_window_256 : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1.H1 := by
  intro k hk1 hk2
  dsimp only
  intro hn128 _hodd htlo hthi
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  let t : ℝ := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
  let n : ℕ := ⌊t⌋₊
  change 2 ^ 128 ≤ n at hn128
  change (n : ℝ) + 1 / 2 + 1 / (6 * (n : ℝ)) < t at htlo
  change t < (n : ℝ) + 1 / 2 + 1 / (3 * (n : ℝ)) at hthi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hhalf_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have hlogt : Real.log t = (k : ℝ) * (Real.pi / 2) - c := Real.log_exp _
  have hlo : Real.log ((n : ℝ) + 1 / 2) < (k : ℝ) * (Real.pi / 2) - c := by
    rw [← hlogt]
    exact Real.log_lt_log hhalf_pos (by linarith only [htlo, show (0 : ℝ) < 1 / (6 * (n : ℝ)) by positivity])
  have hhi : (k : ℝ) * (Real.pi / 2) - c < Real.log ((n : ℝ) + 1 / 2) + 1 / (3 * (n : ℝ) ^ 2) := by
    rw [← hlogt]
    have ht_div : t / ((n : ℝ) + 1 / 2) < 1 + 1 / (3 * (n : ℝ) ^ 2) := by
      rw [div_lt_iff₀ hhalf_pos]
      have h1 : ((n : ℝ) + 1 / 2) * (1 + 1 / (3 * (n : ℝ) ^ 2)) =
          (n : ℝ) + 1 / 2 + 1 / (3 * (n : ℝ)) + 1 / (6 * (n : ℝ) ^ 2) := by field_simp; ring
      linarith only [hthi, h1, show (0 : ℝ) < 1 / (6 * (n : ℝ) ^ 2) by positivity]
    have hdiv_pos : (0 : ℝ) < t / ((n : ℝ) + 1 / 2) := div_pos (Real.exp_pos _) hhalf_pos
    have hld := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div (Real.exp_pos _).ne' hhalf_pos.ne'] at hld
    linarith only [hld, ht_div]
  obtain ⟨row, hmem, hk_eq⟩ := straddle_covers k hk1 hk2
  subst hk_eq
  let l := row.2.1
  let lhi := row.2.2.1
  let rlo := row.2.2.2
  have hrow := List.all_eq_true.mp straddleTable_ok row hmem
  unfold straddleRowOk at hrow; dsimp only at hrow
  rcases of_decide_eq_true hrow with ⟨hl1, hleftI, hrightI⟩
  have hlogs := List.all_eq_true.mp straddle_mem_logs row hmem
  obtain ⟨hmem_l_any, hmem_r_any⟩ := Bool.and_eq_true_iff.mp hlogs
  obtain ⟨pl, hpl_mem, hpl_eq⟩ := List.any_eq_true.mp hmem_l_any
  obtain ⟨hpl1, hpl2⟩ := Bool.and_eq_true_iff.mp hpl_eq
  have hlog_l_hi : (S : ℝ) * Real.log ((l : ℝ) + 1 / 2) ≤ (lhi : ℝ) := by
    have h := (log_of_mem hpl_mem).2
    rw [eq_of_beq hpl1, eq_of_beq hpl2] at h; exact h
  obtain ⟨pr, hpr_mem, hpr_eq⟩ := List.any_eq_true.mp hmem_r_any
  obtain ⟨hpr1, hpr2⟩ := Bool.and_eq_true_iff.mp hpr_eq
  have hlog_r_lo : (rlo : ℝ) ≤ (S : ℝ) * Real.log (((l + 1 : ℕ) : ℝ) + 1 / 2) := by
    have h := (log_of_mem hpr_mem).1
    rw [eq_of_beq hpr1, eq_of_beq hpr2] at h; exact h
  obtain ⟨hpi_lo, hpi_hi⟩ := pi_bounds
  obtain ⟨hc_lo, hc_hi⟩ := phaseConst_bounds
  change (301640320467533197887531657796896540659899773943765236940744005383060581439502939867 : ℝ) ≤ (S : ℝ) * c at hc_lo
  change (S : ℝ) * c ≤ (301640320467533197887531657796896540659899773943765236940744005383060581439502967599 : ℝ) at hc_hi
  have hsc_pos : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  by_cases hnl : n ≤ l
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hnlR : (n : ℝ) ≤ (l : ℝ) := by exact_mod_cast hnl
    have hmono := log_plus_inv_sq_mono hn1 hnlR
    have heps : (S : ℝ) * (1 / (3 * (l : ℝ) ^ 2)) ≤ ((S / (3 * l * l) + 1 : ℕ) : ℝ) := by
      have hden_pos : (0 : ℝ) < 3 * (l : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ l := by exact_mod_cast hl1
        positivity
      rw [mul_one_div, div_le_iff₀ hden_pos]
      have hnat : S ≤ (S / (3 * l * l) + 1) * (3 * l * l) := by
        rw [Nat.add_one_mul]; exact (Nat.lt_div_mul_add (by nlinarith : 0 < 3 * l * l)).le
      have hnatR : (S : ℝ) ≤ ((S / (3 * l * l) + 1 : ℕ) : ℝ) * (3 * (l : ℝ) * (l : ℝ)) := by
        exact_mod_cast hnat
      linarith [show (3 : ℝ) * (l : ℝ) ^ 2 = 3 * (l : ℝ) * (l : ℝ) by ring]
    have hleftR : 2 * ((lhi : ℝ) + ((S / (3 * l * l) + 1 : ℕ) : ℝ) + (301640320467533197887531657796896540659899773943765236940744005383060581439502967599 : ℝ)) <
        (row.1 : ℝ) * (3141592653589793238462643383279502884197169399375105820974944592307816406286208998108 : ℝ) := by
      have h := (Int.cast_lt (R := ℝ)).mpr hleftI
      simpa only [l, lhi, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using h
    have hmul_hi := mul_lt_mul_of_pos_left hhi hsc_pos
    have hmul_mono := mul_le_mul_of_nonneg_left hmono hsc_pos.le
    have hk_nn : (0 : ℝ) ≤ (row.1 : ℝ) := Nat.cast_nonneg _
    have hkpi := mul_le_mul_of_nonneg_left hpi_lo hk_nn
    linarith only [hleftR, hlog_l_hi, heps, hc_hi, hmul_hi, hmul_mono, hkpi]
  · have hnr : l + 1 ≤ n := by omega
    have hnrR : ((l + 1 : ℕ) : ℝ) + 1 / 2 ≤ (n : ℝ) + 1 / 2 := by
      have : ((l + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnr
      linarith
    have hlog_mono : Real.log (((l + 1 : ℕ) : ℝ) + 1 / 2) ≤ Real.log ((n : ℝ) + 1 / 2) :=
      Real.log_le_log (by positivity) hnrR
    have hrightR : (row.1 : ℝ) * (3141592653589793238462643383279502884197169399375105820974944592307816406286208999232 : ℝ) < 2 * ((rlo : ℝ) + (301640320467533197887531657796896540659899773943765236940744005383060581439502939867 : ℝ)) := by
      have h := (Int.cast_lt (R := ℝ)).mpr hrightI
      push_cast at h; exact h
    have hmul_lo := mul_lt_mul_of_pos_left hlo hsc_pos
    have hmul_mono := mul_le_mul_of_nonneg_left hlog_mono hsc_pos.le
    have hk_nn : (0 : ℝ) ≤ (row.1 : ℝ) := Nat.cast_nonneg _
    have hkpi := mul_le_mul_of_nonneg_left hpi_hi hk_nn
    linarith only [hrightR, hlog_r_lo, hc_lo, hmul_lo, hmul_mono, hkpi]

end OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1.H1 :=
  OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H1.exclude_window_256
