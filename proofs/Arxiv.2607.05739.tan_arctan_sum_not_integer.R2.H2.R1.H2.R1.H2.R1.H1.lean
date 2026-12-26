import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Certified 164-digit exclusion of all half-periods 114 <= k <= 226 (2^256 <= n < 2^512).

This proves OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1.H1,
extending the verified non-integrality range of tan(arctan 1 + ... + arctan n)
across all unsigned 512-bit integers (2^256 <= n < 2^512).

Method:
1. Pure-integer alternating series at scale 10^164 with Machin formula gives a 161-digit pi enclosure.
2. Generic List Int polynomial verification certifies order-40 rational telescoping on the
   phaseDefect tail from M = 500 with error <= 10^-164.
3. Chunked pure-integer arctan sums for k = 2..500 and 8-bit binary-step logarithmic reduction
   (requiring only 28 series terms per logarithm) give a 160-digit enclosure of c.
4. Eight small certified chunks straddle k * pi / 2 - c between log(l + 1/2) + 1/(3*l^2) and
   log(l + 3/2) for all 114 <= k <= 226, ruling out every candidate below 2^512.
-/

namespace OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H1

open Arxiv.«2607.05739» Finset Filter
open scoped Topology

private def S : ℕ := 10 ^ 164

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

private theorem evalAtan_5 : evalAtan 5 61 = (19739555984988075837004976519479029344758510378785210151768894024103396997824378573269782803728804411262811807369136010445647988679423935574756549521630327005221014, 19739555984988075837004976519479029344758510378785210151768894024103396997824378573269782803728804411262811807369136010445647988679423935574756549521630327005221137) := by
  dsimp -iota only [evalAtan, S]; decide +kernel
private theorem evalAtan_239 : evalAtan 239 18 = (418407600207472386453821495928545274104806530763195082701961288718177834142289327378260581362290945497545066644486375605245839478931186505892212883309280084627179, 418407600207472386453821495928545274104806530763195082701961288718177834142289327378260581362290945497545066644486375605245839478931186505892212883309280084627216) := by
  dsimp -iota only [evalAtan, S]; decide +kernel

private theorem pi_bounds :
    (314159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808651328230664709384460955058223172535940812848111745027360 : ℝ) ≤ (S : ℝ) * Real.pi ∧
    (S : ℝ) * Real.pi ≤ (314159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808651328230664709384460955058223172535940812848111745029476 : ℝ) := by
  have h5 := evalAtan_spec 5 61 (by decide)
  have h239 := evalAtan_spec 239 18 (by decide)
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

-- Section 2: Chunked anchor sum sum_{k=2}^{500} arctan(1/k)

private def pairsFor (k : ℕ) : ℕ :=
  if k ≤ 2 then 138
  else if k ≤ 3 then 88
  else if k ≤ 4 then 70
  else if k ≤ 5 then 60
  else if k ≤ 7 then 55
  else if k ≤ 10 then 46
  else if k ≤ 15 then 40
  else if k ≤ 30 then 36
  else if k ≤ 60 then 29
  else if k ≤ 120 then 25
  else if k ≤ 250 then 21
  else 18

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

private theorem anchorChunk_0 : chunkAtan 2 50 = (345790250033617371664801344716314597692496431117067215699554979288402144340152501613951195970514351579913131490450834896807205836909114061091610669324570847153480542, 345790250033617371664801344716314597692496431117067215699554979288402144340152501613951195970514351579913131490450834896807205836909114061091610669324570847153484498) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, S]; decide +kernel
private theorem anchorChunk_1 : chunkAtan 52 50 = (67841867640323247806528552476411274408335633336111499907946642623014633198701167890567109748730417092733609222903455910205015974264723727821581867799558086166718390, 67841867640323247806528552476411274408335633336111499907946642623014633198701167890567109748730417092733609222903455910205015974264723727821581867799558086166721012) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, S]; decide +kernel
private theorem anchorChunk_2 : chunkAtan 102 50 = (40051568190753660332139682910390329278682495332618700274989527221855737535831504510493142516721227377440677797995112613030896230992081863287331446894708828134726126, 40051568190753660332139682910390329278682495332618700274989527221855737535831504510493142516721227377440677797995112613030896230992081863287331446894708828134728428) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, S]; decide +kernel
private theorem anchorChunk_3 : chunkAtan 152 50 = (28519981082838558013231997712140051827167084959108173018827391310586282683109482920990313572906127624191627374719257061004244876004296423100980942436652552571672030, 28519981082838558013231997712140051827167084959108173018827391310586282683109482920990313572906127624191627374719257061004244876004296423100980942436652552571674180) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, S]; decide +kernel
private theorem anchorChunk_4 : chunkAtan 202 50 = (22165177080029121093251596570283473910563449746299115332004374005387796902100003751604569984301995660536331052252987696057309920096247975460259276901863312277330524, 22165177080029121093251596570283473910563449746299115332004374005387796902100003751604569984301995660536331052252987696057309920096247975460259276901863312277332668) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, S]; decide +kernel
private theorem anchorChunk_5 : chunkAtan 252 50 = (18132602478885735725612575161229111853840637857228526203166432986956094685549055972673495785245074455270158690388095014577268375777371486836377604541081688242799401, 18132602478885735725612575161229111853840637857228526203166432986956094685549055972673495785245074455270158690388095014577268375777371486836377604541081688242801251) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, S]; decide +kernel
private theorem anchorChunk_6 : chunkAtan 302 50 = (15343908944603590945427909198416431347195154186808500441931400124685936301727460722463738708599221405012654891561856575008192006402806085977528831513318600548234247, 15343908944603590945427909198416431347195154186808500441931400124685936301727460722463738708599221405012654891561856575008192006402806085977528831513318600548236097) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, S]; decide +kernel
private theorem anchorChunk_7 : chunkAtan 352 50 = (13299742831494689995464811260571536750277244913734592301309491753233246103427984271267476215276306931482764145824017365333444542650853646443636296157564234029064665, 13299742831494689995464811260571536750277244913734592301309491753233246103427984271267476215276306931482764145824017365333444542650853646443636296157564234029066515) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, S]; decide +kernel
private theorem anchorChunk_8 : chunkAtan 402 50 = (11736756908129948369092724418017745948117780224469074373530298130364806551802219846475867485540931209726799377259705842637572304454974210140328325472483156126854438, 11736756908129948369092724418017745948117780224469074373530298130364806551802219846475867485540931209726799377259705842637572304454974210140328325472483156126856288) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, S]; decide +kernel
private theorem anchorChunk_9 : chunkAtan 452 49 = (10303203558618725226939599558162181794002582824767343242374420815177396667257115780584458399875165850671870503841182765217481938044266421934800586295885290436702394, 10303203558618725226939599558162181794002582824767343242374420815177396667257115780584458399875165850671870503841182765217481938044266421934800586295885290436704207) := by
  dsimp -iota only [chunkAtan, evalAtan, pairsFor, S]; decide +kernel

private theorem angleSum_500_bounds :
    (651724875089039480134056878563924306915607729482590386320008573067359485126813722246772239021263745886533326710028563406055978120835500457887569832540898623623839597 : ℝ) ≤ (S : ℝ) * angleSum 500 ∧
    (S : ℝ) * angleSum 500 ≤ (651724875089039480134056878563924306915607729482590386320008573067359485126813722246772239021263745886533326710028563406055978120835500457887569832540898623623862514 : ℝ) := by
  let g (k : ℕ) : ℝ := (S : ℝ) * Real.arctan (1 / (k : ℝ))
  have hIcc : (S : ℝ) * angleSum 500 = g 1 + ∑ i ∈ range 499, g (2 + i) := by
    unfold angleSum
    rw [mul_sum]
    have hins : Icc 1 500 = insert 1 (Icc 2 500) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hins, sum_insert (by simp)]
    have h2 : ∑ x ∈ Icc 2 500, g x = ∑ i ∈ range 499, g (2 + i) := by
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, show 500 + 1 - 2 = 499 by decide]
    exact congrArg (g 1 + ·) h2
  have hsplit : ∑ i ∈ range 499, g (2 + i) =
      (∑ i ∈ range 50, g (2 + i)) +
      (∑ i ∈ range 50, g (52 + i)) +
      (∑ i ∈ range 50, g (102 + i)) +
      (∑ i ∈ range 50, g (152 + i)) +
      (∑ i ∈ range 50, g (202 + i)) +
      (∑ i ∈ range 50, g (252 + i)) +
      (∑ i ∈ range 50, g (302 + i)) +
      (∑ i ∈ range 50, g (352 + i)) +
      (∑ i ∈ range 50, g (402 + i)) +
      (∑ i ∈ range 49, g (452 + i)) := by
    have s0 := sum_range_add (fun i => g (2 + i)) 50 449
    have s1 := sum_range_add (fun i => g (52 + i)) 50 399
    have s2 := sum_range_add (fun i => g (102 + i)) 50 349
    have s3 := sum_range_add (fun i => g (152 + i)) 50 299
    have s4 := sum_range_add (fun i => g (202 + i)) 50 249
    have s5 := sum_range_add (fun i => g (252 + i)) 50 199
    have s6 := sum_range_add (fun i => g (302 + i)) 50 149
    have s7 := sum_range_add (fun i => g (352 + i)) 50 99
    have s8 := sum_range_add (fun i => g (402 + i)) 50 49
    simp only [show ∀ a b i : ℕ, a + (b + i) = (a + b) + i by intros; omega] at s0 s1 s2 s3 s4 s5 s6 s7 s8
    linarith
  have c0 := chunkAtan_spec 2 50 (by decide); rw [anchorChunk_0] at c0
  have c1 := chunkAtan_spec 52 50 (by decide); rw [anchorChunk_1] at c1
  have c2 := chunkAtan_spec 102 50 (by decide); rw [anchorChunk_2] at c2
  have c3 := chunkAtan_spec 152 50 (by decide); rw [anchorChunk_3] at c3
  have c4 := chunkAtan_spec 202 50 (by decide); rw [anchorChunk_4] at c4
  have c5 := chunkAtan_spec 252 50 (by decide); rw [anchorChunk_5] at c5
  have c6 := chunkAtan_spec 302 50 (by decide); rw [anchorChunk_6] at c6
  have c7 := chunkAtan_spec 352 50 (by decide); rw [anchorChunk_7] at c7
  have c8 := chunkAtan_spec 402 50 (by decide); rw [anchorChunk_8] at c8
  have c9 := chunkAtan_spec 452 49 (by decide); rw [anchorChunk_9] at c9
  have hg1 : g 1 = (S : ℝ) * Real.pi / 4 := by
    dsimp only [g]; norm_num [Real.arctan_one]; ring
  obtain ⟨hplo, hphi⟩ := pi_bounds
  rw [hIcc, hg1, hsplit]
  dsimp only [g]
  norm_num at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 ⊢
  constructor <;> linarith only [hplo, hphi, c0.1, c0.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c5.1, c5.2, c6.1, c6.2, c7.1, c7.2, c8.1, c8.2, c9.1, c9.2]

-- Section 3: Generic List Int polynomial order-40 telescoping on the phaseDefect tail

private def polyEval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: rest, u => (a : ℝ) + u * polyEval rest u

private def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

private def polyNeg (p : List ℤ) : List ℤ := p.map (fun x => -x)

private def polySub (p q : List ℤ) : List ℤ := polyAdd p (polyNeg q)

private def polyScale (c : ℤ) (p : List ℤ) : List ℤ := p.map (fun x => c * x)

private def polyShift (k : ℕ) (p : List ℤ) : List ℤ := List.replicate k 0 ++ p

private def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

private def polyPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => polyMul p (polyPow p n)

private lemma polyEval_add (p q : List ℤ) (u : ℝ) :
    polyEval (polyAdd p q) u = polyEval p u + polyEval q u := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyEval]
    | cons b q =>
      simp only [polyAdd, polyEval, Int.cast_add, ih q]
      ring

private lemma polyEval_neg (p : List ℤ) (u : ℝ) :
    polyEval (polyNeg p) u = -polyEval p u := by
  induction p with
  | nil => simp [polyNeg, polyEval]
  | cons a p ih =>
    change polyEval ((-a) :: polyNeg p) u = -polyEval (a :: p) u
    simp only [polyEval, Int.cast_neg, ih]
    ring

private lemma polyEval_sub (p q : List ℤ) (u : ℝ) :
    polyEval (polySub p q) u = polyEval p u - polyEval q u := by
  unfold polySub
  rw [polyEval_add, polyEval_neg, sub_eq_add_neg]

private lemma polyEval_scale (c : ℤ) (p : List ℤ) (u : ℝ) :
    polyEval (polyScale c p) u = (c : ℝ) * polyEval p u := by
  induction p with
  | nil => simp [polyScale, polyEval]
  | cons a p ih =>
    change polyEval ((c * a) :: polyScale c p) u = (c : ℝ) * polyEval (a :: p) u
    simp only [polyEval, Int.cast_mul, ih]
    ring

private lemma polyEval_shift (k : ℕ) (p : List ℤ) (u : ℝ) :
    polyEval (polyShift k p) u = u ^ k * polyEval p u := by
  induction k with
  | zero => simp [polyShift, polyEval]
  | succ k ih =>
    unfold polyShift at ih ⊢
    rw [List.replicate_succ, List.cons_append, polyEval, Int.cast_zero, zero_add, ih, pow_succ']
    ring

private lemma polyEval_mul (p q : List ℤ) (u : ℝ) :
    polyEval (polyMul p q) u = polyEval p u * polyEval q u := by
  induction p with
  | nil => simp [polyMul, polyEval]
  | cons a p ih =>
    simp only [polyMul, polyEval_add, polyEval_scale, polyEval, Int.cast_zero, zero_add, ih]
    ring

private lemma polyEval_pow (p : List ℤ) (n : ℕ) (u : ℝ) :
    polyEval (polyPow p n) u = (polyEval p u) ^ n := by
  induction n with
  | zero => simp [polyPow, polyEval]
  | succ n ih =>
    rw [polyPow, polyEval_mul, ih, pow_succ']

private lemma polyEval_eq_zero_of_all_zero (p : List ℤ) (h : p.all (· == 0) = true) (u : ℝ) :
    polyEval p u = 0 := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [polyEval, h.1, ih h.2]

private lemma polyEval_eq_of_sub_zero (p q : List ℤ)
    (h : (polySub p q).all (· == 0) = true) (u : ℝ) :
    polyEval p u = polyEval q u := by
  have hz := polyEval_eq_zero_of_all_zero (polySub p q) h u
  rw [polyEval_sub] at hz
  linarith

private lemma polyEval_nonneg_mono (p : List ℤ) (hp : p.all (fun c => decide (0 ≤ c)) = true)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    0 ≤ polyEval p u ∧ polyEval p u ≤ polyEval p v := by
  induction p with
  | nil => simp [polyEval]
  | cons a rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨h1, h2⟩ := ih hp.2
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hp.1
    have hv : 0 ≤ v := hu.trans huv
    simp only [polyEval]
    constructor
    · positivity
    · have hmul : u * polyEval rest u ≤ v * polyEval rest v :=
        mul_le_mul huv h2 h1 hv
      linarith

private def evalScaled (p : List ℤ) (B : ℕ) : ℤ :=
  match p with
  | [] => 0
  | a :: rest => a * (B : ℤ) ^ rest.length + evalScaled rest B

private lemma evalScaled_spec (p : List ℤ) (B : ℕ) (hB : 0 < B) :
    (evalScaled p B : ℝ) = (B : ℝ) ^ (p.length - 1) * polyEval p (1 / (B : ℝ)) := by
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  induction p with
  | nil => simp [evalScaled, polyEval]
  | cons a rest ih =>
    cases rest with
    | nil => simp [evalScaled, polyEval]
    | cons b rest' =>
      change ((a * (B : ℤ) ^ (b :: rest').length + evalScaled (b :: rest') B : ℤ) : ℝ) =
        (B : ℝ) ^ ((a :: b :: rest').length - 1) * ((a : ℝ) + (1 / (B : ℝ)) * polyEval (b :: rest') (1 / (B : ℝ)))
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ih]
      simp only [List.length_cons, Nat.add_sub_cancel]
      have hpow : (B : ℝ) ^ (rest'.length + 1) * (1 / (B : ℝ)) = (B : ℝ) ^ rest'.length := by
        rw [pow_succ]; field_simp [hBR.ne']
      rw [mul_add, ← mul_assoc, hpow]
      ring

private def diffPowPair : ℕ → List ℤ × List ℤ
  | 0 => ([1], [12, 1])
  | m + 1 =>
    let pr := diffPowPair m
    (pr.2, polySub (polyMul [8, 2] pr.2) (polyMul [16, -8, 1] pr.1))

private lemma diffPowPair_spec (m : ℕ) (y : ℝ) :
    2 * y * polyEval (diffPowPair m).1 (y ^ 2) = (2 + y) ^ (2 * m + 1) - (2 - y) ^ (2 * m + 1) ∧
    2 * y * polyEval (diffPowPair m).2 (y ^ 2) = (2 + y) ^ (2 * m + 3) - (2 - y) ^ (2 * m + 3) := by
  induction m with
  | zero =>
    simp [diffPowPair, polyEval]; constructor <;> ring
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    dsimp only [diffPowPair]
    rw [polyEval_sub, polyEval_mul, polyEval_mul]
    have hp1 : polyEval [8, 2] (y ^ 2) = 2 * (4 + y ^ 2) := by simp [polyEval]; ring
    have hp2 : polyEval [16, -8, 1] (y ^ 2) = (4 - y ^ 2) ^ 2 := by simp [polyEval]; ring
    rw [hp1, hp2]
    have hlin : 2 * y * (2 * (4 + y ^ 2) * polyEval (diffPowPair m).2 (y ^ 2) -
        (4 - y ^ 2) ^ 2 * polyEval (diffPowPair m).1 (y ^ 2)) =
        2 * (4 + y ^ 2) * (2 * y * polyEval (diffPowPair m).2 (y ^ 2)) -
        (4 - y ^ 2) ^ 2 * (2 * y * polyEval (diffPowPair m).1 (y ^ 2)) := by ring
    rw [hlin, h1, h2]
    have h4p : 2 * (4 + y ^ 2) = (2 + y) ^ 2 + (2 - y) ^ 2 := by ring
    have h4m : (4 - y ^ 2) ^ 2 = (2 + y) ^ 2 * (2 - y) ^ 2 := by ring
    rw [h4p, h4m, show 2 * (m + 1) + 3 = (2 * m + 3) + 2 by omega,
      show 2 * m + 3 = (2 * m + 1) + 2 by omega]
    ring

private def teleD : ℕ := 607822984265079312508894486334010694244329838346240

private def teleNums : List ℤ := [
  126629788388558190106019684652918894634235382988800, -60149149484565140300359350210136474951261806919680,
  56908029900810377101217179710091527052885544140800, -83661399255669825077857276032410217626837282979840,
  177668428239770386757416112948750906498531249356800, -527608218898166142410066847644762373428756411842560,
  2134597294684083280624714799291730173127056739532800, -11443537029577227118914512810639910262915393828945920,
  79029484426537493006822730305570194542701113560268800, -685081319297535265406576711909300392367542675791937536,
  7289680229562519226722527950012491781961480252738764800, -93437071493947995013672733541259768001659668798929633280,
  1420089859557109553974448303657565823791254250938223820800, -25251924879859889770115271805473007071820708830140159754240,
  519387035153382823380825460746396110163371317091659205836800, -12235293665543562071781159617477040362059548822370127928360960,
  327279346498149972942267862863342272502494968160921376836812800, -9865198519004764901128069883161090660579392581818369229476331520,
  332851346712925196363314240805244562134073909914371085449350348800, -12495072652923256448409812512286682916265923454689119636833873952768,
  519066375960184284070393730102589183152538723935468207428059581644800, -23745477451037068687368227309816752886595920693228991443864990389370880,
  1190930341351895181644993936046944894873465372343238405772697288887500800, -65220228019624376377657179582895996159270207141455038959609209556712816640,
  3885616131821216985043435402707060071449848385000126793636470304021466316800, -250980706355673144520519280240268578315774677855013488149683667467448468111360,
  17521037282910732890755778100470551648675702281564640215790239391376823078092800, -1318124785338453240718298239072097619008631655794240000471684125779998601767813120,
  106576062824158287927633950605970310092454782477143324814860315830427849818164428800, -9238042178874356704262712103261217403922013357167155688251653258381322454828698304512,
  856448571812772781792077971917349909914106374268735071744668478684796376877389368524800, -84737138023775656721862903586626079538300428645420892936457562668468695553871231677972480,
  8929093807954420002082489557203845841425719131134625475368162874511925074219436243455180800, -1000152873767066710999686009340875011885709054673179217374015937932205595659558454753717207040,
  118867917421216949937235542248675532825980615890222905950667797157403447461617126010027630796800, -14964468827095074573511847058035925728466469061395964628603903490748757303007594381796322151733760,
  1992310050100142602064531260107365353912216642001881052798589807264310825991873281358569115263372800, -280085207286407003894546341385015159668938793471663958619441088556043314428157027297359606258344630720,
  41517840189702601418630799523247101566740439494839030351508708824495193660285261854245019876449065008800, -6480323852208044006728545178811498635718043465342883897932791175752164925163082435686800525909259148381009
]

private def teleQ : List ℤ := [
  42321711429126749214642997837924777201547922184166818138611378716771850891278323361235133378528295778666479953082997882558607453669173993649289236850047922995200, 4121782881207608576524079675826080642948824505890600750761506879101326928925115903800035633945021302560669634355514069949876894484477223636972488174763612150169600,
  154664857852588746167291445490206476258955800613403300577531029277632961291282176881513743335574124918722901970012956807491118304207031486703141940424850985608806400, 3084370097585430928876833622586647632241869865357173113627763455659754268286809459367154459996692523362052418159379397910611589895455273164266071482251404346990264320,
  37701552574081268239745356713656578315175449683071087880112424655689083920953438294425055480390471442802491852515123875551670542373231306201637241103237501103521136640, 306959318628370267284655697764052956223074080458972121062378453375013520147717582835255236850745114171590470267706225835597279620086743415092485052830183683437247856640,
  1758785160540194839513554304238854274742097339696585528002787931146824436056356007901167981428875121967150536601318811113483524054459079735158286217598618304009354608640, 7374280230721090272677386447196698024228053807505288751215947824271946670593126894922195785424327266431150930524656784052794535856716390783163010813602737920317996400640,
  23291641829179485248587288501797503541627916835402755267311805319176363251450895437122936412370215218148530411315984891393821422730677553941969800787253831467252779581440, 56660881272073630623165261083494042098146907942100028350933973081284592399630688790802477548720421084364468835549419980954021319005780408593715298043996210685414725386240,
  108010521056281640662476587562312434929112547213063416571107092528773652063831862429251465487789296368879701559235300501816325687522317980699285868128657180755069490954240, 163549996971442074747712703577963828549550827120486180097436105483883866085558141249802412106730649622113691568277725746588252936990189652108492323858692153797729572618240,
  198842345488621614259622021721261179256181098539207523520595480417594631964999606136050805108979400118689187126571965953077490637194744027856088691276913102541307710013440, 195767297411845851707646597613150778431648276641831434598829661418845879307471936630560398638964291914078611829303115363739836135592552324158402290056525270211273896755200,
  157129202584157360706536449498193234197675618742589712149643189287305371946391858961031984694849651709394254471716921644399301741870425924970164089673525795140985117736960, 103352919320896010094513081045776148333089463712357977265108533322208444295033906436056701513200909417349544154570165175412752715315678937384695273006291320874365154754560,
  55931193682911358633252109569607538059014753843870213031833049984916243218556214782973632764063136455599337832839224728198897340262028348273077806075438099329908169768960, 24974385725880228900281199209908519271816324733915509451876398697991009399299548568049408868656861557354673887240139096609695962272001374930791616682432523098213276712960,
  9218697448232678117807473534046439937500805800541675638064278957365114865531680678448866616599211863505386260798585476965003638780591577059736114828782472886581628764160, 2815915634276758248392276737617109852306499613974633218217483374856143384965613408183251420261016909234939774675024871489277226271804037675761035968270574208884785807360,
  711908912318192464062482156147751379568489561148818516729643138103812257261748370816929778553051093799387908411044558368221373895237766594147296465559972323198878351360, 148870996746939944921653728597303179175849323344296368906039359775298518116231049346209323045120159562920878335566770362059819297836732395006417031749019449397985935360,
  25712636716298143266518710264364402829445150257981555281042116074553498489915544761294325460511837243391553188209629924767082727113749085341162720349843600813965967360, 3659597920773683419396731450761488212266257952768384503593827634897996373430132347405197277696220913992019648022004171336652091842085116794787745785413117589753692160,
  427831482039590194420556629919493865535638818188339172286273911721796394296923843906055485310975738366570255226647715627652740046176023001684568601470437333883944960, 40910053048324365168715385264767825898575930115119738247192114338460315482244411416269162596803545171703548170855240391826399219046880420739876717715675013300879360,
  3182564494422856906662645444286691786930497775746060033266637488522927666931819009676925250522858876565969983246688885797298427061746809629358642437719679209308160, 200085536254562023476834544221031781457218397749159558037196344161873190309982947245768768953387545635732520345558325161866679185660482218325245024319265581301760,
  10082584394960895172930032548034692605103919322900300394018435458097261724225173542841003004474924840850249629401525235946220923516547102610611994076099746201600, 403138767766618316231975108994274612369402165342781422532248803386663187003650644738506874998118575235565063262777976088054279014594418078411630554386781962240,
  12631604703419194775555135331646010084685377772861740382080594558617235956356877255487811278043375726251468128110752665117433021969796406107378597853648650240, 305413169342117038014166614651164029959090842559018883139356629237362872070580813758232836503952383389589000087772905823205851210296273015493415848367882240,
  5589278400067684324007501793445238937284392468069933670201024024935619271881654734053711096027982248693560397244291931963635545127031339025196665526026240, 75541828157585239616556607299597400664899162211170637732504435126055541886078286479880032330736322250702511664283711457568380102299164458650483231293440,
  730273437638832368619874010443890396525515467128312796629797206353769855252143911652294660538615781446085727578681993895198213957234686165579873648640, 4837116101403808098327913425848791410223039076820066416095043460624836631052614775970877668669168549387088105012678243179753396701021485929217392640,
  20668824465737562792558080334122341940222656981437732252192418875296688857279498214659672692164550435513538211699281307592570189104183807458672640, 52068712949826666489915991351478341859545632998632771168289728539303070916964211677914925811007583034326680496616419081230878340400726398730240,
  66673560461841758700765761395826611236632397410867085735372292431817414547339902812369182192029320706814742124404847560974388377165097861120, 32444483357335665192673815066409012551711695947863590405316946892898546346589079389139023959919519472125210813808288305818151960969216000,
  2503045310990474474013322989352801807339164422649043333983789492972649045871129877616862849253598207891187414802473035562748792012800
]

private def teleAccPoly (nums : List ℤ) (K : ℕ) : ℕ → List ℤ
  | 0 => []
  | j + 1 =>
    let m := j + 1
    let a := nums.getD j 0
    let fac : ℤ := a * (8 * (m : ℤ) * (4 : ℤ) ^ m)
    let term := polyScale fac (polyShift m (polyMul (diffPowPair m).1 (polyPow [4, -1] (2 * (K - m)))))
    polyAdd (teleAccPoly nums K j) term

private def remPoly (nums : List ℤ) (D : ℕ) : List ℤ :=
  let K := nums.length
  let lhs := polyScale (5 * (D : ℤ)) (polyShift 1 (polyPow [4, -1] (2 * K)))
  polySub lhs (polyMul [1, 1] (teleAccPoly nums K K))

private theorem teleNums_len : teleNums.length = 40 := by decide
private theorem teleQ_len : teleQ.length = 41 := by decide
private theorem teleQ_nonneg : teleQ.all (fun c => decide (0 ≤ c)) = true := by
  dsimp only [teleQ]; decide +kernel
private theorem remPoly_eq_shift_Q :
    (polySub (remPoly teleNums teleD) (polyShift 41 teleQ)).all (· == 0) = true := by
  dsimp -iota only [remPoly, teleAccPoly, diffPowPair, polySub, polyAdd, polyNeg, polyScale,
    polyShift, polyMul, polyPow, teleNums, teleD, teleQ]
  decide +kernel
private theorem evalScaled_Q : evalScaled teleQ 10000 = 427354394539693601553052396598002164411489439776126302351100437405664526363590394730750381887024923413088445636641953489927779224842152458737225395448424979948159494690365086637304582822120621357075242217724936123339567521130384721794519422211781777328921460286522810624134704908228016588106516591275496195198552952012800 := by
  dsimp -iota only [evalScaled, teleQ]; decide +kernel
private theorem C_v_ok :
    (427354394539693601553052396598002164411489439776126302351100437405664526363590394730750381887024923413088445636641953489927779224842152458737225395448424979948159494690365086637304582822120621357075242217724936123339567521130384721794519422211781777328921460286522810624134704908228016588106516591275496195198552952012800 : ℕ) * 10000 ^ 41 ≤ (12051225570036302959135108102000707231052418761649099070196434 : ℕ) * teleD * 39999 ^ 81 := by
  dsimp only [teleD]; decide +kernel

private noncomputable def teleG (y : ℝ) : ℝ :=
  ∑ i ∈ range 40, ((teleNums.getD i 0 : ℤ) : ℝ) / (teleD : ℝ) *
    ((2 * y / (2 - y)) ^ (2 * (i + 1)) - (2 * y / (2 + y)) ^ (2 * (i + 1)))

private noncomputable def teleT (t : ℝ) : ℝ :=
  ∑ i ∈ range 40, ((teleNums.getD i 0 : ℤ) : ℝ) / (teleD : ℝ) / (t + 1 / 2) ^ (2 * (i + 1))

private lemma teleTerm_hasDerivAt (m : ℕ) (hm : 1 ≤ m) {y : ℝ} (h2m : 2 - y ≠ 0) (h2p : 2 + y ≠ 0) :
    HasDerivAt (fun z : ℝ => (2 * z / (2 - z)) ^ (2 * m) - (2 * z / (2 + z)) ^ (2 * m))
      (((8 * (m : ℤ) * (4 : ℤ) ^ m : ℤ) : ℝ) * (y ^ 2) ^ m * polyEval (diffPowPair m).1 (y ^ 2) /
        (4 - y ^ 2) ^ (2 * m + 1)) y := by
  have hqm : HasDerivAt (fun z : ℝ => 2 * z / (2 - z)) (4 / (2 - y) ^ 2) y := by
    have h := ((hasDerivAt_id y).const_mul (2 : ℝ)).div ((hasDerivAt_id y).const_sub (2 : ℝ)) h2m
    exact h.congr_deriv (by simp only [id_eq]; field_simp [h2m]; ring)
  have hqp : HasDerivAt (fun z : ℝ => 2 * z / (2 + z)) (4 / (2 + y) ^ 2) y := by
    have h := ((hasDerivAt_id y).const_mul (2 : ℝ)).div ((hasDerivAt_id y).const_add (2 : ℝ)) h2p
    exact h.congr_deriv (by simp only [id_eq]; field_simp [h2p]; ring)
  have hsub := (hqm.pow (2 * m)).sub (hqp.pow (2 * m))
  refine hsub.congr_deriv ?_
  have hdp := (diffPowPair_spec m y).1
  have h4eq : 4 - y ^ 2 = (2 - y) * (2 + y) := by ring
  have h4ne : 4 - y ^ 2 ≠ 0 := by rw [h4eq]; exact mul_ne_zero h2m h2p
  have h2m1 : 2 * m - 1 + 1 = 2 * m := by omega
  have hpow_y : (2 * y) ^ (2 * m - 1) * (2 * y) = (4 : ℝ) ^ m * (y ^ 2) ^ m := by
    rw [← pow_succ, h2m1, mul_pow]
    have h1 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
    have h2 : y ^ (2 * m) = (y ^ 2) ^ m := by rw [pow_mul]
    rw [h1, h2]
  have hsub_frac : 1 / (2 - y) ^ (2 * m + 1) - 1 / (2 + y) ^ (2 * m + 1) =
      ((2 + y) ^ (2 * m + 1) - (2 - y) ^ (2 * m + 1)) / (4 - y ^ 2) ^ (2 * m + 1) := by
    rw [h4eq, mul_pow]
    field_simp [h2m, h2p]
  have hLHS :
      (2 * m : ℕ) * (2 * y / (2 - y)) ^ (2 * m - 1) * (4 / (2 - y) ^ 2) -
      (2 * m : ℕ) * (2 * y / (2 + y)) ^ (2 * m - 1) * (4 / (2 + y) ^ 2) =
      (2 * (m : ℝ)) * (2 * y) ^ (2 * m - 1) * 4 *
        (1 / (2 - y) ^ (2 * m + 1) - 1 / (2 + y) ^ (2 * m + 1)) := by
    rw [div_pow, div_pow]
    have hp1 : (2 - y) ^ (2 * m - 1) * (2 - y) ^ 2 = (2 - y) ^ (2 * m + 1) := by
      rw [← pow_add, show 2 * m - 1 + 2 = 2 * m + 1 by omega]
    have hp2 : (2 + y) ^ (2 * m - 1) * (2 + y) ^ 2 = (2 + y) ^ (2 * m + 1) := by
      rw [← pow_add, show 2 * m - 1 + 2 = 2 * m + 1 by omega]
    push_cast
    field_simp [h2m, h2p]
    rw [← hp1, ← hp2]
    ring
  rw [hLHS, hsub_frac, ← hdp]
  push_cast
  have hmove : (2 * (m : ℝ)) * (2 * y) ^ (2 * m - 1) * 4 *
      (2 * y * polyEval (diffPowPair m).1 (y ^ 2) / (4 - y ^ 2) ^ (2 * m + 1)) =
      8 * (m : ℝ) * ((2 * y) ^ (2 * m - 1) * (2 * y)) * polyEval (diffPowPair m).1 (y ^ 2) /
        (4 - y ^ 2) ^ (2 * m + 1) := by ring
  rw [hmove, hpow_y]
  ring

private lemma teleAccPoly_eval (j : ℕ) (hj : j ≤ 40) (u : ℝ) :
    polyEval (teleAccPoly teleNums 40 j) u =
      ∑ i ∈ range j, ((teleNums.getD i 0 : ℤ) : ℝ) * (((8 * ((i + 1 : ℕ) : ℤ) * (4 : ℤ) ^ (i + 1) : ℤ) : ℝ) *
        u ^ (i + 1) * polyEval (diffPowPair (i + 1)).1 u * (4 - u) ^ (2 * (40 - (i + 1)))) := by
  induction j with
  | zero => simp [teleAccPoly, polyEval]
  | succ j ih =>
    rw [teleAccPoly, polyEval_add, ih (by omega), sum_range_succ, polyEval_scale, polyEval_shift,
      polyEval_mul, polyEval_pow]
    have h4u : polyEval [4, -1] u = 4 - u := by simp [polyEval]; ring
    rw [h4u]
    push_cast
    ring

private lemma nonneg_on_small {f g : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 100), HasDerivAt f (g x) x)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 100), 0 ≤ g x)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 100) : 0 ≤ f x := by
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) (1 / 100))
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hpos y (interior_subset hy))
  simpa only [hz] using mono (show (0 : ℝ) ∈ Set.Icc 0 (1 / 100) by norm_num) ⟨hx, hx1⟩ hx

private lemma teleD_pos : (0 : ℝ) < (teleD : ℝ) := by
  exact_mod_cast (by unfold teleD; decide : 0 < teleD)

private lemma tele40_hasDerivAt {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) (1 / 100)) :
    HasDerivAt
      (fun z : ℝ => (Real.log (1 + z / 2) - Real.log (1 - z / 2) - Real.arctan z) - teleG z)
      (y ^ 82 * polyEval teleQ (y ^ 2) / ((teleD : ℝ) * (4 - y ^ 2) ^ 81 * (1 + y ^ 2))) y := by
  obtain ⟨h0, h1⟩ := hy
  have h1' : y ≤ 1 := by linarith
  have h2m : 2 - y ≠ 0 := by linarith
  have h2p : 2 + y ≠ 0 := by linarith
  have h4u : 4 - y ^ 2 ≠ 0 := by nlinarith
  have h1u : 1 + y ^ 2 ≠ 0 := by positivity
  have hDpos : (0 : ℝ) < (teleD : ℝ) := teleD_pos
  have htele_d : HasDerivAt teleG
      (∑ i ∈ range 40, ((teleNums.getD i 0 : ℤ) : ℝ) / (teleD : ℝ) *
        (((8 * ((i + 1 : ℕ) : ℤ) * (4 : ℤ) ^ (i + 1) : ℤ) : ℝ) * (y ^ 2) ^ (i + 1) *
          polyEval (diffPowPair (i + 1)).1 (y ^ 2) / (4 - y ^ 2) ^ (2 * (i + 1) + 1))) y := by
    unfold teleG
    exact HasDerivAt.fun_sum fun i _ => (teleTerm_hasDerivAt (i + 1) (by omega) h2m h2p).const_mul _
  have hdg := (ArctanR2H2Phase.phaseDefect_hasDerivAt h0 h1').sub htele_d
  refine hdg.congr_deriv ?_
  set u : ℝ := y ^ 2
  have hden_ne : (teleD : ℝ) * (4 - u) ^ 81 * (1 + u) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hDpos.ne' (pow_ne_zero 81 h4u)) h1u
  rw [eq_div_iff hden_ne]
  have hrem := polyEval_eq_of_sub_zero _ _ remPoly_eq_shift_Q u
  rw [polyEval_shift] at hrem
  have hy_pow : y ^ 82 = u ^ 41 := by dsimp only [u]; rw [← pow_mul]
  rw [hy_pow, ← hrem]
  unfold remPoly
  rw [teleNums_len, polyEval_sub, polyEval_scale, polyEval_shift, polyEval_pow, polyEval_mul,
    teleAccPoly_eval 40 le_rfl u]
  have h4u_p : polyEval [4, -1] u = 4 - u := by simp [polyEval]; ring
  have h1u_p : polyEval [1, 1] u = 1 + u := by simp [polyEval]
  rw [h4u_p, h1u_p]
  have hleft1 : 5 * u / ((4 - u) * (1 + u)) * ((teleD : ℝ) * (4 - u) ^ 81 * (1 + u)) =
      5 * (teleD : ℝ) * (u * (4 - u) ^ 80) := by
    rw [pow_succ']
    generalize (4 - u) ^ 80 = P
    field_simp [h4u, h1u]
  have hleft2 : (∑ i ∈ range 40, ((teleNums.getD i 0 : ℤ) : ℝ) / (teleD : ℝ) *
        (((8 * ((i + 1 : ℕ) : ℤ) * (4 : ℤ) ^ (i + 1) : ℤ) : ℝ) * u ^ (i + 1) *
          polyEval (diffPowPair (i + 1)).1 u / (4 - u) ^ (2 * (i + 1) + 1))) *
      ((teleD : ℝ) * (4 - u) ^ 81 * (1 + u)) =
      (1 + u) * ∑ i ∈ range 40, ((teleNums.getD i 0 : ℤ) : ℝ) *
        (((8 * ((i + 1 : ℕ) : ℤ) * (4 : ℤ) ^ (i + 1) : ℤ) : ℝ) * u ^ (i + 1) *
          polyEval (diffPowPair (i + 1)).1 u * (4 - u) ^ (2 * (40 - (i + 1)))) := by
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i < 40 := mem_range.mp hi
    have hpow : (4 - u) ^ 81 = (4 - u) ^ (2 * (i + 1) + 1) * (4 - u) ^ (2 * (40 - (i + 1))) := by
      rw [← pow_add]; congr 1; omega
    have hA : (4 - u) ^ (2 * (i + 1) + 1) ≠ 0 := pow_ne_zero _ h4u
    rw [hpow]
    generalize (4 - u) ^ (2 * (i + 1) + 1) = A at hA ⊢
    generalize (4 - u) ^ (2 * (40 - (i + 1))) = B
    field_simp [hDpos.ne', hA]
  rw [sub_mul, hleft1, hleft2]
  congr 1
  rw [show (2 * 40 : ℕ) = 80 by rfl, pow_one]
  push_cast
  rfl

private lemma tele40_deriv_bound {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) (1 / 100)) :
    0 ≤ y ^ 82 * polyEval teleQ (y ^ 2) / ((teleD : ℝ) * (4 - y ^ 2) ^ 81 * (1 + y ^ 2)) ∧
    y ^ 82 * polyEval teleQ (y ^ 2) / ((teleD : ℝ) * (4 - y ^ 2) ^ 81 * (1 + y ^ 2)) ≤
      (12051225570036302959135108102000707231052418761649099070196434 : ℝ) * y ^ 82 := by
  obtain ⟨h0, h1⟩ := hy
  have hDpos : (0 : ℝ) < (teleD : ℝ) := teleD_pos
  have hu0 : 0 ≤ y ^ 2 := sq_nonneg y
  have hu1 : y ^ 2 ≤ 1 / 10000 := by nlinarith
  have h4lo : (39999 / 10000 : ℝ) ≤ 4 - y ^ 2 := by linarith
  have hden_lo : (teleD : ℝ) * (39999 / 10000 : ℝ) ^ 81 ≤
      (teleD : ℝ) * (4 - y ^ 2) ^ 81 * (1 + y ^ 2) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 39999 / 10000) h4lo 81
    have h1le : (1 : ℝ) ≤ 1 + y ^ 2 := by nlinarith
    have hm1 := mul_le_mul_of_nonneg_left hp hDpos.le
    have hnn := mul_nonneg hDpos.le (pow_nonneg (show 0 ≤ 4 - y ^ 2 by linarith) 81)
    have hm2 : (teleD : ℝ) * (4 - y ^ 2) ^ 81 * 1 ≤ (teleD : ℝ) * (4 - y ^ 2) ^ 81 * (1 + y ^ 2) :=
      mul_le_mul_of_nonneg_left h1le hnn
    linarith
  have hden_pos : (0 : ℝ) < (teleD : ℝ) * (4 - y ^ 2) ^ 81 * (1 + y ^ 2) := by
    have : (0 : ℝ) < (teleD : ℝ) * (39999 / 10000 : ℝ) ^ 81 := by positivity
    linarith
  obtain ⟨hQ0, hQle⟩ := polyEval_nonneg_mono teleQ teleQ_nonneg hu0 hu1
  have hQval : polyEval teleQ (1 / 10000) = (427354394539693601553052396598002164411489439776126302351100437405664526363590394730750381887024923413088445636641953489927779224842152458737225395448424979948159494690365086637304582822120621357075242217724936123339567521130384721794519422211781777328921460286522810624134704908228016588106516591275496195198552952012800 : ℝ) / (10000 : ℝ) ^ 40 := by
    have hs := evalScaled_spec teleQ 10000 (by decide)
    rw [evalScaled_Q, teleQ_len] at hs
    have hne : (10000 : ℝ) ^ 40 ≠ 0 := by positivity
    exact (eq_div_iff hne).mpr (by rw [mul_comm]; exact hs.symm)
  have hQhi : polyEval teleQ (y ^ 2) ≤ (12051225570036302959135108102000707231052418761649099070196434 : ℝ) * ((teleD : ℝ) * (39999 / 10000 : ℝ) ^ 81) := by
    rw [hQval] at hQle
    refine hQle.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have hnat : ((427354394539693601553052396598002164411489439776126302351100437405664526363590394730750381887024923413088445636641953489927779224842152458737225395448424979948159494690365086637304582822120621357075242217724936123339567521130384721794519422211781777328921460286522810624134704908228016588106516591275496195198552952012800 : ℝ) * (10000 : ℝ) ^ 41) ≤
        (12051225570036302959135108102000707231052418761649099070196434 : ℝ) * (teleD : ℝ) * (39999 : ℝ) ^ 81 := by
      exact_mod_cast C_v_ok
    have hdiv : (39999 / 10000 : ℝ) ^ 81 = (39999 : ℝ) ^ 81 / (10000 : ℝ) ^ 81 := by rw [div_pow]
    have hpow : (10000 : ℝ) ^ 81 = (10000 : ℝ) ^ 40 * (10000 : ℝ) ^ 41 := by rw [← pow_add]
    have hcancel (c a b x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
        c * (a * (b / (x * y))) * x = c * a * b / y := by
      field_simp [hx, hy]
    rw [hdiv, hpow, hcancel _ _ _ _ _ (by positivity) (by positivity)]
    rw [le_div_iff₀ (by positivity)]
    exact hnat
  constructor
  · exact div_nonneg (mul_nonneg (pow_nonneg h0 82) hQ0) hden_pos.le
  · rw [div_le_iff₀ hden_pos]
    have hcoeff : polyEval teleQ (y ^ 2) ≤ (12051225570036302959135108102000707231052418761649099070196434 : ℝ) * ((teleD : ℝ) * (4 - y ^ 2) ^ 81 * (1 + y ^ 2)) :=
      hQhi.trans (mul_le_mul_of_nonneg_left hden_lo (by positivity))
    exact (mul_le_mul_of_nonneg_left hcoeff (pow_nonneg h0 82)).trans_eq (by rw [← mul_assoc, mul_comm (y ^ 82)])

private lemma tele40_local_bound {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 100) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    0 ≤ d x - teleG x ∧ d x - teleG x ≤ (145195488795618107941386844602418159410270105562037338195138 : ℝ) * x ^ 83 := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let v : ℝ → ℝ := fun y =>
    y ^ 82 * polyEval teleQ (y ^ 2) / ((teleD : ℝ) * (4 - y ^ 2) ^ 81 * (1 + y ^ 2))
  have hz : d 0 - teleG 0 = 0 := by
    simp only [d, teleG, zero_div, add_zero, sub_zero, Real.log_one, Real.arctan_zero, mul_zero]
    rw [Finset.sum_eq_zero]
    · norm_num
    · intro i _; simp [zero_pow (show 2 * (i + 1) ≠ 0 by omega)]
  constructor
  · exact nonneg_on_small hz (fun y hy => tele40_hasDerivAt hy) (fun y hy => (tele40_deriv_bound hy).1) hx hx1
  · apply sub_nonneg.mp
    apply nonneg_on_small
      (f := fun y => (145195488795618107941386844602418159410270105562037338195138 : ℝ) * y ^ 83 - (d y - teleG y))
      (g := fun y => (145195488795618107941386844602418159410270105562037338195138 : ℝ) * (83 * y ^ 82) - v y)
      (by simp [hz]) _ _ hx hx1
    · intro y hy
      have hpow : HasDerivAt (fun z : ℝ => (145195488795618107941386844602418159410270105562037338195138 : ℝ) * z ^ 83)
          ((145195488795618107941386844602418159410270105562037338195138 : ℝ) * (83 * y ^ 82)) y :=
        ((hasDerivAt_pow 83 y).const_mul _).congr_deriv (by norm_num)
      exact hpow.sub (tele40_hasDerivAt hy)
    · intro y hy
      have hle := (tele40_deriv_bound hy).2
      have hnn := pow_nonneg hy.1 82
      have hc : (12051225570036302959135108102000707231052418761649099070196434 : ℝ) ≤
          (145195488795618107941386844602418159410270105562037338195138 : ℝ) * 83 := by
        exact_mod_cast (by decide : (12051225570036302959135108102000707231052418761649099070196434 : ℕ) ≤
          145195488795618107941386844602418159410270105562037338195138 * 83)
      have hmul := mul_le_mul_of_nonneg_right hc hnn
      rw [mul_assoc] at hmul
      exact sub_nonneg.mpr (hle.trans hmul)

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
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [h1, h2, one_div_pow, one_div_pow]
  ring

private lemma teleT_tendsto_zero : Tendsto (fun N : ℕ => teleT ((500 : ℝ) + N)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun N : ℕ => (500 : ℝ) + (N : ℝ) + 1 / 2) atTop atTop :=
    (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  have hsum : Tendsto (fun N : ℕ => ∑ i ∈ range 40,
      ((teleNums.getD i 0 : ℤ) : ℝ) / (teleD : ℝ) / ((500 : ℝ) + (N : ℝ) + 1 / 2) ^ (2 * (i + 1)))
      atTop (𝓝 (∑ _i ∈ range 40, (0 : ℝ))) :=
    tendsto_finset_sum (range 40) fun i _ =>
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : 2 * (i + 1) ≠ 0)).comp hbase)
  simpa only [teleT, sum_const_zero] using hsum

private lemma pow_step_generic (k : ℕ) (hk : 1 ≤ k) {u : ℝ} (hu : 0 < u) :
    (1 / (u + 1)) ^ (k + 1) ≤ 1 / ((k : ℝ) * u ^ k) - 1 / ((k : ℝ) * (u + 1) ^ k) := by
  have hdiff : (k : ℝ) * u ^ (k - 1) ≤ (u + 1) ^ k - u ^ k := by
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
          have h2 : (m + 1 : ℝ) * u ^ m * u = (m + 1 : ℝ) * u ^ (m + 1) := by ring
          have h3 : (0 : ℝ) ≤ (u + 1) ^ (m + 1) - u ^ (m + 1) :=
            sub_nonneg.mpr (pow_le_pow_left₀ hu.le (by linarith) _)
          push_cast at ih ⊢
          nlinarith [mul_le_mul_of_nonneg_left ih hu.le, h1, h2, h3]
    exact hind k
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hu1 : (0 : ℝ) < u + 1 := by linarith
  have hmul : (k : ℝ) * u ^ k ≤ (u + 1) * ((u + 1) ^ k - u ^ k) := by
    have h1 := mul_le_mul_of_nonneg_left hdiff hu.le
    have h2 : u * ((k : ℝ) * u ^ (k - 1)) = (k : ℝ) * u ^ k := by
      rw [show (k : ℝ) * u ^ k = (k : ℝ) * (u * u ^ (k - 1)) by
        rw [← pow_succ', Nat.sub_add_cancel hk]]; ring
    have h3 : 0 ≤ (u + 1) ^ k - u ^ k := sub_nonneg.mpr (pow_le_pow_left₀ hu.le (by linarith) _)
    nlinarith only [h1, h2, h3]
  rw [one_div_pow, div_sub_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hlhs : 1 * ((k : ℝ) * u ^ k * ((k : ℝ) * (u + 1) ^ k)) =
      (k : ℝ) * ((k : ℝ) * u ^ k) * (u + 1) ^ k := by ring
  have hrhs : (1 * ((k : ℝ) * (u + 1) ^ k) - (k : ℝ) * u ^ k * 1) * (u + 1) ^ (k + 1) =
      (k : ℝ) * ((u + 1) * ((u + 1) ^ k - u ^ k)) * (u + 1) ^ k := by
    rw [pow_succ]; ring
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul hkpos.le) (by positivity)

private theorem tail_500_bounds :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    teleT 500 ≤ ∑' k : ℕ, d (1 / (((500 + k : ℕ) : ℝ) + 1)) ∧
    ∑' k : ℕ, d (1 / (((500 + k : ℕ) : ℝ) + 1)) ≤ teleT 500 + (1770676692629489121236424934175831212320367141000455343844 : ℝ) / (500 : ℝ) ^ 82 := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  have hsum : Summable (fun k : ℕ => d (1 / (((500 + k : ℕ) : ℝ) + 1))) := by
    have h := (ArctanR2H2Phase.phaseDefect_summable).comp_injective (add_left_injective 500)
    simpa only [Function.comp_def, Nat.add_comm] using h
  have hstep (k : ℕ) :
      0 ≤ d (1 / (((500 + k : ℕ) : ℝ) + 1)) - (teleT ((500 : ℝ) + k) - teleT ((500 : ℝ) + ((k + 1 : ℕ) : ℝ))) ∧
      d (1 / (((500 + k : ℕ) : ℝ) + 1)) - (teleT ((500 : ℝ) + k) - teleT ((500 : ℝ) + ((k + 1 : ℕ) : ℝ))) ≤
        (145195488795618107941386844602418159410270105562037338195138 : ℝ) * (1 / ((500 : ℝ) + (k : ℝ) + 1)) ^ 83 := by
    have hx0 : (0 : ℝ) ≤ 1 / (((500 + k : ℕ) : ℝ) + 1) := by positivity
    have hx1 : 1 / (((500 + k : ℕ) : ℝ) + 1) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast; linarith
    have hloc := tele40_local_bound hx0 hx1
    dsimp only at hloc
    have htele := teleG_eq_sub_teleT ((500 : ℝ) + (k : ℝ)) (by positivity)
    have harg : (((500 + k : ℕ) : ℝ) + 1) = (500 : ℝ) + (k : ℝ) + 1 := by push_cast; ring
    have harg2 : (500 : ℝ) + ((k + 1 : ℕ) : ℝ) = (500 : ℝ) + (k : ℝ) + 1 := by push_cast; ring
    have htele' : teleG (1 / ((500 : ℝ) + (k : ℝ) + 1)) =
        teleT ((500 : ℝ) + (k : ℝ)) - teleT ((500 : ℝ) + ((k + 1 : ℕ) : ℝ)) := by
      rw [harg2]; exact htele
    rw [harg] at hloc ⊢
    rw [htele'] at hloc
    exact hloc
  have hfin (N : ℕ) :
      teleT 500 - teleT ((500 : ℝ) + N) ≤ ∑ k ∈ range N, d (1 / (((500 + k : ℕ) : ℝ) + 1)) ∧
      ∑ k ∈ range N, d (1 / (((500 + k : ℕ) : ℝ) + 1)) ≤
        teleT 500 - teleT ((500 : ℝ) + N) + (1770676692629489121236424934175831212320367141000455343844 : ℝ) / (500 : ℝ) ^ 82 -
          (1770676692629489121236424934175831212320367141000455343844 : ℝ) / ((500 : ℝ) + N) ^ 82 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      obtain ⟨hs0, hs1⟩ := hstep N
      have hMN : (0 : ℝ) < (500 : ℝ) + (N : ℝ) := by positivity
      have hp := pow_step_generic 82 (by decide) hMN
      have hCt : (145195488795618107941386844602418159410270105562037338195138 : ℝ) / (82 : ℝ) ≤ (1770676692629489121236424934175831212320367141000455343844 : ℝ) := by norm_num
      have hdiff_nn : 0 ≤ 1 / ((500 : ℝ) + (N : ℝ)) ^ 82 - 1 / ((500 : ℝ) + (N : ℝ) + 1) ^ 82 := by
        apply sub_nonneg.mpr
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_left₀ hMN.le (by linarith) 82
      have hmul : (145195488795618107941386844602418159410270105562037338195138 : ℝ) * (1 / ((500 : ℝ) + (N : ℝ) + 1)) ^ 83 ≤
          (1770676692629489121236424934175831212320367141000455343844 : ℝ) / ((500 : ℝ) + (N : ℝ)) ^ 82 -
            (1770676692629489121236424934175831212320367141000455343844 : ℝ) / ((500 : ℝ) + (N : ℝ) + 1) ^ 82 := by
        have h1 := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ (145195488795618107941386844602418159410270105562037338195138 : ℝ) by positivity)
        have h3_gen (A B : ℝ) :
            (145195488795618107941386844602418159410270105562037338195138 : ℝ) * (1 / ((82 : ℝ) * A) - 1 / ((82 : ℝ) * B)) =
            ((145195488795618107941386844602418159410270105562037338195138 : ℝ) / (82 : ℝ)) * (1 / A - 1 / B) := by
          ring
        have h3 := h3_gen (((500 : ℝ) + (N : ℝ)) ^ 82) (((500 : ℝ) + (N : ℝ) + 1) ^ 82)
        have h4 := mul_le_mul_of_nonneg_right hCt hdiff_nn
        have h5_gen (A B : ℝ) :
            (1770676692629489121236424934175831212320367141000455343844 : ℝ) * (1 / A - 1 / B) =
            (1770676692629489121236424934175831212320367141000455343844 : ℝ) / A -
              (1770676692629489121236424934175831212320367141000455343844 : ℝ) / B := by
          ring
        have h5 := h5_gen (((500 : ℝ) + (N : ℝ)) ^ 82) (((500 : ℝ) + (N : ℝ) + 1) ^ 82)
        exact h1.trans (h3.trans_le (h4.trans_eq h5))
      have hcast : (500 : ℝ) + ((N + 1 : ℕ) : ℝ) = (500 : ℝ) + (N : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hs0 hs1 ⊢
      constructor <;> linarith only [ih.1, ih.2, hs0, hs1, hmul]
  have herr_zero : Tendsto (fun N : ℕ => (1770676692629489121236424934175831212320367141000455343844 : ℝ) / ((500 : ℝ) + (N : ℝ)) ^ 82) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (500 : ℝ) + (N : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 82 ≠ 0)).comp h1)
  have htsum := hsum.hasSum.tendsto_sum_nat
  have hlo_lim : Tendsto (fun N : ℕ => teleT 500 - teleT ((500 : ℝ) + N)) atTop (𝓝 (teleT 500)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub teleT_tendsto_zero
  have hhi_lim : Tendsto (fun N : ℕ => teleT 500 - teleT ((500 : ℝ) + N) +
      (1770676692629489121236424934175831212320367141000455343844 : ℝ) / (500 : ℝ) ^ 82 -
      (1770676692629489121236424934175831212320367141000455343844 : ℝ) / ((500 : ℝ) + (N : ℝ)) ^ 82) atTop
      (𝓝 (teleT 500 + (1770676692629489121236424934175831212320367141000455343844 : ℝ) / (500 : ℝ) ^ 82)) := by
    have h := (((tendsto_const_nhds (x := teleT 500)).sub teleT_tendsto_zero).add
      (tendsto_const_nhds (x := (1770676692629489121236424934175831212320367141000455343844 : ℝ) / (500 : ℝ) ^ 82))).sub herr_zero
    simpa only [sub_zero, add_zero] using h
  exact ⟨le_of_tendsto_of_tendsto hlo_lim htsum (Eventually.of_forall fun N => (hfin N).1),
    le_of_tendsto_of_tendsto htsum hhi_lim (Eventually.of_forall fun N => (hfin N).2)⟩

private def evalTeleT (k : ℕ) : ℕ × ℕ × ℤ × ℤ :=
  Nat.rec (1, 1, 0, 0) (fun i acc =>
    let pwN := acc.1 * 4
    let pwD := acc.2.1 * ((2 * 500 + 1) * (2 * 500 + 1))
    let den := teleD * pwD
    let a := teleNums.getD i 0
    if 0 ≤ a then
      let q := S * a.toNat * pwN / den
      (pwN, pwD, acc.2.2.1 + (q : ℤ), acc.2.2.2 + (q : ℤ) + 1)
    else
      let q := S * (-a).toNat * pwN / den
      (pwN, pwD, acc.2.2.1 - (q : ℤ) - 1, acc.2.2.2 - (q : ℤ))) k

private lemma evalTeleT_spec (k : ℕ) :
    (evalTeleT k).1 = 4 ^ k ∧
    (evalTeleT k).2.1 = ((2 * 500 + 1) ^ 2) ^ k ∧
    ((evalTeleT k).2.2.1 : ℝ) ≤
      ∑ i ∈ range k, (S : ℝ) * (((teleNums.getD i 0 : ℤ) : ℝ) / (teleD : ℝ) / ((500 : ℝ) + 1 / 2) ^ (2 * (i + 1))) ∧
    ∑ i ∈ range k, (S : ℝ) * (((teleNums.getD i 0 : ℤ) : ℝ) / (teleD : ℝ) / ((500 : ℝ) + 1 / 2) ^ (2 * (i + 1))) ≤
      ((evalTeleT k).2.2.2 : ℝ) := by
  induction k with
  | zero => simp [evalTeleT]
  | succ k ih =>
    obtain ⟨hN, hD, hlo, hhi⟩ := ih
    set acc := evalTeleT k
    set pwN := acc.1 * 4
    set pwD := acc.2.1 * ((2 * 500 + 1) * (2 * 500 + 1))
    set den := teleD * pwD
    set a := teleNums.getD k 0
    have hN' : pwN = 4 ^ (k + 1) := by dsimp only [pwN]; rw [hN, pow_succ]
    have hD' : pwD = ((2 * 500 + 1) ^ 2) ^ (k + 1) := by dsimp only [pwD]; rw [hD, ← sq, ← pow_succ]
    have hden_pos : 0 < den := by
      dsimp only [den]; rw [hD']
      have h1 : 0 < teleD := by unfold teleD; decide
      positivity
    have hterm_eq : ∀ u : ℕ,
        (S : ℝ) * ((u : ℝ) / (teleD : ℝ) / ((500 : ℝ) + 1 / 2) ^ (2 * (k + 1))) =
        ((S * u * pwN : ℕ) : ℝ) / (den : ℝ) := by
      intro u
      have hhalf : ((500 : ℝ) + 1 / 2) ^ (2 * (k + 1)) =
          ((2 * (500 : ℝ) + 1) ^ 2) ^ (k + 1) / (4 : ℝ) ^ (k + 1) := by
        have h1 : (500 : ℝ) + 1 / 2 = (2 * (500 : ℝ) + 1) / 2 := by ring
        rw [h1, div_pow, pow_mul, pow_mul]
        norm_num
      rw [hhalf, show den = teleD * ((2 * 500 + 1) ^ 2) ^ (k + 1) from by rw [← hD'], hN']
      push_cast
      have h1 : (teleD : ℝ) ≠ 0 := by unfold teleD; positivity
      have h2 : ((2 * (500 : ℝ) + 1) ^ 2) ^ (k + 1) ≠ 0 := by positivity
      field_simp [h1, h2]
      norm_num
    have hstep_def : evalTeleT (k + 1) =
        if 0 ≤ a then
          (pwN, pwD, acc.2.2.1 + ((S * a.toNat * pwN / den : ℕ) : ℤ),
            acc.2.2.2 + ((S * a.toNat * pwN / den : ℕ) : ℤ) + 1)
        else
          (pwN, pwD, acc.2.2.1 - ((S * (-a).toNat * pwN / den : ℕ) : ℤ) - 1,
            acc.2.2.2 - ((S * (-a).toNat * pwN / den : ℕ) : ℤ)) := rfl
    rw [hstep_def]
    by_cases ha : 0 ≤ a
    · rw [if_pos ha]
      have ha_eq : (a : ℝ) = (a.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg ha).symm
      refine ⟨hN', hD', ?_, ?_⟩
      · rw [sum_range_succ, ha_eq, hterm_eq a.toNat]
        have hq := nat_div_le_real (S * a.toNat * pwN) den hden_pos
        simp only [Int.cast_add, Int.cast_natCast]; linarith only [hlo, hq]
      · rw [sum_range_succ, ha_eq, hterm_eq a.toNat]
        have hq := real_div_le_nat_div_add_one (S * a.toNat * pwN) den hden_pos
        simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]; linarith only [hhi, hq]
    · rw [if_neg ha]
      have ha_eq : (a : ℝ) = -((-a).toNat : ℝ) := by
        have h1 : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
        have h2 : ((-a).toNat : ℝ) = -(a : ℝ) := by exact_mod_cast h1
        linarith
      refine ⟨hN', hD', ?_, ?_⟩
      · rw [sum_range_succ, ha_eq]
        have hneg : (S : ℝ) * (-((-a).toNat : ℝ) / (teleD : ℝ) / ((500 : ℝ) + 1 / 2) ^ (2 * (k + 1))) =
            -((S : ℝ) * (((-a).toNat : ℝ) / (teleD : ℝ) / ((500 : ℝ) + 1 / 2) ^ (2 * (k + 1)))) := by ring
        rw [hneg, hterm_eq (-a).toNat]
        have hq := real_div_le_nat_div_add_one (S * (-a).toNat * pwN) den hden_pos
        simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]; linarith only [hlo, hq]
      · rw [sum_range_succ, ha_eq]
        have hneg : (S : ℝ) * (-((-a).toNat : ℝ) / (teleD : ℝ) / ((500 : ℝ) + 1 / 2) ^ (2 * (k + 1))) =
            -((S : ℝ) * (((-a).toNat : ℝ) / (teleD : ℝ) / ((500 : ℝ) + 1 / 2) ^ (2 * (k + 1)))) := by ring
        rw [hneg, hterm_eq (-a).toNat]
        have hq := nat_div_le_real (S * (-a).toNat * pwN) den hden_pos
        simp only [Int.cast_sub, Int.cast_natCast]; linarith only [hhi, hq]

private theorem evalTeleT_40 :
    ((evalTeleT 40).2.2.1, (evalTeleT 40).2.2.2) = (83166758632764948548632689546230761812696290840028301836505230973780861282441139962020526532728795510862562559603220935730857926948821927105489507993893440369, 83166758632764948548632689546230761812696290840028301836505230973780861282441139962020526532728795510862562559603220935730857926948821927105489507993893440409) := by
  dsimp -iota only [evalTeleT, teleNums, teleD, S]; decide +kernel

private theorem teleT_500_bounds :
    (83166758632764948548632689546230761812696290840028301836505230973780861282441139962020526532728795510862562559603220935730857926948821927105489507993893440369 : ℝ) ≤ (S : ℝ) * teleT 500 ∧
    (S : ℝ) * teleT 500 ≤ (83166758632764948548632689546230761812696290840028301836505230973780861282441139962020526532728795510862562559603220935730857926948821927105489507993893440409 : ℝ) := by
  have h := evalTeleT_spec 40
  have hlo := h.2.2.1
  have hhi := h.2.2.2
  have h1 : (evalTeleT 40).2.2.1 = 83166758632764948548632689546230761812696290840028301836505230973780861282441139962020526532728795510862562559603220935730857926948821927105489507993893440369 := congrArg Prod.fst evalTeleT_40
  have h2 : (evalTeleT 40).2.2.2 = 83166758632764948548632689546230761812696290840028301836505230973780861282441139962020526532728795510862562559603220935730857926948821927105489507993893440409 := congrArg Prod.snd evalTeleT_40
  rw [h1] at hlo
  rw [h2] at hhi
  unfold teleT
  rw [mul_sum]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

-- Section 4: Pure-integer 8-bit binary-step logarithmic series at scale 10^164

private def logLoop (p q N : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  Nat.rec ((S * p) / q, (S * p) / q + 1, 0, 0)
    (fun i acc =>
      let d := 2 * i + 1
      ((acc.1 * (p * p)) / (q * q), (acc.2.1 * (p * p)) / (q * q) + 1,
        acc.2.2.1 + acc.1 / d, acc.2.2.2 + acc.2.1 / d + 1)) N

private lemma log_div_nat_bounds (p q N : ℕ) (hq : 0 < q) (hpq : p < q) (hN : 1 ≤ N)
    (hrem : S * 2 * p ^ (2 * N + 1) < (2 * N + 1) * (q * q - p * p) * q ^ (2 * N - 1)) :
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
          _ ≤ ((S : ℝ) * x ^ (2 * n + 1)) / ((2 * n + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hu (by positivity)
          _ = (S : ℝ) * (x ^ (2 * n + 1) / (2 * n + 1 : ℕ)) := by rw [mul_div_assoc]
      have hth : (S : ℝ) * (x ^ (2 * n + 1) / (2 * n + 1 : ℕ)) ≤ ((st.2.1 / (2 * n + 1) + 1 : ℕ) : ℝ) := by
        calc (S : ℝ) * (x ^ (2 * n + 1) / (2 * n + 1 : ℕ))
            = ((S : ℝ) * x ^ (2 * n + 1)) / ((2 * n + 1 : ℕ) : ℝ) := by rw [mul_div_assoc]
          _ ≤ (st.2.1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hv (by positivity)
          _ ≤ ((st.2.1 / (2 * n + 1) : ℕ) : ℝ) + 1 := real_div_le_nat_div_add_one _ _ hd
          _ = ((st.2.1 / (2 * n + 1) + 1 : ℕ) : ℝ) := by push_cast; rfl
      refine ⟨hu', hv', ?_, ?_⟩
      · change (((st.2.2.1 + st.1 / (2 * n + 1) : ℕ) : ℝ)) ≤ _
        rw [Nat.cast_add, sum_range_succ]; exact add_le_add hsl htl
      · change _ ≤ (((st.2.2.2 + st.2.1 / (2 * n + 1) + 1 : ℕ) : ℝ))
        rw [sum_range_succ]
        exact (add_le_add hsh hth).trans_eq (by simp only [Nat.cast_add, Nat.cast_one]; ring)
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hx1 : x < 1 := by
    dsimp only [x]
    rw [div_lt_one (by exact_mod_cast hq)]
    exact_mod_cast hpq
  have h1p : 0 < 1 + x := by linarith
  have h1m : 0 < 1 - x := by linarith
  have hlog_eq : Real.log ((1 + x) / (1 - x)) = 2 * ∑' i : ℕ, x ^ (2 * i + 1) / (2 * i + 1 : ℕ) := by
    have hnorm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1
    have h1 := Real.hasSum_pow_div_log_of_abs_lt_one (show |x| < 1 by rwa [abs_of_nonneg hx0])
    have h2 := Real.hasSum_pow_div_log_of_abs_lt_one (show |-x| < 1 by rwa [abs_neg, abs_of_nonneg hx0])
    have hlog_sub : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
      Real.log_div h1p.ne' h1m.ne'
    have hsum_diff : HasSum (fun n : ℕ => x ^ (n + 1) / (n + 1 : ℕ) - (-x) ^ (n + 1) / (n + 1 : ℕ))
        (Real.log ((1 + x) / (1 - x))) := by
      have h := h1.sub h2
      rw [show -Real.log (1 - x) - -Real.log (1 - -x) = Real.log ((1 + x) / (1 - x)) by
        simp only [sub_neg_eq_add, hlog_sub]; ring] at h
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hts : Real.log ((1 + x) / (1 - x)) =
        ∑' n : ℕ, (x ^ (n + 1) / (n + 1 : ℕ) - (-x) ^ (n + 1) / (n + 1 : ℕ)) :=
      hsum_diff.tsum_eq.symm
    have hsum_odd : HasSum (fun i : ℕ => 2 * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)))
        (Real.log ((1 + x) / (1 - x))) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity)]
      have htend := hsum_diff.tendsto_sum_nat
      have heven : ∀ k : ℕ, ∑ i ∈ range (2 * k), (x ^ (i + 1) / (i + 1 : ℕ) - (-x) ^ (i + 1) / (i + 1 : ℕ)) =
          ∑ i ∈ range k, 2 * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ]
          have hodd : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
            rw [neg_pow, show (-1 : ℝ) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]; ring
          have hev : (-x) ^ (2 * k + 1 + 1) = x ^ (2 * k + 1 + 1) := by
            rw [neg_pow, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num
          rw [hodd, hev]; ring
      have hsub_t : Tendsto (fun k => ∑ i ∈ range (2 * k),
          (x ^ (i + 1) / (i + 1 : ℕ) - (-x) ^ (i + 1) / (i + 1 : ℕ))) atTop (𝓝 (Real.log ((1 + x) / (1 - x)))) :=
        htend.comp (tendsto_atTop_atTop_of_monotone (fun a b hab => by omega) fun b => ⟨b, by omega⟩)
      simpa only [heven] using hsub_t
    have h2s : Summable (fun i : ℕ => x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) := by
      have h := hsum_odd.summable.mul_left (1 / 2 : ℝ)
      exact h.congr fun i => by ring
    rw [← hsum_odd.tsum_eq, tsum_mul_left]
  have hsumm : Summable (fun i : ℕ => x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) := by
    have hgeom : Summable (fun i : ℕ => x * (x ^ 2) ^ i) :=
      (summable_geometric_of_lt_one (sq_nonneg x) (by nlinarith)).mul_left x
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hgeom
    have hp : x ^ (2 * i + 1) = x * (x ^ 2) ^ i := by rw [pow_succ, pow_mul]; ring
    rw [hp]
    exact div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ 2 * i + 1 by omega))
  have hsplit := hsumm.sum_add_tsum_nat_add N
  have htail_nn : 0 ≤ ∑' i : ℕ, x ^ (2 * (i + N) + 1) / (2 * (i + N) + 1 : ℕ) :=
    tsum_nonneg fun i => by positivity
  have htail_le : ∑' i : ℕ, x ^ (2 * (i + N) + 1) / (2 * (i + N) + 1 : ℕ) ≤
      x ^ (2 * N + 1) / ((2 * N + 1 : ℕ) * (1 - x ^ 2)) := by
    have hgeom : Summable (fun i : ℕ => (x ^ (2 * N + 1) / (2 * N + 1 : ℕ)) * (x ^ 2) ^ i) :=
      (summable_geometric_of_lt_one (sq_nonneg x) (by nlinarith)).mul_left _
    have hle : ∑' i : ℕ, x ^ (2 * (i + N) + 1) / (2 * (i + N) + 1 : ℕ) ≤
        ∑' i : ℕ, (x ^ (2 * N + 1) / (2 * N + 1 : ℕ)) * (x ^ 2) ^ i := by
      have hsub_summ : Summable (fun i : ℕ => x ^ (2 * (i + N) + 1) / (2 * (i + N) + 1 : ℕ)) :=
        hsumm.comp_injective (fun a b hab => by dsimp only at hab; omega : Function.Injective (· + N))
      apply Summable.tsum_le_tsum _ hsub_summ hgeom
      intro i
      have hp : x ^ (2 * (i + N) + 1) = x ^ (2 * N + 1) * (x ^ 2) ^ i := by
        rw [show 2 * (i + N) + 1 = (2 * N + 1) + 2 * i by omega, pow_add, pow_mul]
      rw [hp, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast (show 2 * N + 1 ≤ 2 * (i + N) + 1 by omega))
    rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg x) (by nlinarith)] at hle
    exact hle.trans_eq (by rw [← div_eq_mul_inv, div_div])
  have hrem_lt : (S : ℝ) * (2 * (x ^ (2 * N + 1) / ((2 * N + 1 : ℕ) * (1 - x ^ 2)))) ≤ 1 := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hqp : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
    have hq2p2 : (0 : ℝ) < (q : ℝ) ^ 2 - (p : ℝ) ^ 2 := by nlinarith
    have h1mx2 : 1 - x ^ 2 = ((q : ℝ) ^ 2 - (p : ℝ) ^ 2) / (q : ℝ) ^ 2 := by
      dsimp only [x]; field_simp [hq_pos.ne']
    have hxp : x ^ (2 * N + 1) = (p : ℝ) ^ (2 * N + 1) / (q : ℝ) ^ (2 * N + 1) := by
      dsimp only [x]; rw [div_pow]
    rw [h1mx2, hxp]
    have hqpow : (q : ℝ) ^ (2 * N + 1) = (q : ℝ) ^ 2 * (q : ℝ) ^ (2 * N - 1) := by
      rw [← pow_add]; congr 1; omega
    have hsimpl : (S : ℝ) * (2 * ((p : ℝ) ^ (2 * N + 1) / (q : ℝ) ^ (2 * N + 1) /
        (((2 * N + 1 : ℕ) : ℝ) * (((q : ℝ) ^ 2 - (p : ℝ) ^ 2) / (q : ℝ) ^ 2)))) =
        ((S * 2 * p ^ (2 * N + 1) : ℕ) : ℝ) / (((2 * N + 1) * (q * q - p * p) * q ^ (2 * N - 1) : ℕ) : ℝ) := by
      have hsub_cast : ((q * q - p * p : ℕ) : ℝ) = (q : ℝ) ^ 2 - (p : ℝ) ^ 2 := by
        have hle : p * p ≤ q * q := Nat.mul_le_mul hpq.le hpq.le
        rw [Nat.cast_sub hle]; push_cast; ring
      rw [hqpow]
      push_cast [hsub_cast]
      field_simp [hq_pos.ne', hq2p2.ne', (show (2 * (N : ℝ) + 1) ≠ 0 by positivity)]
    rw [hsimpl]
    have hden_pos : (0 : ℝ) < (((2 * N + 1) * (q * q - p * p) * q ^ (2 * N - 1) : ℕ) : ℝ) := by
      have : 0 < q * q - p * p := Nat.sub_pos_of_lt (Nat.mul_lt_mul'' hpq hpq)
      exact_mod_cast (show 0 < (2 * N + 1) * (q * q - p * p) * q ^ (2 * N - 1) by positivity)
    rw [div_le_one hden_pos]
    exact_mod_cast hrem.le
  obtain ⟨_, _, hsl, hsh⟩ := hloop N
  change ((2 * (logLoop p q N).2.2.1 : ℕ) : ℝ) ≤ (S : ℝ) * Real.log ((1 + x) / (1 - x)) ∧
    (S : ℝ) * Real.log ((1 + x) / (1 - x)) ≤ ((2 * (logLoop p q N).2.2.2 + 1 : ℕ) : ℝ)
  rw [hlog_eq, ← hsplit]
  have hSpos : (0 : ℝ) ≤ (S : ℝ) := by positivity
  have hsum_cast : (S : ℝ) * (2 * ∑ i ∈ range N, x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) =
      2 * ∑ i ∈ range N, (S : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) := by
    rw [mul_left_comm, mul_sum]
  constructor
  · have h1 : (S : ℝ) * (2 * ∑ i ∈ range N, x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) ≤
        (S : ℝ) * (2 * ((∑ i ∈ range N, x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) +
          ∑' i : ℕ, x ^ (2 * (i + N) + 1) / (2 * (i + N) + 1 : ℕ))) :=
      mul_le_mul_of_nonneg_left (by linarith only [htail_nn]) hSpos
    rw [hsum_cast] at h1
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hsl, h1]
  · have h1 : (S : ℝ) * (2 * ((∑ i ∈ range N, x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) +
          ∑' i : ℕ, x ^ (2 * (i + N) + 1) / (2 * (i + N) + 1 : ℕ))) ≤
        (S : ℝ) * (2 * ∑ i ∈ range N, x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) +
          (S : ℝ) * (2 * (x ^ (2 * N + 1) / ((2 * N + 1 : ℕ) * (1 - x ^ 2)))) := by
      have := mul_le_mul_of_nonneg_left htail_le (show (0 : ℝ) ≤ 2 * (S : ℝ) by positivity)
      linarith only [this]
    rw [hsum_cast] at h1
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith only [hsh, h1, hrem_lt]

private lemma log_rem_of_1000 (p q : ℕ) (hq : 0 < q) (h1000 : 1000 * p ≤ q) :
    S * 2 * p ^ 57 < 57 * (q * q - p * p) * q ^ 55 := by
  have hbase : S * 2 < 57 * (1000 * 1000 - 1) * 1000 ^ 55 := by
    dsimp only [S]; decide +kernel
  by_cases hp0 : p = 0
  · subst hp0
    have h0 : 0 ^ 57 = 0 := zero_pow (by decide)
    rw [h0, mul_zero]
    have hq2 : 0 < q * q - 0 * 0 := by simpa using Nat.mul_pos hq hq
    positivity
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
    have hpp : 1000 * 1000 * (p * p) ≤ q * q := by nlinarith
    have hsub : (1000 * 1000 - 1) * (p * p) ≤ q * q - p * p := by omega
    have hpow : 1000 ^ 55 * p ^ 55 ≤ q ^ 55 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left h1000 55
    have hmul1 : 57 * ((1000 * 1000 - 1) * (p * p)) *
        (1000 ^ 55 * p ^ 55) ≤
        57 * (q * q - p * p) * q ^ 55 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hsub) hpow
    have hrearr : 57 * ((1000 * 1000 - 1) * (p * p)) *
        (1000 ^ 55 * p ^ 55) =
        (57 * (1000 * 1000 - 1) * 1000 ^ 55) * p ^ 57 := by
      have hp2 : p * p * p ^ 55 = p ^ 57 := by
        rw [show p * p = p ^ 2 by ring, ← pow_add]
      calc _ = (57 * (1000 * 1000 - 1) * 1000 ^ 55) * (p * p * p ^ 55) := by ring
        _ = _ := by rw [hp2]
    rw [hrearr] at hmul1
    have hstrict := Nat.mul_lt_mul_of_pos_right hbase (pow_pos hp_pos 57)
    exact lt_of_lt_of_le hstrict hmul1

private theorem logLoop_log2 :
    (2 * (logLoop 1 3 170).2.2.1, 2 * (logLoop 1 3 170).2.2.2 + 1) = (69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072580, 69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072931) := by
  dsimp -iota only [logLoop, S]; decide +kernel

private theorem log2_bounds :
    (69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072580 : ℝ) ≤ (S : ℝ) * Real.log 2 ∧
    (S : ℝ) * Real.log 2 ≤ (69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072931 : ℝ) := by
  have hrem : S * 2 * 1 ^ 341 < 341 * (3 * 3 - 1 * 1) * 3 ^ 339 := by
    dsimp only [S]
    rw [one_pow, show (3 : ℕ) ^ 339 = 3 ^ 170 * 3 ^ 169 by rw [← pow_add]]
    decide +kernel
  have h := log_div_nat_bounds 1 3 170 (by decide) (by decide) (by decide) hrem
  dsimp only at h
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  have h2 : (1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3) = 2 := by norm_num
  rw [h2] at h
  obtain ⟨hlo, hhi⟩ := Prod.mk.inj logLoop_log2
  rw [hlo, hhi] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private theorem logLoop_step_1 :
    (2 * (logLoop 1 5 116).2.2.1, 2 * (logLoop 1 5 116).2.2.2 + 1) = (40546510810816438197801311546434913657199042346249419761401432414410067124891425126775242781731340124596854804538718000868248399017238926402013111913220144867243398, 40546510810816438197801311546434913657199042346249419761401432414410067124891425126775242781731340124596854804538718000868248399017238926402013111913220144867243643) := by
  dsimp -iota only [logLoop, S]; decide +kernel

private theorem logStep_1_bounds :
    (40546510810816438197801311546434913657199042346249419761401432414410067124891425126775242781731340124596854804538718000868248399017238926402013111913220144867243398 : ℝ) ≤ (S : ℝ) * Real.log ((3 : ℝ) / (2 : ℝ)) ∧
    (S : ℝ) * Real.log ((3 : ℝ) / (2 : ℝ)) ≤ (40546510810816438197801311546434913657199042346249419761401432414410067124891425126775242781731340124596854804538718000868248399017238926402013111913220144867243643 : ℝ) := by
  have hrem : S * 2 * 1 ^ 233 < 233 * (5 * 5 - 1 * 1) * 5 ^ 231 := by
    dsimp only [S]; decide +kernel
  have h := log_div_nat_bounds 1 5 116 (by decide) (by decide) (by decide) hrem
  dsimp only at h
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  have hrat : (1 + (1 : ℝ) / (5 : ℝ)) / (1 - (1 : ℝ) / (5 : ℝ)) = (3 : ℝ) / (2 : ℝ) := by norm_num
  rw [hrat] at h
  have hlo : 2 * (logLoop 1 5 116).2.2.1 = 40546510810816438197801311546434913657199042346249419761401432414410067124891425126775242781731340124596854804538718000868248399017238926402013111913220144867243398 := congrArg Prod.fst logLoop_step_1
  have hhi : 2 * (logLoop 1 5 116).2.2.2 + 1 = 40546510810816438197801311546434913657199042346249419761401432414410067124891425126775242781731340124596854804538718000868248399017238926402013111913220144867243643 := congrArg Prod.snd logLoop_step_1
  rw [hlo, hhi] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private theorem logLoop_step_2 :
    (2 * (logLoop 1 9 85).2.2.1, 2 * (logLoop 1 9 85).2.2.2 + 1) = (22314355131420975576629509030983450337460108554800721367128787248739174376826833341840722410034223571596334098057419143235296475780841508556827511419355380369072366, 22314355131420975576629509030983450337460108554800721367128787248739174376826833341840722410034223571596334098057419143235296475780841508556827511419355380369072545) := by
  dsimp -iota only [logLoop, S]; decide +kernel

private theorem logStep_2_bounds :
    (22314355131420975576629509030983450337460108554800721367128787248739174376826833341840722410034223571596334098057419143235296475780841508556827511419355380369072366 : ℝ) ≤ (S : ℝ) * Real.log ((5 : ℝ) / (4 : ℝ)) ∧
    (S : ℝ) * Real.log ((5 : ℝ) / (4 : ℝ)) ≤ (22314355131420975576629509030983450337460108554800721367128787248739174376826833341840722410034223571596334098057419143235296475780841508556827511419355380369072545 : ℝ) := by
  have hrem : S * 2 * 1 ^ 171 < 171 * (9 * 9 - 1 * 1) * 9 ^ 169 := by
    dsimp only [S]; decide +kernel
  have h := log_div_nat_bounds 1 9 85 (by decide) (by decide) (by decide) hrem
  dsimp only at h
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  have hrat : (1 + (1 : ℝ) / (9 : ℝ)) / (1 - (1 : ℝ) / (9 : ℝ)) = (5 : ℝ) / (4 : ℝ) := by norm_num
  rw [hrat] at h
  have hlo : 2 * (logLoop 1 9 85).2.2.1 = 22314355131420975576629509030983450337460108554800721367128787248739174376826833341840722410034223571596334098057419143235296475780841508556827511419355380369072366 := congrArg Prod.fst logLoop_step_2
  have hhi : 2 * (logLoop 1 9 85).2.2.2 + 1 = 22314355131420975576629509030983450337460108554800721367128787248739174376826833341840722410034223571596334098057419143235296475780841508556827511419355380369072545 := congrArg Prod.snd logLoop_step_2
  rw [hlo, hhi] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private theorem logLoop_step_3 :
    (2 * (logLoop 1 17 66).2.2.1, 2 * (logLoop 1 17 66).2.2.2 + 1) = (11778303565638345453879410947052170506848071256473314110734863879480772052813378692964152863820811494993561507020367428367944774458664797100759148662932693541414216, 11778303565638345453879410947052170506848071256473314110734863879480772052813378692964152863820811494993561507020367428367944774458664797100759148662932693541414359) := by
  dsimp -iota only [logLoop, S]; decide +kernel

private theorem logStep_3_bounds :
    (11778303565638345453879410947052170506848071256473314110734863879480772052813378692964152863820811494993561507020367428367944774458664797100759148662932693541414216 : ℝ) ≤ (S : ℝ) * Real.log ((9 : ℝ) / (8 : ℝ)) ∧
    (S : ℝ) * Real.log ((9 : ℝ) / (8 : ℝ)) ≤ (11778303565638345453879410947052170506848071256473314110734863879480772052813378692964152863820811494993561507020367428367944774458664797100759148662932693541414359 : ℝ) := by
  have hrem : S * 2 * 1 ^ 133 < 133 * (17 * 17 - 1 * 1) * 17 ^ 131 := by
    dsimp only [S]; decide +kernel
  have h := log_div_nat_bounds 1 17 66 (by decide) (by decide) (by decide) hrem
  dsimp only at h
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  have hrat : (1 + (1 : ℝ) / (17 : ℝ)) / (1 - (1 : ℝ) / (17 : ℝ)) = (9 : ℝ) / (8 : ℝ) := by norm_num
  rw [hrat] at h
  have hlo : 2 * (logLoop 1 17 66).2.2.1 = 11778303565638345453879410947052170506848071256473314110734863879480772052813378692964152863820811494993561507020367428367944774458664797100759148662932693541414216 := congrArg Prod.fst logLoop_step_3
  have hhi : 2 * (logLoop 1 17 66).2.2.2 + 1 = 11778303565638345453879410947052170506848071256473314110734863879480772052813378692964152863820811494993561507020367428367944774458664797100759148662932693541414359 := congrArg Prod.snd logLoop_step_3
  rw [hlo, hhi] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private theorem logLoop_step_4 :
    (2 * (logLoop 1 33 53).2.2.1, 2 * (logLoop 1 33 53).2.2.2 + 1) = (6062462181643484258060613204042026328620247514472377081451769990871808792215241848864156005182819735034233796490431435665551189891421613616907155920171742353700242, 6062462181643484258060613204042026328620247514472377081451769990871808792215241848864156005182819735034233796490431435665551189891421613616907155920171742353700355) := by
  dsimp -iota only [logLoop, S]; decide +kernel

private theorem logStep_4_bounds :
    (6062462181643484258060613204042026328620247514472377081451769990871808792215241848864156005182819735034233796490431435665551189891421613616907155920171742353700242 : ℝ) ≤ (S : ℝ) * Real.log ((17 : ℝ) / (16 : ℝ)) ∧
    (S : ℝ) * Real.log ((17 : ℝ) / (16 : ℝ)) ≤ (6062462181643484258060613204042026328620247514472377081451769990871808792215241848864156005182819735034233796490431435665551189891421613616907155920171742353700355 : ℝ) := by
  have hrem : S * 2 * 1 ^ 107 < 107 * (33 * 33 - 1 * 1) * 33 ^ 105 := by
    dsimp only [S]; decide +kernel
  have h := log_div_nat_bounds 1 33 53 (by decide) (by decide) (by decide) hrem
  dsimp only at h
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  have hrat : (1 + (1 : ℝ) / (33 : ℝ)) / (1 - (1 : ℝ) / (33 : ℝ)) = (17 : ℝ) / (16 : ℝ) := by norm_num
  rw [hrat] at h
  have hlo : 2 * (logLoop 1 33 53).2.2.1 = 6062462181643484258060613204042026328620247514472377081451769990871808792215241848864156005182819735034233796490431435665551189891421613616907155920171742353700242 := congrArg Prod.fst logLoop_step_4
  have hhi : 2 * (logLoop 1 33 53).2.2.2 + 1 = 6062462181643484258060613204042026328620247514472377081451769990871808792215241848864156005182819735034233796490431435665551189891421613616907155920171742353700355 := congrArg Prod.snd logLoop_step_4
  rw [hlo, hhi] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private theorem logLoop_step_5 :
    (2 * (logLoop 1 65 45).2.2.1, 2 * (logLoop 1 65 45).2.2.2 + 1) = (3077165866675368837102820759677216409169673995889035634986199530109980728337210191935382783427344249267834985124243559619597220573565443124475050339300566600116634, 3077165866675368837102820759677216409169673995889035634986199530109980728337210191935382783427344249267834985124243559619597220573565443124475050339300566600116735) := by
  dsimp -iota only [logLoop, S]; decide +kernel

private theorem logStep_5_bounds :
    (3077165866675368837102820759677216409169673995889035634986199530109980728337210191935382783427344249267834985124243559619597220573565443124475050339300566600116634 : ℝ) ≤ (S : ℝ) * Real.log ((33 : ℝ) / (32 : ℝ)) ∧
    (S : ℝ) * Real.log ((33 : ℝ) / (32 : ℝ)) ≤ (3077165866675368837102820759677216409169673995889035634986199530109980728337210191935382783427344249267834985124243559619597220573565443124475050339300566600116735 : ℝ) := by
  have hrem : S * 2 * 1 ^ 91 < 91 * (65 * 65 - 1 * 1) * 65 ^ 89 := by
    dsimp only [S]; decide +kernel
  have h := log_div_nat_bounds 1 65 45 (by decide) (by decide) (by decide) hrem
  dsimp only at h
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  have hrat : (1 + (1 : ℝ) / (65 : ℝ)) / (1 - (1 : ℝ) / (65 : ℝ)) = (33 : ℝ) / (32 : ℝ) := by norm_num
  rw [hrat] at h
  have hlo : 2 * (logLoop 1 65 45).2.2.1 = 3077165866675368837102820759677216409169673995889035634986199530109980728337210191935382783427344249267834985124243559619597220573565443124475050339300566600116634 := congrArg Prod.fst logLoop_step_5
  have hhi : 2 * (logLoop 1 65 45).2.2.2 + 1 = 3077165866675368837102820759677216409169673995889035634986199530109980728337210191935382783427344249267834985124243559619597220573565443124475050339300566600116735 := congrArg Prod.snd logLoop_step_5
  rw [hlo, hhi] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private theorem logLoop_step_6 :
    (2 * (logLoop 1 129 38).2.2.1, 2 * (logLoop 1 129 38).2.2.2 + 1) = (1550418653596525415085404604244683587786849286719331360761334517728192321389965039452857955515697431721560899105417012914303830676247987126286022462554770775151094, 1550418653596525415085404604244683587786849286719331360761334517728192321389965039452857955515697431721560899105417012914303830676247987126286022462554770775151175) := by
  dsimp -iota only [logLoop, S]; decide +kernel

private theorem logStep_6_bounds :
    (1550418653596525415085404604244683587786849286719331360761334517728192321389965039452857955515697431721560899105417012914303830676247987126286022462554770775151094 : ℝ) ≤ (S : ℝ) * Real.log ((65 : ℝ) / (64 : ℝ)) ∧
    (S : ℝ) * Real.log ((65 : ℝ) / (64 : ℝ)) ≤ (1550418653596525415085404604244683587786849286719331360761334517728192321389965039452857955515697431721560899105417012914303830676247987126286022462554770775151175 : ℝ) := by
  have hrem : S * 2 * 1 ^ 77 < 77 * (129 * 129 - 1 * 1) * 129 ^ 75 := by
    dsimp only [S]; decide +kernel
  have h := log_div_nat_bounds 1 129 38 (by decide) (by decide) (by decide) hrem
  dsimp only at h
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  have hrat : (1 + (1 : ℝ) / (129 : ℝ)) / (1 - (1 : ℝ) / (129 : ℝ)) = (65 : ℝ) / (64 : ℝ) := by norm_num
  rw [hrat] at h
  have hlo : 2 * (logLoop 1 129 38).2.2.1 = 1550418653596525415085404604244683587786849286719331360761334517728192321389965039452857955515697431721560899105417012914303830676247987126286022462554770775151094 := congrArg Prod.fst logLoop_step_6
  have hhi : 2 * (logLoop 1 129 38).2.2.2 + 1 = 1550418653596525415085404604244683587786849286719331360761334517728192321389965039452857955515697431721560899105417012914303830676247987126286022462554770775151175 := congrArg Prod.snd logLoop_step_6
  rw [hlo, hhi] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private theorem logLoop_step_7 :
    (2 * (logLoop 1 257 34).2.2.1, 2 * (logLoop 1 257 34).2.2.2 + 1) = (778214044205494894746290006113676367812580218251808808161953210659811330373239617016446392279856289146534229005985715432891295753408954240540373585437351125917652, 778214044205494894746290006113676367812580218251808808161953210659811330373239617016446392279856289146534229005985715432891295753408954240540373585437351125917729) := by
  dsimp -iota only [logLoop, S]; decide +kernel

private theorem logStep_7_bounds :
    (778214044205494894746290006113676367812580218251808808161953210659811330373239617016446392279856289146534229005985715432891295753408954240540373585437351125917652 : ℝ) ≤ (S : ℝ) * Real.log ((129 : ℝ) / (128 : ℝ)) ∧
    (S : ℝ) * Real.log ((129 : ℝ) / (128 : ℝ)) ≤ (778214044205494894746290006113676367812580218251808808161953210659811330373239617016446392279856289146534229005985715432891295753408954240540373585437351125917729 : ℝ) := by
  have hrem : S * 2 * 1 ^ 69 < 69 * (257 * 257 - 1 * 1) * 257 ^ 67 := by
    dsimp only [S]; decide +kernel
  have h := log_div_nat_bounds 1 257 34 (by decide) (by decide) (by decide) hrem
  dsimp only at h
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  have hrat : (1 + (1 : ℝ) / (257 : ℝ)) / (1 - (1 : ℝ) / (257 : ℝ)) = (129 : ℝ) / (128 : ℝ) := by norm_num
  rw [hrat] at h
  have hlo : 2 * (logLoop 1 257 34).2.2.1 = 778214044205494894746290006113676367812580218251808808161953210659811330373239617016446392279856289146534229005985715432891295753408954240540373585437351125917652 := congrArg Prod.fst logLoop_step_7
  have hhi : 2 * (logLoop 1 257 34).2.2.2 + 1 = 778214044205494894746290006113676367812580218251808808161953210659811330373239617016446392279856289146534229005985715432891295753408954240540373585437351125917729 := congrArg Prod.snd logLoop_step_7
  rw [hlo, hhi] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private theorem logLoop_step_8 :
    (2 * (logLoop 1 513 30).2.2.1, 2 * (logLoop 1 513 30).2.2.2 + 1) = (389864041565732301393734309584290701072375410490280507767975026998720886379855166782992395328728090297831952603627873683519766134568631796018842738300210976337624, 389864041565732301393734309584290701072375410490280507767975026998720886379855166782992395328728090297831952603627873683519766134568631796018842738300210976337695) := by
  dsimp -iota only [logLoop, S]; decide +kernel

private theorem logStep_8_bounds :
    (389864041565732301393734309584290701072375410490280507767975026998720886379855166782992395328728090297831952603627873683519766134568631796018842738300210976337624 : ℝ) ≤ (S : ℝ) * Real.log ((257 : ℝ) / (256 : ℝ)) ∧
    (S : ℝ) * Real.log ((257 : ℝ) / (256 : ℝ)) ≤ (389864041565732301393734309584290701072375410490280507767975026998720886379855166782992395328728090297831952603627873683519766134568631796018842738300210976337695 : ℝ) := by
  have hrem : S * 2 * 1 ^ 61 < 61 * (513 * 513 - 1 * 1) * 513 ^ 59 := by
    dsimp only [S]; decide +kernel
  have h := log_div_nat_bounds 1 513 30 (by decide) (by decide) (by decide) hrem
  dsimp only at h
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  have hrat : (1 + (1 : ℝ) / (513 : ℝ)) / (1 - (1 : ℝ) / (513 : ℝ)) = (257 : ℝ) / (256 : ℝ) := by norm_num
  rw [hrat] at h
  have hlo : 2 * (logLoop 1 513 30).2.2.1 = 389864041565732301393734309584290701072375410490280507767975026998720886379855166782992395328728090297831952603627873683519766134568631796018842738300210976337624 := congrArg Prod.fst logLoop_step_8
  have hhi : 2 * (logLoop 1 513 30).2.2.2 + 1 = 389864041565732301393734309584290701072375410490280507767975026998720886379855166782992395328728090297831952603627873683519766134568631796018842738300210976337695 := congrArg Prod.snd logLoop_step_8
  rw [hlo, hhi] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private def maskA (mask : ℕ) : ℕ :=
  (if mask % 2 = 1 then 3 else 1) *
  (if (mask / 2) % 2 = 1 then 5 else 1) *
  (if (mask / 4) % 2 = 1 then 9 else 1) *
  (if (mask / 8) % 2 = 1 then 17 else 1) *
  (if (mask / 16) % 2 = 1 then 33 else 1) *
  (if (mask / 32) % 2 = 1 then 65 else 1) *
  (if (mask / 64) % 2 = 1 then 129 else 1) *
  (if (mask / 128) % 2 = 1 then 257 else 1)

private def maskB (mask : ℕ) : ℕ :=
  (if mask % 2 = 1 then 1 else 0) +
  (if (mask / 2) % 2 = 1 then 2 else 0) +
  (if (mask / 4) % 2 = 1 then 3 else 0) +
  (if (mask / 8) % 2 = 1 then 4 else 0) +
  (if (mask / 16) % 2 = 1 then 5 else 0) +
  (if (mask / 32) % 2 = 1 then 6 else 0) +
  (if (mask / 64) % 2 = 1 then 7 else 0) +
  (if (mask / 128) % 2 = 1 then 8 else 0)

private def maskLogLo (mask : ℕ) : ℕ :=
  (if mask % 2 = 1 then 40546510810816438197801311546434913657199042346249419761401432414410067124891425126775242781731340124596854804538718000868248399017238926402013111913220144867243398 else 0) +
  (if (mask / 2) % 2 = 1 then 22314355131420975576629509030983450337460108554800721367128787248739174376826833341840722410034223571596334098057419143235296475780841508556827511419355380369072366 else 0) +
  (if (mask / 4) % 2 = 1 then 11778303565638345453879410947052170506848071256473314110734863879480772052813378692964152863820811494993561507020367428367944774458664797100759148662932693541414216 else 0) +
  (if (mask / 8) % 2 = 1 then 6062462181643484258060613204042026328620247514472377081451769990871808792215241848864156005182819735034233796490431435665551189891421613616907155920171742353700242 else 0) +
  (if (mask / 16) % 2 = 1 then 3077165866675368837102820759677216409169673995889035634986199530109980728337210191935382783427344249267834985124243559619597220573565443124475050339300566600116634 else 0) +
  (if (mask / 32) % 2 = 1 then 1550418653596525415085404604244683587786849286719331360761334517728192321389965039452857955515697431721560899105417012914303830676247987126286022462554770775151094 else 0) +
  (if (mask / 64) % 2 = 1 then 778214044205494894746290006113676367812580218251808808161953210659811330373239617016446392279856289146534229005985715432891295753408954240540373585437351125917652 else 0) +
  (if (mask / 128) % 2 = 1 then 389864041565732301393734309584290701072375410490280507767975026998720886379855166782992395328728090297831952603627873683519766134568631796018842738300210976337624 else 0)

private def maskLogHi (mask : ℕ) : ℕ :=
  (if mask % 2 = 1 then 40546510810816438197801311546434913657199042346249419761401432414410067124891425126775242781731340124596854804538718000868248399017238926402013111913220144867243643 else 0) +
  (if (mask / 2) % 2 = 1 then 22314355131420975576629509030983450337460108554800721367128787248739174376826833341840722410034223571596334098057419143235296475780841508556827511419355380369072545 else 0) +
  (if (mask / 4) % 2 = 1 then 11778303565638345453879410947052170506848071256473314110734863879480772052813378692964152863820811494993561507020367428367944774458664797100759148662932693541414359 else 0) +
  (if (mask / 8) % 2 = 1 then 6062462181643484258060613204042026328620247514472377081451769990871808792215241848864156005182819735034233796490431435665551189891421613616907155920171742353700355 else 0) +
  (if (mask / 16) % 2 = 1 then 3077165866675368837102820759677216409169673995889035634986199530109980728337210191935382783427344249267834985124243559619597220573565443124475050339300566600116735 else 0) +
  (if (mask / 32) % 2 = 1 then 1550418653596525415085404604244683587786849286719331360761334517728192321389965039452857955515697431721560899105417012914303830676247987126286022462554770775151175 else 0) +
  (if (mask / 64) % 2 = 1 then 778214044205494894746290006113676367812580218251808808161953210659811330373239617016446392279856289146534229005985715432891295753408954240540373585437351125917729 else 0) +
  (if (mask / 128) % 2 = 1 then 389864041565732301393734309584290701072375410490280507767975026998720886379855166782992395328728090297831952603627873683519766134568631796018842738300210976337695 else 0)

private lemma maskA_pos (mask : ℕ) : 0 < maskA mask := by
  unfold maskA; split_ifs <;> positivity

private lemma maskLog_spec (mask : ℕ) :
    (maskLogLo mask : ℝ) ≤ (S : ℝ) * Real.log ((maskA mask : ℝ) / ((2 : ℝ) ^ maskB mask)) ∧
    (S : ℝ) * Real.log ((maskA mask : ℝ) / ((2 : ℝ) ^ maskB mask)) ≤ (maskLogHi mask : ℝ) := by
  have hstep : ∀ (c : Prop) [Decidable c] (a d lo hi : ℕ),
      ((lo : ℝ) ≤ (S : ℝ) * Real.log ((a : ℝ) / (d : ℝ)) ∧
        (S : ℝ) * Real.log ((a : ℝ) / (d : ℝ)) ≤ (hi : ℝ)) →
      ((if c then lo else 0 : ℕ) : ℝ) ≤
        (S : ℝ) * Real.log (((if c then a else 1 : ℕ) : ℝ) / ((if c then d else 1 : ℕ) : ℝ)) ∧
      (S : ℝ) * Real.log (((if c then a else 1 : ℕ) : ℝ) / ((if c then d else 1 : ℕ) : ℝ)) ≤
        ((if c then hi else 0 : ℕ) : ℝ) := by
    intro c _ a d lo hi hb
    by_cases hc : c <;> simp [hc, hb]
  have h1 := hstep (mask % 2 = 1) 3 2 40546510810816438197801311546434913657199042346249419761401432414410067124891425126775242781731340124596854804538718000868248399017238926402013111913220144867243398 40546510810816438197801311546434913657199042346249419761401432414410067124891425126775242781731340124596854804538718000868248399017238926402013111913220144867243643 logStep_1_bounds
  have h2 := hstep ((mask / 2) % 2 = 1) 5 4 22314355131420975576629509030983450337460108554800721367128787248739174376826833341840722410034223571596334098057419143235296475780841508556827511419355380369072366 22314355131420975576629509030983450337460108554800721367128787248739174376826833341840722410034223571596334098057419143235296475780841508556827511419355380369072545 logStep_2_bounds
  have h3 := hstep ((mask / 4) % 2 = 1) 9 8 11778303565638345453879410947052170506848071256473314110734863879480772052813378692964152863820811494993561507020367428367944774458664797100759148662932693541414216 11778303565638345453879410947052170506848071256473314110734863879480772052813378692964152863820811494993561507020367428367944774458664797100759148662932693541414359 logStep_3_bounds
  have h4 := hstep ((mask / 8) % 2 = 1) 17 16 6062462181643484258060613204042026328620247514472377081451769990871808792215241848864156005182819735034233796490431435665551189891421613616907155920171742353700242 6062462181643484258060613204042026328620247514472377081451769990871808792215241848864156005182819735034233796490431435665551189891421613616907155920171742353700355 logStep_4_bounds
  have h5 := hstep ((mask / 16) % 2 = 1) 33 32 3077165866675368837102820759677216409169673995889035634986199530109980728337210191935382783427344249267834985124243559619597220573565443124475050339300566600116634 3077165866675368837102820759677216409169673995889035634986199530109980728337210191935382783427344249267834985124243559619597220573565443124475050339300566600116735 logStep_5_bounds
  have h6 := hstep ((mask / 32) % 2 = 1) 65 64 1550418653596525415085404604244683587786849286719331360761334517728192321389965039452857955515697431721560899105417012914303830676247987126286022462554770775151094 1550418653596525415085404604244683587786849286719331360761334517728192321389965039452857955515697431721560899105417012914303830676247987126286022462554770775151175 logStep_6_bounds
  have h7 := hstep ((mask / 64) % 2 = 1) 129 128 778214044205494894746290006113676367812580218251808808161953210659811330373239617016446392279856289146534229005985715432891295753408954240540373585437351125917652 778214044205494894746290006113676367812580218251808808161953210659811330373239617016446392279856289146534229005985715432891295753408954240540373585437351125917729 logStep_7_bounds
  have h8 := hstep ((mask / 128) % 2 = 1) 257 256 389864041565732301393734309584290701072375410490280507767975026998720886379855166782992395328728090297831952603627873683519766134568631796018842738300210976337624 389864041565732301393734309584290701072375410490280507767975026998720886379855166782992395328728090297831952603627873683519766134568631796018842738300210976337695 logStep_8_bounds
  have hp : ∀ (x : ℕ) (k : ℕ), (2 : ℝ) ^ (if x = 1 then k else 0) = ((if x = 1 then 2 ^ k else 1 : ℕ) : ℝ) := by
    intro x k; split_ifs <;> simp
  have hpos_r : ∀ (c : Prop) [Decidable c] (a d : ℕ), 0 < a → 0 < d →
      (0 : ℝ) < (((if c then a else 1 : ℕ) : ℝ) / ((if c then d else 1 : ℕ) : ℝ)) := by
    intro c _ a d ha hd; split_ifs <;> positivity
  set r1 : ℝ := ((if mask % 2 = 1 then 3 else 1 : ℕ) : ℝ) / ((if mask % 2 = 1 then 2 else 1 : ℕ) : ℝ)
  set r2 : ℝ := ((if (mask / 2) % 2 = 1 then 5 else 1 : ℕ) : ℝ) / ((if (mask / 2) % 2 = 1 then 4 else 1 : ℕ) : ℝ)
  set r3 : ℝ := ((if (mask / 4) % 2 = 1 then 9 else 1 : ℕ) : ℝ) / ((if (mask / 4) % 2 = 1 then 8 else 1 : ℕ) : ℝ)
  set r4 : ℝ := ((if (mask / 8) % 2 = 1 then 17 else 1 : ℕ) : ℝ) / ((if (mask / 8) % 2 = 1 then 16 else 1 : ℕ) : ℝ)
  set r5 : ℝ := ((if (mask / 16) % 2 = 1 then 33 else 1 : ℕ) : ℝ) / ((if (mask / 16) % 2 = 1 then 32 else 1 : ℕ) : ℝ)
  set r6 : ℝ := ((if (mask / 32) % 2 = 1 then 65 else 1 : ℕ) : ℝ) / ((if (mask / 32) % 2 = 1 then 64 else 1 : ℕ) : ℝ)
  set r7 : ℝ := ((if (mask / 64) % 2 = 1 then 129 else 1 : ℕ) : ℝ) / ((if (mask / 64) % 2 = 1 then 128 else 1 : ℕ) : ℝ)
  set r8 : ℝ := ((if (mask / 128) % 2 = 1 then 257 else 1 : ℕ) : ℝ) / ((if (mask / 128) % 2 = 1 then 256 else 1 : ℕ) : ℝ)
  have hr1 : 0 < r1 := hpos_r _ 3 2 (by decide) (by decide)
  have hr2 : 0 < r2 := hpos_r _ 5 4 (by decide) (by decide)
  have hr3 : 0 < r3 := hpos_r _ 9 8 (by decide) (by decide)
  have hr4 : 0 < r4 := hpos_r _ 17 16 (by decide) (by decide)
  have hr5 : 0 < r5 := hpos_r _ 33 32 (by decide) (by decide)
  have hr6 : 0 < r6 := hpos_r _ 65 64 (by decide) (by decide)
  have hr7 : 0 < r7 := hpos_r _ 129 128 (by decide) (by decide)
  have hr8 : 0 < r8 := hpos_r _ 257 256 (by decide) (by decide)
  have hdiv_eq : (maskA mask : ℝ) / ((2 : ℝ) ^ maskB mask) = r1 * r2 * r3 * r4 * r5 * r6 * r7 * r8 := by
    unfold maskA maskB
    dsimp only [r1, r2, r3, r4, r5, r6, r7, r8]
    simp only [pow_add, hp, Nat.cast_mul,
      show (2 ^ 1 : ℕ) = 2 by decide, show (2 ^ 2 : ℕ) = 4 by decide,
      show (2 ^ 3 : ℕ) = 8 by decide, show (2 ^ 4 : ℕ) = 16 by decide,
      show (2 ^ 5 : ℕ) = 32 by decide, show (2 ^ 6 : ℕ) = 64 by decide,
      show (2 ^ 7 : ℕ) = 128 by decide, show (2 ^ 8 : ℕ) = 256 by decide,
      div_eq_mul_inv, mul_inv]
    ring
  rw [hdiv_eq]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [mul_add]
  unfold maskLogLo maskLogHi
  simp only [Nat.cast_add]
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]

private def evalLogNatOk (u e mask : ℕ) : Bool :=
  let A := maskA mask
  let B := maskB mask
  let lhs := u * 2 ^ B
  let rhs := A * 2 ^ e
  let p := if lhs ≥ rhs then lhs - rhs else rhs - lhs
  let q := lhs + rhs
  decide (0 < u ∧ 1000 * p ≤ q)

private def evalLogNat (u e mask : ℕ) : ℤ × ℤ :=
  let A := maskA mask
  let B := maskB mask
  let lhs := u * 2 ^ B
  let rhs := A * 2 ^ e
  let mlo : ℤ := (e : ℤ) * 69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072580 + (maskLogLo mask : ℤ)
  let mhi : ℤ := (e : ℤ) * 69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072931 + (maskLogHi mask : ℤ)
  if lhs ≥ rhs then
    let st := logLoop (lhs - rhs) (lhs + rhs) 28
    (mlo + (2 * st.2.2.1 : ℕ), mhi + (2 * st.2.2.2 + 1 : ℕ))
  else
    let st := logLoop (rhs - lhs) (lhs + rhs) 28
    (mlo - (2 * st.2.2.2 + 1 : ℕ), mhi - (2 * st.2.2.1 : ℕ))

private lemma evalLogNat_spec (u e mask : ℕ) (hok : evalLogNatOk u e mask = true) :
    ((evalLogNat u e mask).1 : ℝ) ≤ (S : ℝ) * Real.log (u : ℝ) ∧
    (S : ℝ) * Real.log (u : ℝ) ≤ ((evalLogNat u e mask).2 : ℝ) := by
  unfold evalLogNatOk at hok
  dsimp only at hok
  obtain ⟨hu, h1000⟩ := of_decide_eq_true hok
  set A := maskA mask
  set B := maskB mask
  set lhs := u * 2 ^ B
  set rhs := A * 2 ^ e
  have hApos : 0 < A := maskA_pos mask
  have hlhs_pos : 0 < lhs := Nat.mul_pos hu (by positivity)
  have hrhs_pos : 0 < rhs := Nat.mul_pos hApos (by positivity)
  have hq_pos : 0 < lhs + rhs := by omega
  obtain ⟨h2lo, h2hi⟩ := log2_bounds
  obtain ⟨hmlo, hmhi⟩ := maskLog_spec mask
  change (maskLogLo mask : ℝ) ≤ (S : ℝ) * Real.log ((A : ℝ) / (2 : ℝ) ^ B) at hmlo
  change (S : ℝ) * Real.log ((A : ℝ) / (2 : ℝ) ^ B) ≤ (maskLogHi mask : ℝ) at hmhi
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hAR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hApos
  have hbase : (u : ℝ) = (2 : ℝ) ^ e * ((A : ℝ) / (2 : ℝ) ^ B) * ((lhs : ℝ) / (rhs : ℝ)) := by
    dsimp only [lhs, rhs]
    push_cast
    field_simp [hAR.ne']
  have hlog_base : Real.log (u : ℝ) = (e : ℝ) * Real.log 2 + Real.log ((A : ℝ) / (2 : ℝ) ^ B) +
      Real.log ((lhs : ℝ) / (rhs : ℝ)) := by
    conv_lhs => rw [hbase]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
  have he_nn : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  have hmul2_lo : (e : ℝ) * 69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072580 ≤ (S : ℝ) * ((e : ℝ) * Real.log 2) := by
    have h := mul_le_mul_of_nonneg_left h2lo he_nn
    linarith only [h, show (S : ℝ) * ((e : ℝ) * Real.log 2) = (e : ℝ) * ((S : ℝ) * Real.log 2) by ring]
  have hmul2_hi : (S : ℝ) * ((e : ℝ) * Real.log 2) ≤ (e : ℝ) * 69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072931 := by
    have h := mul_le_mul_of_nonneg_left h2hi he_nn
    linarith only [h, show (S : ℝ) * ((e : ℝ) * Real.log 2) = (e : ℝ) * ((S : ℝ) * Real.log 2) by ring]
  unfold evalLogNat
  dsimp only
  change _ ≤ _ ∧ _ ≤ _
  by_cases hge : lhs ≥ rhs
  · rw [if_pos hge] at h1000 ⊢
    have hp_lt : lhs - rhs < lhs + rhs := by omega
    have hrem := log_rem_of_1000 (lhs - rhs) (lhs + rhs) hq_pos h1000
    have hlb := log_div_nat_bounds (lhs - rhs) (lhs + rhs) 28 hq_pos hp_lt (by decide) hrem
    dsimp only at hlb
    have hrat : (1 + ((lhs - rhs : ℕ) : ℝ) / ((lhs + rhs : ℕ) : ℝ)) /
        (1 - ((lhs - rhs : ℕ) : ℝ) / ((lhs + rhs : ℕ) : ℝ)) = (lhs : ℝ) / (rhs : ℝ) := by
      have hsub : ((lhs - rhs : ℕ) : ℝ) = (lhs : ℝ) - (rhs : ℝ) := Nat.cast_sub hge
      have hadd : ((lhs + rhs : ℕ) : ℝ) = (lhs : ℝ) + (rhs : ℝ) := Nat.cast_add lhs rhs
      rw [hsub, hadd]
      have h1 : (lhs : ℝ) + (rhs : ℝ) ≠ 0 := by positivity
      have hnum : (1 : ℝ) + ((lhs : ℝ) - (rhs : ℝ)) / ((lhs : ℝ) + (rhs : ℝ)) =
          2 * (lhs : ℝ) / ((lhs : ℝ) + (rhs : ℝ)) := by field_simp [h1]; ring
      have hden : (1 : ℝ) - ((lhs : ℝ) - (rhs : ℝ)) / ((lhs : ℝ) + (rhs : ℝ)) =
          2 * (rhs : ℝ) / ((lhs : ℝ) + (rhs : ℝ)) := by field_simp [h1]; ring
      rw [hnum, hden, div_div_div_cancel_right₀ h1, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hrat] at hlb
    change (((e : ℤ) * 69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072580 + (maskLogLo mask : ℤ) + ((2 * (logLoop (lhs - rhs) (lhs + rhs) 28).2.2.1 : ℕ) : ℤ) : ℤ) : ℝ) ≤ (S : ℝ) * Real.log (u : ℝ) ∧
      (S : ℝ) * Real.log (u : ℝ) ≤ (((e : ℤ) * 69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072931 + (maskLogHi mask : ℤ) + ((2 * (logLoop (lhs - rhs) (lhs + rhs) 28).2.2.2 + 1 : ℕ) : ℤ) : ℤ) : ℝ)
    rw [hlog_base, mul_add, mul_add]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    constructor <;> linarith only [hmul2_lo, hmul2_hi, hmlo, hmhi, hlb.1, hlb.2]
  · rw [if_neg hge] at h1000 ⊢
    have hlt : lhs ≤ rhs := by omega
    have hp_lt : rhs - lhs < lhs + rhs := by omega
    have hrem := log_rem_of_1000 (rhs - lhs) (lhs + rhs) hq_pos h1000
    have hlb := log_div_nat_bounds (rhs - lhs) (lhs + rhs) 28 hq_pos hp_lt (by decide) hrem
    dsimp only at hlb
    have hrat : (1 + ((rhs - lhs : ℕ) : ℝ) / ((lhs + rhs : ℕ) : ℝ)) /
        (1 - ((rhs - lhs : ℕ) : ℝ) / ((lhs + rhs : ℕ) : ℝ)) = (rhs : ℝ) / (lhs : ℝ) := by
      have hsub : ((rhs - lhs : ℕ) : ℝ) = (rhs : ℝ) - (lhs : ℝ) := Nat.cast_sub hlt
      have hadd : ((lhs + rhs : ℕ) : ℝ) = (lhs : ℝ) + (rhs : ℝ) := Nat.cast_add lhs rhs
      rw [hsub, hadd]
      have h1 : (lhs : ℝ) + (rhs : ℝ) ≠ 0 := by positivity
      have hnum : (1 : ℝ) + ((rhs : ℝ) - (lhs : ℝ)) / ((lhs : ℝ) + (rhs : ℝ)) =
          2 * (rhs : ℝ) / ((lhs : ℝ) + (rhs : ℝ)) := by field_simp [h1]; ring
      have hden : (1 : ℝ) - ((rhs : ℝ) - (lhs : ℝ)) / ((lhs : ℝ) + (rhs : ℝ)) =
          2 * (lhs : ℝ) / ((lhs : ℝ) + (rhs : ℝ)) := by field_simp [h1]; ring
      rw [hnum, hden, div_div_div_cancel_right₀ h1, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hrat] at hlb
    have hinv : Real.log ((lhs : ℝ) / (rhs : ℝ)) = -Real.log ((rhs : ℝ) / (lhs : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    change (((e : ℤ) * 69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072580 + (maskLogLo mask : ℤ) - ((2 * (logLoop (rhs - lhs) (lhs + rhs) 28).2.2.2 + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤ (S : ℝ) * Real.log (u : ℝ) ∧
      (S : ℝ) * Real.log (u : ℝ) ≤ (((e : ℤ) * 69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072931 + (maskLogHi mask : ℤ) - ((2 * (logLoop (rhs - lhs) (lhs + rhs) 28).2.2.1 : ℕ) : ℤ) : ℤ) : ℝ)
    rw [hlog_base, hinv, mul_add, mul_add, mul_neg]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    constructor <;> linarith only [hmul2_lo, hmul2_hi, hmlo, hmhi, hlb.1, hlb.2]

private theorem log1001_ok : evalLogNatOk 1001 9 211 = true := by
  dsimp -iota only [evalLogNatOk, maskA, maskB]; decide +kernel

private theorem log1001_eval : evalLogNat 1001 9 211 = (690875477931522058522078376297362763426405952827948548009700336973161815398971616026228787003099580717703561218675186106551147590826016125232952860293730659274314385, 690875477931522058522078376297362763426405952827948548009700336973161815398971616026228787003099580717703561218675186106551147590826016125232952860293730659274318280) := by
  dsimp -iota only [evalLogNat, maskA, maskB, maskLogLo, maskLogHi, logLoop, S]; decide +kernel

private theorem phaseConst_bounds :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    (30164032046753319788753165779689654065989977394376523694074400538306058143950295339989822697279501194234402730847886269652446822727370439535956941921167566649153487 : ℝ) ≤ (S : ℝ) * c ∧ (S : ℝ) * c ≤ (30164032046753319788753165779689654065989977394376523694074400538306058143950295339989822697279501194234402730847886269652446822727370439535956941921167566649180691 : ℝ) := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  have hsplit := ArctanR2H2Phase.phaseConst_eq_sub_tsum 500
  dsimp only at hsplit
  have hc_eq : (S : ℝ) * c = (S : ℝ) * angleSum 500 - (S : ℝ) * Real.log ((500 : ℝ) + 1 / 2) -
      (S : ℝ) * ∑' k : ℕ, d (1 / (((500 + k : ℕ) : ℝ) + 1)) := by
    have := congrArg ((S : ℝ) * ·) hsplit
    dsimp only [c]; linarith only [this]
  obtain ⟨hang_lo, hang_hi⟩ := angleSum_500_bounds
  obtain ⟨htail_lo, htail_hi⟩ := tail_500_bounds
  obtain ⟨htT_lo, htT_hi⟩ := teleT_500_bounds
  have hl1001 := evalLogNat_spec 1001 9 211 log1001_ok
  rw [log1001_eval] at hl1001
  obtain ⟨h2lo, h2hi⟩ := log2_bounds
  have hlog500 : Real.log ((500 : ℝ) + 1 / 2) = Real.log (1001 : ℝ) - Real.log 2 := by
    rw [show ((500 : ℝ) + 1 / 2) = (1001 : ℝ) / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  have herr : (S : ℝ) * ((1770676692629489121236424934175831212320367141000455343844 : ℝ) / (500 : ℝ) ^ 82) ≤ (1 : ℝ) := by
    have hnat : S * 1770676692629489121236424934175831212320367141000455343844 ≤ 1 * 500 ^ 82 := by
      dsimp only [S]; decide +kernel
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact_mod_cast hnat
  have hSnn : (0 : ℝ) ≤ (S : ℝ) := by positivity
  have htail_lo' := mul_le_mul_of_nonneg_left htail_lo hSnn
  have htail_hi' := mul_le_mul_of_nonneg_left htail_hi hSnn
  rw [mul_add] at htail_hi'
  change (30164032046753319788753165779689654065989977394376523694074400538306058143950295339989822697279501194234402730847886269652446822727370439535956941921167566649153487 : ℝ) ≤ (S : ℝ) * c ∧
    (S : ℝ) * c ≤ (30164032046753319788753165779689654065989977394376523694074400538306058143950295339989822697279501194234402730847886269652446822727370439535956941921167566649180691 : ℝ)
  rw [hc_eq, hlog500, mul_sub]
  dsimp only [d] at htail_lo' htail_hi' ⊢
  norm_num at hl1001
  constructor <;> linarith only [hang_lo, hang_hi, hl1001.1, hl1001.2, h2lo, h2hi,
    htT_lo, htT_hi, htail_lo', htail_hi', herr]

-- Section 5: Chunked straddle certificate for 114 <= k <= 226

private def checkRow (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let k := row.1
  let l := row.2.1
  let e1 := row.2.2.1
  let mask1 := row.2.2.2.1
  let e2 := row.2.2.2.2.1
  let mask2 := row.2.2.2.2.2
  if evalLogNatOk (2 * l + 1) e1 mask1 && evalLogNatOk (2 * l + 3) e2 mask2 then
    let lhi : ℤ := (evalLogNat (2 * l + 1) e1 mask1).2 - 69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072580
    let rlo : ℤ := (evalLogNat (2 * l + 3) e2 mask2).1 - 69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072931
    let eps : ℤ := (S / (3 * l * l) + 1 : ℕ)
    decide (1 ≤ l ∧
      2 * (lhi + eps + 30164032046753319788753165779689654065989977394376523694074400538306058143950295339989822697279501194234402730847886269652446822727370439535956941921167566649180691) < (k : ℤ) * 314159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808651328230664709384460955058223172535940812848111745027360 ∧
      (k : ℤ) * 314159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808651328230664709384460955058223172535940812848111745029476 < 2 * (rlo + 30164032046753319788753165779689654065989977394376523694074400538306058143950295339989822697279501194234402730847886269652446822727370439535956941921167566649153487))
  else false

private def certChunk_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (114, 434962125550144731542763123360416130060189240695094767376537048225922285519557, 258, 61, 258, 61),
  (115, 2092375466535582694780537108758297547619619804190481393198173146159768476254035, 261, 132, 261, 132),
  (116, 10065324854256245638852507920535544838779809064118268929694569710086578627577682, 263, 106, 263, 106),
  (117, 48419017543468044380353796682583641905653670935248775453001440626123907227570302, 265, 105, 265, 105),
  (118, 232918588701417572986492888665694635275770567049565882224216933378670174516547592, 267, 51, 267, 51),
  (119, 1120449602554541153979379641279867582962477765849714832181101825345315440474364708, 270, 180, 270, 180),
  (120, 5389897469600238316197033906321353452644730656993520624929676545337867333710856621, 272, 198, 272, 198),
  (121, 25927979863234330507783635219384781655103000754611751092370979182137889160238281652, 274, 197, 274, 197),
  (122, 124725960666213858831181885006416363882996497715985927638863248025587435777317150286, 277, 224, 277, 224),
  (123, 599991412603995910759507975654763410866324225928834938457165225689360124166062214723, 279, 156, 279, 156),
  (124, 2886245119104971929747984386759459240155850297194076323108751494390044380579026708744, 281, 118, 281, 118),
  (125, 13884216861376114817416581648396815282881776098330444513920875221896978800430425360834, 283, 245, 283, 245),
  (126, 66789711164067547733541363852680765011234176555307674861112875086260580161715734679979, 286, 200, 286, 200),
  (127, 321290394835955965405069497393487265984204695501024588719874724250186510623625199716726, 288, 146, 288, 146),
  (128, 1545560177079793196799624715377010250952464551616413909955695920330496372165853300439498, 290, 145, 290, 145)
]
private theorem certChunk_0_ok : certChunk_0.all checkRow = true := by
  dsimp -iota only [certChunk_0, checkRow, evalLogNatOk, evalLogNat, maskA, maskB, maskLogLo, maskLogHi, logLoop, S]
  decide +kernel

private def certChunk_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (129, 7434882272763148703859659604194138768051651484574862494898602633584083472901810614811212, 292, 221, 292, 221),
  (130, 35765333003267392847752242737518711100708029919864624314364633656923517616582889011743809, 295, 4, 295, 4),
  (131, 172048325434911382808934523768301025129231665597199882999083150757416816855832964645564426, 297, 42, 297, 42),
  (132, 827634577937607005086855680988809290120399262197788685438734113001420746206474792087251391, 299, 169, 299, 169),
  (133, 3981317416873663959238660272183214142242698855496987948158864310605242392638154499524759622, 301, 211, 301, 211),
  (134, 19152037380314162152981438828457304434177908215116699095174985606717315735196113907667640352, 304, 212, 304, 212),
  (135, 92130442617404185321337048669400201763114549885253959437313696854090490895658482191491916519, 306, 134, 306, 134),
  (136, 443191410309349103105794551431231224952503613168519760598024307023516200880767449293173573515, 308, 69, 308, 69),
  (137, 2131962254731258224647271999496223858419282267774910026546104066831523399165655424867125000769, 311, 96, 311, 96),
  (138, 10255756203456608960615506326233770126698458042153664117178841956045882688508166764346954733120, 313, 236, 313, 236),
  (139, 49335083241423106445680896713666530111255984664672926574758915472601721378924762393855251225400, 315, 182, 315, 182),
  (140, 237325302020908636846287966694784085031559549658718783444992733595898773876642641571159125278455, 317, 181, 317, 181),
  (141, 1141647997302351657787225130401959346532312127963827659977784276684250094720874093556303011503862, 320, 72, 320, 72),
  (142, 5491871868047355454754248272548080960650366859057110205822714036106437405142332840231092861128334, 322, 226, 322, 226),
  (143, 26418525400401735783380232251170715865502847740622253508321010903548582206819339423578309314641441, 324, 158, 324, 158)
]
private theorem certChunk_1_ok : certChunk_1.all checkRow = true := by
  dsimp -iota only [certChunk_1, checkRow, evalLogNatOk, evalLogNat, maskA, maskB, maskLogLo, maskLogHi, logLoop, S]
  decide +kernel

private def certChunk_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (144, 127085718877091160129121445262873220968390792039377154065221873885240416369642902518933806529858084, 326, 157, 326, 157),
  (145, 611342976101968435104077362484037912067889209989822369405595544004161744205113018758476610082154615, 329, 184, 329, 184),
  (146, 2940851558550560684584009807870106326963965955116107958352236482267886802916595562911661793980524455, 331, 202, 331, 202),
  (147, 14146899903184173680055934726174370533428342262894832737546195965392140155993920680277520777538646610, 333, 41, 333, 41),
  (148, 68053341995048390703250601194362858372271827344007996327185932379108259247567942353287006623537395581, 335, 147, 335, 147),
  (149, 327369062366279761838781933289404776110895180470685956477138692249082744569908900671666556782237578436, 338, 84, 338, 84),
  (150, 1574801469740824335383191323800066525362859243398216290895839671816775875336590652099838538905962264934, 340, 6, 340, 6),
  (151, 7575546849699227133770049951743941595133781533580752107459897295297957903539044413670773611995561342282, 342, 249, 342, 249),
  (152, 36441996768921458622953748434833743336028061899768821722102409530573670707786041724064936712912298443097, 345, 32, 345, 32),
  (153, 175303401174109105611946302516266243217880009496351125982694974025910102962398088590915359840382022157661, 347, 108, 347, 108),
  (154, 843293046154346722731778675532042219607413399750105075166708852938796572196286185894824109018120253761803, 349, 54, 349, 54),
  (155, 4056642124050855236532350808360524950065268384944290126416004572389491818084119407078018165755734850746934, 351, 53, 351, 53),
  (156, 19514385180417879275107568020324191504605468611640351602824786882562778143910409946339237711139988482198847, 354, 8, 354, 8),
  (157, 93873508513845671239930626582530567003461444837111956804635236550829464276265872538372396114371994710689833, 356, 98, 356, 98),
  (158, 451576389377712965159505858776217870484070490770233901895585653915192901183901977946210009310498136767401529, 358, 30, 358, 30)
]
private theorem certChunk_2_ok : certChunk_2.all checkRow = true := by
  dsimp -iota only [certChunk_2, checkRow, evalLogNatOk, evalLogNat, maskA, maskB, maskLogLo, maskLogHi, logLoop, S]
  decide +kernel

private def certChunk_3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (159, 2172298006879490510090842395069153067637971458045491196870226273617480078916902455942652305204201058140664913, 360, 29, 360, 29),
  (160, 10449790426809904961838551072061820946868872558539437936407097198046834386911104223603141875779861098558943372, 363, 56, 363, 56),
  (161, 50268480483997315866741334850893053061983493461121245301832836989148143472004467528909097178624857607899668011, 365, 74, 365, 74),
  (162, 241815388343767300811015079678679506040201595611007739557489934149117280349368073496367085041255153445194382287, 367, 73, 367, 73),
  (163, 1163247455997045149991554471850421964349141157572829296705815722942749872280690313828467129272060235783834855926, 369, 19, 369, 19),
  (164, 5595775575539273898244624724417471988658303592670304938494895838593429928314520807798938304996499227770585021461, 372, 148, 372, 148),
  (165, 26918351835090049604632605948667978706316838698621875668348103292362251805439345871231580483670629567584570184540, 374, 186, 374, 186),
  (166, 129490122635567849392772901093265106030630738387469013359570822922793281631454369853428457515457799792538704158048, 376, 121, 376, 121),
  (167, 622909305996828627212832607954710078790121911093791970706463813363377394525162379753272802247042077495644504117596, 379, 192, 379, 192),
  (168, 2996491126890568992697381965182058721663712264349612804770976983328880641413634778107228650238867431573482677808728, 381, 172, 381, 172),
  (169, 14414552788170459544654214087701142187270007190056206533685418606494323083621776407255353452217410106401193385978924, 383, 86, 383, 86),
  (170, 69340880144225039620728011922495982670958438228185547159653582145255888740267411661806313684989165950324696655069999, 385, 213, 385, 213),
  (171, 333562735510024024164300870644701672523182273483300547795625111358361566384959533976270892152698610481875704133175548, 388, 240, 388, 240),
  (172, 1604595994303898670427658773546949816843577562061809852614445046639991109100763990149077250499805967701093340157275074, 390, 162, 390, 162),
  (173, 7718872736186512799370997746911629145966310977006405622526790311703470209659772330574663438088969048882370820250892537, 392, 161, 392, 161)
]
private theorem certChunk_3_ok : certChunk_3.all checkRow = true := by
  dsimp -iota only [certChunk_3, checkRow, evalLogNatOk, evalLogNat, maskA, maskB, maskLogLo, maskLogHi, logLoop, S]
  decide +kernel

private def certChunk_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (174, 37131462703975353856717993520064860211988059781557095109035478831398246450896748002403083130364721995461405467824708974, 394, 237, 394, 237),
  (175, 178620061459631994796655558007915429937081720773915639973744891507360876771079475416373504254312809575341642836477950276, 397, 216, 397, 216),
  (176, 859247765438200666124340383175494537119877856158754992507985653441716625349948939463445686567621495906900146379584428904, 399, 138, 399, 138),
  (177, 4133391940285486345119345333539321540844448561080979561244360296152850860162083692398439411428036197364096557692174867840, 401, 137, 401, 137),
  (178, 19883588435407819557768981355361518238352180663407895196960623746975000243485510584045136762001177659934129560665110160527, 403, 227, 403, 227),
  (179, 95649552420953562070634733797649743585578605694779234570110752430483980785629982130178582927834544519237488167421736607923, 406, 228, 406, 228),
  (180, 460120008420456802146036776798317059960686915354407203125579457998085498495730961107527639875886371112363611749153306517468, 408, 58, 408, 58),
  (181, 2213396893036194587835600456191041288650731666133890526052106047558876642721681472026413109431591338838642777953213471836514, 410, 185, 410, 185),
  (182, 10647495689049599940972943248471393970133536334499650367737532178298454325507631923013448411945809070085579368657407182997824, 413, 64, 413, 64),
  (183, 51219537176099191804165720590897259939690052004752730587438897872027976182270414336556849884689272971197361563709234634253336, 415, 204, 415, 204),
  (184, 246390425049139103815730637842583164570606158685227478354751217504220959613923480173514312551580205661039122162404384634131512, 417, 150, 417, 150),
  (185, 1185255566585322452092935270691011042086317556883673841054804057108357815273696596129503397388561042403401931169354110961781992, 419, 85, 419, 85),
  (186, 5701645093721965919160970662453976347607534695943450366232865797723639028659479110504728640347167036640415009948001477720993564, 422, 176, 422, 176),
  (187, 27427634757641589593398969348711517010908577220408095565656651816301791315388901243043892642793336621633915777786108722829203734, 424, 252, 424, 252),
  (188, 131940016615013961505288221271798772706104606334878489222881130838804947741209067645501424928483633908182144590606794208453682534, 426, 174, 426, 174)
]
private theorem certChunk_4_ok : certChunk_4.all checkRow = true := by
  dsimp -iota only [certChunk_4, checkRow, evalLogNatOk, evalLogNat, maskA, maskB, maskLogLo, maskLogHi, logLoop, S]
  decide +kernel

private def certChunk_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (189, 634694465570717343667823298120057052941283489763649231467790895604201819619364620547911276013992598025629226125795678036711081425, 428, 173, 428, 173),
  (190, 3053183370451827925146015836364945307336098493855931265820666793112743406209863090264216194756679333897764148925328597990452966912, 431, 152, 431, 152),
  (191, 14687269543498074234695657194481010070724992054098868414823049618399114067479356008780803506451991259143238110445860424456614324624, 433, 242, 433, 242),
  (192, 70652777927138792147758832910628985235041762290873727533989120579103658548009337211754047789171881620082953573420138492486954422114, 435, 9, 435, 9),
  (193, 339873590120869223883047669737562252531325761250997520125021788578532772566311094358494392493112623684595176116324378407664776579748, 437, 163, 437, 163),
  (194, 1634954217663930400302301666346170031899482892235537627654098760157930988728658709182147189786035054841978744600088459963296061368804, 440, 100, 440, 100),
  (195, 7864910282986239393193064432014098821610719868308176813574112641388862763378482745197342224123913686096345461016323242032397947660822, 442, 218, 442, 218),
  (196, 37833973019627107614047830042809719319856393884333476276714489238868932165429013915405908323658746469475504909879798212646617547203843, 444, 217, 444, 217),
  (197, 181999471442969585699822051128498903849333558116056682749975833939647508176642171869028399160707070238487654722926918663767146312768922, 447, 0, 447, 0),
  (198, 875504340724054643089653615962605356560728351113318782840203006411344669611171451485951009251641471537287759584371127028909952892246449, 449, 76, 449, 76),
  (199, 4211593827990047247158546859156854492762737201592767919519699200419440238068292231803494366695455356787950058410633932751411449070472262, 451, 22, 451, 22),
  (200, 20259776847359402221617670467525812359239534723896603094874331807883184894483761229534021785672556672958061153523941326468092759522585288, 453, 21, 453, 21),
  (201, 97459198267627926236526229155037777133025844618390119986436194372052989268495811144421807557057816603211604579554502283441085570558577945, 456, 48, 456, 48),
  (202, 468825268833441723805847383472602691249305193130006358240603852286887847989268382896761393980738979933476112449929370686870119609446374844, 458, 66, 458, 66),
  (203, 2255273351348271649312190310959399669881043926169395648867565811845520502792579107005209896501114904560329960319097693310707782705665599915, 460, 46, 460, 46)
]
private theorem certChunk_5_ok : certChunk_5.all checkRow = true := by
  dsimp -iota only [certChunk_5, checkRow, evalLogNatOk, evalLogNat, maskA, maskB, maskLogLo, maskLogHi, logLoop, S]
  decide +kernel

private def certChunk_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (204, 10848941444554785134379859300532878510027052918149560771745323966899596167955910363442246141153190538933416869225602628991662776652995100329, 462, 45, 462, 45),
  (205, 52188587426448361643325562309694847827682965215599037671456196735920645059040103652538033535522613164962231773065477524176668897399854441591, 465, 24, 465, 24),
  (206, 251052019359462596692198425398591754871883859955068135103021196742611784303972460233572724717949161242195527585140025718006408016524369131526, 467, 114, 467, 114),
  (207, 1207680060574370392842389164834001406713346433788171201384629298000713359023995127965912061522891930679458889792459248420251129280511383042265, 469, 113, 469, 113),
  (208, 5809517614835874528267271434523178630331315468328485427130334459514901642088523425262503668538221013932311900122998941971319058418689311768207, 471, 35, 471, 35),
  (209, 27946553080487754277729452897490606982399396277055366326608018410222759439134859241079953418550019744050625537990088999080941110211649542206698, 474, 164, 474, 164),
  (210, 134436261469633912601029689090896066924218114190311918214561326770251592442301194613163362745132704984677425420174329261332817840072841488114508, 476, 90, 476, 90),
  (211, 646702594981217761013467260427176769771742151907752867368014615944654805747039929366666941068796817325784939044855050767172954042634632333526190, 478, 89, 478, 89),
  (212, 3110948205368744984873356784341287395732425732279315089041302645009080230479110367773113679832220195713922442258555355277508586967019264992477541, 480, 11, 480, 11),
  (213, 14965145975281101308865312290571443615345585789822043371813962656851255930088440687780718760699979463560813968260109850518904097908070812984826043, 483, 140, 483, 140),
  (214, 71989496216934405429418226282902992950880300375869103194693452954957705989224253814393836244432024456725350154077448824494940006077967183543295744, 485, 102, 485, 102),
  (215, 346303843218653709611653030740006837894111226573540500801400577704619129793694880325577901232425166261108411784794841007487716337898553705712388566, 487, 229, 487, 229),
  (216, 1665886804744705052487747443587781773048615874421264173671571497851149582280417922455241023444056188563234951077596343747945385288450798952048011603, 490, 208, 490, 208),
  (217, 8013710793473046914555008554773288957988849046160865673752786568569422750203939255205229879295350584546810217093143884688181092794657649233225383618, 492, 130, 492, 130),
  (218, 38549774509599992803107001483263944979531246395735970885958033934876542868057748128904164472412380404839769369897948665544381706418827205456719075764, 494, 129, 494, 129)
]
private theorem certChunk_6_ok : certChunk_6.all checkRow = true := by
  dsimp -iota only [certChunk_6, checkRow, evalLogNatOk, evalLogNat, maskA, maskB, maskLogLo, maskLogHi, logLoop, S]
  decide +kernel

private def certChunk_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (219, 185442818319745446868463609081766153221496734376332120339143366637704867707204127890029990143610781899067135783110143453303622406450809993271758559871, 496, 205, 496, 205),
  (220, 892068482989602611179287680353503149850462346533095604520416947204669366107475078681854789395452648197331525638202112511156623629650116472709835863490, 499, 232, 499, 232),
  (221, 4291275259693557923116230948943907861656007116169447787657365269000149104500302741217331105316717971854412483498717731195322120383742862163603892862218, 501, 50, 501, 50),
  (222, 20643082572252075796906065278148026771527385928802671096362127316962079188545950920278442636142482070278923300570218933539624273027384788341157284580098, 503, 126, 503, 126),
  (223, 99303081787218660214252213780450744211495721319315183021346817174890341048327358638634370984459171323899193452611220842112749315025257032995775146673466, 505, 195, 505, 195),
  (224, 477695228797567732471432018989455868130491481323440324745819365799132529842227896321304271403346924748976245526861950776738906669141481502950247793907291, 508, 196, 508, 196),
  (225, 2297942093125768056003017775107899609757448563699857602078956530031068451547721590732640050174934513386882990879080518841828496207202764342550581702954203, 510, 26, 510, 26),
  (226, 11054198461749682932309223104971673508045057623713744928776022438990001624266223792700599034978003037840902284366987279837056458800947701739594030306236141, 512, 153, 512, 153)
]
private theorem certChunk_7_ok : certChunk_7.all checkRow = true := by
  dsimp -iota only [certChunk_7, checkRow, evalLogNatOk, evalLogNat, maskA, maskB, maskLogLo, maskLogHi, logLoop, S]
  decide +kernel

private def allCertRows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := certChunk_0 ++ certChunk_1 ++ certChunk_2 ++ certChunk_3 ++ certChunk_4 ++ certChunk_5 ++ certChunk_6 ++ certChunk_7

private theorem allCertRows_ok : allCertRows.all checkRow = true := by
  unfold allCertRows
  simp only [List.all_append, Bool.and_eq_true, certChunk_0_ok, certChunk_1_ok, certChunk_2_ok, certChunk_3_ok, certChunk_4_ok, certChunk_5_ok, certChunk_6_ok, certChunk_7_ok, and_self]

private theorem certTable_covers :
    ∀ k : ℕ, 114 ≤ k → k ≤ 226 → ∃ row ∈ allCertRows, row.1 = k := by
  have h : (List.range 113).all (fun i => allCertRows.any (fun row => row.1 == 114 + i)) = true := by
    decide +kernel
  intro k hk1 hk2
  have hi : k - 114 ∈ List.range 113 := List.mem_range.mpr (by omega)
  have hany := List.all_eq_true.mp h (k - 114) hi
  obtain ⟨row, hmem, heq⟩ := List.any_eq_true.mp hany
  exact ⟨row, hmem, by have := eq_of_beq heq; omega⟩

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

theorem exclude_window_512 : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hk1 hk2
  dsimp only
  intro hn256 _hodd hcubic
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  let t : ℝ := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
  let n : ℕ := ⌊t⌋₊
  change 2 ^ 256 ≤ n at hn256
  change |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)))| < 1 / (n : ℝ) ^ 3 at hcubic
  have hn_big : (2 ^ 256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn256
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hhalf_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  obtain ⟨hc_lo_t, hc_hi_t⟩ := abs_lt.mp hcubic
  have htlo : (n : ℝ) + 1 / 2 < t := by
    have h5 : 1 / (n : ℝ) ^ 3 < 5 / (24 * ((n : ℝ) + 1 / 2)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hn2 : (100 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_big]
      have hn3 : (n : ℝ) ^ 3 = (n : ℝ) * (n : ℝ) ^ 2 := by ring
      nlinarith only [hn_big, hn2, hn3]
    linarith only [hc_lo_t, h5]
  have hthi : t < (n : ℝ) + 1 / 2 + 1 / (3 * (n : ℝ)) := by
    have h5 : 5 / (24 * ((n : ℝ) + 1 / 2)) + 1 / (n : ℝ) ^ 3 < 1 / (3 * (n : ℝ)) := by
      have ha : 5 / (24 * ((n : ℝ) + 1 / 2)) ≤ 5 / (24 * (n : ℝ)) := by gcongr; linarith
      have hb : 1 / (n : ℝ) ^ 3 < 1 / (8 * (n : ℝ)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hn2 : (100 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_big]
        have hn3 : (n : ℝ) ^ 3 = (n : ℝ) * (n : ℝ) ^ 2 := by ring
        nlinarith only [hn_big, hn2, hn3]
      have hsum : 5 / (24 * (n : ℝ)) + 1 / (8 * (n : ℝ)) = 1 / (3 * (n : ℝ)) := by field_simp; ring
      linarith only [ha, hb, hsum]
    linarith only [hc_hi_t, h5]
  have hlogt : Real.log t = (k : ℝ) * (Real.pi / 2) - c := Real.log_exp _
  have hlo : Real.log ((n : ℝ) + 1 / 2) < (k : ℝ) * (Real.pi / 2) - c := by
    rw [← hlogt]
    exact Real.log_lt_log hhalf_pos htlo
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
  obtain ⟨row, hmem, hk_eq⟩ := certTable_covers k hk1 hk2
  subst hk_eq
  have hrow := List.all_eq_true.mp allCertRows_ok row hmem
  unfold checkRow at hrow; dsimp only at hrow
  set l := row.2.1
  set e1 := row.2.2.1
  set mask1 := row.2.2.2.1
  set e2 := row.2.2.2.2.1
  set mask2 := row.2.2.2.2.2
  have hcond : (evalLogNatOk (2 * l + 1) e1 mask1 && evalLogNatOk (2 * l + 3) e2 mask2) = true := by
    by_contra h
    have hf : (evalLogNatOk (2 * l + 1) e1 mask1 && evalLogNatOk (2 * l + 3) e2 mask2) = false := by
      cases h1 : (evalLogNatOk (2 * l + 1) e1 mask1 && evalLogNatOk (2 * l + 3) e2 mask2) <;> simp_all
    rw [hf] at hrow
    simp at hrow
  rw [if_pos hcond] at hrow
  obtain ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hcond
  rcases of_decide_eq_true hrow with ⟨hl1, hleftI, hrightI⟩
  obtain ⟨_, hl1_hi⟩ := evalLogNat_spec (2 * l + 1) e1 mask1 hok1
  obtain ⟨hl2_lo, _⟩ := evalLogNat_spec (2 * l + 3) e2 mask2 hok2
  obtain ⟨h2lo, h2hi⟩ := log2_bounds
  obtain ⟨hpi_lo, hpi_hi⟩ := pi_bounds
  obtain ⟨hc_lo, hc_hi⟩ := phaseConst_bounds
  change (30164032046753319788753165779689654065989977394376523694074400538306058143950295339989822697279501194234402730847886269652446822727370439535956941921167566649153487 : ℝ) ≤ (S : ℝ) * c at hc_lo
  change (S : ℝ) * c ≤ (30164032046753319788753165779689654065989977394376523694074400538306058143950295339989822697279501194234402730847886269652446822727370439535956941921167566649180691 : ℝ) at hc_hi
  have hlog_l_eq : Real.log ((l : ℝ) + 1 / 2) = Real.log ((2 * l + 1 : ℕ) : ℝ) - Real.log 2 := by
    have h1 : (l : ℝ) + 1 / 2 = ((2 * l + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
    rw [h1, Real.log_div (by positivity) (by norm_num)]
  have hlog_r_eq : Real.log (((l + 1 : ℕ) : ℝ) + 1 / 2) = Real.log ((2 * l + 3 : ℕ) : ℝ) - Real.log 2 := by
    have h1 : ((l + 1 : ℕ) : ℝ) + 1 / 2 = ((2 * l + 3 : ℕ) : ℝ) / 2 := by push_cast; ring
    rw [h1, Real.log_div (by positivity) (by norm_num)]
  have hlog_l_hi : (S : ℝ) * Real.log ((l : ℝ) + 1 / 2) ≤
      (((evalLogNat (2 * l + 1) e1 mask1).2 - 69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072580 : ℤ) : ℝ) := by
    rw [hlog_l_eq, mul_sub, Int.cast_sub, Int.cast_ofNat]
    linarith only [hl1_hi, h2lo]
  have hlog_r_lo : (((evalLogNat (2 * l + 3) e2 mask2).1 - 69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072931 : ℤ) : ℝ) ≤
      (S : ℝ) * Real.log (((l + 1 : ℕ) : ℝ) + 1 / 2) := by
    rw [hlog_r_eq, mul_sub, Int.cast_sub, Int.cast_ofNat]
    linarith only [hl2_lo, h2hi]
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
    have hleftR : 2 * ((((evalLogNat (2 * l + 1) e1 mask1).2 - 69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072580 : ℤ) : ℝ) +
        ((S / (3 * l * l) + 1 : ℕ) : ℝ) + (30164032046753319788753165779689654065989977394376523694074400538306058143950295339989822697279501194234402730847886269652446822727370439535956941921167566649180691 : ℝ)) < (row.1 : ℝ) * (314159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808651328230664709384460955058223172535940812848111745027360 : ℝ) := by
      have h := (Int.cast_lt (R := ℝ)).mpr hleftI
      simpa only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] using h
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
    have hrightR : (row.1 : ℝ) * (314159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808651328230664709384460955058223172535940812848111745029476 : ℝ) <
        2 * ((((evalLogNat (2 * l + 3) e2 mask2).1 - 69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072931 : ℤ) : ℝ) + (30164032046753319788753165779689654065989977394376523694074400538306058143950295339989822697279501194234402730847886269652446822727370439535956941921167566649153487 : ℝ)) := by
      have h := (Int.cast_lt (R := ℝ)).mpr hrightI
      simpa only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] using h
    have hmul_lo := mul_lt_mul_of_pos_left hlo hsc_pos
    have hmul_mono := mul_le_mul_of_nonneg_left hlog_mono hsc_pos.le
    have hk_nn : (0 : ℝ) ≤ (row.1 : ℝ) := Nat.cast_nonneg _
    have hkpi := mul_le_mul_of_nonneg_left hpi_hi hk_nn
    linarith only [hrightR, hlog_r_lo, hc_lo, hmul_lo, hmul_mono, hkpi]

end OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H1.exclude_window_512
