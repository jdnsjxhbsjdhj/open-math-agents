import OMAReductions.R_OeisA41_noPowerPartitionNumber_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `OeisA41.noPowerPartitionNumber.R1.H2.R1.H2.R1.H1`

We prove that `Nat.partitionNumber 5001` is not a perfect cube by showing
`(Nat.partitionNumber 5001 : ZMod 9) = 4`, whereas no cube in `ZMod 9` equals `4`.

To certify `p(n) mod 9` for `n ≤ 5001` quickly in the kernel (`decide +kernel`), we store the
sequence `q_n = p(n) % 9` (`0 ≤ n ≤ 5001`) as a base-16 integer `qHex`, expand it to base
`B = 2^18`, multiply by the truncated pentagonal series `E(B)` evaluated via balanced tree
summation, shift each base-`B` digit by `2^17`, and verify that the constant term equals `1`
and all coefficients `1 ≤ n ≤ 5001` of `Q(X) * E(X)` are divisible by `9`. Passing to
`PowerSeries (ZMod 9)` and using `P * E = 1` gives `p(5001) ≡ q(5001) = 4 (mod 9)`.
-/

namespace OMA.OeisA41_R1_H2_R1_H2_R1_H1

open PowerSeries PowerSeries.WithPiTopology

private def sgn (j : ℕ) : ℤ := if j % 2 = 0 then 1 else -1

private def pP (j : ℕ) : ℕ := pentagonal (j : ℤ)

private def pN (j : ℕ) : ℕ := pentagonal (-(j : ℤ))

private def term (N b j : ℕ) : ℤ :=
  sgn j * ((if pP j ≤ N then ((b ^ pP j : ℕ) : ℤ) else 0) +
    (if 0 < j ∧ pN j ≤ N then ((b ^ pN j : ℕ) : ℤ) else 0))

private def leaf (N b j : ℕ) : ℤ :=
  sgn j * ((if pP j ≤ N then 1 else 0) +
    (if 0 < j ∧ pN j ≤ N then ((b ^ (pN j - pP j) : ℕ) : ℤ) else 0))

private def node (N b : ℕ) : ℕ → ℕ → ℕ → ℤ × ℕ
  | 0, lo, len => (∑ i ∈ Finset.range len, term N b (lo + i), 0)
  | d + 1, lo, len =>
    if len = 0 then (0, 0) else
    if len = 1 then (leaf N b lo, pP lo) else
    let l := node N b d lo (len / 2)
    let r := node N b d (lo + len / 2) (len - len / 2)
    let o := min l.2 r.2
    (l.1 * ((b ^ (l.2 - o) : ℕ) : ℤ) + r.1 * ((b ^ (r.2 - o) : ℕ) : ℤ), o)

private lemma pP_le_pN (j : ℕ) : pP j ≤ pN j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [pP, pN]
  · exact (pentagonal_lt_pentagonal_neg (by exact_mod_cast hj)).le

private lemma leaf_spec (N b j : ℕ) : leaf N b j * ((b ^ pP j : ℕ) : ℤ) = term N b j := by
  have h := pP_le_pN j
  have hp : (b ^ pN j : ℕ) = b ^ (pN j - pP j) * b ^ pP j := by
    rw [← pow_add, Nat.sub_add_cancel h]
  unfold leaf term
  rw [hp]
  push_cast
  split_ifs <;> ring

private lemma node_spec (N b : ℕ) (d : ℕ) : ∀ lo len : ℕ,
    (node N b d lo len).1 * ((b ^ (node N b d lo len).2 : ℕ) : ℤ) =
      ∑ i ∈ Finset.range len, term N b (lo + i) := by
  induction d with
  | zero => intro lo len; simp [node]
  | succ d ih =>
    intro lo len
    rw [node]
    split_ifs with h0 h1
    · simp [h0]
    · subst h1
      simpa using leaf_spec N b lo
    · dsimp only
      have hl := ih lo (len / 2)
      have hr := ih (lo + len / 2) (len - len / 2)
      set l := node N b d lo (len / 2)
      set r := node N b d (lo + len / 2) (len - len / 2)
      have hsplit : len = len / 2 + (len - len / 2) := by omega
      have hsum : ∑ i ∈ Finset.range len, term N b (lo + i) =
          ∑ i ∈ Finset.range (len / 2), term N b (lo + i) +
            ∑ i ∈ Finset.range (len - len / 2), term N b (lo + len / 2 + i) := by
        conv_lhs => rw [hsplit]
        rw [Finset.sum_range_add]
        simp only [add_assoc]
      rw [hsum]
      have e1 : ((b ^ (l.2 - min l.2 r.2) : ℕ) : ℤ) * ((b ^ min l.2 r.2 : ℕ) : ℤ) =
          ((b ^ l.2 : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (min_le_left _ _)]
      have e2 : ((b ^ (r.2 - min l.2 r.2) : ℕ) : ℤ) * ((b ^ min l.2 r.2 : ℕ) : ℤ) =
          ((b ^ r.2 : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (min_le_right _ _)]
      rw [← hl, ← hr]
      linear_combination l.1 * e1 + r.1 * e2

private lemma neg_one_pow_eq_sgn (j : ℕ) : (-1 : ℤ) ^ j = sgn j := by
  unfold sgn
  split_ifs with h
  · exact Even.neg_one_pow (Nat.even_iff.2 h)
  · exact Odd.neg_one_pow (Nat.odd_iff.2 (by omega))

private lemma negOnePow_natCast (j : ℕ) : ((Int.negOnePow (j : ℤ) : ℤˣ) : ℤ) = sgn j := by
  unfold sgn
  split_ifs with h
  · rw [Int.negOnePow_even _ ((Int.even_coe_nat j).2 (Nat.even_iff.2 h))]; rfl
  · rw [Int.negOnePow_odd _ ((Int.odd_coe_nat j).2 (Nat.odd_iff.2 (by omega)))]; rfl

private lemma coeff_pP (j : ℕ) : coeff (pP j) (pentagonalSeries ℤ) = sgn j := by
  rw [pP, coeff_pentagonalSeries_pentagonal]
  simp [negOnePow_natCast]

private lemma coeff_pN (j : ℕ) : coeff (pN j) (pentagonalSeries ℤ) = sgn j := by
  rw [pN, coeff_pentagonalSeries_pentagonal, Int.negOnePow_neg]
  simp [negOnePow_natCast]

private lemma abs_coeff_le_one (i : ℕ) : |coeff i (pentagonalSeries ℤ)| ≤ 1 := by
  by_cases hi : i ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hi
    rw [coeff_pentagonalSeries_pentagonal]
    rcases Int.even_or_odd k with h | h
    · rw [Int.negOnePow_even _ h]; simp
    · rw [Int.negOnePow_odd _ h]; simp
  · rw [coeff_pentagonalSeries_eq_zero _ hi]; simp

private lemma pP_inj : Function.Injective pP := fun a c h => by
  have := pentagonal_injective h
  exact_mod_cast this

private lemma pN_inj : Function.Injective pN := fun a c h => by
  have := pentagonal_injective h
  have : (a : ℤ) = c := by linarith
  exact_mod_cast this

private lemma sum_reindex (N J b : ℕ) (hJ1 : N < pentagonal ((J : ℤ) + 1))
    (hJ2 : N < pentagonal (-((J : ℤ) + 1))) :
    ∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * (b : ℤ) ^ i =
      ∑ j ∈ Finset.range (J + 1), term N b j := by
  set P := pentagonalSeries ℤ
  set A := ((Finset.range (J + 1)).filter (fun j => pP j ≤ N)).image pP
  set B := ((Finset.range (J + 1)).filter (fun j => 0 < j ∧ pN j ≤ N)).image pN
  have hA : ∑ j ∈ Finset.range (J + 1), (if pP j ≤ N then sgn j * ((b ^ pP j : ℕ) : ℤ) else 0) =
      ∑ i ∈ A, coeff i P * (b : ℤ) ^ i := by
    rw [Finset.sum_image (fun x _ y _ h => pP_inj h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [P, coeff_pP]
  have hB : ∑ j ∈ Finset.range (J + 1),
      (if 0 < j ∧ pN j ≤ N then sgn j * ((b ^ pN j : ℕ) : ℤ) else 0) =
      ∑ i ∈ B, coeff i P * (b : ℤ) ^ i := by
    rw [Finset.sum_image (fun x _ y _ h => pN_inj h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [P, coeff_pN]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hiA
    obtain ⟨c, hc, hac⟩ := Finset.mem_image.1 hiB
    have hc0 := (Finset.mem_filter.1 hc).2.1
    have h := pentagonal_injective hac
    omega
  have hterm : ∀ j, term N b j = (if pP j ≤ N then sgn j * ((b ^ pP j : ℕ) : ℤ) else 0) +
      (if 0 < j ∧ pN j ≤ N then sgn j * ((b ^ pN j : ℕ) : ℤ) else 0) := by
    intro j; unfold term; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, hA, hB,
    ← Finset.sum_union hdisj]
  symm
  apply Finset.sum_subset
  · intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 ha).2; omega)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 ha).2.2; omega)
  · intro i hi hni
    have hiN : i ≤ N := by have := Finset.mem_range.1 hi; omega
    by_contra hne
    have hc : coeff i P ≠ 0 := left_ne_zero_of_mul hne
    have hr : i ∈ Set.range pentagonal := by
      by_contra h
      exact hc (coeff_pentagonalSeries_eq_zero _ h)
    obtain ⟨k, rfl⟩ := hr
    rcases le_or_gt 0 k with hk | hk
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
      have hjJ : j ≤ J := by
        by_contra hjJ
        have := pentagonal_strictMonoOn.monotoneOn (a := (J : ℤ) + 1) (b := (j : ℤ))
          (by simp only [Set.mem_Ici]; positivity) (by simp) (by omega)
        omega
      apply hni
      apply Finset.mem_union_left
      exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hiN⟩, rfl⟩
    · obtain ⟨c, rfl⟩ : ∃ c : ℕ, k = -(c : ℤ) := ⟨(-k).toNat, by omega⟩
      have hc0 : 0 < c := by omega
      have hcJ : c ≤ J := by
        by_contra hcJ
        have := pentagonal_strictAntiOn.antitoneOn (a := -(c : ℤ)) (b := -((J : ℤ) + 1))
          (by simp only [Set.mem_Iic]; omega) (by simp only [Set.mem_Iic]; omega) (by omega)
        omega
      apply hni
      apply Finset.mem_union_right
      exact Finset.mem_image.2
        ⟨c, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hc0, hiN⟩, rfl⟩

private lemma digits_aux (b : ℤ) (hb : 0 < b) : ∀ (L : ℕ) (d : ℕ → ℤ),
    (∀ i < L, 0 ≤ d i ∧ d i < b) →
    0 ≤ ∑ i ∈ Finset.range L, d i * b ^ i ∧ ∑ i ∈ Finset.range L, d i * b ^ i < b ^ L ∧
      ∀ m < L, (∑ i ∈ Finset.range L, d i * b ^ i) / b ^ m % b = d m := by
  intro L
  induction L with
  | zero => intro d _; simp
  | succ L ih =>
    intro d hd
    obtain ⟨h0, h1, h2⟩ := ih (fun i => d (i + 1)) (fun i hi => hd (i + 1) (by omega))
    set S := ∑ i ∈ Finset.range L, d (i + 1) * b ^ i
    have hsum : ∑ i ∈ Finset.range (L + 1), d i * b ^ i = d 0 + b * S := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_succ, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    obtain ⟨hd0, hd1⟩ := hd 0 (by omega)
    rw [hsum]
    refine ⟨by positivity, ?_, ?_⟩
    · have : S ≤ b ^ L - 1 := by omega
      calc d 0 + b * S ≤ (b - 1) + b * (b ^ L - 1) := by nlinarith
        _ = b ^ (L + 1) - 1 := by ring
        _ < b ^ (L + 1) := by omega
    · intro m hm
      rcases m with _ | m
      · rw [pow_zero, Int.ediv_one, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt hd0 hd1
      · have hdiv : (d 0 + b * S) / b = S := by
          rw [Int.add_mul_ediv_left _ _ hb.ne', Int.ediv_eq_zero_of_lt hd0 hd1, zero_add]
        rw [pow_succ', ← Int.ediv_ediv_of_nonneg hb.le, hdiv]
        exact h2 m (by omega)

private lemma partitionNumber_eq_card (n : ℕ) :
    (Nat.partitionNumber n : ℤ) = ((Nat.Partition.restricted n (fun _ => True)).card : ℤ) := by
  simp [Nat.partitionNumber, Nat.Partition.restricted]

private lemma gf : PowerSeries.mk (fun n => (Nat.partitionNumber n : ℤ)) * pentagonalSeries ℤ = 1 := by
  have h1 : PowerSeries.mk (fun n => (Nat.partitionNumber n : ℤ)) =
      PowerSeries.mk (fun n => ((Nat.Partition.restricted n (fun _ => True)).card : ℤ)) := by
    ext n
    simp only [coeff_mk]
    exact partitionNumber_eq_card n
  rw [h1, Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ => True),
    ← tprod_one_sub_X_pow ℤ,
    ← (Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun _ => True)).tprod_mul
      (multipliable_one_sub_X_pow ℤ)]
  simp only [↓reduceIte, pow_mul]
  conv in fun b ↦ _ =>
    ext b
    rw [tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)]
  exact tprod_one

private lemma mod_pow_digit (b y h m : ℕ) (hm : m < h) : y % b ^ h / b ^ m % b = y / b ^ m % b := by
  have e : b ^ h = b ^ m * b ^ (h - m) := by rw [← pow_add, Nat.add_sub_of_le hm.le]
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self b (by omega))]

private def expand (B : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x % 16
  | f + 1, len, x =>
    if len ≤ 1 then x % 16
    else
      let h := len / 2
      expand B f h (x % 16 ^ h) + B ^ h * expand B f (len - h) (x / 16 ^ h)

private lemma expand_spec (B : ℕ) : ∀ f len x, 1 ≤ len → len ≤ 2 ^ f →
    expand B f len x = ∑ i ∈ Finset.range len, (x / 16 ^ i % 16) * B ^ i := by
  intro f
  induction f with
  | zero =>
    intro len x h1 h2
    have hlen : len = 1 := by simp at h2; omega
    subst hlen
    simp [expand]
  | succ f ih =>
    intro len x h1 h2
    rw [expand]
    split_ifs with hl
    · have hlen : len = 1 := by omega
      subst hlen
      simp
    · set h := len / 2
      have hh1 : 1 ≤ h := by omega
      have hh2 : h ≤ 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      have hr1 : 1 ≤ len - h := by omega
      have hr2 : len - h ≤ 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      dsimp only
      rw [ih h (x % 16 ^ h) hh1 hh2, ih (len - h) (x / 16 ^ h) hr1 hr2, Finset.mul_sum]
      have hsplit : len = h + (len - h) := by omega
      conv_rhs => rw [hsplit, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [mod_pow_digit 16 x h i (Finset.mem_range.1 hi)]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.div_div_eq_div_mul, ← pow_add, pow_add]
        ring

private def chkMod9 (B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, len, y =>
    if len ≤ 1 then decide ((y % B) % 9 = 5)
    else
      let h := len / 2
      chkMod9 B f h (y % B ^ h) && chkMod9 B f (len - h) (y / B ^ h)

private lemma chkMod9_spec (B : ℕ) : ∀ f len y, chkMod9 B f len y = true →
    ∀ m < len, (y / B ^ m % B) % 9 = 5 := by
  intro f
  induction f with
  | zero => intro len y h; simp [chkMod9] at h
  | succ f ih =>
    intro len y h m hm
    simp only [chkMod9] at h
    split_ifs at h with hl
    · obtain rfl : m = 0 := by omega
      simpa using h
    · rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      by_cases hmh : m < len / 2
      · have := ih _ _ h1 m hmh
        rwa [mod_pow_digit B y (len / 2) m hmh] at this
      · have := ih _ _ h2 (m - len / 2) (by omega)
        rwa [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le (by omega)] at this

private def N0 : ℕ := 5001
private def J0 : ℕ := 58
private def B0 : ℕ := 2 ^ 18
private def shift0 : ℕ := 2 ^ 17

private def qHex : ℕ :=
  0x4571558060100652857883881818236472171703233345761856532422313241864155706328564002175611638416860112384367717673710254088346024751006402243052050560247855803457258077661243852812238136783844412680352777164416823285866167327130373683052562086110821633452657317773162127211518234131044167107262482054457480305335056675105274633104354633238274158762375805035472208203113272516827670404410841564044144087006414122221711724086231308777280464526406078241076658522253253154375702740538750300365203203216173630371838250505313128305528744176260058433736522780135067038111840363314236638366355226852606566346585051866480274287368856108271816127782360010662136215615155678437070387318432010233278405400181156140177240062757531518282883300372743137536705461134831652608443500302074560057327546381888768304865441328458848663805256574046601563838270265555508776532473826345574710275310570342167283455165612026680662751073478715617813524225741868377616017306834153837886050115218008881588411228376415707388407501678858108281155068331381510045067382331512837516626413187288702056614120508162350247237484831225303346685817700771228680510540503880741475136534451672537877122002335111731864673817486372663182482256614188436342557045807141073610012857768584555125486282522234672477140634031118022504538171886545705462715028871770040536825057377752523466832412534343235315262770732274221203132676333211214660748651527874207333068201623724607455058556518785530218841117412535583383122117705506325804717273061034848113608377607586701870255536262566353572270400556472010212002541724828765808001867806763782147706102127707208041112801440561242860586066548205754183603785175675644447272852887160886146402117462667754607160064872181868483425534743722361416762610482066176565541455078643173027313142523223814812882582687748487218208671351053600580747714477858067540087021874018860168822420158000305141273736310537703600631246550570701557070362326735180733237766536457287077624473264528023747351025418212131747207684063503034875418542561007185405367428016710367116403354036321044535775643334022240107625006031367587731116131405810440415780325372338576153205701253428674834037508375315834680316467240001340057306083722251868156268257660013126410036042407211581248282577734544281714522822622326768685213025223168023301623805786305870231033335233732850088732256543047353325635221242563544751443580862833656140888201707835405086073882055620101220028031276573242233631064182683267037742544148348778335768344256517478302565270472451538776483462763866654422010604453273654112186343610481822420664485232628615006762544813154468803300563845803271880453751345106172324251117068404741267611720185532100455138314218544635165602003633851514356545716481257344500427773236624133655464505285308167863225377885170604886114616313257468584824824844232133481600470570848178784407855558345365577844618340122136440188144061180330210105013662200134310268052264660130712614376624120488385053365374428757766105522448268556728844884762565504340077361770816283243475310224364237375330328231081453185470486451627102532451234766185016566347053420535182285715072316308738531255635167387631240127311163838432747543073002314130213167853828088408756384531671683555447367733157275352510331385760311575078406507460006642547610652757207147236642452245807072475848201801388081334860161075852044312873300122316313778641771753200754070517106724134740873026175887184785558813853212500752551245235838887613471821335287640163856667374135226714260786608712826587172608227727324233747516385604663658351442857585852785255502620467836367773141256162045202577205121254281147441380115588614424126363138012440223656866664201045128440170202881577102788232025117040646618257206023733507703180658772255278408212830035445168424276332403370643406035312285266705761736531032241477587605642467444022862676687416722561108234355484475565238078520420400588175541314668060272146858133834014722715454565105281353522428211117426571410557584215560307220833274532785230781885406474240601142167480614328472143174406704046240752847408707346407634127742875865217371744757181738135716485106562345370184645818367072575222677600071385128760432111828027588140241635418437810115286848801633668772163401130365853181058817136367055188253233846250560121156073278427068301734887343166843038655867753745734736467170550686378370106815387441531776770080200835563273585252300816685775356288136612728517321287345465722444245382244536487686310565661407868551466208348212016421602876474348340658415751375803224553665068651147448788823510285807323730467137177542267351087518427485056580568764655878807563812826583580050761022474824133142128660886552376204406843353383024780603823417183227155267437201051117807562734860325475336208611382305418453203054142562628748830288471856365841466581266533668241467232330551232600436538620484878136437745325707875030708742118461746785708410482105520755668458777432113482668323274765458848705755277082723271662628546762483871063756567702660514670626214650430647065025263462753211

private def qDigit (i : ℕ) : ℕ := qHex / 16 ^ i % 16

private def Qv : ℤ := (expand B0 14 (N0 + 1) qHex : ℤ)

private def Ev : ℤ :=
  (node N0 B0 20 0 (J0 + 1)).1 * ((B0 ^ (node N0 B0 20 0 (J0 + 1)).2 : ℕ) : ℤ)

private def BB : ℤ := ((B0 ^ (N0 + 1) : ℕ) : ℤ)

private def Sv : ℤ := ((shift0 : ℤ) * (BB - 1)) / ((B0 : ℤ) - 1)

private def Dv : ℕ := ((Qv * Ev + Sv) % BB).toNat

private def cert : Bool :=
  decide (qDigit N0 = 4) &&
  decide (Dv % B0 = shift0 + 1) &&
  chkMod9 B0 14 N0 (Dv / B0)

private theorem cert_true : cert = true := by
  decide +kernel

private lemma Ev_eq :
    Ev = ∑ i ∈ Finset.range (N0 + 1), coeff i (pentagonalSeries ℤ) * (B0 : ℤ) ^ i := by
  have h := node_spec N0 B0 20 0 (J0 + 1)
  simp only [zero_add] at h
  unfold Ev
  rw [sum_reindex N0 J0 B0 (by decide) (by decide)]
  exact h

private lemma Qv_eq :
    Qv = ∑ i ∈ Finset.range (N0 + 1), (qDigit i : ℤ) * (B0 : ℤ) ^ i := by
  unfold Qv qDigit
  rw [expand_spec B0 14 (N0 + 1) qHex (by decide) (by decide)]
  push_cast
  rfl

private lemma Sv_eq :
    Sv = ∑ i ∈ Finset.range (N0 + 1), (shift0 : ℤ) * (B0 : ℤ) ^ i := by
  unfold Sv BB
  have hgeom : (∑ i ∈ Finset.range (N0 + 1), (B0 : ℤ) ^ i) * ((B0 : ℤ) - 1) =
      (B0 : ℤ) ^ (N0 + 1) - 1 := geom_sum_mul (B0 : ℤ) (N0 + 1)
  have hne : (B0 : ℤ) - 1 ≠ 0 := by norm_num [B0]
  rw [Nat.cast_pow, ← hgeom, ← mul_assoc, Int.mul_ediv_cancel _ hne, Finset.mul_sum]

private lemma mod9_bridge (N B shift : ℕ) (hB : 0 < B) (hB2 : B = 2 * shift)
    (hshift_bound : (N + 1) * 15 < shift) (hshift_mod : shift % 9 = 5)
    (q : ℕ → ℕ) (hq_lt : ∀ i, q i < 16)
    (Qv Ev Sv : ℤ) (Dv : ℕ)
    (hQv : Qv = ∑ i ∈ Finset.range (N + 1), (q i : ℤ) * (B : ℤ) ^ i)
    (hEv : Ev = ∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * (B : ℤ) ^ i)
    (hSv : Sv = ∑ i ∈ Finset.range (N + 1), (shift : ℤ) * (B : ℤ) ^ i)
    (hDv : Dv = ((Qv * Ev + Sv) % ((B ^ (N + 1) : ℕ) : ℤ)).toNat)
    (hD0 : Dv % B = shift + 1)
    (hDrest : ∀ m < N, (Dv / B / B ^ m % B) % 9 = 5) :
    (Nat.partitionNumber N : ZMod 9) = (q N : ZMod 9) := by
  set Qp : Polynomial ℤ := ∑ i ∈ Finset.range (N + 1), Polynomial.C (q i : ℤ) * Polynomial.X ^ i
  set Ep : Polynomial ℤ := trunc (N + 1) (pentagonalSeries ℤ)
  set Mp : Polynomial ℤ := Qp * Ep
  have hQp_coeff : ∀ i, Qp.coeff i = if i < N + 1 then (q i : ℤ) else 0 := by
    intro i
    simp [Qp, Polynomial.coeff_X_pow]
  have hEp_coeff : ∀ i, Ep.coeff i = if i < N + 1 then coeff i (pentagonalSeries ℤ) else 0 := by
    intro i
    simp [Ep, coeff_trunc]
  have hQp_eval : Qp.eval (B : ℤ) = Qv := by
    rw [hQv, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => by simp
  have hEp_eval : Ep.eval (B : ℤ) = Ev := by
    rw [hEv, Polynomial.eval_eq_sum_range' (natDegree_trunc_lt _ N)]
    refine Finset.sum_congr rfl fun i hi => by
      rw [hEp_coeff, if_pos (Finset.mem_range.1 hi)]
  have hMp_bound : ∀ n < N + 1, 0 ≤ Mp.coeff n + (shift : ℤ) ∧
      Mp.coeff n + (shift : ℤ) < (B : ℤ) := by
    intro n hn
    have habs : |Mp.coeff n| ≤ ((n + 1 : ℕ) : ℤ) * 15 := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      calc |∑ i ∈ Finset.range (n + 1), Qp.coeff i * Ep.coeff (n - i)|
          ≤ ∑ i ∈ Finset.range (n + 1), |Qp.coeff i * Ep.coeff (n - i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range (n + 1), (15 : ℤ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, hQp_coeff, hEp_coeff]
            have h1 : |(if i < N + 1 then (q i : ℤ) else 0)| ≤ 15 := by
              split_ifs
              · rw [abs_of_nonneg (Int.natCast_nonneg _)]
                have := hq_lt i
                omega
              · norm_num
            have h2 : |(if n - i < N + 1 then coeff (n - i) (pentagonalSeries ℤ) else 0)| ≤ 1 := by
              split_ifs
              · exact abs_coeff_le_one (n - i)
              · norm_num
            nlinarith [abs_nonneg (if i < N + 1 then (q i : ℤ) else 0),
              abs_nonneg (if n - i < N + 1 then coeff (n - i) (pentagonalSeries ℤ) else 0)]
        _ = ((n + 1 : ℕ) : ℤ) * 15 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hlt : |Mp.coeff n| < (shift : ℤ) := by
      have : ((n + 1 : ℕ) : ℤ) * 15 < (shift : ℤ) := by
        have h1 : (n + 1) * 15 ≤ (N + 1) * 15 := Nat.mul_le_mul_right 15 (by omega)
        exact_mod_cast lt_of_le_of_lt h1 hshift_bound
      omega
    have hB_cast : (B : ℤ) = 2 * (shift : ℤ) := by exact_mod_cast hB2
    obtain ⟨hlow, hhigh⟩ := abs_lt.mp hlt
    omega
  set Mtrunc : Polynomial ℤ :=
    ∑ i ∈ Finset.range (N + 1), Polynomial.C (Mp.coeff i) * Polynomial.X ^ i
  have hMdvd : Polynomial.X ^ (N + 1) ∣ Mp - Mtrunc := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub]
    have hMt : Mtrunc.coeff d = Mp.coeff d := by
      simp [Mtrunc, Polynomial.coeff_X_pow, hd]
    rw [hMt, sub_self]
  have hMev_dvd : (B : ℤ) ^ (N + 1) ∣
      Mp.eval (B : ℤ) - ∑ i ∈ Finset.range (N + 1), Mp.coeff i * (B : ℤ) ^ i := by
    have hd := Polynomial.eval_dvd (x := (B : ℤ)) hMdvd
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub] at hd
    have hMt_eval : Mtrunc.eval (B : ℤ) =
        ∑ i ∈ Finset.range (N + 1), Mp.coeff i * (B : ℤ) ^ i := by
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => by simp
    rwa [hMt_eval] at hd
  set targetSum : ℤ := ∑ i ∈ Finset.range (N + 1), (Mp.coeff i + (shift : ℤ)) * (B : ℤ) ^ i
  have htarget_eq : targetSum =
      (∑ i ∈ Finset.range (N + 1), Mp.coeff i * (B : ℤ) ^ i) + Sv := by
    rw [hSv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hB_pos_z : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hB
  obtain ⟨g0, g1, g2⟩ :=
    digits_aux (B : ℤ) hB_pos_z (N + 1) (fun i => Mp.coeff i + (shift : ℤ)) hMp_bound
  have hmod_eq : (Qv * Ev + Sv) % ((B ^ (N + 1) : ℕ) : ℤ) = targetSum := by
    have hcong : Qv * Ev + Sv ≡ targetSum [ZMOD (B : ℤ) ^ (N + 1)] := by
      rw [Int.modEq_iff_dvd, htarget_eq]
      have hMp_ev : Mp.eval (B : ℤ) = Qv * Ev := by
        rw [Polynomial.eval_mul, hQp_eval, hEp_eval]
      have hsub : (∑ i ∈ Finset.range (N + 1), Mp.coeff i * (B : ℤ) ^ i) + Sv - (Qv * Ev + Sv) =
          -(Mp.eval (B : ℤ) - ∑ i ∈ Finset.range (N + 1), Mp.coeff i * (B : ℤ) ^ i) := by
        rw [hMp_ev]; ring
      rw [hsub]
      exact dvd_neg.mpr hMev_dvd
    rw [Int.ModEq] at hcong
    rw [Nat.cast_pow, hcong, Int.emod_eq_of_lt g0 g1]
  have hDv_cast : (Dv : ℤ) = targetSum := by
    rw [hDv, hmod_eq, Int.toNat_of_nonneg g0]
  have hdigit_nat : ∀ m < N + 1, ((Dv / B ^ m % B : ℕ) : ℤ) = Mp.coeff m + (shift : ℤ) := by
    intro m hm
    have h1 : targetSum / (B : ℤ) ^ m % (B : ℤ) = Mp.coeff m + (shift : ℤ) := g2 m hm
    rw [← hDv_cast] at h1
    simpa [Int.natCast_emod, Int.natCast_ediv] using h1
  have hMp0 : Mp.coeff 0 = 1 := by
    have h0 := hdigit_nat 0 (by omega)
    simp only [pow_zero, Nat.div_one, hD0] at h0
    push_cast at h0
    linarith
  have hMp_dvd9 : ∀ n, 1 ≤ n → n < N + 1 → (9 : ℤ) ∣ Mp.coeff n := by
    intro n hn1 hn2
    have hm := hDrest (n - 1) (by omega)
    rw [Nat.div_div_eq_div_mul, ← pow_succ', show n - 1 + 1 = n by omega] at hm
    have hn_eq := hdigit_nat n hn2
    have hmod9 : (Mp.coeff n + (shift : ℤ)) % 9 = 5 := by
      rw [← hn_eq]
      exact_mod_cast hm
    have hsh : (shift : ℤ) % 9 = 5 := by exact_mod_cast hshift_mod
    omega
  -- Pass to `PowerSeries (ZMod 9)`
  let f : ℤ →+* ZMod 9 := Int.castRingHom (ZMod 9)
  set P9 : PowerSeries (ZMod 9) := PowerSeries.map f (PowerSeries.mk (fun n => (Nat.partitionNumber n : ℤ)))
  set E9 : PowerSeries (ZMod 9) := PowerSeries.map f (pentagonalSeries ℤ)
  set Q9 : PowerSeries (ZMod 9) := PowerSeries.mk (fun n => if n < N + 1 then (q n : ZMod 9) else 0)
  have hPE : P9 * E9 = 1 := by
    have h := congrArg (PowerSeries.map f) gf
    simpa [P9, E9] using h
  have hQE_coeff : ∀ n < N + 1, coeff n (Q9 * E9) = ((Mp.coeff n : ℤ) : ZMod 9) := by
    intro n hn
    rw [PowerSeries.coeff_mul, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Int.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.1 hi)
    have h1 : i < N + 1 := by omega
    have h2 : n - i < N + 1 := by omega
    simp only [Q9, E9, f, hQp_coeff, hEp_coeff, PowerSeries.coeff_map, PowerSeries.coeff_mk,
      if_pos h1, if_pos h2]
    simp
  have hQE_sub_one : ∀ n < N + 1, coeff n (Q9 * E9 - 1) = 0 := by
    intro n hn
    rw [map_sub, hQE_coeff n hn]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [hMp0, coeff_zero_eq_constantCoeff, map_one]
      simp
    · rw [coeff_one, if_neg hpos.ne']
      obtain ⟨k, hk⟩ := hMp_dvd9 n hpos hn
      rw [hk, Int.cast_mul]
      have h9 : ((9 : ℤ) : ZMod 9) = 0 := by decide
      rw [h9, zero_mul, sub_zero]
  have hQP_eq : Q9 - P9 = (Q9 * E9 - 1) * P9 := by
    have hEP : E9 * P9 = 1 := by rw [mul_comm]; exact hPE
    calc Q9 - P9 = Q9 * (E9 * P9) - 1 * P9 := by rw [hEP, mul_one, one_mul]
      _ = (Q9 * E9 - 1) * P9 := by ring
  have hN : coeff N (Q9 - P9) = 0 := by
    rw [hQP_eq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun i hi => ?_
    have h1 : i < N + 1 := Finset.mem_range.1 hi
    rw [hQE_sub_one i h1, zero_mul]
  rw [map_sub, sub_eq_zero] at hN
  have hQN : coeff N Q9 = (q N : ZMod 9) := by
    simp [Q9]
  have hPN : coeff N P9 = (Nat.partitionNumber N : ZMod 9) := by
    rw [show P9 = PowerSeries.map f (PowerSeries.mk (fun n => (Nat.partitionNumber n : ℤ))) from rfl,
      PowerSeries.coeff_map, PowerSeries.coeff_mk]
    simp [f]
  rw [hQN, hPN] at hN
  exact hN.symm

private lemma partitionNumber_5001_mod9 : (Nat.partitionNumber 5001 : ZMod 9) = 4 := by
  have hc := cert_true
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hq5001, hD0⟩, hDrest⟩ := hc
  have h := mod9_bridge N0 B0 shift0 (by decide) (by decide) (by decide) (by decide)
    qDigit (fun i => Nat.mod_lt _ (by decide)) Qv Ev Sv Dv Qv_eq Ev_eq Sv_eq rfl hD0
    (chkMod9_spec B0 14 N0 (Dv / B0) hDrest)
  rw [hq5001] at h
  exact h

end OMA.OeisA41_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_OeisA41_noPowerPartitionNumber_R1_H2_R1_H2_R1.H1 := by
  rintro k _ rfl ⟨b, _, hb⟩
  have h9 : ((b : ZMod 9) ^ 3) = 4 := by
    have hcast := congrArg (fun n : ℕ => (n : ZMod 9)) hb
    push_cast at hcast
    rw [hcast, OMA.OeisA41_R1_H2_R1_H2_R1_H1.partitionNumber_5001_mod9]
  have hnocube : ∀ x : ZMod 9, x ^ 3 ≠ 4 := by decide
  exact hnocube (b : ZMod 9) h9
