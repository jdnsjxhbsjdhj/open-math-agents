import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1

open MeasureTheory
open scoped BigOperators

private def fareyFinset (N : ℕ) : Finset ℚ :=
  (Finset.Icc 1 N).biUnion fun q =>
    ((Finset.Icc 1 q).filter fun a => Nat.Coprime a q).image fun a : ℕ => (a : ℚ) / (q : ℚ)

private def fareyList (N : ℕ) : List ℚ :=
  (fareyFinset N).sort (· ≤ ·)

private noncomputable def fareyCount (N : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ fareyFinset N, Set.indicator (Set.Ici (r : ℝ)) (fun _ => (1 : ℝ)) x

private lemma one_mem_fareyFinset {N : ℕ} (hN : 1 ≤ N) : (1 : ℚ) ∈ fareyFinset N := by
  unfold fareyFinset
  rw [Finset.mem_biUnion]
  refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, ?_⟩
  rw [Finset.mem_image]
  refine ⟨1, ?_, by norm_num⟩
  simp

private lemma fareyFinset_pos_le_one {N : ℕ} {r : ℚ} (hr : r ∈ fareyFinset N) :
    (0 : ℚ) < r ∧ r ≤ 1 := by
  unfold fareyFinset at hr
  rw [Finset.mem_biUnion] at hr
  rcases hr with ⟨q, hq, hrq⟩
  rw [Finset.mem_image] at hrq
  rcases hrq with ⟨a, ha, rfl⟩
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have ha_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
  have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have ha_le : (a : ℚ) ≤ (q : ℚ) := by exact_mod_cast ha_mem.2
  exact ⟨div_pos ha_pos hq_pos, (div_le_one hq_pos).mpr ha_le⟩

private lemma coprime_sub_left {a q : ℕ} (haq : a ≤ q) (hcop : Nat.Coprime a q) :
    Nat.Coprime (q - a) q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (q - a) q
  have hd1 : d ∣ q - a := Nat.gcd_dvd_left (q - a) q
  have hd2 : d ∣ q := Nat.gcd_dvd_right (q - a) q
  have hsum : (q - a) + a = q := Nat.sub_add_cancel haq
  have hda : d ∣ a := (Nat.dvd_add_right hd1).mp (by rwa [hsum])
  have hdg : d ∣ Nat.gcd a q := Nat.dvd_gcd hda hd2
  rw [hcop.gcd_eq_one] at hdg
  exact Nat.dvd_one.mp hdg

private lemma one_sub_mem_fareyFinset {N : ℕ} {r : ℚ}
    (hr : r ∈ fareyFinset N) (hne : r ≠ 1) : 1 - r ∈ fareyFinset N := by
  unfold fareyFinset at hr ⊢
  rw [Finset.mem_biUnion] at hr ⊢
  rcases hr with ⟨q, hq, hrq⟩
  rw [Finset.mem_image] at hrq
  rcases hrq with ⟨a, ha, rfl⟩
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have ha_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
  have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
  have ha_lt : a < q := by
    by_contra hge
    have haq : a = q := by omega
    subst haq
    have hq0 : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    exact hne (div_self hq0)
  refine ⟨q, hq, ?_⟩
  rw [Finset.mem_image]
  refine ⟨q - a, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, coprime_sub_left (le_of_lt ha_lt) hcop⟩
  · have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    rw [Nat.cast_sub (le_of_lt ha_lt)]
    field_simp [hq0]

private lemma sum_fareyFinset_eq {N : ℕ} (hN : 1 ≤ N) :
    ∑ r ∈ fareyFinset N, (r : ℝ) = (((fareyFinset N).card : ℝ) + 1) / 2 := by
  set F := fareyFinset N
  have h1mem : (1 : ℚ) ∈ F := one_mem_fareyFinset hN
  set E := F.erase 1
  have hinv : ∑ r ∈ E, (r : ℝ) = ∑ r ∈ E, (1 - (r : ℝ)) := by
    refine Finset.sum_bij (fun r _ => 1 - r) ?_ ?_ ?_ ?_
    · intro r hr
      have hrE := Finset.mem_erase.mp hr
      refine Finset.mem_erase.mpr ⟨?_, one_sub_mem_fareyFinset hrE.2 hrE.1⟩
      intro h1
      have hr0 : r = 0 := by linarith
      have hpos := (fareyFinset_pos_le_one hrE.2).1
      linarith
    · intro r1 _ r2 _ h
      linarith
    · intro r hr
      have hrE := Finset.mem_erase.mp hr
      refine ⟨1 - r, Finset.mem_erase.mpr ⟨?_, one_sub_mem_fareyFinset hrE.2 hrE.1⟩, by ring⟩
      intro h1
      have hr0 : r = 0 := by linarith
      have hpos := (fareyFinset_pos_le_one hrE.2).1
      linarith
    · intro r _
      push_cast
      ring
  have hsumE : 2 * ∑ r ∈ E, (r : ℝ) = (E.card : ℝ) := by
    have hadd : (∑ r ∈ E, (r : ℝ)) + (∑ r ∈ E, (1 - (r : ℝ))) = (E.card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ r ∈ E, (r : ℝ) + (1 - (r : ℝ)) = 1 := fun _ _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hF_split : ∑ r ∈ F, (r : ℝ) = (1 : ℝ) + ∑ r ∈ E, (r : ℝ) := by
    have h := Finset.add_sum_erase F (fun r : ℚ => (r : ℝ)) h1mem
    simpa [E] using h.symm
  have hE_card : (E.card : ℝ) = (F.card : ℝ) - 1 := by
    have hpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨1, h1mem⟩
    have hc : E.card = F.card - 1 := Finset.card_erase_of_mem h1mem
    rw [hc, Nat.cast_sub hpos, Nat.cast_one]
  linarith

private lemma fareyList_strictMono (N : ℕ) {i j : ℕ}
    (hi : i < (fareyList N).length) (hj : j < (fareyList N).length) (hij : i < j) :
    (fareyList N)[i] < (fareyList N)[j] := by
  have hp : (fareyList N).Pairwise (· ≤ ·) := Finset.pairwise_sort (fareyFinset N) (· ≤ ·)
  have hnd : (fareyList N).Nodup := Finset.sort_nodup (r := (· ≤ ·)) (s := fareyFinset N)
  have hle : (fareyList N)[i] ≤ (fareyList N)[j] :=
    (List.pairwise_iff_getElem.mp hp) i j hi hj hij
  have hne : (fareyList N)[i] ≠ (fareyList N)[j] := by
    intro heq
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega
  exact lt_of_le_of_ne hle hne

private lemma fareyList_last_eq_one {N : ℕ} (hN : 1 ≤ N) :
    (fareyList N)[(fareyList N).length - 1]'(by
      have hlen : (fareyList N).length = (fareyFinset N).card := Finset.length_sort _
      have hpos : 0 < (fareyFinset N).card := Finset.card_pos.mpr ⟨1, one_mem_fareyFinset hN⟩
      omega) = 1 := by
  set L := fareyList N
  have hlen : L.length = (fareyFinset N).card := Finset.length_sort _
  have hpos : 0 < L.length := by
    rw [hlen]
    exact Finset.card_pos.mpr ⟨1, one_mem_fareyFinset hN⟩
  have h1_mem_L : (1 : ℚ) ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (one_mem_fareyFinset hN)
  obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp h1_mem_L
  have hlast_mem : L[L.length - 1]'(by omega) ∈ fareyFinset N :=
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (l := L) (by omega))
  have hlast_le : L[L.length - 1]'(by omega) ≤ 1 := (fareyFinset_pos_le_one hlast_mem).2
  have hj_eq_last : j = L.length - 1 := by
    by_contra hne
    have hlt : j < L.length - 1 := by omega
    have hj' : j < (fareyList N).length := hj
    have hlen' : L.length - 1 < (fareyList N).length := by
      change L.length - 1 < L.length
      omega
    have hstr := fareyList_strictMono N hj' hlen' hlt
    change L[j] < L[L.length - 1] at hstr
    rw [hj_eq] at hstr
    linarith
  subst hj_eq_last
  exact hj_eq

private lemma sum_fareyFinset_eq_sum_fin (N : ℕ) (f : ℚ → ℝ) :
    ∑ r ∈ fareyFinset N, f r = ∑ i : Fin (fareyList N).length, f (fareyList N)[i] := by
  symm
  refine Finset.sum_bij (fun (i : Fin (fareyList N).length) _ => (fareyList N)[i]) ?_ ?_ ?_ ?_
  · intro i _
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.isLt)
  · intro i1 _ i2 _ heq
    have hnd : (fareyList N).Nodup := Finset.sort_nodup (r := (· ≤ ·)) (s := fareyFinset N)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
  · intro r hr
    have hrL : r ∈ fareyList N := (Finset.mem_sort (· ≤ ·)).mpr hr
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hrL
    exact ⟨⟨j, hj⟩, Finset.mem_univ _, hj_eq⟩
  · intro i _
    rfl

private noncomputable def pt (N : ℕ) (k : ℕ) : ℝ :=
  if hk : k = 0 then 0
  else if hlt : k ≤ (fareyList N).length then (((fareyList N)[k - 1]'(by omega) : ℚ) : ℝ)
  else 1

private lemma pt_zero (N : ℕ) : pt N 0 = 0 := by
  simp [pt]

private lemma pt_succ (N : ℕ) {k : ℕ} (hk : k < (fareyList N).length) :
    pt N (k + 1) = (((fareyList N)[k]'hk : ℚ) : ℝ) := by
  unfold pt
  have h2 : k + 1 ≤ (fareyList N).length := by omega
  simp [h2]

private lemma pt_last {N : ℕ} (hN : 1 ≤ N) : pt N (fareyList N).length = 1 := by
  have hlen : (fareyList N).length = (fareyFinset N).card := Finset.length_sort _
  have hpos : 0 < (fareyList N).length := by
    rw [hlen]
    exact Finset.card_pos.mpr ⟨1, one_mem_fareyFinset hN⟩
  unfold pt
  have hne : (fareyList N).length ≠ 0 := by omega
  simp only [hne, ↓reduceDIte, le_refl]
  have hlast := fareyList_last_eq_one hN
  exact_mod_cast hlast

private lemma pt_lt_pt_succ {N : ℕ} {k : ℕ} (hk : k < (fareyList N).length) :
    pt N k < pt N (k + 1) := by
  rw [pt_succ N hk]
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [pt_zero]
    have hmem : (fareyList N)[0]'hk ∈ fareyFinset N :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk)
    exact_mod_cast (fareyFinset_pos_le_one hmem).1
  · unfold pt
    have hle : k ≤ (fareyList N).length := le_of_lt hk
    simp only [hk0, ↓reduceDIte, hle]
    have hstr := fareyList_strictMono N (by omega : k - 1 < (fareyList N).length) hk (by omega)
    exact_mod_cast hstr

private lemma fareyCount_eq_on_Ioo (N : ℕ) {k : ℕ} (hk : k < (fareyList N).length)
    {x : ℝ} (hx : x ∈ Set.Ioo (pt N k) (pt N (k + 1))) :
    fareyCount N x = (k : ℝ) := by
  unfold fareyCount
  rw [sum_fareyFinset_eq_sum_fin N (fun r => Set.indicator (Set.Ici (r : ℝ)) (fun _ => (1 : ℝ)) x)]
  have hterm : ∀ i : Fin (fareyList N).length,
      Set.indicator (Set.Ici (((fareyList N)[i] : ℚ) : ℝ)) (fun _ => (1 : ℝ)) x =
        if i.val < k then (1 : ℝ) else 0 := by
    intro i
    split_ifs with hik
    · apply Set.indicator_of_mem
      rw [Set.mem_Ici]
      have hk0 : k ≠ 0 := by omega
      have hptk : pt N k = (((fareyList N)[k - 1]'(by omega) : ℚ) : ℝ) := by
        unfold pt
        simp [hk0, le_of_lt hk]
      have hle_q : (fareyList N)[i] ≤ (fareyList N)[k - 1]'(by omega) := by
        rcases eq_or_lt_of_le (show i.val ≤ k - 1 by omega) with heq | hlt
        · simp [heq]
        · exact le_of_lt (fareyList_strictMono N i.isLt (by omega) hlt)
      have hle_r : (((fareyList N)[i] : ℚ) : ℝ) ≤ pt N k := by
        rw [hptk]
        exact_mod_cast hle_q
      linarith [hx.1]
    · apply Set.indicator_of_notMem
      rw [Set.mem_Ici, not_le]
      have hge : k ≤ i.val := not_lt.mp hik
      have hle_q : (fareyList N)[k]'hk ≤ (fareyList N)[i] := by
        rcases eq_or_lt_of_le hge with heq | hlt
        · simp [heq]
        · exact le_of_lt (fareyList_strictMono N hk i.isLt hlt)
      have hle_r : pt N (k + 1) ≤ (((fareyList N)[i] : ℚ) : ℝ) := by
        rw [pt_succ N hk]
        exact_mod_cast hle_q
      linarith [hx.2]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : ((Finset.univ : Finset (Fin (fareyList N).length)).filter fun i => i.val < k).card = k := by
    have heq : (Finset.univ : Finset (Fin (fareyList N).length)).filter (fun i => i.val < k) =
        (Finset.range k).attach.image fun j => ⟨j.val, lt_trans (Finset.mem_range.mp j.property) hk⟩ := by
      ext ⟨m, hm⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Fin.mk.injEq, Subtype.exists]
      constructor
      · intro hmk
        exact ⟨m, Finset.mem_range.mpr hmk, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact Finset.mem_range.mp ha
    rw [heq, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro a b h
      exact Subtype.ext (congrArg Fin.val h)
  exact_mod_cast hcard

private lemma integral_sq_linear {a b k K : ℝ} (hK : K ≠ 0) :
    ∫ x in a..b, (k - x * K) ^ 2 = ((b * K - k) ^ 3 - (a * K - k) ^ 3) / (3 * K) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => (t * K - k) ^ 3 / (3 * K)) ((k - x * K) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t * K - k) K x := by
      simpa using ((hasDerivAt_id x).mul_const K).sub_const k
    have h2 : HasDerivAt (fun t : ℝ => (t * K - k) ^ 3) (3 * (x * K - k) ^ 2 * K) x := by
      have hm : HasDerivAt (fun t : ℝ => (t * K - k) * (t * K - k) * (t * K - k))
          ((K * (x * K - k) + (x * K - k) * K) * (x * K - k) +
            (x * K - k) * (x * K - k) * K) x := (h1.mul h1).mul h1
      have hfun : (fun t : ℝ => (t * K - k) * (t * K - k) * (t * K - k)) =
          fun t : ℝ => (t * K - k) ^ 3 := by ext t; ring
      have hval : (K * (x * K - k) + (x * K - k) * K) * (x * K - k) +
          (x * K - k) * (x * K - k) * K = 3 * (x * K - k) ^ 2 * K := by ring
      rw [hfun, hval] at hm
      exact hm
    have h3 : HasDerivAt (fun t : ℝ => (t * K - k) ^ 3 / (3 * K))
        ((3 * (x * K - k) ^ 2 * K) / (3 * K)) x := h2.div_const (3 * K)
    have hsimp : (3 * (x * K - k) ^ 2 * K) / (3 * K) = (k - x * K) ^ 2 := by
      field_simp [hK]
      ring
    rwa [hsimp] at h3
  have hcont : Continuous (fun x : ℝ => (k - x * K) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  ring

private lemma piece_integrable_and_eq (N : ℕ) {k : ℕ} (hk : k < (fareyList N).length) :
    IntervalIntegrable (fun x : ℝ => (fareyCount N x - x * ((fareyList N).length : ℝ)) ^ 2)
      volume (pt N k) (pt N (k + 1)) ∧
    ∫ x in (pt N k)..(pt N (k + 1)), (fareyCount N x - x * ((fareyList N).length : ℝ)) ^ 2 =
      ((pt N (k + 1) * ((fareyList N).length : ℝ) - (k : ℝ)) ^ 3 -
        (pt N k * ((fareyList N).length : ℝ) - (k : ℝ)) ^ 3) / (3 * ((fareyList N).length : ℝ)) := by
  set a := pt N k
  set b := pt N (k + 1)
  set K : ℝ := ((fareyList N).length : ℝ)
  have hab : a < b := pt_lt_pt_succ hk
  have hK_ne : K ≠ 0 := by
    have : 0 < (fareyList N).length := by omega
    dsimp only [K]
    exact_mod_cast this.ne'
  have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b →
      (fareyCount N x - x * K) ^ 2 = ((k : ℝ) - x * K) ^ 2 := by
    have hne_ae : ∀ᵐ x ∂volume, x ≠ b := by
      rw [ae_iff]
      simp
    filter_upwards [hne_ae] with x hxb hxmem
    rw [Set.uIoc_of_le hab.le] at hxmem
    have hxoo : x ∈ Set.Ioo a b := ⟨hxmem.1, lt_of_le_of_ne hxmem.2 hxb⟩
    rw [fareyCount_eq_on_Ioo N hk hxoo]
  have hcont : Continuous (fun x : ℝ => ((k : ℝ) - x * K) ^ 2) := by fun_prop
  have hint_poly : IntervalIntegrable (fun x : ℝ => ((k : ℝ) - x * K) ^ 2) volume a b :=
    hcont.intervalIntegrable a b
  have hint : IntervalIntegrable (fun x : ℝ => (fareyCount N x - x * K) ^ 2) volume a b :=
    hint_poly.congr_ae (ae_restrict_iff' measurableSet_uIoc |>.mpr (hae.mono fun x hx hmem => (hx hmem).symm))
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_congr_ae hae]
  exact integral_sq_linear hK_ne

private lemma sum_range_succ_div (K : ℕ) (hK : 0 < K) :
    ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) / (K : ℝ) = ((K : ℝ) + 1) / 2 := by
  have hsum_nat : 2 * ∑ k ∈ Finset.range K, (k + 1) = K * (K + 1) := by
    clear hK
    induction K with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      nlinarith
  have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hsum_r : 2 * ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) = (K : ℝ) * ((K : ℝ) + 1) := by
    have hcast : ((2 * ∑ k ∈ Finset.range K, (k + 1) : ℕ) : ℝ) = ((K * (K + 1) : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
    exact hcast
  rw [← Finset.sum_div]
  field_simp [hK_ne]
  linarith

theorem main :
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro N hN
  have hN1 : 1 ≤ N := by omega
  set K : ℕ := (fareyList N).length
  have hlen : K = (fareyFinset N).card := Finset.length_sort _
  have hK_pos : 0 < K := by
    rw [hlen]
    exact Finset.card_pos.mpr ⟨1, one_mem_fareyFinset hN1⟩
  have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast hK_pos.ne'
  change ∑ i : Fin K,
      ((((fareyList N)[i] : ℚ) : ℝ) - ((i.val + 1 : ℕ) : ℝ) / (K : ℝ)) ^ 2 =
    (1 / (K : ℝ)) *
      (∫ x in (0 : ℝ)..(1 : ℝ), (fareyCount N x - x * (K : ℝ)) ^ 2) -
    1 / (3 * (K : ℝ))
  have hint_total :
      ∫ x in (0 : ℝ)..(1 : ℝ), (fareyCount N x - x * (K : ℝ)) ^ 2 =
        ∑ k ∈ Finset.range K,
          ∫ x in (pt N k)..(pt N (k + 1)), (fareyCount N x - x * (K : ℝ)) ^ 2 := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := pt N) (n := K)
      (f := fun x : ℝ => (fareyCount N x - x * (K : ℝ)) ^ 2) (μ := MeasureTheory.volume)
      (fun k hk => (piece_integrable_and_eq N hk).1)
    rw [pt_zero N, pt_last hN1] at hadj
    exact hadj.symm
  have hpieces :
      ∑ k ∈ Finset.range K,
          ∫ x in (pt N k)..(pt N (k + 1)), (fareyCount N x - x * (K : ℝ)) ^ 2 =
        ∑ k ∈ Finset.range K,
          ((pt N (k + 1) * (K : ℝ) - (k : ℝ)) ^ 3 - (pt N k * (K : ℝ) - (k : ℝ)) ^ 3) /
            (3 * (K : ℝ)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    exact (piece_integrable_and_eq N (Finset.mem_range.mp hk)).2
  let δ : ℕ → ℝ := fun k => pt N k - (k : ℝ) / (K : ℝ)
  have hδ0 : δ 0 = 0 := by
    simp [δ, pt_zero]
  have hδK : δ K = 0 := by
    dsimp only [δ]
    rw [show pt N K = 1 from pt_last hN1]
    field_simp [hK_ne]
    ring
  have hterm_exp : ∀ k ∈ Finset.range K,
      ((pt N (k + 1) * (K : ℝ) - (k : ℝ)) ^ 3 - (pt N k * (K : ℝ) - (k : ℝ)) ^ 3) / (3 * (K : ℝ)) =
        (K : ℝ) ^ 2 / 3 * (δ (k + 1) ^ 3 - δ k ^ 3) +
        (K : ℝ) * δ (k + 1) ^ 2 +
        δ (k + 1) +
        1 / (3 * (K : ℝ)) := by
    intro k _
    have h1 : pt N (k + 1) * (K : ℝ) - (k : ℝ) = (K : ℝ) * δ (k + 1) + 1 := by
      dsimp only [δ]
      push_cast
      field_simp [hK_ne]
      ring
    have h2 : pt N k * (K : ℝ) - (k : ℝ) = (K : ℝ) * δ k := by
      dsimp only [δ]
      field_simp [hK_ne]
    rw [h1, h2]
    field_simp [hK_ne]
    ring
  have htelesc : ∑ k ∈ Finset.range K, (δ (k + 1) ^ 3 - δ k ^ 3) = 0 := by
    rw [Finset.sum_range_sub (fun k => δ k ^ 3) K, hδK, hδ0]
    norm_num
  have hsum_δ : ∑ k ∈ Finset.range K, δ (k + 1) = 0 := by
    have hrew : ∑ k ∈ Finset.range K, δ (k + 1) =
        (∑ i : Fin K, (((fareyList N)[i] : ℚ) : ℝ)) -
          ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) / (K : ℝ) := by
      have h1 : ∑ k ∈ Finset.range K, δ (k + 1) =
          (∑ k ∈ Finset.range K, pt N (k + 1)) -
            ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) / (K : ℝ) := by
        rw [← Finset.sum_sub_distrib]
      rw [h1]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range (fun k => pt N (k + 1)) K]
      refine Finset.sum_congr rfl fun i _ => pt_succ N i.isLt
    rw [hrew, ← sum_fareyFinset_eq_sum_fin N (fun r => (r : ℝ)), sum_fareyFinset_eq hN1,
      ← hlen, sum_range_succ_div K hK_pos]
    ring
  have hsum_δ_sq : ∑ k ∈ Finset.range K, δ (k + 1) ^ 2 =
      ∑ i : Fin K, ((((fareyList N)[i] : ℚ) : ℝ) - ((i.val + 1 : ℕ) : ℝ) / (K : ℝ)) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => δ (k + 1) ^ 2) K]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [δ]
    rw [pt_succ N i.isLt]
    push_cast
    rfl
  set A : ℝ := ∑ i : Fin K, ((((fareyList N)[i] : ℚ) : ℝ) - ((i.val + 1 : ℕ) : ℝ) / (K : ℝ)) ^ 2
  have hint_eval :
      ∫ x in (0 : ℝ)..(1 : ℝ), (fareyCount N x - x * (K : ℝ)) ^ 2 =
        (K : ℝ) * A + 1 / 3 := by
    rw [hint_total, hpieces, Finset.sum_congr rfl hterm_exp]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [htelesc, hsum_δ, hsum_δ_sq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hK_ne]
    ring
  rw [hint_eval]
  change A = (1 / (K : ℝ)) * ((K : ℝ) * A + 1 / 3) - 1 / (3 * (K : ℝ))
  field_simp [hK_ne]
  ring

end OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 :=
  OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1.main
