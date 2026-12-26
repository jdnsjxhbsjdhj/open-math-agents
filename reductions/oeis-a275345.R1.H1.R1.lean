import OMAReductions.R_oeis_a275345_R1
import Mathlib

/-!
Exact chain-polynomial characterization of the spectral radius of the modified
divisor block in `oeis-a275345.R1.H1`.

For every integer `n > 1`, let `chainCount n r` count strict divisor chains
`1 = d_0 < d_1 < ... < d_r = n` with `d_i ∣ d_{i+1}`, and let
`chainF n t = ∑ r ∈ Finset.range (n + 1), (chainCount n r : ℝ) * t⁻¹ ^ r`.
We prove that the extremal root norm `r n` equals `1 + t_n`, where `t_n > 0`
is the unique positive root of `chainF n t = 1 + t`. The proof constructs the
exact eigenvector `(1, chainF d t_n, t_n)` for `λ = 1 + t_n` and bounds all
other eigenvalues via the triangle inequality and strong induction on divisors
(no Perron-Frobenius theorem required).

We then prove strict divisibility monotonicity (`1 < d < n → d ∣ n → r d < r n`),
use exact rational evaluations to isolate `Ω = 0, 1, 2` and signature `{3}`
from all larger `Ω`, and reduce `oeis-a275345.R1.H1` to the pure
chain-polynomial statement for `3 ≤ Ω` with signature ≠ `{3}`.
-/

namespace OMA.R_oeis_a275345_R1_H1_R1

open OMA.S_oeis_a275345 Matrix Polynomial
open scoped NNReal

/-- Number of strict divisor chains `1 = d_0 < d_1 < ... < d_r = d` with `d_i ∣ d_{i+1}`. -/
private def chainCount (d : ℕ) : ℕ → ℕ
  | 0 => if d = 1 then 1 else 0
  | r + 1 =>
    if d ≤ 1 then 0
    else ∑ e ∈ d.properDivisors, chainCount e r

/-- Chain generating function evaluated at `t⁻¹`. -/
private noncomputable def chainF (d : ℕ) (t : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (d + 1), (chainCount d r : ℝ) * t⁻¹ ^ r

lemma chainCount_zero_of_gt {d : ℕ} (hd : 1 < d) : chainCount d 0 = 0 := by
  simp [chainCount, hd.ne']

lemma chainCount_one_eq_one {d : ℕ} (hd : 1 < d) : chainCount d 1 = 1 := by
  have hle : ¬ d ≤ 1 := by omega
  simp only [chainCount, if_neg hle]
  have hmem : 1 ∈ d.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd d, hd⟩
  rw [Finset.sum_eq_single 1]
  · simp [chainCount]
  · intro e _ he; simp [chainCount, he]
  · intro h; exact absurd hmem h

lemma chainCount_eq_zero_of_gt {d r : ℕ} (hd : 0 < d) (hr : d ≤ r) :
    d ≠ 1 → chainCount d r = 0 := by
  induction d using Nat.strong_induction_on generalizing r with
  | h d ih =>
    intro hne
    have hd1 : 1 < d := by omega
    cases r with
    | zero => omega
    | succ r =>
      have hle : ¬ d ≤ 1 := by omega
      simp only [chainCount, if_neg hle]
      apply Finset.sum_eq_zero
      intro e he
      have ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hdvd hd
      by_cases he1 : e = 1
      · subst he1
        cases r with
        | zero => omega
        | succ r => simp [chainCount]
      · exact ih e hlt he_pos (by omega) he1

lemma chainCount_eq_zero_of_lt {d r : ℕ} (hd : 0 < d) (hr : d < r) :
    chainCount d r = 0 := by
  by_cases h1 : d = 1
  · subst h1
    cases r with
    | zero => omega
    | succ r => simp [chainCount]
  · exact chainCount_eq_zero_of_gt hd (by omega) h1

lemma chainF_one (t : ℝ) : chainF 1 t = 1 := by
  simp [chainF, Finset.sum_range_succ, chainCount]

lemma chainF_eq_sum_range {d M : ℕ} (hd : 0 < d) (hM : d < M) (t : ℝ) :
    chainF d t = ∑ r ∈ Finset.range M, (chainCount d r : ℝ) * t⁻¹ ^ r := by
  unfold chainF
  apply Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ M))
  intro r _ hr
  have : d < r := by
    simp only [Finset.mem_range, not_lt] at hr
    omega
  simp [chainCount_eq_zero_of_lt hd this]

lemma sum_properDivisors_chainF {d : ℕ} (hd : 1 < d) {t : ℝ} (ht : t ≠ 0) :
    ∑ e ∈ d.properDivisors, chainF e t = t * chainF d t := by
  have hd_pos : 0 < d := by omega
  have h1 : ∑ e ∈ d.properDivisors, chainF e t =
      ∑ e ∈ d.properDivisors, ∑ r ∈ Finset.range d, (chainCount e r : ℝ) * t⁻¹ ^ r := by
    apply Finset.sum_congr rfl
    intro e he
    have ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
    exact chainF_eq_sum_range (Nat.pos_of_dvd_of_pos hdvd hd_pos) hlt t
  rw [h1, Finset.sum_comm]
  have h2 : ∑ r ∈ Finset.range d, ∑ e ∈ d.properDivisors, (chainCount e r : ℝ) * t⁻¹ ^ r =
      ∑ r ∈ Finset.range d, (chainCount d (r + 1) : ℝ) * t⁻¹ ^ r := by
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.sum_mul]
    congr 1
    have hle : ¬ d ≤ 1 := by omega
    simp only [chainCount, if_neg hle, Nat.cast_sum]
  rw [h2]
  unfold chainF
  rw [Finset.sum_range_succ']
  simp only [chainCount_zero_of_gt hd, Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [pow_succ']
  field_simp [ht]

lemma chainF_pos {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) : 0 < chainF d t := by
  by_cases h1 : d = 1
  · subst h1; simp [chainF_one]
  · have hd1 : 1 < d := by omega
    unfold chainF
    have hmem : 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    have hterm : 0 < (chainCount d 1 : ℝ) * t⁻¹ ^ 1 := by
      rw [chainCount_one_eq_one hd1]; simp; positivity
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun r => (chainCount d r : ℝ) * t⁻¹ ^ r) (fun r _ => by positivity) hmem)

lemma chainF_strictAntiOn {d : ℕ} (hd : 1 < d) :
    StrictAntiOn (chainF d) (Set.Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  unfold chainF
  have hmem : 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  apply Finset.sum_lt_sum
  · intro r _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ (inv_nonneg.mpr (Set.mem_Ioi.mp hb).le) (inv_anti₀ ha hab.le) r
  · refine ⟨1, hmem, ?_⟩
    rw [chainCount_one_eq_one hd]
    simpa using inv_strictAnti₀ ha hab

lemma chainF_continuousOn (d : ℕ) : ContinuousOn (chainF d) (Set.Ioi (0 : ℝ)) := by
  unfold chainF
  apply continuousOn_finsetSum
  intro r _
  exact continuousOn_const.mul ((continuousOn_inv₀.mono (fun x hx => (Set.mem_Ioi.mp hx).ne')).pow r)

lemma exists_unique_chain_root {n : ℕ} (hn : 1 < n) :
    ∃! t : ℝ, 0 < t ∧ chainF n t = 1 + t := by
  let g (t : ℝ) : ℝ := chainF n t - (1 + t)
  have hanti : StrictAntiOn g (Set.Ioi 0) := fun a ha b hb hab => by
    have hF := chainF_strictAntiOn hn ha hb hab
    dsimp [g]; linarith
  have hcont : ContinuousOn g (Set.Ioi 0) :=
    (chainF_continuousOn n).sub (continuousOn_const.add continuousOn_id)
  have hlo_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hlo : 0 ≤ g (1 / 2) := by
    dsimp [g]
    have hmem : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hge : (2 : ℝ) ≤ chainF n (1 / 2) := by
      unfold chainF
      have hterm : (chainCount n 1 : ℝ) * (1 / 2 : ℝ)⁻¹ ^ 1 = 2 := by
        rw [chainCount_one_eq_one hn]; norm_num
      linarith [Finset.single_le_sum (f := fun r => (chainCount n r : ℝ) * (1 / 2 : ℝ)⁻¹ ^ r)
        (fun r _ => by positivity) hmem]
    linarith
  let M : ℝ := (∑ r ∈ Finset.range (n + 1), (chainCount n r : ℝ)) + 2
  have hM_ge2 : (2 : ℝ) ≤ M := by
    dsimp [M]; linarith [Finset.sum_nonneg (s := Finset.range (n + 1)) (fun r _ => (Nat.cast_nonneg (chainCount n r) : (0 : ℝ) ≤ (chainCount n r : ℝ)))]
  have hM_ge1 : (1 : ℝ) ≤ M := by linarith
  have hhi : g M ≤ 0 := by
    dsimp [g]
    have hF_le : chainF n M ≤ ∑ r ∈ Finset.range (n + 1), (chainCount n r : ℝ) := by
      unfold chainF
      apply Finset.sum_le_sum
      intro r _
      have hpow : M⁻¹ ^ r ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hM_ge1)
      calc (chainCount n r : ℝ) * M⁻¹ ^ r
          ≤ (chainCount n r : ℝ) * 1 := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
        _ = (chainCount n r : ℝ) := mul_one _
    dsimp [M] at hF_le ⊢
    linarith
  have hsub : Set.Icc (1 / 2 : ℝ) M ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le hlo_pos hx.1
  have hmem0 : (0 : ℝ) ∈ Set.Icc (g M) (g (1 / 2)) := ⟨hhi, hlo⟩
  obtain ⟨t, htIcc, hgt⟩ := intermediate_value_Icc' (by linarith : (1 / 2 : ℝ) ≤ M) (hcont.mono hsub) hmem0
  have ht_pos : 0 < t := lt_of_lt_of_le hlo_pos htIcc.1
  refine ⟨t, ⟨ht_pos, by dsimp [g] at hgt; linarith⟩, ?_⟩
  intro s ⟨hs_pos, hgs⟩
  have hgs0 : g s = 0 := by dsimp [g]; linarith
  exact hanti.injOn hs_pos ht_pos (hgs0.trans hgt.symm)

private lemma chain_root_lt_of_lt {n : ℕ} (hn : 1 < n) {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hF : chainF n t = 1 + t) (hFs : chainF n s < 1 + s) :
    t < s := by
  by_contra h
  push Not at h
  rcases eq_or_lt_of_le h with rfl | hst
  · linarith
  · have := chainF_strictAntiOn hn hs ht hst
    linarith

private lemma lt_chain_root_of_gt {n : ℕ} (hn : 1 < n) {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hF : chainF n t = 1 + t) (hFs : 1 + s < chainF n s) :
    s < t := by
  by_contra h
  push Not at h
  rcases eq_or_lt_of_le h with rfl | hts
  · linarith
  · have := chainF_strictAntiOn hn ht hs hts
    linarith

lemma chainCount_le_of_dvd {d n : ℕ} (hd : 1 < d) (hn : 0 < n) (hdvd : d ∣ n) :
    ∀ r : ℕ, chainCount d r ≤ chainCount n r := by
  intro r
  induction r generalizing d n with
  | zero =>
    have hn1 : 1 < n := lt_of_lt_of_le hd (Nat.le_of_dvd hn hdvd)
    simp [chainCount_zero_of_gt hd, chainCount_zero_of_gt hn1]
  | succ r ih =>
    have hn1 : 1 < n := lt_of_lt_of_le hd (Nat.le_of_dvd hn hdvd)
    have hle_d : ¬ d ≤ 1 := by omega
    have hle_n : ¬ n ≤ 1 := by omega
    simp only [chainCount, if_neg hle_d, if_neg hle_n]
    apply Finset.sum_le_sum_of_subset
    intro e he
    have ⟨hed, helt⟩ := Nat.mem_properDivisors.mp he
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans hed hdvd, lt_of_lt_of_le helt (Nat.le_of_dvd hn hdvd)⟩

lemma chainCount_two_lt_of_proper_dvd {d n : ℕ} (hd : 1 < d) (hdvd : d ∣ n) (hlt : d < n) :
    chainCount d 2 < chainCount n 2 := by
  have hle_d : ¬ d ≤ 1 := by omega
  have hle_n : ¬ n ≤ 1 := by omega
  simp only [chainCount, if_neg hle_d, if_neg hle_n]
  have hsub : d.properDivisors ⊆ n.properDivisors := by
    intro e he
    have ⟨hed, helt⟩ := Nat.mem_properDivisors.mp he
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans hed hdvd, lt_trans helt hlt⟩
  have hd_mem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩
  have hd_not : d ∉ d.properDivisors := by simp
  have h1_pos : 0 < chainCount d 1 := by rw [chainCount_one_eq_one hd]; omega
  have hsum_le : ∑ e ∈ d.properDivisors, chainCount e 1 ≤
      ∑ e ∈ n.properDivisors.erase d, chainCount e 1 := by
    apply Finset.sum_le_sum_of_subset
    intro e he
    exact Finset.mem_erase.mpr ⟨fun h => hd_not (h ▸ he), hsub he⟩
  have hsplit := Finset.add_sum_erase n.properDivisors (fun e => chainCount e 1) hd_mem
  calc ∑ e ∈ d.properDivisors, chainCount e 1
      < chainCount d 1 + ∑ e ∈ n.properDivisors.erase d, chainCount e 1 :=
        lt_of_le_of_lt hsum_le (Nat.lt_add_of_pos_left h1_pos)
    _ = ∑ e ∈ n.properDivisors, chainCount e 1 := hsplit

lemma chainF_le_of_dvd {d n : ℕ} (hd : 1 < d) (hdvd : d ∣ n) (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    chainF d t ≤ chainF n t := by
  have hdn : d ≤ n := Nat.le_of_dvd hn hdvd
  rw [chainF_eq_sum_range (by omega) (Nat.lt_succ_of_le hdn) t]
  unfold chainF
  apply Finset.sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast chainCount_le_of_dvd hd hn hdvd r

lemma chainF_lt_of_proper_dvd {d n : ℕ} (hd : 1 < d) (hdvd : d ∣ n) (hlt : d < n)
    {t : ℝ} (ht : 0 < t) :
    chainF d t < chainF n t := by
  rw [chainF_eq_sum_range (by omega) (by omega : d < n + 1) t]
  unfold chainF
  apply Finset.sum_lt_sum
  · intro r _
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast chainCount_le_of_dvd hd (by omega) hdvd r
  · refine ⟨2, Finset.mem_range.mpr (by omega), ?_⟩
    apply mul_lt_mul_of_pos_right _ (by positivity)
    exact_mod_cast chainCount_two_lt_of_proper_dvd hd hdvd hlt

private abbrev DivIdx (n : ℕ) := {i : Fin n // i.val + 1 ∣ n}
private abbrev DivBlock (n : ℕ) : Matrix (DivIdx n) (DivIdx n) ℂ :=
  (B n).submatrix (fun i : DivIdx n => i.val) (fun i : DivIdx n => i.val)

private noncomputable def radius (k : ℕ) : ℝ≥0 :=
  max ((DivBlock k).charpoly.roots.toFinset.sup (fun z => ‖z‖₊)) 1

private def idxOfDiv {n d : ℕ} (hd_pos : 0 < d) (hd_le : d ≤ n) (hdvd : d ∣ n) : DivIdx n :=
  ⟨⟨d - 1, by omega⟩, by simpa [show d - 1 + 1 = d by omega] using hdvd⟩

private lemma radius_eq_of_chain_root {n : ℕ} (hn : 1 < n) {t : ℝ}
    (ht_pos : 0 < t) (hF : chainF n t = 1 + t) :
    (radius n : ℝ) = 1 + t := by
  have hn_pos : 0 < n := by omega
  let lam : ℂ := ((1 + t : ℝ) : ℂ)
  let v : DivIdx n → ℂ := fun i =>
    if i.val.val + 1 = n then (t : ℂ) else (chainF (i.val.val + 1) t : ℂ)
  have mulVec_eq (i : DivIdx n) (w : DivIdx n → ℂ) (f : ℕ → ℂ)
      (hf : ∀ j : DivIdx n, j.val.val + 1 ≠ n → w j = f (j.val.val + 1)) :
      (DivBlock n).mulVec w i =
        if i.val.val + 1 = 1 then
          f 1 + w (idxOfDiv hn_pos le_rfl dvd_rfl)
        else if i.val.val + 1 = n then
          ∑ e ∈ n.properDivisors, f e
        else
          ∑ e ∈ (i.val.val + 1).divisors, f e := by
    unfold Matrix.mulVec dotProduct DivBlock
    simp only [Matrix.submatrix_apply, B]
    set d := i.val.val + 1 with hd_def
    have hd_pos : 0 < d := by omega
    have hd_le : d ≤ n := Nat.le_of_dvd hn_pos i.property
    by_cases hd1 : d = 1
    · rw [if_pos hd1]
      have hi0 : i.val.val = 0 := by omega
      have hsum : (∑ j : DivIdx n,
          (if j.val.val + 1 = n then (if i.val.val = 0 then (1 : ℂ) else 0)
            else if j.val.val + 1 ∣ d then 1 else 0) * w j) =
        (∑ j : DivIdx n, ((if j = idxOfDiv (by omega : 0 < 1) (by omega : 1 ≤ n) (one_dvd n) then f 1 else 0) +
          (if j = idxOfDiv hn_pos le_rfl dvd_rfl then w (idxOfDiv hn_pos le_rfl dvd_rfl) else 0))) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases htop : j.val.val + 1 = n
        · have hj_eq : j = idxOfDiv hn_pos le_rfl dvd_rfl := by
            apply Subtype.ext; apply Fin.ext; simp [idxOfDiv]; omega
          have hj_ne1 : j ≠ idxOfDiv (by omega : 0 < 1) (by omega : 1 ≤ n) (one_dvd n) := by
            intro h; have := congrArg (fun x : DivIdx n => x.val.val + 1) h; simp [idxOfDiv] at this; omega
          rw [if_pos htop, if_pos hi0, one_mul, if_neg hj_ne1, if_pos hj_eq, zero_add, hj_eq]
        · by_cases h1j : j.val.val + 1 = 1
          · have hj_eq : j = idxOfDiv (by omega : 0 < 1) (by omega : 1 ≤ n) (one_dvd n) := by
              apply Subtype.ext; apply Fin.ext; simp [idxOfDiv]; omega
            have hj_nen : j ≠ idxOfDiv hn_pos le_rfl dvd_rfl := by
              intro h; have := congrArg (fun x : DivIdx n => x.val.val + 1) h; simp [idxOfDiv] at this; omega
            rw [if_neg htop, hd1, if_pos (by rw [h1j]), one_mul, hf j htop, h1j, if_pos hj_eq, if_neg hj_nen, add_zero]
          · have hj_ne1 : j ≠ idxOfDiv (by omega : 0 < 1) (by omega : 1 ≤ n) (one_dvd n) := by
              intro h; have := congrArg (fun x : DivIdx n => x.val.val + 1) h; simp [idxOfDiv] at this; omega
            have hj_nen : j ≠ idxOfDiv hn_pos le_rfl dvd_rfl := by
              intro h; have := congrArg (fun x : DivIdx n => x.val.val + 1) h; simp [idxOfDiv] at this; omega
            have hnd : ¬ j.val.val + 1 ∣ d := by rw [hd1]; intro hd'; have := Nat.dvd_one.mp hd'; omega
            simp [htop, hnd, hj_ne1, hj_nen]
      rw [hsum, Finset.sum_add_distrib]
      have hs1 : (∑ x : DivIdx n, if x = idxOfDiv (by omega : 0 < 1) (by omega : 1 ≤ n) (one_dvd n) then f 1 else 0) = f 1 := by
        rw [Finset.sum_eq_single (idxOfDiv (by omega : 0 < 1) (by omega : 1 ≤ n) (one_dvd n))]
        · exact if_pos rfl
        · intro b _ hb; exact if_neg hb
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs2 : (∑ x : DivIdx n, if x = idxOfDiv hn_pos le_rfl dvd_rfl then w (idxOfDiv hn_pos le_rfl dvd_rfl) else 0) = w (idxOfDiv hn_pos le_rfl dvd_rfl) := by
        simp [Finset.sum_ite_eq']
      rw [hs1, hs2]
    · rw [if_neg hd1]
      have hi0 : i.val.val ≠ 0 := by omega
      by_cases hdn : d = n
      · rw [if_pos hdn]
        have hsum : (∑ j : DivIdx n,
            (if j.val.val + 1 = n then (if i.val.val = 0 then (1 : ℂ) else 0)
              else if j.val.val + 1 ∣ d then 1 else 0) * w j) =
          ∑ j ∈ (Finset.univ : Finset (DivIdx n)).filter (fun j => j.val.val + 1 < n),
            f (j.val.val + 1) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j _
          by_cases htop : j.val.val + 1 = n
          · simp [htop, hi0]
          · have hj_lt : j.val.val + 1 < n := by have := j.val.isLt; omega
            have hdvd_j : j.val.val + 1 ∣ d := by rw [hdn]; exact j.property
            simp [htop, hj_lt, hdvd_j, hf j htop]
        rw [hsum]
        refine Finset.sum_bij (fun j _ => j.val.val + 1) ?_ ?_ ?_ ?_
        · intro j hj
          exact Nat.mem_properDivisors.mpr ⟨j.property, (Finset.mem_filter.mp hj).2⟩
        · intro j1 _ j2 _ h; apply Subtype.ext; apply Fin.ext; omega
        · intro e he
          have ⟨hed, helt⟩ := Nat.mem_properDivisors.mp he
          refine ⟨idxOfDiv (Nat.pos_of_dvd_of_pos hed hn_pos) helt.le hed, ?_, ?_⟩
          · simp [Finset.mem_filter, idxOfDiv, show e - 1 + 1 = e by have := Nat.pos_of_dvd_of_pos hed hn_pos; omega, helt]
          · simp [idxOfDiv, show e - 1 + 1 = e by have := Nat.pos_of_dvd_of_pos hed hn_pos; omega]
        · intro j _; rfl
      · rw [if_neg hdn]
        have hsum : (∑ j : DivIdx n,
            (if j.val.val + 1 = n then (if i.val.val = 0 then (1 : ℂ) else 0)
              else if j.val.val + 1 ∣ d then 1 else 0) * w j) =
          ∑ j ∈ (Finset.univ : Finset (DivIdx n)).filter (fun j => j.val.val + 1 ∣ d),
            f (j.val.val + 1) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j _
          by_cases htop : j.val.val + 1 = n
          · have hnd : ¬ n ∣ d := fun hd' => hdn (le_antisymm hd_le (Nat.le_of_dvd hd_pos hd'))
            simp [htop, hi0, hnd]
          · by_cases hdvd_j : j.val.val + 1 ∣ d
            · simp [htop, hdvd_j, hf j htop]
            · simp [htop, hdvd_j]
        rw [hsum]
        refine Finset.sum_bij (fun j _ => j.val.val + 1) ?_ ?_ ?_ ?_
        · intro j hj
          exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hj).2, by omega⟩
        · intro j1 _ j2 _ h; apply Subtype.ext; apply Fin.ext; omega
        · intro e he
          have ⟨hed, _⟩ := Nat.mem_divisors.mp he
          have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hed hd_pos
          have he_dvd_n : e ∣ n := dvd_trans hed i.property
          have he_le_n : e ≤ n := le_trans (Nat.le_of_dvd hd_pos hed) hd_le
          refine ⟨idxOfDiv he_pos he_le_n he_dvd_n, ?_, ?_⟩
          · simp [Finset.mem_filter, idxOfDiv, show e - 1 + 1 = e by omega, hed]
          · simp [idxOfDiv, show e - 1 + 1 = e by omega]
        · intro j _; rfl
  -- Step 1: `lam = 1 + t` is an eigenvalue of `DivBlock n` with eigenvector `v`.
  have hv_eig : (DivBlock n).mulVec v = lam • v := by
    funext i
    rw [mulVec_eq i v (fun e => (chainF e t : ℂ)) (fun j hj => by simp [v, hj])]
    simp only [Pi.smul_apply, smul_eq_mul, v, lam]
    set d := i.val.val + 1
    by_cases hd1 : d = 1
    · rw [if_pos hd1, if_neg (by omega : d ≠ n)]
      simp [idxOfDiv, show n - 1 + 1 = n by omega, hd1, chainF_one]
    · rw [if_neg hd1]
      by_cases hdn : d = n
      · rw [if_pos hdn, if_pos hdn]
        have hsum_r : ∑ e ∈ n.properDivisors, chainF e t = t * (1 + t) := by
          rw [sum_properDivisors_chainF hn ht_pos.ne', hF]
        have := congrArg (fun x : ℝ => (x : ℂ)) hsum_r
        simpa [Complex.ofReal_sum, mul_comm] using this
      · rw [if_neg hdn, if_neg hdn]
        have hd_gt1 : 1 < d := by omega
        have hsplit : ∑ e ∈ d.divisors, chainF e t = chainF d t + ∑ e ∈ d.properDivisors, chainF e t := by
          have hmem : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
          have hprop : d.divisors.erase d = d.properDivisors := by
            ext e; simp only [Finset.mem_erase, Nat.mem_divisors, Nat.mem_properDivisors]; constructor
            · rintro ⟨hne, hdvd, _⟩; exact ⟨hdvd, lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne⟩
            · rintro ⟨hdvd, hlt⟩; exact ⟨hlt.ne, hdvd, by omega⟩
          rw [← hprop, Finset.add_sum_erase d.divisors (fun e => chainF e t) hmem]
        have hsum_r : ∑ e ∈ d.divisors, chainF e t = (1 + t) * chainF d t := by
          rw [hsplit, sum_properDivisors_chainF hd_gt1 ht_pos.ne']; ring
        have := congrArg (fun x : ℝ => (x : ℂ)) hsum_r
        simpa [Complex.ofReal_sum] using this
  have hv_ne : v ≠ 0 := by
    intro h
    have := congrFun h (idxOfDiv (by omega : 0 < 1) (by omega : 1 ≤ n) (one_dvd n))
    have h1n : (1 : ℕ) ≠ n := by omega
    simp [v, idxOfDiv, h1n, chainF_one] at this
  have hlam_mem : lam ∈ (DivBlock n).charpoly.roots := by
    rw [Polynomial.mem_roots (DivBlock n).charpoly_monic.ne_zero]
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv_ne, ?_⟩
    rw [Matrix.sub_mulVec, hv_eig]
    have hsm : (Matrix.scalar (DivIdx n) lam).mulVec v = lam • v := by
      funext i; simp [Matrix.scalar_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    rw [hsm, sub_self]
  -- Step 2: Every eigenvalue `μ` satisfies `‖μ‖ ≤ 1 + t`.
  have hbound : ∀ μ ∈ (DivBlock n).charpoly.roots, ‖μ‖ ≤ 1 + t := by
    intro μ hμ
    by_contra hgt
    push Not at hgt
    have hdet : (Matrix.scalar (DivIdx n) μ - DivBlock n).det = 0 := by
      rw [← Matrix.eval_charpoly]
      exact (Polynomial.mem_roots (DivBlock n).charpoly_monic.ne_zero).mp hμ
    obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hw_eig : (DivBlock n).mulVec w = μ • w := by
      have hsm : (Matrix.scalar (DivIdx n) μ).mulVec w = μ • w := by
        funext i; simp [Matrix.scalar_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
      rw [Matrix.sub_mulVec, hsm, sub_eq_zero] at hw_ker
      exact hw_ker.symm
    set s : ℝ := ‖μ‖ - 1 with hs_def
    have hs_gt : t < s := by linarith
    have hs_pos : 0 < s := by linarith
    have hμ1_ge : s ≤ ‖μ - 1‖ := by
      have htri := norm_sub_norm_le μ (1 : ℂ)
      simpa [hs_def] using htri
    have hμ1_pos : 0 < ‖μ - 1‖ := lt_of_lt_of_le hs_pos hμ1_ge
    have hμ1_ne : μ - 1 ≠ 0 := norm_pos_iff.mp hμ1_pos
    let g (d : ℕ) : ℂ := if h : d ∣ n ∧ 0 < d ∧ d ≤ n then w (idxOfDiv h.2.1 h.2.2 h.1) else 0
    have hg_eq (j : DivIdx n) (hj : j.val.val + 1 ≠ n) : w j = g (j.val.val + 1) := by
      have hj_pos : 0 < j.val.val + 1 := by omega
      have hj_le : j.val.val + 1 ≤ n := Nat.le_of_dvd hn_pos j.property
      simp [g, j.property, hj_pos, hj_le, idxOfDiv]
    have hg_bound : ∀ d : ℕ, d ∣ n → 0 < d → d < n → ‖g d‖ ≤ ‖g 1‖ * chainF d s := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro hdvd hd_pos hd_lt
        by_cases hd1 : d = 1
        · subst hd1; simp [chainF_one]
        · have hd_gt1 : 1 < d := by omega
          let i := idxOfDiv hd_pos hd_lt.le hdvd
          have hi_val : i.val.val + 1 = d := by simp [i, idxOfDiv, show d - 1 + 1 = d by omega]
          have heq := congrFun hw_eig i
          rw [mulVec_eq i w g hg_eq, if_neg (by rw [hi_val]; exact hd1), if_neg (by rw [hi_val]; exact hd_lt.ne)] at heq
          simp only [Pi.smul_apply, smul_eq_mul, hi_val] at heq
          have hsplit : ∑ e ∈ d.divisors, g e = g d + ∑ e ∈ d.properDivisors, g e := by
            have hmem : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
            have hprop : d.divisors.erase d = d.properDivisors := by
              ext e; simp [Nat.mem_divisors, Nat.mem_properDivisors]; constructor
              · rintro ⟨hne, he, _⟩; exact ⟨he, lt_of_le_of_ne (Nat.le_of_dvd hd_pos he) hne⟩
              · rintro ⟨he, hlt⟩; exact ⟨hlt.ne, he, by omega⟩
            rw [← hprop, Finset.add_sum_erase d.divisors g hmem]
          rw [hsplit] at heq
          have hwi : w i = g d := by simp [i, g, hdvd, hd_pos, hd_lt.le]
          rw [hwi] at heq
          have hsub : (μ - 1) * g d = ∑ e ∈ d.properDivisors, g e := by linear_combination -heq
          have hnorm : ‖μ - 1‖ * ‖g d‖ ≤ ∑ e ∈ d.properDivisors, ‖g e‖ := by
            rw [← norm_mul, hsub]; exact norm_sum_le _ _
          have hsum_le : ∑ e ∈ d.properDivisors, ‖g e‖ ≤ ‖g 1‖ * (s * chainF d s) := by
            rw [← sum_properDivisors_chainF hd_gt1 hs_pos.ne', Finset.mul_sum]
            apply Finset.sum_le_sum
            intro e he
            have ⟨hed, helt⟩ := Nat.mem_properDivisors.mp he
            exact ih e helt (dvd_trans hed hdvd) (Nat.pos_of_dvd_of_pos hed hd_pos) (lt_trans helt hd_lt)
          have hs_mul : s * ‖g d‖ ≤ s * (‖g 1‖ * chainF d s) := by
            calc s * ‖g d‖ ≤ ‖μ - 1‖ * ‖g d‖ := mul_le_mul_of_nonneg_right hμ1_ge (norm_nonneg _)
              _ ≤ ∑ e ∈ d.properDivisors, ‖g e‖ := hnorm
              _ ≤ ‖g 1‖ * (s * chainF d s) := hsum_le
              _ = s * (‖g 1‖ * chainF d s) := by ring
          exact le_of_mul_le_mul_left hs_mul hs_pos
    -- Show `g 1 ≠ 0`.
    let i1 := idxOfDiv (by omega : 0 < 1) (by omega : 1 ≤ n) (one_dvd n)
    let in_ := idxOfDiv hn_pos le_rfl dvd_rfl
    have hi1_eq := congrFun hw_eig i1
    rw [mulVec_eq i1 w g hg_eq, if_pos (by simp [i1, idxOfDiv])] at hi1_eq
    simp only [Pi.smul_apply, smul_eq_mul] at hi1_eq
    have hg1_eq : w i1 = g 1 := by
      have hc : (1 : ℕ) ∣ n ∧ 0 < 1 ∧ 1 ≤ n := ⟨one_dvd n, by omega, by omega⟩
      simp only [g, dif_pos hc]; rfl
    have htop_eq : w in_ = (μ - 1) * g 1 := by
      change w in_ = (μ - 1) * g 1
      rw [hg1_eq] at hi1_eq
      linear_combination hi1_eq
    have hg1_pos : 0 < ‖g 1‖ := by
      by_contra h0
      have hg1_zero : g 1 = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
      apply hw_ne
      funext j
      by_cases htop : j.val.val + 1 = n
      · have hj_eq : j = in_ := by apply Subtype.ext; apply Fin.ext; simp [in_, idxOfDiv]; omega
        rw [hj_eq, htop_eq, hg1_zero, mul_zero]; rfl
      · have hle := hg_bound (j.val.val + 1) j.property (by omega) (by have := j.val.isLt; omega)
        rw [hg1_zero, norm_zero, zero_mul] at hle
        rw [hg_eq j htop]
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    -- Evaluate at `d = n` to obtain `1 + s ≤ chainF n s`, contradicting `s > t`.
    have hin_eq := congrFun hw_eig in_
    rw [mulVec_eq in_ w g hg_eq, if_neg (by simp [in_, idxOfDiv, show n - 1 + 1 = n by omega, hn.ne']),
        if_pos (by simp [in_, idxOfDiv, show n - 1 + 1 = n by omega])] at hin_eq
    simp only [Pi.smul_apply, smul_eq_mul, htop_eq] at hin_eq
    have hnorm_top : ‖μ‖ * ‖μ - 1‖ * ‖g 1‖ ≤ ∑ e ∈ n.properDivisors, ‖g e‖ := by
      have h1 : ‖μ * ((μ - 1) * g 1)‖ = ‖μ‖ * ‖μ - 1‖ * ‖g 1‖ := by
        simp [mul_assoc]
      rw [← h1, ← hin_eq]
      exact norm_sum_le _ _
    have hsum_top : ∑ e ∈ n.properDivisors, ‖g e‖ ≤ ‖g 1‖ * (s * chainF n s) := by
      rw [← sum_properDivisors_chainF hn hs_pos.ne', Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e he
      have ⟨hed, helt⟩ := Nat.mem_properDivisors.mp he
      exact hg_bound e hed (Nat.pos_of_dvd_of_pos hed hn_pos) helt
    have hchain : (1 + s) * (s * ‖g 1‖) ≤ chainF n s * (s * ‖g 1‖) := by
      have hμ_eq : ‖μ‖ = 1 + s := by linarith
      calc (1 + s) * (s * ‖g 1‖)
          = ‖μ‖ * s * ‖g 1‖ := by rw [hμ_eq]; ring
        _ ≤ ‖μ‖ * ‖μ - 1‖ * ‖g 1‖ := by
          have : ‖μ‖ * s ≤ ‖μ‖ * ‖μ - 1‖ := mul_le_mul_of_nonneg_left hμ1_ge (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ ≤ ∑ e ∈ n.properDivisors, ‖g e‖ := hnorm_top
        _ ≤ ‖g 1‖ * (s * chainF n s) := hsum_top
        _ = chainF n s * (s * ‖g 1‖) := by ring
    have hle_F : 1 + s ≤ chainF n s := le_of_mul_le_mul_right hchain (mul_pos hs_pos hg1_pos)
    have hlt_F : chainF n s < chainF n t := chainF_strictAntiOn hn ht_pos hs_pos hs_gt
    linarith
  -- Combine Step 1 and Step 2.
  have hnorm_lam : (‖lam‖₊ : ℝ) = 1 + t := by
    change ‖((1 + t : ℝ) : ℂ)‖ = 1 + t
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  let s_nn : ℝ≥0 := (DivBlock n).charpoly.roots.toFinset.sup (fun z => ‖z‖₊)
  have hsup_ge : (1 + t : ℝ) ≤ (s_nn : ℝ) := by
    rw [← hnorm_lam]
    exact_mod_cast Finset.le_sup (f := fun z : ℂ => ‖z‖₊) (Multiset.mem_toFinset.mpr hlam_mem)
  have hsup_le : (s_nn : ℝ) ≤ 1 + t := by
    have hnn : s_nn ≤ ⟨1 + t, by linarith⟩ := by
      apply Finset.sup_le
      intro z hz
      exact_mod_cast hbound z (Multiset.mem_toFinset.mp hz)
    exact_mod_cast hnn
  have hsup_eq : (s_nn : ℝ) = 1 + t := le_antisymm hsup_le hsup_ge
  unfold radius
  change ((max s_nn 1 : ℝ≥0) : ℝ) = 1 + t
  rw [NNReal.coe_max, NNReal.coe_one, hsup_eq]
  exact max_eq_left (by linarith)

private lemma radius_one : (radius 1 : ℝ) = 1 := by
  have hsub : DivBlock 1 = 1 := by
    ext i j
    have hi : i.val.val = 0 := by have := i.val.isLt; omega
    have hj : j.val.val = 0 := by have := j.val.isLt; omega
    have hij : i = j := by apply Subtype.ext; apply Fin.ext; omega
    subst hij
    simp [DivBlock, B]
  unfold radius
  rw [hsub]
  have hcard : Fintype.card (DivIdx 1) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨idxOfDiv (by omega) le_rfl dvd_rfl, fun i => ?_⟩
    apply Subtype.ext; apply Fin.ext; have := i.val.isLt; simp [idxOfDiv]
  have hcp : (1 : Matrix (DivIdx 1) (DivIdx 1) ℂ).charpoly = X - C 1 := by
    rw [Matrix.charpoly_one, hcard, pow_one, map_one]
  rw [hcp]
  simp only [Polynomial.roots_X_sub_C, Multiset.toFinset_singleton, Finset.sup_singleton, nnnorm_one,
    NNReal.coe_one, max_self]

private lemma radius_lt_of_proper_dvd {d n : ℕ} (hd : 1 < d) (hdvd : d ∣ n) (hlt : d < n) :
    (radius d : ℝ) < (radius n : ℝ) := by
  obtain ⟨td, ⟨htd_pos, hFd⟩, _⟩ := exists_unique_chain_root hd
  obtain ⟨tn, ⟨htn_pos, hFn⟩, _⟩ := exists_unique_chain_root (lt_trans hd hlt)
  rw [radius_eq_of_chain_root hd htd_pos hFd, radius_eq_of_chain_root (lt_trans hd hlt) htn_pos hFn]
  have h1 : chainF d tn < chainF n tn := chainF_lt_of_proper_dvd hd hdvd hlt htn_pos
  have h2 : chainF d tn < 1 + tn := by linarith
  have hlt_t := chain_root_lt_of_lt hd htd_pos htn_pos hFd h2
  linarith

private lemma radius_le_of_dvd {d n : ℕ} (hd : 1 < d) (hn : 0 < n) (hdvd : d ∣ n) :
    (radius d : ℝ) ≤ (radius n : ℝ) := by
  rcases eq_or_lt_of_le (Nat.le_of_dvd hn hdvd) with rfl | hlt
  · exact le_rfl
  · exact (radius_lt_of_proper_dvd hd hdvd hlt).le

private lemma chainF_prime {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 < t) :
    chainF p t = t⁻¹ := by
  have hp1 : 1 < p := hp.one_lt
  have hpd : p.properDivisors = {1} := by
    ext e; simp only [Nat.mem_properDivisors, Finset.mem_singleton]
    constructor
    · rintro ⟨hdvd, hlt⟩; exact (hp.eq_one_or_self_of_dvd e hdvd).resolve_right hlt.ne
    · rintro rfl; exact ⟨one_dvd p, hp1⟩
  have hsum := sum_properDivisors_chainF hp1 ht.ne'
  rw [hpd, Finset.sum_singleton, chainF_one] at hsum
  field_simp [ht.ne'] at hsum ⊢; linarith

private lemma chainF_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, 1 ≤ k → ∀ {t : ℝ}, 0 < t →
      chainF (p ^ k) t = (1 + t) ^ (k - 1) / t ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro t ht
    cases k with
    | zero => simpa using chainF_prime hp ht
    | succ k =>
      have hgt1 : 1 < p ^ (k + 2) := Nat.one_lt_pow (by omega) hp.one_lt
      have hpd : (p ^ (k + 2)).properDivisors = (Finset.range (k + 2)).image (p ^ ·) := by
        ext e; simp only [Nat.mem_properDivisors, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hdvd, hlt⟩
          obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
          refine ⟨j, ?_, rfl⟩
          by_contra hge; push Not at hge
          have : j = k + 2 := by omega
          subst this; omega
        · rintro ⟨j, hj, rfl⟩
          exact ⟨Nat.pow_dvd_pow p hj.le, Nat.pow_lt_pow_right hp.one_lt hj⟩
      have hsum := sum_properDivisors_chainF hgt1 ht.ne'
      rw [hpd, Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h)] at hsum
      have hprev : ∑ x ∈ Finset.range (k + 2), chainF (p ^ x) t =
          (∑ x ∈ Finset.range (k + 1), chainF (p ^ x) t) + chainF (p ^ (k + 1)) t :=
        Finset.sum_range_succ _ _
      have hprev_sum : ∑ x ∈ Finset.range (k + 1), chainF (p ^ x) t = t * chainF (p ^ (k + 1)) t := by
        have hgt1' : 1 < p ^ (k + 1) := Nat.one_lt_pow (by omega) hp.one_lt
        have hpd' : (p ^ (k + 1)).properDivisors = (Finset.range (k + 1)).image (p ^ ·) := by
          ext e; simp only [Nat.mem_properDivisors, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨hdvd, hlt⟩
            obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
            refine ⟨j, ?_, rfl⟩
            by_contra hge; push Not at hge
            have : j = k + 1 := by omega
            subst this; omega
          · rintro ⟨j, hj, rfl⟩
            exact ⟨Nat.pow_dvd_pow p hj.le, Nat.pow_lt_pow_right hp.one_lt hj⟩
        have hs' := sum_properDivisors_chainF hgt1' ht.ne'
        rw [hpd', Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h)] at hs'
        exact hs'
      rw [hprev, hprev_sum, ih (by omega) ht] at hsum
      have hsimp : t * chainF (p ^ (k + 2)) t = (1 + t) * ((1 + t) ^ k / t ^ (k + 1)) := by
        have : k + 1 - 1 = k := by omega
        rw [this] at hsum; linarith
      have hgoal : k + 2 - 1 = k + 1 := by omega
      rw [hgoal]
      have hp1 : (1 + t) ^ (k + 1) = (1 + t) * (1 + t) ^ k := by ring
      have ht1 : t ^ (k + 2) = t * t ^ (k + 1) := by ring
      rw [hp1, ht1]
      field_simp [ht.ne'] at hsimp ⊢
      linarith

private lemma chainF_mul_prime {a p : ℕ} (ha : 1 < a) (hp : p.Prime) (hnd : ¬ p ∣ a)
    {t : ℝ} (ht : 0 < t) :
    chainF (a * p) t =
      ((∑ e ∈ a.properDivisors, chainF e t) + chainF a t + ∑ e ∈ a.properDivisors, chainF (e * p) t) / t := by
  have hgt1 : 1 < a * p := by nlinarith [hp.one_lt]
  have hsum := sum_properDivisors_chainF hgt1 ht.ne'
  have hsplit : (a * p).properDivisors =
      a.divisors ∪ a.properDivisors.image (· * p) := by
    ext d
    simp only [Nat.mem_properDivisors, Finset.mem_union, Nat.mem_divisors, Finset.mem_image]
    have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hnd).symm
    constructor
    · rintro ⟨hdvd, hlt⟩
      by_cases hpd : p ∣ d
      · obtain ⟨e, rfl⟩ := hpd
        right
        have he_dvd : e ∣ a := (Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa [mul_comm] using hdvd)
        have he_lt : e < a := by nlinarith [hp.pos]
        exact ⟨e, ⟨he_dvd, he_lt⟩, mul_comm e p⟩
      · left
        have hcop_dp : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
        exact ⟨hcop_dp.dvd_of_dvd_mul_right hdvd, by omega⟩
    · rintro (⟨hdvd, _⟩ | ⟨e, he, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_left hdvd p, lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdvd) (by nlinarith [hp.one_lt])⟩
      · exact ⟨Nat.mul_dvd_mul_right he.1 p, Nat.mul_lt_mul_of_pos_right he.2 hp.pos⟩
  have hdisj : Disjoint a.divisors (a.properDivisors.image (· * p)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd1
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hd2
    exact hnd (dvd_trans (dvd_mul_left p e) hd_dvd)
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hp.pos h)] at hsum
  have ha_split : ∑ e ∈ a.divisors, chainF e t = (∑ e ∈ a.properDivisors, chainF e t) + chainF a t := by
    have hmem : a ∈ a.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    have hprop : a.divisors.erase a = a.properDivisors := by
      ext e; simp [Nat.mem_divisors, Nat.mem_properDivisors]; constructor
      · rintro ⟨hne, he, _⟩; exact ⟨he, lt_of_le_of_ne (Nat.le_of_dvd (by omega) he) hne⟩
      · rintro ⟨he, hlt⟩; exact ⟨hlt.ne, he, by omega⟩
    rw [← hprop, ← Finset.add_sum_erase a.divisors (fun e => chainF e t) hmem, add_comm]
  rw [ha_split] at hsum
  field_simp [ht.ne']
  linarith

private lemma chainF_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {t : ℝ} (ht : 0 < t) :
    chainF (p * q) t = t⁻¹ + 2 * t⁻¹ ^ 2 := by
  have hnd : ¬ q ∣ p := fun h => hpq ((hp.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one).symm
  have hpd : p.properDivisors = {1} := by
    ext e; simp only [Nat.mem_properDivisors, Finset.mem_singleton]; constructor
    · rintro ⟨hdvd, hlt⟩; exact (hp.eq_one_or_self_of_dvd e hdvd).resolve_right hlt.ne
    · rintro rfl; exact ⟨one_dvd p, hp.one_lt⟩
  rw [chainF_mul_prime hp.one_lt hq hnd ht, hpd]
  simp [chainF_one, chainF_prime hp ht, chainF_prime hq ht]
  field_simp [ht.ne']; ring

private lemma chainF_p2q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {t : ℝ} (ht : 0 < t) :
    chainF (p ^ 2 * q) t = t⁻¹ + 4 * t⁻¹ ^ 2 + 3 * t⁻¹ ^ 3 := by
  have hnd : ¬ q ∣ p ^ 2 := fun h => hpq ((hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one).symm
  have hpd : (p ^ 2).properDivisors = {1, p} := by
    ext e; simp only [Nat.mem_properDivisors, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨hdvd, hlt⟩
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      interval_cases j
      · left; simp
      · right; simp
      · omega
    · rintro (he | he)
      · subst he; exact ⟨one_dvd _, Nat.one_lt_pow (by omega) hp.one_lt⟩
      · subst he; exact ⟨dvd_pow_self _ (by omega), by nlinarith [hp.one_lt]⟩
  have hp1 : 1 < p ^ 2 := Nat.one_lt_pow (by omega) hp.one_lt
  rw [chainF_mul_prime hp1 hq hnd ht, hpd]
  rw [Finset.sum_pair hp.one_lt.ne, Finset.sum_pair hp.one_lt.ne]
  simp only [one_mul]
  rw [chainF_one, chainF_prime hp ht, chainF_prime hq ht, chainF_pq hp hq hpq ht,
      chainF_prime_pow hp 2 (by omega) ht]
  field_simp [ht.ne']; ring

private lemma chainF_pqr {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {t : ℝ} (ht : 0 < t) :
    chainF (p * q * r) t = t⁻¹ + 6 * t⁻¹ ^ 2 + 6 * t⁻¹ ^ 3 := by
  have hnd : ¬ r ∣ p * q := by
    intro h
    rcases hr.dvd_mul.mp h with h1 | h2
    · exact hpr ((hp.eq_one_or_self_of_dvd r h1).resolve_left hr.ne_one).symm
    · exact hqr ((hq.eq_one_or_self_of_dvd r h2).resolve_left hr.ne_one).symm
  have hpd : (p * q).properDivisors = {1, p, q} := by
    ext e; simp only [Nat.mem_properDivisors, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨hdvd, hlt⟩
      have h := (Nat.dvd_mul).mp hdvd
      obtain ⟨a, b, ha, hb, rfl⟩ := h
      rcases hp.eq_one_or_self_of_dvd a ha with rfl | rfl <;> rcases hq.eq_one_or_self_of_dvd b hb with rfl | rfl
      · left; ring
      · right; right; ring
      · right; left; ring
      · omega
    · rintro (he | he | he)
      · subst he; exact ⟨one_dvd _, by nlinarith [hp.one_lt, hq.one_lt]⟩
      · subst he; exact ⟨dvd_mul_right _ q, by nlinarith [hp.pos, hq.one_lt]⟩
      · subst he; exact ⟨dvd_mul_left _ p, by nlinarith [hp.one_lt, hq.pos]⟩
  have hpq1 : 1 < p * q := by nlinarith [hp.one_lt, hq.one_lt]
  rw [chainF_mul_prime hpq1 hr hnd ht, hpd]
  have h1p : (1 : ℕ) ≠ p := hp.one_lt.ne
  have h1q : (1 : ℕ) ≠ q := hq.one_lt.ne
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    h1p, h1q, hpq, or_self, not_false_eq_true, one_mul]
  rw [chainF_one, chainF_prime hp ht, chainF_prime hq ht, chainF_prime hr ht,
      chainF_pq hp hq hpq ht, chainF_pq hp hr hpr ht, chainF_pq hq hr hqr ht]
  field_simp [ht.ne']; ring

private lemma exists_base_dvd_of_omega_ge_three {n : ℕ} (hn : 0 < n) (h : 3 ≤ (signature n).sum) :
    (∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ n) ∨
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ^ 2 * q ∣ n) ∨
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p * q * r ∣ n) := by
  by_cases h1 : ∃ p ∈ n.primeFactors, 3 ≤ n.factorization p
  · obtain ⟨p, hp, h3⟩ := h1
    have hpp := (Nat.mem_primeFactors.mp hp).1
    left; exact ⟨p, hpp, dvd_trans (Nat.pow_dvd_pow p h3) (Nat.ordProj_dvd n p)⟩
  · by_cases hcard3 : 3 ≤ n.primeFactors.card
    · obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard3
      obtain ⟨p, q, r, hpq, hpr, hqr, hs_eq⟩ := Finset.card_eq_three.mp hs_card
      have hmem : ∀ x ∈ ({p, q, r} : Finset ℕ), x ∈ n.primeFactors := fun x hx => hs_sub (hs_eq ▸ hx)
      have hp := Nat.mem_primeFactors.mp (hmem p (by simp))
      have hq := Nat.mem_primeFactors.mp (hmem q (by simp))
      have hr := Nat.mem_primeFactors.mp (hmem r (by simp))
      right; right
      refine ⟨p, q, r, hp.1, hq.1, hr.1, hpq, hpr, hqr, ?_⟩
      have h12 : p * q ∣ n := (Nat.coprime_primes hp.1 hq.1 |>.mpr hpq).mul_dvd_of_dvd_of_dvd hp.2.1 hq.2.1
      have hcop : Nat.Coprime (p * q) r :=
        ((Nat.coprime_primes hp.1 hr.1).mpr hpr).mul_left ((Nat.coprime_primes hq.1 hr.1).mpr hqr)
      exact hcop.mul_dvd_of_dvd_of_dvd h12 hr.2.1
    · push Not at h1 hcard3
      have hsum_eq : ∑ p ∈ n.primeFactors, n.factorization p = (signature n).sum := rfl
      have hcard_ge2 : 2 ≤ n.primeFactors.card := by
        by_contra hlt; push Not at hlt
        have : ∑ p ∈ n.primeFactors, n.factorization p ≤ ∑ _p ∈ n.primeFactors, 2 :=
          Finset.sum_le_sum (fun p hp => by have := h1 p hp; omega)
        simp only [Finset.sum_const, smul_eq_mul] at this; omega
      have hcard2 : n.primeFactors.card = 2 := by omega
      obtain ⟨p, q, hpq, hS_eq⟩ := Finset.card_eq_two.mp hcard2
      have hp_mem : p ∈ n.primeFactors := by simp [hS_eq]
      have hq_mem : q ∈ n.primeFactors := by simp [hS_eq]
      have hp := Nat.mem_primeFactors.mp hp_mem
      have hq := Nat.mem_primeFactors.mp hq_mem
      have hsum2 : n.factorization p + n.factorization q = (signature n).sum := by
        rw [← hsum_eq, hS_eq, Finset.sum_pair hpq]
      right; left
      by_cases hp2 : 2 ≤ n.factorization p
      · refine ⟨p, q, hp.1, hq.1, hpq, ?_⟩
        have hcop : Nat.Coprime (p ^ 2) q := ((Nat.coprime_primes hp.1 hq.1).mpr hpq).pow_left 2
        exact hcop.mul_dvd_of_dvd_of_dvd (dvd_trans (Nat.pow_dvd_pow p hp2) (Nat.ordProj_dvd n p)) hq.2.1
      · have hq2 : 2 ≤ n.factorization q := by omega
        refine ⟨q, p, hq.1, hp.1, hpq.symm, ?_⟩
        have hcop : Nat.Coprime (q ^ 2) p := ((Nat.coprime_primes hq.1 hp.1).mpr hpq.symm).pow_left 2
        exact hcop.mul_dvd_of_dvd_of_dvd (dvd_trans (Nat.pow_dvd_pow q hq2) (Nat.ordProj_dvd n q)) hp.2.1

private lemma exists_base_dvd_of_omega_ge_four {n : ℕ} (hn : 0 < n) (h : 4 ≤ (signature n).sum) :
    (∃ p : ℕ, p.Prime ∧ p ^ 4 ∣ n) ∨
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ^ 2 * q ∣ n) ∨
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p * q * r ∣ n) := by
  by_cases hcard3 : 3 ≤ n.primeFactors.card
  · obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard3
    obtain ⟨p, q, r, hpq, hpr, hqr, hs_eq⟩ := Finset.card_eq_three.mp hs_card
    have hmem : ∀ x ∈ ({p, q, r} : Finset ℕ), x ∈ n.primeFactors := fun x hx => hs_sub (hs_eq ▸ hx)
    have hp := Nat.mem_primeFactors.mp (hmem p (by simp))
    have hq := Nat.mem_primeFactors.mp (hmem q (by simp))
    have hr := Nat.mem_primeFactors.mp (hmem r (by simp))
    right; right
    refine ⟨p, q, r, hp.1, hq.1, hr.1, hpq, hpr, hqr, ?_⟩
    have h12 : p * q ∣ n := (Nat.coprime_primes hp.1 hq.1 |>.mpr hpq).mul_dvd_of_dvd_of_dvd hp.2.1 hq.2.1
    have hcop : Nat.Coprime (p * q) r :=
      ((Nat.coprime_primes hp.1 hr.1).mpr hpr).mul_left ((Nat.coprime_primes hq.1 hr.1).mpr hqr)
    exact hcop.mul_dvd_of_dvd_of_dvd h12 hr.2.1
  · push Not at hcard3
    have hsum_eq : ∑ p ∈ n.primeFactors, n.factorization p = (signature n).sum := rfl
    by_cases hcard2 : n.primeFactors.card = 2
    · obtain ⟨p, q, hpq, hS_eq⟩ := Finset.card_eq_two.mp hcard2
      have hp := Nat.mem_primeFactors.mp (by simp [hS_eq] : p ∈ n.primeFactors)
      have hq := Nat.mem_primeFactors.mp (by simp [hS_eq] : q ∈ n.primeFactors)
      have hsum2 : n.factorization p + n.factorization q = (signature n).sum := by
        rw [← hsum_eq, hS_eq, Finset.sum_pair hpq]
      right; left
      by_cases hp2 : 2 ≤ n.factorization p
      · refine ⟨p, q, hp.1, hq.1, hpq, ?_⟩
        have hcop : Nat.Coprime (p ^ 2) q := ((Nat.coprime_primes hp.1 hq.1).mpr hpq).pow_left 2
        exact hcop.mul_dvd_of_dvd_of_dvd (dvd_trans (Nat.pow_dvd_pow p hp2) (Nat.ordProj_dvd n p)) hq.2.1
      · have hq2 : 2 ≤ n.factorization q := by omega
        refine ⟨q, p, hq.1, hp.1, hpq.symm, ?_⟩
        have hcop : Nat.Coprime (q ^ 2) p := ((Nat.coprime_primes hq.1 hp.1).mpr hpq.symm).pow_left 2
        exact hcop.mul_dvd_of_dvd_of_dvd (dvd_trans (Nat.pow_dvd_pow q hq2) (Nat.ordProj_dvd n q)) hp.2.1
    · have hcard1 : n.primeFactors.card = 1 := by
        by_contra hne; have : n.primeFactors.card = 0 := by omega
        have hempty := Finset.card_eq_zero.mp this
        rw [hempty, Finset.sum_empty] at hsum_eq; omega
      obtain ⟨p, hS_eq⟩ := Finset.card_eq_one.mp hcard1
      have hp := Nat.mem_primeFactors.mp (by simp [hS_eq] : p ∈ n.primeFactors)
      have h4 : 4 ≤ n.factorization p := by
        rw [← hsum_eq, hS_eq, Finset.sum_singleton] at h; exact h
      left; exact ⟨p, hp.1, dvd_trans (Nat.pow_dvd_pow p h4) (Nat.ordProj_dvd n p)⟩

private lemma eq_prod_primeFactors {k : ℕ} (hk : 0 < k) :
    k = ∏ p ∈ k.primeFactors, p ^ k.factorization p := by
  simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hk.ne').symm

private lemma factorization_pos_of_mem {k p : ℕ} (hk : 0 < k) (hp : p ∈ k.primeFactors) :
    1 ≤ k.factorization p := by
  have h := Nat.mem_primeFactors.mp hp
  exact Nat.Prime.factorization_pos_of_dvd h.1 hk.ne' h.2.1

private lemma card_primeFactors_le_sig_sum {k : ℕ} (hk : 0 < k) :
    k.primeFactors.card ≤ (signature k).sum := by
  have hsum_eq : ∑ p ∈ k.primeFactors, k.factorization p = (signature k).sum := rfl
  rw [← hsum_eq]
  have := Finset.sum_le_sum (s := k.primeFactors) (fun p hp => factorization_pos_of_mem hk hp)
  simpa using this

private lemma radius_omega_le_two_lt_three {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hm2 : (signature m).sum ≤ 2) (hn3 : 3 ≤ (signature n).sum) :
    (radius m : ℝ) < (radius n : ℝ) := by
  have h_low : (radius m : ℝ) < 9 / 4 := by
    have hsum_eq : ∑ p ∈ m.primeFactors, m.factorization p = (signature m).sum := rfl
    by_cases hm1 : m = 1
    · subst hm1; rw [radius_one]; norm_num
    · have hm_gt1 : 1 < m := by omega
      obtain ⟨tm, ⟨htm_pos, hFm⟩, _⟩ := exists_unique_chain_root hm_gt1
      rw [radius_eq_of_chain_root hm_gt1 htm_pos hFm]
      have hle_eval : chainF m (5 / 4) < 1 + 5 / 4 := by
        have hcard_le : m.primeFactors.card ≤ 2 := le_trans (card_primeFactors_le_sig_sum hm) hm2
        by_cases hcard1 : m.primeFactors.card = 1
        · obtain ⟨p, hS_eq⟩ := Finset.card_eq_one.mp hcard1
          have hp_mem : p ∈ m.primeFactors := by simp [hS_eq]
          have hp := Nat.mem_primeFactors.mp hp_mem
          have hk_le : m.factorization p ≤ 2 := by rw [← hsum_eq, hS_eq, Finset.sum_singleton] at hm2; exact hm2
          have hk_pos : 1 ≤ m.factorization p := factorization_pos_of_mem hm hp_mem
          have hm_eq : m = p ^ (m.factorization p) := by
            have h := eq_prod_primeFactors hm
            rw [hS_eq, Finset.prod_singleton] at h; exact h
          rw [hm_eq, chainF_prime_pow hp.1 _ hk_pos (by norm_num)]
          interval_cases m.factorization p <;> norm_num
        · have hcard2 : m.primeFactors.card = 2 := by
            by_contra hne
            have hc0 : m.primeFactors.card = 0 := by omega
            have h1 : m = 1 := by
              rw [eq_prod_primeFactors hm, Finset.card_eq_zero.mp hc0, Finset.prod_empty]
            exact hm1 h1
          obtain ⟨p, q, hpq, hS_eq⟩ := Finset.card_eq_two.mp hcard2
          have hp_mem : p ∈ m.primeFactors := by simp [hS_eq]
          have hq_mem : q ∈ m.primeFactors := by simp [hS_eq]
          have hp := Nat.mem_primeFactors.mp hp_mem
          have hq := Nat.mem_primeFactors.mp hq_mem
          have hfp_pos : 1 ≤ m.factorization p := factorization_pos_of_mem hm hp_mem
          have hfq_pos : 1 ≤ m.factorization q := factorization_pos_of_mem hm hq_mem
          have hfp_eq : m.factorization p = 1 := by rw [← hsum_eq, hS_eq, Finset.sum_pair hpq] at hm2; omega
          have hfq_eq : m.factorization q = 1 := by rw [← hsum_eq, hS_eq, Finset.sum_pair hpq] at hm2; omega
          have hm_eq : m = p * q := by
            have h := eq_prod_primeFactors hm
            rw [hS_eq, Finset.prod_pair hpq, hfp_eq, hfq_eq, pow_one, pow_one] at h
            exact h
          rw [hm_eq, chainF_pq hp.1 hq.1 hpq (by norm_num)]
          norm_num
      have htm_lt := chain_root_lt_of_lt hm_gt1 htm_pos (by norm_num) hFm hle_eval
      linarith
  have h_high : (9 / 4 : ℝ) < (radius n : ℝ) := by
    rcases exists_base_dvd_of_omega_ge_three hn hn3 with ⟨p, hp, hdvd⟩ | ⟨p, q, hp, hq, hpq, hdvd⟩ | ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr, hdvd⟩
    · have hp3 : 1 < p ^ 3 := Nat.one_lt_pow (by omega) hp.one_lt
      obtain ⟨t, ⟨ht_pos, hFt⟩, _⟩ := exists_unique_chain_root hp3
      have hgt : 1 + (5 / 4 : ℝ) < chainF (p ^ 3) (5 / 4) := by
        rw [chainF_prime_pow hp 3 (by omega) (by norm_num)]; norm_num
      have hlt_t := lt_chain_root_of_gt hp3 ht_pos (by norm_num) hFt hgt
      have hr_le := radius_le_of_dvd hp3 hn hdvd
      rw [radius_eq_of_chain_root hp3 ht_pos hFt] at hr_le; linarith
    · have h1 : 1 < p ^ 2 * q := by nlinarith [hp.one_lt, hq.one_lt]
      obtain ⟨t, ⟨ht_pos, hFt⟩, _⟩ := exists_unique_chain_root h1
      have hgt : 1 + (5 / 4 : ℝ) < chainF (p ^ 2 * q) (5 / 4) := by
        rw [chainF_p2q hp hq hpq (by norm_num)]; norm_num
      have hlt_t := lt_chain_root_of_gt h1 ht_pos (by norm_num) hFt hgt
      have hr_le := radius_le_of_dvd h1 hn hdvd
      rw [radius_eq_of_chain_root h1 ht_pos hFt] at hr_le; linarith
    · have h1 : 1 < p * q * r := by have := Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.mul_pos hq.pos hr.pos); nlinarith [hq.one_lt, hr.one_lt]
      obtain ⟨t, ⟨ht_pos, hFt⟩, _⟩ := exists_unique_chain_root h1
      have hgt : 1 + (5 / 4 : ℝ) < chainF (p * q * r) (5 / 4) := by
        rw [chainF_pqr hp hq hr hpq hpr hqr (by norm_num)]; norm_num
      have hlt_t := lt_chain_root_of_gt h1 ht_pos (by norm_num) hFt hgt
      have hr_le := radius_le_of_dvd h1 hn hdvd
      rw [radius_eq_of_chain_root h1 ht_pos hFt] at hr_le; linarith
  linarith

private lemma radius_sig_three_lt_omega_ge_four {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hm_sig : signature m = {3}) (hn4 : 4 ≤ (signature n).sum) :
    (radius m : ℝ) < (radius n : ℝ) := by
  have h_low : (radius m : ℝ) < 5 / 2 := by
    have hcard : m.primeFactors.card = 1 := by
      have : (signature m).card = 1 := by rw [hm_sig]; simp
      simpa [signature] using this
    obtain ⟨p, hS_eq⟩ := Finset.card_eq_one.mp hcard
    have hp := Nat.mem_primeFactors.mp (by simp [hS_eq] : p ∈ m.primeFactors)
    have hfp : m.factorization p = 3 := by
      have : (signature m).sum = 3 := by rw [hm_sig]; simp
      change ∑ q ∈ m.primeFactors, m.factorization q = 3 at this
      rw [hS_eq, Finset.sum_singleton] at this; exact this
    have hm_eq : m = p ^ 3 := by
      have h := eq_prod_primeFactors hm
      rw [hS_eq, Finset.prod_singleton, hfp] at h
      exact h
    have hp3 : 1 < p ^ 3 := Nat.one_lt_pow (by omega) hp.1.one_lt
    obtain ⟨tm, ⟨htm_pos, hFm⟩, _⟩ := exists_unique_chain_root hp3
    rw [hm_eq, radius_eq_of_chain_root hp3 htm_pos hFm]
    have hlt_eval : chainF (p ^ 3) (3 / 2) < 1 + 3 / 2 := by
      rw [chainF_prime_pow hp.1 3 (by omega) (by norm_num)]; norm_num
    have hlt_t := chain_root_lt_of_lt hp3 htm_pos (by norm_num) hFm hlt_eval
    linarith
  have h_high : (5 / 2 : ℝ) < (radius n : ℝ) := by
    rcases exists_base_dvd_of_omega_ge_four hn hn4 with ⟨p, hp, hdvd⟩ | ⟨p, q, hp, hq, hpq, hdvd⟩ | ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr, hdvd⟩
    · have hp4 : 1 < p ^ 4 := Nat.one_lt_pow (by omega) hp.one_lt
      obtain ⟨t, ⟨ht_pos, hFt⟩, _⟩ := exists_unique_chain_root hp4
      have hgt : 1 + (3 / 2 : ℝ) < chainF (p ^ 4) (3 / 2) := by
        rw [chainF_prime_pow hp 4 (by omega) (by norm_num)]; norm_num
      have hlt_t := lt_chain_root_of_gt hp4 ht_pos (by norm_num) hFt hgt
      have hr_le := radius_le_of_dvd hp4 hn hdvd
      rw [radius_eq_of_chain_root hp4 ht_pos hFt] at hr_le; linarith
    · have h1 : 1 < p ^ 2 * q := by nlinarith [hp.one_lt, hq.one_lt]
      obtain ⟨t, ⟨ht_pos, hFt⟩, _⟩ := exists_unique_chain_root h1
      have hgt : 1 + (3 / 2 : ℝ) < chainF (p ^ 2 * q) (3 / 2) := by
        rw [chainF_p2q hp hq hpq (by norm_num)]; norm_num
      have hlt_t := lt_chain_root_of_gt h1 ht_pos (by norm_num) hFt hgt
      have hr_le := radius_le_of_dvd h1 hn hdvd
      rw [radius_eq_of_chain_root h1 ht_pos hFt] at hr_le; linarith
    · have h1 : 1 < p * q * r := by have := Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.mul_pos hq.pos hr.pos); nlinarith [hq.one_lt, hr.one_lt]
      obtain ⟨t, ⟨ht_pos, hFt⟩, _⟩ := exists_unique_chain_root h1
      have hgt : 1 + (3 / 2 : ℝ) < chainF (p * q * r) (3 / 2) := by
        rw [chainF_pqr hp hq hr hpq hpr hqr (by norm_num)]; norm_num
      have hlt_t := lt_chain_root_of_gt h1 ht_pos (by norm_num) hFt hgt
      have hr_le := radius_le_of_dvd h1 hn hdvd
      rw [radius_eq_of_chain_root h1 ht_pos hFt] at hr_le; linarith
  linarith

private lemma radius_omega_le_two_inj {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hm2 : (signature m).sum ≤ 2) (hn2 : (signature n).sum ≤ 2)
    (hr : radius m = radius n) : (signature m).sum = (signature n).sum := by
  have classify (k : ℕ) (hk : 0 < k) (hk2 : (signature k).sum ≤ 2) :
      ((signature k).sum = 0 ∧ (radius k : ℝ) = 1) ∨
      ((signature k).sum = 1 ∧ (1 : ℝ) < (radius k : ℝ) ∧ (radius k : ℝ) < 7 / 4) ∨
      ((signature k).sum = 2 ∧ (7 / 4 : ℝ) < (radius k : ℝ)) := by
    have hsum_eq : ∑ p ∈ k.primeFactors, k.factorization p = (signature k).sum := rfl
    rcases (show (signature k).sum = 0 ∨ (signature k).sum = 1 ∨ (signature k).sum = 2 by omega) with h0 | h1 | h2
    · left; refine ⟨h0, ?_⟩
      have hk1 : k = 1 := by
        have hc0 : k.primeFactors.card = 0 := by have := card_primeFactors_le_sig_sum hk; omega
        rw [eq_prod_primeFactors hk, Finset.card_eq_zero.mp hc0, Finset.prod_empty]
      rw [hk1, radius_one]
    · right; left
      have hcard_le : k.primeFactors.card ≤ 1 := by have := card_primeFactors_le_sig_sum hk; omega
      have hcard1 : k.primeFactors.card = 1 := by
        by_contra hne; have hc0 : k.primeFactors.card = 0 := by omega
        rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at hsum_eq; omega
      obtain ⟨p, hS_eq⟩ := Finset.card_eq_one.mp hcard1
      have hp := Nat.mem_primeFactors.mp (by simp [hS_eq] : p ∈ k.primeFactors)
      have hfp : k.factorization p = 1 := by rw [← hsum_eq, hS_eq, Finset.sum_singleton] at h1; exact h1
      have hk_eq : k = p := by
        have h := eq_prod_primeFactors hk
        rw [hS_eq, Finset.prod_singleton, hfp, pow_one] at h; exact h
      obtain ⟨t, ⟨ht_pos, hFt⟩, _⟩ := exists_unique_chain_root hp.1.one_lt
      have hlt_eval : chainF p (3 / 4) < 1 + 3 / 4 := by
        rw [chainF_prime hp.1 (by norm_num)]; norm_num
      have hlt_t := chain_root_lt_of_lt hp.1.one_lt ht_pos (by norm_num) hFt hlt_eval
      refine ⟨h1, ?_, ?_⟩ <;> rw [hk_eq, radius_eq_of_chain_root hp.1.one_lt ht_pos hFt] <;> linarith
    · right; right; refine ⟨h2, ?_⟩
      have hcard_le : k.primeFactors.card ≤ 2 := by have := card_primeFactors_le_sig_sum hk; omega
      by_cases hcard1 : k.primeFactors.card = 1
      · obtain ⟨p, hS_eq⟩ := Finset.card_eq_one.mp hcard1
        have hp := Nat.mem_primeFactors.mp (by simp [hS_eq] : p ∈ k.primeFactors)
        have hfp : k.factorization p = 2 := by rw [← hsum_eq, hS_eq, Finset.sum_singleton] at h2; exact h2
        have hk_eq : k = p ^ 2 := by
          have h := eq_prod_primeFactors hk
          rw [hS_eq, Finset.prod_singleton, hfp] at h; exact h
        have hp2 : 1 < p ^ 2 := Nat.one_lt_pow (by omega) hp.1.one_lt
        obtain ⟨t, ⟨ht_pos, hFt⟩, _⟩ := exists_unique_chain_root hp2
        rw [hk_eq, radius_eq_of_chain_root hp2 ht_pos hFt]
        have hgt_eval : 1 + (3 / 4 : ℝ) < chainF (p ^ 2) (3 / 4) := by
          rw [chainF_prime_pow hp.1 2 (by omega) (by norm_num)]; norm_num
        have hlt_t := lt_chain_root_of_gt hp2 ht_pos (by norm_num) hFt hgt_eval
        linarith
      · have hcard2 : k.primeFactors.card = 2 := by
          by_contra hne; have hc0 : k.primeFactors.card = 0 := by omega
          rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at hsum_eq; omega
        obtain ⟨p, q, hpq, hS_eq⟩ := Finset.card_eq_two.mp hcard2
        have hp_mem : p ∈ k.primeFactors := by simp [hS_eq]
        have hq_mem : q ∈ k.primeFactors := by simp [hS_eq]
        have hp := Nat.mem_primeFactors.mp hp_mem
        have hq := Nat.mem_primeFactors.mp hq_mem
        have hfp_pos : 1 ≤ k.factorization p := factorization_pos_of_mem hk hp_mem
        have hfq_pos : 1 ≤ k.factorization q := factorization_pos_of_mem hk hq_mem
        have hfp : k.factorization p = 1 := by rw [← hsum_eq, hS_eq, Finset.sum_pair hpq] at h2; omega
        have hfq : k.factorization q = 1 := by rw [← hsum_eq, hS_eq, Finset.sum_pair hpq] at h2; omega
        have hk_eq : k = p * q := by
          have h := eq_prod_primeFactors hk
          rw [hS_eq, Finset.prod_pair hpq, hfp, hfq, pow_one, pow_one] at h; exact h
        have h1 : 1 < p * q := by nlinarith [hp.1.one_lt, hq.1.one_lt]
        obtain ⟨t, ⟨ht_pos, hFt⟩, _⟩ := exists_unique_chain_root h1
        rw [hk_eq, radius_eq_of_chain_root h1 ht_pos hFt]
        have hgt_eval : 1 + (3 / 4 : ℝ) < chainF (p * q) (3 / 4) := by
          rw [chainF_pq hp.1 hq.1 hpq (by norm_num)]; norm_num
        have hlt_t := lt_chain_root_of_gt h1 ht_pos (by norm_num) hFt hgt_eval
        linarith
  have hrr : (radius m : ℝ) = (radius n : ℝ) := congrArg (fun x : ℝ≥0 => (x : ℝ)) hr
  rcases classify m hm hm2 with ⟨h0, rm⟩ | ⟨h1, rm1, rm2⟩ | ⟨h2, rm⟩ <;>
    rcases classify n hn hn2 with ⟨g0, rn⟩ | ⟨g1, rn1, rn2⟩ | ⟨g2, rn⟩ <;> linarith

/-- Chain-polynomial separation of `Ω = 3` (signatures `{2, 1}` and `{1, 1, 1}`)
from all `Ω ≥ 4`. -/
def H1 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    (signature m).sum = 3 → signature m ≠ {3} → 4 ≤ (signature n).sum →
    (∃ t : ℝ, 0 < t ∧ chainF m t = 1 + t ∧ chainF n t = 1 + t) → False

/-- Pure chain-polynomial formulation of `oeis-a275345.R1.H1` for integers with
`4 ≤ Ω`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    4 ≤ (signature m).sum → 4 ≤ (signature n).sum →
    (∃ t : ℝ, 0 < t ∧ chainF m t = 1 + t ∧ chainF n t = 1 + t) →
    (signature m).sum = (signature n).sum

theorem main : H1 → H2 → OMA.R_oeis_a275345_R1.H1 := by
  intro h1 h2 m n hm hn B r hr
  have hr' : radius m = radius n := hr
  have hrr : (radius m : ℝ) = (radius n : ℝ) := congrArg (fun x : ℝ≥0 => (x : ℝ)) hr'
  by_cases hm2 : (signature m).sum ≤ 2
  · by_cases hn2 : (signature n).sum ≤ 2
    · exact radius_omega_le_two_inj hm hn hm2 hn2 hr'
    · exact absurd hrr (ne_of_lt (radius_omega_le_two_lt_three hm hn hm2 (by omega)))
  · by_cases hn2 : (signature n).sum ≤ 2
    · exact absurd hrr.symm (ne_of_lt (radius_omega_le_two_lt_three hn hm hn2 (by omega)))
    · have hm3 : 3 ≤ (signature m).sum := by omega
      have hn3 : 3 ≤ (signature n).sum := by omega
      by_cases hms : signature m = {3}
      · by_cases hn4 : 4 ≤ (signature n).sum
        · exact absurd hrr (ne_of_lt (radius_sig_three_lt_omega_ge_four hm hn hms hn4))
        · have hm_sum : (signature m).sum = 3 := by rw [hms]; simp
          omega
      · by_cases hns : signature n = {3}
        · by_cases hm4 : 4 ≤ (signature m).sum
          · exact absurd hrr.symm (ne_of_lt (radius_sig_three_lt_omega_ge_four hn hm hns hm4))
          · have hn_sum : (signature n).sum = 3 := by rw [hns]; simp
            omega
        · have hm_gt1 : 1 < m := by
            by_contra hle; have hm1 : m = 1 := by omega
            rw [hm1] at hm3; simp [signature] at hm3
          have hn_gt1 : 1 < n := by
            by_contra hle; have hn1 : n = 1 := by omega
            rw [hn1] at hn3; simp [signature] at hn3
          obtain ⟨tm, ⟨htm_pos, hFm⟩, _⟩ := exists_unique_chain_root hm_gt1
          obtain ⟨tn, ⟨htn_pos, hFn⟩, _⟩ := exists_unique_chain_root hn_gt1
          rw [radius_eq_of_chain_root hm_gt1 htm_pos hFm,
              radius_eq_of_chain_root hn_gt1 htn_pos hFn] at hrr
          have hteq : tm = tn := by linarith
          subst hteq
          by_cases hm4 : 4 ≤ (signature m).sum
          · by_cases hn4 : 4 ≤ (signature n).sum
            · exact h2 m n hm hn hm4 hn4 ⟨tm, htm_pos, hFm, hFn⟩
            · exact (h1 n m hn hm (by omega) hns hm4 ⟨tm, htm_pos, hFn, hFm⟩).elim
          · by_cases hn4 : 4 ≤ (signature n).sum
            · exact (h1 m n hm hn (by omega) hms hn4 ⟨tm, htm_pos, hFm, hFn⟩).elim
            · omega

end OMA.R_oeis_a275345_R1_H1_R1
