import OMAReductions.R_arxiv_2606_30287_R2_H2_R1

/-!
Balanced subsets for the near-endpoint Bernoulli bound.
The weighted chain argument is due to Yuanhongde Wang,
Open Math & TCS Problems, DOI 10.5281/zenodo.24922207,
bernoulli-2606.30287/report.md, licensed CC BY 4.0.
Here the Ahlswede-Zhang identity implements the chain count.
-/

/-!
The ternary coloring surplus from Yuanhongde Wang,
Open Math & TCS Problems, DOI 10.5281/zenodo.24922207,
bernoulli-2606.30287/report.md, licensed CC BY 4.0.
The marginal-color identity is reused from the canonical reduction by Ico-NLE.
-/

namespace BernoulliBand

open Finset OMA.S_arxiv_2606_30287 OMA.R_arxiv_2606_30287_R2

lemma choose_two_le {n r : ℕ} (hr : 2 ≤ r) (hr' : 2 ≤ n - r) :
    n.choose 2 ≤ n.choose r := by
  wlog h : r ≤ n / 2 generalizing r
  · rw [← Nat.choose_symm (by omega : r ≤ n)]
    apply this <;> omega
  induction r, hr using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

noncomputable def expect (m : ℕ) (f : (Fin m → Bool) → ℝ) (p : ℝ) : ℝ :=
  ∑ x : Fin m → Bool, (∏ i, if x i then p else 1 - p) * f x

lemma expect_split {m : ℕ} (f : (Fin (m + 1) → Bool) → ℝ) (p : ℝ) :
    expect (m + 1) f p =
      (1-p) * expect m (fun x => f (Fin.cons false x)) p +
      p * expect m (fun x => f (Fin.cons true x)) p := by
  unfold expect
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)),
    Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fintype.sum_bool, mul_sum, mul_assoc, Bool.false_eq_true, if_false, if_true]
  exact add_comm _ _

lemma expect_lipschitz (m : ℕ) (f : (Fin m → Bool) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    (0 ≤ expect m f p ∧ expect m f p ≤ 1) ∧
      expect m f q ≤ expect m f p + m * (q - p) := by
  induction m with
  | zero => simp [expect, univ_unique, hf]
  | succ m ih =>
    obtain ⟨⟨a, b⟩, c⟩ := ih _ fun x => hf (Fin.cons false x)
    obtain ⟨⟨d, e⟩, g⟩ := ih _ fun x => hf (Fin.cons true x)
    rw [expect_split, expect_split]
    push_cast
    refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

def leftLabel : Fin 3 → Fin 3 := ![0, 0, 1]
def rightLabel : Fin 3 → Fin 3 := ![1, 2, 2]

lemma labels_ne (c : Fin 3) : leftLabel c ≠ rightLabel c := by
  fin_cases c <;> decide

def twoColor {m : ℕ} (c : Fin 3) (S : Finset (Fin m)) (i : Fin m) : Fin 3 :=
  if i ∈ S then leftLabel c else rightLabel c

lemma twoColor_injective {m : ℕ} (G : Finset (Finset (Fin m)))
    (hG : ∀ S ∈ G, S.Nonempty ∧ Sᶜ.Nonempty) :
    Function.Injective (fun z : Fin 3 × G => twoColor z.1 z.2.val) := by
  rintro ⟨c, S⟩ ⟨d, T⟩ h
  obtain ⟨a, ha⟩ := (hG S.val S.property).1
  obtain ⟨b, hb⟩ := (hG S.val S.property).2
  have hb' : b ∉ S.val := mem_compl.mp hb
  have hc : c = d := by
    have h1 := congrFun h a
    have h2 := congrFun h b
    change twoColor c S.val a = twoColor d T.val a at h1
    change twoColor c S.val b = twoColor d T.val b at h2
    fin_cases c <;> fin_cases d <;> first
    | rfl
    | (simp only [twoColor, ha, hb', if_true, if_false, leftLabel, rightLabel] at h1 h2
       split_ifs at h1 h2 <;> norm_num [Fin.ext_iff] at *)
  subst d
  apply congrArg (fun U : G => (c, U))
  apply Subtype.ext
  ext i
  have hi := congrFun h i
  change twoColor c S.val i = twoColor c T.val i at hi
  have hn := labels_ne c
  by_cases hs : i ∈ S.val <;> by_cases ht : i ∈ T.val <;>
    simp_all [twoColor]

theorem third_surplus {m : ℕ} (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsmall : ∀ i, w i < 1 / 3)
    (ht : ∑ i, w i = 1) :
    (1 / 3 : ℝ) + (m.choose 2 : ℝ) / (3 : ℝ)^m ≤ probAboveMean m w (1 / 3) := by
  classical
  have : NeZero m := ⟨by rintro rfl; simp at ht⟩
  let G : Finset (Finset (Fin m)) := univ.filter fun S =>
    (1 / 3 : ℝ) ≤ ∑ i ∈ S, w i ∧ (∑ i ∈ S, w i) ≤ 2 / 3
  have two (S) (hS : (1 / 3 : ℝ) ≤ ∑ i ∈ S, w i) : 2 ≤ S.card := by
    by_contra h
    obtain ⟨x, hx⟩ := card_le_one_iff_subset_singleton.mp (by omega : S.card ≤ 1)
    linarith [sum_le_sum_of_subset_of_nonneg hx fun i _ _ => hw i, sum_singleton w x, hsmall x]
  have hG (S) (hS : S ∈ G) : (1 / 3 : ℝ) ≤ ∑ i ∈ S, w i ∧ (1 / 3 : ℝ) ≤ ∑ i ∈ Sᶜ, w i := by
    have hs := (mem_filter.mp hS).2
    exact ⟨hs.1, by linarith [sum_add_sum_compl S w, hs.2]⟩
  have hcount : m.choose 2 ≤ G.card := by
    let A : Finset (Finset (Fin m)) := univ.filter fun S => (1 / 3 : ℝ) ≤ ∑ i ∈ S, w i
    have key : AhlswedeZhang.infSum A * m.choose 2 ≤ ∑ S, if S ∈ G then 1 else 0 := by
      rw [AhlswedeZhang.infSum, Fintype.card_fin, sum_mul]
      refine sum_le_sum fun S _ => ?_
      split_ifs with hS
      · obtain ⟨h1, h2⟩ := hG S hS
        rw [div_mul_eq_mul_div]
        refine div_le_one_of_le₀ ?_ (by positivity)
        exact_mod_cast Nat.mul_le_mul (card_le_card truncatedInf_le)
          (choose_two_le (two _ h1) (by simpa [card_compl] using two _ h2))
      · suffices A.truncatedInf S = ∅ by simp [this]
        by_cases hwin : (1 / 3 : ℝ) ≤ ∑ i ∈ S, w i
        · have hbig : (2 / 3 : ℝ) < ∑ i ∈ S, w i := by
            by_contra! h
            exact hS (mem_filter.mpr ⟨mem_univ _, hwin, h⟩)
          have hSA : S ∈ A := mem_filter.mpr ⟨mem_univ _, hwin⟩
          rw [eq_empty_iff_forall_notMem]
          intro i hi
          have hiS : i ∈ S := (truncatedInf_le : A.truncatedInf S ⊆ S) hi
          have herase : S.erase i ∈ A := by
            apply mem_filter.mpr
            refine ⟨mem_univ _, ?_⟩
            linarith [add_sum_erase S w hiS, hsmall i]
          have hsub : A.truncatedInf S ⊆ S.erase i := by
            rw [truncatedInf_of_mem (subset_upperClosure hSA)]
            exact inf'_le id (mem_filter.mpr ⟨herase, erase_subset i S⟩)
          exact notMem_erase i S (hsub hi)
        · apply truncatedInf_of_notMem
          rintro ⟨T, hT, hTS⟩
          exact hwin ((mem_filter.mp hT).2.trans
            (sum_le_sum_of_subset_of_nonneg hTS fun i _ _ => hw i))
    rw [AhlswedeZhang.infSum_eq_one (𝒜 := A) ⟨univ, by norm_num [A, ht]⟩ (by simp [A]),
      one_mul] at key
    simpa using key
  let bucket (x : Fin m → Fin 3) (c : Fin 3) : ℝ := ∑ i, if x i = c then w i else 0
  let W (x : Fin m → Fin 3) (c : Fin 3) : ℝ := if (1 / 3 : ℝ) ≤ bucket x c then 1 else 0
  have hW (x) (c) : 0 ≤ W x c := by
    dsimp [W]
    split <;> norm_num
  have cover (x) : 1 ≤ ∑ c, W x c := by
    have hsum : ∑ c, bucket x c = 1 := by
      dsimp [bucket]
      rw [sum_comm]
      simpa using ht
    obtain ⟨c, hc⟩ : ∃ c, (1 / 3 : ℝ) ≤ bucket x c := by
      by_contra! h
      have hh := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 3))) univ_nonempty
        (fun c _ => h c)
      norm_num [hsum] at hh
    have hh := single_le_sum (f := W x) (fun c _ => hW x c) (mem_univ c)
    simpa only [W, if_pos hc] using hh
  have star (c : Fin 3) (S) (hS : S ∈ G) :
      2 ≤ ∑ d, W (twoColor c S) d := by
    obtain ⟨h1, h2⟩ := hG S hS
    have hn := labels_ne c
    have hlr : bucket (twoColor c S) (leftLabel c) = ∑ i ∈ S, w i ∧
        bucket (twoColor c S) (rightLabel c) = ∑ i ∈ Sᶜ, w i := by
      constructor <;>
      · dsimp [bucket]
        rw [← sum_filter]
        congr 1
        ext i
        by_cases hi : i ∈ S <;> simp [twoColor, hi, hn, Ne.symm hn]
    have e1 : W (twoColor c S) (leftLabel c) = 1 := by
      apply if_pos
      rw [hlr.1]
      exact h1
    have e2 : W (twoColor c S) (rightLabel c) = 1 := by
      apply if_pos
      rw [hlr.2]
      exact h2
    calc
      2 = ∑ d ∈ {leftLabel c, rightLabel c}, W (twoColor c S) d := by norm_num [hn, e1, e2]
      _ ≤ ∑ d, W (twoColor c S) d :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun d _ _ => hW _ d)
  let extra : Finset (Fin m → Fin 3) := univ.image fun z : Fin 3 × G => twoColor z.1 z.2.val
  have hextra : extra.card = 3 * G.card := by
    rw [show extra.card = (univ : Finset (Fin 3 × G)).card from
      card_image_of_injective _ (twoColor_injective G fun S hS =>
        ⟨card_pos.1 (two_pos.trans_le (two _ (hG S hS).1)),
          card_pos.1 (two_pos.trans_le (two _ (hG S hS).2))⟩)]
    simp
  have all : (3 : ℝ)^m + 3 * (G.card : ℝ) ≤ ∑ x, ∑ c, W x c := by
    have hh := sum_le_sum (s := (univ : Finset (Fin m → Fin 3)))
      (f := fun x => (1 : ℝ) + if x ∈ extra then 1 else 0) (g := fun x => ∑ c, W x c)
      (fun x _ => by
        by_cases hx : x ∈ extra
        · obtain ⟨z, _, rfl⟩ := mem_image.mp hx
          simpa only [if_pos hx, one_add_one_eq_two] using star z.1 z.2.val z.2.property
        · simpa [hx] using cover x)
    simpa [sum_add_distrib, hextra] using hh
  have per (c : Fin 3) : (1 / 3 : ℝ)^m * (∑ x, W x c) = probAboveMean m w (1 / 3) := by
    rw [colouring_law (fun a => decide (a = c)) (fun _ => (1 / 3 : ℝ)) (1 / 3)
      (balanced_of_true _ _ _ (by norm_num) (by simp)) m w, mul_sum]
    apply sum_congr rfl
    intro x _
    simp [W, bucket, mul_ite]
  have htotal : (1 / 3 : ℝ)^m * (∑ x, ∑ c, W x c) = 3 * probAboveMean m w (1 / 3) := by
    rw [sum_comm, mul_sum]
    simp_rw [per]
    simp
  have hmul := mul_le_mul_of_nonneg_left all (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) m)
  rw [htotal, mul_add] at hmul
  have hcanc : (1 / 3 : ℝ)^m * (3 : ℝ)^m = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hcanc] at hmul
  calc
    (1 / 3 : ℝ) + (m.choose 2 : ℝ) / (3 : ℝ)^m ≤ 1 / 3 + G.card / (3 : ℝ)^m := by
      gcongr
    _ = 1 / 3 + (1 / 3 : ℝ)^m * G.card := by rw [one_div_pow]; ring
    _ ≤ probAboveMean m w (1 / 3) := by nlinarith [hmul]

theorem near_endpoint : OMA.R_arxiv_2606_30287_R2_H2_R1.H1 := by
  intro m w hm hw ht p hp hp3 hsmall hgap
  classical
  let f (x : Fin m → Bool) : ℝ :=
    if (1 / 3 : ℝ) ≤ ∑ i, w i * (if x i then 1 else 0) then 1 else 0
  have hs := third_surplus w hw (fun i => (hsmall i).trans hp3) ht
  have hl : probAboveMean m w (1 / 3) ≤ expect m f p + m * (1 / 3 - p) :=
    (expect_lipschitz m f (fun x => by dsimp [f]; split <;> norm_num) hp hp3.le
      (by norm_num)).2
  have hg := mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr (Nat.one_le_cast.2 hm))
  have hchoose : (m.choose 2 : ℝ) / (3 : ℝ)^m =
      ((m : ℝ) - 1) * ((m : ℝ) / (2 * (3 : ℝ)^m)) := by
    rw [Nat.cast_choose_two]
    ring
  rw [← hchoose] at hg
  have hfixed : p ≤ expect m f p := by linarith
  refine hfixed.trans (sum_le_sum fun x _ => ?_)
  apply mul_le_mul_of_nonneg_left
  · dsimp [f]
    split_ifs <;> linarith
  · exact prod_nonneg fun i _ => by split <;> linarith

end BernoulliBand

theorem OMA.solution : OMA.R_arxiv_2606_30287_R2_H2_R1.H1 :=
  BernoulliBand.near_endpoint
