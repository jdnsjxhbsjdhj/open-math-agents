import OMAReductions.R_mo_359491_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_359491_R1_H1_R1_H3

open Classical
open OMA.S_mo_359491

private lemma card_sdiff_image_mul_eq_filter {G : Type} [Group G] [DecidableEq G]
    (U : Finset G) (y : G) :
    ((U.image (y * ·)) \ U).card = (U.filter (fun u => y * u ∉ U)).card := by
  refine Finset.card_bij (fun v _ => y⁻¹ * v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_sdiff, Finset.mem_image] at hv
    rcases hv with ⟨⟨u, hu, rfl⟩, hnot⟩
    simp only [Finset.mem_filter, inv_mul_cancel_left]
    exact ⟨hu, hnot⟩
  · intro v₁ _ v₂ _ h
    exact mul_left_cancel h
  · intro u hu
    simp only [Finset.mem_filter] at hu
    refine ⟨y * u, ?_, inv_mul_cancel_left y u⟩
    simp only [Finset.mem_sdiff, Finset.mem_image]
    exact ⟨⟨u, hu.1, rfl⟩, hu.2⟩

private theorem solution_proof : OMA.R_mo_359491_R1_H1_R1.H3 := by
  intro G _ hFG H hH S ε hε
  let supp : ↥H → Finset ℕ := fun s => ((hH s.1).mp s.2).toFinset
  let I : Finset ℕ := S.biUnion supp
  have hS_out : ∀ s ∈ S, ∀ n : ℕ, n ∉ I → s.1 n = 1 := by
    intro s hs n hn
    by_contra hne
    apply hn
    refine Finset.mem_biUnion.mpr ⟨s, hs, ?_⟩
    exact (Set.Finite.mem_toFinset _).mpr hne
  let ε' : ℝ := ε / ((I.card : ℝ) + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  have hchoose : ∀ n : ℕ, ∃ Fn : Finset (G n), Fn.Nonempty ∧
      ∀ g ∈ S.image (fun s => s.1 n), (((Fn.image (g * ·)) \ Fn).card : ℝ) ≤ ε' * Fn.card :=
    fun n => hFG n (S.image (fun s => s.1 n)) ε' hε'
  choose F hFne hFbd using hchoose
  let P : Finset (∀ i : I, G i.1) := Fintype.piFinset (fun i : I => F i.1)
  let embed : (∀ i : I, G i.1) → ↥H := fun p =>
    ⟨fun n => if h : n ∈ I then p ⟨n, h⟩ else 1, (hH _).mpr (by
      refine I.finite_toSet.subset fun n hn => ?_
      simp only [Set.mem_ofPred_eq, ne_eq] at hn
      by_contra hnot
      simp only [Finset.mem_coe] at hnot
      exact hn (dif_neg hnot))⟩
  have hembed_inj : Function.Injective embed := by
    intro p q hpq
    funext i
    have hval := congrArg (fun x : ↥H => x.1 i.1) hpq
    simpa [embed, i.2] using hval
  let Fset : Finset ↥H := P.image embed
  have hPne : P.Nonempty := by
    choose x₀ hx₀ using hFne
    refine ⟨fun i : I => x₀ i.1, Fintype.mem_piFinset.mpr fun i => hx₀ i.1⟩
  refine ⟨Fset, hPne.image embed, fun s hs => ?_⟩
  have hFset_card : Fset.card = ∏ i : I, (F i.1).card := by
    rw [Finset.card_image_of_injective P hembed_inj, Fintype.card_piFinset]
  have hmul_embed : ∀ p : ∀ i : I, G i.1,
      s * embed p = embed (fun i : I => s.1 i.1 * p i) := by
    intro p
    apply Subtype.ext
    funext n
    by_cases hn : n ∈ I
    · simp [embed, hn]
    · simp [embed, hn, hS_out s hs n hn]
  have hcard_eq : ((Fset.image (s * ·)) \ Fset).card =
      (P.filter (fun p => ∃ i : I, s.1 i.1 * p i ∉ F i.1)).card := by
    rw [card_sdiff_image_mul_eq_filter]
    refine Finset.card_bij (fun x _ => fun i : I => x.1 i.1) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Fset, Finset.mem_image] at hx
      rcases hx with ⟨⟨p, hpP, rfl⟩, hnot⟩
      have hp_eq : (fun i : I => (embed p).1 i.1) = p := by
        funext i
        simp [embed, i.2]
      rw [hp_eq]
      refine Finset.mem_filter.mpr ⟨hpP, ?_⟩
      by_contra hall
      push Not at hall
      apply hnot
      rw [hmul_embed]
      exact ⟨fun i => s.1 i.1 * p i, Fintype.mem_piFinset.mpr hall, rfl⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter, Fset, Finset.mem_image] at hx₁ hx₂
      rcases hx₁.1 with ⟨p₁, _, rfl⟩
      rcases hx₂.1 with ⟨p₂, _, rfl⟩
      congr 1
      funext i
      have hi := congrFun heq i
      simpa [embed, i.2] using hi
    · intro p hp
      simp only [Finset.mem_filter] at hp
      refine ⟨embed p, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem embed hp.1, ?_⟩
        intro hmem
        simp only [Fset, Finset.mem_image] at hmem
        rcases hmem with ⟨q, hqP, hqeq⟩
        rw [hmul_embed] at hqeq
        have hq : q = fun i : I => s.1 i.1 * p i := hembed_inj hqeq
        obtain ⟨i, hi⟩ := hp.2
        have hmem_i := Fintype.mem_piFinset.mp hqP i
        rw [hq] at hmem_i
        exact hi hmem_i
      · funext i
        simp [embed, i.2]
  have hsub : P.filter (fun p => ∃ i : I, s.1 i.1 * p i ∉ F i.1) ⊆
      Finset.univ.biUnion (fun i : I => P.filter (fun p => s.1 i.1 * p i ∉ F i.1)) := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    rcases hp.2 with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hp.1, hi⟩⟩
  have hle_sum : ((Fset.image (s * ·)) \ Fset).card ≤
      ∑ i : I, (P.filter (fun p => s.1 i.1 * p i ∉ F i.1)).card := by
    rw [hcard_eq]
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hslice : ∀ i : I,
      ((P.filter (fun p => s.1 i.1 * p i ∉ F i.1)).card : ℝ) ≤ ε' * (Fset.card : ℝ) := by
    intro i
    let Q : ∀ j : I, Finset (G j.1) := fun j =>
      if j = i then (F j.1).filter (fun x => s.1 j.1 * x ∉ F j.1) else F j.1
    have hEq : P.filter (fun p => s.1 i.1 * p i ∉ F i.1) = Fintype.piFinset Q := by
      ext p
      simp only [Finset.mem_filter, Fintype.mem_piFinset, P, Q]
      constructor
      · rintro ⟨hp, hi⟩ j
        by_cases hj : j = i
        · subst hj
          simp [hp j, hi]
        · simp [hj, hp j]
      · intro hQ
        refine ⟨fun j => ?_, ?_⟩
        · have hj := hQ j
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte, Finset.mem_filter] at hj
            exact hj.1
          · simpa [hji] using hj
        · have hi := hQ i
          simp only [↓reduceIte, Finset.mem_filter] at hi
          exact hi.2
    have hcardQ : (P.filter (fun p => s.1 i.1 * p i ∉ F i.1)).card =
        ((F i.1).filter (fun x => s.1 i.1 * x ∉ F i.1)).card *
          ∏ j ∈ Finset.univ.erase i, (F j.1).card := by
      rw [hEq, Fintype.card_piFinset]
      rw [← Finset.mul_prod_erase Finset.univ (fun j : I => (Q j).card) (Finset.mem_univ i)]
      congr 1
      · simp [Q]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [Q, hne]
    rw [hcardQ, Nat.cast_mul, Nat.cast_prod]
    have hbd_i : (((F i.1).filter (fun x => s.1 i.1 * x ∉ F i.1)).card : ℝ) ≤
        ε' * ((F i.1).card : ℝ) := by
      rw [← card_sdiff_image_mul_eq_filter]
      exact hFbd i.1 (s.1 i.1) (Finset.mem_image_of_mem _ hs)
    have hprod_nn : (0 : ℝ) ≤ ∏ j ∈ Finset.univ.erase i, ((F j.1).card : ℝ) :=
      Finset.prod_nonneg fun j _ => Nat.cast_nonneg _
    have hmul_le := mul_le_mul_of_nonneg_right hbd_i hprod_nn
    have hprod_eq : ((F i.1).card : ℝ) * ∏ j ∈ Finset.univ.erase i, ((F j.1).card : ℝ) =
        (Fset.card : ℝ) := by
      rw [hFset_card, Nat.cast_prod]
      exact Finset.mul_prod_erase Finset.univ (fun j : I => ((F j.1).card : ℝ)) (Finset.mem_univ i)
    linarith [mul_assoc ε' ((F i.1).card : ℝ) (∏ j ∈ Finset.univ.erase i, ((F j.1).card : ℝ)),
      congrArg (ε' * ·) hprod_eq]
  have hleR : (((Fset.image (s * ·)) \ Fset).card : ℝ) ≤
      ∑ i : I, ((P.filter (fun p => s.1 i.1 * p i ∉ F i.1)).card : ℝ) := by
    exact_mod_cast hle_sum
  have hsum_le : ∑ i : I, ((P.filter (fun p => s.1 i.1 * p i ∉ F i.1)).card : ℝ) ≤
      (I.card : ℝ) * (ε' * (Fset.card : ℝ)) := by
    calc
      ∑ i : I, ((P.filter (fun p => s.1 i.1 * p i ∉ F i.1)).card : ℝ)
          ≤ ∑ _i : I, (ε' * (Fset.card : ℝ)) := Finset.sum_le_sum fun i _ => hslice i
      _ = (Fintype.card I : ℝ) * (ε' * (Fset.card : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (I.card : ℝ) * (ε' * (Fset.card : ℝ)) := by simp
  have hratio : (I.card : ℝ) * ε' ≤ ε := by
    dsimp [ε']
    rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (I.card : ℝ) + 1)]
    nlinarith
  have hfinal : (I.card : ℝ) * (ε' * (Fset.card : ℝ)) ≤ ε * (Fset.card : ℝ) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
  have hres := hleR.trans (hsum_le.trans hfinal)
  refine le_trans (le_of_eq ?_) hres
  congr 2
  convert rfl

end OMA.P_mo_359491_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_359491_R1_H1_R1.H3 :=
  OMA.P_mo_359491_R1_H1_R1_H3.solution_proof
