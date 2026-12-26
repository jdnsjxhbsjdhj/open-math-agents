import OMAReductions.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

-- Credit: @GusEllerm

namespace OMA.P_maximal_ef1_R1_H1

open Finset Matrix
open scoped BigOperators RealInnerProductSpace

/-- Sum of powers of 2 below `k` is strictly less than `2 ^ k`. -/
private lemma sum_range_pow_two_lt (k : ℕ) :
    (∑ i ∈ range k, (2 : ℕ) ^ i) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    omega

/-- Binary subset sums on `Fin m` are injective. -/
private lemma sum_pow_two_inj {m : ℕ} (S T : Finset (Fin m))
    (h : ∑ g ∈ S, (2 : ℕ) ^ g.val = ∑ g ∈ T, (2 : ℕ) ^ g.val) : S = T := by
  by_contra hne
  have hsd : (symmDiff S T).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact hne (symmDiff_eq_bot.mp h0)
  let g₀ : Fin m := (symmDiff S T).max' hsd
  have hg₀ : g₀ ∈ symmDiff S T := max'_mem _ hsd
  have hcancel : ∑ g ∈ S \ T, (2 : ℕ) ^ g.val = ∑ g ∈ T \ S, (2 : ℕ) ^ g.val := by
    have hS : ∑ g ∈ S \ T, (2 : ℕ) ^ g.val + ∑ g ∈ S ∩ T, (2 : ℕ) ^ g.val =
        ∑ g ∈ S, (2 : ℕ) ^ g.val := by
      rw [← sdiff_inter_self_left S T]
      exact Finset.sum_sdiff inter_subset_left
    have hT : ∑ g ∈ T \ S, (2 : ℕ) ^ g.val + ∑ g ∈ T ∩ S, (2 : ℕ) ^ g.val =
        ∑ g ∈ T, (2 : ℕ) ^ g.val := by
      rw [← sdiff_inter_self_left T S]
      exact Finset.sum_sdiff inter_subset_left
    rw [inter_comm] at hT
    omega
  have hbound : ∀ (A : Finset (Fin m)), (∀ g ∈ A, g < g₀) →
      ∑ g ∈ A, (2 : ℕ) ^ g.val < 2 ^ g₀.val := by
    intro A hA
    have hsub : A.image Fin.val ⊆ range g₀.val := by
      intro k hk
      rcases mem_image.mp hk with ⟨g, hg, rfl⟩
      exact mem_range.mpr (hA g hg)
    calc
      ∑ g ∈ A, (2 : ℕ) ^ g.val = ∑ k ∈ A.image Fin.val, (2 : ℕ) ^ k := by
        rw [sum_image (fun _ _ _ _ heq => Fin.ext heq)]
      _ ≤ ∑ k ∈ range g₀.val, (2 : ℕ) ^ k := sum_le_sum_of_subset hsub
      _ < 2 ^ g₀.val := sum_range_pow_two_lt g₀.val
  rw [mem_symmDiff] at hg₀
  rcases hg₀ with ⟨hgS, hgT⟩ | ⟨hgT, hgS⟩
  · have hge : 2 ^ g₀.val ≤ ∑ g ∈ S \ T, (2 : ℕ) ^ g.val :=
      single_le_sum (f := fun g : Fin m => (2 : ℕ) ^ g.val)
        (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hgS, hgT⟩)
    have hlt : ∑ g ∈ T \ S, (2 : ℕ) ^ g.val < 2 ^ g₀.val := by
      apply hbound
      intro g hg
      have hmem : g ∈ symmDiff S T := mem_symmDiff.mpr (Or.inr (mem_sdiff.mp hg))
      have hle : g ≤ g₀ := le_max' _ _ hmem
      have hne' : g ≠ g₀ := by
        intro heq; subst heq; exact (mem_sdiff.mp hg).2 hgS
      exact lt_of_le_of_ne hle hne'
    omega
  · have hge : 2 ^ g₀.val ≤ ∑ g ∈ T \ S, (2 : ℕ) ^ g.val :=
      single_le_sum (f := fun g : Fin m => (2 : ℕ) ^ g.val)
        (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hgT, hgS⟩)
    have hlt : ∑ g ∈ S \ T, (2 : ℕ) ^ g.val < 2 ^ g₀.val := by
      apply hbound
      intro g hg
      have hmem : g ∈ symmDiff S T := mem_symmDiff.mpr (Or.inl (mem_sdiff.mp hg))
      have hle : g ≤ g₀ := le_max' _ _ hmem
      have hne' : g ≠ g₀ := by
        intro heq; subst heq; exact (mem_sdiff.mp hg).2 hgT
      exact lt_of_le_of_ne hle hne'
    omega

/-- Perturb `v` to a strictly positive vector `v'` with injective subset sums
that preserves all strict subset-sum inequalities of `v`. -/
private lemma exists_strict_perturbation {m : ℕ} (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) :
    ∃ v' : Fin m → ℝ,
      (∀ g, 0 < v' g) ∧
      Function.Injective (fun S : Finset (Fin m) => ∑ g ∈ S, v' g) ∧
      ∀ S T : Finset (Fin m), (∑ g ∈ S, v g) < (∑ g ∈ T, v g) →
        (∑ g ∈ S, v' g) < (∑ g ∈ T, v' g) := by
  classical
  let pairs : Finset (Finset (Fin m) × Finset (Fin m)) :=
    univ.filter fun p => (∑ g ∈ p.1, v g) < (∑ g ∈ p.2, v g)
  let gap : ℝ :=
    if h : pairs.Nonempty then
      pairs.inf' h (fun p => (∑ g ∈ p.2, v g) - (∑ g ∈ p.1, v g))
    else 1
  have hgap_pos : 0 < gap := by
    dsimp only [gap]
    split_ifs with h
    · rw [lt_inf'_iff]
      intro p hp
      have hlt := (mem_filter.mp hp).2
      linarith
    · exact zero_lt_one
  have hgap_le : ∀ S T : Finset (Fin m), (∑ g ∈ S, v g) < (∑ g ∈ T, v g) →
      gap ≤ (∑ g ∈ T, v g) - (∑ g ∈ S, v g) := by
    intro S T hlt
    have hmem : (S, T) ∈ pairs := mem_filter.mpr ⟨mem_univ _, hlt⟩
    have hne : pairs.Nonempty := ⟨(S, T), hmem⟩
    dsimp only [gap]
    rw [dif_pos hne]
    exact inf'_le _ hmem
  let δ : ℝ := gap / ((2 : ℝ) ^ m + 1)
  have hδ : 0 < δ := div_pos hgap_pos (by positivity)
  let v' : Fin m → ℝ := fun g => v g + δ * (2 : ℝ) ^ g.val
  have hsum_pow_lt : ∀ S : Finset (Fin m), (∑ g ∈ S, (2 : ℝ) ^ g.val) < (2 : ℝ) ^ m := by
    intro S
    have hnat : (∑ g ∈ S, (2 : ℕ) ^ g.val) < 2 ^ m := by
      have hsub : S.image Fin.val ⊆ range m := by
        intro k hk
        rcases mem_image.mp hk with ⟨g, _, rfl⟩
        exact mem_range.mpr g.isLt
      calc
        ∑ g ∈ S, (2 : ℕ) ^ g.val = ∑ k ∈ S.image Fin.val, (2 : ℕ) ^ k := by
          rw [sum_image (fun _ _ _ _ heq => Fin.ext heq)]
        _ ≤ ∑ k ∈ range m, (2 : ℕ) ^ k := sum_le_sum_of_subset hsub
        _ < 2 ^ m := sum_range_pow_two_lt m
    exact_mod_cast hnat
  have hpres : ∀ S T : Finset (Fin m), (∑ g ∈ S, v g) < (∑ g ∈ T, v g) →
      (∑ g ∈ S, v' g) < (∑ g ∈ T, v' g) := by
    intro S T hlt
    have hg := hgap_le S T hlt
    have hS_lt := hsum_pow_lt S
    have hT_nn : 0 ≤ ∑ g ∈ T, (2 : ℝ) ^ g.val := sum_nonneg fun _ _ => by positivity
    have hmul : δ * (2 : ℝ) ^ m < gap := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m + 1)]
      nlinarith
    have hS_eq : ∑ g ∈ S, v' g = (∑ g ∈ S, v g) + δ * ∑ g ∈ S, (2 : ℝ) ^ g.val := by
      simp only [v', sum_add_distrib, ← mul_sum]
    have hT_eq : ∑ g ∈ T, v' g = (∑ g ∈ T, v g) + δ * ∑ g ∈ T, (2 : ℝ) ^ g.val := by
      simp only [v', sum_add_distrib, ← mul_sum]
    rw [hS_eq, hT_eq]
    nlinarith
  refine ⟨v', fun g => by dsimp only [v']; positivity [hv g], ?_, hpres⟩
  intro S T heq
  have hv_eq : ∑ g ∈ S, v g = ∑ g ∈ T, v g := by
    rcases lt_trichotomy (∑ g ∈ S, v g) (∑ g ∈ T, v g) with hlt | he | hgt
    · exact absurd heq (ne_of_lt (hpres S T hlt))
    · exact he
    · exact absurd heq.symm (ne_of_lt (hpres T S hgt))
  have hS_eq : ∑ g ∈ S, v' g = (∑ g ∈ S, v g) + δ * ∑ g ∈ S, (2 : ℝ) ^ g.val := by
    simp only [v', sum_add_distrib, ← mul_sum]
  have hT_eq : ∑ g ∈ T, v' g = (∑ g ∈ T, v g) + δ * ∑ g ∈ T, (2 : ℝ) ^ g.val := by
    simp only [v', sum_add_distrib, ← mul_sum]
  dsimp only at heq
  rw [hS_eq, hT_eq, hv_eq] at heq
  have hpow_eq : ∑ g ∈ S, (2 : ℝ) ^ g.val = ∑ g ∈ T, (2 : ℝ) ^ g.val :=
    mul_left_cancel₀ hδ.ne' (add_left_cancel heq)
  have hnat_eq : ∑ g ∈ S, (2 : ℕ) ^ g.val = ∑ g ∈ T, (2 : ℕ) ^ g.val := by
    exact_mod_cast hpow_eq
  exact sum_pow_two_inj S T hnat_eq

/-- Dot product of an integer vector with a real vector. -/
private def dotZ {m : ℕ} (a : Fin m → ℤ) (x : Fin m → ℝ) : ℝ :=
  ∑ g : Fin m, (a g : ℝ) * x g

/-- Cast an integer vector to a real vector. -/
private def castVec {m : ℕ} (a : Fin m → ℤ) : Fin m → ℝ :=
  fun g => (a g : ℝ)

private lemma sum_ite_indicator {m : ℕ} (S : Finset (Fin m)) (f : Fin m → ℝ) :
    ∑ g : Fin m, ((if g ∈ S then (1 : ℤ) else 0 : ℤ) : ℝ) * f g = ∑ g ∈ S, f g := by
  classical
  trans ∑ g : Fin m, if g ∈ S then f g else 0
  · refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs <;> simp
  · simp

/-- Finding a vertex `x*` of `{x | ∀ a ∈ C, 1 ≤ dotZ a x}` where tight constraints span `ℝ^m`. -/
private lemma exists_vertex {m : ℕ} (C : Finset (Fin m → ℤ))
    (hbasis : ∀ g : Fin m, Pi.single g (1 : ℤ) ∈ C)
    (x₀ : Fin m → ℝ) (hx₀ : ∀ a ∈ C, 1 ≤ dotZ a x₀) :
    ∃ x : Fin m → ℝ,
      (∀ a ∈ C, 1 ≤ dotZ a x) ∧
      Submodule.span ℝ (castVec '' {a : Fin m → ℤ | a ∈ C ∧ dotZ a x = 1}) = ⊤ := by
  classical
  have hstep : ∀ k : ℕ, ∀ x : Fin m → ℝ,
      (∀ a ∈ C, 1 ≤ dotZ a x) →
      m - Module.finrank ℝ (Submodule.span ℝ (castVec '' {a : Fin m → ℤ | a ∈ C ∧ dotZ a x = 1})) ≤ k →
      ∃ x' : Fin m → ℝ,
        (∀ a ∈ C, 1 ≤ dotZ a x') ∧
        Submodule.span ℝ (castVec '' {a : Fin m → ℤ | a ∈ C ∧ dotZ a x' = 1}) = ⊤ := by
    intro k
    induction k with
    | zero =>
      intro x hx hle
      have hdim : Module.finrank ℝ (Fin m → ℝ) = m := by simp
      have hge : Module.finrank ℝ (Fin m → ℝ) ≤
          Module.finrank ℝ (Submodule.span ℝ (castVec '' {a : Fin m → ℤ | a ∈ C ∧ dotZ a x = 1})) := by
        omega
      exact ⟨x, hx, Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le _) hge)⟩
    | succ k ih =>
      intro x hx hle
      set W : Submodule ℝ (Fin m → ℝ) :=
        Submodule.span ℝ (castVec '' {a : Fin m → ℤ | a ∈ C ∧ dotZ a x = 1})
      by_cases htop : W = ⊤
      · exact ⟨x, hx, htop⟩
      · -- Pick a nonzero vector orthogonal to W via EuclideanSpace.
        let e : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] (Fin m → ℝ) :=
          (EuclideanSpace.equiv (Fin m) ℝ).toLinearEquiv
        let W' : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := W.map e.symm.toLinearMap
        have hW'_ne : W' ≠ ⊤ := by
          intro hW'
          apply htop
          ext v
          constructor
          · intro _; trivial
          · intro _
            have hv : e.symm v ∈ W' := by rw [hW']; trivial
            rcases hv with ⟨u, hu, heq⟩
            have : u = v := e.symm.injective heq
            rwa [← this]
        have horth_ne : W'ᗮ ≠ ⊥ := by
          intro hbot
          have : CompleteSpace W' :=
            (Submodule.closed_of_finiteDimensional W').completeSpace_coe
          have htop' : W' = ⊤ := by
            rw [← Submodule.orthogonal_orthogonal W', hbot, Submodule.bot_orthogonal_eq_top]
          exact hW'_ne htop'
        obtain ⟨d', hd'_mem, hd'_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
        let d₀ : Fin m → ℝ := e d'
        have hd₀_ne : d₀ ≠ 0 := by
          intro h0
          exact hd'_ne (e.injective (by simpa [d₀] using h0))
        have hd₀_orth : ∀ w ∈ W, ∑ g : Fin m, w g * d₀ g = 0 := by
          intro w hw
          have hw' : e.symm w ∈ W' := ⟨w, hw, rfl⟩
          have hinner : ⟪e.symm w, d'⟫ = 0 := (Submodule.mem_orthogonal W' d').mp hd'_mem (e.symm w) hw'
          have hpi : ⟪e.symm w, d'⟫ = ∑ g : Fin m, d' g * (e.symm w) g := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          rw [hpi] at hinner
          convert hinner using 1
          refine Finset.sum_congr rfl fun g _ => ?_
          simp only [d₀, e]
          exact mul_comm _ _
        have hex_g : ∃ g₀ : Fin m, d₀ g₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hd₀_ne (funext hall)
        obtain ⟨g₀, hg₀_ne⟩ := hex_g
        let d : Fin m → ℝ := if d₀ g₀ < 0 then d₀ else -d₀
        have hd_neg : d g₀ < 0 := by
          dsimp only [d]
          split_ifs with hlt
          · exact hlt
          · have : 0 < d₀ g₀ := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hg₀_ne)
            simp [this]
        have hd_orth : ∀ w ∈ W, ∑ g : Fin m, w g * d g = 0 := by
          intro w hw
          dsimp only [d]
          split_ifs
          · exact hd₀_orth w hw
          · simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hd₀_orth w hw, neg_zero]
        -- Move along d until a new constraint becomes tight.
        let N : Finset (Fin m → ℤ) := C.filter fun a => dotZ a d < 0
        have hN_ne : N.Nonempty := by
          refine ⟨Pi.single g₀ (1 : ℤ), mem_filter.mpr ⟨hbasis g₀, ?_⟩⟩
          have hsingle : dotZ (Pi.single g₀ (1 : ℤ)) d = d g₀ := by
            unfold dotZ
            rw [Finset.sum_eq_single g₀]
            · simp
            · intro g _ hne; simp [Pi.single_eq_of_ne hne]
            · intro h; exact absurd (mem_univ g₀) h
          rw [hsingle]
          exact hd_neg
        obtain ⟨aStar, haStar_mem, haStar_min⟩ :=
          N.exists_min_image (fun a => (dotZ a x - 1) / (-dotZ a d)) hN_ne
        have haStar_C : aStar ∈ C := (mem_filter.mp haStar_mem).1
        have haStar_neg : dotZ aStar d < 0 := (mem_filter.mp haStar_mem).2
        let s : ℝ := (dotZ aStar x - 1) / (-dotZ aStar d)
        have hs_nn : 0 ≤ s := div_nonneg (by linarith [hx aStar haStar_C]) (by linarith)
        let x' : Fin m → ℝ := fun g => x g + s * d g
        have hdot_x' : ∀ a : Fin m → ℤ, dotZ a x' = dotZ a x + s * dotZ a d := by
          intro a
          unfold dotZ
          simp only [x', mul_add, sum_add_distrib, mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun g _ => by ring
        have hx' : ∀ a ∈ C, 1 ≤ dotZ a x' := by
          intro a ha
          rw [hdot_x']
          by_cases hneg : dotZ a d < 0
          · have haN : a ∈ N := mem_filter.mpr ⟨ha, hneg⟩
            have hs_le : s ≤ (dotZ a x - 1) / (-dotZ a d) := haStar_min a haN
            have hmul := (le_div_iff₀ (by linarith : 0 < -dotZ a d)).mp hs_le
            linarith
          · have hnn : 0 ≤ dotZ a d := le_of_not_gt hneg
            nlinarith [hx a ha]
        set Wnew : Submodule ℝ (Fin m → ℝ) :=
          Submodule.span ℝ (castVec '' {a : Fin m → ℤ | a ∈ C ∧ dotZ a x' = 1})
        have hW_le : W ≤ Wnew := by
          rw [Submodule.span_le]
          rintro _ ⟨a, ⟨haC, ha1⟩, rfl⟩
          apply Submodule.subset_span
          refine ⟨a, ⟨haC, ?_⟩, rfl⟩
          rw [hdot_x', ha1]
          have hmemW : castVec a ∈ W := Submodule.subset_span ⟨a, ⟨haC, ha1⟩, rfl⟩
          have h0 : dotZ a d = 0 := hd_orth (castVec a) hmemW
          rw [h0, mul_zero, add_zero]
        have haStar_tight : dotZ aStar x' = 1 := by
          rw [hdot_x']
          dsimp only [s]
          rw [div_neg, neg_mul, div_mul_cancel₀ _ haStar_neg.ne]
          ring
        have haStar_in : castVec aStar ∈ Wnew :=
          Submodule.subset_span ⟨aStar, ⟨haStar_C, haStar_tight⟩, rfl⟩
        have haStar_notin : castVec aStar ∉ W := by
          intro hmem
          have h0 : dotZ aStar d = 0 := hd_orth (castVec aStar) hmem
          linarith
        have hW_lt : W < Wnew := lt_of_le_of_ne hW_le (fun heq => haStar_notin (heq ▸ haStar_in))
        have hfin_lt : Module.finrank ℝ W < Module.finrank ℝ Wnew :=
          Submodule.finrank_lt_finrank_of_lt hW_lt
        have hfin_le : Module.finrank ℝ Wnew ≤ m := by
          simpa [Module.finrank_pi] using Submodule.finrank_le Wnew
        exact ih x' hx' (by change m - Module.finrank ℝ Wnew ≤ k; omega)
  exact hstep m x₀ hx₀ (Nat.sub_le m _)

/-- Determinant of an `m × m` integer matrix with entries in `{-1, 0, 1}` has absolute value ≤ `m!`. -/
private lemma natAbs_det_le_factorial {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ i j, |B i j| ≤ 1) : B.det.natAbs ≤ Nat.factorial m := by
  have habs : |B.det| ≤ (Nat.factorial m : ℤ) := by
    rw [Matrix.det_apply]
    calc
      |∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, B (σ i) i|
          ≤ ∑ σ : Equiv.Perm (Fin m), |Equiv.Perm.sign σ • ∏ i : Fin m, B (σ i) i| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin m), (1 : ℤ) := by
            refine Finset.sum_le_sum fun σ _ => ?_
            rw [Units.smul_def, zsmul_eq_mul, abs_mul]
            have hprod : |∏ i : Fin m, B (σ i) i| ≤ 1 := by
              rw [Finset.abs_prod]
              exact Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => hB (σ i) i)
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
              simp [h, hprod]
      _ = (Nat.factorial m : ℤ) := by
            simp [Fintype.card_perm, Fintype.card_fin]
  have hle : (B.det.natAbs : ℤ) ≤ (Nat.factorial m : ℤ) := by
    rw [Int.natCast_natAbs]
    exact habs
  exact_mod_cast hle

private theorem solution_aux :
    OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1.H1 := by
  classical
  intro m hm v hv
  obtain ⟨v', hv'_pos, hv'_inj, hv'_pres⟩ := exists_strict_perturbation v hv
  -- Build the finite {-1, 0, 1} constraint set C.
  let C_pos : Finset (Fin m → ℤ) :=
    univ.image fun g : Fin m => Pi.single g (1 : ℤ)
  let C_ord : Finset (Fin m → ℤ) :=
    (univ.filter fun p : Finset (Fin m) × Finset (Fin m) =>
      (∑ g ∈ p.1, v' g) < (∑ g ∈ p.2, v' g)).image
      fun p g => (if g ∈ p.2 then (1 : ℤ) else 0) - (if g ∈ p.1 then (1 : ℤ) else 0)
  let C : Finset (Fin m → ℤ) := C_pos ∪ C_ord
  have hC_basis : ∀ g : Fin m, Pi.single g (1 : ℤ) ∈ C := fun g =>
    mem_union_left _ (mem_image.mpr ⟨g, mem_univ g, rfl⟩)
  have hC_entries : ∀ a ∈ C, ∀ g : Fin m, |a g| ≤ 1 := by
    intro a ha g
    rcases mem_union.mp ha with h1 | h2
    · rcases mem_image.mp h1 with ⟨g₀, _, rfl⟩
      by_cases hg : g = g₀
      · subst hg; simp
      · simp [Pi.single_eq_of_ne hg]
    · rcases mem_image.mp h2 with ⟨p, _, rfl⟩
      by_cases h2' : g ∈ p.2 <;> by_cases h1' : g ∈ p.1 <;> simp [h2', h1']
  have hC_pos_dot : ∀ a ∈ C, 0 < dotZ a v' := by
    intro a ha
    rcases mem_union.mp ha with h1 | h2
    · rcases mem_image.mp h1 with ⟨g₀, _, rfl⟩
      have hsingle : dotZ (Pi.single g₀ (1 : ℤ)) v' = v' g₀ := by
        unfold dotZ
        rw [Finset.sum_eq_single g₀]
        · simp
        · intro g _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (mem_univ g₀) h
      rw [hsingle]
      exact hv'_pos g₀
    · rcases mem_image.mp h2 with ⟨p, hp, rfl⟩
      have hlt : (∑ g ∈ p.1, v' g) < (∑ g ∈ p.2, v' g) := (mem_filter.mp hp).2
      have hdiff : dotZ (fun g => (if g ∈ p.2 then (1 : ℤ) else 0) -
          (if g ∈ p.1 then (1 : ℤ) else 0)) v' = (∑ g ∈ p.2, v' g) - (∑ g ∈ p.1, v' g) := by
        unfold dotZ
        simp only [Int.cast_sub, sub_mul, sum_sub_distrib]
        rw [sum_ite_indicator p.2 v', sum_ite_indicator p.1 v']
      rw [hdiff]
      linarith
  have hC_ne : C.Nonempty := ⟨Pi.single ⟨0, hm⟩ (1 : ℤ), hC_basis ⟨0, hm⟩⟩
  let m0 : ℝ := C.inf' hC_ne (fun a => dotZ a v')
  have hm0_pos : 0 < m0 := (lt_inf'_iff hC_ne).mpr hC_pos_dot
  let x₀ : Fin m → ℝ := fun g => m0⁻¹ * v' g
  have hx₀ : ∀ a ∈ C, 1 ≤ dotZ a x₀ := by
    intro a ha
    have hdot : dotZ a x₀ = m0⁻¹ * dotZ a v' := by
      unfold dotZ
      simp only [x₀, mul_sum]
      refine Finset.sum_congr rfl fun g _ => by ring
    rw [hdot]
    have hle : m0 ≤ dotZ a v' := inf'_le _ ha
    calc
      (1 : ℝ) = m0⁻¹ * m0 := (inv_mul_cancel₀ hm0_pos.ne').symm
      _ ≤ m0⁻¹ * dotZ a v' := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hm0_pos.le)
  -- Find a vertex x* where tight constraints span ℝ^m.
  obtain ⟨x, hx_feas, hx_span⟩ := exists_vertex C hC_basis x₀ hx₀
  set Tset : Set (Fin m → ℝ) := castVec '' {a : Fin m → ℤ | a ∈ C ∧ dotZ a x = 1}
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℝ Tset
  have ht_span_top : Submodule.span ℝ t = ⊤ := ht_span.trans hx_span
  have ht_fin : t.Finite := ht_li.finite
  let : Fintype t := ht_fin.fintype
  let bt : Module.Basis t ℝ (Fin m → ℝ) :=
    Module.Basis.mk ht_li (by simpa [Subtype.range_coe] using ht_span_top.ge)
  have hcard : Fintype.card (Fin m) = Fintype.card t := by
    rw [← Module.finrank_eq_card_basis bt, Module.finrank_pi]
  obtain ⟨et⟩ := Fintype.card_eq.mp hcard
  have hex_row : ∀ i : Fin m, ∃ a : Fin m → ℤ, a ∈ C ∧ dotZ a x = 1 ∧ castVec a = (et i).1 := by
    intro i
    have hmem : (et i).1 ∈ Tset := ht_sub (et i).2
    rcases hmem with ⟨a, ⟨haC, ha1⟩, haeq⟩
    exact ⟨a, haC, ha1, haeq⟩
  choose row hrow_C hrow_tight hrow_eq using hex_row
  -- Build the m × m integer matrix A with rows `row i`.
  let A : Matrix (Fin m) (Fin m) ℤ := fun i j => row i j
  let A_R : Matrix (Fin m) (Fin m) ℝ := A.map (Int.castRingHom ℝ)
  have hA_R_rows : LinearIndependent ℝ (fun i : Fin m => A_R i) := by
    have heq : (fun i : Fin m => A_R i) = (fun u : t => u.1) ∘ et := by
      ext i j
      change (row i j : ℝ) = (et i).1 j
      exact congrArg (fun f : Fin m → ℝ => f j) (hrow_eq i)
    rw [heq]
    exact ht_li.comp et et.injective
  have hA_R_det_ne : A_R.det ≠ 0 := by
    have hunit : IsUnit A_R := (Matrix.linearIndependent_rows_iff_isUnit (A := A_R)).mp hA_R_rows
    exact ((Matrix.isUnit_iff_isUnit_det A_R).mp hunit).ne_zero
  have hA_det_cast : (A.det : ℝ) = A_R.det := by
    simpa [A_R] using (Int.castRingHom ℝ).map_det A
  have hA_det_ne : A.det ≠ 0 := by
    intro h0
    apply hA_R_det_ne
    rw [← hA_det_cast, h0, Int.cast_zero]
  have hA_R_mulVec : A_R.mulVec x = fun _ => (1 : ℝ) := by
    ext i
    change ∑ j : Fin m, (row i j : ℝ) * x j = 1
    exact hrow_tight i
  -- Apply Cramer's rule: u = A.cramer 1 satisfies (u g : ℝ) = (A.det : ℝ) * x g.
  let u : Fin m → ℤ := A.cramer (fun _ => (1 : ℤ))
  have hu_eq : ∀ g : Fin m, (u g : ℝ) = (A.det : ℝ) * x g := by
    have hmul_int : A.adjugate * A = A.det • (1 : Matrix (Fin m) (Fin m) ℤ) :=
      Matrix.adjugate_mul A
    have hmul_R : (A.adjugate.map (Int.castRingHom ℝ)) * A_R = (A.det : ℝ) • 1 := by
      have h := congrArg (Matrix.map · (Int.castRingHom ℝ)) hmul_int
      have hlhs : (A.adjugate * A).map (Int.castRingHom ℝ) =
          A.adjugate.map (Int.castRingHom ℝ) * A_R := by
        ext i j
        simp [A_R, Matrix.mul_apply]
      have hrhs : (A.det • (1 : Matrix (Fin m) (Fin m) ℤ)).map (Int.castRingHom ℝ) =
          (A.det : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
        ext i j
        change (((A.det • (1 : Matrix (Fin m) (Fin m) ℤ)) i j : ℤ) : ℝ) =
          ((A.det : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) i j
        by_cases hij : i = j <;> simp [Matrix.smul_apply, hij]
      rwa [hlhs, hrhs] at h
    have h1 : (A.adjugate.map (Int.castRingHom ℝ)).mulVec (A_R.mulVec x) = (A.det : ℝ) • x := by
      rw [Matrix.mulVec_mulVec, hmul_R, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hA_R_mulVec] at h1
    have h3 : (fun g : Fin m => (u g : ℝ)) =
        (A.adjugate.map (Int.castRingHom ℝ)).mulVec (fun _ => (1 : ℝ)) := by
      ext g
      have hc : u = A.adjugate.mulVec (fun _ => (1 : ℤ)) :=
        Matrix.cramer_eq_adjugate_mulVec A (fun _ => (1 : ℤ))
      rw [hc]
      simp [Matrix.mulVec, dotProduct, Matrix.map_apply]
    intro g
    have hcoord := congrArg (fun f : Fin m → ℝ => f g) (h3.trans h1)
    simpa using hcoord
  -- Define w g = |u g| ∈ ℕ and D = |A.det| ∈ ℕ.
  let D : ℕ := A.det.natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr hA_det_ne
  let w : Fin m → ℕ := fun g => (u g).natAbs
  have hx_ge_one : ∀ g : Fin m, 1 ≤ x g := by
    intro g
    have h1 := hx_feas (Pi.single g (1 : ℤ)) (hC_basis g)
    have hsingle : dotZ (Pi.single g (1 : ℤ)) x = x g := by
      unfold dotZ
      rw [Finset.sum_eq_single g]
      · simp
      · intro k _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (mem_univ g) h
    rwa [hsingle] at h1
  have hw_eq : ∀ g : Fin m, (w g : ℝ) = (D : ℝ) * x g := by
    intro g
    have hgx : 0 ≤ x g := by linarith [hx_ge_one g]
    have habs : |(u g : ℝ)| = |(A.det : ℝ)| * x g := by
      rw [hu_eq g, abs_mul, abs_of_nonneg hgx]
    have hnat_abs : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    dsimp only [w, D]
    rw [hnat_abs (u g), hnat_abs A.det]
    exact habs
  have hw_bounds : ∀ g : Fin m, 1 ≤ w g ∧ w g ≤ Nat.factorial m := by
    intro g
    constructor
    · have hge : (1 : ℝ) ≤ (w g : ℝ) := by
        rw [hw_eq g]
        have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
        nlinarith [hx_ge_one g]
      exact_mod_cast hge
    · have hcr : u g = (A.updateCol g (fun _ => (1 : ℤ))).det :=
        Matrix.cramer_apply A (fun _ => (1 : ℤ)) g
      dsimp only [w]
      rw [hcr]
      apply natAbs_det_le_factorial
      intro i j
      by_cases hj : j = g
      · subst hj; simp [Matrix.updateCol_self]
      · simp only [Matrix.updateCol_ne hj]
        exact hC_entries (row i) (hrow_C i) j
  have hw_pres' : ∀ S T : Finset (Fin m), (∑ g ∈ S, v' g) < (∑ g ∈ T, v' g) →
      (∑ g ∈ S, w g) < (∑ g ∈ T, w g) := by
    intro S T hlt
    let a : Fin m → ℤ := fun g =>
      (if g ∈ T then (1 : ℤ) else 0) - (if g ∈ S then (1 : ℤ) else 0)
    have haC : a ∈ C :=
      mem_union_right _ (mem_image.mpr ⟨(S, T), mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩)
    have ha1 : 1 ≤ dotZ a x := hx_feas a haC
    have hdiff : (D : ℝ) * dotZ a x = (∑ g ∈ T, (w g : ℝ)) - (∑ g ∈ S, (w g : ℝ)) := by
      have hdot : dotZ a x = (∑ g ∈ T, x g) - (∑ g ∈ S, x g) := by
        unfold dotZ
        simp only [a, Int.cast_sub, sub_mul, sum_sub_distrib]
        rw [sum_ite_indicator T x, sum_ite_indicator S x]
      rw [hdot, mul_sub, mul_sum, mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun g _ => (hw_eq g).symm
    have hpos : (0 : ℝ) < (∑ g ∈ T, (w g : ℝ)) - (∑ g ∈ S, (w g : ℝ)) := by
      rw [← hdiff]
      have hD_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
      nlinarith
    have hlt_r : (∑ g ∈ S, (w g : ℝ)) < (∑ g ∈ T, (w g : ℝ)) := by linarith
    exact_mod_cast hlt_r
  refine ⟨w, hw_bounds, ?_, fun S T hlt => hw_pres' S T (hv'_pres S T hlt)⟩
  intro S T heq
  rcases lt_trichotomy (∑ g ∈ S, v' g) (∑ g ∈ T, v' g) with hlt | he | hgt
  · exact absurd heq (ne_of_lt (hw_pres' S T hlt))
  · exact hv'_inj he
  · exact absurd heq.symm (ne_of_lt (hw_pres' T S hgt))

end OMA.P_maximal_ef1_R1_H1

theorem OMA.solution :
    OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R1.H1 :=
  OMA.P_maximal_ef1_R1_H1.solution_aux
