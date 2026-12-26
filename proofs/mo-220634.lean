import OMAStatements.S_mo_220634
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_220634

variable {K : Type} [Field K] [Algebra ℂ K]

def dl (f : Kˣ) : Derivation ℂ K K →+ K where
  toFun v := dlog f v
  map_zero' := by simp [dlog]
  map_add' v w := by simp [dlog, add_div]

theorem c1_eq {ι : Type} (h : ι → Kˣ) (i j : ι) (v : Derivation ℂ K K) :
    c1 h i j v = dl (h j) v - dl (h i) v := by
  have h1 := (h i).ne_zero
  have h2 := (h j).ne_zero
  change v ((h j / h i : Kˣ) : K) / ((h j / h i : Kˣ) : K) = v (h j) / h j - v (h i) / h i
  rw [Units.val_div_eq_div_val, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem split_eq {ι : Type} (h : ι → Kˣ) (i : ι) (v : Derivation ℂ K K) :
    split h i v = (dl (h i) v, v) := rfl

theorem d_dl {ι : Type} (f : Kˣ) {n : ℕ} (θ : (Fin (n + 1) → ι) → Derivation ℂ K K)
    (hθ : d θ = 0) (σ : Fin (n + 2) → ι) :
    ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) • dl f (θ (σ ∘ k.succAbove)) = 0 := by
  have := congrArg (dl f) (congrFun hθ σ)
  simpa only [d, map_sum, map_zsmul, Pi.zero_apply, map_zero] using this

theorem d_split_fst {ι : Type} (h : ι → Kˣ) {n : ℕ}
    (θ : (Fin (n + 1) → ι) → Derivation ℂ K K) (hθ : d θ = 0) (σ : Fin (n + 2) → ι) :
    d (fun σ => dl (h (σ 0)) (θ σ)) σ = cup h θ σ := by
  have h0 := d_dl (h (σ 0)) θ hθ σ
  rw [Fin.sum_univ_succ] at h0
  simp only [d, cup, c1_eq]
  rw [Fin.sum_univ_succ]
  simp only [Function.comp_apply, Fin.succ_succAbove_zero, Fin.succAbove_zero,
    Fin.val_zero, pow_zero, one_smul, Fin.succ_zero_eq_one] at h0 ⊢
  linear_combination h0

theorem d_cup {ι : Type} (h : ι → Kˣ) {n : ℕ}
    (θ : (Fin (n + 1) → ι) → Derivation ℂ K K) (hθ : d θ = 0) (σ : Fin (n + 3) → ι) :
    d (cup h θ) σ = 0 := by
  have h0 := d_dl (h (σ 0)) θ hθ (σ ∘ Fin.succ)
  have h1 := d_dl (h (σ 1)) θ hθ (σ ∘ Fin.succ)
  have e : ∀ k : Fin (n + 1), (σ ∘ k.succ.succ.succAbove) ∘ Fin.succ
      = (σ ∘ Fin.succ) ∘ k.succ.succAbove := by
    intro k; funext x; simp [Function.comp]
  have e1 : (σ ∘ (1 : Fin (n+3)).succAbove) ∘ Fin.succ
      = (σ ∘ Fin.succ) ∘ Fin.succ := by
    funext x
    change σ ((Fin.succ (0 : Fin (n+2))).succAbove x.succ) = _
    rw [Fin.succ_succAbove_succ, Fin.succAbove_zero]; rfl
  have e2 : ∀ k : Fin (n + 1), k.succ.succ.succAbove 1 = 1 := by
    intro k
    change k.succ.succ.succAbove (Fin.succ (0 : Fin (n+1))) = Fin.succ (0 : Fin (n+2))
    rw [Fin.succ_succAbove_succ, Fin.succ_succAbove_zero]
  have e3 : (1 : Fin (n+3)).succAbove 1 = Fin.succ 1 := by
    change (Fin.succ (0 : Fin (n+2))).succAbove (Fin.succ (0 : Fin (n+1))) = _
    rw [Fin.succ_succAbove_succ, Fin.succAbove_zero]; rfl
  have e4 : (1 : Fin (n+3)).succAbove 0 = 0 := Fin.succ_succAbove_zero (0 : Fin (n+2))
  have e5 : ((1 : Fin (n+3)) : ℕ) = 1 := rfl
  rw [Fin.sum_univ_succ] at h0 h1
  simp only [d, cup, c1_eq]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [e, e1, Fin.succ_zero_eq_one]
  simp only [Function.comp_apply, Fin.succ_succAbove_zero, Fin.succAbove_zero, e2, e3, e4, e5,
    Fin.val_zero, pow_zero, one_smul, Fin.succ_zero_eq_one, Fin.val_succ, smul_sub,
    Finset.sum_sub_distrib, pow_succ, mul_neg, mul_one, neg_neg, neg_smul, zero_add,
    Finset.sum_neg_distrib] at h0 h1 ⊢
  linear_combination h0 - h1

theorem d_pair {ι : Type} {n : ℕ} (a : (Fin (n + 1) → ι) → K)
    (θ : (Fin (n + 1) → ι) → Derivation ℂ K K) (σ : Fin (n + 2) → ι) :
    d (fun σ => (a σ, θ σ)) σ = (d a σ, d θ σ) := by
  ext1 <;> simp [d, Prod.fst_sum, Prod.snd_sum]

end OMA_Helpers

open OMA.S_mo_220634 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_220634.main := by
  intro K _ _ ι h
  refine ⟨fun i j v => ?_, fun i j k v => ?_, fun n θ hθ => ⟨?_, ?_, fun L hL => ?_⟩⟩
  · rw [c1_eq, split_eq, split_eq, Prod.mk_sub_mk, sub_self]
  · simp only [c1_eq]; ring
  · funext σ
    simp only [split_eq]
    rw [d_pair, d_split_fst h θ hθ, hθ]; rfl
  · funext σ; exact d_cup h θ hθ σ
  · refine ⟨fun σ => (L σ).1 - dl (h (σ 0)) (θ σ), ?_⟩
    funext σ
    have hL' : L = fun σ => ((L σ).1, θ σ) := by
      funext τ; rw [← hL τ]
    rw [← d_split_fst h θ hθ]
    conv_lhs => rw [hL']
    rw [d_pair, hθ]
    ext1
    · simp only [d, smul_sub, Finset.sum_sub_distrib]; ring
    · rfl
