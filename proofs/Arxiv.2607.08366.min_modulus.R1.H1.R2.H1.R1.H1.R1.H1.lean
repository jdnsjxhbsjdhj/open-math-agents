import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @remuonageru

/-!
A lower bound for odd moduli supporting a valid nine-element set.

The doubling dichotomy and complementary sum estimate are from the
ancestor reduction R1.H1.R2. We use a translate of the fourfold sumset
inside the fivefold sumset, so the argument needs no intersection
hypothesis on the translated triples.
-/

open Finset Arxiv.«2607.08366»
open scoped Pointwise

open private OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.u_gap_theorem
  OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.bound_U_eq_zero
  OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.card_sum4_of_U_ord_ge_n
  OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.self_multiset_repr
  OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.add_multiset_repr
  OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.complement_inter_le
  from OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H1_R2

lemma odd_nine_lower {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (ha : #A = 9) (hv : IsValidMod A) : 385 ≤ N := by
  classical
  rcases OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.u_gap_theorem hodd hv (by omega) with hzero | hlarge
  · have hpow := OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.bound_U_eq_zero hodd hv (by omega) hzero
    rw [ha] at hpow
    norm_num at hpow
    omega
  · have hfour := OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.card_sum4_of_U_ord_ge_n hodd hv (by omega) hlarge
    have hsum : ∑ j ∈ Finset.Icc 1 4, Nat.choose 9 j = 255 := by decide
    rw [ha, hsum] at hfour
    have htranslate : #(A + A + A + A) ≤ #(A + A + A + A + A) :=
      Finset.card_le_card_add_right (Finset.card_pos.mp (by omega : 0 < #A))
    -- The two families of sums together occupy at least 510 - 126 residues.
    have h1 := OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.self_multiset_repr A
    have h2 := OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.add_multiset_repr h1 h1
    have h3 := OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.add_multiset_repr h2 h1
    have h4 := OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.add_multiset_repr h3 h1
    have h5 := OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.add_multiset_repr h4 h1
    have cover := OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.complement_inter_le hodd hv (by omega : 5 + 4 = #A) h5 h4
    rw [ha, show Nat.choose 9 5 = 126 by decide] at cover
    omega

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro N hN hodd A ha hv _
  have := odd_nine_lower hodd ha hv
  omega
