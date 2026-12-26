import OMAReductions.R_OeisA238568_conjecture_3_R1_H2_R2
import Mathlib

-- Reduction OeisA238568.conjecture_3.R1.H2.R2.H1.R1
-- Credit: @Genbox

/-!
Separate the geometry of the sample, a short-interval prime number
estimate, and a signed Fourier correlation. Write N = π(n²).
The interval [n²,n²+N) is a full period and contains every sample.
H1 and H2 make the zero frequency at least 0.882 n N.
H3 allows cancellation costing up to 0.5 n N in the other modes.
All three estimates are open here.
-/

namespace OMA.R_OeisA238568_conjecture_3_R1_H2_R2_H1_R1

open Finset ArithmeticFunction ZMod AddChar

def H1 : Prop := ∀ n : ℕ, 100 < n →
  let S : Finset ℕ := (Ico 1 n).image (fun k => n^2 + Nat.primeCounting (k*n) - 1)
  49*n ≤ 50*S.card

def H2 : Prop := ∀ n : ℕ, 100 < n →
  let N := Nat.primeCounting (n^2)
  9 * (N : ℝ) ≤ 10 * ∑ m ∈ Ico (n^2) (n^2+N), vonMangoldt m

def H3 : Prop := ∀ n : ℕ, 100 < n → ∀ N : ℕ, ∀ [NeZero N], N = Nat.primeCounting (n^2) →
  let S : Finset ℕ := (Ico 1 n).image (fun k => n^2 + Nat.primeCounting (k*n) - 1)
  let F := fun t : ZMod N => ∑ m ∈ Ico (n^2) (n^2+N),
    (vonMangoldt m : ℂ) * stdAddChar (t * (m : ZMod N))
  let G := fun t : ZMod N => ∑ x ∈ S, stdAddChar (-(t * (x : ZMod N)))
  2 * (∑ t ∈ univ.erase 0, F t * G t).re ≥ -((n : ℝ) * N)

private lemma kernel {N a m x : ℕ} [NeZero N]
    (hm : m ∈ Ico a (a+N)) (hx : x ∈ Ico a (a+N)) :
    (∑ t : ZMod N, stdAddChar (t * (m : ZMod N)) *
      stdAddChar (-(t * (x : ZMod N)))) = if m = x then (N : ℂ) else 0 := by
  have he : (m : ZMod N) - (x : ZMod N) = 0 ↔ m = x := by
    rw [sub_eq_zero]
    constructor
    · intro h
      obtain ⟨hl,hu⟩ := mem_Ico.mp hm
      obtain ⟨gl,gu⟩ := mem_Ico.mp hx
      have hh : ((m-a : ℕ) : ZMod N) = ((x-a : ℕ) : ZMod N) := by
        rw [Nat.cast_sub hl, Nat.cast_sub gl, h]
      have hv := congrArg ZMod.val hh
      rw [ZMod.val_natCast_of_lt (by omega : m-a < N),
        ZMod.val_natCast_of_lt (by omega : x-a < N)] at hv
      omega
    · rintro rfl
      rfl
  simp_rw [← map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  rw [sum_mulShift _ (isPrimitive_stdAddChar N), ZMod.card]
  simp only [he, apply_ite Nat.cast, Nat.cast_zero]

private lemma correlation {N : ℕ} [NeZero N] (a : ℕ) (S : Finset ℕ)
    (hs : S ⊆ Ico a (a+N)) (w : ℕ → ℂ) :
    (∑ t : ZMod N, (∑ m ∈ Ico a (a+N), w m * stdAddChar (t * (m : ZMod N))) *
      ∑ x ∈ S, stdAddChar (-(t * (x : ZMod N)))) = (N : ℂ) * ∑ x ∈ S, w x := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  simp only [Finset.sum_mul, mul_assoc]
  rw [sum_comm]
  calc
    _ = ∑ m ∈ Ico a (a+N), w m * (if m = x then (N : ℂ) else 0) := by
      apply sum_congr rfl
      intro m hm
      rw [← Finset.mul_sum, kernel hm (hs hx)]
    _ = _ := by simp [mul_ite, hs hx, mul_comm]

theorem main : H1 → H2 → H3 → OMA.R_OeisA238568_conjecture_3_R1_H2_R2.H1 := by
  intro density bulk modes n hn
  let N := Nat.primeCounting (n^2)
  have hN : 0 < N := by
    calc
      0 < Nat.primeCounting 2 := by decide
      _ ≤ N := Nat.monotone_primeCounting (by nlinarith)
  let : NeZero N := ⟨hN.ne'⟩
  let S : Finset ℕ := (Ico 1 n).image (fun k => n^2 + Nat.primeCounting (k*n) - 1)
  have hs : S ⊆ Ico (n^2) (n^2+N) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    have low : 1 ≤ Nat.primeCounting (k*n) := by
      calc
        1 = Nat.primeCounting 2 := by decide
        _ ≤ _ := Nat.monotone_primeCounting (by nlinarith)
    have high : Nat.primeCounting (k*n) ≤ N := Nat.monotone_primeCounting (by nlinarith)
    rw [mem_Ico]
    omega
  let F := fun t : ZMod N => ∑ m ∈ Ico (n^2) (n^2+N),
    (vonMangoldt m : ℂ) * stdAddChar (t * (m : ZMod N))
  let G := fun t : ZMod N => ∑ x ∈ S, stdAddChar (-(t * (x : ZMod N)))
  have total : (∑ t, F t * G t) = (N : ℂ) * ∑ x ∈ S, (vonMangoldt x : ℂ) :=
    correlation (n^2) S hs (fun x => (vonMangoldt x : ℂ))
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod N))] at total
  have zero : F 0 * G 0 = ((∑ m ∈ Ico (n^2) (n^2+N), vonMangoldt m : ℝ) : ℂ) * S.card := by
    simp [F, G]
  rw [zero, ← Complex.ofReal_sum] at total
  have parts := congrArg Complex.re total
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at parts
  have hG : -((n : ℝ) * N) ≤ 2 * (∑ t ∈ univ.erase 0, F t * G t).re := modes n hn N rfl
  have hd : 49*(n : ℝ) ≤ 50*S.card := by exact_mod_cast (show 49*n ≤ 50*S.card from density n hn)
  have hb : 9*(N : ℝ) ≤ 10 * ∑ m ∈ Ico (n^2) (n^2+N), vonMangoldt m := bulk n hn
  have hprod := mul_le_mul hb hd (by positivity) (by linarith)
  change (n : ℝ) * Real.log 2 / 2 < ∑ x ∈ S, vonMangoldt x
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  apply lt_of_mul_lt_mul_left _ hNr.le
  have hl := mul_lt_mul_of_pos_left Real.log_two_lt_d9
    (show (0 : ℝ) < (N : ℝ) * n by positivity)
  linarith only [hprod, parts, hG, hl, show (0 : ℝ) < (N : ℝ) * n by positivity]

end OMA.R_OeisA238568_conjecture_3_R1_H2_R2_H1_R1
