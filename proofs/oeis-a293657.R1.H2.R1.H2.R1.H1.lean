import OMAReductions.R_oeis_a293657_R1_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a293657

private def b2d (b : Bool) : ℕ := cond b 3 1

private def wordVal (L : List Bool) : ℕ :=
  Nat.ofDigits 4 (L.map b2d)

private lemma not_prime_of_dvd {N d : ℕ} (hd1 : 1 < d) (hdN : d < N) (hdvd : N % d = 0) :
    ¬ N.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hdvd) with h | h <;> omega

private lemma digit_one_or_three {n d : ℕ} (hd : d ∈ Nat.digits 4 n)
    (h0 : 0 ∉ Nat.digits 4 n) (h2 : 2 ∉ Nat.digits 4 n) : d = 1 ∨ d = 3 := by
  have hlt : d < 4 := Nat.digits_lt_base (by decide : 1 < 4) hd
  have hne0 : d ≠ 0 := fun e => h0 (e ▸ hd)
  have hne2 : d ≠ 2 := fun e => h2 (e ▸ hd)
  omega

private lemma digits_eq_map_bool : ∀ (D : List ℕ),
    (∀ d ∈ D, d = 1 ∨ d = 3) → D = (D.map (fun d => decide (d = 3))).map b2d
  | [], _ => rfl
  | d :: ds, h => by
      rw [List.map_cons, List.map_cons]
      congr 1
      · rcases h d (List.mem_cons_self ..) with rfl | rfl <;> rfl
      · exact digits_eq_map_bool ds (fun x hx => h x (List.mem_cons_of_mem _ hx))

private lemma no_circ_len5 :
    ∀ b0 b1 b2 b3 b4 : Bool,
      1013 < wordVal [b0, b1, b2, b3, b4] →
      ∃ k ∈ Finset.range 5, ∃ d ∈ Finset.Icc 2 63,
        d < Nat.ofDigits 4 (([b0, b1, b2, b3, b4].map b2d).rotate k) ∧
        Nat.ofDigits 4 (([b0, b1, b2, b3, b4].map b2d).rotate k) % d = 0 := by
  decide

private lemma no_circ_len6 :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      ¬ ((b0 && b1 && b2 && b3 && b4 && b5) = true ∨
        (!b0 && !b1 && !b2 && !b3 && !b4 && !b5) = true) →
      (([b0, b1, b2, b3, b4, b5].map b2d).count 1) % 3 ≠ 0 →
      ∃ k ∈ Finset.range 6, ∃ d ∈ Finset.Icc 2 63,
        d < Nat.ofDigits 4 (([b0, b1, b2, b3, b4, b5].map b2d).rotate k) ∧
        Nat.ofDigits 4 (([b0, b1, b2, b3, b4, b5].map b2d).rotate k) % d = 0 := by
  decide

theorem OMA.solution : OMA.R_oeis_a293657_R1_H2_R1_H2_R1.H1 := by
  intro n hnlt hcirc hneq hrem
  by_contra! hgt
  have h0 : 0 ∉ Nat.digits 4 n := fun h => hrem (Or.inl h)
  have h2 : 2 ∉ Nat.digits 4 n := fun h => hrem (Or.inr (Or.inl h))
  have hc3 : (Nat.digits 4 n).count 1 % 3 ≠ 0 := fun h => hrem (Or.inr (Or.inr h))
  have hlen_le6 : (Nat.digits 4 n).length ≤ 6 :=
    (Nat.digits_length_le_iff (by decide : 1 < 4) n).mpr (by norm_num; exact hnlt)
  have hlen_gt4 : 4 < (Nat.digits 4 n).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 4) n).mpr (by norm_num; omega)
  let B : List Bool := (Nat.digits 4 n).map (fun d => decide (d = 3))
  have hD : Nat.digits 4 n = B.map b2d :=
    digits_eq_map_bool (Nat.digits 4 n) (fun d hd => digit_one_or_three hd h0 h2)
  have hBlen : B.length = (Nat.digits 4 n).length := List.length_map ..
  have hn_val : n = wordVal B := by
    unfold wordVal
    rw [← hD, Nat.ofDigits_digits]
  have hlen56 : B.length = 5 ∨ B.length = 6 := by omega
  rcases hlen56 with h5 | h6
  · rcases B with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩ <;> simp at h5
    rw [hn_val] at hgt
    obtain ⟨k, _, d, hdI, hdlt, hdmod⟩ := no_circ_len5 b0 b1 b2 b3 b4 hgt
    have hd1 : 1 < d := by have := (Finset.mem_Icc.mp hdI).1; omega
    exact not_prime_of_dvd hd1 hdlt hdmod (hD ▸ hcirc k)
  · rcases B with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at h6
    have hall : ¬ ((b0 && b1 && b2 && b3 && b4 && b5) = true ∨
        (!b0 && !b1 && !b2 && !b3 && !b4 && !b5) = true) := by
      intro ha
      apply hneq
      intro d hd e he
      rw [hD] at hd he
      rcases ha with ht | hf
      · simp only [Bool.and_eq_true] at ht
        rcases ht with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        simp [b2d] at hd he; omega
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf
        rcases hf with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        simp [b2d] at hd he; omega
    rw [hD] at hc3
    obtain ⟨k, _, d, hdI, hdlt, hdmod⟩ := no_circ_len6 b0 b1 b2 b3 b4 b5 hall hc3
    have hd1 : 1 < d := by have := (Finset.mem_Icc.mp hdI).1; omega
    exact not_prime_of_dvd hd1 hdlt hdmod (hD ▸ hcirc k)
