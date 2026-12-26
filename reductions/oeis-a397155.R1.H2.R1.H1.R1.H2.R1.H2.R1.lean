import OMAReductions.R_oeis_a397155_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a397155.R1.H2.R1.H1.R1.H2.R1 at n = 850 (cases in [701, 850]). -/

namespace OMA.R_oeis_a397155_R1_H2_R1_H1_R1_H2_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

set_option maxRecDepth 100000 in
private theorem exists_701 (hm : 701 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 701 ^ 3 = 2 * q + r :=
  ⟨5, 344472091, (by norm_num), (lucas_prime 344472091 2 [2, 3, 5, 19, 59, 10243] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_702 (hm : 702 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 702 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_703 (hm : 703 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 703 ^ 3 = 2 * q + r :=
  ⟨13, 347428901, (by norm_num), (lucas_prime 347428901 2 [2, 2, 5, 5, 7, 13, 73, 523] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_704 (hm : 704 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 704 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_705 (hm : 705 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 705 ^ 3 = 2 * q + r :=
  ⟨11, 350402603, (by norm_num), (lucas_prime 350402603 2 [2, 11, 2333, 6827] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_706 (hm : 706 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 706 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_707 (hm : 707 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 707 ^ 3 = 2 * q + r :=
  ⟨2, 353393239, (by norm_num), (lucas_prime 353393239 15 [2, 3, 11, 5354443] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_708 (hm : 708 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 708 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_709 (hm : 709 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 709 ^ 3 = 2 * q + r :=
  ⟨19, 356400791, (by norm_num), (lucas_prime 356400791 13 [2, 5, 269, 132491] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_710 (hm : 710 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 710 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_711 (hm : 711 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 711 ^ 3 = 2 * q + r :=
  ⟨2, 359425427, (by norm_num), (lucas_prime 359425427 2 [2, 269, 643, 1039] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_712 (hm : 712 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 712 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_713 (hm : 713 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 713 ^ 3 = 2 * q + r :=
  ⟨5, 362467087, (by norm_num), (lucas_prime 362467087 3 [2, 3, 60411181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_714 (hm : 714 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 714 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_715 (hm : 715 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 715 ^ 3 = 2 * q + r :=
  ⟨3, 365525869, (by norm_num), (lucas_prime 365525869 2 [2, 2, 3, 101, 191, 1579] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_716 (hm : 716 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 716 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_717 (hm : 717 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 717 ^ 3 = 2 * q + r :=
  ⟨2, 368601809, (by norm_num), (lucas_prime 368601809 3 [2, 2, 2, 2, 41, 211, 2663] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_718 (hm : 718 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 718 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_719 (hm : 719 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 719 ^ 3 = 2 * q + r :=
  ⟨11, 371694937, (by norm_num), (lucas_prime 371694937 10 [2, 2, 2, 3, 17, 53, 17189] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_720 (hm : 720 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 720 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_721 (hm : 721 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 721 ^ 3 = 2 * q + r :=
  ⟨19, 374805323, (by norm_num), (lucas_prime 374805323 2 [2, 3919, 47819] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_722 (hm : 722 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 722 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_723 (hm : 723 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 723 ^ 3 = 2 * q + r :=
  ⟨5, 377933057, (by norm_num), (lucas_prime 377933057 3 [2, 2, 2, 2, 2, 2, 2, 2, 23, 64187] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_724 (hm : 724 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 724 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_725 (hm : 725 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 725 ^ 3 = 2 * q + r :=
  ⟨2, 381078121, (by norm_num), (lucas_prime 381078121 13 [2, 2, 2, 3, 5, 17, 367, 509] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_726 (hm : 726 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 726 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_727 (hm : 727 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 727 ^ 3 = 2 * q + r :=
  ⟨271, 384240041, (by norm_num), (lucas_prime 384240041 3 [2, 2, 2, 5, 19, 31, 47, 347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_728 (hm : 728 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 728 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_729 (hm : 729 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 729 ^ 3 = 2 * q + r :=
  ⟨5, 387420479, (by norm_num), (lucas_prime 387420479 31 [2, 193710239] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_730 (hm : 730 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 730 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_731 (hm : 731 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 731 ^ 3 = 2 * q + r :=
  ⟨5, 390617881, (by norm_num), (lucas_prime 390617881 7 [2, 2, 2, 3, 5, 37, 87977] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_732 (hm : 732 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 732 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_733 (hm : 733 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 733 ^ 3 = 2 * q + r :=
  ⟨79, 393832679, (by norm_num), (lucas_prime 393832679 7 [2, 269, 773, 947] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_734 (hm : 734 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 734 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_735 (hm : 735 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 735 ^ 3 = 2 * q + r :=
  ⟨2, 397065371, (by norm_num), (lucas_prime 397065371 2 [2, 5, 13, 71, 43019] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_736 (hm : 736 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 736 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_737 (hm : 737 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 737 ^ 3 = 2 * q + r :=
  ⟨2, 400315549, (by norm_num), (lucas_prime 400315549 6 [2, 2, 3, 457, 72997] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_738 (hm : 738 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 738 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_739 (hm : 739 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 739 ^ 3 = 2 * q + r :=
  ⟨31, 403583357, (by norm_num), (lucas_prime 403583357 2 [2, 2, 11, 9172349] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_740 (hm : 740 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 740 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_741 (hm : 741 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 741 ^ 3 = 2 * q + r :=
  ⟨11, 406868999, (by norm_num), (lucas_prime 406868999 11 [2, 107, 911, 2087] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_742 (hm : 742 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 742 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_743 (hm : 743 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 743 ^ 3 = 2 * q + r :=
  ⟨3, 410172401, (by norm_num), (lucas_prime 410172401 15 [2, 2, 2, 2, 5, 5, 11, 73, 1277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_744 (hm : 744 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 744 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_745 (hm : 745 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 745 ^ 3 = 2 * q + r :=
  ⟨37, 413493551, (by norm_num), (lucas_prime 413493551 7 [2, 5, 5, 17, 83, 5861] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_746 (hm : 746 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 746 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_747 (hm : 747 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 747 ^ 3 = 2 * q + r :=
  ⟨37, 416832649, (by norm_num), (lucas_prime 416832649 11 [2, 2, 2, 3, 17368027] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_748 (hm : 748 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 748 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_749 (hm : 749 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 749 ^ 3 = 2 * q + r :=
  ⟨3, 420189743, (by norm_num), (lucas_prime 420189743 5 [2, 7, 30013553] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_750 (hm : 750 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 750 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_751 (hm : 751 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 751 ^ 3 = 2 * q + r :=
  ⟨79, 423564593, (by norm_num), (lucas_prime 423564593 5 [2, 2, 2, 2, 11, 2406617] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_752 (hm : 752 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 752 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_753 (hm : 753 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 753 ^ 3 = 2 * q + r :=
  ⟨59, 426957659, (by norm_num), (lucas_prime 426957659 2 [2, 213478829] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_754 (hm : 754 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 754 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_755 (hm : 755 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 755 ^ 3 = 2 * q + r :=
  ⟨29, 430368817, (by norm_num), (lucas_prime 430368817 5 [2, 2, 2, 2, 3, 29, 309173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_756 (hm : 756 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 756 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_757 (hm : 757 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 757 ^ 3 = 2 * q + r :=
  ⟨13, 433798067, (by norm_num), (lucas_prime 433798067 2 [2, 13, 29, 31, 67, 277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_758 (hm : 758 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 758 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_759 (hm : 759 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 759 ^ 3 = 2 * q + r :=
  ⟨5, 437245469, (by norm_num), (lucas_prime 437245469 2 [2, 2, 11, 2707, 3671] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_760 (hm : 760 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 760 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_761 (hm : 761 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 761 ^ 3 = 2 * q + r :=
  ⟨71, 440710939, (by norm_num), (lucas_prime 440710939 2 [2, 3, 3, 1237, 19793] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_762 (hm : 762 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 762 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_763 (hm : 763 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 763 ^ 3 = 2 * q + r :=
  ⟨19, 444194909, (by norm_num), (lucas_prime 444194909 2 [2, 2, 31, 53, 67589] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_764 (hm : 764 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 764 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_765 (hm : 765 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 765 ^ 3 = 2 * q + r :=
  ⟨7, 447697111, (by norm_num), (lucas_prime 447697111 3 [2, 3, 5, 7, 1193, 1787] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_766 (hm : 766 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 766 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_767 (hm : 767 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 767 ^ 3 = 2 * q + r :=
  ⟨107, 451217449, (by norm_num), (lucas_prime 451217449 29 [2, 2, 2, 3, 3, 11, 131, 4349] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_768 (hm : 768 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 768 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_769 (hm : 769 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 769 ^ 3 = 2 * q + r :=
  ⟨19, 454756571, (by norm_num), (lucas_prime 454756571 2 [2, 5, 139, 327163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_770 (hm : 770 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 770 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_771 (hm : 771 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 771 ^ 3 = 2 * q + r :=
  ⟨37, 458313937, (by norm_num), (lucas_prime 458313937 10 [2, 2, 2, 2, 3, 2357, 4051] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_772 (hm : 772 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 772 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_773 (hm : 773 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 773 ^ 3 = 2 * q + r :=
  ⟨2, 461889913, (by norm_num), (lucas_prime 461889913 15 [2, 2, 2, 3, 11, 11, 53, 3001] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_774 (hm : 774 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 774 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_775 (hm : 775 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 775 ^ 3 = 2 * q + r :=
  ⟨43, 465484289, (by norm_num), (lucas_prime 465484289 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 43, 21143] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_776 (hm : 776 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 776 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_777 (hm : 777 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 777 ^ 3 = 2 * q + r :=
  ⟨5, 469097423, (by norm_num), (lucas_prime 469097423 5 [2, 17, 19, 726157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_778 (hm : 778 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 778 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_779 (hm : 779 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 779 ^ 3 = 2 * q + r :=
  ⟨83, 472728973, (by norm_num), (lucas_prime 472728973 2 [2, 2, 3, 39394081] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_780 (hm : 780 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 780 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_781 (hm : 781 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 781 ^ 3 = 2 * q + r :=
  ⟨31, 476379479, (by norm_num), (lucas_prime 476379479 7 [2, 409, 582371] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_782 (hm : 782 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 782 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_783 (hm : 783 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 783 ^ 3 = 2 * q + r :=
  ⟨2, 480048683, (by norm_num), (lucas_prime 480048683 2 [2, 240024341] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_784 (hm : 784 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 784 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_785 (hm : 785 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 785 ^ 3 = 2 * q + r :=
  ⟨3, 483736619, (by norm_num), (lucas_prime 483736619 2 [2, 19, 53, 181, 1327] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_786 (hm : 786 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 786 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_787 (hm : 787 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 787 ^ 3 = 2 * q + r :=
  ⟨7, 487443389, (by norm_num), (lucas_prime 487443389 2 [2, 2, 89, 1369223] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_788 (hm : 788 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 788 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_789 (hm : 789 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 789 ^ 3 = 2 * q + r :=
  ⟨71, 491168927, (by norm_num), (lucas_prime 491168927 5 [2, 245584463] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_790 (hm : 790 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 790 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_791 (hm : 791 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 791 ^ 3 = 2 * q + r :=
  ⟨17, 494913637, (by norm_num), (lucas_prime 494913637 5 [2, 2, 3, 3, 7, 31, 63353] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_792 (hm : 792 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 792 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_793 (hm : 793 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 793 ^ 3 = 2 * q + r :=
  ⟨37, 498677183, (by norm_num), (lucas_prime 498677183 5 [2, 7187, 34693] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_794 (hm : 794 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 794 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_795 (hm : 795 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 795 ^ 3 = 2 * q + r :=
  ⟨7, 502459861, (by norm_num), (lucas_prime 502459861 2 [2, 2, 3, 5, 7, 907, 1319] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_796 (hm : 796 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 796 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_797 (hm : 797 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 797 ^ 3 = 2 * q + r :=
  ⟨11, 506261551, (by norm_num), (lucas_prime 506261551 11 [2, 3, 5, 5, 3375077] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_798 (hm : 798 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 798 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_799 (hm : 799 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 799 ^ 3 = 2 * q + r :=
  ⟨79, 510082241, (by norm_num), (lucas_prime 510082241 3 [2, 2, 2, 2, 2, 2, 5, 503, 3169] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_800 (hm : 800 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 800 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_801 (hm : 801 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 801 ^ 3 = 2 * q + r :=
  ⟨11, 513922379, (by norm_num), (lucas_prime 513922379 2 [2, 37, 241, 28817] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_802 (hm : 802 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 802 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_803 (hm : 803 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 803 ^ 3 = 2 * q + r :=
  ⟨29, 517781569, (by norm_num), (lucas_prime 517781569 17 [2, 2, 2, 2, 2, 2, 3, 2696779] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_804 (hm : 804 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 804 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_805 (hm : 805 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 805 ^ 3 = 2 * q + r :=
  ⟨3, 521660119, (by norm_num), (lucas_prime 521660119 3 [2, 3, 7, 12420479] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_806 (hm : 806 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 806 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_807 (hm : 807 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 807 ^ 3 = 2 * q + r :=
  ⟨2, 525557939, (by norm_num), (lucas_prime 525557939 2 [2, 262778969] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_808 (hm : 808 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 808 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_809 (hm : 809 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 809 ^ 3 = 2 * q + r :=
  ⟨23, 529475083, (by norm_num), (lucas_prime 529475083 5 [2, 3, 43, 97, 21157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_810 (hm : 810 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 810 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_811 (hm : 811 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 811 ^ 3 = 2 * q + r :=
  ⟨19, 533411693, (by norm_num), (lucas_prime 533411693 2 [2, 2, 11, 107, 137, 827] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_812 (hm : 812 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 812 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_813 (hm : 813 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 813 ^ 3 = 2 * q + r :=
  ⟨19, 537367759, (by norm_num), (lucas_prime 537367759 3 [2, 3, 283, 316471] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_814 (hm : 814 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 814 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_815 (hm : 815 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 815 ^ 3 = 2 * q + r :=
  ⟨2, 541343371, (by norm_num), (lucas_prime 541343371 7 [2, 3, 5, 18044779] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_816 (hm : 816 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 816 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_817 (hm : 817 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 817 ^ 3 = 2 * q + r :=
  ⟨37, 545338439, (by norm_num), (lucas_prime 545338439 7 [2, 272669219] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_818 (hm : 818 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 818 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_819 (hm : 819 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 819 ^ 3 = 2 * q + r :=
  ⟨11, 549353237, (by norm_num), (lucas_prime 549353237 2 [2, 2, 3533, 38873] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_820 (hm : 820 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 820 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_821 (hm : 821 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 821 ^ 3 = 2 * q + r :=
  ⟨59, 553387543, (by norm_num), (lucas_prime 553387543 3 [2, 3, 8627, 10691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_822 (hm : 822 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 822 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_823 (hm : 823 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 823 ^ 3 = 2 * q + r :=
  ⟨43, 557441681, (by norm_num), (lucas_prime 557441681 6 [2, 2, 2, 2, 5, 43, 131, 1237] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_824 (hm : 824 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 824 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_825 (hm : 825 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 825 ^ 3 = 2 * q + r :=
  ⟨2, 561515621, (by norm_num), (lucas_prime 561515621 2 [2, 2, 5, 28075781] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_826 (hm : 826 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 826 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_827 (hm : 827 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 827 ^ 3 = 2 * q + r :=
  ⟨2, 565609279, (by norm_num), (lucas_prime 565609279 3 [2, 3, 13, 17, 426553] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_828 (hm : 828 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 828 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_829 (hm : 829 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 829 ^ 3 = 2 * q + r :=
  ⟨13, 569722763, (by norm_num), (lucas_prime 569722763 2 [2, 7, 59, 127, 5431] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_830 (hm : 830 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 830 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_831 (hm : 831 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 831 ^ 3 = 2 * q + r :=
  ⟨37, 573856117, (by norm_num), (lucas_prime 573856117 2 [2, 2, 3, 47821343] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_832 (hm : 832 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 832 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_833 (hm : 833 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 833 ^ 3 = 2 * q + r :=
  ⟨149, 578009239, (by norm_num), (lucas_prime 578009239 3 [2, 3, 113, 852521] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_834 (hm : 834 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 834 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_835 (hm : 835 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 835 ^ 3 = 2 * q + r :=
  ⟨103, 582182669, (by norm_num), (lucas_prime 582182669 2 [2, 2, 10739, 13553] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_836 (hm : 836 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 836 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_837 (hm : 837 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 837 ^ 3 = 2 * q + r :=
  ⟨2, 586376249, (by norm_num), (lucas_prime 586376249 3 [2, 2, 2, 7477, 9803] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_838 (hm : 838 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 838 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_839 (hm : 839 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 839 ^ 3 = 2 * q + r :=
  ⟨5, 590589709, (by norm_num), (lucas_prime 590589709 6 [2, 2, 3, 37, 1330157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_840 (hm : 840 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 840 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_841 (hm : 841 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 841 ^ 3 = 2 * q + r :=
  ⟨19, 594823283, (by norm_num), (lucas_prime 594823283 2 [2, 1511, 196831] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_842 (hm : 842 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 842 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_843 (hm : 843 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 843 ^ 3 = 2 * q + r :=
  ⟨5, 599077097, (by norm_num), (lucas_prime 599077097 3 [2, 2, 2, 61, 167, 7351] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_844 (hm : 844 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 844 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_845 (hm : 845 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 845 ^ 3 = 2 * q + r :=
  ⟨41, 603351043, (by norm_num), (lucas_prime 603351043 3 [2, 3, 7, 19, 23, 71, 463] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_846 (hm : 846 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 846 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_847 (hm : 847 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 847 ^ 3 = 2 * q + r :=
  ⟨211, 607645001, (by norm_num), (lucas_prime 607645001 3 [2, 2, 2, 5, 5, 5, 5, 53, 2293] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_848 (hm : 848 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 848 ^ 3 = 2 * q + r :=
  absurd hm (by decide)
set_option maxRecDepth 100000 in
private theorem exists_849 (hm : 849 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 849 ^ 3 = 2 * q + r :=
  ⟨13, 611960023, (by norm_num), (lucas_prime 611960023 5 [2, 3, 3, 3, 3, 3, 47, 73, 367] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
set_option maxRecDepth 100000 in
private theorem exists_850 (hm : 850 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 850 ^ 3 = 2 * q + r :=
  absurd hm (by decide)

private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_701 h0
  · exact exists_702 h0
  · exact exists_703 h0
  · exact exists_704 h0
  · exact exists_705 h0
  · exact exists_706 h0
  · exact exists_707 h0
  · exact exists_708 h0
  · exact exists_709 h0
  · exact exists_710 h0
  · exact exists_711 h0
  · exact exists_712 h0
  · exact exists_713 h0
  · exact exists_714 h0
  · exact exists_715 h0
  · exact exists_716 h0
  · exact exists_717 h0
  · exact exists_718 h0
  · exact exists_719 h0
  · exact exists_720 h0
  · exact exists_721 h0
  · exact exists_722 h0
  · exact exists_723 h0
  · exact exists_724 h0
  · exact exists_725 h0
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_726 h0
  · exact exists_727 h0
  · exact exists_728 h0
  · exact exists_729 h0
  · exact exists_730 h0
  · exact exists_731 h0
  · exact exists_732 h0
  · exact exists_733 h0
  · exact exists_734 h0
  · exact exists_735 h0
  · exact exists_736 h0
  · exact exists_737 h0
  · exact exists_738 h0
  · exact exists_739 h0
  · exact exists_740 h0
  · exact exists_741 h0
  · exact exists_742 h0
  · exact exists_743 h0
  · exact exists_744 h0
  · exact exists_745 h0
  · exact exists_746 h0
  · exact exists_747 h0
  · exact exists_748 h0
  · exact exists_749 h0
  · exact exists_750 h0
private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_751 h0
  · exact exists_752 h0
  · exact exists_753 h0
  · exact exists_754 h0
  · exact exists_755 h0
  · exact exists_756 h0
  · exact exists_757 h0
  · exact exists_758 h0
  · exact exists_759 h0
  · exact exists_760 h0
  · exact exists_761 h0
  · exact exists_762 h0
  · exact exists_763 h0
  · exact exists_764 h0
  · exact exists_765 h0
  · exact exists_766 h0
  · exact exists_767 h0
  · exact exists_768 h0
  · exact exists_769 h0
  · exact exists_770 h0
  · exact exists_771 h0
  · exact exists_772 h0
  · exact exists_773 h0
  · exact exists_774 h0
  · exact exists_775 h0
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_776 h0
  · exact exists_777 h0
  · exact exists_778 h0
  · exact exists_779 h0
  · exact exists_780 h0
  · exact exists_781 h0
  · exact exists_782 h0
  · exact exists_783 h0
  · exact exists_784 h0
  · exact exists_785 h0
  · exact exists_786 h0
  · exact exists_787 h0
  · exact exists_788 h0
  · exact exists_789 h0
  · exact exists_790 h0
  · exact exists_791 h0
  · exact exists_792 h0
  · exact exists_793 h0
  · exact exists_794 h0
  · exact exists_795 h0
  · exact exists_796 h0
  · exact exists_797 h0
  · exact exists_798 h0
  · exact exists_799 h0
  · exact exists_800 h0
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_801 h0
  · exact exists_802 h0
  · exact exists_803 h0
  · exact exists_804 h0
  · exact exists_805 h0
  · exact exists_806 h0
  · exact exists_807 h0
  · exact exists_808 h0
  · exact exists_809 h0
  · exact exists_810 h0
  · exact exists_811 h0
  · exact exists_812 h0
  · exact exists_813 h0
  · exact exists_814 h0
  · exact exists_815 h0
  · exact exists_816 h0
  · exact exists_817 h0
  · exact exists_818 h0
  · exact exists_819 h0
  · exact exists_820 h0
  · exact exists_821 h0
  · exact exists_822 h0
  · exact exists_823 h0
  · exact exists_824 h0
  · exact exists_825 h0
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_826 h0
  · exact exists_827 h0
  · exact exists_828 h0
  · exact exists_829 h0
  · exact exists_830 h0
  · exact exists_831 h0
  · exact exists_832 h0
  · exact exists_833 h0
  · exact exists_834 h0
  · exact exists_835 h0
  · exact exists_836 h0
  · exact exists_837 h0
  · exact exists_838 h0
  · exact exists_839 h0
  · exact exists_840 h0
  · exact exists_841 h0
  · exact exists_842 h0
  · exact exists_843 h0
  · exact exists_844 h0
  · exact exists_845 h0
  · exact exists_846 h0
  · exact exists_847 h0
  · exact exists_848 h0
  · exact exists_849 h0
  · exact exists_850 h0

private theorem of_range (n : ℕ) (hlo : 701 ≤ n) (hN : n ≤ 850) (h0 : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n hlo (Nat.lt_succ_iff.mp h726) h0
  rcases Nat.lt_or_ge n 751 with h751 | h751
  · exact block_726_750 n h726 (Nat.lt_succ_iff.mp h751) h0
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n h751 (Nat.lt_succ_iff.mp h776) h0
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801) h0
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826) h0
  exact block_826_850 n h826 hN h0

def H1 : Prop := ∀ n : ℕ, 700 < n → n ≤ 850 → n % 2 = 1 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r

def H2 : Prop := ∀ n : ℕ, 850 < n → n % 2 = 1 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 701 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a397155_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 850
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a397155_R1_H2_R1_H1_R1_H2_R1_H2_R1
