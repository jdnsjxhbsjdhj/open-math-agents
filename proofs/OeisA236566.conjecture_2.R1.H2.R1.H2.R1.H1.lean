import OMAReductions.R_OeisA236566_conjecture_2_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Nth

-- Credit: @wholien. Trial division and disjoint prime counts adapted from the merged H1:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c2dde7876f1ea3b672dd46be63c83f6bcb3d5f46/proofs/OeisA236566.conjecture_2.R1.H1.lean
namespace TwinRange
/-- Trial division of `n` by the odd numbers `129 - 2 * j` for `j < k`, smallest divisor first. -/
def loop (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if n < (129 - 2 * k) * (129 - 2 * k) then true
    else if n % (129 - 2 * k) = 0 then false
    else loop n k

/-- A primality test that is correct below 131 squared. -/
def isP (n : ℕ) : Bool :=
  decide (2 ≤ n) && (decide (n = 2) || decide (n % 2 = 1)) && loop n 64

lemma loop_iff (n : ℕ) : ∀ k : ℕ, loop n k = true ↔
    ∀ j < k, (129 - 2 * j) * (129 - 2 * j) ≤ n → ¬ (129 - 2 * j) ∣ n := by
  intro k
  induction k with
  | zero => simp [loop]
  | succ k ih =>
    rw [loop]
    by_cases h1 : n < (129 - 2 * k) * (129 - 2 * k)
    · rw [if_pos h1]
      refine ⟨fun _ j hj hle => ?_, fun _ => rfl⟩
      have h2 : 129 - 2 * k ≤ 129 - 2 * j := by omega
      have h3 := Nat.mul_le_mul h2 h2
      omega
    · rw [if_neg h1]
      by_cases h2 : n % (129 - 2 * k) = 0
      · rw [if_pos h2]
        refine ⟨fun h => absurd h (by simp), fun h => ?_⟩
        exact absurd (Nat.dvd_of_mod_eq_zero h2) (h k (Nat.lt_succ_self k) (by omega))
      · rw [if_neg h2, ih]
        constructor
        · intro h j hj hle
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact h j hlt hle
          · exact fun hd => h2 (Nat.mod_eq_zero_of_dvd hd)
        · intro h j hj hle
          exact h j (Nat.lt_succ_of_lt hj) hle

lemma isP_iff (n : ℕ) (hn : n < 17161) : isP n = true ↔ n.Prime := by
  unfold isP
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, loop_iff]
  constructor
  · rintro ⟨⟨h2, hpar⟩, hloop⟩
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h2, fun m hm2 hms hdvd => ?_⟩
    have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
    rcases hpar with rfl | hodd
    · have : 2 * 2 ≤ m * m := Nat.mul_le_mul hm2 hm2
      omega
    · have hmodd : m % 2 = 1 := by
        by_contra hcon
        have h2m : 2 ∣ m := by omega
        have h2n : 2 ∣ n := h2m.trans hdvd
        omega
      have hm131 : m < 131 := by
        by_contra hcon
        have : 131 * 131 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hj : (129 - m) / 2 < 64 := by omega
      have hd : 129 - 2 * ((129 - m) / 2) = m := by omega
      have h3 := hloop ((129 - m) / 2) hj
      rw [hd] at h3
      exact h3 hmm hdvd
  · intro hp
    refine ⟨⟨hp.two_le, ?_⟩, fun j hj hle hdvd => ?_⟩
    · rcases hp.eq_two_or_odd with h | h
      · exact Or.inl h
      · exact Or.inr h
    · rcases (Nat.dvd_prime hp).mp hdvd with h | h
      · omega
      · rw [h] at hle
        have h2 := hp.two_le
        nlinarith

lemma pr (n : ℕ) (hn : n < 17161 := by decide) (h : isP n = true := by decide +kernel) : n.Prime :=
  (isP_iff n hn).mp h

/-- Number of primes in `[lo, lo + len)`, for the kernel. -/
def cntP (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => cntP lo len + (if isP (lo + len) then 1 else 0)

lemma cntP_add (lo a : ℕ) : ∀ b : ℕ, cntP lo (a + b) = cntP lo a + cntP (lo + a) b
  | 0 => by simp [cntP]
  | b + 1 => by
    rw [← Nat.add_assoc, cntP, cntP, cntP_add lo a b, Nat.add_assoc lo a b, Nat.add_assoc]

lemma count_eq : ∀ n : ℕ, n ≤ 17161 → Nat.count Nat.Prime n = cntP 0 n
  | 0, _ => by simp [cntP]
  | n + 1, hn => by
    rw [Nat.count_succ, cntP, count_eq n (by omega), Nat.zero_add]
    congr 1
    exact if_congr (isP_iff n (by omega)).symm rfl rfl


lemma count_step {lo hi a : ℕ} (b : ℕ) (hprev : Nat.count Nat.Prime lo = a) (hle : lo ≤ hi := by decide)
    (hhi : hi ≤ 17161 := by decide) (hdelta : cntP lo (hi - lo) = b := by decide +kernel) :
    Nat.count Nat.Prime hi = a + b := by
  rw [count_eq hi hhi]
  have hsplit := cntP_add 0 lo (hi-lo)
  simp only [Nat.zero_add, Nat.add_sub_of_le hle] at hsplit
  rw [hsplit, ← count_eq lo (by omega), hprev, hdelta]

lemma count_base : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _
def support : List ℕ := [31, 41, 43, 47, 67, 79, 107, 199, 223, 251, 263, 311, 313, 461, 467, 499, 577, 599, 641, 727, 743, 797, 911, 919, 1163, 1303, 1429, 1831]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem valid (x : ℕ) (hx : x ∈ support) : x.Prime ∧ (Nat.nth Nat.Prime (x+1)+2).Prime := by
  have c31 : Nat.count Nat.Prime 137 = 32 := count_step 32 count_base
  have c41 : Nat.count Nat.Prime 191 = 42 := count_step 10 c31
  have c43 : Nat.count Nat.Prime 197 = 44 := count_step 2 c41
  have c47 : Nat.count Nat.Prime 227 = 48 := count_step 4 c43
  have c67 : Nat.count Nat.Prime 347 = 68 := count_step 20 c47
  have c79 : Nat.count Nat.Prime 419 = 80 := count_step 12 c67
  have c107 : Nat.count Nat.Prime 599 = 108 := count_step 28 c79
  have c199 : Nat.count Nat.Prime 1229 = 200 := count_step 92 c107
  have c223 : Nat.count Nat.Prime 1427 = 224 := count_step 24 c199
  have c251 : Nat.count Nat.Prime 1607 = 252 := count_step 28 c223
  have c263 : Nat.count Nat.Prime 1697 = 264 := count_step 12 c251
  have c311 : Nat.count Nat.Prime 2081 = 312 := count_step 48 c263
  have c313 : Nat.count Nat.Prime 2087 = 314 := count_step 2 c311
  have c461 : Nat.count Nat.Prime 3299 = 462 := count_step 148 c313
  have c467 : Nat.count Nat.Prime 3329 = 468 := count_step 6 c461
  have c499 : Nat.count Nat.Prime 3581 = 500 := count_step 32 c467
  have c577 : Nat.count Nat.Prime 4229 = 578 := count_step 78 c499
  have c599 : Nat.count Nat.Prime 4421 = 600 := count_step 22 c577
  have c641 : Nat.count Nat.Prime 4787 = 642 := count_step 42 c599
  have c727 : Nat.count Nat.Prime 5519 = 728 := count_step 86 c641
  have c743 : Nat.count Nat.Prime 5657 = 744 := count_step 16 c727
  have c797 : Nat.count Nat.Prime 6131 = 798 := count_step 54 c743
  have c911 : Nat.count Nat.Prime 7127 = 912 := count_step 114 c797
  have c919 : Nat.count Nat.Prime 7211 = 920 := count_step 8 c911
  have c1163 : Nat.count Nat.Prime 9419 = 1164 := count_step 244 c919
  have c1303 : Nat.count Nat.Prime 10709 = 1304 := count_step 140 c1163
  have c1429 : Nat.count Nat.Prime 11939 = 1430 := count_step 126 c1303
  have c1831 : Nat.count Nat.Prime 15731 = 1832 := count_step 402 c1429
  simp only [support, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 31+1 = Nat.count Nat.Prime 137 from c31.symm, Nat.nth_count (pr 137)]
    exact ⟨pr 31, pr 139⟩
  · rw [show 41+1 = Nat.count Nat.Prime 191 from c41.symm, Nat.nth_count (pr 191)]
    exact ⟨pr 41, pr 193⟩
  · rw [show 43+1 = Nat.count Nat.Prime 197 from c43.symm, Nat.nth_count (pr 197)]
    exact ⟨pr 43, pr 199⟩
  · rw [show 47+1 = Nat.count Nat.Prime 227 from c47.symm, Nat.nth_count (pr 227)]
    exact ⟨pr 47, pr 229⟩
  · rw [show 67+1 = Nat.count Nat.Prime 347 from c67.symm, Nat.nth_count (pr 347)]
    exact ⟨pr 67, pr 349⟩
  · rw [show 79+1 = Nat.count Nat.Prime 419 from c79.symm, Nat.nth_count (pr 419)]
    exact ⟨pr 79, pr 421⟩
  · rw [show 107+1 = Nat.count Nat.Prime 599 from c107.symm, Nat.nth_count (pr 599)]
    exact ⟨pr 107, pr 601⟩
  · rw [show 199+1 = Nat.count Nat.Prime 1229 from c199.symm, Nat.nth_count (pr 1229)]
    exact ⟨pr 199, pr 1231⟩
  · rw [show 223+1 = Nat.count Nat.Prime 1427 from c223.symm, Nat.nth_count (pr 1427)]
    exact ⟨pr 223, pr 1429⟩
  · rw [show 251+1 = Nat.count Nat.Prime 1607 from c251.symm, Nat.nth_count (pr 1607)]
    exact ⟨pr 251, pr 1609⟩
  · rw [show 263+1 = Nat.count Nat.Prime 1697 from c263.symm, Nat.nth_count (pr 1697)]
    exact ⟨pr 263, pr 1699⟩
  · rw [show 311+1 = Nat.count Nat.Prime 2081 from c311.symm, Nat.nth_count (pr 2081)]
    exact ⟨pr 311, pr 2083⟩
  · rw [show 313+1 = Nat.count Nat.Prime 2087 from c313.symm, Nat.nth_count (pr 2087)]
    exact ⟨pr 313, pr 2089⟩
  · rw [show 461+1 = Nat.count Nat.Prime 3299 from c461.symm, Nat.nth_count (pr 3299)]
    exact ⟨pr 461, pr 3301⟩
  · rw [show 467+1 = Nat.count Nat.Prime 3329 from c467.symm, Nat.nth_count (pr 3329)]
    exact ⟨pr 467, pr 3331⟩
  · rw [show 499+1 = Nat.count Nat.Prime 3581 from c499.symm, Nat.nth_count (pr 3581)]
    exact ⟨pr 499, pr 3583⟩
  · rw [show 577+1 = Nat.count Nat.Prime 4229 from c577.symm, Nat.nth_count (pr 4229)]
    exact ⟨pr 577, pr 4231⟩
  · rw [show 599+1 = Nat.count Nat.Prime 4421 from c599.symm, Nat.nth_count (pr 4421)]
    exact ⟨pr 599, pr 4423⟩
  · rw [show 641+1 = Nat.count Nat.Prime 4787 from c641.symm, Nat.nth_count (pr 4787)]
    exact ⟨pr 641, pr 4789⟩
  · rw [show 727+1 = Nat.count Nat.Prime 5519 from c727.symm, Nat.nth_count (pr 5519)]
    exact ⟨pr 727, pr 5521⟩
  · rw [show 743+1 = Nat.count Nat.Prime 5657 from c743.symm, Nat.nth_count (pr 5657)]
    exact ⟨pr 743, pr 5659⟩
  · rw [show 797+1 = Nat.count Nat.Prime 6131 from c797.symm, Nat.nth_count (pr 6131)]
    exact ⟨pr 797, pr 6133⟩
  · rw [show 911+1 = Nat.count Nat.Prime 7127 from c911.symm, Nat.nth_count (pr 7127)]
    exact ⟨pr 911, pr 7129⟩
  · rw [show 919+1 = Nat.count Nat.Prime 7211 from c919.symm, Nat.nth_count (pr 7211)]
    exact ⟨pr 919, pr 7213⟩
  · rw [show 1163+1 = Nat.count Nat.Prime 9419 from c1163.symm, Nat.nth_count (pr 9419)]
    exact ⟨pr 1163, pr 9421⟩
  · rw [show 1303+1 = Nat.count Nat.Prime 10709 from c1303.symm, Nat.nth_count (pr 10709)]
    exact ⟨pr 1303, pr 10711⟩
  · rw [show 1429+1 = Nat.count Nat.Prime 11939 from c1429.symm, Nat.nth_count (pr 11939)]
    exact ⟨pr 1429, pr 11941⟩
  · rw [show 1831+1 = Nat.count Nat.Prime 15731 from c1831.symm, Nat.nth_count (pr 15731)]
    exact ⟨pr 1831, pr 15733⟩

def choice (i : ℕ) := (0x02f0c704f02f01f01f02902b01f02902f0df02f04f02b13701f04302901f04f10702b2d702902f01f06b01f02b02902902b06b01f0c710702f02b02f01f01f10702901f0290c704f02f02b01f02902b01f02901f02b25702904302f01f02b02f01f0c702902b01f02902f0c706b02b01f02901f04f06b01f2d70fb02f02b02f01f01f02f02904302902b0c702902f01f10702b01f02901f1391d301f51702f04f04f0fb01f01f02904302b02f0290c710702b02b02901f04302f04301f13702b04f02901f01f02f02b51702902b0df02901f04325702b02b02901f02b02f01f0df02902b04f02901f01f0fb02b01f02901f04f06b01f02b13702904313701f1f30fb2e704306b06b01f06b02f72702f0c702b06b02904302902f02b13702902b06b02901f06b01f02b02f02901f1cd02b01f02902f04f25702f01f1d302902b10701f0430fb02f02b06b02901f02f02901f06b02902b02902901f10704301f02f02f01f02f01f01f02902902b0290290430fb02b02b02901f01f02f01f01f02f02b0df02901f01f02902b01f02902f04f10701f02b13701f02b06b01f04f1070c704302f04f01f02f02b01f02902b02b0290291f302902f04302f01f02b25701f01f02901f02b06b0290430fb02f01f13701f02b02f02901f02f02b02b02902904302904f01f13702f0c706b01f01f06b01f04302f02f04f10702b02b02902901f06b02f02b13702902b06b01f01f13702f02b02f02901f10702901f0291070df02f02b01f02902b01f02901f02b06b0290df02f01f02b02f01f1f302902b01f02902f0c702f04301f02f01f04f02901f2d702904f0c702f04301f02f01f04302901f04f0290430c70fb02b04302901f04f10701f04302f04f04f06b01f0c702904302b02f0290c702f02b04302901f02b02902901f38f0c702b1cd01f04f02f01f01f02f02b02b02902901f02902b02b0290290c706b01f01f25701f04302f01f01f2e702b02b02902902b1070290df0fb0c702b02f01f01f0fb02b01f02904302b02f02901f02902b04f02901f04313704301f06b01f04f02f01f04302f02b04f02902b04302906b0430fb02f0df02f01f02b06b01f02b02902904313704302b02f02901f06b01f01f02902902b02f02901f13702b02b02901f01f02f04301f06b02904302901f01f0fb02f04302f04301f1d301f1390290c704f02f04304f1cd02b01f02901f02b06b02902b02f02902b02f01f04f02902b01f02904301f02f02b01f02901f04302901f1f302902f02b02f01f02b06b01f13902901f02b0fb02901f02902f01f06b01f02b10702901f02f01f0df02f02b01f02902b01f02902f0df02f02b02b02901f04302901f04f28104302b02f01f01f10701f02b02902904302f04301f0fb02b0df02901f01f02f0292411d302b04302901f0c713702f01f02f02f02b10701f02b0290290c702f02b24102902b01f02901f01f48b0290df06b01f02b10701f04310704301f1370fb0c706b04301f02f0c704302f02b59502902b04f02902f0df02f04f02b06b01f04f02901f0430fb02b02b02902901f06b01f0430290c70430fb01f01f10704301f02f01f0c706b02b02b0290290c70fb02b24102902f02b0fb01f01f02f0291391d301f0c702906b01f0fb04301f02f04313925701f2d70290c704302f02b04f02902b04f02901f04f02f02f02b02f01f02b02901f04302902f04302f06b01f02f01f01f02901f0c702904324113702f01f1cd01f02b02f01f02b13702902b0290292d713702b01f02902901f31d01f01f0292e70df02f01f01f10702b04f02901f04f06b02b0df02904f02b02f01f04302902b04302901f04f25704301f06b01f04306b01f0430fb02f04310702f01f06b02902b0fb02902b02f0290c70fb02b01f02902f01f06b02901f02902902b06b01f3971370c701f02f01f01f02f02b01f02902b0df02902f01f10704302b0fb01f0df10701f13902f04f04f02f02b01f02902b02b0290290c702f04304306b01f04f02901f01f25704304f0fb04304f02f01f0430fb02b0c702902f0430fb02b02b0290290df02f01f02b02f02904302901f01f02904302b06b >>> (12*i)) % 4096

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem table : ∀ i < 1000, let x := choice i
    x ∈ support ∧ 13 ≤ x ∧ x+3 ≤ 4001+i ∧ isP (2*(4001+i)+1-2*x) = true := by
  decide +kernel

end TwinRange

open TwinRange OMA.IndexedTwinTail

theorem OMA.solution : OMA.R_OeisA236566_conjecture_2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _ _
  obtain ⟨i, hi', rfl⟩ : ∃ i < 1000, n = 4001+i := ⟨n-4001, by omega, by omega⟩
  obtain ⟨hs, hx, hr, hq⟩ := table i hi'
  obtain ⟨hp, ht⟩ := valid _ hs
  exact ⟨choice i, hx, hr, hp, ht, (sieve_iff _ _ hr).mp ((isP_iff _ (by omega)).mp hq)⟩
