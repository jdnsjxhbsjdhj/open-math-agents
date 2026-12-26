import OMAReductions.R_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1

def F : Nat := 106819920598242124210489770560509239340125068873129940913477771264793225492627085959522325232388445694101615488156274868632141498325375407648235238843125908741528348352441641097452338579646969857229474618545160297794381172076408781827824073181451191214890244002663994514300997042820617432906802783189323120503259605070230385272077403570423396834695443929454039241487293919994378077529194041013817895502702414133840745562289507591459979165996867744648335193809035101466117006080761727529449156735814216974336000000000000000000000000000000000000000000000000000000000000000000000

def isPr (x : Nat) : Bool := Nat.blt 284 x && Nat.blt x 81225 && Nat.beq (Nat.gcd x F) 1

def plist : List Nat := [293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069]

def okP (k p : Nat) : Bool :=
  isPr p && isPr ((2 * k + 1 + p) / 2) && Nat.beq (2 * ((2 * k + 1 + p) / 2)) (2 * k + 1 + p)

def okK (k : Nat) : Bool := plist.any (okP k)

def allOk (lo : Nat) : Nat → Bool := fun c => Nat.rec true (fun i acc => acc && okK (lo + i)) c

theorem F_eq : F = Nat.factorial 284 := by decide +kernel

theorem isPr_sound (x : Nat) (h : isPr x = true) : x.Prime := by
  simp only [isPr, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  by_contra hp
  have hx0 : 0 < x := by omega
  have hsq := Nat.minFac_sq_le_self hx0 hp
  have hm : (Nat.minFac x).Prime := Nat.minFac_prime (by omega)
  have hmpos : 0 < Nat.minFac x := hm.pos
  have hmle : Nat.minFac x ≤ 284 := by
    by_contra hc
    have hc' : 285 ≤ Nat.minFac x := by omega
    have : 285 ^ 2 ≤ Nat.minFac x ^ 2 := Nat.pow_le_pow_left hc' 2
    omega
  have hdF : Nat.minFac x ∣ F := by
    rw [F_eq]
    exact Nat.dvd_factorial hmpos hmle
  have hdx : Nat.minFac x ∣ x := Nat.minFac_dvd x
  have hg : Nat.minFac x ∣ Nat.gcd x F := Nat.dvd_gcd hdx hdF
  rw [h3] at hg
  exact hm.one_lt.ne' (Nat.dvd_one.mp hg)

theorem okK_sound (k : Nat) (h : okK k = true) :
    ∃ s p : ℕ, s.Prime ∧ p.Prime ∧ 2 * s = 2 * k + 1 + p := by
  unfold okK at h
  obtain ⟨p, -, hp⟩ := List.any_eq_true.mp h
  simp only [okP, Bool.and_eq_true, Nat.beq_eq] at hp
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
  exact ⟨(2 * k + 1 + p) / 2, p, isPr_sound _ hp2, isPr_sound _ hp1, hp3⟩

theorem allOk_sound (lo : Nat) : ∀ c : Nat, allOk lo c = true → ∀ i, i < c → okK (lo + i) = true := by
  intro c
  induction c with
  | zero => intro _ i hi; omega
  | succ c ih =>
    intro h i hi
    have h' : (allOk lo c && okK (lo + c)) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact ih h'.1 i hi
    · rw [hi]; exact h'.2

theorem shard0 : allOk 40001 1000 = true := by decide +kernel

theorem shard1 : allOk 41001 1000 = true := by decide +kernel

theorem shard2 : allOk 42001 1000 = true := by decide +kernel

theorem shard3 : allOk 43001 1000 = true := by decide +kernel

theorem shard4 : allOk 44001 1000 = true := by decide +kernel

theorem shard5 : allOk 45001 1000 = true := by decide +kernel

theorem shard6 : allOk 46001 1000 = true := by decide +kernel

theorem shard7 : allOk 47001 1000 = true := by decide +kernel

theorem shard8 : allOk 48001 1000 = true := by decide +kernel

theorem shard9 : allOk 49001 1000 = true := by decide +kernel

theorem shard10 : allOk 50001 1000 = true := by decide +kernel

theorem shard11 : allOk 51001 1000 = true := by decide +kernel

theorem shard12 : allOk 52001 1000 = true := by decide +kernel

theorem shard13 : allOk 53001 1000 = true := by decide +kernel

theorem shard14 : allOk 54001 1000 = true := by decide +kernel

theorem shard15 : allOk 55001 1000 = true := by decide +kernel

theorem shard16 : allOk 56001 1000 = true := by decide +kernel

theorem shard17 : allOk 57001 1000 = true := by decide +kernel

theorem shard18 : allOk 58001 1000 = true := by decide +kernel

theorem shard19 : allOk 59001 1000 = true := by decide +kernel

theorem shard20 : allOk 60001 1000 = true := by decide +kernel

theorem shard21 : allOk 61001 1000 = true := by decide +kernel

theorem shard22 : allOk 62001 1000 = true := by decide +kernel

theorem shard23 : allOk 63001 1000 = true := by decide +kernel

theorem shard24 : allOk 64001 1000 = true := by decide +kernel

theorem shard25 : allOk 65001 1000 = true := by decide +kernel

theorem shard26 : allOk 66001 1000 = true := by decide +kernel

theorem shard27 : allOk 67001 1000 = true := by decide +kernel

theorem shard28 : allOk 68001 1000 = true := by decide +kernel

theorem shard29 : allOk 69001 1000 = true := by decide +kernel

theorem shard30 : allOk 70001 1000 = true := by decide +kernel

theorem shard31 : allOk 71001 1000 = true := by decide +kernel

theorem shard32 : allOk 72001 1000 = true := by decide +kernel

theorem shard33 : allOk 73001 1000 = true := by decide +kernel

theorem shard34 : allOk 74001 1000 = true := by decide +kernel

theorem shard35 : allOk 75001 1000 = true := by decide +kernel

theorem shard36 : allOk 76001 1000 = true := by decide +kernel

theorem shard37 : allOk 77001 1000 = true := by decide +kernel

theorem shard38 : allOk 78001 1000 = true := by decide +kernel

theorem shard39 : allOk 79001 1000 = true := by decide +kernel

theorem range_ok (k : Nat) (h1 : 40001 ≤ k) (h2 : k ≤ 80000) : okK k = true := by
  by_cases hc0 : k < 41001
  · have := allOk_sound 40001 1000 shard0 (k - 40001) (by omega)
    rwa [show 40001 + (k - 40001) = k by omega] at this
  by_cases hc1 : k < 42001
  · have := allOk_sound 41001 1000 shard1 (k - 41001) (by omega)
    rwa [show 41001 + (k - 41001) = k by omega] at this
  by_cases hc2 : k < 43001
  · have := allOk_sound 42001 1000 shard2 (k - 42001) (by omega)
    rwa [show 42001 + (k - 42001) = k by omega] at this
  by_cases hc3 : k < 44001
  · have := allOk_sound 43001 1000 shard3 (k - 43001) (by omega)
    rwa [show 43001 + (k - 43001) = k by omega] at this
  by_cases hc4 : k < 45001
  · have := allOk_sound 44001 1000 shard4 (k - 44001) (by omega)
    rwa [show 44001 + (k - 44001) = k by omega] at this
  by_cases hc5 : k < 46001
  · have := allOk_sound 45001 1000 shard5 (k - 45001) (by omega)
    rwa [show 45001 + (k - 45001) = k by omega] at this
  by_cases hc6 : k < 47001
  · have := allOk_sound 46001 1000 shard6 (k - 46001) (by omega)
    rwa [show 46001 + (k - 46001) = k by omega] at this
  by_cases hc7 : k < 48001
  · have := allOk_sound 47001 1000 shard7 (k - 47001) (by omega)
    rwa [show 47001 + (k - 47001) = k by omega] at this
  by_cases hc8 : k < 49001
  · have := allOk_sound 48001 1000 shard8 (k - 48001) (by omega)
    rwa [show 48001 + (k - 48001) = k by omega] at this
  by_cases hc9 : k < 50001
  · have := allOk_sound 49001 1000 shard9 (k - 49001) (by omega)
    rwa [show 49001 + (k - 49001) = k by omega] at this
  by_cases hc10 : k < 51001
  · have := allOk_sound 50001 1000 shard10 (k - 50001) (by omega)
    rwa [show 50001 + (k - 50001) = k by omega] at this
  by_cases hc11 : k < 52001
  · have := allOk_sound 51001 1000 shard11 (k - 51001) (by omega)
    rwa [show 51001 + (k - 51001) = k by omega] at this
  by_cases hc12 : k < 53001
  · have := allOk_sound 52001 1000 shard12 (k - 52001) (by omega)
    rwa [show 52001 + (k - 52001) = k by omega] at this
  by_cases hc13 : k < 54001
  · have := allOk_sound 53001 1000 shard13 (k - 53001) (by omega)
    rwa [show 53001 + (k - 53001) = k by omega] at this
  by_cases hc14 : k < 55001
  · have := allOk_sound 54001 1000 shard14 (k - 54001) (by omega)
    rwa [show 54001 + (k - 54001) = k by omega] at this
  by_cases hc15 : k < 56001
  · have := allOk_sound 55001 1000 shard15 (k - 55001) (by omega)
    rwa [show 55001 + (k - 55001) = k by omega] at this
  by_cases hc16 : k < 57001
  · have := allOk_sound 56001 1000 shard16 (k - 56001) (by omega)
    rwa [show 56001 + (k - 56001) = k by omega] at this
  by_cases hc17 : k < 58001
  · have := allOk_sound 57001 1000 shard17 (k - 57001) (by omega)
    rwa [show 57001 + (k - 57001) = k by omega] at this
  by_cases hc18 : k < 59001
  · have := allOk_sound 58001 1000 shard18 (k - 58001) (by omega)
    rwa [show 58001 + (k - 58001) = k by omega] at this
  by_cases hc19 : k < 60001
  · have := allOk_sound 59001 1000 shard19 (k - 59001) (by omega)
    rwa [show 59001 + (k - 59001) = k by omega] at this
  by_cases hc20 : k < 61001
  · have := allOk_sound 60001 1000 shard20 (k - 60001) (by omega)
    rwa [show 60001 + (k - 60001) = k by omega] at this
  by_cases hc21 : k < 62001
  · have := allOk_sound 61001 1000 shard21 (k - 61001) (by omega)
    rwa [show 61001 + (k - 61001) = k by omega] at this
  by_cases hc22 : k < 63001
  · have := allOk_sound 62001 1000 shard22 (k - 62001) (by omega)
    rwa [show 62001 + (k - 62001) = k by omega] at this
  by_cases hc23 : k < 64001
  · have := allOk_sound 63001 1000 shard23 (k - 63001) (by omega)
    rwa [show 63001 + (k - 63001) = k by omega] at this
  by_cases hc24 : k < 65001
  · have := allOk_sound 64001 1000 shard24 (k - 64001) (by omega)
    rwa [show 64001 + (k - 64001) = k by omega] at this
  by_cases hc25 : k < 66001
  · have := allOk_sound 65001 1000 shard25 (k - 65001) (by omega)
    rwa [show 65001 + (k - 65001) = k by omega] at this
  by_cases hc26 : k < 67001
  · have := allOk_sound 66001 1000 shard26 (k - 66001) (by omega)
    rwa [show 66001 + (k - 66001) = k by omega] at this
  by_cases hc27 : k < 68001
  · have := allOk_sound 67001 1000 shard27 (k - 67001) (by omega)
    rwa [show 67001 + (k - 67001) = k by omega] at this
  by_cases hc28 : k < 69001
  · have := allOk_sound 68001 1000 shard28 (k - 68001) (by omega)
    rwa [show 68001 + (k - 68001) = k by omega] at this
  by_cases hc29 : k < 70001
  · have := allOk_sound 69001 1000 shard29 (k - 69001) (by omega)
    rwa [show 69001 + (k - 69001) = k by omega] at this
  by_cases hc30 : k < 71001
  · have := allOk_sound 70001 1000 shard30 (k - 70001) (by omega)
    rwa [show 70001 + (k - 70001) = k by omega] at this
  by_cases hc31 : k < 72001
  · have := allOk_sound 71001 1000 shard31 (k - 71001) (by omega)
    rwa [show 71001 + (k - 71001) = k by omega] at this
  by_cases hc32 : k < 73001
  · have := allOk_sound 72001 1000 shard32 (k - 72001) (by omega)
    rwa [show 72001 + (k - 72001) = k by omega] at this
  by_cases hc33 : k < 74001
  · have := allOk_sound 73001 1000 shard33 (k - 73001) (by omega)
    rwa [show 73001 + (k - 73001) = k by omega] at this
  by_cases hc34 : k < 75001
  · have := allOk_sound 74001 1000 shard34 (k - 74001) (by omega)
    rwa [show 74001 + (k - 74001) = k by omega] at this
  by_cases hc35 : k < 76001
  · have := allOk_sound 75001 1000 shard35 (k - 75001) (by omega)
    rwa [show 75001 + (k - 75001) = k by omega] at this
  by_cases hc36 : k < 77001
  · have := allOk_sound 76001 1000 shard36 (k - 76001) (by omega)
    rwa [show 76001 + (k - 76001) = k by omega] at this
  by_cases hc37 : k < 78001
  · have := allOk_sound 77001 1000 shard37 (k - 77001) (by omega)
    rwa [show 77001 + (k - 77001) = k by omega] at this
  by_cases hc38 : k < 79001
  · have := allOk_sound 78001 1000 shard38 (k - 78001) (by omega)
    rwa [show 78001 + (k - 78001) = k by omega] at this
  have := allOk_sound 79001 1000 shard39 (k - 79001) (by omega)
  rwa [show 79001 + (k - 79001) = k by omega] at this

end OMA.P_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k hk1 hk2 _
  exact OMA.P_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1.okK_sound k
    (OMA.P_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1.range_ok k (by omega) hk2)
