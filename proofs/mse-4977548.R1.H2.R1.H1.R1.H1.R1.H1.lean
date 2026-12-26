import OMAReductions.R_mse_4977548_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H1

def F : Nat := 15882455415227429404253703127090772871724410234473563207581748318444567162948183030959960131517678520479243672638179990208521148623422266876757623911219200000000000000000000000000

def isPr (x : Nat) : Bool := Nat.blt 110 x && Nat.blt x 12321 && Nat.beq (Nat.gcd x F) 1

def plist : List Nat := [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563]

def okP (k p : Nat) : Bool :=
  isPr p && isPr ((2 * k + 1 + p) / 2) && Nat.beq (2 * ((2 * k + 1 + p) / 2)) (2 * k + 1 + p)

def okK (k : Nat) : Bool := plist.any (okP k)

def allOk (lo : Nat) : Nat → Bool := fun c => Nat.rec true (fun i acc => acc && okK (lo + i)) c

theorem F_eq : F = Nat.factorial 110 := by decide +kernel

theorem isPr_sound (x : Nat) (h : isPr x = true) : x.Prime := by
  simp only [isPr, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  by_contra hp
  have hx0 : 0 < x := by omega
  have hsq := Nat.minFac_sq_le_self hx0 hp
  have hm : (Nat.minFac x).Prime := Nat.minFac_prime (by omega)
  have hmpos : 0 < Nat.minFac x := hm.pos
  have hmle : Nat.minFac x ≤ 110 := by
    by_contra hc
    have hc' : 111 ≤ Nat.minFac x := by omega
    have : 111 ^ 2 ≤ Nat.minFac x ^ 2 := Nat.pow_le_pow_left hc' 2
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

theorem shard0 : allOk 150 1000 = true := by decide +kernel

theorem shard1 : allOk 1150 1000 = true := by decide +kernel

theorem shard2 : allOk 2150 1000 = true := by decide +kernel

theorem shard3 : allOk 3150 1000 = true := by decide +kernel

theorem shard4 : allOk 4150 1000 = true := by decide +kernel

theorem shard5 : allOk 5150 1000 = true := by decide +kernel

theorem shard6 : allOk 6150 1000 = true := by decide +kernel

theorem shard7 : allOk 7150 1000 = true := by decide +kernel

theorem shard8 : allOk 8150 1000 = true := by decide +kernel

theorem shard9 : allOk 9150 851 = true := by decide +kernel

theorem range_ok (k : Nat) (h1 : 150 ≤ k) (h2 : k ≤ 10000) : okK k = true := by
  by_cases hc0 : k < 1150
  · have := allOk_sound 150 1000 shard0 (k - 150) (by omega)
    rwa [show 150 + (k - 150) = k by omega] at this
  by_cases hc1 : k < 2150
  · have := allOk_sound 1150 1000 shard1 (k - 1150) (by omega)
    rwa [show 1150 + (k - 1150) = k by omega] at this
  by_cases hc2 : k < 3150
  · have := allOk_sound 2150 1000 shard2 (k - 2150) (by omega)
    rwa [show 2150 + (k - 2150) = k by omega] at this
  by_cases hc3 : k < 4150
  · have := allOk_sound 3150 1000 shard3 (k - 3150) (by omega)
    rwa [show 3150 + (k - 3150) = k by omega] at this
  by_cases hc4 : k < 5150
  · have := allOk_sound 4150 1000 shard4 (k - 4150) (by omega)
    rwa [show 4150 + (k - 4150) = k by omega] at this
  by_cases hc5 : k < 6150
  · have := allOk_sound 5150 1000 shard5 (k - 5150) (by omega)
    rwa [show 5150 + (k - 5150) = k by omega] at this
  by_cases hc6 : k < 7150
  · have := allOk_sound 6150 1000 shard6 (k - 6150) (by omega)
    rwa [show 6150 + (k - 6150) = k by omega] at this
  by_cases hc7 : k < 8150
  · have := allOk_sound 7150 1000 shard7 (k - 7150) (by omega)
    rwa [show 7150 + (k - 7150) = k by omega] at this
  by_cases hc8 : k < 9150
  · have := allOk_sound 8150 1000 shard8 (k - 8150) (by omega)
    rwa [show 8150 + (k - 8150) = k by omega] at this
  have := allOk_sound 9150 851 shard9 (k - 9150) (by omega)
  rwa [show 9150 + (k - 9150) = k by omega] at this

end OMA.P_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mse_4977548_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro k hk1 hk2 _
  exact OMA.P_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H1.okK_sound k
    (OMA.P_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H1.range_ok k hk1 hk2)
