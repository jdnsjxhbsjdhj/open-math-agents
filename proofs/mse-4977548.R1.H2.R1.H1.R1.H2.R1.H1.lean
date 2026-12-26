import OMAReductions.R_mse_4977548_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_4977548_R1_H2_R1_H1_R1_H2_R1_H1

def F : Nat := 15882455415227429404253703127090772871724410234473563207581748318444567162948183030959960131517678520479243672638179990208521148623422266876757623911219200000000000000000000000000

def isPr (x : Nat) : Bool := Nat.blt 110 x && Nat.blt x 12321 && Nat.beq (Nat.gcd x F) 1

def plist : List Nat := [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823]

def rlist : List Nat := [3, 5, 7, 11, 13, 17, 19]

def okR (k p r : Nat) : Bool :=
  Nat.beq ((2 * k + p) % r) 0 && isPr ((2 * k + p) / r) && isPr p

def okK (k : Nat) : Bool := plist.any (fun p => rlist.any (okR k p))

def allOk (lo : Nat) : Nat → Bool := fun c => Nat.rec true (fun i acc => acc && okK (lo + i)) c

theorem F_eq : F = Nat.factorial 110 := by decide +kernel

theorem isPr_sound (x : Nat) (h : isPr x = true) : x.Prime ∧ 110 < x := by
  simp only [isPr, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, h1⟩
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

theorem odd_of_big (x : Nat) (h : isPr x = true) : x.Prime ∧ Odd x := by
  obtain ⟨hp, hb⟩ := isPr_sound x h
  exact ⟨hp, hp.odd_of_ne_two (by omega)⟩

theorem rlist_sound (r : Nat) (h : r ∈ rlist) : r.Prime ∧ Odd r := by
  simp only [rlist, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by decide⟩

theorem okK_sound (k : Nat) (h : okK k = true) :
    ∃ r s p : ℕ, r.Prime ∧ s.Prime ∧ p.Prime ∧ Odd r ∧ Odd s ∧ Odd p ∧ r * s = 2 * k + p := by
  unfold okK at h
  obtain ⟨p, -, hp⟩ := List.any_eq_true.mp h
  obtain ⟨r, hr, hk⟩ := List.any_eq_true.mp hp
  simp only [okR, Bool.and_eq_true, Nat.beq_eq] at hk
  obtain ⟨⟨hm, hs⟩, hpp⟩ := hk
  obtain ⟨hrp, hro⟩ := rlist_sound r hr
  obtain ⟨hsp, hso⟩ := odd_of_big _ hs
  obtain ⟨hppr, hpo⟩ := odd_of_big _ hpp
  exact ⟨r, (2 * k + p) / r, p, hrp, hsp, hppr, hro, hso, hpo,
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)⟩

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

theorem shard0 : allOk 151 1000 = true := by decide +kernel

theorem shard1 : allOk 1151 1000 = true := by decide +kernel

theorem shard2 : allOk 2151 1000 = true := by decide +kernel

theorem shard3 : allOk 3151 1000 = true := by decide +kernel

theorem shard4 : allOk 4151 1000 = true := by decide +kernel

theorem shard5 : allOk 5151 1000 = true := by decide +kernel

theorem shard6 : allOk 6151 1000 = true := by decide +kernel

theorem shard7 : allOk 7151 1000 = true := by decide +kernel

theorem shard8 : allOk 8151 1000 = true := by decide +kernel

theorem shard9 : allOk 9151 850 = true := by decide +kernel

theorem range_ok (k : Nat) (h1 : 151 ≤ k) (h2 : k ≤ 10000) : okK k = true := by
  by_cases hc0 : k < 1151
  · have := allOk_sound 151 1000 shard0 (k - 151) (by omega)
    rwa [show 151 + (k - 151) = k by omega] at this
  by_cases hc1 : k < 2151
  · have := allOk_sound 1151 1000 shard1 (k - 1151) (by omega)
    rwa [show 1151 + (k - 1151) = k by omega] at this
  by_cases hc2 : k < 3151
  · have := allOk_sound 2151 1000 shard2 (k - 2151) (by omega)
    rwa [show 2151 + (k - 2151) = k by omega] at this
  by_cases hc3 : k < 4151
  · have := allOk_sound 3151 1000 shard3 (k - 3151) (by omega)
    rwa [show 3151 + (k - 3151) = k by omega] at this
  by_cases hc4 : k < 5151
  · have := allOk_sound 4151 1000 shard4 (k - 4151) (by omega)
    rwa [show 4151 + (k - 4151) = k by omega] at this
  by_cases hc5 : k < 6151
  · have := allOk_sound 5151 1000 shard5 (k - 5151) (by omega)
    rwa [show 5151 + (k - 5151) = k by omega] at this
  by_cases hc6 : k < 7151
  · have := allOk_sound 6151 1000 shard6 (k - 6151) (by omega)
    rwa [show 6151 + (k - 6151) = k by omega] at this
  by_cases hc7 : k < 8151
  · have := allOk_sound 7151 1000 shard7 (k - 7151) (by omega)
    rwa [show 7151 + (k - 7151) = k by omega] at this
  by_cases hc8 : k < 9151
  · have := allOk_sound 8151 1000 shard8 (k - 8151) (by omega)
    rwa [show 8151 + (k - 8151) = k by omega] at this
  have := allOk_sound 9151 850 shard9 (k - 9151) (by omega)
  rwa [show 9151 + (k - 9151) = k by omega] at this

end OMA.P_mse_4977548_R1_H2_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_4977548_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k hk1 hk2 _
  exact OMA.P_mse_4977548_R1_H2_R1_H1_R1_H2_R1_H1.okK_sound k (OMA.P_mse_4977548_R1_H2_R1_H1_R1_H2_R1_H1.range_ok k hk1 hk2)
