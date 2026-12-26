import OMAReductions.R_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

def F : Nat := 1011767546676617887960664754535787615428015341358325958898316252395358455648721360760823440810570433450196906340014421059760685729776807559925847023856652408264351581344700051858641586782280866580350687282727162522305771406502061357960217779869158936861112305669299839519655553684337102887487674909851521975068276660493938820247192861374449340562300403876046085675108929880166630692612093874299736773023487549292379734292985047347236804102982292877761657645171046361646773303337808388142714811364175494474962661093619102341018094524522732599036851128697549914337244254445176318287580659119213336647244492899558999003128800585488468853730315170425602048000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def isPr (x : Nat) : Bool := Nat.blt 348 x && Nat.blt x 121801 && Nat.beq (Nat.gcd x F) 1

def plist : List Nat := [349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291]

def okP (k p : Nat) : Bool :=
  isPr p && isPr ((2 * k + 1 + p) / 2) && Nat.beq (2 * ((2 * k + 1 + p) / 2)) (2 * k + 1 + p)

def okK (k : Nat) : Bool := plist.any (okP k)

def allOk (lo : Nat) : Nat → Bool := fun c => Nat.rec true (fun i acc => acc && okK (lo + i)) c

theorem F_eq : F = Nat.factorial 348 := by decide +kernel

theorem isPr_sound (x : Nat) (h : isPr x = true) : x.Prime := by
  simp only [isPr, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  by_contra hp
  have hx0 : 0 < x := by omega
  have hsq := Nat.minFac_sq_le_self hx0 hp
  have hm : (Nat.minFac x).Prime := Nat.minFac_prime (by omega)
  have hmpos : 0 < Nat.minFac x := hm.pos
  have hmle : Nat.minFac x ≤ 348 := by
    by_contra hc
    have hc' : 349 ≤ Nat.minFac x := by omega
    have : 349 ^ 2 ≤ Nat.minFac x ^ 2 := Nat.pow_le_pow_left hc' 2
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

theorem shard0 : allOk 80001 1000 = true := by decide +kernel

theorem shard1 : allOk 81001 1000 = true := by decide +kernel

theorem shard2 : allOk 82001 1000 = true := by decide +kernel

theorem shard3 : allOk 83001 1000 = true := by decide +kernel

theorem shard4 : allOk 84001 1000 = true := by decide +kernel

theorem shard5 : allOk 85001 1000 = true := by decide +kernel

theorem shard6 : allOk 86001 1000 = true := by decide +kernel

theorem shard7 : allOk 87001 1000 = true := by decide +kernel

theorem shard8 : allOk 88001 1000 = true := by decide +kernel

theorem shard9 : allOk 89001 1000 = true := by decide +kernel

theorem shard10 : allOk 90001 1000 = true := by decide +kernel

theorem shard11 : allOk 91001 1000 = true := by decide +kernel

theorem shard12 : allOk 92001 1000 = true := by decide +kernel

theorem shard13 : allOk 93001 1000 = true := by decide +kernel

theorem shard14 : allOk 94001 1000 = true := by decide +kernel

theorem shard15 : allOk 95001 1000 = true := by decide +kernel

theorem shard16 : allOk 96001 1000 = true := by decide +kernel

theorem shard17 : allOk 97001 1000 = true := by decide +kernel

theorem shard18 : allOk 98001 1000 = true := by decide +kernel

theorem shard19 : allOk 99001 1000 = true := by decide +kernel

theorem shard20 : allOk 100001 1000 = true := by decide +kernel

theorem shard21 : allOk 101001 1000 = true := by decide +kernel

theorem shard22 : allOk 102001 1000 = true := by decide +kernel

theorem shard23 : allOk 103001 1000 = true := by decide +kernel

theorem shard24 : allOk 104001 1000 = true := by decide +kernel

theorem shard25 : allOk 105001 1000 = true := by decide +kernel

theorem shard26 : allOk 106001 1000 = true := by decide +kernel

theorem shard27 : allOk 107001 1000 = true := by decide +kernel

theorem shard28 : allOk 108001 1000 = true := by decide +kernel

theorem shard29 : allOk 109001 1000 = true := by decide +kernel

theorem shard30 : allOk 110001 1000 = true := by decide +kernel

theorem shard31 : allOk 111001 1000 = true := by decide +kernel

theorem shard32 : allOk 112001 1000 = true := by decide +kernel

theorem shard33 : allOk 113001 1000 = true := by decide +kernel

theorem shard34 : allOk 114001 1000 = true := by decide +kernel

theorem shard35 : allOk 115001 1000 = true := by decide +kernel

theorem shard36 : allOk 116001 1000 = true := by decide +kernel

theorem shard37 : allOk 117001 1000 = true := by decide +kernel

theorem shard38 : allOk 118001 1000 = true := by decide +kernel

theorem shard39 : allOk 119001 1000 = true := by decide +kernel

theorem range_ok (k : Nat) (h1 : 80001 ≤ k) (h2 : k ≤ 120000) : okK k = true := by
  by_cases hc0 : k < 81001
  · have := allOk_sound 80001 1000 shard0 (k - 80001) (by omega)
    rwa [show 80001 + (k - 80001) = k by omega] at this
  by_cases hc1 : k < 82001
  · have := allOk_sound 81001 1000 shard1 (k - 81001) (by omega)
    rwa [show 81001 + (k - 81001) = k by omega] at this
  by_cases hc2 : k < 83001
  · have := allOk_sound 82001 1000 shard2 (k - 82001) (by omega)
    rwa [show 82001 + (k - 82001) = k by omega] at this
  by_cases hc3 : k < 84001
  · have := allOk_sound 83001 1000 shard3 (k - 83001) (by omega)
    rwa [show 83001 + (k - 83001) = k by omega] at this
  by_cases hc4 : k < 85001
  · have := allOk_sound 84001 1000 shard4 (k - 84001) (by omega)
    rwa [show 84001 + (k - 84001) = k by omega] at this
  by_cases hc5 : k < 86001
  · have := allOk_sound 85001 1000 shard5 (k - 85001) (by omega)
    rwa [show 85001 + (k - 85001) = k by omega] at this
  by_cases hc6 : k < 87001
  · have := allOk_sound 86001 1000 shard6 (k - 86001) (by omega)
    rwa [show 86001 + (k - 86001) = k by omega] at this
  by_cases hc7 : k < 88001
  · have := allOk_sound 87001 1000 shard7 (k - 87001) (by omega)
    rwa [show 87001 + (k - 87001) = k by omega] at this
  by_cases hc8 : k < 89001
  · have := allOk_sound 88001 1000 shard8 (k - 88001) (by omega)
    rwa [show 88001 + (k - 88001) = k by omega] at this
  by_cases hc9 : k < 90001
  · have := allOk_sound 89001 1000 shard9 (k - 89001) (by omega)
    rwa [show 89001 + (k - 89001) = k by omega] at this
  by_cases hc10 : k < 91001
  · have := allOk_sound 90001 1000 shard10 (k - 90001) (by omega)
    rwa [show 90001 + (k - 90001) = k by omega] at this
  by_cases hc11 : k < 92001
  · have := allOk_sound 91001 1000 shard11 (k - 91001) (by omega)
    rwa [show 91001 + (k - 91001) = k by omega] at this
  by_cases hc12 : k < 93001
  · have := allOk_sound 92001 1000 shard12 (k - 92001) (by omega)
    rwa [show 92001 + (k - 92001) = k by omega] at this
  by_cases hc13 : k < 94001
  · have := allOk_sound 93001 1000 shard13 (k - 93001) (by omega)
    rwa [show 93001 + (k - 93001) = k by omega] at this
  by_cases hc14 : k < 95001
  · have := allOk_sound 94001 1000 shard14 (k - 94001) (by omega)
    rwa [show 94001 + (k - 94001) = k by omega] at this
  by_cases hc15 : k < 96001
  · have := allOk_sound 95001 1000 shard15 (k - 95001) (by omega)
    rwa [show 95001 + (k - 95001) = k by omega] at this
  by_cases hc16 : k < 97001
  · have := allOk_sound 96001 1000 shard16 (k - 96001) (by omega)
    rwa [show 96001 + (k - 96001) = k by omega] at this
  by_cases hc17 : k < 98001
  · have := allOk_sound 97001 1000 shard17 (k - 97001) (by omega)
    rwa [show 97001 + (k - 97001) = k by omega] at this
  by_cases hc18 : k < 99001
  · have := allOk_sound 98001 1000 shard18 (k - 98001) (by omega)
    rwa [show 98001 + (k - 98001) = k by omega] at this
  by_cases hc19 : k < 100001
  · have := allOk_sound 99001 1000 shard19 (k - 99001) (by omega)
    rwa [show 99001 + (k - 99001) = k by omega] at this
  by_cases hc20 : k < 101001
  · have := allOk_sound 100001 1000 shard20 (k - 100001) (by omega)
    rwa [show 100001 + (k - 100001) = k by omega] at this
  by_cases hc21 : k < 102001
  · have := allOk_sound 101001 1000 shard21 (k - 101001) (by omega)
    rwa [show 101001 + (k - 101001) = k by omega] at this
  by_cases hc22 : k < 103001
  · have := allOk_sound 102001 1000 shard22 (k - 102001) (by omega)
    rwa [show 102001 + (k - 102001) = k by omega] at this
  by_cases hc23 : k < 104001
  · have := allOk_sound 103001 1000 shard23 (k - 103001) (by omega)
    rwa [show 103001 + (k - 103001) = k by omega] at this
  by_cases hc24 : k < 105001
  · have := allOk_sound 104001 1000 shard24 (k - 104001) (by omega)
    rwa [show 104001 + (k - 104001) = k by omega] at this
  by_cases hc25 : k < 106001
  · have := allOk_sound 105001 1000 shard25 (k - 105001) (by omega)
    rwa [show 105001 + (k - 105001) = k by omega] at this
  by_cases hc26 : k < 107001
  · have := allOk_sound 106001 1000 shard26 (k - 106001) (by omega)
    rwa [show 106001 + (k - 106001) = k by omega] at this
  by_cases hc27 : k < 108001
  · have := allOk_sound 107001 1000 shard27 (k - 107001) (by omega)
    rwa [show 107001 + (k - 107001) = k by omega] at this
  by_cases hc28 : k < 109001
  · have := allOk_sound 108001 1000 shard28 (k - 108001) (by omega)
    rwa [show 108001 + (k - 108001) = k by omega] at this
  by_cases hc29 : k < 110001
  · have := allOk_sound 109001 1000 shard29 (k - 109001) (by omega)
    rwa [show 109001 + (k - 109001) = k by omega] at this
  by_cases hc30 : k < 111001
  · have := allOk_sound 110001 1000 shard30 (k - 110001) (by omega)
    rwa [show 110001 + (k - 110001) = k by omega] at this
  by_cases hc31 : k < 112001
  · have := allOk_sound 111001 1000 shard31 (k - 111001) (by omega)
    rwa [show 111001 + (k - 111001) = k by omega] at this
  by_cases hc32 : k < 113001
  · have := allOk_sound 112001 1000 shard32 (k - 112001) (by omega)
    rwa [show 112001 + (k - 112001) = k by omega] at this
  by_cases hc33 : k < 114001
  · have := allOk_sound 113001 1000 shard33 (k - 113001) (by omega)
    rwa [show 113001 + (k - 113001) = k by omega] at this
  by_cases hc34 : k < 115001
  · have := allOk_sound 114001 1000 shard34 (k - 114001) (by omega)
    rwa [show 114001 + (k - 114001) = k by omega] at this
  by_cases hc35 : k < 116001
  · have := allOk_sound 115001 1000 shard35 (k - 115001) (by omega)
    rwa [show 115001 + (k - 115001) = k by omega] at this
  by_cases hc36 : k < 117001
  · have := allOk_sound 116001 1000 shard36 (k - 116001) (by omega)
    rwa [show 116001 + (k - 116001) = k by omega] at this
  by_cases hc37 : k < 118001
  · have := allOk_sound 117001 1000 shard37 (k - 117001) (by omega)
    rwa [show 117001 + (k - 117001) = k by omega] at this
  by_cases hc38 : k < 119001
  · have := allOk_sound 118001 1000 shard38 (k - 118001) (by omega)
    rwa [show 118001 + (k - 118001) = k by omega] at this
  have := allOk_sound 119001 1000 shard39 (k - 119001) (by omega)
  rwa [show 119001 + (k - 119001) = k by omega] at this

end OMA.P_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hk1 hk2 _
  exact OMA.P_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.okK_sound k
    (OMA.P_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.range_ok k (by omega) hk2)
