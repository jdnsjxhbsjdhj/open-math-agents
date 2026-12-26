import OMAReductions.R_mse_3897185_R1_H1_R1

namespace Mse3897185H1Proof

private def powModAux : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, e, m => if e == 0 then some (1 % m) else none
  | fuel + 1, b, e, m =>
    if e == 0 then some (1 % m)
    else
      match powModAux fuel (b * b % m) (e / 2) m with
      | none => none
      | some half => some (if e % 2 == 1 then half * b % m else half)

private lemma powModAux_sound : ∀ (fuel b e m r : ℕ),
    powModAux fuel b e m = some r → r = b ^ e % m
  | 0, b, e, m, r, h => by
    simp only [powModAux, beq_iff_eq] at h
    split_ifs at h with he
    subst he; simp only [Option.some.injEq] at h; rw [← h, pow_zero]
  | fuel + 1, b, e, m, r, h => by
    simp only [powModAux, beq_iff_eq] at h
    by_cases he : e = 0
    · simp only [he, ↓reduceIte, Option.some.injEq] at h
      rw [← h, he, pow_zero]
    · simp only [he, ↓reduceIte] at h
      cases hrec : powModAux fuel (b * b % m) (e / 2) m with
      | none => rw [hrec] at h; simp at h
      | some half =>
        rw [hrec] at h
        simp only [Option.some.injEq] at h
        have ih := powModAux_sound fuel (b * b % m) (e / 2) m half hrec
        rw [← h]
        split_ifs with hodd
        · rw [ih]
          have he2 : e = 2 * (e / 2) + 1 := by omega
          conv_rhs => rw [he2, pow_add, pow_one, pow_mul, sq]
          simp [Nat.mul_mod, Nat.pow_mod]
        · rw [ih]
          have he2 : e = 2 * (e / 2) := by omega
          conv_rhs => rw [he2, pow_mul, sq]
          rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

private lemma not_prime_of_dvd_lt {X d : ℕ} (hd1 : 1 < d) (hdX : d < X) (hdvd : d ∣ X) :
    ¬ Nat.Prime X := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private lemma not_prime_of_fermat2 {X : ℕ} (hX : 2 < X) (h : 2 ^ (X - 1) % X ≠ 1) :
    ¬ Nat.Prime X := by
  intro hp
  have : Fact (Nat.Prime X) := ⟨hp⟩
  have h2ne : ((2 : ℕ) : ZMod X) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hle : X ≤ 2 := Nat.le_of_dvd (by decide) h0
    omega
  have hflt : ((2 : ℕ) : ZMod X) ^ (X - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  rw [← Nat.cast_pow] at hflt
  have hmod : 2 ^ (X - 1) % X = 1 % X :=
    (ZMod.natCast_eq_natCast_iff' (2 ^ (X - 1)) 1 X).mp (by simpa using hflt)
  rw [Nat.mod_eq_of_lt (by omega : 1 < X)] at hmod
  exact h hmod

private def checkFermat (n : ℕ) : Bool :=
  if decide (2 < (n - 1) ^ n + n) then
    match powModAux 2600 2 ((n - 1) ^ n + n - 1) ((n - 1) ^ n + n) with
    | some r => r != 1
    | none => false
  else false

private def checkDiv (n d : ℕ) : Bool :=
  if decide (1 < d) && decide (d < (n - 1) ^ 6 + n) then
    match powModAux 12 (n - 1) n d with
    | some r => (r + n) % d == 0
    | none => false
  else false

private def checkOne (n d : ℕ) : Bool :=
  if d == 0 then checkFermat n else checkDiv n d

private lemma checkFermat_sound {n : ℕ} (h : checkFermat n = true) :
    ¬ Nat.Prime ((n - 1) ^ n + n) := by
  unfold checkFermat at h
  split_ifs at h with hlt2
  cases hpm : powModAux 2600 2 ((n - 1) ^ n + n - 1) ((n - 1) ^ n + n) with
  | none => rw [hpm] at h; simp at h
  | some r =>
    rw [hpm] at h
    simp only [bne_iff_ne, ne_eq] at h
    have hr := powModAux_sound _ _ _ _ _ hpm
    rw [hr] at h
    exact not_prime_of_fermat2 (by simpa using hlt2) h

private lemma checkDiv_sound {n d : ℕ} (hn : 6 ≤ n) (h : checkDiv n d = true) :
    ¬ Nat.Prime ((n - 1) ^ n + n) := by
  unfold checkDiv at h
  split_ifs at h with hlt2
  cases hpm : powModAux 12 (n - 1) n d with
  | none => rw [hpm] at h; simp at h
  | some r =>
    rw [hpm] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt2
    simp only [beq_iff_eq] at h
    have hr := powModAux_sound _ _ _ _ _ hpm
    rw [hr] at h
    have hpow : (n - 1) ^ 6 ≤ (n - 1) ^ n := Nat.pow_le_pow_right (by omega) hn
    have hlt : d < (n - 1) ^ n + n := by omega
    have hdvd : d ∣ (n - 1) ^ n + n := by
      rw [Nat.dvd_iff_mod_eq_zero]
      rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h
    exact not_prime_of_dvd_lt hlt2.1 hlt hdvd

private lemma checkOne_sound {n d : ℕ} (hn : 6 ≤ n) (h : checkOne n d = true) :
    ¬ Nat.Prime ((n - 1) ^ n + n) := by
  unfold checkOne at h
  split_ifs at h
  · exact checkFermat_sound h
  · exact checkDiv_sound hn h

private def checkFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: ds => checkOne n d && checkFrom (n + 3) ds

private lemma checkFrom_sound (n : ℕ) (ds : List ℕ) (hn : 6 ≤ n) (h : checkFrom n ds = true) :
    ∀ k < ds.length, ¬ Nat.Prime (((n + 3 * k) - 1) ^ (n + 3 * k) + (n + 3 * k)) := by
  induction ds generalizing n with
  | nil => intro k hk; simp at hk
  | cons d ds ih =>
    simp only [checkFrom, Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero =>
      simpa using checkOne_sound hn h.1
    | succ k' =>
      have hk' : k' < ds.length := by simpa using hk
      have hres := ih (n + 3) (by omega) h.2 k' hk'
      have heq : n + 3 + 3 * k' = n + 3 * (k' + 1) := by omega
      rwa [heq] at hres

private def wit0 : List ℕ := [7, 17, 13, 277, 11, 41, 5, 1151, 31, 5, 37, 271, 43, 71, 7, 0, 107, 113, 53, 0, 67, 137, 73, 43, 79, 29, 5, 19, 7, 5, 97, 13, 103, 1033, 31, 7309, 179, 227, 11, 0, 127, 167, 7, 127, 139, 281, 5, 2351, 151, 5]
private def wit1 : List ℕ := [157, 0, 163, 0, 13, 11, 7, 353, 23, 0, 0, 19, 193, 0, 199, 401, 5, 11, 211, 5, 7, 0, 197, 449, 229, 101, 467, 89, 241, 1259, 17, 0, 81047, 13, 7, 107, 5, 0, 17, 5, 17, 95773, 53, 11, 17, 0, 11, 43, 7, 0]

private lemma len0 : wit0.length = 50 := by decide
private lemma len1 : wit1.length = 50 := by decide

set_option maxRecDepth 65536 in
private lemma chk0 : checkFrom 6 wit0 = true := by decide

set_option maxRecDepth 65536 in
private lemma chk1 : checkFrom 156 wit1 = true := by decide

end Mse3897185H1Proof

theorem OMA.solution : OMA.R_mse_3897185_R1_H1_R1.H1 := by
  intro n hlo hhi hmod _ _ _ _ _
  have hn6 : 6 ≤ n := by omega
  by_cases h0 : n < 156
  · have hk : (n - 6) / 3 < Mse3897185H1Proof.wit0.length := by
      rw [Mse3897185H1Proof.len0]; omega
    have hres := Mse3897185H1Proof.checkFrom_sound 6 Mse3897185H1Proof.wit0
      (by omega) Mse3897185H1Proof.chk0 ((n - 6) / 3) hk
    have heq : 6 + 3 * ((n - 6) / 3) = n := by omega
    rwa [heq] at hres
  · have hk : (n - 156) / 3 < Mse3897185H1Proof.wit1.length := by
      rw [Mse3897185H1Proof.len1]; omega
    have hres := Mse3897185H1Proof.checkFrom_sound 156 Mse3897185H1Proof.wit1
      (by omega) Mse3897185H1Proof.chk1 ((n - 156) / 3) hk
    have heq : 156 + 3 * ((n - 156) / 3) = n := by omega
    rwa [heq] at hres
