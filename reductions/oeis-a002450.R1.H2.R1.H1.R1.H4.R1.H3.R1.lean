import OMAReductions.R_oeis_a002450_R1_H2_R1_H1_R1_H4_R1

/-!
Reduction oeis-a002450.R1.H2.R1.H1.R1.H4.R1.H3.R1 of step H3 of oeis-a002450.R1.H2.R1.H1.R1.H4.R1
(96 Collatz residue classes modulo 262144 = 2^18).

Lifts each class 7 bits to 12288 classes modulo 2^25 = 33554432, certifies 5660 classes
(46.06% eliminated) whose accelerated Collatz trajectory stays affine and drops strictly below its
starting value within at most 25 accelerated steps, and partitions the 6628 surviving classes
across H1..H4 via Nat.testBit.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H4_R1_H3_R1

open OMA.S_oeis_a002450 Function

def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 262144 ∈ ([144199, 144415, 144431, 144667, 144711, 145179, 145439, 145691, 145727, 145735, 146203, 146207, 146459, 146463, 146735, 146751, 146971, 146975, 147227, 159815, 160027, 160047, 160063, 160283] : List ℕ) →
  (0xbab9f29be9b8faf9bab9f29be9b8faf9ff7fff6df7ff7f7fff7fff6df7ff7f7ff94df4dc7d7cdd5cf94df4dc7d7cdd5c6045046141644065604504614164406541185059101958114118505910195811d371f5f37573e537d371f5f37573e5375f37573e537d371f5f37573e537d371f0cac08a08c282c880cac08a08c282c88df4dc7d7cdd5cf94df4dc7d7cdd5cf94cdd5cf94df4dc7d7cdd5cf94df4dc7d74dc7d7cdd5cf94df4dc7d7cdd5cf94df6fa6e3ebe6eae7ca6fa6e3ebe6eae7ca11850591019581141185059101958114bfffb6fbffbfbfffbfffb6fbffbfbfffa0b22032b0228230a0b22032b02282307cdd5cf94df4dc7d7cdd5cf94df4dc7ddd5cf94df4dc7d7cdd5cf94df4dc7d7c32b0228230a0b22032b0228230a0b220bffbfbfffbfffb6fbffbfbfffbfffb6f910195811411850591019581141185051644065604504614164406560450461408c282c880cac08a08c282c880cac08abe6eae7ca6fa6e3ebe6eae7ca6fa6e3e61416440656045046141644065604504 : ℕ).testBit (([144199, 144415, 144431, 144667, 144711, 145179, 145439, 145691, 145727, 145735, 146203, 146207, 146459, 146463, 146735, 146751, 146971, 146975, 147227, 159815, 160027, 160047, 160063, 160283] : List ℕ).idxOf (n % 262144) * 128 + n / 262144 % 128) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 262144 ∈ ([160287, 160543, 160583, 160795, 160799, 161051, 161095, 161327, 161563, 161855, 162075, 162111, 162587, 162623, 162879, 163099, 163119, 163135, 163359, 163611, 176199, 176447, 176687, 176967] : List ℕ) →
  (0xfbfffb6fbffbfbfffbfffb6fbffbfbff019581141185059101958114118505917fff6df7ff7f7fff7fff6df7ff7f7ffffffffffffffffdfffffffffffffffdffebe6eae7ca6fa6e3ebe6eae7ca6fa6e3ae7ca6fa6e3ebe6eae7ca6fa6e3ebe6e164406560450461416440656045046149f29be9b8faf9bab9f29be9b8faf9babac08a08c282c880cac08a08c282c880cca6fa6e3ebe6eae7ca6fa6e3ebe6eae711850591019581141185059101958114d7cdd5cf94df4dc7d7cdd5cf94df4dc74dc7d7cdd5cf94df4dc7d7cdd5cf94dfc7d7cdd5cf94df4dc7d7cdd5cf94df4d3ebe6eae7ca6fa6e3ebe6eae7ca6fa6ef94df4dc7d7cdd5cf94df4dc7d7cdd5c3e537d371f5f37573e537d371f5f3757d5cf94df4dc7d7cdd5cf94df4dc7d7cd37573e537d371f5f37573e537d371f5f8faf9bab9f29be9b8faf9bab9f29be9b44065604504614164406560450461416c880cac08a08c282c880cac08a08c2821411850591019581141185059101958173e537d371f5f37573e537d371f5f375 : ℕ).testBit (([160287, 160543, 160583, 160795, 160799, 161051, 161095, 161327, 161563, 161855, 162075, 162111, 162587, 162623, 162879, 163099, 163119, 163135, 163359, 163611, 176199, 176447, 176687, 176967] : List ℕ).idxOf (n % 262144) * 128 + n / 262144 % 128) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 262144 ∈ ([177183, 177435, 177455, 177695, 177711, 177947, 178203, 178207, 178223, 178503, 178971, 178975, 179007, 179231, 179263, 179503, 179519, 179743, 179995, 180031, 192583, 192815, 192831, 193055] : List ℕ) →
  (0xb22032b0228230a0b22032b0228230adbeffefefffefffedbeffefefffefffec880cac08a08c282c880cac08a08c2824065604504614164406560450461416419581141185059101958114118505910ffedbeffefefffefffedbeffefefffef8230a0b22032b0228230a0b22032b02237573e537d371f5f37573e537d371f5f8c282c880cac08a08c282c880cac08a00a0b22032b0228230a0b22032b022823ac08a08c282c880cac08a08c282c880c0b22032b0228230a0b22032b0228230a06560450461416440656045046141644ab9f29be9b8faf9bab9f29be9b8faf9bbfbfffbfffb6fbffbfbfffbfffb6fbfff4dc7d7cdd5cf94df4dc7d7cdd5cf94dc282c880cac08a08c282c880cac08a0804614164406560450461416440656045e9b8faf9bab9f29be9b8faf9bab9f29bf37573e537d371f5f37573e537d371f56eae7ca6fa6e3ebe6eae7ca6fa6e3ebeab9f29be9b8faf9bab9f29be9b8faf9bffb6fbffbfbfffbfffb6fbffbfbfffbfdffdfdfffdfffdb7dffdfdfffdfffdb7 : ℕ).testBit (([177183, 177435, 177455, 177695, 177711, 177947, 178203, 178207, 178223, 178503, 178971, 178975, 179007, 179231, 179263, 179503, 179519, 179743, 179995, 180031, 192583, 192815, 192831, 193055] : List ℕ).idxOf (n % 262144) * 128 + n / 262144 % 128) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 262144 ∈ ([193071, 193563, 193567, 193819, 193839, 193863, 194079, 194331, 194843, 194879, 194887, 195355, 195391, 195615, 195647, 195867, 195887, 196123, 196127, 196143, 196379, 208967, 209199, 209215] : List ℕ) →
  (0x7ca6fa6e3ebe6eae7ca6fa6e3ebe6eae95811411850591019581141185059101c08a08c282c880cac08a08c282c880cafffffffffffffffbfffffffffffffffb2032b0228230a0b22032b0228230a0b2b8faf9bab9f29be9b8faf9bab9f29be9f4dc7d7cdd5cf94df4dc7d7cdd5cf94d3ebe6eae7ca6fa6e3ebe6eae7ca6fa6ea0b22032b0228230a0b22032b0228230af9bab9f29be9b8faf9bab9f29be9b8f41185059101958114118505910195811ffefffedbeffefefffefffedbeffefefa08c282c880cac08a08c282c880cac089b8faf9bab9f29be9b8faf9bab9f29bee3ebe6eae7ca6fa6e3ebe6eae7ca6fa6ebe6eae7ca6fa6e3ebe6eae7ca6fa6e3c880cac08a08c282c880cac08a08c282e3ebe6eae7ca6fa6e3ebe6eae7ca6fa6282c880cac08a08c282c880cac08a08cfaf9bab9f29be9b8faf9bab9f29be9b8f7ff7f7fff7fff6df7ff7f7fff7fff6d7ca6fa6e3ebe6eae7ca6fa6e3ebe6eae411850591019581141185059101958110228230a0b22032b0228230a0b22032b : ℕ).testBit (([193071, 193563, 193567, 193819, 193839, 193863, 194079, 194331, 194843, 194879, 194887, 195355, 195391, 195615, 195647, 195867, 195887, 196123, 196127, 196143, 196379, 208967, 209199, 209215] : List ℕ).idxOf (n % 262144) * 128 + n / 262144 % 128) = true →
  ∃ k : ℕ, collatz^[k] n < n

section Helpers

private def M1 : ℕ := 0xbab9f29be9b8faf9bab9f29be9b8faf9ff7fff6df7ff7f7fff7fff6df7ff7f7ff94df4dc7d7cdd5cf94df4dc7d7cdd5c6045046141644065604504614164406541185059101958114118505910195811d371f5f37573e537d371f5f37573e5375f37573e537d371f5f37573e537d371f0cac08a08c282c880cac08a08c282c88df4dc7d7cdd5cf94df4dc7d7cdd5cf94cdd5cf94df4dc7d7cdd5cf94df4dc7d74dc7d7cdd5cf94df4dc7d7cdd5cf94df6fa6e3ebe6eae7ca6fa6e3ebe6eae7ca11850591019581141185059101958114bfffb6fbffbfbfffbfffb6fbffbfbfffa0b22032b0228230a0b22032b02282307cdd5cf94df4dc7d7cdd5cf94df4dc7ddd5cf94df4dc7d7cdd5cf94df4dc7d7c32b0228230a0b22032b0228230a0b220bffbfbfffbfffb6fbffbfbfffbfffb6f910195811411850591019581141185051644065604504614164406560450461408c282c880cac08a08c282c880cac08abe6eae7ca6fa6e3ebe6eae7ca6fa6e3e61416440656045046141644065604504
private def M2 : ℕ := 0xfbfffb6fbffbfbfffbfffb6fbffbfbff019581141185059101958114118505917fff6df7ff7f7fff7fff6df7ff7f7ffffffffffffffffdfffffffffffffffdffebe6eae7ca6fa6e3ebe6eae7ca6fa6e3ae7ca6fa6e3ebe6eae7ca6fa6e3ebe6e164406560450461416440656045046149f29be9b8faf9bab9f29be9b8faf9babac08a08c282c880cac08a08c282c880cca6fa6e3ebe6eae7ca6fa6e3ebe6eae711850591019581141185059101958114d7cdd5cf94df4dc7d7cdd5cf94df4dc74dc7d7cdd5cf94df4dc7d7cdd5cf94dfc7d7cdd5cf94df4dc7d7cdd5cf94df4d3ebe6eae7ca6fa6e3ebe6eae7ca6fa6ef94df4dc7d7cdd5cf94df4dc7d7cdd5c3e537d371f5f37573e537d371f5f3757d5cf94df4dc7d7cdd5cf94df4dc7d7cd37573e537d371f5f37573e537d371f5f8faf9bab9f29be9b8faf9bab9f29be9b44065604504614164406560450461416c880cac08a08c282c880cac08a08c2821411850591019581141185059101958173e537d371f5f37573e537d371f5f375
private def M3 : ℕ := 0xb22032b0228230a0b22032b0228230adbeffefefffefffedbeffefefffefffec880cac08a08c282c880cac08a08c2824065604504614164406560450461416419581141185059101958114118505910ffedbeffefefffefffedbeffefefffef8230a0b22032b0228230a0b22032b02237573e537d371f5f37573e537d371f5f8c282c880cac08a08c282c880cac08a00a0b22032b0228230a0b22032b022823ac08a08c282c880cac08a08c282c880c0b22032b0228230a0b22032b0228230a06560450461416440656045046141644ab9f29be9b8faf9bab9f29be9b8faf9bbfbfffbfffb6fbffbfbfffbfffb6fbfff4dc7d7cdd5cf94df4dc7d7cdd5cf94dc282c880cac08a08c282c880cac08a0804614164406560450461416440656045e9b8faf9bab9f29be9b8faf9bab9f29bf37573e537d371f5f37573e537d371f56eae7ca6fa6e3ebe6eae7ca6fa6e3ebeab9f29be9b8faf9bab9f29be9b8faf9bffb6fbffbfbfffbfffb6fbffbfbfffbfdffdfdfffdfffdb7dffdfdfffdfffdb7
private def M4 : ℕ := 0x7ca6fa6e3ebe6eae7ca6fa6e3ebe6eae95811411850591019581141185059101c08a08c282c880cac08a08c282c880cafffffffffffffffbfffffffffffffffb2032b0228230a0b22032b0228230a0b2b8faf9bab9f29be9b8faf9bab9f29be9f4dc7d7cdd5cf94df4dc7d7cdd5cf94d3ebe6eae7ca6fa6e3ebe6eae7ca6fa6ea0b22032b0228230a0b22032b0228230af9bab9f29be9b8faf9bab9f29be9b8f41185059101958114118505910195811ffefffedbeffefefffefffedbeffefefa08c282c880cac08a08c282c880cac089b8faf9bab9f29be9b8faf9bab9f29bee3ebe6eae7ca6fa6e3ebe6eae7ca6fa6ebe6eae7ca6fa6e3ebe6eae7ca6fa6e3c880cac08a08c282c880cac08a08c282e3ebe6eae7ca6fa6e3ebe6eae7ca6fa6282c880cac08a08c282c880cac08a08cfaf9bab9f29be9b8faf9bab9f29be9b8f7ff7f7fff7fff6df7ff7f7fff7fff6d7ca6fa6e3ebe6eae7ca6fa6e3ebe6eae411850591019581141185059101958110228230a0b22032b0228230a0b22032b

private def G1 : List ℕ := [144199, 144415, 144431, 144667, 144711, 145179, 145439, 145691, 145727, 145735, 146203, 146207, 146459, 146463, 146735, 146751, 146971, 146975, 147227, 159815, 160027, 160047, 160063, 160283]
private def G2 : List ℕ := [160287, 160543, 160583, 160795, 160799, 161051, 161095, 161327, 161563, 161855, 162075, 162111, 162587, 162623, 162879, 163099, 163119, 163135, 163359, 163611, 176199, 176447, 176687, 176967]
private def G3 : List ℕ := [177183, 177435, 177455, 177695, 177711, 177947, 178203, 178207, 178223, 178503, 178971, 178975, 179007, 179231, 179263, 179503, 179519, 179743, 179995, 180031, 192583, 192815, 192831, 193055]
private def G4 : List ℕ := [193071, 193563, 193567, 193819, 193839, 193863, 194079, 194331, 194843, 194879, 194887, 195355, 195391, 195615, 195647, 195867, 195887, 196123, 196127, 196143, 196379, 208967, 209199, 209215]

private lemma list_part : ([144199, 144415, 144431, 144667, 144711, 145179, 145439, 145691, 145727, 145735, 146203, 146207, 146459, 146463, 146735, 146751, 146971, 146975, 147227, 159815, 160027, 160047, 160063, 160283, 160287, 160543, 160583, 160795, 160799, 161051, 161095, 161327, 161563, 161855, 162075, 162111, 162587, 162623, 162879, 163099, 163119, 163135, 163359, 163611, 176199, 176447, 176687, 176967, 177183, 177435, 177455, 177695, 177711, 177947, 178203, 178207, 178223, 178503, 178971, 178975, 179007, 179231, 179263, 179503, 179519, 179743, 179995, 180031, 192583, 192815, 192831, 193055, 193071, 193563, 193567, 193819, 193839, 193863, 194079, 194331, 194843, 194879, 194887, 195355, 195391, 195615, 195647, 195867, 195887, 196123, 196127, 196143, 196379, 208967, 209199, 209215] : List ℕ) = G1 ++ G2 ++ G3 ++ G4 := rfl

private def accelStep (v : ℕ) : ℕ :=
  if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

private def dropsAux (b0 : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | rem + 1, j, v, w =>
    if j ≤ 25 ∧ v < b0 ∧ w ≤ 33554432 + v then true
    else dropsAux b0 rem (j + 1) (accelStep v) (accelStep w)

private def checkClass (mask b0 idx : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, t =>
    (mask.testBit (idx * 128 + t) ||
      dropsAux (b0 + 262144 * t) 25 1 (accelStep (b0 + 262144 * t))
        (accelStep (33554432 + (b0 + 262144 * t)))) &&
    checkClass mask b0 idx count (t + 1)

private def checkGroups (mask : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | idx, b0 :: bs => checkClass mask b0 idx 128 0 && checkGroups mask (idx + 1) bs

private lemma dropsAux_sound (b0 : ℕ) : ∀ rem j v w : ℕ,
    v = accelStep^[j] b0 →
    w = accelStep^[j] (33554432 + b0) →
    dropsAux b0 rem j v w = true →
    ∃ j' : ℕ, j' ≤ 25 ∧ accelStep^[j'] b0 < b0 ∧
      accelStep^[j'] (33554432 + b0) ≤ 33554432 + accelStep^[j'] b0
  | 0, _, _, _, _, _, h => by cases h
  | rem + 1, j, v, w, hv, hw, h => by
    change (if j ≤ 25 ∧ v < b0 ∧ w ≤ 33554432 + v then true
      else dropsAux b0 rem (j + 1) (accelStep v) (accelStep w)) = true at h
    split_ifs at h with hcond
    · exact ⟨j, hcond.1, hv ▸ hcond.2.1, hv ▸ hw ▸ hcond.2.2⟩
    · have hv' : accelStep v = accelStep^[j + 1] b0 := by
        rw [hv, iterate_succ_apply']
      have hw' : accelStep w = accelStep^[j + 1] (33554432 + b0) := by
        rw [hw, iterate_succ_apply']
      exact dropsAux_sound b0 rem (j + 1) (accelStep v) (accelStep w) hv' hw' h

private lemma checkClass_sound (mask b0 idx : ℕ) : ∀ count t : ℕ,
    checkClass mask b0 idx count t = true →
    ∀ t' : ℕ, t ≤ t' → t' < t + count →
      mask.testBit (idx * 128 + t') = true ∨
        dropsAux (b0 + 262144 * t') 25 1 (accelStep (b0 + 262144 * t'))
          (accelStep (33554432 + (b0 + 262144 * t'))) = true
  | 0, _, _, _, ht1, ht2 => by omega
  | count + 1, t, hchk, t', ht1, ht2 => by
    change ((mask.testBit (idx * 128 + t) ||
      dropsAux (b0 + 262144 * t) 25 1 (accelStep (b0 + 262144 * t))
        (accelStep (33554432 + (b0 + 262144 * t)))) &&
      checkClass mask b0 idx count (t + 1)) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact Bool.or_eq_true_iff.mp hhead
    · exact checkClass_sound mask b0 idx count (t + 1) htail t' (by omega) (by omega)

private lemma checkGroups_sound (mask : ℕ) : ∀ (idx : ℕ) (gs : List ℕ),
    checkGroups mask idx gs = true →
    ∀ x ∈ gs, ∀ t < 128,
      mask.testBit ((idx + gs.idxOf x) * 128 + t) = true ∨
        dropsAux (x + 262144 * t) 25 1 (accelStep (x + 262144 * t))
          (accelStep (33554432 + (x + 262144 * t))) = true
  | _, [], _, _, hx, _, _ => by cases hx
  | idx, b0 :: bs, hchk, x, hx, t, ht => by
    change (checkClass mask b0 idx 128 0 && checkGroups mask (idx + 1) bs) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    by_cases heq : b0 = x
    · subst heq
      rw [List.idxOf_cons_self, Nat.add_zero]
      exact checkClass_sound mask b0 idx 128 0 hhead t (Nat.zero_le _) ht
    · have hx' : x ∈ bs := (List.mem_cons.mp hx).resolve_left (Ne.symm heq)
      rw [List.idxOf_cons_ne _ heq, show idx + (bs.idxOf x + 1) = (idx + 1) + bs.idxOf x by omega]
      exact checkGroups_sound mask (idx + 1) bs htail x hx' t ht

private lemma groups_ok :
    checkGroups M1 0 G1 = true ∧ checkGroups M2 0 G2 = true ∧
    checkGroups M3 0 G3 = true ∧ checkGroups M4 0 G4 = true := by
  decide +kernel

private lemma solve_group {n mask : ℕ} {gs : List ℕ}
    (hn : 1 < n) (hodd : n % 2 = 1)
    (hmem : n % 262144 ∈ gs)
    (hchk : checkGroups mask 0 gs = true)
    (hh : ∀ n' : ℕ, 1 < n' → n' % 2 = 1 → n' % 262144 ∈ gs →
      mask.testBit (gs.idxOf (n' % 262144) * 128 + n' / 262144 % 128) = true →
      ∃ k : ℕ, collatz^[k] n' < n') :
    ∃ k : ℕ, collatz^[k] n < n := by
  have ht : n / 262144 % 128 < 128 := Nat.mod_lt _ (by norm_num)
  have hres := checkGroups_sound mask 0 gs hchk (n % 262144) hmem (n / 262144 % 128) ht
  rw [Nat.zero_add] at hres
  rcases hres with hbit | hdrop
  · exact hh n hn hodd hmem hbit
  · let b := n % 262144 + 262144 * (n / 262144 % 128)
    let q := n / 33554432
    have hb_eq : b = n % 33554432 := by
      have h1 : n % 33554432 % 262144 = n % 262144 := Nat.mod_mod_of_dvd n (by norm_num)
      have h2 : n % 33554432 / 262144 = n / 262144 % 128 := by
        rw [show (33554432 : ℕ) = 262144 * 128 by norm_num]
        exact Nat.mod_mul_right_div_self n 262144 128
      dsimp [b]
      rw [← h1, ← h2, add_comm]
      exact Nat.div_add_mod (n % 33554432) 262144
    have hnq : n = 33554432 * q + b := by
      dsimp [q]
      rw [hb_eq]
      exact (Nat.div_add_mod n 33554432).symm
    obtain ⟨j, hj, hlt, hslope⟩ := dropsAux_sound b 25 1 (accelStep b) (accelStep (33554432 + b))
      rfl rfl hdrop
    let d := 2 ^ (25 - j)
    have hd : 2 ^ j * d = 33554432 := by
      dsimp [d]
      rw [← pow_add, show j + (25 - j) = 25 by omega]
      norm_num
    obtain ⟨a, ha⟩ := OMA.R_oeis_a002450_R1_H2_R1.residue_affine accelStep (fun _ => rfl) j b
    have ha' := ha d
    rw [hd] at ha'
    have had : a * d ≤ 33554432 := by omega
    have hcalc : accelStep^[j] n = a * d * q + accelStep^[j] b := by
      calc accelStep^[j] n = accelStep^[j] (2 ^ j * (d * q) + b) := by
            rw [← Nat.mul_assoc, hd, ← hnq]
        _ = a * d * q + accelStep^[j] b := by rw [ha, Nat.mul_assoc]
    obtain ⟨k, hk⟩ := OMA.R_oeis_a002450_R1_H2_R1.accelerated_iterate accelStep (fun _ => rfl) n j
    exact ⟨k, by rw [hk, hcalc]; have := Nat.mul_le_mul_right q had; omega⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 n hn hodd hmem
  rw [list_part] at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((m1 | m2) | m3) | m4
  · exact solve_group hn hodd m1 groups_ok.1 h1
  · exact solve_group hn hodd m2 groups_ok.2.1 h2
  · exact solve_group hn hodd m3 groups_ok.2.2.1 h3
  · exact solve_group hn hodd m4 groups_ok.2.2.2 h4

end OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H4_R1_H3_R1
