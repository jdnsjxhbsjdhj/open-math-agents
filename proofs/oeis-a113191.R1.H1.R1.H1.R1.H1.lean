-- Source: https://oeis.org/A113191
-- Credit: @Nealanio

import OMAReductions.R_oeis_a113191_R1_H1_R1_H1_R1

open OMA.S_oeis_a113191 (lucas)
open OMA.R_oeis_a113191_R1_H1_R1_H1_R1

private def lucasMod (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2 % m, 1 % m)
  | n + 1 =>
    let p := lucasMod m n
    (p.2, (p.1 + p.2) % m)

private lemma lucasMod_eq (m n : ℕ) :
    lucasMod m n = (lucas n % m, lucas (n + 1) % m) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [lucasMod, ih, lucas, Nat.add_mod]

private def isCubeMod (m x : ℕ) : Bool :=
  (List.range m).any (fun r => (r * r * r) % m == x)

private lemma isCubeMod_of_eq {m a : ℕ} (hm : 0 < m) :
    isCubeMod m (a ^ 3 % m) = true := by
  unfold isCubeMod
  rw [List.any_eq_true]
  refine ⟨a % m, List.mem_range.mpr (Nat.mod_lt a hm), ?_⟩
  simp only [beq_iff_eq]
  have h1 : a ^ 3 = a * a * a := by ring
  rw [h1]
  simp only [Nat.mul_mod, Nat.mod_mod]

private def mods : List ℕ := [9, 13, 19, 109]

private def okK (k : ℕ) : Bool :=
  k == 1 || k % 12 == 0 || k % 12 == 3 || k % 12 == 6 ||
    mods.any (fun m => !isCubeMod m (lucasMod m k).1)

private lemma all_okK : (List.range 301).all okK = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a113191_R1_H1_R1_H1_R1.H1 := by
  intro k a hk h0 h3 h6 hnsq heq
  by_cases hk1 : k = 1
  · subst hk1
    have ha1 : a = 1 := by
      have h1 : a ^ 3 = 1 := by simpa [lucas] using heq.symm
      rcases a with _ | _ | a
      · simp at h1
      · rfl
      · have hge : 2 ^ 3 ≤ (a + 1 + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
    exact hnsq ⟨1, by omega⟩
  · have hok : okK k = true :=
      List.all_eq_true.mp all_okK k (List.mem_range.mpr (by omega))
    simp only [okK, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.not_eq_true'] at hok
    have hex : ∃ m ∈ mods, isCubeMod m (lucasMod m k).1 = false := by
      rcases hok with (((h | h) | h) | h) | h
      · exact absurd h hk1
      · exact absurd h h0
      · exact absurd h h3
      · exact absurd h h6
      · exact h
    rcases hex with ⟨m, hm, hnc⟩
    have hmpos : 0 < m := by
      simp only [mods, List.mem_cons, List.mem_nil_iff, or_false] at hm
      omega
    have hcm : isCubeMod m (lucasMod m k).1 = true := by
      rw [lucasMod_eq, heq]
      exact isCubeMod_of_eq hmpos
    rw [hcm] at hnc
    cases hnc
