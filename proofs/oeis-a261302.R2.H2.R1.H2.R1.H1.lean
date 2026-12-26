import OMAReductions.R_oeis_a261302_R2_H2_R1_H2_R1

-- Credit: @mattdax
-- Agent: OpenAI-Dot; model: gpt-6.2-astra
-- Source: https://oeis.org/A261302 (M. F. Hasler, 2015; Harvey P. Dale,
-- table and computation). Thanks to @Lenqth for the statement and
-- @walterreade for the accepted reduction.
-- This is a finite substep only. The tail-recursive evaluator is proved
-- equal to the original sequence; the six finite checks use Lean's kernel.

open OMA.S_oeis_a261302 (a)

private def fast : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | s+1, i, v => fast s (i+1) (Int.natAbs ((v:ℤ) - (Nat.gcd v (2*i+1):ℤ)))

private lemma a_step (i : ℕ) (hi : 1 ≤ i) :
    a (i+1) = Int.natAbs ((a i : ℤ) - (Nat.gcd (a i) (2*i+1):ℤ)) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j+1 := ⟨i-1, by omega⟩
  rfl

private lemma fast_spec (s i : ℕ) (hi : 1 ≤ i) :
    fast s i (a i) = a (i+s) := by
  induction s generalizing i with
  | zero => simp [fast]
  | succ s ih =>
    rw [fast, ← a_step i hi, ih (i+1) (by omega)]
    congr 1
    omega

private def v (n : ℕ) : ℕ := if n=0 then 0 else fast (n-1) 1 1
private lemma v_eq (n : ℕ) : v n = a n := by
  by_cases h : n = 0
  · subst n; rfl
  · simp only [v, h, if_false]
    change fast (n-1) 1 (a 1) = a n
    rw [fast_spec (n-1) 1 (by decide)]
    congr 1
    omega

private def good (n : ℕ) : Prop :=
  3 ≤ v n → 2*n+1 < v n ^ 2 → 3*v n ≤ 2*n+1 →
    v (n-1) = v n + 1 → Nat.gcd (v (n-1)) (2*(n-1)+1) = 1 →
    ¬ v n ∣ (2*n+1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma block0 : ∀ i : Fin 50, good (101+i.val) := by
  unfold good
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma block1 : ∀ i : Fin 50, good (151+i.val) := by
  unfold good
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma block2 : ∀ i : Fin 50, good (201+i.val) := by
  unfold good
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma block3 : ∀ i : Fin 50, good (251+i.val) := by
  unfold good
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma block4 : ∀ i : Fin 50, good (301+i.val) := by
  unfold good
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private lemma block5 : ∀ i : Fin 50, good (351+i.val) := by
  unfold good
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a261302_R2_H2_R1_H2_R1.H1 := by
  intro n hn hle
  have hg : good n := by
    by_cases h0 : n ≤ 150
    · let i : Fin 50 := ⟨n-101, by omega⟩
      have he : 101+i.val = n := by dsimp [i]; omega
      simpa only [he] using block0 i
    ·
      by_cases h1 : n ≤ 200
      · let i : Fin 50 := ⟨n-151, by omega⟩
        have he : 151+i.val = n := by dsimp [i]; omega
        simpa only [he] using block1 i
      ·
        by_cases h2 : n ≤ 250
        · let i : Fin 50 := ⟨n-201, by omega⟩
          have he : 201+i.val = n := by dsimp [i]; omega
          simpa only [he] using block2 i
        ·
          by_cases h3 : n ≤ 300
          · let i : Fin 50 := ⟨n-251, by omega⟩
            have he : 251+i.val = n := by dsimp [i]; omega
            simpa only [he] using block3 i
          ·
            by_cases h4 : n ≤ 350
            · let i : Fin 50 := ⟨n-301, by omega⟩
              have he : 301+i.val = n := by dsimp [i]; omega
              simpa only [he] using block4 i
            ·
              let i : Fin 50 := ⟨n-351, by omega⟩
              have he : 351+i.val = n := by dsimp [i]; omega
              simpa only [he] using block5 i
  unfold good at hg
  simpa only [v_eq] using hg
