import OMAReductions.R_wpc_omv_conjecture_R1_H2_R1

-- Step wpc-omv-conjecture.R1.H2.R1.H1: hypothesis H1 of reduction wpc-omv-conjecture.R1.H2.R1
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wpc-omv-conjecture.R2.H1.lean

/-!
# Strict Super-Quadratic Lower Bound (`T n ≥ n ^ 2 + n + 1`) for Online Boolean Matrix–Vector Multiplication

Proves `OMA.R_wpc_omv_conjecture_R1_H2_R1.H1`: no randomized `OnlineWordRAM` algorithm solves OMv
with probability at least `2 / 3` in total time `T n ≤ n ^ 2` for all sufficiently large `n`.

Adapts the output-buffer Hamming distance argument from `proofs/wpc-omv-conjecture.R2.H1.lean`
by additionally accounting for the halt transition: each phase begins with `halted = false` and
must end with `halted = true`, and transitioning `halted` from `false` to `true` in `step`
occurs only via `.halt` or `¬ (st.pc < alg.progLen)`, neither of which alters `outBuf`. Thus
each halting phase consumes at least `hamming + 1` steps, yielding `n ^ 2 + n + 1 ≤ T n` across
preprocessing and `n` alternating rounds on the identity matrix, contradicting `T n ≤ n ^ 2` at
`n = max N₀ 1`.
-/

open OMA.S_wpc_omv_conjecture

namespace OMA.P_wpc_omv_conjecture_R1_H2_R1_H1

/-- Hamming distance between two output buffers restricted to `Fin n`. -/
private def hamming (n : ℕ) (f g : ℕ → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => f i.val ≠ g i.val).card

private lemma hamming_self (n : ℕ) (f : ℕ → Bool) : hamming n f f = 0 := by
  simp [hamming]

private lemma hamming_triangle (n : ℕ) (f g h : ℕ → Bool) :
    hamming n f h ≤ hamming n f g + hamming n g h := by
  unfold hamming
  have hsub :
      (Finset.univ.filter fun i : Fin n => f i.val ≠ h i.val) ⊆
      (Finset.univ.filter fun i : Fin n => f i.val ≠ g i.val) ∪
      (Finset.univ.filter fun i : Fin n => g i.val ≠ h i.val) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_cases hfg : f i.val = g i.val
    · right
      rwa [← hfg]
    · left
      exact hfg
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private lemma hamming_update_le_one (n : ℕ) (f : ℕ → Bool) (a : ℕ) (b : Bool) :
    hamming n f (Function.update f a b) ≤ 1 := by
  unfold hamming
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  have hia : i.val = a := by
    by_contra hne
    exact hi (by simp [Function.update_of_ne hne])
  have hja : j.val = a := by
    by_contra hne
    exact hj (by simp [Function.update_of_ne hne])
  exact Fin.ext (hia.trans hja.symm)

private lemma step_hamming_halted (alg : OnlineWordRAM) (w n : ℕ)
    (M : Matrix (Fin n) (Fin n) Bool) (vOpt : Option (Fin n → Bool))
    (rand : ℕ → Bool) (st : State alg.numRegs) (hh : st.halted = false) :
    hamming n st.outBuf (step alg w n M vOpt rand st).outBuf +
      (if (step alg w n M vOpt rand st).halted = true then 1 else 0) ≤ 1 := by
  by_cases hpc : st.pc < alg.progLen
  · simp only [step, hh, Bool.false_eq_true, ↓reduceIte, hpc, ↓reduceDIte]
    cases alg.prog ⟨st.pc, hpc⟩ with
    | writeOut idx val =>
      simpa [hh] using hamming_update_le_one n st.outBuf (st.reg idx) (decide (st.reg val ≠ 0))
    | halt =>
      simp [hamming_self]
    | _ =>
      simp [hamming_self]
  · simp [step, hh, hpc, hamming_self]

private lemma runPhase_hamming_halted (alg : OnlineWordRAM) (w n : ℕ)
    (M : Matrix (Fin n) (Fin n) Bool) (vOpt : Option (Fin n → Bool)) (rand : ℕ → Bool) :
    ∀ (budget : ℕ) (st : State alg.numRegs),
      (runPhase alg w n M vOpt rand budget st).2 ≤ budget ∧
      hamming n st.outBuf (runPhase alg w n M vOpt rand budget st).1.outBuf +
        (if st.halted = false ∧ (runPhase alg w n M vOpt rand budget st).1.halted = true
         then 1 else 0) ≤
        budget - (runPhase alg w n M vOpt rand budget st).2
  | 0, st => by
    simp [runPhase, hamming_self]
  | budget + 1, st => by
    by_cases hhalt : st.halted = true
    · simp [runPhase, hhalt, hamming_self]
    · have hh : st.halted = false := Bool.eq_false_iff.mpr hhalt
      simp only [runPhase, hhalt, ↓reduceIte]
      set st' := step alg w n M vOpt rand st
      set res := runPhase alg w n M vOpt rand budget st'
      obtain ⟨hrem, hham⟩ := runPhase_hamming_halted alg w n M vOpt rand budget st'
      have hstep := step_hamming_halted alg w n M vOpt rand st hh
      have htri := hamming_triangle n st.outBuf st'.outBuf res.1.outBuf
      change res.2 ≤ budget at hrem
      change hamming n st'.outBuf res.1.outBuf +
        (if st'.halted = false ∧ res.1.halted = true then 1 else 0) ≤ budget - res.2 at hham
      change hamming n st.outBuf st'.outBuf + (if st'.halted = true then 1 else 0) ≤ 1 at hstep
      cases hst' : st'.halted <;> cases hres : res.1.halted <;> simp_all <;> omega

/-- The `n × n` Boolean identity matrix. -/
private def idMat (n : ℕ) : Matrix (Fin n) (Fin n) Bool :=
  fun i j => decide (i = j)

private lemma boolMatVec_idMat {n : ℕ} (v : Fin n → Bool) :
    boolMatVec (idMat n) v = v := by
  funext i
  simp [boolMatVec, idMat]

/-- Alternating constant query vectors: all `true` on even rounds, all `false` on odd rounds. -/
private def altVecs (n : ℕ) : Fin n → Fin n → Bool :=
  fun r _ => decide (r.val % 2 = 0)

private lemma hamming_const_eq_zero {n : ℕ} (b : Bool) (g : ℕ → Bool)
    (h : ∀ i : Fin n, g i.val = b) :
    hamming n (fun _ => b) g = 0 := by
  unfold hamming
  have hempty : (Finset.univ.filter fun i : Fin n => b ≠ g i.val) = ∅ := by
    ext i
    simp [h i]
  simp [hempty]

private lemma hamming_const_ne_eq {n : ℕ} (b c : Bool) (hbc : b ≠ c) (g : ℕ → Bool)
    (h : ∀ i : Fin n, g i.val = c) :
    hamming n (fun _ => b) g = n := by
  unfold hamming
  have hall : (Finset.univ.filter fun i : Fin n => b ≠ g i.val) = Finset.univ := by
    ext i
    simp [h i, hbc]
  simp [hall]

private lemma runRounds_budget_bound (alg : OnlineWordRAM) (w n : ℕ) (rand : ℕ → Bool) :
    ∀ (k : ℕ) (hk : k ≤ n) (st : State alg.numRegs) (budget : ℕ),
      runRounds alg w n (idMat n) (altVecs n) rand k hk st budget = true →
      k * (n + 1) ≤ budget + hamming n (fun _ => decide ((n - k) % 2 = 1)) st.outBuf
  | 0, _, _, _, _ => by
    simp
  | k + 1, hk, st, budget, hrun => by
    dsimp only [runRounds] at hrun
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrun
    rcases hrun with ⟨⟨hHalted, hOut⟩, hNext⟩
    let r : Fin n := ⟨n - (k + 1), by omega⟩
    let stStart : State alg.numRegs := { st with pc := alg.roundEntry, halted := false }
    set res := runPhase alg w n (idMat n) (some (altVecs n r)) rand budget stStart
    have hOutVal : ∀ i : Fin n, res.1.outBuf i.val = decide ((n - (k + 1)) % 2 = 0) := by
      intro i
      have hi := congr_fun hOut i
      rw [boolMatVec_idMat] at hi
      exact hi
    have hne : decide ((n - (k + 1)) % 2 = 1) ≠ decide ((n - (k + 1)) % 2 = 0) := by
      intro h
      simp only [decide_eq_decide] at h
      omega
    have hham_full :
        hamming n (fun _ => decide ((n - (k + 1)) % 2 = 1)) res.1.outBuf = n :=
      hamming_const_ne_eq _ _ hne _ hOutVal
    have hmod : decide ((n - k) % 2 = 1) = decide ((n - (k + 1)) % 2 = 0) := by
      simp only [decide_eq_decide]
      omega
    have hham_zero :
        hamming n (fun _ => decide ((n - k) % 2 = 1)) res.1.outBuf = 0 :=
      hamming_const_eq_zero _ _ (fun i => by rw [hOutVal i, hmod])
    have hIH := runRounds_budget_bound alg w n rand k (by omega) res.1 res.2 hNext
    rw [hham_zero, add_zero] at hIH
    obtain ⟨hrem, hphase⟩ :=
      runPhase_hamming_halted alg w n (idMat n) (some (altVecs n r)) rand budget stStart
    change res.2 ≤ budget at hrem
    change hamming n st.outBuf res.1.outBuf +
      (if stStart.halted = false ∧ res.1.halted = true then 1 else 0) ≤ budget - res.2 at hphase
    have hStartH : stStart.halted = false := rfl
    have hResH : res.1.halted = true := hHalted
    simp only [hStartH, hResH, and_self, ↓reduceIte] at hphase
    have htri :=
      hamming_triangle n (fun _ => decide ((n - (k + 1)) % 2 = 1)) st.outBuf res.1.outBuf
    rw [hham_full] at htri
    have hsucc : (k + 1) * (n + 1) = k * (n + 1) + (n + 1) := by ring
    omega

private lemma succeeds_budget_gt_sq (alg : OnlineWordRAM) {n budget : ℕ}
    (r : Fin budget → Bool)
    (hsuc : OMA.S_wpc_omv_conjecture.succeeds alg (idMat n) (altVecs n) budget r = true) :
    n ^ 2 + n + 1 ≤ budget := by
  unfold OMA.S_wpc_omv_conjecture.succeeds at hsuc
  dsimp only at hsuc
  set w := alg.wordMult * (Nat.log2 n + 1)
  set rand : ℕ → Bool := fun k => if hk : k < budget then r ⟨k, hk⟩ else false
  set prep := runPhase alg w n (idMat n) none rand budget (initState alg w n)
  simp only [Bool.and_eq_true] at hsuc
  rcases hsuc with ⟨hPrepHalted, hrounds⟩
  have hrb := runRounds_budget_bound alg w n rand n le_rfl prep.1 prep.2 hrounds
  obtain ⟨hrem, hphase⟩ :=
    runPhase_hamming_halted alg w n (idMat n) none rand budget (initState alg w n)
  change prep.2 ≤ budget at hrem
  change hamming n (fun _ => false) prep.1.outBuf +
    (if (initState alg w n).halted = false ∧ prep.1.halted = true then 1 else 0) ≤
    budget - prep.2 at hphase
  have hInitH : (initState alg w n).halted = false := rfl
  have hPrepH : prep.1.halted = true := hPrepHalted
  simp only [hInitH, hPrepH, and_self, ↓reduceIte] at hphase
  have hzero : (fun _ : ℕ => decide ((n - n) % 2 = 1)) = (fun _ : ℕ => false) := by
    funext _
    simp
  rw [hzero] at hrb
  have hsq : n ^ 2 + n = n * (n + 1) := by ring
  omega

end OMA.P_wpc_omv_conjecture_R1_H2_R1_H1

/-- Solution to `OMA.R_wpc_omv_conjecture_R1_H2_R1.H1`: no `OnlineWordRAM` solves OMv in time
`T n ≤ n ^ 2` for all sufficiently large `n`. -/
theorem OMA.solution : OMA.R_wpc_omv_conjecture_R1_H2_R1.H1 := by
  rintro ⟨alg, T, N₀, hT, hSolves⟩
  let n : ℕ := max N₀ 1
  have hn_pos : 0 < n := by omega
  have hn_ge : N₀ ≤ n := le_max_left N₀ 1
  have hprob := hSolves n hn_pos
    (OMA.P_wpc_omv_conjecture_R1_H2_R1_H1.idMat n)
    (OMA.P_wpc_omv_conjecture_R1_H2_R1_H1.altVecs n)
  have hpos_pow : 0 < 2 ^ (T n) := Nat.pos_of_ne_zero (by positivity)
  have hcard_pos :
      0 < (Finset.univ.filter fun r : Fin (T n) → Bool =>
        OMA.S_wpc_omv_conjecture.succeeds alg
          (OMA.P_wpc_omv_conjecture_R1_H2_R1_H1.idMat n)
          (OMA.P_wpc_omv_conjecture_R1_H2_R1_H1.altVecs n) (T n) r = true).card := by
    omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hcard_pos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
  have hlb := OMA.P_wpc_omv_conjecture_R1_H2_R1_H1.succeeds_budget_gt_sq alg r hr
  have hub := hT n hn_ge
  omega
