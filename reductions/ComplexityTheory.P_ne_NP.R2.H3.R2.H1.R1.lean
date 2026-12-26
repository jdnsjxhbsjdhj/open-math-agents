import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2

-- Credit: @Zauberio

/-!
# Karp–Lipton Theorem (1980) for Turing-Machine Advice: `Π₂ᴾ ⊄ Σ₂ᴾ` implies `NP ⊄ P/poly`

This reduction formalizes the classical Karp–Lipton theorem directly for the Turing-machine
polynomial-advice formulation of `NP ⊄ P/poly` (`OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H1`):
if every `NP` language is decided by a polynomial-time Turing machine `test (advice |u|, u)` with
polynomial-length advice `|advice m| ≤ b(m)`, then `Π₂ᴾ ⊆ Σ₂ᴾ`. Contrapositively, separating
`Π₂ᴾ` from `Σ₂ᴾ` (`H3`) establishes `R2.H3.R2.H1`.

## Proof of `main`

Assume for contradiction that every `NP` language has a polynomial-time advice decider. Take any
`L ∈ Π₂ᴾ` witnessed by `(p, R)`:
`L x = true ↔ ∀ y (|y| ≤ p |x|), ∃ z (|z| ≤ p |delimit x ++ y|), R (delimit x ++ y, z) = true`.

1. **Padded prefix-extension language `PEXT_R ∈ NP`**: On input `u = delimit v ++ delimit pre ++ pad`,
   `PEXT_R u` asks whether `∃ s, |pre ++ s| ≤ p |v| ∧ R (v, pre ++ s) = true`. By `H1`, its verifier
   lies in `P`, placing `PEXT_R ∈ NP`.
2. **Single advice string for fixed query length `M(|x|)`**: Set
   `V(X) = 2X + 1 + p(X)`, `P(X) = p(V(X))`, and `M(X) = 2 V(X) + 2 P(X) + 4`. For every `y` with
   `|y| ≤ p(|x|)` and every prefix `pre` with `|pre| ≤ p(|delimit x ++ y|)`, padding
   `delimit (delimit x ++ y) ++ delimit (pre ++ [b])` with `false` bits to length `M(|x|)` yields a
   query of exact length `M(|x|)`. Thus a single advice string `a := advice (M(|x|))` of length
   `≤ b(M(|x|))` answers every extension query for `x`.
3. **Greedy self-reduction in `Σ₂ᴾ`**: Given candidate advice `a` and universal challenge `y`, if
   `|y| ≤ p(|x|)` we iteratively extend `pre` for `p(|v|)` steps using `test (a, padQuery M v (pre ++ [true]))`
   and `test (a, padQuery M v (pre ++ [false]))`, then verify `R (v, pre)`. Soundness holds for any
   `a` since `|pre| ≤ p(|v|)`; completeness holds for `a = advice (M(|x|))` by induction on the
   number of greedy steps. By `H2`, this verifier lies in `P`, placing `L ∈ Σ₂ᴾ` and contradicting `H3`.

* `H1` (true, TM closure): the padded prefix-extension verifier for `(p, R)` is in `P`.
* `H2` (true, TM closure): the advice-driven greedy `Σ₂ᴾ` verifier for `(p, R, test)` is in `P`.
* `H3` (open core): `Π₂ᴾ ⊄ Σ₂ᴾ` — the second level of the polynomial hierarchy does not collapse.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1

open ComplexityTheory BitstringEncoding

/-- Padded prefix-extension verifier closure: given a polynomial `p` and a polynomial-time verifier
`R`, parsing `u = delimit v ++ delimit pre ++ pad`, checking `|pre ++ s| ≤ p |v|`, and evaluating
`R (v, pre ++ s)` is computable in polynomial time. -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R →
    IsPolyTime (fun us : List Bool × List Bool =>
      match undelimit us.1 with
      | none => false
      | some (v, rest) =>
        match undelimit rest with
        | none => false
        | some (pre, _) =>
          decide ((pre ++ us.2).length ≤ p.eval v.length) && R (v, pre ++ us.2))

/-- Greedy self-reduction `Σ₂ᴾ` verifier closure: given a polynomial `p` and polynomial-time
predicates `R` and `test`, unpacking `x` and candidate advice `a` from `delimit x ++ a`, checking
`|y| ≤ p |x|`, running `p |delimit x ++ y|` greedy extension steps via `test` on fixed-length
padded queries of length `M(|x|)`, and evaluating `R (delimit x ++ y, z)` preserves `IsPolyTime`. -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (R test : List Bool × List Bool → Bool),
    IsPolyTime R → IsPolyTime test →
    let Vpoly : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + p
    let Ppoly : Polynomial ℕ := p.comp Vpoly
    let Mpoly : Polynomial ℕ :=
      Polynomial.C 2 * Vpoly + Polynomial.C 2 * Ppoly + Polynomial.C 4
    let padQuery : ℕ → List Bool → List Bool → List Bool := fun M v pre =>
      let core := delimit v ++ delimit pre
      core ++ List.replicate (M - core.length) false
    let greedyRun : ℕ → ℕ → List Bool → List Bool → List Bool := fun M steps a v =>
      Nat.rec ([] : List Bool) (fun _ pre =>
        if test (a, padQuery M v (pre ++ [true])) then pre ++ [true]
        else if test (a, padQuery M v (pre ++ [false])) then pre ++ [false]
        else pre) steps
    IsPolyTime (fun uy : List Bool × List Bool =>
      match undelimit uy.1 with
      | none => false
      | some (x, a) =>
        if uy.2.length ≤ p.eval x.length then
          let v := delimit x ++ uy.2
          let M := Mpoly.eval x.length
          let z := greedyRun M (p.eval v.length) a v
          R (v, z)
        else true)

/-- `Π₂ᴾ ⊄ Σ₂ᴾ`: some language in `Π₂ᴾ` does not lie in `Σ₂ᴾ`. -/
def H3 : Prop :=
  ∃ (L : DecisionProblem) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧
    (∀ x : List Bool, L x = true ↔
      ∀ y : List Bool, y.length ≤ p.eval x.length →
        ∃ z : List Bool, z.length ≤ p.eval (delimit x ++ y).length ∧
          R (delimit x ++ y, z) = true) ∧
    ¬ ∃ (q : Polynomial ℕ) (S : List Bool × List Bool → Bool),
      IsPolyTime S ∧
      (∀ x : List Bool, L x = true ↔
        ∃ a : List Bool, a.length ≤ q.eval x.length ∧
          ∀ y : List Bool, y.length ≤ q.eval (delimit x ++ a).length →
            S (delimit x ++ a, y) = true)

lemma eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

lemma undelimit_length_le :
    ∀ (u a b : List Bool), undelimit u = some (a, b) → 2 * a.length + 1 + b.length = u.length := by
  have haux : ∀ (n : ℕ) (u a b : List Bool), u.length ≤ n →
      undelimit u = some (a, b) → 2 * a.length + 1 + b.length = u.length := by
    intro n
    induction n with
    | zero =>
      intro u a b hu h
      cases u with
      | nil => simp [undelimit] at h
      | cons _ _ => simp at hu
    | succ n ih =>
      intro u a b hu h
      cases u with
      | nil => simp [undelimit] at h
      | cons bit r =>
        cases bit with
        | false =>
          simp [undelimit] at h
          rcases h with ⟨rfl, rfl⟩
          simp; omega
        | true =>
          cases r with
          | nil => simp [undelimit] at h
          | cons c rest =>
            have h1 : undelimit (true :: c :: rest) =
                (undelimit rest).map (fun p => (c :: p.1, p.2)) := rfl
            rw [h1] at h
            cases hr : undelimit rest with
            | none => rw [hr] at h; simp at h
            | some pr =>
              rw [hr] at h
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hrec := ih rest pr.1 pr.2 (by simp at hu; omega) hr
              simp only [List.length_cons]
              omega
  exact fun u a b => haux u.length u a b (le_refl _)

lemma greedyRun_length_le (test : List Bool × List Bool → Bool) (M : ℕ) (a v : List Bool) :
    ∀ steps : ℕ,
      (Nat.rec (motive := fun _ => List Bool) ([] : List Bool) (fun _ pre =>
        let padQuery := fun pre' =>
          let core := delimit v ++ delimit pre'
          core ++ List.replicate (M - core.length) false
        if test (a, padQuery (pre ++ [true])) then pre ++ [true]
        else if test (a, padQuery (pre ++ [false])) then pre ++ [false]
        else pre) steps).length ≤ steps := by
  let step : ℕ → List Bool → List Bool := fun _ pre =>
    let padQuery := fun pre' =>
      let core := delimit v ++ delimit pre'
      core ++ List.replicate (M - core.length) false
    if test (a, padQuery (pre ++ [true])) then pre ++ [true]
    else if test (a, padQuery (pre ++ [false])) then pre ++ [false]
    else pre
  intro steps
  change (Nat.rec (motive := fun _ => List Bool) [] step steps).length ≤ steps
  induction steps with
  | zero => exact le_refl 0
  | succ k ih =>
    set prev := Nat.rec (motive := fun _ => List Bool) [] step k
    change (step k prev).length ≤ k + 1
    dsimp only [step]
    split_ifs <;> (try simp only [List.length_append, List.length_cons, List.length_nil]) <;> omega

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2.H1 := by
  classical
  intro hExt hGreedy hPi2
  by_contra hNPsub
  rcases hPi2 with ⟨L, p, R, hR, hLspec, hLnotSigma2⟩
  -- Build the padded prefix-extension language `PEXT_R ∈ NP`.
  let PEXT_R : DecisionProblem := fun u =>
    decide (match undelimit u with
      | none => False
      | some (v, rest) =>
        match undelimit rest with
        | none => False
        | some (pre, _) =>
          ∃ s : List Bool, (pre ++ s).length ≤ p.eval v.length ∧ R (v, pre ++ s) = true)
  have hPEXT_NP : PEXT_R ∈ NP := by
    let V : List Bool × List Bool → Bool := fun us =>
      match undelimit us.1 with
      | none => false
      | some (v, rest) =>
        match undelimit rest with
        | none => false
        | some (pre, _) =>
          decide ((pre ++ us.2).length ≤ p.eval v.length) && R (v, pre ++ us.2)
    refine ⟨p, V, hExt p R hR, fun u => ?_⟩
    dsimp only [PEXT_R, V]
    rw [decide_eq_true_eq]
    cases hu : undelimit u with
    | none => simp
    | some pr1 =>
      rcases pr1 with ⟨v, rest⟩
      have hv_le : v.length ≤ u.length := by
        have := undelimit_length_le u v rest hu; omega
      dsimp only
      cases hrest : undelimit rest with
      | none => simp
      | some pr2 =>
        rcases pr2 with ⟨pre, pad⟩
        dsimp only
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨s, hs_len, hRs⟩
          have hs_u : s.length ≤ p.eval u.length := by
            have h1 : s.length ≤ (pre ++ s).length := by simp
            exact (h1.trans hs_len).trans (eval_mono_nat p hv_le)
          exact ⟨s, hs_u, hs_len, hRs⟩
        · rintro ⟨s, _, hs_len, hRs⟩
          exact ⟨s, hs_len, hRs⟩
  -- Apply `NP ⊆ P/poly` (from `¬ R2.H3.R2.H1`) to `PEXT_R`.
  have hPEXT_adv : ∃ (test : List Bool × List Bool → Bool) (advice : ℕ → List Bool)
      (b : Polynomial ℕ),
      IsPolyTime test ∧ (∀ m, (advice m).length ≤ b.eval m) ∧
      ∀ u : List Bool, test (advice u.length, u) = true ↔ PEXT_R u = true := by
    by_contra hno
    exact hNPsub ⟨PEXT_R, hPEXT_NP, hno⟩
  rcases hPEXT_adv with ⟨test, advice, b, hTest, hAdvLen, hAdvSpec⟩
  -- Construct the `Σ₂ᴾ` verifier using greedy self-reduction.
  let Vpoly : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + p
  let Ppoly : Polynomial ℕ := p.comp Vpoly
  let Mpoly : Polynomial ℕ :=
    Polynomial.C 2 * Vpoly + Polynomial.C 2 * Ppoly + Polynomial.C 4
  let padQuery : ℕ → List Bool → List Bool → List Bool := fun M v pre =>
    let core := delimit v ++ delimit pre
    core ++ List.replicate (M - core.length) false
  let greedyRun : ℕ → ℕ → List Bool → List Bool → List Bool := fun M steps a v =>
    Nat.rec ([] : List Bool) (fun _ pre =>
      if test (a, padQuery M v (pre ++ [true])) then pre ++ [true]
      else if test (a, padQuery M v (pre ++ [false])) then pre ++ [false]
      else pre) steps
  let q : Polynomial ℕ := b.comp Mpoly + p
  let S : List Bool × List Bool → Bool := fun uy =>
    match undelimit uy.1 with
    | none => false
    | some (x, a) =>
      if uy.2.length ≤ p.eval x.length then
        let v := delimit x ++ uy.2
        let M := Mpoly.eval x.length
        let z := greedyRun M (p.eval v.length) a v
        R (v, z)
      else true
  apply hLnotSigma2
  refine ⟨q, S, hGreedy p R test hR hTest, fun x => ?_⟩
  rw [hLspec x]
  set M := Mpoly.eval x.length
  constructor
  · intro hAllY
    refine ⟨advice M, ?_, ?_⟩
    · have h1 : (advice M).length ≤ b.eval M := hAdvLen M
      have h2 : b.eval M ≤ q.eval x.length := by
        simp only [q, M, Polynomial.eval_add, Polynomial.eval_comp]
        omega
      exact h1.trans h2
    · intro y _
      dsimp only [S]
      rw [undelimit_delimit]
      dsimp only
      split_ifs with hy
      · set v := delimit x ++ y
        obtain ⟨z₀, hz₀_len, hRz₀⟩ := hAllY y hy
        -- Every prefix query `padQuery M v (pre ++ [bit])` for `|pre| ≤ p |v|` has exact length `M`.
        have hv_le : v.length ≤ Vpoly.eval x.length := by
          simp only [v, Vpoly, List.length_append, length_delimit, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          omega
        have hpv_le : p.eval v.length ≤ Ppoly.eval x.length := by
          simp only [Ppoly, Polynomial.eval_comp]
          exact eval_mono_nat p hv_le
        have hpad_iff : ∀ (pre : List Bool) (bit : Bool), pre.length ≤ p.eval v.length →
            (test (advice M, padQuery M v (pre ++ [bit])) = true ↔
              ∃ s : List Bool, ((pre ++ [bit]) ++ s).length ≤ p.eval v.length ∧
                R (v, (pre ++ [bit]) ++ s) = true) := by
          intro pre bit hpre
          have hcore_le : (delimit v).length + (delimit (pre ++ [bit])).length ≤ M := by
            simp only [M, Mpoly, List.length_append, length_delimit, List.length_cons,
              List.length_nil, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
            omega
          have hplen : (padQuery M v (pre ++ [bit])).length = M := by
            dsimp only [padQuery]
            simp only [List.length_append, List.length_replicate]
            omega
          have hspec := hAdvSpec (padQuery M v (pre ++ [bit]))
          rw [hplen] at hspec
          rw [hspec]
          dsimp only [PEXT_R, padQuery]
          rw [decide_eq_true_eq, List.append_assoc, undelimit_delimit]
          dsimp only
          rw [undelimit_delimit]
        -- Induction on `k ≤ p.eval v.length`: prefix stays extendable and either grows or stops at valid `z`.
        have hinv : ∀ k, k ≤ p.eval v.length →
            let pre := greedyRun M k (advice M) v
            (∃ s : List Bool, (pre ++ s).length ≤ p.eval v.length ∧ R (v, pre ++ s) = true) ∧
            (pre.length = k ∨
              (test (advice M, padQuery M v (pre ++ [true])) = false ∧
               test (advice M, padQuery M v (pre ++ [false])) = false ∧
               R (v, pre) = true)) := by
          intro k
          induction k with
          | zero =>
            intro _
            refine ⟨⟨z₀, ?_, ?_⟩, Or.inl rfl⟩
            · dsimp only [greedyRun]; simpa [v] using hz₀_len
            · dsimp only [greedyRun]; simpa [v] using hRz₀
          | succ k ih =>
            intro hk
            obtain ⟨⟨s, hs_len, hRs⟩, hdisj⟩ := ih (by omega)
            set pre := greedyRun M k (advice M) v
            have hpre_le : pre.length ≤ k := greedyRun_length_le test M (advice M) v k
            have hstep_eq : greedyRun M (k + 1) (advice M) v =
                if test (advice M, padQuery M v (pre ++ [true])) then pre ++ [true]
                else if test (advice M, padQuery M v (pre ++ [false])) then pre ++ [false]
                else pre := rfl
            dsimp only
            rw [hstep_eq]
            rcases hdisj with hlen_k | ⟨htF, hfF, hRpre⟩
            · cases ht : test (advice M, padQuery M v (pre ++ [true])) with
              | true =>
                simp only [if_true]
                refine ⟨(hpad_iff pre true (by omega)).mp ht, Or.inl ?_⟩
                simp [hlen_k]
              | false =>
                simp only [Bool.false_eq_true, if_false]
                cases hf : test (advice M, padQuery M v (pre ++ [false])) with
                | true =>
                  simp only [if_true]
                  refine ⟨(hpad_iff pre false (by omega)).mp hf, Or.inl ?_⟩
                  simp [hlen_k]
                | false =>
                  simp only [Bool.false_eq_true, if_false]
                  have hs_nil : s = [] := by
                    cases s with
                    | nil => rfl
                    | cons b s' =>
                      have hex : ∃ s'', ((pre ++ [b]) ++ s'').length ≤ p.eval v.length ∧
                          R (v, (pre ++ [b]) ++ s'') = true :=
                        ⟨s', by simpa [List.append_assoc] using hs_len,
                          by simpa [List.append_assoc] using hRs⟩
                      have htb := (hpad_iff pre b (by omega)).mpr hex
                      cases b
                      · rw [hf] at htb; cases htb
                      · rw [ht] at htb; cases htb
                  subst hs_nil
                  simp only [List.append_nil] at hRs
                  exact ⟨⟨[], by simpa using hs_len, by simpa using hRs⟩, Or.inr ⟨ht, hf, hRs⟩⟩
            · rw [htF, hfF]
              simp only [Bool.false_eq_true, if_false]
              exact ⟨⟨s, hs_len, hRs⟩, Or.inr ⟨htF, hfF, hRpre⟩⟩
        obtain ⟨⟨s, hs_len, hRs⟩, hdisj⟩ := hinv (p.eval v.length) (le_refl _)
        rcases hdisj with hlen_full | ⟨_, _, hRz⟩
        · have hs_nil : s = [] := by
            have : s.length = 0 := by simp only [List.length_append, hlen_full] at hs_len; omega
            exact List.eq_nil_of_length_eq_zero this
          simpa [hs_nil] using hRs
        · exact hRz
      · rfl
  · rintro ⟨a, _, hallY⟩ y hy
    have hyl_q : y.length ≤ q.eval (delimit x ++ a).length := by
      have hx_le : x.length ≤ (delimit x ++ a).length := by
        simp only [List.length_append, length_delimit]; omega
      have h1 : y.length ≤ p.eval (delimit x ++ a).length := hy.trans (eval_mono_nat p hx_le)
      have h2 : p.eval (delimit x ++ a).length ≤ q.eval (delimit x ++ a).length := by
        simp only [q, Polynomial.eval_add]; omega
      exact h1.trans h2
    have hSy := hallY y hyl_q
    dsimp only [S] at hSy
    rw [undelimit_delimit] at hSy
    dsimp only at hSy
    rw [if_pos hy] at hSy
    exact ⟨greedyRun M (p.eval (delimit x ++ y).length) a (delimit x ++ y),
      greedyRun_length_le test M a (delimit x ++ y) _, hSy⟩

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1
