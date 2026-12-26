import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H1_R1

/-
Write the Euler product as a quotient of two products over a list of cardinality
`m`. If its parameter is large, one factor must be small. Removing such a
factor replaces the numerator bound `U` by `2 * m * U ^ 2`. After at most
`m` removals, a binary logarithm of the resulting bound gives the assertion.

The product estimates and removal argument follow the swarm's bounded-cardinality
proof in ResidualEffectiveBound, ResidualSharpBound and ResidualClosedBound.
-/

/-- Denominator and numerator of the Euler product on a list. -/
private def denominator : List Nat → Nat
  | [] => 1
  | p :: ps => p * denominator ps

private def numerator : List Nat → Nat
  | [] => 1
  | p :: ps => (p+1) * numerator ps

private theorem numerator_pos (ps : List Nat) : 0 < numerator ps := by
  induction ps with
  | nil => decide
  | cons p ps ih => exact Nat.mul_pos (by omega) ih

private theorem denominator_le (ps : List Nat) : denominator ps ≤ numerator ps := by
  induction ps with
  | nil => exact Nat.le_refl 1
  | cons p ps ih => exact Nat.mul_le_mul (Nat.le_succ p) ih

/-- Integer form of the bound on one minus a product of factors p/(p+1). -/
private theorem product_loss (L : Nat) (ps : List Nat) (h : ∀ p ∈ ps, L ≤ p+1) :
    L * numerator ps ≤ L * denominator ps + ps.length * numerator ps := by
  induction ps with
  | nil => simp [numerator, denominator]
  | cons p ps ih =>
    have hp := h p (by simp)
    have hh := ih (fun x hx => h x (by simp [hx]))
    simp only [numerator, denominator, List.length_cons]
    calc
      L * ((p+1)*numerator ps) = p*(L*numerator ps) + L*numerator ps := by
        simp [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm]
      _ ≤ p*(L*denominator ps+ps.length*numerator ps)+(p+1)*numerator ps :=
        Nat.add_le_add (Nat.mul_le_mul_left p hh) (Nat.mul_le_mul_right _ hp)
      _ ≤ L*(p*denominator ps)+(ps.length+1)*((p+1)*numerator ps) := by
        simp [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm]
        omega

private theorem numerator_parameter_gt (D N b : Nat) (ps : List Nat) (hD : 0 < D)
    (bal : D*(b+1)*numerator ps = N*b*denominator ps) : D < N := by
  apply Nat.lt_of_not_ge
  intro hh
  have hle := Nat.mul_le_mul (Nat.mul_le_mul_right b hh) (denominator_le ps)
  have hlt : D*b*numerator ps < D*(b+1)*numerator ps :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self b) hD) (numerator_pos ps)
  omega

/-- A large parameter forces at least one small factor, even allowing repeats. -/
private theorem exists_small_factor (D N b : Nat) (ps : List Nat) (hD : 0 < D)
    (hb : 2*N < b+1) (hk : 0 < ps.length)
    (bal : D*(b+1)*numerator ps = N*b*denominator ps) :
    ∃ p ∈ ps, p+1 < 2*N*ps.length := by
  classical
  apply Classical.byContradiction
  intro hn
  have hl : ∀ p ∈ ps, 2*N*ps.length ≤ p+1 := by
    intro p hp
    exact Nat.le_of_not_gt (fun h => hn ⟨p,hp,h⟩)
  have hp := product_loss (2*N*ps.length) ps hl
  have scaled : ps.length*((2*N)*numerator ps) ≤
      ps.length*((2*N)*denominator ps + numerator ps) := by
    simpa only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hp
  have sm := Nat.le_of_mul_le_mul_left scaled hk
  have scaled' : (2*N*b)*numerator ps ≤ (2*(D*(b+1)) + b)*numerator ps := by
    calc
      _ = b*((2*N)*numerator ps) := by ac_rfl
      _ ≤ b*((2*N)*denominator ps + numerator ps) := Nat.mul_le_mul_left b sm
      _ = 2*(N*b*denominator ps) + b*numerator ps := by rw [Nat.mul_add]; ac_rfl
      _ = _ := by rw [← bal, Nat.add_mul]; ac_rfl
  have hineq := Nat.le_of_mul_le_mul_right scaled' (numerator_pos ps)
  have dn := numerator_parameter_gt D N b ps hD bal
  have lhs := Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 (show D+1 ≤ N by omega))
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at hineq lhs
  omega

/-- Remove one specified occurrence while preserving both product identities. -/
private theorem strip_factor {p : Nat} {ps : List Nat} (hp : p ∈ ps) :
    ∃ rest : List Nat, rest.length + 1 = ps.length ∧
      numerator ps = (p+1)*numerator rest ∧ denominator ps = p*denominator rest := by
  induction ps with
  | nil => cases hp
  | cons x xs ih =>
    rcases List.mem_cons.mp hp with h | h
    · subst x
      exact ⟨xs, rfl, rfl, rfl⟩
    · obtain ⟨rest, hl, hn, hd⟩ := ih h
      refine ⟨x :: rest, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · simp only [numerator, hn]; ac_rfl
      · simp only [denominator, hd]; ac_rfl

/-- With zero factors, divisibility forces the stronger bound by `N` itself. -/
private theorem empty_parameter_bound (D N b : Nat) (hD : 0 < D)
    (bal : D*(b+1) = N*b) : b+1 ≤ N := by
  rw [Nat.mul_add, Nat.mul_one] at bal
  have dn : D < N := by
    apply Nat.lt_of_not_ge
    intro h
    have le := Nat.mul_le_mul_right b h
    omega
  have le := Nat.mul_le_mul_right b (show D+1 ≤ N by omega)
  rw [Nat.add_mul, Nat.one_mul] at le
  omega

/-- After each removal the numerator bound U is replaced by 2 M U². -/
private def envelope (M : Nat) : Nat → Nat → Nat
  | 0, U => U
  | k+1, U => envelope M k (2*M*U*U)

private theorem le_envelope (M k U : Nat) (hm : 0 < M) : U ≤ envelope M k U := by
  induction k generalizing U with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    apply Nat.le_trans _ (ih (2*M*U*U))
    cases U with
    | zero => exact Nat.zero_le _
    | succ u =>
      have one : 1 ≤ 2*M := by omega
      have grow := Nat.mul_le_mul (Nat.mul_le_mul_right (u+1) one) (show 1 ≤ u+1 by omega)
      simpa only [Nat.one_mul, Nat.mul_one] using grow

/-- Uniform effective cutoff, with the same recurrence used in the exact search. -/
private theorem sharp_parameter_bound (M k U D N b : Nat) (ps : List Nat) (hD : 0 < D)
    (hlen : ps.length ≤ k) (hk : k ≤ M) (hN : N ≤ U)
    (bal : D*(b+1)*numerator ps = N*b*denominator ps) :
    b+1 ≤ 2*envelope M k U := by
  induction k generalizing U D N b ps with
  | zero =>
    have nil : ps = [] := List.length_eq_zero_iff.mp (by omega)
    subst ps
    simp only [numerator, denominator, Nat.mul_one] at bal
    have hin := empty_parameter_bound D N b hD bal
    change b + 1 ≤ 2 * U
    omega
  | succ k ih =>
    have hm : 0 < M := by omega
    by_cases small : b+1 ≤ 2*U
    · exact Nat.le_trans small (Nat.mul_le_mul_left 2 (le_envelope M (k+1) U hm))
    have big : 2*N < b+1 := by omega
    have ne : 0 < ps.length := by
      cases ps with
      | nil =>
        simp only [numerator, denominator, Nat.mul_one] at bal
        have cut := empty_parameter_bound D N b hD bal
        omega
      | cons x xs => exact Nat.zero_lt_succ _
    obtain ⟨p, hp, hpbound⟩ := exists_small_factor D N b ps hD big ne bal
    obtain ⟨rs, hl, hnum, hden⟩ := strip_factor hp
    have fac := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hN) (Nat.le_trans hlen hk)
    have hle : p ≤ 2*U*M := by omega
    have numerator_bound : N*p ≤ 2*M*U*U := by
      calc
        _ ≤ U*(2*U*M) := Nat.mul_le_mul hN hle
        _ = _ := by ac_rfl
    apply ih (2*M*U*U) (D*(p+1)) (N*p) b rs (Nat.mul_pos hD (by omega))
      (by omega) (by omega) numerator_bound
    rw [hnum, hden] at bal
    calc
      _ = D*(b+1)*((p+1)*numerator rs) := by ac_rfl
      _ = N*b*(p*denominator rs) := bal
      _ = _ := by ac_rfl

/-- Closed form avoiding natural-number subtraction in the power of 2 M. -/
private theorem scaled_envelope (M k U : Nat) :
    2*M*envelope M k U = (2*M*U)^(2^k) := by
  induction k generalizing U with
  | zero => simp [envelope]
  | succ k ih =>
    rw [envelope, ih]
    have step : 2*M*(2*M*U*U) = (2*M*U)^2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl
    rw [step, ← Nat.pow_mul, Nat.pow_succ]
    congr 1
    omega

/-- Division-free closed upper bound in terms of the fixed numerator and slot count. -/
private theorem closed_parameter_bound (M D N b : Nat) (ps : List Nat) (hD : 0 < D)
    (hlen : ps.length ≤ M) (bal : D*(b+1)*numerator ps = N*b*denominator ps) :
    M*(b+1) ≤ (2*M*N)^(2^M) := by
  have hb := sharp_parameter_bound M M N D N b ps hD hlen (Nat.le_refl _) (Nat.le_refl _) bal
  calc
    _ ≤ M*(2*envelope M M N) := Nat.mul_le_mul_left M hb
    _ = 2*M*envelope M M N := by ac_rfl
    _ = _ := scaled_envelope M M N

/-- List representation preserving the cardinality and both Euler products. -/
private theorem list_realization (S : Finset ℕ) : ∃ ps : List ℕ,
    ps.length = S.card ∧ denominator ps = ∏ p ∈ S, p ∧
    numerator ps = ∏ p ∈ S, (1+p) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp [denominator], by simp [numerator]⟩
  | @insert p S hp ih =>
    obtain ⟨ps,hlen,hden,hnum⟩ := ih
    refine ⟨p :: ps, ?_, ?_, ?_⟩
    · simp [hp, hlen]
    · simp [hp, denominator, hden]
    · simp [hp, numerator, hnum, Nat.add_comm]

/-- Taking a binary logarithm of the closed bounded-support estimate. -/
private theorem exponent_bound {m N a : Nat} (hm : 0 < m) (hN : 0 < N)
    (bound : m * (2 ^ a + 1) ≤ (2 * m * N) ^ (2 ^ m)) :
    a + 1 ≤ 2^m * (m.log2 + N.log2 + 3) := by
  have left : 2^a < (2*m*N)^(2^m) := by
    have h := Nat.mul_le_mul_right (2^a+1) (show 1 ≤ m from hm)
    rw [Nat.one_mul] at h
    omega
  have mhi : m ≤ 2^(m.log2+1) :=
    Nat.le_of_lt ((Nat.log2_lt (by omega)).1 (Nat.lt_succ_self _))
  have nhi : N ≤ 2^(N.log2+1) :=
    Nat.le_of_lt ((Nat.log2_lt (by omega)).1 (Nat.lt_succ_self _))
  have coeff : 2*m*N ≤ 2^(m.log2+N.log2+3) := by
    calc
      2*m*N ≤ 2 * 2^(m.log2+1) * 2^(N.log2+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 mhi) nhi
      _ = 2^((m.log2+1)+(N.log2+1)+1) := by
        rw [Nat.pow_succ 2 ((m.log2+1)+(N.log2+1)), Nat.pow_add 2 (m.log2+1) (N.log2+1)]
        ac_rfl
      _ = _ := by congr 1; omega
  have upper := Nat.pow_le_pow_left coeff (2^m)
  have lift := Nat.lt_of_lt_of_le left upper
  rw [← Nat.pow_mul, Nat.mul_comm (m.log2+N.log2+3)] at lift
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lift

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H1_R1.H1 := by
  intro N k₀ a S hN hk ha hm bal
  obtain ⟨ps, hlen, hd, hn⟩ := list_realization S
  apply exponent_bound hm hN
  apply closed_parameter_bound S.card (2 ^ (k₀ - 1)) N (2 ^ a) ps
    (Nat.pow_pos (by decide)) hlen.le
  have he : k₀ - 1 + (a + 1 - k₀) = a := by omega
  rw [hd, hn, Nat.mul_assoc, bal]
  calc
    _ = (2 ^ (k₀ - 1) * 2 ^ (a + 1 - k₀)) * N * (∏ p ∈ S, p) := by ac_rfl
    _ = _ := by rw [← Nat.pow_add, he]; ac_rfl
