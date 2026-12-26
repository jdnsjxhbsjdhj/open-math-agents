import OMAReductions.R_oeis_a234308_R1_H2_R1_H2_R1

-- Step oeis-a234308.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a234308.R1.H2.R1.H2.R1
-- Credit: @k-karthik-pai
-- Source: https://oeis.org/A234308 (part ii)
-- Source: https://lefttosolve.com/r/133756#reductions/oeis-a234308.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/362267 (packed certificate)

namespace OMA.TotientTwins234308

/-- Peel off one least prime factor per step, retaining its full
contribution exactly when the remaining quotient contains it again. -/
private def phiAux (fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ recPhi n =>
      if n ≤ 1 then n else
        let p := n.minFac
        let q := n / p
        (if p ∣ q then p else p-1) * recPhi q) fuel

private theorem phiAux_eq (fuel n : ℕ) (h : n < fuel) : phiAux fuel n = n.totient := by
  induction fuel generalizing n with
  | zero => omega
  | succ f ih =>
    change (if n ≤ 1 then n else
      (if n.minFac ∣ n / n.minFac then n.minFac else n.minFac - 1) *
        phiAux f (n / n.minFac)) = n.totient
    split
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;> simp
    · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have lt := Nat.div_lt_self (show 0 < n by omega) hp.one_lt
      have eq := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      rw [ih _ (by omega)]
      split
      · rename_i hd
        rw [← Nat.totient_mul_of_prime_of_dvd hp hd, eq]
      · rename_i hd
        rw [← Nat.totient_mul_of_prime_of_not_dvd hp hd, eq]

private def phi (n : ℕ) := phiAux (n+1) n

private theorem phi_eq (n : ℕ) : phi n = Nat.totient n :=
  phiAux_eq _ _ (Nat.lt_succ_self n)

private theorem phi_square (k : ℕ) (hk : 0 < k) :
    Nat.totient (k^2) = k * Nat.totient k := by
  have e := Nat.totient_gcd_mul_totient_mul k k
  rw [Nat.gcd_self] at e
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hk)
  rw [sq, e]
  ring

private def primeTest (p : ℕ) : Bool := decide (2 ≤ p ∧ p.minFac = p)
private def twin (c : ℕ) := primeTest (c-1) && primeTest (c+1)

private theorem twin_iff (c : ℕ) : twin c = true ↔ (c-1).Prime ∧ (c+1).Prime := by
  simp only [twin, primeTest, Bool.and_eq_true, decide_eq_true_eq, Nat.prime_def_minFac]

/- Field n-36 holds two nine-bit witnesses k and j. The first uses
φ(k²) = k φ(k), the second uses φ(j)². -/
private def table : ℕ :=
  0x2008060513008140a028240c0503008080c0108404010080484100a81c36060801412060c8100e020f0285c020107c02020f01a6a020c4d836022301c0c0201014020101818040a008041e083301e24040104c02014b03424041c0402403010240201108241c02010100201048195006010a802010388c18020100c040100804100a03810101d028a812030100c040100804080f0182c040a008041c06070181810114101402048081007038c80e0a028181e030600c040a0080424ee040a00a020a0080a061501c18020800c140601018020103828180202808141e0480c040f00804181e02808140f0100c04010080418140280814020480c04030080402010182c0405008040401008040c09040500806018080a110101c02010432c0405008040a0a6300c0c080881c0822010180401008041028038081c020108802010200c04be008040201018100407008040c0c03808042a008040201170308c080581c2c22030091403020180c0c012b002010180824090401c0a0a0581c0a042d0240c024d0180c0501860081201808080701808040500804040c0080402010280c040c008040428008040c0c05008083c0181c0e030102c02010301424030102002010100c0201018301c060708c0c070484c0802018180466008040403008040a080500824030104c02013903408020183c24030100c02010103402020200c06120182428160100c02010200c060c0101c04010080424030103c02010102402010103002010900ca80c04828040400804244e0300c3c080300806040203006060113802010492c8c020102002010482c54060300c201202018060c0300c4806020080402008040201150580c041c00808030180c04040080418030782c140901030020103810181c0281414060100c04010080408180180c0406008040406008041005

private def left (n : ℕ) := (table >>> (18*(n-36))) % 512
private def right (n : ℕ) := (table >>> (18*(n-36)+9)) % 512

private def check (n : ℕ) : Bool :=
  let k := left n
  let j := right n
  decide (0 < k ∧ k < n ∧ 0 < j ∧ j < n) &&
    twin (k * phi k * phi (n-k)) && twin (phi j ^ 2 * phi (n-j))

private def block (lo : ℕ) := (List.range' lo 100).all check

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem first : block 36 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem second : block 136 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem third : block 236 = true := by decide +kernel

private theorem extract {lo : ℕ} (b : block lo = true) (n : ℕ)
    (l : lo ≤ n) (u : n < lo+100) : check n = true :=
  List.all_eq_true.mp b n (List.mem_range'.mpr ⟨n-lo,by omega,by omega⟩)

private theorem valid (n : ℕ) (l : 35 < n) (u : n ≤ 335) : check n = true := by
  by_cases a : n < 136
  · exact extract first n (by omega) a
  by_cases b : n < 236
  · exact extract second n (by omega) b
  exact extract third n (by omega) (by omega)

theorem witnesses : OMA.R_oeis_a234308_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  have h := valid n lo hi
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,twin_iff,phi_eq] at h
  obtain ⟨⟨⟨kl,ku,jl,ju⟩,kt⟩,jt⟩ := h
  exact ⟨⟨left n,kl,ku,by rwa [phi_square _ kl]⟩,⟨right n,jl,ju,jt⟩⟩

end OMA.TotientTwins234308

theorem OMA.solution : OMA.R_oeis_a234308_R1_H2_R1_H2_R1.H1 :=
  OMA.TotientTwins234308.witnesses
