import OMAReductions.R_Kurepa_kurepa_conjecture_R1_H2_R1_H1_R1_H2_R1

-- Step Kurepa.kurepa_conjecture.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Kurepa.kurepa_conjecture.R1.H2.R1.H1.R1.H2.R1
-- Credit: @mattdax
-- H1 := ∀ p : ℕ, 50000 < p → p ≤ 51000 → p.Prime → p % 4 = 1 →     ∃ D : ℕ → ZMod p, D 0 = 1 ∧       (∀ n : ℕ, D (n + 1) = ((n + 1 : ℕ) : ZMod p) * D n + (-1 : ZMod p) ^ (n + 1)) ∧       D (p - 1) ≠ 0

/-!
Pair consecutive updates of the derangement recurrence, so the only
negative term is a constant. Adding a common multiple of the moduli
allows us to use natural arithmetic for the whole computation.
A single pass covers the full range. The terminal test verifies both
that each prime divides the chosen modulus and that its residue is nonzero.
-/

namespace KurepaWindow

private def D (p : ℕ) : ℕ → ZMod p
  | 0 => 1
  | n + 1 => ((n + 1 : ℕ) : ZMod p) * D p n + (-1 : ZMod p) ^ (n + 1)

private theorem pair (p a : ℕ) :
    D p (2*(a+1)) = (2*(a : ZMod p)+1)*((2*(a : ZMod p)+2)*D p (2*a)-1) := by
  have he : (-1 : ZMod p) ^ (2*a) = 1 := by rw [pow_mul]; simp
  rw [show 2*(a+1) = 2*a + 1 + 1 by omega, D, D]
  simp only [pow_succ,he]
  push_cast
  ring

private def modulus : ℕ := 38021164600874183906250591601679691713941618561852969322625381423321700574484249276421066450587854525620897208643889038699009591441638070379492808902080346419751248662923645097503859379478447721228438115961586389370968422036853051484736777938613704630986742428434724180958568204941196749600552440060134255092300470739573776066085695319412741032312375739859378335166054188765099082274398049975078186815770485818326750833

private def step (a x : ℕ) : ℕ :=
  ((2*a+1)*((2*a+2)*x+(modulus-1))) % modulus

private theorem cast_step {p : ℕ} (hp : p ∣ modulus) (a x : ℕ) :
    (step a x : ZMod p) = (2*(a : ZMod p)+1)*((2*(a : ZMod p)+2)*(x : ZMod p)-1) := by
  have hz := (ZMod.natCast_eq_zero_iff modulus p).mpr hp
  have rem (n : ℕ) : ((n % modulus : ℕ) : ZMod p) = (n : ZMod p) := by
    have eq := congrArg (fun v : ℕ => (v : ZMod p)) (Nat.mod_add_div n modulus)
    simpa only [Nat.cast_add,Nat.cast_mul,hz,zero_mul,add_zero] using eq
  unfold step
  rw [rem, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by decide : 1 ≤ modulus), hz]
  push_cast
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/81182 (via LTS Wiki)
-- Credit: @wispiANt for the single-pass proof pattern in the preceding Kurepa range.
-- Here the state is the even derangement residue, not the sum of factorials.

-- For every odd composite in the interval give one proper divisor.
-- The test checks divisibility and both inequalities. No primality oracle is needed.
private def smallFactorBlock (i : ℕ) : ℕ :=
  cond (Nat.blt i 256)
    (cond (Nat.blt i 128)
      (0x5031f6d03052f03070b03bf0003000503000d030595031700033d1103070503351f03050703130003830b030d05036700030500030b0003290703b505030000030500030017030700035905030007030500030d00030b3d03000503070003050d03710703000003000503a30b030500030713030000030b05030d2b03051f03)
      (0x3351103000b03000503071d030513030b07031129036d0503000003050d03073d034900031f05031dd3030500037f00030b00030705030d6503050703290003005303000503110b030500030025032b07030b0503004703050003003b03070003430503000703050b03b30d031300030005030789030500031107030000031d))
    (cond (Nat.blt i 384)
      (0x50317c103050003131f030700037105036107030500034329030d1103000503070b0305a303ad0703003b030b0503001703051d0307b303250003000503594f03050b03c5000317df030705030b0d030507030013030000030005030025030567033d0b033b07030d0503000003050003006103070d030005031307030500)
      (0xd03050003004303110703130503000003050b038300030700030d05030b0703051f03007f03000d033b0503070003056d0317070300000397050311530305000307000313b503000503d30003050d03001d03000b030705030059030507030b17036525034f05030d0003052b03110003000703))

private def smallFactor (i : ℕ) : ℕ :=
  (smallFactorBlock i >>> (8 * (i % 128))) % 256

private def good (p x : ℕ) : Bool :=
  let r := smallFactor ((p-50001)/2)
  Nat.ble p 50000 || decide ((2 ≤ r ∧ r < p ∧ r ∣ p) ∨ (p ∣ modulus ∧ x % p ≠ 0))

private def loop : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, a, x => good (2*a+1) x && loop k (a+1) (step a x)

/-- Propagate divisibility of the common modulus back from the terminal
check, then use it to interpret all previous steps in the correct ring. -/
private theorem loop_spec (k : ℕ) :
    ∀ a x p : ℕ, loop k a x = true → 50000 < p → p.Prime → p % 2 = 1 →
      2*a+1 ≤ p → p < 2*(a+k)+1 →
      p ∣ modulus ∧ (D p (2*a) = (x : ZMod p) → D p (p-1) ≠ 0) := by
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro a x p h hl hp ho hlo hhi
    rw [loop, Bool.and_eq_true] at h
    by_cases he : p = 2*a+1
    · have here : good p x = true := by rw [he]; exact h.1
      simp only [good, Bool.or_eq_true, Nat.ble_eq, Nat.not_le.mpr hl, false_or] at here
      obtain ⟨hd,hn⟩ := (of_decide_eq_true here).resolve_left (by
        rintro ⟨hr,hlr,hrp⟩
        exact (ne_of_lt hlr) ((Nat.dvd_prime_two_le hp hr).mp hrp))
      refine ⟨hd, fun hx => ?_⟩
      rw [show p-1 = 2*a by omega, hx]
      intro hz
      exact hn (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff x p).mp hz))
    · obtain ⟨hd,hn⟩ := ih (a+1) (step a x) p h.2 hl hp ho (by omega) (by omega)
      refine ⟨hd, fun hx => hn ?_⟩
      rw [pair, cast_step hd, hx]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
private theorem tested : loop 25500 0 1 = true := by decide +kernel

/-- The same certificate covers both classes of odd primes. -/
theorem terminal (p : ℕ) (hl : 50000 < p) (hu : p ≤ 51000) (hp : p.Prime) :
    ∃ F : ℕ → ZMod p, F 0 = 1 ∧
      (∀ n : ℕ, F (n + 1) = ((n + 1 : ℕ) : ZMod p) * F n + (-1 : ZMod p) ^ (n + 1)) ∧
      F (p - 1) ≠ 0 := by
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have h := loop_spec 25500 0 1 p tested hl hp ho (by omega) (by omega)
  exact ⟨D p, rfl, fun n => by rw [D], h.2 (by simp [D])⟩

end KurepaWindow

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro p hl hu hp _
  exact KurepaWindow.terminal p hl hu hp
