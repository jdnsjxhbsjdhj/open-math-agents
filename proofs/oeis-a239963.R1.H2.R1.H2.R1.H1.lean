import OMAReductions.R_oeis_a239963_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Factors
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic

namespace A239963Certificate

open OMA.S_oeis_a239963

private def extendExp (e d : ℕ) : ℕ := 2*e+d
private def extendMod (a m r d : ℕ) : ℕ := (r*r*a^d)%m

private theorem from_mod_bit {a m e r : ℕ} (h : a^e%m = r) (d : ℕ) :
    a^(extendExp e d)%m = extendMod a m r d := by
  have hr : a^e ≡ r [MOD m] := by
    change a^e%m = r%m
    rw [← h, Nat.mod_mod]
  have he : a^(extendExp e d) = a^e*a^e*a^d := by
    rw [extendExp, two_mul, pow_add, pow_add]
  rw [he]
  exact (hr.mul hr).mul_right _

private def modPower (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | fuel+1, e => extendMod a m (modPower a m fuel (e/2)) (e%2)

private theorem modPower_spec (a m fuel e : ℕ) (h : e < 2^fuel) :
    modPower a m fuel e = a^e%m := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [he, modPower]
  | succ fuel ih =>
    have hhalf : e/2 < 2^fuel := by rw [pow_succ] at h; omega
    have hmod := from_mod_bit (ih _ hhalf).symm (e%2)
    rw [show extendExp (e/2) (e%2) = e by unfold extendExp; omega] at hmod
    exact hmod.symm

private def triangular (k : ℕ) : ℕ := k * (k + 1) / 2

private theorem cast_pow_eq_one_iff {p a e : ℕ} (hp : 1 < p) :
    (a : ZMod p)^e = 1 ↔ a^e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  change a^e % p = (1 : ℕ) % p ↔ _
  rw [Nat.mod_eq_of_lt hp]

private def rootOK (p k : ℕ) : Bool :=
  let a := triangular k
  decide (0 < k ∧ 0 < a ∧ a < p) &&
    (p-1).primeFactorsList.all (fun q => decide (modPower a p 16 ((p-1)/q) ≠ 1))

private def HasRoot (p : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ triangular k < p ∧ IsPrimitiveRootMod (triangular k) p

private theorem rootOK_sound {p k : ℕ} (hprime : p.Prime) (hp : 3 < p) (hcap : p ≤ 50300)
    (h : rootOK p k = true) : HasRoot p := by
  obtain ⟨hmain, hfactors⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hk, hpos, hlt⟩ := of_decide_eq_true hmain
  refine ⟨k, hk, hlt, ?_⟩
  have he : p-1 < 2^16 := by omega
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
  · let : Fact p.Prime := ⟨hprime⟩
    apply ZMod.pow_card_sub_one_eq_one
    intro hzero
    have hz : triangular k % p = 0 % p :=
      (ZMod.natCast_eq_natCast_iff (triangular k) 0 p).mp (by simpa using hzero)
    rw [Nat.mod_eq_of_lt hlt, Nat.zero_mod] at hz
    omega
  · intro q hq hdvd
    have hmem := (Nat.mem_primeFactorsList_iff_dvd (n := p-1) (by omega) hq).2 hdvd
    have hsmall : (p-1)/q < 2^16 := (Nat.div_le_self _ _).trans_lt he
    have hnot := of_decide_eq_true (List.all_eq_true.mp hfactors q hmem)
    rw [modPower_spec _ _ _ _ hsmall] at hnot
    exact fun h => hnot ((cast_pow_eq_one_iff (by omega)).1 h)

private def rowOK (p witness : ℕ) : Bool :=
  if witness < 128 then rootOK p witness else
    decide (1 < witness-128 ∧ witness-128 < p ∧ (witness-128) ∣ p)

private theorem rowOK_sound {p witness : ℕ} (h : rowOK p witness = true)
    (hp : p.Prime) (hlo : 3 < p) (hhi : p ≤ 50300) : HasRoot p := by
  unfold rowOK at h
  split at h
  · exact rootOK_sound hp hlo hhi h
  · obtain ⟨hl, hh, hd⟩ := of_decide_eq_true h
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h2 <;> omega

private def scanBlock : ℕ → List ℕ → Bool
  | _, [] => true
  | p, k :: ks => rowOK p k && scanBlock (p+2) ks

private theorem block_index {start i : ℕ} {ks : List ℕ}
    (h : scanBlock start ks = true) (hi : i < ks.length)
    (hp : (start+2*i).Prime) (hlo : 3 < start+2*i) (hhi : start+2*i ≤ 50300) :
    HasRoot (start+2*i) := by
  induction ks generalizing start i with
  | nil => simp at hi
  | cons k ks ih =>
    obtain ⟨hfirst, hrest⟩ := Bool.and_eq_true_iff.mp h
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero] at hp hlo hhi ⊢
      exact rowOK_sound hfirst hp hlo hhi
    | succ i =>
      rw [show start+2*(i+1) = (start+2)+2*i by omega] at hp hlo hhi ⊢
      exact ih hrest (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi) hp hlo hhi

-- A positive index denotes a triangular witness. An entry at least 128
-- instead gives a proper divisor, with 128 added. Each digit handles one odd number.
private def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel+1, bits => bits % 512 :: unpack fuel (bits / 512)

private theorem unpack_length (count bits : ℕ) : (unpack count bits).length = count := by
  induction count generalizing bits with
  | zero => rfl
  | succ count ih => simp [unpack, ih]

private def Covered (start stop : ℕ) : Prop :=
  ∀ p : ℕ, start ≤ p → p < stop → p.Prime → HasRoot p

private theorem combine {start mid stop : ℕ} (a : Covered start mid) (b : Covered mid stop) :
    Covered start stop := by
  intro p hlo hhi hp
  exact (lt_or_ge p mid).elim (fun h => a p hlo h hp) (fun h => b p h hhi hp)

private theorem coverBlock {start stop : ℕ} (bits : ℕ)
    (hodd : 3 < start ∧ start % 2 = 1 ∧ (stop-start) % 2 = 0 ∧ start ≤ stop ∧ stop ≤ 50301 := by decide)
    (h : scanBlock start (unpack ((stop-start)/2) bits) = true := by decide +kernel) : Covered start stop := by
  intro p hlo hhi hp
  have hoddp := hp.eq_two_or_odd.resolve_left (by omega)
  let i := (p-start)/2
  have eq : start+2*i = p := by dsimp [i]; omega
  have hi : i < (unpack ((stop-start)/2) bits).length := by rw [unpack_length]; omega
  simpa only [eq] using
    (block_index (i := i) h hi (by simpa only [eq] using hp) (by omega) (by omega))


private theorem coveredA : Covered 50001 50301 := coverBlock 0x2668d41a4c068301215068784a0d0a0241a450e8301009069d42a0d3eed41a155e8343a2d073f0520c1285418451a8342c5506970220d7a9141a1d0a835aa7d068543a0d260241c0d168346a1506e70320d0a0241a2c068354a1d073542a0c040241a1406830125d06870820db285418110e8342809068d0220d16bd4180d0a8343809068546a0de2874180c068301a15072345a0d0a0341a1d268301009068b42a0d1aab41a153e83

end A239963Certificate

-- Credit: @chrisneeley
-- Finite certificate for every prime p with 50000 < p ≤ 50300: each odd number in the
-- range carries either a triangular primitive-root index k < 128 or (for composites) a
-- small proper divisor, packed 9 bits per entry and checked by kernel reduction.

theorem OMA.solution : OMA.R_oeis_a239963_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp
  exact A239963Certificate.coveredA p (by omega) (by omega) hp
