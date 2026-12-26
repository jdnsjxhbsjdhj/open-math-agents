import OMAReductions.R_oeis_a275299_R1_H2_R1_H1_R1

-- Credit: @billylubanski
/- A275299. A square root of -2 modulo p gives a nonzero multiple
of p below 3p by pigeonholing a square grid. A factor 2 is removable. -/
namespace PrimeForm

private theorem abs_sq_mod (p : ℕ) (a : ℤ) :
    (↑(a.natAbs ^ 2) : ZMod p) = (a : ZMod p) ^ 2 := by
  have h : ((a.natAbs ^ 2 : ℕ) : ℤ) = a ^ 2 := by
    rw [Nat.cast_pow, Int.natAbs_pow_two]
  simpa only [Int.cast_natCast, Int.cast_pow] using
    congrArg (fun z : ℤ => (z : ZMod p)) h

theorem norm_of_sqrt (p : ℕ) (hp : 0 < p) (hs : IsSquare (-2 : ZMod p)) :
    ∃ u w : ℕ, u^2 + 2*w^2 = p := by
  let : NeZero p := ⟨hp.ne'⟩
  let k := Nat.sqrt p
  have hk : k^2 ≤ p := Nat.sqrt_le' p
  rcases lt_or_eq_of_le hk with hlt | heq
  case inr => exact ⟨k, 0, by simpa using heq⟩
  obtain ⟨r, hr⟩ := hs
  let f : Fin (k+1) × Fin (k+1) → ZMod p :=
    fun v => (v.1.val : ZMod p) + r * (v.2.val : ZMod p)
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (k+1) × Fin (k+1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  obtain ⟨a,b,hab,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let x := (a.1.val : ℤ) - b.1.val
  let y := (b.2.val : ℤ) - a.2.val
  have he : (x : ZMod p) = r * (y : ZMod p) := by
    dsimp only [x,y]
    rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      Int.cast_natCast, Int.cast_natCast, mul_sub]
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [add_comm (r * _)]
    exact hf
  have hd : p ∣ x.natAbs^2 + 2*y.natAbs^2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, abs_sq_mod, abs_sq_mod,
      he, mul_pow, sq r, ← hr]
    ring
  have hx : x.natAbs ≤ k := by unfold x; omega
  have hy : y.natAbs ≤ k := by unfold y; omega
  have hpos : 0 < x.natAbs^2 + 2*y.natAbs^2 := by
    by_contra! h
    have h₁ := Nat.le_self_pow (by decide : 2 ≠ 0) x.natAbs
    have h₂ := Nat.le_self_pow (by decide : 2 ≠ 0) y.natAbs
    apply hab
    apply Prod.ext <;> apply Fin.ext <;> unfold x y at * <;> omega
  have hsmall : x.natAbs^2 + 2*y.natAbs^2 < 3*p := by
    have := Nat.pow_le_pow_left hx 2
    have := Nat.pow_le_pow_left hy 2
    omega
  obtain ⟨t,ht⟩ := hd
  have ht3 : t < 3 := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    omega
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl|rfl|rfl
  · rw [Nat.mul_zero] at ht
    exact (hpos.ne' ht).elim
  · exact ⟨x.natAbs,y.natAbs,by simpa using ht⟩
  · have heven : 2 ∣ x.natAbs^2 := by omega
    obtain ⟨v,hv⟩ := Nat.prime_two.dvd_of_dvd_pow heven
    exact ⟨y.natAbs,v,by rw [hv] at ht; nlinarith only [ht]⟩

theorem prime_form (p : ℕ) (hp : p.Prime) (h : p%8=1 ∨ p%8=3) :
    ∃ u w : ℕ, u^2 + 2*w^2 = p := by
  let : Fact p.Prime := ⟨hp⟩
  exact norm_of_sqrt p hp.pos ((ZMod.exists_sq_eq_neg_two_iff (by omega : p ≠ 2)).mpr h)


end PrimeForm


theorem OMA.solution : OMA.R_oeis_a275299_R1_H2_R1_H1_R1.H1 := by
  exact PrimeForm.prime_form
