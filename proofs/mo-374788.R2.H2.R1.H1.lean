import OMAReductions.R_mo_374788_R2_H2_R1

-- Step mo-374788.R2.H2.R1.H1: hypothesis H1 of reduction mo-374788.R2.H2.R1
-- Credit: @huurou
-- H1 := ∀ p k : ℕ, p ≤ 300 → p.Prime → p ≠ 2 → p ≠ 3 → 2 ≤ k →     a ((p ^ (k + 1) - 1) / 2) = p * a ((p ^ k - 1) / 2)

/-!
既存の分割R1の補題と有限範囲の証明を、この分割のH1に適用する。

- 位数の増加と合同条件の同値は @NicholasWierenga の
  `reductions/mo-374788.R1.lean` による。
  https://github.com/lefttosolve2/open-math-agents/pull/157829
- 4000以下での合同条件の確認は @NickPlaysCrypto の
  `proofs/mo-374788.R1.H1.lean` による。
  https://github.com/lefttosolve2/open-math-agents/pull/249389
- 元の問題 https://mathoverflow.net/questions/374788
- この分割の出典 @walterreade、https://lefttosolve.com/r/142044
-/

namespace MO374788OrderGrowth

open OMA.S_mo_374788

private theorem dvd_two_pow_sub_one_iff (p m : ℕ) :
    p ∣ (2 : ℕ) ^ m - 1 ↔ orderOf (2 : ZMod p) ∣ m := by
  rw [← Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) m)),
    ← ZMod.natCast_eq_natCast_iff, orderOf_dvd_iff_pow_eq_one]
  push_cast
  exact eq_comm

private theorem prime_not_dvd_two {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) : ¬ p ∣ 2 := by
  intro h
  have hle := Nat.le_of_dvd (by decide : 0 < 2) h
  exact h₂ (le_antisymm hle hp.two_le)

private theorem order_mod_prime_dvd {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) :
    orderOf (2 : ZMod p) ∣ p - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : (2 : ZMod p) ≠ 0 := by
    intro h
    exact prime_not_dvd_two hp h₂ ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  rw [orderOf_dvd_iff_pow_eq_one]
  simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one (2 : ZMod p) hn

private theorem two_pow_sub_one_ne_zero {n : ℕ} (hn : 0 < n) :
    (2 : ℕ) ^ n - 1 ≠ 0 := by
  have hh : 1 < (2 : ℕ) ^ n := one_lt_pow₀ (by decide) hn.ne'
  omega

private theorem lift_multiple {p d t : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (hd : 0 < d) (ht : 0 < t) (hbase : p ∣ (2 : ℕ) ^ d - 1) :
    padicValNat p (2 ^ (d * t) - 1) =
      padicValNat p (2 ^ d - 1) + padicValNat p t := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hlt : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) hd.ne'
  have hnd : ¬ p ∣ (2 : ℕ) ^ d :=
    fun hh => prime_not_dvd_two hp h₂ (hp.dvd_of_dvd_pow hh)
  simpa only [pow_mul, one_pow] using
    (padicValNat.pow_sub_pow (hp.odd_of_ne_two h₂) hlt hbase hnd ht.ne')

private theorem order_formula {p k : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (hk : 1 ≤ k) :
    a ((p ^ k - 1) / 2) =
      orderOf (2 : ZMod p) * p ^ (k - padicValNat p (2 ^ (p - 1) - 1)) := by
  let d := orderOf (2 : ZMod p)
  let r := padicValNat p (2 ^ (p - 1) - 1)
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hd_dvd : d ∣ p - 1 := order_mod_prime_dvd hp h₂
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hp1
  have hbase : p ∣ (2 : ℕ) ^ d - 1 :=
    (dvd_two_pow_sub_one_iff p d).2 (dvd_refl _)
  obtain ⟨u, hu⟩ := hd_dvd
  have hupos : 0 < u := by
    by_contra! hn
    have hr : u = 0 := Nat.eq_zero_of_le_zero hn
    simp [hr] at hu
    omega
  have hult : u < p := by
    have hle : u ≤ d * u := by
      simpa using Nat.mul_le_mul_right u (show 1 ≤ d from hd)
    omega
  have hpu : ¬ p ∣ u := fun hh => (not_le_of_gt hult) (Nat.le_of_dvd hupos hh)
  have hr : r = padicValNat p ((2 : ℕ) ^ d - 1) := by
    change padicValNat p ((2 : ℕ) ^ (p - 1) - 1) = _
    rw [hu, lift_multiple hp h₂ hd hupos hbase, padicValNat.eq_zero_of_not_dvd hpu, add_zero]
  have hiff (m : ℕ) (hm : 0 < m) :
      p ^ k ∣ (2 : ℕ) ^ m - 1 ↔ d * p ^ (k - r) ∣ m := by
    have hm0 := two_pow_sub_one_ne_zero hm
    constructor
    · intro hx
      have hpd : p ∣ (2 : ℕ) ^ m - 1 := (dvd_pow_self p (by omega : k ≠ 0)).trans hx
      obtain ⟨t, rfl⟩ := (dvd_two_pow_sub_one_iff p m).1 hpd
      have ht : 0 < t := by
        by_contra! hno
        simp [Nat.eq_zero_of_le_zero hno] at hm
      apply Nat.mul_dvd_mul_left
      apply (Nat.pow_dvd_iff_le_padicValNat hp.ne_one ht.ne').2
      have hv := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hm0).1 hx
      rw [lift_multiple hp h₂ hd ht hbase, ← hr] at hv
      omega
    · rintro ⟨t, rfl⟩
      rw [mul_assoc] at hm ⊢
      let v := p ^ (k - r) * t
      have hm' : 0 < d * v := hm
      have hv : 0 < v := by
        by_contra! hno
        simp [Nat.eq_zero_of_le_zero hno] at hm'
      have hdvd : p ^ (k - r) ∣ v := dvd_mul_right _ _
      have hval := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hv.ne').1 hdvd
      change p ^ k ∣ (2 : ℕ) ^ (d * v) - 1
      apply (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (two_pow_sub_one_ne_zero hm')).2
      rw [lift_multiple hp h₂ hd hv hbase, ← hr]
      omega
  have hn : 2 * ((p ^ k - 1) / 2) + 1 = p ^ k := by
    obtain ⟨j, hj⟩ := (hp.odd_of_ne_two h₂).pow (n := k)
    omega
  have hpos : 0 < d * p ^ (k - r) := Nat.mul_pos hd (pow_pos hp.pos _)
  have hmem : d * p ^ (k - r) ∈ {m : ℕ | 1 ≤ m ∧ (p ^ k) ∣ 2 ^ m - 1} :=
    ⟨hpos, (hiff _ hpos).2 (dvd_refl _)⟩
  change sInf {m : ℕ | 1 ≤ m ∧ (2 * ((p ^ k - 1) / 2) + 1) ∣ 2 ^ m - 1} =
    d * p ^ (k - r)
  rw [hn]
  refine le_antisymm (Nat.sInf_le hmem) ?_
  have hs : sInf {m : ℕ | 1 ≤ m ∧ p ^ k ∣ 2 ^ m - 1} ∈
      {m : ℕ | 1 ≤ m ∧ p ^ k ∣ 2 ^ m - 1} := Nat.sInf_mem ⟨_, hmem⟩
  exact Nat.le_of_dvd hs.1 ((hiff _ hs.1).1 hs.2)

/-- For a single odd prime, the generalized order-growth claim is equivalent to
the exclusion of a super-Wieferich congruence. Failure occurs already at k = 2. -/
theorem order_growth_iff {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) :
    (∀ k : ℕ, 2 ≤ k →
      a ((p ^ (k + 1) - 1) / 2) = p * a ((p ^ k - 1) / 2)) ↔
      ¬ p ^ 3 ∣ (2 : ℕ) ^ (p - 1) - 1 := by
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hval := Nat.pow_dvd_iff_le_padicValNat (k := 3) hp.ne_one (two_pow_sub_one_ne_zero hp1)
  let d := orderOf (2 : ZMod p)
  let r := padicValNat p ((2 : ℕ) ^ (p - 1) - 1)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (order_mod_prime_dvd hp h₂) hp1
  constructor
  · intro h hdvd
    have hr : 3 ≤ r := hval.mp hdvd
    have hk := h 2 le_rfl
    rw [order_formula hp h₂ (by decide : 1 ≤ 2 + 1),
      order_formula hp h₂ (by decide : 1 ≤ 2)] at hk
    change d * p ^ (2 + 1 - r) = p * (d * p ^ (2 - r)) at hk
    have hr₀ : 2 + 1 - r = 0 := by omega
    have hr₁ : 2 - r = 0 := by omega
    simp only [hr₀, hr₁, pow_zero, mul_one] at hk
    nlinarith [hp.two_le]
  · intro h k hk
    have hr : r < 3 := lt_of_not_ge (fun hr => h (hval.mpr hr))
    rw [order_formula hp h₂ (by omega : 1 ≤ k + 1), order_formula hp h₂ (by omega : 1 ≤ k)]
    change d * p ^ (k + 1 - r) = p * (d * p ^ (k - r))
    have he : k + 1 - r = k - r + 1 := by omega
    rw [he, pow_succ]
    ring

end MO374788OrderGrowth

namespace MO374788H1

private def powModFast (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    if e == 0 then 1 % m
    else
      let r2 := (powModFast a m k (e / 2)) ^ 2 % m
      if e % 2 == 1 then (r2 * a) % m else r2

private theorem powModFast_zmod (a m k e : ℕ) (he : e < 2 ^ k) :
    (powModFast a m k e : ZMod m) = (a : ZMod m) ^ e := by
  induction k generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    unfold powModFast
    rw [ZMod.natCast_mod]
    simp
  | succ k ih =>
    unfold powModFast
    by_cases h0 : e = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, ZMod.natCast_mod, Nat.cast_one, pow_zero]
    · have h0b : (e == 0) = false := by simp [h0]
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ k := by rw [Nat.pow_succ] at he; omega
      have hrec := ih (e / 2) hdiv
      set r := powModFast a m k (e / 2)
      have hr2 : (((r ^ 2 % m) : ℕ) : ZMod m) = (a : ZMod m) ^ (2 * (e / 2)) := by
        rw [ZMod.natCast_mod, Nat.cast_pow, hrec, ← pow_mul, mul_comm]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        rw [ZMod.natCast_mod, Nat.cast_mul, hr2]
        have heq : 2 * (e / 2) + 1 = e := by omega
        rw [← pow_succ, heq]
      · have hoddb : (e % 2 == 1) = false := by simp [hodd]
        simp only [hoddb, Bool.false_eq_true, ↓reduceIte]
        rw [hr2]
        have heq : 2 * (e / 2) = e := by omega
        rw [heq]

private def checkOdd (i : ℕ) : Bool :=
  let p := 2 * i + 3
  if p > 4000 then true
  else decide (powModFast 2 (p ^ 3) 12 (p - 1) % (p ^ 3) ≠ 1)

private def checkTree : ℕ → ℕ → Bool
  | 0, i => checkOdd i
  | d + 1, i => checkTree d i && checkTree d (i + 2 ^ d)

private theorem checkTree_merge (d i : ℕ)
    (h1 : checkTree d i = true) (h2 : checkTree d (i + 2 ^ d) = true) :
    checkTree (d + 1) i = true := by
  unfold checkTree
  rw [h1, h2]
  rfl

private theorem checkTree_sound (d i : ℕ) (h : checkTree d i = true) :
    ∀ t, i ≤ t → t < i + 2 ^ d → checkOdd t = true := by
  induction d generalizing i with
  | zero =>
    intro t h1 h2
    have : t = i := by omega
    subst this; exact h
  | succ d ih =>
    intro t h1 h2
    unfold checkTree at h
    rw [Bool.and_eq_true] at h
    by_cases hmid : t < i + 2 ^ d
    · exact ih i h.1 t h1 hmid
    · exact ih (i + 2 ^ d) h.2 t (by omega) (by rw [Nat.pow_succ] at h2; omega)

private theorem ok_0 : checkTree 9 0 = true := by decide
private theorem ok_1 : checkTree 9 512 = true := by decide
private theorem ok_2 : checkTree 9 1024 = true := by decide
private theorem ok_3 : checkTree 9 1536 = true := by decide

private theorem all_ok : checkTree 11 0 = true :=
  checkTree_merge 10 0 (checkTree_merge 9 0 ok_0 ok_1) (checkTree_merge 9 1024 ok_2 ok_3)

end MO374788H1

private theorem noSuperWieferichUpTo4000 :
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 4000 → ¬ p ^ 3 ∣ (2 : ℕ) ^ (p - 1) - 1 := by
  intro p hp hne2 hle hdvd
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hne2
    · exact h
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set i := (p - 3) / 2
  have hpi : 2 * i + 3 = p := by omega
  have hilt : i < 2 ^ 11 := by omega
  have hck := MO374788H1.checkTree_sound 11 0 MO374788H1.all_ok i (Nat.zero_le _) (by simpa using hilt)
  unfold MO374788H1.checkOdd at hck
  rw [hpi] at hck
  have hnotgt : ¬ p > 4000 := by omega
  simp only [hnotgt, ↓reduceIte, decide_eq_true_eq] at hck
  have hm1 : 1 < p ^ 3 := by
    have h3 : 3 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp3 3
    omega
  have : NeZero (p ^ 3) := ⟨by omega⟩
  have : Fact (1 < p ^ 3) := ⟨hm1⟩
  have hpow_ge : 1 ≤ (2 : ℕ) ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
  have hmod : (2 : ℕ) ^ (p - 1) ≡ 1 [MOD p ^ 3] :=
    (Nat.modEq_iff_dvd' hpow_ge).mpr hdvd |>.symm
  have hz1 : ((2 : ZMod (p ^ 3)) ^ (p - 1)) = 1 := by
    have hcast : (((2 : ℕ) ^ (p - 1) : ℕ) : ZMod (p ^ 3)) = ((1 : ℕ) : ZMod (p ^ 3)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa using hcast
  have hpm := MO374788H1.powModFast_zmod 2 (p ^ 3) 12 (p - 1) (by omega)
  simp only [Nat.cast_ofNat] at hpm
  rw [hz1] at hpm
  have hval := congrArg ZMod.val hpm
  rw [ZMod.val_natCast, ZMod.val_one] at hval
  exact hck hval

theorem OMA.solution : OMA.R_mo_374788_R2_H2_R1.H1 := by
  intro p k hp300 hp hp2 _ hk
  exact (MO374788OrderGrowth.order_growth_iff hp hp2).2
    (noSuperWieferichUpTo4000 p hp hp2 (hp300.trans (by decide))) k hk
