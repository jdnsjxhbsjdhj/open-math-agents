import OMAReductions.R_oeis_a129812_R1
import Mathlib

-- Step oeis-a129812.R1.H1: hypothesis H1 of reduction oeis-a129812.R1
-- Credit: @zepedroc

theorem OMA.solution : OMA.R_oeis_a129812_R1.H1 := by
  intro k
  classical
  generalize hN : 2 * k + 10 = N
  generalize hF : N.factorial = F
  have hFpos : 0 < F := hF ▸ Nat.factorial_pos N
  have hF10 : 10 ∣ F := hF ▸ Nat.dvd_factorial (by norm_num) (by omega)
  have hFp : ∀ p : ℕ, p.Prime → p ≤ N → p ∣ F := hF ▸ fun p hp => hp.dvd_factorial.2
  generalize hL : F * k + 6 = L
  -- the two bins
  generalize hH₁ : (Finset.range k).image (F * ·) = H₁
  generalize hH₇ : (Finset.range k).image (F * · + 6) = H₇
  have hc1 : H₁.card = k := by
    rw [← hH₁, Finset.card_image_of_injective _ (mul_right_injective₀ hFpos.ne'), Finset.card_range]
  have hc7 : H₇.card = k := by
    rw [← hH₇, Finset.card_image_of_injective, Finset.card_range]
    exact fun i j h => mul_right_injective₀ hFpos.ne' (Nat.add_right_cancel h)
  have hm : (∀ h ∈ H₁, F ∣ h ∧ h ≤ L ∧ h % 10 = 0) ∧
      ∀ h ∈ H₇, (∃ i, h = F * i + 6) ∧ h ≤ L ∧ h % 10 = 6 := by
    constructor <;> intro h hh <;>
      simp only [← hH₁, ← hH₇, Finset.mem_image, Finset.mem_range] at hh <;>
      obtain ⟨i, hi, rfl⟩ := hh <;> have := Nat.mul_le_mul_left F hi.le <;>
      have := hF10.mul_right i <;> exact ⟨⟨i, rfl⟩, by omega, by omega⟩
  -- the positions to be killed, and their primes
  generalize hT : Finset.Iic L \ (H₁ ∪ H₇) = T
  have hTL : ∀ t, t ∈ T ↔ t ≤ L ∧ t ∉ H₁ ∪ H₇ := fun t => by
    rw [← hT, Finset.mem_sdiff, Finset.mem_Iic]
  obtain ⟨q, hqp, hqL, hqc⟩ : ∃ q : ℕ → ℕ, (∀ t, (q t).Prime) ∧ (∀ t, L + N + t + 2 ≤ q t) ∧
      ∀ t, Nat.count Nat.Prime (q t) = L + N + t :=
    ⟨fun t => Nat.nth Nat.Prime (L + N + t), fun _ => Nat.prime_nth_prime _,
      fun _ => Nat.add_two_le_nth_prime _,
      fun _ => Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _⟩
  generalize hP : (Finset.Iic N).filter Nat.Prime ∪ T.image q = P
  have hPm : ∀ p, p ∈ P ↔ (p ≤ N ∧ p.Prime) ∨ ∃ t ∈ T, q t = p := fun p => by
    rw [← hP, Finset.mem_union, Finset.mem_filter, Finset.mem_Iic, Finset.mem_image]
  have hPS : ∀ p : ℕ, p.Prime → p ≤ N → p ∈ P := fun p hp hpN => (hPm p).2 (.inl ⟨hpN, hp⟩)
  have hPQ : ∀ t ∈ T, q t ∈ P := fun t ht => (hPm _).2 (.inr ⟨t, ht, rfl⟩)
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp =>
    ((hPm p).1 hp).elim And.right fun ⟨t, _, e⟩ => e ▸ hqp t
  -- the shift
  obtain ⟨a, ha1, ha7, haq⟩ : ∃ a : ℕ → ℕ, (∀ p, p ≤ N → p ≠ 7 → a p = 1) ∧ (7 ≤ N → a 7 = 2) ∧
      ∀ p, N < p → a p = p - (Nat.count Nat.Prime p - (L + N)) :=
    ⟨fun p => if p ≤ N then if p = 7 then 2 else 1 else p - (Nat.count Nat.Prime p - (L + N)),
      fun p h h7 => by simp [h, h7], fun h => by simp [h], fun p h => if_neg h.not_ge⟩
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset a id P (fun i hi => (hPprime i hi).ne_zero)
    fun i hi j hj => (Nat.coprime_primes (hPprime i hi) (hPprime j hj)).2
  have hbS : ∀ p : ℕ, p.Prime → p ≤ N → p ≠ 7 → b ≡ 1 [MOD p] := fun p hp hpN h7 =>
    ha1 p hpN h7 ▸ hb p (hPS p hp hpN)
  have hb7 : b % 7 = 2 % 7 := ha7 (by omega) ▸ hb 7 (hPS 7 (by norm_num) (by omega))
  have hbT : ∀ t ∈ T, q t ∣ b + t := by
    intro t ht
    have := hqL t
    have h := (hb (q t) (hPQ t ht)).add_right t
    rw [haq (q t) (by omega), hqc t, show L + N + t - (L + N) = t by omega,
      Nat.sub_add_cancel (by omega)] at h
    exact (h.dvd_iff dvd_rfl).2 dvd_rfl
  have hb10 : b % 10 = 1 := by
    have h2 : b % 2 = 1 % 2 := hbS 2 Nat.prime_two (by omega) (by norm_num)
    have h5 : b % 5 = 1 % 5 := hbS 5 Nat.prime_five (by omega) (by norm_num)
    omega
  -- the modulus
  generalize hM : ∏ p ∈ P, p = M
  have hMpos : 0 < M := hM ▸ Finset.prod_pos fun p hp => (hPprime p hp).pos
  have hMdvd : ∀ p ∈ P, p ∣ M := fun p hp => hM ▸ Finset.dvd_prod_of_mem _ hp
  have hM10 : 10 ∣ M := by
    have := hMdvd 2 (hPS 2 Nat.prime_two (by omega))
    have := hMdvd 5 (hPS 5 Nat.prime_five (by omega))
    omega
  refine ⟨M, b, L, H₁, H₇, hMpos, hM10, hb10, hc1.ge, hc7.ge,
    fun h hh => (hm.1 h hh).2, fun h hh => (hm.2 h hh).2, ?_, ?_⟩
  · -- admissibility
    intro p hp
    by_cases hpP : p ∈ P
    · refine ⟨0, fun h hh hd => ?_⟩
      rw [Nat.mul_zero, Nat.zero_add] at hd
      rcases (hPm p).1 hpP with ⟨hpN, -⟩ | ⟨t, ht, rfl⟩
      · rcases Finset.mem_union.1 hh with h1 | h7
        · have hpb : p ∣ b := (Nat.dvd_add_left ((hFp p hp hpN).trans (hm.1 h h1).1)).1 hd
          by_cases e7 : p = 7
          · subst e7
            omega
          · exact hp.not_dvd_one (((hbS p hp hpN e7).dvd_iff dvd_rfl).1 hpb)
        · obtain ⟨i, rfl⟩ := (hm.2 h h7).1
          have hpb : p ∣ b + 6 :=
            (Nat.dvd_add_right ((hFp p hp hpN).mul_right i)).1 (by rwa [Nat.add_left_comm] at hd)
          by_cases e7 : p = 7
          · subst e7
            omega
          · exact e7 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1
              ((((hbS p hp hpN e7).add_right 6).dvd_iff dvd_rfl).1 hpb))
      · have := hqL t
        have ht' := (hTL t).1 ht
        have : h ≤ L :=
          (Finset.mem_union.1 hh).elim (fun h1 => (hm.1 h h1).2.1) fun h7 => (hm.2 h h7).2.1
        exact ht'.2 ((((Nat.modEq_zero_iff_dvd.2 (hbT t ht)).trans
          (Nat.modEq_zero_iff_dvd.2 hd).symm).add_left_cancel' b).eq_of_lt_of_lt
            (by omega) (by omega) ▸ hh)
    · have := Fact.mk hp
      have := not_le.1 fun h => hpP (hPS p hp h)
      obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := (H₁ ∪ H₇).image fun h : ℕ => -((b : ZMod p) + h) / M) (t := .univ)
        (Finset.card_image_le.trans_lt
          (((Finset.card_union_le H₁ H₇).trans_lt (by omega)).trans_eq (ZMod.card p).symm))
      refine ⟨y.val, fun h hh hd => hy (Finset.mem_image.2 ⟨h, hh, ?_⟩)⟩
      rw [← ZMod.natCast_eq_zero_iff] at hd
      push_cast [ZMod.natCast_zmod_val] at hd
      rw [div_eq_iff (mt (ZMod.natCast_eq_zero_iff M p).1 fun hd => by
        rw [← hM] at hd
        obtain ⟨r, hr, hpr⟩ := hp.prime.exists_mem_finset_dvd hd
        exact hpP ((Nat.prime_dvd_prime_iff_eq hp (hPprime r hr)).1 hpr ▸ hr))]
      linear_combination -hd
  · -- composite forcing
    intro t htL htH x hx hprime
    have htT := (hTL t).2 ⟨htL, htH⟩
    have := Nat.le_of_dvd (by omega) (hbT t htT)
    have := Nat.mul_pos hMpos hx
    have := (Nat.prime_dvd_prime_iff_eq (hqp t) hprime).1
      (by rw [add_assoc]; exact dvd_add ((hMdvd _ (hPQ t htT)).mul_right x) (hbT t htT))
    omega
