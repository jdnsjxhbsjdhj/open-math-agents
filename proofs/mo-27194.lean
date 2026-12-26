import OMAStatements.S_mo_27194
import Mathlib

open OMA.S_mo_27194

private abbrev degCard (n d : ℕ) : Type :=
  {α : Fin (n + 1) → ℕ // ∑ i : Fin (n + 1), α i = d}

private lemma card_degCard_eq : ∀ (n d : ℕ), Nat.card (degCard n d) = (n + d).choose n
  | 0, d => by
    have hu : Unique (degCard 0 d) :=
      { default := ⟨fun _ => d, by simp⟩
        uniq := fun ⟨α, hα⟩ => Subtype.ext (funext fun i => by fin_cases i; simpa using hα) }
    rw [Nat.card_unique]; simp
  | n + 1, 0 => by
    have hu : Unique (degCard (n + 1) 0) :=
      { default := ⟨fun _ => 0, by simp⟩
        uniq := fun ⟨α, hα⟩ => Subtype.ext (funext fun i => by
          have := Finset.sum_eq_zero_iff.mp hα i (Finset.mem_univ i)
          exact this) }
    rw [Nat.card_unique]; simp
  | n + 1, d + 1 => by
    have hfin_split : ∀ (m e : ℕ), Finite (degCard m e) := by
      intro m e
      refine Finite.of_injective
        (fun x : degCard m e => fun i : Fin (m + 1) => (⟨x.1 i, by
          have hle : x.1 i ≤ ∑ j, x.1 j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have := x.2; omega⟩ : Fin (e + 1))) ?_
      intro a b h
      apply Subtype.ext; funext i
      exact congrArg Fin.val (congrFun h i)
    have : Finite (degCard n (d + 1)) := hfin_split n (d + 1)
    have : Finite (degCard (n + 1) d) := hfin_split (n + 1) d
    let e : degCard (n + 1) (d + 1) ≃ (degCard n (d + 1) ⊕ degCard (n + 1) d) :=
      { toFun := fun ⟨α, hα⟩ =>
          if h0 : α 0 = 0 then
            Sum.inl ⟨fun i => α i.succ, by
              rw [Fin.sum_univ_succ, h0, zero_add] at hα; exact hα⟩
          else
            Sum.inr ⟨Function.update α 0 (α 0 - 1), by
              rw [Fin.sum_univ_succ, Function.update_self]
              have htail : ∑ i : Fin (n + 1), Function.update α 0 (α 0 - 1) i.succ =
                  ∑ i : Fin (n + 1), α i.succ := by
                apply Finset.sum_congr rfl; intro i _
                exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
              rw [htail]
              rw [Fin.sum_univ_succ] at hα; omega⟩
        invFun := fun s => match s with
          | Sum.inl ⟨β, hβ⟩ => ⟨Fin.cons 0 β, by rw [Fin.sum_univ_succ]; simpa using hβ⟩
          | Sum.inr ⟨γ, hγ⟩ => ⟨Function.update γ 0 (γ 0 + 1), by
              rw [Fin.sum_univ_succ, Function.update_self]
              have htail : ∑ i : Fin (n + 1), Function.update γ 0 (γ 0 + 1) i.succ =
                  ∑ i : Fin (n + 1), γ i.succ := by
                apply Finset.sum_congr rfl; intro i _
                exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
              rw [htail]
              rw [Fin.sum_univ_succ] at hγ; omega⟩
        left_inv := fun ⟨α, hα⟩ => by
          by_cases h0 : α 0 = 0
          · simp only [h0, ↓reduceDIte]
            apply Subtype.ext; funext i
            refine Fin.cases ?_ ?_ i
            · simpa using h0.symm
            · intro j; simp
          · simp only [h0, ↓reduceDIte]
            apply Subtype.ext; funext i
            refine Fin.cases ?_ ?_ i
            · simp only [Function.update_self]; omega
            · intro j; simp
        right_inv := fun s => by
          cases s with
          | inl b =>
            dsimp only
            simp only [Fin.cons_zero, ↓reduceDIte]
            congr 1
          | inr c =>
            dsimp only
            have hne : Function.update c.1 0 (c.1 0 + 1) 0 ≠ 0 := by simp
            rw [dif_neg hne]
            congr 1; apply Subtype.ext; funext i
            refine Fin.cases ?_ ?_ i
            · simp
            · intro j; simp }
    have hcard := Nat.card_congr e
    rw [Nat.card_sum, card_degCard_eq n (d + 1), card_degCard_eq (n + 1) d] at hcard
    rw [hcard, show n + (d + 1) = n + d + 1 by omega, show n + 1 + d = n + d + 1 by omega,
      show n + 1 + (d + 1) = n + d + 2 by omega]
    exact (Nat.choose_succ_succ (n + d + 1) n).symm

private lemma descFact_eq_prod_Icc (n m : ℕ) :
    Nat.descFactorial (n + m) n = ∏ j ∈ Finset.Icc 1 n, (m + j) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + m = (k + m) + 1 by omega, Nat.succ_descFactorial_succ,
      show k + m + 1 = m + (k + 1) by omega, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_27194.main := by
  have hserre : ∀ (n i : ℕ) (k : ℤ), 1 ≤ n → i ≤ n →
      pnH n i k = pnH n (n - i) (-k - (n : ℤ) - 1) := by
    intro n i k hn hi
    unfold pnH
    by_cases h0 : i = 0
    · subst h0
      simp only [Nat.sub_zero, show n ≠ 0 by omega, show (0 : ℕ) ≠ n by omega,
        false_and, ↓reduceIte, true_and]
      by_cases hk : 0 ≤ k
      · have hk' : -k - (n : ℤ) - 1 ≤ -((n : ℤ) + 1) := by omega
        rw [if_pos hk, if_pos hk']
        congr 1; omega
      · have hk' : ¬ (-k - (n : ℤ) - 1 ≤ -((n : ℤ) + 1)) := by omega
        rw [if_neg hk, if_neg hk']
    · by_cases hin : i = n
      · subst i
        simp only [Nat.sub_self, show n ≠ 0 by omega, show (0 : ℕ) ≠ n by omega,
          false_and, ↓reduceIte, true_and]
        by_cases hk : k ≤ -((n : ℤ) + 1)
        · have hk' : 0 ≤ -k - (n : ℤ) - 1 := by omega
          rw [if_pos hk, if_pos hk']
        · have hk' : ¬ (0 ≤ -k - (n : ℤ) - 1) := by omega
          rw [if_neg hk, if_neg hk']
      · have hne0 : n - i ≠ 0 := by omega
        have hnen : n - i ≠ n := by omega
        simp [h0, hin, hne0, hnen]
  have hchi : ∀ (n : ℕ) (k : ℤ), 1 ≤ n →
      (n.factorial : ℤ) * ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (pnH n i k : ℤ) =
        ∏ j ∈ Finset.Icc 1 n, (k + (j : ℤ)) := by
    intro n k hn
    have hsum : ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (pnH n i k : ℤ) =
        (pnH n 0 k : ℤ) + (-1 : ℤ) ^ n * (pnH n n k : ℤ) := by
      have h0mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hnmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0mem]
      have hner : n ∈ (Finset.range (n + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, hnmem⟩
      rw [← Finset.add_sum_erase _ _ hner]
      have hrest : ∑ i ∈ ((Finset.range (n + 1)).erase 0).erase n,
          (-1 : ℤ) ^ i * (pnH n i k : ℤ) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have hne_n : i ≠ n := (Finset.mem_erase.mp hi).1
        have hne_0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [pnH, hne_0, hne_n]
      rw [hrest, add_zero, pow_zero, one_mul]
    rw [hsum]
    have hfact_desc : ∀ m : ℕ,
        (n.factorial : ℤ) * ((n + m).choose n : ℤ) = ∏ j ∈ Finset.Icc 1 n, ((m : ℤ) + (j : ℤ)) := by
      intro m
      have h1 : n.factorial * (n + m).choose n = Nat.descFactorial (n + m) n :=
        (Nat.descFactorial_eq_factorial_mul_choose (n + m) n).symm
      rw [descFact_eq_prod_Icc] at h1
      exact_mod_cast h1
    by_cases hpos : 0 ≤ k
    · have hp0 : pnH n 0 k = symDim n k.toNat := by unfold pnH; rw [if_pos ⟨rfl, hpos⟩]
      have hpn : pnH n n k = 0 := by
        unfold pnH; rw [if_neg (by omega), if_neg (by omega)]
      rw [hp0, hpn, Nat.cast_zero, mul_zero, add_zero]
      unfold symDim
      rw [hfact_desc k.toNat]
      rw [Int.toNat_of_nonneg hpos]
    · by_cases hneg : k ≤ -((n : ℤ) + 1)
      · have hp0 : pnH n 0 k = 0 := by
          unfold pnH; rw [if_neg (by omega), if_neg (by omega)]
        set m := (-k - (n : ℤ) - 1).toNat
        have hm : (m : ℤ) = -k - (n : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
        have hpn : pnH n n k = symDim n m := by
          unfold pnH; rw [if_neg (by omega), if_pos ⟨rfl, hneg⟩]
        rw [hp0, hpn, Nat.cast_zero, zero_add]
        unfold symDim
        rw [show (n.factorial : ℤ) * ((-1 : ℤ) ^ n * ((n + m).choose n : ℤ)) =
              (-1 : ℤ) ^ n * ((n.factorial : ℤ) * ((n + m).choose n : ℤ)) by ring,
            hfact_desc m]
        have hpow : (-1 : ℤ) ^ n = ∏ _j ∈ Finset.Icc 1 n, (-1 : ℤ) := by
          rw [Finset.prod_const, Nat.card_Icc]; simp
        rw [hpow, ← Finset.prod_mul_distrib]
        refine Finset.prod_bij (fun j _ => n + 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j1 h1 j2 h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨n + 1 - j, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro j hj; simp only [Finset.mem_Icc] at hj
          have : (n + 1 - j : ℕ) = n + 1 - (j : ℤ) := by omega
          rw [this]; linarith
      · have hp0 : pnH n 0 k = 0 := by
          unfold pnH; rw [if_neg (by omega), if_neg (by omega)]
        have hpn : pnH n n k = 0 := by
          unfold pnH; rw [if_neg (by omega), if_neg (by omega)]
        rw [hp0, hpn]; simp
        have hmem : (-k).toNat ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr (by omega)
        exact (Finset.prod_eq_zero hmem (by rw [Int.toNat_of_nonneg (by omega)]; ring)).symm
  refine ⟨fun n d => card_degCard_eq n d, hserre, ?_, ?_, hchi⟩
  · intro n i k hn
    exact ⟨fun ⟨h0, hlt⟩ => by unfold pnH; rw [if_neg (by omega), if_neg (by omega)],
           fun ⟨hlo, hhi⟩ => by unfold pnH; rw [if_neg (by omega), if_neg (by omega)]⟩
  · intro n k hn
    unfold pnH; rw [if_neg (by omega)]
    by_cases hk : k ≤ -((n : ℤ) + 1)
    · rw [if_pos ⟨rfl, hk⟩, if_pos hk]
    · rw [if_neg (by omega), if_neg hk]
