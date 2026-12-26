import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R2_H1_R1

-- Step Grimm.grimm_conjecture_weak.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction Grimm.grimm_conjecture_weak.R1.H1.R2.H1.R1
-- Credit: @seionwon

private def stripRad (P : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x =>
    let g := Nat.gcd x P
    match Nat.beq g 1 with
    | true => x
    | false => stripRad P fuel (x / g)

private lemma stripRad_dvd (P : ℕ) : ∀ fuel x : ℕ, stripRad P fuel x ∣ x
  | 0, _ => dvd_refl _
  | fuel + 1, x => by
    unfold stripRad
    dsimp only
    cases h : Nat.beq (Nat.gcd x P) 1 with
    | true => exact dvd_refl _
    | false =>
      exact dvd_trans (stripRad_dvd P fuel (x / Nat.gcd x P))
        (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x P))

private def isSmooth8 (m : ℕ) : Bool :=
  let r := stripRad 840 4 m
  Nat.beq r 1 || !Nat.beq (Nat.gcd r 840) 1

private lemma mem_smooth9_imp_isSmooth8 {m : ℕ} (hm : 0 < m) (hs : m ∈ Nat.smoothNumbers 9) :
    isSmooth8 m = true := by
  by_contra hne
  have hf : isSmooth8 m = false := by cases h : isSmooth8 m <;> simp_all
  unfold isSmooth8 at hf
  dsimp only at hf
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hf
  set r := stripRad 840 4 m
  have hrne1 : r ≠ 1 := by
    intro h1; rw [h1] at hf; simp at hf
  have hgcd : Nat.gcd r 840 = 1 := Nat.eq_of_beq_eq_true hf.2
  have hrdvd : r ∣ m := stripRad_dvd 840 4 m
  have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hrdvd hm
  obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hrne1
  have hpm : p ∣ m := hpr.trans hrdvd
  have hlt9 : p < 9 := (Nat.mem_smoothNumbers'.mp hs) p hp hpm
  have hp840 : p ∣ 840 := by
    have h2 := hp.two_le
    interval_cases p <;> first | decide | (exfalso; revert hp; decide)
  have hd : p ∣ 1 := hgcd ▸ Nat.dvd_gcd hpr hp840
  exact hp.not_dvd_one hd

private def checkN8 (n : ℕ) : Bool :=
  (List.range 8).any (fun i => decide (Nat.Prime (n + i))) ||
    Nat.ble ((List.range 8).countP (fun i => isSmooth8 (n + i))) 4

private lemma checkAll256 :
    (List.range 45).all (fun d => checkN8 (256 + d)) = true := by decide +kernel

private lemma countP_range_eq_card (k : ℕ) (p : ℕ → Bool) :
    (Finset.univ.filter (fun j : Fin k => p j.val = true)).card = (List.range k).countP p := by
  have h1 : (Finset.univ.filter (fun j : Fin k => p j.val = true)).card =
      ((Finset.range k).filter (fun i => p i = true)).card := by
    apply Finset.card_bij (fun j _ => j.val)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
      exact ⟨j.isLt, hj⟩
    · intro a _ b _ h; exact Fin.ext h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨⟨i, hi.1⟩, by simp [hi.2], rfl⟩
  rw [h1, Finset.range_eq_Ico, List.countP_eq_length_filter]
  have hnd : (List.range k).Nodup := List.nodup_range
  have hto : ((List.range k).filter p).toFinset = (Finset.Ico 0 k).filter (fun i => p i = true) := by
    ext i
    simp
  rw [← hto, List.toFinset_card_of_nodup (hnd.filter _)]

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R2_H1_R1.H1 := by
  intro n k hn300 hk8 hklog hn256 _ _ _ hcomp
  have hlog : Nat.log 2 n = 8 := by
    rw [Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)]
    omega
  have hkeq : k = 8 := by omega
  subst hkeq
  have hpi8 : Nat.primeCounting 8 = 4 := by decide
  rw [hpi8]
  have hall := List.all_eq_true.mp checkAll256 (n - 256) (List.mem_range.mpr (by omega))
  rw [show 256 + (n - 256) = n by omega] at hall
  unfold checkN8 at hall
  rw [Bool.or_eq_true] at hall
  have hnoPrime : (List.range 8).any (fun i => decide (Nat.Prime (n + i))) = false := by
    rw [List.any_eq_false]
    intro i hi
    have hilt : i < 8 := List.mem_range.mp hi
    have hnp : ¬ (n + i).Prime := (hcomp ⟨i, hilt⟩).2
    simp [hnp]
  rw [hnoPrime] at hall
  have hble : (List.range 8).countP (fun i => isSmooth8 (n + i)) ≤ 4 :=
    Nat.le_of_ble_eq_true (hall.resolve_left (by decide))
  have hsub : Finset.univ.filter (fun j : Fin 8 => (n + j) ∈ Nat.smoothNumbers 9) ⊆
      Finset.univ.filter (fun j : Fin 8 => isSmooth8 (n + j.val) = true) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact mem_smooth9_imp_isSmooth8 (by omega) hj
  calc (Finset.univ.filter (fun j : Fin 8 => (n + j) ∈ Nat.smoothNumbers 9)).card
      ≤ (Finset.univ.filter (fun j : Fin 8 => isSmooth8 (n + j.val) = true)).card :=
        Finset.card_le_card hsub
    _ = (List.range 8).countP (fun i => isSmooth8 (n + i)) :=
        countP_range_eq_card 8 (fun i => isSmooth8 (n + i))
    _ ≤ 4 := hble
