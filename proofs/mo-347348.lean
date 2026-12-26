import OMAStatements.S_mo_347348

open OMA.S_mo_347348

namespace OMA.P347348

open Finset

/-- Exponent vectors with entries at most `e`. -/
def T (e m : ℕ) : Finset (Fin m → ℕ) := Fintype.piFinset fun _ : Fin m => range (e + 1)

/-- Number of vectors in `T e m` with `e + 2` dividing `∑ a + m + r`. -/
def F (e m r : ℕ) : ℕ := ∑ a ∈ T e m, if (e + 2) ∣ ∑ i, a i + m + r then 1 else 0

theorem hprim_eq (n e p : ℕ) :
    hprim n (e + 2) p = ((T e (n + 1)).filter (fun a => ∑ i, a i + (n + 1) = (p + 1) * (e + 2))).card :=
  rfl

theorem sum_T_succ (e m : ℕ) (g : (Fin (m + 1) → ℕ) → ℕ) :
    ∑ a ∈ T e (m + 1), g a = ∑ x ∈ range (e + 1), ∑ t ∈ T e m, g (Fin.cons x t) := by
  have h := Finset.filter_piFinset_eq_map_consEquiv (α := fun _ : Fin (m + 1) => ℕ)
    (fun _ : Fin (m + 1) => range (e + 1)) (fun _ => True)
  rw [Finset.filter_true_of_mem (fun _ _ => trivial),
    Finset.filter_true_of_mem (fun _ _ => trivial)] at h
  rw [T, h, Finset.sum_map, Finset.sum_product]
  rfl

theorem F_succ (e m r : ℕ) : F e (m + 1) r = ∑ x ∈ range (e + 1), F e m (r + x + 1) := by
  unfold F
  rw [sum_T_succ]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun t _ => ?_))
  simp only [Fin.sum_cons]
  rw [show x + ∑ i, t i + (m + 1) + r = ∑ i, t i + m + (r + x + 1) by ring]

theorem F_zero (e r : ℕ) : F e 0 r = if (e + 2) ∣ r then 1 else 0 := by
  unfold F T
  rw [Finset.sum_congr rfl (g := fun _ => if (e + 2) ∣ r then 1 else 0) (fun a _ => by simp)]
  rw [Finset.sum_const, Fintype.card_piFinset]
  simp

theorem R0 (e : ℕ) : ∀ r : ℕ, ∑ y ∈ range (e + 2), (if (e + 2) ∣ r + y then 1 else 0) = 1
  | 0 => by
    rw [Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp
    · intro i hi
      rw [mem_range] at hi
      rw [if_neg]
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
  | r + 1 => by
    have ih := R0 e r
    have h1 := (Finset.sum_range_succ' (fun y => if (e + 2) ∣ r + y then 1 else 0) (e + 2)).symm.trans
      (Finset.sum_range_succ (fun y => if (e + 2) ∣ r + y then 1 else 0) (e + 2))
    have h2 : ((e + 2) ∣ r + (e + 2)) ↔ ((e + 2) ∣ r + 0) := by
      rw [add_zero]
      exact Nat.dvd_add_self_right
    simp only [h2] at h1
    have h3 : ∑ y ∈ range (e + 2), (if (e + 2) ∣ r + 1 + y then 1 else 0) =
        ∑ y ∈ range (e + 2), (if (e + 2) ∣ r + (y + 1) then 1 else 0) :=
      Finset.sum_congr rfl (fun y _ => by rw [show r + 1 + y = r + (y + 1) by ring])
    rw [h3]
    omega

theorem W (e : ℕ) : ∀ m r : ℕ, ∑ y ∈ range (e + 2), F e m (r + y) = (e + 1) ^ m
  | 0, r => by
    simp only [F_zero, pow_zero]
    exact R0 e r
  | m + 1, r => by
    calc ∑ y ∈ range (e + 2), F e (m + 1) (r + y)
        = ∑ y ∈ range (e + 2), ∑ x ∈ range (e + 1), F e m (r + y + x + 1) :=
          Finset.sum_congr rfl (fun y _ => F_succ e m (r + y))
      _ = ∑ x ∈ range (e + 1), ∑ y ∈ range (e + 2), F e m (r + x + 1 + y) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by
            rw [show r + y + x + 1 = r + x + 1 + y by ring]))
      _ = ∑ x ∈ range (e + 1), (e + 1) ^ m := Finset.sum_congr rfl (fun x _ => W e m (r + x + 1))
      _ = (e + 1) ^ (m + 1) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, pow_succ, mul_comm]

theorem pair (e m r : ℕ) : F e (m + 1) r + F e m r = (e + 1) ^ m := by
  have h : ∑ y ∈ range (e + 2), F e m (r + y) =
      ∑ k ∈ range (e + 1), F e m (r + (k + 1)) + F e m (r + 0) := Finset.sum_range_succ' _ _
  rw [F_succ, ← W e m r, h, add_zero]
  congr 1

theorem closed (e r : ℕ) : ∀ m : ℕ, ((e : ℤ) + 2) * (F e m r : ℤ) =
    ((e : ℤ) + 1) ^ m + (-1) ^ m * (if (e + 2) ∣ r then (e : ℤ) + 1 else -1)
  | 0 => by
    rw [F_zero]
    split_ifs <;> push_cast <;> ring
  | m + 1 => by
    have h := pair e m r
    have ih := closed e r m
    have h' : (F e (m + 1) r : ℤ) = ((e : ℤ) + 1) ^ m - F e m r := by
      have := congrArg (fun n : ℕ => (n : ℤ)) h
      push_cast at this
      linarith
    rw [h']
    linear_combination (-1 : ℤ) * ih

theorem L (n e X : ℕ) (h0 : 0 < X) (h1 : X < (n + 1) * (e + 2)) :
    ∑ p ∈ range n, (if X = (p + 1) * (e + 2) then 1 else 0) = if (e + 2) ∣ X then 1 else 0 := by
  split_ifs with hd
  · obtain ⟨c, rfl⟩ := hd
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with hc | hc
      · subst hc
        simp at h0
      · exact hc
    have hc2 : c < n + 1 := by
      rw [mul_comm (n + 1)] at h1
      exact Nat.lt_of_mul_lt_mul_left h1
    rw [Finset.sum_eq_single (c - 1)]
    · rw [if_pos]
      rw [Nat.sub_add_cancel hc1, mul_comm]
    · intro p _ hp
      rw [if_neg]
      intro h
      apply hp
      rw [mul_comm] at h
      have := Nat.eq_of_mul_eq_mul_right (by omega) h
      omega
    · intro hn
      exfalso
      apply hn
      rw [mem_range]
      omega
  · apply Finset.sum_eq_zero
    intro p _
    rw [if_neg]
    rintro rfl
    exact hd (dvd_mul_left (e + 2) (p + 1))

theorem sum_hprim (n e : ℕ) : ∑ p ∈ range n, hprim n (e + 2) p = F e (n + 1) 0 := by
  calc ∑ p ∈ range n, hprim n (e + 2) p
      = ∑ p ∈ range n, ∑ a ∈ T e (n + 1), (if ∑ i, a i + (n + 1) = (p + 1) * (e + 2) then 1 else 0) := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [hprim_eq, Finset.card_filter]
    _ = ∑ a ∈ T e (n + 1), ∑ p ∈ range n, (if ∑ i, a i + (n + 1) = (p + 1) * (e + 2) then 1 else 0) :=
        Finset.sum_comm
    _ = F e (n + 1) 0 := by
        unfold F
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [add_zero]
        have hb : ∀ i, a i ≤ e := by
          intro i
          have := Fintype.mem_piFinset.1 ha i
          rw [mem_range] at this
          omega
        have hs : ∑ i, a i ≤ ∑ _i : Fin (n + 1), e := Finset.sum_le_sum (fun i _ => hb i)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
        apply L n e
        · omega
        · have : (n + 1) * (e + 2) = (n + 1) * e + 2 * (n + 1) := by ring
          rw [this]
          linarith

theorem maps (n e p q : ℕ) (hn : p + q + 1 = n) (a : Fin (n + 1) → ℕ)
    (ha : a ∈ (T e (n + 1)).filter (fun a => ∑ i, a i + (n + 1) = (p + 1) * (e + 2))) :
    (fun i => e - a i) ∈ (T e (n + 1)).filter (fun a => ∑ i, a i + (n + 1) = (q + 1) * (e + 2)) := by
  rw [Finset.mem_filter] at ha ⊢
  obtain ⟨ha, hsum⟩ := ha
  have hb : ∀ i, a i ≤ e := by
    intro i
    have := Fintype.mem_piFinset.1 ha i
    rw [mem_range] at this
    omega
  refine ⟨?_, ?_⟩
  · rw [T, Fintype.mem_piFinset]
    intro i
    rw [mem_range]
    omega
  · have key : ∑ i, (e - a i) + ∑ i, a i = (n + 1) * e := by
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hb i))]
      simp
    subst hn
    have e1 : (p + q + 1 + 1) * (e + 2) = (p + 1) * (e + 2) + (q + 1) * (e + 2) := by ring
    have e2 : (p + q + 1 + 1) * (e + 2) = (p + q + 1 + 1) * e + 2 * (p + q + 1 + 1) := by ring
    linarith

theorem sym (n e p q : ℕ) (hn : p + q + 1 = n) : hprim n (e + 2) p = hprim n (e + 2) q := by
  rw [hprim_eq, hprim_eq]
  have inv : ∀ (s : ℕ), ∀ a ∈ (T e (n + 1)).filter (fun a => ∑ i, a i + (n + 1) = (s + 1) * (e + 2)),
      (fun i => e - (fun i => e - a i) i) = a := by
    intro s a ha
    rw [Finset.mem_filter, T, Fintype.mem_piFinset] at ha
    funext i
    have := ha.1 i
    rw [mem_range] at this
    show e - (e - a i) = a i
    omega
  apply Finset.card_nbij' (fun a i => e - a i) (fun a i => e - a i)
  · intro a ha
    exact maps n e p q hn a (Finset.mem_coe.1 ha)
  · intro a ha
    exact maps n e q p (by omega) a (Finset.mem_coe.1 ha)
  · intro a ha
    exact inv p a (Finset.mem_coe.1 ha)
  · intro a ha
    exact inv q a (Finset.mem_coe.1 ha)

theorem cy (n : ℕ) (hn : 1 ≤ n) : hprim n (n + 1) 0 = 1 := by
  unfold hprim
  rw [Finset.card_eq_one]
  refine ⟨fun _ => 0, ?_⟩
  ext a
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h⟩
    have h' : ∑ i, a i = 0 := by linarith
    funext i
    exact (Finset.sum_eq_zero_iff.1 h') i (Finset.mem_univ i)
  · rintro rfl
    refine ⟨fun _ => ?_, by simp⟩
    dsimp only
    omega

theorem part1 (n d : ℕ) (_hn : 1 ≤ n) (hd : 2 ≤ d) :
    (∀ p q : ℕ, p + q + 1 = n → hprim n d p = hprim n d q) ∧
      (d : ℤ) * ∑ p ∈ Finset.range n, (hprim n d p : ℤ) =
        ((d : ℤ) - 1) ^ (n + 1) + (-1) ^ (n + 1) * ((d : ℤ) - 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  refine ⟨fun p q hpq => sym n e p q hpq, ?_⟩
  have h1 := closed e 0 (n + 1)
  rw [← sum_hprim n e, if_pos (dvd_zero _)] at h1
  have hx : ((e + 2 : ℕ) : ℤ) - 1 = (e : ℤ) + 1 := by push_cast; ring
  rw [hx]
  push_cast at h1 ⊢
  linear_combination h1

theorem quintic : hprim 4 5 1 = 101 := by
  obtain ⟨hsym, hb⟩ := part1 4 5 (by norm_num) (by norm_num)
  have h03 := hsym 0 3 rfl
  have h12 := hsym 1 2 rfl
  have h0 : hprim 4 5 0 = 1 := cy 4 (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hb
  generalize hprim 4 5 0 = a0 at hb h0 h03
  generalize hprim 4 5 1 = a1 at hb h12 ⊢
  generalize hprim 4 5 2 = a2 at hb h12
  generalize hprim 4 5 3 = a3 at hb h03
  norm_num at hb
  omega

end OMA.P347348

open OMA.P347348 in
theorem OMA.solution : type_of% @OMA.S_mo_347348.main :=
  ⟨part1, cy, quintic⟩
