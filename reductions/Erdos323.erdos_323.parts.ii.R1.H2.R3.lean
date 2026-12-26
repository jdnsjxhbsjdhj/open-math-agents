import OMAReductions.R_Erdos323_erdos_323_parts_ii_R1

/-!
Count ordered pairs of tuples in a box with equal power sums.
H1 bounds the permutation contribution and is proved below.
H2 asks for a diagonal-order upper bound on the remaining pairs.
This second moment estimate is stronger than the desired support estimate.
-/

namespace OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R3

open Filter Asymptotics Finset

def H1 : Prop :=
  ∀ m N : ℕ, ∀ v : Fin m → Fin N, ((univ.image fun σ : Equiv.Perm (Fin m) => v ∘ σ)).card ≤ m.factorial

theorem permutation_bound : H1 := by
  intro m N v
  exact card_image_le.trans (by simp [Fintype.card_perm])

def H2 : Prop :=
  ∀ k m : ℕ, 3 ≤ m → m < k → ∃ C : ℕ, ∀ N : ℕ, 0 < N →
    (∑ v : Fin m → Fin N,
      ((univ.filter fun w : Fin m → Fin N =>
          (∑ i, (w i : ℕ) ^ k) = ∑ i, (v i : ℕ) ^ k) \ (univ.image fun σ : Equiv.Perm (Fin m) => v ∘ σ)).card) ≤ C * N ^ m

lemma support (h : H1) (m N C : ℕ) (F : (Fin m → Fin N) → ℕ) (hN : 0 < N)
    (hc : (∑ v : Fin m → Fin N,
      ((univ.filter fun w : Fin m → Fin N => F w = (F v)) \ (univ.image fun σ : Equiv.Perm (Fin m) => v ∘ σ)).card) ≤ C * N ^ m) :
    N ^ m ≤ (C + m.factorial) * (univ.image F).card := by
  let S := univ.image F
  let r := fun n => ((univ.filter fun w : Fin m → Fin N => F w = n)).card
  have maps : (↑(univ : Finset (Fin m → Fin N)) : Set (Fin m → Fin N)).MapsTo
      F S := fun v hv => mem_image_of_mem _ hv
  have mass : (∑ n ∈ S, r n) = N ^ m := by
    change (∑ n ∈ S, (univ.filter fun v => F v = n).card) = _
    rw [← card_eq_sum_card_fiberwise maps]
    simp
  have energy : (∑ n ∈ S, r n ^ 2) ≤ (C + m.factorial) * N ^ m := by
    calc
      _ = ∑ v : Fin m → Fin N, r (F v) := by
        rw [← sum_fiberwise_of_maps_to maps (fun v => r (F v))]
        apply sum_congr rfl
        intro n hn
        calc
          _ = ∑ _v ∈ (univ.filter fun w : Fin m → Fin N => F w = n), r n := by simp [r, sq]
          _ = _ := by
            apply sum_congr rfl
            intro v hv
            rw [(mem_filter.mp hv).2]
      _ ≤ ∑ v : Fin m → Fin N,
          (((univ.filter fun w : Fin m → Fin N => F w = (F v)) \ (univ.image fun σ : Equiv.Perm (Fin m) => v ∘ σ)).card + m.factorial) := by
        apply sum_le_sum
        intro v _
        have hh := h m N v
        have hd := card_le_card_sdiff_add_card
          (s := (univ.filter fun w : Fin m → Fin N => F w = (F v)))
          (t := (univ.image fun σ : Equiv.Perm (Fin m) => v ∘ σ))
        exact hd.trans (Nat.add_le_add_left hh _)
      _ ≤ _ := by
        rw [sum_add_distrib, add_mul]
        exact Nat.add_le_add hc (by simp [mul_comm])
  have cs : (∑ n ∈ S, r n) ^ 2 ≤ S.card * ∑ n ∈ S, r n ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [mass, sq] at cs
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hN m)
  exact cs.trans ((Nat.mul_le_mul_left _ energy).trans_eq (by change _ = (_ * S.card) * _; ring))

theorem main : H1 → H2 → OMA.R_Erdos323_erdos_323_parts_ii_R1.H2 := by
  intro h1 h2 k m hm hk
  obtain ⟨C, hc⟩ := h2 k m hm hk
  refine IsBigO.of_bound ((m : ℝ) ^ m * ((C + m.factorial : ℕ) : ℝ))
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (Nat.cast_nonneg _)]
  let t := (x : ℝ) ^ (k : ℝ)⁻¹
  let N := ⌊t / (m : ℝ)⌋₊ + 1
  have hN : 0 < N := Nat.succ_pos _
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ht : 0 ≤ t := by unfold t; positivity
  have bound : m * (N - 1) ^ k ≤ x := by
    have ha : ((N - 1 : ℕ) : ℝ) ≤ t / m := by
      simpa [N] using Nat.floor_le (div_nonneg ht hm'.le)
    have hb : (m : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by
      rw [mul_comm]
      exact (le_div_iff₀ hm').mp ha
    have hp := pow_le_pow_left₀ (by positivity) hb k
    rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg x) (by omega)] at hp
    have hnat : (m * (N - 1)) ^ k ≤ x := by exact_mod_cast hp
    rw [mul_pow] at hnat
    exact le_trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) m)) hnat
  have sub : (↑(univ.image ((fun u : Fin m → Fin N => ∑ i, (u i : ℕ) ^ k))) : Set ℕ) ⊆
      {n : ℕ | n ≤ x ∧ ∃ v : Fin m → ℕ, n = ∑ i, v i ^ k} := by
    intro n hn
    obtain ⟨v, _, rfl⟩ := mem_image.mp hn
    refine ⟨?_, fun i => v i, rfl⟩
    exact (sum_le_sum (s := univ) (fun i _ =>
      Nat.pow_le_pow_left (show (v i : ℕ) ≤ N - 1 by have := (v i).isLt; omega) k)).trans
        (by simpa using bound)
  have hs := Set.ncard_le_ncard sub ((Set.finite_Iic x).subset (fun _ hn => hn.1))
  rw [Set.ncard_coe_finset] at hs
  have hf : N ^ m ≤ (C + m.factorial) * Erdos323.f k m x :=
    (support h1 m N C (fun u : Fin m → Fin N => ∑ i, (u i : ℕ) ^ k) hN (hc N hN)).trans (Nat.mul_le_mul_left _ hs)
  have htN : t ≤ (N : ℝ) * m := by
    apply (div_le_iff₀ hm').mp
    simpa [N] using (Nat.lt_floor_add_one (t / m)).le
  calc
    _ = t ^ m := by
      unfold t
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg x), div_eq_mul_inv, mul_comm (m : ℝ)]
    _ ≤ ((N : ℝ) * m) ^ m := pow_le_pow_left₀ ht htN _
    _ = (m : ℝ) ^ m * N ^ m := by rw [mul_pow, mul_comm]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hf

end OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R3
