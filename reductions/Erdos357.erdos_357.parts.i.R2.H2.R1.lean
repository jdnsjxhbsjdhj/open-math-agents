import OMAReductions.R_Erdos357_erdos_357_parts_i_R2

/-!
A telescoping estimate finds a block of small oscillation in the final two thirds.
Thus only one good length per dyadic window is needed. At that length all
entries can be restricted to a band of relative width at most one percent.
-/

namespace OMA.R_Erdos357_erdos_357_parts_i_R2_H2_R1

def H1 : Prop :=
  ∀ (b : ℕ → ℕ) (r d : ℕ), b r < r * d →
    ∃ j < r, b (j+1) ≤ b j + d

def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ T : ℕ, ∀ t ≥ T, ∃ s : ℕ, t ≤ s ∧ s ≤ 2*t ∧
    ∀ (L : ℕ) (a : Fin s → ℕ), StrictMono a →
      (∀ i, s ≤ L ∧ L ≤ a i ∧ 100 * a i ≤ 101 * L ∧ a i ≤ C*s) →
      ∃ u v x y : Fin s, u ≤ v ∧ x ≤ y ∧ (u ≠ x ∨ v ≠ y) ∧
        (∑ i ∈ Finset.Icc u v, a i) = (∑ i ∈ Finset.Icc x y, a i)

theorem telescoping : H1 := by
  intro b r d h
  by_contra! hn
  have aux : ∀ i ≤ r, i * d ≤ b i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [Nat.succ_mul]
      exact le_trans (Nat.add_le_add_right (ih (by omega)) _) (hn i hi).le
  exact h.not_ge (aux r le_rfl)

theorem main : H1 → H2 → OMA.R_Erdos357_erdos_357_parts_i_R2.H2 := by
  intro hblock hband M hM
  let r := 1600 * M
  let C := M * (8*r)
  have hr : 1 ≤ r := by unfold r; omega
  obtain ⟨T, hT⟩ := hband C (by unfold C; exact Nat.mul_pos hM (by omega))
  refine ⟨M * (4*r*(T+1)), ?_⟩
  intro n hn k hk a ha hb
  have hsize : 4*r*(T+1) < k := Nat.lt_of_mul_lt_mul_left (hn.trans_lt hk)
  let t := k / (4*r)
  have ht : T+1 ≤ t := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 4*r)).2
    rw [Nat.mul_comm]
    exact hsize.le
  obtain ⟨s, hs, hs', good⟩ := hT t (by omega)
  have hsmall : 4*r*t ≤ k := Nat.mul_div_le k (4*r)
  have hlarge : k < 4*r*(t+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*r)).mp (Nat.lt_succ_self t)
  have hcap : n < C*s := by
    unfold C
    rw [Nat.mul_assoc]
    exact hk.trans_le (Nat.mul_le_mul_left M (by nlinarith))
  let p := k / 3
  have hend : p + r*s < k := by
    have := Nat.mul_le_mul_left r hs'
    unfold p
    nlinarith [Nat.div_mul_le_self k 3]
  let b := fun j : ℕ => if h : p+j*s < k then a ⟨p+j*s,h⟩ else 0
  have hbr : b r < r * (8*M*s) := by
    simp only [b, dif_pos hend]
    apply lt_of_le_of_lt (hb _).2
    refine hk.trans_le ?_
    calc
      M*k ≤ M*(4*r*(t+1)) := Nat.mul_le_mul_left _ hlarge.le
      _ ≤ r*(8*M*s) := by
        have := Nat.mul_le_mul_left (M*(4*r)) (show t+1 ≤ 2*s by omega)
        nlinarith
  obtain ⟨j,hj,hj'⟩ := hblock b r (8*M*s) hbr
  have hjk := Nat.mul_le_mul_right s (show j+1 ≤ r from hj)
  have he : p+(j+1)*s < k := by omega
  rw [Nat.add_mul, one_mul] at hjk he
  simp only [b, Nat.add_mul, one_mul, dif_pos (show p+j*s < k by omega),
    dif_pos he] at hj'
  let f : Fin s → Fin k := fun i => ⟨p+j*s+i.val, by omega⟩
  have hf : StrictMono f := fun i l h => Nat.add_lt_add_left h _
  let z : Fin k := ⟨p+j*s, by omega⟩
  have hz : z.val ≤ a z := by
    suffices ∀ m : ℕ, ∀ hm : m < k, m ≤ a ⟨m,hm⟩ from this _ _
    intro m
    induction m with
    | zero => intro; omega
    | succ m ih =>
      intro hm
      exact lt_of_le_of_lt (ih (by omega)) (ha (show (⟨m, by omega⟩ : Fin k) < ⟨m+1,hm⟩ from Nat.lt_succ_self m))
  have hp : 100*(8*M*s) ≤ p := by
    have hst := Nat.mul_le_mul_left r hs'
    unfold p
    unfold r at hst hsmall
    nlinarith [Nat.mod_add_div k 3, Nat.mod_lt k (by decide : 0 < 3)]
  obtain ⟨u,v,x,y,hu,hx,hd,eq⟩ := good (a z) (a ∘ f) (ha.comp hf) (by
    intro i
    have hl : p ≤ a z := le_trans (by simp [z]) hz
    have hi : a (f i) ≤ a ⟨p+(j*s+s), he⟩ := ha.monotone (by
      change p+j*s+i.val ≤ p+(j*s+s)
      omega)
    change a _ ≤ a z + _ at hj'
    refine ⟨by nlinarith, ha.monotone (by change p+j*s ≤ p+j*s+i.val; omega), ?_, (hb _).2.trans hcap.le⟩
    simp only [Function.comp_apply]
    omega)
  have shift (l w : Fin s) :
      (∑ i ∈ Finset.Icc l w, (a ∘ f) i) = ∑ i ∈ Finset.Icc (f l) (f w), a i := by
    apply Finset.sum_bij (fun i _ => f i)
    · simp [Finset.mem_Icc, hf.le_iff_le]
    · exact fun _ _ _ _ h => hf.injective h
    · intro i hi
      rw [Finset.mem_Icc] at hi
      change p+j*s+l.val ≤ i.val ∧ i.val ≤ p+j*s+w.val at hi
      refine ⟨⟨i.val-(p+j*s), by omega⟩, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        simp only [Fin.le_def]
        omega
      · apply Fin.ext
        simp only [f]
        omega
    · intros; rfl
  rw [shift, shift] at eq
  exact ⟨f u,f v,f x,f y,hf.monotone hu,hf.monotone hx,
    hd.imp hf.injective.ne hf.injective.ne,eq⟩

end OMA.R_Erdos357_erdos_357_parts_i_R2_H2_R1
