import OMAReductions.R_Erdos1029_erdos_1029_R3_H2_R1_H2_R1

/-! A first moment bound for diagonal Ramsey numbers on an explicit even subsequence. -/
open Finset SimpleGraph
open scoped Classical

-- Erasing the prescribed color on E frees exactly E.card bits.
private lemma fixed_count {α : Type} [Fintype α] [DecidableEq α] (E : Finset α) (b : Bool) :
    (univ.filter fun c : α → Bool => ∀ x ∈ E, c x = b).card * 2 ^ E.card ≤
      Fintype.card (α → Bool) := by
  let B := univ.filter fun c : α → Bool => ∀ x ∈ E, c x = b
  let f : (↥B × (↥E → Bool)) → α → Bool :=
    fun p x => if h : x ∈ E then p.2 ⟨x,h⟩ else p.1.val x
  have hi : Function.Injective f := by
    rintro ⟨⟨c,hc⟩,u⟩ ⟨⟨d,hd⟩,v⟩ h
    apply Prod.ext
    · apply Subtype.ext
      funext x
      by_cases hx : x ∈ E
      · exact ((mem_filter.mp hc).2 x hx).trans ((mem_filter.mp hd).2 x hx).symm
      · simpa [f,hx] using congrFun h x
    · funext x
      simpa [f,x.property] using congrFun h x.val
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, B] using Fintype.card_le_of_injective f hi

private lemma firstMoment (n k : ℕ) (h : n.choose k * 2 < 2 ^ k.choose 2) :
    n < classicalRamsey k k := by
  let C := Finset (Fin n) → Bool
  let I := (univ : Finset (Fin n)).powersetCard k ×ˢ (univ : Finset Bool)
  let bad (p : Finset (Fin n) × Bool) : Finset C :=
    univ.filter fun c => ∀ e ∈ p.1.powersetCard 2, c e = p.2
  have small : (I.biUnion bad).card * 2 ^ k.choose 2 <
      Fintype.card C * 2 ^ k.choose 2 := by
    calc
      _ ≤ (∑ p ∈ I, (bad p).card) * 2 ^ k.choose 2 :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ p ∈ I, (bad p).card * 2 ^ k.choose 2 := sum_mul _ _ _
      _ ≤ ∑ _p ∈ I, Fintype.card C := by
        apply sum_le_sum
        intro p hp
        have he := (mem_powersetCard.mp (mem_product.mp hp).1).2
        simpa only [card_powersetCard, he] using fixed_count (p.1.powersetCard 2) p.2
      _ = n.choose k * 2 * Fintype.card C := by simp [I]
      _ < _ := by
        rw [mul_comm (Fintype.card C)]
        exact Nat.mul_lt_mul_of_pos_right h (by unfold C; exact Fintype.card_pos)
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card
    (show (I.biUnion bad).card < (univ : Finset C).card by
      rw [card_univ]; exact lt_of_mul_lt_mul_right small (by positivity))
  let G : SimpleGraph (Fin n) :=
    { Adj := fun x y => x ≠ y ∧ c {x,y} = true
      symm := by constructor; intro x y hxy; exact ⟨hxy.1.symm, by rw [pair_comm]; exact hxy.2⟩
      loopless := by constructor; intro x hx; exact hx.1 rfl }
  have avoid (s : Finset (Fin n)) (hs : s.card = k) (b : Bool)
      (hb : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c {x,y} = b) : False := by
    apply hc
    refine mem_biUnion.mpr ⟨(s,b), by simp [I,hs], mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro e he
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp he
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp sz
    exact hb x (sub (by simp)) y (sub (by simp)) hxy
  apply OMA.R_Erdos1029_erdos_1029_R3.lt_classicalRamsey_diag
  refine ⟨G, ?_, ?_⟩
  · intro s hs
    exact avoid s hs.2 true fun x hx y hy hxy => (hs.1 hx hy hxy).2
  · intro s hs
    apply avoid s hs.2 false
    intro x hx y hy hxy
    exact Bool.eq_false_iff.mpr fun h' => ((G.compl_adj x y).mp (hs.1 hx hy hxy)).2 ⟨hxy,h'⟩

private lemma estimate (a t : ℕ) (ht : 4 * a ^ 2 < t) :
    (a * 2 ^ t).choose (t+t) * 2 < 2 ^ (t+t).choose 2 := by
  have pos : 0 < t := by omega
  have fac : (4 * a ^ 2) ^ t < (t+t).factorial := by
    calc
      _ < (t+1)^t := Nat.pow_lt_pow_left (by omega) pos.ne'
      _ ≤ t.factorial * (t+1)^t := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ ≤ _ := Nat.factorial_mul_pow_le_factorial
  have ex : (t+t).choose 2 + t = t * (t+t) := by
    rw [Nat.choose_two_right, Nat.mul_sub, Nat.mul_one]
    have eq : (t+t)*(t+t) = 2*(t*(t+t)) := by ring
    rw [eq]
    have := Nat.le_mul_of_pos_right t (show 0 < t+t by omega)
    omega
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (t+t).factorial)
  calc
    _ = (a * 2 ^ t).descFactorial (t+t) * 2 := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]
    _ ≤ (a * 2 ^ t) ^ (t+t) * 2 ^ t :=
      Nat.mul_le_mul (Nat.descFactorial_le_pow _ _) (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) pos)
    _ = (4 * a ^ 2) ^ t * 2 ^ (t+t).choose 2 := by
      rw [mul_pow, ← pow_mul, ← ex, pow_add 2 (Nat.choose _ _), pow_add a,
        mul_pow, pow_right_comm a 2 t, show 4 = (2:ℕ)^2 by decide, pow_right_comm 2 2 t]
      ring
    _ < _ := Nat.mul_lt_mul_of_pos_right fac (by positivity)

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R3_H2_R1_H2_R1.H1 := by
  intro M N
  let t := 4 * M ^ 2 + N + 1
  refine ⟨t+t, by unfold t; omega, ?_⟩
  calc
    _ ≤ (M * 2 ^ t) ^ 2 := by
      rw [mul_pow, pow_add, sq (2^t)]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    _ < _ := Nat.pow_lt_pow_left (firstMoment _ _ (estimate M t (by unfold t; omega))) (by decide)
