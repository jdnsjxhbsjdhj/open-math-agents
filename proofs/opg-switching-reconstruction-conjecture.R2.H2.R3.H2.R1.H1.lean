import OMAReductions.R_opg_switching_reconstruction_conjecture_R2_H2_R3_H2_R1

-- Step opg-switching-reconstruction-conjecture.R2.H2.R3.H2.R1.H1
-- Credit: @Falcury

/- The flip sum on the Boolean cube has eigenvalue n−2|J| on the J-th
Walsh character, as in Stanley's approach to switching reconstruction.
Only even J are needed when comparing two colorings up to global reversal.
The named side's sum then rules out reversal. -/
open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma walsh_card (S J : Finset V) (hj : Even J.card)
    (u : V → ℤ) (b : V ≃ V) :
    (∑ i, ∏ x ∈ J, (if i ∈ S then (-1:ℤ) else 1) *
        (if b x = i then (-1:ℤ) else 1) * u (b x)) =
    ((Fintype.card V:ℤ) - 2*J.card) * ∏ x ∈ J, u (b x) := by
  rw [← Equiv.sum_comp b (fun i => ∏ x ∈ J, (if i ∈ S then (-1:ℤ) else 1) *
        (if b x = i then (-1:ℤ) else 1) * u (b x))]
  have one (i : V) : (∏ x ∈ J, if b x = b i then (-1:ℤ) else 1) =
      1 - if i ∈ J then (2:ℤ) else 0 := by
    by_cases h : i ∈ J
    · rw [prod_eq_single_of_mem i h]
      · simp [h]
      · exact fun j _ hji => if_neg (b.injective.ne hji)
    rw [prod_eq_one]
    · simp [h]
    · exact fun j hj => if_neg (b.injective.ne (by rintro rfl; contradiction))
  have even (i : V) : (if b i ∈ S then (-1:ℤ) else 1)^J.card = 1 := by
    split
    · exact hj.neg_one_pow
    · simp
  simp_rw [prod_mul_distrib,prod_const,even,one_mul,one,← sum_mul]
  rw [sum_sub_distrib,← sum_filter]
  simp [mul_comm]

private lemma walsh_eq (P Q : Finset (V ≃ V)) (s t : Finset V)
    (f g : V → ℤ) (σ : V ≃ V) (p : V → V ≃ V)
    (map : ∀ i b, b ∈ Q ↔ b.trans (p i) ∈ P)
    (flipEq : ∀ i j, (if i ∈ s then (-1:ℤ) else 1) *
        (if j = i then (-1:ℤ) else 1) * f j =
      (if σ i ∈ t then (-1:ℤ) else 1) *
        (if p i j = σ i then (-1:ℤ) else 1) * g (p i j))
    (h4 : ¬ 4 ∣ Fintype.card V) (J : Finset V) (hj : Even J.card) :
    (∑ b ∈ Q, ∏ x ∈ J, f (b x)) = ∑ b ∈ P, ∏ x ∈ J, g (b x) := by
  let L := fun (u : V → ℤ) (S : Finset V) (i : V) (b : V ≃ V) =>
    ∏ x ∈ J, (if i ∈ S then (-1:ℤ) else 1) *
        (if b x = i then (-1:ℤ) else 1) * u (b x)
  have eq (i : V) : (∑ b ∈ Q, L f s i b) = ∑ b ∈ P, L g t (σ i) b := by
    let e : (V ≃ V) ≃ (V ≃ V) :=
      ⟨fun b => b.trans (p i),fun b => b.trans (p i).symm,
       fun b => by ext; simp, fun b => by ext; simp⟩
    refine Finset.sum_equiv e (map i) (fun b _ => ?_)
    exact prod_congr rfl fun x _ => flipEq i (b x)
  have z := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  rw [Equiv.sum_comp σ (fun i => ∑ b ∈ P, L g t i b),
    sum_comm,sum_comm (t := P)] at z
  have sm (u : V → ℤ) (S : Finset V) (b : V ≃ V) :
      ∑ i, L u S i b = ((Fintype.card V:ℤ) - 2*J.card) * ∏ x ∈ J, u (b x) :=
    walsh_card S J hj u b
  simp_rw [sm,← mul_sum] at z
  apply mul_left_cancel₀ _ z
  obtain ⟨k,hk⟩ := hj
  omega

private lemma walsh_match (P Q : Finset (V ≃ V)) (f g : V → ℤ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hg : ∀ i, g i = 1 ∨ g i = -1)
    (hi : Equiv.refl V ∈ Q)
    (moment : ∀ J : Finset V, Even J.card →
      (∑ b ∈ Q, ∏ x ∈ J, f (b x)) = ∑ b ∈ P, ∏ x ∈ J, g (b x)) :
    ∃ b ∈ P, (∀ x, f x = g (b x)) ∨ (∀ x, f x = -g (b x)) := by
  let score := fun (u : V → ℤ) (b : V ≃ V) =>
    (∏ x, (1 + f x * u (b x))) + ∏ x, (1 + -(f x * u (b x)))
  let wt := fun J : Finset V => (1 + (-1:ℤ)^J.card) * ∏ x ∈ J, f x
  have expand (u : V → ℤ) (b : V ≃ V) :
      score u b = ∑ J ∈ (univ : Finset V).powerset, wt J * ∏ x ∈ J, u (b x) := by
    unfold score
    rw [prod_one_add,prod_one_add,← sum_add_distrib]
    refine sum_congr rfl fun J _ => ?_
    rw [prod_neg,prod_mul_distrib]
    unfold wt
    ring
  have eq : (∑ b ∈ Q, score f b) = ∑ b ∈ P, score g b := by
    simp_rw [expand]
    rw [sum_comm, sum_comm (s := P)]
    refine sum_congr rfl fun J _ => ?_
    rw [← mul_sum,← mul_sum]
    rcases Nat.even_or_odd J.card with e|o
    · rw [moment J e]
    · simp [wt,o.neg_one_pow]
  have pos : 0 < ∑ b ∈ Q, score f b := by
    apply Finset.sum_pos' _ ⟨Equiv.refl V, hi, ?_⟩
    · intro b _
      unfold score
      apply add_nonneg <;> apply Finset.prod_nonneg <;> intro i _ <;>
        rcases hf i with u|u <;> rcases hf (b i) with v|v <;> norm_num [u,v]
    · have h (x : V) : f x * f x = 1 := by rcases hf x with h|h <;> simp [h]
      unfold score
      apply add_pos_of_pos_of_nonneg
      · apply Finset.prod_pos
        intro x _
        simp [h]
      · apply Finset.prod_nonneg
        intro x _
        simp [h]
  by_contra! h
  have zero (b : V ≃ V) (hb : b ∈ P) : score g b = 0 := by
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h b hb
    have ax : 1 + f x * g (b x) = 0 := by
      rcases hf x with u|u <;> rcases hg (b x) with v|v <;> rw [u,v] <;> norm_num <;> omega
    have ay : 1 + -(f y * g (b y)) = 0 := by
      rcases hf y with u|u <;> rcases hg (b y) with v|v <;> rw [u,v] <;> norm_num <;> omega
    unfold score
    rw [Finset.prod_eq_zero (mem_univ x) ax,Finset.prod_eq_zero (mem_univ y) ay,add_zero]
  rw [eq,Finset.sum_eq_zero zero] at pos
  exact lt_irrefl _ pos

private lemma walsh_finish (s t : Finset V) (P : (V ≃ V) → Prop)
    (closed : ∀ a b c, P a → P b → P c → P (a.trans (b.symm.trans c)))
    (sides : ∀ a, P a → ∀ j, j ∈ s ↔ a j ∈ t) (f g : V → ℤ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hg : ∀ i, g i = 1 ∨ g i = -1)
    (fs : ∑ j ∈ s, f j = 1) (gt : ∑ j ∈ t, g j = 1)
    (σ : V ≃ V) (p : V → V ≃ V) (hp : ∀ i, P (p i))
    (flipEq : ∀ i j, (if i ∈ s then (-1:ℤ) else 1) *
        (if j = i then (-1:ℤ) else 1) * f j =
      (if σ i ∈ t then (-1:ℤ) else 1) *
        (if p i j = σ i then (-1:ℤ) else 1) * g (p i j)) :
    4 ∣ Fintype.card V ∨ ∃ a, P a ∧ ∀ j, f j = g (a j) := by
  by_cases h4 : 4 ∣ Fintype.card V
  · exact Or.inl h4
  right
  have ne : s.Nonempty := by
    by_contra! h
    simp [h] at fs
  obtain ⟨v,_⟩ := ne
  let B := univ.filter P
  let A := univ.filter (fun b : V ≃ V => P (b.trans (p v)))
  have shift (i j : V) (b : V ≃ V) (h : P (b.trans (p i))) : P (b.trans (p j)) := by
    have e : (b.trans (p i)).trans ((p i).symm.trans (p j)) = b.trans (p j) := by
      ext; simp
    rw [← e]
    exact closed _ _ _ h (hp i) (hp j)
  have trans (i : V) (b : V ≃ V) : b ∈ A ↔ b.trans (p i) ∈ B := by
    simp only [A,B,mem_filter,mem_univ,true_and]
    exact ⟨shift v i b,shift i v b⟩
  have hi : Equiv.refl V ∈ A := by simpa [A] using hp v
  obtain ⟨b,hb,eq⟩ := walsh_match B A f g hf hg hi (walsh_eq B A s t f g σ p trans flipEq h4)
  have pb := (mem_filter.mp hb).2
  refine ⟨b,pb,?_⟩
  rcases eq with eq|ng
  · exact eq
  have z : (∑ j ∈ s, f j) = ∑ j ∈ t, -g j :=
    Finset.sum_equiv b (sides b pb) (fun j _ => ng j)
  rw [fs,sum_neg_distrib,gt] at z
  contradiction

theorem OMA.solution : OMA.R_opg_switching_reconstruction_conjecture_R2_H2_R3_H2_R1.H1 := by
  intro V _ _ s t P closed sides f g hf hg fs gt _ _ σ p hp flipEq
  exact walsh_finish s t P closed sides f g hf hg fs gt σ p hp flipEq
