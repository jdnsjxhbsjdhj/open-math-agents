import OMAReductions.R_arxiv_1809_08324_R1_H2_R1

import Mathlib.Tactic

-- Reduction arxiv-1809.08324.R1.H2.R1.H2.R1 of step arxiv-1809.08324.R1.H2.R1.H2
-- Credit: @JuanARoig

namespace OMA.R_arxiv_1809_08324_R1_H2_R1_H2_R1

open Finset

-- The ordinary one-part Caccetta–Häggkvist bound, applied to two-step moves.
def H1 : Prop :=
  ∀ (k : ℕ), 4 ≤ k → ∀ (A : Type) [Fintype A] [Nonempty A]
    (w : A → A → Prop) [∀ a, DecidablePred (w a)],
    (∀ a, Fintype.card A ≤ k * (univ.filter (w a)).card) →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ x : ℕ → A, x j = x 0 ∧ ∀ i < j, w (x i) (x (i+1))

-- The residual case has a small two-step neighborhood U but some member
-- of U is reached through strictly more than kα of the first neighbors.
-- Also, at least one B-vertex leaves room for k other vertices of A.
def H2 : Prop := ∀ (k : ℕ), 4 ≤ k → ∀ α β : ℝ, 0 < α → 0 < β → 1 < k*α+β → 2*α+β ≤ 1 →
    ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (r : A → B → Prop) (s : B → A → Prop) [∀ a, DecidablePred (r a)] [∀ b, DecidablePred (s b)]
    [∀ z, DecidablePred (fun b => s b z)] [∀ a, DecidablePred (fun z => ∃ b, r a b ∧ s b z)],
    (∀ a, β * Fintype.card B ≤ (Finset.univ.filter (r a)).card) →
    (∀ b, α * Fintype.card A ≤ (Finset.univ.filter (s b)).card) →
    (¬ ∃ (p : ℕ) (_ : p.Prime) (f : A ≃ ZMod p) (g : B ≃ ZMod p) (R T : Finset (ZMod p)),
      R.Nonempty ∧ T.Nonempty ∧ p < k*T.card + R.card ∧
      (∀ a b, g b - f a ∈ R → r a b) ∧ (∀ b a, f a - g b ∈ T → s b a)) →
    (∃ b, k + (univ.filter (s b)).card ≤ Fintype.card A) →
    (∃ a : A, let R := univ.filter (r a)
              let U := univ.filter (fun z => ∃ b, r a b ∧ s b z)
              k * U.card < Fintype.card A ∧
              ∃ z ∈ U, (k:ℝ) * α * R.card < ((R.filter (fun b => s b z)).card : ℝ)) →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ (a : ℕ → A) (b : ℕ → B), a j = a 0 ∧ ∀ i < j, r (a i) (b i) ∧ s (b i) (a (i+1))



theorem overlap {A B : Type} [Fintype A] [Nonempty A] [Fintype B]
    (s : B → A → Prop) [∀ b, DecidablePred (s b)] [∀ z, DecidablePred (fun b => s b z)]
    (R : Finset B) (U : Finset A) (k : ℕ) (α : ℝ)
    (hr : R.Nonempty) (ha : 0 < α)
    (hs : ∀ b, α * Fintype.card A ≤ (univ.filter (s b)).card)
    (hsub : ∀ b ∈ R, ∀ z, s b z → z ∈ U)
    (hsmall : k * U.card < Fintype.card A) :
    ∃ z ∈ U, (k:ℝ) * α * R.card < ((R.filter (fun b => s b z)).card : ℝ) := by
  classical
  have count :
      (∑ z ∈ U, ((R.filter (fun b => s b z)).card : ℝ)) =
      ∑ b ∈ R, ((univ.filter (s b)).card : ℝ) := by
    calc
      _ = ∑ z ∈ U, ∑ b ∈ R, if s b z then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro z _
        rw [← sum_filter]
        simp
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro b hb
        have eq : U.filter (s b) = univ.filter (s b) := by
          ext z
          simp only [mem_filter,mem_univ,true_and]
          exact ⟨And.right,fun h => ⟨hsub b hb z h,h⟩⟩
        rw [← sum_filter,eq]
        simp
  by_contra! h
  have lo : (∑ _b ∈ R, α * Fintype.card A) ≤ ∑ b ∈ R, ((univ.filter (s b)).card : ℝ) :=
    sum_le_sum fun b _ => hs b
  rw [← count] at lo
  have hi := lo.trans (sum_le_sum h)
  simp only [sum_const,nsmul_eq_mul] at hi
  have pos : 0 < α * (R.card : ℝ) := mul_pos ha (by exact_mod_cast card_pos.mpr hr)
  have le : (k:ℝ) * U.card < Fintype.card A := by exact_mod_cast hsmall
  linarith only [hi, mul_lt_mul_of_pos_right le pos]



theorem path_reserve {A B : Type} [Fintype A] [Nonempty A]
    (r : A → B → Prop) (s : B → A → Prop) [∀ b, DecidablePred (s b)]
    (k : ℕ) (hk : 0 < k) (hr : ∀ a, ∃ b, r a b) (hs : ∀ b, ∃ a, s b a)
    (bound : ∀ b, Fintype.card A < k + (univ.filter (s b)).card) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ (a : ℕ → A) (b : ℕ → B), a j = a 0 ∧
      ∀ i < j, r (a i) (b i) ∧ s (b i) (a (i+1)) := by
  classical
  choose f hf using hr
  choose g hg using hs
  let x : ℕ → A := Nat.rec (Classical.arbitrary A) (fun _ a => g (f a))
  let y := fun i => f (x i)
  have step (i : ℕ) : s (y i) (x (i+1)) := hg (y i)
  by_contra no
  have avoid (i j : ℕ) (hij : i ≤ j) (hj : j < k) (edge : s (y j) (x i)) : False := by
    let l := j+1-i
    let a := fun t => if t = l then x i else x (i+t)
    have hl : 0 < l := by unfold l; omega
    refine no ⟨l,hl,by unfold l; omega,a,fun t => y (i+t),by simp [a],?_⟩
    intro t ht
    rw [show a t = x (i+t) by simp [a,ht.ne]]
    refine ⟨hf _,?_⟩
    by_cases h : t+1 = l
    · have he : i+t = j := by unfold l at h; omega
      simpa [a,h,he] using edge
    · simpa [a,h,Nat.add_assoc] using step (i+t)
  have inj : Set.InjOn x (range k) := by
    intro i hi j hj he
    have aux (u v : ℕ) (huv : u < v) (hv : v < k) (eq : x u = x v) : False := by
      apply avoid u (v-1) (by omega) (by omega)
      rw [eq, ← Nat.sub_add_cancel (show 1 ≤ v by omega)]
      simpa using step (v-1)
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (aux i j h (mem_range.mp hj) he)
    · exact h
    · exact False.elim (aux j i h (mem_range.mp hi) he.symm)
  let b := y (k-1)
  have dis : Disjoint ((range k).image x) (univ.filter (s b)) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact avoid i (k-1) (by have := mem_range.mp hi; omega) (by omega) (mem_filter.mp hz').2
  have hl := card_le_univ (((range k).image x) ∪ (univ.filter (s b)))
  rw [card_union_of_disjoint dis,card_image_of_injOn inj,card_range] at hl
  exact (bound b).not_ge hl



theorem main : H1 → H2 → OMA.R_arxiv_1809_08324_R1_H2_R1.H2 := by
  intro ch heavy k hk α β ha hb hab hab' A B _ _ _ _ r s _ _ hr hs hcyc
  classical
  have rp (a : A) : (univ.filter (r a)).Nonempty := card_pos.mp (by
    have h := (mul_pos hb (show 0 < (Fintype.card B : ℝ) by positivity)).trans_le (hr a)
    exact_mod_cast h)
  have re (a : A) : ∃ b, r a b := by
    obtain ⟨b,hb'⟩ := rp a
    exact ⟨b,(mem_filter.mp hb').2⟩
  have se (b : B) : ∃ a, s b a := by
    have h := (mul_pos ha (show 0 < (Fintype.card A : ℝ) by positivity)).trans_le (hs b)
    obtain ⟨a,ha'⟩ := card_pos.mp (show 0 < (univ.filter (s b)).card by exact_mod_cast h)
    exact ⟨a,(mem_filter.mp ha').2⟩
  by_cases reserve : ∃ b, k + (univ.filter (s b)).card ≤ Fintype.card A
  · let w := fun a z => ∃ b, r a b ∧ s b z
    by_cases dense : ∀ a, Fintype.card A ≤ k * (univ.filter (w a)).card
    · obtain ⟨j,hj,hjk,x,hx,hstep⟩ := ch k hk A w dense
      have lift (i : ℕ) : ∃ b, i < j → r (x i) b ∧ s b (x (i+1)) := by
        by_cases hi : i < j
        · obtain ⟨b,hb'⟩ := hstep i hi
          exact ⟨b,fun _ => hb'⟩
        · exact ⟨Classical.arbitrary B,fun h => False.elim (hi h)⟩
      choose y hy using lift
      exact ⟨j,hj,hjk,x,y,hx,hy⟩
    · push Not at dense
      obtain ⟨a,hsmall⟩ := dense
      apply heavy k hk α β ha hb hab hab' A B r s hr hs hcyc reserve
      refine ⟨a,hsmall,?_⟩
      apply overlap s (univ.filter (r a)) (univ.filter (w a)) k α (rp a) ha hs _ hsmall
      intro b hbr z hz
      exact mem_filter.mpr ⟨mem_univ _,b,(mem_filter.mp hbr).2,hz⟩
  · push Not at reserve
    exact path_reserve r s k (by omega) re se reserve

end OMA.R_arxiv_1809_08324_R1_H2_R1_H2_R1
