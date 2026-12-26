import OMAStatements.S_mo_245350
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_245350

open scoped Classical in
noncomputable def dl (K : Type) [Field K] {V : Type} (v : V) : V → K := fun u => if v = u then 1 else 0

lemma bd_apply (K : Type) [Field K] {V E : Type} [Fintype E] (src tgt : E → V) (x : E → K) (v : V) :
    bd K src tgt x v = ∑ e, x e * (dl K (tgt e) v - dl K (src e) v) := rfl

lemma bd_single (K : Type) [Field K] {V E : Type} [Fintype E] (src tgt : E → V) (e : E) :
    ∃ x, bd K src tgt x = dl K (tgt e) - dl K (src e) := by
  classical
  refine ⟨Pi.single e 1, ?_⟩
  funext v
  rw [bd_apply, Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

lemma joined_range (K : Type) [Field K] {V E : Type} [Fintype E] (src tgt : E → V) (v w : V)
    (h : Joined src tgt v w) : dl K v - dl K w ∈ LinearMap.range (bd K src tgt) := by
  induction h with
  | rel a b h =>
    obtain ⟨e, rfl, rfl⟩ := h
    obtain ⟨x, hx⟩ := bd_single K src tgt e
    rw [← neg_sub, ← hx]
    exact Submodule.neg_mem _ ⟨x, rfl⟩
  | refl a => simp
  | symm a b _ ih => rw [← neg_sub]; exact Submodule.neg_mem _ ih
  | trans a b c _ _ h1 h2 =>
    have := Submodule.add_mem _ h1 h2
    rwa [sub_add_sub_cancel] at this

lemma rank_rel (K : Type) [Field K] {V E : Type} [Fintype V] [Fintype E] (src tgt : E → V) (P : Finset V)
    (hM : Marked src tgt (P : Set V)) :
    Module.finrank K (relCycles K src tgt (P : Set V)) + Fintype.card V = P.card + Fintype.card E := by
  classical
  let r : (V → K) →ₗ[K] ({v // v ∉ P} → K) := LinearMap.funLeft K K Subtype.val
  let g := r ∘ₗ bd K src tgt
  have hk : relCycles K src tgt (P : Set V) = LinearMap.ker g := by
    ext x
    constructor
    · intro h
      rw [LinearMap.mem_ker]
      funext v
      exact h v.1 (by simpa using v.2)
    · intro h v hv
      rw [LinearMap.mem_ker] at h
      exact congrFun h ⟨v, by simpa using hv⟩
  have hs : LinearMap.range g = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y = ∑ v, y v • r (dl K v.1) := by
      funext u
      rw [Finset.sum_apply, Finset.sum_eq_single u]
      · simp [r, dl, LinearMap.funLeft_apply]
      · intro b _ hb
        have : b.1 ≠ u.1 := fun h => hb (Subtype.ext h)
        simp [r, dl, LinearMap.funLeft_apply, this]
      · simp
    rw [hy]
    refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ ?_
    obtain ⟨p, hp, hj⟩ := hM v.1
    obtain ⟨x, hx⟩ := joined_range K src tgt _ _ hj
    refine ⟨x, ?_⟩
    change r (bd K src tgt x) = _
    rw [hx]
    funext u
    have : p ≠ u.1 := fun h => u.2 (h ▸ by simpa using hp)
    simp [r, dl, LinearMap.funLeft_apply, this]
  have h := LinearMap.finrank_range_add_finrank_ker g
  rw [hs, finrank_top, ← hk, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h
  have hc : Fintype.card {v // v ∉ P} = Fintype.card V - P.card := by
    rw [Fintype.card_subtype_compl]; simp
  have := Finset.card_le_univ P
  omega

lemma sum_bd (K : Type) [Field K] {V E : Type} [Fintype V] [Fintype E] (src tgt : E → V) (x : E → K) :
    ∑ v, bd K src tgt x v = 0 := by
  classical
  simp only [bd_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [dl]

lemma bd_sum (K : Type) [Field K] {V E₁ E₂ : Type} [Fintype E₁] [Fintype E₂] (s₁ t₁ : E₁ → V)
    (s₂ t₂ : E₂ → V) (x : E₁ ⊕ E₂ → K) (v : V) :
    bd K (Sum.elim s₁ s₂) (Sum.elim t₁ t₂) x v =
      bd K s₁ t₁ (fun e => x (Sum.inl e)) v + bd K s₂ t₂ (fun e => x (Sum.inr e)) v := by
  simp [bd_apply, Fintype.sum_sum_type]

lemma bd_zero (K : Type) [Field K] {V E : Type} [Fintype E] (src tgt : E → V) (x : E → K) (v : V)
    (h : ∀ e, src e ≠ v ∧ tgt e ≠ v) : bd K src tgt x v = 0 := by
  rw [bd_apply]
  exact Finset.sum_eq_zero fun e _ => by simp [dl, h e]

end OMA_Helpers

open OMA.S_mo_245350 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_245350.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro V E _ _ src tgt P hM
    have h := rank_rel K src tgt P hM
    have hk : ∀ k, Module.finrank K (State K src tgt (P : Set V) k) =
        (P.card + Fintype.card E - Fintype.card V).choose k := by
      intro k
      rw [exteriorPower.finrank_eq]
      congr 1
      omega
    refine ⟨by omega, hk, ?_⟩
    simp only [hk]
    exact Nat.sum_range_choose _
  · intro V E _ _ src tgt hV hJ
    classical
    obtain ⟨p⟩ := hV
    have h := rank_rel K src tgt {p} (fun v => ⟨p, by simp, hJ v p⟩)
    have he : relCycles K src tgt (({p} : Finset V) : Set V) = relCycles K src tgt ∅ := by
      ext x
      constructor
      · intro hx v _
        have hx' : ∀ v, v ≠ p → bd K src tgt x v = 0 := fun v hv => hx v (by simpa using hv)
        by_cases hv : v = p
        · subst hv
          have hs := sum_bd K src tgt x
          rwa [Finset.sum_eq_single v (fun b _ hb => hx' b hb) (by simp)] at hs
        · exact hx' v hv
      · intro hx v _
        exact hx v (by simp)
    rw [he, Finset.card_singleton] at h
    omega
  · intro V E₁ E₂ _ _ s₁ t₁ s₂ t₂ P hP
    have key : ∀ x : E₁ ⊕ E₂ → K, x ∈ relCycles K (Sum.elim s₁ s₂) (Sum.elim t₁ t₂) P ↔
        (fun e => x (Sum.inl e)) ∈ relCycles K s₁ t₁ P ∧
        (fun e => x (Sum.inr e)) ∈ relCycles K s₂ t₂ P := by
      intro x
      constructor
      · intro hx
        refine ⟨fun v hv => ?_, fun v hv => ?_⟩ <;>
        · have h := hx v hv
          rw [bd_sum] at h
          rcases hP v hv with h0 | h0
          · have h1 := bd_zero K s₁ t₁ (fun e => x (Sum.inl e)) v h0
            first | exact h1 | simpa [h1] using h
          · have h1 := bd_zero K s₂ t₂ (fun e => x (Sum.inr e)) v h0
            first | exact h1 | simpa [h1] using h
      · rintro ⟨h1, h2⟩ v hv
        rw [bd_sum, h1 v hv, h2 v hv, add_zero]
    refine ⟨{ toFun := fun x => (⟨_, ((key x.1).1 x.2).1⟩, ⟨_, ((key x.1).1 x.2).2⟩)
              map_add' := fun x y => rfl
              map_smul' := fun c x => rfl
              invFun := fun y => ⟨Sum.elim y.1.1 y.2.1, (key _).2 ⟨y.1.2, y.2.2⟩⟩
              left_inv := ?_
              right_inv := fun y => rfl }, fun x => ⟨rfl, rfl⟩⟩
    intro x
    apply Subtype.ext
    funext e
    cases e <;> rfl
