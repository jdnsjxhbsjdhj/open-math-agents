import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2_H2_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2_H2_R1_H1

open Equiv

/-- The graph of a linear map `M : (ZMod 2)^a -> (ZMod 2)^b`. -/
def graph (a b : ℕ) (M : Fin b → Fin a → ZMod 2) : AddSubgroup (Fin a ⊕ Fin b → ZMod 2) where
  carrier := {v | ∀ j, v (Sum.inr j) = ∑ i, M j i * v (Sum.inl i)}
  add_mem' := by
    intro v w hv hw j
    simp only [Set.mem_ofPred_eq] at hv hw ⊢
    rw [Pi.add_apply, hv j, hw j, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.add_apply, mul_add]
  zero_mem' := by
    intro j
    simp
  neg_mem' := by
    intro v hv j
    simp only [Set.mem_ofPred_eq] at hv
    rw [Pi.neg_apply, hv j, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.neg_apply, mul_neg]

lemma graph_injective (a b : ℕ) : Function.Injective (graph a b) := by
  intro M M' h
  funext j i
  let e : Fin a ⊕ Fin b → ZMod 2 := fun s => match s with
    | Sum.inl i' => if i' = i then 1 else 0
    | Sum.inr j' => M j' i
  have he : e ∈ graph a b M := by
    intro j'
    simp [e]
  rw [h] at he
  have h2 := he j
  simpa [e] using h2

/-- Equivalence between `Fin a -> ZMod 2` and `AddSubgroup.toSubgroup (graph a b M)`. -/
def graphToSubgroupEquiv (a b : ℕ) (M : Fin b → Fin a → ZMod 2) :
    (Fin a → ZMod 2) ≃ AddSubgroup.toSubgroup (graph a b M) where
  toFun u := ⟨Multiplicative.ofAdd (Sum.elim u (fun j => ∑ i, M j i * u i)), by
    intro j
    simp⟩
  invFun v := fun i => Multiplicative.toAdd v.1 (Sum.inl i)
  left_inv u := by
    funext i
    simp
  right_inv v := by
    apply Subtype.ext
    apply Multiplicative.toAdd.injective
    funext s
    cases s with
    | inl i => simp
    | inr j => exact (v.2 j).symm

lemma card_graph_toSubgroup (a b : ℕ) (M : Fin b → Fin a → ZMod 2) :
    Nat.card (AddSubgroup.toSubgroup (graph a b M)) = 2 ^ a := by
  rw [← Nat.card_congr (graphToSubgroupEquiv a b M), Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin]

/-- Translation of the second coordinate. -/
def shift {ι : Type*} (c : ι → ZMod 2) : Perm (ι × ZMod 2) where
  toFun p := (p.1, c p.1 + p.2)
  invFun p := (p.1, p.2 - c p.1)
  left_inv p := by simp
  right_inv p := by simp

def T (ι : Type*) : Multiplicative (ι → ZMod 2) →* Perm (ι × ZMod 2) where
  toFun c := shift (Multiplicative.toAdd c)
  map_one' := Equiv.ext fun p => by simp [shift]
  map_mul' c d := Equiv.ext fun p => by simp [shift, Perm.mul_apply, add_assoc]

lemma T_injective (ι : Type*) : Function.Injective (T ι) := by
  rw [injective_iff_map_eq_one]
  intro c hc
  apply Multiplicative.toAdd.injective
  funext i
  have h2 := congrArg (fun f : Perm (ι × ZMod 2) => (f (i, 0)).2) hc
  simpa [T, shift] using h2

lemma sq_eq_one_mult {ι : Type*} (x : Multiplicative (ι → ZMod 2)) : x ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  rw [sq, toAdd_mul, toAdd_one]
  funext i
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h2 (Multiplicative.toAdd x i)

lemma not_isCyclic_of_sq_eq_one {G : Type*} [Group G] [Finite G]
    (hsq : ∀ g : G, g ^ 2 = 1) (hcard : 4 ≤ Nat.card G) : ¬ IsCyclic G := by
  intro hcyc
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have htop : Subgroup.zpowers g = ⊤ := by
    ext x
    simp only [Subgroup.mem_top, iff_true]
    exact hg x
  have h1 : Nat.card G = Nat.card (Subgroup.zpowers g) := by
    rw [htop]
    exact (Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv).symm
  have h2 : Nat.card (Subgroup.zpowers g) = orderOf g := Nat.card_zpowers g
  have hle : orderOf g ≤ 2 := orderOf_le_of_pow_eq_one (by decide) (hsq g)
  omega

end OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2_H2_R1_H1

open Equiv OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2_H2_R1_H1 in
theorem OMA.solution :
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2_H2_R1.H1 := by
  intro n hn
  set a := n / 4
  set b := n / 2 - n / 4
  have ha2 : 2 ≤ a := by omega
  have hcard : Fintype.card ((Fin a ⊕ Fin b) × ZMod 2) ≤ Fintype.card (Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, ZMod.card]
    omega
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  let φ : Multiplicative (Fin a ⊕ Fin b → ZMod 2) →* Perm (Fin n) :=
    (Perm.viaEmbeddingHom ι).comp (T (Fin a ⊕ Fin b))
  have hφ : Function.Injective φ :=
    (Perm.viaEmbeddingHom_injective ι).comp (T_injective _)
  have hnoncyc : ∀ M : Fin b → Fin a → ZMod 2,
      ¬ IsCyclic ((AddSubgroup.toSubgroup (graph a b M)).map φ) := by
    intro M
    let e := (AddSubgroup.toSubgroup (graph a b M)).equivMapOfInjective φ hφ
    apply not_isCyclic_of_sq_eq_one
    · intro g
      obtain ⟨x, rfl⟩ := e.surjective g
      rw [← map_pow]
      have hx : x ^ 2 = 1 := by
        apply Subtype.ext
        exact sq_eq_one_mult x.1
      rw [hx, map_one]
    · rw [← Nat.card_congr e.toEquiv, card_graph_toSubgroup]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha2
  let F : (Fin b → Fin a → ZMod 2) → {H : Subgroup (Perm (Fin n)) // ¬ IsCyclic H} :=
    fun M => ⟨(AddSubgroup.toSubgroup (graph a b M)).map φ, hnoncyc M⟩
  have hF : Function.Injective F := by
    intro M M' h
    have hval : (AddSubgroup.toSubgroup (graph a b M)).map φ =
        (AddSubgroup.toSubgroup (graph a b M')).map φ := congrArg Subtype.val h
    exact graph_injective a b (AddSubgroup.toSubgroup.injective (Subgroup.map_injective hφ hval))
  have hle := Nat.card_le_card_of_injective F hF
  calc 2 ^ (a * b)
        = Nat.card (Fin b → Fin a → ZMod 2) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, ZMod.card,
            Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    _ ≤ Nat.card {H : Subgroup (Perm (Fin n)) // ¬ IsCyclic H} := hle
