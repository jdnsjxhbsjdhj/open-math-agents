import OMAReductions.R_Erdos1160_erdos_1160_R1
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Nat.Squarefree

/-!
# Counting the groups with cyclic Sylow subgroups in Erdős 1160

For each divisor d of n the semidirect products with cyclic kernel of order d
and cyclic complement of order n/d give at most φ(d) classes. Thus the Z-groups
alone contribute at most n, including every group when n is squarefree.
The remaining upper bound concerns only groups with a noncyclic Sylow subgroup.
-/

namespace OMA.R_Erdos1160_erdos_1160_R1_H1_R3

open OMA.R_Erdos1160_erdos_1160_R1
open scoped SemidirectProduct

lemma classes_finite (n : ℕ) (P : FiniteGrp.{0} → Prop) :
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ P G}).Finite := by
  apply (finite_groups_of_order n).subset
  rintro _ ⟨G, ⟨hG, _⟩, rfl⟩
  exact ⟨G, hG, rfl⟩

lemma split_count (n : ℕ) (P : FiniteGrp.{0} → Prop) :
    Erdos1160.g n ≤
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ P G}).ncard +
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ P G}).ncard := by
  refine le_trans (Set.ncard_le_ncard ?_ ((classes_finite n P).union
    (classes_finite n (fun G => ¬ P G)))) (Set.ncard_union_le _ _)
  rintro _ ⟨G, hG, rfl⟩
  by_cases h : P G
  · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
  · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩

lemma card_cyc (d : ℕ) : Nat.card (Multiplicative (ZMod d)) = d :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod d)

lemma action_bound (n d : ℕ) [NeZero d] : 
    Nat.card (Multiplicative (ZMod (n / d)) →* MulAut (Multiplicative (ZMod d))) ≤ d.totient := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := Multiplicative (ZMod (n / d)))
  calc
    _ ≤ Nat.card (MulAut (Multiplicative (ZMod d))) :=
      Nat.card_le_card_of_injective (fun f : Multiplicative (ZMod (n / d)) →* MulAut (Multiplicative (ZMod d)) => f x)
        (fun f g => (MonoidHom.eq_iff_eq_on_generator hx f g).mpr)
    _ = d.totient := by rw [IsCyclic.card_mulAut, card_cyc]

lemma divisor_instances {n : ℕ} (d : ↥n.divisors) :
    NeZero d.val ∧ NeZero (n / d.val) := by
  have hd := Nat.pos_of_mem_divisors d.property
  obtain ⟨hdn, hn⟩ := Nat.mem_divisors.mp d.property
  exact ⟨⟨hd.ne'⟩, ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) hd).ne'⟩⟩

/-- Use the image of all actions, allowing repetitions and even noncoprime factors. -/
lemma z_count (n : ℕ) :
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ IsZGroup G}).ncard ≤ n := by
  classical
  let Cyc (d : ℕ) := Multiplicative (ZMod d)
  let Action (n d : ℕ) := Cyc (n / d) →* MulAut (Cyc d)
  have : ∀ d : ↥n.divisors, Finite (Action n d.val) := fun d => by
    have := (divisor_instances d).1
    have := (divisor_instances d).2
    exact Finite.of_injective _ DFunLike.coe_injective
  let T := Σ d : ↥n.divisors, Action n d.val
  let F : T → Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) := fun ⟨d, f⟩ => by
    haveI := (divisor_instances d).1
    haveI := (divisor_instances d).2
    haveI : Finite (Cyc d.val ⋊[f] Cyc (n / d.val)) :=
      Finite.of_equiv _ SemidirectProduct.equivProd.symm
    exact Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
      (FiniteGrp.of (Cyc d.val ⋊[f] Cyc (n / d.val)))
  have cover : Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ IsZGroup G} ⊆ F '' Set.univ := by
    rintro _ ⟨G, ⟨hG, hz⟩, rfl⟩
    obtain ⟨N, H, φ, e, hH, hN, _⟩ := isZGroup_iff_exists_mulEquiv.mp hz
    have hn : n = Nat.card N * Nat.card H := by
      rw [← hG, Nat.card_congr e.toEquiv, SemidirectProduct.card]
    let d : ↥n.divisors := ⟨Nat.card N, Nat.mem_divisors.mpr
      ⟨⟨Nat.card H, hn⟩, hG ▸ Nat.card_pos.ne'⟩⟩
    let a : N ≃* Cyc d.val := mulEquivOfCyclicCardEq (card_cyc d.val).symm
    let b : H ≃* Cyc (n / d.val) := mulEquivOfCyclicCardEq (by
      rw [card_cyc, Nat.div_eq_of_eq_mul_right (Nat.card_pos (α := N)) hn])
    let ψ : Action n d.val := (MulAut.congr a).toMonoidHom.comp (φ.comp b.symm.toMonoidHom)
    refine ⟨⟨d, ψ⟩, Set.mem_univ _, Eq.symm ?_⟩
    apply Quotient.sound
    exact finiteGrp_iso_of_mulEquiv (e.trans (SemidirectProduct.congr' a b))
  calc
    _ ≤ (F '' Set.univ).ncard := Set.ncard_le_ncard cover
    _ ≤ (Set.univ : Set T).ncard := Set.ncard_image_le
    _ = ∑ d : ↥n.divisors, Nat.card (Action n d.val) := by
      rw [Set.ncard_univ, Nat.card_sigma]
    _ ≤ ∑ d : ↥n.divisors, d.val.totient := by
      apply Finset.sum_le_sum
      intro d _
      have := (divisor_instances d).1
      exact action_bound n d.val
    _ = n := (Finset.sum_coe_sort n.divisors Nat.totient).trans (Nat.sum_totient n)

lemma squarefree_bound {n : ℕ} (hn : Squarefree n) : Erdos1160.g n ≤ n := by
  refine le_trans (Set.ncard_le_ncard ?_ (classes_finite n (fun G => IsZGroup G))) (z_count n)
  rintro _ ⟨G, hG, rfl⟩
  exact ⟨G, ⟨hG, IsZGroup.of_squarefree (hG.symm ▸ hn)⟩, rfl⟩

/-- The automorphism action vanishes when the group order is coprime to its totient. -/
lemma cyclic_of_coprime {G : Type} [Group G] [Finite G] (hs : Squarefree (Nat.card G))
    (hc : (Nat.card G).Coprime (Nat.card G).totient) : IsCyclic G := by
  obtain ⟨N, H, φ, e, hH, hN, hcop⟩ :=
    isZGroup_iff_exists_mulEquiv.mp (IsZGroup.of_squarefree hs)
  have hφ : φ = 1 := by
    apply DFunLike.ext
    intro x
    change φ x = 1
    apply orderOf_eq_one_iff.mp
    refine Nat.eq_one_of_dvd_coprimes hc
      ((orderOf_map_dvd φ x).trans ((orderOf_dvd_natCard x).trans H.card_subgroup_dvd_card)) ?_
    have h := orderOf_dvd_natCard (φ x)
    rw [IsCyclic.card_mulAut] at h
    exact h.trans (Nat.totient_dvd_of_dvd N.card_subgroup_dvd_card)
  subst φ
  exact (e.trans SemidirectProduct.mulEquivProd).isCyclic.mpr
    (Group.isCyclic_prod_iff.mpr ⟨hN, hH, hcop⟩)

lemma cyclic_count (n : ℕ) :
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ IsCyclic G}).ncard ≤ 1 := by
  apply (Set.ncard_le_one (classes_finite n _)).mpr
  rintro _ ⟨G, ⟨hG, cG⟩, rfl⟩ _ ⟨H, ⟨hH, cH⟩, rfl⟩
  exact Quotient.sound (finiteGrp_iso_of_mulEquiv (G := G) (H := H)
    (mulEquivOfCyclicCardEq (hG.trans hH.symm)))

lemma coprime_bound {n : ℕ} (hs : Squarefree n) (hc : n.Coprime n.totient) :
    Erdos1160.g n ≤ 1 := by
  refine le_trans (Set.ncard_le_ncard ?_ (classes_finite n (fun G => IsCyclic G)))
    (cyclic_count n)
  rintro _ ⟨G, hG, rfl⟩
  exact ⟨G, ⟨hG, cyclic_of_coprime (hG.symm ▸ hs) (hG.symm ▸ hc)⟩, rfl⟩

lemma equal_card_equiv (p : ℕ) [hp : Fact p.Prime] {V W : Type}
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod p) V] [Module (ZMod p) W]
    [Finite V] [Finite W] (h : Nat.card V = Nat.card W) : Nonempty (V ≃ₗ[ZMod p] W) := by
  apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
  apply Nat.pow_right_injective (a := Nat.card (ZMod p)) (by rw [Nat.card_zmod]; exact hp.out.two_le)
  exact (Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)).symm.trans
    (h.trans (Module.natCard_eq_pow_finrank (K := ZMod p) (V := W)))

/-- Noncyclic groups of order p² are vector spaces over the same prime field. -/
lemma elementary_equiv {p : ℕ} (hp : p.Prime) {G H : Type} [Group G] [Group H]
    [Finite G] [Finite H] (hG : Nat.card G = p ^ 2) (hH : Nat.card H = p ^ 2)
    (cG : ¬ IsCyclic G) (cH : ¬ IsCyclic H) : Nonempty (G ≃* H) := by
  have : Fact p.Prime := ⟨hp⟩
  let := IsPGroup.commGroupOfCardEqPrimeSq hG
  let := IsPGroup.commGroupOfCardEqPrimeSq hH
  have eG := (not_isCyclic_iff_exponent_eq_prime hp hG).mp cG
  have eH := (not_isCyclic_iff_exponent_eq_prime hp hH).mp cH
  let : Module (ZMod p) (Additive G) := AddCommGroup.zmodModule (fun x => by
    change x.toMul ^ p = 1
    exact eG ▸ Monoid.pow_exponent_eq_one x.toMul)
  let : Module (ZMod p) (Additive H) := AddCommGroup.zmodModule (fun x => by
    change x.toMul ^ p = 1
    exact eH ▸ Monoid.pow_exponent_eq_one x.toMul)
  obtain ⟨f⟩ := equal_card_equiv p (V := Additive G) (W := Additive H) (hG.trans hH.symm)
  exact ⟨f.toAddEquiv.toMultiplicative⟩

lemma prime_square_bound {p : ℕ} (hp : p.Prime) : Erdos1160.g (p ^ 2) ≤ 2 := by
  refine (split_count (p ^ 2) (fun G => IsCyclic G)).trans ?_
  change _ ≤ 1 + 1
  refine Nat.add_le_add (cyclic_count _) ?_
  apply (Set.ncard_le_one (classes_finite _ _)).mpr
  rintro _ ⟨G, ⟨hG, cG⟩, rfl⟩ _ ⟨H, ⟨hH, cH⟩, rfl⟩
  obtain ⟨e⟩ := elementary_equiv hp hG hH cG cH
  exact Quotient.sound (finiteGrp_iso_of_mulEquiv (G := G) (H := H) e)

lemma dyadic_lower {m : ℕ} (hm : 2 ≤ m) : 2 ≤ Erdos1160.g (2 ^ m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    let Cyc (d : ℕ) := Multiplicative (ZMod d)
    let isoClass := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
    let A := FiniteGrp.of (Cyc 4)
    let B := FiniteGrp.of (Cyc 2 × Cyc 2)
    have hne : isoClass A ≠ isoClass B := by
      intro h
      obtain ⟨i⟩ := Quotient.exact h
      obtain ⟨e⟩ := mulEquiv_of_finiteGrp_iso i
      have hc : IsCyclic (Cyc 2 × Cyc 2) := e.isCyclic.mp (inferInstanceAs (IsCyclic (Cyc 4)))
      have hcop := (Group.isCyclic_prod_iff.mp hc).2.2
      rw [card_cyc] at hcop
      exact (by decide : ¬ Nat.Coprime 2 2) hcop
    refine (Set.ncard_pair hne).symm.le.trans ?_
    apply Set.ncard_le_ncard _ (finite_groups_of_order _)
    refine Set.insert_subset ⟨A, card_cyc 4, rfl⟩ (Set.singleton_subset_iff.mpr ⟨B, ?_, rfl⟩)
    change Nat.card (Cyc 2 × Cyc 2) = 2 ^ 2
    rw [Nat.card_prod, card_cyc]
    rfl
  | succ m _ ih =>
    rw [pow_succ']
    exact ih.trans (g_le_g_two_mul _)

lemma small_bound {n : ℕ} (ho : Odd n) (hn : n < 16) : Erdos1160.g n ≤ 2 := by
  by_cases h : n = 9
  · subst n
    exact prime_square_bound Nat.prime_three
  have hx : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 11 ∨ n = 13 ∨ n = 15 := by
    obtain ⟨k, hk⟩ := ho
    omega
  apply le_trans _ (show 1 ≤ 2 by decide)
  apply coprime_bound
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact squarefree_one
    · exact Nat.prime_three.squarefree
    · exact Nat.prime_five.squarefree
    · exact Nat.prime_seven.squarefree
    · exact (by decide : Nat.Prime 11).squarefree
    · exact (by decide : Nat.Prime 13).squarefree
    · exact (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr
        ⟨Nat.prime_three.squarefree, Nat.prime_five.squarefree⟩
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Four finite lower bounds, at orders 32, 64, 128 and 256. -/
def H1 : Prop :=
  ∀ m : ℕ, 5 ≤ m → m < 9 → 2 ^ m + 2 ^ (m - 1) ≤ Erdos1160.g (2 ^ m)

/-- A lower bound for the number of 2-groups, independent of the odd order. -/
def H2 : Prop :=
  ∀ m : ℕ, 9 ≤ m → 2 ^ m + 2 ^ (m ^ 2 * (m - 6) / 24) ≤ Erdos1160.g (2 ^ m)

/-- Only the classes with a noncyclic Sylow subgroup need an upper estimate.
The order is neither squarefree nor the square of a prime. -/
def H3 : Prop :=
  ∀ n m : ℕ, 5 ≤ m → Odd n → 2 ^ (m - 1) < n → n < 2 ^ m →
    ¬ Squarefree n → (∀ p : ℕ, p.Prime → n ≠ p ^ 2) →
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ IsZGroup G}).ncard ≤
      if m < 9 then 2 ^ (m - 1) else 2 ^ (m ^ 2 * (m - 6) / 24)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_R1.H1 := by
  intro h1 h2 h3 n m hm ho hlo hhi
  by_cases hs : m < 5
  · have hn : n < 16 := hhi.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show m ≤ 4 by omega))
    exact (small_bound ho hn).trans (dyadic_lower hm)
  have hm5 : 5 ≤ m := by omega
  let extra := if m < 9 then 2 ^ (m - 1) else 2 ^ (m ^ 2 * (m - 6) / 24)
  have lower : 2 ^ m + extra ≤ Erdos1160.g (2 ^ m) := by
    unfold extra
    split
    · exact h1 m hm5 (by omega)
    · exact h2 m (by omega)
  by_cases hsf : Squarefree n
  · exact (squarefree_bound hsf).trans (by omega)
  by_cases hp : ∃ p : ℕ, p.Prime ∧ n = p ^ 2
  · obtain ⟨p, hprime, rfl⟩ := hp
    exact (prime_square_bound hprime).trans (dyadic_lower hm)
  have hrest := h3 n m hm5 ho hlo hhi hsf (fun p hprime heq => hp ⟨p, hprime, heq⟩)
  exact (split_count n (fun G => IsZGroup G)).trans
    ((Nat.add_le_add ((z_count n).trans hhi.le) hrest).trans lower)

end OMA.R_Erdos1160_erdos_1160_R1_H1_R3
