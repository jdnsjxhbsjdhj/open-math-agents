import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2

/-!
Count groups of order 2^(n+2) by first retaining a specified epimorphism to
a group of order 2^n. For each possible source there are at most |source|^4
choices of the kernel. Once this is fixed the quotient determines the target
up to isomorphism, and only its automorphisms can change the marking.
-/

open Filter Erdos1160 CategoryTheory

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H3_R3

/-- A subfamily at one order suffices, even allowing a loss of 2^(n²/16).
We ask for a large elementary abelian quotient and a bound on automorphisms. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ (k : ℕ) (G : Fin k → FiniteGrp.{0}),
    g (2^n) ≤ 2^(n^2 / 16) * k ∧
    (∀ i j : Fin k, (G i ≃* G j) → i = j) ∧
    ∀ i : Fin k, Nat.card (G i) = 2^n ∧
      Nat.card (G i ≃* G i) ≤ 2^(n^2 / 4) ∧
      ∃ f : G i →* Multiplicative (Fin (3*n / 5) → ZMod 2), Function.Surjective f

/-- Marked extensions of a single group. The marking fixes the quotient map,
so distinct maps related by an automorphism of the target may be counted.
The intended construction pulls back pairs of triangular bilinear forms
on the elementary abelian quotient to give central extensions by C₂ × C₂. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : FiniteGrp.{0}, Nat.card G = 2^n →
    (∃ f : G →* Multiplicative (Fin (3*n / 5) → ZMod 2), Function.Surjective f) →
    ∃ (E : Fin (2^(n^2 / 3)) → FiniteGrp.{0}) (p : ∀ j, E j →* G),
      (∀ j, Nat.card (E j) = 2^(n+2)) ∧ (∀ j, Function.Surjective (p j)) ∧
      ∀ j l, ∀ e : E j ≃* E l, (∀ x, p l (e x) = p j x) → j = l

lemma count_fibers {A : Type*} {B : Type*} [Finite A] [Finite B]
    (f : A → B) (r : ℕ) (h : ∀ a, Nat.card {x // f x = f a} ≤ r) :
    Nat.card A ≤ Nat.card B * r := by
  classical
  let _ := Fintype.ofFinite B
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  calc
    _ ≤ ∑ _b : B, r := by
      apply Finset.sum_le_sum
      intro b _
      by_cases hb : ∃ a, f a = b
      · obtain ⟨a, rfl⟩ := hb
        exact h a
      · have : IsEmpty {x // f x = b} := ⟨fun x => hb ⟨x.val, x.property⟩⟩
        simp
    _ = _ := by simp [Nat.card_eq_fintype_card]

lemma same_kernel {D G H : Type} [Group D] [Group G] [Group H]
    (p : D →* G) (q : D →* H) (hp : Function.Surjective p)
    (hq : Function.Surjective q) (h : p.ker = q.ker) :
    ∃ e : G ≃* H, ∀ x, e (p x) = q x := by
  let a := QuotientGroup.quotientKerEquivOfSurjective p hp
  let b := QuotientGroup.quotientKerEquivOfSurjective q hq
  refine ⟨a.symm.trans ((QuotientGroup.quotientMulEquivOfEq h).trans b), fun x => ?_⟩
  change b (QuotientGroup.quotientMulEquivOfEq h (a.symm (a (QuotientGroup.mk x)))) = _
  rw [a.symm_apply_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

lemma count_kernels {A : Type*} [Finite A] (D : FiniteGrp.{0})
    (K : A → Subgroup D) (hk : ∀ a, Nat.card (K a) = 4)
    (r : ℕ) (h : ∀ a, Nat.card {x // K x = K a} ≤ r) :
    Nat.card A ≤ Nat.card D ^ 4 * r := by
  let t (a : A) := (Finite.equivFinOfCardEq (hk a)).symm
  let s (a : A) (i : Fin 4) : D := t a i
  have hr (a : A) : Set.range (s a) = (K a : Set D) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (t a i).property
    · intro hx
      obtain ⟨i, hi⟩ := (t a).surjective ⟨x, hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  rw [← Nat.card_fin 4, ← Nat.card_fun]
  apply count_fibers s
  intro a
  have he (x : A) (hx : s x = s a) : K x = K a := by
    apply SetLike.coe_injective
    rw [← hr, ← hr, hx]
  exact (Nat.card_le_card_of_injective
    (fun x : {x // s x = s a} => (⟨x.val, he _ x.property⟩ : {x // K x = K a}))
    (fun _ _ hxy => Subtype.ext (congrArg (fun u : {x // K x = K a} => u.val) hxy))).trans (h a)

/-- Over one fixed source, each kernel accounts for at most one target
and at most as many markings as that target has automorphisms. -/
lemma count_markings {A : Type*} [Finite A] {k l n r : ℕ}
    (D : FiniteGrp.{0}) (hd : Nat.card D = 2^(n+2))
    (G : Fin k → FiniteGrp.{0}) (hg : ∀ i, Nat.card (G i) = 2^n)
    (hs : ∀ i j, (G i ≃* G j) → i = j)
    (ha : ∀ i, Nat.card (G i ≃* G i) ≤ r)
    (E : Fin k → Fin l → FiniteGrp.{0}) (p : ∀ i j, E i j →* G i)
    (hp : ∀ i j, Function.Surjective (p i j))
    (hu : ∀ i j m, ∀ e : E i j ≃* E i m, (∀ z, p i m (e z) = p i j z) → j = m)
    (i : A → Fin k) (j : A → Fin l)
    (hinj : ∀ x y, i x = i y → j x = j y → x = y)
    (e : ∀ x, D ≃* E (i x) (j x)) :
    Nat.card A ≤ Nat.card D ^ 4 * r := by
  classical
  let q (x : A) := (p (i x) (j x)).comp (e x).toMonoidHom
  have hq (x : A) : Function.Surjective (q x) :=
    (hp _ _).comp (e x).surjective
  have hk (x : A) : Nat.card (q x).ker = 4 := by
    have h := (q x).ker.card_mul_index
    rw [Subgroup.index_eq_card, Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective (q x) (hq x)).toEquiv, hg, hd,
      pow_add, mul_comm (2^n)] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos n) h
  apply count_kernels D (fun x => (q x).ker) hk
  intro a
  let B := {x // (q x).ker = (q a).ker}
  have mark (u : Fin k) (v : Fin l) (f : D ≃* E u v)
      (h : ((p u v).comp f.toMonoidHom).ker = (q a).ker) :
      u = i a ∧ ∃ (b : G (i a) ≃* G (i a)) (t : D ≃* E (i a) v),
        ∀ z, b (q a z) = p (i a) v (t z) := by
    obtain ⟨b, hb⟩ := same_kernel (q a) ((p u v).comp f.toMonoidHom)
      (hq a) ((hp _ _).comp f.surjective) h.symm
    have he := hs _ _ b
    subst u
    exact ⟨rfl, b, f, hb⟩
  have hmark (x : B) := mark _ _ (e x.val) x.property
  choose b t ht using fun x : B => (hmark x).2
  refine (Nat.card_le_card_of_injective b ?_).trans (ha _)
  intro x y hxy
  apply Subtype.ext
  refine hinj _ _ ((hmark x).1.trans (hmark y).1.symm) ?_
  apply hu (i a) _ _ ((t x).symm.trans (t y))
  intro z
  obtain ⟨w, rfl⟩ := (t x).surjective z
  rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, ← ht, ← ht, hxy]

lemma group_iso {G H : FiniteGrp.{0}} (f : G ≃* H) : Nonempty (G ≅ H) := by
  exact ⟨{ hom := FiniteGrp.ofHom f.toMonoidHom
           inv := FiniteGrp.ofHom f.symm.toMonoidHom
           hom_inv_id := by ext x; exact f.symm_apply_apply x
           inv_hom_id := by ext x; exact f.apply_symm_apply x }⟩

lemma finite_classes (n : ℕ) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
  classical
  let tables := {m : Fin n → Fin n → Fin n // ∃ g : Group (Fin n), g.mul = m}
  let cls (m : tables) := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0})
    (@FiniteGrp.of (Fin n) m.property.choose _)
  refine (Set.finite_range cls).subset ?_
  rintro _ ⟨G, hG, rfl⟩
  let e : G ≃ Fin n := Finite.equivFinOfCardEq hG
  let m : tables := ⟨e.symm.group.mul, e.symm.group, rfl⟩
  refine ⟨m, Eq.symm (Quotient.sound ?_)⟩
  let H := @FiniteGrp.of (Fin n) m.property.choose _
  have f : G ≃* H :=
    { toEquiv := e
      map_mul' := fun x y => by
        change e (x * y) = m.property.choose.mul (e x) (e y)
        rw [m.property.choose_spec]
        change e (x * y) = e (e.symm (e x) * e.symm (e y))
        simp }
  exact group_iso f

lemma group_equiv {G H : FiniteGrp.{0}}
    (h : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G =
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) H) : Nonempty (G ≃* H) := by
  obtain ⟨e⟩ := Quotient.exact h
  exact ⟨{ toFun := e.hom.hom.hom
           invFun := e.inv.hom.hom
           left_inv := fun x => congrArg (fun f : G ⟶ G => f.hom.hom x) e.hom_inv_id
           right_inv := fun x => congrArg (fun f : H ⟶ H => f.hom.hom x) e.inv_hom_id
           map_mul' := e.hom.hom.hom.map_mul }⟩

lemma budget (n : ℕ) (hn : 400 ≤ n) :
    2*(n+2) + n^2 / 16 + (4*(n+2) + n^2 / 4) ≤ n^2 / 3 := by
  have h : 400*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right n hn
  omega

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R2.H3 := by
  classical
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h₁.and h₂)
  refine eventually_atTop.mpr ⟨N + 402, fun m hm => ?_⟩
  let n := m - 2
  have hn : 400 ≤ n := by dsimp [n]; omega
  obtain ⟨⟨k, G, hsize, hsep, hG⟩, hext⟩ := hN n (by dsimp [n]; omega)
  choose E p hE hp hu using fun i => hext (G i) (hG i).1 (hG i).2.2
  let L := 2^(n^2 / 3)
  let S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {D : FiniteGrp.{0} | Nat.card D = 2^(n+2)}
  have : Finite S := (finite_classes _).to_subtype
  let c (x : Fin k × Fin L) : S :=
    ⟨Quotient.mk _ (E x.1 x.2), E x.1 x.2, hE x.1 x.2, rfl⟩
  let R := 4*(n+2) + n^2 / 4
  have hcount : k * L ≤ g (2^(n+2)) * 2^R := by
    have h := count_fibers c (2^R)
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_coe_set_eq] at h
    apply h
    intro a
    let A := {x // c x = c a}
    have he (x : A) : Nonempty (E a.1 a.2 ≃* E x.val.1 x.val.2) :=
      group_equiv (congrArg (fun t : S => t.val) x.property.symm)
    have hc := count_markings (E a.1 a.2) (hE _ _) G
      (fun i => (hG i).1) hsep (fun i => (hG i).2.1) E p hp hu
      (fun x : A => x.val.1) (fun x : A => x.val.2)
      (fun _ _ h1 h2 => Subtype.ext (Prod.ext h1 h2)) (fun x => (he x).some)
    rw [hE, ← pow_mul, ← pow_add, Nat.mul_comm (n+2) 4] at hc
    exact hc
  change 2^(2*m) * g (2^n) ≤ g (2^m)
  rw [show m = n+2 by dsimp [n]; omega]
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos R)
  calc
    _ ≤ 2^(2*(n+2)) * (2^(n^2 / 16) * k) * 2^R :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsize)
    _ = k * 2^(2*(n+2) + n^2 / 16 + R) := by simp only [pow_add]; ring
    _ ≤ k * L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (budget n hn))
    _ ≤ _ := hcount

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H3_R3
