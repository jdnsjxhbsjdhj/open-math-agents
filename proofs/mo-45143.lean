import OMAStatements.S_mo_45143
import Mathlib

open CategoryTheory MonoidalCategory TensorProduct

namespace OMA_Helpers
universe u
open OMA.S_mo_45143

theorem unit_comm {C : Type*} [Category C] [MonoidalCategory C] (f g : 𝟙_ C ⟶ 𝟙_ C) :
    f ≫ g = g ≫ f := by
  have h1 : (ρ_ (𝟙_ C)).hom ≫ f ≫ g = (ρ_ (𝟙_ C)).hom ≫ g ≫ f := by
    rw [← rightUnitor_naturality_assoc, ← unitors_equal, ← leftUnitor_naturality,
      ← whisker_exchange_assoc, unitors_equal, rightUnitor_naturality, ← unitors_equal,
      leftUnitor_naturality_assoc]
  exact (cancel_epi _).1 h1

theorem part1 (k V : Type u) [Field k] [Infinite k] [AddCommGroup V] [Module k V] (n m : ℕ)
    (hn : Odd n) (hm : Odd m) (hnm : n ≠ m) (j i : ℕ) (Φ : ⋀[k]^j V →ₗ[k] ⋀[k]^i V)
    (hd : (n : ℤ) * j - n = m * i - m)
    (h : ∀ t : k, t ≠ 0 → Φ ∘ₗ exteriorPower.map j (t • LinearMap.id) =
        exteriorPower.map i (t • LinearMap.id) ∘ₗ Φ) (hj : j ≠ 1) : Φ = 0 := by
  have hs : ∀ (l : ℕ) (t : k), exteriorPower.map l (t • (LinearMap.id : V →ₗ[k] V)) =
      t ^ l • LinearMap.id := by
    intro l t
    apply exteriorPower.linearMap_ext
    ext v
    simp [AlternatingMap.map_smul_univ, exteriorPower.map_apply_ιMulti, Function.comp_def]
  have hij : j ≠ i := by
    rintro rfl
    have : ((n : ℤ) - m) * (j - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> omega
  obtain ⟨t, ht⟩ : ∃ t : k, t ≠ 0 ∧ t ^ j ≠ t ^ i := by
    by_contra hc
    push Not at hc
    have hp : (Polynomial.X * (Polynomial.X ^ j - Polynomial.X ^ i) : Polynomial k) = 0 := by
      apply Polynomial.funext
      intro r
      by_cases hr : r = 0
      · simp [hr]
      · simp [hc r hr]
    rcases mul_eq_zero.1 hp with h | h
    · exact Polynomial.X_ne_zero h
    · have := congrArg Polynomial.natDegree (sub_eq_zero.1 h)
      simp at this
      exact hij this
  have h1 := h t ht.1
  rw [hs, hs] at h1
  ext1
  ext1 v
  have h2 := LinearMap.congr_fun h1 (exteriorPower.ιMulti k j v)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul] at h2
  have h3 : (t ^ j - t ^ i) • Φ (exteriorPower.ιMulti k j v) = 0 :=
    (sub_smul (t ^ j) (t ^ i) (Φ (exteriorPower.ιMulti k j v))).trans (sub_eq_zero.2 h2)
  simpa using (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 ht.2)

theorem part2 (B : Type u) [Ring B] (_ : MonoidalCategory (ModuleCat.{u} B))
    (h : Nonempty (𝟙_ (ModuleCat.{u} B) ≅ ModuleCat.of B B)) (x y : B) : x * y = y * x := by
  obtain ⟨e⟩ := h
  let r : B → (ModuleCat.of B B ⟶ ModuleCat.of B B) := fun x =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton B B x)
  have h1 := unit_comm (e.hom ≫ r x ≫ e.inv) (e.hom ≫ r y ≫ e.inv)
  have h2 : r x ≫ r y = r y ≫ r x := by
    simpa using h1
  have h3 := congrArg (fun f => f.hom (1 : B)) h2
  simpa [r] using h3

section
variable (B : Type u) [CommRing B]

abbrev el {M : ModuleCat.{u} B} (m : M) : ModuleCat.of B B ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton B M m)

noncomputable def mu2 : B ⊗[B] B →ₗ[B] B := (TensorProduct.lid B B).toLinearMap
noncomputable def mu3 : B ⊗[B] (B ⊗[B] B) →ₗ[B] B := mu2 B ∘ₗ LinearMap.lTensor B (mu2 B)
noncomputable def mu3' : (B ⊗[B] B) ⊗[B] B →ₗ[B] B := mu2 B ∘ₗ LinearMap.rTensor B (mu2 B)
noncomputable def mu4 : B ⊗[B] (B ⊗[B] (B ⊗[B] B)) →ₗ[B] B := mu2 B ∘ₗ LinearMap.lTensor B (mu3 B)

theorem key2 (z : B ⊗[B] B) : z = mu2 B z • ((1 : B) ⊗ₜ[B] (1 : B)) := by
  have : LinearMap.id = (LinearMap.toSpanSingleton B _ ((1 : B) ⊗ₜ[B] (1 : B))) ∘ₗ mu2 B := by
    ext
    simp [mu2]
  exact LinearMap.congr_fun this z

theorem key3 (z : B ⊗[B] (B ⊗[B] B)) :
    z = mu3 B z • ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B))) := by
  have : LinearMap.id = (LinearMap.toSpanSingleton B _
      ((1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[B] (1 : B)))) ∘ₗ mu3 B := by
    ext
    simp [mu3, mu2]
  exact LinearMap.congr_fun this z

theorem assoc_scalar (a : Associator B) : ∃ u : B, ∀ (M N P : ModuleCat.{u} B) (m : M) (n : N) (p : P),
    (a.iso M N P).hom.hom ((m ⊗ₜ[B] n) ⊗ₜ[B] p) = u • (m ⊗ₜ[B] (n ⊗ₜ[B] p)) := by
  let I := ModuleCat.of B B
  let w : B ⊗[B] (B ⊗[B] B) := (a.iso I I I).hom.hom (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B))
  refine ⟨mu3 B w, fun M N P m n p => ?_⟩
  have h : (a.iso M N P).hom.hom ((((1 : B) • m) ⊗ₜ[B] ((1 : B) • n)) ⊗ₜ[B] ((1 : B) • p)) =
      TensorProduct.map (el B m).hom (TensorProduct.map (el B n).hom (el B p).hom) w :=
    congrArg (fun f => f.hom (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B)))
      (a.natural (el B m) (el B n) (el B p))
  rw [key3 B w, map_smul] at h
  simpa using h

theorem braid_scalar (a : Associator B) (c : Braiding B a) :
    ∃ u : B, ∀ (M N : ModuleCat.{u} B) (m : M) (n : N),
    (c.iso M N).hom.hom (m ⊗ₜ[B] n) = u • (n ⊗ₜ[B] m) := by
  let I := ModuleCat.of B B
  let w : B ⊗[B] B := (c.iso I I).hom.hom ((1 : B) ⊗ₜ[B] (1 : B))
  refine ⟨mu2 B w, fun M N m n => ?_⟩
  have h : (c.iso M N).hom.hom (((1 : B) • m) ⊗ₜ[B] ((1 : B) • n)) =
      TensorProduct.map (el B n).hom (el B m).hom w :=
    congrArg (fun f => f.hom ((1 : B) ⊗ₜ[B] (1 : B))) (c.natural (el B m) (el B n))
  rw [key2 B w, map_smul] at h
  simpa using h

theorem assoc_eq (a : Associator B) (M N P : ModuleCat.{u} B) : a.iso M N P = α_ M N P := by
  obtain ⟨u, hu⟩ := assoc_scalar B a
  let I := ModuleCat.of B B
  have h1 : ∃ v : B, 1 = u * v := by
    let g : B ⊗[B] (B ⊗[B] B) →ₗ[B] (B ⊗[B] B) ⊗[B] B := (a.iso I I I).inv.hom
    have e1 : g ((a.iso I I I).hom.hom (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B))) =
        (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B)) :=
      congrArg (fun f => f.hom (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B))) (a.iso I I I).hom_inv_id
    have e2 := (congrArg g (hu I I I (1 : B) (1 : B) (1 : B))).symm.trans e1
    have e3 := congrArg (mu3' B) e2
    have e4 : mu3' B (((1 : B) ⊗ₜ[B] (1 : B)) ⊗ₜ[B] (1 : B)) = 1 := by simp [mu3', mu2]
    rw [map_smul, map_smul, smul_eq_mul] at e3
    exact ⟨_, (e3.trans e4).symm⟩
  obtain ⟨v, hv⟩ := h1
  have h2 : u * (u * u) = u * u := by
    let o : B := 1
    let f1 : ((B ⊗[B] B) ⊗[B] B) ⊗[B] B →ₗ[B] (B ⊗[B] (B ⊗[B] B)) ⊗[B] B :=
      ((a.iso I I I).hom ▷ I).hom
    let f2 : (B ⊗[B] (B ⊗[B] B)) ⊗[B] B →ₗ[B] B ⊗[B] ((B ⊗[B] B) ⊗[B] B) :=
      (a.iso I (I ⊗ I) I).hom.hom
    let f3 : B ⊗[B] ((B ⊗[B] B) ⊗[B] B) →ₗ[B] B ⊗[B] (B ⊗[B] (B ⊗[B] B)) :=
      (I ◁ (a.iso I I I).hom).hom
    let f4 : ((B ⊗[B] B) ⊗[B] B) ⊗[B] B →ₗ[B] (B ⊗[B] B) ⊗[B] (B ⊗[B] B) :=
      (a.iso (I ⊗ I) I I).hom.hom
    let f5 : (B ⊗[B] B) ⊗[B] (B ⊗[B] B) →ₗ[B] B ⊗[B] (B ⊗[B] (B ⊗[B] B)) :=
      (a.iso I I (I ⊗ I)).hom.hom
    have hp : f3 (f2 (f1 (((o ⊗ₜ[B] o) ⊗ₜ[B] o) ⊗ₜ[B] o))) =
        f5 (f4 (((o ⊗ₜ[B] o) ⊗ₜ[B] o) ⊗ₜ[B] o)) :=
      congrArg (fun f => f.hom (((o ⊗ₜ[B] o) ⊗ₜ[B] o) ⊗ₜ[B] o)) (a.pentagon I I I I)
    have g1 : f1 (((o ⊗ₜ[B] o) ⊗ₜ[B] o) ⊗ₜ[B] o) = u • ((o ⊗ₜ[B] (o ⊗ₜ[B] o)) ⊗ₜ[B] o) :=
      congrArg (fun z : B ⊗[B] (B ⊗[B] B) => z ⊗ₜ[B] o) (hu I I I o o o)
    have g2 : f2 ((o ⊗ₜ[B] (o ⊗ₜ[B] o)) ⊗ₜ[B] o) = u • (o ⊗ₜ[B] ((o ⊗ₜ[B] o) ⊗ₜ[B] o)) :=
      hu I (I ⊗ I) I o (o ⊗ₜ[B] o) o
    have g3 : f3 (o ⊗ₜ[B] ((o ⊗ₜ[B] o) ⊗ₜ[B] o)) = u • (o ⊗ₜ[B] (o ⊗ₜ[B] (o ⊗ₜ[B] o))) :=
      (congrArg (fun z : B ⊗[B] (B ⊗[B] B) => o ⊗ₜ[B] z) (hu I I I o o o)).trans
        (TensorProduct.tmul_smul _ _ _)
    have g4 : f4 (((o ⊗ₜ[B] o) ⊗ₜ[B] o) ⊗ₜ[B] o) = u • ((o ⊗ₜ[B] o) ⊗ₜ[B] (o ⊗ₜ[B] o)) :=
      hu (I ⊗ I) I I (o ⊗ₜ[B] o) o o
    have g5 : f5 ((o ⊗ₜ[B] o) ⊗ₜ[B] (o ⊗ₜ[B] o)) = u • (o ⊗ₜ[B] (o ⊗ₜ[B] (o ⊗ₜ[B] o))) :=
      hu I I (I ⊗ I) o o (o ⊗ₜ[B] o)
    rw [g1, map_smul, g2, map_smul, map_smul, g3, g4, map_smul, g5] at hp
    have := congrArg (mu4 B) hp
    simpa [mu4, mu3, mu2, o] using this
  have hu1 : u = 1 := by
    linear_combination (v * v) * h2 + (-(u * v) - 1 + u * (u * v + 1)) * hv
  subst hu1
  ext1
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro m n p
  exact (hu M N P m n p).trans (one_smul _ _)

theorem braid_eq (a : Associator B) (c : Braiding B a) (M N : ModuleCat.{u} B) :
    c.iso M N = β_ M N := by
  obtain ⟨u, hu⟩ := braid_scalar B a c
  let I := ModuleCat.of B B
  have h1 : ∃ v : B, 1 = u * v := by
    let g : B ⊗[B] B →ₗ[B] B ⊗[B] B := (c.iso I I).inv.hom
    have e1 : g ((c.iso I I).hom.hom ((1 : B) ⊗ₜ[B] (1 : B))) = ((1 : B) ⊗ₜ[B] (1 : B)) :=
      congrArg (fun f => f.hom ((1 : B) ⊗ₜ[B] (1 : B))) (c.iso I I).hom_inv_id
    have e2 := (congrArg g (hu I I (1 : B) (1 : B))).symm.trans e1
    have e3 := congrArg (mu2 B) e2
    have e4 : mu2 B ((1 : B) ⊗ₜ[B] (1 : B)) = 1 := by simp [mu2]
    rw [map_smul, map_smul, smul_eq_mul] at e3
    exact ⟨_, (e3.trans e4).symm⟩
  obtain ⟨v, hv⟩ := h1
  have h2 : u = u * u := by
    let o : B := 1
    have hx := c.hexagon I I I
    simp only [assoc_eq B a] at hx
    have hp : TensorProduct.assoc B B B B ((c.iso I (I ⊗ I)).hom.hom (o ⊗ₜ[B] (o ⊗ₜ[B] o))) =
        LinearMap.lTensor B (c.iso I I).hom.hom (TensorProduct.assoc B B B B
          (((c.iso I I).hom.hom (o ⊗ₜ[B] o)) ⊗ₜ[B] o)) :=
      congrArg (fun f => f.hom ((o ⊗ₜ[B] o) ⊗ₜ[B] o)) hx
    have g1 : (c.iso I (I ⊗ I)).hom.hom (o ⊗ₜ[B] (o ⊗ₜ[B] o)) = u • ((o ⊗ₜ[B] o) ⊗ₜ[B] o) :=
      hu I (I ⊗ I) o (o ⊗ₜ[B] o)
    have g2 : (c.iso I I).hom.hom (o ⊗ₜ[B] o) = u • (o ⊗ₜ[B] o) := hu I I o o
    have q1 : TensorProduct.assoc B B B B ((c.iso I (I ⊗ I)).hom.hom (o ⊗ₜ[B] (o ⊗ₜ[B] o))) =
        u • (o ⊗ₜ[B] (o ⊗ₜ[B] o)) :=
      (congrArg (TensorProduct.assoc B B B B) g1).trans (map_smul _ _ _)
    have q2 : TensorProduct.assoc B B B B (((c.iso I I).hom.hom (o ⊗ₜ[B] o)) ⊗ₜ[B] o) =
        u • (o ⊗ₜ[B] (o ⊗ₜ[B] o)) :=
      (congrArg (fun z : B ⊗[B] B => TensorProduct.assoc B B B B (z ⊗ₜ[B] o)) g2).trans
        (map_smul (TensorProduct.assoc B B B B) u ((o ⊗ₜ[B] o) ⊗ₜ[B] o))
    have q3 : LinearMap.lTensor B (c.iso I I).hom.hom (u • (o ⊗ₜ[B] (o ⊗ₜ[B] o))) =
        u • (u • (o ⊗ₜ[B] (o ⊗ₜ[B] o))) :=
      (map_smul _ _ _).trans (congrArg (fun z => u • z)
        ((congrArg (fun z : B ⊗[B] B => o ⊗ₜ[B] z) g2).trans (TensorProduct.tmul_smul _ _ _)))
    have hq := q1.symm.trans (hp.trans ((congrArg _ q2).trans q3))
    have := congrArg (mu3 B) hq
    simpa [mu3, mu2, o] using this
  have hu1 : u = 1 := by
    linear_combination (-v) * h2 + (u - 1) * hv
  subst hu1
  ext1
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  exact (hu M N m n).trans (one_smul _ _)

end

noncomputable def ext0 {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (β : A →ₗ[k] A →ₗ[k] A) : Polynomial A →ₗ[k] Polynomial A →ₗ[k] Polynomial A :=
  Polynomial.lsum fun i => (Polynomial.lsum fun j =>
    (β.compr₂ ((Polynomial.monomial (i+j+1)).restrictScalars k)).flip).flip

theorem ext0_mon {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (β : A →ₗ[k] A →ₗ[k] A) (i j : ℕ) (a b : A) :
    ext0 β (Polynomial.monomial i a) (Polynomial.monomial j b) =
      Polynomial.monomial (i+j+1) (β a b) := by
  simp [ext0, Polynomial.lsum_apply, Polynomial.sum_monomial_index]

theorem skew {k P : Type u} [CommRing k] [CommRing P] [Algebra k P]
    (β : PoissonBracket k P) (x y : P) : β.br x y = - β.br y x := by
  have h := β.alt (x + y)
  simp only [map_add, LinearMap.add_apply, β.alt] at h
  linear_combination h

theorem ext0_skew {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (β : PoissonBracket k A) (x y : Polynomial A) : ext0 β.br x y = - ext0 β.br y x := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]; ring
  | monomial i a =>
    induction y using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]; ring
    | monomial j b =>
      rw [ext0_mon, ext0_mon, skew β a b, map_neg, add_comm i j]

noncomputable def extP {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (β : PoissonBracket k A) : P3Structure k A where
  br := ext0 β.br
  alt x := by
    induction x using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, LinearMap.add_apply, hp, hq]
      rw [ext0_skew β p q]; ring
    | monomial i a => rw [ext0_mon, β.alt, map_zero]
  leibniz x y z := by
    induction x using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]; ring
    | monomial i a =>
      induction y using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, add_mul, hp, hq]; ring
      | monomial j b =>
        induction z using Polynomial.induction_on' with
        | add p q hp hq => simp only [map_add, mul_add, hp, hq]; ring
        | monomial l c =>
          simp only [ext0_mon, Polynomial.monomial_mul_monomial, β.leibniz, map_add]
          congr 2 <;> ring_nf
  jacobi x y z := by
    induction x using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]; ring
    | monomial i a =>
      induction y using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]; ring
      | monomial j b =>
        induction z using Polynomial.induction_on' with
        | add p q hp hq => simp only [map_add, hp, hq]; ring
        | monomial l c =>
          simp only [ext0_mon]
          rw [β.jacobi, map_add]
          congr 2 <;> ring_nf
  linear x y := by
    induction x using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, mul_add, LinearMap.add_apply, hp, hq]
    | monomial i a =>
      induction y using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, mul_add, hp, hq]
      | monomial j b =>
        simp only [ext0_mon, Polynomial.X_mul_monomial]
        congr 2; ring
  degree i j a b := ⟨_, ext0_mon _ _ _ _ _⟩

theorem P3_mon {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] (S : P3Structure k A)
    (i j : ℕ) (a b : A) : S.br (Polynomial.monomial i a) (Polynomial.monomial j b) =
      Polynomial.X ^ (i + j) * S.br (Polynomial.C a) (Polynomial.C b) := by
  have h1 : ∀ (i : ℕ) x y, S.br (Polynomial.X ^ i * x) y = Polynomial.X ^ i * S.br x y := by
    intro i x y
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_assoc, S.linear, ih, mul_assoc]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
    mul_comm, h1, skew S.toPoissonBracket, mul_comm (Polynomial.C b), h1,
    skew S.toPoissonBracket (Polynomial.C a)]
  ring

theorem P3_ext {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] (S T : P3Structure k A)
    (h : ∀ a b : A, S.br (Polynomial.C a) (Polynomial.C b) = T.br (Polynomial.C a) (Polynomial.C b)) :
    S = T := by
  have hb : S.br = T.br := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    induction x using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | monomial i a =>
      induction y using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq]
      | monomial j b => rw [P3_mon, P3_mon, h]
  rcases S with ⟨⟨_, _, _, _⟩, _, _⟩
  rcases T with ⟨⟨_, _, _, _⟩, _, _⟩
  cases hb
  rfl

theorem P3_coeff {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] (S : P3Structure k A)
    (a b : A) : S.br (Polynomial.C a) (Polynomial.C b) =
      Polynomial.X * Polynomial.C ((S.br (Polynomial.C a) (Polynomial.C b)).coeff 1) := by
  obtain ⟨c, hc⟩ := S.degree 0 0 a b
  simp only [Polynomial.monomial_zero_left] at hc
  rw [hc]
  simp [Polynomial.X_mul_C, Polynomial.C_mul_X_eq_monomial]

noncomputable def restr {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (S : P3Structure k A) : PoissonBracket k A where
  br := LinearMap.mk₂ k (fun a b => (S.br (Polynomial.C a) (Polynomial.C b)).coeff 1)
    (by intros; simp)
    (by intro c m n; rw [← Polynomial.smul_C, map_smul, LinearMap.smul_apply, Polynomial.coeff_smul])
    (by intros; simp)
    (by intro c m n; rw [← Polynomial.smul_C, map_smul, Polynomial.coeff_smul])
  alt x := by simp [S.alt]
  leibniz x y z := by simp [S.leibniz]
  jacobi x y z := by
    simp only [LinearMap.mk₂_apply]
    have hr : ∀ a b c : A, S.br (Polynomial.C a) (S.br (Polynomial.C b) (Polynomial.C c)) =
        Polynomial.X * S.br (Polynomial.C a)
          (Polynomial.C ((S.br (Polynomial.C b) (Polynomial.C c)).coeff 1)) := by
      intro a b c
      conv_lhs => rw [P3_coeff S b c]
      rw [skew S.toPoissonBracket, S.linear, skew S.toPoissonBracket (Polynomial.C a)]
      ring
    have h := S.jacobi (Polynomial.C x) (Polynomial.C y) (Polynomial.C z)
    rw [hr, hr, skew S.toPoissonBracket (S.br _ _), hr,
      ← mul_neg, ← skew S.toPoissonBracket, ← mul_add] at h
    have h2 := congrArg (fun p => Polynomial.coeff p 2) h
    simpa [Polynomial.coeff_X_mul] using h2

theorem part4 (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] :
      (∀ β : PoissonBracket k A, ∃! S : P3Structure k A, ∀ a b : A,
        S.br (Polynomial.C a) (Polynomial.C b) = Polynomial.X * Polynomial.C (β.br a b)) ∧
      (∀ S : P3Structure k A, ∃! β : PoissonBracket k A, ∀ a b : A,
        S.br (Polynomial.C a) (Polynomial.C b) = Polynomial.X * Polynomial.C (β.br a b)) := by
  constructor
  · intro β
    have h0 : ∀ a b, (extP β).br (Polynomial.C a) (Polynomial.C b) =
        Polynomial.X * Polynomial.C (β.br a b) := by
      intro a b
      change ext0 β.br (Polynomial.C a) (Polynomial.C b) = _
      have := ext0_mon β.br 0 0 a b
      simpa [Polynomial.X_mul_C, Polynomial.C_mul_X_eq_monomial] using this
    exact ⟨extP β, h0, fun T hT => P3_ext _ _ fun a b => (hT a b).trans (h0 a b).symm⟩
  · intro S
    refine ⟨restr S, fun a b => P3_coeff S a b, fun γ hγ => ?_⟩
    have hb : γ.br = (restr S).br := by
      refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
      have h := congrArg (fun p => Polynomial.coeff p 1) (hγ a b)
      simp at h
      exact h.symm
    rcases γ with ⟨_, _, _, _⟩
    generalize restr S = δ at hb
    rcases δ with ⟨_, _, _, _⟩
    cases hb
    rfl

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_45143.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k V _ _ _ _ n m hn hm hnm j i Φ hd h hj
    exact OMA_Helpers.part1 k V n m hn hm hnm j i Φ hd h hj
  · intro B _ inst h x y
    exact OMA_Helpers.part2 B inst h x y
  · intro B _ a
    exact ⟨OMA_Helpers.assoc_eq B a, OMA_Helpers.braid_eq B a⟩
  · intro k A _ _ _
    exact OMA_Helpers.part4 k A
