import OMAStatements.S_mo_424578

namespace OMA.P_mo_424578

open OMA.S_mo_424578
open scoped TensorProduct

section Part1_FontaineAdmissibility

lemma diagAction_smul_B {G E B V : Type} [Group G] [Field E] [Field B] [Algebra E B]
    (ρB : G →* (B ≃ₐ[E] B)) [AddCommGroup V] [Module E V] (ρV : G →* (V ≃ₗ[E] V))
    (g : G) (b : B) (x : B ⊗[E] V) :
    diagAction ρB ρV g (b • x) = (ρB g b) • diagAction ρB ρV g x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b' v =>
    rw [TensorProduct.smul_tmul', smul_eq_mul]
    calc diagAction ρB ρV g ((b * b') ⊗ₜ[E] v)
        = ρB g (b * b') ⊗ₜ[E] ρV g v := TensorProduct.congr_tmul (ρB g).toLinearEquiv (ρV g) _ _
      _ = (ρB g b * ρB g b') ⊗ₜ[E] ρV g v := by rw [map_mul]
      _ = (ρB g b) • (ρB g b' ⊗ₜ[E] ρV g v) := by rw [TensorProduct.smul_tmul', smul_eq_mul]
      _ = (ρB g b) • diagAction ρB ρV g (b' ⊗ₜ[E] v) := by
            rw [diagAction, TensorProduct.congr_tmul]
            rfl
  | add x₁ x₂ h₁ h₂ =>
    rw [smul_add, map_add, h₁, h₂, map_add, smul_add]

lemma linearIndependent_inj_sum_zero {E N M : Type*} {ι : Type*} [Field E]
    {instN : AddCommMonoid N} {instModN : @Module E N _ instN}
    [AddCommMonoid M] [Module E M]
    (f : N → M) (hf_inj : Function.Injective f)
    (hf_zero : f (@Zero.zero N instN.toZero) = 0)
    (hf_add : ∀ a b, f (@Add.add N instN.toAdd a b) = f a + f b)
    (hf_smul : ∀ (r : E) a, f (@SMul.smul E N instModN.toSMul r a) = r • f a)
    {x : ι → N} (hx : @LinearIndependent ι E N x _ instN instModN)
    (s : Finset ι) (c : ι → E)
    (hsum : ∑ i ∈ s, c i • f (x i) = 0) (i₀ : ι) (hi₀ : i₀ ∈ s) :
    c i₀ = 0 := by
  let : AddCommMonoid N := instN
  let : Module E N := instModN
  have hf_zero' : f 0 = 0 := hf_zero
  have hf_add' : ∀ a b : N, f (a + b) = f a + f b := hf_add
  have hf_smul' : ∀ (r : E) (a : N), f (r • a) = r • f a := hf_smul
  classical
  have hN : ∑ i ∈ s, c i • x i = 0 := by
    apply hf_inj
    rw [hf_zero']
    have hmap : ∀ t : Finset ι, f (∑ i ∈ t, c i • x i) = ∑ i ∈ t, c i • f (x i) := by
      intro t
      induction t using Finset.induction with
      | empty => simp [hf_zero']
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hf_add', hf_smul', ih]
    rw [hmap s]
    exact hsum
  let l : ι →₀ E := Finsupp.onFinset s (fun i => if i ∈ s then c i else 0) (fun i hi => by
    by_contra h
    exact hi (if_neg h))
  have hl_eval : Finsupp.linearCombination E x l = 0 := by
    rw [Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset l Finsupp.support_onFinset_subset
      (fun i a => a • x i) (fun i _ => zero_smul E (x i))]
    refine Eq.trans ?_ hN
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [l, hi]
  have hl0 : l = 0 := hx (by rw [hl_eval, map_zero])
  have hli₀ : l i₀ = 0 := by rw [hl0]; rfl
  simpa [l, hi₀] using hli₀

lemma fontaineD_linearIndependent_B {G E B V : Type} [Group G] [Field E] [Field B] [Algebra E B]
    (ρB : G →* (B ≃ₐ[E] B))
    (hfixed : ∀ b : B, (∀ g : G, ρB g b = b) → ∃ c : E, algebraMap E B c = b)
    [AddCommGroup V] [Module E V] (ρV : G →* (V ≃ₗ[E] V))
    {ι : Type*} (x : ι → fontaineD ρB ρV) (hx : LinearIndependent E x) :
    LinearIndependent B (fun i => (x i).1) := by
  classical
  rw [linearIndependent_iff']
  intro s b hsum
  suffices h : ∀ (n : ℕ) (s : Finset ι), s.card = n →
      ∀ (b : ι → B), ∑ i ∈ s, b i • (x i).1 = 0 → ∀ i ∈ s, b i = 0 by
    exact h s.card s rfl b hsum
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hcard b hsum
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨i₀, hi₀, hb₀⟩
    let c : ι → B := fun i => (b i₀)⁻¹ * b i
    have hc₀ : c i₀ = 1 := inv_mul_cancel₀ hb₀
    have hcsum : ∑ i ∈ s, c i • (x i).1 = 0 := by
      have hmul : (b i₀)⁻¹ • ∑ i ∈ s, b i • (x i).1 = 0 := by rw [hsum, smul_zero]
      rw [Finset.smul_sum] at hmul
      refine (Eq.trans ?_ hmul)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    have hc_fixed : ∀ i ∈ s, ∀ g : G, ρB g (c i) = c i := by
      intro i hi g
      have hact : ∑ j ∈ s, (ρB g (c j)) • (x j).1 = 0 := by
        have h1 : diagAction ρB ρV g (∑ j ∈ s, c j • (x j).1) = 0 := by
          rw [hcsum, map_zero]
        rw [map_sum] at h1
        refine Eq.trans ?_ h1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [diagAction_smul_B, (x j).2 g]
      have hdiff : ∑ j ∈ s, (ρB g (c j) - c j) • (x j).1 = 0 := by
        have hsub : (∑ j ∈ s, (ρB g (c j)) • (x j).1) - (∑ j ∈ s, c j • (x j).1) = 0 := by
          rw [hact, hcsum, sub_self]
        rw [← Finset.sum_sub_distrib] at hsub
        refine Eq.trans ?_ hsub
        refine Finset.sum_congr rfl fun j _ => ?_
        exact sub_smul (ρB g (c j)) (c j) (x j).1
      have herase : ∑ j ∈ s.erase i₀, (ρB g (c j) - c j) • (x j).1 = 0 := by
        have hsplit := Finset.add_sum_erase s (fun j => (ρB g (c j) - c j) • (x j).1) hi₀
        rw [hc₀, map_one, sub_self, zero_smul, zero_add] at hsplit
        rw [hsplit, hdiff]
      by_cases hij : i = i₀
      · subst hij
        rw [hc₀, map_one]
      · have hlt : (s.erase i₀).card < n := by
          rw [Finset.card_erase_of_mem hi₀, hcard]
          have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
          omega
        have hzero := ih (s.erase i₀).card hlt (s.erase i₀) rfl (fun j => ρB g (c j) - c j)
          herase i (Finset.mem_erase.mpr ⟨hij, hi⟩)
        exact sub_eq_zero.mp hzero
    let cE : ι → E := fun i =>
      if hi : i ∈ s then Classical.choose (hfixed (c i) (hc_fixed i hi)) else 0
    have hcE_spec : ∀ i ∈ s, algebraMap E B (cE i) = c i := fun i hi => by
      simp only [cE, dif_pos hi]
      exact Classical.choose_spec (hfixed (c i) (hc_fixed i hi))
    have hcE₀ : cE i₀ = 0 := by
      refine linearIndependent_inj_sum_zero (fun y => y.1) Subtype.val_injective
        rfl (fun _ _ => rfl) (fun _ _ => rfl) hx s cE ?_ i₀ hi₀
      refine Eq.trans ?_ hcsum
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hcE_spec i hi, algebraMap_smul]
    have hc₀_zero : c i₀ = 0 := by
      rw [← hcE_spec i₀ hi₀, hcE₀, map_zero]
    rw [hc₀] at hc₀_zero
    exact one_ne_zero hc₀_zero

lemma comparisonMap_injective {G E B V : Type} [Group G] [Field E] [Field B] [Algebra E B]
    (ρB : G →* (B ≃ₐ[E] B))
    (hfixed : ∀ b : B, (∀ g : G, ρB g b = b) → ∃ c : E, algebraMap E B c = b)
    [AddCommGroup V] [Module E V] (ρV : G →* (V ≃ₗ[E] V)) :
    Function.Injective (comparisonMap ρB ρV) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro t ht
  let bD := Module.Basis.ofVectorSpace E (fontaineD ρB ρV)
  have hBli : LinearIndependent B (fun i => (bD i).1) :=
    fontaineD_linearIndependent_B ρB hfixed ρV bD bD.linearIndependent
  have hspan : ∀ u : B ⊗[E] fontaineD ρB ρV,
      ∃ (s : Finset (Module.Basis.ofVectorSpaceIndex E (fontaineD ρB ρV)))
        (c : Module.Basis.ofVectorSpaceIndex E (fontaineD ρB ρV) → B),
        u = ∑ i ∈ s, c i • ((1 : B) ⊗ₜ[E] bD i) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero =>
      exact ⟨∅, fun _ => 0, by simp⟩
    | tmul b x =>
      refine ⟨(bD.repr x).support, fun i => b * algebraMap E B (bD.repr x i), ?_⟩
      have hx : x = ∑ i ∈ (bD.repr x).support, (bD.repr x i) • bD i := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (bD.linearCombination_repr x).symm
      conv_lhs => rw [hx]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_comm]
    | add u₁ u₂ h₁ h₂ =>
      rcases h₁ with ⟨s₁, c₁, rfl⟩
      rcases h₂ with ⟨s₂, c₂, rfl⟩
      refine ⟨s₁ ∪ s₂, fun i => (if i ∈ s₁ then c₁ i else 0) + (if i ∈ s₂ then c₂ i else 0), ?_⟩
      have hs1 : ∑ i ∈ s₁ ∪ s₂, (if i ∈ s₁ then c₁ i else 0) • ((1 : B) ⊗ₜ[E] bD i) =
          ∑ i ∈ s₁, c₁ i • ((1 : B) ⊗ₜ[E] bD i) := by
        rw [← Finset.sum_subset Finset.subset_union_left]
        · refine Finset.sum_congr rfl fun i hi => by simp [hi]
        · intro i _ hi; simp [hi]
      have hs2 : ∑ i ∈ s₁ ∪ s₂, (if i ∈ s₂ then c₂ i else 0) • ((1 : B) ⊗ₜ[E] bD i) =
          ∑ i ∈ s₂, c₂ i • ((1 : B) ⊗ₜ[E] bD i) := by
        rw [← Finset.sum_subset Finset.subset_union_right]
        · refine Finset.sum_congr rfl fun i hi => by simp [hi]
        · intro i _ hi; simp [hi]
      rw [← hs1, ← hs2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [add_smul]
  rcases hspan t with ⟨s, c, rfl⟩
  rw [map_sum] at ht
  have hsum : ∑ i ∈ s, c i • (bD i).1 = 0 := by
    refine Eq.trans ?_ ht
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    change c i • (bD i).1 = c i • ((1 : B) • (bD i).1)
    rw [one_smul]
  have hc0 : ∀ i ∈ s, c i = 0 := linearIndependent_iff'.mp hBli s c hsum
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hc0 i hi, zero_smul]

noncomputable def baseChangeEquivFin {E B V : Type*} [Field E] [Field B] [Algebra E B]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] :
    (Fin (Module.finrank E V) → B) ≃ₗ[B] (B ⊗[E] V) :=
  let bV := Module.finBasis E V
  let toFun : (Fin (Module.finrank E V) → B) →ₗ[B] (B ⊗[E] V) :=
    { toFun := fun c => ∑ i, c i ⊗ₜ[E] bV i
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
          TensorProduct.smul_tmul'] }
  let invE : (B ⊗[E] V) →ₗ[E] (Fin (Module.finrank E V) → B) :=
    TensorProduct.lift
      { toFun := fun b =>
          { toFun := fun v i => b * algebraMap E B (bV.repr v i)
            map_add' := fun v₁ v₂ => by ext i; simp [mul_add]
            map_smul' := fun r v => by
              ext i
              simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul,
                Algebra.smul_def, RingHom.id_apply]
              ring }
        map_add' := fun b₁ b₂ => by ext v i; simp [add_mul]
        map_smul' := fun r b => by
          ext v i
          simp only [Algebra.smul_def, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            Pi.smul_apply, RingHom.id_apply]
          ring }
  { toFun := toFun
    invFun := invE
    map_add' := map_add toFun
    map_smul' := map_smul toFun
    left_inv := fun c => by
      ext j
      change invE (∑ i, c i ⊗ₜ[E] bV i) j = c j
      rw [map_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp [invE, bV.repr_self]
      · intro i _ hij
        simp [invE, bV.repr_self, Finsupp.single_eq_of_ne (Ne.symm hij)]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    right_inv := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul b v =>
        change ∑ i, (b * algebraMap E B (bV.repr v i)) ⊗ₜ[E] bV i = b ⊗ₜ[E] v
        have hv : v = ∑ i, bV.repr v i • bV i := (bV.sum_repr v).symm
        conv_rhs => rw [hv, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← TensorProduct.smul_tmul]
        simp [Algebra.smul_def, mul_comm]
      | add t₁ t₂ h₁ h₂ =>
        rw [map_add, map_add, h₁, h₂] }

lemma fontaineD_finite_and_bound {G E B V : Type} [Group G] [Field E] [Field B] [Algebra E B]
    (ρB : G →* (B ≃ₐ[E] B))
    (hfixed : ∀ b : B, (∀ g : G, ρB g b = b) → ∃ c : E, algebraMap E B c = b)
    [AddCommGroup V] [Module E V] (ρV : G →* (V ≃ₗ[E] V))
    [FiniteDimensional E V] :
    FiniteDimensional E (fontaineD ρB ρV) ∧
    Module.finrank E (fontaineD ρB ρV) ≤ Module.finrank E V := by
  let eV := baseChangeEquivFin (E := E) (B := B) (V := V)
  have hBV_fin : FiniteDimensional B (B ⊗[E] V) :=
    Module.Finite.equiv eV
  have hBV_rank : Module.finrank B (B ⊗[E] V) = Module.finrank E V := by
    rw [← eV.finrank_eq, Module.finrank_fin_fun]
  let bD := Module.Basis.ofVectorSpace E (fontaineD ρB ρV)
  have hBli : LinearIndependent B (fun i => (bD i).1) :=
    fontaineD_linearIndependent_B ρB hfixed ρV bD bD.linearIndependent
  have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex E (fontaineD ρB ρV)) :=
    hBli.finite
  have : Fintype (Module.Basis.ofVectorSpaceIndex E (fontaineD ρB ρV)) :=
    Fintype.ofFinite _
  have hfinD : FiniteDimensional E (fontaineD ρB ρV) :=
    Module.Finite.of_basis bD
  have hle : Module.finrank E (fontaineD ρB ρV) ≤ Module.finrank E V := by
    rw [← hBV_rank, Module.finrank_eq_card_basis bD]
    exact hBli.fintype_card_le_finrank
  exact ⟨hfinD, hle⟩

lemma fontaineD_bijective_iff {G E B V : Type} [Group G] [Field E] [Field B] [Algebra E B]
    (ρB : G →* (B ≃ₐ[E] B))
    (hfixed : ∀ b : B, (∀ g : G, ρB g b = b) → ∃ c : E, algebraMap E B c = b)
    [AddCommGroup V] [Module E V] (ρV : G →* (V ≃ₗ[E] V))
    [FiniteDimensional E V] :
    Module.finrank E (fontaineD ρB ρV) = Module.finrank E V ↔
      Function.Bijective (comparisonMap ρB ρV) := by
  have hfinD : FiniteDimensional E (fontaineD ρB ρV) :=
    (fontaineD_finite_and_bound ρB hfixed ρV).1
  let eV := baseChangeEquivFin (E := E) (B := B) (V := V)
  let eD := baseChangeEquivFin (E := E) (B := B) (V := fontaineD ρB ρV)
  have : FiniteDimensional B (B ⊗[E] V) := Module.Finite.equiv eV
  have : FiniteDimensional B (B ⊗[E] fontaineD ρB ρV) := Module.Finite.equiv eD
  have hrankV : Module.finrank B (B ⊗[E] V) = Module.finrank E V := by
    rw [← eV.finrank_eq, Module.finrank_fin_fun]
  have hrankD : Module.finrank B (B ⊗[E] fontaineD ρB ρV) =
      Module.finrank E (fontaineD ρB ρV) := by
    rw [← eD.finrank_eq, Module.finrank_fin_fun]
  constructor
  · intro heq
    have hrank_eq : Module.finrank B (B ⊗[E] fontaineD ρB ρV) =
        Module.finrank B (B ⊗[E] V) := by
      rw [hrankD, hrankV, heq]
    have hinj := comparisonMap_injective ρB hfixed ρV
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank_eq).mp hinj⟩
  · intro hbij
    have heq := (LinearEquiv.ofBijective (comparisonMap ρB ρV) hbij).finrank_eq
    rw [hrankD, hrankV] at heq
    exact heq

noncomputable def liftMap {E B M N : Type*} [Field E] [Field B] [Algebra E B]
    [AddCommGroup M] [Module E M] [AddCommGroup N] [Module E N]
    (f : M →ₗ[E] N) : (B ⊗[E] M) → (B ⊗[E] N) :=
  ⇑(TensorProduct.map (LinearMap.id : B →ₗ[E] B) f)

lemma liftMap_tmul {E B M N : Type*} [Field E] [Field B] [Algebra E B]
    [AddCommGroup M] [Module E M] [AddCommGroup N] [Module E N]
    (f : M →ₗ[E] N) (b : B) (m : M) :
    liftMap (B := B) f (b ⊗ₜ[E] m) = b ⊗ₜ[E] f m :=
  TensorProduct.map_tmul (LinearMap.id : B →ₗ[E] B) f b m

lemma liftMap_zero {E B M N : Type*} [Field E] [Field B] [Algebra E B]
    [AddCommGroup M] [Module E M] [AddCommGroup N] [Module E N]
    (f : M →ₗ[E] N) :
    liftMap (B := B) f 0 = 0 :=
  map_zero (TensorProduct.map (LinearMap.id : B →ₗ[E] B) f)

lemma liftMap_add {E B M N : Type*} [Field E] [Field B] [Algebra E B]
    [AddCommGroup M] [Module E M] [AddCommGroup N] [Module E N]
    (f : M →ₗ[E] N) (x y : B ⊗[E] M) :
    liftMap (B := B) f (x + y) = liftMap (B := B) f x + liftMap (B := B) f y :=
  map_add (TensorProduct.map (LinearMap.id : B →ₗ[E] B) f) x y

lemma liftMap_smul_B {E B M N : Type*} [Field E] [Field B] [Algebra E B]
    [AddCommGroup M] [Module E M] [AddCommGroup N] [Module E N]
    (f : M →ₗ[E] N) (b : B) (x : B ⊗[E] M) :
    liftMap (B := B) f (b • x) = b • liftMap (B := B) f x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero, liftMap_zero, smul_zero]
  | tmul b' m =>
    calc liftMap (B := B) f (b • (b' ⊗ₜ[E] m))
        = liftMap (B := B) f ((b * b') ⊗ₜ[E] m) := by rw [TensorProduct.smul_tmul', smul_eq_mul]
      _ = (b * b') ⊗ₜ[E] f m := liftMap_tmul f (b * b') m
      _ = b • (b' ⊗ₜ[E] f m) := by rw [TensorProduct.smul_tmul', smul_eq_mul]
      _ = b • liftMap (B := B) f (b' ⊗ₜ[E] m) := by rw [liftMap_tmul]
  | add x₁ x₂ h₁ h₂ => rw [smul_add, liftMap_add, h₁, h₂, liftMap_add, smul_add]

lemma liftMap_diag_equiv {G E B V₁ V₂ : Type} [Group G] [Field E] [Field B] [Algebra E B]
    (ρB : G →* (B ≃ₐ[E] B))
    [AddCommGroup V₁] [Module E V₁] (ρ₁ : G →* (V₁ ≃ₗ[E] V₁))
    [AddCommGroup V₂] [Module E V₂] (ρ₂ : G →* (V₂ ≃ₗ[E] V₂))
    (f : V₁ →ₗ[E] V₂)
    (hf : ∀ (g : G) (v : V₁), ρ₂ g (f v) = f (ρ₁ g v))
    (g : G) (x : B ⊗[E] V₁) :
    diagAction ρB ρ₂ g (liftMap (B := B) f x) =
      liftMap (B := B) f (diagAction ρB ρ₁ g x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [liftMap_zero, map_zero, map_zero, liftMap_zero]
  | tmul b v =>
    rw [liftMap_tmul]
    calc diagAction ρB ρ₂ g (b ⊗ₜ[E] f v)
        = (ρB g).toLinearEquiv b ⊗ₜ[E] ρ₂ g (f v) :=
            TensorProduct.congr_tmul (ρB g).toLinearEquiv (ρ₂ g) b (f v)
      _ = (ρB g).toLinearEquiv b ⊗ₜ[E] f (ρ₁ g v) := by rw [hf g v]
      _ = liftMap (B := B) f ((ρB g).toLinearEquiv b ⊗ₜ[E] ρ₁ g v) :=
            (liftMap_tmul f ((ρB g).toLinearEquiv b) (ρ₁ g v)).symm
      _ = liftMap (B := B) f (diagAction ρB ρ₁ g (b ⊗ₜ[E] v)) :=
            congrArg (liftMap (B := B) f)
              (TensorProduct.congr_tmul (ρB g).toLinearEquiv (ρ₁ g) b v).symm
  | add x₁ x₂ h₁ h₂ => rw [liftMap_add, map_add, map_add, liftMap_add, h₁, h₂]

noncomputable def mapFontaineD {G E B V₁ V₂ : Type} [Group G] [Field E] [Field B] [Algebra E B]
    (ρB : G →* (B ≃ₐ[E] B))
    [AddCommGroup V₁] [Module E V₁] (ρ₁ : G →* (V₁ ≃ₗ[E] V₁))
    [AddCommGroup V₂] [Module E V₂] (ρ₂ : G →* (V₂ ≃ₗ[E] V₂))
    (f : V₁ →ₗ[E] V₂)
    (hf : ∀ (g : G) (v : V₁), ρ₂ g (f v) = f (ρ₁ g v)) :
    fontaineD ρB ρ₁ →ₗ[E] fontaineD ρB ρ₂ where
  toFun := fun x => ⟨liftMap (B := B) f x.1, fun g => by
    rw [liftMap_diag_equiv ρB ρ₁ ρ₂ f hf g x.1, x.2 g]⟩
  map_add' := fun x y => Subtype.ext (liftMap_add f x.1 y.1)
  map_smul' := fun c x => Subtype.ext (map_smul (TensorProduct.map (LinearMap.id : B →ₗ[E] B) f) c x.1)

lemma finrank_le_of_left_exact {E A M C : Type*} [Field E]
    [AddCommGroup A] [Module E A] [FiniteDimensional E A]
    [AddCommGroup M] [Module E M] [FiniteDimensional E M]
    [AddCommGroup C] [Module E C] [FiniteDimensional E C]
    (ι : A →ₗ[E] M) (π : M →ₗ[E] C)
    (hι : Function.Injective ι) (hex : LinearMap.ker π ≤ LinearMap.range ι) :
    Module.finrank E M ≤ Module.finrank E A + Module.finrank E C := by
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  have h1 : Module.finrank E (LinearMap.ker π) ≤ Module.finrank E (LinearMap.range ι) :=
    Submodule.finrank_mono hex
  have h2 : Module.finrank E (LinearMap.range ι) = Module.finrank E A :=
    LinearMap.finrank_range_of_inj hι
  have h3 : Module.finrank E (LinearMap.range π) ≤ Module.finrank E C :=
    Submodule.finrank_le _
  omega

lemma finrank_le_of_left_exact_fn {E A M C : Type*} [Field E]
    [AddCommGroup A] [Module E A] [FiniteDimensional E A]
    [AddCommGroup M] [Module E M] [FiniteDimensional E M]
    [AddCommGroup C] [Module E C] [FiniteDimensional E C]
    (ι : A → M) (π : M → C)
    (hι_add : ∀ x y, ι (x + y) = ι x + ι y) (hι_smul : ∀ (c : E) x, ι (c • x) = c • ι x)
    (hπ_add : ∀ x y, π (x + y) = π x + π y) (hπ_smul : ∀ (c : E) x, π (c • x) = c • π x)
    (hι : Function.Injective ι) (hex : ∀ x : M, π x = 0 → ∃ y : A, ι y = x) :
    Module.finrank E M ≤ Module.finrank E A + Module.finrank E C := by
  let ιL : A →ₗ[E] M := ⟨⟨ι, hι_add⟩, hι_smul⟩
  let πL : M →ₗ[E] C := ⟨⟨π, hπ_add⟩, hπ_smul⟩
  exact finrank_le_of_left_exact ιL πL hι (fun x hx => hex x hx)

lemma fontaineD_exact_seq {G E B V : Type} [Group G] [Field E] [Field B] [Algebra E B]
    (ρB : G →* (B ≃ₐ[E] B))
    [AddCommGroup V] [Module E V] (ρV : G →* (V ≃ₗ[E] V))
    (W : Submodule E V)
    (hW : ∀ (g : G) (w : V), w ∈ W → ρV g w ∈ W) :
    ∃ (ι : fontaineD ρB (subAction ρV W hW) → fontaineD ρB ρV)
      (π : fontaineD ρB ρV → fontaineD ρB (quotAction ρV W hW)),
      (∀ x y, ι (x + y) = ι x + ι y) ∧ (∀ (c : E) x, ι (c • x) = c • ι x) ∧
      (∀ x y, π (x + y) = π x + π y) ∧ (∀ (c : E) x, π (c • x) = c • π x) ∧
      Function.Injective ι ∧ ∀ x, π x = 0 → ∃ y, ι y = x := by
  rcases Submodule.exists_isCompl W with ⟨W', hcompl⟩
  let eProd : (W × W') ≃ₗ[E] V := Submodule.prodEquivOfIsCompl W W' hcompl
  let r : V →ₗ[E] W := (LinearMap.fst E W W').comp eProd.symm.toLinearMap
  let p2 : V →ₗ[E] W' := (LinearMap.snd E W W').comp eProd.symm.toLinearMap
  have hr_sub : ∀ w : W, r w.1 = w := by
    intro w
    have he : eProd (w, 0) = w.1 := by simp [eProd]
    have hsym : eProd.symm w.1 = (w, 0) := by rw [← he, eProd.symm_apply_apply]
    simp [r, hsym]
  have hp2_sub : ∀ w : W, p2 w.1 = 0 := by
    intro w
    have he : eProd (w, 0) = w.1 := by simp [eProd]
    have hsym : eProd.symm w.1 = (w, 0) := by rw [← he, eProd.symm_apply_apply]
    simp [p2, hsym]
  let s : (V ⧸ W) →ₗ[E] V :=
    W'.subtype.comp (Submodule.liftQ W p2 (fun v hv => by
      change p2 v = 0
      exact hp2_sub ⟨v, hv⟩))
  have hsplit_V : ∀ v : V, W.subtype (r v) + s (W.mkQ v) = v := by
    intro v
    obtain ⟨⟨w, w'⟩, rfl⟩ := eProd.surjective v
    have hsym : eProd.symm (eProd (w, w')) = (w, w') := eProd.symm_apply_apply (w, w')
    have hr' : r (eProd (w, w')) = w := by simp [r, hsym]
    have hp2' : p2 (eProd (w, w')) = w' := by simp [p2, hsym]
    have hs' : s (W.mkQ (eProd (w, w'))) = w'.1 := by
      change (p2 (eProd (w, w'))).1 = w'.1
      rw [hp2']
    rw [hr', hs']
    simp [eProd]
  have hrB_ιB : ∀ x : B ⊗[E] W,
      liftMap (B := B) r (liftMap (B := B) W.subtype x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [liftMap_zero, liftMap_zero]
    | tmul b w =>
      rw [liftMap_tmul, liftMap_tmul, Submodule.coe_subtype, hr_sub w]
    | add x₁ x₂ h₁ h₂ => rw [liftMap_add, liftMap_add, h₁, h₂]
  have hιB_inj : Function.Injective (liftMap (B := B) W.subtype) :=
    Function.LeftInverse.injective hrB_ιB
  have hsplit_B : ∀ x : B ⊗[E] V,
      liftMap (B := B) W.subtype (liftMap (B := B) r x) +
      liftMap (B := B) s (liftMap (B := B) W.mkQ x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [liftMap_zero, liftMap_zero, liftMap_zero, liftMap_zero, add_zero]
    | tmul b v =>
      rw [liftMap_tmul, liftMap_tmul, liftMap_tmul, liftMap_tmul,
        ← TensorProduct.tmul_add, hsplit_V v]
    | add x₁ x₂ h₁ h₂ =>
      rw [liftMap_add, liftMap_add, liftMap_add, liftMap_add]
      calc liftMap (B := B) W.subtype (liftMap (B := B) r x₁) +
              liftMap (B := B) W.subtype (liftMap (B := B) r x₂) +
            (liftMap (B := B) s (liftMap (B := B) W.mkQ x₁) +
              liftMap (B := B) s (liftMap (B := B) W.mkQ x₂))
          = (liftMap (B := B) W.subtype (liftMap (B := B) r x₁) +
              liftMap (B := B) s (liftMap (B := B) W.mkQ x₁)) +
            (liftMap (B := B) W.subtype (liftMap (B := B) r x₂) +
              liftMap (B := B) s (liftMap (B := B) W.mkQ x₂)) := by abel
        _ = x₁ + x₂ := by rw [h₁, h₂]
  have hW_eq : ∀ (g : G) (w : W), ρV g (W.subtype w) = W.subtype (subAction ρV W hW g w) :=
    fun _ _ => rfl
  have hQ_eq : ∀ (g : G) (v : V), quotAction ρV W hW g (W.mkQ v) = W.mkQ (ρV g v) :=
    fun g v => Submodule.mapQ_apply W W (ρV g).toLinearMap (h := fun w hw => hW g w hw) v
  let ιD := mapFontaineD ρB (subAction ρV W hW) ρV W.subtype hW_eq
  let πD := mapFontaineD ρB ρV (quotAction ρV W hW) W.mkQ hQ_eq
  refine ⟨ιD, πD, map_add ιD, map_smul ιD, map_add πD, map_smul πD, ?_, ?_⟩
  · intro x y hxy
    exact Subtype.ext (hιB_inj (congrArg Subtype.val hxy))
  · intro x hx
    have hπ0 : liftMap (B := B) W.mkQ x.1 = 0 := congrArg Subtype.val hx
    have hx_eq : liftMap (B := B) W.subtype (liftMap (B := B) r x.1) = x.1 := by
      have h := hsplit_B x.1
      rw [hπ0, liftMap_zero, add_zero] at h
      exact h
    have hr_inv : ∀ g : G,
        diagAction ρB (subAction ρV W hW) g (liftMap (B := B) r x.1) =
          liftMap (B := B) r x.1 := by
      intro g
      apply hιB_inj
      rw [← liftMap_diag_equiv ρB (subAction ρV W hW) ρV W.subtype hW_eq g, hx_eq, x.2 g]
    exact ⟨⟨liftMap (B := B) r x.1, hr_inv⟩, Subtype.ext hx_eq⟩

lemma fontaineD_sub_quot_exact {G E B V : Type} [Group G] [Field E] [Field B] [Algebra E B]
    (ρB : G →* (B ≃ₐ[E] B))
    (hfixed : ∀ b : B, (∀ g : G, ρB g b = b) → ∃ c : E, algebraMap E B c = b)
    [AddCommGroup V] [Module E V] (ρV : G →* (V ≃ₗ[E] V))
    [FiniteDimensional E V]
    (W : Submodule E V)
    (hW : ∀ (g : G) (w : V), w ∈ W → ρV g w ∈ W) :
    Module.finrank E (fontaineD ρB ρV) ≤
      Module.finrank E (fontaineD ρB (subAction ρV W hW)) +
      Module.finrank E (fontaineD ρB (quotAction ρV W hW)) ∧
    (Module.finrank E (fontaineD ρB ρV) = Module.finrank E V →
      Module.finrank E (fontaineD ρB (subAction ρV W hW)) =
        Module.finrank E W ∧
      Module.finrank E (fontaineD ρB (quotAction ρV W hW)) =
        Module.finrank E (V ⧸ W)) := by
  have : FiniteDimensional E (fontaineD ρB ρV) :=
    (fontaineD_finite_and_bound ρB hfixed ρV).1
  have : FiniteDimensional E (fontaineD ρB (subAction ρV W hW)) :=
    (fontaineD_finite_and_bound ρB hfixed (subAction ρV W hW)).1
  have : FiniteDimensional E (fontaineD ρB (quotAction ρV W hW)) :=
    (fontaineD_finite_and_bound ρB hfixed (quotAction ρV W hW)).1
  rcases fontaineD_exact_seq ρB ρV W hW with
    ⟨ιD, πD, hι_add, hι_smul, hπ_add, hπ_smul, hιD, hker⟩
  have hle_sum : Module.finrank E (fontaineD ρB ρV) ≤
      Module.finrank E (fontaineD ρB (subAction ρV W hW)) +
      Module.finrank E (fontaineD ρB (quotAction ρV W hW)) :=
    finrank_le_of_left_exact_fn ιD πD hι_add hι_smul hπ_add hπ_smul hιD hker
  refine ⟨hle_sum, ?_⟩
  intro hadm
  have hW_le := (fontaineD_finite_and_bound ρB hfixed (subAction ρV W hW)).2
  have hQ_le := (fontaineD_finite_and_bound ρB hfixed (quotAction ρV W hW)).2
  have hdim_V : Module.finrank E (V ⧸ W) + Module.finrank E W = Module.finrank E V :=
    Submodule.finrank_quotient_add_finrank W
  omega

end Part1_FontaineAdmissibility

section Part2_WeaklyAdmissible

lemma sum_by_parts_int (d : ℤ → ℤ) (a b : ℤ) (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, i * (d i - d (i + 1)) =
      a * d a - b * d b + ∑ i ∈ Finset.Ico a b, d (i + 1) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by omega⟩
  subst hk
  induction k with
  | zero => simp
  | succ m ih =>
    have h1 : a + ((m + 1 : ℕ) : ℤ) = (a + m) + 1 := by omega
    have hle : a ≤ a + (m : ℤ) := by omega
    have hIco : Finset.Ico a ((a + m) + 1) = insert (a + m) (Finset.Ico a (a + m)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : (a + m : ℤ) ∉ Finset.Ico a (a + m) := by simp
    rw [h1, hIco, Finset.sum_insert hnot, Finset.sum_insert hnot, ih hle]
    ring

lemma hodgeDeg_sum_by_parts (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Fil : ℤ → Submodule K V) (a b : ℤ)
    (hFil : IsBoundedFiltration K Fil a b) :
    hodgeDeg K Fil a b =
      a * (Module.finrank K V : ℤ) +
      ∑ i ∈ Finset.Ico a b, (Module.finrank K (Fil (i + 1)) : ℤ) := by
  unfold hodgeDeg
  rw [sum_by_parts_int (fun i => (Module.finrank K (Fil i) : ℤ)) a b hFil.1]
  rw [hFil.2.2.1, hFil.2.2.2, finrank_top, finrank_bot]
  simp

lemma fil_antitone {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {Fil : ℤ → Submodule K V} (hanti : ∀ i : ℤ, Fil (i + 1) ≤ Fil i) {i j : ℤ} (hij : i ≤ j) :
    Fil j ≤ Fil i := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = i + k := ⟨(j - i).toNat, by omega⟩
  induction k with
  | zero => simp
  | succ m ih =>
    have heq : i + ((m + 1 : ℕ) : ℤ) = (i + m) + 1 := by omega
    rw [heq]
    exact le_trans (hanti (i + m)) (ih (by omega))

lemma hodgeDeg_add_sub_quot (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Fil : ℤ → Submodule K V) (a b : ℤ)
    (hFil : IsBoundedFiltration K Fil a b) (W : Submodule K V) :
    hodgeDeg K Fil a b =
      hodgeDeg K (subFil Fil W) a b + hodgeDeg K (quotFil Fil W) a b := by
  have hsub_bd : IsBoundedFiltration K (subFil Fil W) a b :=
    ⟨hFil.1, fun i => Submodule.comap_mono (hFil.2.1 i),
     by simp [subFil, hFil.2.2.1], by simp [subFil, hFil.2.2.2]⟩
  have hquot_bd : IsBoundedFiltration K (quotFil Fil W) a b :=
    ⟨hFil.1, fun i => Submodule.map_mono (hFil.2.1 i),
     by simp [quotFil, hFil.2.2.1, Submodule.range_mkQ],
     by simp [quotFil, hFil.2.2.2]⟩
  rw [hodgeDeg_sum_by_parts K V Fil a b hFil,
      hodgeDeg_sum_by_parts K W (subFil Fil W) a b hsub_bd,
      hodgeDeg_sum_by_parts K (V ⧸ W) (quotFil Fil W) a b hquot_bd]
  have hdim_i : ∀ i : ℤ,
      (Module.finrank K (Fil i) : ℤ) =
        (Module.finrank K (subFil Fil W i) : ℤ) + (Module.finrank K (quotFil Fil W i) : ℤ) := by
    intro i
    let g : Fil i →ₗ[K] (V ⧸ W) := W.mkQ.comp (Fil i).subtype
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    have hrange : LinearMap.range g = quotFil Fil W i := by
      ext q
      simp [g, quotFil]
    have hker_iso : LinearMap.ker g ≃ₗ[K] subFil Fil W i :=
      { toFun := fun x => ⟨⟨x.1.1, (Submodule.Quotient.mk_eq_zero W).mp x.2⟩, x.1.2⟩
        invFun := fun y => ⟨⟨y.1.1, y.2⟩, (Submodule.Quotient.mk_eq_zero W).mpr y.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker : Module.finrank K (LinearMap.ker g) = Module.finrank K (subFil Fil W i) :=
      hker_iso.finrank_eq
    rw [hrange, hker] at hrn
    have hsum_nat : Module.finrank K (subFil Fil W i) + Module.finrank K (quotFil Fil W i) =
        Module.finrank K (Fil i) := by omega
    exact_mod_cast hsum_nat.symm
  have hdim_V : (Module.finrank K V : ℤ) =
      (Module.finrank K W : ℤ) + (Module.finrank K (V ⧸ W) : ℤ) := by
    have h := Submodule.finrank_quotient_add_finrank W
    omega
  have hsum : ∑ i ∈ Finset.Ico a b, (Module.finrank K (Fil (i + 1)) : ℤ) =
      (∑ i ∈ Finset.Ico a b, (Module.finrank K (subFil Fil W (i + 1)) : ℤ)) +
      (∑ i ∈ Finset.Ico a b, (Module.finrank K (quotFil Fil W (i + 1)) : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hdim_i (i + 1)
  rw [hdim_V, hsum]
  ring

lemma coim_le_im_and_strict (K V₁ V₂ : Type) [Field K]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (Fil₁ : ℤ → Submodule K V₁) (Fil₂ : ℤ → Submodule K V₂) (a b : ℤ)
    (f : V₁ →ₗ[K] V₂)
    (hFil₁ : IsBoundedFiltration K Fil₁ a b) (hFil₂ : IsBoundedFiltration K Fil₂ a b)
    (hf : ∀ i : ℤ, (Fil₁ i).map f ≤ Fil₂ i) :
    hodgeDeg K (quotFil Fil₁ (LinearMap.ker f)) a b ≤
      hodgeDeg K (subFil Fil₂ (LinearMap.range f)) a b ∧
    (hodgeDeg K (quotFil Fil₁ (LinearMap.ker f)) a b =
        hodgeDeg K (subFil Fil₂ (LinearMap.range f)) a b ↔
      IsStrictFiltered Fil₁ Fil₂ f) := by
  have hcoim_bd : IsBoundedFiltration K (quotFil Fil₁ (LinearMap.ker f)) a b :=
    ⟨hFil₁.1, fun i => Submodule.map_mono (hFil₁.2.1 i),
     by simp [quotFil, hFil₁.2.2.1, Submodule.range_mkQ],
     by simp [quotFil, hFil₁.2.2.2]⟩
  have him_bd : IsBoundedFiltration K (subFil Fil₂ (LinearMap.range f)) a b :=
    ⟨hFil₂.1, fun i => Submodule.comap_mono (hFil₂.2.1 i),
     by simp [subFil, hFil₂.2.2.1], by simp [subFil, hFil₂.2.2.2]⟩
  rw [hodgeDeg_sum_by_parts K (V₁ ⧸ LinearMap.ker f) _ a b hcoim_bd,
      hodgeDeg_sum_by_parts K (LinearMap.range f) _ a b him_bd]
  let eCI : (V₁ ⧸ LinearMap.ker f) ≃ₗ[K] LinearMap.range f := f.quotKerEquivRange
  have hdim_CI : Module.finrank K (V₁ ⧸ LinearMap.ker f) = Module.finrank K (LinearMap.range f) :=
    eCI.finrank_eq
  have hcoim_map : ∀ i : ℤ,
      Module.finrank K (quotFil Fil₁ (LinearMap.ker f) i) =
        Module.finrank K ((Fil₁ i).map f) := by
    intro i
    have hequiv : quotFil Fil₁ (LinearMap.ker f) i ≃ₗ[K] ((Fil₁ i).map f) :=
      { toFun := fun q => ⟨((LinearMap.range f).subtype (eCI q.1)), by
          rcases q.2 with ⟨x, hx, hqx⟩
          rw [← hqx]
          exact ⟨x, hx, rfl⟩⟩
        invFun := fun y =>
          ⟨eCI.symm ⟨y.1, by rcases y.2 with ⟨x, _, hxy⟩; exact ⟨x, hxy⟩⟩, by
            rcases y.2 with ⟨x, hx, hyx⟩
            have h1 : eCI ((LinearMap.ker f).mkQ x) = ⟨y.1, ⟨x, hyx⟩⟩ := Subtype.ext hyx
            rw [← h1, eCI.symm_apply_apply]
            exact ⟨x, hx, rfl⟩⟩
        left_inv := fun q => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by
          change ((eCI (eCI.symm ⟨y.1, _⟩)).1) = y.1
          simp)
        map_add' := fun _ _ => Subtype.ext (by simp)
        map_smul' := fun _ _ => Subtype.ext (by simp) }
    exact hequiv.finrank_eq
  have him_eq : ∀ i : ℤ,
      Module.finrank K (subFil Fil₂ (LinearMap.range f) i) =
        Module.finrank K ↥(Fil₂ i ⊓ LinearMap.range f) := by
    intro i
    let e : subFil Fil₂ (LinearMap.range f) i ≃ₗ[K] ↥(Fil₂ i ⊓ LinearMap.range f) :=
      { toFun := fun x => ⟨x.1.1, ⟨x.2, x.1.2⟩⟩
        invFun := fun y => ⟨⟨y.1, y.2.2⟩, y.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  have hle_sub : ∀ i : ℤ, (Fil₁ i).map f ≤ Fil₂ i ⊓ LinearMap.range f := fun i =>
    le_inf (hf i) (fun _ hy => by rcases hy with ⟨x, _, rfl⟩; exact ⟨x, rfl⟩)
  have hle_dim : ∀ i : ℤ,
      (Module.finrank K (quotFil Fil₁ (LinearMap.ker f) i) : ℤ) ≤
        (Module.finrank K (subFil Fil₂ (LinearMap.range f) i) : ℤ) := by
    intro i
    rw [hcoim_map i, him_eq i]
    exact_mod_cast Submodule.finrank_mono (hle_sub i)
  have hsum_le :
      ∑ i ∈ Finset.Ico a b, (Module.finrank K (quotFil Fil₁ (LinearMap.ker f) (i + 1)) : ℤ) ≤
      ∑ i ∈ Finset.Ico a b, (Module.finrank K (subFil Fil₂ (LinearMap.range f) (i + 1)) : ℤ) :=
    Finset.sum_le_sum fun i _ => hle_dim (i + 1)
  rw [hdim_CI]
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hsum_eq :
        ∑ i ∈ Finset.Ico a b, (Module.finrank K (quotFil Fil₁ (LinearMap.ker f) (i + 1)) : ℤ) =
        ∑ i ∈ Finset.Ico a b, (Module.finrank K (subFil Fil₂ (LinearMap.range f) (i + 1)) : ℤ) := by
      linarith
    have hterm_eq : ∀ i ∈ Finset.Ico a b,
        (Module.finrank K (quotFil Fil₁ (LinearMap.ker f) (i + 1)) : ℤ) =
          (Module.finrank K (subFil Fil₂ (LinearMap.range f) (i + 1)) : ℤ) := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨i₀, hi₀, hne⟩
      have hlt : (Module.finrank K (quotFil Fil₁ (LinearMap.ker f) (i₀ + 1)) : ℤ) <
          (Module.finrank K (subFil Fil₂ (LinearMap.range f) (i₀ + 1)) : ℤ) :=
        lt_of_le_of_ne (hle_dim (i₀ + 1)) hne
      have hstrict := Finset.sum_lt_sum (fun i _ => hle_dim (i + 1)) ⟨i₀, hi₀, hlt⟩
      linarith
    intro j
    by_cases hja : j ≤ a
    · have h1 : Fil₁ j = ⊤ := top_unique (hFil₁.2.2.1 ▸ fil_antitone hFil₁.2.1 hja)
      have h2 : Fil₂ j = ⊤ := top_unique (hFil₂.2.2.1 ▸ fil_antitone hFil₂.2.1 hja)
      rw [h1, h2, Submodule.map_top, top_inf_eq]
    · by_cases hjb : b ≤ j
      · have h1 : Fil₁ j = ⊥ := bot_unique (hFil₁.2.2.2 ▸ fil_antitone hFil₁.2.1 hjb)
        have h2 : Fil₂ j = ⊥ := bot_unique (hFil₂.2.2.2 ▸ fil_antitone hFil₂.2.1 hjb)
        rw [h1, h2, Submodule.map_bot, bot_inf_eq]
      · have hjmem : j - 1 ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hdim_eq := hterm_eq (j - 1) hjmem
        have hj1 : j - 1 + 1 = j := by omega
        rw [hj1, hcoim_map j, him_eq j] at hdim_eq
        have hdim_nat : Module.finrank K ((Fil₁ j).map f) =
            Module.finrank K ↥(Fil₂ j ⊓ LinearMap.range f) := by exact_mod_cast hdim_eq
        exact Submodule.eq_of_le_of_finrank_eq (hle_sub j) hdim_nat
  · intro hstrict
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoim_map (i + 1), him_eq (i + 1), hstrict (i + 1)]

lemma weak_admissible_strict_and_abelian (K V₁ V₂ : Type) [Field K]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (Fil₁ : ℤ → Submodule K V₁) (Fil₂ : ℤ → Submodule K V₂) (a b : ℤ)
    (f : V₁ →ₗ[K] V₂) (tN₁ _tN₂ tNker tNim : ℤ)
    (hFil₁ : IsBoundedFiltration K Fil₁ a b) (hFil₂ : IsBoundedFiltration K Fil₂ a b)
    (hf : ∀ i : ℤ, (Fil₁ i).map f ≤ Fil₂ i)
    (ht1 : hodgeDeg K Fil₁ a b = tN₁)
    (_ht2 : hodgeDeg K Fil₂ a b = _tN₂)
    (hker_le : hodgeDeg K (subFil Fil₁ (LinearMap.ker f)) a b ≤ tNker)
    (him_le : hodgeDeg K (subFil Fil₂ (LinearMap.range f)) a b ≤ tNim)
    (htN : tN₁ = tNker + tNim) :
    IsStrictFiltered Fil₁ Fil₂ f ∧
    hodgeDeg K (subFil Fil₁ (LinearMap.ker f)) a b = tNker ∧
    hodgeDeg K (subFil Fil₂ (LinearMap.range f)) a b = tNim := by
  have hadd := hodgeDeg_add_sub_quot K V₁ Fil₁ a b hFil₁ (LinearMap.ker f)
  rcases coim_le_im_and_strict K V₁ V₂ Fil₁ Fil₂ a b f hFil₁ hFil₂ hf with ⟨hcoim_le, hstrict_iff⟩
  have hcoim_eq : hodgeDeg K (quotFil Fil₁ (LinearMap.ker f)) a b =
      hodgeDeg K (subFil Fil₂ (LinearMap.range f)) a b := by linarith
  exact ⟨hstrict_iff.mp hcoim_eq, by linarith, by linarith⟩

end Part2_WeaklyAdmissible

section Part3_TiltPerfection

lemma part3 (R : Type) [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p] :
    CharP (tiltSubring R p) p ∧
    (∃ φ : tiltSubring R p ≃+* tiltSubring R p, ∀ x : tiltSubring R p, φ x = x ^ p) ∧
    (∀ (S : Type) [CommRing S] [CharP S p] (f : S →+* R),
      Function.Bijective (fun s : S => s ^ p) →
      ∃! g : S →+* tiltSubring R p, (tiltSharp R p).comp g = f) := by
  have hchar : CharP (tiltSubring R p) p := by
    refine ⟨fun n => ?_⟩
    constructor
    · intro h
      have h0 : ((n : tiltSubring R p)).1 0 = 0 := by rw [h]; rfl
      simpa using (CharP.cast_eq_zero_iff R p n).mp (by simpa using h0)
    · intro hdvd
      apply Subtype.ext
      funext k
      have h0 : (n : R) = 0 := (CharP.cast_eq_zero_iff R p n).mpr hdvd
      simpa using h0
  let φ : tiltSubring R p ≃+* tiltSubring R p :=
    { toFun := fun x =>
        ⟨fun n => (x.1 n) ^ p, fun n => by dsimp only; rw [x.2 n]⟩
      invFun := fun x =>
        ⟨fun n => x.1 (n + 1), fun n => x.2 (n + 1)⟩
      left_inv := fun x => Subtype.ext (funext fun n => x.2 n)
      right_inv := fun x => Subtype.ext (funext fun n => x.2 n)
      map_mul' := fun x y => Subtype.ext (funext fun n => mul_pow (x.1 n) (y.1 n) p)
      map_add' := fun x y => Subtype.ext (funext fun n => add_pow_char (x.1 n) (y.1 n) p) }
  have hφ_eq : ∀ x : tiltSubring R p, φ x = x ^ p := fun x =>
    Subtype.ext (funext fun n => by simp [φ])
  refine ⟨hchar, ⟨φ, hφ_eq⟩, ?_⟩
  intro S _ _ f hbij
  let frobS : S ≃+* S :=
    RingEquiv.ofBijective (frobenius S p) hbij
  let invFrob : S →+* S := frobS.symm.toRingHom
  have hinv_pow : ∀ s : S, (invFrob s) ^ p = s := fun s => frobS.apply_symm_apply s
  let invPow : ℕ → (S →+* S) := fun n => Nat.rec (RingHom.id S) (fun _ acc => invFrob.comp acc) n
  have hinvPow_succ : ∀ (n : ℕ) (s : S), (invPow (n + 1) s) ^ p = invPow n s := fun n s =>
    hinv_pow (invPow n s)
  let g : S →+* tiltSubring R p :=
    { toFun := fun s =>
        ⟨fun n => f (invPow n s), fun n => by rw [← map_pow, hinvPow_succ n s]⟩
      map_one' := Subtype.ext (funext fun n => by simp [map_one])
      map_mul' := fun s₁ s₂ => Subtype.ext (funext fun n => by simp [map_mul])
      map_zero' := Subtype.ext (funext fun n => by simp [map_zero])
      map_add' := fun s₁ s₂ => Subtype.ext (funext fun n => by simp [map_add]) }
  refine ⟨g, by ext s; rfl, ?_⟩
  intro g' hg'
  ext s n
  induction n generalizing s with
  | zero =>
    exact congrFun (congrArg DFunLike.coe hg') s
  | succ m ih =>
    have h1 := ih (invFrob s)
    have h2 : (g' (invFrob s)).1 m = (g' s).1 (m + 1) := by
      have hpow : (g' (invFrob s)) ^ p = g' s := by
        rw [← map_pow, hinv_pow s]
      have hseq : ((g' (invFrob s)) ^ p).1 (m + 1) = (g' s).1 (m + 1) := by rw [hpow]
      have hpow_at : ((g' (invFrob s)) ^ p).1 (m + 1) = ((g' (invFrob s)).1 (m + 1)) ^ p := by
        simp
      rw [hpow_at, (g' (invFrob s)).2 m] at hseq
      exact hseq
    have hinv_comm : invPow (m + 1) s = invPow m (invFrob s) := by
      clear ih h1 h2 hg' g'
      induction m generalizing s with
      | zero => rfl
      | succ k ihk =>
        change invFrob (invPow (k + 1) s) = invFrob (invPow k (invFrob s))
        rw [ihk s]
    rw [← h2, h1]
    change f (invPow m (invFrob s)) = f (invPow (m + 1) s)
    rw [hinv_comm]

end Part3_TiltPerfection

end OMA.P_mo_424578

open OMA.S_mo_424578 OMA.P_mo_424578

theorem OMA.solution : type_of% @OMA.S_mo_424578.main :=
  ⟨fun _G E _B V _ _ _ _ ρB hfixed _ _ ρV =>
     ⟨comparisonMap_injective ρB hfixed ρV,
      fun hfin =>
        letI : FiniteDimensional E V := hfin
        ⟨(fontaineD_finite_and_bound ρB hfixed ρV).2, fontaineD_bijective_iff ρB hfixed ρV⟩,
      fun hfin W hW =>
        letI : FiniteDimensional E V := hfin
        fontaineD_sub_quot_exact ρB hfixed ρV W hW⟩,
   ⟨hodgeDeg_sum_by_parts, hodgeDeg_add_sub_quot, coim_le_im_and_strict,
    weak_admissible_strict_and_abelian⟩,
   part3⟩
