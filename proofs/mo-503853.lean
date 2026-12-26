import OMAStatements.S_mo_503853

namespace OMA.P_mo_503853

open OMA.S_mo_503853
open scoped TensorProduct NumberField Polynomial Topology WithZero

/-! ### Section 1: Vanishing of cyclic 2-cocycle inflation -/

private lemma zmod_pow_act_add {M : Type*} [CommGroup M] (α : MulAut M) {d : ℕ}
    [NeZero d] (hα : α ^ d = 1) (i j : ZMod d) :
    α ^ (i + j).val = α ^ i.val * α ^ j.val := by
  have hd : 0 < d := NeZero.pos d
  have h1 : (i + j).val = (i.val + j.val) % d := ZMod.val_add i j
  rw [h1, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod (i.val + j.val) d]
  rw [pow_add, pow_mul, hα, one_pow, one_mul]

private lemma cyclic_inflation_coboundary {M : Type*} [CommGroup M]
    {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (hM : ∀ x : M, x ^ k = 1) (α : MulAut M) (hα : α ^ d = 1)
    (c : ZMod d × ZMod d → M)
    (hc : ∀ i j l : ZMod d,
      (α ^ i.val) (c (j, l)) * c (i, j + l) = c (i + j, l) * c (i, j)) :
    ∃ f : ZMod (d * k) → M,
      ∀ i j : ZMod (d * k),
        let cast := ZMod.castHom (dvd_mul_right d k) (ZMod d)
        c (cast i, cast j) = (α ^ (cast i).val) (f j) * (f (i + j))⁻¹ * f i := by
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero (d * k) := ⟨(Nat.mul_pos hd hk).ne'⟩
  let cast : ZMod (d * k) →+* ZMod d := ZMod.castHom (dvd_mul_right d k) (ZMod d)
  by_cases hd1 : d = 1
  · subst hd1
    refine ⟨fun _ => c (0, 0), fun i j => ?_⟩
    have hi : cast i = 0 := Subsingleton.elim _ _
    have hj : cast j = 0 := Subsingleton.elim _ _
    change c (cast i, cast j) = (α ^ (cast i).val) (c (0, 0)) * (c (0, 0))⁻¹ * c (0, 0)
    rw [hi, hj, ZMod.val_zero, pow_zero, MulAut.one_apply, mul_inv_cancel, one_mul]
  have hd2 : 1 < d := lt_of_le_of_ne hd (Ne.symm hd1)
  have h_one_val : (1 : ZMod d).val = 1 :=
    (ZMod.val_one_eq_one_mod d).trans (Nat.mod_eq_of_lt hd2)
  -- Step 1: normalize `c` by a 1-cochain `h : ZMod d → M`.
  let h_nat : ℕ → M := Nat.rec (c (0, 0)) (fun r hr => hr * (c ((r : ZMod d), 1))⁻¹)
  have hc01 : c (0, 1) = c (0, 0) := by
    have h0 := hc 0 0 1
    simp only [ZMod.val_zero, pow_zero, MulAut.one_apply, zero_add] at h0
    exact mul_left_cancel h0
  have hh1 : h_nat 1 = 1 := by
    change h_nat 0 * (c ((0 : ℕ), 1))⁻¹ = 1
    simp [h_nat, hc01]
  let h : ZMod d → M := fun x => h_nat x.val
  let δh : ZMod d × ZMod d → M := fun p => (α ^ p.1.val) (h p.2) * (h (p.1 + p.2))⁻¹ * h p.1
  let c' : ZMod d × ZMod d → M := fun p => c p * (δh p)⁻¹
  have hc' : ∀ i j l : ZMod d,
      (α ^ i.val) (c' (j, l)) * c' (i, j + l) = c' (i + j, l) * c' (i, j) := by
    intro i j l
    have hδ : (α ^ i.val) (δh (j, l)) * δh (i, j + l) = δh (i + j, l) * δh (i, j) := by
      dsimp only [δh]
      simp only [map_mul, map_inv, ← MulAut.mul_apply, ← zmod_pow_act_add α hα]
      rw [← add_assoc i j l]
      calc
        (α ^ (i + j).val) (h l) * ((α ^ i.val) (h (j + l)))⁻¹ * (α ^ i.val) (h j) *
            ((α ^ i.val) (h (j + l)) * (h (i + j + l))⁻¹ * h i)
            = (α ^ (i + j).val) (h l) * (h (i + j + l))⁻¹ * (α ^ i.val) (h j) * h i *
                (((α ^ i.val) (h (j + l)))⁻¹ * (α ^ i.val) (h (j + l))) := by ac_rfl
        _ = (α ^ (i + j).val) (h l) * (h (i + j + l))⁻¹ * (α ^ i.val) (h j) * h i := by
              rw [inv_mul_cancel, mul_one]
        _ = (α ^ (i + j).val) (h l) * (h (i + j + l))⁻¹ * (α ^ i.val) (h j) * h i *
              (h (i + j) * (h (i + j))⁻¹) := by rw [mul_inv_cancel, mul_one]
        _ = (α ^ (i + j).val) (h l) * (h (i + j + l))⁻¹ * h (i + j) *
              ((α ^ i.val) (h j) * (h (i + j))⁻¹ * h i) := by ac_rfl
    dsimp only [c']
    rw [map_mul, map_inv]
    calc
      (α ^ i.val) (c (j, l)) * ((α ^ i.val) (δh (j, l)))⁻¹ * (c (i, j + l) * (δh (i, j + l))⁻¹)
          = ((α ^ i.val) (c (j, l)) * c (i, j + l)) *
              ((α ^ i.val) (δh (j, l)) * δh (i, j + l))⁻¹ := by
            rw [mul_inv ((α ^ i.val) (δh (j, l))) (δh (i, j + l))]; ac_rfl
      _ = (c (i + j, l) * c (i, j)) * (δh (i + j, l) * δh (i, j))⁻¹ := by rw [hc i j l, hδ]
      _ = c (i + j, l) * (δh (i + j, l))⁻¹ * (c (i, j) * (δh (i, j))⁻¹) := by
            rw [mul_inv (δh (i + j, l)) (δh (i, j))]; ac_rfl
  have hc'00 : c' (0, 0) = 1 := by
    dsimp only [c', δh, h]
    simp [h_nat]
  have hc'0 : ∀ j : ZMod d, c' (0, j) = 1 := by
    intro j
    have h0 := hc' 0 0 j
    simp only [ZMod.val_zero, pow_zero, MulAut.one_apply, zero_add, hc'00, mul_one] at h0
    have := mul_right_cancel (b := c' (0, j)) (by simpa using h0)
    exact this
  have hc'i0 : ∀ i : ZMod d, c' (i, 0) = 1 := by
    intro i
    have h0 := hc' i 0 0
    simp only [add_zero, hc'00, map_one, one_mul] at h0
    exact (mul_left_cancel (a := c' (i, 0)) (by simpa using h0)).symm
  have hc'r1 : ∀ r : ℕ, r + 1 < d → c' ((r : ZMod d), 1) = 1 := by
    intro r hr
    have hrv : ((r : ZMod d)).val = r := ZMod.val_natCast_of_lt (Nat.lt_of_succ_lt hr)
    have hr1v : (((r : ZMod d) + 1)).val = r + 1 := by
      have : (r : ZMod d) + 1 = ((r + 1 : ℕ) : ZMod d) := by push_cast; rfl
      rw [this, ZMod.val_natCast_of_lt hr]
    dsimp only [c', δh, h]
    rw [hrv, h_one_val, hr1v, hh1, map_one, one_mul]
    change c ((r : ZMod d), 1) * ((h_nat r * (c ((r : ZMod d), 1))⁻¹)⁻¹ * h_nat r)⁻¹ = 1
    group
  -- Step 2: explicit formula for `c'`.
  let a : M := c' (((d - 1 : ℕ) : ZMod d), 1)
  have hc'_formula : ∀ (j_nat : ℕ), j_nat < d → ∀ (i_nat : ℕ), i_nat < d →
      c' ((i_nat : ZMod d), (j_nat : ZMod d)) = if i_nat + j_nat < d then 1 else a := by
    intro j_nat hj
    induction j_nat with
    | zero =>
      intro i_nat hi
      simp [hi, hc'i0]
    | succ j ih =>
      intro i_nat hi
      by_cases hi0 : i_nat = 0
      · subst hi0
        simp [hj, hc'0]
      have hi_pos : 0 < i_nat := Nat.pos_of_ne_zero hi0
      have hj_lt : j < d := Nat.lt_of_succ_lt hj
      have hcoc := hc' (i_nat : ZMod d) (j : ZMod d) 1
      have hj1 : c' ((j : ZMod d), 1) = 1 := hc'r1 j hj
      rw [hj1, map_one, one_mul] at hcoc
      have hcast : (j : ZMod d) + 1 = ((j + 1 : ℕ) : ZMod d) := by push_cast; rfl
      rw [hcast] at hcoc
      rw [hcoc, ih hj_lt i_nat hi]
      have hsum_cast : (i_nat : ZMod d) + (j : ZMod d) = ((i_nat + j : ℕ) : ZMod d) := by
        push_cast; rfl
      rw [hsum_cast]
      by_cases hlt : i_nat + (j + 1) < d
      · have h1 : i_nat + j < d := by omega
        have h2 : (i_nat + j) + 1 < d := by omega
        rw [if_pos hlt, if_pos h1, hc'r1 (i_nat + j) h2, mul_one]
      · rw [if_neg hlt]
        by_cases heq : i_nat + j = d - 1
        · have h1 : i_nat + j < d := by omega
          rw [if_pos h1, heq, mul_one]
        · have hge : d ≤ i_nat + j := by omega
          have hnot : ¬ (i_nat + j < d) := not_lt.mpr hge
          rw [if_neg hnot]
          have hsub : ((i_nat + j : ℕ) : ZMod d) = ((i_nat + j - d : ℕ) : ZMod d) := by
            have hadd : (i_nat + j - d) + d = i_nat + j := Nat.sub_add_cancel hge
            rw [← hadd]
            push_cast
            simp
          have hsub_lt : (i_nat + j - d) + 1 < d := by omega
          rw [hsub, hc'r1 (i_nat + j - d) hsub_lt, one_mul]
  have hαa : α a = a := by
    have hcoc := hc' 1 ((d - 1 : ℕ) : ZMod d) 1
    have h1d : (1 : ZMod d) + ((d - 1 : ℕ) : ZMod d) = 0 := by
      have : (1 : ZMod d) + ((d - 1 : ℕ) : ZMod d) = ((1 + (d - 1) : ℕ) : ZMod d) := by
        push_cast; rfl
      rw [this, show 1 + (d - 1) = d by omega, ZMod.natCast_self]
    have hd1' : ((d - 1 : ℕ) : ZMod d) + 1 = 0 := by
      rw [add_comm]; exact h1d
    rw [h_one_val, pow_one, hd1', h1d, hc'i0, hc'0, mul_one, one_mul] at hcoc
    have h1dm1 : c' (1, ((d - 1 : ℕ) : ZMod d)) = a := by
      have := hc'_formula (d - 1) (by omega) 1 hd2
      simp only [Nat.cast_one] at this
      rw [this, if_neg (by omega)]
    rw [h1dm1] at hcoc
    exact hcoc
  have hα_pow_a : ∀ n : ℕ, (α ^ n) a = a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', MulAut.mul_apply, ih, hαa]
  -- Step 3: construct the coboundary `g` for the inflated cocycle `c' ∘ (cast × cast)`.
  let g : ZMod (d * k) → M := fun x => (a ^ (x.val / d))⁻¹
  have hg_inv : ∀ (r : ℕ) (x : ZMod (d * k)), (α ^ r) (g x) = g x := by
    intro r x
    dsimp only [g]
    rw [map_inv, map_pow, hα_pow_a r]
  have hcast_val : ∀ x : ZMod (d * k), (cast x).val = x.val % d := by
    intro x
    have : cast x = ((x.val : ℕ) : ZMod d) := by
      rw [← map_natCast cast x.val, ZMod.natCast_zmod_val]
    rw [this, ZMod.val_natCast]
  have hc'_cob : ∀ i j : ZMod (d * k),
      c' (cast i, cast j) = (α ^ (cast i).val) (g j) * (g (i + j))⁻¹ * g i := by
    intro i j
    rw [hg_inv]
    dsimp only [g]
    rw [inv_inv]
    have hci : cast i = (((i.val % d : ℕ) : ZMod d)) := by
      rw [← hcast_val i, ZMod.natCast_zmod_val]
    have hcj : cast j = (((j.val % d : ℕ) : ZMod d)) := by
      rw [← hcast_val j, ZMod.natCast_zmod_val]
    rw [hci, hcj, hc'_formula (j.val % d) (Nat.mod_lt _ hd) (i.val % d) (Nat.mod_lt _ hd)]
    have hsum_div : (i.val + j.val) / d =
        i.val / d + j.val / d + if i.val % d + j.val % d < d then 0 else 1 := by
      have hi_eq := (Nat.div_add_mod i.val d).symm
      have hj_eq := (Nat.div_add_mod j.val d).symm
      have hrm1 := Nat.mod_lt i.val hd
      have hrm2 := Nat.mod_lt j.val hd
      by_cases hlt : i.val % d + j.val % d < d
      · rw [if_pos hlt, add_zero]
        have heq : i.val + j.val = (i.val % d + j.val % d) + d * (i.val / d + j.val / d) := by
          rw [Nat.mul_add]; omega
        rw [heq, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hlt, zero_add]
      · rw [if_neg hlt]
        have heq : i.val + j.val =
            (i.val % d + j.val % d - d) + d * (i.val / d + j.val / d + 1) := by
          rw [Nat.mul_add, Nat.mul_add, mul_one]; omega
        rw [heq, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (by omega), zero_add]
    have hmod_div : a ^ ((i + j).val / d) = a ^ ((i.val + j.val) / d) := by
      rw [ZMod.val_add]
      have hlt_2dk : i.val + j.val < d * k + d * k := add_lt_add i.val_lt j.val_lt
      by_cases hlt : i.val + j.val < d * k
      · rw [Nat.mod_eq_of_lt hlt]
      · have hge : d * k ≤ i.val + j.val := not_lt.mp hlt
        have hmod : (i.val + j.val) % (d * k) = i.val + j.val - d * k := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have hdiv : (i.val + j.val - d * k) / d + k = (i.val + j.val) / d := by
          have : i.val + j.val = (i.val + j.val - d * k) + d * k := (Nat.sub_add_cancel hge).symm
          conv_rhs => rw [this]
          rw [Nat.add_mul_div_left _ _ hd]
        rw [← hdiv, pow_add, hM a, mul_one]
    rw [hmod_div, hsum_div, pow_add, pow_add]
    split_ifs
    · simp only [pow_zero, mul_one]
      calc
        1 = (a ^ (i.val / d))⁻¹ * a ^ (i.val / d) * ((a ^ (j.val / d))⁻¹ * a ^ (j.val / d)) := by
          simp
        _ = (a ^ (j.val / d))⁻¹ * (a ^ (i.val / d) * a ^ (j.val / d)) * (a ^ (i.val / d))⁻¹ := by
          ac_rfl
    · simp only [pow_one]
      calc
        a = a * ((a ^ (i.val / d))⁻¹ * a ^ (i.val / d)) *
              ((a ^ (j.val / d))⁻¹ * a ^ (j.val / d)) := by simp
        _ = (a ^ (j.val / d))⁻¹ * (a ^ (i.val / d) * a ^ (j.val / d) * a) *
              (a ^ (i.val / d))⁻¹ := by ac_rfl
  -- Step 4: combine `g` and `h ∘ cast`.
  refine ⟨fun x => g x * h (cast x), fun i j => ?_⟩
  change c (cast i, cast j) =
    (α ^ (cast i).val) (g j * h (cast j)) * (g (i + j) * h (cast (i + j)))⁻¹ *
      (g i * h (cast i))
  have h1 := hc'_cob i j
  have h2 : c (cast i, cast j) = c' (cast i, cast j) * δh (cast i, cast j) := by
    dsimp only [c']; group
  rw [h2, h1, map_add cast i j, map_mul, mul_inv]
  dsimp only [δh]
  ac_rfl

/-! ### Section 2: Finiteness of `B(L)` for any field `L / F` -/

private lemma finite_points_of_field {F : Type} [Field F]
    (B : FiniteAbelianGroupScheme F) (L : Type) [Field L] [Algebra F L] :
    Finite (B.Points L) := by
  classical
  let b := Module.finBasis F B.R
  let P : Fin (Module.finrank F B.R) → L[X] :=
    fun i => (minpoly F (b i)).map (algebraMap F L)
  have hP_ne : ∀ i, P i ≠ 0 := by
    intro i
    have h_int : IsIntegral F (b i) := Algebra.IsIntegral.isIntegral (b i)
    exact Polynomial.map_monic_ne_zero (minpoly.monic h_int)
  let S : Fin (Module.finrank F B.R) → Finset L := fun i => (P i).roots.toFinset
  let emb : B.Points L → ∀ i, S i := fun φ i =>
    ⟨φ (b i), by
      dsimp only [S]
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP_ne i)]
      have h0 : Polynomial.aeval (b i) (minpoly F (b i)) = 0 := minpoly.aeval F (b i)
      have h1 : Polynomial.aeval (φ (b i)) (minpoly F (b i)) = 0 := by
        rw [Polynomial.aeval_algHom_apply, h0, map_zero]
      simpa [P, Polynomial.aeval_def, Polynomial.eval_map] using h1⟩
  have hemb_inj : Function.Injective emb := by
    intro φ₁ φ₂ h
    have hb : ∀ i, φ₁ (b i) = φ₂ (b i) := fun i => congrArg Subtype.val (congrFun h i)
    apply AlgHom.ext; intro x
    have hx : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
    rw [hx, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower, hb i]
  exact Finite.of_injective emb hemb_inj

/-! ### Section 3: Krull-topology descent of a continuous 2-cocycle to a finite Galois field -/

private lemma mem_subtensor_exists_finset {F Fbar : Type} [Field F] [NumberField F]
    [Field Fbar] [Algebra F Fbar] (z : Abar F Fbar) :
    ∃ t : Finset Fbar,
      ∀ K : IntermediateField F Fbar, (t : Set Fbar) ⊆ K →
        z ∈ Set.range (Algebra.TensorProduct.map
          (AlgHom.id F (NumberField.AdeleRing (NumberField.RingOfIntegers F) F)) K.val) := by
  induction z using TensorProduct.induction_on with
  | zero =>
    refine ⟨∅, fun K _ => ⟨0, map_zero _⟩⟩
  | tmul a x =>
    refine ⟨{x}, fun K hK => ?_⟩
    have hx : x ∈ K := hK (by simp)
    exact ⟨a ⊗ₜ[F] ⟨x, hx⟩, rfl⟩
  | add z₁ z₂ ih₁ ih₂ =>
    classical
    obtain ⟨t₁, ht₁⟩ := ih₁
    obtain ⟨t₂, ht₂⟩ := ih₂
    refine ⟨t₁ ∪ t₂, fun K hK => ?_⟩
    obtain ⟨u₁, hu₁⟩ := ht₁ K (Set.Subset.trans (by simp) hK)
    obtain ⟨u₂, hu₂⟩ := ht₂ K (Set.Subset.trans (by simp) hK)
    exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂]⟩

private lemma exists_finite_galois_descent {F Fbar : Type} [Field F] [NumberField F]
    [Field Fbar] [Algebra F Fbar] [IsAlgClosure F Fbar]
    (B : FiniteAbelianGroupScheme F)
    (c : ContCocycle2 (Fbar ≃ₐ[F] Fbar) (B.Points (Abar F Fbar))
      (galoisActionAbar F Fbar B)) :
    ∃ K : IntermediateField F Fbar,
      FiniteDimensional F K ∧ Normal F K ∧
      (∀ g₁ g₂ n₁ n₂ : Fbar ≃ₐ[F] Fbar,
        n₁ ∈ K.fixingSubgroup → n₂ ∈ K.fixingSubgroup →
        c.toFun (g₁ * n₁, g₂ * n₂) = c.toFun (g₁, g₂)) ∧
      (∀ g₁ g₂ : Fbar ≃ₐ[F] Fbar, ∀ x : B.R,
        c.toFun (g₁, g₂) x ∈ Set.range (Algebra.TensorProduct.map
          (AlgHom.id F (NumberField.AdeleRing (NumberField.RingOfIntegers F) F)) K.val)) := by
  classical
  let _ : TopologicalSpace (B.Points (Abar F Fbar)) := ⊥
  have _ : DiscreteTopology (B.Points (Abar F Fbar)) := ⟨rfl⟩
  have : IsGalois F Fbar :=
    { to_isSeparable := inferInstance
      to_normal := inferInstance }
  let G := Fbar ≃ₐ[F] Fbar
  -- Step 1: finite open cover of compact `G × G` by cosets of `E_p.fixingSubgroup`.
  have hlocal : ∀ p : G × G, ∃ E : IntermediateField F Fbar,
      FiniteDimensional F E ∧
      ∀ n₁ ∈ E.fixingSubgroup, ∀ n₂ ∈ E.fixingSubgroup,
        c.toFun (p.1 * n₁, p.2 * n₂) = c.toFun p := by
    intro p
    have hopen : IsOpen (c.toFun ⁻¹' {c.toFun p}) :=
      c.continuous_toFun.isOpen_preimage {c.toFun p} trivial
    have hnhds : c.toFun ⁻¹' {c.toFun p} ∈ 𝓝 p := hopen.mem_nhds rfl
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := hnhds
    have h1 : (fun x => p.1 * x) ⁻¹' U₁ ∈ 𝓝 (1 : G) := by
      have hc1 : ContinuousAt (fun x : G => p.1 * x) 1 := (continuous_const_mul p.1).continuousAt
      simpa [ContinuousAt] using hc1.preimage_mem_nhds (by simpa using hU₁)
    have h2 : (fun x => p.2 * x) ⁻¹' U₂ ∈ 𝓝 (1 : G) := by
      have hc2 : ContinuousAt (fun x : G => p.2 * x) 1 := (continuous_const_mul p.2).continuousAt
      simpa [ContinuousAt] using hc2.preimage_mem_nhds (by simpa using hU₂)
    obtain ⟨E, hE_fin, hE⟩ :=
      (krullTopology_mem_nhds_one_iff F Fbar _).mp (Filter.inter_mem h1 h2)
    refine ⟨E, hE_fin, fun n₁ hn₁ n₂ hn₂ => ?_⟩
    have hn₁' : p.1 * n₁ ∈ U₁ := (hE hn₁).1
    have hn₂' : p.2 * n₂ ∈ U₂ := (hE hn₂).2
    exact hU (Set.mk_mem_prod hn₁' hn₂')
  choose E_p hE_fin hE_const using hlocal
  let V : G × G → Set (G × G) := fun p =>
    ((fun x => p.1 * x) '' (E_p p).fixingSubgroup) ×ˢ
    ((fun x => p.2 * x) '' (E_p p).fixingSubgroup)
  have hV_open : ∀ p, IsOpen (V p) := by
    intro p
    have : FiniteDimensional F (E_p p) := hE_fin p
    have ho : IsOpen ((E_p p).fixingSubgroup : Set G) :=
      IntermediateField.fixingSubgroup_isOpen (E_p p)
    exact (IsOpen.prod
      ((Homeomorph.mulLeft p.1).isOpenMap _ ho)
      ((Homeomorph.mulLeft p.2).isOpenMap _ ho))
  have hV_mem : ∀ p, p ∈ V p := fun p =>
    ⟨⟨1, (E_p p).fixingSubgroup.one_mem, mul_one p.1⟩,
     ⟨1, (E_p p).fixingSubgroup.one_mem, mul_one p.2⟩⟩
  have hcov : (Set.univ : Set (G × G)) ⊆ ⋃ p, V p := fun p _ => Set.mem_iUnion.mpr ⟨p, hV_mem p⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hV_open hcov
  -- Step 2: finite range of `c.toFun` (compact space into discrete space).
  have hrange_fin : (Set.range c.toFun).Finite :=
    (isCompact_range c.continuous_toFun).finite_of_discrete
  -- Step 3: collect finite generating sets `S₁` (from `E_p`, `p ∈ s`) and `S₂` (from `range c`).
  let b := Module.finBasis F B.R
  have hfin_E : ∀ p : G × G, ∃ t : Finset Fbar, (E_p p : Set Fbar) ≤
      (IntermediateField.adjoin F (t : Set Fbar) : Set Fbar) := by
    intro p
    have : FiniteDimensional F (E_p p) := hE_fin p
    let bp := Module.finBasis F (E_p p)
    refine ⟨Finset.univ.image (fun i => (bp i : Fbar)), fun x hx => ?_⟩
    have hrepr : (⟨x, hx⟩ : E_p p) = ∑ i, bp.repr ⟨x, hx⟩ i • bp i := (bp.sum_repr ⟨x, hx⟩).symm
    have hx_eq : x = ∑ i, bp.repr ⟨x, hx⟩ i • (bp i : Fbar) := by
      have h := congrArg (E_p p).val hrepr
      rw [map_sum] at h
      simp only [AlgHom.map_smul_of_tower] at h
      exact h
    rw [hx_eq]
    refine sum_mem fun i _ => IntermediateField.smul_mem _ ?_
    exact IntermediateField.subset_adjoin F _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
      (Finset.mem_univ i)))
  choose tE htE using hfin_E
  let S₁ : Finset Fbar := s.biUnion tE
  let rngFin : Finset (B.Points (Abar F Fbar)) := hrange_fin.toFinset
  have htC : ∀ (φ : B.Points (Abar F Fbar)) (i : Fin (Module.finrank F B.R)),
      ∃ t : Finset Fbar, ∀ K : IntermediateField F Fbar, (t : Set Fbar) ⊆ K →
        φ (b i) ∈ Set.range (Algebra.TensorProduct.map
          (AlgHom.id F (NumberField.AdeleRing (NumberField.RingOfIntegers F) F)) K.val) :=
    fun φ i => mem_subtensor_exists_finset (φ (b i))
  choose tC htC_spec using htC
  let S₂ : Finset Fbar := rngFin.biUnion (fun φ => Finset.univ.biUnion (fun i => tC φ i))
  let K₀ : IntermediateField F Fbar :=
    IntermediateField.adjoin F ((S₁ ∪ S₂ : Finset Fbar) : Set Fbar)
  have hK₀_fin : FiniteDimensional F K₀ :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let K : IntermediateField F Fbar := IntermediateField.normalClosure F (↥K₀) Fbar
  have hK_fin : FiniteDimensional F K := normalClosure.is_finiteDimensional F (↥K₀) Fbar
  have hK_norm : Normal F K := normalClosure.normal F (↥K₀) Fbar
  refine ⟨K, hK_fin, hK_norm, ?_, ?_⟩
  · intro g₁ g₂ n₁ n₂ hn₁ hn₂
    have hmem : (g₁, g₂) ∈ ⋃ p ∈ s, V p := hs (Set.mem_univ _)
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨p, hp_s, ⟨h₁, hh₁, hg₁⟩, ⟨h₂, hh₂, hg₂⟩⟩ := hmem
    have hEp_le : E_p p ≤ K := by
      intro x hx
      have hx' : x ∈ IntermediateField.adjoin F (tE p : Set Fbar) := htE p hx
      have hsub : (tE p : Set Fbar) ⊆ ((S₁ ∪ S₂ : Finset Fbar) : Set Fbar) := by
        intro y hy
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp_s, hy⟩))
      exact IntermediateField.le_normalClosure K₀ (IntermediateField.adjoin.mono F _ _ hsub hx')
    have hfix_le : K.fixingSubgroup ≤ (E_p p).fixingSubgroup :=
      IntermediateField.fixingSubgroup_antitone hEp_le
    have hg₁' : g₁ = p.1 * h₁ := hg₁.symm
    have hg₂' : g₂ = p.2 * h₂ := hg₂.symm
    rw [hg₁', hg₂', mul_assoc, mul_assoc]
    rw [hE_const p (h₁ * n₁) ((E_p p).fixingSubgroup.mul_mem hh₁ (hfix_le hn₁))
        (h₂ * n₂) ((E_p p).fixingSubgroup.mul_mem hh₂ (hfix_le hn₂))]
    exact (hE_const p h₁ hh₁ h₂ hh₂).symm
  · intro g₁ g₂ x
    let φ := c.toFun (g₁, g₂)
    have hφ_mem : φ ∈ rngFin := hrange_fin.mem_toFinset.mpr ⟨(g₁, g₂), rfl⟩
    let M_map := Algebra.TensorProduct.map
      (AlgHom.id F (NumberField.AdeleRing (NumberField.RingOfIntegers F) F)) K.val
    have hbi : ∀ i, φ (b i) ∈ M_map.range := by
      intro i
      refine htC_spec φ i K ?_
      intro y hy
      have hy' : y ∈ ((S₁ ∪ S₂ : Finset Fbar) : Set Fbar) :=
        Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨φ, hφ_mem, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hy⟩⟩))
      exact IntermediateField.le_normalClosure K₀ (IntermediateField.subset_adjoin F _ hy')
    have hx_repr : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
    change φ x ∈ M_map.range
    rw [hx_repr, map_sum]
    refine sum_mem fun i _ => ?_
    rw [AlgHom.map_smul_of_tower]
    exact Subalgebra.smul_mem M_map.range (hbi i) (b.repr x i)

/-! ### Section 4: Local completion `O_v` is `m_v`-adically complete with finite residue field -/

private lemma adicCompletionIntegers_isAdicComplete_and_finite_residue
    {F : Type} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    IsAdicComplete (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F))
      (v.adicCompletionIntegers F) ∧
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) := by
  let R := NumberField.RingOfIntegers F
  let Fv := v.adicCompletion F
  let Ov := v.adicCompletionIntegers F
  obtain ⟨π₀, hπ₀⟩ := v.intValuation_exists_uniformizer
  let π : Ov := algebraMap R Ov π₀
  have hπ_val : Valued.v (π : Fv) = WithZero.exp (-1 : ℤ) := by
    change Valued.v (algebraMap R (v.adicCompletion F) π₀) = WithZero.exp (-1 : ℤ)
    rw [IsScalarTower.algebraMap_apply R F (v.adicCompletion F),
      IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation',
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, hπ₀]
  have hπ_ne : (π : Fv) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hπ_val
    exact WithZero.zero_ne_coe hπ_val
  have hmem_max : ∀ x : Ov, x ∈ IsLocalRing.maximalIdeal Ov ↔ Valued.v (x : Fv) < 1 := by
    intro x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hx_le : Valued.v (x : Fv) ≤ 1 :=
      (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers R F v).mp x.2
    exact ⟨fun h => lt_of_le_of_ne hx_le h, fun h => ne_of_lt h⟩
  have hmax_eq : IsLocalRing.maximalIdeal Ov = Ideal.span {π} := by
    apply le_antisymm
    · intro x hx
      rw [hmem_max] at hx
      rw [Ideal.mem_span_singleton]
      have hx_le : Valued.v (x : Fv) ≤ WithZero.exp (-1 : ℤ) := by
        cases hxv : Valued.v (x : Fv) with
        | zero => exact zero_le
        | coe u =>
          let k_int : ℤ := Multiplicative.toAdd u
          have hu : u = Multiplicative.ofAdd k_int := (ofAdd_toAdd u).symm
          rw [hu] at hxv
          rw [hxv] at hx
          change WithZero.exp k_int < WithZero.exp (0 : ℤ) at hx
          rw [WithZero.exp_lt_exp] at hx
          change WithZero.exp k_int ≤ WithZero.exp (-1 : ℤ)
          rw [WithZero.exp_le_exp]
          omega
      have hy_le : Valued.v ((x : Fv) / (π : Fv)) ≤ 1 := by
        rw [map_div₀, hπ_val]
        exact (div_le_one₀ (WithZero.zero_lt_coe _)).mpr hx_le
      refine ⟨⟨(x : Fv) / (π : Fv),
        (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers R F v).mpr hy_le⟩, ?_⟩
      apply Subtype.ext
      exact (mul_div_cancel₀ (x : Fv) hπ_ne).symm
    · rw [Ideal.span_singleton_le_iff_mem, hmem_max, hπ_val]
      decide
  have hpow_mem : ∀ (n : ℕ) (x : Ov),
      x ∈ (IsLocalRing.maximalIdeal Ov) ^ n ↔ Valued.v (x : Fv) ≤ WithZero.exp (-(n : ℤ)) := by
    intro n x
    rw [hmax_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      have hy : Valued.v (y : Fv) ≤ 1 :=
        (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers R F v).mp y.2
      calc
        Valued.v ((π ^ n * y : Ov) : Fv) = Valued.v (π : Fv) ^ n * Valued.v (y : Fv) := by
          simp
        _ ≤ Valued.v (π : Fv) ^ n * 1 := mul_le_mul_of_nonneg_left hy zero_le
        _ = WithZero.exp (-(n : ℤ)) := by
          rw [mul_one, hπ_val, ← WithZero.exp_nsmul, smul_neg, nsmul_one]
    · intro hle
      have hπn_ne : ((π : Fv) ^ n) ≠ 0 := pow_ne_zero n hπ_ne
      have hπn_val : Valued.v ((π : Fv) ^ n) = WithZero.exp (-(n : ℤ)) := by
        rw [map_pow, hπ_val, ← WithZero.exp_nsmul, smul_neg, nsmul_one]
      have hy_le : Valued.v ((x : Fv) / (π : Fv) ^ n) ≤ 1 := by
        rw [map_div₀, hπn_val]
        exact (div_le_one₀ (WithZero.zero_lt_coe _)).mpr hle
      refine ⟨⟨(x : Fv) / (π : Fv) ^ n,
        (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers R F v).mpr hy_le⟩, ?_⟩
      apply Subtype.ext
      exact (mul_div_cancel₀ (x : Fv) hπn_ne).symm
  -- Part 1: `IsAdicComplete (maximalIdeal Ov) Ov`.
  have h_adic : IsAdicComplete (IsLocalRing.maximalIdeal Ov) Ov := by
    rw [isAdicComplete_iff]
    refine ⟨?_, ?_⟩
    · -- IsHausdorff
      refine ⟨fun x hx => ?_⟩
      have hle : ∀ n : ℕ, Valued.v (x : Fv) ≤ WithZero.exp (-(n : ℤ)) := by
        intro n
        have hxn : x ∈ (IsLocalRing.maximalIdeal Ov) ^ n • (⊤ : Submodule Ov Ov) := by
          simpa [SModEq.zero] using hx n
        rw [Ideal.smul_top_eq_map] at hxn
        exact (hpow_mem n x).mp (by simpa using hxn)
      cases hxv : Valued.v (x : Fv) with
      | zero =>
        exact Subtype.ext ((Valuation.zero_iff _).mp hxv)
      | coe u =>
        exfalso
        let k_int : ℤ := Multiplicative.toAdd u
        have hu : u = Multiplicative.ofAdd k_int := (ofAdd_toAdd u).symm
        rw [hu] at hxv
        let m : ℕ := Int.natAbs k_int + 1
        have hm := hle m
        rw [hxv] at hm
        change WithZero.exp k_int ≤ WithZero.exp (-(m : ℤ)) at hm
        rw [WithZero.exp_le_exp] at hm
        omega
    · -- IsPrecomplete
      refine ⟨fun f hf => ?_⟩
      have hf_val : ∀ {m n : ℕ}, m ≤ n →
          Valued.v ((f n : Fv) - (f m : Fv)) ≤ WithZero.exp (-(m : ℤ)) := by
        intro m n hmn
        have hsm := hf hmn
        rw [SModEq.sub_mem, Ideal.smul_top_eq_map] at hsm
        have hsub : f m - f n ∈ (IsLocalRing.maximalIdeal Ov) ^ m := by simpa using hsm
        have hsub' : f n - f m ∈ (IsLocalRing.maximalIdeal Ov) ^ m := by
          rw [← neg_sub]; exact ((IsLocalRing.maximalIdeal Ov) ^ m).neg_mem hsub
        have hsub_val := (hpow_mem m (f n - f m)).mp hsub'
        rw [AddSubgroupClass.coe_sub] at hsub_val
        exact hsub_val
      have hcauchy : CauchySeq (fun n => (f n : Fv)) := by
        rw [cauchySeq_iff]
        intro U hU
        rw [uniformity_eq_comap_nhds_zero] at hU
        obtain ⟨V, hV, hVU⟩ := hU
        obtain ⟨γ, _, hγ⟩ := (Valued.hasBasis_nhds_zero Fv ℤᵐ⁰).mem_iff.mp hV
        let g_emb : ℤᵐ⁰ := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
        have hg_ne : g_emb ≠ 0 := by
          intro h0
          exact γ.ne_zero
            (MonoidWithZeroHom.ValueGroup₀.embedding_inj.mp (h0.trans (map_zero _).symm))
        obtain ⟨k_int, hk_eq⟩ : ∃ k_int : ℤ, g_emb = WithZero.exp k_int :=
          ⟨Multiplicative.toAdd (WithZero.unzero hg_ne), by
            change g_emb = WithZero.coe
              (Multiplicative.ofAdd (Multiplicative.toAdd (WithZero.unzero hg_ne)))
            rw [ofAdd_toAdd, WithZero.coe_unzero]⟩
        let N : ℕ := Int.natAbs k_int + 1
        refine ⟨N, fun m hm n hn => hVU (hγ ?_)⟩
        change Valued.v.restrict ((f n : Fv) - (f m : Fv)) < γ.1
        rw [Valuation.restrict_lt_iff_lt_embedding]
        have hlt_exp : WithZero.exp (-(N : ℤ)) < g_emb := by
          rw [hk_eq, WithZero.exp_lt_exp]; omega
        have hdiff : Valued.v ((f n : Fv) - (f m : Fv)) ≤ WithZero.exp (-(N : ℤ)) := by
          have h1 : (f n : Fv) - (f m : Fv) =
              ((f n : Fv) - (f N : Fv)) - ((f m : Fv) - (f N : Fv)) := by ring
          rw [h1]
          exact le_trans (Valued.v.map_sub _ _) (max_le (hf_val hn) (hf_val hm))
        exact lt_of_le_of_lt hdiff hlt_exp
      obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
      have hL_ball : ∀ (m : ℕ), Valued.v (L - (f m : Fv)) ≤ WithZero.exp (-(m : ℤ)) := by
        intro m
        have hπm_val : Valued.v ((π : Fv) ^ m) = WithZero.exp (-(m : ℤ)) := by
          rw [map_pow, hπ_val, ← WithZero.exp_nsmul, smul_neg, nsmul_one]
        have hclosed : IsClosed {y : Fv | Valued.v (y - (f m : Fv)) ≤ WithZero.exp (-(m : ℤ))} := by
          have hcb : IsClosed {z : Fv | Valued.v z ≤ WithZero.exp (-(m : ℤ))} := by
            have hset : {z : Fv | Valued.v z ≤ WithZero.exp (-(m : ℤ))} =
                {z : Fv | Valued.v.restrict z ≤ Valued.v.restrict ((π : Fv) ^ m)} := by
              ext z
              simp only [Set.mem_ofPred_eq, Valuation.restrict_le_iff, hπm_val]
            rw [hset]
            exact Valued.isClosed_closedBall Fv (Valued.v.restrict ((π : Fv) ^ m))
          exact hcb.preimage (continuous_sub_right (f m : Fv))
        have hev : ∀ᶠ n in Filter.atTop,
            (f n : Fv) ∈ {y : Fv | Valued.v (y - (f m : Fv)) ≤ WithZero.exp (-(m : ℤ))} :=
          Filter.eventually_atTop.mpr ⟨m, fun n hn => hf_val hn⟩
        exact hclosed.mem_of_tendsto hL hev
      have hL_int : L ∈ Ov := by
        rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
        have h0 := hL_ball 0
        have hf0 : Valued.v (f 0 : Fv) ≤ 1 :=
          (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers R F v).mp (f 0).2
        have : L = (L - (f 0 : Fv)) + (f 0 : Fv) := by ring
        rw [this]
        exact le_trans (Valued.v.map_add _ _) (max_le (by simpa using h0) hf0)
      refine ⟨⟨L, hL_int⟩, fun n => ?_⟩
      rw [SModEq.sub_mem, Ideal.smul_top_eq_map]
      have hsub : f n - ⟨L, hL_int⟩ ∈ (IsLocalRing.maximalIdeal Ov) ^ n := by
        rw [← Ideal.neg_mem_iff, neg_sub, hpow_mem]
        rw [AddSubgroupClass.coe_sub]
        exact hL_ball n
      simpa using hsub
  -- Part 2: `Finite (IsLocalRing.ResidueField Ov)`.
  have h_fin : Finite (IsLocalRing.ResidueField Ov) := by
    let g : R →+* IsLocalRing.ResidueField Ov :=
      (IsLocalRing.residue Ov).comp (algebraMap R Ov)
    have hker : v.asIdeal ≤ RingHom.ker g := by
      intro r hr
      rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, hmem_max]
      change Valued.v (algebraMap R (v.adicCompletion F) r) < 1
      rw [IsScalarTower.algebraMap_apply R F (v.adicCompletion F),
        IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation',
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact (v.intValuation_lt_one_iff_mem r).mpr hr
    have hsurj : Function.Surjective g := by
      intro q
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective q
      have hmem0 : {z : Fv | Valued.v z < (1 : ℤᵐ⁰)} ∈ 𝓝 (0 : Fv) := by
        rw [(Valued.hasBasis_nhds_zero Fv ℤᵐ⁰).mem_iff]
        refine ⟨1, trivial, fun z hz => ?_⟩
        change Valued.v.restrict z < 1 at hz
        exact (Valuation.restrict_lt_one_iff (v := Valued.v (R := Fv))).mp hz
      obtain ⟨U0, hU0_sub, hU0_open, h0_in⟩ := mem_nhds_iff.mp hmem0
      have hopen : IsOpen ((fun z : Fv => z - (x : Fv)) ⁻¹' U0) :=
        hU0_open.preimage (continuous_sub_right (x : Fv))
      have hne : ((fun z : Fv => z - (x : Fv)) ⁻¹' U0).Nonempty := ⟨(x : Fv), by simpa using h0_in⟩
      obtain ⟨y, hy⟩ := (v.denseRange_algebraMap (K := F)).exists_mem_open hopen hne
      have hy_sub : Valued.v ((algebraMap F Fv y) - (x : Fv)) < 1 := hU0_sub hy
      have hx_le : Valued.v (x : Fv) ≤ 1 :=
        (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers R F v).mp x.2
      have hy_le : v.valuation F y ≤ 1 := by
        have h1 : Valued.v (algebraMap F Fv y) ≤ 1 := by
          have : algebraMap F Fv y = (algebraMap F Fv y - (x : Fv)) + (x : Fv) := by ring
          rw [this]
          exact le_trans (Valued.v.map_add _ _) (max_le hy_sub.le hx_le)
        rw [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
          Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation'] at h1
        exact h1
      have hy_loc : y ∈ v.valuationSubringAtPrime F := by
        rw [v.valuationSubringAtPrime_eq_valuationSubring]
        exact hy_le
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj v.asIdeal.primeCompl (⟨y, hy_loc⟩ :
        v.valuationSubringAtPrime F)
      have hab' : y * algebraMap R F b.1 = algebraMap R F a := by
        have h := congrArg Subtype.val hab
        rw [MulMemClass.coe_mul] at h
        exact h
      have hb_not_mem : b.1 ∉ v.asIdeal := b.2
      have hb_ne_zero : (Ideal.Quotient.mk v.asIdeal b.1) ≠ 0 := by
        rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      have : v.asIdeal.IsMaximal := v.isMaximal
      let _ : Field (R ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk v.asIdeal b.1)⁻¹
      have hc_quot : Ideal.Quotient.mk v.asIdeal b.1 * Ideal.Quotient.mk v.asIdeal c = 1 := by
        rw [hc, mul_inv_cancel₀ hb_ne_zero]
      have hbc : b.1 * c - 1 ∈ v.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hc_quot, sub_self]
      have hdiff_lt : v.valuation F (y - algebraMap R F (a * c)) < 1 := by
        have hb_ne : algebraMap R F b.1 ≠ 0 := by
          intro h0
          have : b.1 = 0 := (FaithfulSMul.algebraMap_injective R F) (by simpa using h0)
          exact hb_not_mem (this ▸ v.asIdeal.zero_mem)
        have heq : (y - algebraMap R F (a * c)) * algebraMap R F b.1 =
            algebraMap R F (a * (1 - b.1 * c)) := by
          rw [sub_mul, hab', map_mul, map_mul, map_sub, map_one, map_mul]
          ring
        have hb_val : v.valuation F (algebraMap R F b.1) = 1 := by
          rw [v.valuation_of_algebraMap]
          exact (v.intValuation_eq_one_iff).mpr hb_not_mem
        have hnum_lt : v.valuation F (algebraMap R F (a * (1 - b.1 * c))) < 1 := by
          rw [v.valuation_of_algebraMap, map_mul]
          have ha_le : v.intValuation a ≤ 1 := v.intValuation_le_one a
          have h1bc_lt : v.intValuation (1 - b.1 * c) < 1 := by
            rw [v.intValuation_lt_one_iff_mem, ← neg_sub]
            exact v.asIdeal.neg_mem hbc
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha_le zero_le) (by simpa using h1bc_lt)
        have hmul := congrArg (v.valuation F) heq
        rw [map_mul, hb_val, mul_one] at hmul
        rwa [hmul]
      refine ⟨a * c, ?_⟩
      change IsLocalRing.residue Ov (algebraMap R Ov (a * c)) = IsLocalRing.residue Ov x
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, hmem_max,
        AddSubgroupClass.coe_sub]
      have h2 : Valued.v (algebraMap F Fv (algebraMap R F (a * c)) - algebraMap F Fv y) < 1 := by
        rw [← neg_sub (algebraMap F Fv y), Valuation.map_neg, ← map_sub,
          IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
          Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation']
        exact hdiff_lt
      have h3 : (algebraMap R Ov (a * c) : Fv) - (x : Fv) =
          (algebraMap F Fv (algebraMap R F (a * c)) - algebraMap F Fv y) +
          (algebraMap F Fv y - (x : Fv)) := by
        change algebraMap R Fv (a * c) - (x : Fv) = _
        rw [IsScalarTower.algebraMap_apply R F Fv]
        ring
      rw [h3]
      exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt h2 hy_sub)
    let gbar : R ⧸ v.asIdeal →+* IsLocalRing.ResidueField Ov :=
      Ideal.Quotient.lift v.asIdeal g (fun r hr => hker hr)
    have hgbar_surj : Function.Surjective gbar := by
      intro q
      obtain ⟨r, rfl⟩ := hsurj q
      exact ⟨Ideal.Quotient.mk v.asIdeal r, rfl⟩
    have : Finite (R ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    exact Finite.of_surjective gbar hgbar_surj
  exact ⟨h_adic, h_fin⟩

/-! ### Section 5: Unramified cyclic extension via `AdjoinRoot R` and Hensel's lemma -/

private lemma adjoinRoot_isAdicComplete_and_domain
    {Ov : Type} [CommRing Ov] [IsDomain Ov] [IsDiscreteValuationRing Ov]
    [IsAdicComplete (IsLocalRing.maximalIdeal Ov) Ov]
    {R : Ov[X]} (hR_monic : R.Monic) (_hR_deg : 0 < R.natDegree)
    (hRbar_irr : Irreducible (R.map (IsLocalRing.residue Ov))) :
    let A := AdjoinRoot R
    let I := (IsLocalRing.maximalIdeal Ov).map (algebraMap Ov A)
    IsAdicComplete I A ∧ I.IsMaximal ∧ IsDomain A := by
  classical
  let A := AdjoinRoot R
  let I := (IsLocalRing.maximalIdeal Ov).map (algebraMap Ov A)
  let k := IsLocalRing.ResidueField Ov
  let pb := AdjoinRoot.powerBasis' hR_monic
  have hpb_dim : pb.dim = R.natDegree := rfl
  -- Equivalence `A ≃ₗ[Ov] (Fin pb.dim → Ov)` via `pb.basis`.
  let e : A ≃ₗ[Ov] (Fin pb.dim → Ov) := pb.basis.equivFun
  have hI_pow : ∀ (n : ℕ) (a : A),
      a ∈ I ^ n ↔ ∀ i : Fin pb.dim, e a i ∈ (IsLocalRing.maximalIdeal Ov) ^ n := by
    intro n a
    have hIn : I ^ n = ((IsLocalRing.maximalIdeal Ov) ^ n).map (algebraMap Ov A) :=
      (Ideal.map_pow (algebraMap Ov A) (IsLocalRing.maximalIdeal Ov) n).symm
    rw [hIn]
    constructor
    · intro ha
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨r, hr, rfl⟩ i
        have h1 : algebraMap Ov A r = r • (1 : A) := (Algebra.algebraMap_eq_smul_one r)
        rw [h1, map_smul, Pi.smul_apply, smul_eq_mul]
        exact Ideal.mul_mem_right _ _ hr
      · intro i; simp
      · intro x y _ _ hx hy i
        rw [map_add, Pi.add_apply]
        exact Ideal.add_mem _ (hx i) (hy i)
      · intro c x _ hx i
        have hc : c = ∑ j : Fin pb.dim, e c j • pb.basis j := (pb.basis.sum_repr c).symm
        have hx' : x = ∑ l : Fin pb.dim, e x l • pb.basis l := (pb.basis.sum_repr x).symm
        rw [show c • x = c * x from rfl, hc, hx', Finset.sum_mul]
        simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Ideal.sum_mem _ fun j _ => Ideal.sum_mem _ fun l _ => ?_
        exact Ideal.mul_mem_right _ _ (hx l)
    · intro ha
      have ha_eq : a = ∑ i : Fin pb.dim, e a i • pb.basis i := (pb.basis.sum_repr a).symm
      rw [ha_eq]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (ha i))
  -- `IsAdicComplete I A`
  have hA_adic : IsAdicComplete I A := by
    rw [isAdicComplete_iff]
    refine ⟨?_, ?_⟩
    · refine ⟨fun a ha => ?_⟩
      apply e.injective
      ext i
      have hi : ∀ n : ℕ,
          e a i ≡ 0 [SMOD (IsLocalRing.maximalIdeal Ov) ^ n • (⊤ : Submodule Ov Ov)] := by
        intro n
        have han : a ∈ I ^ n := by
          have := ha n
          rw [SModEq.zero, Ideal.smul_top_eq_map] at this
          simpa using this
        rw [SModEq.zero, Ideal.smul_top_eq_map]
        simpa using (hI_pow n a).mp han i
      rw [map_zero, Pi.zero_apply]
      exact IsHausdorff.haus' (I := IsLocalRing.maximalIdeal Ov) (e a i) hi
    · refine ⟨fun f hf => ?_⟩
      have hcoord : ∀ i : Fin pb.dim, ∀ {m n : ℕ}, m ≤ n →
          e (f m) i ≡ e (f n) i
            [SMOD (IsLocalRing.maximalIdeal Ov) ^ m • (⊤ : Submodule Ov Ov)] := by
        intro i m n hmn
        have hsm := hf hmn
        rw [SModEq.sub_mem, Ideal.smul_top_eq_map] at hsm ⊢
        have hsub : f m - f n ∈ I ^ m := by simpa using hsm
        have := (hI_pow m (f m - f n)).mp hsub i
        rw [map_sub, Pi.sub_apply] at this
        simpa using this
      have hlim : ∀ i : Fin pb.dim, ∃ L_i : Ov, ∀ n : ℕ,
          e (f n) i ≡ L_i [SMOD (IsLocalRing.maximalIdeal Ov) ^ n • (⊤ : Submodule Ov Ov)] :=
        fun i => IsPrecomplete.prec' (fun n => e (f n) i) (hcoord i)
      choose L hL using hlim
      refine ⟨e.symm L, fun n => ?_⟩
      rw [SModEq.sub_mem, Ideal.smul_top_eq_map]
      have hmem : f n - e.symm L ∈ I ^ n := by
        rw [hI_pow]
        intro i
        rw [map_sub, Pi.sub_apply, LinearEquiv.apply_symm_apply]
        have := hL i n
        rw [SModEq.sub_mem, Ideal.smul_top_eq_map] at this
        simpa using this
      simpa using hmem
  -- `A ⧸ I ≃+* AdjoinRoot (R.map (residue Ov))`, a field since `Rbar` is irreducible!
  let Rbar : k[X] := R.map (IsLocalRing.residue Ov)
  let qMap : A →+* AdjoinRoot Rbar :=
    AdjoinRoot.lift ((AdjoinRoot.of Rbar).comp (IsLocalRing.residue Ov)) (AdjoinRoot.root Rbar)
      (by
        rw [← Polynomial.eval₂_map]
        simp [Rbar])
  have hqMap_surj : Function.Surjective qMap := by
    intro y
    induction y using AdjoinRoot.induction_on with
    | ih p =>
      have hp_lift : ∃ P : Ov[X], P.map (IsLocalRing.residue Ov) = p :=
        Polynomial.map_surjective (IsLocalRing.residue Ov) IsLocalRing.residue_surjective p
      obtain ⟨P, rfl⟩ := hp_lift
      refine ⟨AdjoinRoot.mk R P, ?_⟩
      change AdjoinRoot.lift _ _ _ (AdjoinRoot.mk R P) = AdjoinRoot.mk Rbar (P.map _)
      rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map]
      simpa [Polynomial.aeval_def] using AdjoinRoot.aeval_eq (P.map (IsLocalRing.residue Ov))
  have hqMap_ker : RingHom.ker qMap = I := by
    apply le_antisymm
    · intro a ha
      rw [RingHom.mem_ker] at ha
      have h1 := (hI_pow 1 a).mpr
      simp only [pow_one] at h1
      apply h1
      -- Write `a = ∑ i : Fin pb.dim, (e a i) • (root R)^i`, apply `qMap`.
      have ha_eq : a = ∑ i : Fin pb.dim, e a i • pb.basis i := (pb.basis.sum_repr a).symm
      have h0 : qMap a = 0 := ha
      rw [ha_eq, map_sum] at h0
      have hRbar_monic : Rbar.Monic := hR_monic.map (IsLocalRing.residue Ov)
      let pb' := AdjoinRoot.powerBasis' hRbar_monic
      have hdim_eq : pb'.dim = pb.dim := by
        change Rbar.natDegree = R.natDegree
        exact hR_monic.natDegree_map (IsLocalRing.residue Ov)
      have hq_basis : ∀ i : Fin pb.dim,
          qMap (e a i • pb.basis i) =
            (IsLocalRing.residue Ov (e a i)) • pb'.basis (Fin.cast hdim_eq.symm i) := by
        intro i
        rw [Algebra.smul_def, map_mul, pb.basis_eq_pow, pb'.basis_eq_pow, Algebra.smul_def, map_pow]
        change AdjoinRoot.lift ((AdjoinRoot.of Rbar).comp (IsLocalRing.residue Ov))
            (AdjoinRoot.root Rbar) _ (AdjoinRoot.of R (e a i)) *
          (AdjoinRoot.lift ((AdjoinRoot.of Rbar).comp (IsLocalRing.residue Ov))
            (AdjoinRoot.root Rbar) _ (AdjoinRoot.root R)) ^ (i : ℕ) = _
        rw [AdjoinRoot.lift_of, AdjoinRoot.lift_root, RingHom.comp_apply]
        rfl
      simp_rw [hq_basis] at h0
      have hlin := Fintype.linearIndependent_iff.mp pb'.basis.linearIndependent
        (fun j : Fin pb'.dim => IsLocalRing.residue Ov (e a (Fin.cast hdim_eq j)))
      have hsum0 : ∑ j : Fin pb'.dim,
          IsLocalRing.residue Ov (e a (Fin.cast hdim_eq j)) • pb'.basis j = 0 := by
        rw [← h0]
        refine (Fintype.sum_equiv (finCongr hdim_eq) _ _ fun j => ?_)
        simp
      intro i
      have hi0 := hlin hsum0 (Fin.cast hdim_eq.symm i)
      have hcast : Fin.cast hdim_eq (Fin.cast hdim_eq.symm i) = i := Fin.ext rfl
      rw [hcast, IsLocalRing.residue_eq_zero_iff] at hi0
      exact hi0
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change AdjoinRoot.lift ((AdjoinRoot.of Rbar).comp (IsLocalRing.residue Ov))
          (AdjoinRoot.root Rbar) _ (AdjoinRoot.of R r) = 0
      rw [AdjoinRoot.lift_of, RingHom.comp_apply, (IsLocalRing.residue_eq_zero_iff r).mpr hr,
        map_zero]
  have : Fact (Irreducible Rbar) := ⟨hRbar_irr⟩
  have hI_max : I.IsMaximal := by
    rw [← hqMap_ker]
    have e_quot : A ⧸ RingHom.ker qMap ≃+* AdjoinRoot Rbar :=
      RingHom.quotientKerEquivOfSurjective hqMap_surj
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    refine ⟨⟨0, 1, fun h => ?_⟩, mul_comm, ?_⟩
    · have h01 : (0 : AdjoinRoot Rbar) = 1 := by simpa using congrArg e_quot h
      exact zero_ne_one h01
    intro x hx
    have hex : e_quot x ≠ 0 := fun h => hx (e_quot.injective (h.trans (map_zero e_quot).symm))
    refine ⟨e_quot.symm (e_quot x)⁻¹, ?_⟩
    apply e_quot.injective
    rw [map_mul, e_quot.apply_symm_apply, mul_inv_cancel₀ hex, map_one]
  -- `IsDomain A` via `π`-divisibility and `I` prime (maximal).
  have hA_domain : IsDomain A := by
    obtain ⟨π, hπ_irr⟩ := IsDiscreteValuationRing.exists_irreducible Ov
    have hmax_π : IsLocalRing.maximalIdeal Ov = Ideal.span {π} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ_irr
    have hπ_ne : π ≠ 0 := hπ_irr.ne_zero
    have hπ_nzd : ∀ a : A, algebraMap Ov A π * a = 0 → a = 0 := by
      intro a ha
      apply e.injective
      ext i
      have h1 : e (π • a) i = 0 := by
        rw [Algebra.smul_def, ha, map_zero, Pi.zero_apply]
      rw [map_smul, Pi.smul_apply, smul_eq_mul] at h1
      rw [map_zero, Pi.zero_apply]
      exact (mul_eq_zero.mp h1).resolve_left hπ_ne
    have hI_eq_π : I = Ideal.span {algebraMap Ov A π} := by
      dsimp only [I]
      rw [hmax_π, Ideal.map_span, Set.image_singleton]
    have h_nontriv : Nontrivial A := by
      refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
      have := hI_max.ne_top
      apply this
      rw [Ideal.eq_top_iff_one, ← h01]
      exact I.zero_mem
    have h_nozd : NoZeroDivisors A := by
      refine ⟨fun {x y} hxy => ?_⟩
      by_contra hne
      push Not at hne
      obtain ⟨hx0, hy0⟩ := hne
      have hex_max : ∀ z : A, z ≠ 0 →
          ∃ (n : ℕ) (u : A), u ∉ I ∧ z = (algebraMap Ov A π) ^ n * u := by
        intro z hz
        have hnotall : ¬ ∀ n : ℕ, z ∈ I ^ n := by
          intro hall
          apply hz
          refine IsHausdorff.haus' (I := I) z fun n => ?_
          rw [SModEq.zero, Ideal.smul_top_eq_map]
          simpa using hall n
        push Not at hnotall
        let m := Nat.find hnotall
        have hm_not : z ∉ I ^ m := Nat.find_spec hnotall
        have hm_pos : 0 < m := by
          by_contra h0
          have hm0 : m = 0 := by omega
          rw [hm0, pow_zero, Ideal.one_eq_top] at hm_not
          exact hm_not Submodule.mem_top
        have hprev : z ∈ I ^ (m - 1) := by
          have := Nat.find_min hnotall (Nat.sub_lt hm_pos Nat.one_pos)
          exact not_not.mp this
        rw [hI_eq_π, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hprev
        obtain ⟨u, hu_eq⟩ := hprev
        refine ⟨m - 1, u, fun hu => hm_not ?_, hu_eq⟩
        rw [hu_eq, hI_eq_π, Ideal.span_singleton_pow]
        have hpow : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
        rw [hI_eq_π, Ideal.mem_span_singleton] at hu
        obtain ⟨w, hw⟩ := hu
        rw [Ideal.mem_span_singleton]
        refine ⟨w, ?_⟩
        rw [hw, ← mul_assoc, ← pow_succ, hpow]
      obtain ⟨r, u, hu, rfl⟩ := hex_max x hx0
      obtain ⟨s, w, hw, rfl⟩ := hex_max y hy0
      have hmul0 : (algebraMap Ov A π) ^ (r + s) * (u * w) = 0 := by
        calc
          (algebraMap Ov A π) ^ (r + s) * (u * w) =
              ((algebraMap Ov A π) ^ r * u) * ((algebraMap Ov A π) ^ s * w) := by
            rw [pow_add]; ring
          _ = 0 := hxy
      have huw0 : u * w = 0 := by
        have hcancel : ∀ k : ℕ, (algebraMap Ov A π) ^ k * (u * w) = 0 → u * w = 0 := by
          intro k
          induction k with
          | zero => intro h; simpa using h
          | succ n ih =>
            intro h
            apply ih
            rw [pow_succ', mul_assoc] at h
            exact hπ_nzd _ h
        exact hcancel (r + s) hmul0
      have huw_mem : u * w ∈ I := huw0 ▸ I.zero_mem
      rcases hI_max.isPrime.mem_or_mem huw_mem with h | h
      · exact hu h
      · exact hw h
    exact NoZeroDivisors.to_isDomain A
  exact ⟨hA_adic, hI_max, hA_domain⟩

/-! ### Section 6: Constructing the cyclic unramified local extension `L_v / F_v` -/

private lemma finiteField_unramified_poly_lift
    {Ov : Type} [CommRing Ov] [IsLocalRing Ov]
    [Finite (IsLocalRing.ResidueField Ov)]
    (p : ℕ) [CharP (IsLocalRing.ResidueField Ov) p] [Fact p.Prime]
    (P_kv : (IsLocalRing.ResidueField Ov)[X])
    (hP_kv_monic : P_kv.Monic) (hP_kv_sep : P_kv.Separable)
    (m : ℕ) (hm : 0 < m) :
    ∃ (d₀ : ℕ) (_ : 0 < d₀) (_ : NeZero (d₀ * m))
      (αbar : FiniteField.Extension (IsLocalRing.ResidueField Ov) p (d₀ * m))
      (R_Ov : Ov[X]),
      IntermediateField.adjoin (IsLocalRing.ResidueField Ov) ({αbar} : Set _) = ⊤ ∧
      R_Ov.Monic ∧ R_Ov.natDegree = d₀ * m ∧
      R_Ov.map (IsLocalRing.residue Ov) = minpoly (IsLocalRing.ResidueField Ov) αbar ∧
      (P_kv.map (algebraMap (IsLocalRing.ResidueField Ov)
        (FiniteField.Extension (IsLocalRing.ResidueField Ov) p (d₀ * m)))).roots.card =
        P_kv.natDegree ∧
      ∀ z : FiniteField.Extension (IsLocalRing.ResidueField Ov) p (d₀ * m),
        Polynomial.aeval z P_kv = 0 →
        (FiniteField.Extension.frob (IsLocalRing.ResidueField Ov) p (d₀ * m) ^ d₀) z = z := by
  classical
  let kv := IsLocalRing.ResidueField Ov
  -- Splitting field `E` of `P_kv` over `kv` has degree `d₀ ≥ 1`.
  let E := P_kv.SplittingField
  let d₀ := Module.finrank kv E
  have hd₀_pos : 0 < d₀ := Module.finrank_pos
  have : NeZero d₀ := ⟨hd₀_pos.ne'⟩
  let N := d₀ * m
  have hN_pos : 0 < N := Nat.mul_pos hd₀_pos hm
  have : NeZero N := ⟨hN_pos.ne'⟩
  let l' := FiniteField.Extension kv p N
  -- Embed `E` into `l'` over `kv`.
  have hE_emb : Nonempty (E →ₐ[kv] l') := by
    let eE : E ≃ₐ[kv] FiniteField.Extension kv p d₀ :=
      FiniteField.algEquivExtension kv p d₀ E rfl
    have hsplit : Polynomial.Splits
        ((Polynomial.X ^ Nat.card kv ^ d₀ - Polynomial.X : kv[X]).map (algebraMap kv l')) := by
      have hdvd : (Polynomial.X ^ Nat.card kv ^ d₀ - Polynomial.X : kv[X]) ∣
          (Polynomial.X ^ Nat.card kv ^ N - Polynomial.X : kv[X]) :=
        dvd_pow_pow_sub_self_of_dvd (dvd_mul_right d₀ m)
      have hspN : Polynomial.Splits
          ((Polynomial.X ^ Nat.card kv ^ N - Polynomial.X : kv[X]).map (algebraMap kv l')) :=
        Polynomial.IsSplittingField.splits l' _
      have hneN :
          (Polynomial.X ^ Nat.card kv ^ N - Polynomial.X : kv[X]).map (algebraMap kv l') ≠ 0 := by
        have h1 :=
          FiniteField.X_pow_card_pow_sub_X_ne_zero kv hN_pos.ne' (Finite.one_lt_card (α := kv))
        exact Polynomial.map_ne_zero h1
      exact Polynomial.Splits.of_dvd hspN hneN (Polynomial.map_dvd (algebraMap kv l') hdvd)
    have hlift : Nonempty (FiniteField.Extension kv p d₀ →ₐ[kv] l') :=
      ⟨Polynomial.IsSplittingField.lift (FiniteField.Extension kv p d₀)
        (Polynomial.X ^ Nat.card kv ^ d₀ - Polynomial.X) hsplit⟩
    exact ⟨hlift.some.comp eE.toAlgHom⟩
  let embE : E →ₐ[kv] l' := hE_emb.some
  -- `P_kv` splits in `l'` and every root of `P_kv` in `l'` is fixed by `frob ^ d₀`.
  have hP_kv_splits_E : Polynomial.Splits (P_kv.map (algebraMap kv E)) := by
    convert Polynomial.SplittingField.splits P_kv using 1
    ext i
    simp only [Polynomial.coeff_map]
    obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective (P_kv.coeff i)
    rw [← hr]
    rfl
  have hP_kv_splits_l' : Polynomial.Splits (P_kv.map (algebraMap kv l')) := by
    have hcomp : embE.toRingHom.comp (algebraMap kv E) = algebraMap kv l' := by
      ext x; exact embE.commutes x
    have := hP_kv_splits_E.map embE.toRingHom
    rwa [Polynomial.map_map, hcomp] at this
  have hP_kv_roots_card : (P_kv.map (algebraMap kv l')).roots.toFinset.card = P_kv.natDegree := by
    have hnodup : (P_kv.map (algebraMap kv l')).roots.Nodup :=
      Polynomial.nodup_roots (hP_kv_sep.map (f := algebraMap kv l'))
    rw [Multiset.toFinset_card_of_nodup hnodup]
    have hcard := hP_kv_splits_l'.natDegree_eq_card_roots
    have hdeg0 : (P_kv.map (algebraMap kv l')).natDegree = P_kv.natDegree :=
      hP_kv_monic.natDegree_map _
    omega
  have hP_kv_roots_fixed : ∀ z : l', Polynomial.aeval z P_kv = 0 →
      (FiniteField.Extension.frob kv p N ^ d₀) z = z := by
    intro z hz
    have hspE : Polynomial.Splits (P_kv.map (algebraMap kv E)) := hP_kv_splits_E
    have hnodupE : (P_kv.map (algebraMap kv E)).roots.Nodup :=
      Polynomial.nodup_roots (hP_kv_sep.map (f := algebraMap kv E))
    have hcardE : (P_kv.map (algebraMap kv E)).roots.toFinset.card = P_kv.natDegree := by
      rw [Multiset.toFinset_card_of_nodup hnodupE]
      have hcard := hspE.natDegree_eq_card_roots
      have hdeg0 : (P_kv.map (algebraMap kv E)).natDegree = P_kv.natDegree :=
        hP_kv_monic.natDegree_map _
      omega
    have hsub : (P_kv.map (algebraMap kv E)).roots.toFinset.image embE ⊆
        (P_kv.map (algebraMap kv l')).roots.toFinset := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      rw [Multiset.mem_toFinset,
        Polynomial.mem_roots (Polynomial.map_monic_ne_zero hP_kv_monic)] at hu ⊢
      have h1 : Polynomial.aeval u P_kv = 0 := by
        simpa [Polynomial.aeval_def, Polynomial.eval_map] using hu
      have h2 : Polynomial.aeval (embE u) P_kv = 0 := by
        rw [Polynomial.aeval_algHom_apply, h1, map_zero]
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using h2
    have hcard_im : ((P_kv.map (algebraMap kv E)).roots.toFinset.image embE).card =
        (P_kv.map (algebraMap kv l')).roots.toFinset.card := by
      rw [Finset.card_image_of_injective _ (show Function.Injective embE from embE.injective),
        hcardE, hP_kv_roots_card]
    have heq_set := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_im.symm)
    have hz_mem : z ∈ (P_kv.map (algebraMap kv l')).roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_monic_ne_zero hP_kv_monic)]
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hz
    rw [← heq_set] at hz_mem
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz_mem
    rw [FiniteField.Extension.frob_iterate_apply]
    have hcard_E_val : Nat.card E = Nat.card kv ^ d₀ := by
      rw [← Module.natCard_eq_pow_finrank]
    have : Finite E := Module.finite_of_finite kv
    have _ : Fintype E := Fintype.ofFinite E
    have hu_pow : u ^ (Nat.card kv ^ d₀) = u := by
      rw [← hcard_E_val, ← Fintype.card_eq_nat_card]
      exact FiniteField.pow_card u
    rw [← map_pow, hu_pow]
  -- Pick a primitive element `αbar` of `l' / kv` and lift its minimal polynomial `Rbar` to `R_Ov`.
  obtain ⟨αbar, hαbar⟩ := Field.exists_primitive_element kv l'
  let Rbar : kv[X] := minpoly kv αbar
  have hRbar_monic : Rbar.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral αbar)
  have hRbar_irr : Irreducible Rbar := minpoly.irreducible (Algebra.IsIntegral.isIntegral αbar)
  have hRbar_sep : Rbar.Separable := PerfectField.separable_of_irreducible hRbar_irr
  have hRbar_deg : Rbar.natDegree = N := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := kv) αbar)
    rw [hαbar, IntermediateField.finrank_top'] at h1
    rw [← h1, FiniteField.finrank_extension]
  -- Lift `Rbar` to a monic polynomial `R_Ov : Ov[X]` of degree `N`.
  have hR_lift : ∃ R_Ov : Ov[X], R_Ov.Monic ∧ R_Ov.natDegree = N ∧
      R_Ov.map (IsLocalRing.residue Ov) = Rbar := by
    have hsurj := IsLocalRing.residue_surjective (R := Ov)
    choose lift_c hlift_c using hsurj
    let R_Ov : Ov[X] := Polynomial.X ^ N + ∑ i ∈ Finset.range N,
      Polynomial.C (lift_c (Rbar.coeff i)) * Polynomial.X ^ i
    have hsum_deg : (∑ i ∈ Finset.range N,
        Polynomial.C (lift_c (Rbar.coeff i)) * Polynomial.X ^ i).degree < (N : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg]
      · ring
      · have := Finset.mem_range.mp hi; omega
    have hmon : R_Ov.Monic := Polynomial.monic_X_pow_add hsum_deg
    have hdeg : R_Ov.natDegree = N := by
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by simpa using hsum_deg),
        Polynomial.natDegree_X_pow]
    have hmap : R_Ov.map (IsLocalRing.residue Ov) = Rbar := by
      ext i
      rw [Polynomial.coeff_map]
      by_cases hi : i < N
      · have hX : (Polynomial.X ^ N : Ov[X]).coeff i = 0 := by
          rw [Polynomial.coeff_X_pow, if_neg (ne_of_lt hi)]
        rw [Polynomial.coeff_add, hX, zero_add, Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single i]
        · simp [hlift_c]
        · intro j _ hji; simp [hji.symm]
        · intro hi'; exact absurd (Finset.mem_range.mpr hi) hi'
      · by_cases heq : i = N
        · subst heq
          have hsum0 : (∑ j ∈ Finset.range N,
              Polynomial.C (lift_c (Rbar.coeff j)) * Polynomial.X ^ j).coeff N = 0 :=
            Polynomial.coeff_eq_zero_of_degree_lt hsum_deg
          rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self, hsum0, add_zero, map_one]
          rw [← hRbar_deg]
          exact hRbar_monic.coeff_natDegree.symm
        · have hgt : N < i := lt_of_le_of_ne (not_lt.mp hi) (Ne.symm heq)
          have h1 : R_Ov.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt)
          have h2 : Rbar.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hRbar_deg ▸ hgt)
          rw [h1, h2, map_zero]
    exact ⟨R_Ov, hmon, hdeg, hmap⟩
  obtain ⟨R_Ov, hR_monic, hR_deg, hR_map⟩ := hR_lift
  have hP_kv_roots_card_ms : (P_kv.map (algebraMap kv l')).roots.card = P_kv.natDegree := by
    have hcard := hP_kv_splits_l'.natDegree_eq_card_roots
    have hdeg0 : (P_kv.map (algebraMap kv l')).natDegree = P_kv.natDegree :=
      hP_kv_monic.natDegree_map _
    omega
  exact ⟨d₀, hd₀_pos, ⟨hN_pos.ne'⟩, αbar, R_Ov, hαbar, hR_monic, hR_deg, hR_map,
    hP_kv_roots_card_ms, hP_kv_roots_fixed⟩

private lemma fractionRing_adjoinRoot_emb_and_rank
    {Ov Fv : Type} [CommRing Ov] [IsDomain Ov] [Field Fv] [Algebra Ov Fv] [IsFractionRing Ov Fv]
    {R_Ov : Ov[X]} (hR_monic : R_Ov.Monic) {N : ℕ} (hN_pos : 0 < N) (hR_deg : R_Ov.natDegree = N)
    [IsDomain (AdjoinRoot R_Ov)] :
    let A := AdjoinRoot R_Ov
    let FA := FractionRing A
    ∃ embFvFA : Fv →+* FA,
      Function.Injective (algebraMap Ov A) ∧
      Function.Injective (algebraMap Ov FA) ∧
      (∀ r : Ov, embFvFA (algebraMap Ov Fv r) = algebraMap Ov FA r) ∧
      @FiniteDimensional Fv FA _ _ embFvFA.toAlgebra.toModule ∧
      @Module.finrank Fv FA _ _ embFvFA.toAlgebra.toModule = N := by
  classical
  let A := AdjoinRoot R_Ov
  let FA := FractionRing A
  have hOv_inj_A : Function.Injective (algebraMap Ov A) := by
    let pb := AdjoinRoot.powerBasis' hR_monic
    have h0 : 0 < pb.dim := by change 0 < R_Ov.natDegree; omega
    rw [injective_iff_map_eq_zero]
    intro r hr
    have hsm : r • pb.basis ⟨0, h0⟩ = 0 := by
      rw [pb.basis_eq_pow, pow_zero, Algebra.smul_def, mul_one]
      exact hr
    have hlin := Fintype.linearIndependent_iff.mp pb.basis.linearIndependent
      (fun i : Fin pb.dim => if i = ⟨0, h0⟩ then r else 0)
    have hsum : ∑ i : Fin pb.dim, (if i = ⟨0, h0⟩ then r else 0) • pb.basis i = 0 := by
      rw [Finset.sum_eq_single ⟨0, h0⟩]
      · simpa using hsm
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    simpa using hlin hsum ⟨0, h0⟩
  have hOv_inj_FA : Function.Injective (algebraMap Ov FA) := by
    rw [IsScalarTower.algebraMap_eq Ov A FA]
    exact (IsFractionRing.injective A FA).comp hOv_inj_A
  have h_nzd_unit : ∀ s : nonZeroDivisors Ov, IsUnit (algebraMap Ov FA s) := by
    intro s
    refine IsUnit.mk0 _ ?_
    intro h0
    exact nonZeroDivisors.ne_zero s.2 (hOv_inj_FA (h0.trans (map_zero _).symm))
  let embFvFA : Fv →+* FA := IsLocalization.lift (M := nonZeroDivisors Ov) h_nzd_unit
  let _ : Algebra Fv FA := embFvFA.toAlgebra
  have _ : IsScalarTower Ov Fv FA :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change algebraMap Ov FA r = embFvFA (algebraMap Ov Fv r)
      exact (IsLocalization.lift_eq (M := nonZeroDivisors Ov) h_nzd_unit r).symm)
  -- Prove `Module.finrank Fv FA = N` and `FA = Fv(root R_Ov)`.
  let αA : FA := algebraMap A FA (AdjoinRoot.root R_Ov)
  have hR_Fv_root : Polynomial.aeval αA (R_Ov.map (algebraMap Ov Fv)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def]
    change algebraMap A FA (Polynomial.eval₂ (AdjoinRoot.of R_Ov) (AdjoinRoot.root R_Ov) R_Ov) = 0
    rw [AdjoinRoot.eval₂_root, map_zero]
  have hFA_span : ∀ x : FA, ∃ (c : Fin N → Fv),
      x = ∑ i : Fin N, c i • (αA ^ (i : ℕ)) := by
    intro x
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) x
    have hb_ne : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
    -- Every element of `A` is integral over `Ov`, hence `b.1` divides a nonzero element of `Ov`!
    have hb_int : IsIntegral Ov b.1 := by
      have : Module.Finite Ov A := (AdjoinRoot.powerBasis' hR_monic).finite
      exact Algebra.IsIntegral.isIntegral b.1
    obtain ⟨q_poly, hq_mon, hq_eval⟩ := hb_int
    -- Pick a nonzero minimal-degree polynomial over `Ov` satisfied by `b.1` (constant term ≠ 0).
    have hex_nz : ∃ (d_ov : Ov) (t : A), d_ov ≠ 0 ∧ b.1 * t = algebraMap Ov A d_ov := by
      have hP : ∃ n : ℕ, ∃ q : Ov[X], q ≠ 0 ∧ q.natDegree = n ∧ Polynomial.aeval b.1 q = 0 :=
        ⟨q_poly.natDegree, q_poly, hq_mon.ne_zero, rfl, hq_eval⟩
      obtain ⟨q, hq_ne, hq_deg, hq_ev⟩ := Nat.find_spec hP
      have hc0 : q.coeff 0 ≠ 0 := by
        intro hc0
        have hX_dvd : Polynomial.X ∣ q := Polynomial.X_dvd_iff.mpr hc0
        obtain ⟨q₁, rfl⟩ := hX_dvd
        have hq₁_ne : q₁ ≠ 0 := fun h => hq_ne (by simp [h])
        have hq₁_ev : Polynomial.aeval b.1 q₁ = 0 := by
          rw [map_mul, Polynomial.aeval_X] at hq_ev
          exact (mul_eq_zero.mp hq_ev).resolve_left hb_ne
        have hq₁_deg : q₁.natDegree < Nat.find hP := by
          rw [← hq_deg, Polynomial.natDegree_X_mul hq₁_ne]
          omega
        exact Nat.find_min hP hq₁_deg ⟨q₁, hq₁_ne, rfl, hq₁_ev⟩
      -- Write `q = C (q.coeff 0) + X * q₁`, giving `b.1 * (-aeval b.1 q₁) = q.coeff 0`.
      let q₁ : Ov[X] := q.divX
      have hq_split : q = Polynomial.X * q₁ + Polynomial.C (q.coeff 0) :=
        (Polynomial.X_mul_divX_add q).symm
      have hsum0 : b.1 * Polynomial.aeval b.1 q₁ + algebraMap Ov A (q.coeff 0) = 0 := by
        have := congrArg (Polynomial.aeval b.1) hq_split
        rw [hq_ev, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at this
        exact this.symm
      refine ⟨q.coeff 0, -Polynomial.aeval b.1 q₁, hc0, ?_⟩
      rw [mul_neg]
      exact (eq_neg_of_add_eq_zero_right hsum0).symm
    obtain ⟨d_ov, t, hd_ne, hbt⟩ := hex_nz
    have hx_eq : x * algebraMap Ov FA d_ov = algebraMap A FA (a * t) := by
      have h1 : x * algebraMap A FA b.1 = algebraMap A FA a := by
        simpa [mul_comm] using hab
      calc
        x * algebraMap Ov FA d_ov = x * algebraMap A FA (algebraMap Ov A d_ov) := by
          rw [← IsScalarTower.algebraMap_apply Ov A FA]
        _ = x * algebraMap A FA (b.1 * t) := by rw [hbt]
        _ = (x * algebraMap A FA b.1) * algebraMap A FA t := by rw [map_mul, mul_assoc]
        _ = algebraMap A FA (a * t) := by rw [h1, map_mul]
    let pb := AdjoinRoot.powerBasis' hR_monic
    have hpb_dim : pb.dim = N := hR_deg
    have hat_eq : a * t = ∑ i : Fin pb.dim, pb.basis.repr (a * t) i • pb.basis i :=
      (pb.basis.sum_repr (a * t)).symm
    let d_Fv : Fv := algebraMap Ov Fv d_ov
    have hd_Fv_ne : d_Fv ≠ 0 := by
      intro h0
      exact hd_ne (IsFractionRing.injective Ov Fv (h0.trans (map_zero _).symm))
    refine ⟨fun i => d_Fv⁻¹ *
      algebraMap Ov Fv (pb.basis.repr (a * t) (Fin.cast hpb_dim.symm i)), ?_⟩
    have hx_eq' : x = (algebraMap Fv FA d_Fv)⁻¹ * algebraMap A FA (a * t) := by
      have hne : algebraMap Fv FA d_Fv ≠ 0 := by
        rw [← map_zero (algebraMap Fv FA)]
        exact (algebraMap Fv FA).injective.ne hd_Fv_ne
      rw [IsScalarTower.algebraMap_apply Ov Fv FA] at hx_eq
      exact (eq_inv_mul_iff_mul_eq₀ hne).mpr (by rw [mul_comm]; exact hx_eq)
    have h_ov_eq : ∀ r : Ov, algebraMap A FA (algebraMap Ov A r) = embFvFA (algebraMap Ov Fv r) :=
      fun r => (IsScalarTower.algebraMap_apply Ov A FA r).symm.trans
        (IsLocalization.lift_eq (M := nonZeroDivisors Ov) h_nzd_unit r).symm
    rw [hx_eq']
    conv_lhs => rw [hat_eq]
    rw [map_sum (algebraMap A FA), Finset.mul_sum]
    refine Fintype.sum_equiv (finCongr hpb_dim) _ _ fun i => ?_
    have h1 : algebraMap A FA (pb.basis.repr (a * t) i • pb.basis i) =
        embFvFA (algebraMap Ov Fv (pb.basis.repr (a * t) i)) * αA ^ (i : ℕ) := by
      rw [Algebra.smul_def, (algebraMap A FA).map_mul, h_ov_eq, pb.basis_eq_pow,
        (algebraMap A FA).map_pow]
      rfl
    have h2 : (embFvFA d_Fv)⁻¹ *
        (embFvFA (algebraMap Ov Fv (pb.basis.repr (a * t) i)) * αA ^ (i : ℕ)) =
        embFvFA (d_Fv⁻¹ * algebraMap Ov Fv (pb.basis.repr (a * t) i)) * αA ^ (i : ℕ) := by
      rw [embFvFA.map_mul, map_inv₀ embFvFA, mul_assoc]
    have hcast : Fin.cast hpb_dim.symm (finCongr hpb_dim i) = i := Fin.ext rfl
    change (embFvFA d_Fv)⁻¹ * algebraMap A FA (pb.basis.repr (a * t) i • pb.basis i) =
      embFvFA (d_Fv⁻¹ * algebraMap Ov Fv
        (pb.basis.repr (a * t) (Fin.cast hpb_dim.symm (finCongr hpb_dim i)))) *
        αA ^ ((finCongr hpb_dim i) : ℕ)
    rw [h1, h2, hcast]
    rfl
  have hFA_linind : LinearIndependent Fv (fun i : Fin N => αA ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- Clear denominators of `c i ∈ Fv` to get `c_ov : Fin N → Ov` with `∑ c_ov i • root^i = 0`.
    have hclear : ∃ (denom : Ov), denom ≠ 0 ∧ ∀ i : Fin N,
        ∃ r : Ov, algebraMap Ov Fv r = algebraMap Ov Fv denom * c i := by
      have h1 : ∀ i : Fin N, ∃ (s : nonZeroDivisors Ov) (r : Ov),
          c i * algebraMap Ov Fv s.1 = algebraMap Ov Fv r := by
        intro i
        obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors Ov) (c i)
        exact ⟨s, r, hrs⟩
      choose s r hrs using h1
      let denom : Ov := ∏ j : Fin N, (s j).1
      have hdenom_ne : denom ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => nonZeroDivisors.ne_zero (s j).2
      refine ⟨denom, hdenom_ne, fun i => ?_⟩
      refine ⟨r i * ∏ j ∈ Finset.univ.erase i, (s j).1, ?_⟩
      have hprod_ov : (s i).1 * ∏ j ∈ Finset.univ.erase i, (s j).1 = denom :=
        Finset.mul_prod_erase Finset.univ (fun j => (s j).1) (Finset.mem_univ i)
      calc
        algebraMap Ov Fv (r i * ∏ j ∈ Finset.univ.erase i, (s j).1)
            = algebraMap Ov Fv (r i) * algebraMap Ov Fv (∏ j ∈ Finset.univ.erase i, (s j).1) :=
          (algebraMap Ov Fv).map_mul _ _
        _ = (c i * algebraMap Ov Fv (s i).1) *
            algebraMap Ov Fv (∏ j ∈ Finset.univ.erase i, (s j).1) :=
          congrArg (· * _) (hrs i).symm
        _ = (algebraMap Ov Fv (s i).1 *
            algebraMap Ov Fv (∏ j ∈ Finset.univ.erase i, (s j).1)) * c i := by ring
        _ = algebraMap Ov Fv ((s i).1 * ∏ j ∈ Finset.univ.erase i, (s j).1) * c i :=
          congrArg (· * c i) ((algebraMap Ov Fv).map_mul _ _).symm
        _ = algebraMap Ov Fv denom * c i :=
          congrArg (fun z : Ov => algebraMap Ov Fv z * c i) hprod_ov
    obtain ⟨denom, hdenom_ne, hcr⟩ := hclear
    choose c_ov hc_ov using hcr
    let pb := AdjoinRoot.powerBasis' hR_monic
    have hpb_dim : pb.dim = N := hR_deg
    have h_ov_eq : ∀ r : Ov, algebraMap A FA (algebraMap Ov A r) = embFvFA (algebraMap Ov Fv r) :=
      fun r => (IsScalarTower.algebraMap_apply Ov A FA r).symm.trans
        (IsLocalization.lift_eq (M := nonZeroDivisors Ov) h_nzd_unit r).symm
    have hsumA : ∑ i : Fin pb.dim, c_ov (Fin.cast hpb_dim i) • pb.basis i = 0 := by
      apply IsFractionRing.injective A FA
      rw [(algebraMap A FA).map_zero, map_sum (algebraMap A FA)]
      have hscaled : embFvFA (algebraMap Ov Fv denom) * ∑ i : Fin N, c i • αA ^ (i : ℕ) = 0 := by
        rw [hc, mul_zero]
      rw [Finset.mul_sum] at hscaled
      rw [← hscaled]
      refine Fintype.sum_equiv (finCongr hpb_dim) _ _ fun i => ?_
      have hci : algebraMap Ov Fv (c_ov (Fin.cast hpb_dim i)) =
          algebraMap Ov Fv denom * c (Fin.cast hpb_dim i) := hc_ov (Fin.cast hpb_dim i)
      rw [Algebra.smul_def, (algebraMap A FA).map_mul, h_ov_eq, hci, embFvFA.map_mul,
        pb.basis_eq_pow, (algebraMap A FA).map_pow, mul_assoc]
      rfl
    have hzero_ov := Fintype.linearIndependent_iff.mp pb.basis.linearIndependent
      (fun i => c_ov (Fin.cast hpb_dim i)) hsumA
    intro i
    have h0 := hzero_ov (Fin.cast hpb_dim.symm i)
    have hcast : Fin.cast hpb_dim (Fin.cast hpb_dim.symm i) = i := Fin.ext rfl
    rw [hcast] at h0
    have h1 := hc_ov i
    rw [h0, map_zero] at h1
    have hd_ne : algebraMap Ov Fv denom ≠ 0 := by
      intro h
      exact hdenom_ne (IsFractionRing.injective Ov Fv (h.trans (map_zero _).symm))
    exact (mul_eq_zero.mp h1.symm).resolve_left hd_ne
  have hFA_fin : FiniteDimensional Fv FA := by
    let bFA : Module.Basis (Fin N) Fv FA := Module.Basis.mk hFA_linind (by
      intro x _
      obtain ⟨c, rfl⟩ := hFA_span x
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    exact Module.Finite.of_basis bFA
  have hFA_rank : Module.finrank Fv FA = N := by
    let bFA : Module.Basis (Fin N) Fv FA := Module.Basis.mk hFA_linind (by
      intro x _
      obtain ⟨c, rfl⟩ := hFA_span x
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    rw [Module.finrank_eq_card_basis bFA, Fintype.card_fin]
  exact ⟨embFvFA, hOv_inj_A, hOv_inj_FA,
    fun r => IsLocalization.lift_eq (M := nonZeroDivisors Ov) h_nzd_unit r, hFA_fin, hFA_rank⟩

private lemma lift_frobenius_cyclic_galois
    {Ov Fv Fvbar : Type} [CommRing Ov] [IsDomain Ov] [IsDiscreteValuationRing Ov]
    [IsAdicComplete (IsLocalRing.maximalIdeal Ov) Ov]
    [Finite (IsLocalRing.ResidueField Ov)]
    (p : ℕ) [CharP (IsLocalRing.ResidueField Ov) p] [Fact p.Prime]
    [Field Fv] [Algebra Ov Fv] [IsFractionRing Ov Fv]
    [Field Fvbar] [Algebra Fv Fvbar]
    {N : ℕ} [NeZero N]
    (αbar : FiniteField.Extension (IsLocalRing.ResidueField Ov) p N)
    (hαbar : IntermediateField.adjoin (IsLocalRing.ResidueField Ov) ({αbar} : Set _) = ⊤)
    {R_Ov : Ov[X]} (hR_monic : R_Ov.Monic)
    (hR_map : R_Ov.map (IsLocalRing.residue Ov) = minpoly (IsLocalRing.ResidueField Ov) αbar)
    [IsDomain (AdjoinRoot R_Ov)] [IsLocalRing (AdjoinRoot R_Ov)]
    [IsAdicComplete ((IsLocalRing.maximalIdeal Ov).map (algebraMap Ov (AdjoinRoot R_Ov)))
      (AdjoinRoot R_Ov)]
    (hI_eq_max : (IsLocalRing.maximalIdeal Ov).map (algebraMap Ov (AdjoinRoot R_Ov)) =
      IsLocalRing.maximalIdeal (AdjoinRoot R_Ov))
    (hOv_inj_A : Function.Injective (algebraMap Ov (AdjoinRoot R_Ov)))
    (hOv_inj_FA : Function.Injective (algebraMap Ov (FractionRing (AdjoinRoot R_Ov))))
    [Algebra Fv (FractionRing (AdjoinRoot R_Ov))]
    [IsScalarTower Ov Fv (FractionRing (AdjoinRoot R_Ov))]
    [FiniteDimensional Fv (FractionRing (AdjoinRoot R_Ov))]
    (jFA : FractionRing (AdjoinRoot R_Ov) →ₐ[Fv] Fvbar)
    (hLv_rank : Module.finrank Fv jFA.fieldRange = N)
    (qA : AdjoinRoot R_Ov →+* FiniteField.Extension (IsLocalRing.ResidueField Ov) p N)
    (hqA_eq : qA = AdjoinRoot.lift
      ((algebraMap (IsLocalRing.ResidueField Ov)
        (FiniteField.Extension (IsLocalRing.ResidueField Ov) p N)).comp (IsLocalRing.residue Ov))
      αbar (by
        rw [← Polynomial.eval₂_map, hR_map, ← Polynomial.aeval_def]
        exact minpoly.aeval _ αbar))
    (hHens : ∀ (f : (AdjoinRoot R_Ov)[X]), f.Monic →
      ∀ (a₀ : FiniteField.Extension (IsLocalRing.ResidueField Ov) p N),
      f.eval₂ qA a₀ = 0 → f.derivative.eval₂ qA a₀ ≠ 0 →
      ∃ a : AdjoinRoot R_Ov, f.IsRoot a ∧ qA a = a₀) :
    let A := AdjoinRoot R_Ov
    let Lv := jFA.fieldRange
    let jA : A →+* Fvbar := jFA.toRingHom.comp (algebraMap A (FractionRing A))
    ∃ (σ_A : A →ₐ[Ov] A) (σ : Lv ≃ₐ[Fv] Lv),
      (∀ (t : ℕ) (a : A), qA ((σ_A.toRingHom ^ t) a) =
        (FiniteField.Extension.frob (IsLocalRing.ResidueField Ov) p N ^ t) (qA a)) ∧
      (∀ (t : ℕ) (a : A),
        ((σ ^ t) ⟨jA a, ⟨algebraMap A (FractionRing A) a, rfl⟩⟩ : Fvbar) =
          jA ((σ_A.toRingHom ^ t) a)) ∧
      Normal Fv Lv ∧
      (∀ τ : Lv ≃ₐ[Fv] Lv, ∃ i : ℕ, σ ^ i = τ) ∧
      orderOf σ = N := by
  classical
  subst hqA_eq
  let kv := IsLocalRing.ResidueField Ov
  let l' := FiniteField.Extension kv p N
  let Rbar : kv[X] := minpoly kv αbar
  have hRbar_irr : Irreducible Rbar := minpoly.irreducible (Algebra.IsIntegral.isIntegral αbar)
  have hRbar_sep : Rbar.Separable := PerfectField.separable_of_irreducible hRbar_irr
  let A := AdjoinRoot R_Ov
  let I := (IsLocalRing.maximalIdeal Ov).map (algebraMap Ov A)
  let FA := FractionRing A
  let Lv : IntermediateField Fv Fvbar := jFA.fieldRange
  have hLv_fin : FiniteDimensional Fv Lv :=
    Module.Finite.equiv (AlgEquiv.ofInjectiveField jFA).toLinearEquiv
  let jA : A →+* Fvbar := jFA.toRingHom.comp (algebraMap A FA)
  have hjA_inj : Function.Injective jA :=
    jFA.injective.comp (IsFractionRing.injective A FA)
  have hjA_mem : ∀ a : A, jA a ∈ Lv := fun a => ⟨algebraMap A FA a, rfl⟩
  let qA : A →+* l' := AdjoinRoot.lift ((algebraMap kv l').comp (IsLocalRing.residue Ov)) αbar (by
    rw [← Polynomial.eval₂_map, hR_map, ← Polynomial.aeval_def]
    exact minpoly.aeval kv αbar)
  have hqA_comp : qA.comp (algebraMap Ov A) = (algebraMap kv l').comp (IsLocalRing.residue Ov) := by
    ext r
    dsimp only [qA, RingHom.comp_apply]
    exact AdjoinRoot.lift_of _
  let βbar : l' := FiniteField.Extension.frob kv p N αbar
  have hβbar_Rbar : Polynomial.aeval βbar Rbar = 0 := by
    have h0 : Polynomial.aeval αbar Rbar = 0 := minpoly.aeval kv αbar
    change Polynomial.aeval ((FiniteField.Extension.frob kv p N).toAlgHom αbar) Rbar = 0
    rw [Polynomial.aeval_algHom_apply, h0, map_zero]
  have hβbar_root : (R_Ov.map (algebraMap Ov A)).eval₂ qA βbar = 0 := by
    rw [Polynomial.eval₂_map, hqA_comp, ← Polynomial.eval₂_map, hR_map, ← Polynomial.aeval_def]
    exact hβbar_Rbar
  have hβbar_deriv : (R_Ov.map (algebraMap Ov A)).derivative.eval₂ qA βbar ≠ 0 := by
    rw [Polynomial.derivative_map, Polynomial.eval₂_map, hqA_comp, ← Polynomial.eval₂_map,
      ← Polynomial.derivative_map, hR_map, ← Polynomial.aeval_def]
    obtain ⟨u, w, huw⟩ := hRbar_sep
    intro h0
    have h1 := congrArg (Polynomial.aeval βbar) huw
    rw [map_add, map_mul, map_mul, map_one, h0, mul_zero, add_zero, hβbar_Rbar, mul_zero] at h1
    exact zero_ne_one h1
  obtain ⟨β, hβ_root, hβ_q⟩ := hHens (R_Ov.map (algebraMap Ov A)) (hR_monic.map _) βbar
    hβbar_root hβbar_deriv
  have hβ_eval₂ : R_Ov.eval₂ (AdjoinRoot.of R_Ov) β = 0 := by
    have h1 : (R_Ov.map (algebraMap Ov A)).eval β = 0 := hβ_root
    rw [Polynomial.eval_map] at h1
    exact h1
  let σ_A : A →ₐ[Ov] A :=
    { AdjoinRoot.lift (AdjoinRoot.of R_Ov) β hβ_eval₂ with
      commutes' := fun _ => AdjoinRoot.lift_of hβ_eval₂ }
  have hσA_q : ∀ a : A, qA (σ_A a) = FiniteField.Extension.frob kv p N (qA a) := by
    intro a
    induction a using AdjoinRoot.induction_on with
    | ih P =>
      have h1 : σ_A (AdjoinRoot.mk R_Ov P) = P.eval₂ (AdjoinRoot.of R_Ov) β :=
        AdjoinRoot.lift_mk hβ_eval₂ P
      have hq_mk : qA (AdjoinRoot.mk R_Ov P) =
          P.eval₂ ((algebraMap kv l').comp (IsLocalRing.residue Ov)) αbar :=
        AdjoinRoot.lift_mk _ P
      change qA (σ_A (AdjoinRoot.mk R_Ov P)) =
        (FiniteField.Extension.frob kv p N).toRingHom (qA (AdjoinRoot.mk R_Ov P))
      rw [h1, hq_mk, Polynomial.hom_eval₂, Polynomial.hom_eval₂, hβ_q]
      congr 1
      ext r
      simp only [RingHom.comp_apply]
      have hr : qA (AdjoinRoot.of R_Ov r) = algebraMap kv l' (IsLocalRing.residue Ov r) :=
        DFunLike.congr_fun hqA_comp r
      rw [hr]
      exact ((FiniteField.Extension.frob kv p N).commutes (IsLocalRing.residue Ov r)).symm
  have hσA_pow_q : ∀ (t : ℕ) (a : A),
      qA ((σ_A.toRingHom ^ t) a) = (FiniteField.Extension.frob kv p N ^ t) (qA a) := by
    intro t
    induction t with
    | zero => intro a; rfl
    | succ t ih =>
      intro a
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply]
      change qA (σ_A ((σ_A.toRingHom ^ t) a)) = _
      rw [hσA_q, ih]
  -- `σ_A` is injective on `A` by `I`-adic factorization:
  -- Even simpler: `σ_A` induces an `Fv`-algebra endomorphism `σ_FA : FA →ₐ[Fv] FA`!
  have hσA_inj : Function.Injective σ_A := by
    -- Write `a = π^r * u` (`u ∉ I`), deduce `σ_A u = 0`, contradicting `frob (qA u) ≠ 0`.
    obtain ⟨π, hπ_irr⟩ := IsDiscreteValuationRing.exists_irreducible Ov
    have hmax_π : IsLocalRing.maximalIdeal Ov = Ideal.span {π} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ_irr
    have hI_eq_π : I = Ideal.span {algebraMap Ov A π} := by
      dsimp only [I]; rw [hmax_π, Ideal.map_span, Set.image_singleton]
    have hker_qA : RingHom.ker qA = I := by
      apply le_antisymm
      · intro a ha
        by_contra hnot
        have hunit : IsUnit a := by
          by_contra hnu
          have hm : a ∈ IsLocalRing.maximalIdeal A :=
            (IsLocalRing.mem_maximalIdeal a).mpr (mem_nonunits_iff.mpr hnu)
          rw [← hI_eq_max] at hm
          exact hnot hm
        have : IsUnit (qA a) := hunit.map qA
        rw [RingHom.mem_ker.mp ha] at this
        exact not_isUnit_zero this
      · rw [Ideal.map_le_iff_le_comap]
        intro r hr
        rw [Ideal.mem_comap, RingHom.mem_ker]
        change AdjoinRoot.lift ((algebraMap kv l').comp (IsLocalRing.residue Ov)) αbar _
          (AdjoinRoot.of R_Ov r) = 0
        rw [AdjoinRoot.lift_of, RingHom.comp_apply, (IsLocalRing.residue_eq_zero_iff r).mpr hr,
          map_zero]
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    have hnotall : ¬ ∀ n : ℕ, a ∈ I ^ n := by
      intro hall
      apply ha0
      refine IsHausdorff.haus' (I := I) a fun n => ?_
      rw [SModEq.zero, Ideal.smul_top_eq_map]
      simpa using hall n
    push Not at hnotall
    let r := Nat.find hnotall
    have hr_not : a ∉ I ^ r := Nat.find_spec hnotall
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, pow_zero, Ideal.one_eq_top] at hr_not
      exact hr_not Submodule.mem_top
    have hprev : a ∈ I ^ (r - 1) :=
      not_not.mp (Nat.find_min hnotall (Nat.sub_lt hr_pos Nat.one_pos))
    rw [hI_eq_π, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hprev
    obtain ⟨u, hu_eq⟩ := hprev
    have hu_not_I : u ∉ I := by
      intro hu
      apply hr_not
      rw [hu_eq, hI_eq_π, Ideal.span_singleton_pow]
      have hpow : r - 1 + 1 = r := Nat.sub_add_cancel hr_pos
      rw [hI_eq_π, Ideal.mem_span_singleton] at hu
      obtain ⟨w, hw⟩ := hu
      rw [Ideal.mem_span_singleton]
      refine ⟨w, ?_⟩
      rw [hw, ← mul_assoc, ← pow_succ, hpow]
    rw [hu_eq, map_mul, map_pow, σ_A.commutes] at ha
    have hπ_ne_A : (algebraMap Ov A π) ^ (r - 1) ≠ 0 := by
      refine pow_ne_zero _ ?_
      intro h0
      exact hπ_irr.ne_zero (hOv_inj_A (h0.trans (map_zero _).symm))
    have hσu0 : σ_A u = 0 := (mul_eq_zero.mp ha).resolve_left hπ_ne_A
    have hq0 : FiniteField.Extension.frob kv p N (qA u) = 0 := by
      rw [← hσA_q, hσu0, map_zero]
    have hqu0 : qA u = 0 :=
      (FiniteField.Extension.frob kv p N).injective (hq0.trans (map_zero _).symm)
    exact hu_not_I (hker_qA ▸ RingHom.mem_ker.mpr hqu0)
  -- Lift `σ_A` to `σ_FA : FA ≃ₐ[Fv] FA`, then transport to `σ : Lv ≃ₐ[Fv] Lv`.
  let σ_FA_ring : FA →+* FA := IsFractionRing.map (K := FA) (L := FA) hσA_inj
  let σ_FA_hom : FA →ₐ[Fv] FA :=
    { σ_FA_ring with
      commutes' := fun x => by
        obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors Ov) x
        have h1 : σ_FA_ring (algebraMap Ov FA r) = algebraMap Ov FA r := by
          rw [IsScalarTower.algebraMap_apply Ov A FA]
          dsimp only [σ_FA_ring, IsFractionRing.map]
          rw [IsLocalization.map_eq]
          change algebraMap A FA (σ_A (algebraMap Ov A r)) = _
          rw [σ_A.commutes]
        have h2 : σ_FA_ring (algebraMap Ov FA s.1) = algebraMap Ov FA s.1 := by
          rw [IsScalarTower.algebraMap_apply Ov A FA]
          dsimp only [σ_FA_ring, IsFractionRing.map]
          rw [IsLocalization.map_eq]
          change algebraMap A FA (σ_A (algebraMap Ov A s.1)) = _
          rw [σ_A.commutes]
        have hmul := congrArg (algebraMap Fv FA) hrs
        rw [map_mul, ← IsScalarTower.algebraMap_apply Ov Fv FA,
          ← IsScalarTower.algebraMap_apply Ov Fv FA] at hmul
        have h3 := congrArg σ_FA_ring hmul
        rw [map_mul, h1, h2, ← hmul] at h3
        have hs_ne : algebraMap Ov FA s.1 ≠ 0 := by
          rw [← map_zero (algebraMap Ov FA)]
          exact hOv_inj_FA.ne (nonZeroDivisors.ne_zero s.2)
        exact mul_right_cancel₀ hs_ne h3 }
  let σ_FA : FA ≃ₐ[Fv] FA :=
    AlgEquiv.ofBijective σ_FA_hom
      ⟨σ_FA_hom.injective,
        LinearMap.surjective_of_injective (f := σ_FA_hom.toLinearMap) σ_FA_hom.injective⟩
  let jFA_to_Lv : FA →ₐ[Fv] Lv :=
    { toFun := fun x => ⟨jFA x, ⟨x, rfl⟩⟩
      map_one' := Subtype.ext jFA.map_one
      map_mul' := fun x y => Subtype.ext (jFA.map_mul x y)
      map_zero' := Subtype.ext jFA.map_zero
      map_add' := fun x y => Subtype.ext (jFA.map_add x y)
      commutes' := fun r => Subtype.ext (jFA.commutes r) }
  let eLv : FA ≃ₐ[Fv] Lv :=
    AlgEquiv.ofBijective jFA_to_Lv
      ⟨fun _ _ h => jFA.injective (congrArg Subtype.val h),
       fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  let σ : Lv ≃ₐ[Fv] Lv := (eLv.symm.trans σ_FA).trans eLv
  have hσ_jA : ∀ a : A, (σ ⟨jA a, hjA_mem a⟩ : Fvbar) = jA (σ_A a) := by
    intro a
    have hsymm : eLv.symm ⟨jA a, hjA_mem a⟩ = algebraMap A FA a := by
      apply eLv.injective
      rw [eLv.apply_symm_apply]
      rfl
    change (eLv (σ_FA (eLv.symm ⟨jA a, hjA_mem a⟩)) : Fvbar) = jA (σ_A a)
    rw [hsymm]
    change jFA (σ_FA_ring (algebraMap A FA a)) = jFA (algebraMap A FA (σ_A a))
    dsimp only [σ_FA_ring, IsFractionRing.map]
    rw [IsLocalization.map_eq]
    rfl
  have hσ_pow_jA : ∀ (t : ℕ) (a : A),
      ((σ ^ t) ⟨jA a, hjA_mem a⟩ : Fvbar) = jA ((σ_A.toRingHom ^ t) a) := by
    intro t
    induction t with
    | zero => intro a; rfl
    | succ t ih =>
      intro a
      rw [pow_succ', AlgEquiv.mul_apply, pow_succ']
      have hprev : (σ ^ t) ⟨jA a, hjA_mem a⟩ = ⟨jA ((σ_A.toRingHom ^ t) a), hjA_mem _⟩ :=
        Subtype.ext (ih a)
      rw [hprev]
      exact hσ_jA _
  -- Prove `orderOf σ = N`, hence `Normal Fv Lv` and `Gal(Lv / Fv)` is cyclic generated by `σ`!
  have hcard_le : Fintype.card (Lv ≃ₐ[Fv] Lv) ≤ N := by
    rw [← hLv_rank]
    exact AlgEquiv.card_le
  have hσ_pow_ne : ∀ t : ℕ, 0 < t → t < N → σ ^ t ≠ 1 := by
    intro t ht_pos ht_lt h1
    have hfix := congrArg
      (fun τ : Lv ≃ₐ[Fv] Lv => (τ ⟨jA (AdjoinRoot.root R_Ov), hjA_mem _⟩ : Fvbar)) h1
    rw [hσ_pow_jA] at hfix
    have hA_eq : (σ_A.toRingHom ^ t) (AdjoinRoot.root R_Ov) = AdjoinRoot.root R_Ov :=
      hjA_inj hfix
    have hq_eq := congrArg qA hA_eq
    rw [hσA_pow_q] at hq_eq
    have hq_root : qA (AdjoinRoot.root R_Ov) = αbar := AdjoinRoot.lift_root _
    rw [hq_root] at hq_eq
    have hfrob_eq : FiniteField.Extension.frob kv p N ^ t = 1 := by
      apply AlgEquiv.ext
      intro y
      have hy : y ∈ IntermediateField.adjoin kv ({αbar} : Set l') := by rw [hαbar]; trivial
      have hfix_sub : y ∈ IntermediateField.fixedField
          (Subgroup.zpowers (FiniteField.Extension.frob kv p N ^ t)) →
          (FiniteField.Extension.frob kv p N ^ t) y = y := fun h => h ⟨_, Subgroup.mem_zpowers _⟩
      have hadj_le : IntermediateField.adjoin kv ({αbar} : Set l') ≤
          IntermediateField.fixedField
            (Subgroup.zpowers (FiniteField.Extension.frob kv p N ^ t)) := by
        rw [IntermediateField.adjoin_le_iff]
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        rw [hz]
        rintro ⟨g, hg⟩
        obtain ⟨k_int, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        change ((FiniteField.Extension.frob kv p N ^ t) ^ k_int) αbar = αbar
        clear hg
        induction k_int with
        | zero => simp
        | succ k_nat ih =>
          rw [zpow_add, zpow_one, AlgEquiv.mul_apply, hq_eq, ih]
        | pred k_nat ih =>
          rw [zpow_sub, zpow_one, AlgEquiv.mul_apply]
          have hinv : (FiniteField.Extension.frob kv p N ^ t)⁻¹ αbar = αbar := by
            apply (FiniteField.Extension.frob kv p N ^ t).injective
            rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hq_eq]
          rw [hinv, ih]
      exact hfix_sub (hadj_le hy)
    have hord_frob : orderOf (FiniteField.Extension.frob kv p N) = N := by
      have hcard_frob : Fintype.card (l' ≃ₐ[kv] l') = N :=
        FiniteField.card_algEquiv_extension kv p N
      have hsurj_frob :
          ∀ g : l' ≃ₐ[kv] l', g ∈ Subgroup.zpowers (FiniteField.Extension.frob kv p N) := by
        intro g
        obtain ⟨i, _, rfl⟩ := FiniteField.Extension.exists_frob_pow_eq kv p N g
        exact ⟨(i : ℤ), by simp⟩
      have htop : Subgroup.zpowers (FiniteField.Extension.frob kv p N) = ⊤ :=
        eq_top_iff.mpr fun g _ => hsurj_frob g
      rw [← Nat.card_zpowers, htop, Nat.card_congr Subgroup.topEquiv.toEquiv,
        Nat.card_eq_fintype_card, hcard_frob]
    have hdvd := orderOf_dvd_of_pow_eq_one hfrob_eq
    rw [hord_frob] at hdvd
    exact absurd (Nat.le_of_dvd ht_pos hdvd) (not_le.mpr ht_lt)
  have hord_σ : orderOf σ = N := by
    have hle : orderOf σ ≤ N := le_trans (orderOf_le_card_univ) hcard_le
    have hpos : 0 < orderOf σ := orderOf_pos σ
    by_contra hne
    exact hσ_pow_ne (orderOf σ) hpos (lt_of_le_of_ne hle hne) (pow_orderOf_eq_one σ)
  have hcard_eq : Fintype.card (Lv ≃ₐ[Fv] Lv) = N :=
    le_antisymm hcard_le (hord_σ ▸ orderOf_le_card_univ)
  have hσ_gen : ∀ τ : Lv ≃ₐ[Fv] Lv, ∃ i : ℕ, σ ^ i = τ := by
    have hcard_zp : Nat.card (Subgroup.zpowers σ) = Nat.card (Lv ≃ₐ[Fv] Lv) := by
      rw [Nat.card_zpowers, hord_σ, Nat.card_eq_fintype_card, hcard_eq]
    have htop : Subgroup.zpowers σ = ⊤ :=
      Subgroup.eq_top_of_card_eq _ hcard_zp
    intro τ
    have hmem : τ ∈ Subgroup.zpowers σ := htop ▸ Subgroup.mem_top τ
    obtain ⟨k_int, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
    refine ⟨(k_int % (orderOf σ : ℤ)).toNat, ?_⟩
    rw [← zpow_natCast,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (orderOf_pos σ).ne')),
      zpow_mod_orderOf]
  have hLv_gal : IsGalois Fv Lv :=
    IsGalois.of_card_aut_eq_finrank Fv Lv (by rw [hLv_rank, Nat.card_eq_fintype_card, hcard_eq])
  have hLv_norm : Normal Fv Lv := hLv_gal.to_normal
  exact ⟨σ_A, σ, hσA_pow_q, hσ_pow_jA, hLv_norm, hσ_gen, hord_σ⟩

private lemma local_unramified_cyclic_extension
    {F : Type} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    (Fvbar : Type) [Field Fvbar] [Algebra (v.adicCompletion F) Fvbar]
    [Algebra F Fvbar] [IsScalarTower F (v.adicCompletion F) Fvbar]
    [IsAlgClosure (v.adicCompletion F) Fvbar]
    (P₀ : (NumberField.RingOfIntegers F)[X]) (hP₀_monic : P₀.Monic) (_hP₀_deg : 0 < P₀.natDegree)
    (hP₀_sep : IsCoprime (P₀.map ((IsLocalRing.residue (v.adicCompletionIntegers F)).comp
        (algebraMap (NumberField.RingOfIntegers F) (v.adicCompletionIntegers F))))
      (Polynomial.derivative (P₀.map ((IsLocalRing.residue (v.adicCompletionIntegers F)).comp
        (algebraMap (NumberField.RingOfIntegers F) (v.adicCompletionIntegers F))))))
    (θ_v : Fvbar) (hθ_root : Polynomial.aeval θ_v (P₀.map (algebraMap _ F)) = 0)
    (m : ℕ) (hm : 0 < m) :
    let Fv := v.adicCompletion F
    let Kv : IntermediateField Fv Fvbar := IntermediateField.adjoin Fv {θ_v}
    ∃ (Lv : IntermediateField Fv Fvbar) (d₀ : ℕ),
      0 < d₀ ∧ FiniteDimensional Fv Lv ∧ Normal Fv Lv ∧ Kv ≤ Lv ∧
      ∃ σ : Lv ≃ₐ[Fv] Lv,
        (∀ τ : Lv ≃ₐ[Fv] Lv, ∃ i : ℕ, σ ^ i = τ) ∧
        orderOf σ = d₀ * m ∧
        (∀ x : Lv, (x : Fvbar) ∈ Kv → (σ ^ d₀) x = x) := by
  classical
  let R := NumberField.RingOfIntegers F
  let Fv := v.adicCompletion F
  let Ov := v.adicCompletionIntegers F
  let Kv : IntermediateField Fv Fvbar := IntermediateField.adjoin Fv {θ_v}
  obtain ⟨hOv_adic, hkv_fin⟩ := adicCompletionIntegers_isAdicComplete_and_finite_residue v
  have : IsAdicComplete (IsLocalRing.maximalIdeal Ov) Ov := hOv_adic
  have : Finite (IsLocalRing.ResidueField Ov) := hkv_fin
  let kv := IsLocalRing.ResidueField Ov
  obtain ⟨p, hp_char⟩ := CharP.exists kv
  have : CharP kv p := hp_char
  have : Fact p.Prime := ⟨CharP.char_is_prime kv p⟩
  let P_Ov : Ov[X] := P₀.map (algebraMap R Ov)
  have hP_Ov_monic : P_Ov.Monic := hP₀_monic.map (algebraMap R Ov)
  let P_kv : kv[X] := P_Ov.map (IsLocalRing.residue Ov)
  have hP_kv_eq : P_kv = P₀.map ((IsLocalRing.residue Ov).comp (algebraMap R Ov)) := by
    simp [P_kv, P_Ov, Polynomial.map_map]
  have hP_kv_monic : P_kv.Monic := hP_Ov_monic.map (IsLocalRing.residue Ov)
  have hP_kv_sep : P_kv.Separable := by
    rw [Polynomial.Separable, hP_kv_eq]
    exact hP₀_sep
  obtain ⟨d₀, hd₀_pos, hNeZeroN, αbar, R_Ov, hαbar, hR_monic, hR_deg, hR_map,
      hP_kv_roots_card_kv, hP_kv_roots_fixed⟩ :=
    finiteField_unramified_poly_lift p P_kv hP_kv_monic hP_kv_sep m hm
  let N := d₀ * m
  have hN_pos : 0 < N := Nat.mul_pos hd₀_pos hm
  have : NeZero N := hNeZeroN
  let l' := FiniteField.Extension kv p N
  have hP_kv_roots_card : (P_kv.map (algebraMap kv l')).roots.toFinset.card = P₀.natDegree := by
    rw [Multiset.toFinset_card_of_nodup
        (Polynomial.nodup_roots (hP_kv_sep.map (f := algebraMap kv l'))),
      hP_kv_roots_card_kv, hP_Ov_monic.natDegree_map, hP₀_monic.natDegree_map]
  let Rbar : kv[X] := minpoly kv αbar
  have hRbar_irr : Irreducible Rbar := minpoly.irreducible (Algebra.IsIntegral.isIntegral αbar)
  -- Build `A := AdjoinRoot R_Ov`, prove `HenselianLocalRing A` and `IsDomain A`.
  let A := AdjoinRoot R_Ov
  let I := (IsLocalRing.maximalIdeal Ov).map (algebraMap Ov A)
  obtain ⟨hA_adic, hI_max, hA_dom⟩ :=
    adjoinRoot_isAdicComplete_and_domain hR_monic (hR_deg.symm ▸ hN_pos) (hR_map.symm ▸ hRbar_irr)
  have : IsAdicComplete I A := hA_adic
  have : I.IsMaximal := hI_max
  have : IsDomain A := hA_dom
  have hA_loc : IsLocalRing A := isLocalRing_of_isAdicComplete_maximal I
  have : IsLocalRing A := hA_loc
  have hI_eq_max : I = IsLocalRing.maximalIdeal A := IsLocalRing.eq_maximalIdeal hI_max
  have hA_hens_ring : HenselianRing A I := IsAdicComplete.henselianRing A I
  have hA_hens : HenselianLocalRing A :=
    { is_henselian := fun f hf a₀ h₁ h₂ => by
        rw [← hI_eq_max] at h₁ ⊢
        refine hA_hens_ring.is_henselian f hf a₀ h₁ ?_
        rw [hI_eq_max]
        exact h₂.map _ }
  -- Surjective reduction `qA : A →+* l'` sending `root R_Ov ↦ αbar`.
  let qA : A →+* l' :=
    AdjoinRoot.lift ((algebraMap kv l').comp (IsLocalRing.residue Ov)) αbar (by
      rw [← Polynomial.eval₂_map, hR_map, ← Polynomial.aeval_def]
      exact minpoly.aeval kv αbar)
  have hqA_surj : Function.Surjective qA := by
    intro y
    have hy_mem : y ∈ Algebra.adjoin kv ({αbar} : Set l') := by
      have htop : (IntermediateField.adjoin kv ({αbar} : Set l')).toSubalgebra =
          Algebra.adjoin kv ({αbar} : Set l') :=
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          (Algebra.IsIntegral.isIntegral αbar).isAlgebraic
      rw [← htop, hαbar]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy_mem
    obtain ⟨p, rfl⟩ := hy_mem
    obtain ⟨P, rfl⟩ := Polynomial.map_surjective (IsLocalRing.residue Ov)
      IsLocalRing.residue_surjective p
    refine ⟨AdjoinRoot.mk R_Ov P, ?_⟩
    change AdjoinRoot.lift _ _ _ (AdjoinRoot.mk R_Ov P) = Polynomial.aeval αbar (P.map _)
    rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, Polynomial.aeval_def]
  have hHens : ∀ (f : A[X]), f.Monic → ∀ (a₀ : l'),
      f.eval₂ qA a₀ = 0 → f.derivative.eval₂ qA a₀ ≠ 0 →
      ∃ a : A, f.IsRoot a ∧ qA a = a₀ := by
    intro f hf a₀ h₁ h₂
    have hT := ((HenselianLocalRing.TFAE A).out 0 2).mp hA_hens
    exact hT qA hqA_surj f hf a₀ h₁ h₂
  let FA := FractionRing A
  have : IsFractionRing Ov Fv := inferInstance
  obtain ⟨embFvFA, hOv_inj_A, hOv_inj_FA, hemb_ov, hFA_fin, hFA_rank⟩ :=
    fractionRing_adjoinRoot_emb_and_rank (Fv := Fv) hR_monic hN_pos hR_deg
  let _ : Algebra Fv FA := embFvFA.toAlgebra
  have _ : IsScalarTower Ov Fv FA :=
    IsScalarTower.of_algebraMap_eq (fun r => (hemb_ov r).symm)
  have : FiniteDimensional Fv FA := hFA_fin
  have : IsAlgClosed Fvbar := IsAlgClosure.isAlgClosed Fv
  let jFA : FA →ₐ[Fv] Fvbar := IsAlgClosed.lift (R := Fv) (S := FA) (M := Fvbar)
  let Lv : IntermediateField Fv Fvbar := jFA.fieldRange
  let jFA_to_Lv : FA →ₐ[Fv] Lv :=
    { toFun := fun x => ⟨jFA x, ⟨x, rfl⟩⟩
      map_one' := Subtype.ext jFA.map_one
      map_mul' := fun x y => Subtype.ext (jFA.map_mul x y)
      map_zero' := Subtype.ext jFA.map_zero
      map_add' := fun x y => Subtype.ext (jFA.map_add x y)
      commutes' := fun r => Subtype.ext (jFA.commutes r) }
  let eLv : FA ≃ₐ[Fv] Lv :=
    AlgEquiv.ofBijective jFA_to_Lv
      ⟨fun _ _ h => jFA.injective (congrArg Subtype.val h),
       fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  have hLv_fin : FiniteDimensional Fv Lv := Module.Finite.equiv eLv.toLinearEquiv
  have hLv_rank : Module.finrank Fv Lv = N := by
    rw [← eLv.toLinearEquiv.finrank_eq, hFA_rank]
  let jA : A →+* Fvbar := jFA.toRingHom.comp (algebraMap A FA)
  have hjA_inj : Function.Injective jA :=
    jFA.injective.comp (IsFractionRing.injective A FA)
  have hjA_mem : ∀ a : A, jA a ∈ Lv := fun a => ⟨algebraMap A FA a, rfl⟩
  obtain ⟨σ_A, σ, hσA_pow_q, hσ_pow_jA, hLv_norm, hσ_gen, hord_σ⟩ :=
    lift_frobenius_cyclic_galois p αbar hαbar hR_monic hR_map hI_eq_max hOv_inj_A hOv_inj_FA
      jFA hLv_rank qA rfl hHens
  -- Step C: Lift all `P₀.natDegree` roots of `P_kv` in `l'` into `A`, giving `θ_v ∈ jA(A) ⊆ Lv`.
  let P_A : A[X] := P_Ov.map (algebraMap Ov A)
  have hP_A_monic : P_A.Monic := hP_Ov_monic.map (algebraMap Ov A)
  have hqA_comp : qA.comp (algebraMap Ov A) = (algebraMap kv l').comp (IsLocalRing.residue Ov) := by
    ext r
    dsimp only [qA, RingHom.comp_apply]
    exact AdjoinRoot.lift_of _
  have hlift_root : ∀ z ∈ (P_kv.map (algebraMap kv l')).roots.toFinset,
      ∃ γ : A, P_A.IsRoot γ ∧ qA γ = z := by
    intro z hz
    rw [Multiset.mem_toFinset,
      Polynomial.mem_roots (Polynomial.map_monic_ne_zero hP_kv_monic)] at hz
    have hz_ev : P_A.eval₂ qA z = 0 := by
      rw [Polynomial.eval₂_map, hqA_comp, ← Polynomial.eval₂_map, ← Polynomial.eval_map]
      exact hz
    have hz_deriv : P_A.derivative.eval₂ qA z ≠ 0 := by
      dsimp only [P_A]
      rw [Polynomial.derivative_map, Polynomial.eval₂_map, hqA_comp,
        ← Polynomial.eval₂_map, ← Polynomial.derivative_map, ← Polynomial.eval_map]
      obtain ⟨u, w, huw⟩ := hP_kv_sep
      intro h0
      have hz' : Polynomial.eval z (P_kv.map (algebraMap kv l')) = 0 := hz
      have h0' : Polynomial.eval z (P_kv.derivative.map (algebraMap kv l')) = 0 := h0
      have h1 := congrArg (Polynomial.eval z ∘ Polynomial.map (algebraMap kv l')) huw
      simp only [Function.comp_apply, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at h1
      rw [hz', h0', mul_zero, mul_zero, add_zero] at h1
      exact zero_ne_one h1
    exact hHens P_A hP_A_monic z hz_ev hz_deriv
  choose γ_lift hγ_root hγ_q using hlift_root
  let rootSetL : Finset Fvbar :=
    (P_kv.map (algebraMap kv l')).roots.toFinset.attach.image (fun z => jA (γ_lift z.1 z.2))
  let P_Fvbar : Fvbar[X] := (P₀.map (algebraMap R F)).map (algebraMap F Fvbar)
  have hP_Fvbar_ne : P_Fvbar ≠ 0 :=
    Polynomial.map_monic_ne_zero (hP₀_monic.map (algebraMap R F))
  have hrootSet_sub : rootSetL ⊆ P_Fvbar.roots.toFinset := by
    intro w hw
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hw
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_Fvbar_ne]
    have hcomp : jA.comp (algebraMap Ov A) =
        (algebraMap Fv Fvbar).comp (algebraMap Ov Fv) := by
      ext r
      change jFA (algebraMap A FA (algebraMap Ov A r)) = algebraMap Fv Fvbar (algebraMap Ov Fv r)
      rw [← IsScalarTower.algebraMap_apply Ov A FA, IsScalarTower.algebraMap_apply Ov Fv FA,
        jFA.commutes]
    have hcomp2 : ((algebraMap Fv Fvbar).comp (algebraMap Ov Fv)).comp (algebraMap R Ov) =
        (algebraMap F Fvbar).comp (algebraMap R F) := by
      ext r
      simp only [RingHom.comp_apply]
      change algebraMap Fv Fvbar (algebraMap R Fv r) = algebraMap F Fvbar (algebraMap R F r)
      rw [IsScalarTower.algebraMap_apply R F Fv, ← IsScalarTower.algebraMap_apply F Fv Fvbar]
    have hr : P_A.eval₂ (RingHom.id A) (γ_lift z.1 z.2) = 0 := hγ_root z.1 z.2
    have h0 := congrArg jA hr
    rw [map_zero, Polynomial.hom_eval₂, RingHom.comp_id, Polynomial.eval₂_map, hcomp,
      Polynomial.eval₂_map, hcomp2, ← Polynomial.eval₂_map, ← Polynomial.eval_map] at h0
    exact h0
  have hrootSet_card : rootSetL.card = P₀.natDegree := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, hP_kv_roots_card]
    · intro z₁ z₂ h
      have h1 := hjA_inj h
      have h2 := congrArg qA h1
      rw [hγ_q z₁.1 z₁.2, hγ_q z₂.1 z₂.2] at h2
      exact Subtype.ext h2
  have hP_Fvbar_card : P_Fvbar.roots.toFinset.card ≤ P₀.natDegree := by
    calc
      P_Fvbar.roots.toFinset.card ≤ P_Fvbar.roots.card := Multiset.toFinset_card_le _
      _ ≤ P_Fvbar.natDegree := Polynomial.card_roots' P_Fvbar
      _ = P₀.natDegree := by
        rw [(hP₀_monic.map (algebraMap R F)).natDegree_map, hP₀_monic.natDegree_map]
  have hroots_eq : rootSetL = P_Fvbar.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hrootSet_sub (by omega)
  have hθ_mem_roots : θ_v ∈ P_Fvbar.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_Fvbar_ne]
    simpa [P_Fvbar, Polynomial.aeval_def, Polynomial.eval_map] using hθ_root
  rw [← hroots_eq] at hθ_mem_roots
  obtain ⟨zθ, _, hθ_eq⟩ := Finset.mem_image.mp hθ_mem_roots
  let γθ : A := γ_lift zθ.1 zθ.2
  have hθ_in_Lv : θ_v ∈ Lv := hθ_eq ▸ hjA_mem γθ
  have hKv_le_Lv : Kv ≤ Lv := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact hθ_in_Lv
  -- Step D: Show `σ ^ d₀` fixes `θ_v` (by uniqueness of Hensel lift!), hence fixes `Kv`!
  have hσ_d0_θ : (σ ^ d₀) ⟨θ_v, hθ_in_Lv⟩ = ⟨θ_v, hθ_in_Lv⟩ := by
    apply Subtype.ext
    have hsub_eq : (⟨θ_v, hθ_in_Lv⟩ : Lv) = ⟨jA γθ, hjA_mem γθ⟩ := Subtype.ext hθ_eq.symm
    rw [hsub_eq, hσ_pow_jA]
    change jA ((σ_A.toRingHom ^ d₀) γθ) = jA γθ
    congr 1
    have hroot1 : P_A.eval γθ = 0 := hγ_root zθ.1 zθ.2
    have hroot2 : P_A.eval ((σ_A.toRingHom ^ d₀) γθ) = 0 := by
      have hcomm : (σ_A.toRingHom ^ d₀).comp (algebraMap Ov A) = algebraMap Ov A := by
        have hpow_comm : ∀ n : ℕ, (σ_A.toRingHom ^ n).comp (algebraMap Ov A) = algebraMap Ov A := by
          intro n
          ext r
          induction n with
          | zero => rfl
          | succ t ih =>
            rw [pow_succ', RingHom.comp_apply]
            change σ_A ((σ_A.toRingHom ^ t) (algebraMap Ov A r)) = _
            rw [show (σ_A.toRingHom ^ t) (algebraMap Ov A r) = algebraMap Ov A r from ih,
              σ_A.commutes]
        exact hpow_comm d₀
      have hroot1' : P_A.eval₂ (RingHom.id A) γθ = 0 := hroot1
      have h0 := congrArg (σ_A.toRingHom ^ d₀) hroot1'
      rw [map_zero, Polynomial.hom_eval₂, RingHom.comp_id,
        Polynomial.eval₂_map, hcomm, ← Polynomial.eval_map] at h0
      exact h0
    have hq_same : qA (γθ - (σ_A.toRingHom ^ d₀) γθ) = 0 := by
      rw [map_sub, hσA_pow_q, hγ_q zθ.1 zθ.2]
      have hz_aeval : Polynomial.aeval zθ.1 P_kv = 0 := by
        have := zθ.2
        rw [Multiset.mem_toFinset,
          Polynomial.mem_roots (Polynomial.map_monic_ne_zero hP_kv_monic)] at this
        simpa [Polynomial.aeval_def, Polynomial.eval_map] using this
      rw [hP_kv_roots_fixed zθ.1 hz_aeval, sub_self]
    have hnot_unit : ¬ IsUnit (γθ - (σ_A.toRingHom ^ d₀) γθ) := by
      intro hu
      have := hu.map qA
      rw [hq_same] at this
      exact not_isUnit_zero this
    have hderiv_unit : IsUnit (P_A.derivative.eval γθ) := by
      by_contra hnu
      have hmem : P_A.derivative.eval γθ ∈ I :=
        hI_eq_max.symm ▸ (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu)
      have hq0 : qA (P_A.derivative.eval₂ (RingHom.id A) γθ) = 0 := by
        have hker : I ≤ RingHom.ker qA := by
          rw [Ideal.map_le_iff_le_comap]
          intro r hr
          rw [Ideal.mem_comap, RingHom.mem_ker]
          change AdjoinRoot.lift ((algebraMap kv l').comp (IsLocalRing.residue Ov)) αbar _
            (AdjoinRoot.of R_Ov r) = 0
          rw [AdjoinRoot.lift_of, RingHom.comp_apply, (IsLocalRing.residue_eq_zero_iff r).mpr hr,
            map_zero]
        exact RingHom.mem_ker.mp (hker hmem)
      rw [Polynomial.hom_eval₂, RingHom.comp_id] at hq0
      dsimp only [P_A] at hq0
      rw [Polynomial.derivative_map, Polynomial.eval₂_map, hqA_comp, ← Polynomial.eval₂_map,
        ← Polynomial.derivative_map, ← Polynomial.eval_map, hγ_q zθ.1 zθ.2] at hq0
      have hz := zθ.2
      rw [Multiset.mem_toFinset,
        Polynomial.mem_roots (Polynomial.map_monic_ne_zero hP_kv_monic)] at hz
      obtain ⟨u, w, huw⟩ := hP_kv_sep
      have hz' : Polynomial.eval zθ.1 (P_kv.map (algebraMap kv l')) = 0 := hz
      have hq0' : Polynomial.eval zθ.1 (P_kv.derivative.map (algebraMap kv l')) = 0 := hq0
      have h1 := congrArg (Polynomial.eval zθ.1 ∘ Polynomial.map (algebraMap kv l')) huw
      simp only [Function.comp_apply, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at h1
      rw [hz', hq0', mul_zero, mul_zero, add_zero] at h1
      exact zero_ne_one h1
    exact (IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub
      hroot1 hroot2 hnot_unit hderiv_unit).symm
  refine ⟨Lv, d₀, hd₀_pos, hLv_fin, hLv_norm, hKv_le_Lv, σ, hσ_gen, hord_σ, ?_⟩
  intro x hx
  -- `σ ^ d₀` fixes `Kv = Fv(θ_v)` because it fixes `θ_v` and `Fv`.
  have hfix : ∀ (y : Fvbar) (hy : y ∈ Kv), (σ ^ d₀) ⟨y, hKv_le_Lv hy⟩ = ⟨y, hKv_le_Lv hy⟩ := by
    let S : IntermediateField Fv Fvbar :=
      { carrier := {y : Fvbar | ∃ hy : y ∈ Lv, (σ ^ d₀) ⟨y, hy⟩ = ⟨y, hy⟩}
        mul_mem' := by
          rintro a b ⟨ha, ha_eq⟩ ⟨hb, hb_eq⟩
          refine ⟨Lv.mul_mem ha hb, ?_⟩
          have : (⟨a * b, Lv.mul_mem ha hb⟩ : Lv) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
          rw [this, map_mul, ha_eq, hb_eq]
        one_mem' := ⟨Lv.one_mem, map_one _⟩
        add_mem' := by
          rintro a b ⟨ha, ha_eq⟩ ⟨hb, hb_eq⟩
          refine ⟨Lv.add_mem ha hb, ?_⟩
          have : (⟨a + b, Lv.add_mem ha hb⟩ : Lv) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
          rw [this, map_add, ha_eq, hb_eq]
        zero_mem' := ⟨Lv.zero_mem, map_zero _⟩
        algebraMap_mem' := fun r => ⟨Lv.algebraMap_mem r, (σ ^ d₀).commutes r⟩
        inv_mem' := by
          rintro a ⟨ha, ha_eq⟩
          refine ⟨Lv.inv_mem ha, ?_⟩
          have : (⟨a⁻¹, Lv.inv_mem ha⟩ : Lv) = (⟨a, ha⟩ : Lv)⁻¹ := rfl
          rw [this, map_inv₀, ha_eq] }
    have hKv_le_S : Kv ≤ S := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact ⟨hθ_in_Lv, hσ_d0_θ⟩
    intro y hy
    obtain ⟨_, hy_eq⟩ := hKv_le_S hy
    exact hy_eq
  exact hfix x.1 hx

/-! ### Section 7: Final assembly for the adelic Galois cohomology finiteness theorem -/

private lemma locAlgHom_equivariant {F Fbar : Type} [Field F] [NumberField F]
    [Field Fbar] [Algebra F Fbar] [IsAlgClosure F Fbar]
    (v : Place F) (Fvbar : Type) [Field Fvbar] [Algebra (Place.Completion F v) Fvbar]
    [Algebra F Fvbar] [IsScalarTower F (Place.Completion F v) Fvbar]
    (ι : Fbar →ₐ[F] Fvbar) (σ : Fvbar ≃ₐ[Place.Completion F v] Fvbar) :
    (σ.restrictScalars F).toAlgHom.comp (locAlgHom F Fbar v Fvbar ι) =
    (locAlgHom F Fbar v Fvbar ι).comp
      (Algebra.TensorProduct.congr (AlgEquiv.refl (R := F))
        (resLocalGal F Fbar v Fvbar ι σ)).toAlgHom := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext; intro a
    change σ (locAlgHom F Fbar v Fvbar ι (a ⊗ₜ[F] 1)) =
      locAlgHom F Fbar v Fvbar ι
        (Algebra.TensorProduct.congr (AlgEquiv.refl (R := F)) (resLocalGal F Fbar v Fvbar ι σ)
          (a ⊗ₜ[F] 1))
    have hL : locAlgHom F Fbar v Fvbar ι (a ⊗ₜ[F] (1 : Fbar)) =
        algebraMap (Place.Completion F v) Fvbar (adeleProj F v a) := by
      have h1 : locAlgHom F Fbar v Fvbar ι (a ⊗ₜ[F] (1 : Fbar)) =
          algebraMap (Place.Completion F v) Fvbar (adeleProj F v a) * ι 1 := rfl
      rw [h1, map_one, mul_one]
    have hR : Algebra.TensorProduct.congr (AlgEquiv.refl (R := F)) (resLocalGal F Fbar v Fvbar ι σ)
        (a ⊗ₜ[F] (1 : Fbar)) = a ⊗ₜ[F] (1 : Fbar) := by
      rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
      simp
    rw [hR, hL, σ.commutes]
  · apply AlgHom.ext; intro y
    change σ (locAlgHom F Fbar v Fvbar ι
        ((1 : NumberField.AdeleRing (NumberField.RingOfIntegers F) F) ⊗ₜ[F] y)) =
      locAlgHom F Fbar v Fvbar ι
        (Algebra.TensorProduct.congr (AlgEquiv.refl (R := F)) (resLocalGal F Fbar v Fvbar ι σ)
          ((1 : NumberField.AdeleRing (NumberField.RingOfIntegers F) F) ⊗ₜ[F] y))
    have hL : ∀ z : Fbar, locAlgHom F Fbar v Fvbar ι
        ((1 : NumberField.AdeleRing (NumberField.RingOfIntegers F) F) ⊗ₜ[F] z) = ι z := by
      intro z
      have h1 : locAlgHom F Fbar v Fvbar ι
          ((1 : NumberField.AdeleRing (NumberField.RingOfIntegers F) F) ⊗ₜ[F] z) =
          algebraMap (Place.Completion F v) Fvbar (adeleProj F v 1) * ι z := rfl
      rw [h1, map_one, map_one, one_mul]
    have hR : Algebra.TensorProduct.congr (AlgEquiv.refl (R := F)) (resLocalGal F Fbar v Fvbar ι σ)
        ((1 : NumberField.AdeleRing (NumberField.RingOfIntegers F) F) ⊗ₜ[F] y) =
        (1 : NumberField.AdeleRing (NumberField.RingOfIntegers F) F) ⊗ₜ[F]
          resLocalGal F Fbar v Fvbar ι σ y := by
      rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
      simp
    rw [hR, hL, hL]
    let _ : Algebra Fbar Fvbar := ι.toRingHom.toAlgebra
    let _ : IsScalarTower F Fbar Fvbar :=
      IsScalarTower.of_algebraMap_eq (fun x => (ι.commutes x).symm)
    exact (AlgEquiv.restrictNormal_commutes (σ.restrictScalars F) Fbar y).symm

private lemma primitive_integral_generator_bezout
    {F Fbar : Type} [Field F] [NumberField F]
    [Field Fbar] [Algebra F Fbar] [IsAlgClosure F Fbar]
    (K : IntermediateField F Fbar) [FiniteDimensional F K] [Normal F K] :
    ∃ (θ : Fbar) (P₀ : (NumberField.RingOfIntegers F)[X])
      (D : NumberField.RingOfIntegers F) (uR vR : (NumberField.RingOfIntegers F)[X]),
      θ ∈ K ∧ IntermediateField.adjoin F ({θ} : Set Fbar) = K ∧
      P₀.Monic ∧ P₀.map (algebraMap (NumberField.RingOfIntegers F) F) = minpoly F θ ∧
      0 < P₀.natDegree ∧ D ≠ 0 ∧ uR * P₀ + vR * P₀.derivative = Polynomial.C D := by
  classical
  -- Step 2: Primitive integral generator `θ` of `K / F`, minimal polynomial `P₀ ∈ (𝓞 F)[X]`,
  -- and nonzero `D ∈ 𝓞 F` such that `u * P₀ + v * P₀' = C D`.
  let R := NumberField.RingOfIntegers F
  obtain ⟨θ₀, hθ₀⟩ := Field.exists_primitive_element F K
  obtain ⟨c_int, hc_int_ne, hθ_int⟩ : ∃ c_int : R, c_int ≠ 0 ∧
      IsIntegral R ((algebraMap R F c_int) • (θ₀ : Fbar)) := by
    have hP_int := Algebra.IsIntegral.isIntegral (R := F) (θ₀ : Fbar)
    obtain ⟨pF, hpF_mon, hpF_ev⟩ := hP_int
    have hclear : ∃ d : R, d ≠ 0 ∧ ∀ i ∈ Finset.range (pF.natDegree + 1),
        ∃ r : R, algebraMap R F r = algebraMap R F d * pF.coeff i := by
      have h1 : ∀ i : ℕ, ∃ (s : nonZeroDivisors R) (r : R),
          pF.coeff i * algebraMap R F s.1 = algebraMap R F r := fun i =>
        let ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors R) (pF.coeff i); ⟨s, r, hrs⟩
      choose s r hrs using h1
      let d : R := ∏ j ∈ Finset.range (pF.natDegree + 1), (s j).1
      have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => nonZeroDivisors.ne_zero (s j).2
      refine ⟨d, hd_ne, fun i hi => ?_⟩
      refine ⟨r i * ∏ j ∈ (Finset.range (pF.natDegree + 1)).erase i, (s j).1, ?_⟩
      rw [map_mul, ← hrs i, map_prod]
      have hprod : algebraMap R F d =
          algebraMap R F (s i).1 * ∏ j ∈ (Finset.range (pF.natDegree + 1)).erase i,
            algebraMap R F (s j).1 := by
        dsimp only [d]; rw [map_prod, ← Finset.mul_prod_erase _ _ hi]
      rw [hprod]; ring
    obtain ⟨d, hd_ne, hcr⟩ := hclear
    choose coeff_r hcoeff_r using hcr
    let n := pF.natDegree
    let cR : ℕ → R := fun i => if hi : i < n then d ^ (n - 1 - i) * coeff_r i
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt hi)) else 0
    let qR' : R[X] :=
      Polynomial.X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (cR i) * Polynomial.X ^ i
    have hqR'_mon : qR'.Monic := by
      have hdeg_lt : (∑ i ∈ Finset.range n, Polynomial.C (cR i) * Polynomial.X ^ i).degree <
          (n : WithBot ℕ) := by
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg]
        · ring
        · have := Finset.mem_range.mp hi; omega
      exact Polynomial.monic_X_pow_add hdeg_lt
    have hqR'_ev : Polynomial.aeval ((algebraMap R F d) • (θ₀ : Fbar)) qR' = 0 := by
      have hscale : (algebraMap R F d) • (θ₀ : Fbar) =
          algebraMap F Fbar (algebraMap R F d) * (θ₀ : Fbar) := Algebra.smul_def _ _
      rw [map_add, map_pow, Polynomial.aeval_X, map_sum, hscale, mul_pow]
      have hsum : ∑ i ∈ Finset.range n,
          Polynomial.aeval (algebraMap F Fbar (algebraMap R F d) * (θ₀ : Fbar))
            (Polynomial.C (cR i) * Polynomial.X ^ i) =
          (algebraMap F Fbar (algebraMap R F d)) ^ n *
            ∑ i ∈ Finset.range n, algebraMap F Fbar (pF.coeff i) * (θ₀ : Fbar) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < n := Finset.mem_range.mp hi
        rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_pow]
        dsimp only [cR]
        rw [dif_pos hi_lt, IsScalarTower.algebraMap_apply R F Fbar, map_mul, map_pow,
          hcoeff_r i (Finset.mem_range.mpr (Nat.lt_succ_of_lt hi_lt)), map_mul, map_mul, map_pow]
        have hpow : (n - 1 - i) + 1 + i = n := by omega
        calc
          (algebraMap F Fbar (algebraMap R F d)) ^ (n - 1 - i) *
              (algebraMap F Fbar (algebraMap R F d) * algebraMap F Fbar (pF.coeff i)) *
              ((algebraMap F Fbar (algebraMap R F d)) ^ i * (θ₀ : Fbar) ^ i) =
            (algebraMap F Fbar (algebraMap R F d)) ^ ((n - 1 - i) + 1 + i) *
              (algebraMap F Fbar (pF.coeff i) * (θ₀ : Fbar) ^ i) := by
            rw [pow_add, pow_add, pow_one]; ring
          _ = (algebraMap F Fbar (algebraMap R F d)) ^ n *
              (algebraMap F Fbar (pF.coeff i) * (θ₀ : Fbar) ^ i) := by rw [hpow]
      rw [hsum, ← mul_add]
      have hpF_sum : (θ₀ : Fbar) ^ n +
          ∑ i ∈ Finset.range n, algebraMap F Fbar (pF.coeff i) * (θ₀ : Fbar) ^ i = 0 := by
        have h1 : Polynomial.aeval (θ₀ : Fbar) pF = 0 := hpF_ev
        rw [Polynomial.aeval_eq_sum_range' (n := n + 1) (Nat.lt_succ_self _),
          Finset.sum_range_succ, hpF_mon.coeff_natDegree, one_smul, add_comm] at h1
        simpa [Algebra.smul_def] using h1
      rw [hpF_sum, mul_zero]
    exact ⟨d, hd_ne, ⟨qR', hqR'_mon, hqR'_ev⟩⟩
  let θ : Fbar := (algebraMap R F c_int) • (θ₀ : Fbar)
  have hθ_mem_K : θ ∈ K := K.smul_mem θ₀.2
  have hK_eq_θ : IntermediateField.adjoin F ({θ} : Set Fbar) = K := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]; rintro _ rfl; exact hθ_mem_K
    · intro x hx
      have hθ₀_in : (θ₀ : Fbar) ∈ IntermediateField.adjoin F ({θ} : Set Fbar) := by
        have hc_ne : algebraMap R F c_int ≠ 0 :=
          (FaithfulSMul.algebraMap_injective R F).ne hc_int_ne
        have heq : (θ₀ : Fbar) = (algebraMap R F c_int)⁻¹ • θ := by
          dsimp only [θ]
          rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
        rw [heq]
        exact (IntermediateField.adjoin F {θ}).smul_mem
          (IntermediateField.subset_adjoin F _ rfl)
      have h1 : (⟨x, hx⟩ : K) ∈ IntermediateField.adjoin F ({θ₀} : Set K) := by
        rw [hθ₀]; trivial
      have hle : IntermediateField.adjoin F ({(θ₀ : Fbar)} : Set Fbar) ≤
          IntermediateField.adjoin F ({θ} : Set Fbar) := by
        rw [IntermediateField.adjoin_le_iff]; rintro _ rfl; exact hθ₀_in
      have hx' : x ∈ IntermediateField.adjoin F ({(θ₀ : Fbar)} : Set Fbar) := by
        have htop : (IntermediateField.adjoin F ({θ₀} : Set K)).toSubalgebra =
            Algebra.adjoin F ({θ₀} : Set K) :=
          IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
            (Algebra.IsIntegral.isIntegral θ₀).isAlgebraic
        have h1' : (⟨x, hx⟩ : K) ∈ Algebra.adjoin F ({θ₀} : Set K) := by
          rw [← htop, hθ₀]; trivial
        rw [Algebra.adjoin_singleton_eq_range_aeval] at h1'
        obtain ⟨p, hp⟩ := h1'
        have hp' : Polynomial.aeval (θ₀ : Fbar) p = x := by
          have := congrArg K.val hp
          simpa [Polynomial.aeval_algHom_apply] using this
        rw [← hp']
        have hmem :
            Polynomial.aeval (θ₀ : Fbar) p ∈ Algebra.adjoin F ({(θ₀ : Fbar)} : Set Fbar) := by
          rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩
        have hsub : (IntermediateField.adjoin F ({(θ₀ : Fbar)} : Set Fbar)).toSubalgebra =
            Algebra.adjoin F ({(θ₀ : Fbar)} : Set Fbar) :=
          IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
            (Algebra.IsIntegral.isIntegral (θ₀ : Fbar)).isAlgebraic
        change Polynomial.aeval (θ₀ : Fbar) p ∈
          (IntermediateField.adjoin F ({(θ₀ : Fbar)} : Set Fbar)).toSubalgebra
        rw [hsub]
        exact hmem
      exact hle hx'
  let P₀ : R[X] := minpoly R θ
  have hP₀_monic : P₀.Monic := minpoly.monic hθ_int
  have hP₀_map : P₀.map (algebraMap R F) = minpoly F θ :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' F hθ_int).symm
  have hP₀_deg : 0 < P₀.natDegree := by
    rw [← hP₀_monic.natDegree_map (algebraMap R F), hP₀_map]
    exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral θ)
  have hP_sep : IsCoprime (minpoly F θ) (Polynomial.derivative (minpoly F θ)) :=
    (minpoly.irreducible (Algebra.IsIntegral.isIntegral θ)).separable
  obtain ⟨UF, VF, hUV⟩ := hP_sep
  -- Clear denominators of `UF, VF` to obtain `D : R`, `D ≠ 0`, and `uR, vR : R[X]` with
  -- `uR * P₀ + vR * P₀' = C D`.
  have hclear_UV : ∃ (D : R) (uR vR : R[X]), D ≠ 0 ∧
      uR * P₀ + vR * P₀.derivative = Polynomial.C D := by
    let M := max UF.natDegree VF.natDegree + 1
    have h1 : ∀ i : ℕ, ∃ (s : nonZeroDivisors R) (ru rv : R),
        UF.coeff i * algebraMap R F s.1 = algebraMap R F ru ∧
        VF.coeff i * algebraMap R F s.1 = algebraMap R F rv := by
      intro i
      obtain ⟨⟨a₁, b₁⟩, h₁⟩ := IsLocalization.surj (nonZeroDivisors R) (UF.coeff i)
      obtain ⟨⟨a₂, b₂⟩, h₂⟩ := IsLocalization.surj (nonZeroDivisors R) (VF.coeff i)
      refine ⟨b₁ * b₂, a₁ * b₂.1, a₂ * b₁.1, ?_, ?_⟩
      · change UF.coeff i * algebraMap R F (b₁.1 * b₂.1) = algebraMap R F (a₁ * b₂.1)
        rw [map_mul, map_mul, ← mul_assoc, h₁]
      · change VF.coeff i * algebraMap R F (b₁.1 * b₂.1) = algebraMap R F (a₂ * b₁.1)
        rw [map_mul, map_mul, mul_comm (algebraMap R F b₁.1), ← mul_assoc, h₂]
    choose s ru rv hru hrv using h1
    let D : R := ∏ j ∈ Finset.range M, (s j).1
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => nonZeroDivisors.ne_zero (s j).2
    let uR : R[X] := ∑ i ∈ Finset.range M,
      Polynomial.C (ru i * ∏ j ∈ (Finset.range M).erase i, (s j).1) * Polynomial.X ^ i
    let vR : R[X] := ∑ i ∈ Finset.range M,
      Polynomial.C (rv i * ∏ j ∈ (Finset.range M).erase i, (s j).1) * Polynomial.X ^ i
    have huR_map : uR.map (algebraMap R F) = Polynomial.C (algebraMap R F D) * UF := by
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      by_cases hi : i < M
      · have hiM : i ∈ Finset.range M := Finset.mem_range.mpr hi
        dsimp only [uR]
        rw [Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single i]
        · rw [if_pos rfl, mul_one, map_mul, ← hru i, map_prod]
          have hprod : algebraMap R F D =
              algebraMap R F (s i).1 * ∏ j ∈ (Finset.range M).erase i, algebraMap R F (s j).1 := by
            dsimp only [D]; rw [map_prod, ← Finset.mul_prod_erase _ _ hiM]
          rw [hprod]; ring
        · intro j _ hji; simp [hji.symm]
        · intro hi'; exact absurd hiM hi'
      · have hgt : UF.natDegree < i := by omega
        have hU0 : UF.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
        have hu0 : uR.coeff i = 0 := by
          dsimp only [uR]
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg]
          · ring
          · have := Finset.mem_range.mp hj; omega
        rw [hU0, hu0, map_zero, mul_zero]
    have hvR_map : vR.map (algebraMap R F) = Polynomial.C (algebraMap R F D) * VF := by
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      by_cases hi : i < M
      · have hiM : i ∈ Finset.range M := Finset.mem_range.mpr hi
        dsimp only [vR]
        rw [Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single i]
        · rw [if_pos rfl, mul_one, map_mul, ← hrv i, map_prod]
          have hprod : algebraMap R F D =
              algebraMap R F (s i).1 * ∏ j ∈ (Finset.range M).erase i, algebraMap R F (s j).1 := by
            dsimp only [D]; rw [map_prod, ← Finset.mul_prod_erase _ _ hiM]
          rw [hprod]; ring
        · intro j _ hji; simp [hji.symm]
        · intro hi'; exact absurd hiM hi'
      · have hgt : VF.natDegree < i := by omega
        have hV0 : VF.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
        have hv0 : vR.coeff i = 0 := by
          dsimp only [vR]
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg]
          · ring
          · have := Finset.mem_range.mp hj; omega
        rw [hV0, hv0, map_zero, mul_zero]
    refine ⟨D, uR, vR, hD_ne, ?_⟩
    apply Polynomial.map_injective (algebraMap R F) (FaithfulSMul.algebraMap_injective R F)
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      huR_map, hvR_map, hP₀_map, ← Polynomial.derivative_map, hP₀_map]
    calc
      Polynomial.C (algebraMap R F D) * UF * minpoly F θ +
          Polynomial.C (algebraMap R F D) * VF * (minpoly F θ).derivative =
        Polynomial.C (algebraMap R F D) * (UF * minpoly F θ + VF * (minpoly F θ).derivative) := by
        ring
      _ = Polynomial.C (algebraMap R F D) := by rw [hUV, mul_one]
  obtain ⟨D, uR, vR, hD_ne, hD_bezout⟩ := hclear_UV
  exact ⟨θ, P₀, D, uR, vR, hθ_mem_K, hK_eq_θ, hP₀_monic, hP₀_map, hP₀_deg, hD_ne, hD_bezout⟩

private lemma local_Kv_normal_and_sep
    {F Fbar : Type} [Field F] [NumberField F]
    [Field Fbar] [Algebra F Fbar] [IsAlgClosure F Fbar]
    (Fvbar : Place F → Type)
    [∀ v, Field (Fvbar v)]
    [∀ v, Algebra (Place.Completion F v) (Fvbar v)]
    [∀ v, Algebra F (Fvbar v)]
    [∀ v, IsScalarTower F (Place.Completion F v) (Fvbar v)]
    (ι : ∀ v : Place F, Fbar →ₐ[F] Fvbar v)
    (K : IntermediateField F Fbar) [Normal F K]
    {θ : Fbar} (hθ_mem_K : θ ∈ K) (hK_eq_θ : IntermediateField.adjoin F ({θ} : Set Fbar) = K)
    {P₀ : (NumberField.RingOfIntegers F)[X]}
    (hP₀_map : P₀.map (algebraMap (NumberField.RingOfIntegers F) F) = minpoly F θ)
    {D : NumberField.RingOfIntegers F} {uR vR : (NumberField.RingOfIntegers F)[X]}
    (hD_bezout : uR * P₀ + vR * P₀.derivative = Polynomial.C D)
    (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    (hD_not_mem : D ∉ w.asIdeal) :
    let R := NumberField.RingOfIntegers F
    let Ov := w.adicCompletionIntegers F
    let θ_v : Fvbar (Sum.inr w) := ι (Sum.inr w) θ
    let Kv : IntermediateField (Place.Completion F (Sum.inr w)) (Fvbar (Sum.inr w)) :=
      IntermediateField.adjoin (Place.Completion F (Sum.inr w)) {θ_v}
    Polynomial.aeval θ_v (P₀.map (algebraMap R F)) = 0 ∧
    (∀ x : Fbar, x ∈ K → ι (Sum.inr w) x ∈ Kv) ∧
    Normal (Place.Completion F (Sum.inr w)) Kv ∧
    IsCoprime
      (P₀.map ((IsLocalRing.residue Ov).comp (algebraMap R Ov)))
      (Polynomial.derivative (P₀.map ((IsLocalRing.residue Ov).comp (algebraMap R Ov)))) := by
  classical
  let R := NumberField.RingOfIntegers F
  let Ov := w.adicCompletionIntegers F
  let θ_v : Fvbar (Sum.inr w) := ι (Sum.inr w) θ
  let Kv : IntermediateField (Place.Completion F (Sum.inr w)) (Fvbar (Sum.inr w)) :=
    IntermediateField.adjoin (Place.Completion F (Sum.inr w)) {θ_v}
  have hθ_root : Polynomial.aeval θ_v (P₀.map (algebraMap R F)) = 0 := by
    rw [hP₀_map, Polynomial.aeval_algHom_apply, minpoly.aeval F θ, map_zero]
  -- Helper: `ι (Sum.inr w)` maps `K` into `Kv`.
  have hι_mem_Kv : ∀ x : Fbar, x ∈ K → ι (Sum.inr w) x ∈ Kv := by
    intro x hx
    have hx' : x ∈ IntermediateField.adjoin F ({θ} : Set Fbar) := hK_eq_θ.symm ▸ hx
    have htop : (IntermediateField.adjoin F ({θ} : Set Fbar)).toSubalgebra =
        Algebra.adjoin F ({θ} : Set Fbar) :=
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsIntegral.isIntegral θ).isAlgebraic
    have hx'' : x ∈ Algebra.adjoin F ({θ} : Set Fbar) := htop ▸ hx'
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx''
    obtain ⟨p, hp⟩ := hx''
    rw [← hp]
    change (ι (Sum.inr w)) (Polynomial.aeval θ p) ∈ Kv
    rw [← Polynomial.aeval_algHom_apply]
    have hmem : Polynomial.aeval θ_v p ∈
        Algebra.adjoin F ({θ_v} : Set (Fvbar (Sum.inr w))) := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩
    have hsub : Algebra.adjoin F ({θ_v} : Set (Fvbar (Sum.inr w))) ≤
        (Kv.restrictScalars F).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ rfl
      exact IntermediateField.subset_adjoin (Place.Completion F (Sum.inr w)) _ rfl
    exact hsub hmem
  -- `Kv` is normal over `F_w` because `K` is normal over `F` so `minpoly F θ` splits in `K`,
  -- hence splits in `Kv`.
  have hKv_norm : Normal (Place.Completion F (Sum.inr w)) Kv := by
    have hP_splits_K : Polynomial.Splits ((minpoly F θ).map (algebraMap F K)) := by
      have hmin : minpoly F (⟨θ, hθ_mem_K⟩ : K) = minpoly F θ :=
        (minpoly.algebraMap_eq K.val.injective ⟨θ, hθ_mem_K⟩).symm
      rw [← hmin]
      exact Normal.splits inferInstance (⟨θ, hθ_mem_K⟩ : K)
    let ιK : K →ₐ[F] Kv :=
      { toFun := fun x => ⟨ι (Sum.inr w) x.1, hι_mem_Kv x.1 x.2⟩
        map_one' := Subtype.ext (map_one (ι (Sum.inr w)))
        map_mul' := fun x y => Subtype.ext (map_mul (ι (Sum.inr w)) x.1 y.1)
        map_zero' := Subtype.ext (map_zero (ι (Sum.inr w)))
        map_add' := fun x y => Subtype.ext (map_add (ι (Sum.inr w)) x.1 y.1)
        commutes' := fun r => Subtype.ext (by
          change ι (Sum.inr w) (algebraMap F Fbar r) = algebraMap F (Fvbar (Sum.inr w)) r
          exact (ι (Sum.inr w)).commutes r) }
    have hP_splits_Kv : Polynomial.Splits
        (((minpoly F θ).map (algebraMap F (Place.Completion F (Sum.inr w)))).map
          (algebraMap (Place.Completion F (Sum.inr w)) Kv)) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq F (Place.Completion F (Sum.inr w)) Kv]
      have hcomp : ιK.toRingHom.comp (algebraMap F K) = algebraMap F Kv := by
        ext x; exact congrArg Subtype.val (ιK.commutes x)
      have := hP_splits_K.map ιK.toRingHom
      rwa [Polynomial.map_map, hcomp] at this
    have hKv_split : Polynomial.IsSplittingField (Place.Completion F (Sum.inr w)) Kv
        ((minpoly F θ).map (algebraMap F (Place.Completion F (Sum.inr w)))) := by
      refine ⟨hP_splits_Kv, ?_⟩
      apply eq_top_iff.mpr
      have hθ_aeval_Kv : Polynomial.aeval
          (⟨θ_v, IntermediateField.subset_adjoin _ _ rfl⟩ : Kv)
          ((minpoly F θ).map (algebraMap F (Place.Completion F (Sum.inr w)))) = 0 := by
        apply Subtype.ext
        change Kv.val (Polynomial.aeval (⟨θ_v, IntermediateField.subset_adjoin _ _ rfl⟩ : Kv)
          ((minpoly F θ).map (algebraMap F (Place.Completion F (Sum.inr w))))) = 0
        rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_map_algebraMap, ← hP₀_map]
        exact hθ_root
      have hθ_in_rs : (⟨θ_v, IntermediateField.subset_adjoin _ _ rfl⟩ : Kv) ∈
          ((minpoly F θ).map (algebraMap F (Place.Completion F (Sum.inr w)))).rootSet Kv := by
        rw [Polynomial.mem_rootSet_of_ne
          (Polynomial.map_monic_ne_zero (minpoly.monic (Algebra.IsIntegral.isIntegral θ)))]
        exact hθ_aeval_Kv
      have hle_sub : Algebra.adjoin (Place.Completion F (Sum.inr w))
          ({(⟨θ_v, IntermediateField.subset_adjoin _ _ rfl⟩ : Kv)} : Set Kv) ≤
          Algebra.adjoin (Place.Completion F (Sum.inr w))
            (((minpoly F θ).map (algebraMap F (Place.Completion F (Sum.inr w)))).rootSet Kv) :=
        Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hθ_in_rs)
      have htop_θ : Algebra.adjoin (Place.Completion F (Sum.inr w))
          ({(⟨θ_v, IntermediateField.subset_adjoin _ _ rfl⟩ : Kv)} : Set Kv) = ⊤ := by
        apply eq_top_iff.mpr
        intro x _
        have hx_int : IsIntegral (Place.Completion F (Sum.inr w)) θ_v :=
          ⟨(minpoly F θ).map (algebraMap F (Place.Completion F (Sum.inr w))),
            (minpoly.monic (Algebra.IsIntegral.isIntegral θ)).map _,
            by
              rw [← Polynomial.aeval_def, Polynomial.aeval_map_algebraMap, ← hP₀_map]
              exact hθ_root⟩
        have htop_bar : Kv.toSubalgebra =
            Algebra.adjoin (Place.Completion F (Sum.inr w)) ({θ_v} : Set (Fvbar (Sum.inr w))) :=
          IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hx_int.isAlgebraic
        have hx_mem : (x : Fvbar (Sum.inr w)) ∈
            Algebra.adjoin (Place.Completion F (Sum.inr w)) ({θ_v} : Set (Fvbar (Sum.inr w))) :=
          htop_bar ▸ x.2
        rw [Algebra.adjoin_singleton_eq_range_aeval] at hx_mem ⊢
        obtain ⟨p, hp⟩ := hx_mem
        refine ⟨p, Subtype.ext ?_⟩
        change Kv.val (Polynomial.aeval (⟨θ_v, IntermediateField.subset_adjoin _ _ rfl⟩ : Kv) p) =
          (x : Fvbar (Sum.inr w))
        rw [← Polynomial.aeval_algHom_apply]
        exact hp
      rw [← htop_θ]
      exact hle_sub
    exact Normal.of_isSplittingField
      ((minpoly F θ).map (algebraMap F (Place.Completion F (Sum.inr w))))
  -- `P₀` has separable reduction mod `w` because `D ∉ w.asIdeal`.
  have hP₀_sep : IsCoprime
      (P₀.map ((IsLocalRing.residue Ov).comp (algebraMap R Ov)))
      (Polynomial.derivative (P₀.map ((IsLocalRing.residue Ov).comp (algebraMap R Ov)))) := by
    let φ := (IsLocalRing.residue Ov).comp (algebraMap R Ov)
    have hD_unit : IsUnit (φ D) := by
      refine IsUnit.mk0 _ ?_
      rw [RingHom.comp_apply, ne_eq, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, not_not,
        IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
      change Valued.v (algebraMap R (w.adicCompletion F) D) = 1
      rw [IsScalarTower.algebraMap_apply R F (w.adicCompletion F),
        IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply, w.valuedAdicCompletion_eq_valuation',
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact w.intValuation_eq_one_iff.mpr hD_not_mem
    obtain ⟨uD, huD⟩ := hD_unit.exists_left_inv
    refine ⟨Polynomial.C uD * uR.map φ, Polynomial.C uD * vR.map φ, ?_⟩
    have hmap := congrArg (Polynomial.map φ) hD_bezout
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map] at hmap
    calc
      Polynomial.C uD * uR.map φ * P₀.map φ +
          Polynomial.C uD * vR.map φ * (P₀.map φ).derivative =
        Polynomial.C uD * (uR.map φ * P₀.map φ + vR.map φ * (P₀.map φ).derivative) := by ring
      _ = Polynomial.C uD * Polynomial.C (φ D) := by rw [hmap]
      _ = 1 := by rw [← Polynomial.C_mul, huD, map_one]
  exact ⟨hθ_root, hι_mem_Kv, hKv_norm, hP₀_sep⟩

private lemma local_coboundary_at_unramified_place
    {F : Type} [Field F] [NumberField F]
    (B : FiniteAbelianGroupScheme F)
    {Fbar : Type} [Field Fbar] [Algebra F Fbar] [IsAlgClosure F Fbar]
    (Fvbar : Place F → Type)
    [∀ v, Field (Fvbar v)]
    [∀ v, Algebra (Place.Completion F v) (Fvbar v)]
    [∀ v, Algebra F (Fvbar v)]
    [∀ v, IsScalarTower F (Place.Completion F v) (Fvbar v)]
    [∀ v, IsAlgClosure (Place.Completion F v) (Fvbar v)]
    (ι : ∀ v : Place F, Fbar →ₐ[F] Fvbar v)
    (c : ContCocycle2 (Fbar ≃ₐ[F] Fbar) (B.Points (Abar F Fbar))
      (galoisActionAbar F Fbar B))
    (K : IntermediateField F Fbar)
    (hc_inv : ∀ g₁ g₂ n₁ n₂ : Fbar ≃ₐ[F] Fbar,
      n₁ ∈ K.fixingSubgroup → n₂ ∈ K.fixingSubgroup →
      c.toFun (g₁ * n₁, g₂ * n₂) = c.toFun (g₁, g₂))
    (hc_range : ∀ (g₁ g₂ : Fbar ≃ₐ[F] Fbar) (x : B.R),
      c.toFun (g₁, g₂) x ∈ Set.range (Algebra.TensorProduct.map
        (AlgHom.id F (NumberField.AdeleRing (NumberField.RingOfIntegers F) F)) K.val))
    {θ : Fbar}
    {P₀ : (NumberField.RingOfIntegers F)[X]} (hP₀_monic : P₀.Monic) (hP₀_deg : 0 < P₀.natDegree)
    (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    (hθ_root : Polynomial.aeval (ι (Sum.inr w) θ)
      (P₀.map (algebraMap (NumberField.RingOfIntegers F) F)) = 0)
    (hι_mem_Kv : ∀ x : Fbar, x ∈ K →
      ι (Sum.inr w) x ∈ IntermediateField.adjoin (Place.Completion F (Sum.inr w)) {ι (Sum.inr w) θ})
    (hKv_norm : Normal (Place.Completion F (Sum.inr w))
      (IntermediateField.adjoin (Place.Completion F (Sum.inr w)) ({ι (Sum.inr w) θ} : Set _)))
    (hP₀_sep : IsCoprime
      (P₀.map ((IsLocalRing.residue (w.adicCompletionIntegers F)).comp
        (algebraMap (NumberField.RingOfIntegers F) (w.adicCompletionIntegers F))))
      (Polynomial.derivative (P₀.map ((IsLocalRing.residue (w.adicCompletionIntegers F)).comp
        (algebraMap (NumberField.RingOfIntegers F) (w.adicCompletionIntegers F)))))) :
    IsContCoboundary2 (Fvbar (Sum.inr w) ≃ₐ[Place.Completion F (Sum.inr w)] Fvbar (Sum.inr w))
      (B.Points (Fvbar (Sum.inr w))) (galoisActionLocal F B (Sum.inr w) (Fvbar (Sum.inr w)))
      (locCocycleFun F Fbar B (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) c) := by
  classical
  let θ_v : Fvbar (Sum.inr w) := ι (Sum.inr w) θ
  let Kv : IntermediateField (Place.Completion F (Sum.inr w)) (Fvbar (Sum.inr w)) :=
    IntermediateField.adjoin (Place.Completion F (Sum.inr w)) {θ_v}
  -- Apply Section 6 to get the cyclic unramified extension `Lv / F_w` containing `Kv`.
  have hfin_B : Finite (B.Points (Fvbar (Sum.inr w))) :=
    finite_points_of_field B (Fvbar (Sum.inr w))
  let m := Nat.card (B.Points (Fvbar (Sum.inr w)))
  have hm_pos : 0 < m := Nat.card_pos
  let _ : Algebra (w.adicCompletion F) (Fvbar (Sum.inr w)) :=
    (inferInstance : Algebra (Place.Completion F (Sum.inr w)) (Fvbar (Sum.inr w)))
  have _ : IsScalarTower F (w.adicCompletion F) (Fvbar (Sum.inr w)) :=
    (inferInstance : IsScalarTower F (Place.Completion F (Sum.inr w)) (Fvbar (Sum.inr w)))
  have _ : IsAlgClosure (w.adicCompletion F) (Fvbar (Sum.inr w)) :=
    (inferInstance : IsAlgClosure (Place.Completion F (Sum.inr w)) (Fvbar (Sum.inr w)))
  obtain ⟨Lv, d₀, hd₀_pos, hLv_fin, hLv_norm, hKv_le_Lv, σ, hσ_gen, hord_σ, hσ_d0_fix⟩ :=
    local_unramified_cyclic_extension w (Fvbar (Sum.inr w)) P₀ hP₀_monic hP₀_deg hP₀_sep
      θ_v hθ_root m hm_pos
  have : Normal (Place.Completion F (Sum.inr w)) Kv := hKv_norm
  have : FiniteDimensional (Place.Completion F (Sum.inr w)) Lv := hLv_fin
  have : Normal (Place.Completion F (Sum.inr w)) Lv := hLv_norm
  have : FiniteDimensional (Place.Completion F (Sum.inr w)) Kv :=
    Module.Finite.of_injective (IntermediateField.inclusion hKv_le_Lv).toLinearMap
      (IntermediateField.inclusion hKv_le_Lv).injective
  -- Restrict `Gal(Lv / F_w) →* Gal(Kv / F_w)` via `AlgEquiv.restrictNormalHom`.
  let _ : Algebra Kv Lv := (IntermediateField.inclusion hKv_le_Lv).toRingHom.toAlgebra
  have _ : IsScalarTower (Place.Completion F (Sum.inr w)) Kv Lv :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : IsScalarTower Kv Lv (Fvbar (Sum.inr w)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let resLK : (Lv ≃ₐ[Place.Completion F (Sum.inr w)] Lv) →*
      (Kv ≃ₐ[Place.Completion F (Sum.inr w)] Kv) :=
    AlgEquiv.restrictNormalHom (F := Place.Completion F (Sum.inr w)) (K₁ := Lv) Kv
  have hres_d0 : resLK (σ ^ d₀) = 1 := by
    apply AlgEquiv.ext; intro x
    apply Subtype.ext
    have hcomm := congrArg Subtype.val (AlgEquiv.restrictNormal_commutes (σ ^ d₀) Kv x)
    change ((IntermediateField.inclusion hKv_le_Lv) (resLK (σ ^ d₀) x) : Fvbar (Sum.inr w)) =
      (x : Fvbar (Sum.inr w))
    rw [show ((IntermediateField.inclusion hKv_le_Lv) (resLK (σ ^ d₀) x) : Fvbar (Sum.inr w)) =
      ((σ ^ d₀) ⟨x.1, hKv_le_Lv x.2⟩ : Fvbar (Sum.inr w)) from hcomm]
    exact congrArg Subtype.val (hσ_d0_fix ⟨x.1, hKv_le_Lv x.2⟩ x.2)
  let σK : Kv ≃ₐ[Place.Completion F (Sum.inr w)] Kv := resLK σ
  let d := orderOf σK
  have hd_pos : 0 < d := orderOf_pos σK
  have hd_dvd_d0 : d ∣ d₀ := by
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [← map_pow, hres_d0]
  obtain ⟨t, ht_eq⟩ := hd_dvd_d0
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, mul_zero] at ht_eq
    omega
  let k := t * m
  have hk_pos : 0 < k := Nat.mul_pos ht_pos hm_pos
  have hdk_eq : d * k = d₀ * m := by
    dsimp only [k]
    rw [ht_eq]; ring
  have hσ_dk : σ ^ (d * k) = 1 := by
    rw [hdk_eq, ← hord_σ, pow_orderOf_eq_one]
  have : NeZero d := ⟨hd_pos.ne'⟩
  have : NeZero (d * k) := ⟨(Nat.mul_pos hd_pos hk_pos).ne'⟩
  have hσK_pow_val : ∀ i j : ZMod d, σK ^ (i + j).val = σK ^ i.val * σK ^ j.val := by
    intro i j
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.div_add_mod (i.val + j.val) d]
    rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
  have hσ_pow_val : ∀ i j : ZMod (d * k), σ ^ (i + j).val = σ ^ i.val * σ ^ j.val := by
    intro i j
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.div_add_mod (i.val + j.val) (d * k)]
    rw [pow_add, pow_mul, hσ_dk, one_pow, one_mul]
  have hσ_bij : Function.Bijective (fun i : ZMod (d * k) => σ ^ i.val) := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have h1 : σ ^ i.val = σ ^ j.val := hij
      have hi : i.val < orderOf σ := hord_σ.symm ▸ (hdk_eq ▸ i.val_lt)
      have hj : j.val < orderOf σ := hord_σ.symm ▸ (hdk_eq ▸ j.val_lt)
      have hmod := pow_inj_mod.mp h1
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
      exact ZMod.val_injective (d * k) hmod
    · intro τ
      obtain ⟨n, rfl⟩ := hσ_gen τ
      refine ⟨(n : ZMod (d * k)), ?_⟩
      dsimp only
      rw [ZMod.val_natCast]
      conv_rhs => rw [← Nat.div_add_mod n (d * k)]
      rw [pow_add, pow_mul, hσ_dk, one_pow, one_mul]
  let eL : ZMod (d * k) ≃ (Lv ≃ₐ[Place.Completion F (Sum.inr w)] Lv) :=
    Equiv.ofBijective _ hσ_bij
  let Gv := Fvbar (Sum.inr w) ≃ₐ[Place.Completion F (Sum.inr w)] Fvbar (Sum.inr w)
  let resFvK : Gv →* (Kv ≃ₐ[Place.Completion F (Sum.inr w)] Kv) :=
    AlgEquiv.restrictNormalHom (F := Place.Completion F (Sum.inr w))
      (K₁ := Fvbar (Sum.inr w)) Kv
  let resFvL : Gv →* (Lv ≃ₐ[Place.Completion F (Sum.inr w)] Lv) :=
    AlgEquiv.restrictNormalHom (F := Place.Completion F (Sum.inr w))
      (K₁ := Fvbar (Sum.inr w)) Lv
  have hresFvK_surj : Function.Surjective resFvK :=
    AlgEquiv.restrictNormalHom_surjective (F := Place.Completion F (Sum.inr w))
      (K₁ := Kv) (E := Fvbar (Sum.inr w))
  have hres_comp : ∀ g : Gv, resLK (resFvL g) = resFvK g := fun g =>
    (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply Kv Lv g).symm
  -- Key invariance: `locCocycleFun` depends ONLY on `resFvK g₁` and `resFvK g₂`!
  have hloc_inv : ∀ g₁ g₂ g₁' g₂' : Gv,
      resFvK g₁ = resFvK g₁' → resFvK g₂ = resFvK g₂' →
      locCocycleFun F Fbar B (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) c (g₁, g₂) =
      locCocycleFun F Fbar B (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) c (g₁', g₂') := by
    intro g₁ g₂ g₁' g₂' h1 h2
    dsimp only [locCocycleFun]
    congr 1
    have hn : ∀ a b : Gv, resFvK a = resFvK b →
        (resLocalGal F Fbar (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) b)⁻¹ *
          resLocalGal F Fbar (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) a ∈
          K.fixingSubgroup := by
      intro a b hab
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      rw [← map_inv, ← map_mul]
      apply (ι (Sum.inr w)).injective
      let _ : Algebra Fbar (Fvbar (Sum.inr w)) := (ι (Sum.inr w)).toRingHom.toAlgebra
      let _ : IsScalarTower F Fbar (Fvbar (Sum.inr w)) :=
        IsScalarTower.of_algebraMap_eq (fun r => ((ι (Sum.inr w)).commutes r).symm)
      have hcomm := AlgEquiv.restrictNormal_commutes ((b⁻¹ * a).restrictScalars F) Fbar x
      change (ι (Sum.inr w))
        (resLocalGal F Fbar (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) (b⁻¹ * a) x) = _
      rw [show (ι (Sum.inr w))
          (resLocalGal F Fbar (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) (b⁻¹ * a) x) =
          (b⁻¹ * a) (ι (Sum.inr w) x) from hcomm]
      have hx_Kv : ι (Sum.inr w) x ∈ Kv := hι_mem_Kv x hx
      have hfix_ba : resFvK (b⁻¹ * a) = 1 := by
        rw [map_mul, map_inv, hab, inv_mul_cancel]
      have hcomm2 := AlgEquiv.restrictNormal_commutes (b⁻¹ * a) Kv ⟨ι (Sum.inr w) x, hx_Kv⟩
      change (b⁻¹ * a) (algebraMap Kv (Fvbar (Sum.inr w)) ⟨ι (Sum.inr w) x, hx_Kv⟩) =
        ι (Sum.inr w) x
      rw [← hcomm2]
      exact congrArg
        (fun τ : Kv ≃ₐ[Place.Completion F (Sum.inr w)] Kv =>
          (τ ⟨ι (Sum.inr w) x, hx_Kv⟩ : Fvbar (Sum.inr w))) hfix_ba
    have heq1 : resLocalGal F Fbar (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) g₁ =
        resLocalGal F Fbar (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) g₁' *
        ((resLocalGal F Fbar (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) g₁')⁻¹ *
         resLocalGal F Fbar (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) g₁) := by group
    have heq2 : resLocalGal F Fbar (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) g₂ =
        resLocalGal F Fbar (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) g₂' *
        ((resLocalGal F Fbar (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) g₂')⁻¹ *
         resLocalGal F Fbar (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) g₂) := by group
    rw [heq1, heq2]
    exact hc_inv _ _ _ _ (hn g₁ g₁' h1) (hn g₂ g₂' h2)
  -- Every value of `locCocycleFun` lies in `M_sub`.
  let M_sub : Subgroup (B.Points (Fvbar (Sum.inr w))) :=
    { carrier := {φ | ∀ x : B.R, φ x ∈ Kv}
      mul_mem' := by
        intro f g hf hg x
        let fK : B.Points Kv := AlgHom.codRestrict f (Kv.restrictScalars F).toSubalgebra hf
        let gK : B.Points Kv := AlgHom.codRestrict g (Kv.restrictScalars F).toSubalgebra hg
        have hmf : B.mapPoints (Kv.val.restrictScalars F) fK = f := AlgHom.ext fun _ => rfl
        have hmg : B.mapPoints (Kv.val.restrictScalars F) gK = g := AlgHom.ext fun _ => rfl
        have heq : B.mapPoints (Kv.val.restrictScalars F) (fK * gK) = f * g := by
          rw [map_mul, hmf, hmg]
        rw [← heq]
        exact ((fK * gK) x).2
      one_mem' := by
        intro x
        have heq : B.mapPoints (Kv.val.restrictScalars F) 1 = (1 : B.Points (Fvbar (Sum.inr w))) :=
          map_one _
        rw [← heq]
        exact ((1 : B.Points Kv) x).2
      inv_mem' := by
        intro f hf x
        let fK : B.Points Kv := AlgHom.codRestrict f (Kv.restrictScalars F).toSubalgebra hf
        have hmf : B.mapPoints (Kv.val.restrictScalars F) fK = f := AlgHom.ext fun _ => rfl
        have heq : B.mapPoints (Kv.val.restrictScalars F) fK⁻¹ = f⁻¹ := by
          rw [map_inv, hmf]
        rw [← heq]
        exact (fK⁻¹ x).2 }
  have hloc_mem_M : ∀ g₁ g₂ : Gv,
      locCocycleFun F Fbar B (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) c (g₁, g₂) ∈
        M_sub := by
    intro g₁ g₂ x
    obtain ⟨u, hu⟩ := hc_range
      (resLocalGal F Fbar (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) g₁)
      (resLocalGal F Fbar (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) g₂) x
    change locAlgHom F Fbar (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) (c.toFun _ x) ∈ Kv
    rw [← hu]
    clear hu
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a y =>
      have h1 : locAlgHom F Fbar (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w))
          (Algebra.TensorProduct.map
            (AlgHom.id F (NumberField.AdeleRing (NumberField.RingOfIntegers F) F)) K.val
            (a ⊗ₜ[F] y)) =
          algebraMap (Place.Completion F (Sum.inr w)) (Fvbar (Sum.inr w))
            (adeleProj F (Sum.inr w) a) * ι (Sum.inr w) y.1 := rfl
      rw [h1]
      exact Kv.mul_mem (Kv.algebraMap_mem _) (hι_mem_Kv y.1 y.2)
    | add u₁ u₂ ih₁ ih₂ =>
      rw [map_add, map_add]
      exact Kv.add_mem ih₁ ih₂
  obtain ⟨gσ, hgσ⟩ := hresFvK_surj σK
  have hact_M : ∀ (g : Gv) (φ : B.Points (Fvbar (Sum.inr w))), φ ∈ M_sub →
      galoisActionLocal F B (Sum.inr w) (Fvbar (Sum.inr w)) g φ ∈ M_sub := by
    intro g φ hφ x
    have hcomm := AlgEquiv.restrictNormal_commutes g Kv ⟨φ x, hφ x⟩
    change g (algebraMap Kv (Fvbar (Sum.inr w)) ⟨φ x, hφ x⟩) ∈ Kv
    rw [← hcomm]
    exact (resFvK g ⟨φ x, hφ x⟩).2
  have hact_eq : ∀ (g g' : Gv) (φ : B.Points (Fvbar (Sum.inr w))), φ ∈ M_sub →
      resFvK g = resFvK g' →
      galoisActionLocal F B (Sum.inr w) (Fvbar (Sum.inr w)) g φ =
      galoisActionLocal F B (Sum.inr w) (Fvbar (Sum.inr w)) g' φ := by
    intro g g' φ hφ hgg'
    apply AlgHom.ext; intro x
    have h1 := AlgEquiv.restrictNormal_commutes g Kv ⟨φ x, hφ x⟩
    have h2 := AlgEquiv.restrictNormal_commutes g' Kv ⟨φ x, hφ x⟩
    change g (algebraMap Kv (Fvbar (Sum.inr w)) ⟨φ x, hφ x⟩) =
      g' (algebraMap Kv (Fvbar (Sum.inr w)) ⟨φ x, hφ x⟩)
    rw [← h1, ← h2]
    exact congrArg
      (fun τ : Kv ≃ₐ[Place.Completion F (Sum.inr w)] Kv =>
        (τ ⟨φ x, hφ x⟩ : Fvbar (Sum.inr w))) hgg'
  let α_M : MulAut M_sub :=
    { toFun := fun φ => ⟨galoisActionLocal F B (Sum.inr w) (Fvbar (Sum.inr w)) gσ φ.1,
        hact_M gσ φ.1 φ.2⟩
      invFun := fun φ => ⟨galoisActionLocal F B (Sum.inr w) (Fvbar (Sum.inr w)) gσ⁻¹ φ.1,
        hact_M gσ⁻¹ φ.1 φ.2⟩
      left_inv := fun φ => Subtype.ext (by simp)
      right_inv := fun φ => Subtype.ext (by simp)
      map_mul' := fun φ₁ φ₂ => Subtype.ext (map_mul _ _ _) }
  have hα_M_pow : ∀ (n : ℕ) (φ : M_sub),
      ((α_M ^ n) φ).1 = galoisActionLocal F B (Sum.inr w) (Fvbar (Sum.inr w)) (gσ ^ n) φ.1 := by
    intro n
    induction n with
    | zero => intro φ; simp
    | succ n ih =>
      intro φ
      rw [pow_succ', MulAut.mul_apply, pow_succ', map_mul, MulAut.mul_apply]
      exact congrArg (galoisActionLocal F B (Sum.inr w) (Fvbar (Sum.inr w)) gσ) (ih φ)
  have hα_M_d : α_M ^ d = 1 := by
    apply MulEquiv.ext; intro φ; apply Subtype.ext
    rw [hα_M_pow]
    have hres_d : resFvK (gσ ^ d) = resFvK 1 := by
      rw [map_pow, hgσ, map_one, pow_orderOf_eq_one]
    simpa using hact_eq (gσ ^ d) 1 φ.1 φ.2 hres_d
  -- Define the finite 2-cocycle `cK : ZMod d × ZMod d → M_sub`.
  let cK : ZMod d × ZMod d → M_sub := fun p =>
    ⟨locCocycleFun F Fbar B (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) c
      (gσ ^ p.1.val, gσ ^ p.2.val), hloc_mem_M _ _⟩
  have hcK_coc : ∀ i j l : ZMod d,
      (α_M ^ i.val) (cK (j, l)) * cK (i, j + l) = cK (i + j, l) * cK (i, j) := by
    intro i j l
    apply Subtype.ext
    change ((α_M ^ i.val) (cK (j, l))).1 * (cK (i, j + l)).1 = (cK (i + j, l)).1 * (cK (i, j)).1
    rw [hα_M_pow]
    have hloc_coc : ∀ a₁ a₂ a₃ : Gv,
        galoisActionLocal F B (Sum.inr w) (Fvbar (Sum.inr w)) a₁
          (locCocycleFun F Fbar B (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) c (a₂, a₃)) *
        locCocycleFun F Fbar B (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) c (a₁, a₂ * a₃) =
        locCocycleFun F Fbar B (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) c (a₁ * a₂, a₃) *
        locCocycleFun F Fbar B (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) c (a₁, a₂) := by
      intro a₁ a₂ a₃
      let locB := B.mapPoints (locAlgHom F Fbar (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)))
      let r := resLocalGal F Fbar (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w))
      have heq := congrArg locB (c.cocycle (r a₁) (r a₂) (r a₃))
      rw [map_mul, map_mul] at heq
      have hcomm_act : ∀ φ : B.Points (Abar F Fbar),
          locB (galoisActionAbar F Fbar B (r a₁) φ) =
          galoisActionLocal F B (Sum.inr w) (Fvbar (Sum.inr w)) a₁ (locB φ) := by
        intro φ
        apply AlgHom.ext; intro x
        have h := locAlgHom_equivariant (Sum.inr w) (Fvbar (Sum.inr w)) (ι (Sum.inr w)) a₁
        exact (DFunLike.congr_fun h (φ x)).symm
      rw [hcomm_act] at heq
      simpa [locCocycleFun, locB, r, map_mul] using heq
    have h1 := hloc_coc (gσ ^ i.val) (gσ ^ j.val) (gσ ^ l.val)
    have hres_jl : resFvK (gσ ^ j.val * gσ ^ l.val) = resFvK (gσ ^ (j + l).val) := by
      rw [map_mul, map_pow, map_pow, map_pow, hgσ, ← hσK_pow_val]
    have hres_ij : resFvK (gσ ^ i.val * gσ ^ j.val) = resFvK (gσ ^ (i + j).val) := by
      rw [map_mul, map_pow, map_pow, map_pow, hgσ, ← hσK_pow_val]
    have h2 := hloc_inv (gσ ^ i.val) (gσ ^ j.val * gσ ^ l.val) (gσ ^ i.val) (gσ ^ (j + l).val)
      rfl hres_jl
    have h3 := hloc_inv (gσ ^ i.val * gσ ^ j.val) (gσ ^ l.val) (gσ ^ (i + j).val) (gσ ^ l.val)
      hres_ij rfl
    dsimp only [cK]
    rw [← h2, ← h3]
    exact h1
  have hM_exp : ∀ x : M_sub, x ^ k = 1 := by
    intro x
    apply Subtype.ext
    change x.1 ^ (t * m) = 1
    rw [mul_comm, pow_mul]
    have _ : Fintype (B.Points (Fvbar (Sum.inr w))) := Fintype.ofFinite _
    have hm_eq : m = Fintype.card (B.Points (Fvbar (Sum.inr w))) :=
      Nat.card_eq_fintype_card
    rw [hm_eq, pow_card_eq_one, one_pow]
  -- Apply Section 1!
  obtain ⟨fZ, hfZ⟩ := cyclic_inflation_coboundary hd_pos hk_pos hM_exp α_M hα_M_d cK hcK_coc
  -- Pull back `fZ` along `eL.symm ∘ resFvL : Gv → ZMod (d * k)`!
  let f : Gv → B.Points (Fvbar (Sum.inr w)) := fun g => (fZ (eL.symm (resFvL g))).1
  refine ⟨f, ?_, ?_⟩
  · -- Continuity of `f` (discrete `⊥`): constant on cosets of open `Lv.fixingSubgroup`.
    let _ : TopologicalSpace (B.Points (Fvbar (Sum.inr w))) := ⊥
    rw [continuous_def]
    intro s _
    rw [isOpen_iff_forall_mem_open]
    intro g hg
    refine ⟨(fun x => g * x) '' (Lv.fixingSubgroup : Set Gv), ?_, ?_,
      ⟨1, Lv.fixingSubgroup.one_mem, mul_one g⟩⟩
    · rintro _ ⟨h, hh, rfl⟩
      have hres_h : resFvL h = 1 := by
        apply AlgEquiv.ext; intro y; apply Subtype.ext
        rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hh
        have hcomm := AlgEquiv.restrictNormal_commutes h Lv y
        change (resFvL h y : Fvbar (Sum.inr w)) = y.1
        rw [show (resFvL h y : Fvbar (Sum.inr w)) = h y.1 from hcomm]
        exact hh y.1 y.2
      have hres_gh : resFvL (g * h) = resFvL g := by
        rw [resFvL.map_mul, hres_h, mul_one]
      have hfg : f (g * h) = f g :=
        congrArg (fun τ => (fZ (eL.symm τ)).1) hres_gh
      change f (g * h) ∈ s
      rwa [hfg]
    · exact (Homeomorph.mulLeft g).isOpenMap _ (IntermediateField.fixingSubgroup_isOpen Lv)
  · -- Coboundary identity!
    intro g₁ g₂
    let i₁ : ZMod (d * k) := eL.symm (resFvL g₁)
    let i₂ : ZMod (d * k) := eL.symm (resFvL g₂)
    have hi₁ : σ ^ i₁.val = resFvL g₁ := eL.apply_symm_apply (resFvL g₁)
    have hi₂ : σ ^ i₂.val = resFvL g₂ := eL.apply_symm_apply (resFvL g₂)
    have hi₁₂ : eL.symm (resFvL (g₁ * g₂)) = i₁ + i₂ := by
      apply eL.injective
      rw [eL.apply_symm_apply, map_mul]
      change resFvL g₁ * resFvL g₂ = σ ^ (i₁ + i₂).val
      rw [hσ_pow_val, hi₁, hi₂]
    let cast := ZMod.castHom (dvd_mul_right d k) (ZMod d)
    have hcast_val : ∀ i : ZMod (d * k), (cast i).val = i.val % d := by
      intro i
      have hi_eq : cast i = ((i.val : ℕ) : ZMod d) := by
        rw [← map_natCast cast i.val, ZMod.natCast_zmod_val]
      rw [hi_eq, ZMod.val_natCast]
    have hresLK_pow : ∀ n : ℕ, resLK (σ ^ n) = σK ^ n := by
      intro n
      induction n with
      | zero => exact resLK.map_one
      | succ n ih =>
        exact (congrArg resLK (pow_succ σ n)).trans
          ((resLK.map_mul (σ ^ n) σ).trans ((congrArg (· * σK) ih).trans (pow_succ σK n).symm))
    have hres_cast : ∀ (g : Gv) (i : ZMod (d * k)), σ ^ i.val = resFvL g →
        resFvK g = resFvK (gσ ^ (cast i).val) := by
      intro g i hi
      have hstep1 : resFvK g = resLK (resFvL g) := (hres_comp g).symm
      have hstep2 : resLK (resFvL g) = resLK (σ ^ i.val) := congrArg resLK hi.symm
      have hstep3 : resLK (σ ^ i.val) = σK ^ i.val := hresLK_pow i.val
      have hstep4 : σK ^ i.val = σK ^ (i.val % d) := by
        have hdiv : d * (i.val / d) + i.val % d = i.val := Nat.div_add_mod i.val d
        have hσK_d : σK ^ d = 1 := pow_orderOf_eq_one σK
        calc
          σK ^ i.val = σK ^ (d * (i.val / d) + i.val % d) :=
            congrArg (fun n => σK ^ n) hdiv.symm
          _ = σK ^ (d * (i.val / d)) * σK ^ (i.val % d) := pow_add σK _ _
          _ = (σK ^ d) ^ (i.val / d) * σK ^ (i.val % d) :=
            congrArg (· * σK ^ (i.val % d)) (pow_mul σK d (i.val / d))
          _ = (1 : Kv ≃ₐ[Place.Completion F (Sum.inr w)] Kv) ^ (i.val / d) * σK ^ (i.val % d) :=
            congrArg (fun τ => τ ^ (i.val / d) * σK ^ (i.val % d)) hσK_d
          _ = σK ^ (i.val % d) :=
            (congrArg (· * σK ^ (i.val % d)) (one_pow (i.val / d))).trans
              (one_mul (σK ^ (i.val % d)))
      have hstep5 : σK ^ (i.val % d) = σK ^ (cast i).val :=
        congrArg (fun n => σK ^ n) (hcast_val i).symm
      have hstep6 : resFvK (gσ ^ (cast i).val) = σK ^ (cast i).val :=
        (resFvK.map_pow gσ (cast i).val).trans (congrArg (fun τ => τ ^ (cast i).val) hgσ)
      exact (((hstep1.trans hstep2).trans hstep3).trans hstep4).trans (hstep5.trans hstep6.symm)
    have h1 := congrArg Subtype.val (hfZ i₁ i₂)
    change (cK (cast i₁, cast i₂)).1 =
      ((α_M ^ (cast i₁).val) (fZ i₂)).1 * (fZ (i₁ + i₂)).1⁻¹ * (fZ i₁).1 at h1
    rw [hα_M_pow] at h1
    have hLHS := hloc_inv g₁ g₂ (gσ ^ (cast i₁).val) (gσ ^ (cast i₂).val)
      (hres_cast g₁ i₁ hi₁) (hres_cast g₂ i₂ hi₂)
    have hACT := hact_eq g₁ (gσ ^ (cast i₁).val) (fZ i₂).1 (fZ i₂).2 (hres_cast g₁ i₁ hi₁)
    dsimp only [cK] at h1
    rw [hLHS, h1, ← hACT]
    dsimp only [f]
    rw [hi₁₂]

theorem main_proof :
    ∀ (F : Type) [Field F] [NumberField F]
      (B : FiniteAbelianGroupScheme F)
      (Fbar : Type) [Field Fbar] [Algebra F Fbar] [IsAlgClosure F Fbar]
      (Fvbar : Place F → Type)
      [∀ v, Field (Fvbar v)]
      [∀ v, Algebra (Place.Completion F v) (Fvbar v)]
      [∀ v, Algebra F (Fvbar v)]
      [∀ v, IsScalarTower F (Place.Completion F v) (Fvbar v)]
      [∀ v, IsAlgClosure (Place.Completion F v) (Fvbar v)]
      (ι : ∀ v : Place F, Fbar →ₐ[F] Fvbar v)
      (c : ContCocycle2 (Fbar ≃ₐ[F] Fbar) (B.Points (Abar F Fbar))
        (galoisActionAbar F Fbar B)),
      Set.Finite {v : Place F |
        ¬ IsContCoboundary2 (Fvbar v ≃ₐ[Place.Completion F v] Fvbar v)
            (B.Points (Fvbar v)) (galoisActionLocal F B v (Fvbar v))
            (locCocycleFun F Fbar B v (Fvbar v) (ι v) c)} := by
  intro F _ _ B Fbar _ _ _ Fvbar _ _ _ _ _ ι c
  classical
  obtain ⟨K, hK_fin, hK_norm, hc_inv, hc_range⟩ := exists_finite_galois_descent B c
  have : FiniteDimensional F K := hK_fin
  have : Normal F K := hK_norm
  obtain ⟨θ, P₀, D, uR, vR, hθ_mem_K, hK_eq_θ, hP₀_monic, hP₀_map, hP₀_deg, hD_ne, hD_bezout⟩ :=
    primitive_integral_generator_bezout K
  let R := NumberField.RingOfIntegers F
  let bad : Set (Place F) :=
    Set.range Sum.inl ∪ (Sum.inr '' {v : IsDedekindDomain.HeightOneSpectrum R | D ∈ v.asIdeal})
  have hbad_fin : bad.Finite := by
    refine Set.Finite.union (Set.finite_range Sum.inl) ?_
    refine Set.Finite.image Sum.inr ?_
    have hI_ne : (Ideal.span {D} : Ideal R) ≠ 0 := by
      intro h0
      exact hD_ne (Ideal.span_singleton_eq_bot.mp h0)
    have hfin := Ideal.finite_factors hI_ne
    refine hfin.subset fun v hv => ?_
    exact Ideal.dvd_span_singleton.mpr hv
  refine hbad_fin.subset ?_
  intro v hv_bad
  by_contra hv_not_bad
  have hv_not_inl : v ∉ Set.range Sum.inl := fun h => hv_not_bad (Or.inl h)
  cases v with
  | inl w => exact hv_not_inl ⟨w, rfl⟩
  | inr w =>
    have hD_not_mem : D ∉ w.asIdeal := fun h => hv_not_bad (Or.inr ⟨w, h, rfl⟩)
    apply hv_bad
    obtain ⟨hθ_root, hι_mem_Kv, hKv_norm, hP₀_sep⟩ :=
      local_Kv_normal_and_sep Fvbar ι K hθ_mem_K hK_eq_θ hP₀_map hD_bezout w hD_not_mem
    exact local_coboundary_at_unramified_place B Fvbar ι c K hc_inv hc_range
      hP₀_monic hP₀_deg w hθ_root hι_mem_Kv hKv_norm hP₀_sep

end OMA.P_mo_503853

theorem OMA.solution : type_of% @OMA.S_mo_503853.main :=
  OMA.P_mo_503853.main_proof
