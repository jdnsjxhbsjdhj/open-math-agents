import OMAStatements.S_mo_363800
-- Earlier partial proof by: claude-opus-5-6
open OMA.S_mo_363800 CategoryTheory Simplicial Opposite
universe u
namespace Helper1
lemma isIso_chainComplexMap_f {Y Z: SSet.{u}} (f: Y ⟶ Z) (k: ℕ)
    (h: Function.Bijective (f.app (op ⦋k⦌))) :
    IsIso ((SSet.chainComplexMap f coeff.{u}).f k) := by
  have h1: IsIso (f.app (op ⦋k⦌)) := (CategoryTheory.isIso_iff_bijective _).2 h
  exact inferInstanceAs (IsIso ((Limits.sigmaConst.obj coeff.{u}).map (f.app (op ⦋k⦌))))
theorem isIso_homologyMap_of_bijective {Y Z: SSet.{u}} (f: Y ⟶ Z) (i: ℕ)
    (h: ∀ k ≤ i + 1,Function.Bijective (f.app (op ⦋k⦌))) :
    IsIso (SSet.homologyMap f coeff.{u} i) := by
  have hk: ∀ k ≤ i + 1,IsIso ((SSet.chainComplexMap f coeff.{u}).f k) :=
    fun k hk => isIso_chainComplexMap_f f k (h k hk)
  have hprev: (ComplexShape.down ℕ).prev i ≤ i + 1 := by
    rw [ChainComplex.prev]
  have hnext: (ComplexShape.down ℕ).next i ≤ i + 1 := by
    cases i with
    | zero => rw [ChainComplex.next_nat_zero]; omega
    | succ i => rw [ChainComplex.next_nat_succ]; omega
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) i).map
    (SSet.chainComplexMap f coeff.{u})
  have h1: IsIso φ.τ₁ := hk _ hprev
  have h2: IsIso φ.τ₂ := hk i (by omega)
  have h3: IsIso φ.τ₃ := hk _ hnext
  have h4: ShortComplex.QuasiIso φ := ShortComplex.quasiIso_of_epi_of_isIso_of_mono φ
  exact (ShortComplex.quasiIso_iff φ).1 h4
lemma homology_zero_hom_ext {Y: SSet.{u}} {T: ModuleCat.{u} ℚ}
    (a b: Y.homology coeff.{u} 0 ⟶ T)
    (h: ∀ x: Y _⦋0⦌,
      (Y.chainComplex coeff.{u}).liftCycles (Y.ιChainComplex x) 0 (by simp) (by simp) ≫
        (Y.chainComplex coeff.{u}).homologyπ 0 ≫ a =
      (Y.chainComplex coeff.{u}).liftCycles (Y.ιChainComplex x) 0 (by simp) (by simp) ≫
        (Y.chainComplex coeff.{u}).homologyπ 0 ≫ b) : a = b := by
  rw [← cancel_epi ((Y.chainComplex coeff.{u}).homologyπ 0)]
  have hi: IsIso ((Y.chainComplex coeff.{u}).iCycles 0) :=
    HomologicalComplex.isIso_iCycles _ 0 0 (by simp) (by simp)
  rw [← cancel_epi (inv ((Y.chainComplex coeff.{u}).iCycles 0))]
  apply SSet.chainComplex_hom_ext
  intro x
  have hx: Y.ιChainComplex x ≫ inv ((Y.chainComplex coeff.{u}).iCycles 0) =
      (Y.chainComplex coeff.{u}).liftCycles (Y.ιChainComplex x) 0 (by simp) (by simp) := by
    rw [IsIso.comp_inv_eq,HomologicalComplex.liftCycles_i]
  rw [reassoc_of% hx,reassoc_of% hx]
  exact h x
lemma homology₀ε_naturality {Y X: SSet.{u}} (f: Y ⟶ X) :
    SSet.homologyMap f coeff.{u} 0 ≫ X.homology₀ε coeff.{u} = Y.homology₀ε coeff.{u} := by
  apply homology_zero_hom_ext
  intro x
  rw [SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε,
    HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  simp only [SSet.ι_chainComplexMap_f]
  exact SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε _ _ _
lemma coeff_id_ne_zero: (𝟙 coeff.{u}) ≠ 0 := by
  intro h
  have h1 := congrArg (fun g: coeff.{u} ⟶ coeff.{u} => (g.hom (ULift.up 1)).down) h
  simp at h1
lemma connected_of_isIso_homology₀ε (Y: SSet.{u}) (h: IsIso (Y.homology₀ε coeff.{u})) :
    Y.IsConnected := by
  have h1: IsIso (Limits.Sigma.desc (fun _: SSet.π₀ Y => 𝟙 coeff.{u})) := by
    have h2: IsIso ((Y.homology₀Iso coeff.{u}).hom ≫
      Limits.Sigma.desc (fun _: SSet.π₀ Y => 𝟙 coeff.{u})) := h
    exact IsIso.of_isIso_comp_left (Y.homology₀Iso coeff.{u}).hom _
  rw [SSet.isConnected_iff]
  constructor
  · refine ⟨fun a b => ?_⟩
    by_contra hab
    classical
    have h3: Limits.Sigma.ι (fun _: SSet.π₀ Y => coeff.{u}) a =
        Limits.Sigma.ι (fun _: SSet.π₀ Y => coeff.{u}) b := by
      rw [← cancel_mono (Limits.Sigma.desc (fun _: SSet.π₀ Y => 𝟙 coeff.{u}))]
      simp
    have h4 := congrArg (fun g => g ≫ Limits.Sigma.desc
      (fun y: SSet.π₀ Y => if y = a then 𝟙 coeff.{u} else 0)) h3
    simp only [Limits.Sigma.ι_desc] at h4
    rw [if_pos trivial,if_neg (Ne.symm hab)] at h4
    exact coeff_id_ne_zero h4
  · rw [← SSet.π₀.nonempty_iff]
    by_contra hne
    rw [not_nonempty_iff] at hne
    apply coeff_id_ne_zero.{u}
    rw [← cancel_epi (Limits.Sigma.desc (fun _: SSet.π₀ Y => 𝟙 coeff.{u}))]
    apply Limits.Sigma.hom_ext
    intro b
    exact hne.elim b
lemma connected_of_isIso_homologyMap_zero {Y X: SSet.{u}} (f: Y ⟶ X)
    (hf: IsIso (SSet.homologyMap f coeff.{u} 0)) [X.IsConnected] : Y.IsConnected := by
  apply connected_of_isIso_homology₀ε
  rw [← homology₀ε_naturality f]
  infer_instance
theorem connected_of_rationalEquivalence {Y X: SSet.{u}} (f: Y ⟶ X)
    (hf: RationalEquivalence f) [X.IsConnected] : Y.IsConnected :=
  connected_of_isIso_homologyMap_zero f (hf 0)
theorem rationalEquivalence_comp {X Y Z: SSet.{u}} (f: X ⟶ Y) (g: Y ⟶ Z)
    (hf: RationalEquivalence f) (hg: RationalEquivalence g) :
    RationalEquivalence (f ≫ g) := by
  intro n
  have h1 := hf n
  have h2 := hg n
  rw [SSet.homologyMap_comp]
  infer_instance
end Helper1
namespace Helper1b
section Core
open Limits HomologicalComplex
variable {C: Type*} [Category* C] [Abelian C]
lemma core (I K: ℕ → ChainComplex C ℕ) (ι: ∀ p,I p ⟶ K p) (π: ∀ p,K (p + 1) ⟶ I p)
    (w: ∀ p,ι (p + 1) ≫ π p = 0) (hS: ∀ p,(ShortComplex.mk _ _ (w p)).ShortExact)
    (hodd: ∀ p,Odd p → ∀ i,IsIso (homologyMap (π p ≫ ι p) i)) (j: ℕ) :
    (∀ p,Even p → IsZero ((I p).homology j)) ∧ (∀ p,Odd p → Mono (homologyMap (ι p) j)) := by
  have step: ∀ j,(∀ p,Epi (homologyMap (π p) j)) →
      (∀ p,Even p → IsZero ((I p).homology j)) ∧
        (∀ p,Odd p → Mono (homologyMap (ι p) j)) := by
    intro j hE
    have heven: ∀ p,Even p → IsZero ((I p).homology j) := by
      intro p hp
      have h1 := hodd (p + 1) hp.add_one j
      rw [homologyMap_comp] at h1
      have h2: Epi (homologyMap (ι (p + 1)) j) :=
        epi_of_epi (homologyMap (π (p + 1)) j) _
      have h3: homologyMap (π p) j = 0 := by
        rw [← cancel_epi (homologyMap (ι (p + 1)) j),← homologyMap_comp,w p,
          homologyMap_zero,comp_zero]
      have h4 := hE p
      rw [IsZero.iff_id_eq_zero,← cancel_epi (homologyMap (π p) j),h3,zero_comp,zero_comp]
    refine ⟨heven,fun p hp => ?_⟩
    have h1 := hodd p hp j
    rw [homologyMap_comp] at h1
    have h2: Mono (homologyMap (π p) j) :=
      ((hS p).homology_exact₂ j).mono_g ((heven (p + 1) hp.add_one).eq_of_src _ _)
    have h3 := hE p
    have h4: IsIso (homologyMap (π p) j) := isIso_of_mono_of_epi _
    have h5: IsIso (homologyMap (ι p) j) :=
      IsIso.of_isIso_comp_left (homologyMap (π p) j) _
    infer_instance
  apply step
  induction j with
  | zero =>
    intro p
    have := (hS p).epi_g
    have h1: Epi (π p) := (hS p).epi_g
    exact epi_homologyMap_of_epi_of_not_rel _ _ (by simp)
  | succ j ih =>
    intro p
    obtain ⟨h1,h2⟩ := step j ih
    have hrel: (ComplexShape.down ℕ).Rel (j + 1) j := by simp
    refine ((hS p).homology_exact₃ (j + 1) j hrel).epi_f ?_
    change (hS p).δ (j + 1) j hrel = 0
    rcases Nat.even_or_odd p with hp | hp
    · have h3: Mono (homologyMap (ι (p + 1)) j) := h2 (p + 1) hp.add_one
      rw [← cancel_mono (homologyMap (ι (p + 1)) j),zero_comp]
      exact (hS p).δ_comp (j + 1) j hrel
    · exact (h1 (p + 1) hp.add_one).eq_of_tgt _ _
lemma isIso_of_isZero_left {S: ShortComplex (ChainComplex C ℕ)} (hS: S.ShortExact)
    (h: ∀ j,IsZero (S.X₁.homology j)) (j: ℕ) : IsIso (homologyMap S.g j) := by
  have h1: Mono (homologyMap S.g j) := (hS.homology_exact₂ j).mono_g ((h j).eq_of_src _ _)
  have h2: Epi (homologyMap S.g j) := by
    cases j with
    | zero =>
      have := hS.epi_g
      exact epi_homologyMap_of_epi_of_not_rel _ _ (by simp)
    | succ j =>
      exact (hS.homology_exact₃ (j + 1) j (by simp)).epi_f ((h j).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _
lemma image_shortExact {A: Type*} [Category* A] [Abelian A] {X₁ X₂ X₃: A}
    (f: X₁ ⟶ X₂) (g: X₂ ⟶ X₃) (w: f ≫ g = 0) (hex: (ShortComplex.mk f g w).Exact) :
    ∃ w': image.ι f ≫ factorThruImage g = 0,
      (ShortComplex.mk (image.ι f) (factorThruImage g) w').ShortExact := by
  have w1: f ≫ factorThruImage g = 0 := by
    rw [← cancel_mono (image.ι g),Category.assoc,image.fac,w,zero_comp]
  have w': image.ι f ≫ factorThruImage g = 0 := by
    rw [← cancel_epi (factorThruImage f),image.fac_assoc,w1,comp_zero]
  refine ⟨w',?_⟩
  let φ: ShortComplex.mk f (factorThruImage g) w1 ⟶ ShortComplex.mk f g w :=
    { τ₁ := 𝟙 _,τ₂ := 𝟙 _,τ₃ := image.ι g }
  let ψ: ShortComplex.mk f (factorThruImage g) w1 ⟶
      ShortComplex.mk (image.ι f) (factorThruImage g) w' :=
    { τ₁ := factorThruImage f,τ₂ := 𝟙 _,τ₃ := 𝟙 _ }
  have hφ1: Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have hφ2: IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have hφ3: Mono φ.τ₃ := inferInstanceAs (Mono (image.ι g))
  have hψ1: Epi ψ.τ₁ := inferInstanceAs (Epi (factorThruImage f))
  have hψ2: IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have hψ3: Mono ψ.τ₃ := inferInstanceAs (Mono (𝟙 _))
  have h1 := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hex
  have h2 := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).1 h1
  exact
    { exact := h2
      mono_f := inferInstanceAs (Mono (image.ι f))
      epi_g := inferInstanceAs (Epi (factorThruImage g)) }
lemma image_shortExact' {A: Type*} [Category* A] [Abelian A] {X₁ X₂ X₃: A}
    (f: X₁ ⟶ X₂) (g: X₂ ⟶ X₃) (w: f ≫ g = 0) (hex: (ShortComplex.mk f g w).Exact)
    (hg: Epi g) :
    ∃ w': image.ι f ≫ g = 0,(ShortComplex.mk (image.ι f) g w').ShortExact := by
  have w': image.ι f ≫ g = 0 := by
    rw [← cancel_epi (factorThruImage f),image.fac_assoc,w,comp_zero]
  refine ⟨w',?_⟩
  let ψ: ShortComplex.mk f g w ⟶ ShortComplex.mk (image.ι f) g w' :=
    { τ₁ := factorThruImage f,τ₂ := 𝟙 _,τ₃ := 𝟙 _ }
  have hψ1: Epi ψ.τ₁ := inferInstanceAs (Epi (factorThruImage f))
  have hψ2: IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have hψ3: Mono ψ.τ₃ := inferInstanceAs (Mono (𝟙 _))
  exact
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).1 hex
      mono_f := inferInstanceAs (Mono (image.ι f))
      epi_g := hg }
theorem augmented_iso_abelian (L: ChainComplex C ℕ) (K: ℕ → ChainComplex C ℕ)
    (ε: K 0 ⟶ L) (d: ∀ p,K (p + 1) ⟶ K p) (hε: d 0 ≫ ε = 0)
    (hd: ∀ p,d (p + 1) ≫ d p = 0) (hepi: Epi ε)
    (hex0: (ShortComplex.mk (d 0) ε hε).Exact)
    (hex: ∀ p,(ShortComplex.mk (d (p + 1)) (d p) (hd p)).Exact)
    (hodd: ∀ p,Odd p → ∀ i,IsIso (homologyMap (d p) i)) (i: ℕ) :
    IsIso (homologyMap ε i) := by
  obtain ⟨w0,h0⟩ := image_shortExact' (d 0) ε hε hex0 hepi
  have hS := fun p => image_shortExact (d (p + 1)) (d p) (hd p) (hex p)
  have hz := fun j => (core (fun p => image (d p)) K (fun p => image.ι (d p))
    (fun p => factorThruImage (d p)) (fun p => (hS p).choose) (fun p => (hS p).choose_spec)
    (fun p hp i => by rw [image.fac]; exact hodd p hp i) j).1 0 Even.zero
  exact isIso_of_isZero_left h0 hz i
end Core
theorem augmented_iso (L: ChainComplex (ModuleCat.{u} ℚ) ℕ) (K: ℕ → ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (ε: K 0 ⟶ L) (d: ∀ p,K (p + 1) ⟶ K p) (hε: d 0 ≫ ε = 0) (hd: ∀ p,d (p + 1) ≫ d p = 0)
    (hsurj: ∀ n,Function.Surjective ((ε.f n).hom))
    (hex0: ∀ n x,(ε.f n).hom x = 0 → ∃ y,((d 0).f n).hom y = x)
    (hex: ∀ p n x,((d p).f n).hom x = 0 → ∃ y,((d (p + 1)).f n).hom y = x)
    (hodd: ∀ p,Odd p → ∀ i,IsIso (HomologicalComplex.homologyMap (d p) i)) :
    ∀ i,IsIso (HomologicalComplex.homologyMap ε i) := by
  apply augmented_iso_abelian L K ε d hε hd
  · exact HomologicalComplex.epi_of_epi_f _ (fun n => (ModuleCat.epi_iff_surjective _).2 (hsurj n))
  · apply HomologicalComplex.exact_of_degreewise_exact
    intro n
    rw [ShortComplex.moduleCat_exact_iff]
    exact hex0 n
  · intro p
    apply HomologicalComplex.exact_of_degreewise_exact
    intro n
    rw [ShortComplex.moduleCat_exact_iff]
    exact hex p n
  · exact hodd
theorem isIso_homologyMap_alternating (N: ℕ → SSet.{u})
    (δ: ∀ p,Fin (p + 2) → (N (p + 1) ⟶ N p)) (c: ∀ p,N 0 ⟶ N p)
    (hc: ∀ p i,c (p + 1) ≫ δ p i = c p)
    (hiso: ∀ p n,IsIso (SSet.homologyMap (c p) coeff.{u} n))
    (p: ℕ) (hp: Odd p) (n: ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (∑ i: Fin (p + 2),(-1: ℤ) ^ (i: ℕ) • SSet.chainComplexMap (δ p i) coeff.{u}) n) := by
  have h1 := hiso (p + 1) n
  have h2 := hiso p n
  have h3: ∀ i,SSet.homologyMap (δ p i) coeff.{u} n =
      inv (SSet.homologyMap (c (p + 1)) coeff.{u} n) ≫ SSet.homologyMap (c p) coeff.{u} n := by
    intro i
    rw [IsIso.eq_inv_comp,← SSet.homologyMap_comp,hc]
  have h4: HomologicalComplex.homologyMap
      (∑ i: Fin (p + 2),(-1: ℤ) ^ (i: ℕ) • SSet.chainComplexMap (δ p i) coeff.{u}) n =
      ∑ i: Fin (p + 2),(-1: ℤ) ^ (i: ℕ) • SSet.homologyMap (δ p i) coeff.{u} n := by
    change (HomologicalComplex.homologyFunctor _ _ n).map _ = _
    rw [Functor.map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Functor.map_zsmul]
    rfl
  have h5: ¬ Even (p + 2) := by
    rw [Nat.not_even_iff_odd]
    exact hp.add_even even_two
  rw [h4]
  simp only [h3]
  rw [← Finset.sum_smul,Fin.sum_neg_one_pow,if_neg h5,one_smul]
  infer_instance
end Helper1b
namespace Helper2b
noncomputable def tbd (A: Type u) (p: ℕ) : ((Fin (p + 2) → A) →₀ ℚ) →ₗ[ℚ] ((Fin (p + 1) → A) →₀ ℚ) :=
  ∑ i: Fin (p + 2),(-1: ℚ) ^ (i: ℕ) • Finsupp.lmapDomain ℚ ℚ (fun a: Fin (p + 2) → A => a ∘ i.succAbove)
def TupleExact {A: Type u} (T: ∀ p: ℕ,Set (Fin (p + 1) → A)) : Prop :=
  (T 0).Nonempty ∧
  (∀ z: (Fin 1 → A) →₀ ℚ,(z.support: Set (Fin 1 → A)) ⊆ T 0 → z.sum (fun _ c => c) = 0 →
    ∃ w: (Fin 2 → A) →₀ ℚ,(w.support: Set (Fin 2 → A)) ⊆ T 1 ∧ tbd A 0 w = z) ∧
  ∀ p,∀ z: (Fin (p + 2) → A) →₀ ℚ,(z.support: Set (Fin (p + 2) → A)) ⊆ T (p + 1) → tbd A p z = 0 →
    ∃ w: (Fin (p + 3) → A) →₀ ℚ,(w.support: Set (Fin (p + 3) → A)) ⊆ T (p + 2) ∧ tbd A (p + 1) w = z
section lists
variable {A: Type u}
noncomputable def cone (a: A) : (List A →₀ ℚ) →ₗ[ℚ] (List A →₀ ℚ) :=
  Finsupp.lmapDomain ℚ ℚ (List.cons a)
lemma cone_single (a: A) (l: List A) (c: ℚ) :
    cone a (Finsupp.single l c) = Finsupp.single (a :: l) c := Finsupp.mapDomain_single
noncomputable def bdl (l: List A) : List A →₀ ℚ :=
  List.rec 0 (fun a l r => Finsupp.single l 1 - cone a r) l
lemma bdl_nil: bdl ([] : List A) = 0 := rfl
lemma bdl_cons (a: A) (l: List A) : bdl (a :: l) = Finsupp.single l 1 - cone a (bdl l) := rfl
noncomputable def bd: (List A →₀ ℚ) →ₗ[ℚ] (List A →₀ ℚ) := Finsupp.linearCombination ℚ bdl
lemma bd_single (l: List A) (c: ℚ) : bd (Finsupp.single l c) = c • bdl l :=
  Finsupp.linearCombination_single ℚ c l
lemma bd_cone (a: A) (z: List A →₀ ℚ) : bd (cone a z) = z - cone a (bd z) := by
  have h: bd ∘ₗ cone a = LinearMap.id - cone a ∘ₗ bd := by
    apply Finsupp.lhom_ext
    intro l c
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,cone_single,
      bd_single,bdl_cons,map_smul,smul_sub,Finsupp.smul_single,smul_eq_mul,mul_one]
  exact LinearMap.congr_fun h z
lemma bd_bdl (l: List A) : bd (bdl l) = 0 := by
  induction l with
  | nil => rw [bdl_nil,map_zero]
  | cons a l ih => rw [bdl_cons,map_sub,bd_single,bd_cone,ih]; simp
lemma bd_bd (z: List A →₀ ℚ) : bd (bd z) = 0 := by
  have h: bd ∘ₗ bd = (0: (List A →₀ ℚ) →ₗ[ℚ] (List A →₀ ℚ)) := by
    apply Finsupp.lhom_ext
    intro l c
    simp only [LinearMap.comp_apply,bd_single,map_smul,bd_bdl,smul_zero,LinearMap.zero_apply]
  exact LinearMap.congr_fun h z
lemma cone_mem {S S': Set (List A)} {a: A} (h: ∀ l ∈ S,a :: l ∈ S') {z: List A →₀ ℚ}
    (hz: z ∈ Finsupp.supported ℚ ℚ S) : cone a z ∈ Finsupp.supported ℚ ℚ S' := by
  have h1: cone a z ∈ Finsupp.supported ℚ ℚ (List.cons a '' S) := by
    rw [← Finsupp.lmapDomain_supported]
    exact ⟨z,hz,rfl⟩
  refine Finsupp.supported_mono ?_ h1
  rintro _ ⟨l,hl,rfl⟩
  exact h l hl
lemma bdl_mem (l: List A) : bdl l ∈ Finsupp.supported ℚ ℚ ({l' | l' ⊆ l} : Set (List A)) := by
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons a l ih =>
    refine Submodule.sub_mem _ (Finsupp.single_mem_supported ℚ 1 (List.subset_cons_self a l)) ?_
    exact cone_mem (fun l' hl' => List.cons_subset_cons a hl') ih
def Down (T: Set (List A)) : Prop := ∀ l ∈ T,∀ l': List A,l' ⊆ l → l' ∈ T
lemma bd_mem {T: Set (List A)} (hT: Down T) {z: List A →₀ ℚ}
    (hz: z ∈ Finsupp.supported ℚ ℚ T) : bd z ∈ Finsupp.supported ℚ ℚ T := by
  have h: Submodule.span ℚ ((fun i => Finsupp.single i (1: ℚ)) '' T) ≤
      (Finsupp.supported ℚ ℚ T).comap bd := by
    rw [Submodule.span_le]
    rintro _ ⟨l,hl,rfl⟩
    change bd (Finsupp.single l 1) ∈ Finsupp.supported ℚ ℚ T
    rw [bd_single,one_smul]
    exact Finsupp.supported_mono (fun l' hl' => hT l hl l' hl') (bdl_mem l)
  rw [Finsupp.supported_eq_span_single] at hz
  exact h hz
def Exact (T: Set (List A)) : Prop :=
  ∀ z ∈ Finsupp.supported ℚ ℚ T,bd z = 0 → ∃ w ∈ Finsupp.supported ℚ ℚ T,bd w = z
lemma exact_cone {T: Set (List A)} (a: A) (h: ∀ l ∈ T,a :: l ∈ T) : Exact T :=
  fun z hz hz0 => ⟨cone a z,cone_mem h hz,by rw [bd_cone,hz0,map_zero,sub_zero]⟩
lemma exact_union {T₁ T₂: Set (List A)} (d₁: Down T₁) (d₂: Down T₂)
    (h₁: Exact T₁) (h₂: Exact T₂) (h: Exact (T₁ ∩ T₂)) : Exact (T₁ ∪ T₂) := by
  intro z hz hz0
  rw [Finsupp.supported_union] at hz ⊢
  obtain ⟨z₁,hz₁,z₂,hz₂,rfl⟩ := Submodule.mem_sup.1 hz
  rw [map_add] at hz0
  have e: bd z₁ = - bd z₂ := eq_neg_of_add_eq_zero_left hz0
  have m: bd z₁ ∈ Finsupp.supported ℚ ℚ (T₁ ∩ T₂) := by
    rw [Finsupp.supported_inter]
    exact ⟨bd_mem d₁ hz₁,e ▸ Submodule.neg_mem _ (bd_mem d₂ hz₂)⟩
  obtain ⟨y,hy,hyz⟩ := h _ m (bd_bd z₁)
  rw [Finsupp.supported_inter] at hy
  obtain ⟨w₁,hw₁,e₁⟩ := h₁ (z₁ - y) (Submodule.sub_mem _ hz₁ hy.1) (by
    rw [map_sub,hyz,sub_self])
  obtain ⟨w₂,hw₂,e₂⟩ := h₂ (z₂ + y) (Submodule.add_mem _ hz₂ hy.2) (by
    rw [map_add,hyz,e,add_neg_cancel])
  refine ⟨w₁ + w₂,Submodule.add_mem_sup hw₁ hw₂,?_⟩
  rw [map_add,e₁,e₂]
  abel
end lists
section cubes
variable {J: Type u} {A: Type u} (π: A → J → ℤ)
def Near (l: List A) : Set (J → ℝ) := {h | ∀ a ∈ l,∀ j,|h j - (π a j: ℝ)| ≤ 1 / 2}
def TL (H: Set (J → ℝ)) : Set (List A) := {l | ∃ h ∈ H,h ∈ Near π l}
lemma TL_mono {H H': Set (J → ℝ)} (h: H ⊆ H') : TL π H ⊆ TL π H' :=
  fun _ ⟨x,hx,hl⟩ => ⟨x,h hx,hl⟩
lemma down_TL (H: Set (J → ℝ)) : Down (TL π H) :=
  fun _ ⟨x,hx,hl⟩ _ h => ⟨x,hx,fun a ha => hl a (h ha)⟩
lemma convex_near (l: List A) : Convex ℝ (Near π l) := by
  intro x hx y hy s t hs ht hst a ha j
  have h1 := abs_le.1 (hx a ha j)
  have h2 := abs_le.1 (hy a ha j)
  have ht': t = 1 - s := by linarith
  subst ht'
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1.1 hs,mul_le_mul_of_nonneg_left h2.1 ht]
  · nlinarith [mul_le_mul_of_nonneg_left h1.2 hs,mul_le_mul_of_nonneg_left h2.2 ht]
lemma convex_le (j: J) (c: ℝ) : Convex ℝ ({h | h j ≤ c} : Set (J → ℝ)) :=
  convex_halfSpace_le (LinearMap.proj (R := ℝ) (φ := fun _: J => ℝ) j).isLinear c
lemma convex_ge (j: J) (c: ℝ) : Convex ℝ ({h | c ≤ h j} : Set (J → ℝ)) :=
  convex_halfSpace_ge (LinearMap.proj (R := ℝ) (φ := fun _: J => ℝ) j).isLinear c
lemma exact_cut {H: Set (J → ℝ)} (hH: Convex ℝ H) (j: J) (c: ℝ)
    (h₁: Exact (TL π (H ∩ {h | h j ≤ c}))) (h₂: Exact (TL π (H ∩ {h | c ≤ h j})))
    (h₀: Exact (TL π (H ∩ {h | h j ≤ c} ∩ {h | c ≤ h j}))) : Exact (TL π H) := by
  have e: TL π H = TL π (H ∩ {h | h j ≤ c}) ∪ TL π (H ∩ {h | c ≤ h j}) := by
    apply Set.Subset.antisymm
    · rintro l ⟨x,hx,hl⟩
      rcases le_total (x j) c with h | h
      · exact Or.inl ⟨x,⟨hx,h⟩,hl⟩
      · exact Or.inr ⟨x,⟨hx,h⟩,hl⟩
    · exact Set.union_subset (TL_mono π Set.inter_subset_left) (TL_mono π Set.inter_subset_left)
  have e': TL π (H ∩ {h | h j ≤ c}) ∩ TL π (H ∩ {h | c ≤ h j}) =
      TL π (H ∩ {h | h j ≤ c} ∩ {h | c ≤ h j}) := by
    apply Set.Subset.antisymm
    · rintro l ⟨⟨x,⟨hx,hxc⟩,hl⟩,⟨y,⟨hy,hyc⟩,hl'⟩⟩
      have hC := ((hH.inter (convex_near π l)).linear_image
        (LinearMap.proj (R := ℝ) (φ := fun _: J => ℝ) j)).ordConnected
      obtain ⟨w,⟨hw,hwl⟩,hwc⟩ := hC.out ⟨x,⟨hx,hl⟩,rfl⟩ ⟨y,⟨hy,hl'⟩,rfl⟩
        (⟨hxc,hyc⟩ : c ∈ Set.Icc _ _)
      have hwc': w j = c := hwc
      exact ⟨w,⟨⟨hw,hwc'.le⟩,hwc'.ge⟩,hwl⟩
    · exact Set.subset_inter (TL_mono π Set.inter_subset_left)
        (TL_mono π fun x hx => ⟨hx.1.1,hx.2⟩)
  rw [e]
  exact exact_union (down_TL π _) (down_TL π _) h₁ h₂ (e' ▸ h₀)
variable {π}
lemma exact_box [Fintype J] (hπ: Function.Surjective π) (n: ℕ) :
    ∀ (u: J → ℤ) (m: J → ℕ),∑ j,m j ≤ n → ∀ H: Set (J → ℝ),Convex ℝ H →
      (∀ h ∈ H,∀ j,(u j: ℝ) - 1 / 2 ≤ h j ∧ h j ≤ u j + m j + 1 / 2) → Exact (TL π H) := by
  classical
  induction n with
  | zero =>
    intro u m hm H _ hb
    obtain ⟨a,ha⟩ := hπ u
    refine exact_cone a ?_
    rintro l ⟨x,hx,hl⟩
    refine ⟨x,hx,fun b hb' j => ?_⟩
    rcases List.mem_cons.1 hb' with rfl | hb'
    · have h0: m j = 0 := by
        have := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      have := hb x hx j
      rw [h0] at this
      rw [ha,abs_le]
      push_cast at this
      constructor <;> linarith [this.1,this.2]
    · exact hl b hb' j
  | succ n ih =>
    intro u m hm H hH hb
    by_cases h0: ∀ j,m j = 0
    · exact ih u m (by simp [h0]) H hH hb
    push Not at h0
    obtain ⟨j,hj⟩ := h0
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have hsplit: ∀ m': J → ℕ,(∀ i,i ≠ j → m' i = m i) → m' j ≤ k → ∑ i,m' i ≤ n := by
      intro m' h1 h2
      have a1 := Finset.add_sum_erase Finset.univ m (Finset.mem_univ j)
      have a2 := Finset.add_sum_erase Finset.univ m' (Finset.mem_univ j)
      have a3: ∑ i ∈ Finset.univ.erase j,m' i = ∑ i ∈ Finset.univ.erase j,m i :=
        Finset.sum_congr rfl fun i hi => h1 i (Finset.ne_of_mem_erase hi)
      omega
    have hlow: ∀ H' ⊆ H ∩ {h | h j ≤ (u j: ℝ) + 1 / 2},Convex ℝ H' → Exact (TL π H') := by
      intro H' hs hc
      refine ih u (Function.update m j 0) (hsplit _ (fun i hi => Function.update_of_ne hi _ _)
        (by simp)) H' hc fun h hh i => ?_
      obtain ⟨h1,h2⟩ := hs hh
      by_cases hi: i = j
      · subst hi
        have h2': h i ≤ (u i: ℝ) + 1 / 2 := h2
        have := hb h h1 i
        simp only [Function.update_self,Nat.cast_zero,add_zero]
        exact ⟨this.1,h2'⟩
      · rw [Function.update_of_ne hi]
        exact hb h h1 i
    refine exact_cut π hH j ((u j: ℝ) + 1 / 2) (hlow _ subset_rfl (hH.inter (convex_le j _))) ?_
      (hlow _ Set.inter_subset_left ((hH.inter (convex_le j _)).inter (convex_ge j _)))
    refine ih (Function.update u j (u j + 1)) (Function.update m j k)
      (hsplit _ (fun i hi => Function.update_of_ne hi _ _) (by simp)) _
      (hH.inter (convex_ge j _)) fun h hh i => ?_
    obtain ⟨h1,h2⟩ := hh
    by_cases hi: i = j
    · subst hi
      have h2': (u i: ℝ) + 1 / 2 ≤ h i := h2
      have := hb h h1 i
      rw [hk] at this
      simp only [Function.update_self]
      push_cast at this ⊢
      constructor <;> linarith [this.1,this.2]
    · rw [Function.update_of_ne hi,Function.update_of_ne hi]
      exact hb h h1 i
lemma exact_TL [Finite J] (hπ: Function.Surjective π) {H: Set (J → ℝ)} (hH: Convex ℝ H) :
    Exact (TL π H) := by
  have := Fintype.ofFinite J
  intro z hz hz0
  have hw: ∀ l ∈ z.support,∃ h ∈ H,h ∈ Near π l := fun l hl => hz hl
  choose! f hf hfl using hw
  have hfin: (Set.range fun q: z.support × J => |f q.1 q.2|).Finite := Set.finite_range _
  obtain ⟨M,hM⟩ := hfin.bddAbove
  obtain ⟨N,hN⟩ := exists_nat_ge M
  have hbox: ∀ l ∈ z.support,∀ j,|f l j| ≤ N := fun l hl j =>
    (hM ⟨(⟨l,hl⟩,j),rfl⟩).trans hN
  let H': Set (J → ℝ) := H ∩ {h | ∀ j,-(N: ℝ) ≤ h j ∧ h j ≤ N}
  have hH': Convex ℝ H' := by
    have e: ({h | ∀ j,-(N: ℝ) ≤ h j ∧ h j ≤ N} : Set (J → ℝ)) =
        ⋂ j,({h | -(N: ℝ) ≤ h j} ∩ {h | h j ≤ (N: ℝ)}) := by
      ext h
      simp
    refine hH.inter ?_
    rw [e]
    exact convex_iInter fun j => (convex_ge j _).inter (convex_le j _)
  obtain ⟨w,hw,hwz⟩ := exact_box hπ _ (fun _ => -(N: ℤ)) (fun _ => 2 * N) le_rfl H' hH'
    (fun h hh j => by
      have := hh.2 j
      push_cast
      constructor <;> linarith [this.1,this.2]) z
    (fun l hl => ⟨f l,⟨hf l hl,fun j => abs_le.1 (hbox l hl j)⟩,hfl l hl⟩) hz0
  exact ⟨w,Finsupp.supported_mono (TL_mono π Set.inter_subset_left) hw,hwz⟩
end cubes
section tuples
variable {A: Type u}
noncomputable def toL (p: ℕ) : ((Fin p → A) →₀ ℚ) →ₗ[ℚ] (List A →₀ ℚ) :=
  Finsupp.lmapDomain ℚ ℚ List.ofFn
noncomputable def ofL (p: ℕ) : (List A →₀ ℚ) →ₗ[ℚ] ((Fin p → A) →₀ ℚ) :=
  Finsupp.lcomapDomain List.ofFn List.ofFn_injective
lemma toL_single {p: ℕ} (a: Fin p → A) (c: ℚ) :
    toL p (Finsupp.single a c) = Finsupp.single (List.ofFn a) c := Finsupp.mapDomain_single
lemma ofL_toL {p: ℕ} (z: (Fin p → A) →₀ ℚ) : ofL p (toL p z) = z :=
  Finsupp.comapDomain_mapDomain _ List.ofFn_injective z
lemma ofL_single {p: ℕ} (a: Fin p → A) (c: ℚ) :
    ofL p (Finsupp.single (List.ofFn a) c) = Finsupp.single a c := by
  rw [← toL_single,ofL_toL]
lemma ofL_single_of_ne {p: ℕ} {l: List A} (h: l.length ≠ p) (c: ℚ) :
    ofL p (Finsupp.single l c) = 0 := by
  ext a
  change (Finsupp.single l c) (List.ofFn a) = 0
  refine Finsupp.single_eq_of_ne fun e => h ?_
  rw [← e,List.length_ofFn]
lemma bdl_ofFn {n: ℕ} (b: Fin (n + 1) → A) :
    bdl (List.ofFn b) = ∑ i: Fin (n + 1),(-1: ℚ) ^ (i: ℕ) •
      Finsupp.single (List.ofFn (b ∘ i.succAbove)) 1 := by
  induction n with
  | zero => simp [List.ofFn_succ,bdl_cons,bdl_nil]
  | succ n ih =>
    rw [List.ofFn_succ,bdl_cons,ih (fun i => b i.succ),Fin.sum_univ_succ (n := n + 1),map_sum,sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · simp [Function.comp_def]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,cone_single,List.ofFn_succ (f := b ∘ i.succ.succAbove)]
      simp [Function.comp_def,pow_succ]
lemma tbd_single {p: ℕ} (b: Fin (p + 2) → A) (c: ℚ) :
    tbd A p (Finsupp.single b c) = ∑ i: Fin (p + 2),(-1: ℚ) ^ (i: ℕ) •
      Finsupp.single (b ∘ i.succAbove) c := by
  simp [tbd,LinearMap.sum_apply]
lemma bd_toL {p: ℕ} (z: (Fin (p + 2) → A) →₀ ℚ) : bd (toL _ z) = toL _ (tbd A p z) := by
  have h: bd ∘ₗ toL (A := A) (p + 2) = toL (p + 1) ∘ₗ tbd A p := by
    apply Finsupp.lhom_ext
    intro b c
    simp only [LinearMap.comp_apply,toL_single,bd_single,bdl_ofFn,tbd_single,map_sum,
      map_smul,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  exact LinearMap.congr_fun h z
lemma bd_toL_one (z: (Fin 1 → A) →₀ ℚ) :
    bd (toL _ z) = Finsupp.single [] (z.sum fun _ c => c) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add,map_add,hf,hg,Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.single_add]
  | single a c =>
    rw [toL_single,bd_single,Finsupp.sum_single_index rfl]
    simp [List.ofFn_succ,bdl_cons,bdl_nil]
lemma tbd_ofL {p: ℕ} (w: List A →₀ ℚ) : tbd A p (ofL _ w) = ofL _ (bd w) := by
  have h: tbd A p ∘ₗ ofL (p + 2) = ofL (A := A) (p + 1) ∘ₗ bd := by
    apply Finsupp.lhom_ext
    intro l c
    revert l
    rw [List.forall_iff_forall_tuple]
    intro n b
    simp only [LinearMap.comp_apply,bd_single,map_smul]
    by_cases hn: n = p + 2
    · subst hn
      simp only [ofL_single,bdl_ofFn,tbd_single,map_sum,map_smul,Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_comm]
    · rw [ofL_single_of_ne (by simpa using hn),map_zero]
      rcases n with _ | n
      · simp [bdl_nil]
      · rw [bdl_ofFn,map_sum,Finset.sum_eq_zero,smul_zero]
        intro i _
        rw [map_smul,ofL_single_of_ne,smul_zero]
        rw [List.length_ofFn]
        omega
  exact LinearMap.congr_fun h w
lemma toL_mem {p: ℕ} {T: Set (List A)} {z: (Fin p → A) →₀ ℚ}
    (hz: ∀ a ∈ z.support,List.ofFn a ∈ T) : toL p z ∈ Finsupp.supported ℚ ℚ T := by
  have h1: toL p z ∈ Finsupp.supported ℚ ℚ (List.ofFn '' (z.support: Set (Fin p → A))) := by
    rw [← Finsupp.lmapDomain_supported]
    exact ⟨z,Finsupp.mem_supported_support ℚ z,rfl⟩
  refine Finsupp.supported_mono ?_ h1
  rintro _ ⟨a,ha,rfl⟩
  exact hz a ha
lemma ofL_mem {p: ℕ} {T: Set (List A)} {w: List A →₀ ℚ} (hw: w ∈ Finsupp.supported ℚ ℚ T)
    {a: Fin p → A} (ha: a ∈ (ofL p w).support) : List.ofFn a ∈ T := by
  have h: (ofL p w) a ≠ 0 := Finsupp.mem_support_iff.1 ha
  exact hw (Finsupp.mem_support_iff.2 h)
lemma tupleExact_of_exact {T: Set (List A)} (hT: Exact T) (T': ∀ p: ℕ,Set (Fin (p + 1) → A))
    (hTT: ∀ p a,a ∈ T' p ↔ List.ofFn a ∈ T) (hne: (T' 0).Nonempty) : TupleExact T' := by
  refine ⟨hne,fun z hz h0 => ?_,fun p z hz h0 => ?_⟩
  · obtain ⟨w,hw,hwz⟩ := hT (toL _ z) (toL_mem fun a ha => (hTT _ a).1 (hz ha)) (by
      rw [bd_toL_one,h0,Finsupp.single_zero])
    refine ⟨ofL _ w,fun a ha => (hTT _ a).2 (ofL_mem hw ha),?_⟩
    rw [tbd_ofL,hwz,ofL_toL]
  · obtain ⟨w,hw,hwz⟩ := hT (toL _ z) (toL_mem fun a ha => (hTT _ a).1 (hz ha)) (by
      rw [bd_toL,h0,map_zero])
    refine ⟨ofL _ w,fun a ha => (hTT _ a).2 (ofL_mem hw ha),?_⟩
    rw [tbd_ofL,hwz,ofL_toL]
end tuples
theorem cubes_exact {J: Type u} [Finite J] {A: Type u} (π: A → J → ℤ) (hπ: Function.Surjective π)
    (H: Set (J → ℝ)) (hH: Convex ℝ H) (hne: H.Nonempty) :
    TupleExact (fun p => ({a | ∃ h ∈ H,∀ i j,|h j - (π (a i) j: ℝ)| ≤ 1 / 2} :
      Set (Fin (p + 1) → A))) := by
  refine tupleExact_of_exact (exact_TL hπ hH) _ (fun p a => ?_) ?_
  · refine exists_congr fun h => and_congr_right fun _ => ?_
    exact (List.forall_mem_ofFn_iff (P := fun b => ∀ j,|h j - (π b j: ℝ)| ≤ 1 / 2)).symm
  · obtain ⟨h,hh⟩ := hne
    obtain ⟨a,ha⟩ := hπ fun j => round (h j)
    exact ⟨fun _ => a,h,hh,fun _ j => by rw [ha]; exact abs_sub_round (h j)⟩
end Helper2b
namespace Helper3b
def cob {A: Type*} [AddCommGroup A] {n: SimplexCategory} {k: ℕ} (a: (⦋k⦌ ⟶ n) → A) :
    (⦋k + 1⦌ ⟶ n) → A :=
  fun σ => ∑ i: Fin (k + 2),(-1: ℤ) ^ (i: ℕ) • a (SimplexCategory.δ i ≫ σ)
theorem cob_pull {A: Type*} [AddCommGroup A] {n p: SimplexCategory} {k: ℕ}
    (θ: p ⟶ n) (a: (⦋k⦌ ⟶ n) → A) (σ: ⦋k + 1⦌ ⟶ p) :
    cob (fun τ => a (τ ≫ θ)) σ = cob a (σ ≫ θ) := by
  simp [cob]
def IsBoundedPair {B V: Type*} [AddCommGroup B] [NormedAddCommGroup V] (l: B →+ V)
    {k: ℕ} (Y: SSet.{u}) (κ: Y _⦋k + 2⦌ → B) (R: ℝ) (n: SimplexCategory)
    (y: Y.obj (op n)) (b: (⦋k + 1⦌ ⟶ n) → B) : Prop :=
  (∀ σ,cob b σ = κ (Y.map σ.op y)) ∧ (∀ σ,¬ Mono σ → b σ = 0) ∧
    ∃ h: (⦋k⦌ ⟶ n) → V,(∀ σ,¬ Mono σ → h σ = 0) ∧ (∀ σ,‖h σ‖ ≤ 1 / 2) ∧
      ∀ σ,‖l (b σ) - cob h σ‖ ≤ R
theorem IsBoundedPair.pull {B V: Type*} [AddCommGroup B] [NormedAddCommGroup V] {l: B →+ V}
    {k: ℕ} {Y: SSet.{u}} {κ: Y _⦋k + 2⦌ → B} {R: ℝ} {n p: SimplexCategory}
    {y: Y.obj (op n)} {b: (⦋k + 1⦌ ⟶ n) → B} (H: IsBoundedPair l Y κ R n y b) (θ: p ⟶ n) :
    IsBoundedPair l Y κ R p (Y.map θ.op y) (fun σ => b (σ ≫ θ)) := by
  obtain ⟨h1,h2,h,h3,h4,h5⟩ := H
  refine ⟨fun σ => ?_,fun σ hσ => h2 _ fun hm => hσ (mono_of_mono σ θ),
    fun σ => h (σ ≫ θ),fun σ hσ => h3 _ fun hm => hσ (mono_of_mono σ θ),
    fun σ => h4 _,fun σ => ?_⟩
  · rw [cob_pull,h1]
    simp
  · rw [cob_pull]
    exact h5 _
def boundedModel {B: Type u} {V: Type*} [AddCommGroup B] [NormedAddCommGroup V] (l: B →+ V)
    {k: ℕ} (Y: SSet.{u}) (κ: Y _⦋k + 2⦌ → B) (R: ℝ) : SSet.{u} where
  obj n := {q: Y.obj n × ((⦋k + 1⦌ ⟶ n.unop) → B) // IsBoundedPair l Y κ R n.unop q.1 q.2}
  map θ := TypeCat.ofHom fun q => ⟨(Y.map θ q.1.1,fun σ => q.1.2 (σ ≫ θ.unop)),q.2.pull θ.unop⟩
  map_id n := by
    ext q <;> simp
  map_comp θ θ' := by
    ext q <;> simp
def cone {n k: ℕ} (σ: ⦋k⦌ ⟶ ⦋n⦌) : ⦋k + 1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨Fin.cons 0 σ.toOrderHom,by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · intro _
      simp
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro hij
        simp at hij
      · intro hij
        simpa using σ.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hij)⟩
theorem delta_zero_cone {n k: ℕ} (σ: ⦋k⦌ ⟶ ⦋n⦌) : SimplexCategory.δ 0 ≫ cone σ = σ := by
  ext i
  simp [cone,SimplexCategory.δ]
  rfl
theorem delta_succ_cone {n k: ℕ} (σ: ⦋k + 1⦌ ⟶ ⦋n⦌) (i: Fin (k + 2)) :
    SimplexCategory.δ i.succ ≫ cone σ = cone (SimplexCategory.δ i ≫ σ) := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [cone,SimplexCategory.δ]
    rfl
  · simp [cone,SimplexCategory.δ]
    rfl
theorem cob_cone {A: Type*} [AddCommGroup A] {n k: ℕ} (b: (⦋k + 1⦌ ⟶ ⦋n⦌) → A)
    (σ: ⦋k + 1⦌ ⟶ ⦋n⦌) :
    b σ - cob (fun τ => b (cone τ)) σ = cob b (cone σ) := by
  simp only [cob]
  rw [Fin.sum_univ_succ (n := k + 2)]
  simp only [delta_zero_cone,delta_succ_cone,Fin.val_zero,pow_zero,one_smul,Fin.val_succ,
    pow_succ,mul_neg,mul_one,neg_smul,Finset.sum_neg_distrib]
  abel
theorem exists_real_cochain {B V: Type*} [AddCommGroup B] [NormedAddCommGroup V] (l: B →+ V)
    {n k: ℕ} (b: (⦋k + 1⦌ ⟶ ⦋n⦌) → B) (hb: ∀ σ,¬ Mono σ → b σ = 0) {R: ℝ}
    (hR: ∀ σ,‖l (cob b σ)‖ ≤ R) :
    ∃ h: (⦋k⦌ ⟶ ⦋n⦌) → V,(∀ σ,¬ Mono σ → h σ = 0) ∧ ∀ σ,‖l (b σ) - cob h σ‖ ≤ R := by
  refine ⟨fun τ => l (b (cone τ)),fun σ hσ => ?_,fun σ => ?_⟩
  · have h1: ¬ Mono (cone σ) := fun hm => hσ (by
      rw [← delta_zero_cone σ]
      infer_instance)
    simp [hb _ h1]
  · have h2: l (b σ) - cob (fun τ => l (b (cone τ))) σ = l (cob b (cone σ)) := by
      rw [← cob_cone,map_sub]
      simp [cob,map_sum,map_zsmul]
    rw [h2]
    exact hR _
theorem cob_cob {A: Type*} [AddCommGroup A] {n: SimplexCategory} {k: ℕ}
    (a: (⦋k⦌ ⟶ n) → A) (σ: ⦋k + 2⦌ ⟶ n) : cob (cob a) σ = 0 := by
  simp only [cob,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm,← Finset.sum_product']
  let P := Fin (k + 2) × Fin (k + 3)
  let S: Finset P := Finset.univ.filter fun ij => (ij.2: ℕ) ≤ (ij.1: ℕ)
  rw [Finset.univ_product_univ,← Finset.sum_add_sum_compl S,← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ: ∀ ij: P,ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)),ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S,φ,Finset.compl_filter,Finset.mem_filter_univ,Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    lia
  · rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congr_arg Prod.snd h,
      by simpa [φ,Fin.castSucc_castLT] using! congr_arg Fin.castSucc (congr_arg Prod.fst h)⟩
  · rintro ⟨i',j'⟩ hij'
    simp_rw [S,Finset.compl_filter,Finset.mem_filter_univ,not_le] at hij'
    refine ⟨(j'.pred <| ?_,Fin.castSucc i'),?_,?_⟩
    · rintro rfl
      simp only [Fin.val_zero,not_lt_zero] at hij'
    · simpa [S] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ,Fin.castLT_castSucc,Fin.succ_pred]
  · rintro ⟨i,j⟩ hij
    have h1: j ≤ Fin.castSucc i := by simpa [S] using! hij
    have h2 := SimplexCategory.δ_comp_δ'' h1
    dsimp only [φ]
    rw [← Category.assoc,← Category.assoc,h2,← neg_smul]
    congr 1
    simp only [Fin.val_succ,Fin.val_castLT,pow_succ]
    ring
theorem cob_normalized {A: Type*} [AddCommGroup A] {n: SimplexCategory} {k: ℕ}
    (a: (⦋k⦌ ⟶ n) → A) (ha: ∀ σ,¬ Mono σ → a σ = 0) (σ: ⦋k + 1⦌ ⟶ n) (hσ: ¬ Mono σ) :
    cob a σ = 0 := by
  rw [SimplexCategory.mono_iff_injective] at hσ
  obtain ⟨i,τ,rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective σ hσ
  simp only [cob]
  rw [Finset.sum_eq_add i.castSucc i.succ (ne_of_lt (Fin.castSucc_lt_succ (i := i)))]
  · rw [← Category.assoc,← Category.assoc,SimplexCategory.δ_comp_σ_self,
      SimplexCategory.δ_comp_σ_succ]
    simp [pow_succ]
  · rintro j - ⟨h1,h2⟩
    rw [ha,smul_zero]
    intro hm
    rw [SimplexCategory.mono_iff_injective] at hm
    obtain ⟨p,hp⟩ := Fin.exists_succAbove_eq h1.symm
    obtain ⟨q,hq⟩ := Fin.exists_succAbove_eq h2.symm
    have h3: p = q := by
      apply hm
      change τ.toOrderHom (i.predAbove (j.succAbove p)) = τ.toOrderHom (i.predAbove (j.succAbove q))
      rw [hp,hq]
      simp
    subst h3
    rw [hp] at hq
    exact (ne_of_lt (Fin.castSucc_lt_succ (i := i))) hq
  · simp
  · simp
theorem isBoundedPair_shift {B V: Type*} [AddCommGroup B] [NormedAddCommGroup V] (l: B →+ V)
    {k: ℕ} (Y: SSet.{u}) (κ: Y _⦋k + 2⦌ → B) (R: ℝ) (n: SimplexCategory)
    (y: Y.obj (op n)) (b: (⦋k + 1⦌ ⟶ n) → B) (a: (⦋k⦌ ⟶ n) → B)
    (hb: ∀ σ,cob b σ = κ (Y.map σ.op y)) (hs: ∀ σ,¬ Mono σ → b σ = 0)
    (ha: ∀ σ,¬ Mono σ → a σ = 0)
    (H: ∃ h: (⦋k⦌ ⟶ n) → V,(∀ σ,¬ Mono σ → h σ = 0) ∧ (∀ σ,‖h σ - l (a σ)‖ ≤ 1 / 2) ∧
      ∀ σ,‖l (b σ) - cob h σ‖ ≤ R) :
    IsBoundedPair l Y κ R n y (fun σ => b σ - cob a σ) := by
  obtain ⟨h,h1,h2,h3⟩ := H
  refine ⟨fun σ => ?_,fun σ hσ => by
    simp only [hs σ hσ,cob_normalized a ha σ hσ,sub_zero],fun σ => h σ - l (a σ),fun σ hσ => ?_,h2,fun σ => ?_⟩
  · have h4: cob (fun σ => b σ - cob a σ) σ = cob b σ - cob (cob a) σ := by
      simp [cob,smul_sub,Finset.sum_sub_distrib]
    rw [h4,cob_cob,sub_zero,hb]
  · show h σ - l (a σ) = 0
    rw [h1 σ hσ,ha σ hσ,map_zero,sub_zero]
  · have h5: l (b σ - cob a σ) - cob (fun σ => h σ - l (a σ)) σ = l (b σ) - cob h σ := by
      simp [cob,smul_sub,Finset.sum_sub_distrib,map_sum,map_zsmul]
    rw [h5]
    exact h3 σ
section models
variable {B: Type u} {V: Type*} [AddCommGroup B] [NormedAddCommGroup V] (l: B →+ V)
  {k: ℕ} (Y: SSet.{u}) (κ: Y _⦋k + 2⦌ → B) (R: ℝ)
def fullModel: SSet.{u} where
  obj n := {q: Y.obj n × ((⦋k + 1⦌ ⟶ n.unop) → B) //
    (∀ σ,cob q.2 σ = κ (Y.map σ.op q.1)) ∧ ∀ σ,¬ Mono σ → q.2 σ = 0}
  map θ := TypeCat.ofHom fun q => ⟨(Y.map θ q.1.1,fun σ => q.1.2 (σ ≫ θ.unop)),
    fun σ => by
      rw [cob_pull,q.2.1]
      simp,fun σ hσ => q.2.2 _ fun hm => hσ (mono_of_mono σ θ.unop)⟩
  map_id n := by
    ext q <;> simp
  map_comp θ θ' := by
    ext q <;> simp
def incl: boundedModel l Y κ R ⟶ fullModel Y κ where
  app n := TypeCat.ofHom fun q => ⟨q.1,q.2.1,q.2.2.1⟩
  naturality n p θ := by
    ext q <;> rfl
abbrev Coch (B: Type u) [AddCommGroup B] (k: ℕ) (n: SimplexCategory) : Type u :=
  {a: (⦋k⦌ ⟶ n) → B // ∀ σ,¬ Mono σ → a σ = 0}
def Coch.pull {n p: SimplexCategory} (a: Coch B k n) (θ: p ⟶ n) : Coch B k p :=
  ⟨fun σ => a.1 (σ ≫ θ),fun σ hσ => a.2 _ fun hm => hσ (mono_of_mono σ θ)⟩
def Near {n: SimplexCategory} (b: (⦋k + 1⦌ ⟶ n) → B) {I: Type*} (a: I → Coch B k n) : Prop :=
  ∃ h: (⦋k⦌ ⟶ n) → V,(∀ σ,¬ Mono σ → h σ = 0) ∧ (∀ i σ,‖h σ - l ((a i).1 σ)‖ ≤ 1 / 2) ∧
    ∀ σ,‖l (b σ) - cob h σ‖ ≤ R
variable {l R} in
theorem Near.pull {n p: SimplexCategory} {b: (⦋k + 1⦌ ⟶ n) → B} {I: Type*}
    {a: I → Coch B k n} (H: Near l R b a) (θ: p ⟶ n) :
    Near l R (fun σ => b (σ ≫ θ)) (fun i => (a i).pull θ) := by
  obtain ⟨h,h3,h4,h5⟩ := H
  refine ⟨fun σ => h (σ ≫ θ),fun σ hσ => h3 _ fun hm => hσ (mono_of_mono σ θ),
    fun i σ => h4 i _,fun σ => ?_⟩
  rw [cob_pull]
  exact h5 _
def tupleModel (p: ℕ) : SSet.{u} where
  obj n := {q: (fullModel Y κ).obj n × (Fin (p + 1) → Coch B k n.unop) // Near l R q.1.1.2 q.2}
  map θ := TypeCat.ofHom fun q =>
    ⟨((fullModel Y κ).map θ q.1.1,fun i => (q.1.2 i).pull θ.unop),q.2.pull θ.unop⟩
  map_id n := by
    ext q <;> simp [Coch.pull]
  map_comp θ θ' := by
    ext q <;> simp [Coch.pull]
def reindex {p q: ℕ} (f: Fin (q + 1) → Fin (p + 1)) :
    tupleModel l Y κ R p ⟶ tupleModel l Y κ R q where
  app n := TypeCat.ofHom fun x => ⟨(x.1.1,x.1.2 ∘ f),by
    obtain ⟨h,h3,h4,h5⟩ := x.2
    exact ⟨h,h3,fun i σ => h4 (f i) σ,h5⟩⟩
  naturality n p θ := by
    ext q
    rfl
def aug (p: ℕ) : tupleModel l Y κ R p ⟶ fullModel Y κ where
  app n := TypeCat.ofHom fun x => x.1.1
  naturality n p θ := by
    ext q <;> rfl
def sw {n: SimplexCategoryᵒᵖ} (t: (Δ[1] : SSet.{u}).obj n) (σ: ⦋k⦌ ⟶ n.unop) : Prop :=
  (σ ≫ SSet.stdSimplex.objEquiv t).toOrderHom 0 = 1
instance {n: SimplexCategoryᵒᵖ} (t: (Δ[1] : SSet.{u}).obj n) (σ: ⦋k⦌ ⟶ n.unop) :
    Decidable (sw t σ) := by
  unfold sw
  infer_instance
theorem sw_map {n p: SimplexCategoryᵒᵖ} (θ: n ⟶ p) (t: (Δ[1] : SSet.{u}).obj n)
    (σ: ⦋k⦌ ⟶ p.unop) : sw ((Δ[1] : SSet.{u}).map θ t) σ ↔ sw t (σ ≫ θ.unop) := Iff.rfl
def mix {n: SimplexCategoryᵒᵖ} (t: (Δ[1] : SSet.{u}).obj n) (a a': Coch B k n.unop) :
    Coch B k n.unop :=
  ⟨fun σ => if sw t σ then a.1 σ else a'.1 σ,fun σ hσ => by simp [a.2 σ hσ,a'.2 σ hσ]⟩
noncomputable def rowH (p: ℕ) :
    MonoidalCategoryStruct.tensorObj (tupleModel l Y κ R p) (Δ[1] : SSet.{u}) ⟶
      tupleModel l Y κ R p where
  app n := TypeCat.ofHom fun x => ⟨(x.1.1.1,fun i => mix x.2 (x.1.1.2 i) (x.1.1.2 0)),by
    obtain ⟨h,h3,h4,h5⟩ := x.1.2
    refine ⟨h,h3,fun i σ => ?_,h5⟩
    simp only [mix]
    split_ifs
    · exact h4 i σ
    · exact h4 0 σ⟩
  naturality n p θ := by
    ext q <;> rfl
noncomputable def rowHomotopy (p: ℕ) :
    SSet.Homotopy (reindex l Y κ R (p := p) (q := p) (fun _ => 0)) (𝟙 (tupleModel l Y κ R p)) where
  h := rowH l Y κ R p
  h₀ := by
    ext n q <;> rfl
  h₁ := by
    ext n q <;> rfl
  rel := by
    ext n q
    exact q.1.2.elim
theorem fullModel_shift {n: SimplexCategory} {y: Y.obj (op n)} {b: (⦋k + 1⦌ ⟶ n) → B}
    (H: (∀ σ,cob b σ = κ (Y.map σ.op y)) ∧ ∀ σ,¬ Mono σ → b σ = 0) (a: Coch B k n) :
    (∀ σ,cob (fun σ => b σ - cob a.1 σ) σ = κ (Y.map σ.op y)) ∧
      ∀ σ,¬ Mono σ → b σ - cob a.1 σ = 0 := by
  refine ⟨fun σ => ?_,fun σ hσ => by rw [H.2 σ hσ,cob_normalized a.1 a.2 σ hσ,sub_zero]⟩
  have h4: cob (fun σ => b σ - cob a.1 σ) σ = cob b σ - cob (cob a.1) σ := by
    simp [cob,smul_sub,Finset.sum_sub_distrib]
  rw [h4,cob_cob,sub_zero,H.1]
def shiftMap: tupleModel l Y κ R 0 ⟶ boundedModel l Y κ R where
  app n := TypeCat.ofHom fun x => ⟨(x.1.1.1.1,fun σ => x.1.1.1.2 σ - cob (x.1.2 0).1 σ),by
    obtain ⟨h,h3,h4,h5⟩ := x.2
    exact isBoundedPair_shift l Y κ R _ _ _ _ x.1.1.2.1 x.1.1.2.2 (x.1.2 0).2 ⟨h,h3,h4 0,h5⟩⟩
  naturality n p θ := by
    ext q
    refine Subtype.ext (Prod.ext rfl (funext fun σ => ?_))
    exact congrArg (fun z => q.1.1.1.2 (σ ≫ θ.unop) - z) (cob_pull θ.unop (q.1.2 0).1 σ)
def zeroSec: boundedModel l Y κ R ⟶ tupleModel l Y κ R 0 where
  app n := TypeCat.ofHom fun x => ⟨(⟨x.1,x.2.1,x.2.2.1⟩,fun _ => ⟨fun _ => 0,fun _ _ => rfl⟩),by
    obtain ⟨h,h3,h4,h5⟩ := x.2.2.2
    exact ⟨h,h3,fun _ σ => by simpa using h4 σ,h5⟩⟩
  naturality n p θ := by
    ext q <;> rfl
theorem zeroSec_aug: zeroSec l Y κ R ≫ aug l Y κ R 0 = incl l Y κ R := by
  ext n q <;> rfl
theorem zeroSec_shiftMap: zeroSec l Y κ R ≫ shiftMap l Y κ R = 𝟙 _ := by
  ext n q
  refine Subtype.ext (Prod.ext rfl (funext fun σ => ?_))
  change q.1.2 σ - cob (fun _ => 0) σ = q.1.2 σ
  simp [cob]
noncomputable def shiftH :
    MonoidalCategoryStruct.tensorObj (tupleModel l Y κ R 0) (Δ[1] : SSet.{u}) ⟶
      fullModel Y κ where
  app n := TypeCat.ofHom fun x => ⟨(x.1.1.1.1.1,fun σ => x.1.1.1.1.2 σ -
      cob (mix x.2 (x.1.1.2 0) ⟨fun _ => 0,fun _ _ => rfl⟩).1 σ),
    fullModel_shift Y κ x.1.1.1.2 _⟩
  naturality n p θ := by
    ext q
    refine Subtype.ext (Prod.ext rfl (funext fun σ => ?_))
    exact congrArg (fun z => q.1.1.1.1.2 (σ ≫ θ.unop) - z)
      (cob_pull θ.unop (mix q.2 (q.1.1.2 0) ⟨fun _ => 0,fun _ _ => rfl⟩).1 σ)
noncomputable def shiftHomotopy :
    SSet.Homotopy (aug l Y κ R 0) (shiftMap l Y κ R ≫ incl l Y κ R) where
  h := shiftH l Y κ R
  h₀ := by
    ext n q
    refine Subtype.ext (Prod.ext rfl (funext fun σ => ?_))
    change q.1.1.1.2 σ - cob (fun _ => 0) σ = q.1.1.1.2 σ
    simp [cob]
  h₁ := by
    ext n q <;> rfl
  rel := by
    ext n q
    exact q.1.2.elim
theorem incl_of_aug (H: RationalEquivalence (aug l Y κ R 0)) :
    RationalEquivalence (incl l Y κ R) := by
  intro n
  have h1: IsIso (SSet.homologyMap (aug l Y κ R 0) coeff.{u} n) := H n
  have h2 := (shiftHomotopy l Y κ R).congr_homologyMap coeff.{u} n
  rw [SSet.homologyMap_comp] at h2
  have h3 := congrArg (fun f => SSet.homologyMap f coeff.{u} n) (zeroSec_shiftMap l Y κ R)
  simp only [SSet.homologyMap_comp,SSet.homologyMap_id] at h3
  have h4 := congrArg (fun f => SSet.homologyMap f coeff.{u} n) (zeroSec_aug l Y κ R)
  simp only [SSet.homologyMap_comp] at h4
  have h5: IsSplitMono (SSet.homologyMap (zeroSec l Y κ R) coeff.{u} n) := ⟨⟨⟨_,h3⟩⟩⟩
  have h6: Mono (SSet.homologyMap (incl l Y κ R) coeff.{u} n) := by
    rw [← h4]
    infer_instance
  have h7: Epi (SSet.homologyMap (incl l Y κ R) coeff.{u} n) := by
    have: Epi (SSet.homologyMap (shiftMap l Y κ R) coeff.{u} n ≫
        SSet.homologyMap (incl l Y κ R) coeff.{u} n) := by
      rw [← h2]
      infer_instance
    exact epi_of_epi (SSet.homologyMap (shiftMap l Y κ R) coeff.{u} n) _
  exact isIso_of_mono_of_epi _
def face (p: ℕ) (i: Fin (p + 2)) : tupleModel l Y κ R (p + 1) ⟶ tupleModel l Y κ R p :=
  reindex l Y κ R i.succAbove
theorem diag_isIso (p n: ℕ) : IsIso (SSet.homologyMap
    (reindex l Y κ R (p := 0) (q := p) (fun _ => 0)) coeff.{u} n) := by
  have h1: reindex l Y κ R (p := 0) (q := p) (fun _ => 0) ≫
      reindex l Y κ R (p := p) (q := 0) (fun _ => 0) = 𝟙 _ := by
    ext m q
    refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
    obtain rfl: i = 0 := Fin.fin_one_eq_zero i
    rfl
  have h2: reindex l Y κ R (p := p) (q := 0) (fun _ => 0) ≫
      reindex l Y κ R (p := 0) (q := p) (fun _ => 0) =
        reindex l Y κ R (p := p) (q := p) (fun _ => 0) := rfl
  have h3 := (rowHomotopy l Y κ R p).congr_homologyMap coeff.{u} n
  rw [← h2] at h3
  have h4 := congrArg (fun f => SSet.homologyMap f coeff.{u} n) h1
  simp only [SSet.homologyMap_comp,SSet.homologyMap_id] at h3 h4
  exact ⟨_,h4,h3⟩
theorem diag_face (p n: ℕ) (i: Fin (p + 2)) :
    SSet.homologyMap (reindex l Y κ R (p := 0) (q := p + 1) (fun _ => 0)) coeff.{u} n ≫
      SSet.homologyMap (face l Y κ R p i) coeff.{u} n =
    SSet.homologyMap (reindex l Y κ R (p := 0) (q := p) (fun _ => 0)) coeff.{u} n := by
  rw [← SSet.homologyMap_comp]
  rfl
theorem face_isIso (p n: ℕ) (i: Fin (p + 2)) :
    IsIso (SSet.homologyMap (face l Y κ R p i) coeff.{u} n) := by
  have h1 := diag_isIso l Y κ R (p + 1) n
  have h2 := diag_isIso l Y κ R p n
  exact IsIso.of_isIso_fac_left (diag_face l Y κ R p n i)
theorem face_eq (p n: ℕ) (i: Fin (p + 2)) :
    SSet.homologyMap (face l Y κ R p i) coeff.{u} n =
      SSet.homologyMap (face l Y κ R p 0) coeff.{u} n := by
  have h1 := diag_isIso l Y κ R (p + 1) n
  rw [← cancel_epi (SSet.homologyMap (reindex l Y κ R (p := 0) (q := p + 1) (fun _ => 0))
    coeff.{u} n),diag_face,diag_face]
noncomputable def bd (p: ℕ) : (tupleModel l Y κ R (p + 1)).chainComplex coeff.{u} ⟶
    (tupleModel l Y κ R p).chainComplex coeff.{u} :=
  ∑ i: Fin (p + 2),(-1: ℤ) ^ (i: ℕ) • SSet.chainComplexMap (face l Y κ R p i) coeff.{u}
theorem bd_homology (p: ℕ) (hp: Odd p) (n: ℕ) :
    IsIso (HomologicalComplex.homologyMap (bd l Y κ R p) n) := by
  have h1: HomologicalComplex.homologyMap (bd l Y κ R p) n =
      SSet.homologyMap (face l Y κ R p 0) coeff.{u} n := by
    have h2: HomologicalComplex.homologyMap (bd l Y κ R p) n =
        ∑ i: Fin (p + 2),(-1: ℤ) ^ (i: ℕ) • SSet.homologyMap (face l Y κ R p i) coeff.{u} n := by
      change (HomologicalComplex.homologyFunctor _ _ n).map (bd l Y κ R p) = _
      simp only [bd,Functor.map_sum,Functor.map_zsmul]
      rfl
    rw [h2]
    simp only [face_eq l Y κ R p n,← Finset.sum_smul]
    have h3: ∑ i: Fin (p + 2),(-1: ℤ) ^ (i: ℕ) = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (-1: ℤ) ^ i),neg_one_geom_sum]
      simp [Nat.even_add_one,hp,parity_simps]
    rw [h3,one_smul]
  rw [h1]
  exact face_isIso l Y κ R p n 0
end models
noncomputable def tbd (A: Type u) (p: ℕ) : ((Fin (p + 2) → A) →₀ ℚ) →ₗ[ℚ] ((Fin (p + 1) → A) →₀ ℚ) :=
  ∑ i: Fin (p + 2),(-1: ℚ) ^ (i: ℕ) • Finsupp.lmapDomain ℚ ℚ (fun a: Fin (p + 2) → A => a ∘ i.succAbove)
def TupleExact {A: Type u} (T: ∀ p: ℕ,Set (Fin (p + 1) → A)) : Prop :=
  (T 0).Nonempty ∧
  (∀ z: (Fin 1 → A) →₀ ℚ,(z.support: Set (Fin 1 → A)) ⊆ T 0 → z.sum (fun _ c => c) = 0 →
    ∃ w: (Fin 2 → A) →₀ ℚ,(w.support: Set (Fin 2 → A)) ⊆ T 1 ∧ tbd A 0 w = z) ∧
  ∀ p,∀ z: (Fin (p + 2) → A) →₀ ℚ,(z.support: Set (Fin (p + 2) → A)) ⊆ T (p + 1) → tbd A p z = 0 →
    ∃ w: (Fin (p + 3) → A) →₀ ℚ,(w.support: Set (Fin (p + 3) → A)) ⊆ T (p + 2) ∧ tbd A (p + 1) w = z
section fibre
variable {S A: Type u} (P: S → ∀ p: ℕ,(Fin (p + 1) → A) → Prop)
  (hP: ∀ s p a,P s (p + 1) a → ∀ i: Fin (p + 2),P s p (a ∘ i.succAbove))
abbrev Tot (p: ℕ) : Type u := {q: S × (Fin (p + 1) → A) // P q.1 p q.2}
def tface (p: ℕ) (i: Fin (p + 2)) (q: Tot P (p + 1)) : Tot P p :=
  ⟨(q.1.1,q.1.2 ∘ i.succAbove),hP _ _ _ q.2 i⟩
noncomputable def tD (p: ℕ) : (Tot P (p + 1) →₀ ℚ) →ₗ[ℚ] (Tot P p →₀ ℚ) :=
  ∑ i: Fin (p + 2),(-1: ℚ) ^ (i: ℕ) • Finsupp.lmapDomain ℚ ℚ (tface P hP p i)
open Classical in
noncomputable def res (s: S) (p: ℕ) : (Tot P p →₀ ℚ) →ₗ[ℚ] ((Fin (p + 1) → A) →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun q => if q.1.1 = s then Finsupp.single q.1.2 1 else 0)
open Classical in
noncomputable def ext' (s: S) (p: ℕ) : ((Fin (p + 1) → A) →₀ ℚ) →ₗ[ℚ] (Tot P p →₀ ℚ) :=
  Finsupp.linearCombination ℚ
    (fun a => if h: P s p a then Finsupp.single ⟨(s,a),h⟩ 1 else 0)
theorem tbd_single (p: ℕ) (a: Fin (p + 2) → A) (c: ℚ) : tbd A p (Finsupp.single a c) =
    ∑ i: Fin (p + 2),(-1: ℚ) ^ (i: ℕ) • Finsupp.single (a ∘ i.succAbove) c := by
  simp only [tbd,LinearMap.sum_apply,LinearMap.smul_apply,Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
theorem tD_single (p: ℕ) (q: Tot P (p + 1)) (c: ℚ) : tD P hP p (Finsupp.single q c) =
    ∑ i: Fin (p + 2),(-1: ℚ) ^ (i: ℕ) • Finsupp.single (tface P hP p i q) c := by
  simp only [tD,LinearMap.sum_apply,LinearMap.smul_apply,Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
theorem res_pos (s: S) (p: ℕ) (q: Tot P p) (c: ℚ) (h: q.1.1 = s) :
    res P s p (Finsupp.single q c) = Finsupp.single q.1.2 c := by
  simp only [res,Finsupp.linearCombination_single]
  rw [if_pos h,Finsupp.smul_single,smul_eq_mul,mul_one]
theorem res_neg (s: S) (p: ℕ) (q: Tot P p) (c: ℚ) (h: ¬ q.1.1 = s) :
    res P s p (Finsupp.single q c) = 0 := by
  simp only [res,Finsupp.linearCombination_single]
  rw [if_neg h,smul_zero]
theorem ext_pos (s: S) (p: ℕ) (a: Fin (p + 1) → A) (c: ℚ) (h: P s p a) :
    ext' P s p (Finsupp.single a c) = Finsupp.single ⟨(s,a),h⟩ c := by
  simp only [ext',Finsupp.linearCombination_single]
  rw [dif_pos h,Finsupp.smul_single,smul_eq_mul,mul_one]
theorem res_tD (s: S) (p: ℕ) (z: Tot P (p + 1) →₀ ℚ) :
    tbd A p (res P s (p + 1) z) = res P s p (tD P hP p z) := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add f g hf hg => rw [map_add,map_add,map_add,map_add,hf,hg]
  | single q c =>
    rw [tD_single,map_sum]
    by_cases h: q.1.1 = s
    · rw [res_pos P s _ q c h,tbd_single]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,res_pos P s p (tface P hP p i q) c h]
      rfl
    · rw [res_neg P s _ q c h,map_zero]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      rw [map_smul,res_neg P s p (tface P hP p i q) c h,smul_zero]
theorem tD_ext (s: S) (p: ℕ) (w: (Fin (p + 2) → A) →₀ ℚ)
    (hw: ∀ a ∈ w.support,P s (p + 1) a) :
    tD P hP p (ext' P s (p + 1) w) = ext' P s p (tbd A p w) := by
  have h1: ∑ a ∈ w.support,Finsupp.single a (w a) = w := Finsupp.sum_single w
  have h2: ∀ a ∈ w.support,tD P hP p (ext' P s (p + 1) (Finsupp.single a (w a))) =
      ext' P s p (tbd A p (Finsupp.single a (w a))) := by
    intro a ha
    rw [ext_pos P s _ a _ (hw a ha),tD_single,tbd_single,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,ext_pos P s p (a ∘ i.succAbove) _ (hP _ _ _ (hw a ha) i)]
    rfl
  have h3 := Finset.sum_congr rfl h2
  rw [← map_sum,← map_sum,← map_sum,← map_sum,h1] at h3
  exact h3
theorem res_support (s: S) (p: ℕ) (z: Tot P p →₀ ℚ) :
    ∀ a ∈ (res P s p z).support,P s p a := by
  have h: res P s p z ∈ Finsupp.supported ℚ ℚ {a | P s p a} := by
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | single q c =>
      by_cases h: q.1.1 = s
      · rw [res_pos P s p q c h]
        subst h
        exact Finsupp.single_mem_supported ℚ c q.2
      · rw [res_neg P s p q c h]
        exact zero_mem _
  exact fun a ha => (Finsupp.mem_supported ℚ _).1 h ha
theorem sum_ext_res (p: ℕ) (z: Tot P p →₀ ℚ) (F: Finset S)
    (hF: ∀ q ∈ z.support,q.1.1 ∈ F) : ∑ s ∈ F,ext' P s p (res P s p z) = z := by
  have h1: ∑ q ∈ z.support,Finsupp.single q (z q) = z := Finsupp.sum_single z
  have h2: ∀ q ∈ z.support,∑ s ∈ F,ext' P s p (res P s p (Finsupp.single q (z q))) =
      Finsupp.single q (z q) := by
    intro q hq
    rw [Finset.sum_eq_single q.1.1]
    · rw [res_pos P _ p q _ rfl,ext_pos P _ p _ _ q.2]
    · intro s _ hs
      rw [res_neg P s p q _ (Ne.symm hs),map_zero]
    · intro h
      exact (h (hF q hq)).elim
  have h3 := Finset.sum_congr rfl h2
  rw [Finset.sum_comm,h1] at h3
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) h3
  rw [← map_sum,← map_sum,h1]
theorem fibre_exact (H: ∀ s,TupleExact (fun p => {a | P s p a})) (p: ℕ)
    (z: Tot P (p + 1) →₀ ℚ) (hz: tD P hP p z = 0) : ∃ w,tD P hP (p + 1) w = z := by
  classical
  have h1: ∀ s,∃ w: (Fin (p + 3) → A) →₀ ℚ,(∀ a ∈ w.support,P s (p + 2) a) ∧
      tbd A (p + 1) w = res P s (p + 1) z := fun s => by
    obtain ⟨w,hw,hw'⟩ := (H s).2.2 p (res P s (p + 1) z)
      (fun a ha => res_support P s (p + 1) z a ha) (by rw [res_tD P hP,hz,map_zero])
    exact ⟨w,fun a ha => hw ha,hw'⟩
  choose w hw hw' using h1
  refine ⟨∑ s ∈ z.support.image fun q => q.1.1,ext' P s (p + 2) (w s),?_⟩
  rw [map_sum]
  simp only [tD_ext P hP _ _ _ (hw _),hw']
  exact sum_ext_res P (p + 1) z _ fun q hq => Finset.mem_image_of_mem _ hq
theorem res_sum (s: S) (z: Tot P 0 →₀ ℚ) : (res P s 0 z).sum (fun _ c => c) =
    Finsupp.lmapDomain ℚ ℚ (fun q: Tot P 0 => q.1.1) z s := by
  have h2: ∀ x y: (Fin 1 → A) →₀ ℚ,(x + y).sum (fun _ c => c) =
      x.sum (fun _ c => c) + y.sum (fun _ c => c) := fun x y =>
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]; rfl
  | add f g hf hg => rw [map_add,map_add,h2,hf,hg]; rfl
  | single q c =>
    rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    by_cases h: q.1.1 = s
    · rw [res_pos P s 0 q c h,Finsupp.sum_single_index rfl,h,Finsupp.single_eq_same]
    · rw [res_neg P s 0 q c h,Finsupp.single_eq_of_ne (Ne.symm h)]
      rfl
theorem fst_tD (z: Tot P 1 →₀ ℚ) :
    Finsupp.lmapDomain ℚ ℚ (fun q: Tot P 0 => q.1.1) (tD P hP 0 z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add,map_add,hf,hg,add_zero]
  | single q c =>
    have h: ∀ i: Fin (0 + 2),Finsupp.lmapDomain ℚ ℚ (fun q: Tot P 0 => q.1.1)
        ((-1: ℚ) ^ (i: ℕ) • Finsupp.single (tface P hP 0 i q) c) =
        (-1: ℚ) ^ (i: ℕ) • Finsupp.single q.1.1 c := fun i => by
      rw [map_smul,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
      rfl
    rw [tD_single,map_sum,Finset.sum_congr rfl fun i _ => h i,← Finset.sum_smul]
    have h0: ∑ i: Fin (0 + 2),(-1: ℚ) ^ (i: ℕ) = 0 := by
      rw [Fin.sum_univ_two]
      norm_num
    rw [h0,zero_smul]
theorem fibre_exact_zero (H: ∀ s,TupleExact (fun p => {a | P s p a}))
    (z: Tot P 0 →₀ ℚ) (hz: Finsupp.lmapDomain ℚ ℚ (fun q: Tot P 0 => q.1.1) z = 0) :
    ∃ w,tD P hP 0 w = z := by
  classical
  have h1: ∀ s,∃ w: (Fin 2 → A) →₀ ℚ,(∀ a ∈ w.support,P s 1 a) ∧
      tbd A 0 w = res P s 0 z := fun s => by
    obtain ⟨w,hw,hw'⟩ := (H s).2.1 (res P s 0 z)
      (fun a ha => res_support P s 0 z a ha) (by rw [res_sum,hz]; rfl)
    exact ⟨w,fun a ha => hw ha,hw'⟩
  choose w hw hw' using h1
  refine ⟨∑ s ∈ z.support.image fun q => q.1.1,ext' P s 1 (w s),?_⟩
  rw [map_sum]
  simp only [tD_ext P hP _ _ _ (hw _),hw']
  exact sum_ext_res P 0 z _ fun q hq => Finset.mem_image_of_mem _ hq
end fibre
section chains
noncomputable def psi (X: SSet.{u}) (n: ℕ) :
    (X _⦋n⦌ →₀ ℚ) →ₗ[ℚ] ((X.chainComplex coeff.{u}).X n) :=
  Finsupp.linearCombination ℚ
    (fun x => (X.ιChainComplex (R := coeff.{u}) x).hom (ULift.up (1: ℚ)))
theorem psi_natural {X Y: SSet.{u}} (f: X ⟶ Y) (n: ℕ) (z: X _⦋n⦌ →₀ ℚ) :
    ((SSet.chainComplexMap f coeff.{u}).f n).hom (psi X n z) =
      psi Y n (Finsupp.lmapDomain ℚ ℚ (fun x => f.app (op ⦋n⦌) x) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | single x c =>
    have h := congrArg (fun g => ModuleCat.Hom.hom g (ULift.up (1: ℚ)))
      (SSet.ι_chainComplexMap_f X Y f coeff.{u} x)
    simp only [psi,Finsupp.linearCombination_single,map_smul,Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    exact congrArg (fun v => c • v) h
theorem psi_bijective (X: SSet.{u}) (n: ℕ) : Function.Bijective (psi X n) := by
  let g: ∀ x: X _⦋n⦌,coeff.{u} ⟶ ModuleCat.of ℚ (X _⦋n⦌ →₀ ℚ) := fun x =>
    ModuleCat.ofHom ((Finsupp.lsingle x).comp ULift.moduleEquiv.toLinearMap)
  let v: (X.chainComplex coeff.{u}).X n ⟶ ModuleCat.of ℚ (X _⦋n⦌ →₀ ℚ) :=
    (X.isColimitChainComplexXCofan coeff.{u} n).desc (Limits.Cofan.mk _ g)
  have hv: ∀ x,X.ιChainComplex x ≫ v = g x := fun x =>
    (X.isColimitChainComplexXCofan coeff.{u} n).fac (Limits.Cofan.mk _ g) ⟨x⟩
  have h1: ∀ z,v.hom (psi X n z) = z := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add,hf,hg]
    | single x c =>
      have h := congrArg (fun g => g.hom (ULift.up (1: ℚ))) (hv x)
      have h': v.hom ((X.ιChainComplex (R := coeff.{u}) x).hom (ULift.up (1: ℚ))) = Finsupp.single x 1 := h
      simp only [psi,Finsupp.linearCombination_single,map_smul]
      rw [h']
      simp
  have h2: v ≫ ModuleCat.ofHom (psi X n) = 𝟙 _ := by
    apply SSet.chainComplex_hom_ext
    intro x
    rw [reassoc_of% (hv x)]
    ext r
    simp only [g,psi,ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_ofHom,
      Finsupp.lsingle_apply,Finsupp.linearCombination_single,Category.comp_id]
    rw [← map_smul]
    congr 1
    ext
    simp
  refine ⟨fun z z' h => by rw [← h1 z,h,h1 z'],fun x => ⟨v.hom x,?_⟩⟩
  exact congrArg (fun g => g.hom x) h2
end chains
def AugmentedIso: Prop :=
  ∀ (L: ChainComplex (ModuleCat.{u} ℚ) ℕ) (K: ℕ → ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (ε: K 0 ⟶ L) (d: ∀ p,K (p + 1) ⟶ K p) (_: d 0 ≫ ε = 0) (_: ∀ p,d (p + 1) ≫ d p = 0)
    (_: ∀ n,Function.Surjective ((ε.f n).hom))
    (_: ∀ n x,(ε.f n).hom x = 0 → ∃ y,((d 0).f n).hom y = x)
    (_: ∀ p n x,((d p).f n).hom x = 0 → ∃ y,((d (p + 1)).f n).hom y = x)
    (_: ∀ p,Odd p → ∀ i,IsIso (HomologicalComplex.homologyMap (d p) i)),
    ∀ i,IsIso (HomologicalComplex.homologyMap ε i)
def CubesExact: Prop :=
  ∀ {J: Type u} [Finite J] {A: Type u} (π: A → J → ℤ) (_: Function.Surjective π)
    (H: Set (J → ℝ)) (_: Convex ℝ H) (_: H.Nonempty),
    TupleExact (A := A) (fun p => {a | ∃ h ∈ H,∀ i j,abs (h j - (π (a i) j: ℝ)) ≤ 1 / 2})
theorem sign_smul {M: Type*} [AddCommGroup M] [Module ℚ M] (m: ℕ) (v: M) :
    ((-1: ℤ) ^ m) • v = ((-1: ℚ) ^ m) • v := by
  rcases Nat.even_or_odd m with h | h <;> simp [h.neg_one_pow]
theorem tD_tD {S A: Type u} (P: S → ∀ p: ℕ,(Fin (p + 1) → A) → Prop)
    (hP: ∀ s p a,P s (p + 1) a → ∀ i: Fin (p + 2),P s p (a ∘ i.succAbove)) (p: ℕ)
    (z: Tot P (p + 2) →₀ ℚ) : tD P hP p (tD P hP (p + 1) z) = 0 := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add,map_add,hf,hg,add_zero]
  | single q c =>
    let φ: (⦋p⦌ ⟶ ⦋p + 2⦌) → (Tot P p →₀ ℚ) := fun σ =>
      if h: P q.1.1 p (q.1.2 ∘ σ.toOrderHom) then
        Finsupp.single ⟨(q.1.1,q.1.2 ∘ σ.toOrderHom),h⟩ c else 0
    have h1 := cob_cob φ (𝟙 ⦋p + 2⦌)
    rw [tD_single,map_sum,← h1]
    simp only [cob]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,tD_single,sign_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sign_smul]
    congr 1
    have h9: P q.1.1 p (q.1.2 ∘
        (SimplexCategory.δ i ≫ SimplexCategory.δ j ≫ 𝟙 ⦋p + 2⦌).toOrderHom) :=
      (tface P hP p i (tface P hP (p + 1) j q)).2
    have h10: φ (SimplexCategory.δ i ≫ SimplexCategory.δ j ≫ 𝟙 ⦋p + 2⦌) =
        Finsupp.single ⟨(q.1.1,_),h9⟩ c := dif_pos h9
    exact h10.symm
section assembly
variable {B: Type u} {V: Type*} [AddCommGroup B] [NormedAddCommGroup V] (l: B →+ V)
  {k: ℕ} (Y: SSet.{u}) (κ: Y _⦋k + 2⦌ → B) (R: ℝ)
abbrev PP (n: ℕ) (s: (fullModel Y κ).obj (op ⦋n⦌)) (p: ℕ)
    (a: Fin (p + 1) → Coch B k ⦋n⦌) : Prop := Near l R s.1.2 a
theorem hPP (n: ℕ) (s: (fullModel Y κ).obj (op ⦋n⦌)) (p: ℕ)
    (a: Fin (p + 2) → Coch B k ⦋n⦌) (H: PP l Y κ R n s (p + 1) a) (i: Fin (p + 2)) :
    PP l Y κ R n s p (a ∘ i.succAbove) := by
  obtain ⟨h,h3,h4,h5⟩ := H
  exact ⟨h,h3,fun j σ => h4 _ σ,h5⟩
theorem bd_psi (p n: ℕ) (z: Tot (PP l Y κ R n) (p + 1) →₀ ℚ) :
    ((bd l Y κ R p).f n).hom (psi (tupleModel l Y κ R (p + 1)) n z) =
      psi (tupleModel l Y κ R p) n (tD (PP l Y κ R n) (hPP l Y κ R n) p z) := by
  have h1: (bd l Y κ R p).f n = ∑ i: Fin (p + 2),(-1: ℤ) ^ (i: ℕ) •
      (SSet.chainComplexMap (face l Y κ R p i) coeff.{u}).f n := by
    change (HomologicalComplex.eval _ _ n).map (bd l Y κ R p) = _
    simp only [bd,Functor.map_sum,Functor.map_zsmul]
    rfl
  have h2: tD (PP l Y κ R n) (hPP l Y κ R n) p z = ∑ i: Fin (p + 2),(-1: ℚ) ^ (i: ℕ) •
      Finsupp.lmapDomain ℚ ℚ (tface (PP l Y κ R n) (hPP l Y κ R n) p i) z := by
    simp only [tD,LinearMap.sum_apply,LinearMap.smul_apply]
  have h3: ∀ w: Fin (p + 2) → ((tupleModel l Y κ R p) _⦋n⦌ →₀ ℚ),
      psi (tupleModel l Y κ R p) n (∑ i: Fin (p + 2),(-1: ℚ) ^ (i: ℕ) • w i) =
        ∑ i: Fin (p + 2),(-1: ℚ) ^ (i: ℕ) • psi (tupleModel l Y κ R p) n (w i) := fun w => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [h1,h2,ModuleCat.hom_sum,LinearMap.sum_apply]
  refine Eq.trans ?_ (h3 fun i =>
    Finsupp.lmapDomain ℚ ℚ (tface (PP l Y κ R n) (hPP l Y κ R n) p i) z).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (sign_smul (i: ℕ) _)
  exact congrArg (fun v => (-1: ℤ) ^ (i: ℕ) • v) (psi_natural (face l Y κ R p i) n z)
theorem aug_psi (n: ℕ) (z: Tot (PP l Y κ R n) 0 →₀ ℚ) :
    ((SSet.chainComplexMap (aug l Y κ R 0) coeff.{u}).f n).hom (psi (tupleModel l Y κ R 0) n z) =
      psi (fullModel Y κ) n
        (Finsupp.lmapDomain ℚ ℚ (fun q: Tot (PP l Y κ R n) 0 => q.1.1) z) :=
  psi_natural (aug l Y κ R 0) n z
theorem bd_aug: bd l Y κ R 0 ≫ SSet.chainComplexMap (aug l Y κ R 0) coeff.{u} = 0 := by
  ext n x
  obtain ⟨z,rfl⟩ := (psi_bijective _ n).2 x
  change ((SSet.chainComplexMap (aug l Y κ R 0) coeff.{u}).f n).hom
    (((bd l Y κ R 0).f n).hom (psi (tupleModel l Y κ R 1) n z)) = 0
  refine (congrArg (fun v => ((SSet.chainComplexMap (aug l Y κ R 0) coeff.{u}).f n).hom v)
    (bd_psi l Y κ R 0 n z)).trans ((aug_psi l Y κ R n _).trans ?_)
  exact (congrArg (fun v => psi (fullModel Y κ) n v)
    (fst_tD (PP l Y κ R n) (hPP l Y κ R n) z)).trans (map_zero _)
theorem bd_bd (p: ℕ) : bd l Y κ R (p + 1) ≫ bd l Y κ R p = 0 := by
  ext n x
  obtain ⟨z,rfl⟩ := (psi_bijective _ n).2 x
  change ((bd l Y κ R p).f n).hom
    (((bd l Y κ R (p + 1)).f n).hom (psi (tupleModel l Y κ R (p + 2)) n z)) = 0
  refine (congrArg (fun v => ((bd l Y κ R p).f n).hom v)
    (bd_psi l Y κ R (p + 1) n z)).trans ((bd_psi l Y κ R p n _).trans ?_)
  exact (congrArg (fun v => psi (tupleModel l Y κ R p) n v)
    (tD_tD (PP l Y κ R n) (hPP l Y κ R n) p z)).trans (map_zero _)
theorem aug_rationalEquivalence (hA: AugmentedIso.{u})
    (H: ∀ (n: ℕ) (s: (fullModel Y κ).obj (op ⦋n⦌)),
      TupleExact (fun p => {a | PP l Y κ R n s p a})) :
    RationalEquivalence (aug l Y κ R 0) := by
  refine hA _ (fun p => (tupleModel l Y κ R p).chainComplex coeff.{u})
    (SSet.chainComplexMap (aug l Y κ R 0) coeff.{u}) (bd l Y κ R) (bd_aug l Y κ R)
    (bd_bd l Y κ R) (fun n x => ?_) (fun n x hx => ?_) (fun p n x hx => ?_)
    (bd_homology l Y κ R)
  · obtain ⟨z,rfl⟩ := (psi_bijective _ n).2 x
    have h1: Function.Surjective (fun q: Tot (PP l Y κ R n) 0 => q.1.1) := fun s => by
      obtain ⟨a,ha⟩ := (H n s).1
      exact ⟨⟨(s,a),ha⟩,rfl⟩
    obtain ⟨w,hw⟩ := Finsupp.mapDomain_surjective h1 z
    refine ⟨psi _ n w,?_⟩
    rw [aug_psi]
    exact congrArg _ hw
  · obtain ⟨z,rfl⟩ := (psi_bijective _ n).2 x
    replace hx := (aug_psi l Y κ R n z).symm.trans hx
    have h1 := (psi_bijective _ n).1 (hx.trans (map_zero _).symm)
    obtain ⟨w,hw⟩ := fibre_exact_zero (PP l Y κ R n) (hPP l Y κ R n) (H n) z h1
    exact ⟨psi _ n w,(bd_psi l Y κ R 0 n w).trans (congrArg (fun v => psi _ n v) hw)⟩
  · obtain ⟨z,rfl⟩ := (psi_bijective _ n).2 x
    replace hx := (bd_psi l Y κ R p n z).symm.trans hx
    have h1 := (psi_bijective _ n).1 (hx.trans (map_zero _).symm)
    obtain ⟨w,hw⟩ := fibre_exact (PP l Y κ R n) (hPP l Y κ R n) (H n) p z h1
    exact ⟨psi _ n w,(bd_psi l Y κ R (p + 1) n w).trans (congrArg (fun v => psi _ n v) hw)⟩
end assembly
theorem near_exact (hB: CubesExact.{u}) {B: Type u} [AddCommGroup B] {r k: ℕ}
    (e: B →+ (Fin r → ℤ)) (he: Function.Surjective e) (l: B →+ (Fin r → ℝ))
    (hl: ∀ b i,l b i = (e b i: ℝ)) (Y: SSet.{u}) (κ: Y _⦋k + 2⦌ → B) (R: ℝ)
    (hκ: ∀ y,‖l (κ y)‖ ≤ R) (n: ℕ) (s: (fullModel Y κ).obj (op ⦋n⦌)) :
    TupleExact (fun p => {a | PP l Y κ R n s p a}) := by
  classical
  let J := ULift.{u} ({σ: ⦋k⦌ ⟶ ⦋n⦌ // Mono σ} × Fin r)
  let π: Coch B k ⦋n⦌ → J → ℤ := fun a j => e (a.1 j.down.1.1) j.down.2
  let ex: (J → ℝ) → (⦋k⦌ ⟶ ⦋n⦌) → (Fin r → ℝ) :=
    fun h σ i => if hm: Mono σ then h ⟨(⟨σ,hm⟩,i)⟩ else 0
  let H: Set (J → ℝ) := {h | ∀ σ,‖l (s.1.2 σ) - cob (ex h) σ‖ ≤ R}
  have hπ: Function.Surjective π := by
    intro f
    choose g hg using fun σ: {σ: ⦋k⦌ ⟶ ⦋n⦌ // Mono σ} => he (fun i => f ⟨(σ,i)⟩)
    refine ⟨⟨fun σ => if hm: Mono σ then g ⟨σ,hm⟩ else 0,fun σ hσ => dif_neg hσ⟩,?_⟩
    funext j
    obtain ⟨⟨⟨σ,hm⟩,i⟩⟩ := j
    simp [π,hm,hg]
  have hH: Convex ℝ H := by
    intro h hh h' hh' α β hα hβ hαβ σ
    have h1: ex (α • h + β • h') = α • ex h + β • ex h' := by
      funext τ i
      by_cases hm: Mono τ <;> simp [ex,hm]
    have h2: cob (α • ex h + β • ex h') σ = α • cob (ex h) σ + β • cob (ex h') σ := by
      simp only [cob,Pi.add_apply,Pi.smul_apply,smul_add,Finset.sum_add_distrib,
        Finset.smul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    have h3: l (s.1.2 σ) - cob (ex (α • h + β • h')) σ =
        α • (l (s.1.2 σ) - cob (ex h) σ) + β • (l (s.1.2 σ) - cob (ex h') σ) := by
      have h4: l (s.1.2 σ) = α • l (s.1.2 σ) + β • l (s.1.2 σ) := by
        rw [← add_smul,hαβ,one_smul]
      rw [h1,h2,smul_sub,smul_sub]
      nth_rewrite 1 [h4]
      abel
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hα,Real.norm_of_nonneg hβ]
    have h5 := mul_le_mul_of_nonneg_left (hh σ) hα
    have h6 := mul_le_mul_of_nonneg_left (hh' σ) hβ
    have h7: α * R + β * R = R := by rw [← add_mul,hαβ,one_mul]
    linarith
  have hex: ∀ h: (⦋k⦌ ⟶ ⦋n⦌) → (Fin r → ℝ),(∀ σ,¬ Mono σ → h σ = 0) →
      ex (fun j => h j.down.1.1 j.down.2) = h := by
    intro h hh
    funext σ i
    by_cases hm: Mono σ
    · simp [ex,hm]
    · simp [ex,hm,hh σ hm]
  have hne: H.Nonempty := by
    obtain ⟨h,h1,h2⟩ := exists_real_cochain l s.1.2 s.2.2 (R := R)
      (fun σ => by rw [s.2.1]; exact hκ _)
    refine ⟨fun j => h j.down.1.1 j.down.2,fun σ => ?_⟩
    rw [hex h h1]
    exact h2 σ
  have hnorm: ∀ (x: Fin r → ℝ) (b: B),
      ‖x - l b‖ ≤ 1 / 2 ↔ ∀ i,abs (x i - (e b i: ℝ)) ≤ 1 / 2 := by
    intro x b
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    simp [Real.norm_eq_abs,hl]
  have heq: (fun p => {a | PP l Y κ R n s p a} : ∀ p: ℕ,Set (Fin (p + 1) → Coch B k ⦋n⦌)) =
      fun p => {a | ∃ h ∈ H,∀ i j,abs (h j - (π (a i) j: ℝ)) ≤ 1 / 2} := by
    funext p
    ext a
    constructor
    · rintro ⟨h,h3,h4,h5⟩
      refine ⟨fun j => h j.down.1.1 j.down.2,fun σ => ?_,fun i j => ?_⟩
      · rw [hex h h3]
        exact h5 σ
      · exact (hnorm _ _).1 (h4 i j.down.1.1) j.down.2
    · rintro ⟨h,h3,h4⟩
      refine ⟨ex h,fun σ hσ => ?_,fun i σ => ?_,h3⟩
      · funext i
        simp [ex,hσ]
      · by_cases hm: Mono σ
        · refine (hnorm _ _).2 fun j => ?_
          have h6 := h4 i ⟨(⟨σ,hm⟩,j)⟩
          simpa [ex,hm,π] using h6
        · have h6: ex h σ = 0 := by
            funext i
            simp [ex,hm]
          rw [h6,(a i).2 σ hm]
          simp
  rw [heq]
  exact hB π hπ H hH hne
theorem incl_rationalEquivalence (hA: AugmentedIso.{u}) (hB: CubesExact.{u}) {B: Type u}
    [AddCommGroup B] {r k: ℕ} (e: B →+ (Fin r → ℤ)) (he: Function.Surjective e)
    (l: B →+ (Fin r → ℝ)) (hl: ∀ b i,l b i = (e b i: ℝ)) (Y: SSet.{u})
    (κ: Y _⦋k + 2⦌ → B) (R: ℝ) (hκ: ∀ y,‖l (κ y)‖ ≤ R) :
    RationalEquivalence (incl l Y κ R) :=
  incl_of_aug l Y κ R (aug_rationalEquivalence l Y κ R hA
    (near_exact hB e he l hl Y κ R hκ))
end Helper3b
namespace Helper3b
theorem finite_boundedModel {B: Type u} {V: Type*} [AddCommGroup B] [NormedAddCommGroup V]
    (l: B →+ V) (hl: ∀ C: ℝ,(Set.ofPred fun b: B => ‖l b‖ ≤ C).Finite) {k: ℕ} (Y: SSet.{u})
    (hY: ∀ n,Finite (Y.obj n)) (κ: Y _⦋k + 2⦌ → B) (R: ℝ) (n: SimplexCategoryᵒᵖ) :
    Finite ((boundedModel l Y κ R).obj n) := by
  have := hY n
  have hf: Finite (⦋k + 1⦌ ⟶ n.unop) := inferInstance
  have hS := (hl (R + (k + 2))).to_subtype
  let F: (boundedModel l Y κ R).obj n →
      Y.obj n × ((⦋k + 1⦌ ⟶ n.unop) → Set.ofPred fun b: B => ‖l b‖ ≤ R + (k + 2)) :=
    fun q => (q.1.1,fun σ => ⟨q.1.2 σ,by
      obtain ⟨-,-,h,-,h4,h5⟩ := q.2
      have h6: ‖cob h σ‖ ≤ k + 2 := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
        have h7: ‖(-1: ℤ) ^ (i: ℕ) • h (SimplexCategory.δ i ≫ σ)‖ =
            ‖h (SimplexCategory.δ i ≫ σ)‖ := by
          rcases neg_one_pow_eq_or ℤ (i: ℕ) with e | e <;> simp [e]
        rw [h7]
        linarith [h4 (SimplexCategory.δ i ≫ σ)]
      have h8 := norm_add_le (l (q.1.2 σ) - cob h σ) (cob h σ)
      rw [sub_add_cancel] at h8
      exact h8.trans (add_le_add (h5 σ) h6)⟩)
  refine Finite.of_injective F fun q q' hq => ?_
  apply Subtype.ext
  apply Prod.ext
  · have h9 := congrArg Prod.fst hq
    exact h9
  · funext σ
    exact congrArg Subtype.val (congrFun (congrArg Prod.snd hq) σ)
def boundedModelProj {B: Type u} {V: Type*} [AddCommGroup B] [NormedAddCommGroup V]
    (l: B →+ V) {k: ℕ} (Y: SSet.{u}) (κ: Y _⦋k + 2⦌ → B) (R: ℝ) :
    boundedModel l Y κ R ⟶ Y where
  app n := TypeCat.ofHom fun q => q.1.1
  naturality n p θ := by
    ext q
    rfl
theorem not_mono_of_lt {j n: ℕ} (h: n < j) (σ: ⦋j⦌ ⟶ ⦋n⦌) : ¬ Mono σ := fun hm => by
  have := SimplexCategory.len_le_of_mono σ
  simp at this
  omega
theorem boundedModelProj_bijective {B: Type u} {V: Type*} [AddCommGroup B]
    [NormedAddCommGroup V] (l: B →+ V) {k: ℕ} (Y: SSet.{u}) (κ: Y _⦋k + 2⦌ → B)
    (hκ: ∀ y ∈ Y.degenerate (k + 2),κ y = 0) {R: ℝ} (hR: 0 ≤ R) {n: ℕ} (hn: n < k + 1) :
    Function.Bijective ((boundedModelProj l Y κ R).app (op ⦋n⦌)) := by
  constructor
  · intro q q' hq
    apply Subtype.ext
    apply Prod.ext
    · exact hq
    · funext σ
      rw [q.2.2.1 σ (not_mono_of_lt hn σ),q'.2.2.1 σ (not_mono_of_lt hn σ)]
  · intro y
    refine ⟨⟨(y,fun _ => 0),fun σ => ?_,fun _ _ => rfl,fun _ => 0,fun _ _ => rfl,
      fun _ => by simp,fun σ => by simpa [cob] using hR⟩,rfl⟩
    rw [hκ _ ⟨n,by omega,σ,⟨y,rfl⟩⟩]
    simp [cob]
end Helper3b
namespace Helper2c
section algebra
variable {K₀ K L: ChainComplex (ModuleCat.{u} ℚ) ℕ} (ψ: K₀ ⟶ K) (φ: K ⟶ L) (n: ℕ)
lemma exists_cycle (c: K.X n) (hc: K.d n ((ComplexShape.down ℕ).next n) c = 0) :
    ∃ z: K.cycles n,K.iCycles n z = c :=
  ⟨K.cyclesMk (C := ModuleCat.{u} ℚ) c _ rfl hc,
    K.i_cyclesMk (C := ModuleCat.{u} ℚ) c _ rfl hc⟩
lemma exists_class (h: K.homology n) : ∃ z: K.cycles n,K.homologyπ n z = h :=
  (ModuleCat.epi_iff_surjective (K.homologyπ n)).1 inferInstance h
lemma iCycles_inj: Function.Injective (K.iCycles n) :=
  (ModuleCat.mono_iff_injective (K.iCycles n)).1 inferInstance
lemma exists_boundary (z: K.cycles n) (hz: K.homologyπ n z = 0) :
    ∃ v: K.X (n + 1),K.d (n + 1) n v = K.iCycles n z := by
  have hS := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n) (K.toCycles_comp_homologyπ _ _))
    (K.homologyIsCokernel (n + 1) n (by simp))
  obtain ⟨v,hv⟩ := (ShortComplex.moduleCat_exact_iff _).1 hS z hz
  refine ⟨v,?_⟩
  rw [← hv]
  exact (ConcreteCategory.congr_hom (K.toCycles_i (n + 1) n) v).symm
lemma class_eq_zero (z: K.cycles n) (v: K.X (n + 1))
    (h: K.d (n + 1) n v = K.iCycles n z) : K.homologyπ n z = 0 := by
  have e: K.toCycles (n + 1) n v = z := by
    apply iCycles_inj n
    rw [← h]
    exact ConcreteCategory.congr_hom (K.toCycles_i (n + 1) n) v
  rw [← e]
  exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (n + 1) n) v
lemma i_cyclesMap (z: K.cycles n) :
    L.iCycles n (HomologicalComplex.cyclesMap φ n z) = φ.f n (K.iCycles n z) :=
  ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ n) z
lemma map_class (z: K.cycles n) :
    HomologicalComplex.homologyMap φ n (K.homologyπ n z) =
      L.homologyπ n (HomologicalComplex.cyclesMap φ n z) :=
  ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ n) z
lemma map_d (i j: ℕ) (v: K.X i) : L.d i j (φ.f i v) = φ.f j (K.d i j v) :=
  ConcreteCategory.congr_hom (φ.comm i j) v
end algebra
section chains
variable (X: SSet.{u})
noncomputable def gen {n: ℕ} (x: X _⦋n⦌) : (X.chainComplex coeff.{u}).X n :=
  (X.ιChainComplex (R := coeff.{u}) x).hom (ULift.up 1: ULift.{u} ℚ)
lemma span_gen (n: ℕ) : Submodule.span ℚ (Set.range (gen X (n := n))) = ⊤ := by
  set S := Submodule.span ℚ (Set.range (gen X (n := n))) with hS
  have h0: (ModuleCat.ofHom S.mkQ: (X.chainComplex coeff.{u}).X n ⟶ ModuleCat.of ℚ _) = 0 := by
    apply SSet.chainComplex_hom_ext
    intro x
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨q⟩
    change S.mkQ ((X.ιChainComplex (R := coeff.{u}) x).hom (ULift.up q: ULift.{u} ℚ)) = 0
    have e: (ULift.up q: ULift.{u} ℚ) = q • (ULift.up 1: ULift.{u} ℚ) := by
      ext
      simp
    have e2: S.mkQ (gen X x) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).2 (Submodule.subset_span ⟨x,rfl⟩)
    rw [e,map_smul,map_smul]
    change q • S.mkQ (gen X x) = 0
    rw [e2,smul_zero]
  refine Submodule.eq_top_iff'.2 fun c => (Submodule.Quotient.mk_eq_zero S).1 ?_
  exact ConcreteCategory.congr_hom h0 c
lemma map_gen {X Y: SSet.{u}} (f: X ⟶ Y) {n: ℕ} (x: X _⦋n⦌) :
    (SSet.chainComplexMap f coeff.{u}).f n (gen X x) = gen Y (f.app _ x) :=
  ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f _ _ f coeff.{u} x) (ULift.up 1: ULift.{u} ℚ)
variable {X}
lemma exists_support {n: ℕ} (T: Set ((X.chainComplex coeff.{u}).X n)) (hT: T.Finite) :
    ∃ F: Set (X _⦋n⦌),F.Finite ∧ T ⊆ Submodule.span ℚ (gen X '' F) := by
  have h: ∀ c: (X.chainComplex coeff.{u}).X n,∃ F: Set (X _⦋n⦌),F.Finite ∧
      c ∈ Submodule.span ℚ (gen X '' F) := by
    intro c
    have hc: c ∈ Submodule.span ℚ (Set.range (gen X (n := n))) := by
      rw [span_gen]
      trivial
    obtain ⟨a,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hc
    exact ⟨a.support,a.support.finite_toSet,Submodule.sum_mem _ fun x hx =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,hx,rfl⟩)⟩
  choose F hF hc using h
  refine ⟨⋃ c ∈ T,F c,hT.biUnion fun c _ => hF c,fun c hcT => ?_⟩
  exact Submodule.span_mono (Set.image_mono (Set.subset_biUnion_of_mem hcT)) (hc c)
end chains
section Core
open Limits HomologicalComplex
variable {C: Type*} [Category* C] [Abelian C]
lemma core (I K: ℕ → ChainComplex C ℕ) (ι: ∀ p,I p ⟶ K p) (π: ∀ p,K (p + 1) ⟶ I p)
    (w: ∀ p,ι (p + 1) ≫ π p = 0) (hS: ∀ p,(ShortComplex.mk _ _ (w p)).ShortExact)
    (hodd: ∀ p,Odd p → ∀ i,IsIso (homologyMap (π p ≫ ι p) i)) (j: ℕ) :
    (∀ p,Even p → IsZero ((I p).homology j)) ∧ (∀ p,Odd p → Mono (homologyMap (ι p) j)) := by
  have step: ∀ j,(∀ p,Epi (homologyMap (π p) j)) →
      (∀ p,Even p → IsZero ((I p).homology j)) ∧
        (∀ p,Odd p → Mono (homologyMap (ι p) j)) := by
    intro j hE
    have heven: ∀ p,Even p → IsZero ((I p).homology j) := by
      intro p hp
      have h1 := hodd (p + 1) hp.add_one j
      rw [homologyMap_comp] at h1
      have h2: Epi (homologyMap (ι (p + 1)) j) :=
        epi_of_epi (homologyMap (π (p + 1)) j) _
      have h3: homologyMap (π p) j = 0 := by
        rw [← cancel_epi (homologyMap (ι (p + 1)) j),← homologyMap_comp,w p,
          homologyMap_zero,comp_zero]
      have h4 := hE p
      rw [IsZero.iff_id_eq_zero,← cancel_epi (homologyMap (π p) j),h3,zero_comp,zero_comp]
    refine ⟨heven,fun p hp => ?_⟩
    have h1 := hodd p hp j
    rw [homologyMap_comp] at h1
    have h2: Mono (homologyMap (π p) j) :=
      ((hS p).homology_exact₂ j).mono_g ((heven (p + 1) hp.add_one).eq_of_src _ _)
    have h3 := hE p
    have h4: IsIso (homologyMap (π p) j) := isIso_of_mono_of_epi _
    have h5: IsIso (homologyMap (ι p) j) :=
      IsIso.of_isIso_comp_left (homologyMap (π p) j) _
    infer_instance
  apply step
  induction j with
  | zero =>
    intro p
    have := (hS p).epi_g
    have h1: Epi (π p) := (hS p).epi_g
    exact epi_homologyMap_of_epi_of_not_rel _ _ (by simp)
  | succ j ih =>
    intro p
    obtain ⟨h1,h2⟩ := step j ih
    have hrel: (ComplexShape.down ℕ).Rel (j + 1) j := by simp
    refine ((hS p).homology_exact₃ (j + 1) j hrel).epi_f ?_
    change (hS p).δ (j + 1) j hrel = 0
    rcases Nat.even_or_odd p with hp | hp
    · have h3: Mono (homologyMap (ι (p + 1)) j) := h2 (p + 1) hp.add_one
      rw [← cancel_mono (homologyMap (ι (p + 1)) j),zero_comp]
      exact (hS p).δ_comp (j + 1) j hrel
    · exact (h1 (p + 1) hp.add_one).eq_of_tgt _ _
lemma isIso_of_isZero_left {S: ShortComplex (ChainComplex C ℕ)} (hS: S.ShortExact)
    (h: ∀ j,IsZero (S.X₁.homology j)) (j: ℕ) : IsIso (homologyMap S.g j) := by
  have h1: Mono (homologyMap S.g j) := (hS.homology_exact₂ j).mono_g ((h j).eq_of_src _ _)
  have h2: Epi (homologyMap S.g j) := by
    cases j with
    | zero =>
      have := hS.epi_g
      exact epi_homologyMap_of_epi_of_not_rel _ _ (by simp)
    | succ j =>
      exact (hS.homology_exact₃ (j + 1) j (by simp)).epi_f ((h j).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _
lemma image_shortExact {A: Type*} [Category* A] [Abelian A] {X₁ X₂ X₃: A}
    (f: X₁ ⟶ X₂) (g: X₂ ⟶ X₃) (w: f ≫ g = 0) (hex: (ShortComplex.mk f g w).Exact) :
    ∃ w': image.ι f ≫ factorThruImage g = 0,
      (ShortComplex.mk (image.ι f) (factorThruImage g) w').ShortExact := by
  have w1: f ≫ factorThruImage g = 0 := by
    rw [← cancel_mono (image.ι g),Category.assoc,image.fac,w,zero_comp]
  have w': image.ι f ≫ factorThruImage g = 0 := by
    rw [← cancel_epi (factorThruImage f),image.fac_assoc,w1,comp_zero]
  refine ⟨w',?_⟩
  let φ: ShortComplex.mk f (factorThruImage g) w1 ⟶ ShortComplex.mk f g w :=
    { τ₁ := 𝟙 _,τ₂ := 𝟙 _,τ₃ := image.ι g }
  let ψ: ShortComplex.mk f (factorThruImage g) w1 ⟶
      ShortComplex.mk (image.ι f) (factorThruImage g) w' :=
    { τ₁ := factorThruImage f,τ₂ := 𝟙 _,τ₃ := 𝟙 _ }
  have hφ1: Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have hφ2: IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have hφ3: Mono φ.τ₃ := inferInstanceAs (Mono (image.ι g))
  have hψ1: Epi ψ.τ₁ := inferInstanceAs (Epi (factorThruImage f))
  have hψ2: IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have hψ3: Mono ψ.τ₃ := inferInstanceAs (Mono (𝟙 _))
  have h1 := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hex
  have h2 := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).1 h1
  exact
    { exact := h2
      mono_f := inferInstanceAs (Mono (image.ι f))
      epi_g := inferInstanceAs (Epi (factorThruImage g)) }
lemma image_shortExact' {A: Type*} [Category* A] [Abelian A] {X₁ X₂ X₃: A}
    (f: X₁ ⟶ X₂) (g: X₂ ⟶ X₃) (w: f ≫ g = 0) (hex: (ShortComplex.mk f g w).Exact)
    (hg: Epi g) :
    ∃ w': image.ι f ≫ g = 0,(ShortComplex.mk (image.ι f) g w').ShortExact := by
  have w': image.ι f ≫ g = 0 := by
    rw [← cancel_epi (factorThruImage f),image.fac_assoc,w,comp_zero]
  refine ⟨w',?_⟩
  let ψ: ShortComplex.mk f g w ⟶ ShortComplex.mk (image.ι f) g w' :=
    { τ₁ := factorThruImage f,τ₂ := 𝟙 _,τ₃ := 𝟙 _ }
  have hψ1: Epi ψ.τ₁ := inferInstanceAs (Epi (factorThruImage f))
  have hψ2: IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have hψ3: Mono ψ.τ₃ := inferInstanceAs (Mono (𝟙 _))
  exact
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).1 hex
      mono_f := inferInstanceAs (Mono (image.ι f))
      epi_g := hg }
theorem augmented_iso_abelian (L: ChainComplex C ℕ) (K: ℕ → ChainComplex C ℕ)
    (ε: K 0 ⟶ L) (d: ∀ p,K (p + 1) ⟶ K p) (hε: d 0 ≫ ε = 0)
    (hd: ∀ p,d (p + 1) ≫ d p = 0) (hepi: Epi ε)
    (hex0: (ShortComplex.mk (d 0) ε hε).Exact)
    (hex: ∀ p,(ShortComplex.mk (d (p + 1)) (d p) (hd p)).Exact)
    (hodd: ∀ p,Odd p → ∀ i,IsIso (homologyMap (d p) i)) (i: ℕ) :
    IsIso (homologyMap ε i) := by
  obtain ⟨w0,h0⟩ := image_shortExact' (d 0) ε hε hex0 hepi
  have hS := fun p => image_shortExact (d (p + 1)) (d p) (hd p) (hex p)
  have hz := fun j => (core (fun p => image (d p)) K (fun p => image.ι (d p))
    (fun p => factorThruImage (d p)) (fun p => (hS p).choose) (fun p => (hS p).choose_spec)
    (fun p hp i => by rw [image.fac]; exact hodd p hp i) j).1 0 Even.zero
  exact isIso_of_isZero_left h0 hz i
end Core
theorem augmented_iso (L: ChainComplex (ModuleCat.{u} ℚ) ℕ) (K: ℕ → ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (ε: K 0 ⟶ L) (d: ∀ p,K (p + 1) ⟶ K p) (hε: d 0 ≫ ε = 0) (hd: ∀ p,d (p + 1) ≫ d p = 0)
    (hsurj: ∀ n,Function.Surjective ((ε.f n).hom))
    (hex0: ∀ n x,(ε.f n).hom x = 0 → ∃ y,((d 0).f n).hom y = x)
    (hex: ∀ p n x,((d p).f n).hom x = 0 → ∃ y,((d (p + 1)).f n).hom y = x)
    (hodd: ∀ p,Odd p → ∀ i,IsIso (HomologicalComplex.homologyMap (d p) i)) :
    ∀ i,IsIso (HomologicalComplex.homologyMap ε i) := by
  apply augmented_iso_abelian L K ε d hε hd
  · exact HomologicalComplex.epi_of_epi_f _ (fun n => (ModuleCat.epi_iff_surjective _).2 (hsurj n))
  · apply HomologicalComplex.exact_of_degreewise_exact
    intro n
    rw [ShortComplex.moduleCat_exact_iff]
    exact hex0 n
  · intro p
    apply HomologicalComplex.exact_of_degreewise_exact
    intro n
    rw [ShortComplex.moduleCat_exact_iff]
    exact hex p n
  · exact hodd
theorem isIso_homologyMap_alternating (N: ℕ → SSet.{u})
    (δ: ∀ p,Fin (p + 2) → (N (p + 1) ⟶ N p)) (c: ∀ p,N 0 ⟶ N p)
    (hc: ∀ p i,c (p + 1) ≫ δ p i = c p)
    (hiso: ∀ p n,IsIso (SSet.homologyMap (c p) coeff.{u} n))
    (p: ℕ) (hp: Odd p) (n: ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (∑ i: Fin (p + 2),(-1: ℤ) ^ (i: ℕ) • SSet.chainComplexMap (δ p i) coeff.{u}) n) := by
  have h1 := hiso (p + 1) n
  have h2 := hiso p n
  have h3: ∀ i,SSet.homologyMap (δ p i) coeff.{u} n =
      inv (SSet.homologyMap (c (p + 1)) coeff.{u} n) ≫ SSet.homologyMap (c p) coeff.{u} n := by
    intro i
    rw [IsIso.eq_inv_comp,← SSet.homologyMap_comp,hc]
  have h4: HomologicalComplex.homologyMap
      (∑ i: Fin (p + 2),(-1: ℤ) ^ (i: ℕ) • SSet.chainComplexMap (δ p i) coeff.{u}) n =
      ∑ i: Fin (p + 2),(-1: ℤ) ^ (i: ℕ) • SSet.homologyMap (δ p i) coeff.{u} n := by
    change (HomologicalComplex.homologyFunctor _ _ n).map _ = _
    rw [Functor.map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Functor.map_zsmul]
    rfl
  have h5: ¬ Even (p + 2) := by
    rw [Nat.not_even_iff_odd]
    exact hp.add_even even_two
  rw [h4]
  simp only [h3]
  rw [← Finset.sum_smul,Fin.sum_neg_one_pow,if_neg h5,one_smul]
  infer_instance
def cob {A: Type*} [AddCommGroup A] {n: SimplexCategory} {k: ℕ} (a: (⦋k⦌ ⟶ n) → A) :
    (⦋k + 1⦌ ⟶ n) → A :=
  fun σ => ∑ i: Fin (k + 2),(-1: ℤ) ^ (i: ℕ) • a (SimplexCategory.δ i ≫ σ)
theorem cob_pull {A: Type*} [AddCommGroup A] {n p: SimplexCategory} {k: ℕ}
    (θ: p ⟶ n) (a: (⦋k⦌ ⟶ n) → A) (σ: ⦋k + 1⦌ ⟶ p) :
    cob (fun τ => a (τ ≫ θ)) σ = cob a (σ ≫ θ) := by
  simp [cob]
def cone {n k: ℕ} (σ: ⦋k⦌ ⟶ ⦋n⦌) : ⦋k + 1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨Fin.cons 0 σ.toOrderHom,by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · intro _
      simp
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro hij
        simp at hij
      · intro hij
        simpa using σ.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hij)⟩
theorem delta_zero_cone {n k: ℕ} (σ: ⦋k⦌ ⟶ ⦋n⦌) : SimplexCategory.δ 0 ≫ cone σ = σ := by
  ext i
  simp [cone,SimplexCategory.δ]
  rfl
theorem delta_succ_cone {n k: ℕ} (σ: ⦋k + 1⦌ ⟶ ⦋n⦌) (i: Fin (k + 2)) :
    SimplexCategory.δ i.succ ≫ cone σ = cone (SimplexCategory.δ i ≫ σ) := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [cone,SimplexCategory.δ]
    rfl
  · simp [cone,SimplexCategory.δ]
    rfl
theorem cob_cone {A: Type*} [AddCommGroup A] {n k: ℕ} (b: (⦋k + 1⦌ ⟶ ⦋n⦌) → A)
    (σ: ⦋k + 1⦌ ⟶ ⦋n⦌) :
    b σ - cob (fun τ => b (cone τ)) σ = cob b (cone σ) := by
  simp only [cob]
  rw [Fin.sum_univ_succ (n := k + 2)]
  simp only [delta_zero_cone,delta_succ_cone,Fin.val_zero,pow_zero,one_smul,Fin.val_succ,
    pow_succ,mul_neg,mul_one,neg_smul,Finset.sum_neg_distrib]
  abel
theorem cob_cob {A: Type*} [AddCommGroup A] {n: SimplexCategory} {k: ℕ}
    (a: (⦋k⦌ ⟶ n) → A) (σ: ⦋k + 2⦌ ⟶ n) : cob (cob a) σ = 0 := by
  simp only [cob,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm,← Finset.sum_product']
  let P := Fin (k + 2) × Fin (k + 3)
  let S: Finset P := Finset.univ.filter fun ij => (ij.2: ℕ) ≤ (ij.1: ℕ)
  rw [Finset.univ_product_univ,← Finset.sum_add_sum_compl S,← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ: ∀ ij: P,ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)),ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S,φ,Finset.compl_filter,Finset.mem_filter_univ,Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    lia
  · rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congr_arg Prod.snd h,
      by simpa [φ,Fin.castSucc_castLT] using! congr_arg Fin.castSucc (congr_arg Prod.fst h)⟩
  · rintro ⟨i',j'⟩ hij'
    simp_rw [S,Finset.compl_filter,Finset.mem_filter_univ,not_le] at hij'
    refine ⟨(j'.pred <| ?_,Fin.castSucc i'),?_,?_⟩
    · rintro rfl
      simp only [Fin.val_zero,not_lt_zero] at hij'
    · simpa [S] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ,Fin.castLT_castSucc,Fin.succ_pred]
  · rintro ⟨i,j⟩ hij
    have h1: j ≤ Fin.castSucc i := by simpa [S] using! hij
    have h2 := SimplexCategory.δ_comp_δ'' h1
    dsimp only [φ]
    rw [← Category.assoc,← Category.assoc,h2,← neg_smul]
    congr 1
    simp only [Fin.val_succ,Fin.val_castLT,pow_succ]
    ring
theorem cob_normalized {A: Type*} [AddCommGroup A] {n: SimplexCategory} {k: ℕ}
    (a: (⦋k⦌ ⟶ n) → A) (ha: ∀ σ,¬ Mono σ → a σ = 0) (σ: ⦋k + 1⦌ ⟶ n) (hσ: ¬ Mono σ) :
    cob a σ = 0 := by
  rw [SimplexCategory.mono_iff_injective] at hσ
  obtain ⟨i,τ,rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective σ hσ
  simp only [cob]
  rw [Finset.sum_eq_add i.castSucc i.succ (ne_of_lt (Fin.castSucc_lt_succ (i := i)))]
  · rw [← Category.assoc,← Category.assoc,SimplexCategory.δ_comp_σ_self,
      SimplexCategory.δ_comp_σ_succ]
    simp [pow_succ]
  · rintro j - ⟨h1,h2⟩
    rw [ha,smul_zero]
    intro hm
    rw [SimplexCategory.mono_iff_injective] at hm
    obtain ⟨p,hp⟩ := Fin.exists_succAbove_eq h1.symm
    obtain ⟨q,hq⟩ := Fin.exists_succAbove_eq h2.symm
    have h3: p = q := by
      apply hm
      change τ.toOrderHom (i.predAbove (j.succAbove p)) = τ.toOrderHom (i.predAbove (j.succAbove q))
      rw [hp,hq]
      simp
    subst h3
    rw [hp] at hq
    exact (ne_of_lt (Fin.castSucc_lt_succ (i := i))) hq
  · simp
  · simp
section models
variable {B: Type u} [AddCommGroup B] {k: ℕ}
abbrev Coch (B: Type u) [AddCommGroup B] (k: ℕ) (n: SimplexCategory) : Type u :=
  {a: (⦋k⦌ ⟶ n) → B // ∀ σ,¬ Mono σ → a σ = 0}
def Coch.pull {n p: SimplexCategory} (a: Coch B k n) (θ: p ⟶ n) : Coch B k p :=
  ⟨fun σ => a.1 (σ ≫ θ),fun σ hσ => a.2 _ fun hm => hσ (mono_of_mono σ θ)⟩
def sw {n: SimplexCategoryᵒᵖ} (t: (Δ[1] : SSet.{u}).obj n) (σ: ⦋k⦌ ⟶ n.unop) : Prop :=
  (σ ≫ SSet.stdSimplex.objEquiv t).toOrderHom 0 = 1
instance {n: SimplexCategoryᵒᵖ} (t: (Δ[1] : SSet.{u}).obj n) (σ: ⦋k⦌ ⟶ n.unop) :
    Decidable (sw t σ) := by
  unfold sw
  infer_instance
theorem sw_map {n p: SimplexCategoryᵒᵖ} (θ: n ⟶ p) (t: (Δ[1] : SSet.{u}).obj n)
    (σ: ⦋k⦌ ⟶ p.unop) : sw ((Δ[1] : SSet.{u}).map θ t) σ ↔ sw t (σ ≫ θ.unop) := Iff.rfl
def mix {n: SimplexCategoryᵒᵖ} (t: (Δ[1] : SSet.{u}).obj n) (a a': Coch B k n.unop) :
    Coch B k n.unop :=
  ⟨fun σ => if sw t σ then a.1 σ else a'.1 σ,fun σ hσ => by simp [a.2 σ hσ,a'.2 σ hσ]⟩
end models
section transfer
noncomputable abbrev cc (X: SSet.{u}) : ChainComplex (ModuleCat.{u} ℚ) ℕ := X.chainComplex coeff.{u}
noncomputable abbrev cm {X Y: SSet.{u}} (f: X ⟶ Y) : cc X ⟶ cc Y :=
  SSet.chainComplexMap f coeff.{u}
lemma cm_comp {X Y Z: SSet.{u}} (f: X ⟶ Y) (g: Y ⟶ Z) : cm (f ≫ g) = cm f ≫ cm g :=
  ((SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj coeff.{u}).map_comp f g
noncomputable def push {X Y: SSet.{u}} {n: ℕ} (f: X _⦋n⦌ → Y _⦋n⦌) :
    (cc X).X n ⟶ (cc Y).X n :=
  (X.isColimitChainComplexXCofan coeff.{u} n).desc
    (Limits.Cofan.mk _ fun x => Y.ιChainComplex (R := coeff.{u}) (f x))
lemma ι_push {X Y: SSet.{u}} {n: ℕ} (f: X _⦋n⦌ → Y _⦋n⦌) (x: X _⦋n⦌) :
    X.ιChainComplex (R := coeff.{u}) x ≫ push f = Y.ιChainComplex (f x) :=
  (X.isColimitChainComplexXCofan coeff.{u} n).fac _ ⟨x⟩
lemma ι_cm {X Y: SSet.{u}} (f: X ⟶ Y) {n: ℕ} (x: X _⦋n⦌) :
    X.ιChainComplex (R := coeff.{u}) x ≫ (cm f).f n = Y.ιChainComplex (f.app _ x) :=
  SSet.ι_chainComplexMap_f _ _ f coeff.{u} x
lemma push_gen {X Y: SSet.{u}} {n: ℕ} (f: X _⦋n⦌ → Y _⦋n⦌) (x: X _⦋n⦌) :
    push f (gen X x) = gen Y (f x) :=
  ConcreteCategory.congr_hom (ι_push f x) (ULift.up 1: ULift.{u} ℚ)
lemma isIso_of_bij {M N: ModuleCat.{u} ℚ} (f: M ⟶ N) (h1: Function.Injective f)
    (h2: Function.Surjective f) : IsIso f := by
  have := (ModuleCat.mono_iff_injective f).2 h1
  have := (ModuleCat.epi_iff_surjective f).2 h2
  exact isIso_of_mono_of_epi f
lemma homologyMap_rat {K L: ChainComplex (ModuleCat.{u} ℚ) ℕ} (r: ℚ) (S: K ⟶ L) (n: ℕ) :
    HomologicalComplex.homologyMap (r • S) n = r • HomologicalComplex.homologyMap S n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro h
  obtain ⟨z,rfl⟩ := exists_class n h
  change HomologicalComplex.homologyMap (r • S) n (K.homologyπ n z) =
    r • HomologicalComplex.homologyMap S n (K.homologyπ n z)
  rw [map_class,map_class,← map_smul]
  congr 1
  apply iCycles_inj n
  rw [i_cyclesMap,map_smul,i_cyclesMap]
  rfl
variable {W V: SSet.{u}} (q: W ⟶ V) {T: Type u} [AddCommGroup T] (ρ: T → (W ⟶ W))
structure Good (E: cc W ⟶ cc W) : Prop where
  haug: E ≫ cm q = cm q
  hhom: ∀ n,HomologicalComplex.homologyMap E n = 𝟙 _
  hcomm: ∀ t,E ≫ cm (ρ t) = cm (ρ t) ≫ E
variable {q ρ}
omit [AddCommGroup T] in
lemma Good.one: Good q ρ (𝟙 _) :=
  ⟨Category.id_comp _,fun n => HomologicalComplex.homologyMap_id _ _,fun t => by
    rw [Category.id_comp,Category.comp_id]⟩
omit [AddCommGroup T] in
lemma Good.mul {E E': cc W ⟶ cc W} (h: Good q ρ E) (h': Good q ρ E') : Good q ρ (E ≫ E') :=
  ⟨by rw [Category.assoc,h'.haug,h.haug],fun n => by
    rw [HomologicalComplex.homologyMap_comp,h.hhom,h'.hhom,Category.comp_id],fun t => by
    rw [Category.assoc,h'.hcomm,← Category.assoc,h.hcomm,Category.assoc]⟩
lemma exists_avg (hadd: ∀ s t,ρ (s + t) = ρ s ≫ ρ t)
    (hq: ∀ t,ρ t ≫ q = q) (hH: ∀ t n,SSet.homologyMap (ρ t) coeff.{u} n = 𝟙 _)
    (t: T) {N: ℕ} (hN: 0 < N) (ht: N • t = 0) :
    ∃ E,Good q ρ E ∧ cm (ρ t) ≫ E = E := by
  have hN': (N: ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  let S: cc W ⟶ cc W := ∑ j ∈ Finset.range N,cm (ρ (j • t))
  refine ⟨(N: ℚ)⁻¹ • S,⟨?_,fun n => ?_,fun s => ?_⟩,?_⟩
  · have h1: S ≫ cm q = N • cm q := by
      simp only [S,Preadditive.sum_comp,← cm_comp,hq,Finset.sum_const,Finset.card_range]
    rw [Linear.smul_comp,h1,← Nat.cast_smul_eq_nsmul ℚ,smul_smul,inv_mul_cancel₀ hN',one_smul]
  · have h1: HomologicalComplex.homologyMap S n = N • 𝟙 _ := by
      have e: HomologicalComplex.homologyMap S n =
          ∑ j ∈ Finset.range N,SSet.homologyMap (ρ (j • t)) coeff.{u} n := by
        change (HomologicalComplex.homologyFunctor _ _ n).map S = _
        simp only [S,Functor.map_sum]
        rfl
      rw [e,Finset.sum_congr rfl fun j _ => hH (j • t) n,Finset.sum_const,Finset.card_range]
    rw [homologyMap_rat,h1,← Nat.cast_smul_eq_nsmul ℚ,smul_smul,inv_mul_cancel₀ hN',one_smul]
  · rw [Linear.smul_comp,Linear.comp_smul]
    congr 1
    simp only [S,Preadditive.sum_comp,Preadditive.comp_sum,← cm_comp,← hadd,add_comm]
  · rw [Linear.comp_smul]
    congr 1
    have h1: ∀ j: ℕ,cm (ρ t) ≫ cm (ρ (j • t)) = cm (ρ ((j + 1) • t)) := fun j => by
      rw [← cm_comp,← hadd,succ_nsmul']
    simp only [S,Preadditive.comp_sum,h1]
    have h2 := Finset.sum_range_succ (fun j => cm (ρ (j • t))) N
    rw [Finset.sum_range_succ',ht,zero_smul] at h2
    exact add_right_cancel h2
variable (hadd: ∀ s t,ρ (s + t) = ρ s ≫ ρ t)
    (hq: ∀ t,ρ t ≫ q = q) (hH: ∀ t n,SSet.homologyMap (ρ t) coeff.{u} n = 𝟙 _)
    (hT: ∀ t: T,∃ N: ℕ,0 < N ∧ N • t = 0)
    (hs: ∀ n,Function.Surjective (q.app (op ⦋n⦌)))
    (htr: ∀ n (x y: W _⦋n⦌),q.app _ x = q.app _ y → ∃ t,y = (ρ t).app _ x)
include hadd hq hH hT in
lemma exists_good {n: ℕ} (f: W _⦋n⦌ → W _⦋n⦌) (hf: ∀ x,∃ t,f x = (ρ t).app _ x)
    (F: Set (W _⦋n⦌)) (hF: F.Finite) :
    ∃ E,Good q ρ E ∧ ∀ x ∈ F,E.f n (gen W (f x)) = E.f n (gen W x) := by
  induction F,hF using Set.Finite.induction_on with
  | empty => exact ⟨𝟙 _,Good.one,fun x hx => hx.elim⟩
  | @insert a s _ _ ih =>
    obtain ⟨E',hE',h'⟩ := ih
    obtain ⟨t,ht⟩ := hf a
    obtain ⟨N,hN,hNt⟩ := hT t
    obtain ⟨e,he,hke⟩ := exists_avg hadd hq hH t hN hNt
    refine ⟨E' ≫ e,hE'.mul he,?_⟩
    rintro x (rfl | hx)
    · have h1: cm (ρ t) ≫ E' ≫ e = E' ≫ e := by
        rw [← Category.assoc,← hE'.hcomm,Category.assoc,hke]
      rw [ht,← map_gen]
      exact ConcreteCategory.congr_hom (congrArg (fun g => g.f n) h1) (gen W x)
    · exact congrArg (e.f n) (h' x hx)
include hs in
lemma cm_surjective (n: ℕ) : Function.Surjective ((cm q).f n) := by
  intro c
  have h: push (Function.surjInv (hs n)) ≫ (cm q).f n = 𝟙 _ := by
    apply SSet.chainComplex_hom_ext
    intro x
    rw [← Category.assoc,ι_push,ι_cm,Function.surjInv_eq (hs n),Category.comp_id]
  exact ⟨_,ConcreteCategory.congr_hom h c⟩
include hadd hq hH hT hs htr in
lemma exists_kill {n: ℕ} (c: (cc W).X n) (hc: (cm q).f n c = 0) :
    ∃ E,Good q ρ E ∧ E.f n c = 0 := by
  obtain ⟨F,hF,hcF⟩ := exists_support {c} (Set.finite_singleton c)
  let s := Function.surjInv (hs n)
  obtain ⟨E,hE,h⟩ := exists_good hadd hq hH hT (fun x => s (q.app _ x))
    (fun x => htr n _ _ (Function.surjInv_eq (hs n) _).symm) F hF
  refine ⟨E,hE,?_⟩
  have h1: push (fun x => s (q.app _ x)) = (cm q).f n ≫ push s := by
    apply SSet.chainComplex_hom_ext
    intro x
    rw [← Category.assoc,ι_push,ι_cm,ι_push]
  have h2: push (fun x => s (q.app _ x)) c = 0 := by
    rw [h1]
    change push s ((cm q).f n c) = 0
    rw [hc,map_zero]
  have h3: Set.EqOn (push (fun x => s (q.app _ x)) ≫ E.f n).hom (E.f n).hom
      (gen W '' F) := by
    rintro _ ⟨x,hx,rfl⟩
    change E.f n (push (fun x => s (q.app _ x)) (gen W x)) = _
    rw [push_gen]
    exact h x hx
  have h4: E.f n (push (fun x => s (q.app _ x)) c) = E.f n c :=
    LinearMap.eqOn_span h3 (hcF rfl)
  rw [← h4,h2,map_zero]
include hadd hq hH hT hs htr in
theorem transfer: RationalEquivalence q := by
  intro n
  apply isIso_of_bij
  · rw [injective_iff_map_eq_zero]
    intro h hh
    obtain ⟨z,rfl⟩ := exists_class n h
    rw [map_class] at hh
    obtain ⟨v,hv⟩ := exists_boundary n _ hh
    obtain ⟨c,rfl⟩ := cm_surjective hs (n + 1) v
    rw [i_cyclesMap,map_d] at hv
    obtain ⟨E,hE,hE0⟩ := exists_kill hadd hq hH hT hs htr
      ((cc W).iCycles n z - (cc W).d (n + 1) n c) (by rw [map_sub,hv,sub_self])
    rw [map_sub,sub_eq_zero] at hE0
    have h2: (cc W).homologyπ n z =
        HomologicalComplex.homologyMap E n ((cc W).homologyπ n z) := by
      rw [hE.hhom]
      rfl
    rw [h2,map_class]
    exact class_eq_zero n _ (E.f (n + 1) c) (by rw [i_cyclesMap,hE0,map_d])
  · intro h
    obtain ⟨z,rfl⟩ := exists_class n h
    obtain ⟨c,hc⟩ := cm_surjective hs n ((cc V).iCycles n z)
    obtain ⟨E,hE,hE0⟩ := exists_kill hadd hq hH hT hs htr
      ((cc W).d n ((ComplexShape.down ℕ).next n) c) (by
        rw [← map_d,hc]
        exact ConcreteCategory.congr_hom ((cc V).iCycles_d n _) z)
    obtain ⟨w,hw⟩ := exists_cycle n (E.f n c) (by rw [map_d,hE0])
    refine ⟨(cc W).homologyπ n w,?_⟩
    rw [map_class]
    congr 1
    apply iCycles_inj n
    rw [i_cyclesMap,hw,← hc]
    exact ConcreteCategory.congr_hom (congrArg (fun g => g.f n) hE.haug) c
end transfer
section cech
lemma hom_ext' {X Y: SSet.{u}} {f g: X ⟶ Y} (h: ∀ n (x: X.obj n),f.app n x = g.app n x) :
    f = g :=
  NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ (h n))
lemma RE.comp {X Y Z: SSet.{u}} {f: X ⟶ Y} {g: Y ⟶ Z} (hf: RationalEquivalence f)
    (hg: RationalEquivalence g) : RationalEquivalence (f ≫ g) := by
  intro n
  have := hf n
  have := hg n
  rw [SSet.homologyMap_comp]
  infer_instance
lemma RE.right {X Y Z: SSet.{u}} {f: X ⟶ Y} {g: Y ⟶ Z} (hf: RationalEquivalence f)
    (hg: RationalEquivalence (f ≫ g)) : RationalEquivalence g := by
  intro n
  have := hf n
  have h := hg n
  rw [SSet.homologyMap_comp] at h
  exact IsIso.of_isIso_comp_left (SSet.homologyMap f coeff.{u} n) _
lemma RE.left {X Y Z: SSet.{u}} {f: X ⟶ Y} {g: Y ⟶ Z} (hg: RationalEquivalence g)
    (hf: RationalEquivalence (f ≫ g)) : RationalEquivalence f := by
  intro n
  have := hg n
  have h := hf n
  rw [SSet.homologyMap_comp] at h
  exact IsIso.of_isIso_comp_right _ (SSet.homologyMap g coeff.{u} n)
lemma RE.of_inv {X Y: SSet.{u}} {f: X ⟶ Y} (g: Y ⟶ X) (h1: f ≫ g = 𝟙 _) (h2: g ≫ f = 𝟙 _) :
    RationalEquivalence f := fun n =>
  ⟨SSet.homologyMap g coeff.{u} n,by rw [← SSet.homologyMap_comp,h1,SSet.homologyMap_id],by
    rw [← SSet.homologyMap_comp,h2,SSet.homologyMap_id]⟩
variable {W V: SSet.{u}} (q: W ⟶ V)
lemma nat_app {n p: SimplexCategoryᵒᵖ} (θ: n ⟶ p) (x: W.obj n) :
    q.app p (W.map θ x) = V.map θ (q.app n x) := ConcreteCategory.congr_hom (q.naturality θ) x
def Cech: SimplicialObject SSet.{u} where
  obj P :=
    { obj n := {w: Fin (P.unop.len + 1) → W.obj n // ∀ i j,q.app n (w i) = q.app n (w j)}
      map θ := TypeCat.ofHom fun w => ⟨fun i => W.map θ (w.1 i),fun i j => by
        rw [nat_app,nat_app,w.2 i j]⟩
      map_id n := by
        refine ConcreteCategory.hom_ext _ _ fun w => Subtype.ext (funext fun i => ?_)
        exact W.map_id_apply _ _
      map_comp θ θ' := by
        refine ConcreteCategory.hom_ext _ _ fun w => Subtype.ext (funext fun i => ?_)
        exact W.map_comp_apply θ θ' _ }
  map θ :=
    { app n := TypeCat.ofHom fun w => ⟨fun i => w.1 (θ.unop.toOrderHom i),fun i j => w.2 _ _⟩
      naturality n p η := by
        ext w
        rfl }
  map_id P := by
    ext n w
    rfl
  map_comp θ θ' := by
    ext n w
    rfl
abbrev cechN (p: ℕ) : SSet.{u} := (Cech q).obj (op ⦋p⦌)
def cechFace (p: ℕ) (i: Fin (p + 2)) : cechN q (p + 1) ⟶ cechN q p := (Cech q).δ i
def cechAug: cechN q 0 ⟶ V where
  app n := TypeCat.ofHom fun w => q.app n (w.1 0)
  naturality n p θ := by
    ext w
    exact nat_app q θ (w.1 0)
def cechDiag (p: ℕ) : W ⟶ cechN q p where
  app n := TypeCat.ofHom fun w => ⟨fun _ => w,fun _ _ => rfl⟩
  naturality n p θ := by
    ext w
    rfl
lemma cechDiag_face (p: ℕ) (i: Fin (p + 2)) :
    cechDiag q (p + 1) ≫ cechFace q p i = cechDiag q p := rfl
lemma cechDiag_aug: cechDiag q 0 ≫ cechAug q = q := rfl
noncomputable def dC (p: ℕ) : cc (cechN q (p + 1)) ⟶ cc (cechN q p) :=
  ∑ i: Fin (p + 2),(-1: ℤ) ^ (i: ℕ) • cm (cechFace q p i)
lemma dC_dC (p: ℕ) : dC q (p + 1) ≫ dC q p = 0 :=
  AlgebraicTopology.AlternatingFaceMapComplex.d_squared
    (((SimplicialObject.whiskering _ _).obj
      ((SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj coeff.{u})).obj (Cech q)) p
lemma dC_aug: dC q 0 ≫ cm (cechAug q) = 0 := by
  have h: cechFace q 0 0 ≫ cechAug q = cechFace q 0 1 ≫ cechAug q := by
    ext n w
    exact w.2 _ _
  rw [dC,Fin.sum_univ_two,Preadditive.add_comp,Preadditive.zsmul_comp,Preadditive.zsmul_comp,
    ← cm_comp,← cm_comp,h]
  simp
lemma ι_dC {p n: ℕ} (w: (cechN q (p + 1)) _⦋n⦌) :
    (cechN q (p + 1)).ιChainComplex (R := coeff.{u}) w ≫ (dC q p).f n =
      ∑ i: Fin (p + 2),(-1: ℤ) ^ (i: ℕ) •
        (cechN q p).ιChainComplex (R := coeff.{u}) ((cechFace q p i).app _ w) := by
  have h: (dC q p).f n = ∑ i: Fin (p + 2),(-1: ℤ) ^ (i: ℕ) • (cm (cechFace q p i)).f n := by
    change (HomologicalComplex.eval _ _ n).map (dC q p) = _
    rw [dC,Functor.map_sum]
    rfl
  rw [h,Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_zsmul,ι_cm]
variable (hs: ∀ n,Function.Surjective (q.app (op ⦋n⦌)))
noncomputable def consC {p n: ℕ} (w: (cechN q p) _⦋n⦌) : (cechN q (p + 1)) _⦋n⦌ :=
  ⟨Fin.cons (Function.surjInv (hs n) (q.app _ (w.1 0))) w.1,by
    have h: ∀ i,q.app _ ((Fin.cons (Function.surjInv (hs n) (q.app _ (w.1 0))) w.1 :
        Fin (p + 2) → W _⦋n⦌) i) = q.app _ (w.1 0) := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Function.surjInv_eq (hs n) _
      · exact w.2 i 0
    intro i j
    exact (h i).trans (h j).symm⟩
lemma face_zero_consC {p n: ℕ} (w: (cechN q p) _⦋n⦌) :
    (cechFace q p 0).app _ (consC q hs w) = w := rfl
lemma face_succ_consC {p n: ℕ} (w: (cechN q (p + 1)) _⦋n⦌) (i: Fin (p + 2)) :
    (cechFace q (p + 1) i.succ).app _ (consC q hs w) =
      consC q hs ((cechFace q p i).app _ w) := by
  refine Subtype.ext (funext fun j => ?_)
  refine Fin.cases ?_ (fun j => ?_) j
  · change Function.surjInv (hs n) (q.app _ (w.1 0)) =
      Function.surjInv (hs n) (q.app _ (w.1 (i.succAbove 0)))
    rw [w.2 0 (i.succAbove 0)]
  · change (Fin.cons _ w.1: Fin (p + 3) → W _⦋n⦌) (i.succ.succAbove j.succ) =
      w.1 (i.succAbove j)
    rw [Fin.succ_succAbove_succ]
    rfl
lemma hC_succ (p n: ℕ) : push (consC q hs (p := p + 1) (n := n)) ≫ (dC q (p + 1)).f n =
    𝟙 _ - (dC q p).f n ≫ push (consC q hs) := by
  apply SSet.chainComplex_hom_ext
  intro w
  rw [← Category.assoc,ι_push,ι_dC,Fin.sum_univ_succ,face_zero_consC,Preadditive.comp_sub,
    Category.comp_id,← Category.assoc,ι_dC,Preadditive.sum_comp,sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [face_succ_consC,Preadditive.zsmul_comp,ι_push,Fin.val_succ,pow_succ,mul_neg_one,
      neg_smul]
noncomputable def liftC {n: ℕ} (v: V _⦋n⦌) : (cechN q 0) _⦋n⦌ :=
  ⟨fun _ => Function.surjInv (hs n) v,fun _ _ => rfl⟩
lemma hC_zero (n: ℕ) : push (consC q hs (p := 0) (n := n)) ≫ (dC q 0).f n =
    𝟙 _ - (cm (cechAug q)).f n ≫ push (liftC q hs) := by
  apply SSet.chainComplex_hom_ext
  intro w
  have h: (cechFace q 0 1).app _ (consC q hs w) = liftC q hs ((cechAug q).app _ w) := by
    refine Subtype.ext (funext fun j => ?_)
    obtain rfl: j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  rw [← Category.assoc,ι_push,ι_dC,Fin.sum_univ_two,face_zero_consC,h,Preadditive.comp_sub,
    Category.comp_id,← Category.assoc,ι_cm,ι_push]
  simp [sub_eq_add_neg]
lemma aug_lift (n: ℕ) : push (liftC q hs) ≫ (cm (cechAug q)).f n = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro v
  have h: (cechAug q).app _ (liftC q hs v) = v := Function.surjInv_eq (hs n) v
  rw [← Category.assoc,ι_push,ι_cm,h,Category.comp_id]
def cechPr: cechN q 0 ⟶ W where
  app n := TypeCat.ofHom fun w => w.1 0
  naturality n p θ := by
    refine ConcreteCategory.hom_ext _ _ fun w => ?_
    rfl
lemma cechPr_diag: cechPr q ≫ cechDiag q 0 = 𝟙 _ := by
  refine hom_ext' fun n w => Subtype.ext (funext fun j => ?_)
  obtain rfl: j = 0 := Subsingleton.elim (α := Fin 1) _ _
  rfl
lemma cechDiag_pr: cechDiag q 0 ≫ cechPr q = 𝟙 _ := rfl
lemma cechDiag_zero_equiv: RationalEquivalence (cechDiag q 0) :=
  RE.of_inv (cechPr q) (cechDiag_pr q) (cechPr_diag q)
include hs in
theorem cech (hiso: ∀ p,RationalEquivalence (cechDiag q p)) : RationalEquivalence q := by
  have h1: RationalEquivalence (cechAug q) := by
    refine augmented_iso (cc V) (fun p => cc (cechN q p)) (cm (cechAug q)) (dC q) (dC_aug q)
      (dC_dC q) (fun n x => ⟨push (liftC q hs) x,?_⟩) (fun n x hx => ?_) (fun p n x hx => ?_) ?_
    · exact ConcreteCategory.congr_hom (aug_lift q hs n) x
    · refine ⟨push (consC q hs) x,?_⟩
      refine (ConcreteCategory.congr_hom (hC_zero q hs n) x).trans ?_
      change x - push (liftC q hs) ((cm (cechAug q)).f n x) = x
      have hx': (cm (cechAug q)).f n x = 0 := hx
      rw [hx',map_zero,sub_zero]
    · refine ⟨push (consC q hs) x,?_⟩
      refine (ConcreteCategory.congr_hom (hC_succ q hs p n) x).trans ?_
      change x - push (consC q hs) ((dC q p).f n x) = x
      have hx': (dC q p).f n x = 0 := hx
      rw [hx',map_zero,sub_zero]
    · intro p hp n
      refine isIso_homologyMap_alternating (cechN q) (cechFace q)
        (fun p => cechPr q ≫ cechDiag q p) (fun p i => by
          rw [Category.assoc,cechDiag_face]) (fun p n => ?_) p hp n
      exact RE.comp (RE.of_inv (cechDiag q 0) (cechPr_diag q) (cechDiag_pr q)) (hiso p) n
  intro n
  have h2 := h1 n
  have h3 := hiso 0 n
  have h4: SSet.homologyMap q coeff.{u} n = SSet.homologyMap (cechDiag q 0) coeff.{u} n ≫
      SSet.homologyMap (cechAug q) coeff.{u} n := by
    rw [← SSet.homologyMap_comp,cechDiag_aug]
  rw [h4]
  infer_instance
end cech
section cochains
variable {B: Type u} [AddCommGroup B]
theorem cob_hom {A C: Type*} [AddCommGroup A] [AddCommGroup C] (f: A →+ C) {n: SimplexCategory}
    {k: ℕ} (a: (⦋k⦌ ⟶ n) → A) (σ: ⦋k + 1⦌ ⟶ n) : cob (fun τ => f (a τ)) σ = f (cob a σ) := by
  simp [cob,map_sum,map_zsmul]
theorem cob_sub {A: Type*} [AddCommGroup A] {n: SimplexCategory} {k: ℕ}
    (a b: (⦋k⦌ ⟶ n) → A) (σ: ⦋k + 1⦌ ⟶ n) :
    cob (fun τ => a τ - b τ) σ = cob a σ - cob b σ := by
  simp [cob,smul_sub,Finset.sum_sub_distrib]
theorem cob_add {A: Type*} [AddCommGroup A] {n: SimplexCategory} {k: ℕ}
    (a b: (⦋k⦌ ⟶ n) → A) (σ: ⦋k + 1⦌ ⟶ n) :
    cob (fun τ => a τ + b τ) σ = cob a σ + cob b σ := by
  simp [cob,smul_add,Finset.sum_add_distrib]
theorem cob_zero {A: Type*} [AddCommGroup A] {n: SimplexCategory} {k: ℕ} (σ: ⦋k + 1⦌ ⟶ n) :
    cob (fun _: ⦋k⦌ ⟶ n => (0: A)) σ = 0 := by
  simp [cob]
theorem cob_const {A: Type*} [AddCommGroup A] {n: SimplexCategory} (t: A) (σ: ⦋0 + 1⦌ ⟶ n) :
    cob (fun _: ⦋0⦌ ⟶ n => t) σ = 0 := by
  simp [cob,Fin.sum_univ_two]
structure IsCoc {S: SSet.{u}} {m: ℕ} (κ: S _⦋m + 1⦌ → B) : Prop where
  nrm: ∀ (n: SimplexCategory) (y: S.obj (op n)) (σ: ⦋m + 1⦌ ⟶ n),¬ Mono σ →
    κ (S.map σ.op y) = 0
  closed: ∀ (n: SimplexCategory) (y: S.obj (op n)) (σ: ⦋m + 1 + 1⦌ ⟶ n),
    cob (fun τ => κ (S.map τ.op y)) σ = 0
def Mo {m: ℕ} (Y: SSet.{u}) (κ: Y _⦋m + 1⦌ → B) : SSet.{u} where
  obj n := {q: Y.obj n × ((⦋m⦌ ⟶ n.unop) → B) //
    (∀ σ,cob q.2 σ = κ (Y.map σ.op q.1)) ∧ ∀ σ,¬ Mono σ → q.2 σ = 0}
  map θ := TypeCat.ofHom fun q => ⟨(Y.map θ q.1.1,fun σ => q.1.2 (σ ≫ θ.unop)),
    fun σ => by
      rw [cob_pull,q.2.1]
      simp,fun σ hσ => q.2.2 _ fun hm => hσ (mono_of_mono σ θ.unop)⟩
  map_id n := by
    ext q <;> simp
  map_comp θ θ' := by
    ext q <;> simp
lemma Mo.ext' {m: ℕ} {Y: SSet.{u}} {κ: Y _⦋m + 1⦌ → B} {n: SimplexCategoryᵒᵖ}
    {x x': (Mo Y κ).obj n} (h1: x.1.1 = x'.1.1) (h2: ∀ σ,x.1.2 σ = x'.1.2 σ) : x = x' :=
  Subtype.ext (Prod.ext h1 (funext h2))
def pr {m: ℕ} (Y: SSet.{u}) (κ: Y _⦋m + 1⦌ → B) : Mo Y κ ⟶ Y where
  app n := TypeCat.ofHom fun x => x.1.1
  naturality n p θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rfl
lemma pr_surjective {m: ℕ} {Y: SSet.{u}} {κ: Y _⦋m + 1⦌ → B} (hκ: IsCoc κ) (n: ℕ) :
    Function.Surjective ((pr Y κ).app (op ⦋n⦌)) := by
  intro y
  refine ⟨⟨(y,fun τ => κ (Y.map (cone τ).op y)),fun σ => ?_,fun σ hσ => ?_⟩,rfl⟩
  · have h := cob_cone (fun σ: ⦋m + 1⦌ ⟶ ⦋n⦌ => κ (Y.map σ.op y)) σ
    rw [hκ.closed,sub_eq_zero] at h
    exact h.symm
  · refine hκ.nrm _ y _ fun hm => hσ ?_
    rw [← delta_zero_cone σ]
    infer_instance
section extension
variable {A: Type u} [AddCommGroup A] {B: AddSubgroup A} {k: ℕ} {S: SSet.{u}}
  (κ: S _⦋k + 1 + 1⦌ → B)
abbrev EA: SSet.{u} := Mo (m := k + 1) S (fun y => (κ y: A))
def lam: (EA κ) _⦋k + 1⦌ → A ⧸ B := fun x => QuotientAddGroup.mk' B (x.1.2 (𝟙 _))
lemma lam_map {n: SimplexCategory} (x: (EA κ).obj (op n)) (σ: ⦋k + 1⦌ ⟶ n) :
    lam κ ((EA κ).map σ.op x) = QuotientAddGroup.mk' B (x.1.2 σ) := by
  change QuotientAddGroup.mk' B (x.1.2 (𝟙 _ ≫ σ)) = _
  rw [Category.id_comp]
lemma mk_coe (b: B) : QuotientAddGroup.mk' B (b: A) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 b.2
lemma lam_coc: IsCoc (lam κ) where
  nrm n x σ hσ := by rw [lam_map,x.2.2 σ hσ,map_zero]
  closed n x σ := by
    simp only [lam_map]
    rw [cob_hom,x.2.1,mk_coe]
abbrev Wb: SSet.{u} := Mo (m := k) (EA κ) (lam κ)
def gpt {n: SimplexCategoryᵒᵖ} (x: (Wb κ).obj n) (a: Coch A k n.unop) : (Wb κ).obj n :=
  ⟨(⟨(x.1.1.1.1,fun σ => x.1.1.1.2 σ - cob a.1 σ),fun σ => by
      rw [cob_sub,cob_cob,sub_zero,x.1.1.2.1],fun σ hσ => by
      simp only [x.1.1.2.2 σ hσ,cob_normalized a.1 a.2 σ hσ,sub_zero]⟩,
    fun σ => x.1.2 σ - QuotientAddGroup.mk' B (a.1 σ)),fun σ => by
      refine Eq.trans ?_ (lam_map (n := n.unop) κ _ σ).symm
      have h := (x.2.1 σ).trans (lam_map (n := n.unop) κ _ σ)
      rw [cob_sub,cob_hom,h,← map_sub],fun σ hσ => by
      simp only [x.2.2 σ hσ,a.2 σ hσ,map_zero,sub_zero]⟩
lemma gpt_map {n p: SimplexCategoryᵒᵖ} (θ: n ⟶ p) (x: (Wb κ).obj n) (a: Coch A k n.unop) :
    (Wb κ).map θ (gpt κ x a) = gpt κ ((Wb κ).map θ x) (a.pull θ.unop) := by
  refine Mo.ext' (Mo.ext' rfl fun σ => ?_) fun σ => rfl
  exact congrArg (fun z => x.1.1.1.2 (σ ≫ θ.unop) - z) (cob_pull θ.unop a.1 σ).symm
def zc (A: Type u) [AddCommGroup A] (k: ℕ) (n: SimplexCategory) : Coch A k n :=
  ⟨fun _ => 0,fun _ _ => rfl⟩
lemma gpt_zero {n: SimplexCategoryᵒᵖ} (x: (Wb κ).obj n) : gpt κ x (zc A k n.unop) = x := by
  refine Mo.ext' (Mo.ext' rfl fun σ => ?_) fun σ => ?_
  · change x.1.1.1.2 σ - cob (fun _ => 0) σ = _
    rw [cob_zero,sub_zero]
  · change x.1.2 σ - QuotientAddGroup.mk' B 0 = _
    rw [map_zero,sub_zero]
variable (g: ∀ n,(Wb κ).obj n → Coch A k n.unop)
  (hg: ∀ n p (θ: n ⟶ p) x,g p ((Wb κ).map θ x) = (g n x).pull θ.unop)
def gauge: Wb κ ⟶ Wb κ where
  app n := TypeCat.ofHom fun x => gpt κ x (g n x)
  naturality n p θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change gpt κ ((Wb κ).map θ x) (g p ((Wb κ).map θ x)) = (Wb κ).map θ (gpt κ x (g n x))
    rw [gpt_map,hg]
noncomputable def gaugeH :
    MonoidalCategoryStruct.tensorObj (Wb κ) (Δ[1] : SSet.{u}) ⟶ Wb κ where
  app n := TypeCat.ofHom fun x => gpt κ x.1 (mix x.2 (g n x.1) (zc A k n.unop))
  naturality n p θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change gpt κ ((Wb κ).map θ x.1) (mix ((Δ[1] : SSet.{u}).map θ x.2)
      (g p ((Wb κ).map θ x.1)) (zc A k p.unop)) =
      (Wb κ).map θ (gpt κ x.1 (mix x.2 (g n x.1) (zc A k n.unop)))
    rw [gpt_map,hg]
    rfl
noncomputable def gaugeHomotopy: SSet.Homotopy (𝟙 (Wb κ)) (gauge κ g hg) where
  h := gaugeH κ g hg
  h₀ := hom_ext' fun n x => gpt_zero κ x
  h₁ := hom_ext' fun n x => rfl
  rel := by
    ext n q
    exact q.1.2.elim
lemma gauge_homology (n: ℕ) : SSet.homologyMap (gauge κ g hg) coeff.{u} n = 𝟙 _ := by
  rw [← (gaugeHomotopy κ g hg).congr_homologyMap coeff.{u} n,SSet.homologyMap_id]
open scoped Classical in
noncomputable def sec (t: A ⧸ B) : A :=
  if t = 0 then 0 else (QuotientAddGroup.mk'_surjective B t).choose
lemma sec_zero: sec (0: A ⧸ B) = 0 := if_pos rfl
lemma mk_sec (t: A ⧸ B) : QuotientAddGroup.mk' B (sec t) = t := by
  unfold sec
  split_ifs with h
  · rw [h,map_zero]
  · exact (QuotientAddGroup.mk'_surjective B t).choose_spec
noncomputable def secC (n: SimplexCategoryᵒᵖ) (x: (Wb κ).obj n) : Coch A k n.unop :=
  ⟨fun σ => sec (x.1.2 σ),fun σ hσ => (congrArg sec (x.2.2 σ hσ)).trans sec_zero⟩
def inc: Mo (m := k + 1) S κ ⟶ EA κ where
  app n := TypeCat.ofHom fun x => ⟨(x.1.1,fun σ => (x.1.2 σ: A)),fun σ => by
    refine (cob_hom B.subtype x.1.2 σ).trans ?_
    rw [x.2.1]
    rfl,fun σ hσ => congrArg (fun b: B => (b: A)) (x.2.2 σ hσ)⟩
  naturality n p θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rfl
def jW: Mo (m := k + 1) S κ ⟶ Wb κ where
  app n := TypeCat.ofHom fun x => ⟨((inc κ).app n x,fun _ => 0),fun σ => by
    refine Eq.trans ?_ (lam_map (n := n.unop) κ _ σ).symm
    exact (cob_zero σ).trans (mk_coe (x.1.2 σ)).symm,fun _ _ => rfl⟩
  naturality n p θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rfl
lemma jW_pr: jW κ ≫ pr (EA κ) (lam κ) = inc κ := rfl
noncomputable def rW: Wb κ ⟶ Mo (m := k + 1) S κ where
  app n := TypeCat.ofHom fun x => ⟨(x.1.1.1.1,fun σ =>
      ⟨x.1.1.1.2 σ - cob (secC κ n x).1 σ,by
        rw [← QuotientAddGroup.eq_zero_iff]
        change QuotientAddGroup.mk' B _ = 0
        have h := (x.2.1 σ).trans (lam_map (n := n.unop) κ _ σ)
        rw [map_sub,← h,← cob_hom]
        simp only [secC,mk_sec]
        exact sub_self _⟩),fun σ => by
      apply Subtype.ext
      refine (cob_hom B.subtype _ σ).symm.trans ?_
      change cob (fun σ => x.1.1.1.2 σ - cob (secC κ n x).1 σ) σ = _
      rw [cob_sub,cob_cob,sub_zero,x.1.1.2.1],fun σ hσ => by
      apply Subtype.ext
      change x.1.1.1.2 σ - cob (secC κ n x).1 σ = 0
      rw [x.1.1.2.2 σ hσ,cob_normalized _ (secC κ n x).2 σ hσ,sub_zero]⟩
  naturality n p θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Mo.ext' rfl fun σ => Subtype.ext ?_
    exact congrArg (fun z => x.1.1.1.2 (σ ≫ θ.unop) - z) (cob_pull θ.unop (secC κ n x).1 σ)
lemma jW_rW: jW κ ≫ rW κ = 𝟙 _ := by
  refine hom_ext' fun n x => Mo.ext' rfl fun σ => Subtype.ext ?_
  change (x.1.2 σ: A) - cob (fun _ => sec (0: A ⧸ B)) σ = _
  rw [sec_zero,cob_zero,sub_zero]
  rfl
lemma rW_jW: rW κ ≫ jW κ = gauge κ (secC κ) (fun _ _ _ _ => rfl) := by
  refine hom_ext' fun n x => Mo.ext' rfl fun σ => ?_
  change 0 = x.1.2 σ - QuotientAddGroup.mk' B (sec (x.1.2 σ))
  rw [mk_sec,sub_self]
lemma jW_equiv: RationalEquivalence (jW κ) := fun n =>
  ⟨SSet.homologyMap (rW κ) coeff.{u} n,by
    rw [← SSet.homologyMap_comp,jW_rW,SSet.homologyMap_id],by
    rw [← SSet.homologyMap_comp,rW_jW]
    exact gauge_homology κ _ _ n⟩
lemma inc_of_pr (h: RationalEquivalence (pr (EA κ) (lam κ))) : RationalEquivalence (inc κ) := by
  rw [← jW_pr]
  exact RE.comp (jW_equiv κ) h
end extension
section zero
variable {A: Type u} [AddCommGroup A] {B: AddSubgroup A} {S: SSet.{u}}
  (κ: S _⦋0 + 1 + 1⦌ → B)
instance mono_zero {n: SimplexCategory} (σ: ⦋0⦌ ⟶ n) : Mono σ := by
  rw [SimplexCategory.mono_iff_injective]
  exact fun i j _ => Subsingleton.elim (α := Fin 1) i j
def act (t: A ⧸ B) : Wb κ ⟶ Wb κ where
  app n := TypeCat.ofHom fun x => ⟨(x.1.1,fun σ => x.1.2 σ + t),fun σ => by
    rw [cob_add,cob_const,add_zero,x.2.1],fun σ hσ => (hσ inferInstance).elim⟩
  naturality n p θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rfl
lemma act_eq (t: A ⧸ B) : act κ t = gauge κ
    (fun n _ => ⟨fun _ => sec (-t),fun σ hσ => (hσ inferInstance).elim⟩)
    (fun _ _ _ _ => rfl) := by
  refine hom_ext' fun n x => Mo.ext' (Mo.ext' rfl fun σ => ?_) fun σ => ?_
  · change _ = x.1.1.1.2 σ - cob (fun _ => sec (-t)) σ
    rw [cob_const,sub_zero]
    rfl
  · change x.1.2 σ + t = x.1.2 σ - QuotientAddGroup.mk' B (sec (-t))
    rw [mk_sec,sub_neg_eq_add]
lemma const_of_closed {T: Type u} [AddCommGroup T] {n: ℕ} (d: (⦋0⦌ ⟶ ⦋n⦌) → T)
    (hd: ∀ σ,cob d σ = 0) (σ σ': ⦋0⦌ ⟶ ⦋n⦌) : d σ = d σ' := by
  have h: ∀ σ,d σ = d (SimplexCategory.δ 1 ≫ cone σ) := by
    intro σ
    have h1 := hd (cone σ)
    rw [cob,Fin.sum_univ_two,delta_zero_cone] at h1
    simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_smul] at h1
    exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h1)
  have h2: SimplexCategory.δ 1 ≫ cone σ = SimplexCategory.δ 1 ≫ cone σ' := by
    ext i
    obtain rfl: i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  rw [h σ,h σ',h2]
theorem theta_zero (htor: ∀ a: A,∃ n: ℕ,0 < n ∧ n • a ∈ B) :
    RationalEquivalence (inc κ) := by
  apply inc_of_pr
  refine transfer (T := A ⧸ B) (ρ := act κ) ?_ (fun t => rfl) (fun t n => ?_) ?_
    (pr_surjective (lam_coc κ)) ?_
  · intro s t
    refine hom_ext' fun n x => Mo.ext' rfl fun σ => (add_assoc _ _ _).symm
  · rw [act_eq]
    exact gauge_homology κ _ _ n
  · intro t
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective B t
    obtain ⟨n,hn,h⟩ := htor a
    exact ⟨n,hn,by rw [← map_nsmul]; exact (QuotientAddGroup.eq_zero_iff _).2 h⟩
  · intro n x y hxy
    have hb: x.1.1 = y.1.1 := hxy
    refine ⟨y.1.2 (SimplexCategory.const _ _ 0) - x.1.2 (SimplexCategory.const _ _ 0),?_⟩
    refine Mo.ext' hb.symm fun σ => ?_
    have h := const_of_closed (fun σ => y.1.2 σ - x.1.2 σ) (fun σ => by
      rw [cob_sub,x.2.1,y.2.1,hb,sub_self]) σ (SimplexCategory.const _ _ 0)
    change y.1.2 σ = x.1.2 σ + _
    rw [← h]
    abel
end zero
section positive
variable {T: Type u} [AddCommGroup T] {m: ℕ}
def Triv (T: Type u) [AddCommGroup T] (m: ℕ) : Prop :=
  ∀ S: SSet.{u},RationalEquivalence (pr S (fun _: S _⦋m + 1⦌ => (0: T)))
variable {S: SSet.{u}} (μ: S _⦋m + 1⦌ → T)
lemma base_eq {p: ℕ} {n: SimplexCategoryᵒᵖ} (w: (cechN (pr S μ) p).obj n) (i j: Fin (p + 1)) :
    (w.1 i).1.1 = (w.1 j).1.1 := w.2 i j
def psi (p: ℕ) : cechN (pr S μ) (p + 1) ⟶
    Mo (cechN (pr S μ) p) (fun _: (cechN (pr S μ) p) _⦋m + 1⦌ => (0: T)) where
  app n := TypeCat.ofHom fun w => ⟨((cechFace (pr S μ) p 0).app n w,
    fun σ => (w.1 0).1.2 σ - (w.1 1).1.2 σ),fun σ => by
      rw [cob_sub,(w.1 0).2.1,(w.1 1).2.1,base_eq μ w 0 1,sub_self],fun σ hσ => by
      simp only [(w.1 0).2.2 σ hσ,(w.1 1).2.2 σ hσ,sub_self]⟩
  naturality n p θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rfl
def addPt {n: SimplexCategoryᵒᵖ} (x: (Mo S μ).obj n) (z: (⦋m⦌ ⟶ n.unop) → T)
    (h1: ∀ σ,cob z σ = 0) (h2: ∀ σ,¬ Mono σ → z σ = 0) : (Mo S μ).obj n :=
  ⟨(x.1.1,fun σ => x.1.2 σ + z σ),fun σ => by rw [cob_add,h1,add_zero,x.2.1],fun σ hσ => by
    simp only [x.2.2 σ hσ,h2 σ hσ,add_zero]⟩
def phi (p: ℕ) : Mo (cechN (pr S μ) p) (fun _: (cechN (pr S μ) p) _⦋m + 1⦌ => (0: T)) ⟶
    cechN (pr S μ) (p + 1) where
  app n := TypeCat.ofHom fun x => ⟨Fin.cons (addPt μ (x.1.1.1 0) x.1.2 x.2.1 x.2.2) x.1.1.1,by
    have h: ∀ i,((Fin.cons (addPt μ (x.1.1.1 0) x.1.2 x.2.1 x.2.2) x.1.1.1 :
        Fin (p + 2) → (Mo S μ).obj n) i).1.1 = (x.1.1.1 0).1.1 := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · exact base_eq μ x.1.1 i 0
    intro i j
    exact (h i).trans (h j).symm⟩
  naturality n p' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (funext fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · rfl
lemma psi_phi (p: ℕ) : psi μ p ≫ phi μ p = 𝟙 _ := by
  refine hom_ext' fun n w => Subtype.ext (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Mo.ext' (base_eq μ w 1 0) fun σ => ?_
    exact add_sub_cancel ((w.1 1).1.2 σ) ((w.1 0).1.2 σ)
  · rfl
lemma phi_psi (p: ℕ) : phi μ p ≫ psi μ p = 𝟙 _ := by
  refine hom_ext' fun n x => Mo.ext' rfl fun σ => ?_
  exact add_sub_cancel_left ((x.1.1.1 0).1.2 σ) (x.1.2 σ)
lemma face_equiv (hT: Triv T m) (p: ℕ) : RationalEquivalence (cechFace (pr S μ) p 0) :=
  RE.comp (f := psi μ p) (g := pr _ _) (RE.of_inv (phi μ p) (psi_phi μ p) (phi_psi μ p)) (hT _)
lemma diag_equiv (hT: Triv T m) (p: ℕ) : RationalEquivalence (cechDiag (pr S μ) p) := by
  induction p with
  | zero => exact cechDiag_zero_equiv _
  | succ p ih =>
    refine RE.left (face_equiv μ hT p) ?_
    rw [cechDiag_face]
    exact ih
theorem pr_equiv (hT: Triv T m) (hμ: IsCoc μ) : RationalEquivalence (pr S μ) :=
  cech _ (pr_surjective hμ) (diag_equiv μ hT)
lemma triv_of_inc (h: ∀ S: SSet.{u},
    RationalEquivalence (inc (fun _: S _⦋m + 1 + 1⦌ => (0: (⊥ : AddSubgroup T))))) :
    Triv T (m + 1) := by
  intro S
  refine RE.right (h S) ?_
  refine RE.of_inv
    { app := fun n => TypeCat.ofHom fun y => ⟨(y,fun _ => 0),fun σ => cob_zero σ,fun _ _ => rfl⟩
      naturality := fun n p θ => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        rfl } ?_ ?_
  · exact hom_ext' fun n x => Mo.ext' rfl fun σ => Subsingleton.elim _ _
  · exact hom_ext' fun n x => rfl
end positive
theorem theta (k: ℕ) : ∀ (A: Type u) [AddCommGroup A] (B: AddSubgroup A),
    (∀ a: A,∃ n: ℕ,0 < n ∧ n • a ∈ B) → ∀ (S: SSet.{u}) (κ: S _⦋k + 1 + 1⦌ → B),
      RationalEquivalence (inc κ) := by
  induction k with
  | zero => exact fun A _ B htor S κ => theta_zero κ htor
  | succ k ih =>
    intro A _ B htor S κ
    apply inc_of_pr
    refine pr_equiv _ (triv_of_inc fun S' => ih (A ⧸ B) ⊥ (fun t => ?_) S' _) (lam_coc κ)
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective B t
    obtain ⟨n,hn,h⟩ := htor a
    exact ⟨n,hn,by rw [← map_nsmul]; exact (QuotientAddGroup.eq_zero_iff _).2 h⟩
end cochains
section final
def fullModel {B: Type u} [AddCommGroup B] {k: ℕ} (Y: SSet.{u}) (κ: Y _⦋k + 2⦌ → B) :
    SSet.{u} where
  obj n := {q: Y.obj n × ((⦋k + 1⦌ ⟶ n.unop) → B) //
    (∀ σ,cob q.2 σ = κ (Y.map σ.op q.1)) ∧ ∀ σ,¬ Mono σ → q.2 σ = 0}
  map θ := TypeCat.ofHom fun q => ⟨(Y.map θ q.1.1,fun σ => q.1.2 (σ ≫ θ.unop)),
    fun σ => by
      rw [cob_pull,q.2.1]
      simp,fun σ hσ => q.2.2 _ fun hm => hσ (mono_of_mono σ θ.unop)⟩
  map_id n := by
    ext q <;> simp
  map_comp θ θ' := by
    ext q <;> simp
variable {A: Type u} [AddCommGroup A] {B: AddSubgroup A} {k: ℕ} (Y: SSet.{u})
  (κ: Y _⦋k + 2⦌ → B)
def coeffMap: fullModel Y κ ⟶ fullModel Y (fun y => (κ y: A)) where
  app n := TypeCat.ofHom fun x => ⟨(x.1.1,fun σ => (x.1.2 σ: A)),fun σ => by
    refine (cob_hom B.subtype x.1.2 σ).trans ?_
    rw [x.2.1]
    rfl,fun σ hσ => congrArg (fun b: B => (b: A)) (x.2.2 σ hσ)⟩
  naturality n p θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rfl
end final
end Helper2c
namespace Helper1c
section DoubleComplex
variable {C: ℕ → ℕ → Type u} [∀ p n,AddCommGroup (C p n)]
def DBd (d: ∀ p n,C p n →+ C p (n + 1)) (p n: ℕ) (x: C p n) : Prop :=
  match n,x with
  | 0,x => x = 0
  | n + 1,x => ∃ y,d p n y = x
def DAcy (d: ∀ p n,C p n →+ C p (n + 1)) (p n: ℕ) : Prop :=
  ∀ x,d p n x = 0 → DBd d p n x
variable (d: ∀ p n,C p n →+ C p (n + 1)) (e: ∀ p n,C p n →+ C (p + 1) n)
  (dd: ∀ p n x,d p (n + 1) (d p n x) = 0)
  (comm: ∀ p n x,d (p + 1) n (e p n x) = e p (n + 1) (d p n x))
  (ee: ∀ p n x,e (p + 1) n (e p n x) = 0)
  (ex0: ∀ n x,e 0 n x = 0 → x = 0)
  (ex: ∀ p n x,e (p + 1) n x = 0 → ∃ y,e p n y = x)
include dd comm ee ex in
theorem dc_fix (i: ℕ) : ∀ p,(∀ p' b,p + 2 ≤ p' → p' + b ≤ p + 2 + i → DAcy d p' b) →
    ∀ y: C (p + 1) i,d _ _ (e _ _ y) = 0 → ∃ y',e _ _ y' = 0 ∧ d _ _ y' = d _ _ y := by
  induction i with
  | zero =>
    intro p H y hy
    exact ⟨y,H (p + 2) 0 le_rfl le_rfl _ hy,rfl⟩
  | succ i ih =>
    intro p H y hy
    obtain ⟨z,hz⟩ := H (p + 2) (i + 1) le_rfl le_rfl _ hy
    have h1: d _ _ (e (p + 1 + 1) i z) = 0 := by
      rw [comm,hz,ee]
    obtain ⟨z',h2,h3⟩ := ih (p + 1) (fun p' b h h' => H p' b (by omega) (by omega)) z h1
    obtain ⟨w,hw⟩ := ex _ _ _ h2
    refine ⟨y - d _ _ w,?_,by rw [map_sub,dd,sub_zero]⟩
    rw [map_sub,← comm,hw,h3,hz,sub_self]
include dd comm ee ex0 ex in
theorem dc_zero (j: ℕ) (H: ∀ p' b,2 ≤ p' → p' + b ≤ 1 + j → DAcy d p' b)
    (x: C 0 j) (he: DBd d 1 j (e _ _ x)) : DBd d 0 j x := by
  cases j with
  | zero => exact ex0 _ _ he
  | succ j =>
    obtain ⟨y,hy⟩ := he
    obtain ⟨y',h1,h2⟩ := dc_fix d e dd comm ee ex j 0
      (fun p' b h h' => H p' b (by omega) (by omega)) y (by rw [comm,hy,ee])
    obtain ⟨t,ht⟩ := ex _ _ _ h1
    refine ⟨t,?_⟩
    rw [← sub_eq_zero]
    apply ex0
    rw [map_sub,← comm,ht,h2,hy,sub_self]
include dd comm ee ex0 ex in
theorem dc_one (j: ℕ) (H: ∀ p' b,3 ≤ p' → p' + b ≤ 2 + j → DAcy d p' b)
    (h0: DAcy d 0 j) (x: C 1 j) (hx: d _ _ x = 0) (he: DBd d 2 j (e _ _ x)) :
    DBd d 1 j x := by
  have key: ∀ x: C 1 j,d _ _ x = 0 → e _ _ x = 0 → DBd d 1 j x := by
    intro x hx he
    obtain ⟨t,rfl⟩ := ex _ _ _ he
    have h1 := h0 t (ex0 _ _ (by rw [← comm,hx]))
    cases j with
    | zero => exact (congrArg _ h1).trans (map_zero _)
    | succ j =>
      obtain ⟨s,rfl⟩ := h1
      exact ⟨e _ _ s,comm _ _ _⟩
  cases j with
  | zero => exact key x hx he
  | succ j =>
    obtain ⟨y,hy⟩ := he
    obtain ⟨y',h1,h2⟩ := dc_fix d e dd comm ee ex j 1
      (fun p' b h h' => H p' b (by omega) (by omega)) y (by rw [comm,hy,ee])
    obtain ⟨t,ht⟩ := ex _ _ _ h1
    obtain ⟨s,hs⟩ := key (x - d _ _ t) (by rw [map_sub,hx,dd,sub_zero])
      (by rw [map_sub,← comm,ht,h2,hy,sub_self])
    exact ⟨s + t,by rw [map_add,hs,sub_add_cancel]⟩
end DoubleComplex
def cob {A: Type*} [AddCommGroup A] {n: SimplexCategory} {k: ℕ} (a: (⦋k⦌ ⟶ n) → A) :
    (⦋k + 1⦌ ⟶ n) → A :=
  fun σ => ∑ i: Fin (k + 2),(-1: ℤ) ^ (i: ℕ) • a (SimplexCategory.δ i ≫ σ)
theorem cob_cob {A: Type*} [AddCommGroup A] {n: SimplexCategory} {k: ℕ}
    (a: (⦋k⦌ ⟶ n) → A) (σ: ⦋k + 2⦌ ⟶ n) : cob (cob a) σ = 0 := by
  simp only [cob,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm,← Finset.sum_product']
  let P := Fin (k + 2) × Fin (k + 3)
  let S: Finset P := Finset.univ.filter fun ij => (ij.2: ℕ) ≤ (ij.1: ℕ)
  rw [Finset.univ_product_univ,← Finset.sum_add_sum_compl S,← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ: ∀ ij: P,ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)),ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S,φ,Finset.compl_filter,Finset.mem_filter_univ,Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    lia
  · rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congr_arg Prod.snd h,
      by simpa [φ,Fin.castSucc_castLT] using! congr_arg Fin.castSucc (congr_arg Prod.fst h)⟩
  · rintro ⟨i',j'⟩ hij'
    simp_rw [S,Finset.compl_filter,Finset.mem_filter_univ,not_le] at hij'
    refine ⟨(j'.pred <| ?_,Fin.castSucc i'),?_,?_⟩
    · rintro rfl
      simp only [Fin.val_zero,not_lt_zero] at hij'
    · simpa [S] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ,Fin.castLT_castSucc,Fin.succ_pred]
  · rintro ⟨i,j⟩ hij
    have h1: j ≤ Fin.castSucc i := by simpa [S] using! hij
    have h2 := SimplexCategory.δ_comp_δ'' h1
    dsimp only [φ]
    rw [← Category.assoc,← Category.assoc,h2,← neg_smul]
    congr 1
    simp only [Fin.val_succ,Fin.val_castLT,pow_succ]
    ring
section Cochains
abbrev T: Type u := coeff.{u} ⟶ coeff.{u}
variable {X: SSet.{u}} (P: X.Subcomplex)
def Rel {V: SSet.{u}} (q: V ⟶ X) (n: ℕ) : AddSubgroup (V _⦋n⦌ → T.{u}) where
  carrier := {φ | ∀ v,q.app _ v ∈ P.obj _ → φ v = 0}
  zero_mem' := by
    intro _ _
    rfl
  add_mem' := fun {a b} ha hb v hv => by
    change a v + b v = 0
    rw [ha v hv,hb v hv,add_zero]
  neg_mem' := fun {a} ha v hv => by
    change - a v = 0
    rw [ha v hv,neg_zero]
noncomputable def dl {V: SSet.{u}} (n: ℕ) (φ: V _⦋n⦌ → T.{u}) : V _⦋n + 1⦌ → T.{u} :=
  fun v => ∑ i: Fin (n + 2),(-1: ℤ) ^ (i: ℕ) • φ (V.δ i v)
theorem dl_dl {V: SSet.{u}} (n: ℕ) (φ: V _⦋n⦌ → T.{u}) : dl (n + 1) (dl n φ) = 0 := by
  funext v
  have h := cob_cob (fun τ: ⦋n⦌ ⟶ ⦋n + 2⦌ => φ (V.map τ.op v)) (𝟙 _)
  refine Eq.trans ?_ h
  simp only [dl,cob,SimplicialObject.δ,op_comp,Functor.map_comp,Category.comp_id]
  rfl
theorem dl_mem {V: SSet.{u}} (q: V ⟶ X) (n: ℕ) {φ: V _⦋n⦌ → T.{u}} (h: φ ∈ Rel P q n) :
    dl n φ ∈ Rel P q (n + 1) := by
  intro v hv
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [h,smul_zero]
  have h1: q.app _ (V.δ i v) = X.δ i (q.app _ v) := by
    exact ConcreteCategory.congr_hom (q.naturality (SimplexCategory.δ i).op) v
  rw [h1]
  exact P.map _ hv
theorem dl_comp {V V': SSet.{u}} (a: V ⟶ V') (n: ℕ) (φ: V' _⦋n⦌ → T.{u}) :
    dl n (fun v => φ (a.app _ v)) = fun v => dl n φ (a.app _ v) := by
  funext v
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun z => (-1: ℤ) ^ (i: ℕ) • φ z)
    (ConcreteCategory.congr_hom (a.naturality (SimplexCategory.δ i).op) v)
theorem rel_comp {V V': SSet.{u}} (a: V ⟶ V') (q': V' ⟶ X) (n: ℕ) {φ: V' _⦋n⦌ → T.{u}}
    (h: φ ∈ Rel P q' n) : (fun v => φ (a.app _ v)) ∈ Rel P (a ≫ q') n :=
  fun v hv => h _ hv
def Bd {V: SSet.{u}} (q: V ⟶ X) (n: ℕ) (φ: V _⦋n⦌ → T.{u}) : Prop :=
  match n,φ with
  | 0,φ => φ = 0
  | n + 1,φ => ∃ ψ ∈ Rel P q n,dl n ψ = φ
def Acy {V: SSet.{u}} (q: V ⟶ X) (n: ℕ) : Prop :=
  ∀ φ ∈ Rel P q n,dl n φ = 0 → Bd P q n φ
variable {P}
theorem Bd.comp {V V': SSet.{u}} (a: V ⟶ V') {q': V' ⟶ X} {n: ℕ} {φ: V' _⦋n⦌ → T.{u}}
    (h: Bd P q' n φ) : Bd P (a ≫ q') n (fun v => φ (a.app _ v)) := by
  cases n with
  | zero =>
    change φ = 0 at h
    subst h
    rfl
  | succ n =>
    obtain ⟨ψ,h1,rfl⟩ := h
    exact ⟨_,rel_comp P a q' n h1,dl_comp a n ψ⟩
theorem Bd.sub {V: SSet.{u}} {q: V ⟶ X} {n: ℕ} {φ φ': V _⦋n⦌ → T.{u}}
    (h: Bd P q n φ) (h': Bd P q n φ') : Bd P q n (φ - φ') := by
  cases n with
  | zero =>
    change φ = 0 at h
    change φ' = 0 at h'
    subst h h'
    exact sub_zero _
  | succ n =>
    obtain ⟨ψ,h1,rfl⟩ := h
    obtain ⟨ψ',h1',rfl⟩ := h'
    refine ⟨_,sub_mem h1 h1',?_⟩
    funext v
    simp [dl,smul_sub,Finset.sum_sub_distrib]
theorem Acy.retract {V V': SSet.{u}} (a: V ⟶ V') (b: V' ⟶ V) (hab: a ≫ b = 𝟙 V)
    {q: V ⟶ X} {n: ℕ} (h: Acy P (b ≫ q) n) : Acy P q n := by
  intro φ h1 h2
  have h3 := (h _ (rel_comp P b q n h1) (by rw [dl_comp,h2]; rfl)).comp a
  rw [← Category.assoc,hab,Category.id_comp] at h3
  have h4: (fun v => φ (b.app _ (a.app _ v))) = φ := by
    funext v
    exact congrArg φ (ConcreteCategory.congr_hom (NatTrans.congr_app hab (op ⦋n⦌)) v)
  rwa [h4] at h3
theorem homotopy_apply {V V': SSet.{u}} {f g: V ⟶ V'} (H: SSet.Homotopy f g) {n: ℕ}
    (k: Fin (n + 1)) (v: V _⦋n⦌) : ∃ (θ: ⦋n + 1⦌ ⟶ ⦋n⦌) (t: (Δ[1] : SSet.{u}) _⦋n + 1⦌),
      H.toSimplicialObjectHomotopy.h k v = H.h.app _ (V.map θ.op v,t) := by
  refine ⟨SSet.stdSimplex.objEquiv.{u} (SSet.prodStdSimplex.nonDegenerateEquiv₁.{u} k).1.1,
    (SSet.prodStdSimplex.nonDegenerateEquiv₁.{u} k).1.2,?_⟩
  rfl
theorem prism_apply {V V': SSet.{u}} {f g: V ⟶ V'} (K: SimplicialObject.Homotopy f g) {n: ℕ}
    (v: V _⦋n⦌) : V.ιChainComplex v ≫ (K.sSetChainComplexMap coeff.{u}).hom n (n + 1) =
      -∑ k: Fin (n + 1),(-1: ℤ) ^ (k: ℕ) • V'.ιChainComplex (K.h k v) := by
  let G: ∀ k: Fin (n + 1),(V.chainComplex coeff.{u}).X n ⟶ (V'.chainComplex coeff.{u}).X (n + 1) :=
    fun k => (Limits.sigmaConst.obj coeff.{u}).map (K.h k)
  have hG: ∀ (k: Fin (n + 1)) (v: V _⦋n⦌),V.ιChainComplex v ≫ G k =
      V'.ιChainComplex (K.h k v) := by
    intro k v
    change Limits.Sigma.ι (fun _: V _⦋n⦌ => coeff.{u}) v ≫
      Limits.Sigma.map' (K.h k) (fun _ => 𝟙 coeff.{u}) =
      Limits.Sigma.ι (fun _: V' _⦋n + 1⦌ => coeff.{u}) (K.h k v)
    rw [Limits.Sigma.ι_comp_map',Category.id_comp]
  have h5: (K.sSetChainComplexMap coeff.{u}).hom n (n + 1) =
      -∑ k: Fin (n + 1),((-1: ℤ) ^ (k: ℕ)) • G k :=
    SimplicialObject.Homotopy.ToChainHomotopy.hom_eq _ n
  rw [h5,Preadditive.comp_neg,Preadditive.comp_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
  rw [Preadditive.comp_zsmul,hG]
theorem Bd.homotopy {V V': SSet.{u}} {f g: V ⟶ V'} (H: SSet.Homotopy f g) (q: V ⟶ X)
    (q': V' ⟶ X) (hH: ∀ n (v: V.obj n) t,q'.app n (H.h.app n (v,t)) = q.app n v)
    {n: ℕ} {φ: V' _⦋n⦌ → T.{u}} (h1: φ ∈ Rel P q' n) (h2: dl n φ = 0) :
    Bd P q n (fun v => φ (f.app _ v) - φ (g.app _ v)) := by
  let K := H.toSimplicialObjectHomotopy
  let Φ: (V'.chainComplex coeff.{u}).X n ⟶ coeff.{u} := Limits.Sigma.desc φ
  have hΦ: ∀ v,V'.ιChainComplex v ≫ Φ = φ v := fun v => Limits.Sigma.ι_desc _ _
  have hd: (V'.chainComplex coeff.{u}).d (n + 1) n ≫ Φ = 0 := by
    apply SSet.chainComplex_hom_ext
    intro v
    rw [SSet.ιChainComplex_d_assoc,Limits.comp_zero,Preadditive.sum_comp]
    refine Eq.trans ?_ (congrFun h2 v)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.zsmul_comp,hΦ]
  let E := K.sSetChainComplexMap coeff.{u}
  have hc := fun v: V _⦋n⦌ => congrArg (fun z => V.ιChainComplex v ≫ z ≫ Φ) (E.comm n)
  cases n with
  | zero =>
    change _ = _
    funext v
    have h3 := hc v
    rw [dNext_eq_zero _ _ (by simp),prevD_eq (j' := 1) (w := by simp)] at h3
    simp only [Preadditive.add_comp,Preadditive.comp_add,Category.assoc,hd,zero_add,
      Limits.comp_zero,Limits.zero_comp,SSet.ι_chainComplexMap_f_assoc,hΦ] at h3
    rw [h3,sub_self]
    rfl
  | succ n =>
    have hk: ∀ (v: V _⦋n⦌) (k: Fin (n + 1)),∃ θ: ⦋n + 1⦌ ⟶ ⦋n⦌,
        q'.app _ (K.h k v) = X.map θ.op (q.app _ v) := by
      intro v k
      obtain ⟨θ,t,h⟩ := homotopy_apply H k v
      refine ⟨θ,?_⟩
      rw [h,hH]
      exact ConcreteCategory.congr_hom (q.naturality _) v
    refine ⟨fun v => ∑ k: Fin (n + 1),- ((-1: ℤ) ^ (k: ℕ) • φ (K.h k v)),?_,?_⟩
    · intro v hv
      refine Finset.sum_eq_zero fun k _ => ?_
      obtain ⟨θ,hθ⟩ := hk v k
      rw [h1 _ (by rw [hθ]; exact P.map _ hv),smul_zero,neg_zero]
    · have hE: ∀ v: V _⦋n⦌,V.ιChainComplex v ≫ E.hom n (n + 1) ≫ Φ =
          ∑ k: Fin (n + 1),- ((-1: ℤ) ^ (k: ℕ) • φ (K.h k v)) := by
        intro v
        rw [← Category.assoc,prism_apply,Preadditive.neg_comp,Preadditive.sum_comp,Finset.sum_neg_distrib]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
        rw [Preadditive.zsmul_comp,hΦ]
      funext v
      have h3 := hc v
      rw [dNext_eq (i' := n) (w := by simp),prevD_eq (j' := n + 2) (w := by simp)] at h3
      simp only [Preadditive.add_comp,Preadditive.comp_add,Category.assoc,hd,
        Limits.comp_zero,Limits.zero_comp,SSet.ι_chainComplexMap_f_assoc,hΦ] at h3
      rw [h3,SSet.ιChainComplex_d_assoc,Preadditive.sum_comp]
      simp only [Preadditive.zsmul_comp,hE,add_zero,add_sub_cancel_right]
      rfl
end Cochains
section Cech
variable {X L W: SSet.{u}} (π: W ⟶ L)
def cech (p: ℕ) : SSet.{u} where
  obj n := {x: L.obj n × (Fin p → W.obj n) // ∀ i,π.app n (x.2 i) = x.1}
  map θ := TypeCat.ofHom fun x => ⟨(L.map θ x.1.1,fun i => W.map θ (x.1.2 i)),fun i =>
    (ConcreteCategory.congr_hom (π.naturality θ) (x.1.2 i)).trans (congrArg (L.map θ) (x.2 i))⟩
  map_id n := by
    ext x <;> simp
  map_comp θ θ' := by
    ext x <;> simp
def cechL (p: ℕ) : cech π p ⟶ L where
  app n := TypeCat.ofHom fun x => x.1.1
  naturality n p θ := by
    ext x
    rfl
def cechPr: cech π 1 ⟶ W where
  app n := TypeCat.ofHom fun x => x.1.2 0
  naturality n p θ := by
    ext x
    rfl
theorem cechPr_comp: cechPr π ≫ π = cechL π 1 := by
  ext n x
  exact x.2 0
def cechDiag: W ⟶ cech π 1 where
  app n := TypeCat.ofHom fun w => ⟨(π.app n w,fun _ => w),fun _ => rfl⟩
  naturality n p θ := by
    ext w
    have h: π.app p (W.map θ w) = L.map θ (π.app n w) :=
      ConcreteCategory.congr_hom (π.naturality θ) w
    exact Subtype.ext (Prod.ext h rfl)
def cechZero: L ⟶ cech π 0 where
  app n := TypeCat.ofHom fun l => ⟨(l,fun i => i.elim0),fun i => i.elim0⟩
  naturality n p θ := by
    ext l
    exact Subtype.ext (Prod.ext rfl (funext fun i => i.elim0))
theorem cechL_zero: cechL π 0 ≫ cechZero π = 𝟙 _ := by
  ext n x
  exact Subtype.ext (Prod.ext rfl (funext fun i => i.elim0))
def fc {p: ℕ} {n: SimplexCategoryᵒᵖ} (i: Fin (p + 1)) (x: (cech π (p + 1)).obj n) :
    (cech π p).obj n :=
  ⟨(x.1.1,fun j => x.1.2 (i.succAbove j)),fun j => x.2 _⟩
noncomputable def ev (p n: ℕ) (φ: (cech π p) _⦋n⦌ → T.{u}) : (cech π (p + 1)) _⦋n⦌ → T.{u} :=
  fun x => ∑ i: Fin (p + 1),(-1: ℤ) ^ (i: ℕ) • φ (fc π i x)
theorem ev_ev (p n: ℕ) (φ: (cech π p) _⦋n⦌ → T.{u}) : ev π (p + 1) n (ev π p n φ) = 0 := by
  funext x
  cases p with
  | zero =>
    have h: ∀ y y': (cech π 0) _⦋n⦌,y.1.1 = y'.1.1 → y = y' := fun y y' h =>
      Subtype.ext (Prod.ext h (funext fun i => i.elim0))
    change ∑ i: Fin 2,(-1: ℤ) ^ (i: ℕ) • ∑ j: Fin 1,(-1: ℤ) ^ (j: ℕ) •
      φ (fc π j (fc π i x)) = 0
    rw [Fin.sum_univ_two,Fin.sum_univ_one,Fin.sum_univ_one,
      h (fc π 0 (fc π 0 x)) (fc π 0 (fc π 1 x)) rfl]
    simp
  | succ m =>
    refine Eq.trans ?_ (cob_cob (fun τ: ⦋m⦌ ⟶ ⦋m + 2⦌ => φ ⟨(x.1.1,fun j => x.1.2 (τ.toOrderHom j)),
      fun j => x.2 _⟩) (𝟙 _))
    rfl
theorem dl_ev (p n: ℕ) (φ: (cech π p) _⦋n⦌ → T.{u}) :
    dl n (ev π p n φ) = ev π p (n + 1) (dl n φ) := by
  funext x
  simp only [dl,ev,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm]
  rfl
theorem ev_mem {P: X.Subcomplex} (q: L ⟶ X) (p n: ℕ) {φ: (cech π p) _⦋n⦌ → T.{u}}
    (h: φ ∈ Rel P (cechL π p ≫ q) n) : ev π p n φ ∈ Rel P (cechL π (p + 1) ≫ q) n := by
  intro x hx
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [h _ hx,smul_zero]
variable {π} in
noncomputable def cn (hπ: ∀ n,Function.Surjective (π.app n)) {p: ℕ} {n: SimplexCategoryᵒᵖ}
    (x: (cech π p).obj n) : (cech π (p + 1)).obj n :=
  ⟨(x.1.1,Fin.cons (hπ n x.1.1).choose x.1.2),by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (hπ n x.1.1).choose_spec
    · exact x.2 i⟩
theorem ev_exact0 (hπ: ∀ n,Function.Surjective (π.app n)) (n: ℕ)
    (φ: (cech π 0) _⦋n⦌ → T.{u}) (h: ev π 0 n φ = 0) : φ = 0 := by
  funext x
  have h1 := congrFun h (cn hπ x)
  change ∑ i: Fin 1,(-1: ℤ) ^ (i: ℕ) • φ (fc π i (cn hπ x)) = 0 at h1
  have h2: fc π 0 (cn hπ x) = x := Subtype.ext (Prod.ext rfl (funext fun i => i.elim0))
  rw [Fin.sum_univ_one,h2] at h1
  simpa using h1
theorem ev_exact {P: X.Subcomplex} (q: L ⟶ X) (hπ: ∀ n,Function.Surjective (π.app n))
    (p n: ℕ) (φ: (cech π (p + 1)) _⦋n⦌ → T.{u}) (h0: φ ∈ Rel P (cechL π (p + 1) ≫ q) n)
    (h: ev π (p + 1) n φ = 0) : ∃ ψ ∈ Rel P (cechL π p ≫ q) n,ev π p n ψ = φ := by
  refine ⟨fun x => φ (cn hπ x),fun x hx => h0 _ hx,?_⟩
  funext x
  have h1 := congrFun h (cn hπ x)
  simp only [ev] at h1
  rw [Fin.sum_univ_succ] at h1
  have h2: fc π 0 (cn hπ x) = x := Subtype.ext (Prod.ext rfl (funext fun i => rfl))
  have h3: ∀ i: Fin (p + 1),fc π i.succ (cn hπ x) = cn hπ (fc π i x) := by
    intro i
    refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [fc,cn]
    · simp [fc,cn]
  simp only [h2,h3,Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg,mul_one,
    neg_smul,Finset.sum_neg_distrib] at h1
  exact (sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h1)).symm
noncomputable def dd (P: X.Subcomplex) (q: L ⟶ X) (p n: ℕ) :
    Rel P (cechL π p ≫ q) n →+ Rel P (cechL π p ≫ q) (n + 1) :=
  AddMonoidHom.mk' (fun φ => ⟨dl n φ.1,dl_mem P _ n φ.2⟩) fun a b => Subtype.ext (funext fun v => by
    simp [dl,Finset.sum_add_distrib])
noncomputable def ee (P: X.Subcomplex) (q: L ⟶ X) (p n: ℕ) :
    Rel P (cechL π p ≫ q) n →+ Rel P (cechL π (p + 1) ≫ q) n :=
  AddMonoidHom.mk' (fun φ => ⟨ev π p n φ.1,ev_mem π q p n φ.2⟩) fun a b =>
    Subtype.ext (funext fun v => by
      simp [ev,Finset.sum_add_distrib])
theorem dBd_iff (P: X.Subcomplex) (q: L ⟶ X) (p n: ℕ) (φ: Rel P (cechL π p ≫ q) n) :
    DBd (dd π P q) p n φ ↔ Bd P (cechL π p ≫ q) n φ.1 := by
  cases n with
  | zero => exact Subtype.ext_iff
  | succ n =>
    constructor
    · rintro ⟨ψ,rfl⟩
      exact ⟨ψ.1,ψ.2,rfl⟩
    · rintro ⟨ψ,h1,h2⟩
      exact ⟨⟨ψ,h1⟩,Subtype.ext h2⟩
theorem dAcy_of (P: X.Subcomplex) (q: L ⟶ X) (p n: ℕ) (h: Acy P (cechL π p ≫ q) n) :
    DAcy (dd π P q) p n := fun φ h1 =>
  (dBd_iff π P q p n φ).2 (h φ.1 φ.2 (congrArg Subtype.val h1))
theorem cech_zero (P: X.Subcomplex) (q: L ⟶ X) (hπ: ∀ n,Function.Surjective (π.app n)) (j: ℕ)
    (H: ∀ p b,2 ≤ p → p + b ≤ 1 + j → Acy P (cechL π p ≫ q) b)
    (φ: L _⦋j⦌ → T.{u}) (h1: φ ∈ Rel P q j) (h2: Bd P (π ≫ q) j (fun w => φ (π.app _ w))) :
    Bd P q j φ := by
  have h3 := dc_zero (dd π P q) (ee π P q) (fun p n x => Subtype.ext (dl_dl n x.1))
    (fun p n x => Subtype.ext (dl_ev π p n x.1)) (fun p n x => Subtype.ext (ev_ev π p n x.1))
    (fun n x h => Subtype.ext (ev_exact0 π hπ n x.1 (congrArg Subtype.val h)))
    (fun p n x h => by
      obtain ⟨ψ,h4,h5⟩ := ev_exact π q hπ p n x.1 x.2 (congrArg Subtype.val h)
      exact ⟨⟨ψ,h4⟩,Subtype.ext h5⟩) j
    (fun p b hp hb => dAcy_of π P q p b (H p b hp hb))
    ⟨_,rel_comp P (cechL π 0) q j h1⟩ (by
      rw [dBd_iff]
      have h4 := h2.comp (cechPr π)
      rw [← Category.assoc,cechPr_comp] at h4
      convert h4 using 1
      funext x
      change ∑ i: Fin 1,(-1: ℤ) ^ (i: ℕ) • φ ((fc π i x).1.1) = _
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero,pow_zero,one_smul]
      exact congrArg φ (x.2 0).symm)
  rw [dBd_iff] at h3
  exact h3.comp (cechZero π)
theorem cech_one (P: X.Subcomplex) (q: L ⟶ X) (hπ: ∀ n,Function.Surjective (π.app n)) (j: ℕ)
    (H: ∀ p b,3 ≤ p → p + b ≤ 2 + j → Acy P (cechL π p ≫ q) b) (h0: Acy P q j)
    (φ: W _⦋j⦌ → T.{u}) (h1: φ ∈ Rel P (π ≫ q) j) (hc: dl j φ = 0)
    (h2: Bd P (cechL π 2 ≫ q) j (fun x => φ (x.1.2 1) - φ (x.1.2 0))) :
    Bd P (π ≫ q) j φ := by
  have hm: (fun x => φ ((cechPr π).app _ x)) ∈ Rel P (cechL π 1 ≫ q) j := by
    rw [← cechPr_comp,Category.assoc]
    exact rel_comp P (cechPr π) (π ≫ q) j h1
  have h3 := dc_one (dd π P q) (ee π P q) (fun p n x => Subtype.ext (dl_dl n x.1))
    (fun p n x => Subtype.ext (dl_ev π p n x.1)) (fun p n x => Subtype.ext (ev_ev π p n x.1))
    (fun n x h => Subtype.ext (ev_exact0 π hπ n x.1 (congrArg Subtype.val h)))
    (fun p n x h => by
      obtain ⟨ψ,h4,h5⟩ := ev_exact π q hπ p n x.1 x.2 (congrArg Subtype.val h)
      exact ⟨⟨ψ,h4⟩,Subtype.ext h5⟩) j
    (fun p b hp hb => dAcy_of π P q p b (H p b hp hb))
    (dAcy_of π P q 0 j (Acy.retract (cechL π 0) (cechZero π) (cechL_zero π) h0))
    ⟨_,hm⟩ (Subtype.ext (by
      change dl j _ = 0
      rw [dl_comp,hc]
      rfl)) (by
      rw [dBd_iff]
      convert h2 using 1
      funext x
      change ∑ i: Fin 2,(-1: ℤ) ^ (i: ℕ) • φ ((fc π i x).1.2 0) = _
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_smul,sub_eq_add_neg]
      rfl)
  rw [dBd_iff] at h3
  exact h3.comp (cechDiag π)
end Cech
section Products
variable {X: SSet.{u}}
def prodS (V K: SSet.{u}) : SSet.{u} where
  obj n := V.obj n × K.obj n
  map θ := TypeCat.ofHom fun x => (V.map θ x.1,K.map θ x.2)
  map_id n := by
    ext x <;> simp
  map_comp θ θ' := by
    ext x <;> simp
def fstS (V K: SSet.{u}) : prodS V K ⟶ V where
  app n := TypeCat.ofHom fun x => x.1
  naturality n p θ := by
    ext x
    rfl
def simp' (K: SSet.{u}) : SSet.{u} where
  obj n := Σ N: ℕ,K _⦋N⦌ × (n.unop ⟶ ⦋N⦌)
  map θ := TypeCat.ofHom fun x => ⟨x.1,x.2.1,θ.unop ≫ x.2.2⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg (fun z => (⟨x.1,x.2.1,z⟩ : Σ N: ℕ,K _⦋N⦌ × (n.unop ⟶ ⦋N⦌)))
      (Category.id_comp x.2.2)
  map_comp {n m p} θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg (fun z => (⟨x.1,x.2.1,z⟩ : Σ N: ℕ,K _⦋N⦌ × (p.unop ⟶ ⦋N⦌)))
      (Category.assoc θ'.unop θ.unop x.2.2)
def simpMap (K: SSet.{u}) : simp' K ⟶ K where
  app n := TypeCat.ofHom fun x => K.map x.2.2.op x.2.1
  naturality n p θ := by
    ext x
    change K.map (θ.unop ≫ x.2.2).op x.2.1 = K.map θ (K.map x.2.2.op x.2.1)
    rw [op_comp,Functor.map_comp]
    rfl
theorem simpMap_surj (K: SSet.{u}) (n: SimplexCategoryᵒᵖ) :
    Function.Surjective ((simpMap K).app n) := by
  intro x
  induction n using Opposite.rec with
  | op n =>
    induction n using SimplexCategory.rec with
    | _ n =>
      refine ⟨⟨n,x,𝟙 _⟩,?_⟩
      change K.map (𝟙 _) x = x
      simp
def pt {K: SSet.{u}} (k: K _⦋0⦌) (n: SimplexCategoryᵒᵖ) : K.obj n :=
  K.map (SimplexCategory.const n.unop ⦋0⦌ 0).op k
theorem pt_map {K: SSet.{u}} (k: K _⦋0⦌) {n p: SimplexCategoryᵒᵖ} (θ: n ⟶ p) :
    K.map θ (pt k n) = pt k p := by
  change (K.map (SimplexCategory.const n.unop ⦋0⦌ 0).op ≫ K.map θ) k = _
  rw [← Functor.map_comp]
  rfl
def atPt (V: SSet.{u}) {K: SSet.{u}} (k: K _⦋0⦌) : V ⟶ prodS V K where
  app n := TypeCat.ofHom fun v => (v,pt k n)
  naturality n p θ := by
    ext v
    exact Prod.ext rfl (pt_map k θ).symm
def prodMap (V: SSet.{u}) {K K': SSet.{u}} (ρ: K ⟶ K') : prodS V K ⟶ prodS V K' where
  app n := TypeCat.ofHom fun x => (x.1,ρ.app n x.2)
  naturality n p θ := by
    ext x
    have h: ρ.app p (K.map θ x.2) = K'.map θ (ρ.app n x.2) :=
      ConcreteCategory.congr_hom (ρ.naturality θ) x.2
    exact Prod.ext rfl h
def cechProd (V: SSet.{u}) {K K': SSet.{u}} (ρ: K ⟶ K') (p: ℕ) :
    cech (prodMap V ρ) p ⟶ prodS V (cech ρ p) where
  app n := TypeCat.ofHom fun x => (x.1.1.1,⟨(x.1.1.2,fun i => (x.1.2 i).2),
    fun i => congrArg Prod.snd (x.2 i)⟩)
  naturality n p θ := by
    ext x
    rfl
def prodCech (V: SSet.{u}) {K K': SSet.{u}} (ρ: K ⟶ K') (p: ℕ) :
    prodS V (cech ρ p) ⟶ cech (prodMap V ρ) p where
  app n := TypeCat.ofHom fun x => ⟨((x.1,x.2.1.1),fun i => (x.1,x.2.1.2 i)),
    fun i => Prod.ext rfl (x.2.2 i)⟩
  naturality n p θ := by
    ext x
    rfl
theorem cechProd_prodCech (V: SSet.{u}) {K K': SSet.{u}} (ρ: K ⟶ K') (p: ℕ) :
    cechProd V ρ p ≫ prodCech V ρ p = 𝟙 _ := by
  ext n x
  refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
  exact Prod.ext (congrArg Prod.fst (x.2 i)).symm rfl
def sm {n: SimplexCategory} {N: ℕ} (t: n ⟶ ⦋1⦌) (τ: n ⟶ ⦋N⦌) : n ⟶ ⦋N⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if t.toOrderHom i = 1 then τ.toOrderHom i else 0,by
    intro i j hij
    dsimp only
    split_ifs with h1 h2
    · exact τ.toOrderHom.monotone hij
    · exact absurd (le_antisymm (Fin.le_last _) (h1.symm.le.trans (t.toOrderHom.monotone hij))) h2
    · exact Fin.zero_le _
    · exact le_rfl⟩
theorem sm_one {n: SimplexCategory} {N: ℕ} (t: n ⟶ ⦋1⦌) (τ: n ⟶ ⦋N⦌)
    (h: ∀ i,t.toOrderHom i = 1) : sm t τ = τ := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact if_pos (h i)
def toVertex (V K: SSet.{u}) : prodS V (simp' K) ⟶ prodS V (simp' K) where
  app n := TypeCat.ofHom fun x => (x.1,⟨x.2.1,x.2.2.1,SimplexCategory.const n.unop _ 0⟩)
  naturality n p θ := by
    ext x
    rfl
noncomputable def vertexHomotopy (V K: SSet.{u}) :
    SSet.Homotopy (toVertex V K) (𝟙 (prodS V (simp' K))) where
  h :=
    { app := fun n => TypeCat.ofHom fun x =>
        (x.1.1,⟨x.1.2.1,x.1.2.2.1,sm (SSet.stdSimplex.objEquiv x.2) x.1.2.2.2⟩)
      naturality := fun n p θ => by
        ext x
        rfl }
  h₀ := by
    ext n q
    rfl
  h₁ := by
    ext n q
    refine Prod.ext rfl (congrArg (fun z =>
      (⟨q.2.1,q.2.2.1,z⟩ : Σ N: ℕ,K _⦋N⦌ × (n.unop ⟶ ⦋N⦌))) ?_)
    exact sm_one _ _ fun i => rfl
  rel := by
    ext n q
    exact q.1.2.elim
theorem prod_detect (P: X.Subcomplex) (j: ℕ) : ∀ (V K: SSet.{u}) (q: V ⟶ X),
    (∀ i < j,Acy P q i) → ∀ φ ∈ Rel P (fstS V K ≫ q) j,dl j φ = 0 →
      (∀ k: K _⦋0⦌,Bd P q j (fun v => φ ((atPt V k).app _ v))) → Bd P (fstS V K ≫ q) j φ := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro V K q hq φ h1 h2 h3
    refine cech_zero (prodMap V (simpMap K)) P (fstS V K ≫ q) ?_ j ?_ φ h1 ?_
    · rintro n ⟨v,k⟩
      obtain ⟨w,hw⟩ := simpMap_surj K n k
      exact ⟨(v,w),Prod.ext rfl hw⟩
    · intro p b hp hb
      refine Acy.retract _ _ (cechProd_prodCech V (simpMap K) p) ?_
      have hb': b < j := by omega
      intro ψ h4 h5
      refine ih b hb' V (cech (simpMap K) p) q (fun i hi => hq i (hi.trans hb')) ψ h4 h5 fun k => ?_
      exact hq b hb' _ (rel_comp P (atPt V k) (fstS V _ ≫ q) b h4) (by rw [dl_comp,h5]; rfl)
    · have h4: (fun w => φ ((prodMap V (simpMap K)).app _ w)) ∈
          Rel P (prodMap V (simpMap K) ≫ fstS V K ≫ q) j := rel_comp P _ _ j h1
      have h5 := Bd.homotopy (vertexHomotopy V K) (prodMap V (simpMap K) ≫ fstS V K ≫ q)
        (prodMap V (simpMap K) ≫ fstS V K ≫ q) (fun n v t => rfl) h4 (by rw [dl_comp,h2]; rfl)
      have h6: Bd P (prodMap V (simpMap K) ≫ fstS V K ≫ q) j
          (fun w => φ ((prodMap V (simpMap K)).app _ ((toVertex V K).app _ w))) := by
        have h7: ∀ {m: ℕ} (w: (prodS V (simp' K)) _⦋m⦌),
            (prodMap V (simpMap K)).app _ ((toVertex V K).app _ w) =
              (atPt V (K.map (SimplexCategory.const ⦋0⦌ ⦋w.2.1⦌ 0).op w.2.2.1)).app _ w.1 := by
          intro m w
          refine Prod.ext rfl ?_
          change K.map (SimplexCategory.const ⦋m⦌ ⦋w.2.1⦌ 0).op w.2.2.1 =
            (K.map (SimplexCategory.const ⦋0⦌ ⦋w.2.1⦌ 0).op ≫
              K.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op) w.2.2.1
          rw [← Functor.map_comp]
          rfl
        cases j with
        | zero =>
          funext w
          rw [h7]
          exact congrFun (h3 _) w.1
        | succ j =>
          choose ψ hψ hψ' using h3
          refine ⟨fun w => ψ (K.map (SimplexCategory.const ⦋0⦌ ⦋w.2.1⦌ 0).op w.2.2.1) w.1,
            fun w hw => hψ _ _ hw,?_⟩
          funext w
          rw [h7]
          exact congrFun (hψ' (K.map (SimplexCategory.const ⦋0⦌ ⦋w.2.1⦌ 0).op w.2.2.1)) w.1
      have h8 := h6.sub h5
      convert h8 using 1
      funext w
      exact (sub_sub_cancel _ _).symm
end Products
section Translation
instance injective_coeff: Injective coeff.{u} where
  factors g f _ := by
    obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective f.hom
      (LinearMap.ker_eq_bot.2 ((ModuleCat.mono_iff_injective f).1 inferInstance))
    refine ⟨ModuleCat.ofHom (g.hom ∘ₗ r),?_⟩
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact congrArg g.hom (LinearMap.congr_fun hr x)
variable {S S': SSet.{u}} (g: S ⟶ S')
theorem mono_chainComplexMap (hg: ∀ n,Function.Injective (g.app n)) :
    Mono (SSet.chainComplexMap g coeff.{u}) := by
  refine HomologicalComplex.mono_of_mono_f _ fun n => ?_
  classical
  let r: (S'.chainComplex coeff.{u}).X n ⟶ (S.chainComplex coeff.{u}).X n :=
    Limits.Sigma.desc fun s' => if h: ∃ s,g.app _ s = s' then S.ιChainComplex h.choose else 0
  have hr: ∀ s',S'.ιChainComplex s' ≫ r =
      if h: ∃ s,g.app _ s = s' then S.ιChainComplex h.choose else 0 :=
    fun s' => Limits.Sigma.ι_desc _ _
  have h1: (SSet.chainComplexMap g coeff.{u}).f n ≫ r = 𝟙 _ := by
    apply SSet.chainComplex_hom_ext
    intro s
    have h: ∃ t,g.app _ t = g.app _ s := ⟨s,rfl⟩
    rw [SSet.ι_chainComplexMap_f_assoc,hr,dif_pos h,Category.comp_id,hg _ h.choose_spec]
  exact mono_of_mono_fac h1
theorem rel_shortExact (hg: ∀ n,Function.Injective (g.app n)) :
    (ShortComplex.mk (SSet.chainComplexMap g coeff.{u})
      (Limits.cokernel.π (SSet.chainComplexMap g coeff.{u}))
      (Limits.cokernel.condition _)).ShortExact := by
  have := mono_chainComplexMap g hg
  exact
    { exact := ShortComplex.exact_cokernel _
      mono_f := this
      epi_g := inferInstanceAs (Epi (Limits.cokernel.π (SSet.chainComplexMap g coeff.{u}))) }
theorem exists_desc (hg: ∀ n,Function.Injective (g.app n)) (n: ℕ) (φ: S' _⦋n⦌ → T.{u})
    (h: ∀ s,φ (g.app _ s) = 0) :
    ∃ Φ: (Limits.cokernel (SSet.chainComplexMap g coeff.{u})).X n ⟶ coeff.{u},
      ∀ s',S'.ιChainComplex s' ≫
        (Limits.cokernel.π (SSet.chainComplexMap g coeff.{u})).f n ≫ Φ = φ s' := by
  have h1 := rel_shortExact g hg
  have := h1.mono_f
  have := h1.epi_g
  have h2 := h1.map (HomologicalComplex.eval _ _ n)
  have h3 := h2.epi_g
  let Φ: (S'.chainComplex coeff.{u}).X n ⟶ coeff.{u} := Limits.Sigma.desc φ
  have hΦ: ∀ v,S'.ιChainComplex v ≫ Φ = φ v := fun v => Limits.Sigma.ι_desc _ _
  have h4: (SSet.chainComplexMap g coeff.{u}).f n ≫ Φ = 0 := by
    apply SSet.chainComplex_hom_ext
    intro s
    rw [SSet.ι_chainComplexMap_f_assoc,hΦ,h,Limits.comp_zero]
  refine ⟨h2.exact.desc Φ h4,fun s' => ?_⟩
  rw [← hΦ]
  exact congrArg (fun z => S'.ιChainComplex s' ≫ z) (h2.exact.g_desc Φ h4)
theorem hom_ext_rel (hg: ∀ n,Function.Injective (g.app n)) (n: ℕ)
    {Φ Ψ: (Limits.cokernel (SSet.chainComplexMap g coeff.{u})).X n ⟶ coeff.{u}}
    (h: ∀ s',S'.ιChainComplex s' ≫ (Limits.cokernel.π (SSet.chainComplexMap g coeff.{u})).f n ≫ Φ =
      S'.ιChainComplex s' ≫ (Limits.cokernel.π (SSet.chainComplexMap g coeff.{u})).f n ≫ Ψ) :
    Φ = Ψ := by
  have h1 := rel_shortExact g hg
  have := h1.mono_f
  have := h1.epi_g
  have h3: Epi ((Limits.cokernel.π (SSet.chainComplexMap g coeff.{u})).f n) :=
    (h1.map (HomologicalComplex.eval _ _ n)).epi_g
  rw [← cancel_epi ((Limits.cokernel.π (SSet.chainComplexMap g coeff.{u})).f n)]
  exact SSet.chainComplex_hom_ext h
theorem ι_d_rel (n: ℕ) (Φ: (Limits.cokernel (SSet.chainComplexMap g coeff.{u})).X n ⟶ coeff.{u})
    (s': S' _⦋n + 1⦌) :
    S'.ιChainComplex s' ≫ (Limits.cokernel.π (SSet.chainComplexMap g coeff.{u})).f (n + 1) ≫
      (Limits.cokernel (SSet.chainComplexMap g coeff.{u})).d (n + 1) n ≫ Φ =
    dl n (fun s => S'.ιChainComplex s ≫
      (Limits.cokernel.π (SSet.chainComplexMap g coeff.{u})).f n ≫ Φ) s' := by
  rw [HomologicalComplex.Hom.comm_assoc,SSet.ιChainComplex_d_assoc,Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => Preadditive.zsmul_comp _ _ _
theorem ι_map_rel (n: ℕ) (Φ: (Limits.cokernel (SSet.chainComplexMap g coeff.{u})).X n ⟶ coeff.{u})
    (s: S _⦋n⦌) : S'.ιChainComplex (g.app _ s) ≫
      (Limits.cokernel.π (SSet.chainComplexMap g coeff.{u})).f n ≫ Φ = 0 := by
  have h: (SSet.chainComplexMap g coeff.{u}).f n ≫
      (Limits.cokernel.π (SSet.chainComplexMap g coeff.{u})).f n = 0 := by
    rw [← HomologicalComplex.comp_f,Limits.cokernel.condition]
    rfl
  rw [← SSet.ι_chainComplexMap_f_assoc,reassoc_of% h,Limits.zero_comp,Limits.comp_zero]
variable {X: SSet.{u}} (P: X.Subcomplex) (q: S' ⟶ X)
theorem acy_of_rationalEquivalence (hg: ∀ n,Function.Injective (g.app n))
    (hP: ∀ n (s: S.obj n),q.app n (g.app n s) ∈ P.obj n)
    (hP': ∀ n (s': S'.obj n),q.app n s' ∈ P.obj n → ∃ s,g.app n s = s')
    (H: RationalEquivalence g) (j: ℕ) : Acy P q j := by
  have h1 := rel_shortExact g hg
  have hq: QuasiIso (SSet.chainComplexMap g coeff.{u}) := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact H i
  have h2 := h1.acyclic_X₃ hq
  intro φ h3 h4
  obtain ⟨Φ,hΦ⟩ := exists_desc g hg j φ fun s => h3 _ (hP _ s)
  have hd: (Limits.cokernel (SSet.chainComplexMap g coeff.{u})).d (j + 1) j ≫ Φ = 0 := by
    apply hom_ext_rel g hg
    intro s'
    rw [ι_d_rel]
    simp only [hΦ,h4,Limits.comp_zero]
    rfl
  cases j with
  | zero =>
    have h5 := ((HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp)).1 (h2 0)).epi_f
      (HomologicalComplex.shape _ _ _ (by simp))
    have h6: Φ = 0 := by
      have: Epi ((Limits.cokernel (SSet.chainComplexMap g coeff.{u})).d 1 0) := h5
      rw [← cancel_epi ((Limits.cokernel (SSet.chainComplexMap g coeff.{u})).d 1 0),hd,
        Limits.comp_zero]
    funext s'
    rw [← hΦ,h6,Limits.comp_zero,Limits.comp_zero]
    rfl
  | succ j =>
    have h5 := (HomologicalComplex.exactAt_iff' _ (j + 2) (j + 1) j (by simp) (by simp)).1 (h2 (j + 1))
    let Ψ: (Limits.cokernel (SSet.chainComplexMap g coeff.{u})).X j ⟶ coeff.{u} :=
      h5.descToInjective Φ hd
    have h6: (Limits.cokernel (SSet.chainComplexMap g coeff.{u})).d (j + 1) j ≫ Ψ = Φ :=
      h5.comp_descToInjective Φ hd
    refine ⟨fun s => S'.ιChainComplex s ≫
      (Limits.cokernel.π (SSet.chainComplexMap g coeff.{u})).f j ≫ Ψ,?_,?_⟩
    · intro s hs
      obtain ⟨t,rfl⟩ := hP' _ s hs
      exact ι_map_rel g j Ψ t
    · funext s'
      rw [← ι_d_rel,← hΦ,h6]
theorem rationalEquivalence_of_acy (hg: ∀ n,Function.Injective (g.app n))
    (hP: ∀ n (s: S.obj n),q.app n (g.app n s) ∈ P.obj n)
    (hP': ∀ n (s': S'.obj n),q.app n s' ∈ P.obj n → ∃ s,g.app n s = s')
    (H: ∀ j,Acy P q j) : RationalEquivalence g := by
  have h1 := rel_shortExact g hg
  have h2: ∀ j,(Limits.cokernel (SSet.chainComplexMap g coeff.{u})).ExactAt j := by
    intro j
    rw [HomologicalComplex.exactAt_iff' _ (j + 1) j _ (by simp) rfl,ShortComplex.moduleCat_exact_iff]
    intro x hx
    by_contra hne
    let Q := Limits.cokernel (SSet.chainComplexMap g coeff.{u})
    have hx': x ∉ LinearMap.range (Q.d (j + 1) j).hom := fun ⟨y,hy⟩ => hne ⟨y,hy⟩
    obtain ⟨l,hl,hl'⟩ := Submodule.exists_le_ker_of_notMem hx'
    let Φ: Q.X j ⟶ coeff.{u} := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ l)
    have hd: Q.d (j + 1) j ≫ Φ = 0 := by
      refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
      exact congrArg ULift.up (hl' ⟨y,rfl⟩)
    have hΦ: Φ.hom x ≠ 0 := fun h => hl (congrArg ULift.down h)
    have h3 := H j (fun s => S'.ιChainComplex s ≫
      (Limits.cokernel.π (SSet.chainComplexMap g coeff.{u})).f j ≫ Φ) (by
        intro s hs
        obtain ⟨t,rfl⟩ := hP' _ s hs
        exact ι_map_rel g j Φ t) (by
        funext s'
        rw [← ι_d_rel]
        change S'.ιChainComplex s' ≫ _ ≫ (Q.d (j + 1) j ≫ Φ) = 0
        rw [hd,Limits.comp_zero,Limits.comp_zero])
    cases j with
    | zero =>
      have h4: Φ = 0 := by
        apply hom_ext_rel g hg
        intro s'
        rw [Limits.comp_zero,Limits.comp_zero]
        exact congrFun h3 s'
      exact hΦ (by rw [h4]; rfl)
    | succ j =>
      obtain ⟨ψ,h4,h5⟩ := h3
      obtain ⟨Ψ,hΨ⟩ := exists_desc g hg j ψ fun s => h4 _ (hP _ s)
      have h6: Φ = Q.d (j + 1) j ≫ Ψ := by
        apply hom_ext_rel g hg
        intro s'
        rw [ι_d_rel]
        simp only [hΨ,h5]
      have h7: (Q.d (j + 1) j).hom x = 0 := by
        have h8: (ComplexShape.down ℕ).next (j + 1) = j := by simp
        have h9: ∀ m,(ComplexShape.down ℕ).next (j + 1) = m →
            (Q.d (j + 1) ((ComplexShape.down ℕ).next (j + 1))).hom x = 0 →
              (Q.d (j + 1) m).hom x = 0 := by
          rintro _ rfl h
          exact h
        exact h9 j h8 hx
      apply hΦ
      rw [h6]
      exact (congrArg Ψ.hom h7).trans (map_zero _)
  intro j
  have h3: ∀ i,Limits.IsZero ((Limits.cokernel (SSet.chainComplexMap g coeff.{u})).homology i) :=
    fun i => (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (h2 i)
  have h4: Epi (SSet.homologyMap g coeff.{u} j) :=
    (h1.homology_exact₂ j).epi_f ((h3 j).eq_of_tgt _ _)
  have h5: Mono (SSet.homologyMap g coeff.{u} j) :=
    (h1.homology_exact₁ (j + 1) j (by simp)).mono_g ((h3 (j + 1)).eq_of_src _ _)
  exact isIso_of_mono_of_epi _
end Translation
theorem cob_pull {A: Type*} [AddCommGroup A] {n p: SimplexCategory} {k: ℕ}
    (θ: p ⟶ n) (a: (⦋k⦌ ⟶ n) → A) (σ: ⦋k + 1⦌ ⟶ p) :
    cob (fun τ => a (τ ≫ θ)) σ = cob a (σ ≫ θ) := by
  simp [cob]
def cone {n k: ℕ} (σ: ⦋k⦌ ⟶ ⦋n⦌) : ⦋k + 1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨Fin.cons 0 σ.toOrderHom,by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · intro _
      simp
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro hij
        simp at hij
      · intro hij
        simpa using σ.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hij)⟩
theorem delta_zero_cone {n k: ℕ} (σ: ⦋k⦌ ⟶ ⦋n⦌) : SimplexCategory.δ 0 ≫ cone σ = σ := by
  ext i
  simp [cone,SimplexCategory.δ]
  rfl
theorem delta_succ_cone {n k: ℕ} (σ: ⦋k + 1⦌ ⟶ ⦋n⦌) (i: Fin (k + 2)) :
    SimplexCategory.δ i.succ ≫ cone σ = cone (SimplexCategory.δ i ≫ σ) := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [cone,SimplexCategory.δ]
    rfl
  · simp [cone,SimplexCategory.δ]
    rfl
theorem cob_cone {A: Type*} [AddCommGroup A] {n k: ℕ} (b: (⦋k + 1⦌ ⟶ ⦋n⦌) → A)
    (σ: ⦋k + 1⦌ ⟶ ⦋n⦌) :
    b σ - cob (fun τ => b (cone τ)) σ = cob b (cone σ) := by
  simp only [cob]
  rw [Fin.sum_univ_succ (n := k + 2)]
  simp only [delta_zero_cone,delta_succ_cone,Fin.val_zero,pow_zero,one_smul,Fin.val_succ,
    pow_succ,mul_neg,mul_one,neg_smul,Finset.sum_neg_distrib]
  abel
section FullModel
variable {B: Type u} [AddCommGroup B] {k: ℕ} (Y: SSet.{u}) (κ: Y _⦋k + 2⦌ → B)
def fullModel: SSet.{u} where
  obj n := {q: Y.obj n × ((⦋k + 1⦌ ⟶ n.unop) → B) //
    (∀ σ,cob q.2 σ = κ (Y.map σ.op q.1)) ∧ ∀ σ,¬ Mono σ → q.2 σ = 0}
  map θ := TypeCat.ofHom fun q => ⟨(Y.map θ q.1.1,fun σ => q.1.2 (σ ≫ θ.unop)),
    fun σ => by
      rw [cob_pull,q.2.1]
      simp,fun σ hσ => q.2.2 _ fun hm => hσ (mono_of_mono σ θ.unop)⟩
  map_id n := by
    ext q <;> simp
  map_comp θ θ' := by
    ext q <;> simp
end FullModel
section BaseChange
variable {A: Type u} [AddCommGroup A] {k: ℕ}
def fullPr (X: SSet.{u}) (κ: X _⦋k + 2⦌ → A) : fullModel X κ ⟶ X where
  app n := TypeCat.ofHom fun x => x.1.1
  naturality n p θ := by
    ext x
    rfl
theorem fullPr_surj (X: SSet.{u}) (κ: X _⦋k + 2⦌ → A)
    (hκ: ∀ s ∈ X.degenerate (k + 2),κ s = 0)
    (hc: ∀ n (x: X _⦋n⦌) σ,cob (fun τ => κ (X.map τ.op x)) σ = 0) (n: SimplexCategoryᵒᵖ) :
    Function.Surjective ((fullPr X κ).app n) := by
  intro x
  induction n using Opposite.rec with
  | op n =>
    induction n using SimplexCategory.rec with
    | _ n =>
      have h1: ∀ τ: ⦋k + 2⦌ ⟶ ⦋n⦌,¬ Mono τ → κ (X.map τ.op x) = 0 := by
        intro τ hτ
        rw [SimplexCategory.mono_iff_injective] at hτ
        obtain ⟨i,τ',rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective τ hτ
        apply hκ
        rw [op_comp,Functor.map_comp]
        exact X.σ_mem_degenerate i (X.map τ'.op x)
      refine ⟨⟨(x,fun σ => κ (X.map (cone σ).op x)),fun σ => ?_,fun σ hσ => ?_⟩,rfl⟩
      · have h2 := cob_cone (fun τ: ⦋k + 1 + 1⦌ ⟶ ⦋n⦌ => κ (X.map τ.op x)) σ
        rw [hc,sub_eq_zero] at h2
        exact h2.symm
      · refine h1 _ fun hm => hσ ?_
        rw [← delta_zero_cone σ]
        infer_instance
def cocyc (A: Type u) [AddCommGroup A] (k p: ℕ) : SSet.{u} where
  obj n := {c: Fin p → (⦋k + 1⦌ ⟶ n.unop) → A //
    ∀ i,(∀ σ,cob (c i) σ = 0) ∧ ∀ σ,¬ Mono σ → c i σ = 0}
  map θ := TypeCat.ofHom fun c => ⟨fun i σ => c.1 i (σ ≫ θ.unop),fun i =>
    ⟨fun σ => by rw [cob_pull,(c.2 i).1],
      fun σ hσ => (c.2 i).2 _ fun hm => hσ (mono_of_mono σ θ.unop)⟩⟩
  map_id n := by
    ext c
    simp
  map_comp θ θ' := by
    ext c
    simp
theorem cocyc_vertex {p: ℕ} (c: (cocyc A k p) _⦋0⦌) : c.1 = 0 := by
  funext i σ
  refine (c.2 i).2 σ fun hm => ?_
  have := SimplexCategory.le_of_mono σ
  omega
theorem cob_sub {n: SimplexCategory} {m: ℕ} (a b: (⦋m⦌ ⟶ n) → A) (σ: ⦋m + 1⦌ ⟶ n) :
    cob (fun τ => a τ - b τ) σ = cob a σ - cob b σ := by
  simp [cob,smul_sub,Finset.sum_sub_distrib]
theorem cob_add {n: SimplexCategory} {m: ℕ} (a b: (⦋m⦌ ⟶ n) → A) (σ: ⦋m + 1⦌ ⟶ n) :
    cob (fun τ => a τ + b τ) σ = cob a σ + cob b σ := by
  simp [cob,smul_add,Finset.sum_add_distrib]
variable (X: SSet.{u}) (κ: X _⦋k + 2⦌ → A)
def toDiff (p: ℕ) : cech (fullPr X κ) (p + 1) ⟶ prodS (fullModel X κ) (cocyc A k p) where
  app n := TypeCat.ofHom fun x => (x.1.2 0,
    ⟨fun i σ => (x.1.2 i.succ).1.2 σ - (x.1.2 0).1.2 σ,fun i => ⟨fun σ => by
      have h: (x.1.2 i.succ).1.1 = (x.1.2 0).1.1 := (x.2 i.succ).trans (x.2 0).symm
      rw [cob_sub,(x.1.2 i.succ).2.1,(x.1.2 0).2.1,h,sub_self],fun σ hσ => by
      change (x.1.2 i.succ).1.2 σ - (x.1.2 0).1.2 σ = 0
      rw [(x.1.2 i.succ).2.2 σ hσ,(x.1.2 0).2.2 σ hσ,sub_self]⟩⟩)
  naturality n p θ := by
    ext x
    rfl
def act {p: ℕ} {n: SimplexCategoryᵒᵖ} (x: (fullModel X κ).obj n) (c: (cocyc A k p).obj n)
    (i: Fin p) : (fullModel X κ).obj n :=
  ⟨(x.1.1,fun σ => x.1.2 σ + c.1 i σ),fun σ => by
    rw [cob_add,x.2.1,(c.2 i).1,add_zero],fun σ hσ => by
    change x.1.2 σ + c.1 i σ = 0
    rw [x.2.2 σ hσ,(c.2 i).2 σ hσ,add_zero]⟩
def ofDiff (p: ℕ) : prodS (fullModel X κ) (cocyc A k p) ⟶ cech (fullPr X κ) (p + 1) where
  app n := TypeCat.ofHom fun x => ⟨(x.1.1.1,Fin.cons x.1 (act X κ x.1 x.2)),fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · rfl⟩
  naturality n p θ := by
    ext x
    refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · rfl
theorem toDiff_ofDiff (p: ℕ) : toDiff X κ p ≫ ofDiff X κ p = 𝟙 _ := by
  ext n x
  refine Subtype.ext (Prod.ext (x.2 0) (funext fun i => ?_))
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Subtype.ext (Prod.ext ((x.2 0).trans (x.2 i.succ).symm) (funext fun σ => ?_))
    exact add_sub_cancel _ _
theorem Bd.zero {X V: SSet.{u}} {P: X.Subcomplex} {q: V ⟶ X} {n: ℕ} :
    Bd P q n (0: V _⦋n⦌ → T.{u}) := by
  cases n with
  | zero => rfl
  | succ n =>
    refine ⟨0,zero_mem _,?_⟩
    funext v
    simp [dl]
theorem prod_acy {X V: SSet.{u}} (P: X.Subcomplex) (K: SSet.{u}) (q: V ⟶ X) (j: ℕ)
    (h: ∀ i ≤ j,Acy P q i) : Acy P (fstS V K ≫ q) j := by
  intro ψ h4 h5
  refine prod_detect P j V K q (fun i hi => h i hi.le) ψ h4 h5 fun k => ?_
  exact h j le_rfl _ (rel_comp P (atPt V k) (fstS V _ ≫ q) j h4) (by rw [dl_comp,h5]; rfl)
theorem full_acy (P: X.Subcomplex) (hκ: ∀ s ∈ X.degenerate (k + 2),κ s = 0)
    (hc: ∀ n (x: X _⦋n⦌) σ,cob (fun τ => κ (X.map τ.op x)) σ = 0)
    (H: ∀ j,Acy P (𝟙 X) j) (j: ℕ) : Acy P (fullPr X κ ≫ 𝟙 X) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro φ h1 h2
    refine cech_one (fullPr X κ) P (𝟙 X) (fullPr_surj X κ hκ hc) j ?_ (H j) φ h1 h2 ?_
    · intro p b hp hb
      obtain ⟨p,rfl⟩ : ∃ p',p = p' + 1 := ⟨p - 1,by omega⟩
      refine Acy.retract _ _ (toDiff_ofDiff X κ p) ?_
      exact prod_acy P (cocyc A k p) (fullPr X κ ≫ 𝟙 X) b fun i hi => ih i (by omega)
    · have h3: (fun x: (cech (fullPr X κ) 2) _⦋j⦌ => φ (x.1.2 1) - φ (x.1.2 0)) ∈
          Rel P (cechL (fullPr X κ) 2 ≫ 𝟙 X) j := by
        intro x hx
        have h4: ∀ i,φ (x.1.2 i) = 0 := by
          intro i
          refine h1 _ ?_
          have h5: (fullPr X κ ≫ 𝟙 X).app _ (x.1.2 i) = x.1.1 := x.2 i
          rw [h5]
          exact hx
        change φ (x.1.2 1) - φ (x.1.2 0) = 0
        rw [h4,h4,sub_zero]
      have h4: dl j (fun x: (cech (fullPr X κ) 2) _⦋j⦌ => φ (x.1.2 1) - φ (x.1.2 0)) = 0 := by
        funext x
        have h5: dl j (fun x: (cech (fullPr X κ) 2) _⦋j⦌ => φ (x.1.2 1) - φ (x.1.2 0)) x =
            dl j φ (x.1.2 1) - dl j φ (x.1.2 0) := by
          simp only [dl,smul_sub,Finset.sum_sub_distrib]
          rfl
        rw [h5,h2]
        exact sub_zero _
      have h5 := prod_detect P j (fullModel X κ) (cocyc A k 1) (fullPr X κ ≫ 𝟙 X) ih _
        (rel_comp P (ofDiff X κ 1) _ j h3) ((dl_comp (ofDiff X κ 1) j
          (fun x: (cech (fullPr X κ) 2) _⦋j⦌ => φ (x.1.2 1) - φ (x.1.2 0))).trans (by
            rw [h4]
            rfl)) (fun c => by
          convert Bd.zero using 1
          funext e
          have h6: act X κ e (pt c (op ⦋j⦌)) 0 = e := by
            refine Subtype.ext (Prod.ext rfl (funext fun σ => ?_))
            change e.1.2 σ + c.1 0 _ = e.1.2 σ
            rw [cocyc_vertex]
            exact add_zero _
          change φ (act X κ e (pt c (op ⦋j⦌)) 0) - φ e = 0
          rw [h6,sub_self])
      have h6 := h5.comp (toDiff X κ 1)
      have h7: ∀ x: (cech (fullPr X κ) 2) _⦋j⦌,
          (ofDiff X κ 1).app _ ((toDiff X κ 1).app _ x) = x := fun x =>
        ConcreteCategory.congr_hom (NatTrans.congr_app (toDiff_ofDiff X κ 1) (op ⦋j⦌)) x
      simp only [h7] at h6
      have h8: toDiff X κ 1 ≫ fstS (fullModel X κ) (cocyc A k 1) ≫ fullPr X κ ≫ 𝟙 X =
          cechL (fullPr X κ) 2 ≫ 𝟙 X := by
        ext n x
        exact x.2 0
      rwa [h8] at h6
variable {X} {Y: SSet.{u}} (f: Y ⟶ X)
def fullMap: fullModel Y (fun y => κ (f.app _ y)) ⟶ fullModel X κ where
  app n := TypeCat.ofHom fun x => ⟨(f.app n x.1.1,x.1.2),fun σ => by
    rw [x.2.1]
    exact congrArg κ (ConcreteCategory.congr_hom (f.naturality σ.op) x.1.1),x.2.2⟩
  naturality n p θ := by
    ext x
    have h: f.app p (Y.map θ x.1.1) = X.map θ (f.app n x.1.1) :=
      ConcreteCategory.congr_hom (f.naturality θ) x.1.1
    exact Subtype.ext (Prod.ext h rfl)
theorem baseChange [Mono f] (hf: RationalEquivalence f)
    (hκ: ∀ s ∈ X.degenerate (k + 2),κ s = 0)
    (hc: ∀ n (x: X _⦋n⦌) σ,cob (fun τ => κ (X.map τ.op x)) σ = 0) :
    RationalEquivalence (fullMap κ f) := by
  have hinj: ∀ n,Function.Injective (f.app n) := fun n =>
    (mono_iff_injective (f.app n)).1 inferInstance
  have h1: ∀ j,Acy (SSet.Subcomplex.range f) (𝟙 X) j :=
    acy_of_rationalEquivalence f (SSet.Subcomplex.range f) (𝟙 X) hinj (fun n s => ⟨s,rfl⟩)
      (fun n s' h => h) hf
  refine rationalEquivalence_of_acy (fullMap κ f) (SSet.Subcomplex.range f) (fullPr X κ ≫ 𝟙 X)
    ?_ ?_ ?_ (full_acy X κ _ hκ hc h1)
  · intro n x x' h
    have h2 := congrArg (fun z => z.1) h
    exact Subtype.ext (Prod.ext (hinj n (congrArg (fun z: X.obj n × ((⦋k + 1⦌ ⟶ n.unop) → A) => z.1) h2)) (congrArg (fun z: X.obj n × ((⦋k + 1⦌ ⟶ n.unop) → A) => z.2) h2))
  · intro n x
    exact ⟨x.1.1,rfl⟩
  · rintro n ⟨⟨x,b⟩,hb,hb'⟩ ⟨y,hy⟩
    have hy': f.app n y = x := hy
    subst hy'
    refine ⟨⟨(y,b),fun σ => ?_,hb'⟩,rfl⟩
    rw [hb]
    exact congrArg κ (ConcreteCategory.congr_hom (f.naturality σ.op) y).symm
end BaseChange
end Helper1c
namespace Tower
theorem lift_of_cells {X P: SSet.{u}} (p: X ⟶ P) {K L: SSet.{u}} (i: K ⟶ L) [Mono i]
    (h: ∀ (d: ℕ) (x: L _⦋d⦌),x ∈ L.nonDegenerate d → x ∉ Set.range (i.app (op ⦋d⦌)) →
      HasLiftingProperty (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι p) :
    HasLiftingProperty i p := by
  let T: MorphismProperty SSet.{u} := MorphismProperty.ofHoms (fun _: Unit => p)
  have key: ∀ {A B: SSet.{u}} (f: A ⟶ B),HasLiftingProperty f p → T.llp f := by
    intro A B f hf _ _ g hg
    obtain ⟨⟩ := hg
    exact hf
  have hstep: ∀ d: ℕ,T.llp (SSet.relativeCellComplexOfMono.r i d) := fun d =>
    MorphismProperty.of_isPushout (SSet.relativeCellComplexOfMono.isPushout i d)
      (MorphismProperty.colimMap _ fun c =>
        key _ (h d c.as.simplex c.as.nonDegenerate c.as.notMem))
  have hT: T.llp i := MorphismProperty.transfiniteCompositionsOfShape_le T.llp ℕ _
    ⟨{ (SSet.relativeCellComplexOfMono i).toTransfiniteCompositionOfShape with
        map_mem := fun d _ => hstep d }⟩
  exact hT _ ⟨()⟩
end Tower
namespace Tower
def towerLim (X: ℕ → SSet.{u}) (g: ∀ k,X (k + 1) ⟶ X k) : SSet.{u} where
  obj n := {x: ∀ k,(X k).obj n // ∀ k,(g k).app n (x (k + 1)) = x k}
  map θ := TypeCat.ofHom fun x => ⟨fun k => (X k).map θ (x.1 k),fun k => by
    have h := ConcreteCategory.congr_hom ((g k).naturality θ) (x.1 (k + 1))
    have h2 := x.2 k
    exact h.trans (congrArg (fun z => (X k).map θ z) h2)⟩
  map_id n := by
    ext x k
    exact ConcreteCategory.congr_hom ((X k).map_id n) (x.1 k)
  map_comp θ θ' := by
    ext x k
    exact ConcreteCategory.congr_hom ((X k).map_comp θ θ') (x.1 k)
def proj (X: ℕ → SSet.{u}) (g: ∀ k,X (k + 1) ⟶ X k) (k: ℕ) : towerLim X g ⟶ X k where
  app n := TypeCat.ofHom fun x => x.1 k
  naturality n p θ := by
    ext x
    rfl
def limMap {X Y: ℕ → SSet.{u}} (g: ∀ k,X (k + 1) ⟶ X k) (q: ∀ k,Y (k + 1) ⟶ Y k)
    (f: ∀ k,Y k ⟶ X k) (hf: ∀ k,f (k + 1) ≫ g k = q k ≫ f k) :
    towerLim Y q ⟶ towerLim X g where
  app n := TypeCat.ofHom fun y => ⟨fun k => (f k).app n (y.1 k),fun k => by
    have h := ConcreteCategory.congr_hom (congrArg (fun t => t.app n) (hf k)) (y.1 (k + 1))
    exact h.trans (congrArg (fun z => (f k).app n z) (y.2 k))⟩
  naturality n p θ := by
    ext x
    apply Subtype.ext
    funext k
    exact ConcreteCategory.congr_hom ((f k).naturality θ) (x.1 k)
lemma limMap_proj {X Y: ℕ → SSet.{u}} (g: ∀ k,X (k + 1) ⟶ X k) (q: ∀ k,Y (k + 1) ⟶ Y k)
    (f: ∀ k,Y k ⟶ X k) (hf: ∀ k,f (k + 1) ≫ g k = q k ≫ f k) (k: ℕ) :
    limMap g q f hf ≫ proj X g k = proj Y q k ≫ f k := rfl
lemma proj_surjective (n: SimplexCategoryᵒᵖ) (K: ℕ) : ∀ {X: ℕ → SSet.{u}}
    (g: ∀ k,X (k + 1) ⟶ X k) (_: ∀ k,K ≤ k → Function.Surjective ((g k).app n)),
    Function.Surjective ((proj X g K).app n) := by
  induction K with
  | zero =>
    intro X g h x
    let e: ∀ d,(X d).obj n := fun d => Nat.rec x (fun d z => (h d (Nat.zero_le d) z).choose) d
    exact ⟨⟨e,fun d => (h d (Nat.zero_le d) (e d)).choose_spec⟩,rfl⟩
  | succ K ih =>
    intro X g h x
    obtain ⟨s,hs⟩ := ih (X := fun k => X (k + 1)) (fun k => g (k + 1))
      (fun k hk => h (k + 1) (by omega)) x
    let e: ∀ d,(X d).obj n := fun d => Nat.casesOn d ((g 0).app n (s.1 0)) (fun d => s.1 d)
    refine ⟨⟨e,fun d => ?_⟩,hs⟩
    cases d with
    | zero => rfl
    | succ d => exact s.2 d
lemma proj_bijective {X: ℕ → SSet.{u}} (g: ∀ k,X (k + 1) ⟶ X k) (n: SimplexCategoryᵒᵖ)
    (K: ℕ) (h: ∀ k,K ≤ k → Function.Bijective ((g k).app n)) :
    Function.Bijective ((proj X g K).app n) := by
  refine ⟨?_,proj_surjective n K g fun k hk => (h k hk).2⟩
  intro x y hxy
  have hK: x.1 K = y.1 K := hxy
  have up: ∀ k,K ≤ k → x.1 k = y.1 k := by
    intro k hk
    induction k,hk using Nat.le_induction with
    | base => exact hK
    | succ k hk ih =>
      apply (h k hk).1
      exact (x.2 k).trans (ih.trans (y.2 k).symm)
  have down: ∀ d k,k + d = K → x.1 k = y.1 k := by
    intro d
    induction d with
    | zero => intro k hk; exact up k (by omega)
    | succ d ih =>
      intro k hk
      rw [← x.2 k,← y.2 k,ih (k + 1) (by omega)]
  apply Subtype.ext
  funext k
  rcases le_total k K with hk | hk
  · exact down (K - k) k (by omega)
  · exact up k hk
structure Model (X: SSet.{u}) where
  Y: SSet.{u}
  f: Y ⟶ X
  fin: ∀ n,Finite (Y _⦋n⦌)
  re: RationalEquivalence f
  inj: ∀ n,Function.Injective (f.app n)
def Step {X X': SSet.{u}} (g: X' ⟶ X) (m: ℕ) : Prop :=
  ∀ M: Model X,∃ (M': Model X') (q: M'.Y ⟶ M.Y),M'.f ≫ g = q ≫ M.f ∧
    ∀ n < m,Function.Bijective (q.app (op ⦋n⦌))
theorem limit_model (X: ℕ → SSet.{u}) (g: ∀ k,X (k + 1) ⟶ X k) (m: ℕ → ℕ)
    (hm: ∀ n,∃ K,∀ k,K ≤ k → n < m k)
    (hg: ∀ k,∀ n < m k,Function.Bijective ((g k).app (op ⦋n⦌)))
    (h0: Nonempty (Model (X 0))) (hstep: ∀ k,Step (g k) (m k)) :
    Nonempty (Model (towerLim X g)) := by
  let M: ∀ k,Model (X k) := fun k => Nat.rec h0.some (fun k M => (hstep k M).choose) k
  let q: ∀ k,(M (k + 1)).Y ⟶ (M k).Y := fun k => (hstep k (M k)).choose_spec.choose
  have hq: ∀ k,(M (k + 1)).f ≫ g k = q k ≫ (M k).f :=
    fun k => (hstep k (M k)).choose_spec.choose_spec.1
  have hb: ∀ k,∀ n < m k,Function.Bijective ((q k).app (op ⦋n⦌)) :=
    fun k => (hstep k (M k)).choose_spec.choose_spec.2
  refine ⟨⟨towerLim (fun k => (M k).Y) q,limMap g q (fun k => (M k).f) hq,fun n => ?_,?_,
    fun n x y hxy => Subtype.ext (funext fun k =>
      (M k).inj n (congrArg (fun z => (towerLim X g).obj n |> fun _ => z.1 k) hxy))⟩⟩
  · obtain ⟨K,hK⟩ := hm n
    have h1 := proj_bijective (X := fun k => (M k).Y) q (op ⦋n⦌) K fun k hk => hb k n (hK k hk)
    have h2 := (M K).fin n
    exact Finite.of_injective _ h1.1
  · intro i
    choose K hK using hm
    let N := (Finset.range (i + 2)).sup K
    have hN: ∀ j ≤ i + 1,∀ k,N ≤ k → j < m k := fun j hj k hk =>
      hK j k (le_trans (Finset.le_sup (f := K) (Finset.mem_range.2 (by omega))) hk)
    have h1: IsIso (SSet.homologyMap (proj (fun k => (M k).Y) q N) coeff.{u} i) :=
      Helper1.isIso_homologyMap_of_bijective _ i fun j hj =>
        proj_bijective _ _ N fun k hk => hb k j (hN j hj k hk)
    have h2: IsIso (SSet.homologyMap (proj X g N) coeff.{u} i) :=
      Helper1.isIso_homologyMap_of_bijective _ i fun j hj =>
        proj_bijective _ _ N fun k hk => hg k j (hN j hj k hk)
    have h3: IsIso (SSet.homologyMap (M N).f coeff.{u} i) := (M N).re i
    have h4 := congrArg (fun t => SSet.homologyMap t coeff.{u} i)
      (limMap_proj g q (fun k => (M k).f) hq N)
    simp only [SSet.homologyMap_comp] at h4
    have h5: IsIso (SSet.homologyMap (limMap g q (fun k => (M k).f) hq) coeff.{u} i ≫
        SSet.homologyMap (proj X g N) coeff.{u} i) := by
      rw [h4]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (SSet.homologyMap (proj X g N) coeff.{u} i)
theorem main_of_tower (X: SSet.{u}) [X.IsConnected] (P: ℕ → SSet.{u})
    (g: ∀ k,P (k + 1) ⟶ P k) (m: ℕ → ℕ) (hm: ∀ n,∃ K,∀ k,K ≤ k → n < m k)
    (hg: ∀ k,∀ n < m k,Function.Bijective ((g k).app (op ⦋n⦌)))
    (h0: Nonempty (Model (P 0))) (hstep: ∀ k,Step (g k) (m k))
    (r: towerLim P g ⟶ X) (hr: RationalEquivalence r) :
    ∃ Y: SSet.{u},Y.IsConnected ∧ (∀ n: ℕ,(Y.nonDegenerate n).Finite) ∧
      ((∃ f: X ⟶ Y,RationalEquivalence f) ∨ (∃ f: Y ⟶ X,RationalEquivalence f)) := by
  obtain ⟨M⟩ := limit_model P g m hm hg h0 hstep
  have hf := Helper1.rationalEquivalence_comp M.f r M.re hr
  refine ⟨M.Y,Helper1.connected_of_rationalEquivalence _ hf,fun n => ?_,Or.inr ⟨_,hf⟩⟩
  have := M.fin n
  exact Set.toFinite _
end Tower
namespace Tower
open Helper3b
theorem exists_lattice (B: Type u) [AddCommGroup B] [AddGroup.FG B] :
    ∃ (r: ℕ) (e: B →+ (Fin r → ℤ)),Function.Surjective e ∧
      (Set.ofPred fun b: B => e b = 0).Finite := by
  classical
  obtain ⟨r,ι,hι,p,hp,m,⟨E⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod B
  let F: B →+ (Fin r → ℤ) :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).toLinearMap.toAddMonoidHom.comp
      ((AddMonoidHom.fst _ _).comp E.toAddMonoidHom)
  refine ⟨r,F,?_,?_⟩
  · intro v
    refine ⟨E.symm ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).symm v,0),?_⟩
    simp [F]
  · have h0: ∀ i,NeZero (p i ^ m i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
    have hfin: Finite (DirectSum ι fun i => ZMod (p i ^ m i)) :=
      Finite.of_injective (fun x i => x i) DFunLike.coe_injective
    refine Set.Finite.of_injOn (f := fun b => (E b).2) (t := Set.univ) (fun _ _ => Set.mem_univ _)
      ?_ Set.finite_univ
    intro b hb b' hb' h
    have h1: (E b).1 = 0 := by
      apply (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).injective
      simpa [F] using hb
    have h2: (E b').1 = 0 := by
      apply (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).injective
      simpa [F] using hb'
    exact E.injective (Prod.ext (h1.trans h2.symm) h)
def realCoord {B: Type u} [AddCommGroup B] {r: ℕ} (e: B →+ (Fin r → ℤ)) : B →+ (Fin r → ℝ) where
  toFun b i := (e b i: ℝ)
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp
theorem finite_ball {B: Type u} [AddCommGroup B] {r: ℕ} (e: B →+ (Fin r → ℤ))
    (hker: (Set.ofPred fun b: B => e b = 0).Finite) (C: ℝ) :
    (Set.ofPred fun b: B => ‖realCoord e b‖ ≤ C).Finite := by
  have h1: (Set.pi Set.univ fun _: Fin r => Set.Icc (-⌈C⌉) ⌈C⌉).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine Set.Finite.subset (h1.preimage' (f := e) fun v _ => ?_) ?_
  · by_cases hv: ∃ b,e b = v
    · obtain ⟨b,rfl⟩ := hv
      refine (hker.image fun x => x + b).subset ?_
      intro x hx
      refine ⟨x - b,?_,by simp⟩
      have h2: e x = e b := hx
      change e (x - b) = 0
      rw [map_sub,h2,sub_self]
    · have h3: e ⁻¹' {v} = ∅ := by
        ext x
        constructor
        · intro hx
          exact (hv ⟨x,hx⟩).elim
        · intro hx
          exact hx.elim
      rw [h3]
      exact Set.finite_empty
  · intro b hb i _
    have h2: |(e b i: ℝ)| ≤ C := (norm_le_pi_norm (realCoord e b) i).trans hb
    have h3 := abs_le.1 h2
    have h4: (e b i: ℝ) ≤ (⌈C⌉ : ℤ) := h3.2.trans (Int.le_ceil C)
    have h5: ((-⌈C⌉ : ℤ) : ℝ) ≤ e b i := by
      push_cast
      linarith [Int.le_ceil C]
    exact ⟨by exact_mod_cast h5,by exact_mod_cast h4⟩
structure Cocycle (P: SSet.{u}) (A: Type u) [AddCommGroup A] (k: ℕ) where
  κ: P _⦋k + 2⦌ → A
  deg: ∀ y ∈ P.degenerate (k + 2),κ y = 0
  closed: ∀ (n: ℕ) (x: P _⦋n⦌) σ,cob (fun τ: ⦋k + 2⦌ ⟶ ⦋n⦌ => κ (P.map τ.op x)) σ = 0
def fullProj {P: SSet.{u}} {A: Type u} [AddCommGroup A] {k: ℕ} (κ: P _⦋k + 2⦌ → A) :
    fullModel P κ ⟶ P where
  app n := TypeCat.ofHom fun q => q.1.1
  naturality n p θ := by
    ext q
    rfl
def fullMap {Y P: SSet.{u}} {B A: Type u} [AddCommGroup B] [AddCommGroup A] {k: ℕ}
    (f: Y ⟶ P) (i: B →+ A) (κ': Y _⦋k + 2⦌ → B) (κ: P _⦋k + 2⦌ → A)
    (h: ∀ y,i (κ' y) = κ (f.app _ y)) : fullModel Y κ' ⟶ fullModel P κ where
  app n := TypeCat.ofHom fun q => ⟨(f.app n q.1.1,fun σ => i (q.1.2 σ)),fun σ => by
    have h1: cob (fun σ => i (q.1.2 σ)) σ = i (cob q.1.2 σ) := by
      simp [cob,map_sum,map_zsmul]
    rw [h1,q.2.1,h]
    exact congrArg κ (ConcreteCategory.congr_hom (f.naturality σ.op) q.1.1),fun σ hσ => by
    simp [q.2.2 σ hσ]⟩
  naturality n p θ := by
    ext q
    apply Subtype.ext
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (f.naturality θ) q.1.1
    · rfl
def RatFin (A: Type u) [AddCommGroup A] : Prop :=
  ∃ S: Set A,S.Finite ∧ ∀ a: A,∃ n: ℕ,0 < n ∧ n • a ∈ AddSubgroup.closure S
def KeyStatement: Prop := ∀ (Y: SSet.{u}) (B: Type u) [AddCommGroup B] (k: ℕ)
  (c: Cocycle Y B k) (r: ℕ) (e: B →+ (Fin r → ℤ)) (_: Function.Surjective e) (R: ℝ)
  (_: ∀ y,‖realCoord e (c.κ y)‖ ≤ R),RationalEquivalence (incl (realCoord e) Y c.κ R)
def CoeffStatement: Prop := ∀ (Y: SSet.{u}) (A: Type u) [AddCommGroup A] (B: AddSubgroup A)
  (_: ∀ a: A,∃ n: ℕ,0 < n ∧ n • a ∈ B) (k: ℕ) (c: Cocycle Y B k),
  RationalEquivalence (fullMap (𝟙 Y) B.subtype c.κ (fun y => (c.κ y: A)) fun _ => rfl)
def BaseStatement: Prop := ∀ (Y P: SSet.{u}) (f: Y ⟶ P) (_: Mono f) (_: RationalEquivalence f)
  (A: Type u) [AddCommGroup A] (k: ℕ) (c: Cocycle P A k),
  RationalEquivalence (fullMap f (AddMonoidHom.id A) (fun y => c.κ (f.app _ y)) c.κ fun _ => rfl)
theorem step_principal (hK: KeyStatement.{u}) (hC: CoeffStatement.{u}) (hB: BaseStatement.{u})
    (P: SSet.{u}) (A: Type u) [AddCommGroup A] (hA: RatFin A) (k: ℕ) (c: Cocycle P A k) :
    Step (fullProj c.κ) (k + 1) := by
  intro M
  obtain ⟨S,hS,hS'⟩ := hA
  have hYfin := M.fin
  let F: Set A := Set.range fun y: M.Y _⦋k + 2⦌ => c.κ (M.f.app _ y)
  let B: AddSubgroup A := AddSubgroup.closure (S ∪ F)
  have hBfg: AddGroup.FG B := by
    rw [AddGroup.fg_iff_addSubgroup_fg]
    exact ⟨(hS.union (Set.finite_range fun y: M.Y _⦋k + 2⦌ => c.κ (M.f.app _ y))).toFinset,
      by simp [B,F]⟩
  have hBt: ∀ a: A,∃ n: ℕ,0 < n ∧ n • a ∈ B := fun a => by
    obtain ⟨n,hn,h⟩ := hS' a
    exact ⟨n,hn,AddSubgroup.closure_mono Set.subset_union_left h⟩
  let κB: M.Y _⦋k + 2⦌ → B := fun y =>
    ⟨c.κ (M.f.app _ y),AddSubgroup.subset_closure (Or.inr ⟨y,rfl⟩)⟩
  have hmap: ∀ {n: ℕ} (x: M.Y _⦋n⦌) (τ: ⦋k + 2⦌ ⟶ ⦋n⦌),
      M.f.app _ (M.Y.map τ.op x) = P.map τ.op (M.f.app _ x) := fun x τ =>
    ConcreteCategory.congr_hom (M.f.naturality τ.op) x
  let cB: Cocycle M.Y B k :=
    { κ := κB
      deg := fun y hy => Subtype.ext (c.deg _ (by
        obtain ⟨m,hm,σ,x,rfl⟩ := hy
        exact ⟨m,hm,σ,M.f.app _ x,(hmap x σ).symm⟩))
      closed := fun n x σ => by
        apply Subtype.ext
        have h1 := c.closed n (M.f.app _ x) σ
        simp only [cob] at h1 ⊢
        rw [AddSubgroup.val_finsetSum]
        simpa [κB,hmap] using h1 }
  obtain ⟨r,e,he,hker⟩ := exists_lattice B
  obtain ⟨R,hR⟩ : ∃ R: ℝ,∀ y,‖realCoord e (κB y)‖ ≤ R := by
    obtain ⟨R,hR⟩ := (Set.finite_range fun y => ‖realCoord e (κB y)‖).bddAbove
    exact ⟨R,fun y => hR ⟨y,rfl⟩⟩
  have hR0: 0 ≤ max R 0 := le_max_right _ _
  have hMf: Mono M.f := by
    have: ∀ n,Mono (M.f.app n) := fun n => (mono_iff_injective _).2 (M.inj n)
    exact NatTrans.mono_of_mono_app M.f
  let j1 := incl (realCoord e) M.Y κB (max R 0)
  let j2 := fullMap (𝟙 M.Y) B.subtype κB (fun y => c.κ (M.f.app _ y)) fun _ => rfl
  let j3 := fullMap M.f (AddMonoidHom.id A) (fun y => c.κ (M.f.app _ y)) c.κ fun _ => rfl
  have h1: RationalEquivalence j1 :=
    hK M.Y B k cB r e he (max R 0) fun y => (hR y).trans (le_max_left _ _)
  have h2: RationalEquivalence j2 := hC M.Y A B hBt k cB
  have h3: RationalEquivalence j3 := hB M.Y P M.f hMf M.re A k c
  refine ⟨⟨boundedModel (realCoord e) M.Y κB (max R 0),j1 ≫ j2 ≫ j3,fun n => ?_,
    Helper1.rationalEquivalence_comp _ _ h1 (Helper1.rationalEquivalence_comp _ _ h2 h3),?_⟩,
    boundedModelProj (realCoord e) M.Y κB (max R 0),rfl,fun n hn => ?_⟩
  · have hall: ∀ n: SimplexCategoryᵒᵖ,Finite (M.Y.obj n) := fun n => M.fin n.unop.len
    exact finite_boundedModel _ (finite_ball e hker) M.Y hall κB _ _
  · intro n x y hxy
    have h4 := congrArg (fun z: (fullModel P c.κ).obj n => z.1) hxy
    apply Subtype.ext
    apply Prod.ext
    · exact M.inj n (congrArg Prod.fst h4)
    · funext σ
      exact Subtype.ext (congrFun (congrArg Prod.snd h4) σ)
  · exact boundedModelProj_bijective _ M.Y κB cB.deg hR0 hn
theorem step_iso {P P' P'': SSet.{u}} (g: P' ⟶ P) (e: P' ≅ P'') (m: ℕ) (h: Step g m) :
    Step (e.inv ≫ g) m := by
  intro M
  obtain ⟨M',q,h1,h2⟩ := h M
  refine ⟨⟨M'.Y,M'.f ≫ e.hom,M'.fin,?_,?_⟩,q,by simp [h1],h2⟩
  · refine Helper1.rationalEquivalence_comp _ _ M'.re fun n => ?_
    exact inferInstanceAs (IsIso ((SSet.homologyFunctor coeff.{u} n).map e.hom))
  · intro n x y hxy
    apply M'.inj n
    have h3: Function.Injective (e.hom.app n) :=
      ((CategoryTheory.isIso_iff_bijective (e.hom.app n)).1 inferInstance).1
    exact h3 hxy
structure PrincipalTower (X: SSet.{u}) where
  P: ℕ → SSet.{u}
  base: P 0 ≅ Δ[0]
  A: ℕ → Type u
  inst: ∀ k,AddCommGroup (A k)
  rank: ∀ k,RatFin (A k)
  deg: ℕ → ℕ
  tends: ∀ n,∃ K,∀ k,K ≤ k → n < deg k + 1
  c: ∀ k,Cocycle (P k) (A k) (deg k)
  e: ∀ k,fullModel (P k) (c k).κ ≅ P (k + 1)
  r: towerLim P (fun k => (e k).inv ≫ fullProj (c k).κ) ⟶ X
  re: RationalEquivalence r
theorem main_of_principalTower (hK: KeyStatement.{u}) (hC: CoeffStatement.{u})
    (hB: BaseStatement.{u}) (X: SSet.{u}) [X.IsConnected] (T: PrincipalTower X) :
    ∃ Y: SSet.{u},Y.IsConnected ∧ (∀ n: ℕ,(Y.nonDegenerate n).Finite) ∧
      ((∃ f: X ⟶ Y,RationalEquivalence f) ∨ (∃ f: Y ⟶ X,RationalEquivalence f)) := by
  letI := T.inst
  refine main_of_tower X T.P _ (fun k => T.deg k + 1) T.tends (fun k n hn => ?_) ?_
    (fun k => step_iso _ (T.e k) _ (step_principal hK hC hB (T.P k) (T.A k) (T.rank k) (T.deg k)
      (T.c k))) T.r T.re
  · have h1: Function.Bijective ((T.e k).inv.app (op ⦋n⦌)) :=
      (CategoryTheory.isIso_iff_bijective _).1 inferInstance
    have h2: Function.Bijective ((fullProj (T.c k).κ).app (op ⦋n⦌)) := by
      constructor
      · intro q q' hq
        apply Subtype.ext
        apply Prod.ext
        · exact hq
        · funext σ
          rw [q.2.2 σ (not_mono_of_lt hn σ),q'.2.2 σ (not_mono_of_lt hn σ)]
      · intro y
        refine ⟨⟨(y,fun _ => 0),fun σ => ?_,fun _ _ => rfl⟩,rfl⟩
        rw [(T.c k).deg _ ⟨n,by omega,σ,⟨y,rfl⟩⟩]
        simp [cob]
    exact h2.comp h1
  · refine ⟨⟨Δ[0],T.base.inv,fun n => inferInstance,fun n => ?_,fun n => ?_⟩⟩
    · exact inferInstanceAs (IsIso (SSet.homologyMap T.base.inv coeff.{u} n))
    · exact ((CategoryTheory.isIso_iff_bijective (T.base.inv.app n)).1 inferInstance).1
end Tower
namespace Tower
def atZero {n: SimplexCategoryᵒᵖ} (t: (Δ[1] : SSet.{u}).obj n) : Prop :=
  (SSet.stdSimplex.objEquiv t).toOrderHom 0 = 0
theorem atZero_map {n m: SimplexCategoryᵒᵖ} (θ: n ⟶ m) (t: (∂Δ[1] : SSet.{u}).obj n) :
    atZero ((Δ[1] : SSet.{u}).map θ t.1) ↔ atZero t.1 := by
  have h1: ∀ i,(SSet.stdSimplex.objEquiv t.1).toOrderHom i =
      (SSet.stdSimplex.objEquiv t.1).toOrderHom 0 := by
    intro i
    by_contra hne
    apply t.2
    intro v
    have hv: v = (SSet.stdSimplex.objEquiv t.1).toOrderHom i ∨
        v = (SSet.stdSimplex.objEquiv t.1).toOrderHom 0 := by
      revert hne
      generalize (SSet.stdSimplex.objEquiv t.1).toOrderHom i = a
      generalize (SSet.stdSimplex.objEquiv t.1).toOrderHom 0 = b
      revert v a b
      decide
    rcases hv with h | h
    · exact ⟨i,h.symm⟩
    · exact ⟨0,h.symm⟩
  change (SSet.stdSimplex.objEquiv t.1).toOrderHom (θ.unop.toOrderHom 0) = 0 ↔ _
  rw [h1]
  rfl
open Classical in
noncomputable def endsMap {X P: SSet.{u}} (p: X ⟶ P) (r: P ⟶ X) :
    MonoidalCategoryStruct.tensorObj X (∂Δ[1] : SSet.{u}) ⟶ X where
  app n := TypeCat.ofHom fun x => if atZero x.2.1 then x.1 else r.app n (p.app n x.1)
  naturality n m θ := by
    ext x
    change (if atZero ((Δ[1] : SSet.{u}).map θ x.2.1) then X.map θ x.1 else
      r.app m (p.app m (X.map θ x.1))) = X.map θ (if atZero x.2.1 then x.1 else
      r.app n (p.app n x.1))
    rw [if_congr (atZero_map θ x.2) rfl rfl]
    split_ifs
    · rfl
    · have h1 := ConcreteCategory.congr_hom ((p ≫ r).naturality θ) x.1
      exact h1
open Classical in
theorem section_of_rlp {X P: SSet.{u}} (p: X ⟶ P)
    (hp: ∀ n: ℕ,HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p) :
    ∃ r: P ⟶ X,r ≫ p = 𝟙 P ∧ RationalEquivalence r := by
  have hI: (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
    rw [SSet.rlp_monomorphisms]
    intro _ _ i hi
    obtain ⟨n⟩ := hi
    exact hp n
  have hbot: HasLiftingProperty ((⊥ : P.Subcomplex).ι) p := hI _ (MorphismProperty.monomorphisms.infer_property _)
  have sq0: CommSq ((SSet.Subcomplex.isInitialBot (X := P)).to X) (⊥ : P.Subcomplex).ι p (𝟙 P) :=
    ⟨(SSet.Subcomplex.isInitialBot (X := P)).hom_ext _ _⟩
  let r: P ⟶ X := sq0.lift
  have hr: r ≫ p = 𝟙 P := sq0.fac_right
  refine ⟨r,hr,?_⟩
  have hm: Mono (MonoidalCategoryStruct.whiskerLeft X (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) := by
    have h1: ∀ n,Mono ((MonoidalCategoryStruct.whiskerLeft X
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app n) := fun n => by
      rw [CategoryTheory.mono_iff_injective]
      intro a b hab
      have h2: ((a.1,a.2.1) : X.obj n × (Δ[1] : SSet.{u}).obj n) = (b.1,b.2.1) := hab
      have e1: a.1 = b.1 := (Prod.ext_iff.1 h2).1
      have e2: a.2.1 = b.2.1 := (Prod.ext_iff.1 h2).2
      exact Prod.ext e1 (Subtype.ext e2)
    exact NatTrans.mono_of_mono_app _
  have hl: HasLiftingProperty (MonoidalCategoryStruct.whiskerLeft X
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) p :=
    hI _ (MorphismProperty.monomorphisms.infer_property _)
  have hrp: ∀ n (y: P.obj n),p.app n (r.app n y) = y := fun n y => by
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hr n) y
    exact h2
  have sq: CommSq (endsMap p r) (MonoidalCategoryStruct.whiskerLeft X
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) p
      (SemiCartesianMonoidalCategory.fst X (Δ[1] : SSet.{u}) ≫ p) := ⟨by
    ext n x
    change p.app n (if atZero x.2.1 then x.1 else r.app n (p.app n x.1)) = p.app n x.1
    split_ifs
    · rfl
    · exact hrp n _⟩
  have hfac: ∀ n (x: X.obj n) (t: (Δ[1] : SSet.{u}).obj n)
      (_: t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj n),
      sq.lift.app n (show (MonoidalCategoryStruct.tensorObj X (Δ[1] : SSet.{u})).obj n from (x,t)) =
        if atZero t then x else r.app n (p.app n x) := fun n x t ht => by
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left n)
      (show (MonoidalCategoryStruct.tensorObj X (∂Δ[1] : SSet.{u})).obj n from (x,⟨t,ht⟩))
    exact h2
  have hconst: ∀ (v: Fin 2) (n: SimplexCategoryᵒᵖ),
      SSet.stdSimplex.const 1 v n ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj n := fun v n hs => by
    obtain ⟨i,hi⟩ := hs (v + 1)
    have h2: v = v + 1 := hi
    exact (by decide: ∀ v: Fin 2,v ≠ v + 1) v h2
  let H: SSet.Homotopy (𝟙 X) (p ≫ r) :=
    { h := sq.lift
      h₀ := by
        ext n x
        exact (hfac n x (SSet.stdSimplex.const 1 0 n) (hconst 0 n)).trans (if_pos rfl)
      h₁ := by
        ext n x
        exact (hfac n x (SSet.stdSimplex.const 1 1 n) (hconst 1 n)).trans
          (if_neg (fun h => (by decide: ¬ ((1: Fin 2) = 0)) h))
      rel := by
        ext n q
        exact q.1.2.elim }
  intro n
  refine ⟨SSet.homologyMap p coeff.{u} n,?_,?_⟩
  · rw [← SSet.homologyMap_comp,hr,SSet.homologyMap_id]
  · rw [← SSet.homologyMap_comp,← H.congr_homologyMap,SSet.homologyMap_id]
def toLim {X: SSet.{u}} {P: ℕ → SSet.{u}} (g: ∀ k,P (k + 1) ⟶ P k) (p: ∀ k,X ⟶ P k)
    (hp: ∀ k,p (k + 1) ≫ g k = p k) : X ⟶ towerLim P g where
  app n := TypeCat.ofHom fun x => ⟨fun k => (p k).app n x,fun k => by
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (hp k) n) x
    exact h2⟩
  naturality n m θ := by
    ext x
    apply Subtype.ext
    funext k
    exact ConcreteCategory.congr_hom ((p k).naturality θ) x
theorem toLim_proj {X: SSet.{u}} {P: ℕ → SSet.{u}} (g: ∀ k,P (k + 1) ⟶ P k)
    (p: ∀ k,X ⟶ P k) (hp: ∀ k,p (k + 1) ≫ g k = p k) (k: ℕ) :
    toLim g p hp ≫ proj P g k = p k := by
  ext n x
  rfl
theorem lim_section {X: SSet.{u}} {P: ℕ → SSet.{u}} (g: ∀ k,P (k + 1) ⟶ P k)
    (p: ∀ k,X ⟶ P k) (hp: ∀ k,p (k + 1) ≫ g k = p k)
    (h: ∀ n: ℕ,∃ K,(∀ k,K ≤ k → Function.Bijective ((g k).app (op ⦋n⦌))) ∧
      HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (p K)) :
    ∃ r: towerLim P g ⟶ X,RationalEquivalence r := by
  obtain ⟨r,-,hr⟩ := section_of_rlp (toLim g p hp) fun n => by
    obtain ⟨K,hK,hl⟩ := h n
    have hinj := (proj_bijective g (op ⦋n⦌) K hK).1
    refine ⟨fun {a b} sq => ?_⟩
    have sq': CommSq a (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (p K) (b ≫ proj P g K) :=
      ⟨by rw [← Category.assoc,← sq.w,Category.assoc,toLim_proj]⟩
    refine ⟨⟨⟨sq'.lift,sq'.fac_left,?_⟩⟩⟩
    apply SSet.yonedaEquiv.injective
    apply hinj
    have h1: SSet.yonedaEquiv ((sq'.lift ≫ toLim g p hp) ≫ proj P g K) =
        SSet.yonedaEquiv (b ≫ proj P g K) := by
      rw [Category.assoc,toLim_proj,sq'.fac_right]
    rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp] at h1
    exact h1
  exact ⟨r,hr⟩
end Tower
namespace Tower
theorem ratFin_of_map {A: Type u} [AddCommGroup A] {V: Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (ρ: A →+ V)
    (hρ: ∀ a,ρ a = 0 → ∃ n: ℕ,0 < n ∧ n • a = 0) :
    ∃ S: Set A,S.Finite ∧ ∀ a: A,∃ n: ℕ,0 < n ∧ n • a ∈ AddSubgroup.closure S := by
  classical
  obtain ⟨T,hT,hspan⟩ : ∃ T: Finset V,(T: Set V) ⊆ Set.range ρ ∧
      Submodule.span ℚ (T: Set V) = Submodule.span ℚ (Set.range ρ) := by
    have hfg: (Submodule.span ℚ (Set.range ρ)).FG := IsNoetherian.noetherian _
    obtain ⟨T,hT,h⟩ := Submodule.fg_span_iff_fg_span_finset_subset (Set.range ρ) |>.1 hfg
    exact ⟨T,hT,h.symm⟩
  have hT': ∀ v ∈ T,∃ a,ρ a = v := fun v hv => hT hv
  choose! t ht using hT'
  let S: Set A := t '' (T: Set V)
  have key: ∀ v ∈ Submodule.span ℚ (T: Set V),∃ n: ℕ,0 < n ∧
      ∃ x ∈ AddSubgroup.closure S,(n: ℚ) • v = ρ x := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => exact ⟨1,one_pos,t v,AddSubgroup.subset_closure ⟨v,hv,rfl⟩,by simp [ht v hv]⟩
    | zero => exact ⟨1,one_pos,0,AddSubgroup.zero_mem _,by simp⟩
    | add v w _ _ h1 h2 =>
      obtain ⟨n,hn,x,hx,hx'⟩ := h1
      obtain ⟨m,hm,y,hy,hy'⟩ := h2
      refine ⟨n * m,Nat.mul_pos hn hm,m • x + n • y,AddSubgroup.add_mem _
        (AddSubgroup.nsmul_mem _ hx _) (AddSubgroup.nsmul_mem _ hy _),?_⟩
      rw [map_add,map_nsmul,map_nsmul,← hx',← hy',← Nat.cast_smul_eq_nsmul ℚ,
        ← Nat.cast_smul_eq_nsmul ℚ,smul_smul,smul_smul,smul_add]
      push_cast
      rw [mul_comm (m: ℚ) n]
    | smul q v _ h1 =>
      obtain ⟨n,hn,x,hx,hx'⟩ := h1
      refine ⟨n * q.den,Nat.mul_pos hn q.den_pos,q.num • x,AddSubgroup.zsmul_mem _ hx _,?_⟩
      rw [map_zsmul,← hx',← Int.cast_smul_eq_zsmul ℚ,smul_smul,smul_smul]
      congr 1
      push_cast
      have := Rat.mul_den_eq_num q
      linear_combination (n: ℚ) * this
  refine ⟨S,T.finite_toSet.image t,fun a => ?_⟩
  obtain ⟨n,hn,x,hx,h⟩ := key (ρ a) (hspan ▸ Submodule.subset_span ⟨a,rfl⟩)
  have h1: ρ (n • a - x) = 0 := by
    rw [map_sub,map_nsmul,← h,Nat.cast_smul_eq_nsmul,sub_self]
  obtain ⟨m,hm,h2⟩ := hρ _ h1
  refine ⟨m * n,Nat.mul_pos hm hn,?_⟩
  rw [mul_smul]
  have h3: m • n • a = m • x := by
    rw [smul_sub,sub_eq_zero] at h2
    exact h2
  rw [h3]
  exact AddSubgroup.nsmul_mem _ hx _
end Tower
namespace Tower
open Helper3b
theorem fullProj_bijective {P: SSet.{u}} {A: Type u} [AddCommGroup A] {k: ℕ}
    (c: Cocycle P A k) {n: ℕ} (hn: n < k + 1) :
    Function.Bijective ((fullProj c.κ).app (op ⦋n⦌)) := by
  constructor
  · intro q q' hq
    apply Subtype.ext
    apply Prod.ext
    · exact hq
    · funext σ
      rw [q.2.2 σ (not_mono_of_lt hn σ),q'.2.2 σ (not_mono_of_lt hn σ)]
  · intro y
    refine ⟨⟨(y,fun _ => 0),fun σ => ?_,fun _ _ => rfl⟩,rfl⟩
    rw [c.deg _ ⟨n,by omega,σ,⟨y,rfl⟩⟩]
    simp [cob]
structure PostnikovTower (X: SSet.{u}) where
  P: ℕ → SSet.{u}
  base: P 0 ≅ Δ[0]
  A: ℕ → Type u
  inst: ∀ k,AddCommGroup (A k)
  rank: ∀ k,RatFin (A k)
  deg: ℕ → ℕ
  c: ∀ k,Cocycle (P k) (A k) (deg k)
  e: ∀ k,fullModel (P k) (c k).κ ≅ P (k + 1)
  p: ∀ k,X ⟶ P k
  comm: ∀ k,p (k + 1) ≫ (e k).inv ≫ fullProj (c k).κ = p k
  lift: ∀ n: ℕ,∃ K,(∀ k,K ≤ k → n < deg k + 1) ∧
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (p K)
theorem PostnikovTower.nonempty_principal {X: SSet.{u}} (T: PostnikovTower X) :
    Nonempty (PrincipalTower X) := by
  let := T.inst
  obtain ⟨r,hr⟩ := lim_section (fun k => (T.e k).inv ≫ fullProj (T.c k).κ) T.p T.comm
    fun n => by
      obtain ⟨K,hK,hl⟩ := T.lift n
      refine ⟨K,fun k hk => ?_,hl⟩
      have h1: Function.Bijective ((T.e k).inv.app (op ⦋n⦌)) :=
        (CategoryTheory.isIso_iff_bijective _).1 inferInstance
      exact (fullProj_bijective (T.c k) (hK k hk)).comp h1
  exact ⟨{ P := T.P,base := T.base,A := T.A,inst := T.inst,rank := T.rank,deg := T.deg
           tends := fun n => (T.lift n).imp fun K h => h.1
           c := T.c,e := T.e,r := r,re := hr }⟩
theorem main_of_postnikovTower (hK: KeyStatement.{u}) (hC: CoeffStatement.{u})
    (hB: BaseStatement.{u}) (X: SSet.{u}) [X.IsConnected] (T: PostnikovTower X) :
    ∃ Y: SSet.{u},Y.IsConnected ∧ (∀ n: ℕ,(Y.nonDegenerate n).Finite) ∧
      ((∃ f: X ⟶ Y,RationalEquivalence f) ∨ (∃ f: Y ⟶ X,RationalEquivalence f)) := by
  obtain ⟨T'⟩ := T.nonempty_principal
  exact main_of_principalTower hK hC hB X T'
end Tower
namespace Tower
open Helper3b
structure Stage (X: SSet.{u}) where
  P: SSet.{u}
  p: X ⟶ P
def Stage.Lifts {X: SSet.{u}} (s: Stage X) (m: ℕ) : Prop :=
  ∀ n ≤ m,HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι s.p
structure Next {X: SSet.{u}} (s t: Stage X) where
  A: Type u
  inst: AddCommGroup A
  rank: RatFin A
  deg: ℕ
  c: Cocycle s.P A deg
  e: fullModel s.P c.κ ≅ t.P
  comm: t.p ≫ e.inv ≫ fullProj c.κ = s.p
def R {X: SSet.{u}} (m: ℕ) (s t: Stage X) : Prop := ∃ N: Next s t,m ≤ N.deg
def Iter {α: Type*} (r: α → α → Prop) (L: ℕ) : α → α → Prop :=
  Nat.rec r (fun _ ih x y => ∃ z,r x z ∧ ih z y) L
theorem Iter.last {α: Type*} {r: α → α → Prop} {Q: α → Prop} (h: ∀ x y,r x y → Q x → Q y)
    (L: ℕ) : ∀ x y: α,Iter r L x y → Q x → Q y := by
  induction L with
  | zero => exact h
  | succ L ih =>
    rintro x y ⟨z,h1,h2⟩ hx
    exact ih z y h2 (h _ z h1 hx)
theorem concat {α: Type*} (r: ℕ → α → α → Prop) (a: ℕ → α) (L: ℕ → ℕ)
    (h: ∀ m,Iter (r m) (L m) (a m) (a (m + 1))) :
    ∃ (b: ℕ → α) (f: ℕ → ℕ) (d: ℕ → ℕ),b 0 = a 0 ∧ (∀ m,b (f m) = a m) ∧
      (∀ k,r (d k) (b k) (b (k + 1))) ∧ ∀ m k,f m ≤ k → m ≤ d k := by
  let S := {s: ℕ × ℕ × α // Iter (r s.1) s.2.1 s.2.2 (a (s.1 + 1))}
  let init: ℕ → S := fun m => ⟨(m,L m,a m),h m⟩
  have hnext: ∀ s: S,∃ t: S,r s.1.1 s.1.2.2 t.1.2.2 ∧
      ((s.1.2.1 = 0 ∧ t = init (s.1.1 + 1)) ∨
        (s.1.1 = t.1.1 ∧ s.1.2.1 = t.1.2.1 + 1)) := by
    rintro ⟨⟨m,n,x⟩,hs⟩
    cases n with
    | zero => exact ⟨init (m + 1),hs,Or.inl ⟨rfl,rfl⟩⟩
    | succ n =>
      obtain ⟨z,h1,h2⟩ := hs
      exact ⟨⟨(m,n,z),h2⟩,h1,Or.inr ⟨rfl,rfl⟩⟩
  choose nx hr hx using hnext
  let st: ℕ → S := fun k => Nat.rec (init 0) (fun _ s => nx s) k
  have hst: ∀ k,st (k + 1) = nx (st k) := fun _ => rfl
  have run: ∀ n k,(st k).1.2.1 = n → st (k + n + 1) = init ((st k).1.1 + 1) := by
    intro n
    induction n with
    | zero =>
      intro k hk
      rcases hx (st k) with h1 | h1
      · exact h1.2
      · exact absurd (hk.symm.trans h1.2) (by omega)
    | succ n ih =>
      intro k hk
      rcases hx (st k) with h1 | h1
      · exact absurd (hk.symm.trans h1.1) (by omega)
      · have h2: (st (k + 1)).1.2.1 = n := by
          have h3: (st k).1.2.1 = (st (k + 1)).1.2.1 + 1 := h1.2
          omega
        have h4: (st (k + 1)).1.1 = (st k).1.1 := h1.1.symm
        have h5 := ih (k + 1) h2
        rw [h4] at h5
        have e: k + (n + 1) + 1 = k + 1 + n + 1 := by omega
        rw [e]
        exact h5
  have mono: ∀ k k',k ≤ k' → (st k).1.1 ≤ (st k').1.1 := by
    intro k k' hk
    induction k',hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k' _ ih =>
      refine ih.trans ?_
      rcases hx (st k') with h1 | h1
      · have h2: (st (k' + 1)).1.1 = (st k').1.1 + 1 := congrArg (fun s: S => s.1.1) h1.2
        omega
      · exact h1.1.le
  let f: ℕ → ℕ := fun m => Nat.rec 0 (fun i k => k + L i + 1) m
  have hf: ∀ m,st (f m) = init m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have h1 := run (L m) (f m) (by rw [ih])
      rw [ih] at h1
      exact h1
  refine ⟨fun k => (st k).1.2.2,f,fun k => (st k).1.1,rfl,fun m => ?_,fun k => hr (st k),
    fun m k hk => ?_⟩
  · change (st (f m)).1.2.2 = a m
    rw [hf]
  · have h1 := mono _ _ hk
    rw [hf] at h1
    exact h1
def Horns {X P: SSet.{u}} (p: X ⟶ P) : Prop := ∀ (n: ℕ) (i: Fin (n + 2)),
  HasLiftingProperty (Λ[n + 1,i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι p
def Coskel (P: SSet.{u}) (n: ℕ) : Prop := ∀ (k: ℕ) (x y: P _⦋k + 1⦌),n ≤ k →
  (∀ i: Fin (k + 2),P.δ i x = P.δ i y) → x = y
structure Good {X: SSet.{u}} (m: ℕ) (s: Stage X) : Prop where
  model: Nonempty (Model s.P)
  horns: Horns s.p
  lifts: s.Lifts (m + 1)
  coskel: Coskel s.P (m + 1)
def RefineStatement (X: SSet.{u}) : Prop :=
  ∀ (m: ℕ) (s: Stage X),Good m s →
    ∃ (L: ℕ) (t: Stage X),Iter (R m) L s t ∧ Good (m + 1) t
theorem model_next (hK: KeyStatement.{u}) (hC: CoeffStatement.{u}) (hB: BaseStatement.{u})
    {X: SSet.{u}} (m: ℕ) (s t: Stage X) (h: R m s t) (hs: Nonempty (Model s.P)) :
    Nonempty (Model t.P) := by
  obtain ⟨N,-⟩ := h
  let := N.inst
  obtain ⟨M',-⟩ := step_iso _ N.e _ (step_principal hK hC hB s.P N.A N.rank N.deg N.c) hs.some
  exact ⟨M'⟩
theorem postnikovTower_of_refine {X: SSet.{u}} (p: X ⟶ Δ[0]) (hh: Horns p)
    (h0: Stage.Lifts ⟨Δ[0],p⟩ 1) (h: RefineStatement X) : Nonempty (PostnikovTower X) := by
  let G: ℕ → Type _ := fun m => {s: Stage X // Good m s}
  have hs: ∀ m (s: G m),∃ (t: G (m + 1)) (L: ℕ),Iter (R m) L s.1 t.1 := by
    intro m s
    obtain ⟨L,t,h1,h2⟩ := h m s.1 s.2
    exact ⟨⟨t,h2⟩,L,h1⟩
  choose nx L hL using hs
  have hM: Nonempty (Model (Δ[0] : SSet.{u})) :=
    ⟨⟨Δ[0],𝟙 _,fun n => inferInstance,fun n => by
      rw [SSet.homologyMap_id]; infer_instance,fun n x y hxy => hxy⟩⟩
  have hc: Coskel (Δ[0] : SSet.{u}) 1 := fun k x y _ _ =>
    SSet.stdSimplex.ext _ _ fun i => Subsingleton.elim (α := Fin 1) _ _
  let a: ∀ m,G m := fun m => Nat.rec ⟨⟨Δ[0],p⟩,hM,hh,h0,hc⟩ (fun m s => nx m s) m
  obtain ⟨b,f,d,hb0,hbf,hbr,hd⟩ := concat (fun m => R (X := X) m) (fun m => (a m).1)
    (fun m => L m (a m)) fun m => hL m (a m)
  choose N hN using hbr
  have hbase: (b 0).P = Δ[0] := congrArg Stage.P hb0
  exact ⟨{ P := fun k => (b k).P,base := eqToIso hbase,A := fun k => (N k).A
           inst := fun k => (N k).inst,rank := fun k => (N k).rank,deg := fun k => (N k).deg
           c := fun k => letI := (N k).inst; (N k).c
           e := fun k => letI := (N k).inst; (N k).e,p := fun k => (b k).p
           comm := fun k => (N k).comm
           lift := fun n => ⟨f n,fun k hk => Nat.lt_succ_of_le ((hd n k hk).trans (hN k)),by
             have h1 := (a n).2.lifts n (Nat.le_succ n)
             rw [← hbf n] at h1
             exact h1⟩ }⟩
end Tower
namespace Tower
open Helper3b
structure Same {X P: SSet.{u}} (p: X ⟶ P) {k: ℕ} (x y: X _⦋k + 1⦌) : Prop where
  img: p.app _ x = p.app _ y
  face: ∀ i: Fin (k + 2),X.δ i x = X.δ i y
theorem lift_transfer {X P' P: SSet.{u}} (p': X ⟶ P') (g: P' ⟶ P) {n: ℕ}
    (K: (Δ[n] : SSet.{u}).Subcomplex) (hK: HasLiftingProperty K.ι (p' ≫ g))
    (h: ∀ (x: X _⦋n⦌) (q: P' _⦋n⦌),g.app _ (p'.app _ x) = g.app _ q →
      K.ι ≫ SSet.yonedaEquiv.symm (p'.app _ x) = K.ι ≫ SSet.yonedaEquiv.symm q →
      ∃ x₁,p'.app _ x₁ = q ∧ K.ι ≫ SSet.yonedaEquiv.symm x₁ = K.ι ≫ SSet.yonedaEquiv.symm x) :
    HasLiftingProperty K.ι p' := by
  constructor
  intro f g' sq
  have sq2: CommSq f K.ι (p' ≫ g) (g' ≫ g) := ⟨by rw [← Category.assoc,sq.w,Category.assoc]⟩
  have hl := sq2.fac_left
  have hr := sq2.fac_right
  generalize sq2.lift = l at hl hr
  have e1: ∀ x: X _⦋n⦌,SSet.yonedaEquiv.symm (p'.app _ x) = SSet.yonedaEquiv.symm x ≫ p' :=
    fun x => by
      rw [Equiv.symm_apply_eq,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
  obtain ⟨x₁,h1,h2⟩ := h (SSet.yonedaEquiv l) (SSet.yonedaEquiv g') (by
      have h3 := congrArg SSet.yonedaEquiv hr
      exact h3) (by
      rw [e1,Equiv.symm_apply_apply,Equiv.symm_apply_apply,← Category.assoc,hl,sq.w])
  refine ⟨⟨⟨SSet.yonedaEquiv.symm x₁,?_,?_⟩⟩⟩
  · rw [h2,Equiv.symm_apply_apply,hl]
  · rw [← e1,h1,Equiv.symm_apply_apply]
section fibre
variable {P: SSet.{u}} {A: Type u} [AddCommGroup A] {k: ℕ} {κ: P _⦋k + 2⦌ → A}
theorem eqTop (q q': (fullModel P κ) _⦋k + 1⦌) (h1: q.1.1 = q'.1.1)
    (h2: q.1.2 (𝟙 _) = q'.1.2 (𝟙 _)) : q = q' := by
  refine Subtype.ext (Prod.ext h1 (funext fun σ => ?_))
  by_cases hσ: Mono σ
  · rw [SimplexCategory.eq_id_of_mono σ]
    exact h2
  · rw [q.2.2 σ hσ,q'.2.2 σ hσ]
theorem eqLow {n: ℕ} (hn: n < k + 1) (q q': (fullModel P κ) _⦋n⦌) (h1: q.1.1 = q'.1.1) :
    q = q' :=
  Subtype.ext (Prod.ext h1 (funext fun σ => by
    rw [q.2.2 σ (not_mono_of_lt hn σ),q'.2.2 σ (not_mono_of_lt hn σ)]))
theorem eqHigh {n: ℕ} (hn: k + 1 ≤ n) (q q': (fullModel P κ) _⦋n + 1⦌) (h1: q.1.1 = q'.1.1)
    (i: Fin (n + 2)) (h2: ∀ j,j ≠ i → (fullModel P κ).δ j q = (fullModel P κ).δ j q') :
    q = q' := by
  have hface: ∀ j,j ≠ i → ∀ τ: ⦋k + 1⦌ ⟶ ⦋n⦌,q.1.2 (τ ≫ SimplexCategory.δ j) =
      q'.1.2 (τ ≫ SimplexCategory.δ j) := fun j hj τ =>
    congrArg (fun z: (fullModel P κ) _⦋n⦌ => z.1.2 τ) (h2 j hj)
  refine Subtype.ext (Prod.ext h1 (funext fun σ => ?_))
  by_cases hσ: Mono σ
  swap
  · rw [q.2.2 σ hσ,q'.2.2 σ hσ]
  by_cases hr: ∃ j,j ≠ i ∧ ∀ x,σ.toOrderHom x ≠ j
  · obtain ⟨j,hj,hx⟩ := hr
    obtain ⟨τ,rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' σ j hx
    exact hface j hj τ
  · push Not at hr
    have hc: (Finset.univ.erase i) ⊆ Finset.univ.image σ.toOrderHom := fun j hj => by
      obtain ⟨x,hx⟩ := hr j (Finset.ne_of_mem_erase hj)
      exact Finset.mem_image.2 ⟨x,Finset.mem_univ _,hx⟩
    have hc1 := (Finset.card_le_card hc).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Finset.card_univ,
      Fintype.card_fin] at hc1
    have hc2: Fintype.card (Fin (⦋k + 1⦌.len + 1)) = k + 2 := Fintype.card_fin _
    obtain rfl: n = k + 1 := by
      have: n + 2 - 1 ≤ k + 2 := hc1.trans hc2.le
      omega
    have hi: ∀ x,σ.toOrderHom x ≠ i := by
      intro x hx
      have h3: (Finset.univ: Finset (Fin (k + 1 + 2))) ⊆ Finset.univ.image σ.toOrderHom := by
        intro j _
        by_cases hj: j = i
        · exact Finset.mem_image.2 ⟨x,Finset.mem_univ _,hx.trans hj.symm⟩
        · obtain ⟨y,hy⟩ := hr j hj
          exact Finset.mem_image.2 ⟨y,Finset.mem_univ _,hy⟩
      have h4 := (Finset.card_le_card h3).trans Finset.card_image_le
      rw [Finset.card_univ,Finset.card_univ,Fintype.card_fin] at h4
      have := h4.trans hc2.le
      omega
    obtain ⟨τ,hτ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' σ i hi
    have hτm: Mono τ := by
      rw [hτ] at hσ
      exact mono_of_mono τ (SimplexCategory.δ i)
    rw [SimplexCategory.eq_id_of_mono τ,Category.id_comp] at hτ
    subst hτ
    have h5: cob q.1.2 (𝟙 _) = cob q'.1.2 (𝟙 _) := by
      rw [q.2.1,q'.2.1,h1]
    simp only [cob,Category.comp_id] at h5
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h5
    have h6: ∀ j ∈ Finset.univ.erase i,
        (-1: ℤ) ^ (j: ℕ) • q.1.2 (SimplexCategory.δ j) =
          (-1: ℤ) ^ (j: ℕ) • q'.1.2 (SimplexCategory.δ j) := fun j hj => by
      have h7 := hface j (Finset.ne_of_mem_erase hj) (𝟙 _)
      rw [Category.id_comp] at h7
      rw [h7]
    rw [Finset.sum_congr rfl h6] at h5
    have h8 := congrArg (fun a => (-1: ℤ) ^ (i: ℕ) • a) (add_right_cancel h5)
    simp only [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul] at h8
    exact h8
variable {X: SSet.{u}} (p': X ⟶ fullModel P κ)
def Onto: Prop := ∀ (x: X _⦋k + 1⦌) (a: A),
  ∃ x₁,Same (p' ≫ fullProj κ) x x₁ ∧ (p'.app _ x₁).1.2 (𝟙 _) = a
theorem newLifts (hT: Onto p') (h: ∀ n ≤ k + 1,
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (p' ≫ fullProj κ)) :
    ∀ n ≤ k + 1,HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p' := by
  intro n hn
  refine lift_transfer p' (fullProj κ) _ (h n hn) fun x q hq _ => ?_
  rcases hn.lt_or_eq with hn | rfl
  · exact ⟨x,eqLow hn _ _ hq,rfl⟩
  · obtain ⟨x₁,h1,h2⟩ := hT x (q.1.2 (𝟙 _))
    refine ⟨x₁,eqTop _ _ (h1.img.symm.trans hq) h2,SSet.boundary.hom_ext fun i => ?_⟩
    rw [← Category.assoc,← Category.assoc,SSet.boundary.ι_ι,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm,SSet.stdSimplex.δ_comp_yonedaEquiv_symm,h1.face i]
theorem newHorns (hT: Onto p') (h: Horns (p' ≫ fullProj κ)) : Horns p' := by
  intro n i
  refine lift_transfer p' (fullProj κ) _ (h n i) fun x q hq hx => ?_
  rcases lt_trichotomy n k with hn | rfl | hn
  · exact ⟨x,eqLow (by omega) _ _ hq,rfl⟩
  · obtain ⟨x₁,h1,h2⟩ := hT x (q.1.2 (𝟙 _))
    refine ⟨x₁,eqTop _ _ (h1.img.symm.trans hq) h2,SSet.horn.hom_ext' fun j hj => ?_⟩
    rw [← Category.assoc,← Category.assoc,SSet.horn.ι_ι,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm,SSet.stdSimplex.δ_comp_yonedaEquiv_symm,h1.face j]
  · refine ⟨x,eqHigh (by omega) _ _ hq i fun j hj => ?_,rfl⟩
    have h3 := congrArg (fun z => SSet.horn.ι i j hj ≫ z) hx
    simp only [← Category.assoc,SSet.horn.ι_ι,SSet.stdSimplex.δ_comp_yonedaEquiv_symm] at h3
    exact SSet.yonedaEquiv.symm.injective h3
theorem newCoskel (h: Coskel P (k + 1)) : Coskel (fullModel P κ) (k + 1) := by
  intro j x y hj hxy
  refine eqHigh hj x y (h j _ _ hj fun i => ?_) 0 fun i _ => hxy i
  exact congrArg (fun z: (fullModel P κ) _⦋j⦌ => z.1.1) (hxy i)
end fibre
end Tower
namespace Tower
open Helper3b
section htp
variable {X: SSet.{u}}
theorem horn_le (n: ℕ) (i: Fin (n + 1)) : (Λ[n,i] : (Δ[n] : SSet.{u}).Subcomplex) ≤ ∂Δ[n] := by
  rw [SSet.horn_eq_iSup]
  exact iSup_le fun j => SSet.face_singleton_compl_le_boundary j.1
theorem dd {n: ℕ} (x: X _⦋n + 2⦌) (i j: Fin (n + 2)) (i' j': Fin (n + 3))
    (hi: (i': ℕ) = i) (hj: (j': ℕ) = j + 1) (h: (i: ℕ) ≤ j) :
    X.δ i (X.δ j' x) = X.δ j (X.δ i' x) := by
  obtain rfl: j' = j.succ := Fin.ext (by simpa using hj)
  obtain rfl: i' = i.castSucc := Fin.ext (by simpa using hi)
  exact ConcreteCategory.congr_hom
    (CategoryTheory.SimplicialObject.δ_comp_δ X (Fin.le_def.2 h)) x
def Htp {n: ℕ} (x x': X _⦋n + 1⦌) : Prop := ∃ ω: X _⦋n + 2⦌,X.δ 0 ω = x ∧ X.δ 1 ω = x' ∧
  ∀ i: Fin (n + 3),2 ≤ (i: ℕ) → X.δ i ω = X.δ i (X.σ 0 x)
theorem change_face [X.KanComplex] {n: ℕ} (w: X _⦋n + 2⦌) (x': X _⦋n + 1⦌)
    (h: Htp (X.δ 0 w) x') :
    ∃ w': X _⦋n + 2⦌,X.δ 0 w' = x' ∧ ∀ i: Fin (n + 3),i ≠ 0 → X.δ i w' = X.δ i w := by
  obtain ⟨ω,h0,h1,h2⟩ := h
  let W: X _⦋n + 3⦌ := X.σ 1 w
  have hW0: X.δ 0 W = X.σ 0 (X.δ 0 w) :=
    ConcreteCategory.congr_hom (CategoryTheory.SimplicialObject.δ_comp_σ_of_le X
      (i := (0: Fin (n + 3))) (j := (0: Fin (n + 2))) (Fin.zero_le _)) w
  have hW2: X.δ 2 W = w :=
    ConcreteCategory.congr_hom (CategoryTheory.SimplicialObject.δ_comp_σ_succ' X
      (i := (1: Fin (n + 3))) (j := (2: Fin (n + 4))) (Fin.ext (by simp))) w
  have hσ: X.δ 0 (X.σ 0 (X.δ 0 w)) = X.δ 0 w :=
    ConcreteCategory.congr_hom (CategoryTheory.SimplicialObject.δ_comp_σ_self' X
      (i := (0: Fin (n + 2))) (j := (0: Fin (n + 3))) rfl) (X.δ 0 w)
  have v2: ((2: Fin (n + 4)) : ℕ) = 2 := by simp
  let F: Fin (n + 4) → X _⦋n + 2⦌ := fun j => if j = 0 then ω else X.δ j W
  have hF0: F 0 = ω := if_pos rfl
  have hF: ∀ j,j ≠ 0 → F j = X.δ j W := fun j hj => if_neg hj
  have hc: SSet.horn.IsCompatible (i := (2: Fin (n + 4)))
      (fun j _ => SSet.yonedaEquiv.symm (F j)) := by
    rw [SSet.horn.isCompatible_iff]
    intro j k hj hk hjk
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm,SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    congr 1
    have hk0: k ≠ 0 := Fin.ne_zero_of_lt hjk
    have hk1: (k: ℕ) = (k.pred hk0: ℕ) + 1 := by
      rw [Fin.val_pred]
      have: (k: ℕ) ≠ 0 := fun h => hk0 (Fin.ext h)
      omega
    have hk2: (k: ℕ) ≠ 2 := fun h => hk (Fin.ext (h.trans v2.symm))
    rw [hF k hk0]
    by_cases hj0: j = 0
    · subst hj0
      rw [hF0]
      have h3 := dd W 0 (k.pred hk0) 0 k rfl hk1 (Nat.zero_le _)
      refine Eq.trans ?_ (h3.symm.trans (congrArg (fun a => X.δ a (X.δ k W)) (Fin.ext rfl)))
      rw [hW0]
      by_cases hk3: k.pred hk0 = 0
      · rw [hk3,h0,hσ]
      · refine h2 _ ?_
        have: (k.pred hk0: ℕ) ≠ 0 := fun h => hk3 (Fin.ext h)
        omega
    · rw [hF j hj0]
      refine (dd W _ _ j k rfl hk1 ?_).symm
      have h4: (j: ℕ) < k := hjk
      change (j: ℕ) ≤ _
      omega
  obtain ⟨φ,hφ⟩ := hc.exists_lift_of_kanComplex
  let Ω: X _⦋n + 3⦌ := SSet.yonedaEquiv φ
  have hΩ: ∀ j,j ≠ 2 → X.δ j Ω = F j := fun j hj => by
    have h3 := congrArg SSet.yonedaEquiv (hφ j hj)
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp,Equiv.apply_symm_apply] at h3
    exact h3
  have v1: ((1: Fin (n + 4)) : ℕ) = 1 := by simp
  have v2': ((2: Fin (n + 3)) : ℕ) = 2 := by simp
  have v1': ((1: Fin (n + 3)) : ℕ) = 1 := by simp
  refine ⟨X.δ 2 Ω,?_,fun i hi => ?_⟩
  · rw [dd Ω 0 1 0 2 rfl (by rw [v2,v1']) (Nat.zero_le _),
      hΩ 0 (fun h => by have := congrArg Fin.val h; rw [v2] at this; simp at this),hF0,h1]
  · have hi0: (i: ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    refine Eq.trans ?_ (congrArg (X.δ i) hW2)
    by_cases hi1: i = 1
    · subst hi1
      have h12: (1: Fin (n + 4)) ≠ 2 := fun h => by
        have := congrArg Fin.val h
        omega
      have h10: (1: Fin (n + 4)) ≠ 0 := fun h => by
        have := congrArg Fin.val h
        simp at this
      rw [dd Ω 1 1 1 2 (by rw [v1,v1']) (by rw [v2,v1']) le_rfl,hΩ 1 h12,hF 1 h10,
        dd W 1 1 1 2 (by rw [v1,v1']) (by rw [v2,v1']) le_rfl]
    · have hi2: 2 ≤ (i: ℕ) := by
        have: (i: ℕ) ≠ 1 := fun h => hi1 (Fin.ext (by rw [h,v1']))
        omega
      have h3: i.succ ≠ 2 := fun h => by
        have := congrArg Fin.val h
        rw [v2,Fin.val_succ] at this
        omega
      rw [← dd Ω 2 i 2 i.succ (by rw [v2,v2']) (Fin.val_succ i) (by rw [v2']; exact hi2),
        hΩ _ h3,hF _ (Fin.succ_ne_zero i),
        dd W 2 i 2 i.succ (by rw [v2,v2']) (Fin.val_succ i) (by rw [v2']; exact hi2)]
theorem lifts_succ [X.KanComplex] {P: SSet.{u}} (p: X ⟶ P) (m: ℕ) (hh: Horns p)
    (hc: Coskel P (m + 1)) (h: ∀ x x': X _⦋m + 1⦌,Same p x x' → Htp x x') :
    HasLiftingProperty (∂Δ[m + 2] : (Δ[m + 2] : SSet.{u}).Subcomplex).ι p := by
  constructor
  intro f g sq
  have hpδ: ∀ (n: ℕ) (i: Fin (n + 2)) (x: X _⦋n + 1⦌),p.app _ (X.δ i x) = P.δ i (p.app _ x) :=
    fun n i x => ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ i).op) x
  let α: Fin (m + 3) → X _⦋m + 1⦌ := fun i => SSet.yonedaEquiv (SSet.boundary.ι i ≫ f)
  have hα: ∀ i,p.app _ (α i) = P.δ i (SSet.yonedaEquiv g) := fun i => by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp,← SSet.boundary.ι_ι,Category.assoc,← sq.w]
    rfl
  let f': (Λ[m + 2,0] : SSet.{u}) ⟶ X :=
    SSet.Subcomplex.homOfLE (horn_le (m + 2) 0) ≫ f
  have sq': CommSq f' (Λ[m + 2,0] : (Δ[m + 2] : SSet.{u}).Subcomplex).ι p g := ⟨by
    rw [Category.assoc,sq.w,← Category.assoc]
    rfl⟩
  have := hh (m + 1) 0
  have hl := sq'.fac_left
  have hr := sq'.fac_right
  generalize sq'.lift = l at hl hr
  let w := SSet.yonedaEquiv l
  have hw: ∀ i,i ≠ 0 → X.δ i w = α i := fun i hi => by
    change X.δ i (SSet.yonedaEquiv l) = _
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp,← SSet.horn.ι_ι 0 i hi,Category.assoc,hl,
      ← Category.assoc]
    refine congrArg (fun z => SSet.yonedaEquiv (z ≫ f)) ?_
    rw [← cancel_mono (∂Δ[m + 2] : (Δ[m + 2] : SSet.{u}).Subcomplex).ι,Category.assoc,
      SSet.boundary.ι_ι]
    exact SSet.horn.ι_ι 0 i hi
  have hsame: Same p (X.δ 0 w) (α 0) := by
    refine ⟨?_,fun i => ?_⟩
    · rw [hα,hpδ]
      congr 1
      exact congrArg SSet.yonedaEquiv hr
    · rw [← dd w 0 i 0 i.succ rfl (Fin.val_succ i) (Nat.zero_le _),hw _ (Fin.succ_ne_zero i)]
      change X.δ 0 (SSet.yonedaEquiv _) = X.δ i (SSet.yonedaEquiv _)
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp,← SSet.stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc,← Category.assoc]
      refine congrArg (fun z => SSet.yonedaEquiv (z ≫ f)) ?_
      rw [← cancel_mono (∂Δ[m + 2] : (Δ[m + 2] : SSet.{u}).Subcomplex).ι,Category.assoc,
        Category.assoc,SSet.boundary.ι_ι,SSet.boundary.ι_ι]
      exact SSet.stdSimplex.δ_comp_δ (Fin.zero_le i)
  obtain ⟨w',h0,h1⟩ := change_face w (α 0) (h _ _ hsame)
  have hw': ∀ i,X.δ i w' = α i := fun i => by
    by_cases hi: i = 0
    · rw [hi,h0]
    · rw [h1 i hi,hw i hi]
  refine ⟨⟨⟨SSet.yonedaEquiv.symm w',SSet.boundary.hom_ext fun i => ?_,?_⟩⟩⟩
  · rw [← Category.assoc,SSet.boundary.ι_ι,SSet.stdSimplex.δ_comp_yonedaEquiv_symm,hw',
      Equiv.symm_apply_apply]
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
    exact hc (m + 1) _ _ le_rfl fun i => by rw [← hpδ,hw',hα]
end htp
end Tower
namespace Tower
open Helper3b
theorem coeffStatement: CoeffStatement.{u} := fun Y A _ B hB k c =>
  Helper2c.theta k A B hB Y c.κ
theorem baseStatement: BaseStatement.{u} := fun _ _ f _ hf _ _ _ c =>
  Helper1c.baseChange c.κ f hf c.deg c.closed
theorem keyStatement: KeyStatement.{u} := fun Y _ _ _ c _ e he R hR =>
  Helper3b.incl_rationalEquivalence
    (fun L K ε d h1 h2 h3 h4 h5 h6 => Helper1b.augmented_iso L K ε d h1 h2 h3 h4 h5 h6)
    (fun π hπ H hH hne => Helper2b.cubes_exact π hπ H hH hne)
    e he (realCoord e) (fun _ _ => rfl) Y c.κ R hR
theorem main_of_tower_exists (X: SSet.{u}) [X.IsConnected] (T: PostnikovTower X) :
    ∃ Y: SSet.{u},Y.IsConnected ∧ (∀ n: ℕ,(Y.nonDegenerate n).Finite) ∧
      ((∃ f: X ⟶ Y,RationalEquivalence f) ∨ (∃ f: Y ⟶ X,RationalEquivalence f)) :=
  main_of_postnikovTower keyStatement coeffStatement baseStatement X T
end Tower
namespace Helper1d
def cob {A: Type*} [AddCommGroup A] {n: SimplexCategory} {k: ℕ} (a: (⦋k⦌ ⟶ n) → A) :
    (⦋k + 1⦌ ⟶ n) → A :=
  fun σ => ∑ i: Fin (k + 2),(-1: ℤ) ^ (i: ℕ) • a (SimplexCategory.δ i ≫ σ)
theorem cob_pull {A: Type*} [AddCommGroup A] {n p: SimplexCategory} {k: ℕ}
    (θ: p ⟶ n) (a: (⦋k⦌ ⟶ n) → A) (σ: ⦋k + 1⦌ ⟶ p) :
    cob (fun τ => a (τ ≫ θ)) σ = cob a (σ ≫ θ) := by
  simp [cob]
theorem cob_cob {A: Type*} [AddCommGroup A] {n: SimplexCategory} {k: ℕ}
    (a: (⦋k⦌ ⟶ n) → A) (σ: ⦋k + 2⦌ ⟶ n) : cob (cob a) σ = 0 := by
  simp only [cob,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm,← Finset.sum_product']
  let P := Fin (k + 2) × Fin (k + 3)
  let S: Finset P := Finset.univ.filter fun ij => (ij.2: ℕ) ≤ (ij.1: ℕ)
  rw [Finset.univ_product_univ,← Finset.sum_add_sum_compl S,← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ: ∀ ij: P,ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)),ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S,φ,Finset.compl_filter,Finset.mem_filter_univ,Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    lia
  · rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congr_arg Prod.snd h,
      by simpa [φ,Fin.castSucc_castLT] using! congr_arg Fin.castSucc (congr_arg Prod.fst h)⟩
  · rintro ⟨i',j'⟩ hij'
    simp_rw [S,Finset.compl_filter,Finset.mem_filter_univ,not_le] at hij'
    refine ⟨(j'.pred <| ?_,Fin.castSucc i'),?_,?_⟩
    · rintro rfl
      simp only [Fin.val_zero,not_lt_zero] at hij'
    · simpa [S] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ,Fin.castLT_castSucc,Fin.succ_pred]
  · rintro ⟨i,j⟩ hij
    have h1: j ≤ Fin.castSucc i := by simpa [S] using! hij
    have h2 := SimplexCategory.δ_comp_δ'' h1
    dsimp only [φ]
    rw [← Category.assoc,← Category.assoc,h2,← neg_smul]
    congr 1
    simp only [Fin.val_succ,Fin.val_castLT,pow_succ]
    ring
theorem cob_normalized {A: Type*} [AddCommGroup A] {n: SimplexCategory} {k: ℕ}
    (a: (⦋k⦌ ⟶ n) → A) (ha: ∀ σ,¬ Mono σ → a σ = 0) (σ: ⦋k + 1⦌ ⟶ n) (hσ: ¬ Mono σ) :
    cob a σ = 0 := by
  rw [SimplexCategory.mono_iff_injective] at hσ
  obtain ⟨i,τ,rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective σ hσ
  simp only [cob]
  rw [Finset.sum_eq_add i.castSucc i.succ (ne_of_lt (Fin.castSucc_lt_succ (i := i)))]
  · rw [← Category.assoc,← Category.assoc,SimplexCategory.δ_comp_σ_self,
      SimplexCategory.δ_comp_σ_succ]
    simp [pow_succ]
  · rintro j - ⟨h1,h2⟩
    rw [ha,smul_zero]
    intro hm
    rw [SimplexCategory.mono_iff_injective] at hm
    obtain ⟨p,hp⟩ := Fin.exists_succAbove_eq h1.symm
    obtain ⟨q,hq⟩ := Fin.exists_succAbove_eq h2.symm
    have h3: p = q := by
      apply hm
      change τ.toOrderHom (i.predAbove (j.succAbove p)) = τ.toOrderHom (i.predAbove (j.succAbove q))
      rw [hp,hq]
      simp
    subst h3
    rw [hp] at hq
    exact (ne_of_lt (Fin.castSucc_lt_succ (i := i))) hq
  · simp
  · simp
section models
variable {B: Type u} [AddCommGroup B] {k: ℕ} (Y: SSet.{u}) (κ: Y _⦋k + 2⦌ → B)
def fullModel: SSet.{u} where
  obj n := {q: Y.obj n × ((⦋k + 1⦌ ⟶ n.unop) → B) //
    (∀ σ,cob q.2 σ = κ (Y.map σ.op q.1)) ∧ ∀ σ,¬ Mono σ → q.2 σ = 0}
  map θ := TypeCat.ofHom fun q => ⟨(Y.map θ q.1.1,fun σ => q.1.2 (σ ≫ θ.unop)),
    fun σ => by
      rw [cob_pull,q.2.1]
      simp,fun σ hσ => q.2.2 _ fun hm => hσ (mono_of_mono σ θ.unop)⟩
  map_id n := by
    ext q <;> simp
  map_comp θ θ' := by
    ext q <;> simp
end models
structure Cocycle (P: SSet.{u}) (A: Type u) [AddCommGroup A] (k: ℕ) where
  κ: P _⦋k + 2⦌ → A
  deg: ∀ y ∈ P.degenerate (k + 2),κ y = 0
  closed: ∀ (n: ℕ) (x: P _⦋n⦌) σ,cob (fun τ: ⦋k + 2⦌ ⟶ ⦋n⦌ => κ (P.map τ.op x)) σ = 0
def fullProj {P: SSet.{u}} {A: Type u} [AddCommGroup A] {k: ℕ} (κ: P _⦋k + 2⦌ → A) :
    fullModel P κ ⟶ P where
  app n := TypeCat.ofHom fun q => q.1.1
  naturality n p θ := by
    ext q
    rfl
section Free
theorem free_submodule_finsupp {ι: Type*} (N: Submodule ℤ (ι →₀ ℤ)) : Module.Free ℤ N := by
  obtain ⟨hlin,hwf⟩ := exists_wellOrder ι
  let I: ι → Submodule ℤ ℤ := fun i =>
    (N ⊓ Finsupp.supported ℤ ℤ (Set.Iic i)).map (Finsupp.lapply i)
  have hb: ∀ i,∃ b ∈ N,(∀ j,i < j → b j = 0) ∧
      ∀ x ∈ N,(∀ j,i < j → x j = 0) → ∃ c: ℤ,x i = c * b i := by
    intro i
    have hI := (IsPrincipalIdealRing.principal (I i)).principal
    obtain ⟨a,ha⟩ := hI
    have h1: a ∈ I i := by
      rw [ha]
      exact Submodule.mem_span_singleton_self a
    obtain ⟨b,⟨h2,h3⟩,h4⟩ := h1
    refine ⟨b,h2,fun j hj => ?_,fun x hx hx' => ?_⟩
    · by_contra h
      exact absurd (h3 (Finsupp.mem_support_iff.2 h)) (not_le.2 hj)
    · have h5: x i ∈ I i := by
        refine ⟨x,⟨hx,fun j hj => ?_⟩,rfl⟩
        by_contra h
        exact Finsupp.mem_support_iff.1 hj (hx' j (not_le.1 h))
      rw [ha,Submodule.mem_span_singleton] at h5
      obtain ⟨c,hc⟩ := h5
      refine ⟨c,?_⟩
      rw [← hc,← h4]
      rfl
  choose b hbN hb0 hbg using hb
  let v: {i // b i i ≠ 0} → N := fun i => ⟨b i.1,hbN i.1⟩
  have hli: LinearIndependent ℤ v := by
    rw [linearIndependent_iff]
    intro l hl
    by_contra hne
    have hs: l.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
    let m := l.support.max' hs
    have hm: m ∈ l.support := l.support.max'_mem hs
    have h1 := congrArg (fun z: N => z.1 m.1) hl
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,Submodule.coe_sum,
      Submodule.coe_smul,Finsupp.coe_finset_sum,Finset.sum_apply,Finsupp.smul_apply,
      ZeroMemClass.coe_zero,Finsupp.coe_zero,Pi.zero_apply] at h1
    rw [Finset.sum_eq_single m] at h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Finsupp.mem_support_iff.1 hm h2
      · exact m.2 h2
    · intro j hj hjm
      have h2: j.1 < m.1 := lt_of_le_of_ne (l.support.le_max' j hj) fun h => hjm (Subtype.ext h)
      change l j • b j.1 m.1 = 0
      rw [hb0 j.1 m.1 h2,smul_zero]
    · intro h
      exact absurd hm h
  have hsp: ∀ i,∀ x: N,(∀ j,i < j → x.1 j = 0) → x ∈ Submodule.span ℤ (Set.range v) := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      intro x hx
      have key: ∀ y: N,(∀ j,i ≤ j → y.1 j = 0) → y ∈ Submodule.span ℤ (Set.range v) := by
        intro y hy
        by_cases h0: y.1.support.Nonempty
        · let m := y.1.support.max' h0
          have hm: m ∈ y.1.support := y.1.support.max'_mem h0
          refine ih m ?_ y fun j hj => ?_
          · by_contra h
            exact Finsupp.mem_support_iff.1 hm (hy m (not_lt.1 h))
          · by_contra h
            exact absurd (y.1.support.le_max' j (Finsupp.mem_support_iff.2 h)) (not_le.2 hj)
        · have h1: y = 0 := Subtype.ext
            (Finsupp.support_eq_empty.1 (Finset.not_nonempty_iff_eq_empty.1 h0))
          rw [h1]
          exact Submodule.zero_mem _
      obtain ⟨c,hc⟩ := hbg i x.1 x.2 hx
      by_cases h0: b i i = 0
      · refine key x fun j hj => ?_
        rcases hj.eq_or_lt with rfl | hj
        · rw [hc,h0,mul_zero]
        · exact hx j hj
      · have h1: x = (x - c • v ⟨i,h0⟩) + c • v ⟨i,h0⟩ := (sub_add_cancel _ _).symm
        rw [h1]
        refine Submodule.add_mem _ (key _ fun j hj => ?_)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩))
        change x.1 j - c * b i j = 0
        rcases hj.eq_or_lt with rfl | hj
        · rw [hc,sub_self]
        · rw [hx j hj,hb0 i j hj,mul_zero,sub_zero]
  refine Module.Free.of_basis (Module.Basis.mk hli fun x _ => ?_)
  by_cases h0: x.1.support.Nonempty
  · refine hsp (x.1.support.max' h0) x fun j hj => ?_
    by_contra h
    exact absurd (x.1.support.le_max' j (Finsupp.mem_support_iff.2 h)) (not_le.2 hj)
  · have h1: x = 0 := Subtype.ext
      (Finsupp.support_eq_empty.1 (Finset.not_nonempty_iff_eq_empty.1 h0))
    rw [h1]
    exact Submodule.zero_mem _
theorem free_submodule {M: Type*} [AddCommGroup M] [Module.Free ℤ M] (N: Submodule ℤ M) :
    Module.Free ℤ N := by
  let e := (Module.Free.chooseBasis ℤ M).repr
  have h := free_submodule_finsupp (N.map e.toLinearMap)
  exact Module.Free.of_equiv (e.submoduleMap N).symm
theorem exists_extend_ker {M F Q: Type*} [AddCommGroup M] [AddCommGroup F] [AddCommGroup Q]
    [Module.Free ℤ F] (φ: M →ₗ[ℤ] F) (g: LinearMap.ker φ →ₗ[ℤ] Q) :
    ∃ G: M →ₗ[ℤ] Q,∀ z: LinearMap.ker φ,G z.1 = g z := by
  have h1 := free_submodule (LinearMap.range φ)
  obtain ⟨s,hs⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective φ.range_rangeRestrict
  have h2: ∀ x,φ (s (φ.rangeRestrict x)) = φ x := fun x =>
    congrArg Subtype.val (LinearMap.congr_fun hs (φ.rangeRestrict x))
  let r: M →ₗ[ℤ] LinearMap.ker φ :=
    LinearMap.codRestrict _ (LinearMap.id - s ∘ₗ φ.rangeRestrict) fun x => by
      rw [LinearMap.mem_ker]
      change φ (x - s (φ.rangeRestrict x)) = 0
      rw [map_sub,h2,sub_self]
  refine ⟨g ∘ₗ r,fun z => congrArg g (Subtype.ext ?_)⟩
  change z.1 - s (φ.rangeRestrict z.1) = z.1
  have h3: φ.rangeRestrict z.1 = 0 := Subtype.ext z.2
  rw [h3,map_zero,sub_zero]
end Free
section Cone
theorem map_mem_degenerate (X: SSet.{u}) {n m: ℕ} (τ: ⦋n⦌ ⟶ ⦋m⦌) (hτ: ¬ Mono τ) (y: X _⦋m⦌) :
    X.map τ.op y ∈ X.degenerate n := by
  rw [SimplexCategory.mono_iff_injective] at hτ
  cases n with
  | zero => exact absurd (fun a b _ => Subsingleton.elim (α := Fin 1) a b) hτ
  | succ n =>
    obtain ⟨i,τ',rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective τ hτ
    rw [op_comp,Functor.map_comp]
    exact X.σ_mem_degenerate i (X.map τ'.op y)
abbrev Ch (X: SSet.{u}) (n: ℕ) : Type u := X _⦋n⦌ →₀ ℤ
noncomputable def bdry (X: SSet.{u}) (n: ℕ) : Ch X (n + 1) →ₗ[ℤ] Ch X n :=
  Finsupp.linearCombination ℤ fun x =>
    ∑ i: Fin (n + 2),(-1: ℤ) ^ (i: ℕ) • Finsupp.single (X.δ i x) 1
theorem bdry_single (X: SSet.{u}) (n: ℕ) (x: X _⦋n + 1⦌) :
    bdry X n (Finsupp.single x 1) =
      ∑ i: Fin (n + 2),(-1: ℤ) ^ (i: ℕ) • Finsupp.single (X.δ i x) 1 := by
  rw [bdry,Finsupp.linearCombination_single,one_smul]
theorem map_bdry_single {X: SSet.{u}} {n: ℕ} {Q: Type*} [AddCommGroup Q] (g: Ch X n →ₗ[ℤ] Q)
    {m: SimplexCategory} (σ: ⦋n + 1⦌ ⟶ m) (x: X.obj (op m)) :
    g (bdry X n (Finsupp.single (X.map σ.op x) 1)) =
      cob (fun τ: ⦋n⦌ ⟶ m => g (Finsupp.single (X.map τ.op x) 1)) σ := by
  rw [bdry_single,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h: X.δ i (X.map σ.op x) = X.map (SimplexCategory.δ i ≫ σ).op x := by
    rw [op_comp,Functor.map_comp]
    rfl
  rw [map_zsmul,h]
theorem bdry_bdry (X: SSet.{u}) (n: ℕ) (c: Ch X (n + 2)) : bdry X n (bdry X (n + 1) c) = 0 := by
  suffices h: bdry X n ∘ₗ bdry X (n + 1) = 0 from LinearMap.congr_fun h c
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  change bdry X n (bdry X (n + 1) (Finsupp.single x 1)) = 0
  have h1 := map_bdry_single (bdry X n) (𝟙 ⦋n + 2⦌) x
  have h2: (fun τ: ⦋n + 1⦌ ⟶ ⦋n + 2⦌ => bdry X n (Finsupp.single (X.map τ.op x) 1)) =
      cob (fun τ: ⦋n⦌ ⟶ ⦋n + 2⦌ => (Finsupp.single (X.map τ.op x) 1: Ch X n)) :=
    funext fun τ => map_bdry_single LinearMap.id τ x
  rw [h2,cob_cob] at h1
  simpa using h1
def degC (X: SSet.{u}) (n: ℕ) : Submodule ℤ (Ch X n) := Finsupp.supported ℤ ℤ (X.degenerate n)
theorem single_mem_degC {X: SSet.{u}} {n: ℕ} {x: X _⦋n⦌} (hx: x ∈ X.degenerate n) :
    (Finsupp.single x 1: Ch X n) ∈ degC X n :=
  Finsupp.single_mem_supported ℤ 1 hx
noncomputable def ndProj (X: SSet.{u}) (n: ℕ) : Ch X n →ₗ[ℤ] ((X.degenerate n)ᶜ: Set (X _⦋n⦌)) →₀ ℤ :=
  Finsupp.lsubtypeDomain _
theorem ndProj_eq_zero (X: SSet.{u}) (n: ℕ) (c: Ch X n) : ndProj X n c = 0 ↔ c ∈ degC X n := by
  constructor
  · intro h x hx
    by_contra hd
    exact Finsupp.mem_support_iff.1 hx (DFunLike.congr_fun h ⟨x,hd⟩)
  · intro h
    refine Finsupp.ext fun x => ?_
    by_contra hx
    exact x.2 (h (Finsupp.mem_support_iff.2 hx))
theorem bdry_degC (X: SSet.{u}) (n: ℕ) {c: Ch X (n + 1)} (hc: c ∈ degC X (n + 1)) :
    bdry X n c ∈ degC X n := by
  have h: degC X (n + 1) ≤ (degC X n).comap (bdry X n) := by
    rw [degC,Finsupp.supported_eq_span_single,Submodule.span_le]
    rintro _ ⟨x,⟨m,hm,σ,⟨y,rfl⟩⟩,rfl⟩
    change bdry X n (Finsupp.single (X.map σ.op y) 1) ∈ degC X n
    rw [← ndProj_eq_zero,map_bdry_single (ndProj X n) σ y]
    refine cob_normalized _ (fun τ hτ => ?_) σ fun h => ?_
    · rw [ndProj_eq_zero]
      exact single_mem_degC (map_mem_degenerate X τ hτ y)
    · have := SimplexCategory.le_of_mono σ
      omega
  exact h hc
variable {X P: SSet.{u}} (p: X ⟶ P)
noncomputable def push (n: ℕ) : Ch X n →ₗ[ℤ] Ch P n := Finsupp.lmapDomain ℤ ℤ (p.app (op ⦋n⦌))
theorem push_single (n: ℕ) (x: X _⦋n⦌) :
    push p n (Finsupp.single x 1) = Finsupp.single (p.app _ x) 1 :=
  Finsupp.mapDomain_single
theorem push_bdry (n: ℕ) (c: Ch X (n + 1)) : push p n (bdry X n c) = bdry P n (push p (n + 1) c) := by
  suffices h: push p n ∘ₗ bdry X n = bdry P n ∘ₗ push p (n + 1) from LinearMap.congr_fun h c
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  change push p n (bdry X n (Finsupp.single x 1)) = bdry P n (push p (n + 1) (Finsupp.single x 1))
  rw [push_single,bdry_single,bdry_single,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,push_single]
  have h: p.app _ (X.δ i x) = P.δ i (p.app _ x) :=
    ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ i).op) x
  rw [h]
theorem push_degC (n: ℕ) {c: Ch X n} (hc: c ∈ degC X n) : push p n c ∈ degC P n := by
  have h: degC X n ≤ (degC P n).comap (push p n) := by
    rw [degC,Finsupp.supported_eq_span_single,Submodule.span_le]
    rintro _ ⟨x,⟨m,hm,σ,⟨y,rfl⟩⟩,rfl⟩
    change push p n (Finsupp.single (X.map σ.op y) 1) ∈ degC P n
    rw [push_single]
    refine single_mem_degC ⟨m,hm,σ,⟨p.app _ y,?_⟩⟩
    exact (ConcreteCategory.congr_hom (p.naturality σ.op) y).symm
  exact h hc
abbrev Cone (_: X ⟶ P) (n: ℕ) : Type u := Ch P (n + 1) × Ch X n
noncomputable def coneD (n: ℕ) : Cone p (n + 1) →ₗ[ℤ] Cone p n :=
  LinearMap.prod ((bdry P (n + 1)).coprod (push p (n + 1))) (-(bdry X n ∘ₗ LinearMap.snd ℤ _ _))
theorem coneD_apply (n: ℕ) (c: Cone p (n + 1)) :
    coneD p n c = (bdry P (n + 1) c.1 + push p (n + 1) c.2,- bdry X n c.2) := rfl
theorem coneD_coneD (n: ℕ) (c: Cone p (n + 2)) : coneD p n (coneD p (n + 1) c) = 0 := by
  rw [coneD_apply,coneD_apply]
  refine Prod.ext ?_ ?_
  · change bdry P (n + 1) (bdry P (n + 2) c.1 + push p (n + 2) c.2) +
      push p (n + 1) (- bdry X (n + 1) c.2) = 0
    rw [map_add,bdry_bdry,map_neg,push_bdry,zero_add,add_neg_cancel]
  · change - bdry X n (- bdry X (n + 1) c.2) = 0
    rw [map_neg,bdry_bdry,neg_zero,neg_zero]
noncomputable def degCone (n: ℕ) : Submodule ℤ (Cone p n) := (degC P (n + 1)).prod (degC X n)
theorem coneD_degCone (n: ℕ) {c: Cone p (n + 1)} (hc: c ∈ degCone p (n + 1)) :
    coneD p n c ∈ degCone p n :=
  ⟨Submodule.add_mem _ (bdry_degC P (n + 1) hc.1) (push_degC p (n + 1) hc.2),
    Submodule.neg_mem _ (bdry_degC X n hc.2)⟩
noncomputable def relZ (k: ℕ) : Submodule ℤ (Cone p (k + 1)) := (degCone p k).comap (coneD p k)
noncomputable def relB (k: ℕ) : Submodule ℤ (Cone p (k + 1)) :=
  LinearMap.range (coneD p (k + 1)) ⊔ degCone p (k + 1)
theorem relB_le_relZ (k: ℕ) : relB p k ≤ relZ p k := by
  refine sup_le ?_ fun c hc => coneD_degCone p k hc
  rintro _ ⟨c,rfl⟩
  change coneD p k (coneD p (k + 1) c) ∈ degCone p k
  rw [coneD_coneD]
  exact Submodule.zero_mem _
abbrev relA (k: ℕ) : Type u := relZ p k ⧸ (relB p k).comap (relZ p k).subtype
noncomputable def relMk (k: ℕ) : relZ p k →ₗ[ℤ] relA p k := Submodule.mkQ _
theorem exists_relCls (k: ℕ) :
    ∃ G: Cone p (k + 1) →ₗ[ℤ] relA p k,∀ z: relZ p k,G z.1 = relMk p k z := by
  let φ := ((ndProj P (k + 1)).prodMap (ndProj X k)) ∘ₗ coneD p k
  have h1: LinearMap.ker φ = relZ p k := by
    ext c
    rw [LinearMap.mem_ker]
    change (ndProj P (k + 1) (coneD p k c).1,ndProj X k (coneD p k c).2) = 0 ↔ _
    rw [Prod.mk_eq_zero,ndProj_eq_zero,ndProj_eq_zero]
    rfl
  obtain ⟨G,hG⟩ := exists_extend_ker φ (relMk p k ∘ₗ (LinearEquiv.ofEq _ _ h1).toLinearMap)
  exact ⟨G,fun z => hG ⟨z.1,h1.symm ▸ z.2⟩⟩
noncomputable def relCls (k: ℕ) : Cone p (k + 1) →ₗ[ℤ] relA p k := (exists_relCls p k).choose
theorem relCls_cycle (k: ℕ) (z: relZ p k) : relCls p k z.1 = relMk p k z :=
  (exists_relCls p k).choose_spec z
theorem relMk_surjective (k: ℕ) : Function.Surjective (relMk p k) := Submodule.mkQ_surjective _
theorem relMk_eq_zero_iff (k: ℕ) (z: relZ p k) : relMk p k z = 0 ↔ z.1 ∈ relB p k :=
  Submodule.Quotient.mk_eq_zero _
theorem relCls_eq_zero {k: ℕ} {c: Cone p (k + 1)} (hc: c ∈ relB p k) : relCls p k c = 0 :=
  (relCls_cycle p k ⟨c,relB_le_relZ p k hc⟩).trans ((relMk_eq_zero_iff p k _).2 hc)
theorem relCls_coneD (k: ℕ) (c: Cone p (k + 2)) : relCls p k (coneD p (k + 1) c) = 0 :=
  relCls_eq_zero p (Submodule.mem_sup_left ⟨c,rfl⟩)
noncomputable def relκ (k: ℕ) (y: P _⦋k + 2⦌) : relA p k := relCls p k (Finsupp.single y 1,0)
noncomputable def relb (k: ℕ) (x: X _⦋k + 1⦌) : relA p k := relCls p k (0,Finsupp.single x 1)
theorem cob_relκ (k: ℕ) {n: SimplexCategory} (y: P.obj (op n)) (σ: ⦋k + 3⦌ ⟶ n) :
    cob (fun τ: ⦋k + 2⦌ ⟶ n => relκ p k (P.map τ.op y)) σ = 0 := by
  have h := map_bdry_single (relCls p k ∘ₗ LinearMap.inl ℤ _ _) σ y
  refine Eq.trans h.symm ?_
  have h2 := relCls_coneD p k (Finsupp.single (P.map σ.op y) 1,0)
  rw [coneD_apply] at h2
  simpa using h2
theorem cob_relb (k: ℕ) {n: SimplexCategory} (x: X.obj (op n)) (σ: ⦋k + 2⦌ ⟶ n) :
    cob (fun τ: ⦋k + 1⦌ ⟶ n => relb p k (X.map τ.op x)) σ = relκ p k (P.map σ.op (p.app _ x)) := by
  have h := map_bdry_single (relCls p k ∘ₗ LinearMap.inr ℤ _ _) σ x
  refine Eq.trans h.symm ?_
  have h2 := relCls_coneD p k (0,Finsupp.single (X.map σ.op x) 1)
  rw [coneD_apply] at h2
  have h3: p.app _ (X.map σ.op x) = P.map σ.op (p.app _ x) :=
    ConcreteCategory.congr_hom (p.naturality σ.op) x
  have h4: relCls p k (Finsupp.single (p.app _ (X.map σ.op x)) 1,0) =
      relCls p k (0,bdry X (k + 1) (Finsupp.single (X.map σ.op x) 1)) := by
    rw [← sub_eq_zero,← map_sub]
    refine Eq.trans (congrArg _ ?_) h2
    refine Prod.ext ?_ ?_
    · change Finsupp.single (p.app _ (X.map σ.op x)) 1 - 0 =
        bdry P (k + 2) 0 + push p (k + 2) (Finsupp.single (X.map σ.op x) 1)
      rw [push_single,map_zero,sub_zero,zero_add]
    · exact zero_sub _
  rw [relκ,← h3]
  exact h4.symm
noncomputable def relCocycle (k: ℕ) : Cocycle P (relA p k) k where
  κ := relκ p k
  deg := fun y hy => relCls_eq_zero p (Submodule.mem_sup_right
    ⟨single_mem_degC hy,Submodule.zero_mem _⟩)
  closed := fun n x σ => cob_relκ p k x σ
noncomputable def relLift (k: ℕ) : X ⟶ fullModel P (relCocycle p k).κ where
  app n := TypeCat.ofHom fun x => ⟨(p.app n x,fun σ => relb p k (X.map σ.op x)),
    fun σ => cob_relb p k x σ,fun σ hσ => relCls_eq_zero p (Submodule.mem_sup_right
      ⟨Submodule.zero_mem _,single_mem_degC (map_mem_degenerate X σ hσ x)⟩)⟩
  naturality n m θ := by
    ext x
    have h: p.app m (X.map θ x) = P.map θ (p.app n x) :=
      ConcreteCategory.congr_hom (p.naturality θ) x
    refine Subtype.ext (Prod.ext h
      (funext fun σ => ?_))
    change relb p k (X.map σ.op (X.map θ x)) = relb p k (X.map (σ ≫ θ.unop).op x)
    rw [op_comp,Functor.map_comp]
    rfl
theorem relLift_fullProj (k: ℕ) : relLift p k ≫ fullProj (relCocycle p k).κ = p := rfl
theorem stage (k: ℕ) : ∃ (A: Type u) (_: AddCommGroup A) (c: Cocycle P A k)
    (p': X ⟶ fullModel P c.κ),p' ≫ fullProj c.κ = p :=
  ⟨relA p k,inferInstance,relCocycle p k,relLift p k,relLift_fullProj p k⟩
end Cone
end Helper1d
namespace Helper2d
section algebra
variable {K₀ K L: ChainComplex (ModuleCat.{u} ℚ) ℕ} (ψ: K₀ ⟶ K) (φ: K ⟶ L) (n: ℕ)
lemma exists_cycle (c: K.X n) (hc: K.d n ((ComplexShape.down ℕ).next n) c = 0) :
    ∃ z: K.cycles n,K.iCycles n z = c :=
  ⟨K.cyclesMk (C := ModuleCat.{u} ℚ) c _ rfl hc,
    K.i_cyclesMk (C := ModuleCat.{u} ℚ) c _ rfl hc⟩
lemma exists_class (h: K.homology n) : ∃ z: K.cycles n,K.homologyπ n z = h :=
  (ModuleCat.epi_iff_surjective (K.homologyπ n)).1 inferInstance h
lemma iCycles_inj: Function.Injective (K.iCycles n) :=
  (ModuleCat.mono_iff_injective (K.iCycles n)).1 inferInstance
lemma exists_boundary (z: K.cycles n) (hz: K.homologyπ n z = 0) :
    ∃ v: K.X (n + 1),K.d (n + 1) n v = K.iCycles n z := by
  have hS := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n) (K.toCycles_comp_homologyπ _ _))
    (K.homologyIsCokernel (n + 1) n (by simp))
  obtain ⟨v,hv⟩ := (ShortComplex.moduleCat_exact_iff _).1 hS z hz
  refine ⟨v,?_⟩
  rw [← hv]
  exact (ConcreteCategory.congr_hom (K.toCycles_i (n + 1) n) v).symm
lemma class_eq_zero (z: K.cycles n) (v: K.X (n + 1))
    (h: K.d (n + 1) n v = K.iCycles n z) : K.homologyπ n z = 0 := by
  have e: K.toCycles (n + 1) n v = z := by
    apply iCycles_inj n
    rw [← h]
    exact ConcreteCategory.congr_hom (K.toCycles_i (n + 1) n) v
  rw [← e]
  exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (n + 1) n) v
lemma i_cyclesMap (z: K.cycles n) :
    L.iCycles n (HomologicalComplex.cyclesMap φ n z) = φ.f n (K.iCycles n z) :=
  ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ n) z
lemma map_class (z: K.cycles n) :
    HomologicalComplex.homologyMap φ n (K.homologyπ n z) =
      L.homologyπ n (HomologicalComplex.cyclesMap φ n z) :=
  ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ n) z
lemma map_d (i j: ℕ) (v: K.X i) : L.d i j (φ.f i v) = φ.f j (K.d i j v) :=
  ConcreteCategory.congr_hom (φ.comm i j) v
end algebra
section chains
noncomputable def psi (X: SSet.{u}) (n: ℕ) :
    (X _⦋n⦌ →₀ ℚ) →ₗ[ℚ] ((X.chainComplex coeff.{u}).X n) :=
  Finsupp.linearCombination ℚ
    (fun x => (X.ιChainComplex (R := coeff.{u}) x).hom (ULift.up (1: ℚ)))
theorem psi_natural {X Y: SSet.{u}} (f: X ⟶ Y) (n: ℕ) (z: X _⦋n⦌ →₀ ℚ) :
    ((SSet.chainComplexMap f coeff.{u}).f n).hom (psi X n z) =
      psi Y n (Finsupp.lmapDomain ℚ ℚ (fun x => f.app (op ⦋n⦌) x) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | single x c =>
    have h := congrArg (fun g => ModuleCat.Hom.hom g (ULift.up (1: ℚ)))
      (SSet.ι_chainComplexMap_f X Y f coeff.{u} x)
    simp only [psi,Finsupp.linearCombination_single,map_smul,Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    exact congrArg (fun v => c • v) h
theorem psi_bijective (X: SSet.{u}) (n: ℕ) : Function.Bijective (psi X n) := by
  let g: ∀ x: X _⦋n⦌,coeff.{u} ⟶ ModuleCat.of ℚ (X _⦋n⦌ →₀ ℚ) := fun x =>
    ModuleCat.ofHom ((Finsupp.lsingle x).comp ULift.moduleEquiv.toLinearMap)
  let v: (X.chainComplex coeff.{u}).X n ⟶ ModuleCat.of ℚ (X _⦋n⦌ →₀ ℚ) :=
    (X.isColimitChainComplexXCofan coeff.{u} n).desc (Limits.Cofan.mk _ g)
  have hv: ∀ x,X.ιChainComplex x ≫ v = g x := fun x =>
    (X.isColimitChainComplexXCofan coeff.{u} n).fac (Limits.Cofan.mk _ g) ⟨x⟩
  have h1: ∀ z,v.hom (psi X n z) = z := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add,hf,hg]
    | single x c =>
      have h := congrArg (fun g => g.hom (ULift.up (1: ℚ))) (hv x)
      have h': v.hom ((X.ιChainComplex (R := coeff.{u}) x).hom (ULift.up (1: ℚ))) = Finsupp.single x 1 := h
      simp only [psi,Finsupp.linearCombination_single,map_smul]
      rw [h']
      simp
  have h2: v ≫ ModuleCat.ofHom (psi X n) = 𝟙 _ := by
    apply SSet.chainComplex_hom_ext
    intro x
    rw [reassoc_of% (hv x)]
    ext r
    simp only [g,psi,ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_ofHom,
      Finsupp.lsingle_apply,Finsupp.linearCombination_single,Category.comp_id]
    rw [← map_smul]
    congr 1
    ext
    simp
  refine ⟨fun z z' h => by rw [← h1 z,h,h1 z'],fun x => ⟨v.hom x,?_⟩⟩
  exact congrArg (fun g => g.hom x) h2
theorem psi_single {X: SSet.{u}} {n: ℕ} (x: X _⦋n⦌) (c: ℚ) :
    psi X n (Finsupp.single x c) =
      c • (X.ιChainComplex (R := coeff.{u}) x).hom (ULift.up (1: ℚ)) :=
  Finsupp.linearCombination_single ℚ c x
theorem sign_smul {M: Type*} [AddCommGroup M] [Module ℚ M] (i: ℕ) (v: M) :
    (-1: ℤ) ^ i • v = (-1: ℚ) ^ i • v := by
  rcases Nat.even_or_odd i with h | h <;> simp [h.neg_one_pow]
noncomputable def fd (R: Type) [CommRing R] (X: SSet.{u}) (n: ℕ) :
    (X _⦋n + 1⦌ →₀ R) →ₗ[R] (X _⦋n⦌ →₀ R) :=
  ∑ i: Fin (n + 2),(-1: R) ^ (i: ℕ) • Finsupp.lmapDomain R R (fun x => X.δ i x)
theorem fd_single (R: Type) [CommRing R] (X: SSet.{u}) (n: ℕ) (x: X _⦋n + 1⦌) (c: R) :
    fd R X n (Finsupp.single x c) =
      ∑ i: Fin (n + 2),(-1: R) ^ (i: ℕ) • Finsupp.single (X.δ i x) c := by
  simp only [fd,LinearMap.sum_apply,LinearMap.smul_apply,Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
theorem d_psi (X: SSet.{u}) (n: ℕ) (z: X _⦋n + 1⦌ →₀ ℚ) :
    ((X.chainComplex coeff.{u}).d (n + 1) n).hom (psi X (n + 1) z) = psi X n (fd ℚ X n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add,hf,hg]
  | single x c =>
    have h := congrArg (fun g => ModuleCat.Hom.hom g (ULift.up (1: ℚ)))
      (X.ιChainComplex_d (R := coeff.{u}) x)
    rw [psi_single,map_smul,fd_single,map_sum]
    refine (congrArg (fun v => c • v) h).trans ?_
    simp only [ModuleCat.hom_sum,LinearMap.sum_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,psi_single,← sign_smul,smul_comm]
    rfl
end chains
section finite
theorem finite_chains (Y: SSet.{u}) (n: ℕ) [Finite (Y _⦋n⦌)] :
    Module.Finite ℚ ((Y.chainComplex coeff.{u}).X n) :=
  Module.Finite.of_surjective (psi Y n) (psi_bijective Y n).2
theorem finite_homology (Y: SSet.{u}) (h: ∀ n,Finite (Y _⦋n⦌)) (n: ℕ) :
    FiniteDimensional ℚ (Y.homology coeff.{u} n: ModuleCat.{u} ℚ) := by
  have := h n
  have h1 := finite_chains Y n
  have h2: Module.Finite ℚ ((Y.chainComplex coeff.{u}).cycles n) :=
    Module.Finite.of_injective ((Y.chainComplex coeff.{u}).iCycles n).hom (iCycles_inj n)
  exact Module.Finite.of_surjective ((Y.chainComplex coeff.{u}).homologyπ n).hom
    (exists_class (K := Y.chainComplex coeff.{u}) n)
theorem finite_of_rationalEquivalence {Y P: SSet.{u}} (f: Y ⟶ P) (hf: RationalEquivalence f)
    (h: ∀ n,Finite (Y _⦋n⦌)) (n: ℕ) :
    FiniteDimensional ℚ (P.homology coeff.{u} n: ModuleCat.{u} ℚ) := by
  have h1 := finite_homology Y h n
  have h2 := hf n
  exact Module.Finite.of_surjective (SSet.homologyMap f coeff.{u} n).hom
    ((ModuleCat.epi_iff_surjective (SSet.homologyMap f coeff.{u} n)).1 inferInstance)
noncomputable def cls (X: SSet.{u}) (n: ℕ) : LinearMap.ker (fd ℚ X n) →ₗ[ℚ]
    (X.homology coeff.{u} (n + 1) : ModuleCat.{u} ℚ) :=
  ((X.chainComplex coeff.{u}).liftCycles
    (ModuleCat.ofHom ((psi X (n + 1)).comp (LinearMap.ker (fd ℚ X n)).subtype)) n (by simp) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      refine (d_psi X n z.1).trans ?_
      rw [z.2,map_zero]
      rfl) ≫ (X.chainComplex coeff.{u}).homologyπ (n + 1)).hom
theorem cls_eq_zero {X: SSet.{u}} {n: ℕ} (z: LinearMap.ker (fd ℚ X n)) :
    cls X n z = 0 ↔ ∃ w,fd ℚ X (n + 1) w = z.1 := by
  let k: ModuleCat.of ℚ (LinearMap.ker (fd ℚ X n)) ⟶ (X.chainComplex coeff.{u}).X (n + 1) :=
    ModuleCat.ofHom ((psi X (n + 1)).comp (LinearMap.ker (fd ℚ X n)).subtype)
  have hk: k ≫ (X.chainComplex coeff.{u}).d (n + 1) n = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    refine (d_psi X n z.1).trans ?_
    rw [z.2,map_zero]
    rfl
  have hi: (X.chainComplex coeff.{u}).iCycles (n + 1)
      ((X.chainComplex coeff.{u}).liftCycles k n (by simp) hk z) = psi X (n + 1) z.1 :=
    ConcreteCategory.congr_hom ((X.chainComplex coeff.{u}).liftCycles_i k n (by simp) hk) z
  constructor
  · intro h
    obtain ⟨v,hv⟩ := exists_boundary (K := X.chainComplex coeff.{u}) (n + 1)
      ((X.chainComplex coeff.{u}).liftCycles k n (by simp) hk z) h
    obtain ⟨w,rfl⟩ := (psi_bijective X (n + 1 + 1)).2 v
    refine ⟨w,(psi_bijective X (n + 1)).1 ?_⟩
    rw [← d_psi,← hi]
    exact hv
  · rintro ⟨w,hw⟩
    refine class_eq_zero (K := X.chainComplex coeff.{u}) (n + 1)
      ((X.chainComplex coeff.{u}).liftCycles k n (by simp) hk z) (psi X (n + 1 + 1) w) ?_
    rw [hi,← hw]
    exact d_psi X (n + 1) w
end finite
section relative
variable {X P: SSet.{u}} (p: X ⟶ P)
noncomputable def fm (R: Type) [CommRing R] (n: ℕ) : (X _⦋n⦌ →₀ R) →ₗ[R] (P _⦋n⦌ →₀ R) :=
  Finsupp.lmapDomain R R (fun x => p.app (op ⦋n⦌) x)
theorem fm_single (R: Type) [CommRing R] (n: ℕ) (x: X _⦋n⦌) (c: R) :
    fm p R n (Finsupp.single x c) = Finsupp.single (p.app (op ⦋n⦌) x) c :=
  Finsupp.mapDomain_single
theorem fd_fm (R: Type) [CommRing R] (n: ℕ) (x: X _⦋n + 1⦌ →₀ R) :
    fd R P n (fm p R (n + 1) x) = fm p R n (fd R X n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add,hf,hg]
  | single x c =>
    rw [fm_single,fd_single,fd_single,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,fm_single]
    congr 2
    exact (ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ i).op) x).symm
noncomputable def cd (R: Type) [CommRing R] (n: ℕ) :
    ((P _⦋n + 2⦌ →₀ R) × (X _⦋n + 1⦌ →₀ R)) →ₗ[R] ((P _⦋n + 1⦌ →₀ R) × (X _⦋n⦌ →₀ R)) :=
  LinearMap.prod ((fd R P (n + 1)).coprod (fm p R (n + 1))) (-(fd R X n ∘ₗ LinearMap.snd R _ _))
theorem cd_apply (R: Type) [CommRing R] (n: ℕ) (y: P _⦋n + 2⦌ →₀ R) (x: X _⦋n + 1⦌ →₀ R) :
    cd p R n (y,x) = (fd R P (n + 1) y + fm p R (n + 1) x,- fd R X n x) := rfl
abbrev RelZ (n: ℕ) : Type u :=
  LinearMap.ker (cd p ℤ n) ⧸ (LinearMap.range (cd p ℤ (n + 1))).comap (LinearMap.ker (cd p ℤ n)).subtype
abbrev RelQ (n: ℕ) : Type u :=
  LinearMap.ker (cd p ℚ n) ⧸ (LinearMap.range (cd p ℚ (n + 1))).comap (LinearMap.ker (cd p ℚ n)).subtype
theorem mkZ_eq_zero {n: ℕ} (z: LinearMap.ker (cd p ℤ n)) :
    (Submodule.Quotient.mk z: RelZ p n) = 0 ↔ ∃ w,cd p ℤ (n + 1) w = z.1 :=
  Submodule.Quotient.mk_eq_zero _
theorem mkQ_eq_zero {n: ℕ} (z: LinearMap.ker (cd p ℚ n)) :
    (Submodule.Quotient.mk z: RelQ p n) = 0 ↔ ∃ w,cd p ℚ (n + 1) w = z.1 :=
  Submodule.Quotient.mk_eq_zero _
theorem finite_of_kernel {Z H W: Type*} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H]
    [Module ℚ H] [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ H] (φ: Z →ₗ[ℚ] H)
    (h: Z →ₗ[ℚ] W) (hh: LinearMap.ker φ ≤ LinearMap.ker h) : (LinearMap.range h).FG := by
  have h1: Module.Finite ℚ (Z ⧸ LinearMap.ker φ) :=
    Module.Finite.of_injective φ.quotKerEquivRange.toLinearMap φ.quotKerEquivRange.injective
  have h2: LinearMap.range h = LinearMap.range ((LinearMap.ker φ).liftQ h hh) :=
    (Submodule.range_liftQ _ _ _).symm
  rw [h2,LinearMap.range_eq_map]
  exact Submodule.FG.map _ Module.Finite.fg_top
theorem finite_relQ (n: ℕ)
    [FiniteDimensional ℚ (P.homology coeff.{u} (n + 2) : ModuleCat.{u} ℚ)]
    [FiniteDimensional ℚ (X.homology coeff.{u} (n + 1) : ModuleCat.{u} ℚ)] :
    FiniteDimensional ℚ (RelQ p n) := by
  have hker: ∀ z: LinearMap.ker (cd p ℚ n),
      fd ℚ P (n + 1) z.1.1 + fm p ℚ (n + 1) z.1.2 = 0 ∧ fd ℚ X n z.1.2 = 0 := fun z => by
    have h := z.2
    rw [LinearMap.mem_ker] at h
    exact ⟨congrArg Prod.fst h,neg_eq_zero.1 (congrArg Prod.snd h)⟩
  let s: LinearMap.ker (cd p ℚ n) →ₗ[ℚ] LinearMap.ker (fd ℚ X n) :=
    LinearMap.codRestrict _ (LinearMap.snd ℚ _ _ ∘ₗ (LinearMap.ker (cd p ℚ n)).subtype)
      fun z => (hker z).2
  let g: RelQ p n →ₗ[ℚ] (X.homology coeff.{u} (n + 1) : ModuleCat.{u} ℚ) :=
    Submodule.liftQ _ (cls X n ∘ₗ s) (by
      rintro z ⟨w,hw⟩
      refine (cls_eq_zero (s z)).2 ⟨- w.2,?_⟩
      rw [map_neg]
      exact congrArg Prod.snd hw)
  let j: LinearMap.ker (fd ℚ P (n + 1)) →ₗ[ℚ] LinearMap.ker (cd p ℚ n) :=
    LinearMap.codRestrict _ (LinearMap.inl ℚ _ _ ∘ₗ (LinearMap.ker (fd ℚ P (n + 1))).subtype)
      fun y => by
        have h: fd ℚ P (n + 1) y.1 = 0 := y.2
        change cd p ℚ n (y.1,0) = 0
        rw [cd_apply,h,map_zero,map_zero,neg_zero,add_zero]
        rfl
  let q: LinearMap.ker (cd p ℚ n) →ₗ[ℚ] RelQ p n := Submodule.mkQ _
  have hj: (LinearMap.range (q ∘ₗ j)).FG := by
    refine finite_of_kernel (cls P (n + 1)) (q ∘ₗ j) fun y hy => ?_
    obtain ⟨w,hw⟩ := (cls_eq_zero y).1 hy
    refine (mkQ_eq_zero p (j y)).2 ⟨(w,0),?_⟩
    rw [cd_apply,map_zero,map_zero,neg_zero,add_zero,hw]
    rfl
  have hg: LinearMap.ker g ≤ LinearMap.range (q ∘ₗ j) := by
    intro a ha
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨w,hw⟩ := (cls_eq_zero (s z)).1 ha
    have hw': fd ℚ X (n + 1) w = z.1.2 := hw
    refine ⟨⟨z.1.1 + fm p ℚ (n + 2) w,?_⟩,?_⟩
    · rw [LinearMap.mem_ker,map_add,fd_fm,hw']
      exact (hker z).1
    · refine (Submodule.Quotient.eq _).2 ⟨(0,w),?_⟩
      rw [cd_apply,map_zero,zero_add]
      refine Prod.ext ?_ ?_
      · exact (add_sub_cancel_left z.1.1 _).symm
      · change - fd ℚ X (n + 1) w = 0 - z.1.2
        rw [hw',zero_sub]
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker g ?_ ?_⟩
  · exact IsNoetherian.noetherian _
  · have h1: Module.Finite ℚ (LinearMap.range (q ∘ₗ j)) := Module.Finite.iff_fg.2 hj
    exact Submodule.FG.of_le hj (inf_le_right.trans hg)
noncomputable def toQ (S: Type u) : (S →₀ ℤ) →+ (S →₀ ℚ) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)
theorem toQ_single {S: Type u} (s: S) (c: ℤ) :
    toQ S (Finsupp.single s c) = Finsupp.single s (c: ℚ) :=
  Finsupp.mapRange_single (hf := map_zero (Int.castAddHom ℚ))
theorem toQ_injective (S: Type u) : Function.Injective (toQ S) :=
  Finsupp.mapRange_injective _ (map_zero _) Int.cast_injective
theorem toQ_fd (X: SSet.{u}) (n: ℕ) (z: X _⦋n + 1⦌ →₀ ℤ) :
    toQ _ (fd ℤ X n z) = fd ℚ X n (toQ _ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add,hf,hg]
  | single x c =>
    rw [fd_single,toQ_single,fd_single,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.smul_single,Finsupp.smul_single,toQ_single]
    simp
theorem toQ_fm (n: ℕ) (z: X _⦋n⦌ →₀ ℤ) : toQ _ (fm p ℤ n z) = fm p ℚ n (toQ _ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add,hf,hg]
  | single x c => rw [fm_single,toQ_single,toQ_single,fm_single]
theorem clear_denominators {S: Type u} (z: S →₀ ℚ) :
    ∃ N: ℕ,0 < N ∧ ∃ w: S →₀ ℤ,toQ S w = N • z := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨1,one_pos,0,by simp⟩
  | add f g hf hg =>
    obtain ⟨N,hN,w,hw⟩ := hf
    obtain ⟨M,hM,v,hv⟩ := hg
    refine ⟨N * M,Nat.mul_pos hN hM,M • w + N • v,?_⟩
    rw [map_add,map_nsmul,map_nsmul,hw,hv,smul_add,smul_smul,smul_smul,mul_comm M N]
  | single s c =>
    refine ⟨c.den,c.den_pos,Finsupp.single s c.num,?_⟩
    rw [toQ_single,Finsupp.smul_single,nsmul_eq_mul,mul_comm,Rat.mul_den_eq_num]
noncomputable def toQ₂ (S T: Type u) : ((S →₀ ℤ) × (T →₀ ℤ)) →+ ((S →₀ ℚ) × (T →₀ ℚ)) :=
  (toQ S).prodMap (toQ T)
theorem toQ₂_cd (n: ℕ) (z: (P _⦋n + 2⦌ →₀ ℤ) × (X _⦋n + 1⦌ →₀ ℤ)) :
    toQ₂ _ _ (cd p ℤ n z) = cd p ℚ n (toQ₂ _ _ z) := by
  obtain ⟨y,x⟩ := z
  refine Prod.ext ?_ ?_
  · change toQ _ (fd ℤ P (n + 1) y + fm p ℤ (n + 1) x) =
      fd ℚ P (n + 1) (toQ _ y) + fm p ℚ (n + 1) (toQ _ x)
    rw [map_add,toQ_fd,toQ_fm]
  · change toQ _ (- fd ℤ X n x) = - fd ℚ X n (toQ _ x)
    rw [map_neg,toQ_fd]
noncomputable def cycQ (n: ℕ) : LinearMap.ker (cd p ℤ n) →+ LinearMap.ker (cd p ℚ n) where
  toFun z := ⟨toQ₂ _ _ z.1,by
    have h: cd p ℤ n z.1 = 0 := z.2
    rw [LinearMap.mem_ker,← toQ₂_cd,h,map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add (toQ₂ _ _) a.1 b.1)
def toIntLin {M N: Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    (g: M →+ N) : M →ₗ[ℤ] N where
  toFun := g
  map_add' := map_add g
  map_smul' c z := by simpa using map_intCast_smul g ℤ ℤ c z
noncomputable def relQ (n: ℕ) : RelZ p n →+ RelQ p n :=
  (Submodule.liftQ _ (toIntLin ((Submodule.mkQ _).toAddMonoidHom.comp (cycQ p n))) (by
    rintro z ⟨w,hw⟩
    refine (mkQ_eq_zero p (cycQ p n z)).2 ⟨toQ₂ _ _ w,?_⟩
    rw [← toQ₂_cd]
    exact congrArg (toQ₂ _ _) hw)).toAddMonoidHom
theorem relQ_kernel (n: ℕ) (a: RelZ p n) (ha: relQ p n a = 0) :
    ∃ N: ℕ,0 < N ∧ N • a = 0 := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨⟨y,x⟩,hw⟩ := (mkQ_eq_zero p (cycQ p n z)).1 ha
  obtain ⟨N,hN,y',hy⟩ := clear_denominators y
  obtain ⟨M,hM,x',hx⟩ := clear_denominators x
  refine ⟨N * M,Nat.mul_pos hN hM,?_⟩
  refine (mkZ_eq_zero p ((N * M) • z)).2 ⟨(M • y',N • x'),?_⟩
  have hinj: Function.Injective (toQ₂ (P _⦋n + 2⦌) (X _⦋n + 1⦌)) := fun u v h =>
    Prod.ext (toQ_injective _ (congrArg Prod.fst h)) (toQ_injective _ (congrArg Prod.snd h))
  apply hinj
  have h1: toQ₂ _ _ (M • y',N • x') = (N * M) • (y,x) := by
    refine Prod.ext ?_ ?_
    · change toQ _ (M • y') = (N * M) • y
      rw [map_nsmul,hy,smul_smul,mul_comm]
    · change toQ _ (N • x') = (N * M) • x
      rw [map_nsmul,hx,smul_smul]
  rw [toQ₂_cd,h1,map_nsmul,hw]
  exact (map_nsmul (toQ₂ _ _) (N * M) z.1).symm
end relative
theorem ratFin_of_map {A: Type u} [AddCommGroup A] {V: Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (ρ: A →+ V)
    (hρ: ∀ a,ρ a = 0 → ∃ n: ℕ,0 < n ∧ n • a = 0) :
    ∃ S: Set A,S.Finite ∧ ∀ a: A,∃ n: ℕ,0 < n ∧ n • a ∈ AddSubgroup.closure S := by
  classical
  obtain ⟨T,hT,hspan⟩ : ∃ T: Finset V,(T: Set V) ⊆ Set.range ρ ∧
      Submodule.span ℚ (T: Set V) = Submodule.span ℚ (Set.range ρ) := by
    have hfg: (Submodule.span ℚ (Set.range ρ)).FG := IsNoetherian.noetherian _
    obtain ⟨T,hT,h⟩ := Submodule.fg_span_iff_fg_span_finset_subset (Set.range ρ) |>.1 hfg
    exact ⟨T,hT,h.symm⟩
  have hT': ∀ v ∈ T,∃ a,ρ a = v := fun v hv => hT hv
  choose! t ht using hT'
  let S: Set A := t '' (T: Set V)
  have key: ∀ v ∈ Submodule.span ℚ (T: Set V),∃ n: ℕ,0 < n ∧
      ∃ x ∈ AddSubgroup.closure S,(n: ℚ) • v = ρ x := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => exact ⟨1,one_pos,t v,AddSubgroup.subset_closure ⟨v,hv,rfl⟩,by simp [ht v hv]⟩
    | zero => exact ⟨1,one_pos,0,AddSubgroup.zero_mem _,by simp⟩
    | add v w _ _ h1 h2 =>
      obtain ⟨n,hn,x,hx,hx'⟩ := h1
      obtain ⟨m,hm,y,hy,hy'⟩ := h2
      refine ⟨n * m,Nat.mul_pos hn hm,m • x + n • y,AddSubgroup.add_mem _
        (AddSubgroup.nsmul_mem _ hx _) (AddSubgroup.nsmul_mem _ hy _),?_⟩
      rw [map_add,map_nsmul,map_nsmul,← hx',← hy',← Nat.cast_smul_eq_nsmul ℚ,
        ← Nat.cast_smul_eq_nsmul ℚ,smul_smul,smul_smul,smul_add]
      push_cast
      rw [mul_comm (m: ℚ) n]
    | smul q v _ h1 =>
      obtain ⟨n,hn,x,hx,hx'⟩ := h1
      refine ⟨n * q.den,Nat.mul_pos hn q.den_pos,q.num • x,AddSubgroup.zsmul_mem _ hx _,?_⟩
      rw [map_zsmul,← hx',← Int.cast_smul_eq_zsmul ℚ,smul_smul,smul_smul]
      congr 1
      push_cast
      have := Rat.mul_den_eq_num q
      linear_combination (n: ℚ) * this
  refine ⟨S,T.finite_toSet.image t,fun a => ?_⟩
  obtain ⟨n,hn,x,hx,h⟩ := key (ρ a) (hspan ▸ Submodule.subset_span ⟨a,rfl⟩)
  have h1: ρ (n • a - x) = 0 := by
    rw [map_sub,map_nsmul,← h,Nat.cast_smul_eq_nsmul,sub_self]
  obtain ⟨m,hm,h2⟩ := hρ _ h1
  refine ⟨m * n,Nat.mul_pos hm hn,?_⟩
  rw [mul_smul]
  have h3: m • n • a = m • x := by
    rw [smul_sub,sub_eq_zero] at h2
    exact h2
  rw [h3]
  exact AddSubgroup.nsmul_mem _ hx _
theorem ratFin_relZ {X P: SSet.{u}} (p: X ⟶ P) (n: ℕ)
    [FiniteDimensional ℚ (P.homology coeff.{u} (n + 2) : ModuleCat.{u} ℚ)]
    [FiniteDimensional ℚ (X.homology coeff.{u} (n + 1) : ModuleCat.{u} ℚ)] :
    ∃ S: Set (RelZ p n),S.Finite ∧
      ∀ a,∃ N: ℕ,0 < N ∧ N • a ∈ AddSubgroup.closure S := by
  have := finite_relQ p n
  exact ratFin_of_map (relQ p n) (relQ_kernel p n)
end Helper2d
namespace Helper2e
open MonoidalCategory
open Helper1d
section projector
noncomputable def FF: Type u ⥤ ModuleCat.{u} ℤ where
  obj S := ModuleCat.of ℤ (S →₀ ℤ)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ f)
  map_id S := ModuleCat.hom_ext (Finsupp.lmapDomain_id ℤ ℤ)
  map_comp f g := ModuleCat.hom_ext (Finsupp.lmapDomain_comp ℤ ℤ f g)
noncomputable def SF (X: SSet.{u}) : SimplicialObject (ModuleCat.{u} ℤ) :=
  ((SimplicialObject.whiskering (Type u) (ModuleCat.{u} ℤ)).obj FF.{u}).obj X
noncomputable def E (X: SSet.{u}) (n: ℕ) : Ch X n →ₗ[ℤ] Ch X n :=
  ((AlgebraicTopology.DoldKan.PInfty (X := SF X)).f n).hom
theorem map_free (X: SSet.{u}) {n m: ℕ} (θ: ⦋n⦌ ⟶ ⦋m⦌) (y: X _⦋m⦌) :
    ((SF X).map θ.op).hom (Finsupp.single y 1) = (Finsupp.single (X.map θ.op y) 1: Ch X n) :=
  Finsupp.mapDomain_single
theorem d_free (X: SSet.{u}) (n: ℕ) (c: Ch X (n + 1)) :
    ((AlgebraicTopology.AlternatingFaceMapComplex.obj (SF X)).d (n + 1) n).hom c = bdry X n c := by
  have h: ((AlgebraicTopology.AlternatingFaceMapComplex.obj (SF X)).d (n + 1) n).hom =
      bdry X n := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    refine Eq.trans ?_ (bdry_single X n x).symm
    rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq,ModuleCat.hom_sum]
    refine (LinearMap.sum_apply _ _ _).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun v => (-1: ℤ) ^ (i: ℕ) • v) (map_free X (SimplexCategory.δ i) x)
  exact LinearMap.congr_fun h c
theorem bdry_E (X: SSet.{u}) (n: ℕ) (c: Ch X (n + 1)) :
    bdry X n (E X (n + 1) c) = E X n (bdry X n c) := by
  have h := ConcreteCategory.congr_hom
    ((AlgebraicTopology.DoldKan.PInfty (X := SF X)).comm (n + 1) n) c
  exact (d_free X n _).symm.trans (h.trans (congrArg (E X n) (d_free X n c)))
theorem E_degC (X: SSet.{u}) (n: ℕ) {c: Ch X n} (hc: c ∈ degC X n) : E X n c = 0 := by
  have h: degC X n ≤ LinearMap.ker (E X n) := by
    rw [degC,Finsupp.supported_eq_span_single,Submodule.span_le]
    rintro _ ⟨x,⟨m,hm,σ,⟨y,rfl⟩⟩,rfl⟩
    change E X n (Finsupp.single (X.map σ.op y) 1) = 0
    rw [← map_free]
    refine ConcreteCategory.congr_hom
      (AlgebraicTopology.DoldKan.degeneracy_comp_PInfty (SF X) n σ fun h => ?_)
      (Finsupp.single y 1: Ch X m)
    have := SimplexCategory.le_of_mono σ
    omega
  exact h hc
theorem sub_E_mem (X: SSet.{u}) (n: ℕ) (c: Ch X n) : c - E X n c ∈ degC X n := by
  let f: (SF X) _⦋n⦌ ⟶ ModuleCat.of ℤ (Ch X n ⧸ degC X n) := ModuleCat.ofHom (degC X n).mkQ
  have hf: AlgebraicTopology.DoldKan.DegeneraciesVanish f := by
    cases n with
    | zero => trivial
    | succ n =>
      intro i
      apply ModuleCat.hom_ext
      refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
      refine (congrArg (degC X (n + 1)).mkQ (map_free X (SimplexCategory.σ i) x)).trans ?_
      exact (Submodule.Quotient.mk_eq_zero _).2 (single_mem_degC (X.σ_mem_degenerate i x))
  have h := ConcreteCategory.congr_hom
    (AlgebraicTopology.DoldKan.degeneraciesVanish_iff_QInfty_f_comp f |>.1 hf) c
  exact (Submodule.Quotient.mk_eq_zero _).1 h
variable {X P: SSet.{u}} (p: X ⟶ P)
theorem push_E (n: ℕ) (c: Ch X n) : push p n (E X n c) = E P n (push p n c) :=
  (ConcreteCategory.congr_hom (AlgebraicTopology.DoldKan.PInfty_f_naturality n
    (((SimplicialObject.whiskering (Type u) (ModuleCat.{u} ℤ)).obj FF.{u}).map p)) c).symm
theorem exists_honest (k: ℕ) (c: Cone p (k + 1)) (hc: c ∈ relZ p k) :
    ∃ c': Cone p (k + 1),coneD p k c' = 0 ∧ c - c' ∈ degCone p (k + 1) := by
  refine ⟨(E P (k + 2) c.1,E X (k + 1) c.2),?_,sub_E_mem P (k + 2) c.1,
    sub_E_mem X (k + 1) c.2⟩
  have h1: bdry P (k + 1) c.1 + push p (k + 1) c.2 ∈ degC P (k + 1) := hc.1
  have h2: - bdry X k c.2 ∈ degC X k := hc.2
  rw [coneD_apply]
  refine Prod.ext ?_ ?_
  · change bdry P (k + 1) (E P (k + 2) c.1) + push p (k + 1) (E X (k + 1) c.2) = 0
    rw [bdry_E,push_E,← map_add,E_degC P _ h1]
  · change - bdry X k (E X (k + 1) c.2) = 0
    rw [bdry_E,← map_neg,E_degC X _ h2]
theorem fd_eq (X: SSet.{u}) (n: ℕ) : Helper2d.fd ℤ X n = bdry X n := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  exact (Helper2d.fd_single ℤ X n x 1).trans (bdry_single X n x).symm
theorem cd_eq (k: ℕ) (c: Cone p (k + 1)) : Helper2d.cd p ℤ k c = coneD p k c := by
  obtain ⟨y,x⟩ := c
  rw [Helper2d.cd_apply,coneD_apply,fd_eq,fd_eq]
  rfl
noncomputable def cmp (k: ℕ) : Helper2d.RelZ p k →ₗ[ℤ] relA p k :=
  Submodule.liftQ _ ((relMk p k).comp (LinearMap.codRestrict (relZ p k)
    (LinearMap.ker (Helper2d.cd p ℤ k)).subtype fun z => by
      have h: Helper2d.cd p ℤ k z.1 = 0 := z.2
      rw [cd_eq] at h
      change coneD p k z.1 ∈ degCone p k
      rw [h]
      exact Submodule.zero_mem _)) (by
    rintro z ⟨w,hw⟩
    refine (relMk_eq_zero_iff p k _).2 (Submodule.mem_sup_left ⟨w,?_⟩)
    exact (cd_eq p (k + 1) w).symm.trans hw)
theorem cmp_surjective (k: ℕ) : Function.Surjective (cmp p k) := by
  intro a
  obtain ⟨z,rfl⟩ := relMk_surjective p k a
  obtain ⟨c,hc,hd⟩ := exists_honest p k z.1 z.2
  refine ⟨Submodule.Quotient.mk ⟨c,(cd_eq p k c).trans hc⟩,?_⟩
  refine (sub_eq_zero.1 ?_).symm
  refine (map_sub (relMk p k) z _).symm.trans ?_
  exact (relMk_eq_zero_iff p k _).2 (Submodule.mem_sup_right hd)
theorem ratFin_relA (k: ℕ)
    (hP: FiniteDimensional ℚ (P.homology coeff.{u} (k + 2) : ModuleCat.{u} ℚ))
    (hX: FiniteDimensional ℚ (X.homology coeff.{u} (k + 1) : ModuleCat.{u} ℚ)) :
    ∃ S: Set (relA p k),S.Finite ∧
      ∀ a,∃ N: ℕ,0 < N ∧ N • a ∈ AddSubgroup.closure S := by
  obtain ⟨S,hS,h⟩ := Helper2d.ratFin_relZ p k
  refine ⟨cmp p k '' S,hS.image _,fun a => ?_⟩
  obtain ⟨b,rfl⟩ := cmp_surjective p k a
  obtain ⟨N,hN,hb⟩ := h b
  refine ⟨N,hN,?_⟩
  have h1 := AddSubgroup.mem_map_of_mem (cmp p k).toAddMonoidHom hb
  rw [AddMonoidHom.map_closure] at h1
  rw [← map_nsmul]
  exact h1
end projector
end Helper2e
namespace Helper3d
section edges
variable {X: SSet.{u}} [X.KanComplex]
theorem fill_zero {x y z: X _⦋0⦌} (e: SSet.Edge x y) (f: SSet.Edge x z) :
    Nonempty (SSet.Edge y z) := by
  have hsq: SSet.stdSimplex.δ (1: Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
      SSet.stdSimplex.δ (1: Fin 2) ≫ SSet.yonedaEquiv.symm f.edge := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm,SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      e.src_eq,f.src_eq]
  obtain ⟨σ,hσ⟩ := SSet.KanComplex.hornFilling (SSet.horn₂₀.isPushout.desc _ _ hsq)
  have h2: SSet.stdSimplex.δ (2: Fin 3) ≫ σ = SSet.yonedaEquiv.symm e.edge := by
    rw [← SSet.horn.ι_ι 0 2 (by simp),Category.assoc,← hσ]
    exact SSet.horn₂₀.isPushout.inl_desc _ _ hsq
  have h1: SSet.stdSimplex.δ (1: Fin 3) ≫ σ = SSet.yonedaEquiv.symm f.edge := by
    rw [← SSet.horn.ι_ι 0 1 (by simp),Category.assoc,← hσ]
    exact SSet.horn₂₀.isPushout.inr_desc _ _ hsq
  have h2' := congrArg SSet.yonedaEquiv h2
  have h1' := congrArg SSet.yonedaEquiv h1
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp,Equiv.apply_symm_apply] at h1' h2'
  refine ⟨SSet.Edge.mk (X.δ 0 (SSet.yonedaEquiv σ)) ?_ ?_⟩
  · have h3 := X.δ_comp_δ_apply (i := 0) (j := 1) (by simp) (SSet.yonedaEquiv σ)
    have h4 := e.tgt_eq
    rw [← h2'] at h4
    exact h3.symm.trans h4
  · have h3 := X.δ_comp_δ_apply (i := 0) (j := 0) (by simp) (SSet.yonedaEquiv σ)
    have h4 := f.tgt_eq
    rw [← h1'] at h4
    exact h3.symm.trans h4
theorem edge_symm {x y: X _⦋0⦌} (e: SSet.Edge x y) : Nonempty (SSet.Edge y x) :=
  fill_zero e (SSet.Edge.id x)
theorem edge_trans {x y z: X _⦋0⦌} (e: SSet.Edge x y) (f: SSet.Edge y z) :
    Nonempty (SSet.Edge x z) := by
  obtain ⟨e'⟩ := edge_symm e
  exact fill_zero e' f
theorem edge [X.IsConnected] (x y: X _⦋0⦌) : Nonempty (SSet.Edge x y) := by
  have h := (SSet.π₀.mk_eq_mk_iff x y).1 (Subsingleton.elim _ _)
  induction h with
  | rel x y h => exact h
  | refl x => exact ⟨SSet.Edge.id x⟩
  | symm x y _ h => exact edge_symm h.some
  | trans x y z _ _ h h' => exact edge_trans h.some h'.some
end edges
theorem base_lift {X: SSet.{u}} [X.KanComplex] [X.IsConnected] (n: ℕ) (hn: n ≤ 1)
    (p: X ⟶ Δ[0]) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p := by
  have hz: ∀ {Z: SSet.{u}} (f g: Z ⟶ Δ[0]),f = g := fun f g =>
    SSet.stdSimplex.isTerminalObj₀.hom_ext f g
  refine ⟨fun {t b} _ => ?_⟩
  obtain rfl | rfl: n = 0 ∨ n = 1 := by omega
  · obtain ⟨x⟩ : Nonempty (X _⦋0⦌) := inferInstance
    exact ⟨⟨{ l := SSet.yonedaEquiv.symm x
              fac_left := SSet.boundary.hom_ext₀
              fac_right := hz _ _ }⟩⟩
  · obtain ⟨e⟩ := edge (SSet.yonedaEquiv (SSet.boundary.ι (1: Fin 2) ≫ t))
      (SSet.yonedaEquiv (SSet.boundary.ι (0: Fin 2) ≫ t))
    refine ⟨⟨{ l := SSet.yonedaEquiv.symm e.edge
               fac_left := SSet.boundary.hom_ext fun i => ?_
               fac_right := hz _ _ }⟩⟩
    rw [SSet.boundary.ι_ι_assoc,SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    fin_cases i
    · exact e.tgt_eq
    · exact e.src_eq
theorem lift_of_cells {X P: SSet.{u}} (p: X ⟶ P) {K L: SSet.{u}} (i: K ⟶ L) [Mono i]
    (h: ∀ (d: ℕ) (x: L _⦋d⦌),x ∈ L.nonDegenerate d → x ∉ Set.range (i.app (op ⦋d⦌)) →
      HasLiftingProperty (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι p) :
    HasLiftingProperty i p := by
  let T: MorphismProperty SSet.{u} := MorphismProperty.ofHoms (fun _: Unit => p)
  have key: ∀ {A B: SSet.{u}} (f: A ⟶ B),HasLiftingProperty f p → T.llp f := by
    intro A B f hf _ _ g hg
    obtain ⟨⟩ := hg
    exact hf
  have hstep: ∀ d: ℕ,T.llp (SSet.relativeCellComplexOfMono.r i d) := fun d =>
    MorphismProperty.of_isPushout (SSet.relativeCellComplexOfMono.isPushout i d)
      (MorphismProperty.colimMap _ fun c =>
        key _ (h d c.as.simplex c.as.nonDegenerate c.as.notMem))
  have hT: T.llp i := MorphismProperty.transfiniteCompositionsOfShape_le T.llp ℕ _
    ⟨{ (SSet.relativeCellComplexOfMono i).toTransfiniteCompositionOfShape with
        map_mem := fun d _ => hstep d }⟩
  exact hT _ ⟨()⟩
theorem lift_skeleton {X P Q: SSet.{u}} (p: X ⟶ P) (m: ℕ)
    (hp: ∀ n ≤ m,HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p)
    (K: Q.Subcomplex) (hK: K ≤ Q.skeleton (m + 1)) :
    HasLiftingProperty (SSet.Subcomplex.homOfLE hK) p := by
  refine lift_of_cells p _ fun d x hx _ => hp d ?_
  have h1 := (SSet.Subcomplex.mem_nonDegenerate_iff _ x).1 hx
  exact Nat.lt_succ_iff.1 ((Q.mem_skeleton_obj_iff_of_nonDegenerate ⟨x.1,h1⟩ (m + 1)).1 x.2)
theorem exists_section_extending {X P: SSet.{u}} (p: X ⟶ P) (m: ℕ)
    (hp: ∀ n ≤ m,HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p)
    (K: P.Subcomplex) (hK: K ≤ P.skeleton (m + 1)) (t: (K: SSet.{u}) ⟶ X)
    (ht: t ≫ p = K.ι) :
    ∃ s: (P.skeleton (m + 1) : SSet.{u}) ⟶ X,s ≫ p = (P.skeleton (m + 1)).ι ∧
      SSet.Subcomplex.homOfLE hK ≫ s = t := by
  have h := lift_skeleton p m hp K hK
  have sq: CommSq t (SSet.Subcomplex.homOfLE hK) p (P.skeleton (m + 1)).ι := ⟨by
    rw [ht]
    rfl⟩
  exact ⟨sq.lift,sq.fac_right,sq.fac_left⟩
theorem exists_section {X P: SSet.{u}} (p: X ⟶ P) (m: ℕ)
    (hp: ∀ n ≤ m,HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p) :
    ∃ s: (P.skeleton (m + 1) : SSet.{u}) ⟶ X,s ≫ p = (P.skeleton (m + 1)).ι := by
  obtain ⟨s,hs,_⟩ := exists_section_extending p m hp ⊥ bot_le
    (SSet.Subcomplex.isInitialBot.to X) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨s,hs⟩
end Helper3d
namespace Helper3e
open MonoidalCategory
def Horns {X P: SSet.{u}} (p: X ⟶ P) : Prop := ∀ (n: ℕ) (i: Fin (n + 2)),
  HasLiftingProperty (Λ[n + 1,i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι p
structure Same {X P: SSet.{u}} (p: X ⟶ P) {k: ℕ} (x y: X _⦋k + 1⦌) : Prop where
  img: p.app _ x = p.app _ y
  face: ∀ i: Fin (k + 2),X.δ i x = X.δ i y
noncomputable def en (N: ℕ) (i: Fin 2) : (Δ[N] : SSet.{u}) ⟶ Δ[N] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))
theorem horn_one (i: Fin 2) : (Λ[1,i] : (Δ[1] : SSet.{u}).Subcomplex).ι =
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) := by
  apply SSet.horn.hom_ext' (n := 0)
  intro j hj
  rw [SSet.horn.ι_ι]
  have h2 := j.2
  fin_cases i
  · obtain rfl: j = 1 := Fin.ext (by
      have h3: (j: ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      change (j: ℕ) = 1
      omega)
    exact SSet.stdSimplex.δ_one_eq_const
  · obtain rfl: j = 0 := Fin.ext (by
      have h3: (j: ℕ) ≠ 1 := fun h => hj (Fin.ext h)
      change (j: ℕ) = 0
      omega)
    exact SSet.stdSimplex.δ_zero_eq_const
theorem horn_anodyne_lift {X P: SSet.{u}} (p: X ⟶ P) (hp: Horns p) {K L: SSet.{u}}
    (f: K ⟶ L) (hf: SSet.anodyneExtensions f) : HasLiftingProperty f p := by
  rw [SSet.anodyneExtensions_eq_llp_rlp] at hf
  refine hf _ ?_
  intro _ _ _ hg
  simp only [SSet.modelCategoryQuillen.J,MorphismProperty.iSup_iff] at hg
  obtain ⟨n,⟨i⟩⟩ := hg
  exact hp n i
theorem hep {X P: SSet.{u}} (p: X ⟶ P) (hp: Horns p) (N: ℕ) (i: Fin 2)
    (H: (Δ[N] : SSet.{u}) ⊗ Δ[1] ⟶ X) (z: Δ[N] ⟶ X) (hz: z ≫ p = en N i ≫ H ≫ p)
    (hb: (∂Δ[N] : (Δ[N] : SSet.{u}).Subcomplex).ι ≫ z =
      (∂Δ[N] : (Δ[N] : SSet.{u}).Subcomplex).ι ≫ en N i ≫ H) :
    ∃ H': (Δ[N] : SSet.{u}) ⊗ Δ[1] ⟶ X,H' ≫ p = H ≫ p ∧
      (∂Δ[N] : (Δ[N] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ H' =
        (∂Δ[N] : (Δ[N] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ H ∧ en N i ≫ H' = z := by
  let A: (Δ[N] : SSet.{u}).Subcomplex := ∂Δ[N]
  let T: (Δ[1] : SSet.{u}).Subcomplex := Λ[1,i]
  have hl: HasLiftingProperty (A.unionProd T).ι p :=
    horn_anodyne_lift p hp _ (SSet.anodyneExtensions_unionProd_ι A T (.horn_ι i))
  have hc: ∀ Z: SSet.{u},Z ◁ T.ι = CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.fst Z (T: SSet.{u}))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) := fun Z => by
    rw [show T.ι = _ from horn_one i]
    rfl
  have hZ: (Δ[N] : SSet.{u}) ◁ T.ι =
      CartesianMonoidalCategory.fst Δ[N] (T: SSet.{u}) ≫ en N i := by
    rw [hc]
    rfl
  have h1: A.ι ▷ (T: SSet.{u}) ≫ CartesianMonoidalCategory.fst Δ[N] (T: SSet.{u}) ≫ z =
      (A: SSet.{u}) ◁ T.ι ≫ A.ι ▷ Δ[1] ≫ H := by
    have h2: (A: SSet.{u}) ◁ T.ι ≫ A.ι ▷ Δ[1] =
        CartesianMonoidalCategory.fst (A: SSet.{u}) (T: SSet.{u}) ≫ A.ι ≫ en N i := by
      rw [hc]
      rfl
    rw [← Category.assoc ((A: SSet.{u}) ◁ T.ι),h2]
    exact congrArg
      (fun g => CartesianMonoidalCategory.fst (A: SSet.{u}) (T: SSet.{u}) ≫ g) hb
  have hpo := SSet.Subcomplex.unionProd.isPushout A T
  have sq: CommSq (hpo.desc _ _ h1) (A.unionProd T).ι p (H ≫ p) := ⟨by
    apply hpo.hom_ext
    · rw [hpo.inl_desc_assoc,SSet.Subcomplex.unionProd.ι₁_ι_assoc,hZ,Category.assoc,
        Category.assoc,hz]
    · rw [hpo.inr_desc_assoc,SSet.Subcomplex.unionProd.ι₂_ι_assoc,Category.assoc]⟩
  refine ⟨sq.lift,sq.fac_right,?_,?_⟩
  · have h3 := congrArg (fun g => SSet.Subcomplex.unionProd.ι₂ A T ≫ g) sq.fac_left
    simp only [hpo.inr_desc] at h3
    exact h3
  · have h3 := congrArg (fun g => SSet.Subcomplex.unionProd.ι₁ A T ≫ g) sq.fac_left
    simp only [hpo.inl_desc] at h3
    have h4: (Δ[N] : SSet.{u}) ◁ T.ι ≫ sq.lift =
        CartesianMonoidalCategory.fst Δ[N] (T: SSet.{u}) ≫ z := h3
    rw [hZ,Category.assoc] at h4
    have hm: SSet.stdSimplex.obj₀Equiv.symm i ∈ T.obj (op ⦋0⦌) := by
      change _ ∈ (Λ[1,i] : (Δ[1] : SSet.{u}).Subcomplex).obj _
      rw [SSet.mem_horn_iff]
      intro h
      have h5: ∀ i: Fin 2,i ≠ i + 1 := by decide
      rcases Set.eq_univ_iff_forall.1 h (i + 1) with ⟨a,ha⟩ | ha
      · exact h5 i ha
      · exact h5 i (Eq.symm ha)
    let v: (Δ[N] : SSet.{u}) ⟶ Δ[N] ⊗ (T: SSet.{u}) :=
      CartesianMonoidalCategory.lift (𝟙 _) (SSet.const ⟨SSet.stdSimplex.obj₀Equiv.symm i,hm⟩)
    exact congrArg (fun g => v ≫ g) h4
noncomputable def sh {X: SSet.{u}} {N: ℕ} (H: (Δ[N] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (i: Fin (N + 1)) : X _⦋N + 1⦌ :=
  H.app (op ⦋N + 1⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ i),
    SSet.stdSimplex.objMk₁ i.succ.castSucc)
noncomputable def endsHomotopy {X: SSet.{u}} {N: ℕ} (H: (Δ[N] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    SSet.Homotopy (en N 0 ≫ H) (en N 1 ≫ H) where
  h := H
  h₀ := rfl
  h₁ := rfl
  rel := by
    ext n q
    exact q.1.2.elim
theorem sh_eq {X: SSet.{u}} {N: ℕ} (H: (Δ[N] : SSet.{u}) ⊗ Δ[1] ⟶ X) (i: Fin (N + 1)) :
    (endsHomotopy H).toSimplicialObjectHomotopy.h i (SSet.yonedaEquiv (𝟙 (Δ[N] : SSet.{u}))) =
      sh H i := by
  change (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 (Δ[N] : SSet.{u}))) ▷ Δ[1] ≫ H).app _ _ = _
  rw [Equiv.symm_apply_apply,MonoidalCategory.id_whiskerRight,Category.id_comp]
  rfl
theorem sh_zero {X: SSet.{u}} {N: ℕ} (H: (Δ[N] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    X.δ 0 (sh H 0) = SSet.yonedaEquiv (en N 1 ≫ H) := by
  have h := ConcreteCategory.congr_hom
    ((endsHomotopy H).toSimplicialObjectHomotopy.h_zero_comp_δ_zero N)
    (SSet.yonedaEquiv (𝟙 (Δ[N] : SSet.{u})))
  rw [← sh_eq]
  refine Eq.trans h ?_
  rw [← SSet.yonedaEquiv_comp,Category.id_comp]
theorem sh_last {X: SSet.{u}} {N: ℕ} (H: (Δ[N] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    X.δ (Fin.last (N + 1)) (sh H (Fin.last N)) = SSet.yonedaEquiv (en N 0 ≫ H) := by
  have h := ConcreteCategory.congr_hom
    ((endsHomotopy H).toSimplicialObjectHomotopy.h_last_comp_δ_last N)
    (SSet.yonedaEquiv (𝟙 (Δ[N] : SSet.{u})))
  rw [← sh_eq]
  refine Eq.trans h ?_
  rw [← SSet.yonedaEquiv_comp,Category.id_comp]
theorem sh_mid {X: SSet.{u}} {N: ℕ} (H: (Δ[N + 1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (j: Fin (N + 1)) :
    X.δ j.castSucc.succ (sh H j.succ) = X.δ j.castSucc.succ (sh H j.castSucc) := by
  have h := ConcreteCategory.congr_hom
    ((endsHomotopy H).toSimplicialObjectHomotopy.h_succ_comp_δ_castSucc_succ j)
    (SSet.yonedaEquiv (𝟙 (Δ[N + 1] : SSet.{u})))
  rw [← sh_eq,← sh_eq]
  exact h
theorem not_surjective {N: ℕ} (i: Fin (N + 1)) (j: Fin (N + 2)) (h1: j ≠ i.castSucc)
    (h2: j ≠ i.succ) :
    ¬ Function.Surjective (fun a: Fin (N + 1) => i.predAbove (j.succAbove a)) := by
  intro hs
  have hm := Finite.injective_iff_surjective.2 hs
  obtain ⟨p,hp⟩ := Fin.exists_succAbove_eq h1.symm
  obtain ⟨q,hq⟩ := Fin.exists_succAbove_eq h2.symm
  have h3: p = q := by
    apply hm
    simp only
    rw [hp,hq]
    simp
  subst h3
  rw [hp] at hq
  exact (ne_of_lt (Fin.castSucc_lt_succ (i := i))) hq
theorem sh_side {X: SSet.{u}} {N: ℕ} (H H': (Δ[N] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hs: (∂Δ[N] : (Δ[N] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ H' =
      (∂Δ[N] : (Δ[N] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ H) (i: Fin (N + 1)) (j: Fin (N + 2))
    (h1: j ≠ i.castSucc) (h2: j ≠ i.succ) : X.δ j (sh H' i) = X.δ j (sh H i) := by
  let w: ((Δ[N] : SSet.{u}) ⊗ Δ[1]) _⦋N + 1⦌ :=
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ i),
      SSet.stdSimplex.objMk₁ i.succ.castSucc)
  have hw: ((Δ[N] : SSet.{u}).δ j w.1) ∈ (∂Δ[N] : (Δ[N] : SSet.{u}).Subcomplex).obj _ :=
    not_surjective i j h1 h2
  let v: ((∂Δ[N] : SSet.{u}) ⊗ Δ[1]) _⦋N⦌ := (⟨_,hw⟩,(Δ[1] : SSet.{u}).δ j w.2)
  have h3 := ConcreteCategory.congr_hom (congr_app hs (op ⦋N⦌)) v
  have h4: X.δ j (H'.app _ w) = H'.app _ (((Δ[N] : SSet.{u}) ⊗ Δ[1]).δ j w) :=
    (SSet.δ_naturality_apply H' j w).symm
  have h5: X.δ j (H.app _ w) = H.app _ (((Δ[N] : SSet.{u}) ⊗ Δ[1]).δ j w) :=
    (SSet.δ_naturality_apply H j w).symm
  exact h4.trans (Eq.trans h3 h5.symm)
theorem prism {X P: SSet.{u}} (p: X ⟶ P) {k: ℕ} {A: Type*} [AddCommGroup A]
    (κ: P _⦋k + 2⦌ → A) (b: X _⦋k + 1⦌ → A)
    (hκ: ∀ w: X _⦋k + 2⦌,∑ i: Fin (k + 3),(-1: ℤ) ^ (i: ℕ) • b (X.δ i w) = κ (p.app _ w))
    (H H': (Δ[k + 1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (hp: H' ≫ p = H ≫ p)
    (hs: (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ H' =
      (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ H) :
    b (SSet.yonedaEquiv (en (k + 1) 1 ≫ H')) - b (SSet.yonedaEquiv (en (k + 1) 1 ≫ H)) =
      b (SSet.yonedaEquiv (en (k + 1) 0 ≫ H')) - b (SSet.yonedaEquiv (en (k + 1) 0 ≫ H)) := by
  let D: Fin (k + 3) → Fin (k + 2) → A := fun j i => b (X.δ j (sh H' i)) - b (X.δ j (sh H i))
  have h1: ∀ i: Fin (k + 2),D i.castSucc i = D i.succ i := by
    intro i
    have h2: ∑ j: Fin (k + 3),(-1: ℤ) ^ (j: ℕ) • D j i = 0 := by
      have h3: p.app _ (sh H' i) = p.app _ (sh H i) :=
        ConcreteCategory.congr_hom (congr_app hp _) _
      simp only [D,smul_sub,Finset.sum_sub_distrib]
      rw [hκ,hκ,h3,sub_self]
    rw [Finset.sum_eq_add i.castSucc i.succ (ne_of_lt (Fin.castSucc_lt_succ (i := i)))] at h2
    · rcases neg_one_pow_eq_or ℤ (i: ℕ) with h | h
      · simp only [Fin.val_castSucc,Fin.val_succ,pow_succ,h,one_smul,one_mul,neg_smul] at h2
        exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h2)
      · simp only [Fin.val_castSucc,Fin.val_succ,pow_succ,h,one_smul,neg_mul_neg,one_mul,
          neg_smul] at h2
        exact (sub_eq_zero.1 (by rw [sub_eq_add_neg,add_comm]; exact h2)).symm
    · rintro j - ⟨h3,h4⟩
      simp only [D]
      rw [sh_side H H' hs i j h3 h4,sub_self,smul_zero]
    · simp
    · simp
  have h2: ∀ j: Fin (k + 1),D j.succ.castSucc j.succ = D j.castSucc.succ j.castSucc := by
    intro j
    have h3: j.succ.castSucc = j.castSucc.succ := (Fin.castSucc_succ j)
    simp only [D]
    rw [h3,sh_mid H' j,sh_mid H j]
  have h3: ∀ i: Fin (k + 2),D i.succ i = D 0 0 := by
    intro i
    induction i using Fin.induction with
    | zero => exact (h1 0).symm
    | succ j hj => rw [← h1,h2,hj]
  have h4 := h3 (Fin.last (k + 1))
  simp only [D] at h4
  rw [Fin.succ_last,sh_last,sh_last,sh_zero,sh_zero] at h4
  exact h4.symm
section transport
variable {X P: SSet.{u}} (p: X ⟶ P) {k: ℕ} {A: Type*} [AddCommGroup A]
  (κ: P _⦋k + 2⦌ → A) (b: X _⦋k + 1⦌ → A)
def Moves (z x: (Δ[k + 1] : SSet.{u}) ⟶ X) : Prop :=
  ∀ z₁: (Δ[k + 1] : SSet.{u}) ⟶ X,z₁ ≫ p = z ≫ p →
    (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ z₁ =
      (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ z →
    ∃ x₁: (Δ[k + 1] : SSet.{u}) ⟶ X,x₁ ≫ p = x ≫ p ∧
      (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ x₁ =
        (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ x ∧
      b (SSet.yonedaEquiv x₁) - b (SSet.yonedaEquiv x) =
        b (SSet.yonedaEquiv z₁) - b (SSet.yonedaEquiv z)
theorem Moves.trans {x y z: (Δ[k + 1] : SSet.{u}) ⟶ X} (h: Moves p b x y)
    (h': Moves p b y z) : Moves p b x z := by
  intro x₁ h1 h2
  obtain ⟨y₁,h3,h4,h5⟩ := h x₁ h1 h2
  obtain ⟨z₁,h6,h7,h8⟩ := h' y₁ h3 h4
  exact ⟨z₁,h6,h7,h8.trans h5⟩
theorem move (hp: Horns p)
    (hκ: ∀ w: X _⦋k + 2⦌,∑ i: Fin (k + 3),(-1: ℤ) ^ (i: ℕ) • b (X.δ i w) = κ (p.app _ w))
    (H: (Δ[k + 1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    Moves p b (en (k + 1) 0 ≫ H) (en (k + 1) 1 ≫ H) ∧
      Moves p b (en (k + 1) 1 ≫ H) (en (k + 1) 0 ≫ H) := by
  have key: ∀ (H': (Δ[k + 1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (i: Fin 2),
      (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ H' =
        (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ H →
      (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ en (k + 1) i ≫ H' =
        (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ en (k + 1) i ≫ H := by
    intro H' i h
    exact congrArg (fun g => CartesianMonoidalCategory.lift (𝟙 _)
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ g) h
  constructor
  · intro z₁ h1 h2
    obtain ⟨H',h3,h4,h5⟩ := hep p hp (k + 1) 0 H z₁ (by rw [h1,Category.assoc]) h2
    refine ⟨en (k + 1) 1 ≫ H',by rw [Category.assoc,h3,Category.assoc],key H' 1 h4,?_⟩
    rw [prism p κ b hκ H H' h3 h4,h5]
  · intro z₁ h1 h2
    obtain ⟨H',h3,h4,h5⟩ := hep p hp (k + 1) 1 H z₁ (by rw [h1,Category.assoc]) h2
    refine ⟨en (k + 1) 0 ≫ H',by rw [Category.assoc,h3,Category.assoc],key H' 0 h4,?_⟩
    rw [← prism p κ b hκ H H' h3 h4,h5]
end transport
section edges
variable {X: SSet.{u}} [X.KanComplex]
theorem fill_zero {x y z: X _⦋0⦌} (e: SSet.Edge x y) (f: SSet.Edge x z) :
    Nonempty (SSet.Edge y z) := by
  have hsq: SSet.stdSimplex.δ (1: Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
      SSet.stdSimplex.δ (1: Fin 2) ≫ SSet.yonedaEquiv.symm f.edge := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm,SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      e.src_eq,f.src_eq]
  obtain ⟨σ,hσ⟩ := SSet.KanComplex.hornFilling (SSet.horn₂₀.isPushout.desc _ _ hsq)
  have h2: SSet.stdSimplex.δ (2: Fin 3) ≫ σ = SSet.yonedaEquiv.symm e.edge := by
    rw [← SSet.horn.ι_ι 0 2 (by simp),Category.assoc,← hσ]
    exact SSet.horn₂₀.isPushout.inl_desc _ _ hsq
  have h1: SSet.stdSimplex.δ (1: Fin 3) ≫ σ = SSet.yonedaEquiv.symm f.edge := by
    rw [← SSet.horn.ι_ι 0 1 (by simp),Category.assoc,← hσ]
    exact SSet.horn₂₀.isPushout.inr_desc _ _ hsq
  have h2' := congrArg SSet.yonedaEquiv h2
  have h1' := congrArg SSet.yonedaEquiv h1
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp,Equiv.apply_symm_apply] at h1' h2'
  refine ⟨SSet.Edge.mk (X.δ 0 (SSet.yonedaEquiv σ)) ?_ ?_⟩
  · have h3 := X.δ_comp_δ_apply (i := 0) (j := 1) (by simp) (SSet.yonedaEquiv σ)
    have h4 := e.tgt_eq
    rw [← h2'] at h4
    exact h3.symm.trans h4
  · have h3 := X.δ_comp_δ_apply (i := 0) (j := 0) (by simp) (SSet.yonedaEquiv σ)
    have h4 := f.tgt_eq
    rw [← h1'] at h4
    exact h3.symm.trans h4
theorem edge_symm {x y: X _⦋0⦌} (e: SSet.Edge x y) : Nonempty (SSet.Edge y x) :=
  fill_zero e (SSet.Edge.id x)
theorem edge_trans {x y z: X _⦋0⦌} (e: SSet.Edge x y) (f: SSet.Edge y z) :
    Nonempty (SSet.Edge x z) := by
  obtain ⟨e'⟩ := edge_symm e
  exact fill_zero e' f
theorem edge [X.IsConnected] (x y: X _⦋0⦌) : Nonempty (SSet.Edge x y) := by
  have h := (SSet.π₀.mk_eq_mk_iff x y).1 (Subsingleton.elim _ _)
  induction h with
  | rel x y h => exact h
  | refl x => exact ⟨SSet.Edge.id x⟩
  | symm x y _ h => exact edge_symm h.some
  | trans x y z _ _ h h' => exact edge_trans h.some h'.some
end edges
section contraction
def contr (N: ℕ) : (Δ[N] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[N] where
  app n := TypeCat.ofHom fun q => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun := fun j => if (SSet.stdSimplex.objEquiv q.2).toOrderHom j = 1 then
        (SSet.stdSimplex.objEquiv q.1).toOrderHom j else 0
      monotone' := fun i j hij => by
        have h1 := (SSet.stdSimplex.objEquiv q.1).toOrderHom.monotone hij
        have h2 := (SSet.stdSimplex.objEquiv q.2).toOrderHom.monotone hij
        dsimp only
        split_ifs with h3 h4
        · exact h1
        · exfalso
          apply h4
          rw [h3] at h2
          exact le_antisymm (Fin.le_last _) h2
        · exact Fin.zero_le _
        · exact le_rfl })
  naturality n m θ := by
    ext q
    rfl
theorem en_one_contr (N: ℕ) : en N 1 ≫ contr N = 𝟙 (Δ[N] : SSet.{u}) := by
  ext n q
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  ext j
  have h: (if (1: Fin 2) = 1 then (SSet.stdSimplex.objEquiv q).toOrderHom j else 0) =
      (SSet.stdSimplex.objEquiv q).toOrderHom j := if_pos rfl
  exact congrArg Fin.val h
theorem en_zero_contr (N: ℕ) : en N 0 ≫ contr N =
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[N] : SSet.{u}) ⟶ Δ[N]) := by
  ext n q
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  ext j
  have h: (if (0: Fin 2) = 1 then (SSet.stdSimplex.objEquiv q).toOrderHom j else 0) = 0 :=
    if_neg (by decide)
  exact congrArg Fin.val h
noncomputable def pt {X: SSet.{u}} (N: ℕ) (x: X _⦋0⦌) : (Δ[N] : SSet.{u}) ⟶ X :=
  (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[N] : SSet.{u}) ⟶ Δ[0]) ≫
    SSet.yonedaEquiv.symm x
theorem const_comp {X: SSet.{u}} (N M: ℕ) (v: (Δ[M] : SSet.{u}) _⦋0⦌) (f: Δ[M] ⟶ X) :
    (SSet.const v: (Δ[N] : SSet.{u}) ⟶ Δ[M]) ≫ f =
      pt N (SSet.yonedaEquiv ((SSet.const v: (Δ[0] : SSet.{u}) ⟶ Δ[M]) ≫ f)) := by
  rw [pt,Equiv.symm_apply_apply]
  rfl
end contraction
section final
variable {X P: SSet.{u}} (p: X ⟶ P) {k: ℕ} {A: Type*} [AddCommGroup A]
  (κ: P _⦋k + 2⦌ → A) (b: X _⦋k + 1⦌ → A)
theorem moves_all [X.KanComplex] [X.IsConnected] (hp: Horns p)
    (hκ: ∀ w: X _⦋k + 2⦌,∑ i: Fin (k + 3),(-1: ℤ) ^ (i: ℕ) • b (X.δ i w) = κ (p.app _ w))
    (z x: (Δ[k + 1] : SSet.{u}) ⟶ X) : Moves p b z x := by
  have h1: ∀ z: (Δ[k + 1] : SSet.{u}) ⟶ X,∃ v: X _⦋0⦌,
      Moves p b (pt (k + 1) v) z ∧ Moves p b z (pt (k + 1) v) := by
    intro z
    have h := move p κ b hp hκ (contr (k + 1) ≫ z)
    rw [← Category.assoc,← Category.assoc,en_one_contr,en_zero_contr,Category.id_comp,
      const_comp] at h
    exact ⟨_,h⟩
  have h2: ∀ v w: X _⦋0⦌,Moves p b (pt (k + 1) v) (pt (k + 1) w) := by
    intro v w
    obtain ⟨e⟩ := edge v w
    have h := (move p κ b hp hκ (CartesianMonoidalCategory.snd (Δ[k + 1] : SSet.{u}) Δ[1] ≫
      SSet.yonedaEquiv.symm e.edge)).1
    have h3: ∀ i: Fin 2,en (k + 1) i ≫
        CartesianMonoidalCategory.snd (Δ[k + 1] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm e.edge =
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : (Δ[k + 1] : SSet.{u}) ⟶ Δ[1]) ≫
            SSet.yonedaEquiv.symm e.edge := fun _ => rfl
    have h4: en (k + 1) 0 ≫ CartesianMonoidalCategory.snd (Δ[k + 1] : SSet.{u}) Δ[1] ≫
        SSet.yonedaEquiv.symm e.edge = pt (k + 1) v := by
      rw [h3 0,const_comp,← SSet.stdSimplex.δ_one_eq_const,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm,Equiv.apply_symm_apply,e.src_eq]
    have h5: en (k + 1) 1 ≫ CartesianMonoidalCategory.snd (Δ[k + 1] : SSet.{u}) Δ[1] ≫
        SSet.yonedaEquiv.symm e.edge = pt (k + 1) w := by
      rw [h3 1,const_comp,← SSet.stdSimplex.δ_zero_eq_const,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm,Equiv.apply_symm_apply,e.tgt_eq]
    rw [h4,h5] at h
    exact h
  obtain ⟨v,_,h3⟩ := h1 z
  obtain ⟨w,h4,_⟩ := h1 x
  exact (h3.trans p b (h2 v w)).trans p b h4
theorem same_iff {x y: X _⦋k + 1⦌} : Same p x y ↔
    SSet.yonedaEquiv.symm y ≫ p = SSet.yonedaEquiv.symm x ≫ p ∧
      (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ SSet.yonedaEquiv.symm y =
        (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ SSet.yonedaEquiv.symm x := by
  have h1: ∀ z: X _⦋k + 1⦌,SSet.yonedaEquiv (SSet.yonedaEquiv.symm z ≫ p) = p.app _ z :=
    fun z => by rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
  have h2: ∀ (z: X _⦋k + 1⦌) (i: Fin (k + 2)),SSet.boundary.ι i ≫
      (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ SSet.yonedaEquiv.symm z =
        SSet.yonedaEquiv.symm (X.δ i z) := fun z i => by
    rw [SSet.boundary.ι_ι_assoc,SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
  constructor
  · intro h
    refine ⟨SSet.yonedaEquiv.injective (by rw [h1,h1,h.img]),SSet.boundary.hom_ext fun i => ?_⟩
    rw [h2,h2,h.face]
  · rintro ⟨h,h'⟩
    refine ⟨by rw [← h1,← h1,h],fun i => SSet.yonedaEquiv.symm.injective ?_⟩
    rw [← h2,← h2,h']
theorem transport [X.KanComplex] [X.IsConnected] (hp: Horns p)
    (hκ: ∀ w: X _⦋k + 2⦌,∑ i: Fin (k + 3),(-1: ℤ) ^ (i: ℕ) • b (X.δ i w) = κ (p.app _ w))
    (z₀ z₁ x₀: X _⦋k + 1⦌) (h: Same p z₀ z₁) :
    ∃ x₁,Same p x₀ x₁ ∧ b x₁ - b x₀ = b z₁ - b z₀ := by
  obtain ⟨h1,h2⟩ := (same_iff p).1 h
  obtain ⟨x₁,h3,h4,h5⟩ := moves_all p κ b hp hκ (SSet.yonedaEquiv.symm z₀)
    (SSet.yonedaEquiv.symm x₀) _ h1 h2
  refine ⟨SSet.yonedaEquiv x₁,(same_iff p).2 ?_,?_⟩
  · rw [Equiv.symm_apply_apply]
    exact ⟨h3,h4⟩
  · simpa only [Equiv.apply_symm_apply] using h5
end final
end Helper3e
namespace Helper1e
open MonoidalCategory
section Prism
theorem prism_hom {C: Type*} [Category* C] [Preadditive C] [Limits.HasCoproducts.{u} C] (R M: C)
    {V V': SSet.{u}} {f g: V ⟶ V'} (K: SimplicialObject.Homotopy f g) (n: ℕ)
    (φ: V' _⦋n + 1⦌ → (R ⟶ M))
    (hφ: ∀ w: V' _⦋n + 2⦌,∑ i: Fin (n + 3),(-1: ℤ) ^ (i: ℕ) • φ (V'.δ i w) = 0)
    (x: V _⦋n + 1⦌) : φ (f.app _ x) - φ (g.app _ x) = ∑ i: Fin (n + 2),(-1: ℤ) ^ (i: ℕ) •
      ∑ k: Fin (n + 1),- ((-1: ℤ) ^ (k: ℕ) • φ (K.h k (V.δ i x))) := by
  let Φ: (V'.chainComplex R).X (n + 1) ⟶ M := Limits.Sigma.desc φ
  have hΦ: ∀ v,V'.ιChainComplex v ≫ Φ = φ v := fun v => Limits.Sigma.ι_desc _ _
  have hd: (V'.chainComplex R).d (n + 2) (n + 1) ≫ Φ = 0 := by
    apply SSet.chainComplex_hom_ext
    intro v
    rw [SSet.ιChainComplex_d_assoc,Limits.comp_zero,Preadditive.sum_comp]
    refine Eq.trans ?_ (hφ v)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.zsmul_comp,hΦ]
  let G: ∀ k: Fin (n + 1),(V.chainComplex R).X n ⟶ (V'.chainComplex R).X (n + 1) :=
    fun k => (Limits.sigmaConst.obj R).map (K.h k)
  have hG: ∀ (k: Fin (n + 1)) (v: V _⦋n⦌),V.ιChainComplex v ≫ G k =
      V'.ιChainComplex (K.h k v) := by
    intro k v
    change Limits.Sigma.ι (fun _: V _⦋n⦌ => R) v ≫ Limits.Sigma.map' (K.h k) (fun _ => 𝟙 R) =
      Limits.Sigma.ι (fun _: V' _⦋n + 1⦌ => R) (K.h k v)
    rw [Limits.Sigma.ι_comp_map',Category.id_comp]
  let E := K.sSetChainComplexMap R
  have h5: E.hom n (n + 1) = -∑ k: Fin (n + 1),((-1: ℤ) ^ (k: ℕ)) • G k :=
    SimplicialObject.Homotopy.ToChainHomotopy.hom_eq _ n
  have hE: ∀ v: V _⦋n⦌,V.ιChainComplex v ≫ E.hom n (n + 1) ≫ Φ =
      ∑ k: Fin (n + 1),- ((-1: ℤ) ^ (k: ℕ) • φ (K.h k v)) := by
    intro v
    rw [← Category.assoc,h5,Preadditive.comp_neg,Preadditive.comp_sum,Preadditive.neg_comp,
      Preadditive.sum_comp,Finset.sum_neg_distrib]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
    rw [Preadditive.comp_zsmul,hG,Preadditive.zsmul_comp,hΦ]
  have h3 := congrArg (fun z => V.ιChainComplex x ≫ z ≫ Φ) (E.comm (n + 1))
  rw [dNext_eq (i' := n) (w := by simp),prevD_eq (j' := n + 2) (w := by simp)] at h3
  simp only [Preadditive.add_comp,Preadditive.comp_add,Category.assoc,hd,
    Limits.comp_zero,SSet.ι_chainComplexMap_f_assoc,hΦ] at h3
  rw [h3,SSet.ιChainComplex_d_assoc,Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp,hE,add_zero,add_sub_cancel_right]
theorem prism {T: Type u} [AddCommGroup T]
    {V V': SSet.{u}} {f g: V ⟶ V'} (K: SimplicialObject.Homotopy f g) (n: ℕ)
    (φ: V' _⦋n + 1⦌ → T)
    (hφ: ∀ w: V' _⦋n + 2⦌,∑ i: Fin (n + 3),(-1: ℤ) ^ (i: ℕ) • φ (V'.δ i w) = 0)
    (x: V _⦋n + 1⦌) : φ (f.app _ x) - φ (g.app _ x) = ∑ i: Fin (n + 2),(-1: ℤ) ^ (i: ℕ) •
      ∑ k: Fin (n + 1),- ((-1: ℤ) ^ (k: ℕ) • φ (K.h k (V.δ i x))) := by
  let R: ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)
  let ψ: T →+ (R ⟶ ModuleCat.of ℤ T) := AddMonoidHom.mk' (fun t => ModuleCat.ofHom
    ((LinearMap.toSpanSingleton ℤ T t) ∘ₗ ULift.moduleEquiv.toLinearMap)) fun a b => by
      refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
      exact smul_add z.down a b
  let ev: (R ⟶ ModuleCat.of ℤ T) →+ T :=
    AddMonoidHom.mk' (fun m => m.hom (ULift.up 1)) fun _ _ => rfl
  have hev: ∀ t,ev (ψ t) = t := fun t => one_smul ℤ t
  have h := congrArg ev (prism_hom R (ModuleCat.of ℤ T) K n (fun w => ψ (φ w)) (fun w => by
    rw [← map_zero ψ,← hφ w,map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_zsmul ψ _ _).symm) x)
  simpa only [map_sub,map_sum,map_zsmul,map_neg,hev] using h
theorem homotopy_apply {V V': SSet.{u}} {f g: V ⟶ V'} (H: SSet.Homotopy f g) {n: ℕ}
    (k: Fin (n + 1)) (v: V _⦋n⦌) : ∃ (θ: ⦋n + 1⦌ ⟶ ⦋n⦌) (t: (Δ[1] : SSet.{u}) _⦋n + 1⦌),
      H.toSimplicialObjectHomotopy.h k v = H.h.app _ (V.map θ.op v,t) := by
  refine ⟨SSet.stdSimplex.objEquiv.{u} (SSet.prodStdSimplex.nonDegenerateEquiv₁.{u} k).1.1,
    (SSet.prodStdSimplex.nonDegenerateEquiv₁.{u} k).1.2,?_⟩
  rfl
end Prism
section Fill
open Tower
variable {X P: SSet.{u}} (p: X ⟶ P)
theorem fill_sum (k: ℕ) (hH: Horns p) {T: Type*} [AddCommGroup T] (g: X _⦋k + 1⦌ → T)
    (κ': P _⦋k + 2⦌ → T) (hg: ∀ x y,Same p x y → g x = g y)
    (hgκ: ∀ w: X _⦋k + 2⦌,
      ∑ i: Fin (k + 3),(-1: ℤ) ^ (i: ℕ) • g (X.δ i w) = κ' (p.app _ w))
    {L: SSet.{u}} (S: L.Subcomplex) (H: (S: SSet.{u}) ⟶ X) (r: L ⟶ P) (hr: H ≫ p = S.ι ≫ r)
    (w: L _⦋k + 2⦌) (hw: ∀ i,L.δ i w ∈ S.obj _) :
    ∑ i: Fin (k + 3),(-1: ℤ) ^ (i: ℕ) • g (H.app _ ⟨L.δ i w,hw i⟩) = κ' (r.app _ w) := by
  have hrng: SSet.Subcomplex.range ((Λ[k + 2,0] : (Δ[k + 2] : SSet.{u}).Subcomplex).ι ≫
      SSet.yonedaEquiv.symm w) ≤ S := by
    rintro ⟨m⟩ _ ⟨⟨z,hz⟩,rfl⟩
    induction m using SimplexCategory.rec with
    | _ m =>
      obtain ⟨j,_,hj⟩ := (SSet.mem_horn_iff_notMem_range z 0).1 hz
      obtain ⟨θ',hθ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective'
        (SSet.stdSimplex.objEquiv z) j fun x hx => hj ⟨x,hx⟩
      change L.map (SSet.stdSimplex.objEquiv z).op w ∈ S.obj _
      rw [hθ,op_comp,Functor.map_comp]
      exact S.map θ'.op (hw j)
  let j: ((Λ[k + 2,0] : (Δ[k + 2] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ (S: SSet.{u}) :=
    SSet.Subcomplex.lift _ hrng
  have hsq: (j ≫ H) ≫ p = (Λ[k + 2,0] : (Δ[k + 2] : SSet.{u}).Subcomplex).ι ≫
      SSet.yonedaEquiv.symm (r.app _ w) := by
    rw [Category.assoc,hr]
    ext m z
    exact ConcreteCategory.congr_hom (r.naturality (SSet.stdSimplex.objEquiv z.1).op) w
  have := hH (k + 1) 0
  have sq: CommSq (j ≫ H) (Λ[k + 2,0] : (Δ[k + 2] : SSet.{u}).Subcomplex).ι p
    (SSet.yonedaEquiv.symm (r.app _ w)) := ⟨hsq⟩
  obtain ⟨w',hw'⟩ : ∃ w': X _⦋k + 2⦌,SSet.yonedaEquiv.symm w' = sq.lift :=
    ⟨SSet.yonedaEquiv sq.lift,Equiv.symm_apply_apply _ _⟩
  have hl := sq.fac_left
  have hr' := sq.fac_right
  rw [← hw'] at hl hr'
  have h1: p.app _ w' = r.app _ w := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hr' (op ⦋k + 2⦌))
      (SSet.stdSimplex.objEquiv.symm (𝟙 _))
    have h': p.app _ (X.map (𝟙 _) w') = P.map (𝟙 _) (r.app _ w) := h
    simpa using h'
  have h2: ∀ i: Fin (k + 3),i ≠ 0 → X.δ i w' = H.app _ ⟨L.δ i w,hw i⟩ := by
    intro i hi
    have hz: (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i) : (Δ[k + 2] : SSet.{u}) _⦋k + 1⦌) ∈
        (Λ[k + 2,0] : (Δ[k + 2] : SSet.{u}).Subcomplex).obj _ := by
      rw [SSet.mem_horn_iff_notMem_range]
      refine ⟨i,hi,?_⟩
      rintro ⟨x,hx⟩
      exact Fin.succAbove_ne i x hx
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋k + 1⦌)) ⟨_,hz⟩
  have hHδ: ∀ {n: ℕ} (i: Fin (n + 2)) (z: (S: SSet.{u}) _⦋n + 1⦌),
      X.δ i (H.app _ z) = H.app _ ⟨L.δ i z.1,S.map _ z.2⟩ := fun i z =>
    (ConcreteCategory.congr_hom (H.naturality (SimplexCategory.δ i).op) z).symm
  rw [← h1,← hgκ w']
  refine Finset.sum_congr rfl fun i _ => congrArg (fun z => (-1: ℤ) ^ (i: ℕ) • z) ?_
  by_cases hi: i = 0
  · subst hi
    refine hg _ _ ⟨?_,fun i => ?_⟩
    · have h3: p.app _ (H.app _ ⟨L.δ 0 w,hw 0⟩) = r.app _ (L.δ 0 w) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋k + 1⦌)) ⟨L.δ 0 w,hw 0⟩
      have h4: r.app _ (L.δ 0 w) = P.δ 0 (r.app _ w) :=
        ConcreteCategory.congr_hom (r.naturality (SimplexCategory.δ 0).op) w
      have h5: p.app _ (X.δ 0 w') = P.δ 0 (p.app _ w') :=
        ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ 0).op) w'
      rw [h3,h4,h5,h1]
    · have h3 := X.δ_comp_δ_apply (i := 0) (j := i) (Fin.zero_le _) w'
      have h4 := L.δ_comp_δ_apply (i := 0) (j := i) (Fin.zero_le _) w
      have h5: X.δ 0 (H.app _ ⟨L.δ i.succ w,hw i.succ⟩) =
          H.app _ ⟨L.δ 0 (L.δ i.succ w),S.map _ (hw i.succ)⟩ := hHδ 0 ⟨_,hw i.succ⟩
      have h6: X.δ i (H.app _ ⟨L.δ 0 w,hw 0⟩) =
          H.app _ ⟨L.δ i (L.δ 0 w),S.map _ (hw 0)⟩ := hHδ i ⟨_,hw 0⟩
      refine h6.trans ((congrArg _ (Subtype.ext h4.symm)).trans (h5.symm.trans ?_))
      rw [← h2 i.succ (Fin.succ_ne_zero i)]
      exact h3
  · rw [h2 i hi]
end Fill
section Homotopy
open MonoidalCategory
theorem skeleton_map {L L': SSet.{u}} (f: L ⟶ L') (n: ℕ) {m: SimplexCategoryᵒᵖ} {x: L.obj m}
    (hx: x ∈ (L.skeleton n).obj m) : f.app m x ∈ (L'.skeleton n).obj m := by
  have h: L.skeleton n ≤ (L'.skeleton n).preimage f := by
    refine iSup_le fun i => iSup_le fun y => ?_
    rw [SSet.Subcomplex.ofSimplex_le_iff]
    exact L'.mem_skeleton (f.app _ y.1) i.2
  exact h m hx
theorem pair_degenerate {X: SSet.{u}} {n m: ℕ} (hm: m < n) (x: X _⦋m⦌) (θ: ⦋n + 1⦌ ⟶ ⦋m⦌)
    (t: (Δ[1] : SSet.{u}) _⦋n + 1⦌) :
    ((X.map θ.op x,t) : (X ⊗ (Δ[1] : SSet.{u}) : SSet.{u}) _⦋n + 1⦌) ∈
      (X ⊗ (Δ[1] : SSet.{u}) : SSet.{u}).degenerate (n + 1) := by
  let τ: ⦋n + 1⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv t
  have hi: ∃ i: Fin (n + 1),θ.toOrderHom i.castSucc = θ.toOrderHom i.succ ∧
      τ.toOrderHom i.castSucc = τ.toOrderHom i.succ := by
    by_contra hne
    have h1: ∀ i: Fin (n + 2),(i: ℕ) ≤ (θ.toOrderHom i: ℕ) + (τ.toOrderHom i: ℕ) := by
      intro i
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have h2: (θ.toOrderHom i.castSucc: ℕ) ≤ θ.toOrderHom i.succ :=
          θ.toOrderHom.monotone (Fin.castSucc_lt_succ).le
        have h3: (τ.toOrderHom i.castSucc: ℕ) ≤ τ.toOrderHom i.succ :=
          τ.toOrderHom.monotone (Fin.castSucc_lt_succ).le
        have h4: ¬ ((θ.toOrderHom i.castSucc: ℕ) = θ.toOrderHom i.succ ∧
            (τ.toOrderHom i.castSucc: ℕ) = τ.toOrderHom i.succ) := fun h =>
          hne ⟨i,Fin.ext h.1,Fin.ext h.2⟩
        rw [Fin.val_castSucc] at ih
        rw [Fin.val_succ]
        omega
    have h2 := h1 (Fin.last (n + 1))
    have h3: (θ.toOrderHom (Fin.last (n + 1)) : ℕ) < m + 1 := (θ.toOrderHom (Fin.last (n + 1))).2
    have h4: (τ.toOrderHom (Fin.last (n + 1)) : ℕ) < 2 := (τ.toOrderHom (Fin.last (n + 1))).2
    rw [Fin.val_last] at h2
    omega
  obtain ⟨i,h1,h2⟩ := hi
  obtain ⟨θ',hθ⟩ := SimplexCategory.eq_σ_comp_of_not_injective' θ i h1
  obtain ⟨τ',hτ⟩ := SimplexCategory.eq_σ_comp_of_not_injective' τ i h2
  have h3: ((X.map θ.op x,t) : (X ⊗ (Δ[1] : SSet.{u}) : SSet.{u}) _⦋n + 1⦌) =
      (X ⊗ (Δ[1] : SSet.{u}) : SSet.{u}).σ i (X.map θ'.op x,SSet.stdSimplex.objEquiv.symm τ') := by
    refine Prod.ext ?_ ?_
    · change X.map θ.op x = X.map (SimplexCategory.σ i).op (X.map θ'.op x)
      rw [hθ,op_comp,Functor.map_comp]
      rfl
    · apply SSet.stdSimplex.objEquiv.injective
      exact hτ
  rw [h3]
  exact SSet.σ_mem_degenerate _ i _
def cst (a: Fin 2) (n: SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{u}).obj n :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋1⦌ a)
theorem cst_ne (n: SimplexCategoryᵒᵖ) : cst.{u} 1 n ≠ cst.{u} 0 n := by
  intro h
  have h1 := SSet.stdSimplex.objEquiv.symm.injective h
  have h2 := congrArg (fun f: n.unop ⟶ ⦋1⦌ => f.toOrderHom 0) h1
  exact absurd h2 (by simp)
theorem exists_homotopy {X P: SSet.{u}} (p: X ⟶ P) (m: ℕ)
    (hp: ∀ n ≤ m,HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p)
    (s: (P.skeleton (m + 1) : SSet.{u}) ⟶ X) (hs: s ≫ p = (P.skeleton (m + 1)).ι) :
    ∃ H: ((X ⊗ (Δ[1] : SSet.{u}) : SSet.{u}).skeleton (m + 1) : SSet.{u}) ⟶ X,
      H ≫ p = ((X ⊗ (Δ[1] : SSet.{u}) : SSet.{u}).skeleton (m + 1)).ι ≫
        SemiCartesianMonoidalCategory.fst X (Δ[1] : SSet.{u}) ≫ p ∧
      (∀ n (x: X.obj n) h h',H.app n ⟨(SSet.ι₀ (X := X)).app n x,h⟩ = s.app n ⟨p.app n x,h'⟩) ∧
      ∀ n (x: X.obj n) h,H.app n ⟨(SSet.ι₁ (X := X)).app n x,h⟩ = x := by
  classical
  let W: SSet.{u} := X ⊗ (Δ[1] : SSet.{u})
  let r: W ⟶ P := SemiCartesianMonoidalCategory.fst X (Δ[1] : SSet.{u}) ≫ p
  let K: W.Subcomplex :=
    { obj := fun n => {z | z ∈ (W.skeleton (m + 1)).obj n ∧ (z.2 = cst 0 n ∨ z.2 = cst 1 n)}
      map := fun {n n'} θ z hz => ⟨(W.skeleton (m + 1)).map θ hz.1,by
        have h1: (W.map θ z).2 = (Δ[1] : SSet.{u}).map θ z.2 := rfl
        rw [h1]
        rcases hz.2 with h | h
        · rw [h]
          exact Or.inl rfl
        · rw [h]
          exact Or.inr rfl⟩ }
  have hK: K ≤ W.skeleton (m + 1) := fun n z hz => hz.1
  let t: (K: SSet.{u}) ⟶ X :=
    { app := fun n => TypeCat.ofHom fun z => if z.1.2 = cst 0 n then
        s.app n ⟨r.app n z.1,skeleton_map r (m + 1) z.2.1⟩ else z.1.1
      naturality := fun n n' θ => by
        ext z
        change (if (Δ[1] : SSet.{u}).map θ z.1.2 = cst 0 n' then
            s.app n' ⟨r.app n' (W.map θ z.1),_⟩ else X.map θ z.1.1) =
          X.map θ (if z.1.2 = cst 0 n then s.app n ⟨r.app n z.1,_⟩ else z.1.1)
        rcases z.2.2 with h | h
        · have h1: (Δ[1] : SSet.{u}).map θ z.1.2 = cst 0 n' := by
            rw [h]
            rfl
          rw [if_pos h,if_pos h1]
          refine Eq.trans (congrArg _ (Subtype.ext ?_)) (ConcreteCategory.congr_hom (s.naturality θ)
            ⟨r.app n z.1,skeleton_map r (m + 1) z.2.1⟩)
          exact ConcreteCategory.congr_hom (r.naturality θ) z.1
        · have h1: (Δ[1] : SSet.{u}).map θ z.1.2 = cst 1 n' := by
            rw [h]
            rfl
          have h2: ¬ (Δ[1] : SSet.{u}).map θ z.1.2 = cst 0 n' := fun h3 => cst_ne n' (h1.symm.trans h3)
          have h3: ¬ z.1.2 = cst 0 n := fun h3 => cst_ne n (h.symm.trans h3)
          rw [if_neg h2,if_neg h3] }
  have ht: t ≫ p = SSet.Subcomplex.homOfLE hK ≫ (W.skeleton (m + 1)).ι ≫ r := by
    ext n z
    change p.app n (if z.1.2 = cst 0 n then
      s.app n ⟨r.app n z.1,skeleton_map r (m + 1) z.2.1⟩ else z.1.1) = r.app n z.1
    split_ifs with h
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hs n)
        ⟨r.app n z.1,skeleton_map r (m + 1) z.2.1⟩
    · rfl
  have := Helper3d.lift_skeleton p m hp K hK
  have sq: CommSq t (SSet.Subcomplex.homOfLE hK) p ((W.skeleton (m + 1)).ι ≫ r) := ⟨ht⟩
  refine ⟨sq.lift,sq.fac_right,fun n x h h' => ?_,fun n x h => ?_⟩
  · have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left n)
      ⟨(SSet.ι₀ (X := X)).app n x,h,Or.inl rfl⟩
    refine Eq.trans h1 ?_
    exact if_pos rfl
  · have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left n)
      ⟨(SSet.ι₁ (X := X)).app n x,h,Or.inr rfl⟩
    refine Eq.trans h1 ?_
    exact if_neg (cst_ne n)
noncomputable def cylHomotopy (X: SSet.{u}) :
    SSet.Homotopy (SSet.ι₀ (X := X)) (SSet.ι₁ (X := X)) where
  h := 𝟙 _
  h₀ := Category.comp_id _
  h₁ := Category.comp_id _
  rel := by
    ext n q <;> exact q.1.2.elim
theorem cyl_degenerate (X: SSet.{u}) {n: ℕ} (k: Fin (n + 1)) {x: X _⦋n⦌}
    (hx: x ∈ X.degenerate n) : (cylHomotopy X).toSimplicialObjectHomotopy.h k x ∈
      (X ⊗ (Δ[1] : SSet.{u}) : SSet.{u}).degenerate (n + 1) := by
  obtain ⟨θ,t,h⟩ := homotopy_apply (cylHomotopy X) k x
  obtain ⟨m,hm,ξ,⟨y,rfl⟩⟩ := hx
  rw [h]
  have h1: X.map θ.op (X.map ξ.op y) = X.map (θ ≫ ξ).op y := by
    rw [op_comp,Functor.map_comp]
    rfl
  change ((X.map θ.op (X.map ξ.op y),t) : (X ⊗ (Δ[1] : SSet.{u}) : SSet.{u}) _⦋n + 1⦌) ∈ _
  rw [h1]
  exact pair_degenerate hm y (θ ≫ ξ) t
end Homotopy
section Generate
open MonoidalCategory Tower Helper1d
noncomputable def ext' {V: SSet.{u}} {n: ℕ} {T: Type*} [AddCommGroup T] (g: V _⦋n⦌ → T) :
    Ch V n →ₗ[ℤ] T := Finsupp.linearCombination ℤ g
theorem ext'_single {V: SSet.{u}} {n: ℕ} {T: Type*} [AddCommGroup T] (g: V _⦋n⦌ → T)
    (x: V _⦋n⦌) : ext' g (Finsupp.single x 1) = g x := by
  rw [ext',Finsupp.linearCombination_single,one_smul]
theorem ext'_degC {V: SSet.{u}} {n: ℕ} {T: Type*} [AddCommGroup T] (g: V _⦋n⦌ → T)
    (hg: ∀ x ∈ V.degenerate n,g x = 0) {c: Ch V n} (hc: c ∈ degC V n) : ext' g c = 0 := by
  rw [ext',Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  change c x • g x = 0
  rw [hg x (hc hx),smul_zero]
theorem ext'_bdry {V: SSet.{u}} {n: ℕ} {T: Type*} [AddCommGroup T] (g: V _⦋n⦌ → T)
    (g': V _⦋n + 1⦌ → T)
    (h: ∀ w,∑ i: Fin (n + 2),(-1: ℤ) ^ (i: ℕ) • g (V.δ i w) = g' w) (c: Ch V (n + 1)) :
    ext' g (bdry V n c) = ext' g' c := by
  suffices h: ext' g ∘ₗ bdry V n = ext' g' from LinearMap.congr_fun h c
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  change ext' g (bdry V n (Finsupp.single x 1)) = ext' g' (Finsupp.single x 1)
  rw [bdry_single,map_sum,ext'_single,← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,ext'_single]
theorem degenerate_map {V V': SSet.{u}} (f: V ⟶ V') {n: ℕ} {x: V _⦋n⦌}
    (hx: x ∈ V.degenerate n) : f.app _ x ∈ V'.degenerate n := by
  obtain ⟨m,hm,ξ,⟨y,rfl⟩⟩ := hx
  exact ⟨m,hm,ξ,⟨f.app _ y,(ConcreteCategory.congr_hom (f.naturality ξ.op) y).symm⟩⟩
theorem degenerate_skeleton {V: SSet.{u}} {n m: ℕ} (hn: n ≤ m) {x: V _⦋n⦌}
    (hx: x ∈ V.degenerate n) (h: x ∈ (V.skeleton m).obj _) :
    (⟨x,h⟩ : (V.skeleton m: SSet.{u}) _⦋n⦌) ∈ (V.skeleton m: SSet.{u}).degenerate n := by
  obtain ⟨d,hd,ξ,⟨y,rfl⟩⟩ := hx
  exact ⟨d,hd,ξ,⟨⟨y,V.mem_skeleton y (by omega)⟩,rfl⟩⟩
theorem generate {X P: SSet.{u}} (p: X ⟶ P) (k: ℕ) (hH: Horns p)
    (hp: ∀ n ≤ k + 1,HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p)
    {T: Type u} [AddCommGroup T] (φ: relA p k →+ T)
    (hφ: ∀ x y: X _⦋k + 1⦌,Same p x y → φ (relb p k x) = φ (relb p k y)) : φ = 0 := by
  let b: X _⦋k + 1⦌ → T := fun x => φ (relb p k x)
  let κ: P _⦋k + 2⦌ → T := fun y => φ (relκ p k y)
  have hbdeg: ∀ x ∈ X.degenerate (k + 1),b x = 0 := fun x hx => by
    change φ (relCls p k _) = 0
    rw [relCls_eq_zero p (Submodule.mem_sup_right ⟨Submodule.zero_mem _,single_mem_degC hx⟩),
      map_zero]
  have hbκ: ∀ w: X _⦋k + 2⦌,
      ∑ i: Fin (k + 3),(-1: ℤ) ^ (i: ℕ) • b (X.δ i w) = κ (p.app _ w) := by
    intro w
    have h0: P.map (𝟙 ⦋k + 2⦌).op (p.app _ w) = p.app _ w :=
      ConcreteCategory.congr_hom (P.map_id (op ⦋k + 2⦌)) _
    have h := congrArg φ (cob_relb p k w (𝟙 ⦋k + 2⦌))
    rw [h0] at h
    simp only [cob,map_sum,map_zsmul,Category.comp_id] at h
    exact h
  obtain ⟨s,hs⟩ := Helper3d.exists_section p (k + 1) hp
  let c: P _⦋k + 1⦌ → T := fun y => b (s.app _ ⟨y,P.mem_skeleton y (by omega)⟩)
  have hcκ: ∀ y: P _⦋k + 2⦌,∑ i: Fin (k + 3),(-1: ℤ) ^ (i: ℕ) • c (P.δ i y) = κ y := by
    intro y
    exact fill_sum p k hH b κ hφ hbκ (P.skeleton (k + 2)) s (𝟙 P) (by rw [hs,Category.comp_id]) y
      fun i => P.mem_skeleton _ (by omega)
  have hcdeg: ∀ y ∈ P.degenerate (k + 1),c y = 0 := fun y hy =>
    hbdeg _ (degenerate_map s (degenerate_skeleton (by omega) hy _))
  obtain ⟨H,hHp,hH0,hH1⟩ := exists_homotopy p (k + 1) hp s hs
  let W: SSet.{u} := X ⊗ (Δ[1] : SSet.{u})
  let r: W ⟶ P := SemiCartesianMonoidalCategory.fst X (Δ[1] : SSet.{u}) ≫ p
  let v: W _⦋k + 1⦌ → T := fun z => b (H.app _ ⟨z,W.mem_skeleton z (by omega)⟩) - c (r.app _ z)
  have hv: ∀ w: W _⦋k + 2⦌,∑ i: Fin (k + 3),(-1: ℤ) ^ (i: ℕ) • v (W.δ i w) = 0 := by
    intro w
    have h1 := fill_sum p k hH b κ hφ hbκ (W.skeleton (k + 2)) H r hHp w
      fun i => W.mem_skeleton _ (by omega)
    have h2 := hcκ (r.app _ w)
    have h3: ∀ i: Fin (k + 3),r.app _ (W.δ i w) = P.δ i (r.app _ w) := fun i =>
      ConcreteCategory.congr_hom (r.naturality (SimplexCategory.δ i).op) w
    simp only [v,smul_sub,Finset.sum_sub_distrib,h3]
    rw [h1,h2,sub_self]
  have hvdeg: ∀ z ∈ W.degenerate (k + 1),v z = 0 := fun z hz => by
    change b _ - c _ = 0
    rw [hbdeg _ (degenerate_map H (degenerate_skeleton (by omega) hz _)),
      hcdeg _ (degenerate_map r hz),sub_zero]
  let e: X _⦋k⦌ → T := fun x => ∑ j: Fin (k + 1),
    - ((-1: ℤ) ^ (j: ℕ) • v ((cylHomotopy X).toSimplicialObjectHomotopy.h j x))
  have hedeg: ∀ x ∈ X.degenerate k,e x = 0 := fun x hx =>
    Finset.sum_eq_zero fun j _ => by
      rw [hvdeg _ (cyl_degenerate X j hx),smul_zero,neg_zero]
  have he: ∀ x: X _⦋k + 1⦌,∑ i: Fin (k + 2),(-1: ℤ) ^ (i: ℕ) • e (X.δ i x) =
      c (p.app _ x) - b x := by
    intro x
    refine Eq.trans (prism (cylHomotopy X).toSimplicialObjectHomotopy k v hv x).symm ?_
    have h0: v ((SSet.ι₀ (X := X)).app _ x) = 0 := by
      change b (H.app _ ⟨(SSet.ι₀ (X := X)).app _ x,_⟩) - c (p.app _ x) = 0
      rw [hH0 _ x _ (P.mem_skeleton _ (by omega))]
      exact sub_self _
    have h1: v ((SSet.ι₁ (X := X)).app _ x) = b x - c (p.app _ x) := by
      change b (H.app _ ⟨(SSet.ι₁ (X := X)).app _ x,_⟩) - c (p.app _ x) = _
      rw [hH1]
    rw [h0,h1,zero_sub,neg_sub]
  have hφe: ∀ z: Cone p (k + 1),φ (relCls p k z) = ext' κ z.1 + ext' b z.2 := by
    have h1: φ.toIntLinearMap ∘ₗ relCls p k = (ext' κ).coprod (ext' b) := by
      refine LinearMap.prod_ext ?_ ?_
      · refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
        change φ (relCls p k (Finsupp.single x 1,0)) =
          ext' κ (Finsupp.single x 1) + ext' b 0
        rw [ext'_single,map_zero,add_zero]
        rfl
      · refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
        change φ (relCls p k (0,Finsupp.single x 1)) =
          ext' κ 0 + ext' b (Finsupp.single x 1)
        rw [ext'_single,map_zero,zero_add]
        rfl
    exact fun z => LinearMap.congr_fun h1 z
  have hpush: ∀ x: Ch X (k + 1),ext' c (push p (k + 1) x) = ext' (fun x => c (p.app _ x)) x := by
    intro x
    suffices h: ext' c ∘ₗ push p (k + 1) = ext' (fun x => c (p.app _ x)) from
      LinearMap.congr_fun h x
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    change ext' c (push p (k + 1) (Finsupp.single x 1)) =
      ext' (fun x => c (p.app _ x)) (Finsupp.single x 1)
    rw [push_single,ext'_single,ext'_single]
  have hsub: ∀ x: Ch X (k + 1),ext' (fun x => c (p.app _ x) - b x) x =
      ext' (fun x => c (p.app _ x)) x - ext' b x := by
    intro x
    suffices h: ext' (fun x => c (p.app _ x) - b x) = ext' (fun x => c (p.app _ x)) - ext' b from
      LinearMap.congr_fun h x
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    change ext' (fun x => c (p.app _ x) - b x) (Finsupp.single x 1) =
      ext' (fun x => c (p.app _ x)) (Finsupp.single x 1) - ext' b (Finsupp.single x 1)
    rw [ext'_single,ext'_single,ext'_single]
  ext a
  obtain ⟨z,rfl⟩ := relMk_surjective p k a
  rw [← relCls_cycle,hφe,AddMonoidHom.zero_apply]
  have h1: bdry P (k + 1) z.1.1 + push p (k + 1) z.1.2 ∈ degC P (k + 1) := z.2.1
  have h2: - bdry X k z.1.2 ∈ degC X k := z.2.2
  have h3 := ext'_degC c hcdeg h1
  have h4 := ext'_degC e hedeg h2
  rw [map_add,ext'_bdry c κ hcκ,hpush] at h3
  rw [map_neg,neg_eq_zero,ext'_bdry e _ he,hsub,sub_eq_zero] at h4
  rw [← h4]
  exact h3
end Generate
end Helper1e
namespace Helper1f
open MonoidalCategory
section Prism
theorem prism_hom_gen {C: Type*} [Category* C] [Preadditive C] [Limits.HasCoproducts.{u} C]
    (R M: C) {V V': SSet.{u}} {f g: V ⟶ V'} (K: SimplicialObject.Homotopy f g) (n: ℕ)
    (φ: V' _⦋n + 1⦌ → (R ⟶ M)) (x: V _⦋n + 1⦌) :
    φ (f.app _ x) - φ (g.app _ x) = ∑ i: Fin (n + 2),(-1: ℤ) ^ (i: ℕ) •
      ∑ k: Fin (n + 1),- ((-1: ℤ) ^ (k: ℕ) • φ (K.h k (V.δ i x))) +
      ∑ k: Fin (n + 2),- ((-1: ℤ) ^ (k: ℕ) •
        ∑ i: Fin (n + 3),(-1: ℤ) ^ (i: ℕ) • φ (V'.δ i (K.h k x))) := by
  let Φ: (V'.chainComplex R).X (n + 1) ⟶ M := Limits.Sigma.desc φ
  have hΦ: ∀ v,V'.ιChainComplex v ≫ Φ = φ v := fun v => Limits.Sigma.ι_desc _ _
  have hd: ∀ w,V'.ιChainComplex w ≫ (V'.chainComplex R).d (n + 2) (n + 1) ≫ Φ =
      ∑ i: Fin (n + 3),(-1: ℤ) ^ (i: ℕ) • φ (V'.δ i w) := by
    intro v
    rw [SSet.ιChainComplex_d_assoc,Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.zsmul_comp,hΦ]
  let E := K.sSetChainComplexMap R
  have hE: ∀ (m: ℕ) (N: C) (Ψ: (V'.chainComplex R).X (m + 1) ⟶ N) (v: V _⦋m⦌),
      V.ιChainComplex v ≫ E.hom m (m + 1) ≫ Ψ =
      ∑ k: Fin (m + 1),- ((-1: ℤ) ^ (k: ℕ) • V'.ιChainComplex (K.h k v) ≫ Ψ) := by
    intro m N Ψ v
    let G: ∀ k: Fin (m + 1),(V.chainComplex R).X m ⟶ (V'.chainComplex R).X (m + 1) :=
      fun k => (Limits.sigmaConst.obj R).map (K.h k)
    have hG: ∀ (k: Fin (m + 1)) (v: V _⦋m⦌),V.ιChainComplex v ≫ G k =
        V'.ιChainComplex (K.h k v) := by
      intro k v
      change Limits.Sigma.ι (fun _: V _⦋m⦌ => R) v ≫ Limits.Sigma.map' (K.h k) (fun _ => 𝟙 R) =
        Limits.Sigma.ι (fun _: V' _⦋m + 1⦌ => R) (K.h k v)
      rw [Limits.Sigma.ι_comp_map',Category.id_comp]
    have h5: E.hom m (m + 1) = -∑ k: Fin (m + 1),((-1: ℤ) ^ (k: ℕ)) • G k :=
      SimplicialObject.Homotopy.ToChainHomotopy.hom_eq _ m
    rw [← Category.assoc,h5,Preadditive.comp_neg,Preadditive.comp_sum,Preadditive.neg_comp,
      Preadditive.sum_comp,Finset.sum_neg_distrib]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
    rw [Preadditive.comp_zsmul,hG,Preadditive.zsmul_comp]
  have h3 := congrArg (fun z => V.ιChainComplex x ≫ z ≫ Φ) (E.comm (n + 1))
  rw [dNext_eq (i' := n) (w := by simp),prevD_eq (j' := n + 2) (w := by simp)] at h3
  simp only [Preadditive.add_comp,Preadditive.comp_add,Category.assoc,
    SSet.ι_chainComplexMap_f_assoc,hΦ] at h3
  rw [h3,SSet.ιChainComplex_d_assoc,Preadditive.sum_comp,hE (n + 1)]
  simp only [Preadditive.zsmul_comp,hE,hd,hΦ,add_sub_cancel_right]
theorem prism_gen {T: Type u} [AddCommGroup T]
    {V V': SSet.{u}} {f g: V ⟶ V'} (K: SimplicialObject.Homotopy f g) (n: ℕ)
    (φ: V' _⦋n + 1⦌ → T) (x: V _⦋n + 1⦌) :
    φ (f.app _ x) - φ (g.app _ x) = ∑ i: Fin (n + 2),(-1: ℤ) ^ (i: ℕ) •
      ∑ k: Fin (n + 1),- ((-1: ℤ) ^ (k: ℕ) • φ (K.h k (V.δ i x))) +
      ∑ k: Fin (n + 2),- ((-1: ℤ) ^ (k: ℕ) •
        ∑ i: Fin (n + 3),(-1: ℤ) ^ (i: ℕ) • φ (V'.δ i (K.h k x))) := by
  let R: ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)
  let ψ: T → (R ⟶ ModuleCat.of ℤ T) := fun t => ModuleCat.ofHom
    ((LinearMap.toSpanSingleton ℤ T t) ∘ₗ ULift.moduleEquiv.toLinearMap)
  let ev: (R ⟶ ModuleCat.of ℤ T) →+ T :=
    AddMonoidHom.mk' (fun m => m.hom (ULift.up 1)) fun _ _ => rfl
  have hev: ∀ t,ev (ψ t) = t := fun t => one_smul ℤ t
  have h := congrArg ev (prism_hom_gen R (ModuleCat.of ℤ T) K n (fun w => ψ (φ w)) x)
  simpa only [map_sub,map_add,map_sum,map_zsmul,map_neg,hev] using h
end Prism
section Horn
open Tower
variable {X P: SSet.{u}} (p: X ⟶ P)
theorem horn_glue {N: ℕ} (w: Fin (N + 3) → X _⦋N + 1⦌)
    (hw: ∀ i j: Fin (N + 2),i ≤ j → i ≠ 0 → X.δ i (w j.succ) = X.δ j (w i.castSucc))
    {m: SimplexCategory} (i j: Fin (N + 3)) (hi: i ≠ 0) (hij: i ≤ j) (α β: m ⟶ ⦋N + 1⦌)
    (h: α ≫ SimplexCategory.δ i = β ≫ SimplexCategory.δ j) :
    X.map α.op (w i) = X.map β.op (w j) := by
  rcases hij.eq_or_lt with rfl | hij
  · rw [cancel_mono] at h
    rw [h]
  · obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
    obtain ⟨i,rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hij)
    have hij': i ≤ j := Fin.castSucc_lt_succ_iff.1 hij
    have hi': i ≠ 0 := fun h0 => hi (by rw [h0]; rfl)
    obtain ⟨γ,hγ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' β i fun x hx => by
      have h1 := congrArg (fun f: m ⟶ ⦋N + 2⦌ => f.toOrderHom x) h
      have h2: i.castSucc.succAbove (α.toOrderHom x) = j.succ.succAbove (β.toOrderHom x) := h1
      rw [hx,Fin.succAbove_of_castSucc_lt _ _ hij] at h2
      exact Fin.succAbove_ne _ _ h2
    have h3: α = γ ≫ SimplexCategory.δ j := by
      rw [← cancel_mono (SimplexCategory.δ i.castSucc),h,hγ,Category.assoc,Category.assoc,
        SimplexCategory.δ_comp_δ hij']
    rw [h3,hγ,op_comp,op_comp,Functor.map_comp,Functor.map_comp]
    exact congrArg (X.map γ.op) (hw i j hij' hi').symm
theorem horn_fill (hH: Horns p) {N: ℕ} (w: Fin (N + 3) → X _⦋N + 1⦌) (y: P _⦋N + 2⦌)
    (hw: ∀ i j: Fin (N + 2),i ≤ j → i ≠ 0 → X.δ i (w j.succ) = X.δ j (w i.castSucc))
    (hy: ∀ j,j ≠ 0 → p.app _ (w j) = P.δ j y) :
    ∃ W: X _⦋N + 2⦌,p.app _ W = y ∧ ∀ j,j ≠ 0 → X.δ j W = w j := by
  let Λ: (Δ[N + 2] : SSet.{u}).Subcomplex := Λ[N + 2,0]
  have hex: ∀ (m: SimplexCategoryᵒᵖ) (z: (Λ: SSet.{u}).obj m),
      ∃ (j: Fin (N + 3)) (θ: m.unop ⟶ ⦋N + 1⦌),j ≠ 0 ∧
        SSet.stdSimplex.objEquiv z.1 = θ ≫ SimplexCategory.δ j := by
    rintro ⟨m⟩ ⟨z,hz⟩
    induction m using SimplexCategory.rec with
    | _ m =>
      obtain ⟨j,hj0,hj⟩ := (SSet.mem_horn_iff_notMem_range z 0).1 hz
      obtain ⟨θ',hθ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective'
        (SSet.stdSimplex.objEquiv z) j fun x hx => hj ⟨x,hx⟩
      exact ⟨j,θ',hj0,hθ⟩
  choose J Θ hJ hΘ using hex
  have glue: ∀ {m: SimplexCategory} (i j: Fin (N + 3)) (_: i ≠ 0) (_: j ≠ 0)
      (α β: m ⟶ ⦋N + 1⦌) (_: α ≫ SimplexCategory.δ i = β ≫ SimplexCategory.δ j),
      X.map α.op (w i) = X.map β.op (w j) := by
    intro m i j hi hj α β h
    rcases le_total i j with hij | hij
    · exact horn_glue w hw i j hi hij α β h
    · exact (horn_glue w hw j i hj hij β α h.symm).symm
  let t: (Λ: SSet.{u}) ⟶ X :=
    { app := fun m => TypeCat.ofHom fun z => X.map (Θ m z).op (w (J m z))
      naturality := fun m m' φ => by
        ext z
        change X.map (Θ m' ((Λ: SSet.{u}).map φ z)).op (w (J m' ((Λ: SSet.{u}).map φ z))) =
          X.map φ (X.map (Θ m z).op (w (J m z)))
        have h1: X.map φ (X.map (Θ m z).op (w (J m z))) =
            X.map (φ.unop ≫ Θ m z).op (w (J m z)) := by
          rw [op_comp,Functor.map_comp]
          rfl
        rw [h1]
        refine glue _ _ (hJ _ _) (hJ _ _) _ _ ?_
        rw [← hΘ,Category.assoc,← hΘ]
        rfl }
  have ht: ∀ (m: SimplexCategoryᵒᵖ) (z: (Λ: SSet.{u}).obj m) (j: Fin (N + 3)) (_: j ≠ 0)
      (α: m.unop ⟶ ⦋N + 1⦌) (_: SSet.stdSimplex.objEquiv z.1 = α ≫ SimplexCategory.δ j),
      t.app m z = X.map α.op (w j) := fun m z j hj α h =>
    glue _ _ (hJ _ _) hj _ _ ((hΘ m z).symm.trans h)
  have hsq: t ≫ p = Λ.ι ≫ SSet.yonedaEquiv.symm y := by
    ext m z
    change p.app m (X.map (Θ m z).op (w (J m z))) = P.map (SSet.stdSimplex.objEquiv z.1).op y
    have h1: p.app m (X.map (Θ m z).op (w (J m z))) = P.map (Θ m z).op (p.app _ (w (J m z))) :=
      ConcreteCategory.congr_hom (p.naturality (Θ m z).op) _
    rw [h1,hy _ (hJ m z),hΘ,op_comp,Functor.map_comp]
    rfl
  have := hH (N + 1) 0
  have sq: CommSq t (Λ[N + 2,0] : (Δ[N + 2] : SSet.{u}).Subcomplex).ι p
    (SSet.yonedaEquiv.symm y) := ⟨hsq⟩
  obtain ⟨W,hW⟩ : ∃ W: X _⦋N + 2⦌,SSet.yonedaEquiv.symm W = sq.lift :=
    ⟨SSet.yonedaEquiv sq.lift,Equiv.symm_apply_apply _ _⟩
  have hl := sq.fac_left
  have hr := sq.fac_right
  rw [← hW] at hl hr
  refine ⟨W,?_,fun j hj => ?_⟩
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋N + 2⦌))
      (SSet.stdSimplex.objEquiv.symm (𝟙 _))
    have h': p.app _ (X.map (𝟙 _) W) = P.map (𝟙 _) y := h
    simpa using h'
  · have hz: (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j) : (Δ[N + 2] : SSet.{u}) _⦋N + 1⦌) ∈
        (Λ[N + 2,0] : (Δ[N + 2] : SSet.{u}).Subcomplex).obj _ := by
      rw [SSet.mem_horn_iff_notMem_range]
      refine ⟨j,hj,?_⟩
      rintro ⟨x,hx⟩
      exact Fin.succAbove_ne j x hx
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋N + 1⦌)) ⟨_,hz⟩
    refine Eq.trans h ((ht _ ⟨_,hz⟩ j hj (𝟙 _) ?_).trans ?_)
    · rw [Category.id_comp]
      exact Equiv.apply_symm_apply _ _
    · have h2: X.map (𝟙 (op ⦋N + 1⦌)) (w j) = w j := by simp
      exact h2
end Horn
section Obstruction
open Tower Helper1d Helper1e MonoidalCategory
variable {X P: SSet.{u}} (p: X ⟶ P)
def sv {V: SSet.{u}} {m: ℕ} (H: (V.skeleton m: SSet.{u}) ⟶ X) {n: ℕ} (hn: n < m)
    (z: V _⦋n⦌) : X _⦋n⦌ := H.app _ ⟨z,V.mem_skeleton z hn⟩
theorem sv_map {V: SSet.{u}} {m: ℕ} (H: (V.skeleton m: SSet.{u}) ⟶ X) {n n': ℕ} (hn: n < m)
    (hn': n' < m) (θ: ⦋n⦌ ⟶ ⦋n'⦌) (z: V _⦋n'⦌) :
    sv H hn (V.map θ.op z) = X.map θ.op (sv H hn' z) :=
  ConcreteCategory.congr_hom (H.naturality θ.op) ⟨z,V.mem_skeleton z hn'⟩
theorem p_sv {V: SSet.{u}} {m: ℕ} {H: (V.skeleton m: SSet.{u}) ⟶ X} {r: V ⟶ P}
    (hr: H ≫ p = (V.skeleton m).ι ≫ r) {n: ℕ} (hn: n < m) (z: V _⦋n⦌) :
    p.app _ (sv H hn z) = r.app _ z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋n⦌)) ⟨z,V.mem_skeleton z hn⟩
theorem same_refl {k: ℕ} (x: X _⦋k + 1⦌) : Same p x x := ⟨rfl,fun _ => rfl⟩
theorem same_symm {k: ℕ} {x y: X _⦋k + 1⦌} (h: Same p x y) : Same p y x :=
  ⟨h.img.symm,fun i => (h.face i).symm⟩
theorem same_trans {k: ℕ} {x y z: X _⦋k + 1⦌} (h: Same p x y) (h': Same p y z) :
    Same p x z := ⟨h.img.trans h'.img,fun i => (h.face i).trans (h'.face i)⟩
variable {k: ℕ} {Q: Type u} [AddCommGroup Q] (D: X _⦋k + 1⦌ → X _⦋k + 1⦌ → Q)
def ob (a: Fin (k + 3) → X _⦋k + 1⦌) (w: X _⦋k + 2⦌) : Q :=
  ∑ i: Fin (k + 3),(-1: ℤ) ^ (i: ℕ) • D (a i) (X.δ i w)
variable (add: ∀ x y z,Same p x y → Same p y z → D x z = D x y + D y z)
  (hat: ∀ w w': X _⦋k + 2⦌,(∀ i,Same p (X.δ i w) (X.δ i w')) →
    ∑ i: Fin (k + 3),(-1: ℤ) ^ (i: ℕ) • D (X.δ i w) (X.δ i w') = 0)
include add in
theorem D_self (x: X _⦋k + 1⦌) : D x x = 0 := by
  have h := add x x x (same_refl p x) (same_refl p x)
  exact left_eq_add.1 h
include add hat in
theorem ob_indep (a: Fin (k + 3) → X _⦋k + 1⦌) (w w': X _⦋k + 2⦌)
    (hw: ∀ i,Same p (a i) (X.δ i w)) (hw': ∀ i,Same p (a i) (X.δ i w')) :
    ob D a w = ob D a w' := by
  have h1: ∀ i,Same p (X.δ i w) (X.δ i w') := fun i => same_trans p (same_symm p (hw i)) (hw' i)
  have h2: ob D a w' = ob D a w +
      ∑ i: Fin (k + 3),(-1: ℤ) ^ (i: ℕ) • D (X.δ i w) (X.δ i w') := by
    rw [ob,ob,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_add,← add _ _ _ (hw i) (h1 i)]
  rw [h2,hat w w' h1,add_zero]
include add in
theorem ob_shift (a a': Fin (k + 3) → X _⦋k + 1⦌) (w: X _⦋k + 2⦌)
    (ha: ∀ i,Same p (a i) (a' i)) (hw: ∀ i,Same p (a i) (X.δ i w)) :
    ob D a w = ∑ i: Fin (k + 3),(-1: ℤ) ^ (i: ℕ) • D (a i) (a' i) + ob D a' w := by
  rw [ob,ob,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_add,← add _ _ _ (ha i) (same_trans p (same_symm p (ha i)) (hw i))]
section filling
variable (hH: Horns p) {V: SSet.{u}} (H: (V.skeleton (k + 2) : SSet.{u}) ⟶ X) (r: V ⟶ P)
  (hr: H ≫ p = (V.skeleton (k + 2)).ι ≫ r)
include hr in
theorem img_sv_δ (i: Fin (k + 3)) (v: V _⦋k + 2⦌) :
    p.app _ (sv H (n := k + 1) (by omega) (V.δ i v)) = P.δ i (r.app _ v) := by
  rw [p_sv p hr]
  exact ConcreteCategory.congr_hom (r.naturality (SimplexCategory.δ i).op) v
theorem δ_sv (i: Fin (k + 2)) (z: V _⦋k + 1⦌) :
    X.δ i (sv H (n := k + 1) (by omega) z) = sv H (n := k) (by omega) (V.δ i z) :=
  (sv_map H (by omega) (by omega) (SimplexCategory.δ i) z).symm
theorem p_δ {n: ℕ} (i: Fin (n + 2)) (x: X _⦋n + 1⦌) :
    p.app _ (X.δ i x) = P.δ i (p.app _ x) :=
  ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ i).op) x
include hH hr in
theorem exists_fill (v: V _⦋k + 2⦌) : ∃ w: X _⦋k + 2⦌,p.app _ w = r.app _ v ∧
    (∀ i,i ≠ 0 → X.δ i w = sv H (n := k + 1) (by omega) (V.δ i v)) ∧
    ∀ i,Same p (sv H (n := k + 1) (by omega) (V.δ i v)) (X.δ i w) := by
  obtain ⟨w,h1,h2⟩ := horn_fill p hH (fun i => sv H (n := k + 1) (by omega) (V.δ i v))
    (r.app _ v) (fun i j hij _ => by
      dsimp only
      rw [δ_sv,δ_sv]
      exact congrArg _ (V.δ_comp_δ_apply hij v)) (fun j _ => img_sv_δ p H r hr j v)
  refine ⟨w,h1,h2,fun i => ?_⟩
  by_cases hi: i = 0
  · subst hi
    refine ⟨?_,fun i => ?_⟩
    · rw [img_sv_δ p H r hr,p_δ,h1]
    · have h3 := X.δ_comp_δ_apply (i := 0) (j := i) (Fin.zero_le _) w
      have h4 := V.δ_comp_δ_apply (i := 0) (j := i) (Fin.zero_le _) v
      rw [h2 i.succ (Fin.succ_ne_zero i),δ_sv] at h3
      rw [δ_sv]
      refine Eq.trans ?_ h3
      exact congrArg _ h4.symm
  · rw [h2 i hi]
    exact same_refl p _
include hH hr in
theorem exists_fill_two (v: V _⦋k + 3⦌) : ∃ W: X _⦋k + 3⦌,∀ (j: Fin (k + 4)) (i: Fin (k + 3)),
    Same p (sv H (n := k + 1) (by omega) (V.δ i (V.δ j v))) (X.δ i (X.δ j W)) := by
  choose w h1 h2 h3 using fun j: Fin (k + 4) => exists_fill p hH H r hr (V.δ j v)
  obtain ⟨W,_,h4⟩ := horn_fill p hH (N := k + 1) w (r.app _ v) (fun i j hij hi => by
      have hj: j ≠ 0 := fun h => hi (le_antisymm (h ▸ hij) (Fin.zero_le _))
      rw [h2 _ i hi,h2 _ j hj]
      exact congrArg _ (V.δ_comp_δ_apply hij v)) (fun j _ => by
      rw [h1]
      exact ConcreteCategory.congr_hom (r.naturality (SimplexCategory.δ j).op) v)
  refine ⟨W,fun j i => ?_⟩
  by_cases hj: j = 0
  · subst hj
    have h5 := X.δ_comp_δ_apply (i := 0) (j := i) (Fin.zero_le _) W
    have h6 := V.δ_comp_δ_apply (i := 0) (j := i) (Fin.zero_le _) v
    rw [h4 i.succ (Fin.succ_ne_zero i)] at h5
    have h7 := h3 i.succ 0
    rw [h5,h6] at h7
    exact h7
  · rw [h4 j hj]
    exact h3 j i
include add hat hH hr in
theorem exists_ob: ∃ o: V _⦋k + 2⦌ → Q,
    (∀ (v: V _⦋k + 2⦌) (w: X _⦋k + 2⦌),
      (∀ i,Same p (sv H (n := k + 1) (by omega) (V.δ i v)) (X.δ i w)) →
        o v = ob D (fun i => sv H (n := k + 1) (by omega) (V.δ i v)) w) ∧
    (∀ u: V _⦋k + 3⦌,∑ j: Fin (k + 4),(-1: ℤ) ^ (j: ℕ) • o (V.δ j u) = 0) ∧
    ∀ v ∈ V.degenerate (k + 2),o v = 0 := by
  choose w _ _ h3 using exists_fill p hH H r hr
  have key: ∀ (v: V _⦋k + 2⦌) (w': X _⦋k + 2⦌),
      (∀ i,Same p (sv H (n := k + 1) (by omega) (V.δ i v)) (X.δ i w')) →
        ob D (fun i => sv H (n := k + 1) (by omega) (V.δ i v)) (w v) =
          ob D (fun i => sv H (n := k + 1) (by omega) (V.δ i v)) w' := fun v w' h =>
    ob_indep p D add hat _ _ _ (h3 v) h
  refine ⟨fun v => ob D (fun i => sv H (n := k + 1) (by omega) (V.δ i v)) (w v),key,
    fun u => ?_,fun v hv => ?_⟩
  · obtain ⟨W,hW⟩ := exists_fill_two p hH H r hr u
    have h4: ∀ j: Fin (k + 4),
        ob D (fun i => sv H (n := k + 1) (by omega) (V.δ i (V.δ j u))) (w (V.δ j u)) =
          ob D (fun i => sv H (n := k + 1) (by omega) (V.δ i (V.δ j u))) (X.δ j W) := fun j =>
      key _ _ (hW j)
    simp only [h4]
    refine Eq.trans ?_ (cob_cob (fun τ: ⦋k + 1⦌ ⟶ ⦋k + 3⦌ =>
      D (sv H (n := k + 1) (by omega) (V.map τ.op u)) (X.map τ.op W)) (𝟙 _))
    refine Finset.sum_congr rfl fun j _ => congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
    have h5: ∀ (Z: SSet.{u}) (z: Z _⦋k + 3⦌),Z.δ i (Z.δ j z) =
        Z.map (SimplexCategory.δ i ≫ SimplexCategory.δ j ≫ 𝟙 _).op z := by
      intro Z z
      rw [Category.comp_id,op_comp,Functor.map_comp]
      rfl
    dsimp only
    rw [h5,h5]
  · obtain ⟨m,hm,ξ,⟨v',rfl⟩⟩ := hv
    have h4: ∀ i: Fin (k + 3),X.δ i (X.map ξ.op (sv H hm v')) =
        sv H (n := k + 1) (by omega) (V.δ i (V.map ξ.op v')) := by
      intro i
      have h5: ∀ (Z: SSet.{u}) (z: Z _⦋m⦌),Z.δ i (Z.map ξ.op z) =
          Z.map (SimplexCategory.δ i ≫ ξ).op z := by
        intro Z z
        rw [op_comp,Functor.map_comp]
        rfl
      rw [h5,h5,sv_map H (by omega) hm]
    dsimp only
    rw [key _ (X.map ξ.op (sv H hm v')) fun i => by
      rw [h4]
      exact same_refl p _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [h4,D_self p D add,smul_zero]
end filling
end Obstruction
section Detect
open Tower Helper1d Helper1e MonoidalCategory
theorem cyl_apply {n: ℕ} (j: Fin (n + 1)) : ∃ (θ: ⦋n + 1⦌ ⟶ ⦋n⦌) (t: (Δ[1] : SSet.{u}) _⦋n + 1⦌),
    ∀ (Z: SSet.{u}) (z: Z _⦋n⦌),
      (cylHomotopy Z).toSimplicialObjectHomotopy.h j z = (Z.map θ.op z,t) := by
  refine ⟨SSet.stdSimplex.objEquiv.{u} (SSet.prodStdSimplex.nonDegenerateEquiv₁.{u} j).1.1,
    (SSet.prodStdSimplex.nonDegenerateEquiv₁.{u} j).1.2,fun Z z => ?_⟩
  rfl
theorem map_eq_of_faces {X: SSet.{u}} {k: ℕ} {x y: X _⦋k + 1⦌}
    (h: ∀ i: Fin (k + 2),X.δ i x = X.δ i y) (θ: ⦋k⦌ ⟶ ⦋k + 1⦌) :
    X.map θ.op x = X.map θ.op y := by
  have h1: ∃ i: Fin (k + 2),∀ z,θ.toOrderHom z ≠ i := by
    by_contra hne
    simp only [not_exists,not_forall,not_not] at hne
    have h2 := Fintype.card_le_of_surjective θ.toOrderHom hne
    have h3: k + 2 ≤ k + 1 := by simpa using h2
    omega
  obtain ⟨i,hi⟩ := h1
  obtain ⟨θ',hθ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' θ i hi
  rw [hθ,op_comp,Functor.map_comp]
  exact congrArg (X.map θ'.op) (h i)
theorem detect {X P: SSet.{u}} (p: X ⟶ P) (k: ℕ) (hH: Horns p)
    (hp: ∀ n ≤ k + 1,HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p)
    {Q: Type u} [AddCommGroup Q] (D: X _⦋k + 1⦌ → X _⦋k + 1⦌ → Q)
    (add: ∀ x y z,Same p x y → Same p y z → D x z = D x y + D y z)
    (hat: ∀ w w': X _⦋k + 2⦌,(∀ i,Same p (X.δ i w) (X.δ i w')) →
      ∑ i: Fin (k + 3),(-1: ℤ) ^ (i: ℕ) • D (X.δ i w) (X.δ i w') = 0)
    (x y: X _⦋k + 1⦌) (h: Same p x y) (hb: relb p k x = relb p k y) : D x y = 0 := by
  have hD := D_self p D add
  obtain ⟨s,hs⟩ := Helper3d.exists_section p (k + 1) hp
  obtain ⟨H,hHp,hH0,hH1⟩ := exists_homotopy p (k + 1) hp s hs
  let W: SSet.{u} := X ⊗ (Δ[1] : SSet.{u})
  let r: W ⟶ P := SemiCartesianMonoidalCategory.fst X (Δ[1] : SSet.{u}) ≫ p
  obtain ⟨κ,hκ,hκc,hκd⟩ := exists_ob p D add hat hH s (𝟙 P) (by rw [hs,Category.comp_id])
  obtain ⟨o,ho,hoc,hod⟩ := exists_ob p D add hat hH H r hHp
  have hsp: ∀ x: X _⦋k + 1⦌,sv H (n := k + 1) (by omega) ((SSet.ι₀ (X := X)).app _ x) =
      sv s (n := k + 1) (by omega) (p.app _ x) := fun x => hH0 _ x _ _
  have hid: ∀ x: X _⦋k + 1⦌,sv H (n := k + 1) (by omega) ((SSet.ι₁ (X := X)).app _ x) = x :=
    fun x => hH1 _ x _
  have ho0: ∀ x: X _⦋k + 2⦌,o ((SSet.ι₀ (X := X)).app _ x) = κ (p.app _ x) := by
    intro x
    obtain ⟨w,_,_,hw⟩ := exists_fill p hH s (𝟙 P) (by rw [hs,Category.comp_id]) (p.app _ x)
    have h1: ∀ i: Fin (k + 3),sv H (n := k + 1) (by omega) (W.δ i ((SSet.ι₀ (X := X)).app _ x)) =
        sv s (n := k + 1) (by omega) (P.δ i (p.app _ x)) := by
      intro i
      rw [← p_δ p i x,← hsp]
      rfl
    rw [hκ _ w hw,ho _ w fun i => by
      rw [h1]
      exact hw i]
    exact congrArg (fun a => ob D a w) (funext h1)
  have ho1: ∀ x: X _⦋k + 2⦌,o ((SSet.ι₁ (X := X)).app _ x) = 0 := by
    intro x
    have h1: ∀ i: Fin (k + 3),sv H (n := k + 1) (by omega) (W.δ i ((SSet.ι₁ (X := X)).app _ x)) =
        X.δ i x := fun i => hid (X.δ i x)
    rw [ho _ x fun i => by
      rw [h1]
      exact same_refl p _]
    refine Finset.sum_eq_zero fun i _ => ?_
    dsimp only
    rw [h1,hD,smul_zero]
  let K: ∀ Z: SSet.{u},SimplicialObject.Homotopy (SSet.ι₀ (X := Z)) (SSet.ι₁ (X := Z)) :=
    fun Z => (cylHomotopy Z).toSimplicialObjectHomotopy
  let b: X _⦋k + 1⦌ → Q := fun x => ∑ j: Fin (k + 2),- ((-1: ℤ) ^ (j: ℕ) • o ((K X).h j x))
  have hbd: ∀ x ∈ X.degenerate (k + 1),b x = 0 := fun x hx =>
    Finset.sum_eq_zero fun j _ => by
      rw [hod _ (cyl_degenerate X j hx),smul_zero,neg_zero]
  have hbκ: ∀ x: X _⦋k + 2⦌,
      ∑ i: Fin (k + 3),(-1: ℤ) ^ (i: ℕ) • b (X.δ i x) = κ (p.app _ x) := by
    intro x
    rw [← ho0,← sub_zero (o _),← ho1 x]
    exact (prism (K X) (k + 1) o hoc x).symm
  let Ψ: Cone p (k + 1) →ₗ[ℤ] Q := (ext' κ).coprod (ext' b)
  have hΨ: ∀ c ∈ relB p k,Ψ c = 0 := by
    have h1: relB p k ≤ LinearMap.ker Ψ := by
      refine sup_le ?_ fun c hc => ?_
      · rintro _ ⟨c,rfl⟩
        change ext' κ (bdry P (k + 2) c.1 + push p (k + 2) c.2) +
          ext' b (- bdry X (k + 1) c.2) = 0
        have h2: ext' κ (push p (k + 2) c.2) = ext' (fun x => κ (p.app _ x)) c.2 := by
          suffices h: ext' κ ∘ₗ push p (k + 2) = ext' (fun x => κ (p.app _ x)) from
            LinearMap.congr_fun h c.2
          refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
          change ext' κ (push p (k + 2) (Finsupp.single x 1)) =
            ext' (fun x => κ (p.app _ x)) (Finsupp.single x 1)
          rw [push_single,ext'_single,ext'_single]
        have h3: ext' (fun _: P _⦋k + 3⦌ => (0: Q)) c.1 = 0 := by
          rw [ext',Finsupp.linearCombination_apply]
          exact Finset.sum_eq_zero fun x _ => smul_zero _
        rw [map_add,map_neg,ext'_bdry κ (fun _ => 0) hκc,ext'_bdry b _ hbκ,h2,h3,zero_add,
          add_neg_cancel]
      · change ext' κ c.1 + ext' b c.2 = 0
        rw [ext'_degC κ hκd hc.1,ext'_degC b hbd hc.2,add_zero]
    exact fun c hc => h1 hc
  have hbxy: b x = b y := by
    let z: Cone p (k + 1) := (0,Finsupp.single x 1 - Finsupp.single y 1)
    have hz: z ∈ relZ p k := by
      change coneD p k z ∈ degCone p k
      have h1: coneD p k z = 0 := by
        rw [coneD_apply]
        refine Prod.ext ?_ ?_
        · change bdry P (k + 1) 0 + push p (k + 1) (Finsupp.single x 1 - Finsupp.single y 1) = 0
          rw [map_zero,map_sub,push_single,push_single,h.img,sub_self,add_zero]
        · change - bdry X k (Finsupp.single x 1 - Finsupp.single y 1) = 0
          rw [map_sub,bdry_single,bdry_single,neg_eq_zero,sub_eq_zero]
          exact Finset.sum_congr rfl fun i _ => by rw [h.face i]
      rw [h1]
      exact Submodule.zero_mem _
    have h2: relCls p k z = 0 := by
      have h3: z = (0,Finsupp.single x 1) - (0,Finsupp.single y 1) :=
        Prod.ext (sub_zero _).symm rfl
      rw [h3,map_sub]
      exact sub_eq_zero.2 hb
    have h4: z ∈ relB p k := (relMk_eq_zero_iff p k ⟨z,hz⟩).1 ((relCls_cycle p k ⟨z,hz⟩).symm.trans h2)
    have h5 := hΨ z h4
    change ext' κ 0 + ext' b (Finsupp.single x 1 - Finsupp.single y 1) = 0 at h5
    rw [map_zero,zero_add,map_sub,ext'_single,ext'_single] at h5
    exact sub_eq_zero.1 h5
  let F: ((X ⊗ X: SSet.{u}) ⊗ (Δ[1] : SSet.{u}) : SSet.{u}) _⦋k + 1⦌ → Q := fun z =>
    D (sv H (n := k + 1) (by omega) ((z.1.1,z.2) : W _⦋k + 1⦌))
      (sv H (n := k + 1) (by omega) ((z.1.2,z.2) : W _⦋k + 1⦌))
  have hF := prism_gen (K (X ⊗ X)) k F (x,y)
  have hF0: F ((SSet.ι₀ (X := X ⊗ X)).app _ (x,y)) = 0 := by
    change D (sv H _ ((SSet.ι₀ (X := X)).app _ x)) (sv H _ ((SSet.ι₀ (X := X)).app _ y)) = 0
    rw [hsp,hsp,h.img,hD]
  have hF1: F ((SSet.ι₁ (X := X ⊗ X)).app _ (x,y)) = D x y := by
    change D (sv H _ ((SSet.ι₁ (X := X)).app _ x)) (sv H _ ((SSet.ι₁ (X := X)).app _ y)) = D x y
    rw [hid,hid]
  have hFs: ∀ (i: Fin (k + 2)) (j: Fin (k + 1)),
      F ((K (X ⊗ X)).h j ((X ⊗ X: SSet.{u}).δ i (x,y))) = 0 := by
    intro i j
    obtain ⟨θ,t,ht⟩ := cyl_apply.{u} j
    have h1: (K (X ⊗ X)).h j ((X ⊗ X: SSet.{u}).δ i (x,y)) =
        ((X ⊗ X: SSet.{u}).map θ.op ((X ⊗ X: SSet.{u}).δ i (x,y)),t) := ht _ _
    rw [h1]
    change D (sv H _ ((X.map θ.op (X.δ i x),t) : W _⦋k + 1⦌))
      (sv H _ ((X.map θ.op (X.δ i y),t) : W _⦋k + 1⦌)) = 0
    rw [h.face i,hD]
  have hFo: ∀ j: Fin (k + 2),∑ i: Fin (k + 3),(-1: ℤ) ^ (i: ℕ) •
      F (((X ⊗ X: SSet.{u}) ⊗ (Δ[1] : SSet.{u}) : SSet.{u}).δ i ((K (X ⊗ X)).h j (x,y))) =
        o ((K X).h j x) - o ((K X).h j y) := by
    intro j
    obtain ⟨θ,t,ht⟩ := cyl_apply.{u} j
    have h1: (K (X ⊗ X)).h j (x,y) = ((X ⊗ X: SSet.{u}).map θ.op (x,y),t) := ht _ _
    have h2: (K X).h j x = (X.map θ.op x,t) := ht _ _
    have h3: (K X).h j y = (X.map θ.op y,t) := ht _ _
    rw [h1,h2,h3]
    let vx: W _⦋k + 2⦌ := (X.map θ.op x,t)
    let vy: W _⦋k + 2⦌ := (X.map θ.op y,t)
    change ∑ i: Fin (k + 3),(-1: ℤ) ^ (i: ℕ) • D (sv H (n := k + 1) (by omega) (W.δ i vx))
      (sv H (n := k + 1) (by omega) (W.δ i vy)) = o vx - o vy
    have hr: r.app _ vx = r.app _ vy := by
      change p.app _ (X.map θ.op x) = p.app _ (X.map θ.op y)
      have h4: ∀ z,p.app _ (X.map θ.op z) = P.map θ.op (p.app _ z) := fun z =>
        ConcreteCategory.congr_hom (p.naturality θ.op) z
      rw [h4,h4,h.img]
    have hS: ∀ i: Fin (k + 3),Same p (sv H (n := k + 1) (by omega) (W.δ i vx))
        (sv H (n := k + 1) (by omega) (W.δ i vy)) := by
      intro i
      refine ⟨?_,fun l => ?_⟩
      · rw [img_sv_δ p H r hHp,img_sv_δ p H r hHp,hr]
      · rw [δ_sv,δ_sv]
        have h4: W.δ l (W.δ i vx) = W.δ l (W.δ i vy) := by
          have h5: ∀ z: X _⦋k + 1⦌,X.δ l (X.δ i (X.map θ.op z)) =
              X.map (SimplexCategory.δ l ≫ SimplexCategory.δ i ≫ θ).op z := by
            intro z
            rw [op_comp,op_comp,Functor.map_comp,Functor.map_comp]
            rfl
          refine Prod.ext ?_ rfl
          change X.δ l (X.δ i (X.map θ.op x)) = X.δ l (X.δ i (X.map θ.op y))
          rw [h5,h5]
          exact map_eq_of_faces h.face _
        rw [h4]
    obtain ⟨w,_,_,hw⟩ := exists_fill p hH H r hHp vx
    rw [ho vx w hw,ho vy w fun i => same_trans p (same_symm p (hS i)) (hw i),
      ob_shift p D add _ _ w hS hw,add_sub_cancel_right]
  simp only [hF0,hF1,hFs,hFo,smul_zero,neg_zero,Finset.sum_const_zero,zero_add,zero_sub,
    smul_sub,neg_sub,Finset.sum_sub_distrib] at hF
  have h1: b x - b y = ∑ j: Fin (k + 2),(-1: ℤ) ^ (j: ℕ) • o ((K X).h j y) -
      ∑ j: Fin (k + 2),(-1: ℤ) ^ (j: ℕ) • o ((K X).h j x) := by
    simp only [b,Finset.sum_neg_distrib]
    abel
  rw [← h1,hbxy,sub_self,neg_eq_zero] at hF
  exact hF
end Detect
end Helper1f
namespace Tower
open Helper3b
section stage
variable {X: SSet.{u}}
noncomputable def canonC {P: SSet.{u}} (p: X ⟶ P) (m: ℕ) : Cocycle P (Helper1d.relA p m) m :=
  ⟨Helper1d.relκ p m,(Helper1d.relCocycle p m).deg,(Helper1d.relCocycle p m).closed⟩
noncomputable def canonP {P: SSet.{u}} (p: X ⟶ P) (m: ℕ) :
    X ⟶ fullModel P (canonC p m).κ := Helper1d.relLift p m
noncomputable def next (m: ℕ) (s: Stage X) : Stage X :=
  ⟨fullModel s.P (canonC s.p m).κ,canonP s.p m⟩
variable (X) in
def GenerateStatement: Prop := ∀ (P: SSet.{u}) (p: X ⟶ P) (k: ℕ),Horns p →
  (∀ n ≤ k + 1,HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p) →
  ∀ (T: Type u) [AddCommGroup T] (φ: Helper1d.relA p k →+ T),
    (∀ x y,Same p x y → φ (Helper1d.relb p k x) = φ (Helper1d.relb p k y)) → φ = 0
variable (X) in
def TransportStatement: Prop := ∀ (P: SSet.{u}) (p: X ⟶ P) (k: ℕ),Horns p →
  ∀ (A: Type u) [AddCommGroup A] (κ: P _⦋k + 2⦌ → A) (b: X _⦋k + 1⦌ → A),
    (∀ x ∈ X.degenerate (k + 1),b x = 0) →
    (∀ w: X _⦋k + 2⦌,∑ i: Fin (k + 3),(-1: ℤ) ^ (i: ℕ) • b (X.δ i w) = κ (p.app _ w)) →
    ∀ z₀ z₁ x₀: X _⦋k + 1⦌,Same p z₀ z₁ → ∃ x₁,Same p x₀ x₁ ∧ b x₁ - b x₀ = b z₁ - b z₀
variable (X) in
def RankStatement: Prop := ∀ (P: SSet.{u}) (p: X ⟶ P) (k: ℕ),
  (∀ n,FiniteDimensional ℚ (P.homology coeff.{u} n: ModuleCat.{u} ℚ)) →
    RatFin (Helper1d.relA p k)
theorem Same.trans {P: SSet.{u}} {p: X ⟶ P} {k: ℕ} {x y z: X _⦋k + 1⦌} (h: Same p x y)
    (h': Same p y z) : Same p x z :=
  ⟨h.img.trans h'.img,fun i => (h.face i).trans (h'.face i)⟩
theorem Same.symm {P: SSet.{u}} {p: X ⟶ P} {k: ℕ} {x y: X _⦋k + 1⦌} (h: Same p x y) :
    Same p y x := ⟨h.img.symm,fun i => (h.face i).symm⟩
theorem canonP_top {P: SSet.{u}} (p: X ⟶ P) (k: ℕ) (x: X _⦋k + 1⦌) :
    ((canonP p k).app _ x).1.2 (𝟙 _) = Helper1d.relb p k x := by
  change Helper1d.relb p k (X.map (𝟙 _) x) = _
  rw [X.map_id]
  rfl
theorem relb_deg {P: SSet.{u}} (p: X ⟶ P) (k: ℕ) (x: X _⦋k + 1⦌)
    (hx: x ∈ X.degenerate (k + 1)) : Helper1d.relb p k x = 0 :=
  Helper1d.relCls_eq_zero p (Submodule.mem_sup_right
    ⟨Submodule.zero_mem _,Helper1d.single_mem_degC hx⟩)
theorem relb_sum {P: SSet.{u}} (p: X ⟶ P) (k: ℕ) (w: X _⦋k + 2⦌) :
    ∑ i: Fin (k + 3),(-1: ℤ) ^ (i: ℕ) • Helper1d.relb p k (X.δ i w) =
      Helper1d.relκ p k (p.app _ w) := by
  have h := Helper1d.cob_relb p k (n := ⦋k + 2⦌) w (𝟙 _)
  simp only [Helper1d.cob,Category.comp_id] at h
  refine h.trans ?_
  change Helper1d.relκ p k (P.map (𝟙 _) _) = _
  rw [P.map_id]
  rfl
theorem canonP_onto (hG: GenerateStatement X) (hT: TransportStatement X) {P: SSet.{u}}
    (p: X ⟶ P) (k: ℕ) (hp: Horns p)
    (hl: ∀ n ≤ k + 1,HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p) :
    Onto (canonP p k) := by
  let b := Helper1d.relb p k
  let D: Set (Helper1d.relA p k) := {a | ∃ z₀ z₁,Same p z₀ z₁ ∧ b z₁ - b z₀ = a}
  let Q: Helper1d.relA p k → Prop := fun a => ∀ x₀,∃ x₁,Same p x₀ x₁ ∧ b x₁ = b x₀ + a
  have hD: ∀ a ∈ D,Q a := by
    rintro a ⟨z₀,z₁,hz,rfl⟩ x₀
    obtain ⟨x₁,h1,h2⟩ := hT P p k hp _ (Helper1d.relκ p k) b (relb_deg p k) (relb_sum p k)
      z₀ z₁ x₀ hz
    exact ⟨x₁,h1,by rw [← h2,add_sub_cancel]⟩
  have hD': ∀ a ∈ D,-a ∈ D := by
    rintro a ⟨z₀,z₁,hz,rfl⟩
    exact ⟨z₁,z₀,hz.symm,(neg_sub _ _).symm⟩
  have hadd: ∀ a a',Q a → Q a' → Q (a + a') := by
    intro a a' h h' x₀
    obtain ⟨x₁,h1,h2⟩ := h x₀
    obtain ⟨x₂,h3,h4⟩ := h' x₁
    exact ⟨x₂,h1.trans h3,by rw [h4,h2,add_assoc]⟩
  have hcl: ∀ a ∈ AddSubgroup.closure D,Q a ∧ Q (-a) := by
    intro a ha
    induction ha using AddSubgroup.closure_induction with
    | mem a ha => exact ⟨hD a ha,hD _ (hD' a ha)⟩
    | zero =>
      have h0: Q 0 := fun x₀ => ⟨x₀,⟨rfl,fun _ => rfl⟩,(add_zero _).symm⟩
      exact ⟨h0,by rw [neg_zero]; exact h0⟩
    | add a a' _ _ h h' => exact ⟨hadd _ _ h.1 h'.1,by rw [neg_add]; exact hadd _ _ h.2 h'.2⟩
    | neg a _ h => exact ⟨h.2,by rw [neg_neg]; exact h.1⟩
  have hq := hG P p k hp hl _ (QuotientAddGroup.mk' (AddSubgroup.closure D)) fun x y hxy => by
    have h1: b y - b x ∈ AddSubgroup.closure D := AddSubgroup.subset_closure ⟨x,y,hxy,rfl⟩
    rw [← sub_eq_zero,← map_sub,← neg_sub,map_neg,neg_eq_zero]
    exact (QuotientAddGroup.eq_zero_iff _).2 h1
  have htop: ∀ a,a ∈ AddSubgroup.closure D := fun a =>
    (QuotientAddGroup.eq_zero_iff _).1 (DFunLike.congr_fun hq a)
  intro x a
  obtain ⟨x₁,h1,h2⟩ := (hcl _ (htop (a - b x))).1 x
  exact ⟨x₁,h1,(canonP_top p k x₁).trans (by
    change b x₁ = a
    rw [h2,add_sub_cancel])⟩
variable (hG: GenerateStatement X) (hT: TransportStatement X) (hR: RankStatement X)
include hR in
theorem R_next (m: ℕ) (s: Stage X) (hs: Good m s) : R m s (next m s) := by
  obtain ⟨M⟩ := hs.model
  exact ⟨{ A := Helper1d.relA s.p m,inst := inferInstance
           rank := hR s.P s.p m fun n => Helper2d.finite_of_rationalEquivalence M.f M.re M.fin n
           deg := m,c := canonC s.p m,e := Iso.refl _
           comm := rfl },le_rfl⟩
include hG hT hR in
theorem good_next (m: ℕ) (s: Stage X) (hs: Good m s) : Good m (next m s) := by
  have ho := canonP_onto hG hT s.p m hs.horns hs.lifts
  exact ⟨model_next keyStatement coeffStatement baseStatement m s _ (R_next hR m s hs) hs.model,
    newHorns _ ho hs.horns,newLifts _ ho hs.lifts,newCoskel hs.coskel⟩
variable (X) in
def ConvStatement: Prop := ∀ (m: ℕ) (s: Stage X),Good m s →
  ∃ L: ℕ,((next m)^[L + 1] s).Lifts (m + 2)
include hG hT hR in
theorem iter_next (m L: ℕ) : ∀ s: Stage X,Good m s →
    Iter (R m) L s ((next m)^[L + 1] s) ∧ Good m ((next m)^[L + 1] s) := by
  induction L with
  | zero => exact fun s hs => ⟨R_next hR m s hs,good_next hG hT hR m s hs⟩
  | succ L ih =>
    intro s hs
    have h := ih (next m s) (good_next hG hT hR m s hs)
    rw [Function.iterate_succ_apply]
    exact ⟨⟨next m s,R_next hR m s hs,h.1⟩,h.2⟩
include hG hT hR in
theorem refine_of_conv (hC: ConvStatement X) : RefineStatement X := by
  intro m s hs
  obtain ⟨L,hL⟩ := hC m s hs
  obtain ⟨h1,h2⟩ := iter_next hG hT hR m L s hs
  exact ⟨L,_,h1,h2.model,h2.horns,hL,fun k x y hk => h2.coskel k x y (by omega)⟩
variable (X) in
def HtpStatement: Prop := ∀ (m: ℕ) (s: Stage X),Good m s →
  ∃ L: ℕ,∀ x x': X _⦋m + 1⦌,Same ((next m)^[L + 1] s).p x x' → Htp x x'
include hG hT hR in
theorem conv_of_htp [X.KanComplex] (hH: HtpStatement X) : ConvStatement X := by
  intro m s hs
  obtain ⟨L,hL⟩ := hH m s hs
  obtain ⟨-,h⟩ := iter_next hG hT hR m L s hs
  refine ⟨L,fun n hn => ?_⟩
  rcases hn.lt_or_eq with hn | rfl
  · exact h.lifts n (by omega)
  · exact lifts_succ _ m h.horns h.coskel hL
end stage
end Tower
namespace Tower
open Helper3b
section graded
variable {X: SSet.{u}}
structure Graded (X: SSet.{u}) (m: ℕ) where
  K: ℕ
  E: ℕ → X _⦋m + 1⦌ → X _⦋m + 1⦌ → Prop
  Q: ℕ → Type u
  inst: ∀ j,AddCommGroup (Q j)
  D: ∀ j,X _⦋m + 1⦌ → X _⦋m + 1⦌ → Q j
  start: ∀ x y,(∀ i: Fin (m + 2),X.δ i x = X.δ i y) → E 0 x y
  stop: ∀ x y,E K x y → Htp x y
  up: ∀ j x y,E j x y → D j x y = 0 → E (j + 1) x y
  add: ∀ j x y z,E j x y → E j y z → D j x z = D j x y + D j y z
  hat: ∀ j (w w': X _⦋m + 2⦌),(∀ i,E j (X.δ i w) (X.δ i w')) →
    ∑ i: Fin (m + 3),(-1: ℤ) ^ (i: ℕ) • D j (X.δ i w) (X.δ i w') = 0
variable (X) in
def DetectStatement: Prop := ∀ (P: SSet.{u}) (p: X ⟶ P) (k: ℕ),Horns p →
  (∀ n ≤ k + 1,HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p) →
  ∀ (Q: Type u) [AddCommGroup Q] (D: X _⦋k + 1⦌ → X _⦋k + 1⦌ → Q),
    (∀ x y z,Same p x y → Same p y z → D x z = D x y + D y z) →
    (∀ w w': X _⦋k + 2⦌,(∀ i,Same p (X.δ i w) (X.δ i w')) →
      ∑ i: Fin (k + 3),(-1: ℤ) ^ (i: ℕ) • D (X.δ i w) (X.δ i w') = 0) →
    ∀ x y,Same p x y → Helper1d.relb p k x = Helper1d.relb p k y → D x y = 0
theorem same_next (m: ℕ) (t: Stage X) (x y: X _⦋m + 1⦌) (h: Same (next m t).p x y) :
    Same t.p x y ∧ Helper1d.relb t.p m x = Helper1d.relb t.p m y := by
  have h1: (canonP t.p m).app _ x = (canonP t.p m).app _ y := h.img
  refine ⟨⟨congrArg (fun q: (fullModel t.P (canonC t.p m).κ) _⦋m + 1⦌ => q.1.1) h1,h.face⟩,?_⟩
  rw [← canonP_top,← canonP_top,h1]
theorem htp_of_graded (hG: GenerateStatement X) (hT: TransportStatement X) (hR: RankStatement X)
    (hD: DetectStatement X) (h: ∀ m,Nonempty (Graded X m)) : HtpStatement X := by
  intro m s hs
  obtain ⟨G⟩ := h m
  let := G.inst
  have hgood: ∀ j,Good m ((next m)^[j] s) := by
    intro j
    cases j with
    | zero => exact hs
    | succ j => exact (iter_next hG hT hR m j s hs).2
  have key: ∀ j x y,Same ((next m)^[j] s).p x y → G.E j x y := by
    intro j
    induction j with
    | zero => exact fun x y hxy => G.start x y hxy.face
    | succ j ih =>
      intro x y hxy
      rw [Function.iterate_succ_apply'] at hxy
      obtain ⟨h1,h2⟩ := same_next m _ x y hxy
      exact G.up j x y (ih x y h1) (hD _ _ m (hgood j).horns (hgood j).lifts (G.Q j) (G.D j)
        (fun a b c hab hbc => G.add j a b c (ih a b hab) (ih b c hbc))
        (fun w w' hw => G.hat j w w' fun i => ih _ _ (hw i)) x y h1 h2)
  refine ⟨G.K,fun x y hxy => ?_⟩
  rw [Function.iterate_succ_apply'] at hxy
  exact G.stop x y (key _ x y (same_next m _ x y hxy).1)
end graded
end Tower
namespace Tower
open Helper3b
theorem horns_point {X: SSet.{u}} [X.KanComplex] (p: X ⟶ Δ[0]) : Horns p := by
  intro n i
  constructor
  intro f g sq
  obtain ⟨σ,hσ⟩ := SSet.KanComplex.hornFilling f
  exact ⟨⟨⟨σ,hσ.symm,SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩
theorem main_of_conv (X: SSet.{u}) [X.KanComplex] [X.IsConnected] (hG: GenerateStatement X)
    (hT: TransportStatement X) (hR: RankStatement X) (hH: HtpStatement X) :
    ∃ Y: SSet.{u},Y.IsConnected ∧ (∀ n: ℕ,(Y.nonDegenerate n).Finite) ∧
      ((∃ f: X ⟶ Y,RationalEquivalence f) ∨ (∃ f: Y ⟶ X,RationalEquivalence f)) := by
  let p: X ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from X
  obtain ⟨T⟩ := postnikovTower_of_refine p (horns_point p) (fun n hn => Helper3d.base_lift n hn p)
    (refine_of_conv hG hT hR (conv_of_htp hG hT hR hH))
  exact main_of_tower_exists X T
end Tower
namespace Tower
section data
variable {X: SSet.{u}}
theorem graded_zero {G: Type u} [Group G] [hG: Group.IsNilpotent G] (g: X _⦋0 + 1⦌ → G)
    (hg: ∀ w: X _⦋0 + 2⦌,g (X.δ 1 w) = g (X.δ 2 w) * g (X.δ 0 w))
    (hinj: ∀ x y,(∀ i: Fin (0 + 2),X.δ i x = X.δ i y) → g x = g y → Htp x y) :
    Nonempty (Graded X 0) := by
  obtain ⟨K,hK⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 hG
  let F: ℕ → Subgroup G := fun j => (⊤ : Subgroup G).lowerCentralSeries j
  have hcomm: ∀ j,∀ a ∈ F j,∀ b,a * b * a⁻¹ * b⁻¹ ∈ F (j + 1) := fun j a ha b =>
    Subgroup.commutator_mem_commutator ha (Subgroup.mem_top b)
  let N: ∀ j,Subgroup (F j) := fun j => (F (j + 1)).subgroupOf (F j)
  have hN: ∀ j,(N j).Normal := fun j => inferInstance
  have hQ: ∀ j (a b: F j ⧸ N j),a * b = b * a := by
    intro j a b
    induction a using QuotientGroup.induction_on with | _ a => ?_
    induction b using QuotientGroup.induction_on with | _ b => ?_
    rw [← QuotientGroup.mk_mul,← QuotientGroup.mk_mul,QuotientGroup.eq,
      Subgroup.mem_subgroupOf]
    have h := hcomm j _ (inv_mem b.2) (a.1)⁻¹
    simpa [mul_assoc] using h
  let I: ∀ j,CommGroup (F j ⧸ N j) := fun j =>
    { (inferInstance: Group (F j ⧸ N j)) with mul_comm := hQ j }
  classical
  let d: X _⦋0 + 1⦌ → X _⦋0 + 1⦌ → G := fun x y => (g x)⁻¹ * g y
  let D: ∀ j,X _⦋0 + 1⦌ → X _⦋0 + 1⦌ → Additive (F j ⧸ N j) := fun j x y =>
    if h: d x y ∈ F j then Additive.ofMul (QuotientGroup.mk ⟨d x y,h⟩) else 0
  have hD: ∀ j x y (h: d x y ∈ F j),
      D j x y = Additive.ofMul (QuotientGroup.mk (s := N j) ⟨d x y,h⟩) := fun j x y h => dif_pos h
  refine ⟨{ K := K
            E := fun j x y => (∀ i: Fin (0 + 2),X.δ i x = X.δ i y) ∧ d x y ∈ F j
            Q := fun j => Additive (F j ⧸ N j)
            inst := fun j => letI := I j; inferInstanceAs (AddCommGroup (Additive (F j ⧸ N j)))
            D := D
            start := fun x y h => ⟨h,Subgroup.mem_top _⟩
            stop := fun x y h => hinj x y h.1 ?_
            up := fun j x y h h0 => ⟨h.1,?_⟩
            add := fun j x y z h h' => ?_
            hat := fun j w w' h => ?_ }⟩
  · have h1: d x y = 1 := by
      have h2 := h.2
      change _ ∈ (⊤ : Subgroup G).lowerCentralSeries K at h2
      rwa [hK,Subgroup.mem_bot] at h2
    exact (inv_mul_eq_one.1 h1)
  · rw [hD j x y h.2] at h0
    have h1: (QuotientGroup.mk (s := N j) ⟨d x y,h.2⟩) = 1 := h0
    rw [QuotientGroup.eq_one_iff,Subgroup.mem_subgroupOf] at h1
    exact h1
  · have h3: d x z = d x y * d y z := by simp [d,mul_assoc]
    have h4: d x z ∈ F j := h3 ▸ mul_mem h.2 h'.2
    rw [hD j x y h.2,hD j y z h'.2,hD j x z h4]
    change Additive.ofMul _ = Additive.ofMul (QuotientGroup.mk _ * QuotientGroup.mk _)
    rw [← QuotientGroup.mk_mul]
    congr 2
    exact Subtype.ext h3
  · rw [Fin.sum_univ_three]
    have h0 := (h 0).2
    have h1 := (h 1).2
    have h2 := (h 2).2
    have e1: (-1: ℤ) ^ ((0: Fin (0 + 3)) : ℕ) = 1 := rfl
    have e2: (-1: ℤ) ^ ((1: Fin (0 + 3)) : ℕ) = -1 := rfl
    have e3: (-1: ℤ) ^ ((2: Fin (0 + 3)) : ℕ) = 1 := rfl
    rw [e1,e2,e3,one_smul,neg_one_smul,one_smul,hD j _ _ h0,hD j _ _ h1,hD j _ _ h2]
    suffices h7: (QuotientGroup.mk (s := N j) ⟨_,h0⟩ : F j ⧸ N j) *
        (QuotientGroup.mk (s := N j) ⟨_,h1⟩ : F j ⧸ N j)⁻¹ *
        (QuotientGroup.mk (s := N j) ⟨_,h2⟩ : F j ⧸ N j) = 1 from congrArg Additive.ofMul h7
    rw [← QuotientGroup.mk_inv,← QuotientGroup.mk_mul,← QuotientGroup.mk_mul]
    refine (QuotientGroup.eq_one_iff _).2 ?_
    rw [Subgroup.mem_subgroupOf]
    change d (X.δ 0 w) (X.δ 0 w') * (d (X.δ 1 w) (X.δ 1 w'))⁻¹ * d (X.δ 2 w) (X.δ 2 w') ∈ F (j + 1)
    simp only [d] at h0 h1 h2 ⊢
    rw [hg w,hg w']
    have h5 := inv_mem (hcomm j _ (inv_mem h2) (g (X.δ 0 w))⁻¹)
    convert h5 using 1
    group
end data
end Tower
namespace Tower
open Helper3b
theorem generateStatement (X: SSet.{u}) : GenerateStatement X := fun _ p k hH hp _ _ φ hφ =>
  Helper1e.generate p k hH hp φ hφ
theorem transportStatement (X: SSet.{u}) [X.KanComplex] [X.IsConnected] : TransportStatement X :=
  fun _ _ _ hp _ _ _ _ _ hκ z₀ z₁ x₀ h => by
    obtain ⟨x₁,h1,h2⟩ := Helper3e.transport _ _ _ hp hκ z₀ z₁ x₀ ⟨h.img,h.face⟩
    exact ⟨x₁,⟨h1.img,h1.face⟩,h2⟩
theorem rankStatement (X: SSet.{u})
    (hX: ∀ n,FiniteDimensional ℚ (X.homology coeff.{u} n: ModuleCat.{u} ℚ)) :
    RankStatement X := fun _ p k hP => Helper2e.ratFin_relA p k (hP (k + 2)) (hX (k + 1))
end Tower
namespace Tower
theorem detectStatement (X: SSet.{u}) : DetectStatement X := fun _ p k hH hp _ _ D hadd hhat x y h hb =>
  Helper1f.detect p k hH hp D hadd hhat x y h hb
theorem main_of_graded (hGr: ∀ X: SSet.{u},X.KanComplex → X.IsConnected →
    NilpotentSpace (SSet.toTop.obj X) → ∀ m,Nonempty (Graded X m)) :
    ∀ X: SSet.{u},X.KanComplex → X.IsConnected → NilpotentSpace (SSet.toTop.obj X) →
      (∀ n: ℕ,FiniteDimensional ℚ (X.homology coeff.{u} n: ModuleCat.{u} ℚ)) →
      ∃ Y: SSet.{u},Y.IsConnected ∧ (∀ n: ℕ,(Y.nonDegenerate n).Finite) ∧
        ((∃ f: X ⟶ Y,RationalEquivalence f) ∨ (∃ f: Y ⟶ X,RationalEquivalence f)) := by
  intro X h1 h2 h3 h4
  exact main_of_conv X (generateStatement X) (transportStatement X) (rankStatement X h4)
    (htp_of_graded (generateStatement X) (transportStatement X) (rankStatement X h4)
      (detectStatement X) (hGr X h1 h2 h3))
end Tower
namespace Helper3f
section simplex
variable {T: Type u} [TopologicalSpace T]
noncomputable def seg: Path (stdSimplex.vertex 0: stdSimplex ℝ (Fin 2)) (stdSimplex.vertex 1) where
  toFun t := stdSimplexHomeomorphUnitInterval.symm t
  continuous_toFun := by fun_prop
  source' := stdSimplexHomeomorphUnitInterval.symm_apply_eq.2 rfl
  target' := stdSimplexHomeomorphUnitInterval.symm_apply_eq.2 rfl
noncomputable def fc (i: Fin 3) : C(stdSimplex ℝ (Fin 2),stdSimplex ℝ (Fin 3)) :=
  ⟨stdSimplex.map i.succAbove,stdSimplex.continuous_map _⟩
noncomputable def pathOf (c: C(stdSimplex ℝ (Fin 2),T)) :
    Path (c (stdSimplex.vertex 0)) (c (stdSimplex.vertex 1)) := seg.map c.continuous
theorem fc_vertex (i: Fin 3) (j: Fin 2) :
    fc i (stdSimplex.vertex j) = stdSimplex.vertex (i.succAbove j) :=
  stdSimplex.map_vertex _ _
theorem triangle_aux (c: C(stdSimplex ℝ (Fin 3),T)) (c₀ c₁ c₂: C(stdSimplex ℝ (Fin 2),T))
    (h₀: c₀ = c.comp (fc 0)) (h₁: c₁ = c.comp (fc 1)) (h₂: c₂ = c.comp (fc 2)) :
    ∃ (e₁: c₀ (stdSimplex.vertex 0) = c₂ (stdSimplex.vertex 1))
      (e₀: c₁ (stdSimplex.vertex 0) = c₂ (stdSimplex.vertex 0))
      (e₂: c₁ (stdSimplex.vertex 1) = c₀ (stdSimplex.vertex 1)),
      Path.Homotopic (pathOf c₁)
        (((pathOf c₂).trans ((pathOf c₀).cast e₁.symm rfl)).cast e₀ e₂) := by
  subst h₀ h₁ h₂
  have f₁: fc 0 (stdSimplex.vertex 0) = fc 2 (stdSimplex.vertex 1) := by
    rw [fc_vertex,fc_vertex]
    rfl
  have f₀: fc 1 (stdSimplex.vertex 0) = fc 2 (stdSimplex.vertex 0) := by
    rw [fc_vertex,fc_vertex]
    rfl
  have f₂: fc 1 (stdSimplex.vertex 1) = fc 0 (stdSimplex.vertex 1) := by
    rw [fc_vertex,fc_vertex]
    rfl
  refine ⟨congrArg c f₁,congrArg c f₀,congrArg c f₂,?_⟩
  have: ContractibleSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).contractibleSpace ⟨_,(stdSimplex.vertex (0: Fin 3)).2⟩
  have h := (SimplyConnectedSpace.paths_homotopic (pathOf (fc 1))
    (((pathOf (fc 2)).trans ((pathOf (fc 0)).cast f₁.symm rfl)).cast f₀ f₂)).map c
  have h2: ((((pathOf (fc 2)).trans ((pathOf (fc 0)).cast f₁.symm rfl)).cast f₀ f₂).map
      c.continuous) = ((pathOf (c.comp (fc 2))).trans
        ((pathOf (c.comp (fc 0))).cast (congrArg c f₁).symm rfl)).cast (congrArg c f₀)
          (congrArg c f₂) := by
    have h3 := Path.map_trans (pathOf (fc 2)) ((pathOf (fc 0)).cast f₁.symm rfl) c.continuous
    ext t
    exact congrArg (fun q => q t) h3
  rw [h2] at h
  exact h
end simplex
section realization
variable (X: SSet.{u})
noncomputable def ch {n: ℕ} (x: X _⦋n⦌) : C(stdSimplex ℝ (Fin (n + 1)),SSet.toTop.obj X) :=
  (SSet.toTop.obj X).toSSetObjEquiv (op ⦋n⦌) ((sSetTopAdj.unit.app X).app _ x)
theorem ch_face (w: X _⦋2⦌) (i: Fin 3) : ch X (X.δ i w) = (ch X w).comp (fc i) := by
  have h: (sSetTopAdj.unit.app X).app _ (X.δ i w) =
      (TopCat.toSSet.obj (SSet.toTop.obj X)).δ i ((sSetTopAdj.unit.app X).app _ w) :=
    SSet.δ_naturality_apply (sSetTopAdj.unit.app X) i w
  ext z
  unfold ch
  rw [h]
  rfl
noncomputable def edgePath (e: X _⦋1⦌) :
    Path (ch X e (stdSimplex.vertex 0)) (ch X e (stdSimplex.vertex 1)) := pathOf (ch X e)
theorem triangle (w: X _⦋2⦌) :
    ∃ (e₁: ch X (X.δ 0 w) (stdSimplex.vertex 0) = ch X (X.δ 2 w) (stdSimplex.vertex 1))
      (e₀: ch X (X.δ 1 w) (stdSimplex.vertex 0) = ch X (X.δ 2 w) (stdSimplex.vertex 0))
      (e₂: ch X (X.δ 1 w) (stdSimplex.vertex 1) = ch X (X.δ 0 w) (stdSimplex.vertex 1)),
      Path.Homotopic (edgePath X (X.δ 1 w))
        (((edgePath X (X.δ 2 w)).trans ((edgePath X (X.δ 0 w)).cast e₁.symm rfl)).cast e₀ e₂) :=
  triangle_aux (ch X w) _ _ _ (ch_face X w 0) (ch_face X w 1) (ch_face X w 2)
noncomputable def pt (x: X _⦋0⦌) : SSet.toTop.obj X := ch X x (stdSimplex.vertex 0)
theorem pt_face (e: X _⦋1⦌) (i: Fin 2) :
    pt X (X.δ i e) = ch X e (stdSimplex.vertex (i.succAbove 0)) := by
  have h: (sSetTopAdj.unit.app X).app _ (X.δ i e) =
      (TopCat.toSSet.obj (SSet.toTop.obj X)).δ i ((sSetTopAdj.unit.app X).app _ e) :=
    SSet.δ_naturality_apply (sSetTopAdj.unit.app X) i e
  have h2: ch X (X.δ i e) = (ch X e).comp
      ⟨stdSimplex.map i.succAbove,stdSimplex.continuous_map _⟩ := by
    ext z
    unfold ch
    rw [h]
    rfl
  have h3: stdSimplex.map (S := ℝ) i.succAbove (stdSimplex.vertex (0: Fin 1)) =
      stdSimplex.vertex (i.succAbove 0) := stdSimplex.map_vertex _ _
  rw [pt,h2,← h3]
  rfl
theorem pt_source (e: X _⦋1⦌) : pt X (X.δ 1 e) = ch X e (stdSimplex.vertex 0) := pt_face X e 1
theorem pt_target (e: X _⦋1⦌) : pt X (X.δ 0 e) = ch X e (stdSimplex.vertex 1) := pt_face X e 0
noncomputable def edgePath' (e: X _⦋1⦌) : Path (pt X (X.δ 1 e)) (pt X (X.δ 0 e)) :=
  (edgePath X e).cast (pt_source X e) (pt_target X e)
end realization
section loops
variable {T: Type u} [TopologicalSpace T]
def hm {a b: T} (q: Path a b) : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b :=
  Path.Homotopic.Quotient.mk q
theorem hm_trans {a b c: T} (q: Path a b) (q': Path b c) : hm (q.trans q') = hm q ≫ hm q' := rfl
variable [PathConnectedSpace T] (v: T)
noncomputable def lp {a b: T} (q: Path a b) : FundamentalGroup T v :=
  hm (PathConnectedSpace.somePath v a) ≫ hm q ≫
    Groupoid.inv (hm (PathConnectedSpace.somePath v b))
theorem lp_congr {a b: T} {q q': Path a b} (h: q.Homotopic q') : lp v q = lp v q' := by
  have h1: hm q = hm q' := Path.Homotopic.Quotient.eq.2 h
  rw [lp,lp,h1]
theorem lp_cast {a b a' b': T} (q: Path a b) (h: a' = a) (h': b' = b) :
    lp v (q.cast h h') = lp v q := by
  subst h h'
  rfl
theorem lp_trans {a b c: T} (q: Path a b) (q': Path b c) :
    lp v (q.trans q') = lp v q' * lp v q := by
  rw [End.mul_def,lp,lp,lp,hm_trans]
  simp
theorem homotopic_of_lp_eq {a b: T} {q q': Path a b} (h: lp v q = lp v q') :
    q.Homotopic q' := by
  rw [lp,lp,cancel_epi,cancel_mono] at h
  exact Path.Homotopic.Quotient.eq.1 h
end loops
section edges
variable (X: SSet.{u}) [PathConnectedSpace (SSet.toTop.obj X)] (v: SSet.toTop.obj X)
noncomputable def ge (e: X _⦋1⦌) : FundamentalGroup (SSet.toTop.obj X) v :=
  (lp v (edgePath X e))⁻¹
theorem ge_mul (w: X _⦋2⦌) : ge X v (X.δ 1 w) = ge X v (X.δ 2 w) * ge X v (X.δ 0 w) := by
  obtain ⟨e₁,e₀,e₂,h⟩ := triangle X w
  have h1 := lp_congr v h
  rw [lp_cast,lp_trans,lp_cast] at h1
  rw [ge,ge,ge,h1,mul_inv_rev]
theorem ge_eq {x y: X _⦋1⦌} (hf: ∀ i: Fin 2,X.δ i x = X.δ i y) (h: ge X v x = ge X v y) :
    ((edgePath' X x).cast (congrArg (pt X) (hf 1)).symm (congrArg (pt X) (hf 0)).symm).Homotopic
      (edgePath' X y) := by
  apply homotopic_of_lp_eq v
  rw [edgePath',edgePath',lp_cast,lp_cast,lp_cast]
  exact inv_injective h
theorem exists_edge_group: ∃ (G: Type u) (_: Group G) (g: X _⦋0 + 1⦌ → G),
    (Group.IsNilpotent (FundamentalGroup (SSet.toTop.obj X) v) → Group.IsNilpotent G) ∧
    (∀ w: X _⦋2⦌,g (X.δ 1 w) = g (X.δ 2 w) * g (X.δ 0 w)) ∧
    ∀ (x y: X _⦋0 + 1⦌) (hf: ∀ i: Fin 2,X.δ i x = X.δ i y),g x = g y →
      ((edgePath' X x).cast (congrArg (pt X) (hf 1)).symm (congrArg (pt X) (hf 0)).symm).Homotopic
        (edgePath' X y) :=
  ⟨FundamentalGroup (SSet.toTop.obj X) v,inferInstance,ge X v,id,ge_mul X v,
    fun _ _ hf h => ge_eq X v hf h⟩
end edges
end Helper3f
namespace Tower
theorem graded_zero_of_nilpotent (X: SSet.{u}) [PathConnectedSpace (SSet.toTop.obj X)]
    (hX: NilpotentSpace (SSet.toTop.obj X)) (v: SSet.toTop.obj X)
    (hI: ∀ (x y: X _⦋0 + 1⦌) (hf: ∀ i: Fin 2,X.δ i x = X.δ i y),
      ((Helper3f.edgePath' X x).cast (congrArg (Helper3f.pt X) (hf 1)).symm
        (congrArg (Helper3f.pt X) (hf 0)).symm).Homotopic (Helper3f.edgePath' X y) → Htp x y) :
    Nonempty (Graded X 0) := by
  obtain ⟨G,_,g,h1,h2,h3⟩ := Helper3f.exists_edge_group X v
  have := h1 (hX v).1
  exact graded_zero g h2 fun x y hf h => hI x y hf (h3 x y hf h)
end Tower
namespace Helper1g
open Helper3f
theorem hom_ext_ch {X: SSet.{u}} {W: TopCat.{u}} (f g: SSet.toTop.obj X ⟶ W)
    (h: ∀ (n: ℕ) (x: X _⦋n⦌) (t: stdSimplex ℝ (Fin (n + 1))),f (ch X x t) = g (ch X x t)) :
    f = g := by
  apply (sSetTopAdj.homEquiv X W).injective
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  apply (W.toSSetObjEquiv m).injective
  refine ContinuousMap.ext fun t => ?_
  exact h m.unop.len x t
def Ind: Type u := ULift.{u} Prop
instance: TopologicalSpace Ind.{u} := ⊤
theorem exists_ch (X: SSet.{u}) (z: SSet.toTop.obj X) :
    ∃ (n: ℕ) (x: X _⦋n⦌) (t: stdSimplex ℝ (Fin (n + 1))),ch X x t = z := by
  let F: SSet.toTop.obj X → Ind.{u} := fun z =>
    ULift.up (∃ (n: ℕ) (x: X _⦋n⦌) (t: stdSimplex ℝ (Fin (n + 1))),ch X x t = z)
  let G: SSet.toTop.obj X → Ind.{u} := fun _ => ULift.up True
  let f: SSet.toTop.obj X ⟶ TopCat.of Ind.{u} := TopCat.ofHom ⟨F,continuous_top⟩
  let g: SSet.toTop.obj X ⟶ TopCat.of Ind.{u} := TopCat.ofHom ⟨G,continuous_top⟩
  have h: f = g := hom_ext_ch f g fun n x t =>
    congrArg ULift.up (eq_true ⟨n,x,t,rfl⟩)
  have h1: F z = G z := ConcreteCategory.congr_hom h z
  exact of_eq_true (congrArg ULift.down h1)
theorem app_map {X Y: SSet.{u}} (φ: X ⟶ Y) {m n: ℕ} (θ: ⦋m⦌ ⟶ ⦋n⦌) (x: X _⦋n⦌) :
    φ.app _ (X.map θ.op x) = Y.map θ.op (φ.app _ x) :=
  ConcreteCategory.congr_hom (φ.naturality θ.op) x
theorem toSSet_map (T: TopCat.{u}) {m n: ℕ} (θ: ⦋m⦌ ⟶ ⦋n⦌) (s: (TopCat.toSSet.obj T) _⦋n⦌) :
    T.toSSetObjEquiv (op ⦋m⦌) ((TopCat.toSSet.obj T).map θ.op s) =
      (T.toSSetObjEquiv (op ⦋n⦌) s).comp
        ⟨stdSimplex.map θ.toOrderHom,stdSimplex.continuous_map _⟩ := by
  ext z
  rfl
theorem ch_map (X: SSet.{u}) {m n: ℕ} (θ: ⦋m⦌ ⟶ ⦋n⦌) (x: X _⦋n⦌) :
    ch X (X.map θ.op x) = (ch X x).comp
      ⟨stdSimplex.map θ.toOrderHom,stdSimplex.continuous_map _⟩ := by
  have h: (sSetTopAdj.unit.app X).app _ (X.map θ.op x) =
      (TopCat.toSSet.obj (SSet.toTop.obj X)).map θ.op ((sSetTopAdj.unit.app X).app _ x) :=
    app_map (Y := TopCat.toSSet.obj (SSet.toTop.obj X)) (sSetTopAdj.unit.app X) θ x
  unfold ch
  rw [h]
  exact toSSet_map _ θ _
theorem pt_map (X: SSet.{u}) {n: ℕ} (θ: ⦋0⦌ ⟶ ⦋n⦌) (i: Fin (n + 1))
    (hθ: θ.toOrderHom 0 = i) (x: X _⦋n⦌) :
    pt X (X.map θ.op x) = ch X x (stdSimplex.vertex i) := by
  have h: stdSimplex.map (S := ℝ) θ.toOrderHom (stdSimplex.vertex (0: Fin 1)) =
      stdSimplex.vertex (θ.toOrderHom 0) := stdSimplex.map_vertex _ _
  rw [pt,ch_map,← hθ,← h]
  rfl
theorem ch_vertex_zero (X: SSet.{u}) {n: ℕ} (x: X _⦋n⦌) :
    ∃ a: X _⦋0⦌,ch X x (stdSimplex.vertex 0) = pt X a :=
  ⟨X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x,
    (pt_map X (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) 0 rfl x).symm⟩
theorem joined_pt (X: SSet.{u}) (z: SSet.toTop.obj X) : ∃ a: X _⦋0⦌,Joined z (pt X a) := by
  obtain ⟨n,x,t,rfl⟩ := exists_ch X z
  obtain ⟨a,ha⟩ := ch_vertex_zero X x
  have: PathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_stdSimplex ℝ (Fin (n + 1))).isPathConnected
        ⟨_,(stdSimplex.vertex (0: Fin (n + 1))).2⟩)
  refine ⟨a,?_⟩
  rw [← ha]
  exact ⟨(PathConnectedSpace.somePath t (stdSimplex.vertex 0)).map (ch X x).continuous⟩
theorem pathConnected (X: SSet.{u}) [X.KanComplex] [X.IsConnected] :
    PathConnectedSpace (SSet.toTop.obj X) := by
  obtain ⟨x₀⟩ : Nonempty (X _⦋0⦌) := inferInstance
  refine ⟨⟨pt X x₀⟩,fun y z => ?_⟩
  obtain ⟨a,ha⟩ := joined_pt X y
  obtain ⟨b,hb⟩ := joined_pt X z
  obtain ⟨e⟩ := Helper3d.edge a b
  have h: Joined (pt X (X.δ 1 e.edge)) (pt X (X.δ 0 e.edge)) := ⟨edgePath' X e.edge⟩
  rw [e.src_eq,e.tgt_eq] at h
  exact (ha.trans h).trans hb.symm
end Helper1g
namespace Tower
theorem graded_zero_of_kan (X: SSet.{u}) [X.KanComplex] [X.IsConnected]
    (hX: NilpotentSpace (SSet.toTop.obj X))
    (hI: ∀ (x y: X _⦋0 + 1⦌) (hf: ∀ i: Fin 2,X.δ i x = X.δ i y),
      ((Helper3f.edgePath' X x).cast (congrArg (Helper3f.pt X) (hf 1)).symm
        (congrArg (Helper3f.pt X) (hf 0)).symm).Homotopic (Helper3f.edgePath' X y) → Htp x y) :
    Nonempty (Graded X 0) := by
  have := Helper1g.pathConnected X
  obtain ⟨x₀⟩ : Nonempty (X _⦋0⦌) := inferInstance
  exact graded_zero_of_nilpotent X hX (Helper3f.pt X x₀) hI
end Tower
namespace Bridge
abbrev D (n : ℕ) := stdSimplex ℝ (Fin (n + 1))
def bd {n : ℕ} (z : D n) : Prop := ∃ i, z.val i = 0
abbrev Cb (n : ℕ) := Fin n → unitInterval
variable {T : Type u} [TopologicalSpace T]
structure Param (n : ℕ) where
  p : C(Cb n, D n)
  onto : Function.Surjective p
  boundary : ∀ z, bd (p z) ↔ z ∈ Cube.boundary (Fin n)
  inj : ∀ z z', p z = p z' → ¬ bd (p z) → z = z'
def Tri (n : ℕ) (v : T) (c : C(D (n+1), T)) (a b d : C(D n,T)) : Prop :=
  (∀ z, c (stdSimplex.map (0 : Fin (n+2)).succAbove z) = a z) ∧
  (∀ z, c (stdSimplex.map (1 : Fin (n+2)).succAbove z) = b z) ∧
  (∀ z, c (stdSimplex.map (2 : Fin (n+2)).succAbove z) = d z) ∧
  ∀ (i : Fin (n+2)), 3 ≤ i.val → ∀ z, c (stdSimplex.map i.succAbove z) = v
def PairPath {n : ℕ} (x y a b : C(D n,T)) : Prop :=
  ∃ (H : ContinuousMap.Homotopy x a) (K : ContinuousMap.Homotopy y b),
    ∀ t : unitInterval, ∀ z, bd z → H (t,z) = K (t,z)
end Bridge
namespace Bridge
namespace CubeParam
open scoped unitInterval
variable {n : ℕ}
noncomputable def cut (t : I) (x : D n) : D (n+1) := by
  refine ⟨Fin.cons ((1 - (t : ℝ)) * x.val 0)
    (Fin.cons ((t : ℝ) * x.val 0) (fun j : Fin n => x.val j.succ)), ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    exact ⟨mul_nonneg (sub_nonneg.mpr t.2.2) (x.2.1 0),
      mul_nonneg t.2.1 (x.2.1 0), fun j => x.2.1 j.succ⟩
  · have h := x.2.2
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    linarith only [h]
lemma continuous_cut : Continuous (fun p : I × D n => cut p.1 p.2) := by
  have ht : Continuous (fun p : I × D n => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hz (j : Fin (n+1)) : Continuous (fun p : I × D n => p.2.val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  unfold cut
  apply Continuous.subtype_mk
  apply continuous_pi
  simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  exact ⟨(continuous_const.sub ht).mul (hz 0), ht.mul (hz 0), fun j => hz j.succ⟩
lemma cut_bd (t : I) (x : D n) :
    bd (cut t x) ↔ (t = 0 ∨ t = 1) ∨ bd x := by
  have he : (1 : ℝ) = (t : ℝ) ↔ t = 1 := eq_comm.trans Set.Icc.coe_eq_one
  simp only [bd, cut, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, mul_eq_zero,
    sub_eq_zero, he, Set.Icc.coe_eq_zero]
  tauto
lemma cut_inj {t s : I} {x y : D n} (h : cut t x = cut s y) (hx : ¬ bd x) :
    t = s ∧ x = y := by
  have hh := congrArg Subtype.val h
  simp only [cut, Fin.cons_inj] at hh
  obtain ⟨h₀, h₁, ht⟩ := hh
  have he : x.val 0 = y.val 0 := by linarith only [h₀, h₁]
  refine ⟨Subtype.ext ?_, Subtype.ext (funext (Fin.forall_fin_succ.mpr ⟨he, congrFun ht⟩))⟩
  rw [← he] at h₁
  exact mul_right_cancel₀ (fun hz => hx ⟨0, hz⟩) h₁
lemma cut_onto (x : D (n+1)) : ∃ (t : I) (y : D n), cut t y = x := by
  have hr := add_nonneg (x.2.1 0) (x.2.1 1)
  let y : D n := ⟨Fin.cons (x.val 0 + x.val 1) (fun i : Fin n => x.val i.succ.succ), by
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    exact ⟨hr, fun i => x.2.1 i.succ.succ⟩, by
    have hx := x.2.2
    simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one] at hx
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_assoc]
    exact hx⟩
  let t : I := ⟨x.val 1 / (x.val 0 + x.val 1),
    unitInterval.div_mem (x.2.1 1) hr (le_add_of_nonneg_left (x.2.1 0))⟩
  have ht : (t : ℝ) * (x.val 0 + x.val 1) = x.val 1 := by
    by_cases hz : x.val 0 + x.val 1 = 0
    · rw [hz, mul_zero]
      linarith only [hz, x.2.1 0, x.2.1 1]
    · exact div_mul_cancel₀ _ hz
  refine ⟨t, y, Subtype.ext (funext ?_)⟩
  simp only [Fin.forall_fin_succ, cut, y, Fin.cons_succ, Fin.cons_zero, Fin.succ_zero_eq_one]
  exact ⟨by linarith only [ht], ht, fun _ => trivial⟩
noncomputable def extend (P : Param n) : Param (n+1) where
  p := ⟨fun z => cut (z 0) (P.p (Fin.tail z)),
    continuous_cut.comp' (f := fun z : Cb (n+1) => (z 0, P.p (Fin.tail z)))
      (by unfold Fin.tail; fun_prop)⟩
  onto := by
    intro x
    obtain ⟨t, y, h⟩ := cut_onto x
    obtain ⟨z, rfl⟩ := P.onto y
    refine ⟨Fin.cons t z, ?_⟩
    simp only [ContinuousMap.coe_mk, Fin.cons_zero, Fin.tail_cons]
    exact h
  boundary := by
    intro z
    change bd (cut (z 0) (P.p (Fin.tail z))) ↔ ∃ i, z i = 0 ∨ z i = 1
    rw [cut_bd, P.boundary]
    simp only [Cube.boundary, Set.mem_setOf_eq, Fin.tail, Fin.exists_fin_succ]
  inj := by
    intro z z' h hz
    have hn : ¬ bd (P.p (Fin.tail z)) :=
      fun hx => hz ((cut_bd (z 0) _).mpr (Or.inr hx))
    obtain ⟨h₀, h₁⟩ := cut_inj (t := z 0) (s := z' 0)
      (x := P.p (Fin.tail z)) (y := P.p (Fin.tail z')) h hn
    exact funext (Fin.forall_fin_succ.mpr ⟨h₀, congrFun (P.inj _ _ h₁ hn)⟩)
theorem exists_param (n : ℕ) : Nonempty (Param n) := by
  induction n with
  | zero =>
    refine ⟨⟨ContinuousMap.const _ (stdSimplex.vertex 0),
      fun _ => ⟨fun _ => 0, Subsingleton.elim _ _⟩, ?_, fun _ _ _ _ => Subsingleton.elim _ _⟩⟩
    intro z
    constructor
    · rintro ⟨i, hi⟩
      have he := stdSimplex.eq_one_of_unique (stdSimplex.vertex (S := ℝ) (0 : Fin 1)) i
      exact (one_ne_zero (he.symm.trans hi)).elim
    · rintro ⟨i, _⟩
      exact Fin.elim0 i
  | succ n ih => exact ih.map extend
lemma face_val (i : Fin (n+2)) (x : D n) :
    (stdSimplex.map i.succAbove x).val = Fin.insertNth i 0 x.val := by
  funext k
  change FunOnFinite.linearMap ℝ ℝ i.succAbove x.val k = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i k
  · simp [Fin.succAbove_ne]
  · simp
variable {T : Type u} [TopologicalSpace T] {v : T}
  {c : C(D (n+1), T)} {a b d : C(D n,T)}
lemma constant_face (h : Tri n v c a b d) (x : D (n+1)) (i : Fin (n+2))
    (hi : 3 ≤ i.val) (hx : x.val i = 0) : c x = v := by
  let y : D n := ⟨fun j => x.val (i.succAbove j), fun j => x.2.1 _, by
    have he := x.2.2
    rw [Fin.sum_univ_succAbove _ i, hx, zero_add] at he
    exact he⟩
  have he : x = stdSimplex.map i.succAbove y := by
    apply Subtype.ext
    rw [face_val]
    exact Fin.eq_insertNth_iff.mpr ⟨hx, rfl⟩
  rw [he]
  exact h.2.2.2 i hi y
noncomputable def bend (s t : I) (x : D n) : D (n+2) := by
  let m := (s : ℝ) * min (t : ℝ) (1 - (t : ℝ))
  have hm : 0 ≤ m := mul_nonneg s.2.1 (le_min t.2.1 (sub_nonneg.mpr t.2.2))
  have hm' : m ≤ min (t : ℝ) (1 - (t : ℝ)) :=
    mul_le_of_le_one_left (le_min t.2.1 (sub_nonneg.mpr t.2.2)) s.2.2
  refine ⟨Fin.cons ((1 - (t : ℝ) - m) * x.val 0)
    (Fin.cons (2 * m * x.val 0)
      (Fin.cons (((t : ℝ) - m) * x.val 0) (fun j : Fin n => x.val j.succ))), ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Fin.cons_succ, Fin.cons_zero]
    exact ⟨mul_nonneg (sub_nonneg.mpr (hm'.trans (min_le_right _ _))) (x.2.1 0),
      mul_nonneg (mul_nonneg (by norm_num) hm) (x.2.1 0),
      mul_nonneg (sub_nonneg.mpr (hm'.trans (min_le_left _ _))) (x.2.1 0),
      fun i => x.2.1 _⟩
  · have hx := x.2.2
    rw [Fin.sum_univ_succ] at hx
    simp only [Fin.sum_univ_succ, Fin.cons_succ, Fin.cons_zero]
    linarith only [hx]
lemma continuous_bend : Continuous (fun p : I × I × D n => bend p.1 p.2.1 p.2.2) := by
  have hs : Continuous (fun p : I × I × D n => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun p : I × I × D n => (p.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hc : Continuous (fun p : I × I × D n => 1 - (p.2.1 : ℝ)) := continuous_const.sub ht
  have hm := hs.mul (ht.min hc)
  have hz (j : Fin (n+1)) : Continuous (fun p : I × I × D n => p.2.2.val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  unfold bend
  apply Continuous.subtype_mk
  apply continuous_pi
  simp only [Fin.forall_fin_succ, Fin.cons_succ, Fin.cons_zero]
  exact ⟨(hc.sub hm).mul (hz 0), (continuous_const.mul hm).mul (hz 0),
    (ht.sub hm).mul (hz 0), fun j => hz j.succ⟩
lemma bend_zero (t : I) (x : D n) :
    bend 0 t x = stdSimplex.map (1 : Fin (n+3)).succAbove (cut t x) := by
  apply Subtype.ext
  rw [face_val, ← Fin.succ_zero_eq_one]
  simp only [bend, cut, Fin.insertNth_succ_cons, Fin.insertNth_zero', Set.Icc.coe_zero,
    zero_mul, mul_zero, sub_zero]
lemma bend_left (t : I) (x : D n) (h : (t : ℝ) ≤ 1 / 2) :
    bend 1 t x = stdSimplex.map (2 : Fin (n+3)).succAbove
      (cut (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))) x) := by
  have ht : 2 * (t : ℝ) ∈ I := unitInterval.mul_pos_mem_iff (by norm_num : (0 : ℝ) < 2)
    |>.mpr ⟨t.2.1, h⟩
  have hm : (t : ℝ) ≤ 1 - (t : ℝ) := by linarith
  apply Subtype.ext
  rw [face_val, Set.projIcc_of_mem _ ht, ← Fin.succ_one_eq_two, ← Fin.succ_zero_eq_one]
  simp only [bend, cut, min_eq_left hm, Set.Icc.coe_one, one_mul, sub_self, zero_mul,
    Fin.insertNth_succ_cons, Fin.insertNth_zero', Fin.cons_inj, and_true]
  ring
lemma bend_right (t : I) (x : D n) (h : ¬ (t : ℝ) ≤ 1 / 2) :
    bend 1 t x = stdSimplex.map (0 : Fin (n+3)).succAbove
      (cut (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)) x) := by
  have ht : 2 * (t : ℝ) - 1 ∈ I :=
    unitInterval.two_mul_sub_one_mem_iff.mpr ⟨le_of_not_ge h, t.2.2⟩
  have hm : 1 - (t : ℝ) ≤ (t : ℝ) := by linarith
  apply Subtype.ext
  rw [face_val, Set.projIcc_of_mem _ ht]
  simp only [bend, cut, min_eq_right hm, Set.Icc.coe_one, one_mul, sub_self, zero_mul,
    Fin.insertNth_zero', Fin.cons_inj, true_and, and_true]
  constructor <;> ring
section Triangle
variable {f : C(D (n+2), T)} {a₀ a₁ a₂ : C(D (n+1), T)}
lemma bend_fixed (h : Tri (n+1) v f a₀ a₁ a₂) (s t : I) (x : D n)
    (hx : bd (cut t x)) : f (bend s t x) = f (bend 0 t x) := by
  rcases (cut_bd t x).mp hx with (rfl | rfl) | hx
  · apply congrArg f
    apply Subtype.ext
    simp [bend]
  · apply congrArg f
    apply Subtype.ext
    simp [bend]
  · change ∃ i, x.val i = 0 at hx
    obtain hx | ⟨i, hi⟩ := Fin.exists_fin_succ.mp hx
    · apply congrArg f
      apply Subtype.ext
      simp [bend, hx]
    · have hz (r : I) : f (bend r t x) = v := by
        apply constant_face h _ i.succ.succ.succ (by simp)
        simp only [bend, Fin.cons_succ, hi]
      exact (hz s).trans (hz 0).symm
lemma bend_homotopic (P : Param n) (h : Tri (n+1) v f a₀ a₁ a₂)
    (A B E : GenLoop (Fin (n+1)) T v)
    (ha : ∀ z, A z = a₀ ((extend P).p z)) (hb : ∀ z, B z = a₁ ((extend P).p z))
    (hd : ∀ z, E z = a₂ ((extend P).p z)) :
    GenLoop.Homotopic B (GenLoop.transAt 0 E A) := by
  have hzero (z : Cb (n+1)) : f (bend 0 (z 0) (P.p (Fin.tail z))) = B z := by
    rw [bend_zero, h.2.1]
    exact (hb z).symm
  refine ⟨{
    toFun := fun p => f (bend p.1 (p.2 0) (P.p (Fin.tail p.2)))
    continuous_toFun := f.continuous.comp' (continuous_bend.comp'
      (f := fun p : I × Cb (n+1) => (p.1, p.2 0, P.p (Fin.tail p.2)))
      (by unfold Fin.tail; fun_prop))
    map_zero_left := hzero
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro z
    change f (bend 1 (z 0) (P.p (Fin.tail z))) = GenLoop.transAt 0 E A z
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs with ht
    · rw [bend_left _ _ ht, h.2.2.1, hd]
      simp only [extend, ContinuousMap.coe_mk, Function.update_self, Fin.tail_update_zero]
    · rw [bend_right _ _ ht, h.1, ha]
      simp only [extend, ContinuousMap.coe_mk, Function.update_self, Fin.tail_update_zero]
  · intro s z hz
    change f (bend s (z 0) (P.p (Fin.tail z))) = B z
    exact (bend_fixed h s _ _ (((extend P).boundary z).mpr hz)).trans (hzero z)
end Triangle
end CubeParam
theorem param_tri (n : ℕ) : ∃ P : Param (n+2), ∀ {T : Type u} [TopologicalSpace T] (v : T)
    (c : C(D (n+2+1), T)) (a b d : C(D (n+2),T)) (h : Tri (n+2) v c a b d)
    (A B E : GenLoop (Fin (n+2)) T v) (ha : ∀ z, A z = a (P.p z))
    (hb : ∀ z, B z = b (P.p z)) (hd : ∀ z, E z = d (P.p z)),
    basedClass B = basedClass E * basedClass A := by
  obtain ⟨P⟩ := CubeParam.exists_param (n+1)
  refine ⟨CubeParam.extend P, ?_⟩
  intro T _ v c a b d h A B E ha hb hd
  calc
    basedClass B = basedClass (GenLoop.transAt 0 E A) := by
      unfold basedClass
      apply Quotient.sound
      exact CubeParam.bend_homotopic P h A B E ha hb hd
    _ = basedClass A * basedClass E :=
      (HomotopyGroup.mul_spec (i := 0) (p := A) (q := E)).symm
    _ = basedClass E * basedClass A := mul_comm _ _
end Bridge
namespace Sample
open MeasureTheory Filter Topology
abbrev Tick := Set.Ico (0 : ℝ) 1
variable {n m : ℕ}
noncomputable def cdf (z : Bridge.D n) (i : Fin (n+1)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ≤ i), z.val j
lemma cdf_last (z : Bridge.D n) : cdf z (Fin.last n) = 1 := by
  simpa only [cdf, Fin.le_last, Finset.filter_true] using z.2.2
noncomputable def ix (z : Bridge.D n) (t : Tick) : Fin (n+1) :=
  (Finset.univ.filter fun i => (t : ℝ) < cdf z i).min'
    ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [cdf_last]; exact t.2.2⟩⟩
lemma ix_lt (z : Bridge.D n) (t : Tick) : (t : ℝ) < cdf z (ix z t) := by
  have h : ix z t ∈ Finset.univ.filter (fun i => (t : ℝ) < cdf z i) :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp h).2
lemma ix_min (z : Bridge.D n) (t : Tick) (i : Fin (n+1))
    (h : (t : ℝ) < cdf z i) : ix z t ≤ i :=
  Finset.min'_le (Finset.univ.filter fun j => (t : ℝ) < cdf z j) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
theorem ix_mono (z : Bridge.D n) : Monotone (ix z) := by
  intro t s h
  change (t : ℝ) ≤ (s : ℝ) at h
  exact ix_min z t _ (lt_of_le_of_lt h (ix_lt z s))
lemma sum_iff (z : Bridge.D n) (t : Tick) (s : Finset (Fin (n+1)))
    (hs : ∀ i ∈ s, ∀ j, j ≤ i → j ∈ s) :
    (t : ℝ) < ∑ i ∈ s, z.val i ↔ ix z t ∈ s := by
  constructor
  · intro h
    have hn : s.Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at h
      exact (not_lt_of_ge t.2.1) h
    apply hs _ (Finset.max'_mem s hn)
    apply ix_min
    refine h.trans_le (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => z.2.1 i))
    exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.le_max' s i hi⟩
  · intro h
    refine (ix_lt z t).trans_le (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => z.2.1 i))
    exact fun j hj => hs _ h j (Finset.mem_filter.mp hj).2
lemma ix_iff (z : Bridge.D n) (t : Tick) (i : Fin (n+1)) :
    (t : ℝ) < cdf z i ↔ ix z t ≤ i := by
  unfold cdf
  rw [sum_iff z t]
  · simp
  · intro a ha b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.trans (Finset.mem_filter.mp ha).2⟩
theorem ix_pos (z : Bridge.D n) (t : Tick) : 0 < z.val (ix z t) := by
  by_contra! h
  let s := Finset.univ.filter fun j => j ≤ ix z t
  have hs : ix z t ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have ht : (t : ℝ) < ∑ i ∈ s.erase (ix z t), z.val i := by
    have he := Finset.sum_erase_add s z.val hs
    rw [le_antisymm h (z.2.1 _), add_zero] at he
    rw [he]
    exact ix_lt z t
  have hd : ∀ i ∈ s.erase (ix z t), ∀ j, j ≤ i → j ∈ s.erase (ix z t) := by
    intro i hi j hj
    obtain ⟨hne, him⟩ := Finset.mem_erase.mp hi
    have hj' := hj.trans_lt (lt_of_le_of_ne (Finset.mem_filter.mp him).2 hne)
    exact Finset.mem_erase.mpr ⟨hj'.ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'.le⟩⟩
  exact Finset.notMem_erase _ _ ((sum_iff z t _ hd).mp ht)
lemma ix_map (z : Bridge.D n) (f : Fin (n+1) →o Fin (m+1)) (t : Tick) :
    ix (stdSimplex.map f z) t = f (ix z t) := by
  have h (i : Fin (m+1)) : ix (stdSimplex.map f z) t ≤ i ↔ f (ix z t) ≤ i := by
    rw [← ix_iff]
    change (t : ℝ) < ∑ j ∈ Finset.univ.filter (fun j => j ≤ i),
      FunOnFinite.linearMap ℝ ℝ f z.val j ↔ _
    simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_fiberwise_eq_sum_filter,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rw [sum_iff z t]
    · simp
    · intro a ha b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (f.monotone hb).trans
        (Finset.mem_filter.mp ha).2⟩
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)
noncomputable abbrev μ : Measure ℝ := volume.restrict (Set.Ico 0 1)
lemma ix_near (z : Bridge.D n) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ w in 𝓝 z, ∃ A : Set ℝ, μ.real A < r ∧
      ∀ t : Tick, (t : ℝ) ∉ A → ix z t = ix w t := by
  let D (w : Bridge.D n) := ∑ i, (max (cdf z i) (cdf w i) - min (cdf z i) (cdf w i))
  have hc : Continuous D := by
    unfold D cdf
    fun_prop
  have hd : D z < r := by simpa [D] using hr
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hd)] with w hw
  let A (i : Fin (n+1)) := Set.Icc (min (cdf z i) (cdf w i)) (max (cdf z i) (cdf w i))
  refine ⟨⋃ i, A i, (measureReal_iUnion_fintype_le A).trans_lt (lt_of_le_of_lt ?_ hw), ?_⟩
  · change ∑ i, μ.real (A i) ≤ D w
    refine Finset.sum_le_sum fun i _ => ?_
    rw [measureReal_restrict_apply measurableSet_Icc]
    refine (measureReal_mono Set.inter_subset_left (by simp)).trans ?_
    exact (Real.volume_real_Icc_of_le ((min_le_left _ _).trans (le_max_left _ _))).le
  · intro t ht
    have hi (i : Fin (n+1)) : (t : ℝ) ∉ A i :=
      fun h => ht (Set.mem_iUnion.mpr ⟨i, h⟩)
    have he (i : Fin (n+1)) : ix z t ≤ i ↔ ix w t ≤ i := by
      rw [← ix_iff, ← ix_iff]
      constructor
      · intro h
        exact lt_of_not_ge fun h' => hi i ⟨(min_le_right _ _).trans h',
          h.le.trans (le_max_left _ _)⟩
      · intro h
        exact lt_of_not_ge fun h' => hi i ⟨(min_le_left _ _).trans h',
          h.le.trans (le_max_right _ _)⟩
    exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)
structure Trace (X : SSet.{u}) where
  read : ∀ {k : ℕ} (p : Fin (k+1) → Tick), Monotone p → X _⦋k⦌
  del : ∀ {k : ℕ} (p : Fin (k+2) → Tick) (hp : Monotone p) (i : Fin (k+2))
    (hq : Monotone (p ∘ i.succAbove)), X.δ i (read p hp) = read (p ∘ i.succAbove) hq
variable {X : SSet.{u}}
def Agree (a b : Trace X) (A : Set ℝ) : Prop :=
  ∀ {k : ℕ} (p : Fin (k+1) → Tick) (hp : Monotone p), (∀ i, (p i : ℝ) ∉ A) →
    a.read p hp = b.read p hp
def Near (a : Trace X) (r : ℝ) : Set (Trace X) :=
  {b | ∃ A : Set ℝ, μ.real A < r ∧ Agree a b A}
lemma near_self (a : Trace X) {r : ℝ} (hr : 0 < r) : a ∈ Near a r :=
  ⟨∅, by simpa using hr, by intro k p hp ht; rfl⟩
instance : TopologicalSpace (Trace X) where
  IsOpen s := ∀ a ∈ s, ∃ r : ℝ, 0 < r ∧ Near a r ⊆ s
  isOpen_univ := fun _ _ => ⟨1, one_pos, Set.subset_univ _⟩
  isOpen_inter := by
    intro s t hs ht a ha
    obtain ⟨r, hr, hr'⟩ := hs a ha.1
    obtain ⟨q, hq, hq'⟩ := ht a ha.2
    refine ⟨min r q, lt_min hr hq, ?_⟩
    rintro b ⟨A, hA, he⟩
    exact ⟨hr' ⟨A, hA.trans_le (min_le_left _ _), he⟩,
      hq' ⟨A, hA.trans_le (min_le_right _ _), he⟩⟩
  isOpen_sUnion := by
    intro S hS a ha
    obtain ⟨s, hs, ha⟩ := Set.mem_sUnion.mp ha
    obtain ⟨r, hr, hr'⟩ := hS s hs a ha
    exact ⟨r, hr, hr'.trans (Set.subset_sUnion_of_mem hs)⟩
lemma near_open (a : Trace X) (r : ℝ) : IsOpen (Near a r) := by
  rintro b ⟨A, hA, hab⟩
  refine ⟨r - μ.real A, sub_pos.mpr hA, ?_⟩
  rintro c ⟨B, hB, hbc⟩
  refine ⟨A ∪ B, (measureReal_union_le A B).trans_lt (by linarith), ?_⟩
  intro k p hp he
  exact (hab p hp fun i h => he i (Or.inl h)).trans
    (hbc p hp fun i h => he i (Or.inr h))
noncomputable def route (z : Bridge.D n) (p : Fin (m+1) → Tick) (hp : Monotone p) :
    ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨ix z ∘ p, (ix_mono z).comp hp⟩
noncomputable def chart (X : SSet.{u}) (x : X _⦋n⦌) (z : Bridge.D n) : Trace X where
  read p hp := X.map (route z p hp).op x
  del := by
    intro k p hp i hq
    exact (X.map_comp_apply (route z p hp).op (SimplexCategory.δ i).op x).symm
lemma chart_continuous (X : SSet.{u}) (x : X _⦋n⦌) : Continuous (chart X x) := by
  refine ⟨fun s hs => isOpen_iff_mem_nhds.mpr ?_⟩
  intro z hz
  obtain ⟨r, hr, h⟩ := hs (chart X x z) hz
  filter_upwards [ix_near z hr] with w hw
  obtain ⟨A, hA, he⟩ := hw
  apply h
  refine ⟨A, hA, ?_⟩
  intro k p hp ht
  refine congrArg (fun f : ⦋k⦌ ⟶ ⦋n⦌ => X.map f.op x) (show route z p hp = route w p hp from ?_)
  apply SimplexCategory.Hom.ext
  exact DFunLike.ext _ _ fun i => he (p i) (ht i)
lemma trace_ext (a b : Trace X)
    (h : ∀ {k : ℕ} (p : Fin (k+1) → Tick) (hp : Monotone p), a.read p hp = b.read p hp) :
    a = b := by
  cases a with
  | mk f hf =>
    cases b with
    | mk g hg =>
      have e : @f = @g := by funext k p hp; exact h p hp
      cases e
      rfl
lemma chart_map (X : SSet.{u}) (x : X _⦋n⦌) (f : ⦋m⦌ ⟶ ⦋n⦌) (z : Bridge.D m) :
    chart X (X.map f.op x) z = chart X x (stdSimplex.map f.toOrderHom z) := by
  apply trace_ext
  intro k p hp
  change X.map (route z p hp).op (X.map f.op x) =
    X.map (route (stdSimplex.map f.toOrderHom z) p hp).op x
  rw [← X.map_comp_apply]
  have he : route z p hp ≫ f = route (stdSimplex.map f.toOrderHom z) p hp := by
    apply SimplexCategory.Hom.ext
    exact DFunLike.ext _ _ fun i => (ix_map z f.toOrderHom (p i)).symm
  exact congrArg (fun g : ⦋k⦌ ⟶ ⦋n⦌ => X.map g.op x) he
noncomputable def charts (X : SSet.{u}) : X ⟶ TopCat.toSSet.obj (TopCat.of (Trace X)) where
  app d := ↾fun x => ((TopCat.of (Trace X)).toSSetObjEquiv d).symm
    ⟨chart X (n := d.unop.len) x, chart_continuous X (n := d.unop.len) x⟩
  naturality := by
    intro d e f
    apply ConcreteCategory.hom_ext
    intro x
    apply ((TopCat.of (Trace X)).toSSetObjEquiv e).injective
    apply ContinuousMap.ext
    intro z
    exact chart_map X (n := d.unop.len) (m := e.unop.len) x f.unop z
noncomputable def realize (X : SSet.{u}) : SSet.toTop.obj X ⟶ TopCat.of (Trace X) :=
  (sSetTopAdj.homEquiv X (TopCat.of (Trace X))).symm (charts X)
lemma realize_ch (X : SSet.{u}) (x : X _⦋n⦌) (z : Bridge.D n) :
    realize X (Helper3f.ch X x z) = chart X x z := by
  have h : sSetTopAdj.homEquiv X (TopCat.of (Trace X)) (realize X) = charts X :=
    Equiv.apply_symm_apply _ _
  rw [Adjunction.homEquiv_unit] at h
  exact congrArg (fun g : X ⟶ TopCat.toSSet.obj (TopCat.of (Trace X)) =>
    (TopCat.of (Trace X)).toSSetObjEquiv (op ⦋n⦌) (g.app _ x) z) h
noncomputable def samp (X : SSet.{u}) (x : SSet.toTop.obj X) {m : ℕ}
    (p : Fin (m+1) → Tick) (hp : Monotone p) : X _⦋m⦌ :=
  (show Trace X from realize X x).read p hp
theorem samp_ch (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) (z : Bridge.D n) {m : ℕ}
    (p : Fin (m+1) → Tick) (hp : Monotone p) :
    samp X (Helper3f.ch X x z) p hp =
      X.map (SimplexCategory.mkHom
        (⟨ix z ∘ p,(ix_mono z).comp hp⟩ : Fin (m+1) →o Fin (n+1))).op x :=
  congrArg (fun a : Trace X => a.read p hp) (realize_ch X x z)
theorem samp_del (X : SSet.{u}) (x : SSet.toTop.obj X) {m : ℕ}
    (p : Fin (m+2) → Tick) (hp : Monotone p) (i : Fin (m+2)) (hq : Monotone (p ∘ i.succAbove)) :
    X.δ i (samp X x p hp) = samp X x (p ∘ i.succAbove) hq :=
  (show Trace X from realize X x).del p hp i hq
def Match (F : Bridge.D n → Trace X) (z w : Bridge.D n) (A : Set ℝ) : Prop :=
  (∀ t : Tick, (t : ℝ) ∉ A → ix z t = ix w t) ∧ Agree (F z) (F w) A
lemma uniform_match (F : Bridge.D n → Trace X) (hF : Continuous F) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z w : Bridge.D n, dist z w < ε →
      ∃ A : Set ℝ, μ.real A < r ∧ Match F z w A := by
  let U (z : Bridge.D n) := {w | ∃ A : Set ℝ, μ.real A < r / 2 ∧ Match F z w A}
  have hU (z : Bridge.D n) : z ∈ interior (U z) := by
    apply mem_interior_iff_mem_nhds.mpr
    have hr' : 0 < r / 4 := by positivity
    have hnear : F ⁻¹' Near (F z) (r / 4) ∈ 𝓝 z :=
      ((near_open (F z) _).preimage hF).mem_nhds (near_self (F z) hr')
    filter_upwards [ix_near z hr', hnear] with w hw hw'
    obtain ⟨A, hA, hix⟩ := hw
    obtain ⟨B, hB, hag⟩ := hw'
    refine ⟨A ∪ B, (measureReal_union_le A B).trans_lt (by linarith), ?_, ?_⟩
    · exact fun t ht => hix t fun h => ht (Or.inl h)
    · intro k p hp ht
      exact hag p hp fun i h => ht i (Or.inr h)
  obtain ⟨ε, hε, hu⟩ := lebesgue_number_lemma_of_metric (c := fun z => interior (U z))
    isCompact_univ (fun _ => isOpen_interior) (fun z _ => Set.mem_iUnion.mpr ⟨z, hU z⟩)
  refine ⟨ε, hε, ?_⟩
  intro z w hzw
  obtain ⟨v, hv⟩ := hu z (Set.mem_univ _)
  have hz : z ∈ U v := interior_subset (hv (Metric.mem_ball_self hε))
  have hw : w ∈ U v := interior_subset (hv (Metric.mem_ball.mpr (by rwa [dist_comm])))
  obtain ⟨A, hA, hix, hag⟩ := hz
  obtain ⟨B, hB, hix', hag'⟩ := hw
  refine ⟨A ∪ B, (measureReal_union_le A B).trans_lt (by linarith), ?_, ?_⟩
  · intro t ht
    exact (hix t fun h => ht (Or.inl h)).symm.trans (hix' t fun h => ht (Or.inr h))
  · intro k p hp ht
    exact (hag p hp fun i h => ht i (Or.inl h)).symm.trans
      (hag' p hp fun i h => ht i (Or.inr h))
lemma avoid {ι : Type} [Fintype ι] (A : ι → Set ℝ) {r : ℝ}
    (ha : ∀ i, μ.real (A i) < r) (hc : (Fintype.card ι : ℝ) * r < 1) :
    ∃ t : Tick, ∀ i, (t : ℝ) ∉ A i := by
  have hU : μ.real (⋃ i, A i) < 1 := calc
    _ ≤ ∑ i, μ.real (A i) := measureReal_iUnion_fintype_le A
    _ ≤ ∑ _i : ι, r := Finset.sum_le_sum fun i _ => (ha i).le
    _ = Fintype.card ι * r := by simp
    _ < 1 := hc
  by_contra! h
  have hs : Set.Ico (0 : ℝ) 1 ⊆ ⋃ i, A i := by
    intro t ht
    exact Set.mem_iUnion.mpr (h ⟨t, ht⟩)
  have he := (measureReal_mono (μ := μ) hs).trans_lt hU
  rw [measureReal_restrict_apply_self, Real.volume_real_Ico_of_le zero_le_one, sub_zero] at he
  exact lt_irrefl _ he
lemma avoid_pairs {V : Type} [Fintype V] {R : V → V → Prop} {B : ℕ} {r : ℝ}
    (hr : 0 < r) (hr' : ((B + B * B : ℕ) : ℝ) * r < 1)
    (A : V → V → Set ℝ) (ha : ∀ i j, μ.real (A i j) < r)
    (v : V) (hB : Nat.card {j // R v j} ≤ B) :
    ∃ t : Tick, (∀ j, R v j → (t : ℝ) ∉ A v j) ∧
      ∀ i j, R v i → R v j → (t : ℝ) ∉ A i j := by
  classical
  let N := {j // R v j}
  let Y : N ⊕ (N × N) → Set ℝ := Sum.elim (fun j : N => A v j.val)
    (fun p : N × N => A p.1.val p.2.val)
  have hy (i) : μ.real (Y i) < r := by
    cases i with
    | inl j => exact ha _ _
    | inr p => exact ha _ _
  have hc : Fintype.card (N ⊕ (N × N)) ≤ B + B * B := by
    have hN : Fintype.card N ≤ B := by rwa [← Nat.card_eq_fintype_card]
    rw [Fintype.card_sum, Fintype.card_prod]
    exact Nat.add_le_add hN (Nat.mul_le_mul hN hN)
  have hc' : (Fintype.card (N ⊕ (N × N)) : ℝ) ≤ ((B + B * B : ℕ) : ℝ) :=
    Nat.cast_le.mpr hc
  obtain ⟨t, ht⟩ := avoid Y hy ((mul_le_mul_of_nonneg_right hc' hr.le).trans_lt hr')
  exact ⟨t, fun j hj => ht (.inl ⟨j, hj⟩), fun i j hi hj => ht (.inr (⟨i, hi⟩, ⟨j, hj⟩))⟩
theorem pick (X : SSet.{u}) {n : ℕ} (H : C(Bridge.D n, SSet.toTop.obj X)) (B : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {V : Type} [Fintype V] (a : V → Bridge.D n) (R : V → V → Prop),
      (∀ i j, R i j → dist (a i) (a j) < ε) →
      (∀ i, Nat.card {j // R i j} ≤ B) →
      ∃ t : V → Tick, (∀ i j, R i j → ix (a i) (t i) = ix (a j) (t i)) ∧
      ∀ i j : V, ∀ {m : ℕ} (p : Fin (m+1) → V) (hp : Monotone (t ∘ p)),
        (∀ k, R (p k) i ∧ R (p k) j) → R i j →
        samp X (H (a i)) (t ∘ p) hp = samp X (H (a j)) (t ∘ p) hp := by
  let F : Bridge.D n → Trace X := fun z => realize X (H z)
  have hF : Continuous F := (realize X).hom.continuous.comp H.continuous
  let r : ℝ := 1 / (((B + B * B : ℕ) : ℝ) + 1)
  have hr : 0 < r := by unfold r; positivity
  have hr' : ((B + B * B : ℕ) : ℝ) * r < 1 := by
    unfold r
    rw [← mul_div_assoc, mul_one, div_lt_one (by positivity)]
    exact lt_add_one _
  obtain ⟨ε, hε, hclose⟩ := uniform_match F hF hr
  refine ⟨ε, hε, ?_⟩
  intro V _ a R hd hb
  have hs (i j : V) : ∃ A : Set ℝ, μ.real A < r ∧ (R i j → Match F (a i) (a j) A) := by
    by_cases hij : R i j
    · obtain ⟨A, hA, hm⟩ := hclose _ _ (hd i j hij)
      exact ⟨A, hA, fun _ => hm⟩
    · exact ⟨∅, by simpa using hr, fun h => (hij h).elim⟩
  choose A ha hm using hs
  choose t ht ht' using fun v => avoid_pairs (R := R) hr hr' A ha v (hb v)
  refine ⟨t, fun i j hij => (hm i j hij).1 (t i) (ht i j hij), ?_⟩
  intro i j m p hp hR hij
  exact (hm i j hij).2 _ hp fun k => ht' (p k) i j (hR k).1 (hR k).2
end Sample
namespace Bridge
open CubeParam
open scoped unitInterval
variable {n : ℕ} {T : Type u} [TopologicalSpace T]
theorem merge_cut (t : I) (z : D (n+1)) :
    stdSimplex.map (0 : Fin (n+2)).predAbove (cut t z) = z := by
  apply Subtype.ext
  funext i
  change FunOnFinite.linearMap ℝ ℝ (0 : Fin (n+2)).predAbove (cut t z).val i = z.val i
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.predAbove_right_zero, Fin.predAbove_zero_succ, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  cases i using Fin.cases with
  | zero =>
    simp only [cut, Fin.cons_zero, Fin.cons_succ, if_true]
    ring
  | succ j =>
    simp only [cut, Fin.cons_zero, Fin.cons_succ, if_neg (Fin.succ_ne_zero j).symm, zero_add]
lemma cut_one_face (z : D (n+1)) :
    cut 1 z = stdSimplex.map (0 : Fin (n+3)).succAbove z := by
  apply Subtype.ext
  rw [face_val, Fin.insertNth_zero']
  simp only [cut, Set.Icc.coe_one, sub_self, zero_mul, one_mul, Fin.cons_inj, true_and]
  exact Fin.cons_self_tail z.val
lemma cut_zero_face (z : D (n+1)) :
    cut 0 z = stdSimplex.map (1 : Fin (n+3)).succAbove z := by
  apply Subtype.ext
  rw [face_val, ← Fin.succ_zero_eq_one]
  conv_rhs => rw [← Fin.cons_self_tail z.val, Fin.insertNth_succ_cons, Fin.insertNth_zero']
  simp only [cut, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul]
  rfl
theorem rel_to_omega {x y : C(D (n+1), T)}
    (h : ContinuousMap.HomotopicRel x y {z | bd z}) :
    ∃ c : C(D (n+2),T),
      (∀ z, c (stdSimplex.map (0 : Fin (n+3)).succAbove z) = x z) ∧
      (∀ z, c (stdSimplex.map (1 : Fin (n+3)).succAbove z) = y z) ∧
      ∀ z, bd (stdSimplex.map (0 : Fin (n+2)).predAbove z) →
        c z = x (stdSimplex.map (0 : Fin (n+2)).predAbove z) := by
  obtain ⟨H⟩ := h.symm
  let q : C(I × D (n+1), D (n+2)) := ⟨fun p => cut p.1 p.2, continuous_cut⟩
  have hq : Topology.IsQuotientMap q := by
    apply q.continuous.isClosedMap.isQuotientMap q.continuous
    intro z
    obtain ⟨t, w, hw⟩ := cut_onto z
    exact ⟨(t, w), hw⟩
  have hf : Function.FactorsThrough H.toContinuousMap q := by
    rintro ⟨t,z⟩ ⟨s,w⟩ he
    change cut t z = cut s w at he
    have ez : z = w := by
      rw [← merge_cut t z, he, merge_cut]
    subst w
    by_cases hz : bd z
    · exact (H.eq_snd t hz).trans (H.eq_snd s hz).symm
    · rw [(cut_inj he hz).1]
  let c := hq.lift H.toContinuousMap hf
  have hc (t : I) (z : D (n+1)) : c (cut t z) = H (t, z) :=
    DFunLike.congr_fun (hq.lift_comp H.toContinuousMap hf) (t,z)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro z
    rw [← cut_one_face, hc, H.apply_one]
  · intro z
    rw [← cut_zero_face, hc, H.apply_zero]
  · intro z hz
    obtain ⟨t, w, rfl⟩ := cut_onto z
    rw [merge_cut] at hz ⊢
    exact (hc t w).trans (H.eq_snd t hz)
end Bridge
namespace Bridge
variable {T : Type u} [TopologicalSpace T]
theorem null_of_loop {n : ℕ} (P : Param (n+2)) (v : T)
    (a : C(D (n+2),T)) (ha : ∀ z, bd z → a z = v)
    (A : GenLoop (Fin (n+2)) T v) (hA : ∀ z, A z = a (P.p z)) (h : basedClass A = 1) :
    ContinuousMap.HomotopicRel a (.const _ v) {z | bd z} := by
  change Quotient.mk (GenLoop.Homotopic.setoid _ _) A =
    Quotient.mk (GenLoop.Homotopic.setoid _ _) GenLoop.const at h
  have hrel : ContinuousMap.HomotopicRel A.val (.const _ v) (Cube.boundary (Fin (n+2))) :=
    Quotient.exact h
  obtain ⟨F⟩ := hrel
  obtain ⟨s, hs⟩ := P.onto.hasRightInverse
  let q : unitInterval × Cb (n+2) → unitInterval × D (n+2) := fun w => (w.1, P.p w.2)
  have hq : Topology.IsQuotientMap q := by
    refine .of_surjective_continuous ?_ (continuous_fst.prodMk (P.p.continuous.comp continuous_snd))
    rintro ⟨t, z⟩
    exact ⟨(t, s z), Prod.ext rfl (hs z)⟩
  let G : unitInterval × D (n+2) → T := fun w => F (w.1, s w.2)
  have hbd : ∀ t z, bd z → F (t, s z) = v := by
    intro t z hz
    exact F.eq_snd t ((P.boundary (s z)).mp (by rw [hs z]; exact hz))
  have cG : Continuous G := by
    apply hq.continuous_iff.mpr
    refine (map_continuous F).congr ?_
    rintro ⟨t, z⟩
    change F (t, z) = F (t, s (P.p z))
    by_cases hz : bd (P.p z)
    · exact (F.eq_snd t ((P.boundary z).mp hz)).trans (hbd t _ hz).symm
    · rw [← P.inj z (s (P.p z)) (hs _).symm hz]
  refine ⟨{ toFun := G
            continuous_toFun := cG
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro z
    exact (F.apply_zero (s z)).trans ((hA (s z)).trans (congrArg a (hs z)))
  · intro z
    exact F.apply_one (s z)
  · intro t z hz
    exact (hbd t z hz).trans (ha z hz).symm
namespace PairCollar
variable {m : ℕ}
noncomputable def stretch (m : ℕ) : C(unitInterval × Cb m, Cb m) where
  toFun w i := Set.projIcc (0 : ℝ) 1 zero_le_one
    ((1 + (w.1 : ℝ)) * (w.2 i : ℝ) - (w.1 : ℝ) / 2)
  continuous_toFun := by
    apply continuous_pi
    intro i
    fun_prop
lemma stretch_zero (z : Cb m) : stretch m (0, z) = z := by
  funext i
  simp only [stretch, ContinuousMap.coe_mk, Set.Icc.coe_zero, add_zero, one_mul, zero_div,
    sub_zero, Set.projIcc_val]
lemma stretch_boundary (t : unitInterval) {z : Cb m} (hz : z ∈ Cube.boundary (Fin m)) :
    stretch m (t, z) ∈ Cube.boundary (Fin m) := by
  obtain ⟨i, hi⟩ := hz
  refine ⟨i, ?_⟩
  simp only [stretch, ContinuousMap.coe_mk, projIcc_eq_zero, projIcc_eq_one]
  rcases hi with hi | hi
  · left
    rw [hi, Set.Icc.coe_zero, mul_zero]
    linarith [t.property.1]
  · right
    rw [hi, Set.Icc.coe_one, mul_one]
    linarith [t.property.1]
noncomputable def radius (m : ℕ) : C(Cb m, ℝ) where
  toFun z := ‖fun i => 4 * (z i : ℝ) - 2‖
  continuous_toFun := by
    apply Continuous.norm
    apply continuous_pi
    intro i
    fun_prop
lemma radius_boundary {z : Cb m} (hz : z ∈ Cube.boundary (Fin m)) :
    2 ≤ radius m z := by
  obtain ⟨i, hi⟩ := hz
  refine le_trans ?_ (norm_le_pi_norm (fun j => 4 * (z j : ℝ) - 2) i)
  rcases hi with hi | hi <;> norm_num [hi, Real.norm_eq_abs]
lemma stretch_outer {z : Cb m} (hz : 1 ≤ radius m z) :
    stretch m (1, z) ∈ Cube.boundary (Fin m) := by
  change 1 ≤ ‖fun i => 4 * (z i : ℝ) - 2‖ at hz
  have hn := not_lt.mpr hz
  rw [pi_norm_lt_iff zero_lt_one] at hn
  obtain ⟨i, hi⟩ := not_forall.mp hn
  have h : 1 ≤ abs (4 * (z i : ℝ) - 2) := by
    rw [← Real.norm_eq_abs]
    exact not_lt.mp hi
  refine ⟨i, ?_⟩
  simp only [stretch, ContinuousMap.coe_mk, Set.Icc.coe_one, projIcc_eq_zero, projIcc_eq_one]
  rcases le_abs.mp h with h | h
  · right
    linarith
  · left
    linarith
noncomputable def retractCollar (m : ℕ) : C(Cb m, Cb m) where
  toFun z i := Set.projIcc (0 : ℝ) 1 zero_le_one (2 - radius m z) * stretch m (1, z) i
  continuous_toFun := by
    apply continuous_pi
    intro i
    fun_prop
lemma retract_inner {z : Cb m} (hz : radius m z = 1) :
    retractCollar m z = stretch m (1, z) := by
  have he : Set.projIcc (0 : ℝ) 1 zero_le_one (2 - radius m z) = 1 :=
    projIcc_eq_one.mpr (by linarith)
  funext i
  simp only [retractCollar, ContinuousMap.coe_mk, he, one_mul]
lemma retract_boundary {z : Cb m} (hz : z ∈ Cube.boundary (Fin m)) :
    retractCollar m z = 0 := by
  have he : Set.projIcc (0 : ℝ) 1 zero_le_one (2 - radius m z) = 0 :=
    projIcc_eq_zero.mpr (by linarith [radius_boundary hz])
  funext i
  simp only [retractCollar, ContinuousMap.coe_mk, he, zero_mul, Pi.zero_apply]
def flat (f : C(Cb m, T)) : Prop :=
  ∀ z ∈ Cube.boundary (Fin m), ∀ w ∈ Cube.boundary (Fin m), f z = f w
noncomputable def compressed (P : Param m) (a : C(D m, T)) : C(Cb m, T) where
  toFun z := a (P.p (stretch m (1, z)))
  continuous_toFun := by fun_prop
noncomputable def compress (P : Param m) {v : T} (a : C(D m, T))
    (A : GenLoop (Fin m) T v) (hA : ∀ z, A z = a (P.p z)) :
    ContinuousMap.HomotopyWith A.val (compressed P a) flat where
  toFun w := A.val (stretch m w)
  continuous_toFun := A.val.continuous.comp (stretch m).continuous
  map_zero_left z := congrArg A.val (stretch_zero z)
  map_one_left z := hA (stretch m (1, z))
  prop' t z hz w hw := (A.property _ (stretch_boundary t hz)).trans
    (A.property _ (stretch_boundary t hw)).symm
noncomputable def moving (P : Param m) {a b c d : C(D m, T)}
    (H : ContinuousMap.Homotopy a b) (K : ContinuousMap.Homotopy c d)
    (w : unitInterval × Cb m) : T :=
  if 1 ≤ radius m w.2 then K (w.1, P.p (retractCollar m w.2))
  else H (w.1, P.p (stretch m (1, w.2)))
lemma moving_boundary (P : Param m) {a b c d : C(D m, T)}
    (H : ContinuousMap.Homotopy a b) (K : ContinuousMap.Homotopy c d)
    (t : unitInterval) {z : Cb m} (hz : z ∈ Cube.boundary (Fin m)) :
    moving P H K (t, z) = K (t, P.p 0) := by
  have h : 1 ≤ radius m z := by linarith [radius_boundary hz]
  simp only [moving, if_pos h, retract_boundary hz]
noncomputable def middle (P : Param m) (v : T)
    (a b : C(D m, T)) (ha : ∀ z, bd z → a z = v) (hb : ∀ z, bd z → b z = v)
    (H : ContinuousMap.Homotopy a b) (K : ContinuousMap.Homotopy (.const _ v) (.const _ v))
    (h : ∀ t z, bd z → H (t, z) = K (t, z)) :
    ContinuousMap.HomotopyWith (compressed P a) (compressed P b) flat where
  toFun := moving P H K
  continuous_toFun := by
    unfold moving
    refine Continuous.if_le ?_ ?_ continuous_const ?_ ?_
    · fun_prop
    · fun_prop
    · fun_prop
    · intro w hw
      rw [retract_inner hw.symm]
      exact (h _ _ ((P.boundary _).mpr (stretch_outer hw.le))).symm
  map_zero_left z := by
    unfold moving
    split
    · next hz => exact (K.apply_zero _).trans (ha _ ((P.boundary _).mpr (stretch_outer hz))).symm
    · exact H.apply_zero _
  map_one_left z := by
    unfold moving
    split
    · next hz => exact (K.apply_one _).trans (hb _ ((P.boundary _).mpr (stretch_outer hz))).symm
    · exact H.apply_one _
  prop' t z hz w hw := (moving_boundary P H K t hz).trans (moving_boundary P H K t hw).symm
end PairCollar
open PairCollar in
theorem pair_transport {n : ℕ} (P : Param (n+2)) (v : T)
    (a b : C(D (n+2),T)) (ha : ∀ z, bd z → a z = v) (hb : ∀ z, bd z → b z = v)
    (A B : GenLoop (Fin (n+2)) T v) (hA : ∀ z, A z = a (P.p z)) (hB : ∀ z, B z = b (P.p z))
    (h : PairPath a (.const _ v) b (.const _ v)) : Transport A B := by
  obtain ⟨H, K, hK⟩ := h
  let F := ((compress P a A hA).trans (middle P v a b ha hb H K hK)).trans (compress P b B hB).symm
  have hzero : (0 : Cb (n+2)) ∈ Cube.boundary (Fin (n+2)) := ⟨0, Or.inl rfl⟩
  let γ : Path v v := {
    toFun := fun t => F (t, 0)
    continuous_toFun := (map_continuous F).comp (continuous_id.prodMk continuous_const)
    source' := (F.apply_zero 0).trans (A.property 0 hzero)
    target' := (F.apply_one 0).trans (B.property 0 hzero) }
  exact ⟨γ, F.toHomotopy, fun t z hz => F.prop' t z hz 0 hzero⟩
end Bridge
namespace Bridge
variable {T : Type u} [TopologicalSpace T]
set_option maxHeartbeats 800000 in
theorem pair_squeeze (n : ℕ) :
    ∃ p : C(unitInterval × D n, unitInterval × D n),
      (∀ (t : unitInterval) (z : D n), t = 0 ∨ t = 1 ∨ bd z → p (t,z) = (0,z)) ∧
      ∀ w : unitInterval × D n, (w.1 : ℝ) = 1 / 2 → (p w).1 = 1 ∨ bd (p w).2 := by
  let m : ℝ := ↑(n+1)
  have hm : 0 < m := by unfold m; positivity
  let d : unitInterval × D n → ℝ := fun w =>
    Finset.univ.inf' Finset.univ_nonempty w.2.val
  let μ : unitInterval × D n → ℝ := fun w =>
    min (d w) (min (w.1 : ℝ) (1 - (w.1 : ℝ)) / m)
  have coord (i : Fin (n+1)) : Continuous (fun w : unitInterval × D n => w.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have hd : Continuous d :=
    Continuous.finset_inf'_apply (f := fun i (w : unitInterval × D n) => w.2.val i)
      Finset.univ_nonempty (fun i _ => coord i)
  have ct : Continuous (fun w : unitInterval × D n => (w.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hc : Continuous μ := hd.min ((ct.min (continuous_const.sub ct)).div_const m)
  have h0 : ∀ w, 0 ≤ μ w := fun w =>
    le_min (Finset.le_inf' _ _ (fun i _ => w.2.property.1 i))
      (div_nonneg (le_min w.1.property.1 (sub_nonneg.mpr w.1.property.2)) hm.le)
  have hi : ∀ w i, μ w ≤ w.2.val i := fun w i =>
    (min_le_left _ _).trans (Finset.inf'_le w.2.val (Finset.mem_univ i))
  have ht : ∀ w, μ w * m ≤ min (w.1 : ℝ) (1 - (w.1 : ℝ)) := fun w =>
    (le_div_iff₀ hm).mp (min_le_right _ _)
  have h1 : ∀ w, μ w * m ≤ 1 / 2 := by
    intro w
    linarith [(ht w).trans (min_le_left _ _), (ht w).trans (min_le_right _ _)]
  have hpos : ∀ w, 0 < 1 - μ w * m := fun w => by linarith [h1 w]
  let p : unitInterval × D n → unitInterval × D n := fun w =>
    (⟨2 * (μ w * m), mul_nonneg (by norm_num) (mul_nonneg (h0 w) hm.le),
        by linarith [h1 w]⟩,
      ⟨fun i => (w.2.val i - μ w) / (1 - μ w * m),
        fun i => div_nonneg (sub_nonneg.mpr (hi w i)) (hpos w).le, by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, w.2.property.2,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_comm _ (μ w)]
          exact div_self (hpos w).ne'⟩)
  have cp : Continuous p := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_const.mul (hc.mul continuous_const)
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact ((coord i).sub hc).div (continuous_const.sub (hc.mul continuous_const))
        (fun w => (hpos w).ne')
  refine ⟨⟨p,cp⟩, ?_, ?_⟩
  · intro t z h
    have hz : μ (t,z) = 0 := by
      refine le_antisymm ?_ (h0 _)
      rcases h with rfl | rfl | ⟨i,hi'⟩
      · refine nonpos_of_mul_nonpos_left ?_ hm
        exact (ht (0,z)).trans (min_le_left _ _)
      · refine nonpos_of_mul_nonpos_left ?_ hm
        simpa using (ht (1,z)).trans (min_le_right _ _)
      · exact (hi (t,z) i).trans hi'.le
    change p (t,z) = (0,z)
    apply Prod.ext
    · exact Subtype.ext (by simp [p, hz])
    · apply Subtype.ext
      funext i
      simp [p, hz]
  · intro w hw
    change (p w).1 = 1 ∨ bd (p w).2
    rcases min_choice (d w) (min (w.1 : ℝ) (1 - (w.1 : ℝ)) / m) with h | h
    · right
      obtain ⟨i, _, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w.2.val
      have hz : μ w = w.2.val i := h.trans he
      exact ⟨i, by simp [p, hz]⟩
    · left
      have he : μ w * m = 1 / 2 := by
        change μ w = _ at h
        rw [h, div_mul_cancel₀ _ hm.ne', hw]
        norm_num
      apply Subtype.ext
      change 2 * (μ w * m) = (1 : ℝ)
      rw [he]
      norm_num
theorem pair_null {n : ℕ} {x y a : C(D n,T)} (h : PairPath x y a a) :
    ContinuousMap.HomotopicRel x y {z | bd z} := by
  obtain ⟨H,K,e⟩ := h
  obtain ⟨p,hp,hmid⟩ := pair_squeeze n
  let F : unitInterval × D n → T := fun w =>
    if (w.1 : ℝ) ≤ 1 / 2 then H (p w) else K (p w)
  refine ⟨{ toFun := F
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · unfold F
    refine Continuous.if_le ((map_continuous H).comp p.continuous)
      ((map_continuous K).comp p.continuous)
      (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    intro w hw
    rcases hmid w hw with h1 | hb
    · have he : p w = (1, (p w).2) := Prod.ext h1 rfl
      rw [he, H.apply_one, K.apply_one]
    · exact e _ _ hb
  · intro z
    change F (0,z) = x z
    unfold F
    rw [hp 0 z (Or.inl rfl), if_pos (by norm_num : ((0 : unitInterval) : ℝ) ≤ 1 / 2),
      H.apply_zero]
  · intro z
    change F (1,z) = y z
    unfold F
    rw [hp 1 z (Or.inr (Or.inl rfl)),
      if_neg (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2), K.apply_zero]
  · intro t z hz
    change F (t,z) = x z
    unfold F
    rw [hp t z (Or.inr (Or.inr hz))]
    split
    · exact H.apply_zero _
    · exact (e 0 z hz).symm.trans (H.apply_zero z)
end Bridge
namespace Hat
variable {X : SSet.{u}} [X.KanComplex]
def Based {n : ℕ} (o a : X _⦋n+2⦌) : Prop :=
  ∀ j : Fin (n+3), X.δ j a = X.δ 0 o
def Bounds {n : ℕ} (a : ℕ → X _⦋n+2⦌) : Prop :=
  ∃ w : X _⦋n+3⦌, ∀ i : Fin (n+4), X.δ i w = a i.val
set_option maxHeartbeats 800000 in
theorem fill {d : ℕ} (r : ℕ) (hr : r < d+3)
    (t : ℕ → ℕ → X _⦋d⦌) (g : ℕ → X _⦋d+1⦌)
    (ht : ∀ i j : ℕ, i ≤ j → t i j = t (j+1) i)
    (hg : ∀ i : ℕ, i ≠ r → ∀ j : Fin (d+2), X.δ j (g i) = t i j.val) :
    ∃ w : X _⦋d+2⦌, (∀ i : Fin (d+3), i.val ≠ r → X.δ i w = g i.val) ∧
      ∀ j : Fin (d+2), X.δ j (X.δ ⟨r,hr⟩ w) = t r j.val := by
  have hc : SSet.horn.IsCompatible (i := (⟨r,hr⟩ : Fin (d+3)))
      (fun j _ => SSet.yonedaEquiv.symm (g j.val)) := by
    rw [SSet.horn.isCompatible_iff]
    intro j k hj hk hjk
    obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
    obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjk)
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      Fin.pred_succ, Fin.castPred_castSucc]
    have hj' : j.val ≠ r := fun h => hj (Fin.ext h)
    have hk' : k.val + 1 ≠ r := fun h => hk (Fin.ext h)
    have hle : j.val ≤ k.val := Nat.le_of_lt_succ hjk
    rw [Fin.val_castSucc, Fin.val_succ, hg _ hj', hg _ hk', ht _ _ hle]
  obtain ⟨φ,hφ⟩ := hc.exists_lift_of_kanComplex
  let w := SSet.yonedaEquiv φ
  have hw : ∀ i : Fin (d+3), i.val ≠ r → X.δ i w = g i.val := by
    intro i hi
    have h := congrArg SSet.yonedaEquiv (hφ i (fun h => hi (congrArg Fin.val h)))
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at h
    exact h
  refine ⟨w, hw, fun j => ?_⟩
  by_cases hj : r ≤ j.val
  · let i : Fin (d+2) := ⟨r, by omega⟩
    change X.δ j (X.δ i.castSucc w) = _
    have hjr : j.succ.val ≠ r := by rw [Fin.val_succ]; omega
    rw [← X.δ_comp_δ_apply (show i ≤ j from hj) w, hw j.succ hjr, hg _ hjr]
    exact (ht r j.val hj).symm
  · let k : Fin (d+2) := ⟨r-1, by omega⟩
    have h : (⟨r,hr⟩ : Fin (d+3)) = k.succ := Fin.ext (by dsimp [k]; omega)
    have hjk : j ≤ k := Fin.le_def.mpr (by dsimp [k]; omega)
    have hjr : j.castSucc.val ≠ r := by rw [Fin.val_castSucc]; omega
    rw [h, X.δ_comp_δ_apply hjk w, hw j.castSucc hjr, hg _ hjr]
    exact ht j.val k.val (Fin.le_def.mp hjk) |>.trans
      (by rw [show k.val + 1 = r by dsimp [k]; omega])
variable {n : ℕ} {o : X _⦋n+2⦌}
theorem closeRows (o : X _⦋n+2⦌) (r : ℕ) (hr : r < n+5)
    (t : ℕ → ℕ → X _⦋n+2⦌)
    (ht : ∀ i j : ℕ, i ≤ j → t i j = t (j+1) i)
    (hb : ∀ i : ℕ, i ≠ r → Bounds (t i)) : Bounds (t r) := by
  have he : ∀ i : ℕ, ∃ y : X _⦋n+3⦌, i ≠ r → ∀ j : Fin (n+4), X.δ j y = t i j.val := by
    intro i
    by_cases hi : i = r
    · exact ⟨X.σ 0 o, fun h => (h hi).elim⟩
    obtain ⟨w, hw⟩ := hb i hi
    exact ⟨w, fun _ => hw⟩
  choose g hg using he
  obtain ⟨w, _, hw⟩ := fill (d := n+2) r hr t g ht hg
  exact ⟨_, hw⟩
theorem complete (r : ℕ) (hr : r < n+4) (a : ℕ → X _⦋n+2⦌)
    (ha : ∀ i, Based o (a i)) :
    ∃ x, Based o x ∧ Bounds (fun i => if i = r then x else a i) := by
  obtain ⟨w, hw, hx⟩ := fill (d := n+1) r hr (fun _ _ => X.δ 0 o) a
    (fun _ _ _ => rfl) (fun i _ => ha i)
  refine ⟨_, hx, w, fun i => ?_⟩
  dsimp only
  split
  · next h => rw [show i = ⟨r,hr⟩ from Fin.ext h]
  · next h => exact hw i h
def pair {B : Type u} (o : B) (p : ℕ) (a : B) (i : ℕ) : B :=
  if i = p ∨ i = p + 1 then a else o
def tri {B : Type u} (o : B) (p : ℕ) (a b c : B) (i : ℕ) : B :=
  if i = p then a else if i = p+1 then b else if i = p+2 then c else o
variable (ho : Based o o) (hs : ∀ j : Fin (n+2), X.σ j (X.δ 0 o) = o)
include hs in
theorem dup {a : X _⦋n+2⦌} (ha : Based o a) (p : ℕ) (hp : p < n+3) :
    Bounds (pair o p a) := by
  let k : Fin (n+3) := ⟨p,hp⟩
  refine ⟨X.σ k a, fun i => ?_⟩
  unfold pair
  split
  · next h =>
      rcases h with h | h
      · exact X.δ_comp_σ_self'_apply (show i = k.castSucc from Fin.ext h) a
      · exact X.δ_comp_σ_succ'_apply (show i = k.succ from Fin.ext h) a
  · next h =>
      by_cases hlt : i.val < p
      · let l : Fin (n+2) := ⟨p-1, by omega⟩
        let j : Fin (n+3) := ⟨i.val, by omega⟩
        have hkl : k = l.succ := Fin.ext (by dsimp [k,l]; omega)
        have hjl : j ≤ l.castSucc := Fin.le_def.mpr (by dsimp [j,l]; omega)
        rw [hkl, show i = j.castSucc from Fin.ext rfl, X.δ_comp_σ_of_le_apply hjl, ha _, hs]
      · have hgt : k.succ < i := Fin.lt_def.mpr (by dsimp [k]; omega)
        rw [X.δ_comp_σ_of_gt'_apply hgt, ha _, hs]
include ho hs in
theorem emptyRow : Bounds (fun _ : ℕ => o) := by
  obtain ⟨w,hw⟩ := dup hs ho 0 (by omega)
  refine ⟨w, fun i => ?_⟩
  rw [hw, pair, ite_self]
include ho in
theorem basedTri {a b c : X _⦋n+2⦌} (ha : Based o a) (hb : Based o b)
    (hc : Based o c) (p i : ℕ) : Based o (tri o p a b c i) := by
  unfold tri
  split_ifs <;> assumption
include ho in
theorem lastTri (p : ℕ) (hp : p+2 < n+4) {a : X _⦋n+2⦌} (ha : Based o a) :
    ∃ z, Based o z ∧ Bounds (tri o p a o z) := by
  obtain ⟨z,hz,h⟩ := complete (p+2) hp _ (basedTri ho ha ho ho p)
  refine ⟨z,hz,?_⟩
  convert h using 1
  funext i
  unfold tri
  split_ifs <;> first | rfl | omega
include ho in
theorem firstTri (p : ℕ) (hp : p+2 < n+4) {b c : X _⦋n+2⦌}
    (hb : Based o b) (hc : Based o c) :
    ∃ z, Based o z ∧ Bounds (tri o p z b c) := by
  obtain ⟨z,hz,h⟩ := complete p (by omega) _ (basedTri ho ho hb hc p)
  refine ⟨z,hz,?_⟩
  convert h using 1
  funext i
  unfold tri
  split_ifs <;> rfl
def shiftRows {B : Type u} (o : B) (p : ℕ) (a b c z : B) (i : ℕ) : ℕ → B :=
  if i = p then tri o (p+1) a b c
  else if i = p+1 then pair o (p+2) c
  else if i = p+2 then tri o p a o z
  else if i = p+3 then tri o p b c z
  else if i = p+4 then pair o p c
  else fun _ => o
set_option maxHeartbeats 1600000 in
theorem shiftCompat {B : Type u} (o : B) (p : ℕ) (a b c z : B) (i j : ℕ) (h : i ≤ j) :
    shiftRows o p a b c z i j = shiftRows o p a b c z (j+1) i := by
  simp only [shiftRows, ite_apply, pair, tri]
  grind (splits := 24)
include ho hs in
theorem shift {p : ℕ} (hp : p+3 < n+4) {a b c z : X _⦋n+2⦌} (hc : Based o c)
    (h : Bounds (tri o (p+1) a b c)) (hz : Bounds (tri o p a o z)) :
    Bounds (tri o p b c z) := by
  have ht : ∀ i, i ≠ p+3 → Bounds (shiftRows o p a b c z i) := by
    intro i hi
    simp only [shiftRows, if_neg hi]
    split_ifs
    · exact h
    · exact dup hs hc _ (by omega)
    · exact hz
    · exact dup hs hc _ (by omega)
    · exact emptyRow ho hs
  have h' := closeRows o (p+3) (by omega) _ (shiftCompat o p a b c z) ht
  simpa [shiftRows] using h'
def shorten {B : Type u} (o : B) (p : ℕ) (a : ℕ → B) (z : B) (j : ℕ) : B :=
  if j = p+1 then z else if j = p+2 then o else a j
def shortRows {B : Type u} (o : B) (p : ℕ) (a : ℕ → B) (z : B) (i : ℕ) : ℕ → B :=
  if i = p then shorten o p a z
  else if i = p+1 then a
  else if i = p+2 then tri o p z (a (p+1)) (a (p+2))
  else if i = p+3 then pair o (p+1) (a (p+2))
  else if i < p then pair o (p-1) (a i)
  else pair o p (a (i-1))
set_option maxHeartbeats 1600000 in
theorem shortCompat {B : Type u} (o : B) (p : ℕ) (a : ℕ → B) (z : B)
    (i j : ℕ) (h : i ≤ j) :
    shortRows o p a z i j = shortRows o p a z (j+1) i := by
  simp only [shortRows, ite_apply, shorten, pair, tri]
  grind (splits := 24)
include hs in
theorem reduce {p : ℕ} (hp : p+2 < n+4) {a : ℕ → X _⦋n+2⦌} {z : X _⦋n+2⦌}
    (ha : ∀ i, Based o (a i)) (h : Bounds a)
    (hz : Bounds (tri o p z (a (p+1)) (a (p+2)))) :
    Bounds (shorten o p a z) := by
  have ht : ∀ i, i ≠ p → Bounds (shortRows o p a z i) := by
    intro i hi
    rw [shortRows, if_neg hi]
    split_ifs
    · exact h
    · exact hz
    · exact dup hs (ha _) _ (by omega)
    · exact dup hs (ha _) _ (by omega)
    · exact dup hs (ha _) _ (by omega)
  have h' := closeRows o p (by omega) _ (shortCompat o p a z) ht
  rw [shortRows, if_pos rfl] at h'
  exact h'
variable {A : Type u} [AddCommGroup A] {f : X _⦋n+2⦌ → A}
def Rule (o : X _⦋n+2⦌) (f : X _⦋n+2⦌ → A) (p : ℕ) : Prop :=
  ∀ a b c, Based o a → Based o b → Based o c → Bounds (tri o p a b c) →
    f b = f c + f a
include ho hs in
theorem allRules (hf : f o = 0) (h0 : Rule o f 0) (p : ℕ) (hp : p+2 < n+4) :
    Rule o f p := by
  induction p with
  | zero => exact h0
  | succ p ih =>
    intro a b c ha hb hc h
    obtain ⟨z,hz,haoz⟩ := lastTri ho p (by omega) ha
    have hbcz := shift ho hs hp hc h haoz
    have h1 := ih (by omega) a o z ha ho hz haoz
    have h2 := ih (by omega) b c z hb hc hz hbcz
    rw [hf] at h1
    rw [h2, add_right_comm, ← h1, zero_add]
theorem sumStep {B : Type u} (f : B → A) (o : B) (p : ℕ) (a : ℕ → B) (z : B)
    (h : f (a (p+2)) = f (a (p+3)) + f z) :
    ∑ i ∈ Finset.range (p+4), (-1 : ℤ) ^ i • f (a i) =
    ∑ i ∈ Finset.range (p+3), (-1 : ℤ) ^ i • f (shorten o (p+1) a z i) := by
  have he : ∑ i ∈ Finset.range (p+2), (-1 : ℤ) ^ i • f (shorten o (p+1) a z i) =
      ∑ i ∈ Finset.range (p+2), (-1 : ℤ) ^ i • f (a i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [shorten, if_neg (by omega), if_neg (by omega)]
  have hz : shorten o (p+1) a z (p+2) = z := if_pos rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ _ (p+2),
    he, hz, h, smul_add, pow_succ _ (p+2), mul_neg_one, neg_smul]
  abel
include ho hs in
theorem sumZero (hf : f o = 0) (h0 : Rule o f 0) (p : ℕ) (hp : p+3 ≤ n+4)
    (a : ℕ → X _⦋n+2⦌) (ha : ∀ i, Based o (a i))
    (ht : ∀ i, p+3 ≤ i → a i = o) (h : Bounds a) :
    ∑ i ∈ Finset.range (p+3), (-1 : ℤ) ^ i • f (a i) = 0 := by
  induction p generalizing a with
  | zero =>
    have he : tri o 0 (a 0) (a 1) (a 2) = a := by
      funext i
      unfold tri
      split_ifs with hi hi hi
      · rw [hi]
      · rw [hi]
      · rw [hi]
      · exact (ht i (by omega)).symm
    have hb := h0 _ _ _ (ha 0) (ha 1) (ha 2) (by rw [he]; exact h)
    simp [Finset.sum_range_succ, hb]
  | succ p ih =>
    obtain ⟨z,hz,htri⟩ := firstTri ho (p+1) (by omega) (ha (p+2)) (ha (p+3))
    have hr := allRules ho hs hf h0 (p+1) (by omega) z _ _ hz (ha (p+2)) (ha (p+3)) htri
    rw [sumStep f o p a z hr]
    refine ih (by omega) _ ?_ ?_ (reduce hs (by omega) ha h htri)
    · intro i
      unfold shorten
      split_ifs
      · exact hz
      · exact ho
      · exact ha i
    · intro i hi
      unfold shorten
      split_ifs <;> first | rfl | omega | exact ht i (by omega)
set_option maxHeartbeats 800000 in
theorem hat {A : Type u} [AddCommGroup A] (n : ℕ) (o : X _⦋n+2⦌)
    (v : X _⦋0⦌) (hconst : o = SSet.yonedaEquiv (SSet.const (X := Δ[n+2]) v))
    (f : X _⦋n+2⦌ → A) (hf : f o = 0)
    (htri : ∀ w : X _⦋n+3⦌, (∀ i : Fin (n+4), ∀ j : Fin (n+3), X.δ j (X.δ i w) = X.δ 0 o) →
       (∀ i : Fin (n+4), 3 ≤ i.val → X.δ i w = o) →
       f (X.δ 1 w) = f (X.δ 2 w) + f (X.δ 0 w))
    (w : X _⦋n+3⦌) (hw : ∀ i : Fin (n+4), ∀ j : Fin (n+3), X.δ j (X.δ i w) = X.δ 0 o) :
    ∑ i : Fin (n+4), (-1 : ℤ) ^ i.val • f (X.δ i w) = 0 := by
  have ho : Based o o := by
    intro j
    rw [hconst, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
      ← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const, SSet.comp_const]
  have hs : ∀ j : Fin (n+2), X.σ j (X.δ 0 o) = o := by
    intro j
    rw [hconst, ← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const,
      ← SSet.stdSimplex.yonedaEquiv_σ_comp, SSet.comp_const]
  have h0 : Rule o f 0 := by
    rintro a b c ha hb hc ⟨y,hy⟩
    have hyb : ∀ i : Fin (n+4), Based o (X.δ i y) := by
      intro i
      rw [hy]
      exact basedTri ho ha hb hc 0 i.val
    have hyt : ∀ i : Fin (n+4), 3 ≤ i.val → X.δ i y = o := by
      intro i hi
      rw [hy, tri, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have h1 := htri y hyb hyt
    rw [hy, hy, hy] at h1
    simpa [tri, Nat.mod_eq_of_lt (show 2 < n+4 by omega)] using h1
  let a : ℕ → X _⦋n+2⦌ := fun i => if h : i < n+4 then X.δ ⟨i,h⟩ w else o
  have ha : ∀ i, Based o (a i) := by
    intro i
    dsimp only [a]
    split
    · exact hw _
    · exact ho
  have he : ∀ i : Fin (n+4), X.δ i w = a i.val := by
    intro i
    dsimp only [a]
    rw [dif_pos i.isLt]
  have ht : ∀ i, n+4 ≤ i → a i = o := by
    intro i hi
    dsimp only [a]
    rw [dif_neg (by omega)]
  simp only [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i • f (a i))]
  exact sumZero ho hs hf h0 (n+1) le_rfl a ha ht ⟨w,he⟩
end Hat
namespace Hat
variable {X : SSet.{u}} [X.KanComplex]
variable {V : Type*} [LinearOrder V]
def Compatible (X : SSet.{u}) (K : Finset V → Prop)
    (L : ∀ {n : ℕ}, (Fin (n+1) → V) → X _⦋n⦌) : Prop :=
  ∀ ⦃n : ℕ⦄ (p : Fin (n+2) → V), StrictMono p → K (Finset.univ.image p) →
    ∀ i : Fin (n+2), X.δ i (L p) = L (p ∘ i.succAbove)
theorem delImage {n : ℕ} {p : Fin (n+1) → V} (hp : StrictMono p) (i : Fin (n+1)) :
    Finset.univ.image (p ∘ i.succAbove) = (Finset.univ.image p).erase (p i) := by
  ext a
  rw [Finset.mem_erase]
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨hp.injective.ne (Fin.succAbove_ne i j), Finset.mem_image_of_mem p (Finset.mem_univ (i.succAbove j))⟩
  · rintro ⟨hne,h⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (show j ≠ i from fun e => hne (congrArg p e))
    exact Finset.mem_image_of_mem (p ∘ i.succAbove) (Finset.mem_univ k)
theorem delComm {n : ℕ} (e : Fin (n+3) → V) {i j : Fin (n+2)} (h : i ≤ j) :
    (e ∘ i.castSucc.succAbove) ∘ j.succAbove = (e ∘ j.succ.succAbove) ∘ i.succAbove := by
  funext k
  exact congrArg (fun f : ⦋n⦌ ⟶ ⦋n+2⦌ => e (f k)) (SimplexCategory.δ_comp_δ h).symm
theorem orderedFill (K : Finset V → Prop)
    (L : ∀ {n : ℕ}, (Fin (n+1) → V) → X _⦋n⦌)
    (hL : Compatible X K L) {n : ℕ} (e : Fin (n+2) → V) (he : StrictMono e)
    (r : Fin (n+2)) (hK : ∀ i : Fin (n+2), i ≠ r → K (Finset.univ.image (e ∘ i.succAbove))) :
    ∃ x : X _⦋n+1⦌, ∀ i : Fin (n+2), i ≠ r → X.δ i x = L (e ∘ i.succAbove) := by
  have hc : SSet.horn.IsCompatible (i := r)
      (fun j _ => SSet.yonedaEquiv.symm (L (e ∘ j.succAbove))) := by
    cases n with
    | zero => exact True.intro
    | succ n =>
      rw [SSet.horn.isCompatible_iff]
      intro j k hj hk hjk
      obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
      obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjk)
      have hle : j ≤ k := Fin.le_def.mpr (Nat.le_of_lt_succ hjk)
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
        Fin.pred_succ, Fin.castPred_castSucc,
        hL _ (he.comp (Fin.strictMono_succAbove _)) (hK _ hj),
        hL _ (he.comp (Fin.strictMono_succAbove _)) (hK _ hk), delComm e hle]
  obtain ⟨φ,hφ⟩ := hc.exists_lift_of_kanComplex
  refine ⟨SSet.yonedaEquiv φ, fun i hi => ?_⟩
  have h := congrArg SSet.yonedaEquiv (hφ i hi)
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at h
  exact h
theorem missingCompatible (L : ∀ {n : ℕ}, (Fin (n+1) → V) → X _⦋n⦌)
    {n : ℕ} (e : Fin (n+3) → V) (r : Fin (n+3))
    (htop : ∀ i : Fin (n+3), X.δ i (L e) = L (e ∘ i.succAbove))
    (hold : ∀ i : Fin (n+3), i ≠ r → ∀ j : Fin (n+2),
      X.δ j (L (e ∘ i.succAbove)) = L ((e ∘ i.succAbove) ∘ j.succAbove)) :
    ∀ j : Fin (n+2), X.δ j (L (e ∘ r.succAbove)) = L ((e ∘ r.succAbove) ∘ j.succAbove) := by
  intro j
  rw [← htop]
  by_cases h : r.val ≤ j.val
  · let k : Fin (n+2) := ⟨r.val, by omega⟩
    have hkj : k ≤ j := h
    have he : r = k.castSucc := Fin.ext rfl
    have hjr : j.succ ≠ r := by
      intro h'
      have hh := congrArg Fin.val h'
      rw [Fin.val_succ] at hh
      omega
    rw [he, ← X.δ_comp_δ_apply hkj, htop, hold j.succ hjr, delComm e hkj]
  · let k : Fin (n+2) := ⟨r.val-1, by omega⟩
    have hjk : j ≤ k := Fin.le_def.mpr (by dsimp [k]; omega)
    have he : r = k.succ := Fin.ext (by dsimp [k]; omega)
    have hjr : j.castSucc ≠ r := by
      intro h'
      have hh := congrArg Fin.val h'
      rw [Fin.val_castSucc] at hh
      omega
    rw [he, X.δ_comp_δ_apply hjk, htop, hold j.castSucc hjr, delComm e hjk]
theorem onlyNew {K : Finset V → Prop} (hK : ∀ s t, s ⊆ t → K t → K s)
    {S : Finset V} {v : V} (hold : ∀ w ∈ S, w ≠ v → K (S.erase w))
    {s : Finset V} (hs : s ⊆ S) (h : ¬ K s) : s = S ∨ s = S.erase v := by
  have he : S.erase v ⊆ s := by
    intro w hw
    obtain ⟨hne,hw⟩ := Finset.mem_erase.mp hw
    by_contra hw'
    exact h (hK s (S.erase w) (fun a ha => Finset.mem_erase.mpr
      ⟨fun h : a = w => hw' (h ▸ ha), hs ha⟩) (hold w hw hne))
  by_cases hv : v ∈ s
  · left
    exact Finset.Subset.antisymm hs fun a ha => by
      by_cases h : a = v
      · exact h.symm ▸ hv
      · exact he (Finset.mem_erase.mpr ⟨h,ha⟩)
  · right
    exact Finset.Subset.antisymm (fun a ha => Finset.mem_erase.mpr
      ⟨fun h => hv (h ▸ ha), hs ha⟩) he
theorem enumEq {n : ℕ} {p q : Fin n → V} (hp : StrictMono p) (hq : StrictMono q)
    (h : Finset.univ.image p = Finset.univ.image q) : p = q := by
  apply (hp.range_inj hq).mp
  simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
    congrArg (fun s : Finset V => (s : Set V)) h
set_option maxHeartbeats 1200000 in
theorem extend (K : Finset V → Prop)
    (hK : ∀ s t, s ⊆ t → K t → K s)
    (L : ∀ {n : ℕ}, (Fin (n+1) → V) → X _⦋n⦌)
    (hL : Compatible X K L)
    (S : Finset V) (hS : 2 ≤ S.card) (v : V) (hv : v ∈ S)
    (hmiss : ¬K (S.erase v))
    (hold : ∀ w ∈ S, w ≠ v → K (S.erase w)) :
    ∃ L' : ∀ {n : ℕ}, (Fin (n+1) → V) → X _⦋n⦌,
      Compatible X (fun s => K s ∨ s ⊆ S) L' ∧
      ∀ ⦃n : ℕ⦄ (p : Fin (n+1) → V), StrictMono p → K (Finset.univ.image p) → L' p = L p := by
  classical
  obtain ⟨n,hn⟩ : ∃ n : ℕ, S.card = n+2 := ⟨S.card-2, by omega⟩
  let e : Fin (n+2) → V := S.orderEmbOfFin hn
  have he : StrictMono e := (S.orderEmbOfFin hn).strictMono
  have him : Finset.univ.image e = S := S.image_orderEmbOfFin_univ hn
  obtain ⟨r,_,hr⟩ := Finset.mem_image.mp (show v ∈ Finset.univ.image e by rwa [him])
  have hi : ∀ i : Fin (n+2), i ≠ r → K (Finset.univ.image (e ∘ i.succAbove)) := by
    intro i hir
    rw [delImage he, him]
    exact hold _ (S.orderEmbOfFin_mem hn i) (fun h => hir (he.injective (h.trans hr.symm)))
  obtain ⟨x,hx⟩ := orderedFill K L hL e he r hi
  let M : ∀ {m : ℕ}, (Fin (m+1) → V) → X _⦋m⦌ := fun {m} p =>
    if K (Finset.univ.image p) then L p
    else if h : m = n+1 then h.symm ▸ x
    else if h : m = n then h.symm ▸ X.δ r x
    else L p
  have hM : ∀ ⦃m : ℕ⦄ (p : Fin (m+1) → V), K (Finset.univ.image p) → M p = L p := by
    intro m p h
    exact if_pos h
  have htop : ∀ i : Fin (n+2), X.δ i (M e) = M (e ∘ i.succAbove) := by
    have hnK : ¬K S := fun h => hmiss (hK _ _ (Finset.erase_subset _ _) h)
    have heM : M e = x := by simp [M, him, hnK]
    intro i
    rw [heM]
    by_cases hir : i = r
    · subst i
      simp [M, delImage he, him, hr, hmiss]
    · rw [hx i hir, hM _ (hi i hir)]
  have hprev : Compatible X K M := by
    intro m p hp h i
    have hd : K (Finset.univ.image (p ∘ i.succAbove)) := by
      rw [delImage hp]
      exact hK _ _ (Finset.erase_subset _ _) h
    exact (congrArg (X.δ i) (hM p h)).trans ((hL p hp h i).trans (hM _ hd).symm)
  refine ⟨M, ?_, fun _ p _ h => hM p h⟩
  intro m p hp h
  by_cases ha : K (Finset.univ.image p)
  · exact hprev p hp ha
  have hc : (Finset.univ.image p).card = m+2 := by
    rw [Finset.card_image_of_injective _ hp.injective, Finset.card_univ, Fintype.card_fin]
  rcases onlyNew hK hold (h.resolve_left ha) ha with hs | hs
  · rw [hs,hn] at hc
    have hm : m = n := by omega
    subst m
    have heq : p = e := enumEq hp he (hs.trans him.symm)
    rw [heq]
    exact htop
  · rw [hs, Finset.card_erase_of_mem hv, hn] at hc
    have hm : n = m+1 := by omega
    subst n
    have heq : p = e ∘ r.succAbove := by
      apply enumEq hp (he.comp (Fin.strictMono_succAbove r))
      rw [delImage he, him, hr, hs]
    rw [heq]
    exact missingCompatible M e r htop
      (fun i h => hprev _ (he.comp (Fin.strictMono_succAbove i)) (hi i h))
end Hat
namespace Grid
open Bridge
variable {n N : ℕ}
abbrev V (n N : ℕ) := {x : Fin (n+3) → Fin (N+1) //
  Monotone x ∧ (x 0).val = 0 ∧ (x (Fin.last (n+2))).val = N}
def Near (x y : V n N) : Prop :=
  ∀ k, (x.val k).val ≤ (y.val k).val + 1 ∧ (y.val k).val ≤ (x.val k).val + 1
theorem degree (x : V n N) :
    Nat.card {y // Near x y} ≤ Nat.card (Fin (n+3) → Fin 3) := by
  let code : {y // Near x y} → Fin (n+3) → Fin 3 :=
    fun y k => ⟨(y.val.val k).val + 1 - (x.val k).val, by have := y.property k; omega⟩
  refine Nat.card_le_card_of_injective code ?_
  intro y z h
  apply Subtype.ext
  apply Subtype.ext
  funext k
  apply Fin.ext
  have he := congrArg Fin.val (congrFun h k)
  dsimp [code] at he
  have hy := y.property k
  have hz := z.property k
  omega
noncomputable def point (hN : 0 < (N : ℝ)) (x : V n N) : D (n+1) := by
  let f : Fin (n+3) → ℝ := fun i => (x.val i).val
  refine ⟨fun i => (f i.succ - f i.castSucc) / N, fun i => ?_, ?_⟩
  · refine div_nonneg (sub_nonneg.mpr ?_) hN.le
    have h : (x.val i.castSucc).val ≤ (x.val i.succ).val :=
      x.property.1 (Fin.castSucc_le_succ i)
    exact Nat.cast_le.mpr h
  · rw [← Finset.sum_div, Finset.sum_sub_distrib]
    have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
    have h0 : f 0 = 0 := by simp [f, x.property.2.1]
    have hl : f (Fin.last (n+2)) = (N : ℝ) := by simp [f, x.property.2.2]
    rw [h0, zero_add, hl] at h
    rw [h, add_sub_cancel_left, div_self hN.ne']
theorem point_pos (hN : 0 < (N : ℝ)) (x : V n N) (j : Fin (n+2)) :
    0 < (point hN x).val j ↔ (x.val j.castSucc).val < (x.val j.succ).val := by
  change 0 < (((x.val j.succ).val : ℝ) - (x.val j.castSucc).val) / N ↔ _
  rw [div_pos_iff_of_pos_right hN, sub_pos, Nat.cast_lt]
theorem close (hN : 0 < (N : ℝ)) {ε : ℝ} (hε : 0 < ε) (hb : 2 < ε * N)
    {x y : V n N} (h : Near x y) : dist (point hN x) (point hN y) < ε := by
  rw [Subtype.dist_eq, dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq]
  have hc : ∀ k, ((x.val k).val : ℝ) ≤ (y.val k).val + 1 ∧
      ((y.val k).val : ℝ) ≤ (x.val k).val + 1 := by
    intro k
    exact_mod_cast h k
  change |(((x.val i.succ).val : ℝ) - (x.val i.castSucc).val) / N -
    (((y.val i.succ).val : ℝ) - (y.val i.castSucc).val) / N| < ε
  rw [← sub_div, abs_div, abs_of_pos hN, div_lt_iff₀ hN, abs_lt]
  obtain ⟨h₁,h₂⟩ := hc i.succ
  obtain ⟨h₃,h₄⟩ := hc i.castSucc
  constructor <;> linarith
def corner (N : ℕ) (j : Fin (n+2)) : V n N := by
  refine ⟨fun k => ⟨if k.val ≤ j.val then 0 else N, by split <;> omega⟩, ?_, ?_, ?_⟩
  · intro i k h
    apply Fin.le_def.mpr
    dsimp only
    split_ifs <;> omega
  · change (if (0 : Fin (n+3)).val ≤ j.val then 0 else N) = 0
    simp
  · change (if (Fin.last (n+2)).val ≤ j.val then 0 else N) = N
    rw [Fin.val_last, if_neg (by omega)]
def depth (j : Fin (n+2)) (x : V n N) : ℕ :=
  max (x.val j.castSucc).val (N - (x.val j.succ).val)
theorem bounds (j : Fin (n+2)) (x : V n N) (k : Fin (n+3)) :
    (k.val ≤ j.val → (x.val k).val ≤ depth j x) ∧
    (j.val < k.val → N ≤ (x.val k).val + depth j x) := by
  unfold depth
  constructor
  · intro h
    have := x.property.1 (show k ≤ j.castSucc from h)
    omega
  · intro h
    have := x.property.1 (show j.succ ≤ k from h)
    omega
theorem zeroDepth (j : Fin (n+2)) (x : V n N) (h : depth j x = 0) : x = corner N j := by
  apply Subtype.ext
  funext k
  apply Fin.ext
  change (x.val k).val = if k.val ≤ j.val then 0 else N
  split
  · next hk => have := (bounds j x k).1 hk; omega
  · next hk => have := (bounds j x k).2 (by omega); omega
def cut (j : Fin (n+2)) (t : ℕ) (x : V n N) (k : Fin (n+3)) : ℕ :=
  if k.val ≤ j.val then min (x.val k).val t else max (x.val k).val (N-t)
def clamp (j : Fin (n+2)) (t : ℕ) (x : V n N) : V n N := by
  refine ⟨fun k => ⟨cut j t x k, by unfold cut; split <;> omega⟩, ?_, ?_, ?_⟩
  · intro i k h
    have hm := x.property.1 h
    apply Fin.le_def.mpr
    change cut j t x i ≤ cut j t x k
    unfold cut
    split_ifs <;> omega
  · change cut j t x 0 = 0
    simp [cut, x.property.2.1]
  · change cut j t x (Fin.last (n+2)) = N
    have := x.property.2.2
    unfold cut
    rw [Fin.val_last]
    split <;> omega
theorem clampLower (j : Fin (n+2)) (x : V n N) (h : 0 < depth j x) :
    depth j (clamp j (depth j x - 1) x) < depth j x := by
  let t := depth j x - 1
  change max (cut j t x j.castSucc) (N - cut j t x j.succ) < depth j x
  unfold cut
  rw [Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega
theorem clampSupport (hN : 0 < (N : ℝ)) (j : Fin (n+2)) (t : ℕ) (x : V n N)
    (k : Fin (n+2)) (h : 0 < (point hN (clamp j t x)).val k) :
    0 < (point hN x).val k ∨ k = j := by
  rw [point_pos] at h ⊢
  change cut j t x k.castSucc < cut j t x k.succ at h
  unfold cut at h
  rw [Fin.val_castSucc, Fin.val_succ] at h
  split_ifs at h <;> omega
theorem clampNear (j : Fin (n+2)) (x y : V n N) (hy : depth j y ≤ depth j x)
    (h : Near x y) : Near (clamp j (depth j x - 1) x) y := by
  intro k
  have hn := h k
  let t := depth j x - 1
  change cut j t x k ≤ (y.val k).val + 1 ∧ (y.val k).val ≤ cut j t x k + 1
  unfold cut
  by_cases hk : k.val ≤ j.val
  · have hx := (bounds j x k).1 hk
    have hy' := (bounds j y k).1 hk
    simp only [if_pos hk]
    omega
  · have hx := (bounds j x k).2 (by omega)
    have hy' := (bounds j y k).2 (by omega)
    simp only [if_neg hk]
    omega
theorem grid (n : ℕ) : ∃ B : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (V : Type) (inst : Fintype V) (a : V → D (n+1)) (R : V → V → Prop)
      (d : Fin (n+2) → V → ℕ) (b : Fin (n+2) → V),
      (∀ i, R i i) ∧ (∀ i j, R i j → R j i) ∧
      (∀ i j, R i j → dist (a i) (a j) < ε) ∧
      (∀ i, Nat.card {j // R i j} ≤ B) ∧
      (∀ j, (∀ k, 0 < (a (b j)).val k → k = j) ∧ d j (b j) = 0) ∧
      (∀ j i, d j i = 0 → i = b j) ∧
      (∀ j i, 0 < d j i → ∃ w, d j w < d j i ∧
        (∀ k, 0 < (a w).val k → 0 < (a i).val k ∨ k = j) ∧
        ∀ y, d j y ≤ d j i → R i y → R w y) := by
  classical
  refine ⟨Nat.card (Fin (n+3) → Fin 3), fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / ε)
  have hpos : 0 < (N : ℝ) := lt_trans (by positivity) hN
  have hb : (2 : ℝ) < ε * N := (div_lt_iff₀' hε).mp hN
  refine ⟨V n N, inferInstance, point hpos, Near, depth, corner N,
    fun i k => ⟨Nat.le_succ _, Nat.le_succ _⟩, fun i j h k => (h k).symm,
    fun i j => close hpos hε hb, degree, ?_, zeroDepth, ?_⟩
  · intro j
    constructor
    · intro k hk
      rw [point_pos] at hk
      change (if k.castSucc.val ≤ j.val then 0 else N) <
        (if k.succ.val ≤ j.val then 0 else N) at hk
      rw [Fin.val_castSucc, Fin.val_succ] at hk
      split_ifs at hk <;> omega
    · change max (if j.castSucc.val ≤ j.val then 0 else N)
        (N - if j.succ.val ≤ j.val then 0 else N) = 0
      simp
  · intro j i h
    exact ⟨_, clampLower j i h, clampSupport hpos j _ i, fun y => clampNear j i y⟩
end Grid
namespace Cone
variable {J V : Type} [Fintype V] [LinearOrder V] [Fintype J] [DecidableEq J] [Nonempty J]
def fine (C : V → Option J) (ap : V) (v : V) : Prop := C v = none ∧ v ≠ ap
def K (C : V → Option J) (ap : V) (R : V → V → Prop) (S : V → J → Prop) (s : Finset V) : Prop :=
  (∀ i ∈ s, ∀ j ∈ s, fine C ap i → fine C ap j → R i j) ∧
  ((∀ i ∈ s, C i = none) ∨ ∃ j, ∀ i ∈ s, i ≠ ap → ¬ S i j)
set_option maxHeartbeats 1000000 in
theorem paired {X : SSet.{u}} [X.KanComplex] (A : Finset V → Prop) (ap : V)
    (down : ∀ s t, s ⊆ t → A t → A s)
    {α : Type} [LinearOrder α] (rank : Finset V → α) (pivot : Finset V → V)
    (mono : ∀ s t, s ⊆ t → rank s < rank t ∨ rank s = rank t ∧ pivot s = pivot t)
    (ne : ∀ s, pivot s ≠ ap)
    (add : ∀ s, A s → A (insert (pivot s) s))
    (ins : ∀ s, rank (insert (pivot s) s) = rank s)
    (del : ∀ s, rank (s.erase (pivot s)) = rank s)
    (L : ∀ {n : ℕ}, (Fin (n+1) → V) → X _⦋n⦌)
    (hL : Hat.Compatible X (fun s => A s ∧ ap ∉ s) L) :
    ∃ L' : ∀ {n : ℕ}, (Fin (n+1) → V) → X _⦋n⦌,
      Hat.Compatible X A L' ∧
      ∀ ⦃n : ℕ⦄ (p : Fin (n+1) → V), StrictMono p → A (Finset.univ.image p) →
        ap ∉ Finset.univ.image p → L' p = L p := by
  classical
  let Good : Set (Finset V → Prop) := {H |
    (∀ s t, s ⊆ t → H t → H s) ∧
    (∀ s, A s → ap ∉ s → H s) ∧
    (∀ s, ap ∈ s → H s → H (insert (pivot s) s)) ∧
    ∃ M : ∀ {n : ℕ}, (Fin (n+1) → V) → X _⦋n⦌,
      Hat.Compatible X H M ∧
      ∀ ⦃n : ℕ⦄ (p : Fin (n+1) → V), StrictMono p → A (Finset.univ.image p) →
        ap ∉ Finset.univ.image p → M p = L p}
  have init : Good.Nonempty := by
    refine ⟨fun s => A s ∧ ap ∉ s, ?_, fun s h hs => ⟨h,hs⟩,
      fun _ has h => (h.2 has).elim, L, hL, fun _ _ _ _ _ => rfl⟩
    exact fun s t h ht => ⟨down s t h ht.1, fun hs => ht.2 (h hs)⟩
  obtain ⟨H, ⟨hered, base, closed, M, hM, extM⟩, maximal⟩ :=
    (Set.toFinite Good).exists_maximal init
  have cut : ∀ s, pivot (s.erase (pivot s)) = pivot s := fun s =>
    ((mono _ _ (Finset.erase_subset _ _)).resolve_left
      (not_lt.mpr (del s).ge)).2
  have allH : ∀ s, A s → H s := by
    intro s hs
    by_contra h
    let missing := Finset.univ.filter (fun t => A t ∧ ¬ H t ∧ pivot t ∈ t)
    have grow : ∀ t, A t → ¬ H t → insert (pivot t) t ∈ missing := by
      intro t ht hn
      have he : pivot t = pivot (insert (pivot t) t) :=
        ((mono _ _ (Finset.subset_insert _ _)).resolve_left (not_lt.mpr (ins t).le)).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, add t ht,
        fun a => hn (hered _ _ (Finset.subset_insert _ _) a), ?_⟩
      rw [← he]
      exact Finset.mem_insert_self _ _
    obtain ⟨t,ht,hmin⟩ := missing.exists_min_image (fun t => toLex (rank t, t.card))
      ⟨_, grow s hs h⟩
    obtain ⟨htA,htH,htp⟩ := (Finset.mem_filter.mp ht).2
    have hap : ap ∈ t := Classical.byContradiction fun ha => htH (base _ htA ha)
    have hsize : 2 ≤ t.card := Finset.one_lt_card.mpr ⟨_,htp,_,hap,ne t⟩
    have hmiss : ¬ H (t.erase (pivot t)) := by
      intro a
      have b := closed _ (Finset.mem_erase.mpr ⟨(ne t).symm,hap⟩) a
      rw [cut, Finset.insert_erase htp] at b
      exact htH b
    have hold : ∀ x ∈ t, x ≠ pivot t → H (t.erase x) := by
      intro x hx hxp
      by_contra hn
      have hh := hmin _ (grow _ (down _ _ (Finset.erase_subset _ _) htA) hn)
      apply (not_lt_of_ge hh)
      apply Prod.Lex.toLex_lt_toLex.mpr
      dsimp only
      rw [ins]
      rcases mono _ _ (Finset.erase_subset x t) with hlt | ⟨he,hp⟩
      · exact Or.inl hlt
      · right
        refine ⟨he, ?_⟩
        rw [hp, Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨hxp.symm,htp⟩)]
        exact Finset.card_lt_card (Finset.erase_ssubset hx)
    obtain ⟨N,hN,extN⟩ := Hat.extend H hered M hM t hsize _ htp hmiss hold
    have good : (fun r => H r ∨ r ⊆ t) ∈ Good := by
      refine ⟨?_, fun r a b => Or.inl (base r a b), ?_, N, hN, ?_⟩
      · intro r q hr hq
        exact hq.imp (hered _ _ hr) (fun e => hr.trans e)
      · intro r har hr
        by_cases h : H r
        · exact Or.inl (closed r har h)
        right
        rcases Hat.onlyNew hered hold (hr.resolve_left h) h with e | e
        · simpa only [e, Finset.insert_eq_of_mem htp] using Finset.Subset.refl t
        · simpa only [e, cut, Finset.insert_erase htp] using Finset.Subset.refl t
      · intro n p hp a b
        exact (extN _ hp (base _ a b)).trans (extM _ hp a b)
    exact htH (maximal good (fun _ a => Or.inl a) t (Or.inr (Finset.Subset.refl _)))
  exact ⟨M, fun _ p hp a => hM p hp (allH _ a), extM⟩
set_option maxHeartbeats 1600000 in
theorem cone {X : SSet.{u}} [X.KanComplex] (C : V → Option J) (ap : V) (hap : C ap = none)
    (R : V → V → Prop) (S : V → J → Prop) (hS : ∀ i j, C i = some j → ∀ k, S i k ↔ j = k)
    (hr : ∀ i, R i i) (hs : ∀ i j, R i j → R j i)
    (D : J → V → ℕ) (b : J → V)
    (hb : ∀ j, fine C ap (b j) ∧ (∀ k, S (b j) k → k = j) ∧ D j (b j) = 0)
    (hz : ∀ j i, fine C ap i → D j i = 0 → i = b j)
    (hd : ∀ j i, fine C ap i → 0 < D j i → ∃ w, fine C ap w ∧ D j w < D j i ∧
      (∀ k, S w k → S i k ∨ k = j) ∧ ∀ y, fine C ap y → D j y ≤ D j i → R i y → R w y)
    (L : ∀ {n : ℕ}, (Fin (n+1) → V) → X _⦋n⦌)
    (hL : Hat.Compatible X (fun s => K C ap R S s ∧ ap ∉ s) L) :
    ∃ L' : ∀ {n : ℕ}, (Fin (n+1) → V) → X _⦋n⦌,
      Hat.Compatible X (K C ap R S) L' ∧
      ∀ ⦃n : ℕ⦄ (p : Fin (n+1) → V), StrictMono p → K C ap R S (Finset.univ.image p) →
        ap ∉ Finset.univ.image p → L' p = L p := by
  classical
  have down : ∀ s t, s ⊆ t → K C ap R S t → K C ap R S s := by
    intro s t h ht
    refine ⟨fun i hi j hj => ht.1 i (h hi) j (h hj), ?_⟩
    rcases ht.2 with e | ⟨j,e⟩
    · exact Or.inl (fun i hi => e i (h hi))
    · exact Or.inr ⟨j,fun i hi => e i (h hi)⟩
  let tau (s : Finset V) := s.filter (fun i => C i ≠ none)
  have pick : ∀ t : Finset V, ∃ j : J, (∀ i ∈ t, C i = none) ∨ ∃ i ∈ t, C i = some j := by
    intro t
    by_cases h : ∀ i ∈ t, C i = none
    · exact ⟨Classical.arbitrary J, Or.inl h⟩
    push Not at h
    obtain ⟨i,hi,hc⟩ := h
    cases he : C i with
    | none => exact (hc he).elim
    | some j => exact ⟨j,Or.inr ⟨i,hi,he⟩⟩
  choose r hchoose using pick
  let center (s : Finset V) := r (tau s)
  have hc : ∀ s : Finset V, (∀ i ∈ s, C i = none) ∨ ∃ i ∈ s, C i = some (center s) := by
    intro s
    rcases hchoose (tau s) with e | ⟨i,hi,he⟩
    · left
      intro i hi
      by_contra hn
      exact hn (e i (Finset.mem_filter.mpr ⟨hi,hn⟩))
    · exact Or.inr ⟨i,(Finset.mem_filter.mp hi).1,he⟩
  let pool (s : Finset V) := insert (b (center s)) (s.filter (fine C ap))
  let score (j : J) (i : V) := toLex (D j i, i)
  have peaks : ∀ s : Finset V, ∃ i ∈ pool s, ∀ y ∈ pool s,
      score (center s) y ≤ score (center s) i :=
    fun s => (pool s).exists_max_image (score (center s)) (Finset.insert_nonempty _ _)
  choose peak hpk hmax using peaks
  have mem : ∀ s i, i ∈ pool s ↔ i = b (center s) ∨ i ∈ s ∧ fine C ap i := by
    intro s i
    simp only [pool, Finset.mem_insert, Finset.mem_filter]
  have hf : ∀ s, fine C ap (peak s) := by
    intro s
    rcases (mem _ _).mp (hpk s) with h | h
    · rw [h]
      exact (hb _).1
    · exact h.2
  have steps : ∀ j i, ∃ w, fine C ap i →
      fine C ap w ∧ (i = b j ∧ w = i ∨ D j w < D j i) ∧
      (∀ k, S w k → S i k ∨ k = j) ∧ ∀ y, fine C ap y → D j y ≤ D j i → R i y → R w y := by
    intro j i
    by_cases hi : fine C ap i
    · rcases Nat.eq_zero_or_pos (D j i) with h | h
      · exact ⟨i, fun _ => ⟨hi, Or.inl ⟨hz j i hi h,rfl⟩,
          fun _ h => Or.inl h, fun _ _ _ h => h⟩⟩
      · obtain ⟨w,hw,hwD,hwS,hwR⟩ := hd j i hi h
        exact ⟨w,fun _ => ⟨hw,Or.inr hwD,hwS,hwR⟩⟩
    · exact ⟨i,fun h => (hi h).elim⟩
  choose step hstep using steps
  let pivot (s : Finset V) := step (center s) (peak s)
  let rank (s : Finset V) := toLex ((tau s).card, score (center s) (peak s))
  have hp : ∀ s, fine C ap (pivot s) := fun s => (hstep (center s) _ (hf s)).1
  have info : ∀ s, peak s = b (center s) ∧ pivot s = peak s ∨
      D (center s) (pivot s) < D (center s) (peak s) :=
    fun s => (hstep (center s) _ (hf s)).2.1
  have mono : ∀ s t, s ⊆ t → rank s < rank t ∨ rank s = rank t ∧ pivot s = pivot t := by
    intro s t h
    have hτ : tau s ⊆ tau t := fun _ hi =>
      Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
    rcases lt_or_eq_of_le (Finset.card_le_card hτ) with hl | he
    · exact Or.inl (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hl))
    have e : center s = center t := congrArg r (Finset.eq_of_subset_of_card_le hτ he.ge)
    have hit : peak s ∈ pool t := by
      rw [mem, ← e]
      exact ((mem _ _).mp (hpk s)).imp_right (fun hi => ⟨h hi.1,hi.2⟩)
    have hle := hmax t _ hit
    rw [← e] at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · left
      unfold rank
      rw [← e]
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨he,hlt⟩)
    · have eq : peak s = peak t := congrArg (fun q : ℕ ×ₗ V => (ofLex q).2) heq
      right
      unfold rank pivot
      rw [he, e, eq]
      exact ⟨rfl,rfl⟩
  have stable : ∀ s t : Finset V, s.erase (pivot s) ⊆ t → t ⊆ insert (pivot s) s → rank t = rank s := by
    intro s t h₁ h₂
    have hτ : tau t = tau s := by
      ext i
      simp only [tau, Finset.mem_filter]
      have hn : C i ≠ none → i ≠ pivot s :=
        fun h e => h ((congrArg C e).trans (hp s).1)
      exact ⟨fun h => ⟨(Finset.mem_insert.mp (h₂ h.1)).resolve_left (hn h.2),h.2⟩,
        fun h => ⟨h₁ (Finset.mem_erase.mpr ⟨hn h.2,h.1⟩),h.2⟩⟩
    have e : center t = center s := congrArg r hτ
    have hit : peak s ∈ pool t := by
      rw [mem, e]
      rcases (mem _ _).mp (hpk s) with h | ⟨hi,hf'⟩
      · exact Or.inl h
      rcases info s with ⟨he,_⟩ | hlt
      · exact Or.inl he
      · exact Or.inr ⟨h₁ (Finset.mem_erase.mpr
          ⟨fun he => (ne_of_lt hlt) (congrArg (D (center s)) he.symm),hi⟩),hf'⟩
    have hle : score (center s) (peak t) ≤ score (center s) (peak s) := by
      have ht := (mem _ _).mp (hpk t)
      rw [e] at ht
      rcases ht with h | ⟨hi,hf'⟩
      · exact hmax _ _ ((mem _ _).mpr (Or.inl h))
      rcases Finset.mem_insert.mp (h₂ hi) with he | h
      · rw [he]
        rcases info s with ⟨_,he'⟩ | hlt
        · exact le_of_eq (congrArg (score (center s)) he')
        · exact (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt) :
            score (center s) (pivot s) < score (center s) (peak s)).le
      · exact hmax _ _ ((mem _ _).mpr (Or.inr ⟨h,hf'⟩))
    have hge := hmax t _ hit
    rw [e] at hge
    unfold rank
    rw [hτ, e, le_antisymm hle hge]
  have add : ∀ s, K C ap R S s → K C ap R S (insert (pivot s) s) := by
    intro s h
    have hy : ∀ y ∈ s, fine C ap y → R (pivot s) y := by
      intro y hys hyf
      have hyD : D (center s) y ≤ D (center s) (peak s) :=
        Prod.Lex.monotone_fst _ _ (hmax s y ((mem _ _).mpr (Or.inr ⟨hys,hyf⟩)))
      apply (hstep (center s) _ (hf s)).2.2.2 y hyf hyD
      rcases (mem _ _).mp (hpk s) with he | ⟨hi,_⟩
      · rw [he, (hb _).2.2] at hyD
        rw [he, hz _ _ hyf (Nat.eq_zero_of_le_zero hyD)]
        exact hr _
      · exact h.1 _ hi _ hys (hf s) hyf
    constructor
    · intro i hi j hj fi fj
      rcases Finset.mem_insert.mp hi with rfl | hi <;>
        rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hr _
      · exact hy _ hj fj
      · exact hs _ _ (hy _ hi fi)
      · exact h.1 _ hi _ hj fi fj
    · rcases hc s with e | ⟨i,hi,he⟩
      · left
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact (hp s).1
        · exact e _ hv
      have hiap : i ≠ ap := fun e =>
        Option.some_ne_none _ (he.symm.trans ((congrArg C e).trans hap))
      obtain ⟨k,hk⟩ := h.2.resolve_left (fun a =>
        Option.some_ne_none _ (he.symm.trans (a _ hi)))
      have hn : k ≠ center s := fun eq => hk i hi hiap ((hS i _ he k).mpr eq.symm)
      right
      refine ⟨k, ?_⟩
      intro v hv hne hvk
      rcases Finset.mem_insert.mp hv with rfl | hv
      · have hpkS := ((hstep (center s) _ (hf s)).2.2.1 k hvk).resolve_right hn
        rcases (mem _ _).mp (hpk s) with eq | ⟨hi,hfi⟩
        · rw [eq] at hpkS
          exact hn ((hb _).2.1 k hpkS)
        · exact hk _ hi hfi.2 hpkS
      · exact hk v hv hne hvk
  exact paired _ ap down rank pivot mono (fun s => (hp s).2) add
    (fun s => stable _ _ ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _))
      (Finset.Subset.refl _))
    (fun s => stable _ _ (Finset.Subset.refl _)
      ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _))) L hL
end Cone
namespace Helper3e
open MonoidalCategory
theorem hepA {X P : SSet.{u}} (p : X ⟶ P) (hp : Horns p) (N : ℕ) (A : (Δ[N] : SSet.{u}).Subcomplex) (i : Fin 2)
    (H : (Δ[N] : SSet.{u}) ⊗ Δ[1] ⟶ X) (z : Δ[N] ⟶ X) (hz : z ≫ p = en N i ≫ H ≫ p)
    (hb : A.ι ≫ z =
      A.ι ≫ en N i ≫ H) :
    ∃ H' : (Δ[N] : SSet.{u}) ⊗ Δ[1] ⟶ X, H' ≫ p = H ≫ p ∧
      A.ι ▷ Δ[1] ≫ H' =
        A.ι ▷ Δ[1] ≫ H ∧ en N i ≫ H' = z := by
  let T : (Δ[1] : SSet.{u}).Subcomplex := Λ[1, i]
  have hl : HasLiftingProperty (A.unionProd T).ι p :=
    horn_anodyne_lift p hp _ (SSet.anodyneExtensions_unionProd_ι A T (.horn_ι i))
  have hc : ∀ Z : SSet.{u}, Z ◁ T.ι = CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.fst Z (T : SSet.{u}))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) := fun Z => by
    rw [show T.ι = _ from horn_one i]
    rfl
  have hZ : (Δ[N] : SSet.{u}) ◁ T.ι =
      CartesianMonoidalCategory.fst Δ[N] (T : SSet.{u}) ≫ en N i := by
    rw [hc]
    rfl
  have h1 : A.ι ▷ (T : SSet.{u}) ≫ CartesianMonoidalCategory.fst Δ[N] (T : SSet.{u}) ≫ z =
      (A : SSet.{u}) ◁ T.ι ≫ A.ι ▷ Δ[1] ≫ H := by
    have h2 : (A : SSet.{u}) ◁ T.ι ≫ A.ι ▷ Δ[1] =
        CartesianMonoidalCategory.fst (A : SSet.{u}) (T : SSet.{u}) ≫ A.ι ≫ en N i := by
      rw [hc]
      rfl
    rw [← Category.assoc ((A : SSet.{u}) ◁ T.ι), h2]
    exact congrArg
      (fun g => CartesianMonoidalCategory.fst (A : SSet.{u}) (T : SSet.{u}) ≫ g) hb
  have hpo := SSet.Subcomplex.unionProd.isPushout A T
  have sq : CommSq (hpo.desc _ _ h1) (A.unionProd T).ι p (H ≫ p) := ⟨by
    apply hpo.hom_ext
    · rw [hpo.inl_desc_assoc, SSet.Subcomplex.unionProd.ι₁_ι_assoc, hZ, Category.assoc,
        Category.assoc, hz]
    · rw [hpo.inr_desc_assoc, SSet.Subcomplex.unionProd.ι₂_ι_assoc, Category.assoc]⟩
  refine ⟨sq.lift, sq.fac_right, ?_, ?_⟩
  · have h3 := congrArg (fun g => SSet.Subcomplex.unionProd.ι₂ A T ≫ g) sq.fac_left
    simp only [hpo.inr_desc] at h3
    exact h3
  · have h3 := congrArg (fun g => SSet.Subcomplex.unionProd.ι₁ A T ≫ g) sq.fac_left
    simp only [hpo.inl_desc] at h3
    have h4 : (Δ[N] : SSet.{u}) ◁ T.ι ≫ sq.lift =
        CartesianMonoidalCategory.fst Δ[N] (T : SSet.{u}) ≫ z := h3
    rw [hZ, Category.assoc] at h4
    have hm : SSet.stdSimplex.obj₀Equiv.symm i ∈ T.obj (op ⦋0⦌) := by
      change _ ∈ (Λ[1, i] : (Δ[1] : SSet.{u}).Subcomplex).obj _
      rw [SSet.mem_horn_iff]
      intro h
      have h5 : ∀ i : Fin 2, i ≠ i + 1 := by decide
      rcases Set.eq_univ_iff_forall.1 h (i + 1) with ⟨a, ha⟩ | ha
      · exact h5 i ha
      · exact h5 i (Eq.symm ha)
    let v : (Δ[N] : SSet.{u}) ⟶ Δ[N] ⊗ (T : SSet.{u}) :=
      CartesianMonoidalCategory.lift (𝟙 _) (SSet.const ⟨SSet.stdSimplex.obj₀Equiv.symm i, hm⟩)
    exact congrArg (fun g => v ≫ g) h4
end Helper3e
namespace Bridge
open Helper3f Helper1g Helper3e MonoidalCategory
open scoped unitInterval
variable {T : Type u} [TopologicalSpace T] {N : ℕ}
lemma PairPath.symm {x y a b : C(D N,T)} (p : PairPath x y a b) : PairPath a b x y := by
  obtain ⟨H,K,h⟩ := p
  exact ⟨H.symm,K.symm,fun _ z hz => h _ z hz⟩
lemma PairPath.trans {x y a b c d : C(D N,T)} (p : PairPath x y a b)
    (q : PairPath a b c d) : PairPath x y c d := by
  obtain ⟨H,K,h⟩ := p
  obtain ⟨H',K',h'⟩ := q
  refine ⟨H.trans H',K.trans K',fun t z hz => ?_⟩
  rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split
  · exact h _ z hz
  · exact h' _ z hz
lemma PairPath.left {x y a b : C(D N,T)} (p : PairPath x y a b) :
    ∀ z, bd z → x z = y z := by
  obtain ⟨H,K,h⟩ := p
  exact fun z hz => (H.apply_zero z).symm.trans ((h 0 z hz).trans (K.apply_zero z))
lemma PairPath.right {x y a b : C(D N,T)} (p : PairPath x y a b) :
    ∀ z, bd z → a z = b z := p.symm.left
variable {X : SSet.{u}}
noncomputable abbrev Fce {n : ℕ} (i : Fin (n+2)) := stdSimplex.map (S := ℝ) i.succAbove
lemma face_ch (x : X _⦋N+1⦌) (i : Fin (N+2)) (z : D N) :
    ch X (X.δ i x) z = ch X x (Fce i z) := by
  exact DFunLike.congr_fun (ch_map X (SimplexCategory.δ i) x) z
lemma face_of_zero (z : D (N+1)) (i : Fin (N+2)) (h : z.val i = 0) :
    ∃ y : D N, z = Fce i y := by
  let y : D N := ⟨fun j => z.val (i.succAbove j), fun j => z.2.1 _, by
    have he := z.2.2
    rw [Fin.sum_univ_succAbove _ i, h, zero_add] at he
    exact he⟩
  refine ⟨y,Subtype.ext ?_⟩
  rw [Fce, CubeParam.face_val]
  exact Fin.eq_insertNth_iff.mpr ⟨h,rfl⟩
lemma zero_face (z : D N) (i : Fin (N+2)) : (Fce i z).val i = 0 := by
  rw [Fce, CubeParam.face_val, Fin.insertNth_apply_same]
noncomputable def mix (a b : D N) (t : I) : D N :=
  ⟨(1 - (t:ℝ)) • a.val + (t:ℝ) • b.val, convex_stdSimplex ℝ _ a.2 b.2
    (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)⟩
noncomputable def slide (x : X _⦋N+1⦌) (i : Fin (N+1)) :
    ContinuousMap.Homotopy (ch X (X.δ i.castSucc x)) (ch X (X.δ i.succ x)) where
  toFun w := ch X x (mix (Fce i.castSucc w.2) (Fce i.succ w.2) w.1)
  continuous_toFun := by
    apply (ch X x).continuous.comp
    unfold mix Fce
    apply Continuous.subtype_mk
    fun_prop
  map_zero_left z := by
    rw [face_ch]
    apply congrArg (ch X x)
    apply Subtype.ext
    simp [mix]
  map_one_left z := by
    rw [face_ch]
    apply congrArg (ch X x)
    apply Subtype.ext
    simp [mix]
lemma slide_path (x y : X _⦋N+1⦌) (i : Fin (N+1))
    (he : ∀ j, j ≠ i.castSucc → j ≠ i.succ → X.δ j x = X.δ j y)
    (h : ∀ z : D N, z.val i = 0 → ch X (X.δ i.castSucc x) z = ch X (X.δ i.castSucc y) z) :
    PairPath (ch X (X.δ i.castSucc x)) (ch X (X.δ i.castSucc y))
      (ch X (X.δ i.succ x)) (ch X (X.δ i.succ y)) := by
  refine ⟨slide x i,slide y i,fun t z hz => ?_⟩
  change ch X x (mix _ _ _) = ch X y (mix _ _ _)
  obtain ⟨j,hj⟩ := hz
  by_cases hij : j = i
  · subst j
    have hf : Fce i.castSucc z = Fce i.succ z := by
      apply Subtype.ext
      rw [Fce,Fce,CubeParam.face_val,CubeParam.face_val]
      funext k
      obtain rfl | ⟨l,rfl⟩ := Fin.eq_self_or_eq_succAbove i.castSucc k
      · rw [Fin.insertNth_apply_same, ← Fin.succAbove_succ_self, Fin.insertNth_apply_succAbove, hj]
      · rw [Fin.insertNth_apply_succAbove]
        by_cases hl : l = i
        · subst l
          rw [Fin.succAbove_castSucc_self, Fin.insertNth_apply_same, hj]
        · have hh : i.castSucc.succAbove l = i.succ.succAbove l := by
            rcases lt_or_gt_of_ne hl with h1|h1
            · rw [Fin.succAbove_castSucc_of_lt _ _ h1,Fin.succAbove_succ_of_le _ _ h1.le]
            · rw [Fin.succAbove_castSucc_of_le _ _ h1.le,Fin.succAbove_succ_of_lt _ _ h1]
          rw [hh, Fin.insertNth_apply_succAbove]
    have hm : mix (Fce i.castSucc z) (Fce i.succ z) t = Fce i.castSucc z := by
      rw [← hf]
      apply Subtype.ext
      change (1 - (t:ℝ)) • _ + (t:ℝ) • _ = _
      rw [← add_smul, sub_add_cancel, one_smul]
    rw [hm, ← face_ch, ← face_ch]
    exact h z hj
  · have hh : i.castSucc.succAbove j = i.succ.succAbove j := by
      rcases lt_or_gt_of_ne hij with h1|h1
      · rw [Fin.succAbove_castSucc_of_lt _ _ h1,Fin.succAbove_succ_of_le _ _ h1.le]
      · rw [Fin.succAbove_castSucc_of_le _ _ h1.le,Fin.succAbove_succ_of_lt _ _ h1]
    let k := i.castSucc.succAbove j
    have hk1 : k ≠ i.castSucc := Fin.succAbove_ne _ _
    have hk2 : k ≠ i.succ := by rw [show k = i.succ.succAbove j from hh]; exact Fin.succAbove_ne _ _
    have hz' : (mix (Fce i.castSucc z) (Fce i.succ z) t).val k = 0 := by
      change (1 - (t:ℝ)) * (Fce _ _).val k + (t:ℝ) * (Fce _ _).val k = 0
      rw [Fce,Fce,CubeParam.face_val,CubeParam.face_val, show k = i.castSucc.succAbove j from rfl,
        Fin.insertNth_apply_succAbove,hh, Fin.insertNth_apply_succAbove,hj,mul_zero,mul_zero,add_zero]
    obtain ⟨a,ha⟩ := face_of_zero _ k hz'
    rw [ha, ← face_ch, ← face_ch, he k hk1 hk2]
end Bridge
namespace Bridge
open Helper3f Helper1g Helper3e MonoidalCategory
variable {X : SSet.{u}} {n N : ℕ}
lemma prism_path (H K : (Δ[n+1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hs : (∂Δ[n+1] : (Δ[n+1] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ H =
      (∂Δ[n+1] : (Δ[n+1] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ K) :
    PairPath (ch X (SSet.yonedaEquiv (en (n+1) 1 ≫ H)))
      (ch X (SSet.yonedaEquiv (en (n+1) 1 ≫ K)))
      (ch X (SSet.yonedaEquiv (en (n+1) 0 ≫ H)))
      (ch X (SSet.yonedaEquiv (en (n+1) 0 ≫ K))) := by
  have hstep : ∀ i : Fin (n+2), PairPath
      (ch X (X.δ i.castSucc (sh H i))) (ch X (X.δ i.castSucc (sh K i)))
      (ch X (X.δ i.succ (sh H i))) (ch X (X.δ i.succ (sh K i))) := by
    intro i
    refine slide_path _ _ i (sh_side K H hs i) fun z hz => ?_
    obtain ⟨t,rfl⟩ := face_of_zero z i hz
    rw [← face_ch,← face_ch]
    let W := (Δ[n+1] : SSet.{u}) ⊗ Δ[1]
    let w : W _⦋n+2⦌ := (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ i),
      SSet.stdSimplex.objMk₁ i.succ.castSucc)
    let a := W.δ i (W.δ i.castSucc w)
    have h1 : a.1 ∈ (∂Δ[n+1] : (Δ[n+1] : SSet.{u}).Subcomplex).obj _ := by
      rw [SSet.boundary_obj_eq_univ n (n+1)]
      exact Set.mem_univ _
    let v : ((∂Δ[n+1] : SSet.{u}) ⊗ Δ[1]) _⦋n⦌ := (⟨_,h1⟩,a.2)
    have h2 : H.app _ a = K.app _ a :=
      ConcreteCategory.congr_hom (congr_app hs (op ⦋n⦌)) v
    have h3 : ∀ L : W ⟶ X, L.app _ a = X.δ i (X.δ i.castSucc (sh L i)) :=
      fun L => (SSet.δ_naturality_apply L _ _).trans
        (congrArg (X.δ i) (SSet.δ_naturality_apply L _ _))
    rw [← h3, ← h3,h2]
  have hall : ∀ i : Fin (n+2), PairPath
      (ch X (X.δ 0 (sh H 0))) (ch X (X.δ 0 (sh K 0)))
      (ch X (X.δ i.succ (sh H i))) (ch X (X.δ i.succ (sh K i))) := by
    intro i
    induction i using Fin.induction with
    | zero => exact hstep 0
    | succ j ih =>
      have h := hstep j.succ
      rw [← Fin.succ_castSucc, sh_mid,sh_mid] at h
      exact ih.trans h
  have h := hall (Fin.last (n+1))
  rw [Fin.succ_last,sh_last,sh_last,sh_zero,sh_zero] at h
  exact h
abbrev side (n : ℕ) := (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
variable {J : Type} (φ : J → ((Δ[n+1] : SSet.{u}) ⟶ Δ[N]))
def E (x y : (Δ[N] : SSet.{u}) ⟶ X) : Prop :=
  ∀ j, side (n+1) ≫ φ j ≫ x = side (n+1) ≫ φ j ≫ y
def MP (x y : (Δ[N] : SSet.{u}) ⟶ X) : Prop :=
  ∃ F : (Δ[N] ⟶ X) → (Δ[N] ⟶ X), F x = y ∧
    (∀ a, E φ a x → E φ (F a) y) ∧ ∀ a b, E φ a x → E φ b x →
    ∀ j, PairPath (ch X (SSet.yonedaEquiv (φ j ≫ a))) (ch X (SSet.yonedaEquiv (φ j ≫ b)))
      (ch X (SSet.yonedaEquiv (φ j ≫ F a))) (ch X (SSet.yonedaEquiv (φ j ≫ F b)))
theorem MP.trans {x y z : (Δ[N] : SSet.{u}) ⟶ X} (h : MP φ x y) (h' : MP φ y z) :
    MP φ x z := by
  obtain ⟨f,hf,ef,pf⟩ := h
  obtain ⟨g,hg,eg,pg⟩ := h'
  exact ⟨fun a => g (f a),(congrArg g hf).trans hg,fun a ha => eg _ (ef a ha),
    fun a b ha hb j => (pf a b ha hb j).trans (pg _ _ (ef a ha) (ef b hb) j)⟩
variable [X.KanComplex]
theorem mpMove (H : (Δ[N] : SSet.{u}) ⊗ Δ[1] ⟶ X) (i k : Fin 2) :
    MP φ (en N i ≫ H) (en N k ≫ H) := by
  classical
  let A : (Δ[N] : SSet.{u}).Subcomplex := ⨆ j, SSet.Subcomplex.range (side (n+1) ≫ φ j)
  let p := SSet.stdSimplex.isTerminalObj₀.from X
  have hA : ∀ a, E φ a (en N i ≫ H) → A.ι ≫ a = A.ι ≫ en N i ≫ H := by
    intro a ha
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨q,hq⟩ => ?_
    dsimp only [A] at hq
    rw [Subfunctor.iSup_obj,Set.mem_iUnion] at hq
    obtain ⟨j,r,hq⟩ := hq
    subst q
    exact ConcreteCategory.congr_hom (congr_app (ha j) m) r
  have choice : ∀ a : Δ[N] ⟶ X, ∃ L : (Δ[N] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      (a = en N i ≫ H → L = H) ∧ (E φ a (en N i ≫ H) →
      en N i ≫ L = a ∧ A.ι ▷ Δ[1] ≫ L = A.ι ▷ Δ[1] ≫ H) := by
    intro a
    by_cases h : a = en N i ≫ H
    · exact ⟨H,fun _ => rfl,fun _ => ⟨h.symm,rfl⟩⟩
    by_cases he : E φ a (en N i ≫ H)
    · obtain ⟨L,-,h1,h2⟩ := hepA p (Tower.horns_point p) N A i H a
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (hA a he)
      exact ⟨L,fun h' => (h h').elim,fun _ => ⟨h2,h1⟩⟩
    · exact ⟨H,fun _ => rfl,fun h' => (he h').elim⟩
  choose L hL using choice
  have sideL : ∀ a, E φ a (en N i ≫ H) → ∀ j, side (n+1) ▷ Δ[1] ≫ (φ j) ▷ Δ[1] ≫ L a =
      side (n+1) ▷ Δ[1] ≫ (φ j) ▷ Δ[1] ≫ H := by
    intro a ha j
    let u := SSet.Subcomplex.lift (side (n+1) ≫ φ j) (B := A)
      (le_iSup (fun j => SSet.Subcomplex.range (side (n+1) ≫ φ j)) j)
    exact congrArg (fun g => u ▷ Δ[1] ≫ g) ((hL a).2 ha).2
  refine ⟨fun a => en N k ≫ L a,congrArg (fun q => en N k ≫ q) ((hL _).1 rfl),?_,?_⟩
  · intro a ha j
    let v := CartesianMonoidalCategory.lift (𝟙 (∂Δ[n+1] : SSet.{u}))
      (SSet.const (X := (∂Δ[n+1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm k))
    exact congrArg (fun g => v ≫ g) (sideL a ha j)
  · intro a b ha hb j
    have step := prism_path ((φ j) ▷ Δ[1] ≫ L a) ((φ j) ▷ Δ[1] ≫ L b)
      ((sideL a ha j).trans (sideL b hb j).symm)
    have ee : ∀ l : Fin 2, ∀ c, en (n+1) l ≫ (φ j) ▷ Δ[1] ≫ L c = φ j ≫ en N l ≫ L c :=
      fun _ _ => rfl
    rw [ee,ee,ee,ee] at step
    have e : ∀ c, E φ c (en N i ≫ H) →
        ch X (SSet.yonedaEquiv (φ j ≫ c)) = ch X (SSet.yonedaEquiv (φ j ≫ en N i ≫ L c)) :=
      fun c hc => by rw [((hL c).2 hc).1]
    rw [e a ha,e b hb]
    by_cases h : i = k
    · subst k
      fin_cases i
      · exact step.symm.trans step
      · exact step.trans step.symm
    · fin_cases i <;> fin_cases k
      · contradiction
      · exact step.symm
      · exact step
      · contradiction
theorem mpAll [X.IsConnected] (x y : (Δ[N] : SSet.{u}) ⟶ X) : MP φ x y := by
  have h1 : ∀ z : (Δ[N] : SSet.{u}) ⟶ X, ∃ v : X _⦋0⦌,
      MP φ (Helper3e.pt N v) z ∧ MP φ z (Helper3e.pt N v) := by
    intro z
    have h := And.intro (mpMove φ (contr N ≫ z) 0 1) (mpMove φ (contr N ≫ z) 1 0)
    rw [← Category.assoc, ← Category.assoc, en_one_contr, en_zero_contr, Category.id_comp,
      const_comp] at h
    exact ⟨_, h⟩
  have h2 : ∀ v w : X _⦋0⦌, MP φ (Helper3e.pt N v) (Helper3e.pt N w) := by
    intro v w
    obtain ⟨e⟩ := edge v w
    have h := mpMove φ (CartesianMonoidalCategory.snd (Δ[N] : SSet.{u}) Δ[1] ≫
      SSet.yonedaEquiv.symm e.edge) 0 1
    have h3 : ∀ i : Fin 2, en N i ≫
        CartesianMonoidalCategory.snd (Δ[N] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm e.edge =
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : (Δ[N] : SSet.{u}) ⟶ Δ[1]) ≫
            SSet.yonedaEquiv.symm e.edge := fun _ => rfl
    have h4 : en N 0 ≫ CartesianMonoidalCategory.snd (Δ[N] : SSet.{u}) Δ[1] ≫
        SSet.yonedaEquiv.symm e.edge = Helper3e.pt N v := by
      rw [h3 0, const_comp, ← SSet.stdSimplex.δ_one_eq_const,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, e.src_eq]
    have h5 : en N 1 ≫ CartesianMonoidalCategory.snd (Δ[N] : SSet.{u}) Δ[1] ≫
        SSet.yonedaEquiv.symm e.edge = Helper3e.pt N w := by
      rw [h3 1, const_comp, ← SSet.stdSimplex.δ_zero_eq_const,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, e.tgt_eq]
    rw [h4, h5] at h
    exact h
  obtain ⟨v, _, h3⟩ := h1 x
  obtain ⟨w, h4, _⟩ := h1 y
  exact (h3.trans φ (h2 v w)).trans φ h4
end Bridge
namespace Bridge
open Helper3f
variable {X : SSet.{u}} {n : ℕ}
noncomputable def o (v : X _⦋0⦌) (k : ℕ) : X _⦋k⦌ :=
  SSet.yonedaEquiv (SSet.const (X := Δ[k]) v)
theorem do' (v : X _⦋0⦌) (i : Fin (n+2)) :
    X.δ i (o v (n+1)) = o v n := by
  rw [o,← SSet.stdSimplex.yonedaEquiv_δ_comp,SSet.comp_const]
  rfl
theorem ch_o (v : X _⦋0⦌) (k : ℕ) :
    ch X (o v k) = ContinuousMap.const _ (pt X v) := by
  let f := SimplexCategory.const ⦋k⦌ ⦋0⦌ 0
  have ho : o v k = X.map f.op v := rfl
  rw [ho, Helper1g.ch_map]
  refine ContinuousMap.ext fun z => congrArg (ch X v) (Subsingleton.elim _ _)
abbrev SF {k : ℕ} (x y : X _⦋k+1⦌) := ∀ i : Fin (k+2), X.δ i x = X.δ i y
theorem sf_iff {k : ℕ} (x y : (Δ[k+1] : SSet.{u}) ⟶ X) :
    SF (SSet.yonedaEquiv x) (SSet.yonedaEquiv y) ↔ side (k+1) ≫ x = side (k+1) ≫ y := by
  have h : ∀ (a : Δ[k+1] ⟶ X) (i : Fin (k+2)), SSet.yonedaEquiv
      (SSet.boundary.ι i ≫ side (k+1) ≫ a) = X.δ i (SSet.yonedaEquiv a) := by
    intro a i
    rw [side,SSet.boundary.ι_ι_assoc,SSet.stdSimplex.yonedaEquiv_δ_comp]
  exact ⟨fun g => SSet.boundary.hom_ext fun i => SSet.yonedaEquiv.injective (by
    rw [h,h,g i]),fun g i => by rw [← h,← h,g]⟩
theorem sf_symm {k : ℕ} {x y : X _⦋k+1⦌} (h : SF x y) : SF y x := fun i => (h i).symm
theorem sf_ch {k : ℕ} {x y : X _⦋k+1⦌} (h : SF x y) : ∀ z, bd z → ch X x z = ch X y z := by
  rintro z ⟨i,hi⟩
  obtain ⟨t,rfl⟩ := face_of_zero _ _ hi
  rw [← face_ch,← face_ch,h]
abbrev Pt (v : X _⦋0⦌) {k : ℕ} (x : X _⦋k+1⦌) := SF x (o v (k+1))
theorem pt_ch {k : ℕ} {v : X _⦋0⦌} {x : X _⦋k+1⦌} (h : Pt v x) :
    ∀ z, bd z → ch X x z = pt X v := by
  have hh := sf_ch h
  rw [ch_o] at hh
  exact hh
abbrev PP {k : ℕ} (x y a b : X _⦋k⦌) :=
  PairPath (ch X x) (ch X y) (ch X a) (ch X b)
variable [X.KanComplex] [X.IsConnected] (v : X _⦋0⦌)
theorem triple (x y z : X _⦋n+1⦌) (h : SF x y) (g : SF y z) :
    ∃ a b : X _⦋n+1⦌, Pt v a ∧ Pt v b ∧ PP x y a b ∧ PP x z a (o v (n+1)) ∧
      PP y z b (o v (n+1)) := by
  let φ : Unit → ((Δ[n+1] : SSet.{u}) ⟶ Δ[n+1]) := fun _ => 𝟙 _
  let U : X _⦋n+1⦌ → ((Δ[n+1] : SSet.{u}) ⟶ X) := SSet.yonedaEquiv.symm
  let O := SSet.const (X := (Δ[n+1] : SSet.{u})) v
  obtain ⟨F,hF,hE,hP⟩ := mpAll φ (U z) O
  have e : ∀ u, SF u z → E φ (U u) (U z) := by
    intro u hu j
    rw [show φ j = 𝟙 _ from rfl,Category.id_comp,Category.id_comp,← sf_iff]
    simpa only [U,Equiv.apply_symm_apply] using hu
  have ex := e x fun i => (h i).trans (g i)
  have ey := e y g
  have ez := e z fun _ => rfl
  have pt' : ∀ u, E φ (U u) (U z) → Pt v (SSet.yonedaEquiv (F (U u))) := by
    intro u hu
    apply (sf_iff _ O).2
    simpa only [φ,Category.id_comp] using hE _ hu ()
  refine ⟨_,_,pt' x ex,pt' y ey,?_,?_,?_⟩
  · simpa only [φ,Category.id_comp,U,Equiv.apply_symm_apply] using hP _ _ ex ey ()
  · have h' := hP _ _ ex ez ()
    rw [hF] at h'
    simp only [φ,Category.id_comp,U,Equiv.apply_symm_apply] at h'
    exact h'
  · have h' := hP _ _ ey ez ()
    rw [hF] at h'
    simp only [φ,Category.id_comp,U,Equiv.apply_symm_apply] at h'
    exact h'
theorem normalize (x y : X _⦋n+1⦌) (h : SF x y) :
    ∃ a : X _⦋n+1⦌, Pt v a ∧ PP x y a (o v (n+1)) := by
  obtain ⟨a,_,ha,_,_,hp,_⟩ := triple v x y y h fun _ => rfl
  exact ⟨a,ha,hp⟩
theorem normalizeFaces (w w' : X _⦋n+2⦌) (h : ∀ i, SF (X.δ i w) (X.δ i w')) :
    ∃ a : X _⦋n+2⦌, ∀ i, Pt v (X.δ i a) ∧ PP (X.δ i w) (X.δ i w') (X.δ i a) (o v (n+1)) := by
  let φ : Fin (n+3) → ((Δ[n+1] : SSet.{u}) ⟶ Δ[n+2]) := SSet.stdSimplex.δ
  let U : X _⦋n+2⦌ → ((Δ[n+2] : SSet.{u}) ⟶ X) := SSet.yonedaEquiv.symm
  let O := SSet.const (X := (Δ[n+2] : SSet.{u})) v
  obtain ⟨F,hF,hE,hP⟩ := mpAll φ (U w') O
  have e : E φ (U w) (U w') := by
    intro i
    rw [sf_iff _ _ |>.symm]
    simpa only [φ,U,SSet.stdSimplex.yonedaEquiv_δ_comp,Equiv.apply_symm_apply] using h i
  refine ⟨SSet.yonedaEquiv (F (U w)),fun i => ⟨?_,?_⟩⟩
  · have hi := (sf_iff _ _).2 (hE _ e i)
    simp only [φ,SSet.stdSimplex.yonedaEquiv_δ_comp,O,SSet.comp_const] at hi
    exact hi
  · have hi := hP _ _ e (fun _ => rfl) i
    rw [hF] at hi
    simp only [φ,O,SSet.comp_const,SSet.stdSimplex.yonedaEquiv_δ_comp,U,
      Equiv.apply_symm_apply] at hi
    exact hi
end Bridge
namespace Bridge
open Helper3f
variable {X : SSet.{u}} [X.KanComplex] [X.IsConnected] (v : X _⦋0⦌) {n : ℕ}
lemma based_eq {a : X _⦋n+2⦌} : Hat.Based (o v (n+2)) a ↔ Pt v a := by
  simp only [Hat.Based,Pt,SF,do']
theorem diff_tri (a b : X _⦋n+2⦌) (ha : Pt v a) (hb : Pt v b) :
    ∃ c : X _⦋n+2⦌, Pt v c ∧ PP a b c (o v (n+2)) ∧
      ∃ w : X _⦋n+3⦌, X.δ 0 w = b ∧ X.δ 1 w = a ∧ X.δ 2 w = c ∧
        ∀ i, 3 ≤ i.val → X.δ i w = o v (n+2) := by
  let O := o v (n+2)
  have ho : Hat.Based O O := (based_eq v).2 fun _ => rfl
  have hs : ∀ j : Fin (n+2), X.σ j (X.δ 0 O) = O := by
    intro j
    dsimp [O,o]
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp,SSet.comp_const,
      ← SSet.stdSimplex.yonedaEquiv_σ_comp,SSet.comp_const]
  obtain ⟨c,hc,w,hw⟩ := Hat.complete 2 (by omega) _
    (Hat.basedTri ho ((based_eq v).2 hb) ((based_eq v).2 ha) ho 0)
  obtain ⟨w',hw'⟩ := Hat.dup hs ((based_eq v).2 hb) 0 (by omega)
  have h0 : X.δ 0 w = b := by simpa [Hat.tri] using hw 0
  have h1 : X.δ 1 w = a := by simpa [Hat.tri] using hw 1
  have h2 : X.δ 2 w = c := by simpa [Hat.tri] using hw 2
  have h3 : ∀ i : Fin (n+4), 3 ≤ i.val → X.δ i w = O := by
    intro i hi
    rw [hw]
    simp only [Hat.tri]
    split_ifs <;> first | rfl | omega
  have h0' : X.δ 0 w' = b := by simpa [Hat.pair] using hw' 0
  have h1' : X.δ 1 w' = b := by simpa [Hat.pair] using hw' 1
  have h2' : X.δ 2 w' = O := by simpa [Hat.pair,Nat.mod_eq_of_lt (show 2 < n+4 by omega)] using hw' 2
  have hi : (1 : Fin (n+3)).castSucc = (1 : Fin (n+4)) := Fin.ext (by simp)
  have hj : (1 : Fin (n+3)).succ = (2 : Fin (n+4)) := Fin.ext (by simp)
  have p := slide_path w w' (1 : Fin (n+3)) (by
    rw [hi,hj]
    intro j hj1 hj2
    by_cases h : j = 0
    · rw [h,h0,h0']
    have h4 : 3 ≤ j.val := by
      have e0 : j.val ≠ 0 := fun e => h (Fin.ext (by simpa [Nat.mod_eq_of_lt (show 2 < n+4 by omega)] using e))
      have e1 : j.val ≠ 1 := fun e => hj1 (Fin.ext (by simpa [Nat.mod_eq_of_lt (show 2 < n+4 by omega)] using e))
      have e2 : j.val ≠ 2 := fun e => hj2 (Fin.ext (by simpa [Nat.mod_eq_of_lt (show 2 < n+4 by omega)] using e))
      omega
    rw [h3 j h4,hw',Hat.pair,if_neg (by omega)]) (by
      rw [hi,h1,h1']
      intro z hz
      exact (pt_ch ha z ⟨_,hz⟩).trans (pt_ch hb z ⟨_,hz⟩).symm)
  rw [hi,hj,h1,h1',h2,h2'] at p
  exact ⟨c,(based_eq v).1 hc,p,w,h0,h1,h2,h3⟩
abbrev HG (n : ℕ) := HomotopyGroup (Fin (n+2)) (SSet.toTop.obj X) (pt X v)
noncomputable def loopAt (P : Param (n+2)) (a : X _⦋n+2⦌) (ha : Pt v a) :
    GenLoop (Fin (n+2)) (SSet.toTop.obj X) (pt X v) :=
  ⟨(ch X a).comp P.p,fun z hz => pt_ch ha _ ((P.boundary z).2 hz)⟩
noncomputable def valAt (P : Param (n+2)) (a : X _⦋n+2⦌) : Additive (HG v n) := by
  classical
  exact if h : Pt v a then Additive.ofMul (basedClass (loopAt v P a h)) else 0
theorem val_eq (P : Param (n+2)) (a : X _⦋n+2⦌) (h : Pt v a) :
    valAt v P a = Additive.ofMul (basedClass (loopAt v P a h)) := by
  classical
  exact dif_pos h
theorem val_o (P : Param (n+2)) : valAt v P (o v (n+2)) = 0 := by
  have h : Pt v (o v (n+2)) := fun _ => rfl
  rw [val_eq v P _ h]
  have e : loopAt v P (o v (n+2)) h = GenLoop.const := by
    apply Subtype.ext
    ext t
    change ch X (o v _) (P.p t) = _
    rw [ch_o]
    rfl
  rw [e]
  rfl
def Reflect (X : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (x y : X _⦋n+1⦌), SF x y →
   ContinuousMap.HomotopicRel (ch X x) (ch X y) {z | bd z} → Tower.Htp x y
def Rep (x y a : X _⦋n+2⦌) := Pt v a ∧ PP x y a (o v (n+2))
theorem rep_transport (P : Param (n+2)) {x y a b : X _⦋n+2⦌}
    (p : Rep v x y a) (q : Rep v x y b) :
    Transport (loopAt v P a p.1) (loopAt v P b q.1) := by
  have e := p.2.symm.trans q.2
  rw [ch_o] at e
  exact pair_transport P (pt X v) _ _ (pt_ch p.1) (pt_ch q.1) _ _ (fun _ => rfl)
    (fun _ => rfl) e
theorem rep_zero (P : Param (n+2)) (hI : Reflect X) {x y a : X _⦋n+2⦌}
    (h : SF x y) (p : Rep v x y a) (e : valAt v P a = 0) : Tower.Htp x y := by
  rw [val_eq v P a p.1] at e
  obtain ⟨H⟩ := null_of_loop P _ _ (pt_ch p.1) (loopAt v P a p.1) (fun _ => rfl) e
  have h2 : PairPath (ch X a) (ch X (o v (n+2))) (ch X (o v (n+2))) (ch X (o v (n+2))) := by
    rw [ch_o]
    exact ⟨H.toHomotopy,.refl _,fun t z hz => H.eq_snd t hz⟩
  exact hI _ _ _ h (pair_null (p.2.trans h2))
set_option maxHeartbeats 1600000 in
include v in
theorem graded (n : ℕ) (hI : Reflect X) (hnil : NilpotentSpace (SSet.toTop.obj X)) :
    Nonempty (Tower.Graded X (n+1)) := by
  classical
  obtain ⟨P,hP⟩ := param_tri.{u} n
  let A := Additive (HG v n)
  let f : X _⦋n+2⦌ → A := valAt v P
  have tri : ∀ w : X _⦋n+3⦌, (∀ i, Pt v (X.δ i w)) →
      (∀ i : Fin (n+4), 3 ≤ i.val → X.δ i w = o v (n+2)) →
      f (X.δ 1 w) = f (X.δ 2 w) + f (X.δ 0 w) := by
    intro w hp hw
    have hh : Tri (n+2) (pt X v) (ch X w) (ch X (X.δ 0 w)) (ch X (X.δ 1 w)) (ch X (X.δ 2 w)) :=
      ⟨fun z => (face_ch w 0 z).symm,fun z => (face_ch w 1 z).symm,
       fun z => (face_ch w 2 z).symm,fun i hi z => by rw [← face_ch,hw i hi,ch_o]; rfl⟩
    have ht := hP _ _ _ _ _ hh (loopAt v P _ (hp 0)) (loopAt v P _ (hp 1))
      (loopAt v P _ (hp 2)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    dsimp only [f]
    rw [val_eq v P _ (hp 1),val_eq v P _ (hp 2),val_eq v P _ (hp 0),ht]
    rfl
  have add : ∀ (x y z : X _⦋n+2⦌), SF x y → SF y z →
      ∃ a b c, Rep v x z a ∧ Rep v y z b ∧ Rep v x y c ∧ f a = f c + f b := by
    intro x y z h g
    obtain ⟨a,b,ha,hb,p,q,r⟩ := triple v x y z h g
    obtain ⟨c,hc,t,w,h0,h1,h2,h3⟩ := diff_tri v a b ha hb
    have he := tri w (fun i => by
      by_cases hi : i = 0
      · rw [hi,h0]; exact hb
      by_cases hj : i = 1
      · rw [hj,h1]; exact ha
      by_cases hk : i = 2
      · rw [hk,h2]; exact hc
      have e0 : i.val ≠ 0 := fun e => hi (Fin.ext (by simpa [Nat.mod_eq_of_lt (show 2 < n+4 by omega)] using e))
      have e1 : i.val ≠ 1 := fun e => hj (Fin.ext (by simpa [Nat.mod_eq_of_lt (show 2 < n+4 by omega)] using e))
      have e2 : i.val ≠ 2 := fun e => hk (Fin.ext (by simpa [Nat.mod_eq_of_lt (show 2 < n+4 by omega)] using e))
      rw [h3 i (by omega)]
      exact fun _ => rfl) h3
    rw [h0,h1,h2] at he
    exact ⟨a,b,c,⟨ha,q⟩,⟨hb,r⟩,⟨hc,p.trans t⟩,he⟩
  have hat : ∀ w : X _⦋n+3⦌, (∀ i, Pt v (X.δ i w)) →
      ∑ i : Fin (n+4), (-1 : ℤ) ^ i.val • f (X.δ i w) = 0 := fun w hw =>
    Hat.hat n _ v rfl f (val_o v P) (fun w' h => tri w' fun i => (based_eq v).1 (h i))
      w fun i => (based_eq v).2 (hw i)
  obtain ⟨F,h0,hanti,⟨K,hK⟩,hstep⟩ := (hnil (pt X v)).2 n
  let G : ℕ → AddSubgroup A := fun i => (F i).toAddSubgroup
  have ga : Antitone G := fun _ _ h _ hx => hanti h hx
  let Q := fun i => QuotientAddGroup.mk' (G (i+1))
  have eq : ∀ (i : ℕ) (x y a b : X _⦋n+2⦌), Rep v x y a → Rep v x y b → f a ∈ G i →
      f b ∈ G i ∧ Q i (f b) = Q i (f a) := by
    intro i x y a b ha hb h
    have d : f b - f a ∈ G (i+1) := by
      dsimp only [f] at h ⊢
      rw [val_eq v P _ ha.1] at h
      rw [val_eq v P _ ha.1,val_eq v P _ hb.1]
      rw [sub_eq_add_neg]
      exact hstep i (loopAt v P a ha.1) (loopAt v P b hb.1) h (rep_transport v P ha hb)
    have d' : Q i (f b - f a) = 0 := (QuotientAddGroup.eq_zero_iff _).2 d
    rw [map_sub,sub_eq_zero] at d'
    exact ⟨by simpa only [sub_add_cancel] using (G i).add_mem (ga (Nat.le_succ _) d) h,d'⟩
  have hchoose : ∀ x y : X _⦋n+2⦌, ∃ a, SF x y → Rep v x y a := by
    intro x y
    by_cases h : SF x y
    · obtain ⟨a,ha⟩ := normalize v x y h
      exact ⟨a,fun _ => ha⟩
    · exact ⟨x,fun h' => (h h').elim⟩
  choose d hd using hchoose
  refine ⟨{ K := K
            E := fun i x y => SF x y ∧ f (d x y) ∈ G i
            Q := fun i => A ⧸ G (i+1)
            inst := fun i => inferInstanceAs (AddCommGroup (A ⧸ G (i+1)))
            D := fun i x y => Q i (f (d x y))
            start := fun x y h => ⟨h,?_⟩
            stop := fun x y h => rep_zero v P hI h.1 (hd _ _ h.1) ?_
            up := fun i x y h g => ⟨h.1,(QuotientAddGroup.eq_zero_iff _).1 g⟩
            add := fun i x y z h g => ?_
            hat := fun i w w' h => ?_ }⟩
  · change (f (d x y)).toMul ∈ F 0
    rw [h0]
    exact Subgroup.mem_top _
  · have he : (f (d x y)).toMul ∈ F K := h.2
    rw [hK,Subgroup.mem_bot] at he
    exact he
  · obtain ⟨a,b,c,ha,hb,hc,e⟩ := add x y z h.1 g.1
    obtain ⟨mc,ec⟩ := eq i x y _ c (hd _ _ h.1) hc h.2
    obtain ⟨mb,eb⟩ := eq i y z _ b (hd _ _ g.1) hb g.2
    have ma : f a ∈ G i := by rw [e]; exact (G i).add_mem mc mb
    change Q i (f (d x z)) = Q i (f (d x y)) + Q i (f (d y z))
    rw [(eq i x z a _ ha (hd _ _ (fun j => (h.1 j).trans (g.1 j))) ma).2,e,
      map_add,ec,eb]
  · obtain ⟨a,ha⟩ := normalizeFaces v w w' fun j => (h j).1
    have e := congrArg (Q i) (hat a fun j => (ha j).1)
    rw [map_zero,map_sum] at e
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) e
    rw [map_zsmul,(eq i _ _ _ _ (hd _ _ (h j).1) (ha j) (h j).2).2]
end Bridge
namespace Mesh
open Bridge Helper3f Helper1g Sample
variable {X : SSet.{u}} {m n : ℕ}
lemma ticks (m : ℕ) : ∃ (z : D m) (p : Fin (m+1) → Tick), Monotone p ∧ ix z ∘ p = id := by
  let z : D m := stdSimplex.barycenter
  let c (i : Fin (m+1)) := ∑ j ∈ Finset.univ.filter (fun j => j < i), z.val j
  have hb (i : Fin (m+1)) : c i < cdf z i := by
    have h1 : Finset.univ.filter (fun j => j ≤ i) =
        insert i (Finset.univ.filter (fun j => j < i)) := by
      ext j
      simp [le_iff_eq_or_lt]
    unfold cdf
    rw [h1,Finset.sum_insert (by simp)]
    exact lt_add_of_pos_left _ (by simp [z]; positivity)
  have hle (i : Fin (m+1)) : cdf z i ≤ 1 := by
    rw [← z.2.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => z.2.1 j)
  let p : Fin (m+1) → Tick := fun i =>
    ⟨c i,Finset.sum_nonneg fun j _ => z.2.1 j,(hb i).trans_le (hle i)⟩
  refine ⟨z,p,fun i j hij => ?_,funext fun i => ?_⟩
  · change c i ≤ c j
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.monotone_filter_right _ fun _ _ h => lt_of_lt_of_le h hij)
      (fun j _ _ => z.2.1 j)
  · change ix z (p i) = i
    refine le_antisymm (ix_min z _ _ (hb i)) (le_of_not_gt ?_)
    intro h
    have e : cdf z (ix z (p i)) ≤ c i := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.monotone_filter_right _ fun _ _ h' => lt_of_le_of_lt h' h)
      (fun j _ _ => z.2.1 j)
    exact (not_lt_of_ge e) (ix_lt z (p i))
lemma ch_inj {x y : X _⦋m⦌} (h : ∀ z, ch X x z = ch X y z) : x = y := by
  obtain ⟨z,p,hp,e⟩ := ticks m
  have hx : ∀ a : X _⦋m⦌, samp X (ch X a z) p hp = a := by
    intro a
    rw [samp_ch]
    let f : ⦋m⦌ ⟶ ⦋m⦌ := SimplexCategory.mkHom ⟨ix z ∘ p,(ix_mono z).comp hp⟩
    have hf : f = 𝟙 _ := SimplexCategory.Hom.ext _ _ (DFunLike.ext _ _ fun i => congrFun e i)
    change X.map f.op a = a
    rw [hf,op_id,X.map_id]
    rfl
  exact (hx x).symm.trans ((congrArg (fun w => samp X w p hp) (h z)).trans (hx y))
def Hit (H : C(D (n+1), SSet.toTop.obj X)) (p : Fin (m+1) → Fin (n+2))
    (x : X _⦋m⦌) : Prop := ∀ z, ch X x z = H (stdSimplex.map p z)
def OnFaces (H : C(D (n+1), SSet.toTop.obj X)) (a : Fin (n+2) → X _⦋n⦌) :=
  ∀ (i : Fin (n+2)), Hit H i.succAbove (a i)
variable {H : C(D (n+1), SSet.toTop.obj X)} {a : Fin (n+2) → X _⦋n⦌}
lemma Hit.del {p : Fin (m+2) → Fin (n+2)} {x : X _⦋m+1⦌} (h : Hit H p x)
    (i : Fin (m+2)) : Hit H (p ∘ i.succAbove) (X.δ i x) := by
  intro z
  rw [face_ch,h,Fce,stdSimplex.map_comp_apply]
lemma Hit.uni {p : Fin (m+1) → Fin (n+2)} {x y : X _⦋m⦌}
    (h : Hit H p x) (g : Hit H p y) : x = y := ch_inj fun z => (h z).trans (g z).symm
lemma hit_surj (ha : OnFaces H a) (p : Fin (m+1) → Fin (n+2)) (hp : Monotone p)
    (i : Fin (n+2)) (hi : ∀ j, p j ≠ i) : ∃ x : X _⦋m⦌, Hit H p x := by
  let f : ⦋m⦌ ⟶ ⦋n+1⦌ := SimplexCategory.mkHom ⟨p,hp⟩
  obtain ⟨g,hg⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' f i hi
  have he : p = i.succAbove ∘ g.toOrderHom := funext fun j => SimplexCategory.congr_toOrderHom_apply hg j
  refine ⟨X.map g.op (a i),fun z => ?_⟩
  rw [ch_map,he]
  change ch X (a i) (stdSimplex.map g.toOrderHom z) = _
  rw [ha i _,stdSimplex.map_comp_apply]
lemma hit_samp (ha : OnFaces H a) (z : D (n+1)) (hz : bd z)
    (p : Fin (m+1) → Tick) (hp : Monotone p) :
    Hit H (ix z ∘ p) (samp X (H z) p hp) := by
  obtain ⟨i,hi⟩ := hz
  obtain ⟨y,rfl⟩ := face_of_zero z i hi
  rw [Fce,← ha i y,samp_ch]
  intro t
  rw [ch_map]
  change ch X (a i) (stdSimplex.map (ix y ∘ p) t) = _
  rw [ha i _,stdSimplex.map_comp_apply]
  apply congrArg H
  refine congrArg (fun f : Fin (m+1) → Fin (n+2) => stdSimplex.map f t) ?_
  exact funext fun j => (ix_map y (Fin.succAboveOrderEmb i).toOrderHom (p j)).symm
end Mesh
namespace Mesh
open Bridge Helper3f Helper1g Sample Cone
variable {X : SSet.{u}} {n m : ℕ} {V W : Type} [LinearOrder W]
def Raw (H : C(D (n+1), SSet.toTop.obj X)) (C : W → Option (Fin (n+2)))
    (S : W → Fin (n+2) → Prop) (P : W → Fin (n+2)) (z : W → D (n+1)) (t : W → Tick)
    (p : Fin (m+1) → W) (x : X _⦋m⦌) : Prop :=
  ((∀ i, C (p i) = none) → ∀ i, ∀ hp : Monotone (t ∘ p),
    x = samp X (H (z (p i))) (t ∘ p) hp) ∧
  ((∃ j, ∀ i, ¬ S (p i) j) → Hit H (P ∘ p) x)
set_option maxHeartbeats 1200000 in
theorem labeling (H : C(D (n+1), SSet.toTop.obj X)) (a : Fin (n+2) → X _⦋n⦌)
    (ha : OnFaces H a) (C : W → Option (Fin (n+2))) (ap : W) (R : W → W → Prop)
    (S : W → Fin (n+2) → Prop) (P : W → Fin (n+2)) (z : W → D (n+1)) (t : W → Tick)
    (hP : Monotone P) (hs : ∀ i, i ≠ ap → S i (P i))
    (hS : ∀ i, fine C ap i → ∀ j, S i j ↔ 0 < (z i).val j)
    (hT : ∀ i j, i ≤ j → P i = P j → t i ≤ t j)
    (hi : ∀ i j, fine C ap i → fine C ap j → R i j → P i = ix (z j) (t i))
    (he : ∀ i j, ∀ {k : ℕ} (p : Fin (k+1) → W) (hp : Monotone (t ∘ p)),
      (∀ l, R (p l) i ∧ R (p l) j) → R i j →
      samp X (H (z i)) (t ∘ p) hp = samp X (H (z j)) (t ∘ p) hp) :
    ∃ L : ∀ {m : ℕ}, (Fin (m+1) → W) → X _⦋m⦌,
      Hat.Compatible X (fun s => K C ap R S s ∧ ap ∉ s) L ∧
      ∀ ⦃m : ℕ⦄ (p : Fin (m+1) → W), StrictMono p →
        K C ap R S (Finset.univ.image p) → ap ∉ Finset.univ.image p →
        (∃ j, ∀ i, ¬ S (p i) j) → Hit H (P ∘ p) (L p) := by
  classical
  let A : Finset W → Prop := fun s => K C ap R S s ∧ ap ∉ s
  have prop : ∀ {m : ℕ} (p : Fin (m+1) → W), StrictMono p → A (Finset.univ.image p) →
      ((∀ i, C (p i) = none) ∨ ∃ j, ∀ i, ¬ S (p i) j) ∧
      ((∀ i, C (p i) = none) →
       (∀ i, fine C ap (p i)) ∧ (∀ i j, R (p i) (p j)) ∧
       (∀ i, P ∘ p = ix (z (p i)) ∘ (t ∘ p)) ∧ Monotone (t ∘ p)) := by
    intro m p hp h
    have mem (i) : p i ∈ Finset.univ.image p := Finset.mem_image_of_mem p (Finset.mem_univ i)
    have ne (i) : p i ≠ ap := fun e => h.2 (e ▸ mem i)
    refine ⟨?_,fun hf => ?_⟩
    · rcases h.1.2 with hh|⟨j,hj⟩
      · exact Or.inl fun i => hh _ (mem i)
      · exact Or.inr ⟨j,fun i => hj _ (mem i) (ne i)⟩
    have ff (i) : fine C ap (p i) := ⟨hf i,ne i⟩
    have rr (i j) := h.1.1 _ (mem i) _ (mem j) (ff i) (ff j)
    have pi (i j) := hi _ _ (ff i) (ff j) (rr i j)
    refine ⟨ff,rr,fun i => funext fun j => pi j i,fun i j hij => ?_⟩
    by_contra! h'
    have e : P (p j) ≤ P (p i) := by
      rw [pi j i,pi i i]
      exact ix_mono _ h'.le
    exact (not_lt_of_ge (hT _ _ (hp.monotone hij) (le_antisymm (hP (hp.monotone hij)) e))) h'
  have choice : ∀ (m : ℕ) (p : Fin (m+1) → W), ∃ x : X _⦋m⦌,
      StrictMono p → A (Finset.univ.image p) → Raw H C S P z t p x := by
    intro m p
    by_cases ok : StrictMono p ∧ A (Finset.univ.image p)
    · obtain ⟨alt,h⟩ := prop p ok.1 ok.2
      by_cases hf : ∀ i, C (p i) = none
      · obtain ⟨ff,rr,pi,tm⟩ := h hf
        refine ⟨samp X (H (z (p 0))) (t ∘ p) tm,fun _ _ =>
          ⟨fun _ i hm => he _ _ p tm (fun j => ⟨rr j 0,rr j i⟩) (rr 0 i),?_⟩⟩
        rintro ⟨j,hj⟩
        have hz : bd (z (p 0)) :=
          ⟨j,le_antisymm (not_lt.mp (fun g => hj 0 ((hS _ (ff 0) j).2 g))) ((z _).2.1 _)⟩
        rw [pi 0]
        exact hit_samp ha _ hz _ tm
      obtain ⟨j,hj⟩ := alt.resolve_left hf
      have ne : ∀ i, p i ≠ ap := fun i e => ok.2.2 (e ▸ Finset.mem_image_of_mem p (Finset.mem_univ i))
      obtain ⟨x,hx⟩ := hit_surj ha (P ∘ p) (hP.comp ok.1.monotone) j (fun i e =>
        hj i (e ▸ hs _ (ne i)))
      exact ⟨x,fun _ _ => ⟨fun h' => (hf h').elim,fun _ => hx⟩⟩
    · exact ⟨X.map (SimplexCategory.const ⦋m⦌ ⦋n⦌ 0).op (a 0),
        fun h1 h2 => (ok ⟨h1,h2⟩).elim⟩
  choose L hL using choice
  refine ⟨fun {m} => L m,?_,fun m p hp hk hn => (hL m p hp ⟨hk,hn⟩).2⟩
  intro m p hp hk i
  let q := p ∘ i.succAbove
  have hq : StrictMono q := hp.comp (Fin.strictMono_succAbove i)
  have sub : Finset.univ.image q ⊆ Finset.univ.image p := by
    intro k h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image_of_mem p (Finset.mem_univ _)
  have hq' : A (Finset.univ.image q) := by
    refine ⟨⟨fun l hl r hr => hk.1.1 l (sub hl) r (sub hr),?_⟩,fun h => hk.2 (sub h)⟩
    rcases hk.1.2 with h|⟨j,h⟩
    · exact Or.inl fun x hx => h x (sub hx)
    · exact Or.inr ⟨j,fun x hx => h x (sub hx)⟩
  have h := hL (m+1) p hp hk
  have g := hL m q hq hq'
  rcases (prop p hp hk).1 with hf|⟨j,hj⟩
  · have tm := ((prop p hp hk).2 hf).2.2.2
    have tq : Monotone (t ∘ q) := tm.comp (Fin.strictMono_succAbove i).monotone
    change X.δ i (L (m+1) p) = L m q
    rw [h.1 hf (i.succAbove 0) tm,g.1 (fun l => hf _) 0 tq]
    exact samp_del _ _ _ _ _ tq
  · exact ((h.2 ⟨j,hj⟩).del i).uni (g.2 ⟨j,fun l => hj _⟩)
end Mesh
namespace Mesh
open Bridge Helper3f Helper1g Sample Cone
variable {X : SSet.{u}} [X.KanComplex] {n : ℕ} {W : Type} [Fintype W] [LinearOrder W]
set_option maxHeartbeats 800000 in
theorem last (H : C(D (n+1), SSet.toTop.obj X)) (a : Fin (n+2) → X _⦋n⦌)
    (ha : OnFaces H a) (C : W → Option (Fin (n+2))) (ap : W) (hap : C ap = none)
    (R : W → W → Prop) (S : W → Fin (n+2) → Prop) (P : W → Fin (n+2))
    (r : Fin (n+2) → W) (hm : StrictMono r) (hc : ∀ i, C (r i) = some i)
    (hs : ∀ i j, S (r i) j ↔ i = j) (hp : ∀ i, P (r i) = i)
    (L : ∀ {m : ℕ}, (Fin (m+1) → W) → X _⦋m⦌)
    (hL : Hat.Compatible X (K C ap R S) L)
    (hH : ∀ ⦃m : ℕ⦄ (p : Fin (m+1) → W), StrictMono p →
        K C ap R S (Finset.univ.image p) → ap ∉ Finset.univ.image p →
        (∃ j, ∀ i, ¬ S (p i) j) → Hit H (P ∘ p) (L p)) :
    ∃ w : X _⦋n+1⦌, ∀ i, X.δ i w = a i := by
  let s := Finset.univ.image r
  have mem (i) : r i ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have na (i) : r i ≠ ap := fun h => by
    have h' := hc i
    rw [h,hap] at h'
    contradiction
  have hn : ap ∉ s := by
    intro h
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
    exact na i e
  have h0 : ¬ K C ap R S ((insert ap s).erase ap) := by
    rw [Finset.erase_insert hn]
    intro h
    rcases h.2 with h'|⟨j,hj⟩
    · have e := h' _ (mem 0)
      rw [hc] at e
      contradiction
    · exact hj _ (mem j) (na j) ((hs j j).2 rfl)
  have hi : ∀ w ∈ insert ap s, w ≠ ap → K C ap R S ((insert ap s).erase w) := by
    intro w hw hwa
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hw).resolve_left hwa)
    have hsub : ∀ j ∈ (insert ap s).erase (r i), j ≠ ap → ∃ l, r l = j := by
      intro j hj hj'
      obtain ⟨l,_,e⟩ := Finset.mem_image.mp
        ((Finset.mem_insert.mp (Finset.mem_erase.mp hj).2).resolve_left hj')
      exact ⟨l,e⟩
    refine ⟨?_,Or.inr ⟨i,?_⟩⟩
    · intro j hj k hk hjf hkf
      obtain ⟨l,rfl⟩ := hsub _ hj hjf.2
      have e := hjf.1
      rw [hc] at e
      contradiction
    · intro j hj hj' h
      obtain ⟨l,rfl⟩ := hsub _ hj hj'
      exact (Finset.mem_erase.mp hj).1 (congrArg r ((hs l i).1 h))
  have down : ∀ s t, s ⊆ t → K C ap R S t → K C ap R S s := by
    intro g t h ht
    refine ⟨fun i hi j hj => ht.1 _ (h hi) _ (h hj),?_⟩
    rcases ht.2 with h'|⟨j,h'⟩
    · exact Or.inl fun i hi => h' i (h hi)
    · exact Or.inr ⟨j,fun i hi => h' i (h hi)⟩
  obtain ⟨L',hL',old⟩ := Hat.extend _ down L hL (insert ap s)
    (Finset.one_lt_card.mpr ⟨r 0,Finset.mem_insert_of_mem (mem 0),ap,Finset.mem_insert_self _ _,na 0⟩)
    ap (Finset.mem_insert_self _ _) h0 hi
  refine ⟨L' r,fun i => ?_⟩
  have hq := hm.comp (Fin.strictMono_succAbove i)
  have sub : Finset.univ.image (r ∘ i.succAbove) ⊆ (insert ap s).erase (r i) := by
    rw [Hat.delImage hm]
    exact Finset.erase_subset_erase _ (Finset.subset_insert _ _)
  have hqk := down _ _ sub (hi (r i) (Finset.mem_insert_of_mem (mem i)) (na i))
  have hnq : ap ∉ Finset.univ.image (r ∘ i.succAbove) := by
    rw [Hat.delImage hm]
    exact fun h => hn (Finset.mem_of_mem_erase h)
  rw [hL' r hm (Or.inr (Finset.subset_insert _ s)) i]
  change L' (r ∘ i.succAbove) = a i
  rw [old _ hq hqk]
  have e : P ∘ (r ∘ i.succAbove) = i.succAbove := funext fun j => hp _
  have g := hH _ hq hqk hnq ⟨i,fun l h => Fin.succAbove_ne _ _ ((hs _ _).1 h)⟩
  rw [e] at g
  exact g.uni (ha i)
end Mesh
namespace Mesh
open Bridge Helper3f Helper1g Sample Cone
variable {X : SSet.{u}} [X.KanComplex] {n : ℕ}
theorem lexOrder {W : Type} [Fintype W] (P : W → Fin (n+2)) (t : W → Tick)
    (r : Fin (n+2) → W) (hr : ∀ i, P (r i) = i) :
    ∃ _ : LinearOrder W, Monotone P ∧ StrictMono r ∧
      ∀ i j, i ≤ j → P i = P j → t i ≤ t j := by
  let e := Fintype.equivFin W
  let key := fun i => toLex (P i,toLex (t i,e i))
  have inj : Function.Injective key := fun i j h => e.injective
    (congrArg (fun k => (ofLex (ofLex k).2).2) h)
  let ord := LinearOrder.lift' key inj
  refine ⟨ord,fun i j h => (Prod.Lex.toLex_le_toLex'.1 (show key i ≤ key j from h)).1,
    fun i j h => ?_,fun i j h g => ?_⟩
  · change key (r i) < key (r j)
    apply Prod.Lex.toLex_lt_toLex.2
    exact Or.inl (show P (r i) < P (r j) by rw [hr,hr]; exact h)
  · have ht := (Prod.Lex.toLex_le_toLex'.1 (show key i ≤ key j from h)).2 g
    exact (Prod.Lex.toLex_le_toLex'.1 ht).1
set_option maxHeartbeats 1600000 in
theorem fill (H : C(D (n+1), SSet.toTop.obj X)) (a : Fin (n+2) → X _⦋n⦌)
    (ha : OnFaces H a) : ∃ w : X _⦋n+1⦌, ∀ i, X.δ i w = a i := by
  classical
  obtain ⟨B,g⟩ := Grid.grid n
  obtain ⟨ε,hε,choose⟩ := Sample.pick X H B
  obtain ⟨V,inst,z,R,d,b,hr,hs,hclose,hcount,hb,hz,hd⟩ := g ε hε
  obtain ⟨t,ht,he⟩ := choose z R hclose hcount
  let W := Option (Fin (n+2) ⊕ V)
  let ap : W := none
  let r : Fin (n+2) → W := fun i => some (.inl i)
  let l : V → W := fun i => some (.inr i)
  let C : W → Option (Fin (n+2)) := fun w => match w with
    | some (.inl i) => some i
    | _ => none
  let q : W → V := fun w => match w with
    | some (.inr i) => i
    | _ => b 0
  let S : W → Fin (n+2) → Prop := fun w j => match C w with
    | some i => i = j
    | none => 0 < (z (q w)).val j
  let P : W → Fin (n+2) := fun w => (C w).getD (ix (z (q w)) (t (q w)))
  let R' : W → W → Prop := fun i j => R (q i) (q j)
  have hp : ∀ j, P (r j) = j := fun _ => rfl
  have hc : ∀ i j, C i = some j → ∀ k, S i k ↔ j = k := by
    intro i j h k
    simp [S,h]
  have sf : ∀ i, fine C ap i → ∀ j, S i j ↔ 0 < (z (q i)).val j := by
    intro i hi j
    simp [S,hi.1]
  have hv : ∀ i, fine C ap i → l (q i) = i := by
    rintro (_|(_|j)) h
    · exact (h.2 rfl).elim
    · cases h.1
    · rfl
  have hf : ∀ i, fine C ap (l i) := fun i => ⟨rfl,by simp [l,ap]⟩
  have hi : ∀ i j, fine C ap i → fine C ap j → R' i j → P i = ix (z (q j)) (t (q i)) := by
    intro i j fi fj rij
    unfold P
    rw [fi.1]
    exact ht _ _ rij
  obtain ⟨ord,hord,hrm,htt⟩ := lexOrder P (t ∘ q) r hp
  have hpos : ∀ i, i ≠ ap → S i (P i) := by
    intro i ni
    cases ec : C i with
    | none =>
      have fi : fine C ap i := ⟨ec,ni⟩
      rw [sf i fi,hi i i fi fi (hr _)]
      exact ix_pos _ _
    | some j => exact (hc _ _ ec _).2 (by simp [P,ec])
  obtain ⟨L,hL,hH⟩ := labeling H a ha C ap R' S P (z ∘ q) (t ∘ q) hord hpos sf htt hi
    (fun i j _ p hp h g => he (q i) (q j) (q ∘ p) hp h g)
  have hb' : ∀ j, fine C ap (l (b j)) ∧ (∀ k, S (l (b j)) k → k = j) ∧
      d j (q (l (b j))) = 0 := fun j => ⟨hf _,(hb j).1,(hb j).2⟩
  have hz' : ∀ j i, fine C ap i → d j (q i) = 0 → i = l (b j) := by
    intro j i fi di
    exact (hv _ fi).symm.trans (congrArg l (hz _ _ di))
  have hd' : ∀ j i, fine C ap i → 0 < d j (q i) → ∃ w, fine C ap w ∧ d j (q w) < d j (q i) ∧
      (∀ k, S w k → S i k ∨ k = j) ∧
       ∀ y, fine C ap y → d j (q y) ≤ d j (q i) → R' i y → R' w y := by
    intro j i fi di
    obtain ⟨w,hw,hw1,hw2⟩ := hd j (q i) di
    exact ⟨l w,hf _,hw,fun k hk => (hw1 k hk).imp_left ((sf i fi k).2),
      fun y _ => hw2 (q y)⟩
  obtain ⟨L',hL',old⟩ := cone C ap rfl R' S hc (fun i => hr _) (fun i j => hs _ _)
    (fun j i => d j (q i)) (l ∘ b) hb' hz' hd' L hL
  refine last H a ha C ap rfl R' S P r hrm (fun _ => rfl) (fun _ _ => Iff.rfl) hp L' hL' ?_
  intro m p h1 h2 h3 h4
  rw [old _ h1 h2 h3]
  exact hH p h1 h2 h3 h4
end Mesh
namespace Bridge
open Helper3f Helper1g
variable {X : SSet.{u}} [X.KanComplex]
lemma bd_collapse {n : ℕ} (i : Fin (n+3)) (hi : i ≠ 0) (hj : i ≠ 1) (z : D (n+1)) :
    bd (stdSimplex.map (0 : Fin (n+2)).predAbove (Fce i z)) := by
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
  have hj0 : j ≠ 0 := by intro eq; subst j; exact hj Fin.succ_zero_eq_one
  refine ⟨j,?_⟩
  change FunOnFinite.linearMap ℝ ℝ (0 : Fin (n+2)).predAbove (Fce j.succ z).val j = 0
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.predAbove_right_zero,Fin.predAbove_zero_succ,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,if_neg (Ne.symm hj0),zero_add,zero_face]
theorem reflect : Reflect X := by
  intro n x y hf h
  obtain ⟨c,h0,h1,h2⟩ := rel_to_omega h
  let a : Fin (n+3) → X _⦋n+1⦌ := fun i => if i=0 then x else if i=1 then y else X.δ i (X.σ 0 x)
  have h3 : Mesh.OnFaces c a := by
    intro i z
    by_cases hi : i = 0
    · subst i
      exact (h0 z).symm
    by_cases hj : i = 1
    · subst i
      exact (h1 z).symm
    dsimp only [a]
    rw [if_neg hi,if_neg hj,face_ch,
      show X.σ 0 x = X.map (SimplexCategory.σ (0 : Fin (n+2))).op x from rfl,ch_map]
    exact (h2 (Fce i z) (bd_collapse i hi hj z)).symm
  obtain ⟨w,hw⟩ := Mesh.fill c a h3
  exact ⟨w,by simpa [a] using hw 0,by simpa [a] using hw 1,fun i hi => by
    have e0 : i ≠ 0 := by intro e; subst i; simp at hi
    have e1 : i ≠ 1 := by intro e; subst i; simp at hi
    rw [hw]; simp [a,e0,e1]⟩
theorem degree_zero [X.IsConnected] (hn : NilpotentSpace (SSet.toTop.obj X)) :
    Nonempty (Tower.Graded X 0) := by
  apply Tower.graded_zero_of_kan X hn
  rintro x y hf ⟨H⟩
  apply reflect 0 x y hf
  let e := stdSimplexHomeomorphUnitInterval
  have h : ∀ z, H (0,e z) = ch X x z := by
    intro z
    rw [H.apply_zero]
    change ch X x (e.symm (e z)) = _
    rw [e.symm_apply_apply]
  refine ⟨{ toFun := fun p => H (p.1,e p.2)
            continuous_toFun := H.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
            map_zero_left := h
            map_one_left := fun z => ?_
            prop' := fun t z hz => ?_ }⟩
  · rw [H.apply_one]
    change ch X y (e.symm (e z)) = _
    rw [e.symm_apply_apply]
  · have he : e z ∈ ({0,1} : Set unitInterval) := by
      obtain ⟨i,hi⟩ := hz
      obtain ⟨w,rfl⟩ := face_of_zero z i hi
      rw [Subsingleton.elim w (stdSimplex.vertex 0),Fce,stdSimplex.map_vertex]
      fin_cases i
      · exact Or.inr rfl
      · exact Or.inl rfl
    exact (H.eq_fst t he).trans (((H.apply_zero _).symm).trans (h z))
end Bridge
theorem OMA.solution : type_of% @OMA.S_mo_363800.main := by
  apply Tower.main_of_graded
  intro X hK hC hn m
  cases m with
  | zero => exact Bridge.degree_zero hn
  | succ n =>
    obtain ⟨v⟩ : Nonempty (X _⦋0⦌) := inferInstance
    exact Bridge.graded v n Bridge.reflect hn
