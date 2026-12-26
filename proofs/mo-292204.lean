import OMAStatements.S_mo_292204

open OMA.S_mo_292204 Topology

namespace OMA.P292204

/-- The projection to the coarse space. -/
def pr (A : Orb) (x : A.X) : A.Coarse := Quotient.mk (MulAction.orbitRel A.G A.X) x

lemma pr_open (A : Orb) : IsOpenQuotientMap (pr A) := MulAction.isOpenQuotientMap_quotientMk

lemma pr_eq (A : Orb) (x y : A.X) : pr A x = pr A y ↔ ∃ g : A.G, g • y = x := by
  unfold pr
  rw [Quotient.eq]
  exact MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff

/-- The induced map of coarse spaces. -/
def desc {A B : Orb} (h : Map A B) : C(A.Coarse, B.Coarse) where
  toFun := Quotient.lift (fun x => pr B (h.f x)) (by
    intro x y hxy
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hxy)
    exact (pr_eq B _ _).2 ⟨h.φ g, (h.equivariant g y).symm⟩)
  continuous_toFun := by
    refine (pr_open A).isQuotientMap.continuous_iff.2 ?_
    exact (pr_open B).continuous.comp h.f.continuous

lemma desc_pr {A B : Orb} (h : Map A B) (x : A.X) : desc h (pr A x) = pr B (h.f x) := rfl

lemma desc_homotopic {A B : Orb} {h k : Map A B} (H : EqHomotopic h k) :
    (desc h).Homotopic (desc k) := by
  obtain ⟨-, H, hH⟩ := H
  have hq : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval) (pr A)) :=
    IsOpenQuotientMap.id.prodMap (pr_open A)
  refine ⟨⟨⟨fun p => Quotient.lift (fun x => pr B (H (p.1, x))) ?_ p.2, ?_⟩, ?_, ?_⟩⟩
  · intro x y hxy
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hxy)
    exact (pr_eq B _ _).2 ⟨h.φ g, (hH p.1 g y).symm⟩
  · refine hq.isQuotientMap.continuous_iff.2 ?_
    exact (pr_open B).continuous.comp H.continuous
  · intro x
    obtain ⟨x, rfl⟩ := (pr_open A).surjective x
    change pr B (H (0, x)) = pr B (h.f x)
    rw [H.apply_zero]
  · intro x
    obtain ⟨x, rfl⟩ := (pr_open A).surjective x
    change pr B (H (1, x)) = pr B (k.f x)
    rw [H.apply_one]

lemma coarse_strict {A B : Orb} {h : Map A B} (hh : h.IsStrictHE) :
    Nonempty (ContinuousMap.HomotopyEquiv A.Coarse B.Coarse) := by
  obtain ⟨k, h1, h2⟩ := hh
  refine ⟨⟨desc h, desc k, ?_, ?_⟩⟩
  · convert desc_homotopic h1 using 1
    · ext x
      obtain ⟨x, rfl⟩ := (pr_open A).surjective x
      rfl
    · ext x
      obtain ⟨x, rfl⟩ := (pr_open A).surjective x
      rfl
  · convert desc_homotopic h2 using 1
    · ext x
      obtain ⟨x, rfl⟩ := (pr_open B).surjective x
      rfl
    · ext x
      obtain ⟨x, rfl⟩ := (pr_open B).surjective x
      rfl

lemma coarse_free {A B : Orb} {h : Map A B} (hh : h.IsFreeQuotient) :
    Nonempty (ContinuousMap.HomotopyEquiv A.Coarse B.Coarse) := by
  obtain ⟨h1, h2, h3, -⟩ := hh
  have hd : IsHomeomorph (desc h) := by
    rw [isHomeomorph_iff_isQuotientMap_injective]
    constructor
    · refine IsQuotientMap.of_comp (f := pr A) (pr_open A).continuous (desc h).continuous ?_
      exact (pr_open B).isQuotientMap.comp h2
    · intro x y hxy
      obtain ⟨x, rfl⟩ := (pr_open A).surjective x
      obtain ⟨y, rfl⟩ := (pr_open A).surjective y
      rw [desc_pr, desc_pr, pr_eq] at hxy
      obtain ⟨b, hb⟩ := hxy
      obtain ⟨g, rfl⟩ := h1 b
      rw [← h.equivariant] at hb
      obtain ⟨k, -, hk⟩ := (h3 _ _).1 hb
      exact (pr_eq A _ _).2 ⟨k * g, by rw [mul_smul, hk]⟩
  exact ⟨(hd.homeomorph _).toHomotopyEquiv⟩

lemma iso_map {A B : Orb} (h : Map A B) (hi : ∀ (g : A.G) (x : A.X), g • x = x → h.φ g = 1 → g = 1)
    {P : Type} [Group P] (H : Isotropy A P) : Isotropy B P := by
  obtain ⟨i, hinj, x, hx⟩ := H
  refine ⟨h.φ.comp i, ?_, h.f x, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro p hp
    exact (injective_iff_map_eq_one i).1 hinj p (hi _ x (hx p) hp)
  · intro p
    change h.φ (i p) • h.f x = h.f x
    rw [← h.equivariant, hx p]

lemma strict_inj {A B : Orb} {h : Map A B} (hh : h.IsStrictHE) : Function.Bijective h.φ := by
  obtain ⟨k, ⟨h1, -⟩, ⟨h2, -⟩⟩ := hh
  exact ⟨Function.LeftInverse.injective (g := k.φ) fun x => DFunLike.congr_fun h1 x,
    Function.RightInverse.surjective (g := k.φ) fun x => DFunLike.congr_fun h2 x⟩

lemma iso_strict {A B : Orb} {h : Map A B} (hh : h.IsStrictHE) (P : Type) [Group P] :
    Isotropy A P ↔ Isotropy B P := by
  have hb := (strict_inj hh).1
  obtain ⟨k, h1, h2⟩ := hh
  have hk := (strict_inj (h := k) ⟨h, h2, h1⟩).1
  exact ⟨iso_map h fun g _ _ hg => (injective_iff_map_eq_one _).1 hb g hg,
    iso_map k fun g _ _ hg => (injective_iff_map_eq_one _).1 hk g hg⟩

lemma iso_free {A B : Orb} {h : Map A B} (hh : h.IsFreeQuotient) (P : Type) [Group P] :
    Isotropy A P ↔ Isotropy B P := by
  obtain ⟨h1, h2, h3, h4⟩ := hh
  refine ⟨iso_map h fun g x hx hg => h4 g hg x hx, ?_⟩
  rintro ⟨i, hinj, y, hy⟩
  obtain ⟨x, rfl⟩ := h2.surjective y
  have ex : ∀ p, ∃ g : A.G, h.φ g = i p ∧ g • x = x := by
    intro p
    obtain ⟨g, hg⟩ := h1 (i p)
    have : h.f (g • x) = h.f x := by rw [h.equivariant, hg, hy]
    obtain ⟨k, hk, hkx⟩ := (h3 _ _).1 this
    exact ⟨k * g, by rw [map_mul, MonoidHom.mem_ker.1 hk, one_mul, hg], by rw [mul_smul, hkx]⟩
  have un : ∀ a b : A.G, h.φ a = h.φ b → a • x = x → b • x = x → a = b := by
    intro a b hab ha hb
    have : a * b⁻¹ = 1 := by
      apply h4 _ _ x
      · have : b⁻¹ • x = x := by rw [inv_smul_eq_iff, hb]
        rw [mul_smul, this, ha]
      · rw [MonoidHom.mem_ker, map_mul, map_inv, hab, mul_inv_cancel]
    exact mul_inv_eq_one.1 this
  choose j hj hjx using ex
  refine ⟨MonoidHom.mk' j ?_, ?_, x, hjx⟩
  · intro p q
    apply un
    · rw [hj, map_mul, map_mul, hj, hj]
    · exact hjx _
    · rw [mul_smul, hjx, hjx]
  · intro p q hpq
    apply hinj
    rw [← hj, ← hj]
    exact congrArg h.φ hpq

lemma strict_weak {A B : Orb} (h : Map A B) (hh : h.IsStrictHE) : h.IsWeakHE := by
  refine ⟨strict_inj hh, ?_⟩
  obtain ⟨k, ⟨-, H1, -⟩, ⟨-, H2, -⟩⟩ := hh
  exact ⟨k.f, ⟨H1⟩, ⟨H2⟩⟩

lemma strictEq_inv {A B : Orb} (h : StrictEq A B) :
    Nonempty (ContinuousMap.HomotopyEquiv A.Coarse B.Coarse) ∧
      ∀ (P : Type) [Group P], Isotropy A P ↔ Isotropy B P := by
  induction h with
  | rel A B h =>
    obtain ⟨h, hh | hh⟩ := h
    · exact ⟨coarse_free hh, fun P _ => iso_free hh P⟩
    · exact ⟨coarse_strict hh, fun P _ => iso_strict hh P⟩
  | refl A => exact ⟨⟨ContinuousMap.HomotopyEquiv.refl _⟩, fun P _ => Iff.rfl⟩
  | symm A B _ ih => exact ⟨ih.1.map fun e => e.symm, fun P _ => (ih.2 P).symm⟩
  | trans A B D _ _ ih1 ih2 =>
    obtain ⟨⟨e1⟩, h1⟩ := ih1
    obtain ⟨⟨e2⟩, h2⟩ := ih2
    exact ⟨⟨e1.trans e2⟩, fun P _ => (h1 P).trans (h2 P)⟩

/-- The coarse space with the trivial group. -/
def coarseOrb (A : Orb) : Orb where
  X := A.Coarse
  G := Unit
  top := inferInstance
  grp := inferInstance
  act := { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  cont := ⟨fun _ => continuous_id⟩

def toCoarse (A : Orb) : Map A (coarseOrb A) where
  f := ⟨pr A, (pr_open A).continuous⟩
  φ := 1
  equivariant := fun g x => (pr_eq A _ _).2 ⟨g, rfl⟩

lemma toCoarse_free (A : Orb) (hA : ∀ (g : A.G) (x : A.X), g • x = x → g = 1) :
    (toCoarse A).IsFreeQuotient := by
  refine ⟨fun _ => ⟨1, rfl⟩, (pr_open A).isQuotientMap, ?_, fun k _ x hx => hA k x hx⟩
  intro x y
  refine ((pr_eq A x y).trans ?_)
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g⁻¹, rfl, by rw [← hg, inv_smul_smul]⟩
  · rintro ⟨k, -, hk⟩
    exact ⟨k⁻¹, by rw [← hk, inv_smul_smul]⟩

/-! The contractible free action of the group of order two. -/

/-- Nonzero real sequences. -/
def E : Type := {x : ℕ → ℝ // x ≠ 0}

instance : TopologicalSpace E := inferInstanceAs (TopologicalSpace {x : ℕ → ℝ // x ≠ 0})
instance : T2Space E := inferInstanceAs (T2Space {x : ℕ → ℝ // x ≠ 0})

lemma sgn_ne (u : ℤˣ) : ((u : ℤ) : ℝ) ≠ 0 := by
  exact_mod_cast u.ne_zero

instance : MulAction ℤˣ E where
  smul u x := ⟨fun n => ((u : ℤ) : ℝ) * x.1 n, by
    intro h
    apply x.2
    funext n
    exact (mul_eq_zero.1 (congrFun h n)).resolve_left (sgn_ne u)⟩
  one_smul x := Subtype.ext (funext fun n => by
    change (((1 : ℤˣ) : ℤ) : ℝ) * x.1 n = x.1 n
    simp)
  mul_smul u v x := Subtype.ext (funext fun n => by
    change (((u * v : ℤˣ) : ℤ) : ℝ) * x.1 n = ((u : ℤ) : ℝ) * (((v : ℤ) : ℝ) * x.1 n)
    push_cast
    ring)

lemma smul_val (u : ℤˣ) (x : E) (n : ℕ) : (u • x).1 n = ((u : ℤ) : ℝ) * x.1 n := rfl

instance : ContinuousConstSMul ℤˣ E := ⟨fun u => by
  refine Continuous.subtype_mk (continuous_pi fun n => ?_) _
  exact continuous_const.mul ((continuous_apply n).comp continuous_subtype_val)⟩

lemma E_free (u : ℤˣ) (x : E) (h : u • x = x) : u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rfl
  · exfalso
    apply x.2
    funext n
    have := congrArg (fun y : E => y.1 n) h
    simp only [smul_val] at this
    push_cast at this
    simp only [Pi.zero_apply]
    linarith

/-- The shift. -/
def sh (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => x n

/-- The first basis vector. -/
def e0 : ℕ → ℝ
  | 0 => 1
  | _ + 1 => 0

lemma sh_ne {x : ℕ → ℝ} (hx : x ≠ 0) : sh x ≠ 0 := by
  intro h
  apply hx
  funext n
  exact congrFun h (n + 1)

lemma sh_cont : Continuous sh := by
  refine continuous_pi fun n => ?_
  cases n with
  | zero => exact continuous_const
  | succ n => exact continuous_apply n

def shE : C(E, E) := ⟨fun x => ⟨sh x.1, sh_ne x.2⟩, (sh_cont.comp continuous_subtype_val).subtype_mk _⟩

lemma h1ne (t : unitInterval) (x : E) :
    (fun n => (1 - (t : ℝ)) * x.1 n + (t : ℝ) * sh x.1 n) ≠ 0 := by
  classical
  intro h
  have hx : ∃ n, x.1 n ≠ 0 := Function.ne_iff.1 x.2
  have h0 := Nat.find_spec hx
  have hm : ∀ m < Nat.find hx, x.1 m = 0 := fun m hm => not_not.1 (Nat.find_min hx hm)
  have hs : sh x.1 (Nat.find hx) = 0 := by
    rcases hN : Nat.find hx with _ | m
    · rfl
    · exact hm m (by omega)
  have h1 := congrFun h (Nat.find hx)
  simp only [hs, mul_zero, add_zero, Pi.zero_apply] at h1
  have ht : 1 - (t : ℝ) = 0 := (mul_eq_zero.1 h1).resolve_right h0
  have h2 := congrFun h (Nat.find hx + 1)
  simp only [ht, zero_mul, zero_add, Pi.zero_apply] at h2
  have ht' : (t : ℝ) = 1 := by linarith
  rw [ht', one_mul] at h2
  exact h0 h2

lemma h2ne (t : unitInterval) (x : E) :
    (fun n => (1 - (t : ℝ)) * sh x.1 n + (t : ℝ) * e0 n) ≠ 0 := by
  intro h
  have h1 := congrFun h 0
  have ht : (t : ℝ) = 0 := by simpa [sh, e0] using h1
  apply sh_ne x.2
  funext n
  simpa [ht] using congrFun h n

lemma E_contractible : ContractibleSpace E := by
  rw [contractible_iff_id_nullhomotopic]
  have hv : ∀ n, Continuous fun p : unitInterval × E => p.2.1 n := fun n =>
    (continuous_apply n).comp (continuous_subtype_val.comp continuous_snd)
  have hs : ∀ n, Continuous fun p : unitInterval × E => sh p.2.1 n := fun n =>
    (continuous_apply n).comp (sh_cont.comp (continuous_subtype_val.comp continuous_snd))
  have ht : Continuous fun p : unitInterval × E => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have H1 : (ContinuousMap.id E).Homotopic shE := by
    refine ⟨⟨⟨fun p => ⟨_, h1ne p.1 p.2⟩, ?_⟩, ?_, ?_⟩⟩
    · exact (continuous_pi fun n =>
        ((continuous_const.sub ht).mul (hv n)).add (ht.mul (hs n))).subtype_mk _
    · intro x
      apply Subtype.ext
      funext n
      simp
    · intro x
      apply Subtype.ext
      funext n
      simp
      rfl
  have h0 : e0 ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have H2 : shE.Homotopic (ContinuousMap.const E (⟨e0, h0⟩ : E)) := by
    refine ⟨⟨⟨fun p => ⟨_, h2ne p.1 p.2⟩, ?_⟩, ?_, ?_⟩⟩
    · exact (continuous_pi fun n =>
        ((continuous_const.sub ht).mul (hs n)).add (ht.mul continuous_const)).subtype_mk _
    · intro x
      apply Subtype.ext
      funext n
      simp
      rfl
    · intro x
      apply Subtype.ext
      funext n
      simp
      rfl
  exact ⟨_, H1.trans H2⟩

def orbE : Orb := ⟨E, ℤˣ, inferInstance, inferInstance, inferInstance, inferInstance⟩

def orbPt : Orb where
  X := Unit
  G := ℤˣ
  top := inferInstance
  grp := inferInstance
  act := { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  cont := ⟨fun _ => continuous_id⟩

def col : Map orbE orbPt := ⟨ContinuousMap.const _ (), MonoidHom.id ℤˣ, fun _ _ => rfl⟩

lemma col_weak : col.IsWeakHE := by
  refine ⟨Function.bijective_id, ?_⟩
  obtain ⟨y, hy⟩ := (contractible_iff_id_nullhomotopic E).1 E_contractible
  exact ⟨ContinuousMap.const _ y, hy.symm, ContinuousMap.Homotopic.refl _⟩

end OMA.P292204

open OMA.P292204

theorem OMA.solution : type_of% @OMA.S_mo_292204.main := by
  refine ⟨?_, fun A B h => strictEq_inv h, ?_, ?_⟩
  · intro A B
    refine ⟨strict_weak, fun h => ?_⟩
    induction h with
    | rel A B h =>
      obtain ⟨h, hh | hh⟩ := h
      · exact Relation.EqvGen.rel _ _ ⟨h, Or.inl hh⟩
      · exact Relation.EqvGen.rel _ _ ⟨h, Or.inr (strict_weak h hh)⟩
    | refl A => exact Relation.EqvGen.refl _
    | symm A B _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans A B D _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro A
    refine ⟨⟨fun hA => ?_, ?_⟩, fun hA => ?_⟩
    · exact ⟨coarseOrb A, inferInstanceAs (Subsingleton Unit),
        Relation.EqvGen.rel _ _ ⟨toCoarse A, Or.inl (toCoarse_free A hA)⟩⟩
    · rintro ⟨B, hB, h⟩ g x hg
      have h1 : Isotropy A (Subgroup.zpowers g) := by
        refine ⟨(Subgroup.zpowers g).subtype, Subtype.val_injective, x, ?_⟩
        rintro ⟨_, n, rfl⟩
        have : g ∈ MulAction.stabilizer A.G x := hg
        exact Subgroup.zpow_mem _ this n
      obtain ⟨i, hi, -⟩ := ((strictEq_inv h).2 _).1 h1
      have h2 := hi (Subsingleton.elim (i ⟨g, Subgroup.mem_zpowers g⟩) (i 1))
      exact congrArg Subtype.val h2
    · exact ⟨coarseOrb A, toCoarse A, inferInstanceAs (Subsingleton Unit), toCoarse_free A hA,
        ⟨Homeomorph.refl _⟩⟩
  · refine ⟨orbE, orbPt, col, col_weak, ⟨E_contractible, inferInstanceAs (Finite ℤˣ), ?_⟩,
      ⟨inferInstanceAs (ContractibleSpace Unit), inferInstanceAs (Finite ℤˣ), ?_⟩,
      Relation.EqvGen.rel _ _ ⟨col, Or.inr col_weak⟩, ?_⟩
    · intro x
      have : Finite ℤˣ := inferInstance
      have hf : (MulAction.orbit ℤˣ (show E from x)).Finite := Set.finite_range _
      exact hf.isClosed
    · intro x
      exact isClosed_discrete (α := Unit) _
    · intro h
      have h1 : Isotropy orbPt ℤˣ := ⟨MonoidHom.id ℤˣ, Function.injective_id, (), fun _ => rfl⟩
      obtain ⟨i, hi, x, hx⟩ := ((strictEq_inv h).2 ℤˣ).2 h1
      have h2 : ∀ p, i p = 1 := fun p => E_free _ _ (hx p)
      have h3 : (-1 : ℤˣ) = 1 := hi ((h2 _).trans (h2 _).symm)
      exact absurd h3 (by decide)
