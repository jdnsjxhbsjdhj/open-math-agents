import OMAStatements.S_mo_104151
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_104151 FirstOrder

theorem jacZ : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h0 : P = ⊥
  · subst h0
    rw [eq_bot_iff]
    intro n hn
    by_contra hne
    have hn0 : n ≠ 0 := by simpa using hne
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp2
    have hm : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hpi.irreducible
    have := (Ideal.mem_sInf.mp hn) (I := Ideal.span {(p : ℤ)}) ⟨bot_le, hm⟩
    rw [Ideal.mem_span_singleton] at this
    have h3 := Int.natAbs_dvd_natAbs.mpr this
    have h4 := Nat.le_of_dvd (Int.natAbs_pos.mpr hn0) h3
    simp at h4
    omega
  · have := hP.isMaximal h0
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem finField (k : Type) [Field k] (f : ℤ →+* k) (hft : f.FiniteType) : Finite k := by
  have := jacZ
  rw [Subsingleton.elim f (algebraMap ℤ k)] at hft
  have hft' : Algebra.FiniteType ℤ k := RingHom.finiteType_algebraMap.mp hft
  have hf : Module.Finite ℤ k := finite_of_finite_type_of_isJacobsonRing ℤ k
  have hni : ¬ Function.Injective (algebraMap ℤ k) := by
    intro hi
    have : Algebra.IsIntegral ℤ k := inferInstance
    exact Int.not_isField (isField_of_isIntegral_of_isField hi (Field.toIsField k))
  rw [injective_iff_map_eq_zero] at hni
  push Not at hni
  obtain ⟨n, hn, hn0⟩ := hni
  have hfg : AddGroup.FG k := Module.Finite.iff_addGroup_fg.mp hf
  refine AddCommGroup.finite_of_fg_torsion k ?_
  intro x
  rw [isOfFinAddOrder_iff_zsmul_eq_zero]
  exact ⟨n, hn0, by rw [zsmul_eq_mul, ← eq_intCast (algebraMap ℤ k), hn, zero_mul]⟩

/-- Malcev for matrices. -/
theorem malcev (K : Type) [Field K] (n : Type) [Fintype n] [DecidableEq n]
    (g : Bool → Matrix n n K) (u v : List Bool) (h : (u.map g).prod ≠ (v.map g).prod) :
    ∃ (T : Type) (_ : Monoid T) (_ : Finite T) (h : Bool → T),
      (∀ u v : List Bool, (u.map g).prod = (v.map g).prod → (u.map h).prod = (v.map h).prod) ∧
      (u.map h).prod ≠ (v.map h).prod := by
  classical
  let s : Set K := Set.range fun p : Bool × n × n => g p.1 p.2.1 p.2.2
  let R := Algebra.adjoin ℤ s
  have hft : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have := jacZ
  have hJ : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := ℤ)
  let g' : Bool → Matrix n n R := fun b i j => ⟨g b i j, Algebra.subset_adjoin ⟨(b, i, j), rfl⟩⟩
  let φ : Matrix n n R →+* Matrix n n K := (R.val.toRingHom).mapMatrix
  have hφ : Function.Injective φ := by
    intro A B hAB
    ext i j
    exact congrFun (congrFun hAB i) j
  have hg : ∀ w : List Bool, φ (w.map g').prod = (w.map g).prod := by
    intro w
    rw [map_list_prod, List.map_map]
    rfl
  have hne : (u.map g').prod ≠ (v.map g').prod := fun e => h (by rw [← hg, ← hg, e])
  obtain ⟨i, j, hij⟩ : ∃ i j, (u.map g').prod i j ≠ (v.map g').prod i j := by
    by_contra hc
    push Not at hc
    exact hne (Matrix.ext hc)
  have hjb : (⊥ : Ideal R).jacobson = ⊥ := isJacobsonRing_iff_prime_eq.mp hJ ⊥ Ideal.isPrime_bot
  have hc : (u.map g').prod i j - (v.map g').prod i j ∉ (⊥ : Ideal R).jacobson := by
    rw [hjb]
    simpa [sub_eq_zero] using hij
  rw [Ideal.jacobson, Ideal.mem_sInf] at hc
  push Not at hc
  obtain ⟨m, ⟨-, hm⟩, hcm⟩ := hc
  have hfk : Finite (R ⧸ m) := by
    letI := Ideal.Quotient.field m
    exact finField (R ⧸ m) ((Ideal.Quotient.mk m).comp (algebraMap ℤ R))
      ((RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).comp
        (RingHom.finiteType_algebraMap.mpr hft))
  let ψ : Matrix n n R →+* Matrix n n (R ⧸ m) := (Ideal.Quotient.mk m).mapMatrix
  have hψ : ∀ w : List Bool, (w.map fun b => ψ (g' b)).prod = ψ (w.map g').prod := by
    intro w
    rw [map_list_prod, List.map_map]
    rfl
  refine ⟨Matrix n n (R ⧸ m), inferInstance, inferInstance, fun b => ψ (g' b), ?_, ?_⟩
  · intro u v huv
    rw [hψ, hψ]
    congr 1
    apply hφ
    rw [hg, hg, huv]
  · rw [hψ, hψ]
    intro e
    apply hcm
    rw [← Ideal.Quotient.eq]
    exact congrFun (congrFun e i) j

/-- false is the projection, true is the shift. -/
def enc (u : List ℕ) : List Bool := u.flatMap (fun i => false :: List.replicate (i + 1) true)

def enc1 (u : List ℕ) : List Bool := enc u ++ [false]

def red (q : Instance ℕ) : Instance Bool :=
  (([false, false], [false]) :: q.1.map (fun e => (enc1 e.1, enc1 e.2)), (enc1 q.2.1, enc1 q.2.2))

theorem comp_enc1 : Primrec enc1 := by
  have h1 : Primrec (fun i : ℕ => false :: List.replicate (i + 1) true) := by
    have : (fun i : ℕ => false :: List.replicate (i + 1) true)
        = fun i : ℕ => false :: (List.range (i + 1)).map (fun _ => true) := by
      funext i; simp
    rw [this]
    exact Primrec.list_cons.comp (Primrec.const _)
      (Primrec.list_map (Primrec.list_range.comp Primrec.succ) (Primrec.const true).to₂)
  exact Primrec.list_append.comp (Primrec.list_flatMap Primrec.id (h1.comp Primrec.snd).to₂)
    (Primrec.const _)

theorem comp_red : Computable red := by
  apply Primrec.to_comp
  refine Primrec.pair (Primrec.list_cons.comp (Primrec.const _)
    (Primrec.list_map Primrec.fst ?_)) ?_
  · exact (Primrec.pair (comp_enc1.comp (Primrec.fst.comp Primrec.snd))
      (comp_enc1.comp (Primrec.snd.comp Primrec.snd))).to₂
  · exact Primrec.pair (comp_enc1.comp (Primrec.fst.comp Primrec.snd))
      (comp_enc1.comp (Primrec.snd.comp Primrec.snd))

def Sat {T : Type} [Monoid T] (g : Bool → T) (e : List Bool × List Bool) : Prop :=
  (e.1.map g).prod = (e.2.map g).prod

theorem fin_enc (q : Instance ℕ) (hq : HoldsInFiniteMonoids q) (T : Type) [Monoid T] [Finite T]
    (g : Bool → T) (h : ∀ e ∈ (red q).1, Sat g e) : Sat g (red q).2 := by
  have hy : g false * g false = g false := by
    have := h ([false, false], [false]) (by simp [red])
    simpa [Sat] using this
  let P := {t : T // g false * t = t}
  let a : ℕ → Function.End P := fun i t =>
    ⟨g false * (g true ^ (i + 1) * t.1), by rw [← mul_assoc, hy]⟩
  have key : ∀ (u : List ℕ) (t : P), ((u.map a).prod t).1 = ((enc u).map g).prod * t.1 := by
    intro u
    induction u with
    | nil => intro t; simp [enc]; rfl
    | cons i u ih =>
      intro t
      have : ((List.map a (i :: u)).prod t) = a i ((u.map a).prod t) := by
        rw [List.map_cons, List.prod_cons]; rfl
      rw [this]
      change g false * (g true ^ (i + 1) * ((u.map a).prod t).1) = _
      rw [ih]
      simp [enc, mul_assoc]
  have key2 : ∀ u v : List ℕ, (u.map a).prod = (v.map a).prod ↔ Sat g (enc1 u, enc1 v) := by
    intro u v
    simp only [Sat, enc1, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_singleton]
    constructor
    · intro e
      have := congrArg Subtype.val (congrFun e ⟨g false, hy⟩)
      rwa [key, key] at this
    · intro e
      funext t
      apply Subtype.ext
      rw [key, key, ← t.2, ← mul_assoc, ← mul_assoc, e]
  have : Finite (Function.End P) := inferInstanceAs (Finite (P → P))
  refine (key2 _ _).mp (hq (Function.End P) a ?_)
  intro e he
  exact (key2 _ _).mpr (h _ (by simp only [red, List.mem_cons, List.mem_map]; exact Or.inr ⟨e, he, rfl⟩))

theorem enc_fin (q : Instance ℕ)
    (hq : ∀ (P : Type) [Finite P] (g : Bool → Function.End P),
      (∀ e ∈ (red q).1, Sat g e) → Sat g (red q).2) : HoldsInFiniteMonoids q := by
  intro S _ _ a ha
  obtain ⟨N, hN1, hN2, hN3⟩ : ∃ N : ℕ, (∀ e ∈ q.1, (∀ i ∈ e.1, i < N) ∧ (∀ i ∈ e.2, i < N)) ∧
      (∀ i ∈ q.2.1, i < N) ∧ (∀ i ∈ q.2.2, i < N) := by
    let L := (q.1.flatMap fun e => e.1 ++ e.2) ++ q.2.1 ++ q.2.2
    have hL : ∀ i ∈ L, i < L.sum + 1 := fun i hi => Nat.lt_succ_of_le (List.le_sum_of_mem hi)
    refine ⟨L.sum + 1, fun e he => ⟨fun i hi => hL i ?_, fun i hi => hL i ?_⟩,
      fun i hi => hL i ?_, fun i hi => hL i ?_⟩
    · simp only [L, List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inl ⟨e, he, Or.inl hi⟩)
    · simp only [L, List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inl ⟨e, he, Or.inr hi⟩)
    · simp only [L, List.mem_append]; exact Or.inl (Or.inr hi)
    · simp only [L, List.mem_append]; exact Or.inr hi
  let c : ℕ → S := fun j => Nat.casesOn j 1 a
  let P := Fin (N + 1) × S
  let x : Function.End P := fun p => (⟨min (p.1.1 + 1) N, by omega⟩, p.2)
  let y : Function.End P := fun p => (0, c p.1.1 * p.2)
  let g : Bool → Function.End P := fun b => cond b x y
  have hx : ∀ (k : ℕ) (s : S), (x ^ k) (0, s) = (⟨min k N, by omega⟩, s) := by
    intro k
    induction k with
    | zero => intro s; exact Prod.ext (Fin.ext (Nat.zero_min N).symm) rfl
    | succ k ih =>
      intro s
      rw [pow_succ']
      change x ((x ^ k) (0, s)) = _
      rw [ih]
      refine Prod.ext (Fin.ext ?_) rfl
      change min (min k N + 1) N = min (k + 1) N
      omega
  have key : ∀ u : List ℕ, (∀ i ∈ u, i < N) → ∀ s : S,
      ((enc u).map g).prod (0, s) = (0, (u.map a).prod * s) := by
    intro u
    induction u with
    | nil => intro _ s; simp [enc]; rfl
    | cons i u ih =>
      intro hu s
      have h1 : ((enc (i :: u)).map g).prod = y * (x ^ (i + 1) * ((enc u).map g).prod) := by
        simp [enc, g, mul_assoc]
      rw [h1]
      change y ((x ^ (i + 1)) (((enc u).map g).prod (0, s))) = _
      rw [ih (fun j hj => hu j (List.mem_cons_of_mem _ hj)), hx]
      have hi : min (i + 1) N = i + 1 := by have := hu i List.mem_cons_self; omega
      simp only [y, hi, c, List.map_cons, List.prod_cons, mul_assoc]
  have key2 : ∀ u v : List ℕ, (∀ i ∈ u, i < N) → (∀ i ∈ v, i < N) →
      (Sat g (enc1 u, enc1 v) ↔ (u.map a).prod = (v.map a).prod) := by
    intro u v hu hv
    simp only [Sat, enc1, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_singleton]
    constructor
    · intro e
      have := congrFun e ((0, 1) : P)
      change ((enc u).map g).prod (0, 1 * 1) = ((enc v).map g).prod (0, 1 * 1) at this
      rw [key u hu, key v hv] at this
      have h3 : (u.map a).prod * (1 * 1) = (v.map a).prod * (1 * 1) := congrArg Prod.snd this
      simpa using h3
    · intro e
      funext p
      change ((enc u).map g).prod (0, c p.1.1 * p.2) = ((enc v).map g).prod (0, c p.1.1 * p.2)
      rw [key u hu, key v hv, e]
  refine (key2 _ _ hN2 hN3).mp (hq P g ?_)
  intro e he
  simp only [red, List.mem_cons, List.mem_map] at he
  rcases he with rfl | ⟨e, he, rfl⟩
  · simp only [Sat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    funext p
    change ((0 : Fin (N+1)), (1 : S) * (c p.1.1 * p.2)) = (0, c p.1.1 * p.2)
    rw [one_mul]
  · exact (key2 _ _ (hN1 e he).1 (hN1 e he).2).mpr (ha e he)

theorem horn_iff (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Module (FreeAlgebra K Bool) V]
    [IsScalarTower K (FreeAlgebra K Bool) V] (g : Bool → Module.End K V)
    (hg : ∀ b v, g b v = FreeAlgebra.ι K b • v) (q : Instance Bool) :
    @Language.Sentence.Realize opLang V (moduleStructure K V) (horn q) ↔
      ((∀ e ∈ q.1, Sat g e) → Sat g q.2) := by
  letI := moduleStructure K V
  have hw : ∀ (w : List Bool) (z : Empty ⊕ Fin 1 → V),
      (wordTerm w).realize z = (w.map g).prod (z (Sum.inr 0)) := by
    intro w z
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ← ih, hg]
      rfl
  have hid : ∀ (e : List Bool × List Bool) (d : Empty → V) (xs : Fin 0 → V),
      Language.BoundedFormula.Realize (identity e) d xs ↔ Sat g e := by
    intro e d xs
    rw [identity, Language.BoundedFormula.realize_all]
    simp only [Language.BoundedFormula.realize_bdEqual, hw]
    exact ⟨fun h => LinearMap.ext h, fun h a => LinearMap.congr_fun h _⟩
  rw [horn, Language.Sentence.Realize, Language.Formula.Realize,
    Language.BoundedFormula.realize_imp, Language.BoundedFormula.realize_foldr_inf, hid]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hid]

theorem sat_inj {A B : Type} [Monoid A] [Monoid B] (f : A → B) (h1 : f 1 = 1)
    (hm : ∀ a b, f (a * b) = f a * f b) (hf : Function.Injective f)
    (g : Bool → A) (e : List Bool × List Bool) : Sat (fun b => f (g b)) e ↔ Sat g e := by
  have : ∀ w : List Bool, (w.map fun b => f (g b)).prod = f (w.map g).prod := by
    intro w
    induction w with
    | nil => simp [h1]
    | cons b w ih => rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, hm, ih]
  simp only [Sat, this, hf.eq_iff]

theorem red_iff (K : Type) [Field K] (q : Instance ℕ) :
    HoldsInFiniteMonoids q ↔ TrueInFdModules K (horn (red q)) := by
  constructor
  · intro hq V _ _ _ _ _
    let g : Bool → Module.End K V := fun b => Algebra.lsmul K K V (FreeAlgebra.ι K b)
    rw [horn_iff K V g (fun b v => rfl)]
    intro h
    let B := Module.finBasis K V
    let F := LinearMap.toMatrixAlgEquiv B
    have hF : ∀ e, Sat (fun b => F (g b)) e ↔ Sat g e :=
      sat_inj F (map_one F) (map_mul F) F.injective g
    rw [← hF]
    by_contra hc
    obtain ⟨T, _, _, k, hk1, hk2⟩ := malcev K _ (fun b => F (g b)) _ _ hc
    exact hk2 (fin_enc q hq T k fun e he => hk1 _ _ ((hF e).mpr (h e he)))
  · intro hq
    apply enc_fin
    intro P _ g h
    let F : Function.End P →* Module.End K (P →₀ K) :=
      { toFun := fun f => Finsupp.lmapDomain K K f
        map_one' := Finsupp.lmapDomain_id K K
        map_mul' := fun f g => Finsupp.lmapDomain_comp K K g f }
    have hF : Function.Injective F := by
      intro f f' e
      funext p
      have h4 : Finsupp.mapDomain f (Finsupp.single p (1 : K))
        = Finsupp.mapDomain f' (Finsupp.single p (1 : K)) := LinearMap.congr_fun e _
      have h5 : Finsupp.single (f p) (1 : K) = Finsupp.single (f' p) (1 : K) :=
        (Finsupp.mapDomain_single (f := f)).symm.trans
          (h4.trans (Finsupp.mapDomain_single (f := f')))
      exact Finsupp.single_left_injective one_ne_zero h5
    let L : FreeAlgebra K Bool →ₐ[K] Module.End K (P →₀ K) := FreeAlgebra.lift K fun b => F (g b)
    letI : Module (FreeAlgebra K Bool) (P →₀ K) := Module.compHom _ L.toRingHom
    have : IsScalarTower K (FreeAlgebra K Bool) (P →₀ K) := by
      constructor
      intro k r v
      change L (k • r) v = k • L r v
      rw [map_smul]; rfl
    have h2 := hq (P →₀ K)
    rw [horn_iff K (P →₀ K) (fun b => F (g b)) (by
      intro b v
      change _ = L (FreeAlgebra.ι K b) v
      simp [L])] at h2
    have h3 := sat_inj F (map_one F) (map_mul F) hF g
    exact (h3 _).mp (h2 fun e he => (h3 e).mpr (h e he))

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_104151.main := by
  intro K _
  refine ⟨⟨red, comp_red, red_iff K⟩, fun h h2 => h ?_⟩
  exact ComputablePred.computable_of_manyOneReducible ⟨red, comp_red, red_iff K⟩ h2
