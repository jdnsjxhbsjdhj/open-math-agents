import OMAStatements.S_mo_432633

namespace OMA.P_mo_432633

open OMA.S_mo_432633

variable {k : Type} [CommRing k]

lemma mem_aug {A : AugAlg k} {x : A.carrier} : x ∈ augIdeal A ↔ A.aug x = 0 := RingHom.mem_ker

lemma map_pow {A B : AugAlg k} (f : AugHom A B) (n : ℕ) {x : A.carrier} (hx : x ∈ augIdeal A ^ n) :
    f.1 x ∈ augIdeal B ^ n := by
  have h1 : (augIdeal A).map (f.1 : A.carrier →+* B.carrier) ≤ augIdeal B := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap]
    refine mem_aug.2 ?_
    exact (f.2 y).trans (mem_aug.1 hy)
  have h2 := Ideal.mem_map_of_mem (f.1 : A.carrier →+* B.carrier) hx
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono h1 n h2

lemma natural_pow (n : ℕ) : IsNaturalSub (fun A : AugAlg k => (augIdeal A ^ (n + 1)).restrictScalars k) :=
  ⟨fun _ _ hx => Ideal.pow_le_self (Nat.succ_ne_zero n) hx, fun _ _ f _ hx => map_pow f _ hx⟩

section Generation

variable {r : ℕ} {A : Fin r → AugAlg k} {C : AugAlg k} {ι : ∀ j, AugHom (A j) C}

lemma generated (hC : IsCoproduct A C ι) :
    Algebra.adjoin k (⋃ j, Set.range (ι j).1) = ⊤ := by
  let S : Subalgebra k C.carrier := Algebra.adjoin k (⋃ j, Set.range (ι j).1)
  have hS : ∀ j x, (ι j).1 x ∈ S := fun j x => Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨j, x, rfl⟩)
  let D : AugAlg k := ⟨S, inferInstance, inferInstance, C.aug.comp S.val⟩
  let f : ∀ j, AugHom (A j) D := fun j => ⟨(ι j).1.codRestrict S (hS j), fun x => (ι j).2 x⟩
  obtain ⟨g, hg, -⟩ := hC D f
  let i : AugHom C C := ⟨(S.val : S →ₐ[k] C.carrier).comp g.1, fun x => g.2 x⟩
  let e : AugHom C C := ⟨AlgHom.id k _, fun x => rfl⟩
  obtain ⟨u, -, hu⟩ := hC C ι
  have h1 : i = e := (hu i fun j x => congrArg Subtype.val (hg j x)).trans (hu e fun j x => rfl).symm
  refine Algebra.eq_top_iff.2 fun x => ?_
  have h2 : i.1 x = x := by rw [h1]; rfl
  rw [← h2]
  exact (g.1 x).2

/-- Products of elements of the factors. -/
def mono (ι : ∀ j, AugHom (A j) C) : (∀ j, (A j).carrier) →* C.carrier where
  toFun a := ∏ j, (ι j).1 (a j)
  map_one' := by simp
  map_mul' a b := by simp [Finset.prod_mul_distrib]

lemma spanned (hC : IsCoproduct A C ι) (x : C.carrier) : x ∈ Submodule.span k (Set.range (mono ι)) := by
  classical
  have h : x ∈ Algebra.adjoin k (⋃ j, Set.range (ι j).1) := by rw [generated hC]; trivial
  have h2 : x ∈ Subalgebra.toSubmodule (Algebra.adjoin k (⋃ j, Set.range (ι j).1)) := h
  rw [Algebra.adjoin_eq_span] at h2
  refine Submodule.span_mono ?_ h2
  have h3 : Submonoid.closure (⋃ j, Set.range (ι j).1) ≤ MonoidHom.mrange (mono ι) := by
    rw [Submonoid.closure_le]
    intro y hy
    obtain ⟨j, z, rfl⟩ := Set.mem_iUnion.1 hy
    refine ⟨Pi.mulSingle j z, ?_⟩
    show ∏ l, (ι l).1 ((Pi.mulSingle j z : ∀ l, (A l).carrier) l) = (ι j).1 z
    rw [Finset.prod_eq_single j]
    · rw [Pi.mulSingle_eq_same]
    · intro l _ hl
      rw [Pi.mulSingle_eq_of_ne hl, map_one]
    · intro h; exact absurd (Finset.mem_univ j) h
  intro y hy
  exact h3 hy

end Generation

lemma degree_of_le (n : ℕ) (N : ∀ A : AugAlg k, Submodule k A.carrier) (hN : IsNaturalSub N)
    (h : ∀ A, (augIdeal A ^ (n + 1)).restrictScalars k ≤ N A) : DegreeLE n N := by
  classical
  intro A C ι hC p hp hp' x _ hx
  have key : ∀ S : Finset (Fin (n + 1)), ∃ Q : C.carrier →ₗ[k] C.carrier, x - Q x ∈ N C ∧
      ∀ a : ∀ j, (A j).carrier, Q (∏ j, (ι j).1 (a j)) =
        ∏ j, (if j ∈ S then (ι j).1 (a j) - algebraMap k C.carrier ((A j).aug (a j)) else (ι j).1 (a j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨LinearMap.id, by simp, fun a => by simp⟩
    | insert s S hs ih =>
      obtain ⟨Q, hQ, hQ'⟩ := ih
      refine ⟨(LinearMap.id - (p s).1.toLinearMap).comp Q, ?_, fun a => ?_⟩
      · have e : x - ((LinearMap.id - (p s).1.toLinearMap).comp Q) x = (x - Q x) + ((p s).1 x - (p s).1 (x - Q x)) := by
          rw [map_sub]
          show x - (Q x - (p s).1 (Q x)) = _
          ring
        rw [e]
        exact add_mem hQ (sub_mem (hx s) (hN.2 C C (p s) _ hQ))
      · show Q _ - (p s).1 (Q _) = _
        rw [hQ', map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
          ← Finset.mul_prod_erase Finset.univ (fun j => (p s).1 _) (Finset.mem_univ s),
          ← Finset.mul_prod_erase Finset.univ (fun j => if j ∈ insert s S then _ else _) (Finset.mem_univ s)]
        have e1 : ∀ j ∈ Finset.univ.erase s, (p s).1 (if j ∈ S then (ι j).1 (a j) -
            algebraMap k C.carrier ((A j).aug (a j)) else (ι j).1 (a j)) =
            if j ∈ S then (ι j).1 (a j) - algebraMap k C.carrier ((A j).aug (a j)) else (ι j).1 (a j) := by
          intro j hj
          have hjs : j ≠ s := Finset.ne_of_mem_erase hj
          split_ifs
          · rw [map_sub, hp' s j _ hjs, AlgHom.commutes]
          · exact hp' s j _ hjs
        have e2 : ∀ j ∈ Finset.univ.erase s, (if j ∈ insert s S then (ι j).1 (a j) -
            algebraMap k C.carrier ((A j).aug (a j)) else (ι j).1 (a j)) =
            if j ∈ S then (ι j).1 (a j) - algebraMap k C.carrier ((A j).aug (a j)) else (ι j).1 (a j) := by
          intro j hj
          have hjs : j ≠ s := Finset.ne_of_mem_erase hj
          simp [Finset.mem_insert, hjs]
        rw [Finset.prod_congr rfl e1, Finset.prod_congr rfl e2, if_neg hs, if_pos (Finset.mem_insert_self s S), hp,
          sub_mul]
  obtain ⟨Q, hQ, hQ'⟩ := key Finset.univ
  have hall : ∀ y : C.carrier, Q y ∈ N C := by
    intro y
    have hy := spanned hC y
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      show Q (∏ j, (ι j).1 (a j)) ∈ N C
      rw [hQ']
      apply h C
      have h1 : ∏ j : Fin (n + 1), (if j ∈ Finset.univ then (ι j).1 (a j) - algebraMap k C.carrier ((A j).aug (a j))
          else (ι j).1 (a j)) ∈ ∏ _j : Fin (n + 1), augIdeal C := by
        refine Ideal.prod_mem_prod fun j _ => ?_
        rw [if_pos (Finset.mem_univ j)]
        refine mem_aug.2 ?_
        rw [map_sub, (ι j).2, AlgHom.commutes]
        exact sub_self _
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy
  have e : x = (x - Q x) + Q x := by ring
  rw [e]
  exact add_mem hQ (hall x)

section Free

/-- The free augmented algebra. -/
noncomputable def free (k : Type) [CommRing k] (σ : Type) : AugAlg k :=
  ⟨MvPolynomial σ k, inferInstance, inferInstance, MvPolynomial.aeval fun _ => 0⟩

noncomputable def var {σ : Type} (s : σ) : (free k σ).carrier := (MvPolynomial.X s : MvPolynomial σ k)

lemma aug_var {σ : Type} (s : σ) : (free k σ).aug (var s) = 0 := MvPolynomial.aeval_X _ s

/-- Homomorphisms from the free algebra. -/
noncomputable def freeHom {σ : Type} (B : AugAlg k) (b : σ → B.carrier) (hb : ∀ s, B.aug (b s) = 0) : AugHom (free k σ) B :=
  ⟨(MvPolynomial.aeval b : MvPolynomial σ k →ₐ[k] B.carrier), fun x => by
    have h : B.aug.comp (MvPolynomial.aeval b : MvPolynomial σ k →ₐ[k] B.carrier) = MvPolynomial.aeval fun _ => 0 := by
      refine MvPolynomial.algHom_ext fun s => ?_
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hb]
    exact DFunLike.congr_fun h x⟩

lemma freeHom_var {σ : Type} (B : AugAlg k) (b : σ → B.carrier) (hb : ∀ s, B.aug (b s) = 0) (s : σ) :
    (freeHom B b hb).1 (var s) = b s := MvPolynomial.aeval_X _ s

lemma free_ext {σ : Type} {B : AugAlg k} (f g : AugHom (free k σ) B) (h : ∀ s, f.1 (var s) = g.1 (var s)) : f = g :=
  Subtype.ext (MvPolynomial.algHom_ext (A := B.carrier) h)

noncomputable def inc {r : ℕ} (j : Fin r) : AugHom (free k Unit) (free k (Fin r)) :=
  freeHom _ (fun _ => var j) fun _ => aug_var j

lemma free_coproduct (r : ℕ) : IsCoproduct (fun _ : Fin r => free k Unit) (free k (Fin r)) inc := by
  intro D f
  have h0 : ∀ j, D.aug ((f j).1 (var ())) = 0 := fun j => ((f j).2 _).trans (aug_var ())
  have hcomp : ∀ (g : AugHom (free k (Fin r)) D), (∀ j, g.1 (var j) = (f j).1 (var ())) →
      ∀ j x, g.1 ((inc j).1 x) = (f j).1 x := by
    intro g hg j x
    let c : AugHom (free k Unit) D := ⟨g.1.comp (inc j).1, fun y => (g.2 _).trans ((inc j).2 y)⟩
    have : c = f j := by
      refine free_ext _ _ fun s => ?_
      show g.1 ((inc j).1 (var s)) = _
      rw [inc, freeHom_var]
      exact hg j
    exact DFunLike.congr_fun (congrArg Subtype.val this) x
  refine ⟨freeHom D (fun j => (f j).1 (var ())) h0, hcomp _ fun j => freeHom_var _ _ _ j, fun g hg => ?_⟩
  refine free_ext _ _ fun j => ?_
  rw [freeHom_var, ← hg j (var ()), inc, freeHom_var]

end Free

lemma le_of_degree (n : ℕ) (N : ∀ A : AugAlg k, Submodule k A.carrier) (hN : IsNaturalSub N) (h : DegreeLE n N)
    (A : AugAlg k) : (augIdeal A ^ (n + 1)).restrictScalars k ≤ N A := by
  classical
  have hprod : ∀ a : Fin (n + 1) → A.carrier, (∀ j, a j ∈ augIdeal A) → ∏ j, a j ∈ N A := by
    intro a ha
    let p : Fin (n + 1) → AugHom (free k (Fin (n + 1))) (free k (Fin (n + 1))) := fun j =>
      freeHom _ (fun l => if l = j then 0 else var l) fun l => by
        split_ifs
        · exact map_zero _
        · exact aug_var l
    have hx := h (fun _ => free k Unit) (free k (Fin (n + 1))) inc (free_coproduct (n + 1)) p ?_ ?_ (∏ j, var j) ?_ ?_
    · have h1 := hN.2 _ _ (freeHom A a fun j => mem_aug.1 (ha j)) _ hx
      rw [map_prod, Finset.prod_congr rfl fun j _ => freeHom_var A a _ j] at h1
      exact h1
    · intro j x
      let c : AugHom (free k Unit) (free k (Fin (n + 1))) :=
        ⟨(p j).1.comp (inc j).1, fun y => ((p j).2 _).trans ((inc j).2 y)⟩
      let d : AugHom (free k Unit) (free k (Fin (n + 1))) :=
        ⟨(Algebra.ofId k _).comp (free k Unit).aug, fun y => AlgHom.commutes _ _⟩
      have : c = d := by
        refine free_ext _ _ fun s => ?_
        show (p j).1 ((inc j).1 (var s)) = algebraMap k _ ((free k Unit).aug (var s))
        rw [aug_var, map_zero, inc, freeHom_var]
        show (freeHom _ _ _).1 (var j) = 0
        rw [freeHom_var, if_pos rfl]
      exact DFunLike.congr_fun (congrArg Subtype.val this) x
    · intro j l x hl
      let c : AugHom (free k Unit) (free k (Fin (n + 1))) :=
        ⟨(p j).1.comp (inc l).1, fun y => ((p j).2 _).trans ((inc l).2 y)⟩
      have : c = inc l := by
        refine free_ext _ _ fun s => ?_
        show (p j).1 ((inc l).1 (var s)) = _
        rw [inc, freeHom_var]
        show (freeHom _ _ _).1 (var l) = _
        rw [freeHom_var, if_neg hl]
      exact DFunLike.congr_fun (congrArg Subtype.val this) x
    · refine mem_aug.2 ?_
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) (aug_var _)
    · intro j
      have : (p j).1 (∏ l, var l) = 0 := by
        rw [map_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        show (freeHom _ _ _).1 (var j) = 0
        rw [freeHom_var, if_pos rfl]
      rw [this]
      exact zero_mem _
  rw [Submodule.restrictScalars_pow (Nat.succ_ne_zero n), Submodule.pow_eq_span_pow_set, Submodule.span_le]
  intro y hy
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 hy
  rw [List.prod_ofFn]
  exact hprod _ fun j => (f j).2

lemma ker_factor (A : AugAlg k) (n : ℕ) (h : augIdeal A ^ (n + 2) ≤ augIdeal A ^ (n + 1)) :
    RingHom.ker (Ideal.Quotient.factor h) = (augIdeal A ^ (n + 1)).map (Ideal.Quotient.mk (augIdeal A ^ (n + 2))) := by
  ext x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · exact fun hy => Ideal.mem_map_of_mem _ hy
  · intro hy
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    have h1 := h (Ideal.Quotient.eq.1 hzy)
    have e : y = z - (z - y) := by ring
    rw [e]
    exact sub_mem hz h1

end OMA.P_mo_432633

open OMA.S_mo_432633 OMA.P_mo_432633 in
theorem OMA.solution : type_of% @OMA.S_mo_432633.main := by
  intro k _ n
  refine ⟨natural_pow n, fun N hN => ⟨le_of_degree n N hN, degree_of_le n N hN⟩, fun A => ⟨?_, ?_⟩⟩
  · rw [ker_factor, ← Ideal.map_pow, ← pow_mul, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact Ideal.pow_le_pow_right (by omega)
  · rw [ker_factor, ← Ideal.map_mul, ← pow_succ', Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
