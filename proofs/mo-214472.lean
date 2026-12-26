import OMAStatements.S_mo_214472

open OMA.S_mo_214472

universe u

private theorem transport {R : Type u} [CommRing R] {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (k : ℕ) (e : M ≃ₗ[R] N) (h : IsKthSyzygy R k N) : IsKthSyzygy R k M := by
  cases k with
  | zero =>
    letI : Module.Finite R N := h
    exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  | succ k =>
    obtain ⟨r, f, hf, hc⟩ := h
    refine ⟨r, f.comp e.toLinearMap, hf.comp e.injective, ?_⟩
    rwa [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

private theorem lower {R : Type u} [CommRing R] [IsNoetherianRing R] (k : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module R M],
      IsKthSyzygy R (k+1) M → IsKthSyzygy R k M := by
  induction k with
  | zero =>
    intro M _ _ h
    obtain ⟨r, f, hf, _⟩ := h
    exact Module.Finite.of_injective f hf
  | succ k ih =>
    intro M _ _ h
    obtain ⟨r, f, hf, hq⟩ := h
    exact ⟨r, f, hf, ih _ hq⟩

private theorem torsion {R : Type u} [CommRing R] [IsDomain R] {M : Type u}
    [AddCommGroup M] [Module R M] (h : IsKthSyzygy R 1 M)
    (a : R) (m : M) (ha : a ≠ 0) (hm : a • m = 0) : m = 0 := by
  obtain ⟨r, f, hf, _⟩ := h
  apply hf
  rw [map_zero]
  have hh : a • f m = 0 := by rw [← map_smul, hm, map_zero]
  ext i
  exact (mul_eq_zero.mp (congrFun hh i)).resolve_left ha

private theorem freeSyzygy (R : Type u) [CommRing R] (k : ℕ) :
    ∀ n : ℕ, IsKthSyzygy R k (Fin n → R) := by
  induction k with
  | zero => intro n; exact inferInstanceAs (Module.Finite R (Fin n → R))
  | succ k ih =>
    intro n
    refine ⟨n, LinearMap.id, fun _ _ h => h, ?_⟩
    haveI : Subsingleton ((Fin n → R) ⧸ LinearMap.range (LinearMap.id : (Fin n → R) →ₗ[R] _)) := by
      rw [LinearMap.range_id]
      infer_instance
    exact transport k (LinearEquiv.ofSubsingleton _ _) (ih 0)

private theorem productSyzygy (R : Type u) [CommRing R] (k : ℕ) :
    ∀ (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],
      IsKthSyzygy R k M → IsKthSyzygy R k N → IsKthSyzygy R k (M × N) := by
  induction k with
  | zero =>
    intro M N _ _ _ _ hM hN
    letI : Module.Finite R M := hM
    letI : Module.Finite R N := hN
    exact inferInstanceAs (Module.Finite R (M × N))
  | succ k ih =>
    intro M N _ _ _ _ hM hN
    obtain ⟨r, f, hf, hqf⟩ := hM
    obtain ⟨s, g, hg, hqg⟩ := hN
    let e : (Fin (r+s) → R) ≃ₗ[R] (Fin r → R) × (Fin s → R) :=
      LinearEquiv.piCongrLeft R (fun _ => R) finSumFinEquiv |>.symm.trans
        (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin s) R R)
    let F := e.symm.toLinearMap.comp (f.prodMap g)
    refine ⟨r+s, F, e.symm.injective.comp ?_, ?_⟩
    · intro x y h
      exact Prod.ext (hf (congrArg Prod.fst h)) (hg (congrArg Prod.snd h))
    · let Q := (Submodule.mkQ (LinearMap.range f)).prodMap (Submodule.mkQ (LinearMap.range g))
      let q := Q.comp e.toLinearMap
      have hsurj : Function.Surjective q := by
        rintro ⟨a,b⟩
        obtain ⟨x,hx⟩ := (LinearMap.range f).mkQ_surjective a
        obtain ⟨y,hy⟩ := (LinearMap.range g).mkQ_surjective b
        exact ⟨e.symm (x,y), by simp [q, Q, hx, hy]⟩
      have hker : LinearMap.range F = LinearMap.ker q := by
        ext x
        constructor
        · rintro ⟨⟨m,n⟩,rfl⟩
          simp [F, q, Q, Submodule.Quotient.mk_eq_zero]
        · intro hx
          have hp : Q (e x) = 0 := hx
          have hx₁ := congrArg Prod.fst hp
          have hx₂ := congrArg Prod.snd hp
          change Submodule.Quotient.mk (e x).1 = 0 at hx₁
          change Submodule.Quotient.mk (e x).2 = 0 at hx₂
          obtain ⟨m,hm⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx₁
          obtain ⟨n,hn⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx₂
          exact ⟨(m,n), e.injective (by simp [F, hm, hn])⟩
      rw [hker]
      exact transport k (q.quotKerEquivOfSurjective hsurj) (ih _ _ hqf hqg)

theorem OMA.solution : type_of% @OMA.S_mo_214472.main := by
  refine ⟨fun R _ _ k => lower (R := R) k, fun R _ _ M _ _ h => torsion h,
    freeSyzygy, productSyzygy, ?_⟩
  intro h
  have hzero := torsion h (2 : ℤ) (1 : ZMod 2) (by decide) (by decide)
  exact one_ne_zero hzero
