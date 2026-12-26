import OMAStatements.S_arxiv_2106_00335

-- Reduction arxiv-2106.00335.R2 of Chasing maximal pro-p Galois groups via 1-cyclotomicity
-- Credit: @SirMacke
-- Source of section UniverseDescent: reductions/arxiv-2106.00335.R1.lean, Credit: @dynamicwebpaige
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Proved here: strong n-Massey vanishing for abelian G (any topology) with trivial orientation.

namespace OMA.R_arxiv_2106_00335_R2

open OMA.S_arxiv_2106_00335

section UniverseDescent

universe u

private lemma evalWord_inv {G : Type u} [Group G] {S : Finset G} (l : List (S ⊕ S)) :
    ((l.reverse.map (Sum.elim Sum.inr Sum.inl)).map
      (Sum.elim (fun s : S => (s : G)) (fun s : S => ((s : G))⁻¹))).prod =
    ((l.map (Sum.elim (fun s : S => (s : G)) (fun s : S => ((s : G))⁻¹))).prod)⁻¹ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev]
    rw [ih]
    cases a with
    | inl s => simp
    | inr s => simp

/-- Every topologically finitely generated Hausdorff group is `Small.{0}`: the subgroup generated
by a finite topologically generating set is countable and dense, so points are separated by the
collections of subsets of `ℕ` whose image closures contain them. -/
private lemma small_of_t2_isTopologicallyFG {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (hfg : IsTopologicallyFG G) : Small.{0} G := by
  obtain ⟨S, hS⟩ := hfg
  let evalWord : List (S ⊕ S) → G := fun l =>
    (l.map (Sum.elim (fun s : S => (s : G)) (fun s : S => ((s : G))⁻¹))).prod
  have hsub : (Subgroup.closure (S : Set G) : Set G) ⊆ Set.range evalWord := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      exact ⟨[Sum.inl ⟨x, hx⟩], by simp [evalWord]⟩
    | one =>
      exact ⟨[], by simp [evalWord]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨l₁, rfl⟩ := hx
      obtain ⟨l₂, rfl⟩ := hy
      exact ⟨l₁ ++ l₂, by simp [evalWord]⟩
    | inv x _ hx =>
      obtain ⟨l, rfl⟩ := hx
      exact ⟨l.reverse.map (Sum.elim Sum.inr Sum.inl), evalWord_inv l⟩
  have : Finite S := Finset.finite_toSet S
  have : Countable (List (S ⊕ S)) := inferInstance
  have : Nonempty (List (S ⊕ S)) := ⟨[]⟩
  obtain ⟨eN, heN⟩ := exists_surjective_nat (List (S ⊕ S))
  let f : ℕ → G := evalWord ∘ eN
  have hsub_f : (Subgroup.closure (S : Set G) : Set G) ⊆ Set.range f := by
    intro g hg
    obtain ⟨l, rfl⟩ := hsub hg
    obtain ⟨n, rfl⟩ := heN l
    exact ⟨n, rfl⟩
  have hf_dense : DenseRange f := by
    intro g
    have hg_top : g ∈ (Subgroup.closure (S : Set G)).topologicalClosure := by
      rw [hS]
      exact Subgroup.mem_top g
    exact closure_mono hsub_f hg_top
  let Φ : G → Set (Set ℕ) := fun x => {A : Set ℕ | x ∈ closure (f '' A)}
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    by_contra hne
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hne
    let A : Set ℕ := f ⁻¹' U
    have hAx : A ∈ Φ x := by
      change x ∈ closure (f '' A)
      rw [mem_closure_iff]
      intro W hWo hxW
      obtain ⟨n, hn⟩ := hf_dense.exists_mem_open (hUo.inter hWo) ⟨x, hxU, hxW⟩
      exact ⟨f n, hn.2, n, hn.1, rfl⟩
    have hAy : A ∈ Φ y := hxy ▸ hAx
    change y ∈ closure (f '' A) at hAy
    obtain ⟨w, hwV, ⟨n, hnA, rfl⟩⟩ := mem_closure_iff.mp hAy V hVo hyV
    exact Set.disjoint_left.mp hUV hnA hwV
  exact small_of_injective hΦ_inj

private lemma isProP_of_mulEquiv_homeomorph {p : ℕ} {G₀ : Type} {G : Type u}
    [Group G₀] [TopologicalSpace G₀] [Group G] [TopologicalSpace G]
    (φ : G₀ ≃* G) (he : G₀ ≃ₜ G) (hcoe : ∀ x, φ x = he x)
    (hprop : IsProP p G) : IsProP p G₀ := by
  intro N₀ hN₀_norm hN₀_open
  let N : Subgroup G := N₀.map φ.toMonoidHom
  have hN_norm : N.Normal := by
    constructor
    intro x hx g
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨g₀, rfl⟩ := φ.surjective g
    exact ⟨g₀ * x₀ * g₀⁻¹, hN₀_norm.conj_mem x₀ hx₀ g₀, by simp [map_mul, map_inv]⟩
  have hN_set : (N : Set G) = he '' (N₀ : Set G₀) := by
    ext g
    simp only [N, Subgroup.coe_map, MulEquiv.coe_toMonoidHom, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hcoe x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hcoe x⟩
  have hN_open : IsOpen (N : Set G) := hN_set ▸ he.isOpenMap _ hN₀_open
  have hP := hprop N hN_open
  let eQ : G₀ ⧸ N₀ ≃* G ⧸ N := QuotientGroup.congr N₀ N φ rfl
  intro q
  obtain ⟨k, hk⟩ := hP (eQ q)
  refine ⟨k, eQ.injective ?_⟩
  rw [map_pow, map_one]
  exact hk

private lemma isOneCyclotomic_of_mulEquiv_homeomorph {p : ℕ} [Fact p.Prime]
    {G₀ : Type} {G : Type u} [Group G₀] [TopologicalSpace G₀] [Group G] [TopologicalSpace G]
    (φ : G₀ ≃* G) (he : G₀ ≃ₜ G) (hcoe : ∀ x, φ x = he x)
    (θ : G →* ℤ_[p]ˣ) (hcyc : IsOneCyclotomic p θ) :
    IsOneCyclotomic p (θ.comp φ.toMonoidHom) := by
  intro H₀ hH₀_closed k hk χ₀ hχ₀_cont hχ₀_hom
  let H : Subgroup G := H₀.map φ.toMonoidHom
  have hH_set : (H : Set G) = he '' (H₀ : Set G₀) := by
    ext g
    simp only [H, Subgroup.coe_map, MulEquiv.coe_toMonoidHom, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hcoe x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hcoe x⟩
  have hH_closed : IsClosed (H : Set G) := hH_set ▸ he.isClosedMap _ hH₀_closed
  have hsymm_mem : ∀ x : H, φ.symm x.1 ∈ H₀ := by
    rintro ⟨g, x₀, hx₀, rfl⟩
    simpa using hx₀
  have hcoe_symm : ∀ g : G, φ.symm g = he.symm g := by
    intro g
    apply he.injective
    rw [he.apply_symm_apply, ← hcoe, φ.apply_symm_apply]
  let χ : H → ZMod p := fun x => χ₀ ⟨φ.symm x.1, hsymm_mem x⟩
  have hχ_cont : Continuous χ := by
    have hmap : Continuous (fun x : H => (⟨φ.symm x.1, hsymm_mem x⟩ : H₀)) := by
      refine Continuous.subtype_mk ?_ _
      have hfun : (fun x : H => φ.symm x.1) = fun x : H => he.symm x.1 :=
        funext fun x => hcoe_symm x.1
      rw [hfun]
      exact he.symm.continuous.comp continuous_subtype_val
    exact hχ₀_cont.comp hmap
  have hχ_hom : ∀ a b : H, χ (a * b) = χ a + χ b := by
    intro a b
    have hmul : (⟨φ.symm (a * b).1, hsymm_mem (a * b)⟩ : H₀) =
        ⟨φ.symm a.1, hsymm_mem a⟩ * ⟨φ.symm b.1, hsymm_mem b⟩ := by
      apply Subtype.ext
      exact map_mul φ.symm a.1 b.1
    change χ₀ ⟨φ.symm (a * b).1, hsymm_mem (a * b)⟩ = _
    rw [hmul]
    exact hχ₀_hom _ _
  obtain ⟨c, hc_cont, hc_coc, hc_red⟩ := hcyc H hH_closed k hk χ hχ_cont hχ_hom
  let fwd : H₀ → H := fun x => ⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩
  let c₀ : H₀ → ZMod (p ^ k) := fun x => c (fwd x)
  have hfwd_cont : Continuous fwd := by
    refine Continuous.subtype_mk ?_ _
    have hfun : (fun x : H₀ => φ x.1) = fun x : H₀ => he x.1 := funext fun x => hcoe x.1
    rw [hfun]
    exact he.continuous.comp continuous_subtype_val
  refine ⟨c₀, hc_cont.comp hfwd_cont, ?_, ?_⟩
  · intro a b
    have hfwd_mul : fwd (a * b) = fwd a * fwd b := by
      apply Subtype.ext
      exact map_mul φ a.1 b.1
    dsimp only [c₀]
    rw [hfwd_mul, hc_coc (fwd a) (fwd b)]
    rfl
  · intro a
    dsimp only [c₀]
    rw [hc_red (fwd a)]
    dsimp only [χ, fwd]
    congr 1
    apply Subtype.ext
    exact φ.symm_apply_apply a.1

private lemma isTopologicallyFG_of_mulEquiv_homeomorph {G₀ : Type} {G : Type u}
    [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (φ : G₀ ≃* G) (he : G₀ ≃ₜ G) (hcoe : ∀ x, φ x = he x)
    (hfg : IsTopologicallyFG G) : IsTopologicallyFG G₀ := by
  classical
  obtain ⟨S, hS⟩ := hfg
  have hcoe_symm : ∀ g : G, φ.symm g = he.symm g := by
    intro g
    apply he.injective
    rw [he.apply_symm_apply, ← hcoe, φ.apply_symm_apply]
  refine ⟨S.image φ.symm, ?_⟩
  ext x₀
  simp only [Subgroup.mem_top, iff_true]
  change x₀ ∈ closure (Subgroup.closure ((S.image φ.symm : Finset G₀) : Set G₀) : Set G₀)
  have hcl_eq : (Subgroup.closure ((S.image φ.symm : Finset G₀) : Set G₀) : Set G₀) =
      he.symm '' (Subgroup.closure (S : Set G) : Set G) := by
    have himg : ((S.image φ.symm : Finset G₀) : Set G₀) = φ.symm.toMonoidHom '' (S : Set G) := by
      ext y
      simp
    rw [himg, ← MonoidHom.map_closure]
    ext y
    simp only [Subgroup.coe_map, MulEquiv.coe_toMonoidHom, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, hg, (hcoe_symm g).symm⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, hg, hcoe_symm g⟩
  rw [hcl_eq, ← he.symm.image_closure]
  refine ⟨he x₀, ?_, he.symm_apply_apply x₀⟩
  change he x₀ ∈ (Subgroup.closure (S : Set G)).topologicalClosure
  rw [hS]
  exact Subgroup.mem_top (he x₀)

private lemma strongMasseyVanishing_of_mulEquiv_homeomorph {p n : ℕ}
    {G₀ : Type} {G : Type u} [Group G₀] [TopologicalSpace G₀] [Group G] [TopologicalSpace G]
    (φ : G₀ ≃* G) (he : G₀ ≃ₜ G) (hcoe : ∀ x, φ x = he x)
    (hsm : StrongMasseyVanishing p n G₀) : StrongMasseyVanishing p n G := by
  have hcoe_symm : ∀ g : G, φ.symm g = he.symm g := by
    intro g
    apply he.injective
    rw [he.apply_symm_apply, ← hcoe, φ.apply_symm_apply]
  intro α hα hcup
  let α₀ : Fin n → G₀ → ZMod p := fun i x => α i (φ x)
  have hα₀ : ∀ i, IsCharacter p (α₀ i) := by
    intro i
    refine ⟨?_, fun x y => by simp only [α₀, map_mul, (hα i).2]⟩
    have hfun : α₀ i = fun x => α i (he x) := funext fun x => congrArg (α i) (hcoe x)
    rw [hfun]
    exact (hα i).1.comp he.continuous
  have hcup₀ : ∀ i j : Fin n, j.val = i.val + 1 → CupProductVanishes p (α₀ i) (α₀ j) := by
    intro i j hij
    obtain ⟨f, hf_cont, hf_eq⟩ := hcup i j hij
    refine ⟨fun x => f (φ x), ?_, fun x y => by simp only [α₀, map_mul, hf_eq]⟩
    have hfun : (fun x => f (φ x)) = fun x => f (he x) := funext fun x => congrArg f (hcoe x)
    rw [hfun]
    exact hf_cont.comp he.continuous
  obtain ⟨ρ₀, hρ₀_cont, hρ₀_low, hρ₀_diag, hρ₀_sup⟩ := hsm α₀ hα₀ hcup₀
  refine ⟨ρ₀.comp φ.symm.toMonoidHom, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hfun : (fun g => (ρ₀.comp φ.symm.toMonoidHom) g i j) = fun g => ρ₀ (he.symm g) i j :=
      funext fun g => by simp [hcoe_symm g]
    rw [hfun]
    exact (hρ₀_cont i j).comp he.symm.continuous
  · intro g i j hji
    exact hρ₀_low (φ.symm g) i j hji
  · intro g i
    exact hρ₀_diag (φ.symm g) i
  · intro h g
    change ρ₀ (φ.symm g) h.castSucc h.succ = α h g
    rw [hρ₀_sup h (φ.symm g)]
    simp [α₀]

end UniverseDescent

section Abelian
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- The superdiagonal matrix with entries `l`. -/
private lemma supE_pow_ne (l : Fin n → ZMod p) (m : ℕ) (i j : Fin (n + 1))
    (h : ((Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p)) ^ m) i j ≠ 0) : (j : ℕ) = i + m := by
  induction m generalizing j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply] at h
    split_ifs at h with hij
    · subst hij; simp
    · exact absurd rfl h
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : ((Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p)) ^ m) i k ≠ 0 := left_ne_zero_of_mul hk
    have h2 : (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p)) k j ≠ 0 := right_ne_zero_of_mul hk
    have e1 := ih k h1
    have e2 : (j : ℕ) = k + 1 := by
      by_contra hc
      exact h2 (by simp [Matrix.of_apply, hc])
    omega

private lemma supE_pow_eq_zero (l : Fin n → ZMod p) (m : ℕ) (hm : n + 1 ≤ m) : (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p)) ^ m = 0 := by
  ext i j
  by_contra h
  have := supE_pow_ne l m i j h
  have := j.2
  simp only [Matrix.zero_apply] at *
  omega

section Tri
variable {R : Type} [CommRing R] {m : ℕ}

private lemma mul_upper {A B : Matrix (Fin m) (Fin m) R} (hA : (∀ i j, j < i → A i j = 0)) (hB : (∀ i j, j < i → B i j = 0)) :
    (∀ i j, j < i → (A * B) i j = 0) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge k i with h | h
  · rw [hA i k h, zero_mul]
  · rw [hB k j (lt_of_lt_of_le hij h), mul_zero]

private lemma mul_diag {A B : Matrix (Fin m) (Fin m) R} (hA : (∀ i j, j < i → A i j = 0)) (hB : (∀ i j, j < i → B i j = 0)) (i : Fin m) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hA i k h, zero_mul]
    · rw [hB k i h, mul_zero]
  · simp

private lemma mul_super {A B : Matrix (Fin m) (Fin m) R} (hA : (∀ i j, j < i → A i j = 0)) (hB : (∀ i j, j < i → B i j = 0)) (i j : Fin m)
    (hij : (j : ℕ) = i + 1) : (A * B) i j = A i i * B i j + A i j * B j j := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  rw [Matrix.mul_apply, Finset.sum_eq_add i j hne]
  · intro k _ hk
    rcases lt_or_ge k i with h | h
    · rw [hA i k h, zero_mul]
    · have : j < k := by
        have h1 : k ≠ i := hk.1
        have h2 : k ≠ j := hk.2
        have h3 : (i : ℕ) < k := lt_of_le_of_ne h (fun e => h1 (Fin.ext e.symm))
        have h4 : (k : ℕ) ≠ j := fun e => h2 (Fin.ext e)
        show (j : ℕ) < k
        omega
      rw [hB k j this, mul_zero]
  · simp
  · simp

end Tri

private lemma one_add_supE_pow_period (l : Fin n → ZMod p) (K : ℕ) (hK : n + 1 ≤ p ^ K) :
    (1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ (p ^ K) = 1 := by
  have : CharP (Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) p := inferInstance
  rw [add_pow_char_pow_of_commute (p := p) (n := K) (Commute.one_left ((Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p)))), one_pow, supE_pow_eq_zero l _ hK, add_zero]

private lemma upper_one_add_supE (l : Fin n → ZMod p) : (∀ i j, j < i → (1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) i j = 0) := by
  intro i j hij
  have h1 : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
  have h2 : ¬ (j : ℕ) = i + 1 := by have : (j : ℕ) < i := hij; omega
  simp [Matrix.of_apply, Matrix.one_apply, h1, h2]

private lemma pow_props (l : Fin n → ZMod p) (x : ℕ) :
    (∀ i j, j < i → ((1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ x) i j = 0) ∧ (∀ i, ((1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ x) i i = 1) ∧
      ∀ (h : Fin n), ((1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ x) h.castSucc h.succ = (x : ZMod p) * l h := by
  induction x with
  | zero =>
    refine ⟨fun i j hij => ?_, fun i => by simp, fun h => ?_⟩
    · have : i ≠ j := fun e => by rw [e] at hij; exact lt_irrefl _ hij
      simp [Matrix.one_apply, this]
    · have : h.castSucc ≠ h.succ := Fin.castSucc_lt_succ.ne
      simp [Matrix.one_apply, this]
  | succ x ih =>
    obtain ⟨hU, hD, hS⟩ := ih
    have hU1 := upper_one_add_supE l
    refine ⟨?_, fun i => ?_, fun h => ?_⟩
    · rw [pow_succ]; exact mul_upper hU hU1
    · rw [pow_succ, mul_diag hU hU1, hD]
      have : ¬ ((i : ℕ) = i + 1) := by omega
      simp [Matrix.of_apply, this]
    · rw [pow_succ, mul_super hU hU1 _ _ (by simp), hD, hS]
      have h3 : ¬ ((h.succ : ℕ) = h.succ + 1) := by omega
      have h4 : h.castSucc ≠ h.succ := Fin.castSucc_lt_succ.ne
      simp [Matrix.of_apply, Matrix.one_apply, h3, h4]
      push_cast; ring

/-- Massey vanishing along a line: `α_h = l_h * x mod p` for an additive continuous
`x : G → ZMod (p ^ K)` with `n + 1 ≤ p ^ K`. -/
private lemma massey_of_line {G : Type} [Group G] [TopologicalSpace G] (K : ℕ) (hK : n + 1 ≤ p ^ K)
    (x : G → ZMod (p ^ K)) (hxc : Continuous x) (hxa : ∀ a b, x (a * b) = x a + x b)
    (l : Fin n → ZMod p) :
    MasseyProductVanishes p n (fun h g => l h * ((x g).val : ZMod p)) := by
  have hK0 : NeZero (p ^ K) := ⟨by have := (Fact.out : p.Prime).pos; positivity⟩
  have hper := one_add_supE_pow_period l K hK
  have hpow : ∀ a b : ℕ, (1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ ((a + b) % p ^ K) = (1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ a * (1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ b := by
    intro a b
    rw [← pow_add]
    conv_rhs => rw [← Nat.mod_add_div (a + b) (p ^ K), pow_add, pow_mul, hper, one_pow, mul_one]
  let ρ : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p) :=
    { toFun := fun g => (1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ (x g).val
      map_one' := by
        have h1 : x 1 = 0 := by
          have h2 := hxa 1 1
          simp only [mul_one] at h2
          exact left_eq_add.mp h2
        simp [h1]
      map_mul' := by
        intro a b
        show (1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ (x (a * b)).val = _
        rw [hxa, ZMod.val_add, hpow] }
  refine ⟨ρ, fun i j => ?_, fun g i j hij => (pow_props l _).1 i j hij,
    fun g i => (pow_props l _).2.1 i, fun h g => ?_⟩
  · exact (continuous_of_discreteTopology
      (f := fun y : ZMod (p ^ K) => ((1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ y.val) i j)).comp hxc
  · show ((1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ (x g).val) h.castSucc h.succ = _
    rw [(pow_props l _).2.2 h, mul_comm]




/-- In an abelian group a vanishing cup product forces `α ∧ β = 0`. -/
private lemma cup_symm {p : ℕ} {G : Type} [Group G] [TopologicalSpace G] (hab : ∀ g h : G, g * h = h * g)
    {α β : G → ZMod p} (hc : CupProductVanishes p α β) (g h : G) : α g * β h = α h * β g := by
  obtain ⟨f, _, hf⟩ := hc
  rw [hf g h, hf h g, hab g h]
  ring

/-- Two characters with `α ∧ β = 0` and `α ≠ 0` are proportional. -/
private lemma prop_of_wedge {p : ℕ} [Fact p.Prime] {G : Type} {α β : G → ZMod p}
    (hw : ∀ g h, α g * β h = α h * β g) (g₀ : G) (hg₀ : α g₀ ≠ 0) :
    ∀ h, β h = (β g₀ / α g₀) * α h := by
  intro h
  have := hw g₀ h
  field_simp
  linear_combination this


section Split
variable {G : Type} [Group G] [TopologicalSpace G] {a b n : ℕ} (hn : n + 1 = (a + 1) + (b + 1))

private lemma eqv_symm_lt (i : Fin (n + 1)) (hi : (i : ℕ) < a + 1) :
    (finSumFinEquiv.trans (finCongr hn.symm)).symm i = Sum.inl ⟨i, hi⟩ := by
  apply (finSumFinEquiv.trans (finCongr hn.symm)).injective
  rw [Equiv.apply_symm_apply]
  ext; simp

private lemma eqv_symm_ge (i : Fin (n + 1)) (hi : a + 1 ≤ (i : ℕ)) :
    (finSumFinEquiv.trans (finCongr hn.symm)).symm i = Sum.inr ⟨i - (a + 1), by have := i.2; omega⟩ := by
  apply (finSumFinEquiv.trans (finCongr hn.symm)).injective
  rw [Equiv.apply_symm_apply]
  ext; simp; omega

private lemma massey_split (α₁ : Fin a → G → ZMod p) (α₂ : Fin b → G → ZMod p) (α : Fin n → G → ZMod p)
    (h₁ : MasseyProductVanishes p a α₁) (h₂ : MasseyProductVanishes p b α₂)
    (hlt : ∀ h : Fin n, ∀ hh : (h : ℕ) < a, α h = α₁ ⟨h, hh⟩)
    (heq : ∀ h : Fin n, (h : ℕ) = a → α h = 0)
    (hgt : ∀ h : Fin n, ∀ hh : a < (h : ℕ), α h = α₂ ⟨h - (a + 1), by have := h.2; omega⟩) :
    MasseyProductVanishes p n α := by
  obtain ⟨ρ₁, c₁, l₁, d₁, s₁⟩ := h₁
  obtain ⟨ρ₂, c₂, l₂, d₂, s₂⟩ := h₂
  let E := Matrix.reindexAlgEquiv (ZMod p) (ZMod p) (finSumFinEquiv.trans (finCongr hn.symm))
  have hE : ∀ (M : Matrix (Fin (a + 1) ⊕ Fin (b + 1)) (Fin (a + 1) ⊕ Fin (b + 1)) (ZMod p)) i j,
      E M i j = M ((finSumFinEquiv.trans (finCongr hn.symm)).symm i) ((finSumFinEquiv.trans (finCongr hn.symm)).symm j) := by
    intro M i j; simp [E, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
  let ρ : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p) :=
    { toFun := fun g => E (Matrix.fromBlocks (ρ₁ g) 0 0 (ρ₂ g))
      map_one' := by simp [Matrix.fromBlocks_one]
      map_mul' := by
        intro x y
        rw [← map_mul, Matrix.fromBlocks_multiply]
        simp }
  have hρ : ∀ g i j, ρ g i j =
      Matrix.fromBlocks (ρ₁ g) 0 0 (ρ₂ g) ((finSumFinEquiv.trans (finCongr hn.symm)).symm i) ((finSumFinEquiv.trans (finCongr hn.symm)).symm j) := fun g i j => hE _ i j
  refine ⟨ρ, fun i j => ?_, fun g i j hij => ?_, fun g i => ?_, fun h g => ?_⟩
  · simp only [hρ]
    rcases ((finSumFinEquiv.trans (finCongr hn.symm)).symm i) with i' | i' <;> rcases ((finSumFinEquiv.trans (finCongr hn.symm)).symm j) with j' | j'
    · exact c₁ i' j'
    · exact continuous_const
    · exact continuous_const
    · exact c₂ i' j'
  · rw [hρ]
    rcases lt_or_ge (i : ℕ) (a + 1) with hi | hi <;> rcases lt_or_ge (j : ℕ) (a + 1) with hj | hj
    · rw [eqv_symm_lt hn i hi, eqv_symm_lt hn j hj]
      exact l₁ g _ _ (by show (j : ℕ) < i; exact hij)
    · rw [eqv_symm_lt hn i hi, eqv_symm_ge hn j hj]; rfl
    · rw [eqv_symm_ge hn i hi, eqv_symm_lt hn j hj]; rfl
    · rw [eqv_symm_ge hn i hi, eqv_symm_ge hn j hj]
      exact l₂ g _ _ (by show (j : ℕ) - (a + 1) < i - (a + 1); have : (j : ℕ) < i := hij; omega)
  · rw [hρ]
    rcases lt_or_ge (i : ℕ) (a + 1) with hi | hi
    · rw [eqv_symm_lt hn i hi]; exact d₁ g _
    · rw [eqv_symm_ge hn i hi]; exact d₂ g _
  · rw [hρ]
    rcases lt_trichotomy (h : ℕ) a with hh | hh | hh
    · rw [eqv_symm_lt hn _ (by simp; omega), eqv_symm_lt hn _ (by simp; omega), hlt h hh]
      have := s₁ ⟨h, hh⟩ g
      simpa using this
    · rw [eqv_symm_lt hn _ (by simp; omega), eqv_symm_ge hn _ (by simp; omega), heq h hh]
      rfl
    · rw [eqv_symm_ge hn _ (by simp; omega), eqv_symm_ge hn _ (by simp; omega), hgt h hh]
      have := s₂ ⟨h - (a + 1), by have := h.2; omega⟩ g
      rw [Matrix.fromBlocks_apply₂₂, ← this]
      have e1 : (⟨(h.castSucc : ℕ) - (a + 1), by simp; omega⟩ : Fin (b + 1)) =
          (⟨(h : ℕ) - (a + 1), by have := h.2; omega⟩ : Fin b).castSucc := by
        apply Fin.ext; simp
      have e2 : (⟨(h.succ : ℕ) - (a + 1), by simp; omega⟩ : Fin (b + 1)) =
          (⟨(h : ℕ) - (a + 1), by have := h.2; omega⟩ : Fin b).succ := by
        apply Fin.ext; simp; omega
      rw [e1, e2]

end Split


section Assemble
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]

private lemma massey_trivial_len0 (α : Fin 0 → G → ZMod p) : MasseyProductVanishes p 0 α :=
  ⟨1, fun _ _ => continuous_const, fun g i j h => by
    have := i.2; have := j.2; exfalso; omega, fun g i => by simp, fun h => h.elim0⟩

private lemma massey_congr {n : ℕ} {α β : Fin n → G → ZMod p} (h : ∀ i g, α i g = β i g)
    (hα : MasseyProductVanishes p n α) : MasseyProductVanishes p n β := by
  obtain ⟨ρ, c, l, d, s⟩ := hα
  exact ⟨ρ, c, l, d, fun i g => (s i g).trans (h i g)⟩

/-- The abelian case when every character lifts additively to `ZMod (p ^ K)`. -/
private lemma massey_abelian (hab : ∀ g h : G, g * h = h * g) (K : ℕ)
    (lift : ∀ χ : G → ZMod p, IsCharacter p χ → ∃ x : G → ZMod (p ^ K), Continuous x ∧
      (∀ a b, x (a * b) = x a + x b) ∧ ∀ a, ((x a).val : ZMod p) = χ a) :
    ∀ n : ℕ, n + 1 ≤ p ^ K → ∀ α : Fin n → G → ZMod p, (∀ i, IsCharacter p (α i)) →
      (∀ i j : Fin n, j.val = i.val + 1 → CupProductVanishes p (α i) (α j)) →
      MasseyProductVanishes p n α := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hK α hα hcup
  by_cases hz : ∃ i : Fin n, ∀ g, α i g = 0
  · obtain ⟨i, hi⟩ := hz
    have hn : n + 1 = ((i : ℕ) + 1) + ((n - 1 - i) + 1) := by have := i.2; omega
    refine massey_split (a := i) (b := n - 1 - i) hn
      (fun h => α ⟨h, by have := h.2; have := i.2; omega⟩)
      (fun h => α ⟨h + (i + 1), by have := h.2; have := i.2; omega⟩) α ?_ ?_ ?_ ?_ ?_
    · refine ih i i.2 (by omega) _ (fun h => hα _) fun h j hj => hcup _ _ hj
    · refine ih (n - 1 - i) (by have := i.2; omega) (by have := i.2; omega) _ (fun h => hα _)
        fun h j hj => hcup _ _ (by simp; omega)
    · intro h hh; rfl
    · intro h hh; funext g
      rw [show h = i from Fin.ext hh]; exact hi g
    · intro h hh
      congr 1; apply Fin.ext; simp; omega
  · push Not at hz
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; exact massey_trivial_len0 α
    let i₀ : Fin n := ⟨0, hpos⟩
    obtain ⟨g₀, hg₀⟩ := hz i₀
    -- every α i is a nonzero multiple of α i₀
    have hmul : ∀ k : ℕ, ∀ hk : k < n, ∃ c : ZMod p, ∀ g, α ⟨k, hk⟩ g = c * α i₀ g := by
      intro k
      induction k with
      | zero => intro hk; exact ⟨1, fun g => by simp [i₀]⟩
      | succ k ihk =>
        intro hk
        obtain ⟨c, hc⟩ := ihk (by omega)
        obtain ⟨g₁, hg₁⟩ := hz ⟨k, by omega⟩
        have hw := cup_symm hab (hcup ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl)
        have hp := prop_of_wedge hw g₁ hg₁
        refine ⟨(α ⟨k + 1, hk⟩ g₁ / α ⟨k, by omega⟩ g₁) * c, fun g => ?_⟩
        rw [hp g, hc g]; ring
    choose c hc using hmul
    obtain ⟨x, hxc, hxa, hxv⟩ := lift (α i₀) (hα i₀)
    refine massey_congr (fun h g => ?_) (massey_of_line K hK x hxc hxa (fun h => c h h.2))
    show c h h.2 * ((x g).val : ZMod p) = α h g
    rw [hxv g, ← hc h h.2 g]

end Assemble


section Trivial
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]




/-- The abelian step H1 when the orientation is trivial. -/
private theorem abelian_trivial_orientation (hab : ∀ g h : G, g * h = h * g) (θ : G →* ℤ_[p]ˣ)
    (hθ : ∀ g, θ g = 1) (hcyc : IsOneCyclotomic p θ) (n : ℕ) : StrongMasseyVanishing p n G := by
  intro α hα hcup
  have hp := (Fact.out : p.Prime).two_le
  have hK : n + 1 ≤ p ^ (n + 1) := by
    apply le_of_lt
    calc n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      _ ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp _
  refine massey_abelian hab (n + 1) ?_ n hK α hα hcup
  intro χ hχ
  obtain ⟨c, hcc, hca, hcv⟩ := hcyc ⊤ isClosed_univ (n + 1) (by omega) (fun a => χ a.1)
    (hχ.1.comp continuous_subtype_val) (fun a b => hχ.2 a.1 b.1)
  refine ⟨fun g => c ⟨g, Subgroup.mem_top g⟩, hcc.comp (continuous_id.subtype_mk _),
    fun a b => ?_, fun a => hcv _⟩
  have := hca ⟨a, Subgroup.mem_top a⟩ ⟨b, Subgroup.mem_top b⟩
  rw [hθ a, Units.val_one, map_one, one_mul] at this
  exact this

end Trivial


end Abelian

/-- Abelian groups with a nontrivial orientation (the trivial orientation is proved above). -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G],
    (∀ g h : G, g * h = h * g) →
      ∀ θ : G →* ℤ_[p]ˣ, (¬ ∀ g, θ g = 1) → IsTorsionFreeOrientation p θ →
        IsOneCyclotomic p θ →
          ∀ n : ℕ, 3 ≤ n → StrongMasseyVanishing p n G

/-- Non-abelian regime, all hypotheses of Conjecture 1.5 kept. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G],
    (¬ ∀ g h : G, g * h = h * g) →
      IsProP p G → ∀ θ : G →* ℤ_[p]ˣ, IsTorsionFreeOrientation p θ →
        IsOneCyclotomic p θ → IsTopologicallyFG G →
          ∀ n : ℕ, 3 ≤ n → StrongMasseyVanishing p n G

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2106_00335.main := by
  intro h1 h2 p _ G _ _ _ _ _ _ hprop θ htf hcyc hfg n hn
  have : Small.{0} G := small_of_t2_isTopologicallyFG hfg
  let e : Shrink.{0} G ≃ G := (equivShrink G).symm
  let : Group (Shrink.{0} G) := e.group
  let : TopologicalSpace (Shrink.{0} G) := TopologicalSpace.induced e inferInstance
  let he : Shrink.{0} G ≃ₜ G := e.toHomeomorphOfIsInducing ⟨rfl⟩
  let φ : Shrink.{0} G ≃* G :=
    { toEquiv := e
      map_mul' := fun x y => e.apply_symm_apply (e x * e y) }
  have hcoe : ∀ x : Shrink.{0} G, φ x = he x := fun _ => rfl
  have hinv : ∀ x : Shrink.{0} G, he x⁻¹ = (he x)⁻¹ := fun x => e.apply_symm_apply (e x)⁻¹
  have : IsTopologicalGroup (Shrink.{0} G) :=
    { continuous_mul := by
        rw [he.isInducing.continuous_iff]
        have hcomp : (⇑he ∘ fun q : Shrink.{0} G × Shrink.{0} G => q.1 * q.2) =
            fun q => he q.1 * he q.2 := funext fun q => φ.map_mul q.1 q.2
        rw [hcomp]
        exact (he.continuous.comp continuous_fst).mul (he.continuous.comp continuous_snd)
      continuous_inv := by
        rw [he.isInducing.continuous_iff]
        have hcomp : (⇑he ∘ fun x : Shrink.{0} G => x⁻¹) = fun x => (he x)⁻¹ := funext hinv
        rw [hcomp]
        exact he.continuous.inv }
  have : CompactSpace (Shrink.{0} G) := he.symm.compactSpace
  have : T2Space (Shrink.{0} G) := he.isEmbedding.t2Space
  have : TotallyDisconnectedSpace (Shrink.{0} G) := by
    constructor
    intro s _ hs
    have hs' : IsPreconnected (he '' s) := hs.image he he.continuous.continuousOn
    have hsub : (he '' s).Subsingleton :=
      TotallyDisconnectedSpace.isTotallyDisconnected_univ (he '' s) (Set.subset_univ _) hs'
    intro x hx y hy
    exact he.injective (hsub ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
  let θ₀ : Shrink.{0} G →* ℤ_[p]ˣ := θ.comp φ.toMonoidHom
  have htf₀ : IsTorsionFreeOrientation p θ₀ := by
    refine ⟨?_, fun g => htf.2.1 (φ g), fun hp2 g => htf.2.2 hp2 (φ g)⟩
    have hfun : (θ₀ : Shrink.{0} G → ℤ_[p]ˣ) = fun x => θ (he x) :=
      funext fun x => congrArg θ (hcoe x)
    rw [hfun]
    exact htf.1.comp he.continuous
  have hcyc₀ : IsOneCyclotomic p θ₀ := isOneCyclotomic_of_mulEquiv_homeomorph φ he hcoe θ hcyc
  have hprop₀ : IsProP p (Shrink.{0} G) := isProP_of_mulEquiv_homeomorph φ he hcoe hprop
  have hfg₀ : IsTopologicallyFG (Shrink.{0} G) :=
    isTopologicallyFG_of_mulEquiv_homeomorph φ he hcoe hfg
  have hsm₀ : StrongMasseyVanishing p n (Shrink.{0} G) := by
    by_cases hab : ∀ g h : Shrink.{0} G, g * h = h * g
    · by_cases hθ : ∀ g, θ₀ g = 1
      · exact abelian_trivial_orientation hab θ₀ hθ hcyc₀ n
      · exact h1 p (Shrink.{0} G) hab θ₀ hθ htf₀ hcyc₀ n hn
    · exact h2 p (Shrink.{0} G) hab hprop₀ θ₀ htf₀ hcyc₀ hfg₀ n hn
  exact strongMasseyVanishing_of_mulEquiv_homeomorph φ he hcoe hsm₀

end OMA.R_arxiv_2106_00335_R2
