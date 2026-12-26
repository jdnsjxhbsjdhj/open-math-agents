import OMAStatements.S_mo_510132

open OMA.S_mo_510132
open CategoryTheory Opposite Simplicial

section moore
variable (G : SimplicialObject GrpCat.{0})

/-- faces as group homomorphisms -/
abbrev D {n : ℕ} (i : Fin (n + 2)) : G _⦋n + 1⦌ →* G _⦋n⦌ := (G.δ i).hom
abbrev Sg {n : ℕ} (i : Fin (n + 1)) : G _⦋n⦌ →* G _⦋n + 1⦌ := (G.σ i).hom

lemma dd {n : ℕ} {i j : Fin (n + 2)} (H : i ≤ j) (y : G _⦋n + 2⦌) :
    D G i (D G j.succ y) = D G j (D G i.castSucc y) :=
  congrArg (fun f => GrpCat.Hom.hom f y) (G.δ_comp_δ H)

lemma ds_le {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : i ≤ j.castSucc) (y : G _⦋n + 1⦌) :
    D G i.castSucc (Sg G j.succ y) = Sg G j (D G i y) :=
  congrArg (fun f => GrpCat.Hom.hom f y) (G.δ_comp_σ_of_le H)

lemma ds_gt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : j.castSucc < i) (y : G _⦋n + 1⦌) :
    D G i.succ (Sg G j.castSucc y) = Sg G j (D G i y) :=
  congrArg (fun f => GrpCat.Hom.hom f y) (G.δ_comp_σ_of_gt H)

lemma ds_self {n : ℕ} (i : Fin (n + 1)) (y : G _⦋n⦌) : D G i.castSucc (Sg G i y) = y :=
  congrArg (fun f => GrpCat.Hom.hom f y) (G.δ_comp_σ_self (i := i))

lemma ds_succ {n : ℕ} (i : Fin (n + 1)) (y : G _⦋n⦌) : D G i.succ (Sg G i y) = y :=
  congrArg (fun f => GrpCat.Hom.hom f y) (G.δ_comp_σ_succ (i := i))

variable {G}

/-- Compatible families of faces away from k. -/
def Cpt {n : ℕ} (k : Fin (n + 3)) (x : Fin (n + 3) → G _⦋n + 1⦌) : Prop :=
  ∀ a b : Fin (n + 2), a ≤ b → a.castSucc ≠ k → b.succ ≠ k →
    D G a (x b.succ) = D G b (x a.castSucc)

lemma moore1 {n : ℕ} (k : Fin (n + 3)) (x : Fin (n + 3) → G _⦋n + 1⦌) (hx : Cpt k x) :
    ∀ t : ℕ, t ≤ k.val → ∃ y : G _⦋n + 2⦌, ∀ i : Fin (n + 3), i.val < t → D G i y = x i := by
  intro t
  induction t with
  | zero => intro _; exact ⟨1, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ t ih =>
    intro ht
    obtain ⟨y, hy⟩ := ih (by omega)
    have htn : t < n + 2 := by have := k.2; omega
    let r : Fin (n + 2) := ⟨t, htn⟩
    refine ⟨y * Sg G r ((D G r.castSucc y)⁻¹ * x r.castSucc), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · obtain ⟨a, rfl⟩ : ∃ a : Fin (n + 2), i = a.castSucc := ⟨⟨i.val, by omega⟩, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : Fin (n + 1), r = b.succ := by
        refine ⟨⟨t - 1, by simp at h; omega⟩, ?_⟩
        apply Fin.ext; simp at h; simp [r]; omega
      have hab : a ≤ b.castSucc := by
        have := congrArg Fin.val hb
        simp [r] at this h
        rw [Fin.le_def]; simp; omega
      have e : r.castSucc = b.castSucc.succ := by rw [hb]; rfl
      rw [map_mul, hy _ h, hb, ds_le G hab, ← hb, map_mul, map_inv, e, dd G hab, hy _ h,
        hx a b.castSucc hab (by intro h'; rw [← h'] at ht; simp at h ht; omega)
          (by intro h'; rw [← e] at h'; rw [← h'] at ht; simp [r] at ht), inv_mul_cancel, map_one,
        mul_one]
    · have : i = r.castSucc := Fin.ext h
      subst this
      rw [map_mul, ds_self, mul_inv_cancel_left]

lemma moore2 {n : ℕ} (k : Fin (n + 3)) (x : Fin (n + 3) → G _⦋n + 1⦌) (hx : Cpt k x) :
    ∀ t : ℕ, t + k.val ≤ n + 2 → ∃ y : G _⦋n + 2⦌, ∀ i : Fin (n + 3),
      (i.val < k.val ∨ n + 2 < i.val + t) → D G i y = x i := by
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨y, hy⟩ := moore1 k x hx k.val le_rfl
    exact ⟨y, fun i hi => hy i (by have := i.2; omega)⟩
  | succ t ih =>
    intro ht
    obtain ⟨y, hy⟩ := ih (by omega)
    -- the new face has index n + 2 - t, which is q + 1
    let q : Fin (n + 2) := ⟨n + 1 - t, by omega⟩
    have hqv : q.val = n + 1 - t := rfl
    refine ⟨y * Sg G q ((D G q.succ y)⁻¹ * x q.succ), fun i hi => ?_⟩
    have hqk : q.succ ≠ k := by
      intro h; rw [← h] at ht; simp [q] at ht; omega
    by_cases h1 : i.val < k.val
    · obtain ⟨a, rfl⟩ : ∃ a : Fin (n + 2), i = a.castSucc := ⟨⟨i.val, by omega⟩, rfl⟩
      simp only [Fin.val_castSucc] at h1
      obtain ⟨b, hb⟩ : ∃ b : Fin (n + 1), q = b.succ := by
        refine ⟨⟨n - t, by omega⟩, ?_⟩
        apply Fin.ext; simp [q]; omega
      have hab : a ≤ b.castSucc := by
        have := congrArg Fin.val hb
        simp only [Fin.val_succ] at this
        rw [Fin.le_def]; simp only [Fin.val_castSucc]; omega
      have haq : a ≤ q := by rw [Fin.le_def]; omega
      have hz : D G a ((D G q.succ y)⁻¹ * x q.succ) = 1 := by
        rw [map_mul, map_inv, dd G haq, hy a.castSucc (Or.inl h1),
          hx a q haq (by intro h'; rw [← h'] at h1; simp at h1) hqk, inv_mul_cancel]
      rw [map_mul, hy _ (Or.inl h1)]
      generalize (D G q.succ y)⁻¹ * x q.succ = z at hz ⊢
      rw [hb, ds_le G hab, hz, map_one, mul_one]
    · have h2 : n + 2 < i.val + (t + 1) := hi.resolve_left h1
      by_cases h3 : i = q.succ
      · subst h3
        rw [map_mul, ds_succ, mul_inv_cancel_left]
      · have h4 : n + 2 < i.val + t := by
          have : i.val ≠ q.val + 1 := fun h => h3 (Fin.ext (by simpa using h))
          omega
        obtain ⟨c, rfl⟩ : ∃ c : Fin (n + 2), i = c.succ :=
          ⟨⟨i.val - 1, by have := i.2; omega⟩, Fin.ext (by simp; omega)⟩
        simp only [Fin.val_succ] at h4 h1
        obtain ⟨b, hb⟩ : ∃ b : Fin (n + 1), q = b.castSucc :=
          ⟨⟨q.val, by have := c.2; omega⟩, rfl⟩
        have hbc : b.castSucc < c := by rw [← hb, Fin.lt_def]; omega
        have hqc : q.succ = (⟨q.val + 1, by have := c.2; omega⟩ : Fin (n + 2)).castSucc := rfl
        have hle : (⟨q.val + 1, by have := c.2; omega⟩ : Fin (n + 2)) ≤ c := by
          rw [Fin.le_def]; change q.val + 1 ≤ c.val; omega
        have hz : D G c ((D G q.succ y)⁻¹ * x q.succ) = 1 := by
          rw [map_mul, map_inv, hqc, ← dd G hle, hy c.succ (Or.inr (by simpa using h4)),
            hx _ c hle (by rw [← hqc]; exact hqk)
              (by intro h'; apply h1; rw [← h'] at ht; simp at ht; omega), inv_mul_cancel]
        rw [map_mul, hy _ (Or.inr (by simpa using h4))]
        generalize (D G q.succ y)⁻¹ * x q.succ = z at hz ⊢
        rw [hb, ds_gt G hbc, hz, map_one, mul_one]

lemma moore {n : ℕ} (k : Fin (n + 3)) (x : Fin (n + 3) → G _⦋n + 1⦌) (hx : Cpt k x) :
    ∃ y : G _⦋n + 2⦌, ∀ i, i ≠ k → D G i y = x i := by
  obtain ⟨y, hy⟩ := moore2 k x hx (n + 2 - k.val) (by have := k.2; omega)
  refine ⟨y, fun i hi => hy i ?_⟩
  have : i.val ≠ k.val := fun h => hi (Fin.ext h)
  have := k.2
  omega

end moore

open SSet in
lemma yon_δ {X : SSet.{0}} {n : ℕ} (j : Fin (n + 2)) (f : Δ[n + 1] ⟶ X) :
    yonedaEquiv (stdSimplex.δ j ≫ f) = X.δ j (yonedaEquiv f) := by
  obtain ⟨x, rfl⟩ := yonedaEquiv.symm.surjective f
  rw [Equiv.apply_symm_apply]
  apply yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _)

open SSet in
lemma kan_of (X : SSet.{0})
    (h : ∀ (n : ℕ) (k : Fin (n + 3)) (x : Fin (n + 3) → X _⦋n + 1⦌),
      (∀ a b : Fin (n + 2), a ≤ b → a.castSucc ≠ k → b.succ ≠ k →
        X.δ a (x b.succ) = X.δ b (x a.castSucc)) →
      ∃ y : X _⦋n + 2⦌, ∀ i, i ≠ k → X.δ i y = x i) : KanComplex X := by
  rw [KanComplex.iff]
  intro n k f hf
  suffices H : ∃ y : X _⦋n + 1⦌, ∀ i (hi : i ≠ k), X.δ i y = yonedaEquiv (f i hi) by
    obtain ⟨y, hy⟩ := H
    refine ⟨yonedaEquiv.symm y, fun j hj => ?_⟩
    apply yonedaEquiv.injective
    rw [yon_δ, Equiv.apply_symm_apply, hy j hj]
  cases n with
  | zero =>
    obtain ⟨k', hk'⟩ := exists_ne k
    refine ⟨X.σ 0 (yonedaEquiv (f k' hk')), fun i hi => ?_⟩
    have : i = k' := by
      have h1 : i.val ≠ k.val := fun h => hi (Fin.ext h)
      have h2 : k'.val ≠ k.val := fun h => hk' (Fin.ext h)
      apply Fin.ext
      omega
    subst this
    have e : ∀ i : Fin 2, ∀ z : X _⦋0⦌, X.δ i (X.σ 0 z) = z := by
      intro i z
      fin_cases i
      · exact congrArg (fun f => f z) (X.δ_comp_σ_self (i := (0 : Fin 1)))
      · exact congrArg (fun f => f z) (X.δ_comp_σ_succ (i := (0 : Fin 1)))
    exact e _ _
  | succ n =>
    obtain ⟨k', hk'⟩ := exists_ne k
    let x : Fin (n + 3) → X _⦋n + 1⦌ := fun j =>
      if hj : j ≠ k then yonedaEquiv (f j hj) else yonedaEquiv (f k' hk')
    have hxj : ∀ j (hj : j ≠ k), x j = yonedaEquiv (f j hj) := fun j hj => dif_pos hj
    obtain ⟨y, hy⟩ := h n k x (by
      intro a b hab ha hb
      rw [hxj _ ha, hxj _ hb, ← yon_δ, ← yon_δ]
      congr 1
      have := hf a.castSucc b.succ ha hb (by rw [Fin.lt_def]; simpa [Nat.lt_succ_iff] using hab)
      simpa using this.symm)
    exact ⟨y, fun i hi => (hy i hi).trans (hxj i hi)⟩

/-- The total space: all functions from vertices to the group. -/
def EG (G : SimplicialObject GrpCat.{0}) : SimplicialObject GrpCat.{0} where
  obj m := GrpCat.of (Fin (m.unop.len + 1) → G.obj m)
  map f := GrpCat.ofHom
    { toFun := fun g i => (G.map f).hom (g (vx f i))
      map_one' := by funext i; exact map_one _
      map_mul' := fun g h => by funext i; exact map_mul _ _ _ }
  map_id a := by
    apply GrpCat.hom_ext
    ext c i
    change (G.map (𝟙 a)).hom (c i) = c i
    rw [G.map_id]; rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    ext c i
    change (G.map (f ≫ g)).hom _ = (G.map g).hom ((G.map f).hom _)
    rw [G.map_comp]; rfl

lemma EG_δ (G : SimplicialObject GrpCat.{0}) {n : ℕ} (j : Fin (n + 2)) (y : (EG G) _⦋n + 1⦌)
    (v : Fin (n + 1)) : (D (EG G) j y : Fin (n + 1) → G _⦋n⦌) v =
      D G j ((y : Fin (n + 2) → G _⦋n + 1⦌) (j.succAbove v)) := rfl

lemma dB_δ (G : SimplicialObject GrpCat.{0}) {n : ℕ} (j : Fin (n + 2)) (y : (dB G) _⦋n + 1⦌)
    (u v : Fin (n + 1)) : ((dB G).δ j y).1 u v =
      D G j (y.1 (j.succAbove u) (j.succAbove v)) := rfl

lemma sab {n : ℕ} {a b : Fin (n + 2)} (h : a ≤ b) (u : Fin (n + 1)) :
    b.succ.succAbove (a.succAbove u) = a.castSucc.succAbove (b.succAbove u) := by
  have := SimplexCategory.δ_comp_δ h
  exact congrArg (fun f => SimplexCategory.Hom.toOrderHom f u) this

lemma dB_kan (G : SimplicialObject GrpCat.{0}) : SSet.KanComplex (dB G) := by
  apply kan_of
  intro n k x hx
  have hκ : ∀ j : Fin (n + 3), ∃ κ : Fin (n + 2), j ≠ k → j.succAbove κ = k := by
    intro j
    by_cases hj : j = k
    · exact ⟨0, fun h => absurd hj h⟩
    · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
      exact ⟨z, fun _ => hz⟩
  choose κ hκ using hκ
  let e : Fin (n + 3) → (EG G) _⦋n + 1⦌ := fun j => fun v => (x j).1 (κ j) v
  obtain ⟨y, hy⟩ := moore (G := EG G) k e (by
    intro a b hab ha hb
    funext v
    rw [EG_δ, EG_δ]
    have h1 : κ b.succ ≠ a := by
      intro h
      have h2 := hκ _ hb
      rw [h, Fin.succAbove_of_castSucc_lt _ _
        (by rw [Fin.lt_def]; simpa [Nat.lt_succ_iff] using hab)] at h2
      exact ha h2
    obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq h1
    have h3 : b.succAbove u = κ a.castSucc := by
      apply Fin.succAbove_right_injective (p := a.castSucc)
      rw [← sab hab, hu, hκ _ hb, hκ _ ha]
    have h4 := congrArg (fun c : (dB G) _⦋n⦌ => c.1 u v) (hx a b hab ha hb)
    simp only [dB_δ] at h4
    rw [hu, h3] at h4
    exact h4)
  let yy : Fin (n + 3) → G _⦋n + 2⦌ := y
  refine ⟨⟨fun u v => (yy u)⁻¹ * yy v, fun i j l => by group⟩, fun i hi => ?_⟩
  apply Subtype.ext
  funext u v
  have h5 : ∀ w, D G i (yy (i.succAbove w)) = (x i).1 (κ i) w := by
    intro w
    have := congrArg (fun c : Fin (n + 2) → G _⦋n + 1⦌ => c w) (hy i hi)
    exact this
  change D G i ((yy (i.succAbove u))⁻¹ * yy (i.succAbove v)) = _
  rw [map_mul, map_inv, h5, h5, ← (x i).2 (κ i) u v, inv_mul_cancel_left]

lemma dB_bij (G : SimplicialObject GrpCat.{0}) (m : ℕ) :
    Function.Bijective (fun (c : (dB G) _⦋m⦌) (i : Fin m) =>
        (c.1 i.castSucc i.succ : G _⦋m⦌)) := by
  constructor
  · intro c c' h
    have h0 : ∀ j : Fin (m + 1), c.1 0 j = c'.1 0 j := by
      intro j
      induction j using Fin.induction with
      | zero =>
        have a := c.2 0 0 0
        have b := c'.2 0 0 0
        rw [mul_eq_left] at a b
        exact a.trans b.symm
      | succ i ih => rw [← c.2 0 i.castSucc i.succ, ← c'.2 0 i.castSucc i.succ, ih]
                     exact congrArg _ (congrFun h i)
    apply Subtype.ext
    funext i j
    have a := c.2 0 i j
    have b := c'.2 0 i j
    rw [← h0, ← h0, ← a] at b
    exact (mul_left_cancel b).symm
  · intro g
    let p : Fin (m + 1) → G _⦋m⦌ := Fin.induction 1 (fun i z => z * g i)
    refine ⟨⟨fun i j => (p i)⁻¹ * p j, fun i j l => by group⟩, ?_⟩
    funext i
    change (p i.castSucc)⁻¹ * p i.succ = g i
    have : p i.succ = p i.castSucc * g i := Fin.induction_succ _ _ _
    rw [this, inv_mul_cancel_left]

lemma sph0_id {m : SimplexCategoryᵒᵖ} (f : m ⟶ m) (y : (sph 0).obj m) :
    ((sph 0).map f).hom y = y := by
  have : ((sph 0).map f).hom = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro s
    change FreeGroup.lift (res 0 f) (FreeGroup.of s) = FreeGroup.of s
    rw [FreeGroup.lift_apply_of]
    have hs : Function.Surjective (s.1.comp f.unop.toOrderHom) :=
      fun y => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
    refine (dif_pos hs).trans ?_
    congr 1
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  rw [this]; rfl

lemma sph0_inj {n : ℕ} (j : Fin (n + 2)) : Function.Injective (D (sph 0) j) := by
  intro y z h
  have e : ∀ w : (sph 0) _⦋n + 1⦌, Sg (sph 0) 0 (D (sph 0) j w) = w := by
    intro w
    have := sph0_id ((SimplexCategory.δ j).op ≫ (SimplexCategory.σ (0 : Fin (n + 1))).op) w
    rw [(sph 0).map_comp] at this
    exact this
  rw [← e y, ← e z, h]

lemma sph0_uf (n : ℕ) (hn : 1 ≤ n) : UniqueFill (dB (sph 0)) n := by
  intro k s t h
  have h1 : ∀ a, s.1 k a = t.1 k a := by
    intro a
    obtain ⟨j, hj⟩ : ∃ j : Fin (n + 2), j ∉ ({k, a} : Finset (Fin (n + 2))) := by
      by_contra hc
      push Not at hc
      have h2 : (Finset.univ : Finset (Fin (n + 2))) ⊆ {k, a} := fun j _ => hc j
      have h3 := Finset.card_le_card h2
      have h4 : ({k, a} : Finset (Fin (n + 2))).card ≤ 2 := Finset.card_le_two
      simp at h3
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq (Ne.symm hj.1)
    obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq (Ne.symm hj.2)
    have h5 := congrArg (fun c : (dB (sph 0)) _⦋n⦌ => c.1 k' a') (h j hj.1)
    simp only [dB_δ, hk', ha'] at h5
    exact sph0_inj j h5
  apply Subtype.ext
  funext a b
  have e1 := s.2 k a b
  have e2 := t.2 k a b
  rw [← h1, ← h1, ← e1] at e2
  exact (mul_left_cancel e2).symm

lemma sj_fin (m : SimplexCategoryᵒᵖ) (n : ℕ) : Finite (Sj m n) :=
  Finite.of_injective (fun s : Sj m n => (s.1 : Fin (m.unop.len + 1) → Fin (n + 1)))
    (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))

lemma fg_countable (T : Type) [Finite T] : Countable (FreeGroup T) :=
  (Quot.mk_surjective : Function.Surjective (FreeGroup.mk (α := T))).countable

lemma pt_δ (X : SSet.{0}) (v : X _⦋0⦌) (n : ℕ) (j : Fin (n + 2)) :
    X.δ j (pt X v (n + 1)) = pt X v n := by
  change X.map _ (X.map _ v) = X.map _ v
  have : (SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0).op ≫ (SimplexCategory.δ j).op =
      (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op := rfl
  rw [← this, X.map_comp]; rfl

theorem OMA.solution : type_of% @OMA.S_mo_510132.main := by
  refine ⟨fun G => kan_of _ fun n k x hx => moore (G := G) k x hx,
    fun G => ⟨dB_kan G, dB_bij G⟩, fun n => ⟨dB_kan _, fun m => ⟨sj_fin _ _, ?_, fun hmn => ?_⟩⟩,
    sph0_uf, ?_⟩
  · have := sj_fin (op ⦋m⦌) n
    have : Countable ((sph n) _⦋m⦌) := fg_countable (Sj (op ⦋m⦌) n)
    exact (dB_bij (sph n) m).1.countable
  · have he : IsEmpty (Sj (op ⦋m⦌) n) := by
      refine ⟨fun s => ?_⟩
      have := Fintype.card_le_of_surjective _ s.2
      simp at this
      omega
    have : Subsingleton ((sph n) _⦋m⦌) :=
      inferInstanceAs (Subsingleton (FreeGroup (Sj (op ⦋m⦌) n)))
    exact (dB_bij (sph n) m).1.subsingleton
  · intro X m h n hn v s hs
    exact h n hn 0 _ _ fun j _ => (hs j).trans (pt_δ X v n j).symm
