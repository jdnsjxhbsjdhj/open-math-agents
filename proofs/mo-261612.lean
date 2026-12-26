import OMAStatements.S_mo_261612

open OMA.S_mo_261612

namespace OMA.P261612

lemma cx_bot {n : ℕ} : cx (⊥ : Submodule ℚ (Fin n → ℚ)) = ⊥ := by
  unfold cx
  rw [Submodule.span_eq_bot]
  rintro _ ⟨v, hv, rfl⟩
  have : v = 0 := hv
  subst this
  funext i
  simp

lemma cmap_comp {l m n : ℕ} (f : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)) (g : (Fin l → ℚ) →ₗ[ℚ] (Fin m → ℚ)) :
    cmap (f ∘ₗ g) = cmap f ∘ₗ cmap g := by
  unfold cmap
  rw [LinearMap.toMatrix'_comp, Matrix.map_mul, Matrix.toLin'_mul]

lemma cmap_id {n : ℕ} : cmap (LinearMap.id : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ)) = LinearMap.id := by
  unfold cmap
  rw [LinearMap.toMatrix'_id, Matrix.map_one _ (map_zero _) (map_one _), Matrix.toLin'_one]

lemma cmap_apply {m n : ℕ} (f : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)) (v : Fin m → ℂ) (i : Fin n) :
    cmap f v i = ∑ j, ((LinearMap.toMatrix' f i j : ℚ) : ℂ) * v j := rfl

lemma strictInj_comp {A B C : MHS} {f g} (hf : StrictInj A B f) (hg : StrictInj B C g) :
    StrictInj A C (g ∘ₗ f) :=
  ⟨hg.1.comp hf.1, fun k => by rw [hf.2.1, hg.2.1, Submodule.comap_comp],
    fun p => by rw [hf.2.2, hg.2.2, cmap_comp, Submodule.comap_comp]⟩

lemma iso_refl (A : MHS) : Iso A A :=
  ⟨LinearMap.id, ⟨Function.injective_id, fun k => by rw [Submodule.comap_id],
    fun p => by rw [cmap_id, Submodule.comap_id]⟩, Function.surjective_id⟩

lemma iso_trans {A B C : MHS} : Iso A B → Iso B C → Iso A C := by
  rintro ⟨f, hf, hf'⟩ ⟨g, hg, hg'⟩
  exact ⟨g ∘ₗ f, strictInj_comp hf hg, hg'.comp hf'⟩

lemma exists_inv {m n : ℕ} {f : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)} (h : Function.Injective f)
    (h' : Function.Surjective f) : ∃ g : (Fin n → ℚ) →ₗ[ℚ] (Fin m → ℚ),
      g ∘ₗ f = LinearMap.id ∧ f ∘ₗ g = LinearMap.id := by
  let e := LinearEquiv.ofBijective f ⟨h, h'⟩
  exact ⟨e.symm.toLinearMap, LinearMap.ext fun x => e.symm_apply_apply x,
    LinearMap.ext fun x => e.apply_symm_apply x⟩

lemma iso_symm {A B : MHS} : Iso A B → Iso B A := by
  rintro ⟨f, hf, hf'⟩
  obtain ⟨g, h1, h2⟩ := exists_inv hf.1 hf'
  refine ⟨g, ⟨fun x y h => ?_, fun k => ?_, fun p => ?_⟩, fun x => ⟨f x, LinearMap.congr_fun h1 x⟩⟩
  · rw [← LinearMap.id_apply (R := ℚ) x, ← LinearMap.id_apply (R := ℚ) y, ← h2, LinearMap.comp_apply,
      LinearMap.comp_apply, h]
  · rw [hf.2.1, ← Submodule.comap_comp, h2, Submodule.comap_id]
  · rw [hf.2.2, ← Submodule.comap_comp, ← cmap_comp, h2, cmap_id, Submodule.comap_id]

/-- Two subobjects with the same image are isomorphic. -/
lemma sub_unique {A A' B : MHS} {f f'} (hf : StrictInj A B f) (hf' : StrictInj A' B f')
    (h : LinearMap.range f = LinearMap.range f') : Iso A A' := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf.1)
  obtain ⟨r', hr'⟩ := f'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf'.1)
  have h1 : f' ∘ₗ (r' ∘ₗ f) = f := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, hy⟩ : f x ∈ LinearMap.range f' := h ▸ LinearMap.mem_range_self f x
    have h2 : r' (f' y) = y := LinearMap.congr_fun hr' y
    show f' (r' (f x)) = f x
    rw [← hy, h2]
  refine ⟨r' ∘ₗ f, ⟨?_, fun k => ?_, fun p => ?_⟩, ?_⟩
  · intro x y hxy
    refine hf.1 ?_
    rw [← h1, LinearMap.comp_apply, hxy, ← LinearMap.comp_apply]
  · rw [hf.2.1, hf'.2.1, ← Submodule.comap_comp, h1]
  · rw [hf.2.2, hf'.2.2, ← Submodule.comap_comp, ← cmap_comp, h1]
  · intro y
    obtain ⟨x, hx⟩ : f' y ∈ LinearMap.range f := h ▸ LinearMap.mem_range_self f' y
    refine ⟨x, ?_⟩
    show r' (f x) = y
    rw [hx]
    exact LinearMap.congr_fun hr' y

/-- Two quotients with the same kernel are isomorphic. -/
lemma quot_unique {A B B' : MHS} {f f'} (hf : StrictSurj A B f) (hf' : StrictSurj A B' f')
    (h : LinearMap.ker f = LinearMap.ker f') : Iso B B' := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf.1)
  obtain ⟨s', hs'⟩ := f'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf'.1)
  have e1 : (f' ∘ₗ s) ∘ₗ f = f' := by
    refine LinearMap.ext fun x => sub_eq_zero.1 ?_
    show f' (s (f x)) - f' x = 0
    rw [← map_sub, ← LinearMap.mem_ker, ← h, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hs (f x)
  have e2 : (f ∘ₗ s') ∘ₗ f' = f := by
    refine LinearMap.ext fun x => sub_eq_zero.1 ?_
    show f (s' (f' x)) - f x = 0
    rw [← map_sub, ← LinearMap.mem_ker, h, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hs' (f' x)
  have e3 : (f ∘ₗ s') ∘ₗ (f' ∘ₗ s) = LinearMap.id := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := hf.1 y
    have h1 : f' (s (f x)) = f' x := LinearMap.congr_fun e1 x
    show f (s' (f' (s (f x)))) = f x
    rw [h1]
    exact LinearMap.congr_fun e2 x
  have hi : Function.Injective (f' ∘ₗ s) := fun x y hxy => by
    rw [← LinearMap.id_apply (R := ℚ) x, ← LinearMap.id_apply (R := ℚ) y, ← e3, LinearMap.comp_apply, hxy,
      ← LinearMap.comp_apply]
  have hj : Function.Injective (cmap (f' ∘ₗ s)) := fun x y hxy => by
    rw [← LinearMap.id_apply (R := ℂ) x, ← LinearMap.id_apply (R := ℂ) y, ← cmap_id, ← e3, cmap_comp,
      LinearMap.comp_apply, hxy, ← LinearMap.comp_apply]
  refine ⟨f' ∘ₗ s, ⟨hi, fun k => ?_, fun p => ?_⟩, fun y => ?_⟩
  · have h1 : (A.W k).map f' = ((A.W k).map f).map (f' ∘ₗ s) := by rw [← Submodule.map_comp, e1]
    rw [hf.2.1, hf'.2.1, h1, Submodule.comap_map_eq_of_injective hi]
  · have h1 : (A.F p).map (cmap f') = ((A.F p).map (cmap f)).map (cmap (f' ∘ₗ s)) := by
      rw [← Submodule.map_comp, ← cmap_comp, e1]
    rw [hf.2.2, hf'.2.2, h1, Submodule.comap_map_eq_of_injective hj]
  · obtain ⟨x, rfl⟩ := hf'.1 y
    exact ⟨f x, LinearMap.congr_fun e1 x⟩

lemma strictSurj_iso {A A' B : MHS} {f} (hf : StrictSurj A B f) (h : Iso A A') :
    ∃ f', StrictSurj A' B f' := by
  obtain ⟨g, hg, hg'⟩ := h
  obtain ⟨g', h1, h2⟩ := exists_inv hg.1 hg'
  have h3 : cmap g' ∘ₗ cmap g = LinearMap.id := by rw [← cmap_comp, h1, cmap_id]
  have h4 : cmap g ∘ₗ cmap g' = LinearMap.id := by rw [← cmap_comp, h2, cmap_id]
  refine ⟨f ∘ₗ g', fun y => ?_, fun k => ?_, fun p => ?_⟩
  · obtain ⟨x, rfl⟩ := hf.1 y
    exact ⟨g x, congrArg f (LinearMap.congr_fun h1 x)⟩
  · rw [hf.2.1, hg.2.1, Submodule.map_comp]
    congr 1
    ext x
    constructor
    · intro hx
      exact ⟨g x, hx, LinearMap.congr_fun h1 x⟩
    · rintro ⟨y, hy, rfl⟩
      have : g (g' y) = y := LinearMap.congr_fun h2 y
      rw [Submodule.mem_comap, this]
      exact hy
  · rw [hf.2.2, hg.2.2, cmap_comp, Submodule.map_comp]
    congr 1
    ext x
    constructor
    · intro hx
      exact ⟨cmap g x, hx, LinearMap.congr_fun h3 x⟩
    · rintro ⟨y, hy, rfl⟩
      have : cmap g (cmap g' y) = y := LinearMap.congr_fun h4 y
      rw [Submodule.mem_comap, this]
      exact hy

open Classical in
/-- A representative of the subobjects of `B` with image `U`. -/
noncomputable def subRep (B : MHS) (U : Submodule ℚ (Fin B.n → ℚ)) : MHS :=
  if h : ∃ A f, StrictInj A B f ∧ LinearMap.range f = U then h.choose else B

lemma subRep_iso {A B : MHS} {f} (hf : StrictInj A B f) : Iso A (subRep B (LinearMap.range f)) := by
  have h : ∃ A' f', StrictInj A' B f' ∧ LinearMap.range f' = LinearMap.range f := ⟨A, f, hf, rfl⟩
  unfold subRep
  rw [dif_pos h]
  obtain ⟨f', h1, h2⟩ := h.choose_spec
  exact sub_unique hf h1 h2.symm

open Classical in
/-- A representative of the quotients of `A` with kernel `U`. -/
noncomputable def quotRep (A : MHS) (U : Submodule ℚ (Fin A.n → ℚ)) : MHS :=
  if h : ∃ B f, StrictSurj A B f ∧ LinearMap.ker f = U then h.choose else A

lemma quotRep_iso {A B : MHS} {f} (hf : StrictSurj A B f) : Iso B (quotRep A (LinearMap.ker f)) := by
  have h : ∃ B' f', StrictSurj A B' f' ∧ LinearMap.ker f' = LinearMap.ker f := ⟨B, f, hf, rfl⟩
  unfold quotRep
  rw [dif_pos h]
  obtain ⟨f', h1, h2⟩ := h.choose_spec
  exact quot_unique hf h1 h2.symm

instance countable_sub (n : ℕ) : Countable (Submodule ℚ (Fin n → ℚ)) := by
  have h : Function.Surjective (fun s : Finset (Fin n → ℚ) => Submodule.span ℚ (s : Set (Fin n → ℚ))) :=
    fun U => (IsNoetherian.noetherian U)
  exact h.countable

/-- One step of the closure. -/
def step (ops : ℕ → MHS → MHS → MHS) (T : Set MHS) : Set MHS :=
  T ∪ ((⋃ B ∈ T, Set.range (subRep B)) ∪ ((⋃ B ∈ T, Set.range (quotRep B)) ∪
    ⋃ i, ⋃ A ∈ T, ⋃ B ∈ T, {ops i A B}))

lemma step_countable (ops : ℕ → MHS → MHS → MHS) {T : Set MHS} (h : T.Countable) :
    (step ops T).Countable :=
  h.union ((h.biUnion fun _ _ => Set.countable_range _).union
    ((h.biUnion fun _ _ => Set.countable_range _).union
      (Set.countable_iUnion fun _ => h.biUnion fun _ _ => h.biUnion fun _ _ => Set.countable_singleton _)))

lemma part1 (S : Set MHS) (hS : S.Countable) (ops : ℕ → MHS → MHS → MHS)
    (hops : ∀ i A A' B B', Iso A A' → Iso B B' → Iso (ops i A B) (ops i A' B')) :
    ∃ T : Set MHS, T.Countable ∧ ∀ A, Origin S ops A → ∃ B ∈ T, Iso A B := by
  let T : ℕ → Set MHS := fun n => (step ops)^[n] S
  have hT : ∀ n, T (n + 1) = step ops (T n) := fun n => Function.iterate_succ_apply' _ _ _
  have hmono : Monotone T := monotone_nat_of_le_succ fun n => by
    rw [hT]; exact Set.subset_union_left
  refine ⟨⋃ n, T n, Set.countable_iUnion fun n => ?_, fun A hA => ?_⟩
  · induction n with
    | zero => exact hS
    | succ n ih => rw [hT]; exact step_countable ops ih
  · induction hA with
    | base h => exact ⟨_, Set.mem_iUnion.2 ⟨0, h⟩, iso_refl _⟩
    | iso h _ ih =>
      obtain ⟨B', h1, h2⟩ := ih
      exact ⟨B', h1, iso_trans h h2⟩
    | sub h _ ih =>
      obtain ⟨B', h1, g, h2, -⟩ := ih
      obtain ⟨f, hf⟩ := h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h1
      refine ⟨_, Set.mem_iUnion.2 ⟨n + 1, ?_⟩, subRep_iso (strictInj_comp hf h2)⟩
      rw [hT]
      exact Or.inr (Or.inl (Set.mem_biUnion hn (Set.mem_range_self _)))
    | quot h _ ih =>
      obtain ⟨A', h1, h2⟩ := ih
      obtain ⟨f, hf⟩ := h
      obtain ⟨f', hf'⟩ := strictSurj_iso hf h2
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h1
      refine ⟨_, Set.mem_iUnion.2 ⟨n + 1, ?_⟩, quotRep_iso hf'⟩
      rw [hT]
      exact Or.inr (Or.inr (Or.inl (Set.mem_biUnion hn (Set.mem_range_self _))))
    | op i _ _ ih ih' =>
      obtain ⟨A', h1, h2⟩ := ih
      obtain ⟨B', h3, h4⟩ := ih'
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h1
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 h3
      refine ⟨_, Set.mem_iUnion.2 ⟨max n m + 1, ?_⟩, hops i _ _ _ _ h2 h4⟩
      rw [hT]
      refine Or.inr (Or.inr (Or.inr (Set.mem_iUnion.2 ⟨i, ?_⟩)))
      exact Set.mem_biUnion (hmono (le_max_left _ _) hn)
        (Set.mem_biUnion (hmono (le_max_right _ _) hm) rfl)

/-- The line of weight `-2` over `ℚ`. -/
def LQ : Submodule ℚ (Fin 2 → ℚ) := LinearMap.ker (LinearMap.proj 1)

/-- The line of weight `-2` over `ℂ`. -/
def LC : Submodule ℂ (Fin 2 → ℂ) := LinearMap.ker (LinearMap.proj 1)

lemma mem_LQ {v : Fin 2 → ℚ} : v ∈ LQ ↔ v 1 = 0 := Iff.rfl

lemma mem_LC {v : Fin 2 → ℂ} : v ∈ LC ↔ v 1 = 0 := Iff.rfl

lemma cx_LQ : cx LQ = LC := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
  · rintro _ ⟨v, hv, rfl⟩
    have h1 : v 1 = 0 := hv
    show ((v 1 : ℚ) : ℂ) = 0
    rw [h1, Rat.cast_zero]
  · have h1 : v = v 0 • (fun i => ((![1, 0] : Fin 2 → ℚ) i : ℂ)) := by
      funext i
      fin_cases i
      · simp
      · simpa using mem_LC.1 hv
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨![1, 0], rfl, rfl⟩)

lemma cx_top {n : ℕ} : cx (⊤ : Submodule ℚ (Fin n → ℚ)) = ⊤ := by
  refine top_le_iff.1 fun v _ => ?_
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨fun j => if i = j then 1 else 0, trivial, ?_⟩
  funext j
  by_cases h : i = j <;> simp [h]

/-- The line `F⁰`. -/
def P (z : ℂ) : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {![z, 1]}

lemma mem_P {z : ℂ} {v : Fin 2 → ℂ} : v ∈ P z ↔ v 0 = v 1 * z := by
  unfold P
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro h
    refine ⟨v 1, ?_⟩
    funext i
    fin_cases i
    · simp [h]
    · simp

lemma conj_P {z : ℂ} : conj (P z) = P (star z) := by
  ext v
  show star v ∈ P z ↔ _
  rw [mem_P, mem_P]
  constructor
  · intro h
    have := congrArg star h
    simpa [mul_comm] using this
  · intro h
    have := congrArg star h
    simpa [mul_comm] using this

lemma conj_top {n : ℕ} : conj (⊤ : Submodule ℂ (Fin n → ℂ)) = ⊤ := top_le_iff.1 fun _ _ => trivial

lemma conj_bot {n : ℕ} : conj (⊥ : Submodule ℂ (Fin n → ℂ)) = ⊥ :=
  le_bot_iff.1 fun v hv => star_eq_zero.1 (show star v = 0 from hv)

lemma P_inf (z : ℂ) : P z ⊓ LC = ⊥ := by
  refine le_bot_iff.1 fun v hv => ?_
  have h1 := mem_P.1 hv.1
  have h2 := mem_LC.1 hv.2
  rw [h2, zero_mul] at h1
  show v = 0
  funext i
  fin_cases i
  · exact h1
  · exact h2

lemma P_sup (z : ℂ) : P z ⊔ LC = ⊤ := by
  refine top_le_iff.1 fun v _ => ?_
  refine Submodule.mem_sup.2 ⟨![v 1 * z, v 1], mem_P.2 (by simp), ![v 0 - v 1 * z, 0], mem_LC.2 (by simp), ?_⟩
  funext i
  fin_cases i <;> simp

/-- The weight filtration of the extension. -/
def EW (k : ℤ) : Submodule ℚ (Fin 2 → ℚ) := if 0 ≤ k then ⊤ else if -2 ≤ k then LQ else ⊥

/-- The Hodge filtration of the extension. -/
def EF (z : ℂ) (p : ℤ) : Submodule ℂ (Fin 2 → ℂ) := if p ≤ -1 then ⊤ else if p ≤ 0 then P z else ⊥

lemma EW_top {k : ℤ} (h : 0 ≤ k) : EW k = ⊤ := if_pos h
lemma EW_mid {k : ℤ} (h : -2 ≤ k) (h' : k < 0) : EW k = LQ := by
  unfold EW; rw [if_neg (by omega), if_pos h]
lemma EW_bot {k : ℤ} (h : k < -2) : EW k = ⊥ := by
  unfold EW; rw [if_neg (by omega), if_neg (by omega)]
lemma EF_top {z : ℂ} {p : ℤ} (h : p ≤ -1) : EF z p = ⊤ := if_pos h
lemma EF_mid {z : ℂ} : EF z 0 = P z := by
  unfold EF; rw [if_neg (by omega), if_pos le_rfl]
lemma EF_bot {z : ℂ} {p : ℤ} (h : 1 ≤ p) : EF z p = ⊥ := by
  unfold EF; rw [if_neg (by omega), if_neg (by omega)]

/-- `F` and its conjugate are opposed. -/
lemma E_opp (z : ℂ) (k p : ℤ) :
    cx (EW k) ≤ (EF z p ⊓ cx (EW k)) ⊔ (conj (EF z (k + 1 - p)) ⊓ cx (EW k)) ⊔ cx (EW (k - 1)) ∧
    ((EF z p ⊓ cx (EW k)) ⊔ cx (EW (k - 1))) ⊓
      ((conj (EF z (k + 1 - p)) ⊓ cx (EW k)) ⊔ cx (EW (k - 1))) ≤ cx (EW (k - 1)) := by
  have triv : EW k = EW (k - 1) → cx (EW k) ≤ (EF z p ⊓ cx (EW k)) ⊔ (conj (EF z (k + 1 - p)) ⊓ cx (EW k)) ⊔ cx (EW (k - 1)) ∧
    ((EF z p ⊓ cx (EW k)) ⊔ cx (EW (k - 1))) ⊓
      ((conj (EF z (k + 1 - p)) ⊓ cx (EW k)) ⊔ cx (EW (k - 1))) ≤ cx (EW (k - 1)) := by
    intro h
    rw [← h]
    exact ⟨le_sup_right, inf_le_left.trans (sup_le inf_le_right le_rfl)⟩
  by_cases h1 : k < -2
  · exact triv (by rw [EW_bot h1, EW_bot (by omega)])
  by_cases h2 : k = -2
  · subst h2
    rw [EW_mid le_rfl (by norm_num), EW_bot (by norm_num), cx_LQ, cx_bot]
    by_cases hp : p ≤ -1
    · have h3 : conj (EF z (-2 + 1 - p)) ⊓ LC = ⊥ := by
        by_cases h0 : p = -1
        · subst h0
          rw [show (-2 + 1 - -1 : ℤ) = 0 by norm_num, EF_mid, conj_P, P_inf]
        · rw [EF_bot (by omega), conj_bot, bot_inf_eq]
      rw [h3, EF_top hp]
      simp
    · have h3 : EF z p ⊓ LC = ⊥ := by
        by_cases h0 : p = 0
        · subst h0
          rw [EF_mid, P_inf]
        · rw [EF_bot (by omega), bot_inf_eq]
      rw [h3, EF_top (show -2 + 1 - p ≤ -1 by omega), conj_top]
      simp
  by_cases h3 : k = 0
  · subst h3
    rw [EW_top le_rfl, EW_mid (by norm_num) (by norm_num), cx_LQ, cx_top]
    by_cases hp : p ≤ 0
    · have h4 : EF z p ⊔ LC = ⊤ := by
        by_cases h0 : p = 0
        · subst h0
          rw [EF_mid, P_sup]
        · rw [EF_top (by omega), top_sup_eq]
      rw [EF_bot (show 1 ≤ 0 + 1 - p by omega), conj_bot]
      simp [h4]
    · have h4 : conj (EF z (0 + 1 - p)) ⊔ LC = ⊤ := by
        by_cases h0 : p = 1
        · subst h0
          rw [show (0 + 1 - 1 : ℤ) = 0 by norm_num, EF_mid, conj_P, P_sup]
        · rw [EF_top (by omega), conj_top, top_sup_eq]
      rw [EF_bot (show 1 ≤ p by omega)]
      simp only [inf_top_eq, bot_sup_eq, h4, le_refl, true_and]
  by_cases h4 : k < 0
  · exact triv (by rw [EW_mid (by omega) h4, EW_mid (by omega) (by omega)])
  · exact triv (by rw [EW_top (by omega), EW_top (by omega)])

/-- The extension of `ℚ(0)` by `ℚ(1)` with parameter `z`. -/
abbrev E (z : ℂ) : MHS where
  n := 2
  W := EW
  F := EF z
  W_mono a b h := by
    unfold EW
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega
  F_anti a b h := by
    unfold EF
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega
  W_bot := ⟨-3, EW_bot (by norm_num)⟩
  W_top := ⟨0, EW_top le_rfl⟩
  F_bot := ⟨1, EF_bot le_rfl⟩
  F_top := ⟨-1, EF_top le_rfl⟩
  span k p := (E_opp z k p).1
  disj k p := (E_opp z k p).2

/-- The inclusion of `ℚ(1)`. -/
def inc : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v := ![v 0, 0]
  map_add' v w := by funext i; fin_cases i <;> simp
  map_smul' c v := by funext i; fin_cases i <;> simp

/-- The projection to `ℚ(0)`. -/
def pr : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) where
  toFun v := ![v 1]
  map_add' v w := by funext i; fin_cases i; simp
  map_smul' c v := by funext i; fin_cases i; simp

lemma cmap_inc (v : Fin 1 → ℂ) : cmap inc v = ![v 0, 0] := by
  funext i
  rw [cmap_apply]
  fin_cases i <;> simp [LinearMap.toMatrix'_apply, inc]

lemma cmap_pr (v : Fin 2 → ℂ) : cmap pr v = ![v 1] := by
  funext i
  rw [cmap_apply]
  fin_cases i
  simp [LinearMap.toMatrix'_apply, pr, Fin.sum_univ_two]

lemma E_ext (z : ℂ) : IsExt (tate 1) (E z) (tate 0) := by
  have e1 : ∀ {K : Type} [Field K] (v : Fin 1 → K), v 0 = 0 → v = 0 := fun v h => by
    funext i; fin_cases i; exact h
  refine ⟨inc, pr, ⟨fun v w h => ?_, fun k => ?_, fun p => ?_⟩, ⟨fun v => ?_, fun k => ?_, fun p => ?_⟩, ?_⟩
  · have h1 := congrFun h 0
    funext i; fin_cases i
    exact h1
  · show (if -2 * 1 ≤ k then ⊤ else ⊥) = (EW k).comap inc
    by_cases h : -2 ≤ k
    · rw [if_pos (by omega)]
      symm
      refine top_le_iff.1 fun v _ => ?_
      show inc v ∈ EW k
      by_cases h' : 0 ≤ k
      · rw [EW_top h']; trivial
      · rw [EW_mid h (by omega)]; exact rfl
    · rw [if_neg (by omega), EW_bot (by omega)]
      symm
      refine le_bot_iff.1 fun v hv => e1 v ?_
      have h1 : inc v = 0 := hv
      exact congrFun h1 0
  · show (if p ≤ -1 then ⊤ else ⊥) = (EF z p).comap (cmap inc)
    by_cases h : p ≤ -1
    · rw [if_pos h, EF_top h, Submodule.comap_top]
    · rw [if_neg h]
      symm
      refine le_bot_iff.1 fun v hv => e1 v ?_
      have h1 : cmap inc v ∈ EF z p := hv
      rw [cmap_inc] at h1
      by_cases h0 : p = 0
      · subst h0
        rw [EF_mid, mem_P] at h1
        simpa using h1
      · rw [EF_bot (by omega)] at h1
        have h2 : (![v 0, 0] : Fin 2 → ℂ) = 0 := h1
        exact congrFun h2 0
  · refine ⟨![0, v 0], ?_⟩
    funext i; fin_cases i; rfl
  · show (if -2 * 0 ≤ k then ⊤ else ⊥) = (EW k).map pr
    by_cases h : 0 ≤ k
    · rw [if_pos (by omega), EW_top h]
      symm
      refine top_le_iff.1 fun v _ => ⟨![0, v 0], trivial, ?_⟩
      funext i; fin_cases i; rfl
    · rw [if_neg (by omega)]
      symm
      refine le_bot_iff.1 ?_
      rintro _ ⟨v, hv, rfl⟩
      refine e1 _ ?_
      by_cases h' : -2 ≤ k
      · have h2 : v ∈ EW k := hv
        rw [EW_mid h' (by omega)] at h2
        exact h2
      · have h2 : v ∈ EW k := hv
        rw [EW_bot (by omega)] at h2
        have h3 : v = 0 := h2
        rw [h3, map_zero]; rfl
  · show (if p ≤ -0 then ⊤ else ⊥) = (EF z p).map (cmap pr)
    by_cases h : p ≤ 0
    · rw [if_pos (by omega)]
      symm
      refine top_le_iff.1 fun v _ => ⟨![v 0 * z, v 0], ?_, ?_⟩
      · show _ ∈ EF z p
        by_cases h0 : p = 0
        · subst h0
          rw [EF_mid, mem_P]; simp
        · rw [EF_top (by omega)]; trivial
      · rw [cmap_pr]
        funext i; fin_cases i; rfl
    · rw [if_neg (by omega), EF_bot (by omega), Submodule.map_bot]
  · ext v
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨w, rfl⟩
      funext i; fin_cases i; rfl
    · intro h
      have h1 : v 1 = 0 := congrFun h 0
      refine ⟨![v 0], ?_⟩
      funext i
      fin_cases i
      · rfl
      · exact h1.symm

lemma E_iso {z w : ℂ} (h : Iso (E z) (E w)) : ∃ q : ℚ × ℚ, w = q.1 * z + q.2 := by
  obtain ⟨f, hf, hf'⟩ := h
  change (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) at f
  set M := LinearMap.toMatrix' f with hM
  have hfM : ∀ v i, f v i = M i 0 * v 0 + M i 1 * v 1 := by
    intro v i
    have h1 : f v = M.mulVec v := by rw [hM, LinearMap.toMatrix'_mulVec]
    rw [h1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h10 : M 1 0 = 0 := by
    have h1 : EW (-2) = (EW (-2)).comap f := hf.2.1 (-2)
    rw [EW_mid le_rfl (by norm_num)] at h1
    have h2 : (![1, 0] : Fin 2 → ℚ) ∈ LQ := rfl
    rw [h1] at h2
    have h3 : f ![1, 0] 1 = 0 := h2
    rw [hfM] at h3
    simpa using h3
  have h11 : M 1 1 ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := hf' ![0, 1]
    have h1 := congrFun hv 1
    have h2 := hfM v 1
    rw [h10, h0, zero_mul, zero_mul, add_zero] at h2
    rw [h2] at h1
    simp at h1
  have h2 : EF z 0 = (EF w 0).comap (cmap f) := hf.2.2 0
  rw [EF_mid, EF_mid] at h2
  have h3 : (![z, 1] : Fin 2 → ℂ) ∈ P z := mem_P.2 (by simp)
  rw [h2] at h3
  have h4 := mem_P.1 (show cmap f ![z, 1] ∈ P w from h3)
  rw [cmap_apply, cmap_apply, Fin.sum_univ_two, Fin.sum_univ_two, ← hM, h10] at h4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Rat.cast_zero, zero_mul, zero_add] at h4
  have h5 : (M 1 1 : ℂ) ≠ 0 := by exact_mod_cast h11
  refine ⟨(M 0 0 / M 1 1, M 0 1 / M 1 1), ?_⟩
  push_cast
  field_simp
  linear_combination -h4

lemma part2 : ¬ ∃ T : Set MHS, T.Countable ∧ ∀ A, IsExt (tate 1) A (tate 0) → ∃ B ∈ T, Iso A B := by
  rintro ⟨T, hT, h⟩
  have h1 : (Set.univ : Set ℂ) ⊆ ⋃ B ∈ T, {z | Iso (E z) B} := by
    intro z _
    obtain ⟨B, hB, h2⟩ := h (E z) (E_ext z)
    exact Set.mem_biUnion hB h2
  have h2 : (⋃ B ∈ T, {z | Iso (E z) B}).Countable := by
    refine hT.biUnion fun B _ => ?_
    rcases Set.eq_empty_or_nonempty {z | Iso (E z) B} with h0 | ⟨z, hz⟩
    · rw [h0]; exact Set.countable_empty
    · refine (Set.countable_range fun q : ℚ × ℚ => (q.1 : ℂ) * z + q.2).mono fun w hw => ?_
      obtain ⟨q, hq⟩ := E_iso (iso_trans hz (iso_symm hw))
      exact ⟨q, hq.symm⟩
  exact not_countable_complex (h2.mono h1)

end OMA.P261612

open OMA.P261612 in
theorem OMA.solution : type_of% @OMA.S_mo_261612.main := by
  intro S hS ops hops
  have h1 := part1 S hS ops hops
  refine ⟨h1, part2, ?_⟩
  by_contra h
  push Not at h
  obtain ⟨T, hT, h2⟩ := h1
  exact part2 ⟨T, hT, fun A hA => h2 A (h A hA)⟩
