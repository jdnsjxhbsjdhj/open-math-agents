import OMAStatements.S_mo_140054

/-!
# Proof: uniformization and support reduction for homogeneity systems

Source: https://mathoverflow.net/questions/140054
Credit: @Kay0k1
-/

open Cardinal Filter OMA.S_mo_140054

private lemma uniform {Y : Type} {κ : Cardinal.{0}} {μ : Measures Y} {A : Set (ℕ → ℕ)}
    (h : Represents κ μ A) (hc : continuum < κ) :
    ∃ Z : ∀ n : ℕ, (Fin n → ℕ) → Set (Fin n → Y), (∀ n s, Z n s ∈ μ n s) ∧
      ∀ x : ℕ → ℕ, x ∈ A ↔ ∃ f : ℕ → Y, ∀ n, (fun i : Fin n => f i) ∈ Z n (fun i => x i) := by
  classical
  obtain ⟨_, hcomp, hA⟩ := h
  have wit : ∀ x : ℕ → ℕ, ∃ W : ∀ n : ℕ, Set (Fin n → Y), (∀ n, W n ∈ μ n (fun i => x i)) ∧
      (x ∉ A → ¬ ∃ f : ℕ → Y, ∀ n, (fun i : Fin n => f i) ∈ W n) := by
    intro x
    by_cases hx : x ∈ A
    · exact ⟨fun _ => Set.univ, fun _ => Filter.univ_mem, fun h => absurd hx h⟩
    · have hx' : ¬ TowerComplete μ x := by rw [hA] at hx; exact hx
      unfold TowerComplete at hx'
      push Not at hx'
      obtain ⟨W, hW, hno⟩ := hx'
      exact ⟨W, hW, fun _ ⟨f, hf⟩ => (hno f).elim fun n hn => hn (hf n)⟩
  choose W hW hno using wit
  let Z : ∀ n : ℕ, (Fin n → ℕ) → Set (Fin n → Y) := fun n s =>
    ⋂ x : {x : ℕ → ℕ // (fun i : Fin n => x i) = s}, W x.1 n
  have hZ : ∀ n s, Z n s ∈ μ n s := by
    intro n s
    have := hcomp n s
    have hlt : #{x : ℕ → ℕ // (fun i : Fin n => x i) = s} < κ := by
      refine lt_of_le_of_lt ((mk_subtype_le _).trans_eq ?_) hc
      simp
    show Z n s ∈ (μ n s : Filter (Fin n → Y))
    refine (cardinal_iInter_mem hlt).2 fun x => ?_
    have h' := hW x.1 n
    rw [x.2] at h'
    exact h'
  refine ⟨Z, hZ, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · rw [hA] at hx
    exact hx (fun n => Z n (fun i => x i)) fun n => hZ n _
  · rintro ⟨f, hf⟩
    by_contra hx
    exact hno x hx ⟨f, fun n => Set.mem_iInter.1 (hf n) ⟨x, rfl⟩⟩

private lemma restrict {Y : Type} {κ : Cardinal.{0}} {μ : Measures Y} {A : Set (ℕ → ℕ)}
    {W : Set Y} (h : Represents κ μ A) (hW : ∀ n s, {f : Fin n → Y | ∀ i, f i ∈ W} ∈ μ n s) :
    ∃ ν : Measures W, Represents κ ν A := by
  obtain ⟨hcoh, hcomp, hA⟩ := h
  let e : ∀ n : ℕ, (Fin n → W) → (Fin n → Y) := fun n g i => (g i).1
  have einj : ∀ n, Function.Injective (e n) := by
    intro n a b hab
    funext i
    exact Subtype.ext (congrFun hab i)
  have erange : ∀ n, Set.range (e n) = {f : Fin n → Y | ∀ i, f i ∈ W} := by
    intro n
    ext f
    constructor
    · rintro ⟨g, rfl⟩ i; exact (g i).2
    · intro hf; exact ⟨fun i => ⟨f i, hf i⟩, rfl⟩
  have hr : ∀ n s, Set.range (e n) ∈ μ n s := fun n s => by rw [erange]; exact hW n s
  let ν : Measures W := fun n s => (μ n s).comap (einj n) (hr n s)
  have memν : ∀ n s (T : Set (Fin n → W)), T ∈ ν n s ↔ e n '' T ∈ μ n s := by
    intro n s T
    exact Ultrafilter.mem_comap _ (einj n) (hr n s)
  have back : ∀ n s (S : Set (Fin n → Y)), S ∈ μ n s → e n ⁻¹' S ∈ ν n s := by
    intro n s S hS
    rw [memν, Set.image_preimage_eq_inter_range]
    exact Filter.inter_mem hS (hr n s)
  refine ⟨ν, ?_, ?_, ?_⟩
  · intro m n hmn s
    apply Ultrafilter.eq_of_le
    intro T hT
    have hT' : T ∈ ν m (s ∘ Fin.castLE hmn) := hT
    rw [memν, ← hcoh m n hmn s] at hT'
    have h2 := back n s _ (Ultrafilter.mem_map.1 hT')
    show (fun f : Fin n → W => f ∘ Fin.castLE hmn) ⁻¹' T ∈ ν n s
    refine Filter.mem_of_superset h2 fun g hg => ?_
    obtain ⟨g', hg', heq⟩ := hg
    have : g' = g ∘ Fin.castLE hmn := einj m heq
    show g ∘ Fin.castLE hmn ∈ T
    rw [← this]; exact hg'
  · intro n s
    have := hcomp n s
    refine ⟨fun S hS hmem => ?_⟩
    show ⋂₀ S ∈ ν n s
    have h1 : (⋂ T ∈ S, e n '' T) ∈ μ n s := by
      show (⋂ T ∈ S, e n '' T) ∈ (μ n s : Filter (Fin n → Y))
      exact (cardinal_bInter_mem hS).2 fun T hT => (memν n s T).1 (hmem T hT)
    refine Filter.mem_of_superset (back n s _ h1) fun g hg => ?_
    rw [Set.mem_sInter]
    intro T hT
    have := Set.mem_iInter₂.1 hg T hT
    exact (einj n).mem_set_image.1 this
  · rw [hA]
    ext x
    constructor
    · intro hx Z hZ
      obtain ⟨f, hf⟩ := hx (fun n => e n '' Z n) fun n => (memν n _ _).1 (hZ n)
      have hfW : ∀ k, f k ∈ W := by
        intro k
        obtain ⟨g, _, hg⟩ := hf (k + 1)
        have := congrFun hg (Fin.last k)
        simp only [e, Fin.val_last] at this
        rw [← this]; exact (g _).2
      refine ⟨fun k => ⟨f k, hfW k⟩, fun n => ?_⟩
      obtain ⟨g, hg, heq⟩ := hf n
      have : g = fun i : Fin n => (⟨f i, hfW i⟩ : W) := einj n heq
      exact this ▸ hg
    · intro hx Z hZ
      obtain ⟨f, hf⟩ := hx (fun n => e n ⁻¹' Z n) fun n => back n _ _ (hZ n)
      exact ⟨fun k => (f k).1, fun n => hf n⟩

theorem OMA.solution : type_of% @OMA.S_mo_140054.main := by
  refine ⟨fun Y κ μ A h hc => uniform h hc, fun Y κ μ A W h hW => restrict h hW, ?_, ?_⟩
  · intro κ lam A hreg hunc
    constructor
    · rintro ⟨Y, μ, _, hpow, h⟩
      refine ⟨Y, μ, h, fun n s => ⟨Set.univ, Filter.univ_mem, ?_⟩⟩
      rw [mk_univ]; exact hpow n
    · rintro ⟨Y, μ, h, hE⟩
      choose E hEμ hEc using hE
      let W : Set Y := ⋃ p : (Σ n : ℕ, Fin n → ℕ), ⋃ f ∈ E p.1 p.2, Set.range f
      have hWc : #W < lam := by
        refine (card_iUnion_lt_iff_forall_of_isRegular hreg ?_).2 fun p => ?_
        · exact lt_of_le_of_lt mk_le_aleph0 hunc
        · refine (card_biUnion_lt_iff_forall_of_isRegular hreg (hEc _ _)).2 fun f _ => ?_
          exact lt_trans (Set.finite_range f).lt_aleph0 hunc
      have hW : ∀ n s, {f : Fin n → Y | ∀ i, f i ∈ W} ∈ μ n s := by
        intro n s
        refine Filter.mem_of_superset (hEμ n s) fun f hf i => ?_
        exact Set.mem_iUnion.2 ⟨⟨n, s⟩, Set.mem_iUnion₂.2 ⟨f, hf, i, rfl⟩⟩
      obtain ⟨ν, hν⟩ := restrict h hW
      refine ⟨W, ν, hWc, fun n => ?_, hν⟩
      have e : #(Fin n → W) = #W ^ n := by simp
      rw [e]
      by_cases hinf : ℵ₀ ≤ #W
      · exact lt_of_le_of_lt (power_nat_le hinf) hWc
      · exact lt_trans (power_lt_aleph0 (not_le.1 hinf) natCast_lt_aleph0) hunc
  · intro X κ u hu hnp E hE
    by_contra hlt
    push Not at hlt
    have h1 : (⋂ y ∈ E, ({y} : Set X)ᶜ) ∈ (u : Filter X) :=
      (cardinal_bInter_mem hlt).2 fun y _ => Ultrafilter.compl_mem_iff_notMem.2 (hnp y)
    obtain ⟨y, hy1, hy2⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem h1 hE)
    exact Set.mem_iInter₂.1 hy1 y hy2 rfl
