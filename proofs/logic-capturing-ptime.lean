import OMAStatements.S_logic_capturing_ptime
import Mathlib

namespace OMA.S_logic_capturing_ptime

/-! ### Section 1: Finite Knaster–Tarski Fixed-Point Convergence (`lfpFin`) -/

lemma iterate_mono_empty {α : Type*} (F : Finset α → Finset α) (hF : IsMonotoneOp F) :
    ∀ t : ℕ, F^[t] ∅ ⊆ F^[t + 1] ∅
  | 0 => Finset.empty_subset _
  | t + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hF (iterate_mono_empty F hF t)

lemma iterate_subset_of_le {α : Type*} (F : Finset α → Finset α) (hF : IsMonotoneOp F) :
    ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → F^[t₁] ∅ ⊆ F^[t₂] ∅ := by
  intro t₁ t₂ hle
  induction hle with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact Finset.Subset.trans ih (iterate_mono_empty F hF _)

lemma iterate_eq_of_eq_succ {α : Type*} (F : Finset α → Finset α) (t : ℕ)
    (heq : F^[t + 1] ∅ = F^[t] ∅) :
    ∀ d : ℕ, F^[t + d] ∅ = F^[t] ∅
  | 0 => rfl
  | d + 1 => by
      have h1 : t + (d + 1) = (t + d) + 1 := by omega
      rw [h1, Function.iterate_succ_apply', iterate_eq_of_eq_succ F t heq d,
        ← Function.iterate_succ_apply' F t ∅, heq]

lemma iterate_stabilizes {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset α → Finset α) (hF : IsMonotoneOp F) :
    ∃ t : ℕ, t ≤ Fintype.card α ∧ F^[t + 1] ∅ = F^[t] ∅ := by
  by_contra hno
  push Not at hno
  have hcard : ∀ t : ℕ, t ≤ Fintype.card α + 1 → t ≤ (F^[t] ∅).card := by
    intro t
    induction t with
    | zero => intro _; omega
    | succ m ih =>
        intro hm
        have hm' : m ≤ Fintype.card α := by omega
        have hsub : F^[m] ∅ ⊆ F^[m + 1] ∅ := iterate_mono_empty F hF m
        have hne : F^[m + 1] ∅ ≠ F^[m] ∅ := hno m hm'
        have hss : F^[m] ∅ ⊂ F^[m + 1] ∅ := ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩
        have hlt : (F^[m] ∅).card < (F^[m + 1] ∅).card := Finset.card_lt_card hss
        have ihm := ih (by omega)
        omega
  have hbig := hcard (Fintype.card α + 1) (le_refl _)
  have hle : (F^[Fintype.card α + 1] ∅).card ≤ Fintype.card α := Finset.card_le_univ _
  omega

lemma iterate_subset_prefixed {α : Type*} (F : Finset α → Finset α) (hF : IsMonotoneOp F)
    (S : Finset α) (hS : F S ⊆ S) :
    ∀ t : ℕ, F^[t] ∅ ⊆ S
  | 0 => Finset.empty_subset S
  | t + 1 => by
      rw [Function.iterate_succ_apply']
      exact Finset.Subset.trans (hF (iterate_subset_prefixed F hF S hS t)) hS

/-- Part 1: `lfpFin F = F^[|α|] ∅` is the exact least fixed point of any monotone operator `F`. -/
theorem lfpFin_spec (α : Type) [Fintype α] [DecidableEq α]
    (F : Finset α → Finset α) (hF : IsMonotoneOp F) :
    F (lfpFin F) = lfpFin F ∧ (∀ S : Finset α, F S ⊆ S → lfpFin F ⊆ S) := by
  obtain ⟨t, ht_le, ht_eq⟩ := iterate_stabilizes F hF
  have hfix : F (lfpFin F) = lfpFin F := by
    unfold lfpFin
    rw [← Function.iterate_succ_apply' F (Fintype.card α) ∅]
    have h1 : (Fintype.card α).succ = t + (Fintype.card α - t + 1) := by omega
    have h2 : Fintype.card α = t + (Fintype.card α - t) := by omega
    rw [h1, iterate_eq_of_eq_succ F t ht_eq, h2, iterate_eq_of_eq_succ F t ht_eq]
  exact ⟨hfix, fun S hS => iterate_subset_prefixed F hF S hS (Fintype.card α)⟩

lemma iterate_ge_eq_lfpFin {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset α → Finset α) (hF : IsMonotoneOp F) (T : ℕ) (hT : Fintype.card α ≤ T) :
    F^[T] ∅ = lfpFin F := by
  obtain ⟨t, ht_le, ht_eq⟩ := iterate_stabilizes F hF
  unfold lfpFin
  have h1 : T = t + (T - t) := by omega
  have h2 : Fintype.card α = t + (Fintype.card α - t) := by omega
  rw [h1, iterate_eq_of_eq_succ F t ht_eq, h2, iterate_eq_of_eq_succ F t ht_eq]

/-! ### Section 2: Monotonicity of `FOLFP` Evaluation -/

/-- Helper step operator for `lfp`. -/
noncomputable def lfpStep {k n m : ℕ} (E : FinGraph n) (env : Fin m → Finset (Fin k → Fin n))
    (φ : FOLFP k (m + 1)) (S : Finset (Fin k → Fin n)) : Finset (Fin k → Fin n) :=
  @Finset.filter _ (fun τ => eval E (Fin.cons S env) τ φ)
    (fun _ => Classical.propDecidable _) Finset.univ

lemma mem_lfpStep_iff {k n m : ℕ} (E : FinGraph n) (env : Fin m → Finset (Fin k → Fin n))
    (φ : FOLFP k (m + 1)) (S : Finset (Fin k → Fin n)) (τ : Fin k → Fin n) :
    τ ∈ lfpStep E env φ S ↔ eval E (Fin.cons S env) τ φ := by
  simp [lfpStep]

lemma eval_lfp_eq {k n m : ℕ} (E : FinGraph n) (env : Fin m → Finset (Fin k → Fin n))
    (ρ : Fin k → Fin n) (φ : FOLFP k (m + 1)) (σ : Fin k → Fin k) :
    eval E env ρ (.lfp φ σ) ↔ (ρ ∘ σ) ∈ lfpFin (lfpStep E env φ) := Iff.rfl

/-- Every `FOLFP` formula is monotone in all relation variables in `env`. -/
lemma eval_mono {k n : ℕ} (E : FinGraph n) :
    ∀ {m : ℕ} (φ : FOLFP k m) {env₁ env₂ : Fin m → Finset (Fin k → Fin n)},
      (∀ r : Fin m, env₁ r ⊆ env₂ r) →
      ∀ ρ : Fin k → Fin n, eval E env₁ ρ φ → eval E env₂ ρ φ
  | _, .eq _ _, _, _, _, _, h => h
  | _, .neq _ _, _, _, _, _, h => h
  | _, .edge _ _, _, _, _, _, h => h
  | _, .nedge _ _, _, _, _, _, h => h
  | _, .rvar r _, _, _, hsub, _, h => hsub r h
  | _, .conj φ ψ, _, _, hsub, ρ, h => by
      simp only [eval] at h ⊢
      exact ⟨eval_mono E φ hsub ρ h.1, eval_mono E ψ hsub ρ h.2⟩
  | _, .disj φ ψ, _, _, hsub, ρ, h => by
      simp only [eval] at h ⊢
      exact h.elim (fun h1 => Or.inl (eval_mono E φ hsub ρ h1))
        (fun h2 => Or.inr (eval_mono E ψ hsub ρ h2))
  | _, .ex x φ, _, _, hsub, ρ, h => by
      simp only [eval] at h ⊢
      obtain ⟨a, ha⟩ := h
      exact ⟨a, eval_mono E φ hsub (Function.update ρ x a) ha⟩
  | _, .all x φ, _, _, hsub, ρ, h => by
      simp only [eval] at h ⊢
      intro a
      exact eval_mono E φ hsub (Function.update ρ x a) (h a)
  | _, .lfp φ σ, env₁, env₂, hsub, ρ, h => by
      rw [eval_lfp_eq] at h ⊢
      have hstep_le : ∀ (S₁ S₂ : Finset (Fin k → Fin n)), S₁ ⊆ S₂ →
          lfpStep E env₁ φ S₁ ⊆ lfpStep E env₂ φ S₂ := by
        intro S₁ S₂ hS τ hτ
        rw [mem_lfpStep_iff] at hτ ⊢
        refine eval_mono E φ ?_ τ hτ
        intro r
        cases r using Fin.cases with
        | zero => simpa using hS
        | succ j => simpa using hsub j
      have hiter : ∀ t : ℕ, (lfpStep E env₁ φ)^[t] ∅ ⊆ (lfpStep E env₂ φ)^[t] ∅ := by
        intro t
        induction t with
        | zero => exact Finset.Subset.refl _
        | succ t ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            exact hstep_le _ _ ih
      exact hiter (Fintype.card (Fin k → Fin n)) h

lemma lfpStep_mono {k n m : ℕ} (E : FinGraph n) (env : Fin m → Finset (Fin k → Fin n))
    (φ : FOLFP k (m + 1)) :
    IsMonotoneOp (lfpStep E env φ) := by
  intro S₁ S₂ hS τ hτ
  rw [mem_lfpStep_iff] at hτ ⊢
  refine eval_mono E φ ?_ τ hτ
  intro r
  cases r using Fin.cases with
  | zero => simpa using hS
  | succ j => exact Finset.Subset.refl _

/-! ### Section 3: Exact Isomorphism Invariance of `FO(LFP)` -/

/-- Environment compatibility under a graph isomorphism `e : Fin n₁ ≃ Fin n₂`. -/
def EnvIsoCompat {k n₁ n₂ m : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (env₁ : Fin m → Finset (Fin k → Fin n₁))
    (env₂ : Fin m → Finset (Fin k → Fin n₂)) : Prop :=
  ∀ (r : Fin m) (ρ : Fin k → Fin n₁), ρ ∈ env₁ r ↔ (e ∘ ρ) ∈ env₂ r

lemma eval_iso_aux {k n₁ n₂ : ℕ} (E₁ : FinGraph n₁) (E₂ : FinGraph n₂)
    (e : Fin n₁ ≃ Fin n₂) (he : IsGraphIso E₁ E₂ e) :
    ∀ {m : ℕ} (φ : FOLFP k m)
      (env₁ : Fin m → Finset (Fin k → Fin n₁))
      (env₂ : Fin m → Finset (Fin k → Fin n₂)),
      EnvIsoCompat e env₁ env₂ →
      ∀ ρ : Fin k → Fin n₁, eval E₁ env₁ ρ φ ↔ eval E₂ env₂ (e ∘ ρ) φ
  | _, .eq i j, _, _, _, ρ => by
      simp [eval, e.injective.eq_iff]
  | _, .neq i j, _, _, _, ρ => by
      simp [eval, e.injective.eq_iff]
  | _, .edge i j, _, _, _, ρ => by
      simp [eval, he (ρ i) (ρ j)]
  | _, .nedge i j, _, _, _, ρ => by
      simp [eval, he (ρ i) (ρ j)]
  | _, .rvar r σ, env₁, env₂, hcompat, ρ => by
      change (ρ ∘ σ) ∈ env₁ r ↔ ((e ∘ ρ) ∘ σ) ∈ env₂ r
      exact hcompat r (ρ ∘ σ)
  | _, .conj φ ψ, env₁, env₂, hcompat, ρ =>
      and_congr (eval_iso_aux E₁ E₂ e he φ env₁ env₂ hcompat ρ)
        (eval_iso_aux E₁ E₂ e he ψ env₁ env₂ hcompat ρ)
  | _, .disj φ ψ, env₁, env₂, hcompat, ρ =>
      or_congr (eval_iso_aux E₁ E₂ e he φ env₁ env₂ hcompat ρ)
        (eval_iso_aux E₁ E₂ e he ψ env₁ env₂ hcompat ρ)
  | _, .ex x φ, env₁, env₂, hcompat, ρ => by
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨e a, ?_⟩
        have hupd : Function.update (e ∘ ρ) x (e a) = e ∘ Function.update ρ x a := by
          ext i; by_cases hi : i = x <;> simp [Function.update, hi]
        rw [hupd]
        exact (eval_iso_aux E₁ E₂ e he φ env₁ env₂ hcompat (Function.update ρ x a)).mp ha
      · rintro ⟨b, hb⟩
        refine ⟨e.symm b, ?_⟩
        have hupd : Function.update (e ∘ ρ) x b = e ∘ Function.update ρ x (e.symm b) := by
          ext i; by_cases hi : i = x <;> simp [Function.update, hi]
        rw [hupd] at hb
        exact (eval_iso_aux E₁ E₂ e he φ env₁ env₂ hcompat (Function.update ρ x (e.symm b))).mpr hb
  | _, .all x φ, env₁, env₂, hcompat, ρ => by
      constructor
      · intro hall b
        have hupd : Function.update (e ∘ ρ) x b = e ∘ Function.update ρ x (e.symm b) := by
          ext i; by_cases hi : i = x <;> simp [Function.update, hi]
        rw [hupd]
        exact (eval_iso_aux E₁ E₂ e he φ env₁ env₂ hcompat (Function.update ρ x (e.symm b))).mp
          (hall (e.symm b))
      · intro hall a
        have hupd : Function.update (e ∘ ρ) x (e a) = e ∘ Function.update ρ x a := by
          ext i; by_cases hi : i = x <;> simp [Function.update, hi]
        have hb := hall (e a)
        rw [hupd] at hb
        exact (eval_iso_aux E₁ E₂ e he φ env₁ env₂ hcompat (Function.update ρ x a)).mpr hb
  | _, .lfp φ σ, env₁, env₂, hcompat, ρ => by
      rw [eval_lfp_eq, eval_lfp_eq]
      have hcard_eq : Fintype.card (Fin k → Fin n₁) = Fintype.card (Fin k → Fin n₂) := by
        simp [Fintype.card_eq.mpr ⟨e⟩]
      have hiter : ∀ t : ℕ, ∀ τ : Fin k → Fin n₁,
          τ ∈ (lfpStep E₁ env₁ φ)^[t] ∅ ↔ (e ∘ τ) ∈ (lfpStep E₂ env₂ φ)^[t] ∅ := by
        intro t
        induction t with
        | zero => intro τ; simp
        | succ t ih =>
            intro τ
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              mem_lfpStep_iff, mem_lfpStep_iff]
            refine eval_iso_aux E₁ E₂ e he φ _ _ ?_ τ
            intro r τ'
            cases r using Fin.cases with
            | zero => simpa using ih τ'
            | succ j => simpa using hcompat j τ'
      unfold lfpFin
      rw [← hcard_eq]
      exact hiter (Fintype.card (Fin k → Fin n₁)) (ρ ∘ σ)

/-- Part 2: Every `FOLFP k 0` formula is invariant under all graph isomorphisms. -/
theorem eval_iso_invariant (k n₁ n₂ : ℕ) (E₁ : FinGraph n₁) (E₂ : FinGraph n₂)
    (e : Fin n₁ ≃ Fin n₂) (he : IsGraphIso E₁ E₂ e)
    (φ : FOLFP k 0) (ρ : Fin k → Fin n₁) :
    eval E₁ Fin.elim0 ρ φ ↔ eval E₂ Fin.elim0 (e ∘ ρ) φ :=
  eval_iso_aux E₁ E₂ e he φ Fin.elim0 Fin.elim0 (fun r => Fin.elim0 r) ρ

/-! ### Section 4: `FO(LFP)` Expressive Power (`s-t` Reachability) -/

/-- Part 3: `reachFormula` defines exact directed graph reachability (`Relation.ReflTransGen`). -/
theorem reachFormula_spec (n : ℕ) (E : FinGraph n) (u v w : Fin n) :
    eval E Fin.elim0 ![u, v, w] reachFormula ↔
      Relation.ReflTransGen (fun a b => E a b = true) u v := by
  let body : FOLFP 3 1 := .disj (.eq 0 1) (.ex 2 (.conj (.edge 0 2) (.rvar 0 ![2, 1, 2])))
  let F := lfpStep E Fin.elim0 body
  have hFmono : IsMonotoneOp F := lfpStep_mono E Fin.elim0 body
  obtain ⟨hFfix, hFleast⟩ := lfpFin_spec (Fin 3 → Fin n) F hFmono
  have hmem_step : ∀ (S : Finset (Fin 3 → Fin n)) (τ : Fin 3 → Fin n),
      τ ∈ F S ↔ τ 0 = τ 1 ∨ ∃ z : Fin n, E (τ 0) z = true ∧ ![z, τ 1, z] ∈ S := by
    intro S τ
    rw [mem_lfpStep_iff]
    simp only [body, eval, Fin.cons_zero]
    constructor
    · rintro (heq | ⟨z, hedge, hr⟩)
      · exact Or.inl heq
      · right
        refine ⟨z, ?_, ?_⟩
        · simpa [Function.update] using hedge
        · have hcomp : Function.update τ 2 z ∘ ![2, 1, 2] = ![z, τ 1, z] := by
            ext i; fin_cases i <;> simp [Function.update]
          rwa [← hcomp]
    · rintro (heq | ⟨z, hedge, hr⟩)
      · exact Or.inl heq
      · right
        refine ⟨z, ?_, ?_⟩
        · simpa [Function.update] using hedge
        · have hcomp : Function.update τ 2 z ∘ ![2, 1, 2] = ![z, τ 1, z] := by
            ext i; fin_cases i <;> simp [Function.update]
          rwa [hcomp]
  have hgoal_eq : eval E Fin.elim0 ![u, v, w] reachFormula ↔ ![u, v, w] ∈ lfpFin F := Iff.rfl
  rw [hgoal_eq]
  constructor
  · intro hmem
    let R : Finset (Fin 3 → Fin n) :=
      @Finset.filter _ (fun τ => Relation.ReflTransGen (fun a b => E a b = true) (τ 0) (τ 1))
        (fun _ => Classical.propDecidable _) Finset.univ
    have hpre : F R ⊆ R := by
      intro τ hτ
      rw [hmem_step] at hτ
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      rcases hτ with heq | ⟨z, hedge, hz⟩
      · rw [heq]
      · exact Relation.ReflTransGen.head hedge (by simpa using hz)
    have hsub := hFleast R hpre hmem
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hsub
    simpa using hsub
  · intro hreach
    have hgen : ∀ a b : Fin n, Relation.ReflTransGen (fun x y => E x y = true) a b →
        ∀ c : Fin n, ![a, b, c] ∈ lfpFin F := by
      intro a b hab
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl =>
          intro c
          rw [← hFfix, hmem_step]
          exact Or.inl rfl
      | head hedge _ ih =>
          intro c
          rw [← hFfix, hmem_step]
          exact Or.inr ⟨_, hedge, ih _⟩
    exact hgen u v hreach w

/-! ### Section 5: Chandra–Harel / Immerman Unordered Parity (`EVEN`) Inexpressibility -/

/-- Compatibility of two relation environments across sizes `n₁, n₂` with respect to
equality types of `k`-tuples. -/
def EnvEqCompat {k n₁ n₂ m : ℕ}
    (env₁ : Fin m → Finset (Fin k → Fin n₁))
    (env₂ : Fin m → Finset (Fin k → Fin n₂)) : Prop :=
  ∀ (r : Fin m) (ρ₁ : Fin k → Fin n₁) (ρ₂ : Fin k → Fin n₂),
    SameEqType ρ₁ ρ₂ → (ρ₁ ∈ env₁ r ↔ ρ₂ ∈ env₂ r)

lemma sameEqType_symm {k n₁ n₂ : ℕ} {ρ₁ : Fin k → Fin n₁} {ρ₂ : Fin k → Fin n₂}
    (h : SameEqType ρ₁ ρ₂) : SameEqType ρ₂ ρ₁ :=
  fun i j => (h i j).symm

/-- Key back-and-forth extension lemma on unordered pure sets `Fin n₁, Fin n₂` (`n₂ ≥ k`):
every 1-variable update of `ρ₁` can be matched by a 1-variable update of `ρ₂` preserving
equality type. -/
lemma extend_sameEqType {k n₁ n₂ : ℕ} (hn₂ : k ≤ n₂)
    {ρ₁ : Fin k → Fin n₁} {ρ₂ : Fin k → Fin n₂} (hρ : SameEqType ρ₁ ρ₂)
    (x : Fin k) (a : Fin n₁) :
    ∃ b : Fin n₂, SameEqType (Function.update ρ₁ x a) (Function.update ρ₂ x b) := by
  by_cases hex : ∃ i : Fin k, i ≠ x ∧ ρ₁ i = a
  · obtain ⟨i, hix, hia⟩ := hex
    refine ⟨ρ₂ i, fun u v => ?_⟩
    by_cases hux : u = x <;> by_cases hvx : v = x
    · subst hux; subst hvx; simp
    · subst hux
      simp only [Function.update_self, Function.update_of_ne hvx, ← hia]
      exact hρ i v
    · subst hvx
      simp only [Function.update_self, Function.update_of_ne hux, ← hia]
      exact hρ u i
    · simp only [Function.update_of_ne hux, Function.update_of_ne hvx]
      exact hρ u v
  · push Not at hex
    let img : Finset (Fin n₂) := (Finset.univ.erase x).image ρ₂
    have hcard_lt : img.card < (Finset.univ : Finset (Fin n₂)).card := by
      have h1 : img.card ≤ (Finset.univ.erase x).card := Finset.card_image_le
      have h2 : (Finset.univ.erase x).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      have hkpos : 0 < k := Fin.pos x
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    have hne : (Finset.univ \ img).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      have := Finset.card_le_card hsub
      omega
    obtain ⟨b, hb⟩ := hne
    have hb_fresh : ∀ i : Fin k, i ≠ x → ρ₂ i ≠ b := by
      intro i hix heq
      have hb_not_img : b ∉ img := (Finset.mem_sdiff.mp hb).2
      apply hb_not_img
      exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hix, Finset.mem_univ i⟩, heq⟩
    refine ⟨b, fun u v => ?_⟩
    by_cases hux : u = x <;> by_cases hvx : v = x
    · subst hux; subst hvx; simp
    · subst hux
      simp only [Function.update_self, Function.update_of_ne hvx]
      have h1 : a ≠ ρ₁ v := (hex v hvx).symm
      have h2 : b ≠ ρ₂ v := (hb_fresh v hvx).symm
      simp [h1, h2]
    · subst hvx
      simp only [Function.update_self, Function.update_of_ne hux]
      have h1 : ρ₁ u ≠ a := hex u hux
      have h2 : ρ₂ u ≠ b := hb_fresh u hux
      simp [h1, h2]
    · simp only [Function.update_of_ne hux, Function.update_of_ne hvx]
      exact hρ u v

/-- Structural induction showing every `FOLFP k m` formula over `emptyGraph n` (`n ≥ k`)
depends ONLY on the equality type of its assignment, independent of domain size `n`. -/
lemma eval_emptyGraph_sameEqType {k n₁ n₂ : ℕ} (hn₁ : k ≤ n₁) (hn₂ : k ≤ n₂) :
    ∀ {m : ℕ} (φ : FOLFP k m)
      (env₁ : Fin m → Finset (Fin k → Fin n₁))
      (env₂ : Fin m → Finset (Fin k → Fin n₂)),
      EnvEqCompat env₁ env₂ →
      ∀ (ρ₁ : Fin k → Fin n₁) (ρ₂ : Fin k → Fin n₂),
        SameEqType ρ₁ ρ₂ →
        (eval (emptyGraph n₁) env₁ ρ₁ φ ↔ eval (emptyGraph n₂) env₂ ρ₂ φ)
  | _, .eq i j, _, _, _, _, _, hρ => hρ i j
  | _, .neq i j, _, _, _, _, _, hρ => not_congr (hρ i j)
  | _, .edge _ _, _, _, _, _, _, _ => Iff.rfl
  | _, .nedge _ _, _, _, _, _, _, _ => Iff.rfl
  | _, .rvar r σ, env₁, env₂, hcompat, ρ₁, ρ₂, hρ =>
      hcompat r (ρ₁ ∘ σ) (ρ₂ ∘ σ) (fun i j => hρ (σ i) (σ j))
  | _, .conj φ ψ, env₁, env₂, hcompat, ρ₁, ρ₂, hρ =>
      and_congr (eval_emptyGraph_sameEqType hn₁ hn₂ φ env₁ env₂ hcompat ρ₁ ρ₂ hρ)
        (eval_emptyGraph_sameEqType hn₁ hn₂ ψ env₁ env₂ hcompat ρ₁ ρ₂ hρ)
  | _, .disj φ ψ, env₁, env₂, hcompat, ρ₁, ρ₂, hρ =>
      or_congr (eval_emptyGraph_sameEqType hn₁ hn₂ φ env₁ env₂ hcompat ρ₁ ρ₂ hρ)
        (eval_emptyGraph_sameEqType hn₁ hn₂ ψ env₁ env₂ hcompat ρ₁ ρ₂ hρ)
  | _, .ex x φ, env₁, env₂, hcompat, ρ₁, ρ₂, hρ => by
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨b, hb⟩ := extend_sameEqType hn₂ hρ x a
        exact ⟨b, (eval_emptyGraph_sameEqType hn₁ hn₂ φ env₁ env₂ hcompat _ _ hb).mp ha⟩
      · rintro ⟨b, hb⟩
        obtain ⟨a, ha⟩ := extend_sameEqType hn₁ (sameEqType_symm hρ) x b
        exact ⟨a, (eval_emptyGraph_sameEqType hn₁ hn₂ φ env₁ env₂ hcompat _ _
          (sameEqType_symm ha)).mpr hb⟩
  | _, .all x φ, env₁, env₂, hcompat, ρ₁, ρ₂, hρ => by
      constructor
      · intro hall b
        obtain ⟨a, ha⟩ := extend_sameEqType hn₁ (sameEqType_symm hρ) x b
        exact (eval_emptyGraph_sameEqType hn₁ hn₂ φ env₁ env₂ hcompat _ _
          (sameEqType_symm ha)).mp (hall a)
      · intro hall a
        obtain ⟨b, hb⟩ := extend_sameEqType hn₂ hρ x a
        exact (eval_emptyGraph_sameEqType hn₁ hn₂ φ env₁ env₂ hcompat _ _ hb).mpr (hall b)
  | _, .lfp φ σ, env₁, env₂, hcompat, ρ₁, ρ₂, hρ => by
      rw [eval_lfp_eq, eval_lfp_eq]
      let F₁ := lfpStep (emptyGraph n₁) env₁ φ
      let F₂ := lfpStep (emptyGraph n₂) env₂ φ
      have hiter : ∀ t : ℕ, ∀ (τ₁ : Fin k → Fin n₁) (τ₂ : Fin k → Fin n₂),
          SameEqType τ₁ τ₂ → (τ₁ ∈ F₁^[t] ∅ ↔ τ₂ ∈ F₂^[t] ∅) := by
        intro t
        induction t with
        | zero => intro τ₁ τ₂ _; simp
        | succ t ih =>
            intro τ₁ τ₂ hτ
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              mem_lfpStep_iff, mem_lfpStep_iff]
            refine eval_emptyGraph_sameEqType hn₁ hn₂ φ _ _ ?_ τ₁ τ₂ hτ
            intro r σ₁ σ₂ hσ
            cases r using Fin.cases with
            | zero => simpa using ih σ₁ σ₂ hσ
            | succ j => simpa using hcompat j σ₁ σ₂ hσ
      let T : ℕ := max (Fintype.card (Fin k → Fin n₁)) (Fintype.card (Fin k → Fin n₂))
      have h1 : F₁^[T] ∅ = lfpFin F₁ :=
        iterate_ge_eq_lfpFin F₁ (lfpStep_mono _ _ _) T (le_max_left _ _)
      have h2 : F₂^[T] ∅ = lfpFin F₂ :=
        iterate_ge_eq_lfpFin F₂ (lfpStep_mono _ _ _) T (le_max_right _ _)
      rw [← h1, ← h2]
      exact hiter T (ρ₁ ∘ σ) (ρ₂ ∘ σ) (fun i j => hρ (σ i) (σ j))

/-- Part 4a: Unordered pure-set invariance of `FOLFP k 0` across all sizes `n₁, n₂ ≥ k`. -/
theorem emptyGraph_collapse (k n₁ n₂ : ℕ) (hn₁ : k ≤ n₁) (hn₂ : k ≤ n₂)
    (φ : FOLFP k 0) (ρ₁ : Fin k → Fin n₁) (ρ₂ : Fin k → Fin n₂)
    (hρ : SameEqType ρ₁ ρ₂) :
    eval (emptyGraph n₁) Fin.elim0 ρ₁ φ ↔ eval (emptyGraph n₂) Fin.elim0 ρ₂ φ :=
  eval_emptyGraph_sameEqType hn₁ hn₂ φ Fin.elim0 Fin.elim0 (fun r => Fin.elim0 r) ρ₁ ρ₂ hρ

/-- Part 4b: No `FO(LFP)` formula defines the PTIME class `EVEN` on unordered finite structures. -/
theorem folfp_cannot_define_even :
    ¬ ∃ (k : ℕ) (φ : FOLFP k 0),
      ∀ (n : ℕ) (ρ : Fin k → Fin n), eval (emptyGraph n) Fin.elim0 ρ φ ↔ Even n := by
  rintro ⟨k, φ, hdef⟩
  let n₁ : ℕ := 2 * k + 2
  let n₂ : ℕ := 2 * k + 1
  let ρ₁ : Fin k → Fin n₁ := fun _ => ⟨0, by omega⟩
  let ρ₂ : Fin k → Fin n₂ := fun _ => ⟨0, by omega⟩
  have hsame : SameEqType ρ₁ ρ₂ := fun _ _ => by simp [ρ₁, ρ₂]
  have hiff := emptyGraph_collapse k n₁ n₂ (by omega) (by omega) φ ρ₁ ρ₂ hsame
  rw [hdef n₁ ρ₁, hdef n₂ ρ₂] at hiff
  have heven : Even n₁ := ⟨k + 1, by omega⟩
  have hodd : ¬ Even n₂ := by
    rintro ⟨m, hm⟩
    omega
  exact hodd (hiff.mp heven)

/-! ### Main Theorem -/

theorem main_proof :
    (∀ (α : Type) [Fintype α] [DecidableEq α] (F : Finset α → Finset α),
      IsMonotoneOp F →
      F (lfpFin F) = lfpFin F ∧ (∀ S : Finset α, F S ⊆ S → lfpFin F ⊆ S)) ∧
    (∀ (k n₁ n₂ : ℕ) (E₁ : FinGraph n₁) (E₂ : FinGraph n₂) (e : Fin n₁ ≃ Fin n₂),
      IsGraphIso E₁ E₂ e →
      ∀ (φ : FOLFP k 0) (ρ : Fin k → Fin n₁),
        eval E₁ Fin.elim0 ρ φ ↔ eval E₂ Fin.elim0 (e ∘ ρ) φ) ∧
    (∀ (n : ℕ) (E : FinGraph n) (u v w : Fin n),
      eval E Fin.elim0 ![u, v, w] reachFormula ↔
        Relation.ReflTransGen (fun a b => E a b = true) u v) ∧
    (∀ (k n₁ n₂ : ℕ), k ≤ n₁ → k ≤ n₂ →
      ∀ (φ : FOLFP k 0) (ρ₁ : Fin k → Fin n₁) (ρ₂ : Fin k → Fin n₂),
        SameEqType ρ₁ ρ₂ →
        (eval (emptyGraph n₁) Fin.elim0 ρ₁ φ ↔ eval (emptyGraph n₂) Fin.elim0 ρ₂ φ)) ∧
    (¬ ∃ (k : ℕ) (φ : FOLFP k 0),
      ∀ (n : ℕ) (ρ : Fin k → Fin n), eval (emptyGraph n) Fin.elim0 ρ φ ↔ Even n) :=
  ⟨fun α _ _ => lfpFin_spec α, eval_iso_invariant, reachFormula_spec,
    emptyGraph_collapse, folfp_cannot_define_even⟩

end OMA.S_logic_capturing_ptime

theorem OMA.solution :
    type_of% @OMA.S_logic_capturing_ptime.main :=
  OMA.S_logic_capturing_ptime.main_proof
