import OMAStatements.S_c2_interpolant_existence_decidable
import Mathlib

namespace OMA.S_c2_interpolant_existence_decidable

/-! ### Section 1: Basic Semantic Lemmas for `C²` -/

lemma eval_indep_of_freeVars (M : Struct) :
    ∀ (φ : C2Formula) (ax ay ax' ay' : M.U),
      (∀ v ∈ freeVars φ, pick ax ay v = pick ax' ay' v) →
      (eval M ax ay φ ↔ eval M ax' ay' φ)
  | .top, _, _, _, _, _ => Iff.rfl
  | .bot, _, _, _, _, _ => Iff.rfl
  | .eq v₁ v₂, ax, ay, ax', ay', h => by
      have h1 : pick ax ay v₁ = pick ax' ay' v₁ := h v₁ (by simp [freeVars])
      have h2 : pick ax ay v₂ = pick ax' ay' v₂ := h v₂ (by simp [freeVars])
      simp [eval, h1, h2]
  | .unary p v, ax, ay, ax', ay', h => by
      have h1 : pick ax ay v = pick ax' ay' v := h v (by simp [freeVars])
      simp [eval, h1]
  | .binary r v₁ v₂, ax, ay, ax', ay', h => by
      have h1 : pick ax ay v₁ = pick ax' ay' v₁ := h v₁ (by simp [freeVars])
      have h2 : pick ax ay v₂ = pick ax' ay' v₂ := h v₂ (by simp [freeVars])
      simp [eval, h1, h2]
  | .neg φ, ax, ay, ax', ay', h => by
      simp only [eval]
      exact not_congr (eval_indep_of_freeVars M φ ax ay ax' ay' h)
  | .and φ ψ, ax, ay, ax', ay', h => by
      simp only [eval]
      exact and_congr
        (eval_indep_of_freeVars M φ ax ay ax' ay' (fun v hv => h v (by simp [freeVars, hv])))
        (eval_indep_of_freeVars M ψ ax ay ax' ay' (fun v hv => h v (by simp [freeVars, hv])))
  | .or φ ψ, ax, ay, ax', ay', h => by
      simp only [eval]
      exact or_congr
        (eval_indep_of_freeVars M φ ax ay ax' ay' (fun v hv => h v (by simp [freeVars, hv])))
        (eval_indep_of_freeVars M ψ ax ay ax' ay' (fun v hv => h v (by simp [freeVars, hv])))
  | .existsGE k .x φ, ax, ay, ax', ay', h => by
      simp only [eval]
      constructor <;> rintro ⟨f, hf, hfe⟩ <;> refine ⟨f, hf, fun i => ?_⟩
      · exact (eval_indep_of_freeVars M φ (f i) ay (f i) ay' (fun v hv => by
          cases v
          · rfl
          · exact h .y (by simp [freeVars, hv]))).mp (hfe i)
      · exact (eval_indep_of_freeVars M φ (f i) ay (f i) ay' (fun v hv => by
          cases v
          · rfl
          · exact h .y (by simp [freeVars, hv]))).mpr (hfe i)
  | .existsGE k .y φ, ax, ay, ax', ay', h => by
      simp only [eval]
      constructor <;> rintro ⟨f, hf, hfe⟩ <;> refine ⟨f, hf, fun i => ?_⟩
      · exact (eval_indep_of_freeVars M φ ax (f i) ax' (f i) (fun v hv => by
          cases v
          · exact h .x (by simp [freeVars, hv])
          · rfl)).mp (hfe i)
      · exact (eval_indep_of_freeVars M φ ax (f i) ax' (f i) (fun v hv => by
          cases v
          · exact h .x (by simp [freeVars, hv])
          · rfl)).mpr (hfe i)

lemma eval_sentence (M : Struct) {φ : C2Formula} (hφ : IsSentence φ) (ax ay ax' ay' : M.U) :
    eval M ax ay φ ↔ eval M ax' ay' φ :=
  eval_indep_of_freeVars M φ ax ay ax' ay' (fun v hv => by rw [hφ] at hv; simp at hv)

lemma models_sentence_iff (M : Struct) {φ : C2Formula} (hφ : IsSentence φ) (u : M.U) :
    Models M φ ↔ eval M u u φ := by
  constructor
  · intro h; exact h u u
  · intro h ax ay; exact (eval_sentence M hφ u u ax ay).mp h

lemma models_neg_sentence (M : Struct) {φ : C2Formula} (hφ : IsSentence φ) :
    Models M (.neg φ) ↔ ¬ Models M φ := by
  obtain ⟨u⟩ := M.nonempty
  rw [models_sentence_iff M hφ u, models_sentence_iff M (show IsSentence (.neg φ) from hφ) u]
  rfl

lemma mem_unarySyms_iff (p : ℕ) : ∀ φ : C2Formula, p ∈ unarySyms φ ↔ Sum.inl p ∈ sig φ
  | .top | .bot | .eq _ _ | .binary _ _ _ => by simp [unarySyms, sig]
  | .unary q _ => by simp [unarySyms, sig]
  | .neg φ => mem_unarySyms_iff p φ
  | .and φ ψ | .or φ ψ => by
      simp [unarySyms, sig, mem_unarySyms_iff p φ, mem_unarySyms_iff p ψ]
  | .existsGE _ _ φ => mem_unarySyms_iff p φ

lemma isMonadic_neg {φ : C2Formula} (h : IsMonadic (.neg φ)) : IsMonadic φ := h

lemma isMonadic_and_left {φ ψ : C2Formula} (h : IsMonadic (.and φ ψ)) : IsMonadic φ :=
  fun r hr => h r (by simp [sig, hr])

lemma isMonadic_and_right {φ ψ : C2Formula} (h : IsMonadic (.and φ ψ)) : IsMonadic ψ :=
  fun r hr => h r (by simp [sig, hr])

lemma isMonadic_or_left {φ ψ : C2Formula} (h : IsMonadic (.or φ ψ)) : IsMonadic φ :=
  fun r hr => h r (by simp [sig, hr])

lemma isMonadic_or_right {φ ψ : C2Formula} (h : IsMonadic (.or φ ψ)) : IsMonadic ψ :=
  fun r hr => h r (by simp [sig, hr])

lemma isMonadic_existsGE {k : ℕ} {v : Var2} {φ : C2Formula} (h : IsMonadic (.existsGE k v φ)) :
    IsMonadic φ := h

/-! ### Section 2: Failure of Craig Interpolation in Full `C²` -/

section CIPFailure

/-- Atomic 2-type equivalence for a single binary relation `R_0`. -/
def sameType2 (M₁ M₂ : Struct) (u v : M₁.U) (u' v' : M₂.U) : Prop :=
  (u = v ↔ u' = v') ∧
  (M₁.binary 0 u v ↔ M₂.binary 0 u' v') ∧
  (M₁.binary 0 v u ↔ M₂.binary 0 v' u')

lemma sameType2_swap (M₁ M₂ : Struct) {u v : M₁.U} {u' v' : M₂.U}
    (h : sameType2 M₁ M₂ u v u' v') : sameType2 M₁ M₂ v u v' u' :=
  ⟨by rw [eq_comm, eq_comm (a := v')]; exact h.1, h.2.2, h.2.1⟩

/-- Counting 2-bisimulation invariance theorem for `C²` over `{R_0}`:
if every `(u, u')` admits a bijection `e : M₁.U ≃ M₂.U` preserving atomic 2-types with `(u, u')`,
then `M₁` and `M₂` satisfy the exact same `C²({R_0})`-formulas on any atomic-2-type-equivalent pair. -/
lemma eval_of_counting_bisim (M₁ M₂ : Struct)
    (hbisim : ∀ (u : M₁.U) (u' : M₂.U), ∃ e : M₁.U ≃ M₂.U, ∀ w : M₁.U, sameType2 M₁ M₂ u w u' (e w)) :
    ∀ (φ : C2Formula), sig φ ⊆ {Sum.inr 0} →
      ∀ (u v : M₁.U) (u' v' : M₂.U), sameType2 M₁ M₂ u v u' v' →
        (eval M₁ u v φ ↔ eval M₂ u' v' φ)
  | .top, _, _, _, _, _, _ => Iff.rfl
  | .bot, _, _, _, _, _, _ => Iff.rfl
  | .eq v₁ v₂, _, u, v, u', v', h => by
      cases v₁ <;> cases v₂ <;> simp [eval, pick]
      · exact h.1
      · exact (sameType2_swap M₁ M₂ h).1
  | .unary p _, hsig, _, _, _, _, _ => by
      have hp : (Sum.inl p : ℕ ⊕ ℕ) ∈ ({Sum.inr 0} : Finset (ℕ ⊕ ℕ)) :=
        hsig (by simp [sig])
      simp at hp
  | .binary r v₁ v₂, hsig, u, v, u', v', h => by
      have hr : r = 0 := by
        have hmem : (Sum.inr r : ℕ ⊕ ℕ) ∈ ({Sum.inr 0} : Finset (ℕ ⊕ ℕ)) :=
          hsig (by simp [sig])
        simpa using hmem
      subst hr
      cases v₁ <;> cases v₂
      · -- `(x, x)` vs `(x, x)`: wait — check reflexivity! Wait: `sameType2` on `(u, u)` vs `(u', u')`!
        obtain ⟨e, he⟩ := hbisim u u'
        have hself : e u = u' := ((he u).1.mp rfl).symm
        have := (he u).2.1
        rw [hself] at this
        simpa [eval, pick] using this
      · simpa [eval, pick] using h.2.1
      · simpa [eval, pick] using h.2.2
      · obtain ⟨e, he⟩ := hbisim v v'
        have hself : e v = v' := ((he v).1.mp rfl).symm
        have := (he v).2.1
        rw [hself] at this
        simpa [eval, pick] using this
  | .neg φ, hsig, u, v, u', v', h =>
      not_congr (eval_of_counting_bisim M₁ M₂ hbisim φ hsig u v u' v' h)
  | .and φ ψ, hsig, u, v, u', v', h => by
      have h1 : sig φ ⊆ {Sum.inr 0} := fun s hs => hsig (by simp [sig, hs])
      have h2 : sig ψ ⊆ {Sum.inr 0} := fun s hs => hsig (by simp [sig, hs])
      exact and_congr
        (eval_of_counting_bisim M₁ M₂ hbisim φ h1 u v u' v' h)
        (eval_of_counting_bisim M₁ M₂ hbisim ψ h2 u v u' v' h)
  | .or φ ψ, hsig, u, v, u', v', h => by
      have h1 : sig φ ⊆ {Sum.inr 0} := fun s hs => hsig (by simp [sig, hs])
      have h2 : sig ψ ⊆ {Sum.inr 0} := fun s hs => hsig (by simp [sig, hs])
      exact or_congr
        (eval_of_counting_bisim M₁ M₂ hbisim φ h1 u v u' v' h)
        (eval_of_counting_bisim M₁ M₂ hbisim ψ h2 u v u' v' h)
  | .existsGE k .x φ, hsig, u, v, u', v', _ => by
      obtain ⟨e, he⟩ := hbisim v v'
      simp only [eval]
      constructor
      · rintro ⟨f, hf, hfe⟩
        refine ⟨e ∘ f, e.injective.comp hf, fun i => ?_⟩
        exact (eval_of_counting_bisim M₁ M₂ hbisim φ hsig (f i) v (e (f i)) v'
          (sameType2_swap M₁ M₂ (he (f i)))).mp (hfe i)
      · rintro ⟨f, hf, hfe⟩
        refine ⟨e.symm ∘ f, e.symm.injective.comp hf, fun i => ?_⟩
        have hst := sameType2_swap M₁ M₂ (he (e.symm (f i)))
        rw [Equiv.apply_symm_apply] at hst
        exact (eval_of_counting_bisim M₁ M₂ hbisim φ hsig (e.symm (f i)) v (f i) v' hst).mpr (hfe i)
  | .existsGE k .y φ, hsig, u, v, u', v', _ => by
      obtain ⟨e, he⟩ := hbisim u u'
      simp only [eval]
      constructor
      · rintro ⟨f, hf, hfe⟩
        refine ⟨e ∘ f, e.injective.comp hf, fun i => ?_⟩
        exact (eval_of_counting_bisim M₁ M₂ hbisim φ hsig u (f i) u' (e (f i))
          (he (f i))).mp (hfe i)
      · rintro ⟨f, hf, hfe⟩
        refine ⟨e.symm ∘ f, e.symm.injective.comp hf, fun i => ?_⟩
        have hst := he (e.symm (f i))
        rw [Equiv.apply_symm_apply] at hst
        exact (eval_of_counting_bisim M₁ M₂ hbisim φ hsig u (e.symm (f i)) u' (f i) hst).mpr (hfe i)

/-- Directed edge relation of `C₃ ⊔ C₃` on `Fin 6`. -/
def relTwo3 (a b : Fin 6) : Prop :=
  (a.val < 3 ∧ b.val = (a.val + 1) % 3) ∨ (3 ≤ a.val ∧ b.val = 3 + (a.val - 3 + 1) % 3)

instance : DecidableRel relTwo3 := fun a b => by unfold relTwo3; infer_instance

/-- Directed edge relation of `C₆` on `Fin 6`. -/
def relSix (a b : Fin 6) : Prop :=
  b.val = (a.val + 1) % 6

instance : DecidableRel relSix := fun a b => by unfold relSix; infer_instance

/-- Structure `C₃ ⊔ C₃` expanded with `Q₁ = {0}`, `Q₂ = {1}`, `Q₃ = {2}`. -/
def M_two3 : Struct where
  U := Fin 6
  nonempty := ⟨0⟩
  unary p a := (p = 1 ∧ a = 0) ∨ (p = 2 ∧ a = 1) ∨ (p = 3 ∧ a = 2)
  binary r a b := r = 0 ∧ relTwo3 a b

/-- Structure `C₆` expanded with 2-coloring `P(i) ↔ i % 2 = 0`. -/
def M_six : Struct where
  U := Fin 6
  nonempty := ⟨0⟩
  unary p a := p = 0 ∧ a.val % 2 = 0
  binary r a b := r = 0 ∧ relSix a b

/-- Automorphism of `C₃ ⊔ C₃` mapping `0 ↦ u`. -/
def rot1Fun (u i : Fin 6) : Fin 6 :=
  if u.val < 3 then
    if i.val < 3 then ⟨(i.val + u.val) % 3, by omega⟩ else i
  else
    if i.val < 3 then ⟨3 + (i.val + (u.val - 3)) % 3, by omega⟩
    else ⟨i.val - 3, by omega⟩

def rot1Inv (u i : Fin 6) : Fin 6 :=
  if u.val < 3 then
    if i.val < 3 then ⟨(i.val + (3 - u.val)) % 3, by omega⟩ else i
  else
    if hi : i.val < 3 then ⟨i.val + 3, by omega⟩
    else ⟨(i.val - 3 + (3 - (u.val - 3))) % 3, by omega⟩

def rot1 (u : Fin 6) : Fin 6 ≃ Fin 6 where
  toFun := rot1Fun u
  invFun := rot1Inv u
  left_inv i := by fin_cases u <;> fin_cases i <;> decide
  right_inv i := by fin_cases u <;> fin_cases i <;> decide

/-- Automorphism of `C₆` mapping `0 ↦ u'`. -/
def rot2 (u' : Fin 6) : Fin 6 ≃ Fin 6 := Equiv.addRight u'

lemma rot1_zero (u : Fin 6) : rot1 u 0 = u := by
  fin_cases u <;> decide

lemma rot1_rel (u a b : Fin 6) : relTwo3 (rot1 u a) (rot1 u b) ↔ relTwo3 a b := by
  fin_cases u <;> fin_cases a <;> fin_cases b <;> decide

lemma rot2_zero (u' : Fin 6) : rot2 u' 0 = u' := by
  fin_cases u' <;> decide

lemma rot2_rel (u' a b : Fin 6) : relSix (rot2 u' a) (rot2 u' b) ↔ relSix a b := by
  fin_cases u' <;> fin_cases a <;> fin_cases b <;> decide

lemma swap25_sameType2 (w : Fin 6) :
    sameType2 M_two3 M_six (0 : Fin 6) w (0 : Fin 6) (Equiv.swap (2 : Fin 6) 5 w) := by
  simp only [sameType2, M_two3, M_six, true_and]
  fin_cases w <;> decide

lemma counting_bisim_two3_six (u u' : Fin 6) :
    ∃ e : M_two3.U ≃ M_six.U, ∀ w : M_two3.U, sameType2 M_two3 M_six u w u' (e w) := by
  let e : Fin 6 ≃ Fin 6 := (rot1 u).symm.trans ((Equiv.swap (2 : Fin 6) 5).trans (rot2 u'))
  refine ⟨e, fun w => ?_⟩
  let w₀ : Fin 6 := (rot1 u).symm w
  have hw : w = rot1 u w₀ := ((rot1 u).apply_symm_apply w).symm
  have hbase := swap25_sameType2 w₀
  have h0u : rot1 u 0 = u := rot1_zero u
  have h0u' : rot2 u' 0 = u' := rot2_zero u'
  have hew : e w = rot2 u' (Equiv.swap (2 : Fin 6) 5 w₀) := rfl
  simp only [sameType2, M_two3, M_six, true_and] at hbase ⊢
  refine ⟨?_, ?_, ?_⟩
  · change u = w ↔ u' = e w
    rw [hew, hw]
    have hL : u = rot1 u w₀ ↔ 0 = w₀ := by
      calc u = rot1 u w₀ ↔ rot1 u 0 = rot1 u w₀ := by rw [h0u]
        _ ↔ 0 = w₀ := (rot1 u).apply_eq_iff_eq
    have hR : u' = rot2 u' (Equiv.swap (2 : Fin 6) 5 w₀) ↔ 0 = Equiv.swap (2 : Fin 6) 5 w₀ := by
      calc u' = rot2 u' (Equiv.swap (2 : Fin 6) 5 w₀) ↔
            rot2 u' 0 = rot2 u' (Equiv.swap (2 : Fin 6) 5 w₀) := by rw [h0u']
        _ ↔ 0 = Equiv.swap (2 : Fin 6) 5 w₀ := (rot2 u').apply_eq_iff_eq
    rw [hL, hR]; exact hbase.1
  · change relTwo3 u w ↔ relSix u' (e w)
    rw [hew, hw]
    have hL : relTwo3 u (rot1 u w₀) ↔ relTwo3 0 w₀ := by
      calc relTwo3 u (rot1 u w₀) ↔ relTwo3 (rot1 u 0) (rot1 u w₀) := by rw [h0u]
        _ ↔ relTwo3 0 w₀ := rot1_rel u 0 w₀
    have hR : relSix u' (rot2 u' (Equiv.swap (2 : Fin 6) 5 w₀)) ↔ relSix 0 (Equiv.swap (2 : Fin 6) 5 w₀) := by
      calc relSix u' (rot2 u' (Equiv.swap (2 : Fin 6) 5 w₀)) ↔
            relSix (rot2 u' 0) (rot2 u' (Equiv.swap (2 : Fin 6) 5 w₀)) := by rw [h0u']
        _ ↔ relSix 0 (Equiv.swap (2 : Fin 6) 5 w₀) := rot2_rel u' 0 _
    rw [hL, hR]; exact hbase.2.1
  · change relTwo3 w u ↔ relSix (e w) u'
    rw [hew, hw]
    have hL : relTwo3 (rot1 u w₀) u ↔ relTwo3 w₀ 0 := by
      calc relTwo3 (rot1 u w₀) u ↔ relTwo3 (rot1 u w₀) (rot1 u 0) := by rw [h0u]
        _ ↔ relTwo3 w₀ 0 := rot1_rel u w₀ 0
    have hR : relSix (rot2 u' (Equiv.swap (2 : Fin 6) 5 w₀)) u' ↔ relSix (Equiv.swap (2 : Fin 6) 5 w₀) 0 := by
      calc relSix (rot2 u' (Equiv.swap (2 : Fin 6) 5 w₀)) u' ↔
            relSix (rot2 u' (Equiv.swap (2 : Fin 6) 5 w₀)) (rot2 u' 0) := by rw [h0u']
        _ ↔ relSix (Equiv.swap (2 : Fin 6) 5 w₀) 0 := rot2_rel u' _ 0
    rw [hL, hR]; exact hbase.2.2

/-- Formula shorthands in `C²`. -/
def c2Imp (a b : C2Formula) : C2Formula := .or (.neg a) b
def c2Iff (a b : C2Formula) : C2Formula := .and (c2Imp a b) (c2Imp b a)
def c2Forall (v : Var2) (a : C2Formula) : C2Formula := .neg (.existsGE 1 v (.neg a))
def c2Exists (v : Var2) (a : C2Formula) : C2Formula := .existsGE 1 v a
def c2ExistsExact (k : ℕ) (v : Var2) (a : C2Formula) : C2Formula :=
  .and (.existsGE k v a) (.neg (.existsGE (k + 1) v a))

/-- `φ_cip`: `∀ x ∀ y, R₀(x, y) → (P₀(x) ↔ ¬ P₀(y))`. -/
def phiCIP : C2Formula :=
  c2Forall .x (c2Forall .y (c2Imp (.binary 0 .x .y) (c2Iff (.unary 0 .x) (.neg (.unary 0 .y)))))

/-- `negPsiCIP`: `Q₁` is a singleton, and `Q₁ →R₀ Q₂ →R₀ Q₃ →R₀ Q₁`. -/
def negPsiCIP : C2Formula :=
  .and (c2ExistsExact 1 .x (.unary 1 .x))
    (.and (c2Forall .x (c2Imp (.unary 1 .x) (c2Exists .y (.and (.binary 0 .x .y) (.unary 2 .y)))))
      (.and (c2Forall .x (c2Imp (.unary 2 .x) (c2Exists .y (.and (.binary 0 .x .y) (.unary 3 .y)))))
            (c2Forall .x (c2Imp (.unary 3 .x) (c2Exists .y (.and (.binary 0 .x .y) (.unary 1 .y)))))))

def psiCIP : C2Formula := .neg negPsiCIP

lemma phiCIP_isSentence : IsSentence phiCIP := by
  unfold IsSentence
  ext v; cases v <;> simp [phiCIP, c2Forall, c2Imp, c2Iff, freeVars]

lemma psiCIP_isSentence : IsSentence psiCIP := by
  unfold IsSentence
  ext v; cases v <;> simp [psiCIP, negPsiCIP, c2ExistsExact, c2Forall, c2Imp, c2Exists, freeVars]

lemma sig_inter_CIP : sig phiCIP ∩ sig psiCIP = {Sum.inr 0} := by
  ext s
  simp [phiCIP, psiCIP, negPsiCIP, c2Forall, c2Imp, c2Iff, c2ExistsExact, c2Exists, sig]

lemma eval_c2Forall_x (M : Struct) (ax ay : M.U) (a : C2Formula) :
    eval M ax ay (c2Forall .x a) ↔ ∀ u : M.U, eval M u ay a := by
  simp only [c2Forall, eval]
  constructor
  · intro h u
    by_contra hnu
    exact h ⟨fun _ => u, fun i j _ => Subsingleton.elim i j, fun _ => hnu⟩
  · rintro h ⟨f, _, hf⟩
    exact hf ⟨0, by omega⟩ (h (f ⟨0, by omega⟩))

lemma eval_c2Forall_y (M : Struct) (ax ay : M.U) (a : C2Formula) :
    eval M ax ay (c2Forall .y a) ↔ ∀ u : M.U, eval M ax u a := by
  simp only [c2Forall, eval]
  constructor
  · intro h u
    by_contra hnu
    exact h ⟨fun _ => u, fun i j _ => Subsingleton.elim i j, fun _ => hnu⟩
  · rintro h ⟨f, _, hf⟩
    exact hf ⟨0, by omega⟩ (h (f ⟨0, by omega⟩))

lemma eval_c2Exists_y (M : Struct) (ax ay : M.U) (a : C2Formula) :
    eval M ax ay (c2Exists .y a) ↔ ∃ u : M.U, eval M ax u a := by
  simp only [c2Exists, eval]
  constructor
  · rintro ⟨f, _, hf⟩; exact ⟨f ⟨0, by omega⟩, hf ⟨0, by omega⟩⟩
  · rintro ⟨u, hu⟩; exact ⟨fun _ => u, fun i j _ => Subsingleton.elim i j, fun _ => hu⟩

lemma eval_c2Imp (M : Struct) (ax ay : M.U) (a b : C2Formula) :
    eval M ax ay (c2Imp a b) ↔ (eval M ax ay a → eval M ax ay b) := by
  simp only [c2Imp, eval]; tauto

lemma eval_c2Iff (M : Struct) (ax ay : M.U) (a b : C2Formula) :
    eval M ax ay (c2Iff a b) ↔ (eval M ax ay a ↔ eval M ax ay b) := by
  simp only [c2Iff, eval, eval_c2Imp]; tauto

lemma entails_phiCIP_psiCIP : Entails phiCIP psiCIP := by
  intro M hphi
  rw [psiCIP, models_neg_sentence M (show IsSentence negPsiCIP from psiCIP_isSentence)]
  intro hnegpsi
  obtain ⟨u₀⟩ := M.nonempty
  have hphi' := hphi u₀ u₀
  simp only [phiCIP, eval_c2Forall_x, eval_c2Forall_y, eval_c2Imp, eval_c2Iff, eval, pick] at hphi'
  have hnp := hnegpsi u₀ u₀
  simp only [negPsiCIP, c2ExistsExact, eval, eval_c2Forall_x, eval_c2Imp, eval_c2Exists_y, pick] at hnp
  obtain ⟨⟨⟨f1, _, hf1⟩, huniq1⟩, h12, h23, h31⟩ := hnp
  let a₁ := f1 ⟨0, by omega⟩
  have ha1 : M.unary 1 a₁ := hf1 ⟨0, by omega⟩
  obtain ⟨a₂, hr12, ha2⟩ := h12 a₁ ha1
  obtain ⟨a₃, hr23, ha3⟩ := h23 a₂ ha2
  obtain ⟨a₁', hr31, ha1'⟩ := h31 a₃ ha3
  have ha1_eq : a₁' = a₁ := by
    by_contra hne
    apply huniq1
    refine ⟨fun i => if i.val = 0 then a₁ else a₁', ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i <;> simp_all
  rw [ha1_eq] at hr31
  have c1 := hphi' a₁ a₂ hr12
  have c2 := hphi' a₂ a₃ hr23
  have c3 := hphi' a₃ a₁ hr31
  tauto

lemma models_M_six_phiCIP : Models M_six phiCIP := by
  intro ax ay
  simp only [phiCIP, eval_c2Forall_x, eval_c2Forall_y, eval_c2Imp, eval_c2Iff, eval, pick]
  simp only [M_six, relSix, true_and]
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp_all

lemma models_M_two3_negPsiCIP : Models M_two3 negPsiCIP := by
  intro ax ay
  simp only [negPsiCIP, c2ExistsExact, eval_c2Forall_x, eval_c2Imp, eval_c2Exists_y, eval, pick]
  simp only [M_two3, relTwo3]
  refine ⟨⟨⟨fun _ => (0 : Fin 6), fun i j _ => Subsingleton.elim i j, fun _ => by simp⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨f, hfinj, hf⟩
    have h0 : f ⟨0, by omega⟩ = (0 : Fin 6) := by have := hf ⟨0, by omega⟩; simp at this; exact this
    have h1 : f ⟨1, by omega⟩ = (0 : Fin 6) := by have := hf ⟨1, by omega⟩; simp at this; exact this
    have := hfinj (h0.trans h1.symm)
    simp at this
  · intro u hu; have : u = (0 : Fin 6) := by simp at hu; exact hu
    subst this; exact ⟨(1 : Fin 6), ⟨trivial, by decide⟩, by simp⟩
  · intro u hu; have : u = (1 : Fin 6) := by simp at hu; exact hu
    subst this; exact ⟨(2 : Fin 6), ⟨trivial, by decide⟩, by simp⟩
  · intro u hu; have : u = (2 : Fin 6) := by simp at hu; exact hu
    subst this; exact ⟨(0 : Fin 6), ⟨trivial, by decide⟩, by simp⟩

lemma not_hasInterpolant_CIP : ¬ HasInterpolant phiCIP psiCIP := by
  rintro ⟨χ, hχ_sent, hχ_sig, h1, h2⟩
  rw [sig_inter_CIP] at hχ_sig
  have hsix : Models M_six χ := h1 M_six models_M_six_phiCIP
  have htwo3_eval : eval M_two3 (0 : Fin 6) (0 : Fin 6) χ := by
    have hst : sameType2 M_two3 M_six (0 : Fin 6) (0 : Fin 6) (0 : Fin 6) (0 : Fin 6) := by
      simp [sameType2, M_two3, M_six, relTwo3, relSix]
    exact (eval_of_counting_bisim M_two3 M_six counting_bisim_two3_six χ hχ_sig
      (0 : Fin 6) (0 : Fin 6) (0 : Fin 6) (0 : Fin 6) hst).mpr (hsix (0 : Fin 6) (0 : Fin 6))
  have htwo3 : Models M_two3 χ := (models_sentence_iff M_two3 hχ_sent (0 : Fin 6)).mpr htwo3_eval
  have hpsi : Models M_two3 psiCIP := h2 M_two3 htwo3
  have hnot : ¬ Models M_two3 negPsiCIP :=
    (models_neg_sentence M_two3 (show IsSentence negPsiCIP from psiCIP_isSentence)).mp hpsi
  exact hnot models_M_two3_negPsiCIP

theorem cip_fails_C2 :
    ∃ φ ψ : C2Formula, IsSentence φ ∧ IsSentence ψ ∧ Entails φ ψ ∧ ¬ HasInterpolant φ ψ :=
  ⟨phiCIP, psiCIP, phiCIP_isSentence, psiCIP_isSentence, entails_phiCIP_psiCIP, not_hasInterpolant_CIP⟩

end CIPFailure

/-! ### Section 3: Counting Helpers (`HasAtLeast` and `capCount`) -/

section CountingHelpers

/-- A set `S : Set α` has at least `k` elements if there is an injection `Fin k → α` into `S`. -/
def HasAtLeast {α : Type*} (k : ℕ) (S : Set α) : Prop :=
  ∃ f : Fin k → α, Function.Injective f ∧ ∀ i : Fin k, f i ∈ S

lemma hasAtLeast_zero {α : Type*} (S : Set α) : HasAtLeast 0 S :=
  ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

lemma hasAtLeast_mono {α : Type*} {k : ℕ} {S T : Set α} (hST : S ⊆ T) (h : HasAtLeast k S) :
    HasAtLeast k T := by
  obtain ⟨f, hf, hmem⟩ := h
  exact ⟨f, hf, fun i => hST (hmem i)⟩

lemma hasAtLeast_le {α : Type*} {k₁ k₂ : ℕ} {S : Set α} (hle : k₁ ≤ k₂) (h : HasAtLeast k₂ S) :
    HasAtLeast k₁ S := by
  obtain ⟨f, hf, hmem⟩ := h
  refine ⟨fun i => f ⟨i.val, by omega⟩, ?_, fun i => hmem _⟩
  intro i j hij
  have hval : (⟨i.val, by omega⟩ : Fin k₂).val = (⟨j.val, by omega⟩ : Fin k₂).val :=
    congrArg Fin.val (hf hij)
  exact Fin.ext hval

open Classical in
lemma hasAtLeast_iff_finset {α : Type*} (k : ℕ) (S : Set α) :
    HasAtLeast k S ↔ ∃ T : Finset α, T.card = k ∧ ∀ a ∈ T, a ∈ S := by
  constructor
  · rintro ⟨f, hf, hmem⟩
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    · intro a ha
      rw [Finset.mem_image] at ha
      obtain ⟨i, _, rfl⟩ := ha
      exact hmem i
  · rintro ⟨T, hcard, hmem⟩
    let e : T ≃ Fin k := (Fintype.equivFinOfCardEq (by simp [hcard]))
    refine ⟨fun i => (e.symm i).val, ?_, fun i => hmem _ (e.symm i).property⟩
    intro i j hij
    exact e.symm.injective (Subtype.ext hij)

lemma hasAtLeast_one_iff {α : Type*} (S : Set α) : HasAtLeast 1 S ↔ S.Nonempty := by
  constructor
  · rintro ⟨f, _, hf⟩; exact ⟨f ⟨0, by omega⟩, hf ⟨0, by omega⟩⟩
  · rintro ⟨a, ha⟩; exact ⟨fun _ => a, fun i j _ => Subsingleton.elim i j, fun _ => ha⟩

open Classical in
lemma hasAtLeast_union_disj2 {α : Type*} (k : ℕ) {A B : Set α} (hdisj : Disjoint A B) :
    HasAtLeast k (A ∪ B) ↔ ∃ k₁ k₂ : ℕ, k₁ + k₂ = k ∧ HasAtLeast k₁ A ∧ HasAtLeast k₂ B := by
  rw [hasAtLeast_iff_finset]
  constructor
  · rintro ⟨T, hcard, hmem⟩
    let T₁ := T.filter (· ∈ A)
    let T₂ := T.filter (· ∉ A)
    refine ⟨T₁.card, T₂.card, ?_, ?_, ?_⟩
    · rw [Finset.card_filter_add_card_filter_not, hcard]
    · rw [hasAtLeast_iff_finset]
      exact ⟨T₁, rfl, fun x hx => (Finset.mem_filter.mp hx).2⟩
    · rw [hasAtLeast_iff_finset]
      refine ⟨T₂, rfl, fun x hx => ?_⟩
      obtain ⟨hxT, hxA⟩ := Finset.mem_filter.mp hx
      rcases hmem x hxT with h | h
      · exact (hxA h).elim
      · exact h
  · rintro ⟨k₁, k₂, hsum, h1, h2⟩
    rw [hasAtLeast_iff_finset] at h1 h2
    obtain ⟨T₁, hc1, hm1⟩ := h1
    obtain ⟨T₂, hc2, hm2⟩ := h2
    have hTd : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact Set.disjoint_left.mp hdisj (hm1 x hx1) (hm2 x hx2)
    refine ⟨T₁ ∪ T₂, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hTd, hc1, hc2, hsum]
    · intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with h | h
      · exact Or.inl (hm1 x h)
      · exact Or.inr (hm2 x h)

open Classical in
lemma hasAtLeast_biUnion_congr {α β ι : Type*} (I : Finset ι)
    (S : ι → Set α) (S' : ι → Set β)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j))
    (hdisj' : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S' i) (S' j)) :
    ∀ k : ℕ,
      (∀ i ∈ I, ∀ m ≤ k, HasAtLeast m (S i) ↔ HasAtLeast m (S' i)) →
      (HasAtLeast k (⋃ i ∈ I, S i) ↔ HasAtLeast k (⋃ i ∈ I, S' i)) := by
  induction I using Finset.induction with
  | empty =>
      intro k _
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      cases k with
      | zero => exact ⟨fun _ => hasAtLeast_zero _, fun _ => hasAtLeast_zero _⟩
      | succ k =>
          constructor <;> rintro ⟨f, _, hf⟩ <;> exact (hf ⟨0, by omega⟩).elim
  | @insert a I ha ih =>
      intro k hagree
      have hU : (⋃ i ∈ insert a I, S i) = S a ∪ ⋃ i ∈ I, S i := by
        ext x; simp
      have hU' : (⋃ i ∈ insert a I, S' i) = S' a ∪ ⋃ i ∈ I, S' i := by
        ext x; simp
      rw [hU, hU']
      have hd1 : Disjoint (S a) (⋃ i ∈ I, S i) := by
        rw [Set.disjoint_left]
        intro x hxa hxI
        rw [Set.mem_iUnion₂] at hxI
        obtain ⟨i, hiI, hxi⟩ := hxI
        have hne : a ≠ i := fun h => ha (h ▸ hiI)
        exact Set.disjoint_left.mp (hdisj a (Finset.mem_insert_self a I) i (Finset.mem_insert_of_mem hiI) hne) hxa hxi
      have hd2 : Disjoint (S' a) (⋃ i ∈ I, S' i) := by
        rw [Set.disjoint_left]
        intro x hxa hxI
        rw [Set.mem_iUnion₂] at hxI
        obtain ⟨i, hiI, hxi⟩ := hxI
        have hne : a ≠ i := fun h => ha (h ▸ hiI)
        exact Set.disjoint_left.mp (hdisj' a (Finset.mem_insert_self a I) i (Finset.mem_insert_of_mem hiI) hne) hxa hxi
      rw [hasAtLeast_union_disj2 k hd1, hasAtLeast_union_disj2 k hd2]
      have hih_disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j) :=
        fun i hi j hj hne => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne
      have hih_disj' : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S' i) (S' j) :=
        fun i hi j hj hne => hdisj' i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne
      constructor <;> rintro ⟨k₁, k₂, hsum, hk1, hk2⟩ <;> refine ⟨k₁, k₂, hsum, ?_, ?_⟩
      · exact (hagree a (Finset.mem_insert_self a I) k₁ (by omega)).mp hk1
      · exact (ih hih_disj hih_disj' k₂ (fun i hi m hm =>
          hagree i (Finset.mem_insert_of_mem hi) m (by omega))).mp hk2
      · exact (hagree a (Finset.mem_insert_self a I) k₁ (by omega)).mpr hk1
      · exact (ih hih_disj hih_disj' k₂ (fun i hi m hm =>
          hagree i (Finset.mem_insert_of_mem hi) m (by omega))).mpr hk2

open Classical in
lemma hasAtLeast_erase {α : Type*} (k : ℕ) {S : Set α} {a : α} (ha : a ∈ S) :
    HasAtLeast k (S \ {a}) ↔ HasAtLeast (k + 1) S := by
  rw [hasAtLeast_iff_finset, hasAtLeast_iff_finset]
  constructor
  · rintro ⟨T, hcard, hmem⟩
    have haT : a ∉ T := fun h => (hmem a h).2 rfl
    refine ⟨insert a T, by rw [Finset.card_insert_of_notMem haT, hcard], ?_⟩
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxT
    · exact ha
    · exact (hmem x hxT).1
  · rintro ⟨T, hcard, hmem⟩
    by_cases haT : a ∈ T
    · refine ⟨T.erase a, by rw [Finset.card_erase_of_mem haT, hcard]; omega, ?_⟩
      intro x hx
      rw [Finset.mem_erase] at hx
      exact ⟨hmem x hx.2, hx.1⟩
    · have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨b, hb⟩ := hne
      refine ⟨T.erase b, by rw [Finset.card_erase_of_mem hb, hcard]; omega, ?_⟩
      intro x hx
      rw [Finset.mem_erase] at hx
      exact ⟨hmem x hx.2, fun hxa => haT (hxa ▸ hx.2)⟩

open Classical in
/-- Capped cardinality `min(B, |S|)` of a possibly infinite set `S`. -/
noncomputable def capCount {α : Type*} (B : ℕ) (S : Set α) : ℕ :=
  ((Finset.range (B + 1)).filter (fun m => HasAtLeast m S)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hasAtLeast_zero S⟩⟩

open Classical in
lemma capCount_le {α : Type*} (B : ℕ) (S : Set α) : capCount B S ≤ B := by
  have hmem := Finset.max'_mem ((Finset.range (B + 1)).filter (fun m => HasAtLeast m S))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hasAtLeast_zero S⟩⟩
  have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  dsimp only [capCount]; omega

open Classical in
lemma hasAtLeast_capCount {α : Type*} (B : ℕ) (S : Set α) : HasAtLeast (capCount B S) S := by
  have hmem := Finset.max'_mem ((Finset.range (B + 1)).filter (fun m => HasAtLeast m S))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hasAtLeast_zero S⟩⟩
  exact (Finset.mem_filter.mp hmem).2

open Classical in
lemma hasAtLeast_iff_le_capCount {α : Type*} (B : ℕ) (S : Set α) {m : ℕ} (hm : m ≤ B) :
    HasAtLeast m S ↔ m ≤ capCount B S := by
  constructor
  · intro h
    exact Finset.le_max' ((Finset.range (B + 1)).filter (fun m => HasAtLeast m S)) m
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
  · intro hle
    exact hasAtLeast_le hle (hasAtLeast_capCount B S)

open Classical in
lemma capCount_eq_card_of_fintype {α : Type*} [Fintype α] (B : ℕ) (S : Set α) :
    capCount B S = min B (Finset.univ.filter (· ∈ S)).card := by
  have hcard_iff : ∀ m : ℕ, HasAtLeast m S ↔ m ≤ (Finset.univ.filter (· ∈ S)).card := by
    intro m
    rw [hasAtLeast_iff_finset]
    constructor
    · rintro ⟨T, rfl, hT⟩
      exact Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hT x hx⟩)
    · intro hle
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
      exact ⟨T, hTcard, fun x hx => (Finset.mem_filter.mp (hTsub hx)).2⟩
  apply le_antisymm
  · exact le_min (capCount_le B S) ((hcard_iff _).mp (hasAtLeast_capCount B S))
  · exact (hasAtLeast_iff_le_capCount B S (min_le_left _ _)).mp ((hcard_iff _).mpr (min_le_right _ _))

open Classical in
lemma equiv_fin_of_capCount_lt {α : Type*} (B : ℕ) (S : Set α) (hlt : capCount B S < B) :
    Nonempty (Fin (capCount B S) ≃ {x : α // x ∈ S}) := by
  have hhas := hasAtLeast_capCount B S
  have hnot : ¬ HasAtLeast (capCount B S + 1) S := by
    intro h
    have := (hasAtLeast_iff_le_capCount B S (by omega)).mp h
    omega
  rw [hasAtLeast_iff_finset] at hhas
  obtain ⟨T, hTcard, hTmem⟩ := hhas
  have hTeq : ∀ x : α, x ∈ T ↔ x ∈ S := by
    intro x
    refine ⟨hTmem x, fun hxS => ?_⟩
    by_contra hxT
    apply hnot
    rw [hasAtLeast_iff_finset]
    refine ⟨insert x T, by rw [Finset.card_insert_of_notMem hxT, hTcard], ?_⟩
    intro y hy
    rw [Finset.mem_insert] at hy
    rcases hy with rfl | hyT
    · exact hxS
    · exact hTmem y hyT
  have e1 : Fin (capCount B S) ≃ {x : α // x ∈ T} :=
    (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  have e2 : {x : α // x ∈ T} ≃ {x : α // x ∈ S} :=
    Equiv.subtypeEquivRight hTeq
  exact ⟨e1.trans e2⟩

open Classical in
lemma hasAtLeast_pigeonhole {α ι : Type*} (I : Finset ι) (hIne : I.Nonempty) (B : ℕ) (hB : 1 ≤ B)
    (S : Set α) (g : α → ι) (hg : ∀ a ∈ S, g a ∈ I)
    (hcard : HasAtLeast (I.card * B) S) :
    ∃ i ∈ I, HasAtLeast B {a : α | a ∈ S ∧ g a = i} := by
  obtain ⟨f, hfinj, hfmem⟩ := hcard
  have hsum : ∑ i ∈ I, (Finset.univ.filter (fun k : Fin (I.card * B) => g (f k) = i)).card =
      I.card * B := by
    rw [← Finset.card_biUnion]
    · have huniv : I.biUnion (fun i => Finset.univ.filter (fun k : Fin (I.card * B) => g (f k) = i)) =
          Finset.univ := by
        ext k
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨g (f k), hg (f k) (hfmem k), rfl⟩
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      exact hij (hk1.symm.trans hk2)
  have hex : ∃ i ∈ I, B ≤ (Finset.univ.filter (fun k : Fin (I.card * B) => g (f k) = i)).card := by
    by_contra hall
    push Not at hall
    have hlt_sum : ∑ i ∈ I, (Finset.univ.filter (fun k : Fin (I.card * B) => g (f k) = i)).card ≤
        ∑ _i ∈ I, (B - 1) :=
      Finset.sum_le_sum (fun i hi => by have := hall i hi; omega)
    rw [Finset.sum_const, smul_eq_mul] at hlt_sum
    have hIpos : 0 < I.card := Finset.card_pos.mpr hIne
    have h1 : I.card * (B - 1) + I.card = I.card * B := by
      calc I.card * (B - 1) + I.card = I.card * ((B - 1) + 1) := by ring
        _ = I.card * B := by congr 1; omega
    omega
  obtain ⟨i, hi, hle⟩ := hex
  refine ⟨i, hi, ?_⟩
  rw [hasAtLeast_iff_finset]
  obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨K.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hfinj, hKcard]
  · intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨k, hkK, rfl⟩ := ha
    have hkf := Finset.mem_filter.mp (hKsub hkK)
    exact ⟨hfmem k, hkf.2⟩

end CountingHelpers

/-! ### Section 4: Monadic `C²` Profile Equivalence & Computable Decision Procedure -/

section MonadicC2

open Classical in
/-- Unary color (subset of `U`) of an element `a` in a structure `M`. -/
noncomputable def colorOf (M : Struct) (U : Finset ℕ) (a : M.U) : Finset ℕ :=
  U.filter (fun p => M.unary p a)

open Classical in
lemma colorOf_mem_powerset (M : Struct) (U : Finset ℕ) (a : M.U) :
    colorOf M U a ∈ U.powerset := by
  rw [Finset.mem_powerset]
  exact Finset.filter_subset _ _

open Classical in
lemma mem_colorOf_iff (M : Struct) (U : Finset ℕ) (a : M.U) {p : ℕ} (hp : p ∈ U) :
    p ∈ colorOf M U a ↔ M.unary p a := by
  simp [colorOf, hp]

open Classical in
lemma colorOf_inter (M : Struct) {U₀ U₁ : Finset ℕ} (hsub : U₀ ⊆ U₁) (a : M.U) :
    colorOf M U₁ a ∩ U₀ = colorOf M U₀ a := by
  ext p
  simp only [colorOf, Finset.mem_inter, Finset.mem_filter]
  constructor
  · rintro ⟨⟨_, hp⟩, hp0⟩; exact ⟨hp0, hp⟩
  · rintro ⟨hp0, hp⟩; exact ⟨⟨hsub hp0, hp⟩, hp0⟩

/-- Two structures `M₁, M₂` have the same `B`-capped unary color profile over `U`. -/
def SameProfile (U : Finset ℕ) (B : ℕ) (M₁ M₂ : Struct) : Prop :=
  ∀ S ∈ U.powerset, ∀ m ≤ B,
    HasAtLeast m {a : M₁.U | colorOf M₁ U a = S} ↔
    HasAtLeast m {b : M₂.U | colorOf M₂ U b = S}

open Classical in
lemma sameProfile_iff_capCount (U : Finset ℕ) (B : ℕ) (M₁ M₂ : Struct) :
    SameProfile U B M₁ M₂ ↔
      ∀ S ∈ U.powerset,
        capCount B {a : M₁.U | colorOf M₁ U a = S} =
        capCount B {b : M₂.U | colorOf M₂ U b = S} := by
  constructor
  · intro h S hS
    apply le_antisymm
    · exact (hasAtLeast_iff_le_capCount B _ (capCount_le B _)).mp
        ((h S hS _ (capCount_le B _)).mp (hasAtLeast_capCount B _))
    · exact (hasAtLeast_iff_le_capCount B _ (capCount_le B _)).mp
        ((h S hS _ (capCount_le B _)).mpr (hasAtLeast_capCount B _))
  · intro h S hS m hm
    rw [hasAtLeast_iff_le_capCount B _ hm, hasAtLeast_iff_le_capCount B _ hm, h S hS]

open Classical in
/-- Fundamental profile-invariance theorem for monadic `C²`:
if `M₁, M₂` have the same `B`-profile over `U`, where `U` contains all unary predicates of `φ`
and `B ≥ max 2 (maxK φ + 1)`, then `φ` evaluates identically on any pairs with matching colors
and matching equality status. -/
lemma eval_of_same_profile (U : Finset ℕ) (B : ℕ) (M₁ M₂ : Struct)
    (hprof : SameProfile U B M₁ M₂) :
    ∀ (φ : C2Formula), IsMonadic φ → (∀ p ∈ unarySyms φ, p ∈ U) → max 2 (maxK φ + 1) ≤ B →
      ∀ (ax ay : M₁.U) (bx by_ : M₂.U),
        colorOf M₁ U ax = colorOf M₂ U bx →
        colorOf M₁ U ay = colorOf M₂ U by_ →
        (ax = ay ↔ bx = by_) →
        (eval M₁ ax ay φ ↔ eval M₂ bx by_ φ)
  | .top, _, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | .bot, _, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | .eq v₁ v₂, _, _, _, ax, ay, bx, by_, _, _, heq => by
      cases v₁ <;> cases v₂ <;> simp [eval, pick]
      · exact heq
      · rw [eq_comm, eq_comm (a := by_)]; exact heq
  | .unary p v, _, hU, _, ax, ay, bx, by_, hcx, hcy, _ => by
      have hp : p ∈ U := hU p (by simp [unarySyms])
      cases v
      · simp only [eval, pick, ← mem_colorOf_iff M₁ U ax hp, ← mem_colorOf_iff M₂ U bx hp, hcx]
      · simp only [eval, pick, ← mem_colorOf_iff M₁ U ay hp, ← mem_colorOf_iff M₂ U by_ hp, hcy]
  | .binary r _ _, hmon, _, _, _, _, _, _, _, _, _ =>
      (hmon r (by simp [sig])).elim
  | .neg φ, hmon, hU, hB, ax, ay, bx, by_, hcx, hcy, heq =>
      not_congr (eval_of_same_profile U B M₁ M₂ hprof φ hmon hU hB ax ay bx by_ hcx hcy heq)
  | .and φ ψ, hmon, hU, hB, ax, ay, bx, by_, hcx, hcy, heq => by
      have hB1 : max 2 (maxK φ + 1) ≤ B := by simp [maxK] at hB ⊢; omega
      have hB2 : max 2 (maxK ψ + 1) ≤ B := by simp [maxK] at hB ⊢; omega
      exact and_congr
        (eval_of_same_profile U B M₁ M₂ hprof φ (isMonadic_and_left hmon)
          (fun p hp => hU p (by simp [unarySyms, hp])) hB1 ax ay bx by_ hcx hcy heq)
        (eval_of_same_profile U B M₁ M₂ hprof ψ (isMonadic_and_right hmon)
          (fun p hp => hU p (by simp [unarySyms, hp])) hB2 ax ay bx by_ hcx hcy heq)
  | .or φ ψ, hmon, hU, hB, ax, ay, bx, by_, hcx, hcy, heq => by
      have hB1 : max 2 (maxK φ + 1) ≤ B := by simp [maxK] at hB ⊢; omega
      have hB2 : max 2 (maxK ψ + 1) ≤ B := by simp [maxK] at hB ⊢; omega
      exact or_congr
        (eval_of_same_profile U B M₁ M₂ hprof φ (isMonadic_or_left hmon)
          (fun p hp => hU p (by simp [unarySyms, hp])) hB1 ax ay bx by_ hcx hcy heq)
        (eval_of_same_profile U B M₁ M₂ hprof ψ (isMonadic_or_right hmon)
          (fun p hp => hU p (by simp [unarySyms, hp])) hB2 ax ay bx by_ hcx hcy heq)
  | .existsGE k .x φ, hmon, hU, hB, ax, ay, bx, by_, _, hcy, _ => by
      have hkB : k + 1 ≤ B := by simp [maxK] at hB; omega
      have h2B : 2 ≤ B := by simp [maxK] at hB; omega
      have hBφ : max 2 (maxK φ + 1) ≤ B := by simp [maxK] at hB ⊢; omega
      -- Decompose `{w | eval M₁ w ay φ}` into `{w | w = ay ∧ ...}` ∪ `⋃ S ∈ U.powerset, {w | w ≠ ay ∧ color = S ∧ ...}`
      change HasAtLeast k {w : M₁.U | eval M₁ w ay φ} ↔ HasAtLeast k {w : M₂.U | eval M₂ w by_ φ}
      let eq1 : Set M₁.U := {w | w = ay ∧ eval M₁ w ay φ}
      let eq2 : Set M₂.U := {w | w = by_ ∧ eval M₂ w by_ φ}
      let neq1 (S : Finset ℕ) : Set M₁.U := {w | w ≠ ay ∧ colorOf M₁ U w = S ∧ eval M₁ w ay φ}
      let neq2 (S : Finset ℕ) : Set M₂.U := {w | w ≠ by_ ∧ colorOf M₂ U w = S ∧ eval M₂ w by_ φ}
      have hsplit1 : {w : M₁.U | eval M₁ w ay φ} = eq1 ∪ ⋃ S ∈ U.powerset, neq1 S := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, eq1, neq1]
        constructor
        · intro hw
          by_cases hwy : w = ay
          · exact Or.inl ⟨hwy, hw⟩
          · exact Or.inr ⟨colorOf M₁ U w, colorOf_mem_powerset M₁ U w, hwy, rfl, hw⟩
        · rintro (⟨_, hw⟩ | ⟨_, _, _, _, hw⟩) <;> exact hw
      have hsplit2 : {w : M₂.U | eval M₂ w by_ φ} = eq2 ∪ ⋃ S ∈ U.powerset, neq2 S := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, eq2, neq2]
        constructor
        · intro hw
          by_cases hwy : w = by_
          · exact Or.inl ⟨hwy, hw⟩
          · exact Or.inr ⟨colorOf M₂ U w, colorOf_mem_powerset M₂ U w, hwy, rfl, hw⟩
        · rintro (⟨_, hw⟩ | ⟨_, _, _, _, hw⟩) <;> exact hw
      rw [hsplit1, hsplit2]
      have hd1 : Disjoint eq1 (⋃ S ∈ U.powerset, neq1 S) := by
        rw [Set.disjoint_left]; intro w h1 h2; simp only [eq1, Set.mem_ofPred_eq] at h1
        simp only [Set.mem_iUnion, neq1, Set.mem_ofPred_eq] at h2
        obtain ⟨_, _, hne, _, _⟩ := h2; exact hne h1.1
      have hd2 : Disjoint eq2 (⋃ S ∈ U.powerset, neq2 S) := by
        rw [Set.disjoint_left]; intro w h1 h2; simp only [eq2, Set.mem_ofPred_eq] at h1
        simp only [Set.mem_iUnion, neq2, Set.mem_ofPred_eq] at h2
        obtain ⟨_, _, hne, _, _⟩ := h2; exact hne h1.1
      rw [hasAtLeast_union_disj2 k hd1, hasAtLeast_union_disj2 k hd2]
      have heq_iff : ∀ m : ℕ, HasAtLeast m eq1 ↔ HasAtLeast m eq2 := by
        intro m
        have hphi_eq : eval M₁ ay ay φ ↔ eval M₂ by_ by_ φ :=
          eval_of_same_profile U B M₁ M₂ hprof φ hmon hU hBφ ay ay by_ by_ hcy hcy (by simp)
        cases m with
        | zero => exact ⟨fun _ => hasAtLeast_zero _, fun _ => hasAtLeast_zero _⟩
        | succ m =>
          cases m with
          | zero =>
            rw [hasAtLeast_one_iff, hasAtLeast_one_iff]
            constructor
            · rintro ⟨w, rfl, hw⟩; exact ⟨by_, rfl, hphi_eq.mp hw⟩
            · rintro ⟨w, rfl, hw⟩; exact ⟨ay, rfl, hphi_eq.mpr hw⟩
          | succ m =>
            constructor <;> rintro ⟨f, hfinj, hf⟩
            · have h0 := (hf ⟨0, by omega⟩).1
              have h1 := (hf ⟨1, by omega⟩).1
              have := hfinj (h0.trans h1.symm); simp at this
            · have h0 := (hf ⟨0, by omega⟩).1
              have h1 := (hf ⟨1, by omega⟩).1
              have := hfinj (h0.trans h1.symm); simp at this
      have hneq_agree : ∀ S ∈ U.powerset, ∀ m ≤ k, HasAtLeast m (neq1 S) ↔ HasAtLeast m (neq2 S) := by
        intro S hS m hm
        let A₁ : Set M₁.U := {w | w ≠ ay ∧ colorOf M₁ U w = S}
        let A₂ : Set M₂.U := {w | w ≠ by_ ∧ colorOf M₂ U w = S}
        have hA_agree : ∀ r ≤ k, HasAtLeast r A₁ ↔ HasAtLeast r A₂ := by
          intro r hr
          by_cases hSy : S = colorOf M₁ U ay
          · have hA1_eq : A₁ = {w : M₁.U | colorOf M₁ U w = S} \ {ay} := by
              ext w; simp [A₁, and_comm]
            have hA2_eq : A₂ = {w : M₂.U | colorOf M₂ U w = S} \ {by_} := by
              ext w; simp [A₂, and_comm]
            rw [hA1_eq, hA2_eq,
              hasAtLeast_erase r (show ay ∈ {w : M₁.U | colorOf M₁ U w = S} from hSy.symm),
              hasAtLeast_erase r (show by_ ∈ {w : M₂.U | colorOf M₂ U w = S} from hcy.symm.trans hSy.symm)]
            exact hprof S hS (r + 1) (by omega)
          · have hA1_eq : A₁ = {w : M₁.U | colorOf M₁ U w = S} := by
              ext w; simp only [A₁, Set.mem_ofPred_eq, and_iff_right_iff_imp]
              rintro hcw rfl; exact hSy hcw.symm
            have hA2_eq : A₂ = {w : M₂.U | colorOf M₂ U w = S} := by
              ext w; simp only [A₂, Set.mem_ofPred_eq, and_iff_right_iff_imp]
              rintro hcw rfl; exact hSy (hcy.trans hcw).symm
            rw [hA1_eq, hA2_eq]
            exact hprof S hS r (by omega)
        -- Also `HasAtLeast 1 A₁ ↔ HasAtLeast 1 A₂` (even if `k = 0`, using `2 ≤ B`!)
        have hA_one : HasAtLeast 1 A₁ ↔ HasAtLeast 1 A₂ := by
          by_cases hSy : S = colorOf M₁ U ay
          · have hA1_eq : A₁ = {w : M₁.U | colorOf M₁ U w = S} \ {ay} := by ext w; simp [A₁, and_comm]
            have hA2_eq : A₂ = {w : M₂.U | colorOf M₂ U w = S} \ {by_} := by ext w; simp [A₂, and_comm]
            rw [hA1_eq, hA2_eq,
              hasAtLeast_erase 1 (show ay ∈ {w : M₁.U | colorOf M₁ U w = S} from hSy.symm),
              hasAtLeast_erase 1 (show by_ ∈ {w : M₂.U | colorOf M₂ U w = S} from hcy.symm.trans hSy.symm)]
            exact hprof S hS 2 h2B
          · have hA1_eq : A₁ = {w : M₁.U | colorOf M₁ U w = S} := by
              ext w; simp only [A₁, Set.mem_ofPred_eq, and_iff_right_iff_imp]
              rintro hcw rfl; exact hSy hcw.symm
            have hA2_eq : A₂ = {w : M₂.U | colorOf M₂ U w = S} := by
              ext w; simp only [A₂, Set.mem_ofPred_eq, and_iff_right_iff_imp]
              rintro hcw rfl; exact hSy (hcy.trans hcw).symm
            rw [hA1_eq, hA2_eq]
            exact hprof S hS 1 (by omega)
        by_cases hA1ne : A₁.Nonempty
        · have hA2ne : A₂.Nonempty := (hasAtLeast_one_iff A₂).mp (hA_one.mp ((hasAtLeast_one_iff A₁).mpr hA1ne))
          obtain ⟨w₁, hw1ne, hw1c⟩ := hA1ne
          obtain ⟨w₂, hw2ne, hw2c⟩ := hA2ne
          have hphi_w : eval M₁ w₁ ay φ ↔ eval M₂ w₂ by_ φ :=
            eval_of_same_profile U B M₁ M₂ hprof φ hmon hU hBφ w₁ ay w₂ by_
              (hw1c.trans hw2c.symm) hcy (by simp [hw1ne, hw2ne])
          by_cases hgood : eval M₁ w₁ ay φ
          · have h1eq : neq1 S = A₁ := by
              ext w; simp only [neq1, A₁, Set.mem_ofPred_eq]
              refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
              exact (eval_of_same_profile U B M₁ M₂ hprof φ hmon hU hBφ w ay w₂ by_
                (h.2.trans hw2c.symm) hcy (by simp [h.1, hw2ne])).mpr (hphi_w.mp hgood)
            have h2eq : neq2 S = A₂ := by
              ext w; simp only [neq2, A₂, Set.mem_ofPred_eq]
              refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
              exact (eval_of_same_profile U B M₁ M₂ hprof φ hmon hU hBφ w₁ ay w by_
                (hw1c.trans h.2.symm) hcy (by simp [hw1ne, h.1])).mp hgood
            rw [h1eq, h2eq]
            exact hA_agree m hm
          · have h1eq : neq1 S = ∅ := by
              ext w; simp only [neq1, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨hne, hc, hval⟩
              have := (eval_of_same_profile U B M₁ M₂ hprof φ hmon hU hBφ w ay w₂ by_
                (hc.trans hw2c.symm) hcy (by simp [hne, hw2ne])).mp hval
              exact hgood (hphi_w.mpr this)
            have h2eq : neq2 S = ∅ := by
              ext w; simp only [neq2, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨hne, hc, hval⟩
              have := (eval_of_same_profile U B M₁ M₂ hprof φ hmon hU hBφ w₁ ay w by_
                (hw1c.trans hc.symm) hcy (by simp [hw1ne, hne])).mpr hval
              exact hgood this
            rw [h1eq, h2eq]
            cases m with
            | zero => exact ⟨fun _ => hasAtLeast_zero _, fun _ => hasAtLeast_zero _⟩
            | succ m => constructor <;> rintro ⟨f, _, hf⟩ <;> exact (hf ⟨0, by omega⟩).elim
        · have hA2e : ¬ A₂.Nonempty := fun h =>
            hA1ne ((hasAtLeast_one_iff A₁).mp (hA_one.mpr ((hasAtLeast_one_iff A₂).mpr h)))
          have h1eq : neq1 S = ∅ := by
            ext w; simp only [neq1, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hne, hc, _⟩; exact hA1ne ⟨w, hne, hc⟩
          have h2eq : neq2 S = ∅ := by
            ext w; simp only [neq2, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hne, hc, _⟩; exact hA2e ⟨w, hne, hc⟩
          rw [h1eq, h2eq]
          cases m with
          | zero => exact ⟨fun _ => hasAtLeast_zero _, fun _ => hasAtLeast_zero _⟩
          | succ m => constructor <;> rintro ⟨f, _, hf⟩ <;> exact (hf ⟨0, by omega⟩).elim
      have hdisj_neq1 : ∀ S₁ ∈ U.powerset, ∀ S₂ ∈ U.powerset, S₁ ≠ S₂ → Disjoint (neq1 S₁) (neq1 S₂) := by
        intro S₁ _ S₂ _ hne; rw [Set.disjoint_left]; intro w h1 h2; exact hne (h1.2.1.symm.trans h2.2.1)
      have hdisj_neq2 : ∀ S₁ ∈ U.powerset, ∀ S₂ ∈ U.powerset, S₁ ≠ S₂ → Disjoint (neq2 S₁) (neq2 S₂) := by
        intro S₁ _ S₂ _ hne; rw [Set.disjoint_left]; intro w h1 h2; exact hne (h1.2.1.symm.trans h2.2.1)
      constructor <;> rintro ⟨k₁, k₂, hsum, hk1, hk2⟩ <;> refine ⟨k₁, k₂, hsum, ?_, ?_⟩
      · exact (heq_iff k₁).mp hk1
      · exact (hasAtLeast_biUnion_congr U.powerset neq1 neq2 hdisj_neq1 hdisj_neq2 k₂
          (fun S hS m hm => hneq_agree S hS m (by omega))).mp hk2
      · exact (heq_iff k₁).mpr hk1
      · exact (hasAtLeast_biUnion_congr U.powerset neq1 neq2 hdisj_neq1 hdisj_neq2 k₂
          (fun S hS m hm => hneq_agree S hS m (by omega))).mpr hk2
  | .existsGE k .y φ, hmon, hU, hB, ax, ay, bx, by_, hcx, _, _ => by
      have hkB : k + 1 ≤ B := by simp [maxK] at hB; omega
      have h2B : 2 ≤ B := by simp [maxK] at hB; omega
      have hBφ : max 2 (maxK φ + 1) ≤ B := by simp [maxK] at hB ⊢; omega
      change HasAtLeast k {w : M₁.U | eval M₁ ax w φ} ↔ HasAtLeast k {w : M₂.U | eval M₂ bx w φ}
      let eq1 : Set M₁.U := {w | w = ax ∧ eval M₁ ax w φ}
      let eq2 : Set M₂.U := {w | w = bx ∧ eval M₂ bx w φ}
      let neq1 (S : Finset ℕ) : Set M₁.U := {w | w ≠ ax ∧ colorOf M₁ U w = S ∧ eval M₁ ax w φ}
      let neq2 (S : Finset ℕ) : Set M₂.U := {w | w ≠ bx ∧ colorOf M₂ U w = S ∧ eval M₂ bx w φ}
      have hsplit1 : {w : M₁.U | eval M₁ ax w φ} = eq1 ∪ ⋃ S ∈ U.powerset, neq1 S := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, eq1, neq1]
        constructor
        · intro hw
          by_cases hwx : w = ax
          · exact Or.inl ⟨hwx, hw⟩
          · exact Or.inr ⟨colorOf M₁ U w, colorOf_mem_powerset M₁ U w, hwx, rfl, hw⟩
        · rintro (⟨_, hw⟩ | ⟨_, _, _, _, hw⟩) <;> exact hw
      have hsplit2 : {w : M₂.U | eval M₂ bx w φ} = eq2 ∪ ⋃ S ∈ U.powerset, neq2 S := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, eq2, neq2]
        constructor
        · intro hw
          by_cases hwx : w = bx
          · exact Or.inl ⟨hwx, hw⟩
          · exact Or.inr ⟨colorOf M₂ U w, colorOf_mem_powerset M₂ U w, hwx, rfl, hw⟩
        · rintro (⟨_, hw⟩ | ⟨_, _, _, _, hw⟩) <;> exact hw
      rw [hsplit1, hsplit2]
      have hd1 : Disjoint eq1 (⋃ S ∈ U.powerset, neq1 S) := by
        rw [Set.disjoint_left]; intro w h1 h2; simp only [eq1, Set.mem_ofPred_eq] at h1
        simp only [Set.mem_iUnion, neq1, Set.mem_ofPred_eq] at h2
        obtain ⟨_, _, hne, _, _⟩ := h2; exact hne h1.1
      have hd2 : Disjoint eq2 (⋃ S ∈ U.powerset, neq2 S) := by
        rw [Set.disjoint_left]; intro w h1 h2; simp only [eq2, Set.mem_ofPred_eq] at h1
        simp only [Set.mem_iUnion, neq2, Set.mem_ofPred_eq] at h2
        obtain ⟨_, _, hne, _, _⟩ := h2; exact hne h1.1
      rw [hasAtLeast_union_disj2 k hd1, hasAtLeast_union_disj2 k hd2]
      have heq_iff : ∀ m : ℕ, HasAtLeast m eq1 ↔ HasAtLeast m eq2 := by
        intro m
        have hphi_eq : eval M₁ ax ax φ ↔ eval M₂ bx bx φ :=
          eval_of_same_profile U B M₁ M₂ hprof φ hmon hU hBφ ax ax bx bx hcx hcx (by simp)
        cases m with
        | zero => exact ⟨fun _ => hasAtLeast_zero _, fun _ => hasAtLeast_zero _⟩
        | succ m =>
          cases m with
          | zero =>
            rw [hasAtLeast_one_iff, hasAtLeast_one_iff]
            constructor
            · rintro ⟨w, rfl, hw⟩; exact ⟨bx, rfl, hphi_eq.mp hw⟩
            · rintro ⟨w, rfl, hw⟩; exact ⟨ax, rfl, hphi_eq.mpr hw⟩
          | succ m =>
            constructor <;> rintro ⟨f, hfinj, hf⟩
            · have h0 := (hf ⟨0, by omega⟩).1
              have h1 := (hf ⟨1, by omega⟩).1
              have := hfinj (h0.trans h1.symm); simp at this
            · have h0 := (hf ⟨0, by omega⟩).1
              have h1 := (hf ⟨1, by omega⟩).1
              have := hfinj (h0.trans h1.symm); simp at this
      have hneq_agree : ∀ S ∈ U.powerset, ∀ m ≤ k, HasAtLeast m (neq1 S) ↔ HasAtLeast m (neq2 S) := by
        intro S hS m hm
        let A₁ : Set M₁.U := {w | w ≠ ax ∧ colorOf M₁ U w = S}
        let A₂ : Set M₂.U := {w | w ≠ bx ∧ colorOf M₂ U w = S}
        have hA_agree : ∀ r ≤ k, HasAtLeast r A₁ ↔ HasAtLeast r A₂ := by
          intro r hr
          by_cases hSx : S = colorOf M₁ U ax
          · have hA1_eq : A₁ = {w : M₁.U | colorOf M₁ U w = S} \ {ax} := by
              ext w; simp [A₁, and_comm]
            have hA2_eq : A₂ = {w : M₂.U | colorOf M₂ U w = S} \ {bx} := by
              ext w; simp [A₂, and_comm]
            rw [hA1_eq, hA2_eq,
              hasAtLeast_erase r (show ax ∈ {w : M₁.U | colorOf M₁ U w = S} from hSx.symm),
              hasAtLeast_erase r (show bx ∈ {w : M₂.U | colorOf M₂ U w = S} from hcx.symm.trans hSx.symm)]
            exact hprof S hS (r + 1) (by omega)
          · have hA1_eq : A₁ = {w : M₁.U | colorOf M₁ U w = S} := by
              ext w; simp only [A₁, Set.mem_ofPred_eq, and_iff_right_iff_imp]
              rintro hcw rfl; exact hSx hcw.symm
            have hA2_eq : A₂ = {w : M₂.U | colorOf M₂ U w = S} := by
              ext w; simp only [A₂, Set.mem_ofPred_eq, and_iff_right_iff_imp]
              rintro hcw rfl; exact hSx (hcx.trans hcw).symm
            rw [hA1_eq, hA2_eq]
            exact hprof S hS r (by omega)
        have hA_one : HasAtLeast 1 A₁ ↔ HasAtLeast 1 A₂ := by
          by_cases hSx : S = colorOf M₁ U ax
          · have hA1_eq : A₁ = {w : M₁.U | colorOf M₁ U w = S} \ {ax} := by ext w; simp [A₁, and_comm]
            have hA2_eq : A₂ = {w : M₂.U | colorOf M₂ U w = S} \ {bx} := by ext w; simp [A₂, and_comm]
            rw [hA1_eq, hA2_eq,
              hasAtLeast_erase 1 (show ax ∈ {w : M₁.U | colorOf M₁ U w = S} from hSx.symm),
              hasAtLeast_erase 1 (show bx ∈ {w : M₂.U | colorOf M₂ U w = S} from hcx.symm.trans hSx.symm)]
            exact hprof S hS 2 h2B
          · have hA1_eq : A₁ = {w : M₁.U | colorOf M₁ U w = S} := by
              ext w; simp only [A₁, Set.mem_ofPred_eq, and_iff_right_iff_imp]
              rintro hcw rfl; exact hSx hcw.symm
            have hA2_eq : A₂ = {w : M₂.U | colorOf M₂ U w = S} := by
              ext w; simp only [A₂, Set.mem_ofPred_eq, and_iff_right_iff_imp]
              rintro hcw rfl; exact hSx (hcx.trans hcw).symm
            rw [hA1_eq, hA2_eq]
            exact hprof S hS 1 (by omega)
        by_cases hA1ne : A₁.Nonempty
        · have hA2ne : A₂.Nonempty := (hasAtLeast_one_iff A₂).mp (hA_one.mp ((hasAtLeast_one_iff A₁).mpr hA1ne))
          obtain ⟨w₁, hw1ne, hw1c⟩ := hA1ne
          obtain ⟨w₂, hw2ne, hw2c⟩ := hA2ne
          have hphi_w : eval M₁ ax w₁ φ ↔ eval M₂ bx w₂ φ :=
            eval_of_same_profile U B M₁ M₂ hprof φ hmon hU hBφ ax w₁ bx w₂
              hcx (hw1c.trans hw2c.symm) (by simp [Ne.symm hw1ne, Ne.symm hw2ne])
          by_cases hgood : eval M₁ ax w₁ φ
          · have h1eq : neq1 S = A₁ := by
              ext w; simp only [neq1, A₁, Set.mem_ofPred_eq]
              refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
              exact (eval_of_same_profile U B M₁ M₂ hprof φ hmon hU hBφ ax w bx w₂
                hcx (h.2.trans hw2c.symm) (by simp [Ne.symm h.1, Ne.symm hw2ne])).mpr (hphi_w.mp hgood)
            have h2eq : neq2 S = A₂ := by
              ext w; simp only [neq2, A₂, Set.mem_ofPred_eq]
              refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
              exact (eval_of_same_profile U B M₁ M₂ hprof φ hmon hU hBφ ax w₁ bx w
                hcx (hw1c.trans h.2.symm) (by simp [Ne.symm hw1ne, Ne.symm h.1])).mp hgood
            rw [h1eq, h2eq]
            exact hA_agree m hm
          · have h1eq : neq1 S = ∅ := by
              ext w; simp only [neq1, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨hne, hc, hval⟩
              have := (eval_of_same_profile U B M₁ M₂ hprof φ hmon hU hBφ ax w bx w₂
                hcx (hc.trans hw2c.symm) (by simp [Ne.symm hne, Ne.symm hw2ne])).mp hval
              exact hgood (hphi_w.mpr this)
            have h2eq : neq2 S = ∅ := by
              ext w; simp only [neq2, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨hne, hc, hval⟩
              have := (eval_of_same_profile U B M₁ M₂ hprof φ hmon hU hBφ ax w₁ bx w
                hcx (hw1c.trans hc.symm) (by simp [Ne.symm hw1ne, Ne.symm hne])).mpr hval
              exact hgood this
            rw [h1eq, h2eq]
            cases m with
            | zero => exact ⟨fun _ => hasAtLeast_zero _, fun _ => hasAtLeast_zero _⟩
            | succ m => constructor <;> rintro ⟨f, _, hf⟩ <;> exact (hf ⟨0, by omega⟩).elim
        · have hA2e : ¬ A₂.Nonempty := fun h =>
            hA1ne ((hasAtLeast_one_iff A₁).mp (hA_one.mpr ((hasAtLeast_one_iff A₂).mpr h)))
          have h1eq : neq1 S = ∅ := by
            ext w; simp only [neq1, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hne, hc, _⟩; exact hA1ne ⟨w, hne, hc⟩
          have h2eq : neq2 S = ∅ := by
            ext w; simp only [neq2, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hne, hc, _⟩; exact hA2e ⟨w, hne, hc⟩
          rw [h1eq, h2eq]
          cases m with
          | zero => exact ⟨fun _ => hasAtLeast_zero _, fun _ => hasAtLeast_zero _⟩
          | succ m => constructor <;> rintro ⟨f, _, hf⟩ <;> exact (hf ⟨0, by omega⟩).elim
      have hdisj_neq1 : ∀ S₁ ∈ U.powerset, ∀ S₂ ∈ U.powerset, S₁ ≠ S₂ → Disjoint (neq1 S₁) (neq1 S₂) := by
        intro S₁ _ S₂ _ hne; rw [Set.disjoint_left]; intro w h1 h2; exact hne (h1.2.1.symm.trans h2.2.1)
      have hdisj_neq2 : ∀ S₁ ∈ U.powerset, ∀ S₂ ∈ U.powerset, S₁ ≠ S₂ → Disjoint (neq2 S₁) (neq2 S₂) := by
        intro S₁ _ S₂ _ hne; rw [Set.disjoint_left]; intro w h1 h2; exact hne (h1.2.1.symm.trans h2.2.1)
      constructor <;> rintro ⟨k₁, k₂, hsum, hk1, hk2⟩ <;> refine ⟨k₁, k₂, hsum, ?_, ?_⟩
      · exact (heq_iff k₁).mp hk1
      · exact (hasAtLeast_biUnion_congr U.powerset neq1 neq2 hdisj_neq1 hdisj_neq2 k₂
          (fun S hS m hm => hneq_agree S hS m (by omega))).mp hk2
      · exact (heq_iff k₁).mpr hk1
      · exact (hasAtLeast_biUnion_congr U.powerset neq1 neq2 hdisj_neq1 hdisj_neq2 k₂
          (fun S hS m hm => hneq_agree S hS m (by omega))).mpr hk2

/-! #### Properties of `allSubsets`, `allProfiles`, `canonElems`, and `evalFin` -/

lemma allSubsets_sub {uList : List ℕ} :
    ∀ L ∈ allSubsets uList, ∀ p ∈ L, p ∈ uList := by
  induction uList with
  | nil => intro L hL p hp; simp [allSubsets] at hL; subst hL; simp at hp
  | cons a ps ih =>
      intro L hL p hp
      simp only [allSubsets, List.mem_append, List.mem_map] at hL
      rcases hL with h | ⟨L', hL', rfl⟩
      · exact List.mem_cons_of_mem a (ih L h p hp)
      · rw [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (ih L' hL' p hp')

lemma allSubsets_nodup_toFinset' :
    ∀ uList : List ℕ, uList.Nodup → ((allSubsets uList).map List.toFinset).Nodup
  | [], _ => by simp [allSubsets]
  | a :: ps, hnd => by
      rw [List.nodup_cons] at hnd
      have ih := allSubsets_nodup_toFinset' ps hnd.2
      simp only [allSubsets, List.map_append, List.nodup_append]
      have hmap : ((allSubsets ps).map (a :: ·)).map List.toFinset =
          ((allSubsets ps).map List.toFinset).map (insert a) := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      refine ⟨ih, ?_, ?_⟩
      · refine List.Nodup.map_on ?_ ih
        intro S₁ hS1 S₂ hS2 heq
        rw [List.mem_map] at hS1 hS2
        obtain ⟨L₁, hL1, rfl⟩ := hS1
        obtain ⟨L₂, hL2, rfl⟩ := hS2
        have ha1 : a ∉ L₁.toFinset := fun h => hnd.1 (allSubsets_sub L₁ hL1 a (List.mem_toFinset.mp h))
        have ha2 : a ∉ L₂.toFinset := fun h => hnd.1 (allSubsets_sub L₂ hL2 a (List.mem_toFinset.mp h))
        ext x
        have hx := Finset.ext_iff.mp heq x
        simp only [Finset.mem_insert] at hx
        by_cases hxa : x = a
        · subst hxa; simp [ha1, ha2]
        · simpa [hxa] using hx
      · intro S₁ hS1 S₂ hS2 heq
        subst heq
        rw [List.mem_map] at hS1 hS2
        obtain ⟨L₁, hL1, rfl⟩ := hS1
        obtain ⟨S', _, h2⟩ := hS2
        have ha_in : a ∈ L₁.toFinset := by rw [← h2]; simp
        exact hnd.1 (allSubsets_sub L₁ hL1 a (List.mem_toFinset.mp ha_in))

lemma allSubsets_surj_toFinset :
    ∀ (uList : List ℕ) (S : Finset ℕ), S ∈ uList.toFinset.powerset →
      ∃ L ∈ allSubsets uList, L.toFinset = S
  | [], S, hS => by
      simp only [List.toFinset_nil, Finset.powerset_empty, Finset.mem_singleton] at hS
      exact ⟨[], by simp [allSubsets], by simp [hS]⟩
  | a :: ps, S, hS => by
      rw [Finset.mem_powerset] at hS
      have hsub : (S.erase a) ∈ ps.toFinset.powerset := by
        rw [Finset.mem_powerset]
        intro x hx
        rw [Finset.mem_erase] at hx
        have := hS hx.2
        simp only [List.toFinset_cons, Finset.mem_insert] at this
        rcases this with rfl | hxp
        · exact (hx.1 rfl).elim
        · exact hxp
      obtain ⟨L, hL, hLeq⟩ := allSubsets_surj_toFinset ps (S.erase a) hsub
      by_cases ha : a ∈ S
      · refine ⟨a :: L, by simp [allSubsets, hL], ?_⟩
        simp [hLeq, Finset.insert_erase ha]
      · refine ⟨L, by simp [allSubsets, hL], ?_⟩
        rw [hLeq, Finset.erase_eq_of_notMem ha]

lemma mem_allProfiles_iff (B : ℕ) :
    ∀ (m : ℕ) (counts : List ℕ),
      counts ∈ allProfiles m B ↔ counts.length = m ∧ ∀ c ∈ counts, c ≤ B
  | 0, counts => by
      simp only [allProfiles, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | m + 1, counts => by
      simp only [allProfiles, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨c, hc, tail, htail, rfl⟩
        obtain ⟨hlen, hall⟩ := (mem_allProfiles_iff B m tail).mp htail
        refine ⟨by simp [hlen], ?_⟩
        intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · omega
        · exact hall x hx'
      · rintro ⟨hlen, hall⟩
        cases counts with
        | nil => simp at hlen
        | cons c tail =>
          refine ⟨c, by have := hall c (by simp); omega, tail, ?_, rfl⟩
          exact (mem_allProfiles_iff B m tail).mpr
            ⟨by simp at hlen; omega, fun x hx => hall x (by simp [hx])⟩

lemma mem_canonElems_iff (colors : List (List ℕ)) (counts : List ℕ) (e : ℕ × ℕ) :
    e ∈ canonElems colors counts ↔ e.1 < colors.length ∧ e.2 < counts.getD e.1 0 := by
  simp only [canonElems, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨idx, hidx, j, hj, heq⟩
    have h1 : idx = e.1 := congrArg Prod.fst heq
    have h2 : j = e.2 := congrArg Prod.snd heq
    subst h1; subst h2; exact ⟨hidx, hj⟩
  · rintro ⟨h1, h2⟩
    exact ⟨e.1, h1, e.2, h2, rfl⟩

lemma canonElems_nodup (colors : List (List ℕ)) (counts : List ℕ) :
    (canonElems colors counts).Nodup := by
  unfold canonElems
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro idx _
    exact (List.nodup_range).map (fun j₁ j₂ h => congrArg Prod.snd h)
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro e he1 he2
    simp only [List.mem_map, List.mem_range] at he1 he2
    obtain ⟨_, _, rfl⟩ := he1
    obtain ⟨_, _, heq⟩ := he2
    have := congrArg Prod.fst heq
    simp only [List.getElem_range] at this
    omega

/-- Canonical finite `Struct` built from `colors` and `counts` when `canonElems` is nonempty. -/
def canonStruct (colors : List (List ℕ)) (counts : List ℕ)
    (hne : canonElems colors counts ≠ []) : Struct where
  U := {e : ℕ × ℕ // e ∈ canonElems colors counts}
  nonempty := by
    cases h : canonElems colors counts with
    | nil => exact (hne h).elim
    | cons e0 _ => exact ⟨⟨e0, by simp⟩⟩
  unary p e := (colors.getD e.1.1 []).contains p = true
  binary _ _ _ := False

open Classical in
lemma evalFin_iff_eval (colors : List (List ℕ)) (counts : List ℕ)
    (hne : canonElems colors counts ≠ []) :
    ∀ (φ : C2Formula), IsMonadic φ →
      ∀ (ax ay : (canonStruct colors counts hne).U),
        evalFin colors (canonElems colors counts) ax.1 ay.1 φ = true ↔
        eval (canonStruct colors counts hne) ax ay φ
  | .top, _, _, _ => by simp [evalFin, eval]
  | .bot, _, _, _ => by simp [evalFin, eval]
  | .eq v₁ v₂, _, ax, ay => by
      cases v₁ <;> cases v₂
      · simp [evalFin, eval, pick]
      · simp only [evalFin, eval, pick]; exact decide_eq_true_iff.trans Subtype.ext_iff.symm
      · simp only [evalFin, eval, pick]; exact decide_eq_true_iff.trans Subtype.ext_iff.symm
      · simp [evalFin, eval, pick]
  | .unary p v, _, ax, ay => by
      cases v <;> simp [evalFin, eval, pick, canonStruct]
  | .binary r _ _, hmon, _, _ => (hmon r (by simp [sig])).elim
  | .neg φ, hmon, ax, ay => by
      simp only [evalFin, eval, Bool.not_eq_true', Bool.eq_false_iff]
      exact not_congr (evalFin_iff_eval colors counts hne φ hmon ax ay)
  | .and φ ψ, hmon, ax, ay => by
      simp only [evalFin, eval, Bool.and_eq_true]
      exact and_congr
        (evalFin_iff_eval colors counts hne φ (isMonadic_and_left hmon) ax ay)
        (evalFin_iff_eval colors counts hne ψ (isMonadic_and_right hmon) ax ay)
  | .or φ ψ, hmon, ax, ay => by
      simp only [evalFin, eval, Bool.or_eq_true]
      exact or_congr
        (evalFin_iff_eval colors counts hne φ (isMonadic_or_left hmon) ax ay)
        (evalFin_iff_eval colors counts hne ψ (isMonadic_or_right hmon) ax ay)
  | .existsGE k .x φ, hmon, ax, ay => by
      simp only [evalFin, decide_eq_true_eq]
      let L := (canonElems colors counts).filter (fun u => evalFin colors (canonElems colors counts) u ay.1 φ)
      have hLnd : L.Nodup := (canonElems_nodup colors counts).filter _
      change k ≤ L.length ↔
        HasAtLeast k {u : (canonStruct colors counts hne).U | eval (canonStruct colors counts hne) u ay φ}
      constructor
      · intro hle
        have hmem_i : ∀ i : Fin k, L[i.val]'(by omega) ∈ L := fun i => List.getElem_mem (by omega)
        have hfilt_i : ∀ i : Fin k, L[i.val]'(by omega) ∈ canonElems colors counts ∧
            evalFin colors (canonElems colors counts) (L[i.val]'(by omega)) ay.1 φ = true :=
          fun i => List.mem_filter.mp (hmem_i i)
        refine ⟨fun i => ⟨L[i.val]'(by omega), (hfilt_i i).1⟩, ?_, fun i => ?_⟩
        · intro i j hij
          have hval : L[i.val]'(by omega) = L[j.val]'(by omega) := congrArg Subtype.val hij
          have hinj := List.nodup_iff_injective_getElem.mp hLnd
          have hv : (⟨i.val, by omega⟩ : Fin L.length).val = (⟨j.val, by omega⟩ : Fin L.length).val :=
            congrArg Fin.val (hinj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hval)
          exact Fin.ext hv
        · exact (evalFin_iff_eval colors counts hne φ hmon
            ⟨L[i.val]'(by omega), (hfilt_i i).1⟩ ay).mp (hfilt_i i).2
      · rintro ⟨f, hfinj, hf⟩
        have hsub : (Finset.univ : Finset (Fin k)).image (fun i => (f i).1) ⊆ L.toFinset := by
          intro e he
          rw [Finset.mem_image] at he
          obtain ⟨i, _, rfl⟩ := he
          rw [List.mem_toFinset, List.mem_filter]
          exact ⟨(f i).2, (evalFin_iff_eval colors counts hne φ hmon (f i) ay).mpr (hf i)⟩
        have hle := Finset.card_le_card hsub
        have hfinj1 : Function.Injective (fun i : Fin k => (f i).1) :=
          fun i j hij => hfinj (Subtype.ext hij)
        rw [Finset.card_image_of_injective _ hfinj1, Finset.card_univ, Fintype.card_fin,
          List.toFinset_card_of_nodup hLnd] at hle
        exact hle
  | .existsGE k .y φ, hmon, ax, ay => by
      simp only [evalFin, decide_eq_true_eq]
      let L := (canonElems colors counts).filter (fun u => evalFin colors (canonElems colors counts) ax.1 u φ)
      have hLnd : L.Nodup := (canonElems_nodup colors counts).filter _
      change k ≤ L.length ↔
        HasAtLeast k {u : (canonStruct colors counts hne).U | eval (canonStruct colors counts hne) ax u φ}
      constructor
      · intro hle
        have hmem_i : ∀ i : Fin k, L[i.val]'(by omega) ∈ L := fun i => List.getElem_mem (by omega)
        have hfilt_i : ∀ i : Fin k, L[i.val]'(by omega) ∈ canonElems colors counts ∧
            evalFin colors (canonElems colors counts) ax.1 (L[i.val]'(by omega)) φ = true :=
          fun i => List.mem_filter.mp (hmem_i i)
        refine ⟨fun i => ⟨L[i.val]'(by omega), (hfilt_i i).1⟩, ?_, fun i => ?_⟩
        · intro i j hij
          have hval : L[i.val]'(by omega) = L[j.val]'(by omega) := congrArg Subtype.val hij
          have hinj := List.nodup_iff_injective_getElem.mp hLnd
          have hv : (⟨i.val, by omega⟩ : Fin L.length).val = (⟨j.val, by omega⟩ : Fin L.length).val :=
            congrArg Fin.val (hinj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hval)
          exact Fin.ext hv
        · exact (evalFin_iff_eval colors counts hne φ hmon ax
            ⟨L[i.val]'(by omega), (hfilt_i i).1⟩).mp (hfilt_i i).2
      · rintro ⟨f, hfinj, hf⟩
        have hsub : (Finset.univ : Finset (Fin k)).image (fun i => (f i).1) ⊆ L.toFinset := by
          intro e he
          rw [Finset.mem_image] at he
          obtain ⟨i, _, rfl⟩ := he
          rw [List.mem_toFinset, List.mem_filter]
          exact ⟨(f i).2, (evalFin_iff_eval colors counts hne φ hmon ax (f i)).mpr (hf i)⟩
        have hle := Finset.card_le_card hsub
        have hfinj1 : Function.Injective (fun i : Fin k => (f i).1) :=
          fun i j hij => hfinj (Subtype.ext hij)
        rw [Finset.card_image_of_injective _ hfinj1, Finset.card_univ, Fintype.card_fin,
          List.toFinset_card_of_nodup hLnd] at hle
        exact hle

lemma list_getD_eq {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, hi]

lemma list_contains_eq_true (l : List ℕ) (p : ℕ) : l.contains p = true ↔ p ∈ l := by
  simp

open Classical in
/-- Every nonempty structure `M` has the exact same `B`-profile over `uList.toFinset` as
`canonStruct (allSubsets uList) counts` for some `counts ∈ allProfiles (allSubsets uList).length B`. -/
lemma exists_canon_sameProfile (uList : List ℕ) (hnd : uList.Nodup) (B : ℕ) (hB : 1 ≤ B) (M : Struct) :
    ∃ counts ∈ allProfiles (allSubsets uList).length B,
      ∃ hne : canonElems (allSubsets uList) counts ≠ [],
        SameProfile uList.toFinset B M (canonStruct (allSubsets uList) counts hne) := by
  let colors := allSubsets uList
  let counts : List ℕ := colors.map (fun L => capCount B {a : M.U | colorOf M uList.toFinset a = L.toFinset})
  have hcounts_mem : counts ∈ allProfiles colors.length B := by
    rw [mem_allProfiles_iff]
    refine ⟨by simp [counts], ?_⟩
    intro c hc
    simp only [counts, List.mem_map] at hc
    obtain ⟨L, _, rfl⟩ := hc
    exact capCount_le B _
  have hne : canonElems colors counts ≠ [] := by
    obtain ⟨u₀⟩ := M.nonempty
    obtain ⟨L, hLmem, hLeq⟩ := allSubsets_surj_toFinset uList (colorOf M uList.toFinset u₀)
      (colorOf_mem_powerset M uList.toFinset u₀)
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hLmem
    have hidx' : idx < colors.length := hidx
    have hpos : 1 ≤ counts.getD idx 0 := by
      have hget : counts.getD idx 0 = capCount B {a : M.U | colorOf M uList.toFinset a = colors[idx].toFinset} := by
        rw [list_getD_eq counts idx 0 (by simp [counts]; exact hidx')]
        simp [counts]
      rw [hget]
      exact (hasAtLeast_iff_le_capCount B _ hB).mp ((hasAtLeast_one_iff _).mpr ⟨u₀, hLeq.symm⟩)
    intro hemp
    have hmem : (idx, 0) ∈ canonElems colors counts :=
      (mem_canonElems_iff colors counts (idx, 0)).mpr ⟨hidx', by dsimp only; omega⟩
    rw [hemp] at hmem
    simp at hmem
  refine ⟨counts, hcounts_mem, hne, ?_⟩
  -- Compare `HasAtLeast m` for each `S ∈ uList.toFinset.powerset`
  have hnd_fin : (colors.map List.toFinset).Nodup := allSubsets_nodup_toFinset' uList hnd
  intro S hS m hm
  obtain ⟨L, hLmem, hLeq⟩ := allSubsets_surj_toFinset uList S hS
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hLmem
  have hidx' : idx < colors.length := hidx
  have hLeq' : colors[idx].toFinset = S := hLeq
  have hcount_idx : counts.getD idx 0 = capCount B {a : M.U | colorOf M uList.toFinset a = S} := by
    rw [← hLeq', list_getD_eq counts idx 0 (by simp [counts]; exact hidx')]
    simp [counts]
  -- Identify `{b : (canonStruct colors counts hne).U | colorOf ... b = S}` with `{(idx, j) | j < counts.getD idx 0}`!
  have hcolor_canon : ∀ b : (canonStruct colors counts hne).U,
      colorOf (canonStruct colors counts hne) uList.toFinset b = (colors.getD b.1.1 []).toFinset := by
    intro b
    have hb1 : b.1.1 < colors.length := ((mem_canonElems_iff colors counts b.1).mp b.2).1
    ext p
    simp only [colorOf, Finset.mem_filter, List.mem_toFinset, canonStruct, list_contains_eq_true]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have hget : colors.getD b.1.1 [] = colors[b.1.1] := list_getD_eq colors b.1.1 [] hb1
    rw [hget] at h
    exact allSubsets_sub colors[b.1.1] (List.getElem_mem hb1) p h
  have hidx_iff : ∀ b : (canonStruct colors counts hne).U,
      colorOf (canonStruct colors counts hne) uList.toFinset b = S ↔ b.1.1 = idx := by
    intro b
    have hb1 : b.1.1 < colors.length := ((mem_canonElems_iff colors counts b.1).mp b.2).1
    rw [hcolor_canon b, ← hLeq', list_getD_eq colors b.1.1 [] hb1]
    constructor
    · intro h
      have hmap_eq : (colors.map List.toFinset)[b.1.1]'(by simp [hb1]) =
          (colors.map List.toFinset)[idx]'(by simp [hidx']) := by
        simp [h]
      have hinj := List.nodup_iff_injective_getElem.mp hnd_fin
      exact congrArg Fin.val (hinj (a₁ := ⟨b.1.1, by simp [hb1]⟩) (a₂ := ⟨idx, by simp [hidx']⟩) hmap_eq)
    · intro h; simp [h]
  rw [hasAtLeast_iff_le_capCount B _ hm, ← hcount_idx]
  -- Show `m ≤ counts.getD idx 0 ↔ HasAtLeast m {b | b.1.1 = idx}`
  have hset_eq : {b : (canonStruct colors counts hne).U | colorOf (canonStruct colors counts hne) uList.toFinset b = S} =
      {b : (canonStruct colors counts hne).U | b.1.1 = idx} := by
    ext b; exact hidx_iff b
  rw [hset_eq]
  constructor
  · intro hle
    refine ⟨fun i => ⟨(idx, i.val), (mem_canonElems_iff colors counts (idx, i.val)).mpr ⟨hidx', by dsimp only; omega⟩⟩, ?_, fun _ => rfl⟩
    intro i j hij
    exact Fin.ext (congrArg (fun x : (canonStruct colors counts hne).U => x.1.2) hij)
  · rintro ⟨f, hfinj, hf⟩
    have hmaps : ∀ i : Fin m, (f i).1.2 ∈ Finset.range (counts.getD idx 0) := by
      intro i
      rw [Finset.mem_range]
      have hmem := (mem_canonElems_iff colors counts (f i).1).mp (f i).2
      have h1 : (f i).1.1 = idx := hf i
      rw [h1] at hmem
      exact hmem.2
    have hfinj2 : Function.Injective (fun i : Fin m => (f i).1.2) := by
      intro i j hij
      apply hfinj
      apply Subtype.ext
      exact Prod.ext ((hf i).trans (hf j).symm) hij
    have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin m)))
      (t := Finset.range (counts.getD idx 0))
      (fun i => (f i).1.2) (fun i _ => hmaps i) (fun i _ j _ h => hfinj2 h)
    simpa [Finset.card_univ, Fintype.card_fin, Finset.card_range] using hcard

open Classical in
/-- Soundness and completeness of `decideMonadicIEP` for entailment on monadic `C²` sentences. -/
theorem decideMonadicIEP_iff_entails {φ ψ : C2Formula}
    (hφs : IsSentence φ) (hψs : IsSentence ψ) (hφm : IsMonadic φ) (hψm : IsMonadic ψ) :
    decideMonadicIEP φ ψ = true ↔ Entails φ ψ := by
  unfold decideMonadicIEP
  dsimp only
  let uList := (unarySyms φ ++ unarySyms ψ).dedup
  let colors := allSubsets uList
  let B := max 2 (max (maxK φ) (maxK ψ) + 1)
  have hB1 : 1 ≤ B := by dsimp only [B]; omega
  have hBφ : max 2 (maxK φ + 1) ≤ B := by dsimp only [B]; omega
  have hBψ : max 2 (maxK ψ + 1) ≤ B := by dsimp only [B]; omega
  change (allProfiles colors.length B).all (fun counts =>
    match canonElems colors counts with
    | [] => true
    | e0 :: rest =>
        let es := e0 :: rest
        !(evalFin colors es e0 e0 φ) || evalFin colors es e0 e0 ψ) = true ↔ Entails φ ψ
  rw [List.all_eq_true]
  constructor
  · intro hall M hMφ
    have hnd : uList.Nodup := List.nodup_dedup _
    obtain ⟨counts, hcounts, hne, hprof⟩ := exists_canon_sameProfile uList hnd B hB1 M
    have hspec := hall counts hcounts
    cases he : canonElems colors counts with
    | nil => exact (hne he).elim
    | cons e0 rest =>
      rw [he] at hspec
      dsimp only at hspec
      have he0_mem : e0 ∈ canonElems colors counts := by rw [he]; simp
      let uC : (canonStruct colors counts hne).U := ⟨e0, he0_mem⟩
      have hUφ : ∀ p ∈ unarySyms φ, p ∈ uList.toFinset := fun p hp => by
        simp [uList, hp]
      have hUψ : ∀ p ∈ unarySyms ψ, p ∈ uList.toFinset := fun p hp => by
        simp [uList, hp]
      -- Find an element of `M` with the same color as `uC` (which exists since `M` and `canonStruct` have same profile!)
      have hcolor_ex : ∃ vM : M.U, colorOf M uList.toFinset vM = colorOf (canonStruct colors counts hne) uList.toFinset uC := by
        have h1 : HasAtLeast 1 {b : (canonStruct colors counts hne).U |
            colorOf (canonStruct colors counts hne) uList.toFinset b =
            colorOf (canonStruct colors counts hne) uList.toFinset uC} :=
          (hasAtLeast_one_iff _).mpr ⟨uC, rfl⟩
        have h2 := (hprof _ (colorOf_mem_powerset _ _ uC) 1 hB1).mpr h1
        exact (hasAtLeast_one_iff _).mp h2
      obtain ⟨vM, hvM⟩ := hcolor_ex
      have hφ_M : eval M vM vM φ := (models_sentence_iff M hφs vM).mp hMφ
      have hφ_C : eval (canonStruct colors counts hne) uC uC φ :=
        (eval_of_same_profile uList.toFinset B M (canonStruct colors counts hne) hprof
          φ hφm hUφ hBφ vM vM uC uC hvM hvM (by simp)).mp hφ_M
      have hφ_fin : evalFin colors (e0 :: rest) e0 e0 φ = true := by
        rw [← he]
        exact (evalFin_iff_eval colors counts hne φ hφm uC uC).mpr hφ_C
      simp only [hφ_fin, Bool.not_true, Bool.false_or] at hspec
      rw [← he] at hspec
      have hψ_C : eval (canonStruct colors counts hne) uC uC ψ :=
        (evalFin_iff_eval colors counts hne ψ hψm uC uC).mp hspec
      have hψ_M : eval M vM vM ψ :=
        (eval_of_same_profile uList.toFinset B M (canonStruct colors counts hne) hprof
          ψ hψm hUψ hBψ vM vM uC uC hvM hvM (by simp)).mpr hψ_C
      exact (models_sentence_iff M hψs vM).mpr hψ_M
  · intro hent counts _
    cases he : canonElems colors counts with
    | nil => rfl
    | cons e0 rest =>
      dsimp only
      have hne : canonElems colors counts ≠ [] := by rw [he]; simp
      have he0_mem : e0 ∈ canonElems colors counts := by rw [he]; simp
      let uC : (canonStruct colors counts hne).U := ⟨e0, he0_mem⟩
      by_cases hφb : evalFin colors (e0 :: rest) e0 e0 φ = true
      · simp only [hφb, Bool.not_true, Bool.false_or]
        rw [← he] at hφb ⊢
        have hφ_C : eval (canonStruct colors counts hne) uC uC φ :=
          (evalFin_iff_eval colors counts hne φ hφm uC uC).mp hφb
        have hMφ : Models (canonStruct colors counts hne) φ :=
          (models_sentence_iff (canonStruct colors counts hne) hφs uC).mpr hφ_C
        have hMψ : Models (canonStruct colors counts hne) ψ := hent _ hMφ
        have hψ_C : eval (canonStruct colors counts hne) uC uC ψ :=
          (models_sentence_iff (canonStruct colors counts hne) hψs uC).mp hMψ
        exact (evalFin_iff_eval colors counts hne ψ hψm uC uC).mpr hψ_C
      · have hff : evalFin colors (e0 :: rest) e0 e0 φ = false := Bool.eq_false_iff.mpr hφb
        simp [hff]

/-! ### Section 5: Gluing Lemma & Craig Interpolation for Monadic `C²` -/

open Classical in
/-- Gluing lemma for monadic `C²` profiles:
if `M₁` and `M₂` have the same `B₀`-profile over `U₀ = U₁ ∩ U₂` with `B₀ = 2 ^ (U₁ ∪ U₂).card * B`
and `B ≥ 1`, then there exists a finite nonempty structure `M` matching `M₁`'s `B`-profile on `U₁`
and `M₂`'s `B`-profile on `U₂`. -/
lemma glue_of_same_profile (U₁ U₂ : Finset ℕ) (B : ℕ) (hB : 1 ≤ B) (M₁ M₂ : Struct)
    (hprof0 : SameProfile (U₁ ∩ U₂) (2 ^ (U₁ ∪ U₂).card * B) M₁ M₂) :
    ∃ M : Struct, SameProfile U₁ B M₁ M ∧ SameProfile U₂ B M₂ M := by
  let U₀ := U₁ ∩ U₂
  let B₀ := 2 ^ (U₁ ∪ U₂).card * B
  have sigma_fin_ext : ∀ {α : Type} {N : α → ℕ} {x y : Σ a : α, Fin (N a)},
      x.1 = y.1 → x.2.val = y.2.val → x = y := by
    rintro α N ⟨a, i⟩ ⟨b, j⟩ h1 h2
    dsimp only at h1 h2; subst h1
    exact congrArg (Sigma.mk a) (Fin.ext h2)
  -- Fiber construction for each common color `S₀ ∈ U₀.powerset`!
  -- For each `S₀ ∈ U₀.powerset`, construct a finite type `Fin (fiberSize S₀)` together with
  -- a `U₁`-coloring `f₁` and a `U₂`-coloring `f₂` matching `M₁`'s and `M₂`'s `B`-profiles on extensions of `S₀`!
  have hfiber : ∀ S₀ : {S : Finset ℕ // S ∈ U₀.powerset},
      ∃ (N : ℕ) (c₁ : Fin N → Finset ℕ) (c₂ : Fin N → Finset ℕ),
        (HasAtLeast 1 {a : M₁.U | colorOf M₁ U₀ a = S₀.1} → 1 ≤ N) ∧
        (∀ i : Fin N, c₁ i ∈ U₁.powerset ∧ c₁ i ∩ U₀ = S₀.1) ∧
        (∀ i : Fin N, c₂ i ∈ U₂.powerset ∧ c₂ i ∩ U₀ = S₀.1) ∧
        (∀ S₁ ∈ U₁.powerset, S₁ ∩ U₀ = S₀.1 →
          ∀ m ≤ B, HasAtLeast m {a : M₁.U | colorOf M₁ U₁ a = S₁} ↔
                   HasAtLeast m {i : Fin N | c₁ i = S₁}) ∧
        (∀ S₂ ∈ U₂.powerset, S₂ ∩ U₀ = S₀.1 →
          ∀ m ≤ B, HasAtLeast m {b : M₂.U | colorOf M₂ U₂ b = S₂} ↔
                   HasAtLeast m {i : Fin N | c₂ i = S₂}) := by
    intro ⟨S₀, hS0⟩
    let A₁ : Set M₁.U := {a : M₁.U | colorOf M₁ U₀ a = S₀}
    let A₂ : Set M₂.U := {b : M₂.U | colorOf M₂ U₀ b = S₀}
    have hcap0_eq : capCount B₀ A₁ = capCount B₀ A₂ :=
      (sameProfile_iff_capCount U₀ B₀ M₁ M₂).mp hprof0 S₀ hS0
    by_cases hlt : capCount B₀ A₁ < B₀
    · -- Case 1: Both `A₁` and `A₂` are finite of exact cardinality `N = capCount B₀ A₁ < B₀`!
      let N := capCount B₀ A₁
      have hlt2 : capCount B₀ A₂ < B₀ := hcap0_eq ▸ hlt
      obtain ⟨e₁⟩ := equiv_fin_of_capCount_lt B₀ A₁ hlt
      obtain ⟨e₂'⟩ := equiv_fin_of_capCount_lt B₀ A₂ hlt2
      let e₂ : Fin N ≃ {b : M₂.U // b ∈ A₂} :=
        (Equiv.cast (congrArg Fin hcap0_eq)).trans e₂'
      refine ⟨N, fun i => colorOf M₁ U₁ (e₁ i).1, fun i => colorOf M₂ U₂ (e₂ i).1,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro h1
        have hB0_pos : 1 ≤ B₀ := Nat.mul_pos (Nat.pow_pos (by omega)) hB
        exact (hasAtLeast_iff_le_capCount B₀ A₁ hB0_pos).mp h1
      · intro i
        exact ⟨colorOf_mem_powerset M₁ U₁ _,
          (colorOf_inter M₁ Finset.inter_subset_left _).trans (e₁ i).2⟩
      · intro i
        exact ⟨colorOf_mem_powerset M₂ U₂ _,
          (colorOf_inter M₂ Finset.inter_subset_right _).trans (e₂ i).2⟩
      · intro S₁ _ hS10 m _
        constructor
        · rintro ⟨f, hfinj, hf⟩
          refine ⟨fun k => e₁.symm ⟨f k, (colorOf_inter M₁ Finset.inter_subset_left (f k)).symm.trans
            (by rw [hf k, hS10])⟩, ?_, fun k => ?_⟩
          · intro k₁ k₂ hk
            have := e₁.symm.injective hk
            exact hfinj (congrArg Subtype.val this)
          · simpa using hf k
        · rintro ⟨f, hfinj, hf⟩
          refine ⟨fun k => (e₁ (f k)).1, ?_, fun k => hf k⟩
          intro k₁ k₂ hk
          exact hfinj (e₁.injective (Subtype.ext hk))
      · intro S₂ _ hS20 m _
        constructor
        · rintro ⟨f, hfinj, hf⟩
          refine ⟨fun k => e₂.symm ⟨f k, (colorOf_inter M₂ Finset.inter_subset_right (f k)).symm.trans
            (by rw [hf k, hS20])⟩, ?_, fun k => ?_⟩
          · intro k₁ k₂ hk
            have := e₂.symm.injective hk
            exact hfinj (congrArg Subtype.val this)
          · simpa using hf k
        · rintro ⟨f, hfinj, hf⟩
          refine ⟨fun k => (e₂ (f k)).1, ?_, fun k => hf k⟩
          intro k₁ k₂ hk
          exact hfinj (e₂.injective (Subtype.ext hk))
    · -- Case 2: Both `A₁` and `A₂` have at least `B₀ = 2 ^ (U₁ ∪ U₂).card * B` elements!
      have hge1 : HasAtLeast B₀ A₁ := by
        have hle := capCount_le B₀ A₁
        have heq : capCount B₀ A₁ = B₀ := by omega
        exact heq ▸ hasAtLeast_capCount B₀ A₁
      have hge2 : HasAtLeast B₀ A₂ := (hprof0 S₀ hS0 B₀ (le_refl B₀)).mp hge1
      let E₁ := U₁.powerset.filter (fun S₁ => S₁ ∩ U₀ = S₀)
      let E₂ := U₂.powerset.filter (fun S₂ => S₂ ∩ U₀ = S₀)
      have hE1_card : E₁.card ≤ 2 ^ (U₁ ∪ U₂).card := by
        calc E₁.card ≤ U₁.powerset.card := Finset.card_filter_le _ _
          _ = 2 ^ U₁.card := Finset.card_powerset U₁
          _ ≤ 2 ^ (U₁ ∪ U₂).card := Nat.pow_le_pow_right (by omega)
              (Finset.card_le_card Finset.subset_union_left)
      have hE2_card : E₂.card ≤ 2 ^ (U₁ ∪ U₂).card := by
        calc E₂.card ≤ U₂.powerset.card := Finset.card_filter_le _ _
          _ = 2 ^ U₂.card := Finset.card_powerset U₂
          _ ≤ 2 ^ (U₁ ∪ U₂).card := Nat.pow_le_pow_right (by omega)
              (Finset.card_le_card Finset.subset_union_right)
      have hB0_pos : 1 ≤ B₀ := Nat.mul_pos (Nat.pow_pos (by omega)) hB
      -- Notice `E₁` is nonempty because `A₁` is nonempty (since `B₀ ≥ 1`)!
      have hE1_ne : E₁.Nonempty := by
        obtain ⟨a, ha⟩ := (hasAtLeast_one_iff A₁).mp (hasAtLeast_le hB0_pos hge1)
        exact ⟨colorOf M₁ U₁ a, Finset.mem_filter.mpr
          ⟨colorOf_mem_powerset M₁ U₁ a, (colorOf_inter M₁ Finset.inter_subset_left a).trans ha⟩⟩
      have hE2_ne : E₂.Nonempty := by
        obtain ⟨b, hb⟩ := (hasAtLeast_one_iff A₂).mp (hasAtLeast_le hB0_pos hge2)
        exact ⟨colorOf M₂ U₂ b, Finset.mem_filter.mpr
          ⟨colorOf_mem_powerset M₂ U₂ b, (colorOf_inter M₂ Finset.inter_subset_right b).trans hb⟩⟩
      have hE1_pigeon : ∃ S₁s ∈ E₁, HasAtLeast B {a : M₁.U | colorOf M₁ U₁ a = S₁s} := by
        have hle_mul : E₁.card * B ≤ B₀ := Nat.mul_le_mul_right B hE1_card
        obtain ⟨S₁s, hS1s, hhas⟩ := hasAtLeast_pigeonhole E₁ hE1_ne B hB A₁ (colorOf M₁ U₁)
          (fun a ha => Finset.mem_filter.mpr
            ⟨colorOf_mem_powerset M₁ U₁ a, (colorOf_inter M₁ Finset.inter_subset_left a).trans ha⟩)
          (hasAtLeast_le hle_mul hge1)
        exact ⟨S₁s, hS1s, hasAtLeast_mono (fun a ha => ha.2) hhas⟩
      have hE2_pigeon : ∃ S₂s ∈ E₂, HasAtLeast B {b : M₂.U | colorOf M₂ U₂ b = S₂s} := by
        have hle_mul : E₂.card * B ≤ B₀ := Nat.mul_le_mul_right B hE2_card
        obtain ⟨S₂s, hS2s, hhas⟩ := hasAtLeast_pigeonhole E₂ hE2_ne B hB A₂ (colorOf M₂ U₂)
          (fun b hb => Finset.mem_filter.mpr
            ⟨colorOf_mem_powerset M₂ U₂ b, (colorOf_inter M₂ Finset.inter_subset_right b).trans hb⟩)
          (hasAtLeast_le hle_mul hge2)
        exact ⟨S₂s, hS2s, hasAtLeast_mono (fun b hb => hb.2) hhas⟩
      obtain ⟨S₁s, hS1s, hS1s_B⟩ := hE1_pigeon
      obtain ⟨S₂s, hS2s, hS2s_B⟩ := hE2_pigeon
      let cnt1 (S₁ : Finset ℕ) : ℕ := capCount B {a : M₁.U | colorOf M₁ U₁ a = S₁}
      let cnt2 (S₂ : Finset ℕ) : ℕ := capCount B {b : M₂.U | colorOf M₂ U₂ b = S₂}
      have hcnt1_s : cnt1 S₁s = B :=
        le_antisymm (capCount_le B _) ((hasAtLeast_iff_le_capCount B _ (le_refl B)).mp hS1s_B)
      have hcnt2_s : cnt2 S₂s = B :=
        le_antisymm (capCount_le B _) ((hasAtLeast_iff_le_capCount B _ (le_refl B)).mp hS2s_B)
      let sum1 := ∑ S₁ ∈ E₁, cnt1 S₁
      let sum2 := ∑ S₂ ∈ E₂, cnt2 S₂
      let N := max sum1 sum2
      let d1 (S₁ : Finset ℕ) : ℕ := if S₁ = S₁s then cnt1 S₁ + (N - sum1) else cnt1 S₁
      let d2 (S₂ : Finset ℕ) : ℕ := if S₂ = S₂s then cnt2 S₂ + (N - sum2) else cnt2 S₂
      have hsum_d1 : ∑ S₁ ∈ E₁, d1 S₁ = N := by
        have h1 : ∑ S₁ ∈ E₁, d1 S₁ = (∑ S₁ ∈ E₁, cnt1 S₁) + (N - sum1) := by
          have : ∑ S₁ ∈ E₁, d1 S₁ = ∑ S₁ ∈ E₁, (cnt1 S₁ + if S₁ = S₁s then N - sum1 else 0) :=
            Finset.sum_congr rfl (fun S₁ _ => by by_cases h : S₁ = S₁s <;> simp [d1, h])
          rw [this, Finset.sum_add_distrib]
          simp [hS1s]
        have : sum1 ≤ N := le_max_left _ _
        omega
      have hsum_d2 : ∑ S₂ ∈ E₂, d2 S₂ = N := by
        have h2 : ∑ S₂ ∈ E₂, d2 S₂ = (∑ S₂ ∈ E₂, cnt2 S₂) + (N - sum2) := by
          have : ∑ S₂ ∈ E₂, d2 S₂ = ∑ S₂ ∈ E₂, (cnt2 S₂ + if S₂ = S₂s then N - sum2 else 0) :=
            Finset.sum_congr rfl (fun S₂ _ => by by_cases h : S₂ = S₂s <;> simp [d2, h])
          rw [this, Finset.sum_add_distrib]
          simp [hS2s]
        have : sum2 ≤ N := le_max_right _ _
        omega
      have hN_ge_B : B ≤ N := by
        have hle1 : cnt1 S₁s ≤ sum1 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hS1s
        have hle2 : sum1 ≤ N := le_max_left _ _
        omega
      -- Biject `Fin N` with `Σ S₁ : E₁, Fin (d1 S₁.1)` and `Σ S₂ : E₂, Fin (d2 S₂.1)`!
      let e₁ : Fin N ≃ (Σ S₁ : {x // x ∈ E₁}, Fin (d1 S₁.1)) :=
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_sigma]
          simp only [Fintype.card_fin]
          rw [Finset.sum_coe_sort E₁ d1]
          exact hsum_d1)).symm
      let e₂ : Fin N ≃ (Σ S₂ : {x // x ∈ E₂}, Fin (d2 S₂.1)) :=
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_sigma]
          simp only [Fintype.card_fin]
          rw [Finset.sum_coe_sort E₂ d2]
          exact hsum_d2)).symm
      refine ⟨N, fun i => (e₁ i).1.1, fun i => (e₂ i).1.1, fun _ => by omega, ?_, ?_, ?_, ?_⟩
      · intro i; exact Finset.mem_filter.mp (e₁ i).1.2
      · intro i; exact Finset.mem_filter.mp (e₂ i).1.2
      · intro S₁ hS1 hS10 m hm
        have hS1E : S₁ ∈ E₁ := Finset.mem_filter.mpr ⟨hS1, hS10⟩
        rw [hasAtLeast_iff_le_capCount B _ hm]
        -- Show `HasAtLeast m {i : Fin N | (e₁ i).1.1 = S₁} ↔ m ≤ d1 S₁`
        have hcard_S1 : (Finset.univ.filter (fun i : Fin N => (e₁ i).1.1 = S₁)).card = d1 S₁ := by
          have hbij : (Finset.univ.filter (fun i : Fin N => (e₁ i).1.1 = S₁)).card =
              (Finset.univ : Finset (Fin (d1 S₁))).card := by
            refine Finset.card_bij (fun i hi => by
              have heq : (e₁ i).1.1 = S₁ := (Finset.mem_filter.mp hi).2
              exact Fin.cast (congrArg d1 heq) (e₁ i).2) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i₁ hi1 i₂ hi2 hcast
              have h1 : (e₁ i₁).1.1 = S₁ := (Finset.mem_filter.mp hi1).2
              have h2 : (e₁ i₂).1.1 = S₁ := (Finset.mem_filter.mp hi2).2
              have hval : (e₁ i₁).2.val = (e₁ i₂).2.val := by
                have := congrArg Fin.val hcast; simpa using this
              apply e₁.injective
              exact sigma_fin_ext (Subtype.ext (h1.trans h2.symm)) hval
            · intro j _
              refine ⟨e₁.symm ⟨⟨S₁, hS1E⟩, j⟩, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
              · apply Fin.ext
                have h := e₁.apply_symm_apply ⟨⟨S₁, hS1E⟩, j⟩
                rw [Fin.val_cast, h]
          simpa [Finset.card_univ, Fintype.card_fin] using hbij
        have hhas_iff : HasAtLeast m {i : Fin N | (e₁ i).1.1 = S₁} ↔ m ≤ d1 S₁ := by
          rw [hasAtLeast_iff_le_capCount B _ hm, capCount_eq_card_of_fintype]
          simp only [Set.mem_ofPred_eq, hcard_S1, le_min_iff, hm, true_and]
        rw [hhas_iff]
        change m ≤ cnt1 S₁ ↔ m ≤ d1 S₁
        by_cases hS : S₁ = S₁s
        · subst hS; simp only [d1, ite_true, hcnt1_s]; omega
        · simp [d1, hS]
      · intro S₂ hS2 hS20 m hm
        have hS2E : S₂ ∈ E₂ := Finset.mem_filter.mpr ⟨hS2, hS20⟩
        rw [hasAtLeast_iff_le_capCount B _ hm]
        have hcard_S2 : (Finset.univ.filter (fun i : Fin N => (e₂ i).1.1 = S₂)).card = d2 S₂ := by
          have hbij : (Finset.univ.filter (fun i : Fin N => (e₂ i).1.1 = S₂)).card =
              (Finset.univ : Finset (Fin (d2 S₂))).card := by
            refine Finset.card_bij (fun i hi => by
              have heq : (e₂ i).1.1 = S₂ := (Finset.mem_filter.mp hi).2
              exact Fin.cast (congrArg d2 heq) (e₂ i).2) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i₁ hi1 i₂ hi2 hcast
              have h1 : (e₂ i₁).1.1 = S₂ := (Finset.mem_filter.mp hi1).2
              have h2 : (e₂ i₂).1.1 = S₂ := (Finset.mem_filter.mp hi2).2
              have hval : (e₂ i₁).2.val = (e₂ i₂).2.val := by
                have := congrArg Fin.val hcast; simpa using this
              apply e₂.injective
              exact sigma_fin_ext (Subtype.ext (h1.trans h2.symm)) hval
            · intro j _
              refine ⟨e₂.symm ⟨⟨S₂, hS2E⟩, j⟩, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
              · apply Fin.ext
                have h := e₂.apply_symm_apply ⟨⟨S₂, hS2E⟩, j⟩
                rw [Fin.val_cast, h]
          simpa [Finset.card_univ, Fintype.card_fin] using hbij
        have hhas_iff : HasAtLeast m {i : Fin N | (e₂ i).1.1 = S₂} ↔ m ≤ d2 S₂ := by
          rw [hasAtLeast_iff_le_capCount B _ hm, capCount_eq_card_of_fintype]
          simp only [Set.mem_ofPred_eq, hcard_S2, le_min_iff, hm, true_and]
        rw [hhas_iff]
        change m ≤ cnt2 S₂ ↔ m ≤ d2 S₂
        by_cases hS : S₂ = S₂s
        · subst hS; simp only [d2, ite_true, hcnt2_s]; omega
        · simp [d2, hS]
  -- Assemble the disjoint union structure `M` over all `S₀ : {S // S ∈ U₀.powerset}`!
  let N_of (S₀ : {S : Finset ℕ // S ∈ U₀.powerset}) : ℕ := (hfiber S₀).choose
  let c1_of (S₀ : {S : Finset ℕ // S ∈ U₀.powerset}) : Fin (N_of S₀) → Finset ℕ :=
    (hfiber S₀).choose_spec.choose
  let c2_of (S₀ : {S : Finset ℕ // S ∈ U₀.powerset}) : Fin (N_of S₀) → Finset ℕ :=
    (hfiber S₀).choose_spec.choose_spec.choose
  have hspec (S₀ : {S : Finset ℕ // S ∈ U₀.powerset}) :=
    (hfiber S₀).choose_spec.choose_spec.choose_spec
  let M : Struct := {
    U := Σ S₀ : {S : Finset ℕ // S ∈ U₀.powerset}, Fin (N_of S₀)
    nonempty := by
      obtain ⟨a₁⟩ := M₁.nonempty
      let S₀ : {S : Finset ℕ // S ∈ U₀.powerset} := ⟨colorOf M₁ U₀ a₁, colorOf_mem_powerset M₁ U₀ a₁⟩
      have hpos : 1 ≤ N_of S₀ := (hspec S₀).1 ((hasAtLeast_one_iff _).mpr ⟨a₁, rfl⟩)
      exact ⟨⟨S₀, ⟨0, by omega⟩⟩⟩
    unary := fun p x => if p ∈ U₁ then p ∈ c1_of x.1 x.2 else p ∈ c2_of x.1 x.2
    binary := fun _ _ _ => False
  }
  have hM_c1 : ∀ x : M.U, colorOf M U₁ x = c1_of x.1 x.2 := by
    intro x
    ext p
    simp only [colorOf, Finset.mem_filter, M]
    by_cases hp : p ∈ U₁
    · simp [hp]
    · simp only [hp, false_and, false_iff]
      intro hpm
      exact hp ((Finset.mem_powerset.mp ((hspec x.1).2.1 x.2).1) hpm)
  have hM_c2 : ∀ x : M.U, colorOf M U₂ x = c2_of x.1 x.2 := by
    intro x
    ext p
    simp only [colorOf, Finset.mem_filter, M]
    by_cases hp2 : p ∈ U₂
    · simp only [hp2, true_and]
      by_cases hp1 : p ∈ U₁
      · simp only [if_pos hp1]
        have hp0 : p ∈ U₀ := Finset.mem_inter.mpr ⟨hp1, hp2⟩
        have h1 : p ∈ c1_of x.1 x.2 ↔ p ∈ x.1.1 := by
          rw [← ((hspec x.1).2.1 x.2).2, Finset.mem_inter]; simp only [hp0, and_true]; rfl
        have h2 : p ∈ c2_of x.1 x.2 ↔ p ∈ x.1.1 := by
          rw [← ((hspec x.1).2.2.1 x.2).2, Finset.mem_inter]; simp only [hp0, and_true]; rfl
        exact h1.trans h2.symm
      · simp [hp1]
    · simp only [hp2, false_and, false_iff]
      intro hpm
      exact hp2 ((Finset.mem_powerset.mp ((hspec x.1).2.2.1 x.2).1) hpm)
  refine ⟨M, ?_, ?_⟩
  · intro S₁ hS1 m hm
    let S₀ : {S : Finset ℕ // S ∈ U₀.powerset} :=
      ⟨S₁ ∩ U₀, Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    rw [(hspec S₀).2.2.2.1 S₁ hS1 rfl m hm]
    constructor
    · rintro ⟨f, hfinj, hf⟩
      refine ⟨fun k => ⟨S₀, f k⟩, ?_, fun k => by show colorOf M U₁ ⟨S₀, f k⟩ = S₁; rw [hM_c1]; exact hf k⟩
      intro k₁ k₂ hk
      have h2 := eq_of_heq (Sigma.ext_iff.mp hk).2
      exact hfinj h2
    · rintro ⟨f, hfinj, hf⟩
      have hfst : ∀ k : Fin m, (f k).1 = S₀ := by
        intro k
        have hc : c1_of (f k).1 (f k).2 = S₁ := by rw [← hM_c1]; exact hf k
        have h12 : c1_of (f k).1 (f k).2 ∩ U₀ = (f k).1.1 := ((hspec (f k).1).2.1 (f k).2).2
        rw [hc] at h12
        exact Subtype.ext h12.symm
      refine ⟨fun k => Fin.cast (congrArg N_of (hfst k)) (f k).2, ?_, fun k => ?_⟩
      · intro k₁ k₂ hk
        have hval : (f k₁).2.val = (f k₂).2.val := by
          have := congrArg Fin.val hk; simpa using this
        apply hfinj
        exact sigma_fin_ext ((hfst k₁).trans (hfst k₂).symm) hval
      · have hfk : c1_of (f k).1 (f k).2 = S₁ := by rw [← hM_c1]; exact hf k
        have heq_f : ∀ (T : {S : Finset ℕ // S ∈ U₀.powerset}) (hT : T = S₀) (j : Fin (N_of T)),
            c1_of S₀ (Fin.cast (congrArg N_of hT) j) = c1_of T j := by
          rintro T rfl j; rfl
        change c1_of S₀ (Fin.cast (congrArg N_of (hfst k)) (f k).2) = S₁
        rw [heq_f (f k).1 (hfst k) (f k).2, hfk]
  · intro S₂ hS2 m hm
    let S₀ : {S : Finset ℕ // S ∈ U₀.powerset} :=
      ⟨S₂ ∩ U₀, Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    rw [(hspec S₀).2.2.2.2 S₂ hS2 rfl m hm]
    constructor
    · rintro ⟨f, hfinj, hf⟩
      refine ⟨fun k => ⟨S₀, f k⟩, ?_, fun k => by show colorOf M U₂ ⟨S₀, f k⟩ = S₂; rw [hM_c2]; exact hf k⟩
      intro k₁ k₂ hk
      have h2 := eq_of_heq (Sigma.ext_iff.mp hk).2
      exact hfinj h2
    · rintro ⟨f, hfinj, hf⟩
      have hfst : ∀ k : Fin m, (f k).1 = S₀ := by
        intro k
        have hc : c2_of (f k).1 (f k).2 = S₂ := by rw [← hM_c2]; exact hf k
        have h12 : c2_of (f k).1 (f k).2 ∩ U₀ = (f k).1.1 := ((hspec (f k).1).2.2.1 (f k).2).2
        rw [hc] at h12
        exact Subtype.ext h12.symm
      refine ⟨fun k => Fin.cast (congrArg N_of (hfst k)) (f k).2, ?_, fun k => ?_⟩
      · intro k₁ k₂ hk
        have hval : (f k₁).2.val = (f k₂).2.val := by
          have := congrArg Fin.val hk; simpa using this
        apply hfinj
        exact sigma_fin_ext ((hfst k₁).trans (hfst k₂).symm) hval
      · have hfk : c2_of (f k).1 (f k).2 = S₂ := by rw [← hM_c2]; exact hf k
        have heq_f : ∀ (T : {S : Finset ℕ // S ∈ U₀.powerset}) (hT : T = S₀) (j : Fin (N_of T)),
            c2_of S₀ (Fin.cast (congrArg N_of hT) j) = c2_of T j := by
          rintro T rfl j; rfl
        change c2_of S₀ (Fin.cast (congrArg N_of (hfst k)) (f k).2) = S₂
        rw [heq_f (f k).1 (hfst k) (f k).2, hfk]

/-! #### Formula Builders for Monadic `C²` Interpolants -/

def conjList : List C2Formula → C2Formula
  | [] => .top
  | f :: fs => .and f (conjList fs)

def disjList : List C2Formula → C2Formula
  | [] => .bot
  | f :: fs => .or f (disjList fs)

lemma eval_conjList (M : Struct) (ax ay : M.U) :
    ∀ fs : List C2Formula, eval M ax ay (conjList fs) ↔ ∀ f ∈ fs, eval M ax ay f
  | [] => by simp [conjList, eval]
  | f :: fs => by simp [conjList, eval, eval_conjList M ax ay fs]

lemma eval_disjList (M : Struct) (ax ay : M.U) :
    ∀ fs : List C2Formula, eval M ax ay (disjList fs) ↔ ∃ f ∈ fs, eval M ax ay f
  | [] => by simp [disjList, eval]
  | f :: fs => by simp [disjList, eval, eval_disjList M ax ay fs]

lemma freeVars_conjList {S : Finset Var2} :
    ∀ fs : List C2Formula, (∀ f ∈ fs, freeVars f ⊆ S) → freeVars (conjList fs) ⊆ S
  | [], _ => by simp [conjList, freeVars]
  | f :: fs, h => by
      simp only [conjList, freeVars]
      exact Finset.union_subset (h f (by simp)) (freeVars_conjList fs (fun g hg => h g (by simp [hg])))

lemma freeVars_disjList :
    ∀ fs : List C2Formula, (∀ f ∈ fs, IsSentence f) → IsSentence (disjList fs)
  | [], _ => rfl
  | f :: fs, h => by
      have h1 : freeVars f = ∅ := h f (by simp)
      have h2 : freeVars (disjList fs) = ∅ := freeVars_disjList fs (fun g hg => h g (by simp [hg]))
      simp only [disjList, IsSentence, freeVars, h1, h2, Finset.union_empty]

lemma sig_conjList {S₀ : Finset (ℕ ⊕ ℕ)} :
    ∀ fs : List C2Formula, (∀ f ∈ fs, sig f ⊆ S₀) → sig (conjList fs) ⊆ S₀
  | [], _ => by simp [conjList, sig]
  | f :: fs, h => by
      simp only [conjList, sig]
      exact Finset.union_subset (h f (by simp)) (sig_conjList fs (fun g hg => h g (by simp [hg])))

lemma sig_disjList {S₀ : Finset (ℕ ⊕ ℕ)} :
    ∀ fs : List C2Formula, (∀ f ∈ fs, sig f ⊆ S₀) → sig (disjList fs) ⊆ S₀
  | [], _ => by simp [disjList, sig]
  | f :: fs, h => by
      simp only [disjList, sig]
      exact Finset.union_subset (h f (by simp)) (sig_disjList fs (fun g hg => h g (by simp [hg])))

/-- Formula asserting that `x` has exact `uList`-color `S`. -/
def colorForm (uList : List ℕ) (S : Finset ℕ) : C2Formula :=
  conjList (uList.map (fun p => if p ∈ S then .unary p .x else .neg (.unary p .x)))

open Classical in
lemma eval_colorForm (M : Struct) (uList : List ℕ) (S : Finset ℕ) (hS : S ⊆ uList.toFinset)
    (ax ay : M.U) :
    eval M ax ay (colorForm uList S) ↔ colorOf M uList.toFinset ax = S := by
  rw [colorForm, eval_conjList]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h
    ext p
    simp only [colorOf, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hpL, hMp⟩
      have hp := h p hpL
      by_cases hpS : p ∈ S
      · exact hpS
      · simp [hpS, eval, pick] at hp; exact (hp hMp).elim
    · intro hpS
      have hpL : p ∈ uList := List.mem_toFinset.mp (hS hpS)
      have hp := h p hpL
      simp [hpS, eval, pick] at hp
      exact ⟨hpL, hp⟩
  · intro heq p hpL
    by_cases hpS : p ∈ S
    · simp only [if_pos hpS, eval, pick]
      rw [← heq] at hpS
      exact (Finset.mem_filter.mp hpS).2
    · simp only [if_neg hpS, eval, pick]
      intro hMp
      apply hpS
      rw [← heq]
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hpL, hMp⟩

lemma freeVars_colorForm (uList : List ℕ) (S : Finset ℕ) :
    freeVars (colorForm uList S) ⊆ {.x} := by
  apply freeVars_conjList
  intro f hf
  rw [List.mem_map] at hf
  obtain ⟨p, _, rfl⟩ := hf
  split_ifs <;> simp [freeVars]

lemma sig_colorForm (uList : List ℕ) (S : Finset ℕ) :
    sig (colorForm uList S) ⊆ uList.toFinset.image Sum.inl := by
  apply sig_conjList
  intro f hf
  rw [List.mem_map] at hf
  obtain ⟨p, hp, rfl⟩ := hf
  split_ifs <;> intro s hs <;> simp only [sig, Finset.mem_singleton] at hs <;>
    subst hs <;> exact Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩

/-- Sentence asserting that a structure has the exact `B₀`-capped profile `v` over `uList`. -/
def profileForm (uList : List ℕ) (B₀ : ℕ) (v : Finset ℕ → ℕ) : C2Formula :=
  conjList ((allSubsets uList).map (fun L =>
    let S := L.toFinset
    let c := v S
    if c < B₀ then c2ExistsExact c .x (colorForm uList S)
    else .existsGE B₀ .x (colorForm uList S)))

lemma isSentence_profileForm (uList : List ℕ) (B₀ : ℕ) (v : Finset ℕ → ℕ) :
    IsSentence (profileForm uList B₀ v) := by
  rw [IsSentence, ← Finset.subset_empty]
  apply freeVars_conjList
  intro f hf
  rw [List.mem_map] at hf
  obtain ⟨L, _, rfl⟩ := hf
  dsimp only
  split_ifs
  · simp only [c2ExistsExact, freeVars]
    have hsub := freeVars_colorForm uList L.toFinset
    refine Finset.union_subset ?_ ?_ <;>
      · intro w hw
        have hw' := Finset.mem_erase.mp hw
        have hww := hsub hw'.2
        simp at hww
        exact (hw'.1 hww).elim
  · intro w hw
    simp only [freeVars, Finset.mem_erase] at hw
    have hww := freeVars_colorForm uList L.toFinset hw.2
    simp at hww
    exact (hw.1 hww).elim

lemma sig_profileForm (uList : List ℕ) (B₀ : ℕ) (v : Finset ℕ → ℕ) :
    sig (profileForm uList B₀ v) ⊆ uList.toFinset.image Sum.inl := by
  apply sig_conjList
  intro f hf
  rw [List.mem_map] at hf
  obtain ⟨L, _, rfl⟩ := hf
  dsimp only
  split_ifs
  · simp only [c2ExistsExact, sig, Finset.union_idempotent]
    exact sig_colorForm uList L.toFinset
  · exact sig_colorForm uList L.toFinset

open Classical in
lemma models_profileForm_iff (uList : List ℕ) (B₀ : ℕ) (v : Finset ℕ → ℕ)
    (hv : ∀ S ∈ uList.toFinset.powerset, v S ≤ B₀) (M : Struct) :
    Models M (profileForm uList B₀ v) ↔
      ∀ S ∈ uList.toFinset.powerset, capCount B₀ {a : M.U | colorOf M uList.toFinset a = S} = v S := by
  obtain ⟨u₀⟩ := M.nonempty
  rw [models_sentence_iff M (isSentence_profileForm uList B₀ v) u₀, profileForm, eval_conjList]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have hL_eval : ∀ L ∈ allSubsets uList,
      eval M u₀ u₀ (if v L.toFinset < B₀ then c2ExistsExact (v L.toFinset) .x (colorForm uList L.toFinset)
        else .existsGE B₀ .x (colorForm uList L.toFinset)) ↔
      capCount B₀ {a : M.U | colorOf M uList.toFinset a = L.toFinset} = v L.toFinset := by
    intro L hL
    have hsub : L.toFinset ⊆ uList.toFinset := fun p hp =>
      List.mem_toFinset.mpr (allSubsets_sub L hL p (List.mem_toFinset.mp hp))
    have hmem : L.toFinset ∈ uList.toFinset.powerset := Finset.mem_powerset.mpr hsub
    have hleB : v L.toFinset ≤ B₀ := hv _ hmem
    have hset : {a : M.U | eval M a u₀ (colorForm uList L.toFinset)} =
        {a : M.U | colorOf M uList.toFinset a = L.toFinset} := by
      ext a; exact eval_colorForm M uList L.toFinset hsub a u₀
    by_cases hlt : v L.toFinset < B₀
    · rw [if_pos hlt]
      simp only [c2ExistsExact, eval]
      change (HasAtLeast (v L.toFinset) {a : M.U | eval M a u₀ (colorForm uList L.toFinset)} ∧
        ¬ HasAtLeast (v L.toFinset + 1) {a : M.U | eval M a u₀ (colorForm uList L.toFinset)}) ↔ _
      rw [hset, hasAtLeast_iff_le_capCount B₀ _ (by omega),
        hasAtLeast_iff_le_capCount B₀ _ (by omega)]
      omega
    · rw [if_neg hlt]
      have heqB : v L.toFinset = B₀ := by omega
      change HasAtLeast B₀ {a : M.U | eval M a u₀ (colorForm uList L.toFinset)} ↔ _
      rw [hset, hasAtLeast_iff_le_capCount B₀ _ (le_refl B₀), heqB]
      have hcaple := capCount_le B₀ {a : M.U | colorOf M uList.toFinset a = L.toFinset}
      omega
  constructor
  · intro hall S hS
    obtain ⟨L, hL, rfl⟩ := allSubsets_surj_toFinset uList S hS
    exact (hL_eval L hL).mp (hall L hL)
  · intro hall L hL
    have hmem : L.toFinset ∈ uList.toFinset.powerset := Finset.mem_powerset.mpr
      (fun p hp => List.mem_toFinset.mpr (allSubsets_sub L hL p (List.mem_toFinset.mp hp)))
    exact (hL_eval L hL).mpr (hall L.toFinset hmem)

open Classical in
/-- Craig Interpolation Property for Monadic `C²`:
every valid entailment `φ ⊨ ψ` between monadic `C²` sentences admits a `C²` sentence interpolant `χ`
in the common signature `sig φ ∩ sig ψ`. -/
theorem monadic_craig_interpolation {φ ψ : C2Formula}
    (hφs : IsSentence φ) (hψs : IsSentence ψ) (hφm : IsMonadic φ) (hψm : IsMonadic ψ) :
    HasInterpolant φ ψ ↔ Entails φ ψ := by
  constructor
  · rintro ⟨χ, _, _, h1, h2⟩ M hM
    exact h2 M (h1 M hM)
  · intro hent
    let U₁ : Finset ℕ := (unarySyms φ).toFinset
    let U₂ : Finset ℕ := (unarySyms ψ).toFinset
    let U₀ : Finset ℕ := U₁ ∩ U₂
    let uList₀ : List ℕ := U₀.toList
    have huList₀_eq : uList₀.toFinset = U₀ := Finset.toList_toFinset U₀
    let B : ℕ := max 2 (max (maxK φ) (maxK ψ) + 1)
    let B₀ : ℕ := 2 ^ (U₁ ∪ U₂).card * B
    -- Enumerate all `U₀`-profiles realized by some model `M₁` of `φ`!
    let ProfType := {S : Finset ℕ // S ∈ U₀.powerset} → Fin (B₀ + 1)
    let extendProf (v : ProfType) (S : Finset ℕ) : ℕ :=
      if h : S ∈ U₀.powerset then (v ⟨S, h⟩).val else 0
    let realized : Finset ProfType :=
      Finset.univ.filter (fun v =>
        ∃ M₁ : Struct, Models M₁ φ ∧
          ∀ S : {S : Finset ℕ // S ∈ U₀.powerset},
            capCount B₀ {a : M₁.U | colorOf M₁ U₀ a = S.1} = (v S).val)
    let χ : C2Formula :=
      disjList (realized.toList.map (fun v => profileForm uList₀ B₀ (extendProf v)))
    refine ⟨χ, ?_, ?_, ?_, ?_⟩
    · -- `IsSentence χ`
      apply freeVars_disjList
      intro f hf
      rw [List.mem_map] at hf
      obtain ⟨v, _, rfl⟩ := hf
      exact isSentence_profileForm uList₀ B₀ (extendProf v)
    · -- `sig χ ⊆ sig φ ∩ sig ψ`
      apply sig_disjList
      intro f hf
      rw [List.mem_map] at hf
      obtain ⟨v, _, rfl⟩ := hf
      refine subset_trans (sig_profileForm uList₀ B₀ (extendProf v)) ?_
      rw [huList₀_eq]
      intro s hs
      rw [Finset.mem_image] at hs
      obtain ⟨p, hp0, rfl⟩ := hs
      rw [Finset.mem_inter] at hp0 ⊢
      exact ⟨(mem_unarySyms_iff p φ).mp (List.mem_toFinset.mp hp0.1),
             (mem_unarySyms_iff p ψ).mp (List.mem_toFinset.mp hp0.2)⟩
    · -- `Entails φ χ`
      intro M₁ hM1
      obtain ⟨u₁⟩ := M₁.nonempty
      rw [models_sentence_iff M₁ (by
        apply freeVars_disjList
        intro f hf; rw [List.mem_map] at hf; obtain ⟨v, _, rfl⟩ := hf
        exact isSentence_profileForm uList₀ B₀ (extendProf v)) u₁]
      rw [eval_disjList]
      let v : ProfType := fun S =>
        ⟨capCount B₀ {a : M₁.U | colorOf M₁ U₀ a = S.1},
          Nat.lt_succ_of_le (capCount_le B₀ _)⟩
      have hv_real : v ∈ realized := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, M₁, hM1, fun _ => rfl⟩
      refine ⟨profileForm uList₀ B₀ (extendProf v),
        List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv_real, rfl⟩, ?_⟩
      have hmod : Models M₁ (profileForm uList₀ B₀ (extendProf v)) := by
        rw [models_profileForm_iff uList₀ B₀ (extendProf v) (fun S hS => by
          rw [huList₀_eq] at hS
          simp only [extendProf, dif_pos hS]
          exact Nat.lt_succ_iff.mp (v ⟨S, hS⟩).isLt)]
        intro S hS
        rw [huList₀_eq] at hS ⊢
        simp only [extendProf, dif_pos hS, v]
      exact hmod u₁ u₁
    · -- `Entails χ ψ`
      intro M₂ hM2χ
      by_contra hnotψ
      obtain ⟨u₂⟩ := M₂.nonempty
      have hev := hM2χ u₂ u₂
      rw [eval_disjList] at hev
      obtain ⟨f, hfmem, hfev⟩ := hev
      rw [List.mem_map] at hfmem
      obtain ⟨v, hv_list, rfl⟩ := hfmem
      have hv_real : v ∈ realized := Finset.mem_toList.mp hv_list
      obtain ⟨_, M₁, hM1φ, hM1v⟩ := Finset.mem_filter.mp hv_real
      have hmod2 : Models M₂ (profileForm uList₀ B₀ (extendProf v)) :=
        (models_sentence_iff M₂ (isSentence_profileForm uList₀ B₀ (extendProf v)) u₂).mpr hfev
      have hM2v := (models_profileForm_iff uList₀ B₀ (extendProf v) (fun S hS => by
        rw [huList₀_eq] at hS
        simp only [extendProf, dif_pos hS]
        exact Nat.lt_succ_iff.mp (v ⟨S, hS⟩).isLt) M₂).mp hmod2
      have hprof0 : SameProfile (U₁ ∩ U₂) B₀ M₁ M₂ := by
        rw [sameProfile_iff_capCount]
        intro S hS
        have hS0 : S ∈ U₀.powerset := hS
        have h1 := hM1v ⟨S, hS0⟩
        have h2 := hM2v S (by rwa [huList₀_eq])
        rw [huList₀_eq] at h2
        simp only [extendProf, dif_pos hS0] at h2
        exact h1.trans h2.symm
      obtain ⟨M, hprof1, hprof2⟩ := glue_of_same_profile U₁ U₂ B (by omega) M₁ M₂ hprof0
      -- Transfer `Models M₁ φ` to `Models M φ`!
      obtain ⟨uM⟩ := M.nonempty
      have hMφ : Models M φ := by
        have h1 : HasAtLeast 1 {a : M.U | colorOf M U₁ a = colorOf M U₁ uM} :=
          (hasAtLeast_one_iff _).mpr ⟨uM, rfl⟩
        obtain ⟨v₁, hv1⟩ := (hasAtLeast_one_iff _).mp
          ((hprof1 _ (colorOf_mem_powerset M U₁ uM) 1 (by omega)).mpr h1)
        have hev1 : eval M₁ v₁ v₁ φ := (models_sentence_iff M₁ hφs v₁).mp hM1φ
        have hevM : eval M uM uM φ :=
          (eval_of_same_profile U₁ B M₁ M hprof1 φ hφm (fun p hp => List.mem_toFinset.mpr hp)
            (by omega) v₁ v₁ uM uM hv1 hv1 (by simp)).mp hev1
        exact (models_sentence_iff M hφs uM).mpr hevM
      have hMψ : Models M ψ := hent M hMφ
      -- Transfer `Models M ψ` to `Models M₂ ψ`, contradicting `hnotψ`!
      have hM2ψ : Models M₂ ψ := by
        have h1 : HasAtLeast 1 {a : M.U | colorOf M U₂ a = colorOf M U₂ uM} :=
          (hasAtLeast_one_iff _).mpr ⟨uM, rfl⟩
        obtain ⟨v₂, hv2⟩ := (hasAtLeast_one_iff _).mp
          ((hprof2 _ (colorOf_mem_powerset M U₂ uM) 1 (by omega)).mpr h1)
        have hevM : eval M uM uM ψ := (models_sentence_iff M hψs uM).mp hMψ
        have hev2 : eval M₂ v₂ v₂ ψ :=
          (eval_of_same_profile U₂ B M₂ M hprof2 ψ hψm (fun p hp => List.mem_toFinset.mpr hp)
            (by omega) v₂ v₂ uM uM hv2 hv2 (by simp)).mpr hevM
        exact (models_sentence_iff M₂ hψs v₂).mpr hev2
      exact hnotψ hM2ψ

end MonadicC2

/-! ### Main Theorem -/

theorem main_proof :
    (∃ φ ψ : C2Formula,
      IsSentence φ ∧ IsSentence ψ ∧ Entails φ ψ ∧ ¬ HasInterpolant φ ψ) ∧
    (∀ φ ψ : C2Formula,
      IsSentence φ → IsSentence ψ → IsMonadic φ → IsMonadic ψ →
        (HasInterpolant φ ψ ↔ Entails φ ψ) ∧
        (decideMonadicIEP φ ψ = true ↔ HasInterpolant φ ψ)) := by
  refine ⟨cip_fails_C2, fun φ ψ hφs hψs hφm hψm => ?_⟩
  have hcip := monadic_craig_interpolation hφs hψs hφm hψm
  have hdec := decideMonadicIEP_iff_entails hφs hψs hφm hψm
  exact ⟨hcip, hdec.trans hcip.symm⟩

end OMA.S_c2_interpolant_existence_decidable

theorem OMA.solution :
    type_of% @OMA.S_c2_interpolant_existence_decidable.main :=
  OMA.S_c2_interpolant_existence_decidable.main_proof
