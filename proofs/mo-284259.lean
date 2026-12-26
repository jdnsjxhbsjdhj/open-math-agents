import OMAStatements.S_mo_284259
import Mathlib

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_284259
open scoped BigOperators

namespace OMA.P_mo_284259

@[simp] lemma bm_true (a : Bool) : signMul a true = a := by cases a <;> rfl
@[simp] lemma bm_true' (a : Bool) : signMul true a = a := by cases a <;> rfl
lemma bm_comm (a b : Bool) : signMul a b = signMul b a := by cases a <;> cases b <;> rfl
lemma bm_assoc (a b c : Bool) : signMul (signMul a b) c = signMul a (signMul b c) := by
  cases a <;> cases b <;> cases c <;> rfl
@[simp] lemma bm_self (a : Bool) : signMul a a = true := by cases a <;> rfl
@[simp] lemma bm_cancel (a b : Bool) : signMul a (signMul a b) = b := by cases a <;> cases b <;> rfl
@[simp] lemma bm_cancel' (a b : Bool) : signMul (signMul a b) a = b := by cases a <;> cases b <;> rfl
@[simp] lemma bm_false (a : Bool) : signMul a false = !a := by cases a <;> rfl
lemma sv_mul {K : Type*} [CommRing K] (a b : Bool) :
    (signVal (signMul a b) : K) = signVal a * signVal b := by
  cases a <;> cases b <;> simp [signMul, signVal]
@[simp] lemma sv_sq {K : Type*} [CommRing K] (a : Bool) : (signVal a : K) * signVal a = 1 := by
  cases a <;> simp [signVal]
lemma sv_neg {K : Type*} [CommRing K] (a : Bool) :
    (signVal (!a) : K) = -signVal a := by cases a <;> simp [signVal]

variable {n : Nat} (A : FlatAtlas n)

def gauge : Fin n → Bool := fun i => walkHolonomy A.sign (A.connected i)

lemma hol_gauge {s : Fin n → Bool}
    (hs : ∀ i j, A.adj i j = true → A.sign i j = signMul (s i) (s j))
    {i j : Fin n} (w : Walk A.adj i j) : walkHolonomy A.sign w = signMul (s i) (s j) := by
  induction w with
  | nil i => simp [walkHolonomy]
  | @cons i j k h w ih =>
    rw [walkHolonomy, hs i j h, ih]
    cases s i <;> cases s j <;> cases s k <;> rfl

lemma reach_trans {p q r : Fin n × Bool} (h : DoubleReach A p q) (g : DoubleReach A q r) :
    DoubleReach A p r := by
  induction h with
  | refl => exact g
  | step e _ ih => exact .step e (ih g)

lemma adj_rev {p q : Fin n × Bool} (h : doubleCoverAdj A p q) :
    doubleCoverAdj A q p := by
  obtain ⟨ha, hb⟩ := h
  exact ⟨A.adj_symm _ _ ha, by rw [A.sign_symm _ _ ha, hb, bm_cancel]⟩

lemma reach_rev {p q : Fin n × Bool} (h : DoubleReach A p q) : DoubleReach A q p := by
  induction h with
  | refl p => exact .refl p
  | step e _ ih => exact reach_trans A ih (.step (adj_rev A e) (.refl _))

lemma lift_walk {i j : Fin n} (w : Walk A.adj i j) (b : Bool) :
    DoubleReach A (i,b) (j,signMul (walkHolonomy A.sign w) b) := by
  induction w generalizing b with
  | nil i => simpa [walkHolonomy] using DoubleReach.refl (atlas := A) (i,b)
  | @cons i j k h w ih =>
    rw [walkHolonomy, bm_comm (A.sign i j), bm_assoc]
    exact .step (show doubleCoverAdj A (i,b) (j, signMul (A.sign i j) b) from ⟨h,rfl⟩) (ih _)

lemma project_reach {p q : Fin n × Bool} (h : DoubleReach A p q) :
    ∃ w : Walk A.adj p.1 q.1, q.2 = signMul (walkHolonomy A.sign w) p.2 := by
  induction h with
  | refl p => exact ⟨.nil _, by simp [walkHolonomy]⟩
  | step e _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨.cons e.1 w, by rw [walkHolonomy, hw, e.2, ← bm_assoc, bm_comm (walkHolonomy A.sign w)]⟩

lemma connected_of_flip (h : DoubleReach A (A.base,true) (A.base,false)) :
    DoubleCoverConnected A := by
  have all (p : Fin n × Bool) : DoubleReach A (A.base,true) p := by
    obtain ⟨i,b⟩ := p
    have hp := lift_walk A (A.connected i) (signMul (gauge A i) b)
    change DoubleReach A (A.base,signMul (gauge A i) b) (i,signMul (gauge A i) (signMul (gauge A i) b)) at hp
    rw [bm_cancel] at hp
    cases hx : signMul (gauge A i) b
    · exact reach_trans A h (hx ▸ hp)
    · exact hx ▸ hp
  intro p q
  exact reach_trans A (reach_rev A (all p)) (all q)

lemma invariant {s : Fin n → Bool}
    (hs : ∀ i j, A.adj i j = true → A.sign i j = signMul (s i) (s j))
    {p q : Fin n × Bool} (h : DoubleReach A p q) :
    signMul (s p.1) p.2 = signMul (s q.1) q.2 := by
  induction h with
  | refl => rfl
  | @step p q r e _ ih =>
    rw [← ih, e.2, hs _ _ e.1]
    cases s p.1 <;> cases s q.1 <;> cases p.2 <;> rfl

lemma cover_iff : ¬ DoubleCoverConnected A ↔ IsCoboundary A := by
  constructor
  · intro h
    refine ⟨gauge A, ?_⟩
    intro i j e
    by_contra bad
    have hb : signMul (A.sign i j) (gauge A i) = !gauge A j := by
      cases hi : gauge A i <;> cases hj : gauge A j <;> cases hs : A.sign i j <;>
        simp_all [signMul]
    have hi : DoubleReach A (A.base,true) (i,gauge A i) := by
      simpa [gauge] using lift_walk A (A.connected i) true
    have hj : DoubleReach A (A.base,false) (j,!gauge A j) := by
      simpa [gauge] using lift_walk A (A.connected j) false
    have e' : doubleCoverAdj A (i,gauge A i) (j,!gauge A j) := ⟨e,hb.symm⟩
    exact h (connected_of_flip A (reach_trans A hi (.step e' (reach_rev A hj))))
  · rintro ⟨s,hs⟩ h
    have he := invariant A hs (h (A.base,true) (A.base,false))
    cases s A.base <;> simp [signMul] at he

lemma loop_iff : IsCoboundary A ↔ AllLoopsTrivial A := by
  constructor
  · rintro ⟨s,hs⟩ i w
    simpa using hol_gauge A hs w
  · intro h
    apply (cover_iff A).mp
    intro hc
    obtain ⟨w,hw⟩ := project_reach A (hc (A.base,true) (A.base,false))
    simp [h _ w] at hw

variable {K : Type*} [CommRing K] {M : Type*} [AddCommGroup M] [Module K M]

lemma transport (v : Fin n → M)
    (hv : ∀ i j, A.adj i j = true → v j = (signVal (A.sign i j) : K) • v i)
    {i j : Fin n} (w : Walk A.adj i j) :
    v j = (signVal (walkHolonomy A.sign w) : K) • v i := by
  induction w with
  | nil => simp [walkHolonomy, signVal]
  | @cons i j k h w ih =>
    rw [ih, hv i j h, walkHolonomy, sv_mul, mul_comm (signVal (A.sign i j)), mul_smul]

lemma sign_inj (t : K) (ht : 2 * t = 1) {m : M} (hm : m ≠ 0) {a b : Bool}
    (h : (signVal a : K) • m = (signVal b : K) • m) : a = b := by
  have nz : m ≠ -m := by
    intro e
    have h2 : (2 : K) • m = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact e.symm
    apply hm
    have ht' : t * 2 = 1 := by rw [mul_comm]; exact ht
    simpa [← mul_smul, ht'] using congrArg (fun x : M => t • x) h2
  cases a <;> cases b
  · rfl
  · exact False.elim (nz (by simpa [signVal] using h.symm))
  · exact False.elim (nz (by simpa [signVal] using h))
  · rfl

lemma section_zero (t : K) (ht : 2 * t = 1) (hn : ¬ IsCoboundary A) (v : Fin n → M)
    (hv : ∀ i j, A.adj i j = true → v j = (signVal (A.sign i j) : K) • v i) :
    ∀ i, v i = 0 := by
  have tr (i : Fin n) : v i = (signVal (gauge A i) : K) • v A.base := transport A v hv (A.connected i)
  have hb : v A.base = 0 := by
    by_contra h
    apply hn
    refine ⟨gauge A, ?_⟩
    intro i j e
    have he := hv i j e
    rw [tr j, tr i, ← mul_smul, ← sv_mul] at he
    have eq := sign_inj t ht h he
    rw [eq, bm_comm (A.sign i j), bm_cancel] 
  intro i
  simp [tr i, hb]

lemma gaugeSection {s : Fin n → Bool}
    (hs : ∀ i j, A.adj i j = true → A.sign i j = signMul (s i) (s j)) (c : K) :
    IsGlobalSection A (fun i => signVal (s i) * c) := by
  intro i j h
  simp only [hs i j h, sv_mul]
  cases s i <;> cases s j <;> simp [signVal]

lemma sum_eq {N : Type*} [AddCommMonoid N] {m : Nat} (f : Fin m → N) :
    sumFin f = ∑ i, f i := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih => rw [sumFin, ih, Fin.sum_univ_castSucc]

def boundary (K : Type*) [CommRing K] : Submodule K (Fin n → K) where
  carrier := {f | InTwistedB0 A K f}
  zero_mem' := InTwistedB0.zero
  add_mem' := InTwistedB0.add
  smul_mem' := InTwistedB0.smul

def aug (s : Fin n → Bool) : (Fin n → K) →ₗ[K] K where
  toFun := twistedAug s
  map_add' f g := by simp [twistedAug, sum_eq, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [twistedAug, sum_eq, Finset.mul_sum, mul_left_comm]

lemma aug_basis (s : Fin n → Bool) (i : Fin n) :
    aug (K := K) s (basisVec i) = signVal (s i) := by
  change twistedAug s (basisVec i) = _
  simp [twistedAug, sum_eq, basisVec, mul_ite]

lemma aug_edge {s : Fin n → Bool}
    (hs : ∀ i j, A.adj i j = true → A.sign i j = signMul (s i) (s j))
    {f : Fin n → K} (hf : InTwistedB0 A K f) : aug s f = 0 := by
  induction hf with
  | zero => exact map_zero _
  | edge i j h =>
    change aug (K := K) s (basisVec j - (signVal (A.sign i j) : K) • basisVec i) = 0
    rw [map_sub, map_smul, aug_basis, aug_basis, hs i j h, sv_mul]
    cases s i <;> cases s j <;> simp [signVal]
  | @add f g hf hg ihf ihg =>
    change aug s (f + g) = 0
    simp [ihf, ihg]
  | @smul c f hf ih =>
    change aug s (c • f) = 0
    simp [ih]

lemma basis_expansion (f : Fin n → K) : f = ∑ i, f i • basisVec i := by
  ext j
  simp [Finset.sum_apply, basisVec, mul_ite]

lemma quot_edge (i j : Fin n) (h : A.adj i j = true) :
    (boundary A K).mkQ (basisVec j) = (signVal (A.sign i j) : K) • (boundary A K).mkQ (basisVec i) := by
  have he : (boundary A K).mkQ (basisVec j - (signVal (A.sign i j) : K) • basisVec i) = 0 :=
    (Submodule.Quotient.mk_eq_zero (p := boundary A K)).mpr (InTwistedB0.edge i j h)
  simpa only [map_sub, map_smul, sub_eq_zero] using he

lemma quot_eq {s : Fin n → Bool}
    (hs : ∀ i j, A.adj i j = true → A.sign i j = signMul (s i) (s j))
    (f : Fin n → K) :
    (boundary A K).mkQ f = (aug s f * signVal (s A.base)) • (boundary A K).mkQ (basisVec A.base) := by
  have tr (i : Fin n) := transport A (fun i => (boundary A K).mkQ (basisVec i)) (quot_edge A) (A.connected i)
  simp only [hol_gauge A hs, sv_mul] at tr
  conv_lhs => rw [basis_expansion f]
  simp only [map_sum, map_smul]
  calc
    (∑ i, f i • (boundary A K).mkQ (basisVec i)) =
        ∑ i, (f i * (signVal (s A.base) * signVal (s i))) • (boundary A K).mkQ (basisVec A.base) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [tr i, ← mul_smul]
    _ = _ := ?_
  rw [← Finset.sum_smul]
  congr 1
  change (∑ i, f i * (signVal (s A.base) * signVal (s i))) = twistedAug s f * signVal (s A.base)
  rw [twistedAug, sum_eq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma quot_zero (t : K) (ht : 2 * t = 1) (hn : ¬ IsCoboundary A) (f : Fin n → K) :
    InTwistedB0 A K f := by
  apply (Submodule.Quotient.mk_eq_zero (p := boundary A K)).mp
  change (boundary A K).mkQ f = 0
  have hz := section_zero A t ht hn (fun i => (boundary A K).mkQ (basisVec i)) (quot_edge A)
  conv_lhs => rw [basis_expansion f]
  simp [map_sum, map_smul, hz]

end OMA.P_mo_284259

open OMA.P_mo_284259

theorem OMA.solution : type_of% @OMA.S_mo_284259.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n A K _ t ht hK
    refine ⟨loop_iff A, ?_⟩
    constructor
    · rintro ⟨s,hs⟩
      refine ⟨_, gaugeSection A hs (1 : K), A.base, ?_⟩
      cases s A.base <;> simp_all [signVal]
    · rintro ⟨v,hv,i,hi⟩
      by_contra hn
      exact hi (section_zero A t ht hn v hv i)
  · intro n A K _ t ht
    refine ⟨?_, fun hn v hv => section_zero A t ht hn v hv⟩
    rintro ⟨s,hs⟩
    constructor
    · intro c
      refine ⟨_, gaugeSection A hs (signVal (s A.base) * c), ?_⟩
      rw [← mul_assoc, sv_sq, one_mul]
    · intro v w hv hw he
      funext i
      exact (transport (K := K) A v hv (A.connected i)).trans (he ▸ (transport (K := K) A w hw (A.connected i)).symm)
  · intro n A K _ t ht
    refine ⟨?_, fun hn f => quot_zero A t ht hn f⟩
    intro s hs
    constructor
    · intro f
      change InTwistedB0 A K f ↔ aug s f = 0
      refine ⟨aug_edge A hs, ?_⟩
      intro hf
      apply (Submodule.Quotient.mk_eq_zero (p := boundary A K)).mp
      change (boundary A K).mkQ f = 0
      simp [quot_eq A hs f, hf]
    · intro c
      refine ⟨(signVal (s A.base) * c) • basisVec A.base, ?_⟩
      change aug s _ = c
      rw [map_smul, aug_basis]
      cases s A.base <;> simp [signVal]
  · intro n A K _ t ht
    refine ⟨cover_iff A, ?_, ?_⟩
    · intro F h
      have hv (i : Fin n) (b : Bool) : F (i,b) = (signVal b : K) * F (i,true) := by
        cases b
        · simpa [signVal] using h.2 i true
        · simp [signVal]
      refine ⟨?_, hv⟩
      intro i j e
      have he := h.1 (i,true) (j,A.sign i j) ⟨e, (bm_true _).symm⟩
      rw [hv] at he
      calc
        F (j,true) = (signVal (A.sign i j) : K) * (signVal (A.sign i j) * F (j,true)) := by
          rw [← mul_assoc, sv_sq, one_mul]
        _ = _ := by rw [he]
    · intro v hv
      constructor
      · rintro ⟨i,b⟩ ⟨j,c⟩ ⟨e,he⟩
        change (signVal c : K) * v j = signVal b * v i
        change c = signMul (A.sign i j) b at he
        rw [he, hv i j e, sv_mul]
        cases A.sign i j <;> cases b <;> simp [signVal]
      · intro i b
        change (signVal (!b) : K) * v i = -(signVal b * v i)
        rw [sv_neg, neg_mul]
