import OMAStatements.S_mo_321179
import Mathlib

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_321179
open scoped BigOperators

namespace OMA.P_mo_321179

instance (K : BaseField) : Field K.Carrier := by
  letI : Add K.Carrier := ⟨K.add⟩
  letI : Mul K.Carrier := ⟨K.mul⟩
  letI : Neg K.Carrier := ⟨K.neg⟩
  letI : Zero K.Carrier := ⟨K.zero⟩
  letI : One K.Carrier := ⟨K.one⟩
  letI : DecidableEq K.Carrier := K.decEq
  letI : Inv K.Carrier := ⟨fun a => if a = K.zero then K.zero else K.inv a⟩
  apply Field.ofMinimalAxioms K.Carrier K.add_assoc K.zero_add
    (fun a => (K.add_comm _ _).trans (K.add_neg a)) K.mul_assoc K.mul_comm K.one_mul
  · intro a ha
    change a ≠ K.zero at ha
    change K.mul a (if a = K.zero then K.zero else K.inv a) = K.one
    rw [if_neg ha, K.mul_comm]
    exact K.mul_inv_cancel a ha
  · change (if K.zero = K.zero then K.zero else K.inv K.zero) = K.zero
    simp
  · exact K.left_distrib
  · exact ⟨K.one, K.zero, K.one_ne_zero⟩

instance {K : BaseField} (A : GradedAlg K) : AddCommGroup A.Carrier := by
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  exact { AddGroup.ofLeftAxioms A.add_assoc A.zero_add (fun a => (A.add_comm _ _).trans (A.add_neg a)) with
          add_comm := A.add_comm }

instance {K : BaseField} (A : GradedAlg K) : Module K.Carrier A.Carrier where
  smul := A.smul
  one_smul := A.one_smul
  mul_smul := A.mul_smul
  smul_zero := A.smul_zero
  smul_add := A.smul_add
  zero_smul := A.zero_smul
  add_smul := A.add_smul

variable {K : BaseField} {A B C : GradedAlg K}

lemma lc {n : Nat} (f : Fin n → K.Carrier) (v : Fin n → A.Carrier) :
    linComb A ((List.ofFn f).zip (List.ofFn v)) = ∑ i, f i • v i := by
  induction n with
  | zero => simp [linComb]; rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.zip_cons_cons, linComb, Fin.sum_univ_succ, ih]
    rfl

lemma li {n : Nat} (v : Fin n → A.Carrier) :
    LinIndep A (List.ofFn v) ↔ LinearIndependent K.Carrier v := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h f hf i
    exact h (List.ofFn f) (by simp) (by rw [lc]; exact hf) _ (by simp)
  · intro h cs hlen hc c hm
    rw [List.length_ofFn] at hlen
    let f : Fin n → K.Carrier := fun i => cs[i.val]'(by omega)
    have he : List.ofFn f = cs := by
      apply List.ext_getElem
      · simp [hlen]
      · simp [f]
    rw [← he, lc] at hc
    rw [← he, List.mem_ofFn] at hm
    obtain ⟨i, rfl⟩ := hm
    exact h f hc i

lemma span_iff {n : Nat} (v : Fin n → A.Carrier) (x : A.Carrier) :
    InSpan A (List.ofFn v) x ↔ x ∈ Submodule.span K.Carrier (Set.range v) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨cs, hlen, hc⟩
    rw [List.length_ofFn] at hlen
    let f : Fin n → K.Carrier := fun i => cs[i.val]'(by omega)
    have he : List.ofFn f = cs := by
      apply List.ext_getElem
      · simp [hlen]
      · simp [f]
    exact ⟨f, by rw [← lc, he]; exact hc⟩
  · rintro ⟨f, hf⟩
    exact ⟨List.ofFn f, by simp, by rw [lc]; exact hf⟩

lemma dimle {P Q : A.Carrier → Prop} {n m : Nat}
    (h : HasDimAtLeast A P n) (h' : HasDimAtMost A Q m) (hp : ∀ x, P x → Q x) : n ≤ m := by
  classical
  obtain ⟨vs, rfl, hv, hi⟩ := h
  obtain ⟨ws, hw, hs⟩ := h'
  let v : Fin vs.length → A.Carrier := fun i => vs[i]
  let w : Fin ws.length → A.Carrier := fun i => ws[i]
  have hv' : List.ofFn v = vs := List.ofFn_getElem
  have hw' : List.ofFn w = ws := List.ofFn_getElem
  have hli := (li v).mp (hv'.symm ▸ hi)
  have hspan : Set.range v ≤ Submodule.span K.Carrier (Set.range w) := by
    rintro x ⟨i, rfl⟩
    apply (span_iff w _).mp
    rw [hw']
    exact hs _ (hp _ (hv _ (List.getElem_mem _)))
  have hcard := linearIndependent_le_span' v hli (Set.range w) hspan
  have hc := Fintype.card_range_le w
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_le] at hcard
  rw [Fintype.card_fin] at hc
  exact hcard.trans (hc.trans hw)

def linear (φ : GradedAlgHom A B) : A.Carrier →ₗ[K.Carrier] B.Carrier where
  toFun := φ.toFun
  map_add' := φ.map_add
  map_smul' := φ.map_smul

lemma comp_span (φ : GradedAlgHom A B) (vs : List A.Carrier) (x : A.Carrier)
    (h : InSpan A vs x) : InSpan B (vs.map φ.toFun) (φ.toFun x) := by
  obtain ⟨cs, hl, hc⟩ := h
  refine ⟨cs, by simpa, ?_⟩
  rw [← hc]
  clear hc hl
  induction vs generalizing cs with
  | nil => simp [linComb, φ.map_zero]
  | cons v vs ih =>
    cases cs with
    | nil => simp [linComb, φ.map_zero]
    | cons c cs => simp [linComb, φ.map_add, φ.map_smul, ih]

lemma pow_homog (α : A.Carrier) {d : Nat} (ha : A.Homog d α) (n : Nat) :
    A.Homog (n*d) (algPow A α n) := by
  induction n with
  | zero => simpa [algPow] using A.homog_one
  | succ n ih => simpa [algPow, Nat.succ_mul] using A.homog_mul _ _ _ _ ih ha

lemma pow_add (x : A.Carrier) (n m : Nat) :
    algPow A x (n+m) = A.mul (algPow A x n) (algPow A x m) := by
  induction m with
  | zero => simp [algPow, A.mul_one]
  | succ m ih => simpa [algPow, Nat.add_succ, A.mul_assoc] using congrArg (fun y => A.mul y x) ih

lemma pow_vanish (φ : GradedAlgHom A B) (α : A.Carrier) {n m : Nat}
    (h : φ.toFun (algPow A α n) = B.zero) (hm : n ≤ m) :
    φ.toFun (algPow A α m) = B.zero := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, φ.map_mul, h, B.zero_mul]

lemma pow_li (φ : GradedAlgHom A B) (α : A.Carrier) {d n : Nat}
    (hd : d > 0) (ha : A.Homog d α) (hn : HasFRIndex φ α n) :
    LinearIndependent K.Carrier (fun i : Fin n => φ.toFun (algPow A α i.val)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  let p : B.Carrier →ₗ[K.Carrier] B.Carrier :=
    { toFun := B.proj (i.val*d), map_add' := B.proj_add _, map_smul' := B.proj_smul _ }
  have hp : ∀ j : Fin n, p (φ.toFun (algPow A α j.val)) =
      if j = i then φ.toFun (algPow A α i.val) else 0 := by
    intro j
    have hh := φ.map_homog _ _ (pow_homog α ha j.val)
    by_cases h : j = i
    · subst j; simpa [p] using B.proj_homog_eq _ _ hh
    · have hne : j.val*d ≠ i.val*d := by
        intro he
        apply h
        apply Fin.ext
        exact (Nat.mul_right_cancel hd he)
      rw [if_neg h]
      change B.proj (i.val*d) (φ.toFun (algPow A α j.val)) = B.zero
      exact B.proj_homog_ne _ _ _ hh hne
  have hsum := congrArg p hf
  rw [map_sum, map_zero] at hsum
  simp_rw [map_smul, hp, smul_ite, smul_zero] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  exact (smul_eq_zero.mp hsum).resolve_right (hn.1 _ i.isLt)

lemma pow_lower (φ : GradedAlgHom A B) (α : A.Carrier) {d n : Nat}
    (hd : d > 0) (ha : A.Homog d α) (hn : HasFRIndex φ α n) :
    HasDimAtLeast B (InImg φ) n := by
  refine ⟨List.ofFn (fun i : Fin n => φ.toFun (algPow A α i.val)), by simp, ?_, ?_⟩
  · simp only [List.mem_ofFn, forall_exists_index]
    rintro v i rfl
    exact ⟨_, rfl⟩
  · exact (li _).mpr (pow_li φ α hd ha hn)

lemma pow_upper (φ : GradedAlgHom A B) (α : A.Carrier) {n : Nat}
    (hn : HasFRIndex φ α n) (hs : IsSinglyGenerated A α) :
    HasDimAtMost B (InImg φ) n := by
  let v := fun i : Fin n => φ.toFun (algPow A α i.val)
  refine ⟨List.ofFn v, by simp, ?_⟩
  rintro x ⟨y, rfl⟩
  obtain ⟨m, hm⟩ := hs y
  have hh := comp_span φ _ y hm
  apply (span_iff v _).mpr
  have he : (powerList A α m).map φ.toFun = List.ofFn (fun i : Fin m => φ.toFun (algPow A α i.val)) := by
    apply List.ext_getElem <;> simp [powerList]
  rw [he] at hh
  have hh' := (span_iff _ _).mp hh
  apply Submodule.span_le.mpr _ hh'
  rintro z ⟨i, rfl⟩
  by_cases hi : i.val < n
  · exact Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩
  · change φ.toFun (algPow A α i.val) ∈ Submodule.span K.Carrier (Set.range v)
    rw [pow_vanish φ α hn.2 (m := i.val) (by omega)]
    exact Submodule.zero_mem _

lemma cup_bound (φ : GradedAlgHom A B) (α : A.Carrier) {d n c : Nat}
    (hd : d > 0) (ha : A.Homog d α) (hn : HasFRIndex φ α n)
    (hc : HasCupLength B c) : n ≤ c+1 := by
  by_contra h
  apply hc.2
  refine ⟨List.replicate (c+1) (d, φ.toFun α), by simp, ?_, ?_⟩
  · simp +contextual [hd, φ.map_homog _ _ ha]
  · have hl (k : Nat) :
        (List.replicate k (d, φ.toFun α)).foldl (fun acc p => B.mul acc p.2) B.one =
          φ.toFun (algPow A α k) := by
      induction k with
      | zero => exact φ.map_one.symm
      | succ k ih => rw [List.replicate_succ', List.foldl_append, ih]; simp [algPow, φ.map_mul]
    rw [hl]
    exact hn.1 _ (by omega)

lemma mono_dim (φ : GradedAlgHom A B) (ψ : GradedAlgHom B C) {n m : Nat}
    (hn : HasGiventalIndex (ψ.comp φ) n) (hm : HasGiventalIndex φ m) : n ≤ m := by
  obtain ⟨vs, hl, hs⟩ := hm.2
  apply dimle hn.1 (Q := InImg (ψ.comp φ)) _ (fun _ h => h)
  refine ⟨vs.map ψ.toFun, by simpa, ?_⟩
  rintro x ⟨y, rfl⟩
  exact comp_span ψ vs _ (hs _ ⟨y, rfl⟩)

end OMA.P_mo_321179

open OMA.P_mo_321179

theorem OMA.solution : type_of% @OMA.S_mo_321179.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K A B φ α d n m c b hd ha hn
    refine ⟨fun hm => dimle (pow_lower φ α hd ha hn) hm.2 (fun _ h => h),
      fun hm hb => dimle hm.1 hb.2 (fun _ _ => trivial),
      cup_bound φ α hd ha hn,
      fun hs => ⟨pow_lower φ α hd ha hn, pow_upper φ α hn hs⟩⟩
  · intro K A X Y φ ψ α nx ny gx gy
    refine ⟨?_, mono_dim φ ψ⟩
    intro hx hy
    by_contra h
    apply hx.1 ny (by omega)
    change ψ.toFun (φ.toFun _) = _
    rw [hy.2, ψ.map_zero]
  · intro K A B U V φ rU rV α nx nu nv hr hx hu hv
    have h : nx ≤ nu+nv := by
      by_contra hh
      apply hx.1 (nu+nv) (by omega)
      rw [pow_add, φ.map_mul]
      exact hr _ _ hu.2 hv.2
    exact ⟨h, by omega⟩
  · refine ⟨⟨?_, rfl⟩, ?_⟩
    · intro k hk
      have : k = 0 := by omega
      subst k
      change (true,false) ≠ (false,false)
      decide
    · refine ⟨⟨[(true,false),(false,true)], rfl, ?_, ?_⟩,
        ⟨[(true,false),(false,true)], by decide, ?_⟩⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨(true,false,false), rfl⟩
        · have he := List.mem_singleton.mp hv
          subst v
          exact ⟨(false,false,true), rfl⟩
      · intro cs hl hc
        change cs.length = 2 at hl
        rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> simp at hl
        change ∀ c : Bool, c ∈ [a,b] → c = false
        cases a <;> cases b
        · intro c hc'
          rcases List.mem_cons.mp hc' with h | h
          · exact h
          · exact List.mem_singleton.mp h
        all_goals cases hc
      · rintro ⟨a,b⟩ _
        exact ⟨[a,b], rfl, by cases a <;> cases b <;> rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨⟨[(true,false)], rfl, ?_, ?_⟩, ⟨[(true,false)], by decide, ?_⟩⟩
      · intro v hv
        have he := List.mem_singleton.mp hv
        subst v
        exact ⟨true,rfl⟩
      · intro cs hl hc
        change cs.length = 1 at hl
        rcases cs with _ | ⟨a, _ | ⟨b,cs⟩⟩ <;> simp at hl
        change ∀ c : Bool, c ∈ [a] → c = false
        cases a
        · intro c hc'
          exact List.mem_singleton.mp hc'
        · cases hc
      · rintro x ⟨a,rfl⟩
        exact ⟨[a], rfl, by cases a <;> rfl⟩
    · refine ⟨⟨[(1,(false,true))], rfl, ?_, ?_⟩, ?_⟩
      · intro p hp
        have he := List.mem_singleton.mp hp
        subst p
        exact ⟨by decide, Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
      · change (false,true) ≠ (false,false)
        decide
      · rintro ⟨xs, hl, hp, hz⟩
        rcases xs with _ | ⟨⟨n,a,b⟩, _ | ⟨⟨m,c,d⟩, _ | ⟨p,xs⟩⟩⟩ <;> simp at hl
        have ha := hp (n,a,b) (by simp)
        have hc := hp (m,c,d) (by simp)
        have ha' : a = false := by simp [gf2DualAlg] at ha; aesop
        have hc' : c = false := by simp [gf2DualAlg] at hc; aesop
        subst a; subst c
        cases b <;> cases d <;> exact hz rfl
    · refine ⟨⟨[], rfl, by simp, by change true ≠ false; decide⟩, ?_⟩
      rintro ⟨xs, hl, hp, hz⟩
      rcases xs with _ | ⟨⟨n,a⟩, _ | ⟨p,xs⟩⟩ <;> simp at hl
      have ha := hp (n,a) (by simp)
      have ha' : a = false := by simp [gf2Deg0Alg] at ha; aesop
      subst a
      exact hz rfl
    · refine ⟨⟨[(true,false),(false,true)], rfl, by simp, ?_⟩,
        ⟨[(true,false),(false,true)], by decide, ?_⟩⟩
      · intro cs hl hc
        change cs.length = 2 at hl
        rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> simp at hl
        change ∀ c : Bool, c ∈ [a,b] → c = false
        cases a <;> cases b
        · intro c hc'
          rcases List.mem_cons.mp hc' with h | h
          · exact h
          · exact List.mem_singleton.mp h
        all_goals cases hc
      · rintro ⟨a,b⟩ _
        exact ⟨[a,b], rfl, by cases a <;> cases b <;> rfl⟩
    · refine ⟨⟨[true], rfl, by simp, ?_⟩, ⟨[true], by decide, ?_⟩⟩
      · intro cs hl hc
        change cs.length = 1 at hl
        rcases cs with _ | ⟨a, _ | ⟨b,cs⟩⟩ <;> simp at hl
        change ∀ c : Bool, c ∈ [a] → c = false
        cases a
        · intro c hc'
          exact List.mem_singleton.mp hc'
        · cases hc
      · intro a _
        exact ⟨[a], rfl, by cases a <;> rfl⟩
