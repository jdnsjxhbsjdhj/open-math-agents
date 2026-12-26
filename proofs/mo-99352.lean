import OMAStatements.S_mo_99352
open OMA.S_mo_99352 MvPolynomial
namespace OMA_Helpers
variable {K : Type} [Field K] (v : AdditiveValuation K)

lemma finiteVal {a : K} (ha : a ≠ 0) : ∃ t : ℤ, v.val a = ↑t := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (mt (v.val_eq_top_iff a).mp ha)
  exact ⟨t, ht.symm⟩

lemma oneVal : v.val 1 = 0 := by
  obtain ⟨t, ht⟩ := finiteVal v one_ne_zero
  have h := v.val_mul 1 1
  rw [one_mul, ht, ← WithTop.coe_add, WithTop.coe_eq_coe] at h
  rw [ht, show t = 0 by omega, WithTop.coe_zero]

lemma negVal (a : K) : v.val (-a) = v.val a := by
  obtain ⟨t, ht⟩ := finiteVal v (neg_ne_zero.mpr one_ne_zero)
  have h := v.val_mul (-1) (-1)
  rw [neg_mul_neg, one_mul, oneVal, ht, ← WithTop.coe_add, ← WithTop.coe_zero,
    WithTop.coe_eq_coe] at h
  rw [← neg_one_mul a, v.val_mul, ht, show t = 0 by omega, WithTop.coe_zero, zero_add]

lemma high {ι : Type} (s : Finset ι) (f : ι → K) (z : WithTop ℤ)
    (hz : z < ⊤) (h : ∀ i ∈ s, z < v.val (f i)) : z < v.val (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [v.val_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_lt_of_le (lt_min (h a (by simp)) (ih fun i hi => h i (by simp [hi])))
      (v.val_add _ _)

lemma incl (n : ℕ) (f : MvPolynomial (Fin n) K) :
    tropicalize v (torusZeroSet f) ⊆ tropHyp v f := by
  rintro w ⟨x, ⟨hx, he⟩, hw⟩
  by_cases hf : f = 0
  · exact Or.inl hf
  let F := fun d : Fin n →₀ ℕ => f.coeff d * ∏ i, x i ^ d i
  have hp (i : Fin n) (k : ℕ) : v.val (x i ^ k) = ↑((k : ℤ) * w i) := by
    induction k with
    | zero => simp [oneVal]
    | succ k ih => rw [pow_succ, v.val_mul, ih, hw, ← WithTop.coe_add]; simp [add_mul]
  have hv (d : Fin n →₀ ℕ) : tropTerm v f w d = v.val (F d) := by
    unfold F tropTerm
    rw [v.val_mul]
    congr 1
    generalize (Finset.univ : Finset (Fin n)) = s
    induction s using Finset.induction_on with
    | empty => simp [oneVal]
    | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, v.val_mul,
        hp, WithTop.coe_add, ih]
  obtain ⟨a, ha, hm⟩ := Finset.exists_min_image f.support (tropTerm v f w)
    (support_nonempty.mpr hf)
  refine Or.inr ⟨a, ha, ?_⟩
  by_contra hn
  have htop : v.val (F a) < ⊤ := lt_top_iff_ne_top.mpr (mt (v.val_eq_top_iff _).mp
    (mul_ne_zero (mem_support_iff.mp ha) (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i))))
  have h := high v (f.support.erase a) F _ htop (by
    intro b hb
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
    rw [← hv, ← hv]
    exact lt_of_le_of_ne (hm b hb) fun e => hn ⟨b, hb, hne.symm, e, hm⟩)
  rw [eval_eq'] at he
  change ∑ d ∈ f.support, F d = 0 at he
  rw [← Finset.add_sum_erase _ _ ha] at he
  rw [eq_neg_of_add_eq_zero_right he, negVal] at h
  exact lt_irrefl _ h

def tie (x y z : ℤ) : Prop :=
  (x = y ∧ x ≤ z) ∨ (x = z ∧ x ≤ y) ∨ (y = z ∧ y ≤ x)

lemma unique (a b c d e f x y u t : ℤ)
    (h : a + e ≠ d + b) (i : c + e ≠ f + b) (j : a + f ≠ d + c)
    (p : tie (a+x) (b+y) c) (q : tie (d+x) (e+y) f)
    (r : tie (a+u) (b+t) c) (s : tie (d+u) (e+t) f) : x = u ∧ y = t := by
  unfold tie at *
  omega

lemma line {a b c : K} {A B C' : ℤ} (ha : v.val a = ↑A) (hb : v.val b = ↑B)
    (hc : v.val c = ↑C') (w : Fin 2 → ℤ) (h : w ∈ tropHyp v (linearPoly2 a b c)) :
    tie (A + w 0) (B + w 1) C' := by
  let f := linearPoly2 a b c
  let p : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let q : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have pq : p ≠ q := by
    intro he
    simpa [p,q,Finsupp.single_apply] using DFunLike.congr_fun he 0
  have pn : p ≠ 0 := by simp [p]
  have qn : q ≠ 0 := by simp [q]
  have cf (m) : f.coeff m = (a * (if p = m then 1 else 0) +
      b * (if q = m then 1 else 0)) - (if m = 0 then c else 0) := by
    simp [f, linearPoly2, coeff_C_mul, coeff_X, coeff_C, p, q, eq_comm]
  have cp : f.coeff p = a := by simp [cf,pq.symm,pn]
  have cq : f.coeff q = b := by simp [cf,pq,qn]
  have cz : f.coeff 0 = -c := by simp [cf,pn,qn]
  have mp : p ∈ f.support := mem_support_iff.mpr (by rw [cp, ne_eq, ← v.val_eq_top_iff, ha]; simp)
  have mq : q ∈ f.support := mem_support_iff.mpr (by rw [cq, ne_eq, ← v.val_eq_top_iff, hb]; simp)
  have mz : 0 ∈ f.support := mem_support_iff.mpr (by rw [cz, ne_eq, ← v.val_eq_top_iff, negVal, hc]; simp)
  have cases' (m) (hm : m ∈ f.support) : m = p ∨ m = q ∨ m = 0 := by
    by_contra! hh
    exact mem_support_iff.mp hm (by simp [cf, Ne.symm hh.1, Ne.symm hh.2.1, hh.2.2])
  let T := tropTerm v f w
  have tp : T p = ↑(A + w 0) := by
    unfold T tropTerm
    rw [cp,ha]
    simp [p, Finsupp.single_apply, WithTop.coe_add]
  have tq : T q = ↑(B + w 1) := by
    unfold T tropTerm
    rw [cq,hb]
    simp [q, Finsupp.single_apply, WithTop.coe_add]
  have tz : T 0 = ↑C' := by
    unfold T tropTerm
    rw [cz,negVal,hc]
    simp
  rcases h with hf | ⟨m,hm,n,hn,ne,eq,le⟩
  · exact (support_nonempty.mp ⟨p,mp⟩ hf).elim
  have lp : T m ≤ T p := le p mp
  have lq : T m ≤ T q := le q mq
  have lz : T m ≤ T 0 := le 0 mz
  change T m = T n at eq
  rcases cases' m hm with rfl | rfl | rfl <;> rcases cases' n hn with rfl | rfl | rfl <;>
    simp only [tp,tq,tz,WithTop.coe_eq_coe,WithTop.coe_le_coe] at eq lp lq lz <;>
    unfold tie <;> grind

def trivialV : AdditiveValuation ℚ where
  val x := if x = 0 then ⊤ else 0
  val_zero := by simp
  val_eq_top_iff x := by simp
  val_mul x y := by
    by_cases h : x = 0 <;> by_cases k : y = 0 <;> simp [h,k]
  val_add x y := by
    by_cases h : x = 0
    · simp [h]
    · simp only [if_neg h]
      split_ifs <;> simp

lemma subNZ {x y : K} (h : v.val x ≠ v.val y) : x - y ≠ 0 :=
  sub_ne_zero.mpr (fun e => h (congrArg v.val e))

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_99352.main := by
  have sub (K : Type) [Field K] (v : AdditiveValuation K) (n : ℕ) (V W : Set (Fin n → K)) :
      tropicalize v (V ∩ W) ⊆ tropicalize v V ∩ tropicalize v W :=
    fun _ ⟨x,h,e⟩ => ⟨⟨x,h.1,e⟩,⟨x,h.2,e⟩⟩
  refine ⟨sub, fun _ _ v => incl v, ?_, ?_⟩
  · refine ⟨trivialV, X 0 - 1, X 0 + 1, ?_⟩
    intro he
    have h : (0 : Fin 2 → ℤ) ∈ tropicalize trivialV
        (torusZeroSet (X 0 - 1) ∩ torusZeroSet (X 0 + 1)) := by
      rw [he]
      exact ⟨⟨fun _ => 1, by simp [torusZeroSet], by simp [trivialV]⟩,
        ⟨fun _ => -1, by simp [torusZeroSet], by simp [trivialV]⟩⟩
    obtain ⟨x, ⟨⟨_,p⟩,⟨_,q⟩⟩, _⟩ := h
    simp only [map_sub,map_add,eval_X,map_one] at p q
    linarith
  intro K _ v a b c d e f ha hb hc hd he hf hD hX hY
  let x : Fin 2 → K := ![(c*e-f*b)/(a*e-d*b), (a*f-d*c)/(a*e-d*b)]
  have hn := subNZ v hD
  have hx : ∀ i, x i ≠ 0 := by
    intro i
    fin_cases i
    · exact div_ne_zero (subNZ v hX) hn
    · exact div_ne_zero (subNZ v hY) hn
  obtain ⟨w, hw⟩ := Classical.skolem.mp (fun i => finiteVal v (hx i))
  let P := linearPoly2 a b c
  let Q := linearPoly2 d e f
  have hw' : w ∈ tropicalize v (torusZeroSet P ∩ torusZeroSet Q) := by
    refine ⟨x, ⟨⟨hx, ?_⟩, ⟨hx, ?_⟩⟩, hw⟩ <;>
      simp [P,Q,linearPoly2,x,div_eq_mul_inv]
    · linear_combination c * mul_inv_cancel₀ hn
    · linear_combination f * mul_inv_cancel₀ hn
  have h₁ := sub K v 2 (torusZeroSet P) (torusZeroSet Q)
  have h₂ : tropicalize v (torusZeroSet P) ∩ tropicalize v (torusZeroSet Q) ⊆
      tropHyp v P ∩ tropHyp v Q := Set.inter_subset_inter (incl v 2 P) (incl v 2 Q)
  have hm := h₂ (h₁ hw')
  obtain ⟨A,hA⟩ := finiteVal v ha
  obtain ⟨B,hB⟩ := finiteVal v hb
  obtain ⟨C',hC⟩ := finiteVal v hc
  obtain ⟨D,hD'⟩ := finiteVal v hd
  obtain ⟨E,hE⟩ := finiteVal v he
  obtain ⟨F,hF⟩ := finiteVal v hf
  simp only [v.val_mul,hA,hB,hC,hD',hE,hF,← WithTop.coe_add, ne_eq,
    WithTop.coe_eq_coe] at hD hX hY
  have hu (z) (hz : z ∈ tropHyp v P ∩ tropHyp v Q) : z = w := by
    have h := OMA_Helpers.unique A B C' D E F (z 0) (z 1) (w 0) (w 1) hD hX hY
      (line v hA hB hC z hz.1) (line v hD' hE hF z hz.2)
      (line v hA hB hC w hm.1) (line v hD' hE hF w hm.2)
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  have h₃ : tropHyp v P ∩ tropHyp v Q ⊆ tropicalize v (torusZeroSet P ∩ torusZeroSet Q) :=
    fun z hz => (hu z hz).symm ▸ hw'
  exact ⟨Set.Subset.antisymm h₁ (h₂.trans h₃), Set.Subset.antisymm (h₁.trans h₂) h₃,
    ⟨w,hm,hu⟩⟩
