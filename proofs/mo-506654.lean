import OMAStatements.S_mo_506654

/-!
Source: https://mathoverflow.net/questions/506654
Credit: @Cameron-Lyons (Codex)

The Nullstellensatz detects each type of labeled edge. On a single
prime component, any two nonempty principal opens meeting the free
locus overlap there. Conversely a consistent coloring gives a regular
label by multiplying local equations of all components missing a
point. Constancy along scalar lines follows by polynomial evaluation.
For the final obstruction we prove the sumset assertion by studying
the stabilizer of an irreducible curve.
-/

namespace OMA.S_mo_506654
noncomputable section
open MvPolynomial Set Pointwise
open scoped Classical

variable {k ι : Type} [Field k]
variable {A : Type} [AddCommGroup A] [TopologicalSpace A]

variable {e : ι → Bool} {x y : ι → k} {I P Q : Eqn k ι}
    {f : (ι → k) → Bool}

lemma mixed_inv (hx : mixed e x) : mixed e (invol e x) := by
  obtain ⟨i,j,hij,hi,hj⟩ := hx
  refine ⟨i,j,hij,?_,?_⟩ <;> unfold invol <;> split <;> simp_all

lemma upstairs_inv (h : invariant e I) (hx : x ∈ upstairs e I) :
    invol e x ∈ upstairs e I := ⟨(h x hx.1).1,mixed_inv hx.2⟩

lemma upstairs_scale (h : invariant e I) (hx : x ∈ upstairs e I) {c : k} (hc : c ≠ 0) :
    c • x ∈ upstairs e I :=
  let ⟨i,j,hij,hi,hj⟩ := hx.2
  ⟨(h x hx.1).2 c hc,i,j,hij,mul_ne_zero hc hi,mul_ne_zero hc hj⟩

lemma twist_eval (e : ι → Bool) (x : ι → k) (p : MvPolynomial ι k) :
    aeval x (twist e p) = aeval (invol e x) p := by
  induction p using MvPolynomial.induction_on <;> simp_all [twist,invol] <;> split <;> simp_all

def atPoint (x : ι → k) : Eqn k ι := RingHom.ker (aeval (R:=k) x)

lemma sup_zero : x ∈ zeroLocus k (P ⊔ Q) ↔ x ∈ zeroLocus k P ∧ x ∈ zeroLocus k Q :=
  sup_le_iff (c := atPoint x)

lemma image_zero : x ∈ zeroLocus k (imageIdeal e P) ↔ invol e x ∈ zeroLocus k P := by
  simp [imageIdeal,Ideal.map,zeroLocus_span,twist_eval,-aeval_eq_eval]

lemma component (hx : x ∈ zeroLocus k I) :
    ∃ P : I.minimalPrimes, x ∈ zeroLocus k P.val := by
  have : (atPoint x).IsPrime := RingHom.ker_isPrime _
  obtain ⟨P,hp,hl⟩ := Ideal.exists_minimalPrimes_le (J := atPoint x) hx
  exact ⟨⟨P,hp⟩,hl⟩

variable [IsAlgClosed k] [Finite ι]

lemma hits_iff : hits e (P ⊔ Q) ↔ ∃ x, x ∈ zeroLocus k P ∧ x ∈ zeroLocus k Q ∧ mixed e x := by
  simp only [hits,← vanishingIdeal_zeroLocus_eq_radical (K:=k),mem_vanishingIdeal_iff,
    map_mul,aeval_X,mul_eq_zero,sup_zero]
  exact ⟨fun ⟨i,j,hij,h⟩ => let ⟨x,⟨hP,hQ⟩,h⟩ := not_forall₂.1 h; ⟨x,hP,hQ,i,j,hij,not_or.1 h⟩,
    fun ⟨x,hP,hQ,i,j,hij,hi,hj⟩ => ⟨i,j,hij,fun hh => (hh x ⟨hP,hQ⟩).elim hi hj⟩⟩

/-- A regular two-valued function is constant on the part of
a prime component over the smooth Kummer locus. -/
lemma label_on_prime (h : regular (upstairs e I) f)
    (P : I.minimalPrimes) (hx : x ∈ zeroLocus k P.val) (mx : mixed e x)
    (hy : y ∈ zeroLocus k P.val) (my : mixed e y) : f x = f y := by
  have hs := zeroLocus_anti_mono (K:=k) P.2.1.2
  have hP := P.2.1.1
  obtain ⟨p,hp,hu⟩ := h x ⟨hs hx,mx⟩
  obtain ⟨q,hq,hv⟩ := h y ⟨hs hy,my⟩
  obtain ⟨i,j,hij,hi,hj⟩ := mx
  have : p*q*(X i*X j) ∉ P.val := hP.mul_notMem (hP.mul_notMem (hp <| hx _ ·) (hq <| hy _ ·))
    (hP.mul_notMem (fun hm => hi (by simpa using hx _ hm)) fun hm => hj (by simpa using hx _ hm))
  rw [← IsPrime.vanishingIdeal_zeroLocus (K:=k) P.val,mem_vanishingIdeal_iff] at this
  obtain ⟨z,hz,hn⟩ := not_forall₂.1 this
  simp at hn
  exact (hu z ⟨hs hz,i,j,hij,hn.2⟩ hn.1.1).symm.trans (hv z ⟨hs hz,i,j,hij,hn.2⟩ hn.1.2)

lemma necessity (ht : trivialCover e I) : colors e I := by
  obtain ⟨f,hf,hs⟩ := ht
  have he (P : I.minimalPrimes) : ∃ b, ∀ x ∈ zeroLocus k P.val, mixed e x → f x = b := by
    by_contra! H
    obtain ⟨x,hx,mx,-⟩ := H true
    obtain ⟨y,hy,my,hn⟩ := H (f x)
    exact hn (label_on_prime hf P hy my hx mx)
  choose c hc using he
  refine ⟨c,fun P Q => ⟨fun h => ?_,fun h => ?_⟩⟩ <;> obtain ⟨x,hP,hQ,mx⟩ := hits_iff.1 h
  · exact (hc P x hP mx).symm.trans (hc Q x hQ mx)
  rw [← hc P _ hP mx,← hc Q _ (image_zero.1 hQ) (mixed_inv mx)]
  exact (hs x ⟨zeroLocus_anti_mono P.2.1.2 hP,mx⟩).1.symm

/- Descent from the punctured cone to projective points. -/
def lineEval (x : ι → k) : MvPolynomial ι k →ₐ[k] Polynomial k :=
  aeval (fun i => Polynomial.X * Polynomial.C (x i))

lemma line_eval (x : ι → k) (p : MvPolynomial ι k) (a : k) :
    Polynomial.eval a (lineEval x p) = aeval (a • x) p := by
  induction p using MvPolynomial.induction_on <;> simp_all [lineEval,mul_comm a]

lemma descends (hi : invariant e I) (hf : regular (upstairs e I) f)
    (hx : x ∈ upstairs e I) {c : k} (hc : c ≠ 0) : f (c • x) = f x := by
  obtain ⟨p,hp,hp'⟩ := hf x hx
  obtain ⟨q,hq,hq'⟩ := hf _ (upstairs_scale hi hx hc)
  by_contra hn
  have h₁ : lineEval x p ≠ 0 := ne_of_apply_ne (Polynomial.eval 1) (by simpa [line_eval] using hp)
  have h₂ : lineEval x q ≠ 0 := ne_of_apply_ne (Polynomial.eval c) (by simpa [line_eval] using hq)
  refine mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero h₁) h₂
    (Polynomial.funext fun b => not_not.1 fun hh => ?_)
  simp [line_eval] at hh
  have hb := upstairs_scale hi hx hh.1.1
  exact hn ((hq' _ hb hh.2).symm.trans (hp' _ hb hh.1.2))

lemma sufficiency (hi : invariant e I) (ht : colors e I) : trivialCover e I := by
  obtain ⟨c,hc⟩ := ht
  have he (x : ι → k) : ∃ b, ∀ P : I.minimalPrimes,
      x ∈ zeroLocus k P.val → mixed e x → b = c P := by
    by_contra! H
    obtain ⟨Q,hQ,mx,-⟩ := H true
    obtain ⟨P,hP,-,hn⟩ := H (c Q)
    exact hn ((hc Q P).1 (hits_iff.2 ⟨x,hQ,hP,mx⟩))
  choose f hf using he
  have := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).fintype
  have hr : regular (upstairs e I) f := by
    intro x hx
    have he (P : I.minimalPrimes) : ∃ p, aeval x p ≠ 0 ∧ (x ∉ zeroLocus k P.val → p ∈ P.val) := by
      by_cases h : x ∈ zeroLocus k P.val
      · exact ⟨1,by simp,(absurd h ·)⟩
      obtain ⟨p,hp,hne⟩ := not_forall₂.1 h
      exact ⟨p,hne,fun _ => hp⟩
    choose p hp hP using he
    refine ⟨∏ P, p P,by simpa [Finset.prod_ne_zero_iff] using hp,fun y hy hh => ?_⟩
    obtain ⟨P,hP'⟩ := component hy.1
    refine (hf y P hP' hy.2).trans (hf x P (not_not.1 fun h => hh ?_) hx.2).symm
    simpa using Finset.prod_eq_zero (Finset.mem_univ P) (hP' _ (hP P h))
  refine ⟨f,hr,fun x hx => ⟨?_,fun _ => descends hi hr hx⟩⟩
  have ht := upstairs_inv hi hx
  obtain ⟨P,hP⟩ := component hx.1
  obtain ⟨Q,hQ⟩ := component ht.1
  rw [hf _ _ hQ ht.2,hf _ _ hP hx.2]
  exact ((hc P Q).2 (hits_iff.2 ⟨x,hP,image_zero.2 hQ,hx.2⟩)).symm

lemma dominating (h : integralBase e I) : ∃ P : I.minimalPrimes, coversOrbit e I P.val := by
  have A := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  obtain ⟨P,hp,hc⟩ := h.2 A.toFinset fun x hx =>
    let ⟨Q,hQ⟩ := component hx.1; ⟨Q,A.mem_toFinset.2 Q.2,Or.inl hQ⟩
  exact ⟨⟨P,A.mem_toFinset.1 hp⟩,hc⟩

lemma one_test (hi : invariant e I) (P : I.minimalPrimes) (hc : coversOrbit e I P.val) :
    trivialCover e I ↔ ¬hits e (P.val ⊔ imageIdeal e P.val) := by
  refine ⟨fun ht hh => let ⟨c,hc'⟩ := necessity ht; (hc' P P).2 hh rfl,fun hn => ?_⟩
  have he (x) (hx : x ∈ upstairs e I) : x ∈ zeroLocus k P.val ↔ invol e x ∉ zeroLocus k P.val :=
    ⟨fun h₁ h₂ => hn (hits_iff.2 ⟨x,h₁,image_zero.2 h₂,hx.2⟩),(hc x hx).resolve_right⟩
  let f := fun x : ι → k => decide (x ∈ zeroLocus k P.val)
  have hr : regular (upstairs e I) f := by
    intro x hx
    by_cases hp : x ∈ zeroLocus k P.val
    · obtain ⟨p,hp',hn'⟩ := not_forall₂.1 ((he x hx).1 hp)
      refine ⟨twist e p,by rwa [twist_eval],fun y hy hv => ?_⟩
      rw [twist_eval] at hv
      simp [f,-mem_zeroLocus_iff,hp,(he y hy).2 (hv <| · _ hp')]
    obtain ⟨p,hp',hn'⟩ := not_forall₂.1 hp
    refine ⟨p,hn',fun y _ hv => ?_⟩
    simp [f,-mem_zeroLocus_iff,hp]
    exact (hv <| · _ hp')
  exact ⟨f,hr,fun x hx => ⟨by simp [f,-mem_zeroLocus_iff,he x hx],fun _ => descends hi hr hx⟩⟩

variable {Z : Set A}

lemma SimpleSurface.sum_irred (h : SimpleSurface A) (hz : IsIrreducible Z) :
    IsIrreducible (sumset Z) := by
  obtain ⟨p,hp⟩ := hz.1
  have H := isPreirreducible_iff_isClosed_union_isClosed.1 hz.2
  refine ⟨⟨_,p,hp,p,hp,rfl⟩,isPreirreducible_iff_isClosed_union_isClosed.2 fun U V hu hv hs =>
    or_iff_not_imp_left.2 fun hn => ?_⟩
  obtain ⟨_,⟨x,hx,y,hy,rfl⟩,ho⟩ := Set.not_subset.1 hn
  rintro _ ⟨t,ht,z,hz',rfl⟩
  have sh (u : A) := (h.shift u).congr (add_comm · u)
  exact (H _ _ (hu.preimage (h.shift y)) (hv.preimage (h.shift z)) fun u hU =>
    (H _ _ (hu.preimage (sh u)) (hv.preimage (sh u)) fun w hw => hs ⟨u,hU,w,hw,rfl⟩).imp
      (· hy) (· hz')).resolve_left (fun h₁ => ho (h₁ hx)) ht

lemma SimpleSurface.fills (h : SimpleSurface A) (hz : IsClosed Z)
    (hir : IsIrreducible Z) (hin : Z.Infinite) : sumset Z = Set.univ := by
  by_contra hn
  have he (u) (hu : u ∈ Z) (v : A) : v ∈ Z ↔ v+u ∈ sumset Z := by
    have hs : (·+u) '' Z ⊆ sumset Z := fun _ ⟨x,hx,e⟩ => ⟨x,hx,u,hu,e⟩
    rw [← hs.eq_of_not_ssubset fun hss => hn (h.dimension _ _
      (by rw [image_add_right]; exact hz.preimage (h.shift _))
      (hir.image _ (h.shift u).continuousOn) (hin.image (add_left_injective u).injOn) hss
      (h.proper Z hz) (h.sum_irred hir))]
    exact (add_left_injective u).mem_set_image.symm
  obtain ⟨p,hp⟩ := hir.1
  have hd := h.simple (AddAction.stabilizer A Z) ((hin.image (add_left_injective (-p)).injOn).mono
    (by rintro _ ⟨x,hx,rfl⟩; exact AddAction.mem_stabilizer_set.2 fun a => by
          rw [vadd_eq_add,he p hp,he x hx a,show x + -p + a + p = a + x by abel]))
  have hc : (AddAction.stabilizer A Z : Set A) ⊆ (·+p) ⁻¹' Z :=
    fun x hx => (AddAction.mem_stabilizer_set.1 hx p).2 hp
  exact hn (eq_univ_of_forall fun a => ⟨a-p,
    by simpa using closure_minimal hc (hz.preimage (h.shift p)) (hd (a-p-p)),p,hp,sub_add_cancel _ _⟩)

lemma no_free_curve (hi : invariant e I) (h : SimpleSurface A)
    (hz : IsClosed Z) (hir : IsIrreducible Z) (hin : Z.Infinite)
    (r : A → ι → k) (P : I.minimalPrimes)
    (hz' : ∀ a ∈ Z, r a ∈ zeroLocus k P.val ∧ mixed e (r a))
    (he : ∀ a : A, ∃ c : k, c ≠ 0 ∧ r (-a) = c • invol e (r a)) :
    ¬trivialCover e I := by
  rintro ⟨f,hf,ht⟩
  obtain ⟨a,ha,b,hb,hab⟩ := eq_univ_iff_forall.1 (h.fills hz hir hin) 0
  obtain rfl := eq_neg_of_add_eq_zero_left hab
  obtain ⟨h₁,m₁⟩ := hz' b hb
  obtain ⟨c,hc,hc'⟩ := he b
  have hv : r b ∈ upstairs e I := ⟨zeroLocus_anti_mono P.2.1.2 h₁,m₁⟩
  have hl := label_on_prime hf P h₁ m₁ (hz' _ ha).1 (hz' _ ha).2
  rw [hc',(ht _ (upstairs_inv hi hv)).2 _ hc] at hl
  exact (ht _ hv).1 hl.symm

open CharZero in
lemma mixed_free [CharZero k] (e : ι → Bool) (x : ι → k) :
    mixed e x ↔ ∀ c : k, c ≠ 0 → invol e x ≠ c • x := by
  refine ⟨fun ⟨i,j,hij,hi,hj⟩ c _ hc => ?_,fun h => ?_⟩
  · have := congrFun hc i
    have := congrFun hc j
    clear hc
    cases a : e i <;> cases b : e j <;> simp_all [invol]
  obtain ⟨j,hj⟩ := Function.ne_iff.1 (h 1 one_ne_zero)
  obtain ⟨i,hi⟩ := Function.ne_iff.1 (h (-1) (by simp))
  refine ⟨i,j,?_,?_,?_⟩ <;> cases a : e i <;> cases b : e j <;> simp_all [invol]

end
end OMA.S_mo_506654

theorem OMA.solution : type_of% @OMA.S_mo_506654.main := by
  intro k ι _ _ _ _ e I h
  exact ⟨OMA.S_mo_506654.mixed_free e,Ideal.finite_minimalPrimes_of_isNoetherianRing _ I,
    ⟨OMA.S_mo_506654.necessity,OMA.S_mo_506654.sufficiency h⟩,
    fun hi => ⟨OMA.S_mo_506654.dominating hi,OMA.S_mo_506654.one_test h⟩,
    fun _ _ _ ha => ⟨fun _ => ha.fills,fun _ => OMA.S_mo_506654.no_free_curve h ha⟩⟩
