import OMAStatements.S_mo_67707
open OMA.S_mo_67707 Polynomial IsLocalRing
namespace OMA_Helpers
noncomputable section

variable {D E : Type*} [CommRing D] [CommRing E]

lemma liftIdeal [IsDomain E] (f : D →+* E) (hf : f.IsIntegral)
    (I : Ideal D) [I.IsPrime] (h : RingHom.ker f ≤ I) :
    ∃ Q : Ideal E, Q.IsPrime ∧ Q.comap f = I := by
  let : Algebra D E := f.toAlgebra
  have : Algebra.IsIntegral D E := ⟨hf⟩
  exact Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := E) I h

-- Each root modulo P determines a prime by lying over along polynomial evaluation.
lemma liftRoot [Algebra D E] [Nontrivial D] [IsDomain E] [Algebra.IsIntegral D E] (P : Ideal D) [P.IsPrime]
    (x : E) (d r : D) (hx : x^2 = algebraMap D E d) (hr : r^2 - d ∈ P)
    (rel : ∀ a b : D, algebraMap D E a + algebraMap D E b * x = 0 → a ∈ P ∧ b ∈ P) :
    ∃ Q : Ideal E, Q.IsPrime ∧ Q.comap (algebraMap D E) = P ∧ x - algebraMap D E r ∈ Q := by
  let f := (aeval (R := D) x).toRingHom
  have hf : f.IsIntegral := by
    intro z
    apply RingHom.IsIntegralElem.of_comp (f := C)
    rw [show f.comp C = algebraMap D E by ext; simp [f]]
    exact Algebra.IsIntegral.isIntegral z
  have hk : RingHom.ker f ≤ P.comap (evalRingHom r) := by
    intro p hp
    change aeval (R := D) x p = 0 at hp
    change p.eval r ∈ P
    let g : D[X] := X^2 - C d
    have hg : g.Monic := monic_X_pow_sub_C d (by decide)
    have hdeg : g.natDegree = 2 := by unfold g; compute_degree!
    let u := p %ₘ g
    have hu : u.natDegree < 2 := by
      rw [← hdeg]
      exact natDegree_modByMonic_lt p hg (by intro h; simp [h] at hdeg)
    have he : p = C (u.coeff 0) + C (u.coeff 1) * X + g * (p /ₘ g) := by
      conv_lhs => rw [← modByMonic_add_div p g, eq_X_add_C_of_degree_le_one
        (show (p %ₘ g).degree ≤ 1 from degree_le_of_natDegree_le (Nat.lt_succ_iff.mp hu))]
      ring
    rw [he] at hp ⊢
    simp [g, hx] at hp
    obtain ⟨ha,hb⟩ := rel _ _ hp
    simp only [eval_add, eval_mul, eval_C, eval_X]
    exact P.add_mem (P.add_mem ha (P.mul_mem_right _ hb))
      (P.mul_mem_right _ (by simpa [g] using hr))
  obtain ⟨Q,hQ,e⟩ := liftIdeal f hf (P.comap (evalRingHom r)) hk
  change Q.comap f = _ at e
  have em (p : D[X]) : aeval (R := D) x p ∈ Q ↔ p.eval r ∈ P :=
    show p ∈ Q.comap f ↔ p ∈ P.comap (evalRingHom r) by rw [e]
  refine ⟨Q,hQ,?_,?_⟩
  · ext a
    simpa using em (C a)
  · have h := (em (X - C r)).mpr (by simp)
    rw [map_sub, aeval_X, aeval_C] at h
    exact h

-- The element b / c is integral. Two distinct roots give different primes above P.
lemma conflict [IsDomain D] (P : Ideal D) [P.IsPrime]
    (c b d r : D) (hc : c ≠ 0) (e : b^2 = c^2*d)
    (hr : r^2 - d ∈ P) (hn : 2*r ∉ P)
    (rel : ∀ a z : D, c*a + b*z = 0 → a ∈ P ∧ z ∈ P)
    (h : IsUnibranch D) : False := by
  let F := FractionRing D
  let f := algebraMap D F
  have inj : Function.Injective f := IsFractionRing.injective D F
  have hc' : f c ≠ 0 := (map_ne_zero_iff f inj).mpr hc
  have ex : (f b / f c)^2 = f d := by
    rw [div_pow, ← map_pow, e, map_mul, map_pow]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hc')
  let B := integralClosure D F
  let x : B := ⟨f b / f c, (show IsIntegral D (f b / f c) from
    ⟨X^2 - C d, monic_X_pow_sub_C _ (by decide), by rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,ex]; exact sub_self _⟩)⟩
  have hx : x^2 = algebraMap D B d := Subtype.ext ex
  have hrel (a z : D) (ha : algebraMap D B a + algebraMap D B z * x = 0) : a ∈ P ∧ z ∈ P := by
    apply rel
    apply inj
    have H : f a + f z * (f b / f c) = 0 := congrArg Subtype.val ha
    replace H := congrArg (fun y => y * f c) H
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ hc',zero_mul] at H
    rw [map_add,map_mul,map_mul,map_zero]
    rw [mul_comm (f c), mul_comm (f b)]; exact H
  obtain ⟨Q,hQ,hq,eq⟩ := liftRoot P x d r hx hr hrel
  obtain ⟨U,hU,hu,eu⟩ := liftRoot P x d (-r) hx (by rwa [neg_sq]) hrel
  have he : Q = U := congrArg PrimeSpectrum.asIdeal
    (h.2.2.1 (a₁ := ⟨Q,hQ⟩) (a₂ := ⟨U,hU⟩) (PrimeSpectrum.ext (hq.trans hu.symm)))
  subst U
  apply hn
  rw [← hq, Ideal.mem_comap]
  convert Q.sub_mem eu eq using 1
  rw [map_mul,map_ofNat,map_neg]
  ring

lemma liftRel {R : Type*} [CommRing R] [Algebra R D] [Module.Flat R D]
    (P : Ideal D) (c b : R)
    (rel : ∀ a z : R, c*a + b*z = 0 → algebraMap R D a ∈ P ∧ algebraMap R D z ∈ P)
    (a z : D) (h : algebraMap R D c * a + algebraMap R D b * z = 0) : a ∈ P ∧ z ∈ P := by
  obtain ⟨k,u,y,hu,he⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := ![c,b]) (x := ![a,z]) (by simpa [Fin.sum_univ_two, Algebra.smul_def] using h)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at he
  constructor
  · rw [show a = _ from hu 0]
    exact P.sum_mem fun j _ => by rw [Algebra.smul_def]; exact P.mul_mem_right _ (rel _ _ (he j)).1
  · rw [show z = _ from hu 1]
    exact P.sum_mem fun j _ => by rw [Algebra.smul_def]; exact P.mul_mem_right _ (rel _ _ (he j)).2

-- In the completion, Hensel lifts the square root of 1 + t.
lemma bad {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (M P : Ideal R) [M.IsPrime] [P.IsPrime] (hle : P ≤ M)
    (c b t : R) (hc : c ≠ 0) (hp : c ∈ P) (ht : t ∈ M) (ht' : t ∉ P)
    (hu : IsUnit (2 : R)) (e : b^2 = c^2*(c+t^2*(1+t)))
    (rel : ∀ a z : R, c*a+b*z = 0 → a ∈ P ∧ z ∈ P) :
    ¬ IsUnibranch (AdicCompletion (maximalIdeal (Localization.AtPrime M)) (Localization.AtPrime M)) := by
  let A := Localization.AtPrime M
  let D := AdicCompletion (maximalIdeal A) A
  intro h
  have hd : IsDomain D := h.1
  have hff : Module.FaithfullyFlat A D := .of_flat_of_isLocalHom
  have hfl : Module.Flat R D := .trans R A D
  let f := algebraMap R D
  have inj : Function.Injective f := by
    rw [show f = (algebraMap A D).comp (algebraMap R A) from IsScalarTower.algebraMap_eq R A D]
    exact (FaithfulSMul.algebraMap_injective A D).comp
      (IsLocalization.injective A M.primeCompl_le_nonZeroDivisors)
  have dis : Disjoint (M.primeCompl : Set R) (P : Set R) :=
    Set.disjoint_left.mpr fun _ h1 h2 => h1 (hle h2)
  have hpa := IsLocalization.isPrime_of_isPrime_disjoint M.primeCompl A P inferInstance dis
  obtain ⟨q,hq⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := D)
    (⟨_,hpa⟩ : PrimeSpectrum A)
  let Q := q.asIdeal
  have mem (x : R) : f x ∈ Q ↔ x ∈ P := by
    have H : Q.comap f = P := by
      unfold f
      rw [IsScalarTower.algebraMap_eq R A D, ← Ideal.comap_comap]
      change (PrimeSpectrum.comap (algebraMap A D) q).asIdeal.comap _ = _
      rw [hq]
      exact IsLocalization.under_map_of_isPrime_disjoint M.primeCompl A inferInstance dis
    change x ∈ Q.comap f ↔ _
    rw [H]
  have tm : f t ∈ maximalIdeal D := by
    rw [show f t = algebraMap A D (algebraMap R A t) from IsScalarTower.algebraMap_apply R A D t]
    exact (show ¬ IsUnit (algebraMap R A t) from (IsLocalization.AtPrime.to_map_mem_maximal_iff A M t).mpr ht) ∘ IsLocalHom.map_nonunit _
  have unit : IsUnit (2 : D) := by simpa only [map_ofNat] using hu.map f
  obtain ⟨u,eu,_⟩ := HenselianRing.is_henselian (I := maximalIdeal D)
    (X^2 - C (1+f t)) (monic_X_pow_sub_C _ (by decide)) 1
    (by rw [eval_sub,eval_pow,eval_X,eval_C,one_pow, sub_add_eq_sub_sub, sub_self, zero_sub]; exact (maximalIdeal D).neg_mem tm)
    (by simp only [derivative_sub,derivative_X_pow,derivative_C,sub_zero,eval_mul,eval_pow,eval_X,one_pow,mul_one]; norm_num; exact unit.map _)
  have eu' : u^2 = 1+f t := by simpa [IsRoot, sub_eq_zero] using eu
  have uu : IsUnit u := by
    apply (isUnit_pow_iff (n := 2) (by decide)).mp
    rw [eu']
    apply notMem_maximalIdeal.mp
    intro hy
    exact (maximalIdeal D).ne_top_iff_one.mp (Ideal.IsMaximal.ne_top inferInstance)
      (by simpa only [add_sub_cancel_right] using (maximalIdeal D).sub_mem hy tm)
  apply conflict Q (f c) (f b) (f (c+t^2*(1+t))) (f t*u) ((map_ne_zero_iff _ inj).mpr hc)
    (by rw [← map_pow,e,map_mul,map_pow]) _ _ (liftRel Q c b fun a z he =>
      ⟨(mem _).mpr (rel a z he).1,(mem _).mpr (rel a z he).2⟩) h
  · rw [mul_pow, eu', map_add, map_mul, map_pow, map_add, map_one, add_comm (f c), sub_add_eq_sub_sub, sub_self, zero_sub]
    exact Q.neg_mem ((mem _).mpr hp)
  · rw [mul_left_comm]
    intro he
    rcases q.isPrime.mem_or_mem he with h1|h1
    · exact ht' ((mem _).mp h1)
    · exact q.isPrime.ne_top (Q.eq_top_of_isUnit_mem h1 (unit.mul uu))

-- Identify a finite normal extension with the normalization using the conductor.
lemma good {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra A B] [Module.Finite A B] [IsIntegrallyClosed B]
    (inj : Function.Injective (algebraMap A B))
    (c : B) (hc : c ≠ 0) (cond : ∀ b : B, ∃ a : A, algebraMap A B a = c*b)
    (spec : Function.Injective (PrimeSpectrum.comap (algebraMap A B))) : IsUnibranch A := by
  let F := FractionRing B
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).mpr
    (by rw [IsScalarTower.algebraMap_eq A B F]; exact (IsFractionRing.injective B F).comp inj)
  have : IsFractionRing A F := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨x,y,h⟩ := IsFractionRing.div_surjective B z
    obtain ⟨a,ha⟩ := cond x
    obtain ⟨b,hb⟩ := cond y
    refine ⟨a,b,?_⟩
    rw [IsScalarTower.algebraMap_apply A B F, IsScalarTower.algebraMap_apply A B F b,
      ha, hb, map_mul, map_mul, mul_div_mul_left _ _ ((map_ne_zero_iff _
        (IsFractionRing.injective B F)).mpr hc)]
    exact h.2.symm
  have := IsIntegralClosure.of_isIntegrallyClosed B A F
  let e := (IsIntegralClosure.equiv A B F (integralClosure A F)).trans
    (IsLocalization.algEquiv (nonZeroDivisors A) F (FractionRing A)).mapIntegralClosure
  refine ⟨inferInstance, Module.Finite.of_surjective e.toLinearMap e.surjective, ?_,
    Algebra.IsIntegral.comap_surjective _ _⟩
  intro p q hp
  apply PrimeSpectrum.comap_injective_of_surjective e.toAlgHom.toRingHom e.surjective
  apply spec
  rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply,
    show e.toAlgHom.toRingHom.comp (algebraMap A B) = algebraMap A _ from
      RingHom.ext fun a => e.commutes a]
  exact hp

lemma goodLoc {R B : Type*} [CommRing R] [CommRing B] [IsDomain R] [IsDomain B]
    [Algebra R B] [Module.Finite R B] [IsIntegrallyClosed B]
    (inj : Function.Injective (algebraMap R B))
    (c : B) (hc : c ≠ 0) (cond : ∀ b : B, ∃ a : R, algebraMap R B a = c*b)
    (M : Ideal R) [M.IsPrime]
    (spec : ∀ (I J : Ideal B), I.IsPrime → J.IsPrime →
      I.comap (algebraMap R B) = J.comap (algebraMap R B) →
      I.comap (algebraMap R B) ≤ M → I ≤ J) :
    IsUnibranch (Localization.AtPrime M) := by
  let A := Localization.AtPrime M
  let T := Algebra.algebraMapSubmonoid B M.primeCompl
  let L := Localization T
  have ht : T ≤ nonZeroDivisors B := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr ((map_ne_zero_iff _ inj).mpr
      (fun h => hx (h ▸ M.zero_mem)))
  have := IsLocalization.isDomain_of_le_nonZeroDivisors L ht
  have := isIntegrallyClosed_of_isLocalization L T ht
  have : IsLocalization (M.primeCompl.map (algebraMap R B)) L :=
    inferInstanceAs (IsLocalization T L)
  have hinj : Function.Injective (algebraMap A L) :=
    IsLocalization.map_injective_of_injective M.primeCompl A L inj
  have eq (a : R) : algebraMap A L (algebraMap R A a) =
      algebraMap B L (algebraMap R B a) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  refine good hinj (algebraMap B L c)
    ((map_ne_zero_iff _ (IsLocalization.injective L ht)).mpr hc) ?_ ?_
  · intro l
    obtain ⟨b,⟨_,s,hs,rfl⟩,rfl⟩ := IsLocalization.exists_mk'_eq T l
    obtain ⟨a,ha⟩ := cond b
    refine ⟨IsLocalization.mk' A a (⟨s,hs⟩ : M.primeCompl), ?_⟩
    change IsLocalization.map L (algebraMap R B) M.primeCompl.le_comap_map _ = _
    rw [IsLocalization.map_mk', ha, IsLocalization.mul_mk'_eq_mk'_of_mul]
    rfl
  · intro p q hp
    apply PrimeSpectrum.localization_comap_injective L T
    have H (p : PrimeSpectrum L) :
        (p.asIdeal.comap (algebraMap B L)).comap (algebraMap R B) =
          (PrimeSpectrum.comap (algebraMap A L) p).asIdeal.comap (algebraMap R A) := by
      ext a
      change algebraMap B L (algebraMap R B a) ∈ p.asIdeal ↔
        algebraMap A L (algebraMap R A a) ∈ p.asIdeal
      rw [eq]
    have hle (p : PrimeSpectrum L) :
        (p.asIdeal.comap (algebraMap B L)).comap (algebraMap R B) ≤ M := by
      rw [H]
      intro a ha
      rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff A M]
      exact le_maximalIdeal (PrimeSpectrum.comap (algebraMap A L) p).isPrime.ne_top ha
    apply PrimeSpectrum.ext
    change p.asIdeal.comap (algebraMap B L) = q.asIdeal.comap (algebraMap B L)
    change PrimeSpectrum.comap (algebraMap A L) p = PrimeSpectrum.comap (algebraMap A L) q at hp
    exact le_antisymm (spec _ _ inferInstance inferInstance (by rw [H,H,hp]) (hle p))
      (spec _ _ inferInstance inferInstance (by rw [H,H,hp]) (hle q))

universe v
variable (K : Type v) [Field K]

-- The two variables are t in the coefficient ring and X in the outer ring.
-- Pinch along X^2 = t^2 * (1 + t) by retaining just the coefficients there.
def d : K[X] := X^2*(1+X)
def c : K[X][X] := X^2 - C (d K)
def S : Subalgebra K[X] K[X][X] := Algebra.adjoin K[X] {c K, c K * X}

lemma degc : (c K).natDegree = 2 := by unfold c; compute_degree!
lemma nz : c K ≠ 0 := by intro h; have := degc K; simp [h] at this

lemma rep (p : K[X][X]) :
    ∃ (q : K[X][X]) (a b : K[X]), p = c K * q + C a + C b * X := by
  let u := p %ₘ c K
  have hu : u.natDegree < 2 := by
    rw [← degc K]
    exact natDegree_modByMonic_lt p (monic_X_pow_sub_C _ (by decide)) (by intro he; have := degc K; simp [he] at this)
  refine ⟨p /ₘ c K, u.coeff 0, u.coeff 1, ?_⟩
  conv_lhs => rw [← modByMonic_add_div p (c K), eq_X_add_C_of_degree_le_one
    (show (p %ₘ c K).degree ≤ 1 from degree_le_of_natDegree_le (Nat.lt_succ_iff.mp hu))]
  ring

lemma cm : c K ∈ S K := Algebra.subset_adjoin (by simp)
lemma bm : c K * X ∈ S K := Algebra.subset_adjoin (by simp)
lemma constM (a : K[X]) : C a ∈ S K := (S K).algebraMap_mem a

lemma cond (p : K[X][X]) : c K * p ∈ S K := by
  have hx (n : ℕ) : c K * X^n ∈ S K := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => simpa using cm K
      | 1 => simpa using bm K
      | k+2 =>
        rw [show c K * X^(k+2) = (c K + C (d K)) * (c K * X^k) by unfold c; ring]
        exact (S K).mul_mem ((S K).add_mem (cm K) (constM K _)) (ih k (by omega))
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add]; exact (S K).add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm]
    exact (S K).mul_mem (constM K a) (hx n)

lemma form (s : S K) : ∃ a : K[X], ∃ q, s.val = C a + c K * q := by
  obtain ⟨s, hs⟩ := s
  change ∃ a : K[X], ∃ q, s = C a + c K * q
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨0, 1, by simp⟩
    · exact ⟨0, X, by simp⟩
  | algebraMap a => exact ⟨a, 0, by simp⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨a, q, rfl⟩ := h1
    obtain ⟨b, q', rfl⟩ := h2
    exact ⟨a + b, q + q', by rw [map_add]; ring⟩
  | mul x y _ _ h1 h2 =>
    obtain ⟨a, q, rfl⟩ := h1
    obtain ⟨b, q', rfl⟩ := h2
    exact ⟨a * b, C a * q' + q * C b + c K * q * q', by rw [map_mul]; ring⟩

instance finiteS : Module.Finite (S K) K[X][X] := by
  classical
  refine ⟨⟨{1, X}, ?_⟩⟩
  rw [eq_top_iff]
  intro p _
  obtain ⟨q,a,b,rfl⟩ := rep K p
  have e : c K*q + C a + C b*X =
      (⟨_,(S K).add_mem (cond K q) (constM K a)⟩ : S K) • (1 : K[X][X]) +
      (⟨_, constM K b⟩ : S K) • X := by simp [Subalgebra.smul_def]
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

instance noethS : IsNoetherianRing (S K) := by
  have : Algebra.FiniteType K[X] (S K) := Algebra.FiniteType.adjoin_of_finite (by simp)
  exact Algebra.FiniteType.isNoetherianRing K[X] (S K)

def M : Ideal (S K) :=
  RingHom.ker (((evalRingHom (0:K)).comp (evalRingHom (0:K[X]))).comp (S K).val)

instance mp : (M K).IsPrime := RingHom.ker_isPrime _

lemma memM (s : S K) : s ∈ M K ↔ (s.val.eval 0).eval 0 = 0 := Iff.rfl

def P : Ideal (S K) := (Ideal.span {c K}).comap (S K).val

lemma memP (s : S K) : s ∈ P K ↔ c K ∣ s.val := Ideal.mem_span_singleton

lemma lin (a b : K[X]) (h : c K ∣ C a + C b * X) : a = 0 ∧ b = 0 := by
  have he : C a + C b * X = 0 := by
    by_contra hn
    have := natDegree_le_of_dvd h hn
    rw [degc] at this
    have hdeg : (C a + C b * X).natDegree ≤ 1 := by compute_degree
    omega
  constructor
  · simpa using congrArg (fun p : K[X][X] => p.eval 0) he
  · simpa using congrArg (fun p : K[X][X] => p.coeff 1) he

lemma pm : P K ≤ M K := by
  intro s hs
  obtain ⟨q,hq⟩ := (memP K s).mp hs
  rw [memM,hq]
  simp [c,d]

instance pp : (P K).IsPrime := by
  refine ⟨ne_top_of_le_ne_top (mp K).ne_top (pm K), ?_⟩
  intro s t h
  obtain ⟨a,u,ha⟩ := form K s
  obtain ⟨b,v,hb⟩ := form K t
  have hh : c K ∣ C (a*b) + C 0 * X := by
    rw [map_zero, zero_mul, add_zero, map_mul]
    have H := (memP K _).mp h
    change c K ∣ s.val * t.val at H
    rw [ha,hb] at H
    obtain ⟨w,hw⟩ := H
    exact ⟨w - (C a * v + u * C b + c K*u*v), by rw [mul_sub, ← hw]; ring⟩
  rcases mul_eq_zero.mp (lin K _ _ hh).1 with h1|h1
  · left; rw [memP,ha,h1,map_zero,zero_add]; exact dvd_mul_right _ _
  · right; rw [memP,hb,h1,map_zero,zero_add]; exact dvd_mul_right _ _

lemma relS (s t : S K) (h : c K*s.val + c K*X*t.val = 0) : s ∈ P K ∧ t ∈ P K := by
  obtain ⟨a,u,ha⟩ := form K s
  obtain ⟨b,v,hb⟩ := form K t
  rw [ha,hb,mul_assoc,← mul_add] at h
  have H := (mul_eq_zero.mp h).resolve_left (nz K)
  have hh : c K ∣ C a + C b * X := by
    refine ⟨-(u+X*v), ?_⟩
    linear_combination H
  obtain ⟨h1,h2⟩ := lin K _ _ hh
  rw [memP, memP, ha,hb,h1,h2,map_zero,zero_add,zero_add]
  exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩

-- The norm of a nonzero linear remainder cannot vanish because d has odd degree.
lemma parity (a b : K[X]) (h : a^2 - b^2 * d K = 0) : a = 0 ∧ b = 0 := by
  have hd : (d K).natDegree = 3 := by unfold d; compute_degree!
  have hn : d K ≠ 0 := by intro he; simp [he] at hd
  by_cases hb : b = 0
  · simp [hb] at h; exact ⟨h,hb⟩
  have he := congrArg natDegree (sub_eq_zero.mp h)
  rw [natDegree_mul (pow_ne_zero _ hb) hn, natDegree_pow, natDegree_pow,hd] at he
  omega

lemma specS (I J : Ideal K[X][X]) (hi : I.IsPrime) (hj : J.IsPrime)
    (eq : I.comap (algebraMap (S K) K[X][X]) = J.comap (algebraMap (S K) K[X][X]))
    (le : I.comap (algebraMap (S K) K[X][X]) ≤ M K) : I ≤ J := by
  have iff (s : K[X][X]) (hs : s ∈ S K) : s ∈ I ↔ s ∈ J := by
    change (⟨s,hs⟩ : S K) ∈ I.comap (algebraMap (S K) K[X][X]) ↔
      (⟨s,hs⟩ : S K) ∈ J.comap (algebraMap (S K) K[X][X])
    rw [eq]
  intro p hp
  by_cases hc : c K ∈ I
  · have hc' := (iff _ (cm K)).mp hc
    obtain ⟨q,a,b,rfl⟩ := rep K p
    have H : C a + C b * X ∈ I := by
      rw [add_assoc] at hp
      exact (I.add_mem_iff_right (I.mul_mem_right q hc)).mp hp
    have hnorm : C (a^2 - b^2 * d K) ∈ I := by
      convert I.add_mem (I.mul_mem_right (C a - C b*X) H)
        (I.mul_mem_left (C b ^ 2) hc) using 1
      rw [map_sub,map_pow,map_mul,map_pow]
      unfold c
      ring
    by_cases hz : a^2 - b^2*d K = 0
    · obtain ⟨rfl,rfl⟩ := parity K a b hz
      simpa using J.mul_mem_right q hc'
    have mx : (I.comap C).IsMaximal := by
      apply Ideal.IsPrime.isMaximal inferInstance
      intro he
      have hh : a^2 - b^2*d K ∈ I.comap C := hnorm
      rw [he] at hh
      exact hz hh
    have he : I.comap C = RingHom.ker (evalRingHom 0) := by
      apply mx.eq_of_le (RingHom.ker_isPrime _).ne_top
      intro z hz
      have h := le (show (⟨_,constM K z⟩ : S K) ∈ I.comap (algebraMap (S K) K[X][X]) from hz)
      rw [memM] at h
      change z.eval 0 = 0
      simpa using h
    have ht : C X ∈ I := show (X : K[X]) ∈ I.comap C by rw [he]; simp [RingHom.mem_ker]
    have hd : C (d K) ∈ I := by
      rw [d,map_mul,map_pow]
      exact I.mul_mem_right _ (I.pow_mem_of_mem ht 2 (by decide))
    have hx : X ∈ I := by
      apply hi.mem_of_pow_mem 2
      simpa [c] using I.add_mem hc hd
    have hx' : X ∈ J := by
      apply hj.mem_of_pow_mem 2
      simpa [c] using J.add_mem hc' ((iff _ (constM K _)).mp hd)
    exact J.add_mem (J.add_mem (J.mul_mem_right q hc')
      ((iff _ (constM K _)).mp ((I.add_mem_iff_left (I.mul_mem_left _ hx)).mp H)))
      (J.mul_mem_left _ hx')
  · exact (hj.mem_or_mem ((iff _ (cond K p)).mp (I.mul_mem_left _ hp))).resolve_left
      (mt (iff _ (cm K)).mpr hc)

def cS : S K := ⟨_,cm K⟩
def bS : S K := ⟨_,bm K⟩
def tS : S K := ⟨_,constM K X⟩

lemma cnz : cS K ≠ 0 := by
  intro h
  have he := congrArg (S K).val h
  rw [map_zero] at he
  exact nz K he

lemma cp : cS K ∈ P K := by
  rw [memP]
  exact dvd_refl _

lemma eqS : bS K ^ 2 = cS K ^ 2 * (cS K + tS K ^ 2 * (1 + tS K)) := by
  apply Subtype.ext
  change (c K * X)^2 = c K ^ 2 * (c K + C X ^ 2 * (1 + C X))
  unfold c d
  rw [map_mul,map_pow,map_add,map_one]
  ring

lemma rs (a z : S K) (h : cS K * a + bS K * z = 0) : a ∈ P K ∧ z ∈ P K :=
  relS K a z (congrArg Subtype.val h)

lemma us (h2 : (2 : K) ≠ 0) : IsUnit (2 : S K) := by
  have h := (show IsUnit (2 : K) from isUnit_iff_ne_zero.mpr h2).map
      ((algebraMap K[X] (S K)).comp C)
  simpa only [map_ofNat] using h

lemma tmS : tS K ∈ M K := by rw [memM]; simp [tS]
lemma tpS : tS K ∉ P K := by
  intro h
  have H := (memP K _).mp h
  exact X_ne_zero (lin K X 0 (by simpa [tS] using H)).1

lemma combine {R : Type v} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (M P : Ideal R) [M.IsPrime] [P.IsPrime] (hle : P ≤ M)
    (c b t : R) (hc : c ≠ 0) (hp : c ∈ P) (ht : t ∈ M) (ht' : t ∉ P)
    (hu : IsUnit (2 : R)) (e : b^2 = c^2*(c+t^2*(1+t)))
    (rel : ∀ a z : R, c*a+b*z = 0 → a ∈ P ∧ z ∈ P)
    {B : Type v} [CommRing B] [IsDomain B] [Algebra R B] [Module.Finite R B]
    [IsIntegrallyClosed B] (inj : Function.Injective (algebraMap R B))
    (y : B) (hy : y ≠ 0) (co : ∀ b : B, ∃ a : R, algebraMap R B a = y*b)
    (spec : ∀ (I J : Ideal B), I.IsPrime → J.IsPrime →
      I.comap (algebraMap R B) = J.comap (algebraMap R B) →
      I.comap (algebraMap R B) ≤ M → I ≤ J) :
    ∃ (A : Type v) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A),
      IsUnibranch A ∧ ¬ IsUnibranch (AdicCompletion (maximalIdeal A) A) :=
  ⟨_,_,inferInstance,inferInstance,goodLoc inj y hy co M spec,bad M P hle c b t hc hp ht ht' hu e rel⟩

lemma injS : Function.Injective (algebraMap (S K) K[X][X]) :=
  fun _ _ h => Subtype.ext h

lemma coS (p : K[X][X]) : ∃ a : S K, algebraMap (S K) K[X][X] a = c K*p :=
  ⟨⟨_,cond K p⟩, rfl⟩

lemma normal : IsIntegrallyClosed K[X][X] := by infer_instance

lemma counter (h2 : (2 : K) ≠ 0) :
    ∃ (A : Type v) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A),
      IsUnibranch A ∧ ¬ IsUnibranch (AdicCompletion (maximalIdeal A) A) := by
  refine @combine (S K) _ _ (noethS K) (M K) (P K) (mp K) (pp K) (pm K) (cS K) (bS K) (tS K)
    (cnz K) (cp K)
    (tmS K) (tpS K) (us K h2) (eqS K) (rs K) K[X][X] _ _ _ (finiteS K) (normal K) (injS K)
    (c K) (nz K) (coS K) ?_
  intro I J hI hJ e l
  exact specS K I J hI hJ e l

end
end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_67707.main) := by
  intro h
  obtain ⟨A,i,j,k,hA,hn⟩ := OMA_Helpers.counter (ULift ℚ) (by
    intro he
    exact (two_ne_zero : (2:ℚ) ≠ 0) (congrArg ULift.down he))
  exact hn (h A hA)
