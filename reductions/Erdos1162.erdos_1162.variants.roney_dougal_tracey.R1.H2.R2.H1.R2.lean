import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of Theorem 3 of Roney-Dougal and Tracey (nilpotent subgroups of S_n)
to the relaxed n^2 / 16 upper bound for p-subgroups of S_m, split into three
independent prime ranges:
* H1: primes p >= 5 (uniform bound 2^(m^2 / 16 + gamma m log2 m))
* H2: p = 3 (bound 2^(m^2 / 16 + gamma m log2 m))
* H3: p = 2 (bound 2^(m^2 / 16 + gamma m log2 m))

Unlike R1, this reduction absorbs the orbit-partition covering lemma and the
Sylow degree-splitting lemma directly, and relaxes the prime-local exponent from
(log2 p) m^2 / (4 p^2) to m^2 / 16, which eliminates the tight-exponent obstacle
for p = 3, 5, 7.
-/

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R2

namespace Aux

open Finset
open scoped BigOperators Pointwise

namespace NilpotentCover

theorem nilpotent_card_le_cover {G : Type} [Group G] [Finite G]
    (C : Finset (Subgroup G))
    (hCover : ∀ S : Subgroup G, Group.IsNilpotent S →
      ∃ D ∈ C, ∃ g : G, S ≤ D.map (MulAut.conj g).toMonoidHom) :
    Nat.card {S : Subgroup G // Group.IsNilpotent S} ≤
      ∑ D : C, Nat.card G * Nat.card (Subgroup (D.1 : Subgroup G)) := by
  classical
  let I := Σ D : C, G × Subgroup (D.1 : Subgroup G)
  let represent (D : Subgroup G) (g : G) : D →* G :=
    (MulAut.conj g).toMonoidHom.comp D.subtype
  let f (a : I) : Subgroup G := a.2.2.map (represent a.1.1 a.2.1)
  have hRange (S : Subgroup G) (hNil : Group.IsNilpotent S) : S ∈ Set.range f := by
    obtain ⟨D, hD, g, hg⟩ := hCover S hNil
    have hRep : (represent D g).range = D.map (MulAut.conj g).toMonoidHom := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y.1, y.2, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hy⟩, rfl⟩
    refine ⟨⟨⟨D, hD⟩, g, S.comap (represent D g)⟩, ?_⟩
    exact Subgroup.map_comap_eq_self (hRep ▸ hg)
  let transport (S : {S : Subgroup G // Group.IsNilpotent S}) : Set.range f :=
    ⟨S.1, hRange S.1 S.2⟩
  have hInj : Function.Injective transport := by
    intro x y h
    exact Subtype.ext (congrArg (fun S : Set.range f => S.val) h)
  calc
    _ ≤ Nat.card (Set.range f) := Nat.card_le_card_of_injective transport hInj
    _ ≤ Nat.card I := Finite.card_range_le f
    _ = _ := by rw [Nat.card_sigma]; simp only [Nat.card_prod]

private theorem perm_factorial_bound (n : ℕ) (hn : 2 ≤ n) :
    ((2 : ℝ) ^ (n : ℝ)) * (Nat.card (Equiv.Perm (Fin n)) : ℝ) ≤
      (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hPow : (n : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 n) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hn0,
      Real.rpow_natCast]
  have hFin : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  calc
    _ ≤ (2 : ℝ) ^ (n : ℝ) * (n : ℝ) ^ n := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hFin]
      exact_mod_cast n.factorial_le_pow
    _ = (2 : ℝ) ^ ((n : ℝ) + (n : ℝ) * Real.logb 2 n) := by
      rw [hPow, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hlog)]

theorem nilpotent_real_cover_bound (n : ℕ) (hn : 2 ≤ n)
    (C : Finset (Subgroup (Equiv.Perm (Fin n))))
    (hC : (C.card : ℝ) ≤ (2 : ℝ) ^ (n : ℝ))
    (hCover : ∀ S : Subgroup (Equiv.Perm (Fin n)), Group.IsNilpotent S →
      ∃ D ∈ C, ∃ g : Equiv.Perm (Fin n), S ≤ D.map (MulAut.conj g).toMonoidHom)
    (q : ℝ) (hBound : ∀ D ∈ C, (Nat.card (Subgroup (D : Subgroup (Equiv.Perm (Fin n)))) : ℝ) ≤
      (2 : ℝ) ^ q) :
    (Nat.card {S : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent S} : ℝ) ≤
      (2 : ℝ) ^ (q + 2 * (n : ℝ) * Real.logb 2 n) := by
  have hCast : (Nat.card {S : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent S} : ℝ) ≤
      ∑ D : C, (Nat.card (Equiv.Perm (Fin n)) : ℝ) *
        (Nat.card (Subgroup (D.1 : Subgroup (Equiv.Perm (Fin n)))) : ℝ) := by
    exact_mod_cast nilpotent_card_le_cover C hCover
  calc
    _ ≤ ∑ D : C, (Nat.card (Equiv.Perm (Fin n)) : ℝ) * (2 : ℝ) ^ q := by
      apply hCast.trans
      exact sum_le_sum (fun D _ => mul_le_mul_of_nonneg_left (hBound D.1 D.2) (by positivity))
    _ = ((C.card : ℝ) * (Nat.card (Equiv.Perm (Fin n)) : ℝ)) * (2 : ℝ) ^ q := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      ring
    _ ≤ ((2 : ℝ) ^ (n : ℝ) * (Nat.card (Equiv.Perm (Fin n)) : ℝ)) * (2 : ℝ) ^ q := by
      gcongr
    _ ≤ (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 n) * (2 : ℝ) ^ q :=
      mul_le_mul_of_nonneg_right (perm_factorial_bound n hn) (by positivity)
    _ = _ := by rw [mul_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

theorem small_nilpotent_card (n : ℕ) (hn : n ≤ 1) :
    Nat.card {S : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent S} ≤ 1 := by
  have : Subsingleton (Fin n) := ⟨fun x y => Fin.ext (by omega)⟩
  have : Subsingleton (Equiv.Perm (Fin n)) := ⟨fun f g => Equiv.ext fun x => Subsingleton.elim _ _⟩
  have : Subsingleton (Subgroup (Equiv.Perm (Fin n))) := ⟨fun x y => by
    ext g
    rw [Subsingleton.elim g 1]
    simp⟩
  exact Finite.card_le_one_iff_subsingleton.mpr inferInstance

end NilpotentCover

section NCoverSection
open Equiv
namespace NCover

variable {G : Type} [Group G] [Finite G]

-- Project onto one Sylow factor of the finite nilpotent group.
private theorem projection [Group.IsNilpotent G] {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (Nat.card G).primeFactors) :
    ∃ (P : Sylow p G) (f : G →* P), Function.Surjective f ∧ ¬ p ∣ Nat.card f.ker := by
  classical
  let i : (Nat.card G).primeFactors := ⟨p, hp⟩
  let P : Sylow p G := default
  let e := (Sylow.directProductOfNormal (G := G) (fun _ => inferInstance)).symm
  let f := ((Pi.evalMonoidHom (fun Q : Sylow p G => Q) P).comp
    (Pi.evalMonoidHom (fun j : (Nat.card G).primeFactors => ∀ Q : Sylow (j : ℕ) G, Q) i)).comp
    e.toMonoidHom
  have hs : Function.Surjective f := by
    intro x
    exact ⟨e.symm (Pi.mulSingle i (Pi.mulSingle P x)), by simp [f]⟩
  refine ⟨P, f, hs, ?_⟩
  have hi : f.ker.index = Nat.card P := by
    rw [Subgroup.index_ker, f.range_eq_top_of_surjective hs, Nat.card_congr Subgroup.topEquiv.toEquiv]
  have hc := f.ker.card_mul_index
  rw [hi, ← P.1.index_mul_card] at hc
  have he : Nat.card f.ker = P.1.index := Nat.eq_of_mul_eq_mul_right Nat.card_pos hc
  rw [he]
  exact P.not_dvd_index

-- The kernel has order prime to p, also after restriction to H.
-- Thus projecting H preserves the p-part of its order.
private theorem coordSize {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G)
    (f : G →* P) (hf : Function.Surjective f) (hk : ¬ p ∣ Nat.card f.ker)
    (H : Subgroup G) :
    (H.map f).index = p ^ H.index.factorization p := by
  classical
  let k := f.ker.subgroupOf H
  have hn : ¬ p ∣ Nat.card k := by
    intro h
    apply hk
    have he : Nat.card k = Nat.card ((H ⊓ f.ker : Subgroup G)) := by
      change Nat.card (f.ker.subgroupOf H) = _
      rw [← Subgroup.inf_subgroupOf_left f.ker H]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
    rw [he] at h
    exact h.trans (Subgroup.card_dvd_of_le inf_le_right)
  have h1 := f.ker.card_mul_index
  rw [Subgroup.index_ker, f.range_eq_top_of_surjective hf, Nat.card_congr Subgroup.topEquiv.toEquiv] at h1
  have h2 := k.card_mul_index
  change Nat.card k * f.ker.relIndex H = _ at h2
  rw [Subgroup.relIndex_ker] at h2
  obtain ⟨b, hb, he⟩ := (Nat.dvd_prime_pow hp.out).mp
    (P.card_eq_multiplicity ▸ (H.map f).index_dvd_card)
  rw [he, ← Nat.factorization_pow_self hp.out (n := b), ← he]
  congr 1
  have val (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
      (a*b).factorization p = a.factorization p + b.factorization p := by
    simp [Nat.factorization_mul ha hb]
  have eqv := congrArg (fun n : ℕ => n.factorization p)
    (show Nat.card k * Nat.card (H.map f) * H.index =
      Nat.card f.ker * (Nat.card (H.map f) * (H.map f).index) by
        rw [h2, H.card_mul_index, (H.map f).card_mul_index, h1])
  rw [val _ _ (mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne') H.index_ne_zero_of_finite,
    val _ _ Nat.card_pos.ne' Nat.card_pos.ne',
    val _ _ Nat.card_pos.ne' (mul_ne_zero Nat.card_pos.ne' (H.map f).index_ne_zero_of_finite),
    val _ _ Nat.card_pos.ne' (H.map f).index_ne_zero_of_finite,
    Nat.factorization_eq_zero_of_not_dvd hn, Nat.factorization_eq_zero_of_not_dvd hk] at eqv
  omega


private abbrev Axis (m p : ℕ) := Fin (p ^ m.factorization p)
private abbrev Grid (m : ℕ) := ∀ p : m.primeFactors, Axis m p
private noncomputable def selected (m : ℕ) (p : m.primeFactors) :
    Sylow (p : ℕ) (Perm (Axis m p)) := default
private abbrev Actors (m : ℕ) := ∀ p : m.primeFactors, selected m p

private theorem nilActors (m : ℕ) : Group.IsNilpotent (Actors m) := by
  have (p : m.primeFactors) : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have (p : m.primeFactors) : Group.IsNilpotent (selected m p) :=
    (selected m p).isPGroup'.isNilpotent
  exact Group.isNilpotent_pi

private def actGrid (m : ℕ) : Actors m →* Perm (Grid m) where
  toFun u := Equiv.piCongrRight fun p => (u p).val
  map_one' := rfl
  map_mul' _ _ := rfl

private noncomputable def cardEquiv {A B : Type} [Finite A] [Finite B]
    (h : Nat.card A = Nat.card B) : A ≃ B := by
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  exact Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h)

private theorem fitAxis {p : ℕ} [Fact p.Prime] {P : Type} [Group P] (hP : IsPGroup p P)
    {A B : Type} [MulAction P A] [Finite A] [Finite B] (h : Nat.card A = Nat.card B)
    (L : Sylow p (Perm B)) :
    ∃ e : A ≃ B, ∀ g : P, ∃ u : L, ∀ x : A, e (g • x) = u.val (e x) := by
  classical
  let e := cardEquiv h
  let rho := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom P A)
  obtain ⟨Q, hQ⟩ := (hP.of_surjective rho.rangeRestrict rho.rangeRestrict_surjective).exists_le_sylow
  obtain ⟨b, hb⟩ := MulAction.exists_smul_eq (Perm B) Q L
  refine ⟨e.trans b, fun g => ?_⟩
  have hu : (MulAut.conj b) (rho g) ∈ L := by
    rw [← hb]
    exact ⟨rho g, hQ ⟨g, rfl⟩, rfl⟩
  refine ⟨⟨_, hu⟩, fun x => ?_⟩
  change b (e (g • x)) = b (e (g • e.symm (b.symm (b (e x)))))
  simp

private theorem oneAxis [Group.IsNilpotent G] (H : Subgroup G)
    (p : H.index.primeFactors) :
    ∃ (K : Subgroup G) (c : G ⧸ H → Axis H.index p),
      H ≤ K ∧ K.index = (p : ℕ) ^ H.index.factorization p ∧
      (∀ x y : G, c x = c y ↔ x⁻¹*y ∈ K) ∧
      ∀ g : G, ∃ u : selected H.index p, ∀ z, c (g • z) = u.val (c z) := by
  classical
  have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have hd := (Nat.dvd_of_mem_primeFactors p.2).trans H.index_dvd_card
  obtain ⟨P, f, hf, hk⟩ := projection (G := G) (Nat.mem_primeFactors.mpr ⟨Fact.out, hd, Nat.card_pos.ne'⟩)
  let J := H.map f
  have hsize := coordSize P f hf hk H
  obtain ⟨e, he⟩ := fitAxis (A := P ⧸ J) P.isPGroup'
    (by rw [Nat.card_fin]; exact hsize) (selected H.index p)
  let t : G ⧸ H → P ⧸ J := Quotient.map' f (fun a b hab => by
    apply (QuotientGroup.leftRel_apply).2
    rw [← map_inv, ← map_mul]
    exact Subgroup.mem_map_of_mem f (QuotientGroup.leftRel_apply.mp hab))
  refine ⟨J.comap f, e ∘ t, Subgroup.le_comap_map f H, (J.index_comap_of_surjective hf).trans hsize, ?_, ?_⟩
  · intro x y
    change e (QuotientGroup.mk (f x)) = e (QuotientGroup.mk (f y)) ↔ f (x⁻¹*y) ∈ J
    rw [e.injective.eq_iff, QuotientGroup.eq, map_mul, map_inv]
  · intro g
    obtain ⟨u, hu⟩ := he (f g)
    refine ⟨u, fun z => Quotient.inductionOn' z (fun x => ?_)⟩
    change e (QuotientGroup.mk (f (g*x))) = u.val (e (QuotientGroup.mk (f x)))
    rw [map_mul]
    exact hu (QuotientGroup.mk (f x))

private theorem fitCosets [Group.IsNilpotent G] (H : Subgroup G) :
    ∃ e : G ⧸ H ≃ Grid H.index, ∀ g : G, ∃ u : Actors H.index,
      ∀ z, e (g • z) = actGrid _ u (e z) := by
  classical
  choose K c hle hsize hsame hact using oneAxis H
  let J := iInf K
  have hHJ : H ≤ J := le_iInf hle
  -- Every prime-power factor of the original index divides the intersection index.
  have hJI : H.index ∣ J.index := by
    apply (Nat.factorization_le_iff_dvd H.index_ne_zero_of_finite J.index_ne_zero_of_finite).mp
    intro p
    by_cases hp : p ∈ H.index.primeFactors
    · have hd := Subgroup.index_dvd_of_le (iInf_le K ⟨p, hp⟩)
      rw [hsize] at hd
      exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization J.index_ne_zero_of_finite).mp hd
    · have hz : H.index.factorization p = 0 := by
        simpa [Nat.support_factorization] using (Finsupp.notMem_support_iff.mp
          (show p ∉ H.index.factorization.support by simpa using hp))
      rw [hz]
      exact Nat.zero_le _
  have hEq : H = J := by
    by_contra hn
    exact (not_lt_of_ge (Nat.le_of_dvd J.index_ne_zero_of_finite.bot_lt hJI)) (Subgroup.index_strictAnti (lt_of_le_of_ne hHJ hn))
  let t : G ⧸ H → Grid H.index := fun z p => c p z
  have hinj : Function.Injective t := by
    intro a b
    induction a using Quotient.inductionOn' with
    | _ x =>
      induction b using Quotient.inductionOn' with
      | _ y =>
        intro h
        apply QuotientGroup.eq.mpr
        rw [hEq]
        exact Subgroup.mem_iInf.mpr fun p => (hsame p x y).mp (congrFun h p)
  refine ⟨Equiv.ofBijective t ((Nat.bijective_iff_injective_and_card t).mpr ⟨hinj, ?_⟩), ?_⟩
  · change H.index = Nat.card (∀ p : H.index.primeFactors, Axis H.index p)
    rw [Nat.card_pi]
    simpa only [Axis, Nat.card_fin] using Nat.prod_primeFactors_coe_pow_factorization H.index_ne_zero_of_finite
  · intro g
    choose u hu using fun p => hact p g
    exact ⟨u, fun z => funext fun p => hu p z⟩


private abbrev Block {n : ℕ} (a : Nat.Partition n) := ↥a.parts.toEnumFinset
private abbrev degree {n : ℕ} {a : Nat.Partition n} (j : Block a) := j.val.1
private abbrev Model {n : ℕ} (a : Nat.Partition n) := Σ j : Block a, Grid (degree j)
private abbrev BlockActors {n : ℕ} (a : Nat.Partition n) := ∀ j : Block a, Actors (degree j)

private noncomputable def blockAct {n : ℕ} (a : Nat.Partition n) : BlockActors a →* Perm (Model a) :=
  (Perm.sigmaCongrRightHom _).comp (MonoidHom.pi fun j =>
    (actGrid (degree j)).comp (Pi.evalMonoidHom _ j))

private theorem matchIndices {I J : Type} [Fintype I] [Fintype J] (m : I → ℕ) (d : J → ℕ)
    (h : Finset.univ.val.map m = Finset.univ.val.map d) :
    ∃ r : I ≃ J, ∀ i, d (r i) = m i := by
  classical
  have hc {A : Type} [Fintype A] (f : A → ℕ) (k : ℕ) :
      Nat.card {i // f i = k} = (Finset.univ.val.map f).count k := by
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype, Multiset.count_map,
      ← Finset.filter_val, eq_comm]
  let v (k : ℕ) : {i // m i = k} ≃ {j // d j = k} := cardEquiv (by rw [hc, hc, h])
  exact ⟨Equiv.ofFiberEquiv v, Equiv.ofFiberEquiv_map v⟩

private theorem fitCosetsOfSize [Group.IsNilpotent G] (H : Subgroup G) (m : ℕ)
    (hm : H.index = m) :
    ∃ e : G ⧸ H ≃ Grid m, ∀ g : G, ∃ u : Actors m, ∀ z, e (g • z) = actGrid m u (e z) := by
  subst m
  exact fitCosets H

private theorem modelAction {n : ℕ} (S : Subgroup (Perm (Fin n))) [Group.IsNilpotent S] :
    ∃ (a : Nat.Partition n) (E : Model a ≃ Fin n),
      ∀ g : S, ∃ u : BlockActors a, ∀ x, E (blockAct a u x) = g.val (E x) := by
  classical
  let I := Quotient (MulAction.orbitRel S (Fin n))
  let : Fintype I := Fintype.ofFinite _
  let H (i : I) := MulAction.stabilizer S i.out
  let m (i : I) := (H i).index
  let E₀ : Fin n ≃ Σ i : I, S ⧸ H i := MulAction.selfEquivSigmaOrbitsQuotientStabilizer S (Fin n)
  let a : Nat.Partition n := {
    parts := Finset.univ.val.map m
    parts_pos := by
      intro k hk
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hk
      exact (H i).index_ne_zero_of_finite.bot_lt
    parts_sum := by
      change ∑ i, m i = n
      simpa only [Nat.card_sigma, Nat.card_fin, m, Subgroup.index] using Nat.card_congr E₀.symm }
  have hD : Finset.univ.val.map (degree (a := a)) = a.parts := by
    change Finset.univ.val.map (Prod.fst ∘ (Subtype.val : Block a → ℕ × ℕ)) = _
    rw [← Multiset.map_map]
    rw [← Finset.attach_eq_univ, Finset.attach_val, Multiset.attach_map_val]
    exact a.parts.map_toEnumFinset_fst
  -- Match equal-sized orbits to the numbered occurrences of that part.
  obtain ⟨r, hr⟩ := matchIndices m (degree (a := a)) hD.symm
  choose e he using fun j : Block a => fitCosetsOfSize (H (r.symm j)) (degree j)
    (by simpa using (hr (r.symm j)).symm)
  let E : Model a ≃ Fin n := ((Equiv.sigmaCongrRight fun j => (e j).symm).trans
    (Equiv.sigmaCongrLeft (β := fun i => S ⧸ H i) r.symm)).trans E₀.symm
  refine ⟨a, E, fun g => ?_⟩
  choose u hu using fun j => he j g
  refine ⟨u, ?_⟩
  rintro ⟨j, x⟩
  have hx : (e j).symm (actGrid _ (u j) x) = g • (e j).symm x := by
    apply (e j).injective
    simpa using (hu j ((e j).symm x)).symm
  change MulAction.ofQuotientStabilizer S _ ((e j).symm (actGrid _ (u j) x)) =
    g • MulAction.ofQuotientStabilizer S _ ((e j).symm x)
  rw [hx, MulAction.ofQuotientStabilizer_smul]

private noncomputable def cover {n : ℕ} (a : Nat.Partition n) : Subgroup (Perm (Fin n)) := by
  classical
  exact if h : Nonempty (Model a ≃ Fin n) then
    (h.some.permCongrHom.toMonoidHom.comp (blockAct a)).range else ⊥

private theorem nilCover {n : ℕ} (a : Nat.Partition n) : Group.IsNilpotent (cover a) := by
  classical
  have (j : Block a) : Group.IsNilpotent (Actors (degree j)) := nilActors _
  have : Group.IsNilpotent (BlockActors a) := Group.isNilpotent_pi
  by_cases h : Nonempty (Model a ≃ Fin n)
  · let f := h.some.permCongrHom.toMonoidHom.comp (blockAct a)
    have he : cover a = f.range := dif_pos h
    rw [he]
    exact Group.nilpotent_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  · have he : cover a = ⊥ := dif_neg h
    rw [he]
    infer_instance

end NCover
end NCoverSection

private theorem family_cover (n : ℕ) (_hn : 2 ≤ n) :
    ∃ D : Nat.Partition n → Subgroup (Equiv.Perm (Fin n)),
      (∀ a, Group.IsNilpotent (D a)) ∧
      ∀ S : Subgroup (Equiv.Perm (Fin n)), Group.IsNilpotent S →
        ∃ a : Nat.Partition n, ∃ g : Equiv.Perm (Fin n),
          S ≤ (D a).map (MulAut.conj g).toMonoidHom := by
  classical
  refine ⟨NCover.cover, NCover.nilCover, ?_⟩
  intro S hS
  obtain ⟨a, E, hE⟩ := NCover.modelAction S
  have h : Nonempty (NCover.Model a ≃ Fin n) := ⟨E⟩
  let b := h.some
  let g := b.symm.trans E
  refine ⟨a, g, ?_⟩
  intro x hx
  obtain ⟨u, hu⟩ := hE ⟨x, hx⟩
  refine ⟨b.permCongrHom (NCover.blockAct a u), ?_, ?_⟩
  · unfold NCover.cover
    rw [dif_pos h]
    exact ⟨u, rfl⟩
  · apply Equiv.ext
    intro y
    change E (b.symm (b (NCover.blockAct a u (b.symm (b (E.symm y)))))) = x y
    simpa using hu (E.symm y)

namespace OMAProof.NilpotentSylow

theorem le_of_comap_eq {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
    (P : (p : (Nat.card G).primeFactors) → Sylow p G) (H K : Subgroup G)
    (h : ∀ p, H.comap (P p).1.subtype = K.comap (P p).1.subtype) : H ≤ K := by
  have key : ∀ p : (Nat.card G).primeFactors, ∀ Q : Subgroup G, Q ≤ H →
      IsPGroup (p : ℕ) Q → Q ≤ K := by
    intro p Q hQH hQ x hx
    have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    obtain ⟨S, hS⟩ := hQ.exists_le_sylow
    let u := Sylow.unique_of_normal (P p) inferInstance
    have hSP : S = P p := Subsingleton.elim _ _
    have hxP : x ∈ ((P p : Sylow (p : ℕ) G) : Subgroup G) := hSP ▸ hS hx
    have hmem : (⟨x, hxP⟩ : ((P p : Sylow (p : ℕ) G) : Subgroup G)) ∈
        H.comap (P p).1.subtype := hQH hx
    rw [h p] at hmem
    exact hmem
  have hLH : H ⊓ K ≤ H := inf_le_left
  suffices hc : Nat.card H ≤ Nat.card (H ⊓ K : Subgroup G) by
    have heq := Subgroup.eq_of_le_of_card_ge hLH hc
    rw [← heq]
    exact inf_le_right
  apply Nat.le_of_dvd Nat.card_pos
  rw [← Nat.factorization_prime_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne']
  intro q hq
  have : Fact q.Prime := ⟨hq⟩
  by_cases hqd : q ∣ Nat.card H
  · have hqG : q ∈ (Nat.card G).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqd.trans (Subgroup.card_subgroup_dvd_card H),
        Nat.card_pos.ne'⟩
    obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q H))
    have hQ'H : (Q : Subgroup H).map H.subtype ≤ H := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    have hQ'p : IsPGroup q ((Q : Subgroup H).map H.subtype) := Q.isPGroup'.map H.subtype
    have hQ'K := key ⟨q, hqG⟩ _ hQ'H hQ'p
    have hle : (Q : Subgroup H).map H.subtype ≤ H ⊓ K := le_inf hQ'H hQ'K
    have hcard : Nat.card ((Q : Subgroup H).map H.subtype) =
        q ^ (Nat.card H).factorization q := by
      rw [Subgroup.card_map_of_injective H.subtype_injective]
      exact Q.card_eq_multiplicity
    have hdvd : q ^ (Nat.card H).factorization q ∣ Nat.card (H ⊓ K : Subgroup G) :=
      hcard ▸ Subgroup.card_dvd_of_le hle
    exact (hq.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd
  · rw [Nat.factorization_eq_zero_of_not_dvd hqd]
    exact Nat.zero_le _

end OMAProof.NilpotentSylow

namespace OMA.Erdos1162OrbitBudget

open Finset

private theorem product_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (N : ℕ) (hcop : (s : Set ι).Pairwise (fun i j => (f i).Coprime (f j)))
    (hdvd : ∀ i ∈ s, f i ∣ N) :
    (∏ i ∈ s, f i) ∣ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro i hi
      exact hcop (mem_insert_self a s) (mem_insert_of_mem hi)
        (fun he => ha (he.symm ▸ hi))
    · exact hdvd a (mem_insert_self a s)
    · exact ih (hcop.mono (by
        intro i hi
        exact mem_insert_of_mem hi)) fun i hi => hdvd i (mem_insert_of_mem hi)

private theorem sum_le_product_of_two_le {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (htwo : ∀ i ∈ s, 2 ≤ f i) : (∑ i ∈ s, f i) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi⟩ := hs
      have hi' := ih fun j hj => htwo j (mem_insert_of_mem hj)
      have hsum : f i ≤ ∑ j ∈ s, f j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      have hp : 2 ≤ ∏ j ∈ s, f j :=
        (htwo i (mem_insert_of_mem hi)).trans (hsum.trans hi')
      exact (Nat.add_le_add_left hi' _).trans (Nat.add_le_mul (htwo a (mem_insert_self a s)) hp)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp

/-- A set of pairwise coprime divisors of a positive number, all at least two,
has total size at most that number. -/
theorem sum_le_of_pairwise_coprime_divisors {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {N : ℕ} (hN : 0 < N)
    (hcop : (s : Set ι).Pairwise (fun i j => (f i).Coprime (f j)))
    (hsize : ∀ i ∈ s, 2 ≤ f i ∧ f i ∣ N) :
    (∑ i ∈ s, f i) ≤ N :=
  (sum_le_product_of_two_le s f (fun i hi => (hsize i hi).1)).trans
    (Nat.le_of_dvd hN (product_dvd_of_pairwise_coprime s f N hcop (fun i hi => (hsize i hi).2)))

end OMA.Erdos1162OrbitBudget

namespace OMA.Erdos1162OrbitCard

open MulAction
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]

/-- The orbit of a normal subgroup has cardinality dividing that of the containing orbit. -/
theorem orbit_ncard_dvd_of_normal (N : Subgroup G) [N.Normal] (x : X) :
    (orbit N x).ncard ∣ (orbit G x).ncard := by
  let a : orbit G x := ⟨x, mem_orbit_self x⟩
  have himage : Subtype.val '' orbit N a = orbit N x := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (mem_subgroup_orbit_iff.mp hz)
    · intro hy
      exact ⟨⟨y, orbit_subgroup_subset N x hy⟩, mem_subgroup_orbit_iff.mpr hy, rfl⟩
  have hcard : (orbit N a).ncard = (orbit N x).ncard := by
    rw [← himage, Subtype.val_injective.injOn.ncard_image]
  simpa only [hcard, Nat.card_coe_set_eq] using
    (IsBlock.orbit_of_normal (G := G) (N := N) a).ncard_dvd_card
      ⟨a, mem_orbit_self a⟩

/-- Every orbit of a Sylow subgroup is a prime power. -/
theorem sylow_orbit_ncard_eq_pow [Finite X] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (x : X) : ∃ k : ℕ, (orbit (P : Subgroup G) x).ncard = p ^ k := by
  simpa only [Nat.card_coe_set_eq] using P.isPGroup'.card_orbit x

/-- A Sylow orbit in a nilpotent action has size dividing its containing orbit size. -/
theorem sylow_orbit_ncard_dvd [Finite G] [Group.IsNilpotent G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (x : X) :
    (orbit (P : Subgroup G) x).ncard ∣ (orbit G x).ncard :=
  orbit_ncard_dvd_of_normal (P : Subgroup G) x

/-- A nontrivial Sylow orbit has at least as many points as its prime. -/
theorem prime_le_sylow_orbit_ncard [Finite X] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (x : X) (h : 1 < (orbit (P : Subgroup G) x).ncard) :
    p ≤ (orbit (P : Subgroup G) x).ncard := by
  obtain ⟨k, hk⟩ := sylow_orbit_ncard_eq_pow P x
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun he => by simp [hk, he] at h
  rw [hk]
  exact Nat.le_of_dvd (pow_pos (Fact.out (p := p.Prime)).pos k)
    (dvd_pow_self _ hkpos.ne')

/-- Sylow orbit cardinalities at distinct primes are coprime. -/
theorem sylow_orbit_ncard_coprime [Finite X] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (P : Sylow p G) (Q : Sylow q G) (hpq : p ≠ q) (x y : X) :
    (orbit (P : Subgroup G) x).ncard.Coprime (orbit (Q : Subgroup G) y).ncard := by
  obtain ⟨k, hk⟩ := sylow_orbit_ncard_eq_pow P x
  obtain ⟨l, hl⟩ := sylow_orbit_ncard_eq_pow Q y
  rw [hk, hl]
  exact Nat.coprime_pow_primes k l Fact.out Fact.out hpq

end OMA.Erdos1162OrbitCard

namespace OMA.Erdos1162SylowCentralizer

theorem sylow_sup_centralizer_eq_top {G : Type*} [Group G] [Finite G]
    (hG : Group.IsNilpotent G) {p : ℕ} (hp : p.Prime) (P : Sylow p G) :
    (P : Subgroup G) ⊔ Subgroup.centralizer ((P : Subgroup G) : Set G) = ⊤ := by
  classical
  let _ : Group.IsNilpotent G := hG
  let _ : Fact p.Prime := ⟨hp⟩
  let C := Subgroup.centralizer ((P : Subgroup G) : Set G)
  let K := (P : Subgroup G) ⊔ C
  change K = ⊤
  by_contra hK
  have hIndex : K.index ≠ 1 := fun h => hK (Subgroup.index_eq_one.mp h)
  obtain ⟨q, hq, hqIndex⟩ := Nat.exists_prime_and_dvd hIndex
  let _ : Fact q.Prime := ⟨hq⟩
  let Q : Sylow q G := default
  have hQ : (Q : Subgroup G) ≤ K := by
    by_cases hqp : q = p
    · subst q
      exact (Q.isPGroup'.le_sylow_of_normal P).trans le_sup_left
    · have hDisj : Disjoint (P : Subgroup G) (Q : Subgroup G) :=
        IsPGroup.disjoint_of_ne p q (fun h => hqp h.symm) _ _ P.isPGroup' Q.isPGroup'
      have hCentral : (Q : Subgroup G) ≤ C := by
        intro x hx
        refine Subgroup.mem_centralizer_iff.mpr fun y hy => ?_
        exact (Subgroup.commute_of_normal_of_disjoint _ _ inferInstance inferInstance
          hDisj y x hy hx).eq
      exact hCentral.trans le_sup_right
  exact Q.not_dvd_index (hqIndex.trans (Subgroup.index_dvd_of_le hQ))

theorem sylow_mul_centralizer {G : Type*} [Group G] [Finite G]
    (hG : Group.IsNilpotent G) {p : ℕ} (hp : p.Prime) (P : Sylow p G) (g : G) :
    ∃ a : P, ∃ b : Subgroup.centralizer ((P : Subgroup G) : Set G),
      g = (a : G) * (b : G) := by
  let _ : Group.IsNilpotent G := hG
  let _ : Fact p.Prime := ⟨hp⟩
  have hg : g ∈ (P : Subgroup G) ⊔ Subgroup.centralizer ((P : Subgroup G) : Set G) := by
    rw [sylow_sup_centralizer_eq_top hG hp P]
    exact Subgroup.mem_top _
  obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_left.mp hg
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab.symm⟩

end OMA.Erdos1162SylowCentralizer

namespace OMA.Erdos1162FaithfulSelected

open MulAction

variable {G X : Type*} [Group G] [MulAction G X] [Finite X]

private abbrev ActiveOrbit (P : Subgroup G) :=
  {ω : orbitRel.Quotient G X // 1 < Nat.card (orbit P ω.out)}

private abbrev SelectedPoints (P : Subgroup G) :=
  Σ ω : ActiveOrbit (X := X) P, orbit P ω.val.out

private theorem fixes_all_of_fixes_representative_orbits (P : Subgroup G)
    (factor : ∀ g : G, ∃ a : P, ∃ b : Subgroup.centralizer (P : Set G),
      g = (a : G) * (b : G)) (u : P)
    (fix : ∀ w : ActiveOrbit (X := X) P, ∀ y : orbit P w.val.out, u • y = y)
    (x : X) : u • x = x := by
  let w : orbitRel.Quotient G X := Quotient.mk'' x
  have hx : x ∈ w.orbit := (orbitRel.Quotient.mem_orbit).mpr rfl
  rw [orbitRel.Quotient.orbit_eq_orbit_out w Quotient.out_eq'] at hx
  obtain ⟨g, hg⟩ := hx
  obtain ⟨a, b, rfl⟩ := factor g
  have ha' : (a : G) * (b : G) = (b : G) * (a : G) :=
    Subgroup.mem_centralizer_iff.mp b.property a a.property
  have hu' : (u : G) * (b : G) = (b : G) * (u : G) :=
    Subgroup.mem_centralizer_iff.mp b.property u u.property
  let y : orbit P w.out := ⟨a • w.out, mem_orbit w.out a⟩
  have hy : u • y = y := by
    by_cases h : 1 < Nat.card (orbit P w.out)
    · exact fix ⟨w, h⟩ y
    · have : Subsingleton (orbit P w.out) := Finite.card_le_one_iff_subsingleton.mp (le_of_not_gt h)
      exact Subsingleton.elim _ _
  have hy' : (u : G) • (y : X) = y := congrArg Subtype.val hy
  have hx' : (b : G) • (y : X) = x := by
    change ((a : G) * (b : G)) • w.out = x at hg
    rw [← hg, ha', mul_smul]
    rfl
  change (u : G) • x = x
  calc
    (u : G) • x = (u : G) • ((b : G) • (y : X)) := by rw [hx']
    _ = (b : G) • ((u : G) • (y : X)) := by rw [← mul_smul, hu', mul_smul]
    _ = x := by rw [hy', hx']

private theorem selectedAction_injective [FaithfulSMul G X] (P : Subgroup G)
    (factor : ∀ g : G, ∃ a : P, ∃ b : Subgroup.centralizer (P : Set G),
      g = (a : G) * (b : G)) :
    Function.Injective (MulAction.toPermHom P (SelectedPoints (X := X) P)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro u hu
  change (MulAction.toPermHom P (SelectedPoints (X := X) P)) u = 1 at hu
  apply Subgroup.mem_bot.mpr
  apply eq_of_smul_eq_smul (α := X)
  intro x
  rw [one_smul]
  apply fixes_all_of_fixes_representative_orbits P factor u _ x
  intro w y
  have h := congrArg (fun σ : Equiv.Perm (SelectedPoints (X := X) P) => σ ⟨w, y⟩) hu
  exact heq_iff_eq.mp (Sigma.ext_iff.mp h).2

private theorem activeOrbit_nonempty [FaithfulSMul G X] (P : Subgroup G) [Nontrivial P]
    (factor : ∀ g : G, ∃ a : P, ∃ b : Subgroup.centralizer (P : Set G),
      g = (a : G) * (b : G)) : Nonempty (ActiveOrbit (X := X) P) := by
  obtain ⟨u, hu⟩ := exists_ne (1 : P)
  by_contra noOrbit
  apply hu
  apply selectedAction_injective (X := X) P factor
  apply Equiv.ext
  intro z
  exact (noOrbit ⟨z.1⟩).elim

end OMA.Erdos1162FaithfulSelected

namespace OMA.Erdos1162SelectedDegree

open Finset MulAction
open scoped BigOperators

variable {D X : Type*} [Group D] [MulAction D X]
  [Fintype (orbitRel.Quotient D X)]

private noncomputable def selectedDegree (P : Subgroup D) : ℕ :=
  ∑ w ∈ (univ : Finset (orbitRel.Quotient D X)).filter
    (fun w => 1 < Nat.card (orbit P w.out)), Nat.card (orbit P w.out)

private theorem selectedDegree_eq_card [Finite X] (P : Subgroup D) :
    selectedDegree (X := X) P =
      Nat.card (Σ w : {w : orbitRel.Quotient D X // 1 < Nat.card (orbit P w.out)},
        orbit P w.val.out) := by
  classical
  rw [Nat.card_sigma]
  unfold selectedDegree
  exact Finset.sum_subtype
    (p := fun w : orbitRel.Quotient D X => 1 < Nat.card (orbit P w.out))
    ((univ : Finset (orbitRel.Quotient D X)).filter (fun w => 1 < Nat.card (orbit P w.out)))
    (fun w => by simp only [mem_filter, mem_univ, true_and]) (fun w => Nat.card (orbit P w.out))

omit [Fintype (orbitRel.Quotient D X)] in
private theorem orbit_sum_le [Finite D] [Finite X] (hD : Group.IsNilpotent D)
    (P : (p : (Nat.card D).primeFactors) → Sylow p D) (w : orbitRel.Quotient D X) :
    (∑ p : (Nat.card D).primeFactors,
      if 1 < Nat.card (orbit (P p : Subgroup D) w.out) then
        Nat.card (orbit (P p : Subgroup D) w.out) else 0) ≤ Nat.card (orbit D w.out) := by
  classical
  let _ : Group.IsNilpotent D := hD
  let S := (Nat.card D).primeFactors
  let size (p : S) := Nat.card (orbit (P p : Subgroup D) w.out)
  let active := (univ : Finset S).filter (fun p => 1 < size p)
  have hN : 0 < Nat.card (orbit D w.out) := by
    let _ : Nonempty (orbit D w.out) := ⟨⟨w.out, mem_orbit_self _⟩⟩
    exact Nat.card_pos
  change (∑ p : S, if 1 < size p then size p else 0) ≤ _
  calc
    _ = ∑ p ∈ active, size p := by simp only [active, sum_filter]
    _ ≤ _ := by
      apply OMA.Erdos1162OrbitBudget.sum_le_of_pairwise_coprime_divisors active size hN
      · intro p _ q _ hpq
        let _ : Fact (Nat.Prime (p : ℕ)) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
        let _ : Fact (Nat.Prime (q : ℕ)) := ⟨Nat.prime_of_mem_primeFactors q.property⟩
        have hne : (p : ℕ) ≠ (q : ℕ) := fun h => hpq (Subtype.ext h)
        simpa only [size, Nat.card_coe_set_eq] using
          OMA.Erdos1162OrbitCard.sylow_orbit_ncard_coprime (P p) (P q) hne w.out w.out
      · intro p hp
        let _ : Fact (Nat.Prime (p : ℕ)) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
        have hActive : 1 < size p := (mem_filter.mp hp).2
        refine ⟨by omega, ?_⟩
        simpa only [size, Nat.card_coe_set_eq] using
          OMA.Erdos1162OrbitCard.sylow_orbit_ncard_dvd (P p) w.out

private theorem sum_selectedDegree_le [Finite D] [Finite X] (hD : Group.IsNilpotent D)
    (P : (p : (Nat.card D).primeFactors) → Sylow p D) :
    (∑ p : (Nat.card D).primeFactors, selectedDegree (X := X) (P p : Subgroup D)) ≤
      Nat.card X := by
  classical
  simp_rw [selectedDegree, sum_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ w : orbitRel.Quotient D X, Nat.card (orbit D w.out) :=
      sum_le_sum (fun w _ => orbit_sum_le hD P w)
    _ = Nat.card X := Nat.card_sigma.symm.trans
      (Nat.card_congr (selfEquivSigmaOrbits D X).symm)

private theorem sum_degree_le [Finite D] [Finite X] (hD : Group.IsNilpotent D)
    (P : (p : (Nat.card D).primeFactors) → Sylow p D) {m : ℕ → ℕ}
    (hm : ∀ p : (Nat.card D).primeFactors, m p = selectedDegree (X := X) (P p : Subgroup D)) :
    (∑ p ∈ (Nat.card D).primeFactors, m p) ≤ Nat.card X := by
  rw [← Finset.sum_finset_coe]
  exact (sum_congr rfl (fun p _ => hm p)).le.trans (sum_selectedDegree_le hD P)

end OMA.Erdos1162SelectedDegree

namespace OMA.Erdos1162ActionCore

open Finset MulAction
open OMA.Erdos1162FaithfulSelected OMA.Erdos1162SelectedDegree

private theorem sylow_nontrivial {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p ∈ (Nat.card G).primeFactors) (P : Sylow p G) : Nontrivial P := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  let _ : Fact p.Prime := ⟨hprime⟩
  have h := Nat.dvd_of_mem_primeFactors hp
  rw [← (P : Subgroup G).card_mul_index] at h
  have hdvd : p ∣ Nat.card P := (hprime.dvd_mul.mp h).resolve_right P.not_dvd_index
  exact Finite.one_lt_card_iff_nontrivial.mp (hprime.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos hdvd))

private theorem prime_le_selectedDegree {D X : Type*} [Group D] [Finite D]
    [MulAction D X] [Finite X] [FaithfulSMul D X] [Fintype (orbitRel.Quotient D X)]
    (hD : Group.IsNilpotent D) {p : ℕ} (hp : p ∈ (Nat.card D).primeFactors) (P : Sylow p D) :
    p ≤ selectedDegree (X := X) (P : Subgroup D) := by
  classical
  have hprime := Nat.prime_of_mem_primeFactors hp
  let _ : Fact p.Prime := ⟨hprime⟩
  let _ : Nontrivial P := sylow_nontrivial hp P
  obtain ⟨w, hw⟩ := (activeOrbit_nonempty (X := X) (P : Subgroup D)
    (OMA.Erdos1162SylowCentralizer.sylow_mul_centralizer hD hprime P)).some
  have hsize := OMA.Erdos1162OrbitCard.prime_le_sylow_orbit_ncard P w.out
    (by simpa only [Nat.card_coe_set_eq] using hw)
  unfold selectedDegree
  have hwActive : w ∈ (univ : Finset (orbitRel.Quotient D X)).filter (fun j =>
      1 < Nat.card (orbit (P : Subgroup D) j.out)) := mem_filter.mpr ⟨mem_univ w, hw⟩
  have hsum := Finset.single_le_sum (f := fun j : orbitRel.Quotient D X =>
    Nat.card (orbit (P : Subgroup D) j.out)) (fun _ _ => Nat.zero_le _) hwActive
  exact (show p ≤ Nat.card (orbit (P : Subgroup D) w.out) by
    simpa only [Nat.card_coe_set_eq] using hsize).trans hsum

private theorem faithful_sylow_degrees (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n)))
    (hD : Group.IsNilpotent D) (P : (p : (Nat.card D).primeFactors) → Sylow p D) :
    ∃ m : ℕ → ℕ, (∀ p ∈ (Nat.card D).primeFactors, p ≤ m p) ∧
      (∑ p ∈ (Nat.card D).primeFactors, m p) ≤ n ∧
      ∀ p, ∃ f : P p →* Equiv.Perm (Fin (m p)), Function.Injective f := by
  classical
  let _ : Fintype (orbitRel.Quotient D (Fin n)) := Fintype.ofFinite _
  let S := (Nat.card D).primeFactors
  let m (p : ℕ) := if hp : p ∈ S then selectedDegree (X := Fin n) (P ⟨p, hp⟩ : Subgroup D) else 0
  have hm (p : S) : m p = selectedDegree (X := Fin n) (P p : Subgroup D) := dif_pos p.property
  refine ⟨m, fun p hp => ?_, ?_, fun p => ?_⟩
  · rw [hm (⟨p, hp⟩ : S)]
    exact prime_le_selectedDegree (X := Fin n) hD hp (P ⟨p, hp⟩)
  · simpa only [Nat.card_fin] using sum_degree_le (X := Fin n) hD P hm
  · let T := SelectedPoints (X := Fin n) (P p : Subgroup D)
    have hT : Nat.card T = m p := by
      rw [hm p, selectedDegree_eq_card]
    let e := Finite.equivFinOfCardEq hT
    refine ⟨e.permCongrHom.toMonoidHom.comp (toPermHom (P p) T),
      e.permCongrHom.injective.comp ?_⟩
    exact selectedAction_injective (P p : Subgroup D)
      (OMA.Erdos1162SylowCentralizer.sylow_mul_centralizer hD
        (Nat.prime_of_mem_primeFactors p.property) (P p))

end OMA.Erdos1162ActionCore

private theorem sylow_factors (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n)))
    (hD : Group.IsNilpotent D) :
    ∃ (S : Finset ℕ) (m : ℕ → ℕ),
      (∀ p ∈ S, p.Prime ∧ p ≤ m p) ∧ (∑ p ∈ S, m p) ≤ n ∧
      Nat.card (Subgroup D) ≤
        ∏ p ∈ S, Nat.card {P : Subgroup (Equiv.Perm (Fin (m p))) // IsPGroup p P} := by
  classical
  let S := (Nat.card D).primeFactors
  let P (p : S) : Sylow p D := default
  obtain ⟨m, hm, hSum, hActions⟩ := OMA.Erdos1162ActionCore.faithful_sylow_degrees n D hD P
  let act (p : S) := (hActions p).choose
  have hAct (p : S) : Function.Injective (act p) := (hActions p).choose_spec
  let T (p : ℕ) := {K : Subgroup (Equiv.Perm (Fin (m p))) // IsPGroup p K}
  let encode (H : Subgroup D) (p : S) : T p :=
    ⟨(H.comap (P p).1.subtype).map (act p),
      ((P p).isPGroup'.to_subgroup _).map (act p)⟩
  have hEncode : Function.Injective encode := by
    intro H K h
    have hcomap : ∀ p : S, H.comap (P p).1.subtype = K.comap (P p).1.subtype := by
      intro p
      apply Subgroup.map_injective (hAct p)
      exact congrArg Subtype.val (congrFun h p)
    exact le_antisymm
      (OMAProof.NilpotentSylow.le_of_comap_eq P H K hcomap)
      (OMAProof.NilpotentSylow.le_of_comap_eq P K H fun p => (hcomap p).symm)
  refine ⟨S, m, fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hm p hp⟩, hSum, ?_⟩
  calc
    _ ≤ Nat.card (∀ p : S, T p) := Nat.card_le_card_of_injective encode hEncode
    _ = ∏ p : S, Nat.card (T p) := Nat.card_pi
    _ = _ := Finset.prod_finset_coe (fun p => Nat.card (T p)) S

private theorem sum_exponents_le_sixteenth (S : Finset ℕ) (m : ℕ → ℕ) (n : ℕ) (γ : ℝ)
    (hp : ∀ p ∈ S, 2 ≤ p) (hm : ∀ p ∈ S, p ≤ m p)
    (hn : ∑ p ∈ S, m p ≤ n) (hγ : 0 ≤ γ) :
    (∑ p ∈ S, ((m p : ℝ) ^ 2 / 16 + γ * (m p : ℝ) * Real.logb 2 (m p : ℝ))) ≤
      (n : ℝ) ^ 2 / 16 + γ * (n : ℝ) * Real.logb 2 (n : ℝ) := by
  have hsum : (∑ p ∈ S, (m p : ℝ)) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.logb 2 (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hnpos)
  have hsq : ∑ p ∈ S, (m p : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg fun p _ => Nat.cast_nonneg (m p)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun p _ => Nat.cast_nonneg (m p)) hsum 2)
  calc
    _ ≤ ∑ p ∈ S, ((m p : ℝ) ^ 2 / 16 + γ * (m p : ℝ) * Real.logb 2 (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hpS
      have hm₂ : (2 : ℝ) ≤ m p := by exact_mod_cast (hp p hpS).trans (hm p hpS)
      have hm₀ : (0 : ℝ) < m p := by linarith
      have hmn : (m p : ℝ) ≤ n := (Finset.single_le_sum
        (fun i _ => Nat.cast_nonneg (m i)) hpS).trans hsum
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le (by norm_num) hm₀ hmn)
        (mul_nonneg hγ (Nat.cast_nonneg _))
    _ = (∑ p ∈ S, (m p : ℝ) ^ 2) / 16 +
        γ * (∑ p ∈ S, (m p : ℝ)) * Real.logb 2 (n : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hsq (by norm_num))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hγ) hlogn)

private theorem count_product_le {ι : Type*} (S : Finset ι) (count : ι → ℕ) (weight : ι → ℝ)
    (budget : ℝ) (hcount : ∀ i ∈ S, (count i : ℝ) ≤ (2 : ℝ) ^ weight i)
    (hbudget : ∑ i ∈ S, weight i ≤ budget) :
    ((∏ i ∈ S, count i : ℕ) : ℝ) ≤ (2 : ℝ) ^ budget := by
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ i ∈ S, (2 : ℝ) ^ weight i :=
      Finset.prod_le_prod (fun i _ => Nat.cast_nonneg (count i)) hcount
    _ = (2 : ℝ) ^ (∑ i ∈ S, weight i) :=
      (Real.rpow_sum_of_pos (by norm_num) weight S).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hbudget

private theorem bound_mono {m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a ≤ b) :
    (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + a * (m : ℝ) * Real.logb 2 (m : ℝ)) ≤
      (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + b * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hlog : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) hm₁
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg m)) hlog))

end Aux

/-- Uniform n^2 / 16 upper bound on p-subgroups of S_m for all primes p >= 5. -/
def H1 : Prop :=
  ∃ γ : ℝ, 0 ≤ γ ∧ ∀ (p m : ℕ), p.Prime → 5 ≤ p → p ≤ m →
    (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p P} : ℝ) ≤
      (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + γ * (m : ℝ) * Real.logb 2 (m : ℝ))

/-- Relaxed n^2 / 16 upper bound on 3-subgroups of S_m for all m >= 3. -/
def H2 : Prop :=
  ∃ γ : ℝ, 0 ≤ γ ∧ ∀ m : ℕ, 3 ≤ m →
    (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 3 P} : ℝ) ≤
      (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + γ * (m : ℝ) * Real.logb 2 (m : ℝ))

/-- Sharp n^2 / 16 upper bound on 2-subgroups of S_m for all m >= 2. -/
def H3 : Prop :=
  ∃ γ : ℝ, 0 ≤ γ ∧ ∀ m : ℕ, 2 ≤ m →
    (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 2 P} : ℝ) ≤
      (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + γ * (m : ℝ) * Real.logb 2 (m : ℝ))

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2.H1 := by
  classical
  rintro ⟨γ₁, hγ₁, h5⟩ ⟨γ₂, hγ₂, h3⟩ ⟨γ₃, hγ₃, h2⟩
  let γ := max γ₁ (max γ₂ γ₃)
  have hγ : 0 ≤ γ := hγ₁.trans (le_max_left _ _)
  have hCounts : ∀ (p m : ℕ), p.Prime → p ≤ m →
      (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p P} : ℝ) ≤
        (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + γ * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
    intro p m hp hpm
    have hm : 2 ≤ m := hp.two_le.trans hpm
    by_cases hp5 : 5 ≤ p
    · exact (h5 p m hp hp5 hpm).trans (Aux.bound_mono hm (le_max_left _ _))
    · have hp_cases : p = 2 ∨ p = 3 := by
        have h2le : 2 ≤ p := hp.two_le
        have hpne4 : p ≠ 4 := by
          intro h4; subst h4; exact absurd hp (by decide)
        omega
      rcases hp_cases with rfl | rfl
      · exact (h2 m hpm).trans
          (Aux.bound_mono hm ((le_max_right _ _).trans (le_max_right _ _)))
      · exact (h3 m hpm).trans
          (Aux.bound_mono hm ((le_max_left _ _).trans (le_max_right _ _)))
  refine ⟨γ + 2, by positivity, ?_⟩
  intro n
  by_cases hn : 2 ≤ n
  · obtain ⟨D, hD, hFamilyCover⟩ := Aux.family_cover n hn
    let C := (Finset.univ : Finset (Nat.Partition n)).image D
    have hC : C.card ≤ 2 ^ n := by
      calc
        _ ≤ Fintype.card (Nat.Partition n) := by
          dsimp only [C]
          simpa only [Finset.card_univ] using Finset.card_image_le (s := Finset.univ) (f := D)
        _ ≤ Fintype.card (Composition n) :=
          Fintype.card_le_of_surjective (Nat.Partition.ofComposition n) Nat.Partition.ofComposition_surj
        _ = 2 ^ (n - 1) := composition_card n
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
    have hCN : ∀ U ∈ C, Group.IsNilpotent U := by
      intro U hU
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hU
      exact hD a
    have hCover : ∀ S : Subgroup (Equiv.Perm (Fin n)), Group.IsNilpotent S →
        ∃ U ∈ C, ∃ g : Equiv.Perm (Fin n), S ≤ U.map (MulAut.conj g).toMonoidHom := by
      intro S hS
      obtain ⟨a, g, h⟩ := hFamilyCover S hS
      exact ⟨D a, Finset.mem_image_of_mem D (Finset.mem_univ a), g, h⟩
    have hC' : (C.card : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hC
    let q : ℝ := (n : ℝ) ^ 2 / 16 + γ * (n : ℝ) * Real.logb 2 n
    have hLocal (D : Subgroup (Equiv.Perm (Fin n))) (hD : D ∈ C) :
        (Nat.card (Subgroup D) : ℝ) ≤ (2 : ℝ) ^ q := by
      obtain ⟨S, m, hp, hm, hDcount⟩ := Aux.sylow_factors n D (hCN D hD)
      let A (p : ℕ) := Nat.card {P : Subgroup (Equiv.Perm (Fin (m p))) // IsPGroup p P}
      let e (p : ℕ) := (m p : ℝ) ^ 2 / 16 + γ * (m p : ℝ) * Real.logb 2 (m p : ℝ)
      have hCount (p : ℕ) (hpS : p ∈ S) : (A p : ℝ) ≤ (2 : ℝ) ^ e p :=
        hCounts p (m p) (hp p hpS).1 (hp p hpS).2
      have hSum : (∑ p ∈ S, e p) ≤ q :=
        Aux.sum_exponents_le_sixteenth S m n γ
          (fun p h => (hp p h).1.two_le) (fun p h => (hp p h).2) hm hγ
      exact (by exact_mod_cast hDcount :
          (Nat.card (Subgroup D) : ℝ) ≤ ((∏ p ∈ S, A p : ℕ) : ℝ)).trans
        (Aux.count_product_le S A e q hCount hSum)
    have h := Aux.NilpotentCover.nilpotent_real_cover_bound n hn C hC' hCover q hLocal
    convert h using 2
    dsimp only [q]
    ring
  · have hsmall := Aux.NilpotentCover.small_nilpotent_card n (by omega)
    refine (show (Nat.card {S : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent S} : ℝ)
      ≤ 1 by exact_mod_cast hsmall).trans ?_
    have hLog : Real.logb 2 (n : ℝ) = 0 := by
      have h : n = 0 ∨ n = 1 := by omega
      rcases h with rfl | rfl <;> simp
    rw [hLog, mul_zero, add_zero]
    exact Real.one_le_rpow (by norm_num) (by positivity)

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R2
