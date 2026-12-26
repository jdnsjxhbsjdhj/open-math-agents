import OMAStatements.S_mo_501491
-- Earlier partial proof by: gpt-6.3-astra
open OMA.S_mo_501491
open scoped Pointwise

/-! The fourth Janko group is realized by explicit 112 x 112 matrices over the field of two elements.
The matrices are a change of basis of the representation J4G1-f2r112B0 of the ATLAS of Group Representations,
https://brauer.maths.qmul.ac.uk/Atlas/v3/matrep/J4G1-f2r112B0 , and local words in
https://github.com/AxiomMath/CFSG/blob/a41915e0ff87cecea74bdae2913db9b498a39c90/Certificates/Data/CFSGNative/J4/Data.lean .
Orders and simplicity are proved here from the matrices, by a weighted count of double cosets. -/


namespace JankoIntersection

abbrev V (n : ℕ) := Fin n → ZMod 2

theorem card_linear (n : ℕ) :
    Nat.card (BinaryLinearGroup n) = ∏ i : Fin n, (2 ^ n - 2 ^ i.val : ℕ) := by
  let e : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) ≃* BinaryLinearGroup n :=
    Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (V n))
  rw [← Nat.card_congr e.toEquiv, Matrix.card_GL_field, ZMod.card]

theorem card_five : Nat.card (BinaryLinearGroup 5) = 9999360 := by
  rw [card_linear]
  decide

variable {k m : ℕ}

noncomputable def join (k m : ℕ) : (V k × V m) ≃ₗ[ZMod 2] V (k + m) where
  toEquiv := Fin.appendEquiv k m
  map_add' := by
    intro x y
    funext i
    change Fin.append (x.1 + y.1) (x.2 + y.2) i =
      Fin.append x.1 x.2 i + Fin.append y.1 y.2 i
    cases i using Fin.addCases <;> simp
  map_smul' := by
    intro a x
    funext i
    change Fin.append (a • x.1) (a • x.2) i = a • Fin.append x.1 x.2 i
    cases i using Fin.addCases <;> simp

theorem join_mem (x : V k × V m) :
    join k m x ∈ coordinateVectors (k + m) k ↔ x.2 = 0 := by
  simp only [coordinateVectors, Finset.mem_filter, Finset.mem_univ, true_and]
  change (∀ i : Fin (k + m), k ≤ i.val → Fin.append x.1 x.2 i = 0) ↔ _
  constructor
  · intro h
    funext i
    simpa using h (Fin.natAdd k i) (by simp)
  · intro h i
    cases i using Fin.addCases with
    | left i => simp [not_le.mpr i.isLt]
    | right i => simp [h]

abbrev Parameters (k m : ℕ) :=
  BinaryLinearGroup k × BinaryLinearGroup m × (V m →ₗ[ZMod 2] V k)

noncomputable def triangular (t : Parameters k m) : (V k × V m) ≃ₗ[ZMod 2] (V k × V m) where
  toFun x := (t.1 x.1 + t.2.2 x.2, t.2.1 x.2)
  invFun y := (t.1.symm (y.1 - t.2.2 (t.2.1.symm y.2)), t.2.1.symm y.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp [add_add_add_comm]
  map_smul' a x := by simp [smul_add]

noncomputable def toStabilizer (t : Parameters k m) : ↥(coordinateStabilizer (k + m) k) :=
  ⟨((join k m).symm.trans (triangular t)).trans (join k m), by
    apply MulAction.mem_stabilizer_finset.mpr
    intro x
    obtain ⟨y, rfl⟩ := (join k m).surjective x
    change join k m (triangular t ((join k m).symm (join k m y))) ∈ _ ↔ _
    rw [LinearEquiv.symm_apply_apply, join_mem, join_mem]
    exact map_eq_zero_iff _ t.2.1.injective⟩

theorem toStabilizer_apply (t : Parameters k m) (x : V k × V m) :
    (toStabilizer t).val (join k m x) = join k m (t.1 x.1 + t.2.2 x.2, t.2.1 x.2) := by
  change join k m (triangular t ((join k m).symm (join k m x))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem toStabilizer_injective : Function.Injective (toStabilizer (k := k) (m := m)) := by
  intro s t h
  have eq (x : V k) (y : V m) :
      (s.1 x + s.2.2 y, s.2.1 y) = (t.1 x + t.2.2 y, t.2.1 y) := by
    apply (join k m).injective
    rw [← toStabilizer_apply s (x,y), ← toStabilizer_apply t (x,y), h]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply LinearEquiv.ext
    intro x
    simpa using congrArg Prod.fst (eq x 0)
  · apply LinearEquiv.ext
    intro y
    exact congrArg Prod.snd (eq 0 y)
  · apply LinearMap.ext
    intro y
    simpa using congrArg Prod.fst (eq 0 y)

noncomputable def blocks (g : ↥(coordinateStabilizer (k + m) k)) : Parameters k m := by
  let f := ((join k m).trans g.val).trans (join k m).symm
  have preserve (x : V k × V m) : (f x).2 = 0 ↔ x.2 = 0 := by
    rw [← join_mem, ← join_mem x]
    change join k m ((join k m).symm (g.val (join k m x))) ∈ _ ↔ _
    rw [LinearEquiv.apply_symm_apply]
    exact MulAction.mem_stabilizer_finset.mp g.property (join k m x)
  let a := (LinearMap.fst (ZMod 2) (V k) (V m)).comp
    (f.toLinearMap.comp (LinearMap.inl (ZMod 2) (V k) (V m)))
  let d := (LinearMap.snd (ZMod 2) (V k) (V m)).comp
    (f.toLinearMap.comp (LinearMap.inr (ZMod 2) (V k) (V m)))
  let b := (LinearMap.fst (ZMod 2) (V k) (V m)).comp
    (f.toLinearMap.comp (LinearMap.inr (ZMod 2) (V k) (V m)))
  have ha : Function.Injective a := by
    intro x y h
    have hxy : f (x, 0) = f (y, 0) :=
      Prod.ext h (((preserve (x, 0)).mpr rfl).trans ((preserve (y, 0)).mpr rfl).symm)
    exact congrArg Prod.fst (f.injective hxy)
  have hd : Function.Injective d := by
    rw [injective_iff_map_eq_zero]
    intro y h
    exact (preserve (0, y)).mp h
  exact (LinearEquiv.ofInjectiveEndo a ha, LinearEquiv.ofInjectiveEndo d hd, b)

theorem toStabilizer_blocks (g : ↥(coordinateStabilizer (k + m) k)) :
    toStabilizer (blocks g) = g := by
  let f := ((join k m).trans g.val).trans (join k m).symm
  have hf (x : V k) : (f (x, 0)).2 = 0 := by
    rw [← join_mem]
    change join k m ((join k m).symm (g.val (join k m (x, 0)))) ∈ _
    rw [LinearEquiv.apply_symm_apply]
    exact (MulAction.mem_stabilizer_finset.mp g.property _).mpr ((join_mem (x, 0)).mpr rfl)
  apply Subtype.ext
  apply LinearEquiv.ext
  intro z
  obtain ⟨⟨x,y⟩, rfl⟩ := (join k m).surjective z
  rw [toStabilizer_apply, ← LinearEquiv.eq_symm_apply]
  change ((f (x, 0)).1 + (f (0, y)).1, (f (0, y)).2) = f (x, y)
  have h : f (x, y) = f (x, 0) + f (0, y) := by rw [← map_add]; simp
  rw [h]
  exact Prod.ext rfl (by simp [hf])

theorem card_parabolic (k m : ℕ) :
    Nat.card ↥(coordinateStabilizer (k + m) k) =
      Nat.card (BinaryLinearGroup k) * (Nat.card (BinaryLinearGroup m) * 2 ^ (m * k)) := by
  have hs : Function.Surjective (toStabilizer (k := k) (m := m)) :=
    fun g => ⟨blocks g, toStabilizer_blocks g⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨toStabilizer_injective, hs⟩)]
  unfold Parameters V
  rw [Nat.card_prod, Nat.card_prod, Module.natCard_eq_pow_finrank (K := ZMod 2)
    (V := (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)), Module.finrank_linearMap]
  simp [Nat.card_eq_fintype_card, ZMod.card]

theorem card_first : Nat.card ↥(coordinateStabilizer 5 1) = 322560 := by
  change Nat.card ↥(coordinateStabilizer (1 + 4) 1) = _
  rw [card_parabolic, card_linear, card_linear]
  decide

theorem card_second : Nat.card ↥(coordinateStabilizer 5 2) = 64512 := by
  change Nat.card ↥(coordinateStabilizer (2 + 3) 2) = _
  rw [card_parabolic, card_linear, card_linear]
  decide

end JankoIntersection

namespace JankoIntersection

open MulAction Subgroup

theorem card_space : Nat.card (V 5) = 32 := by
  simp [V, Nat.card_eq_fintype_card, ZMod.card]

theorem fixed_size {p : ℕ} [Fact p.Prime] (P : Subgroup (BinaryLinearGroup 5))
    (hp : IsPGroup p P) (hd : p ∣ Nat.card P) :
    let n := Nat.card ↥(fixedPoints P (V 5))
    n ∣ 32 ∧ n < 32 ∧ 32 % p = n % p := by
  let W : AddSubgroup (V 5) :=
    { carrier := fixedPoints P (V 5)
      zero_mem' := fun g => map_zero g.val
      add_mem' := by
        intro x y hx hy g
        exact (map_add g.val x y).trans (congrArg₂ (· + ·) (hx g) (hy g))
      neg_mem' := by
        intro x hx g
        exact (map_neg g.val x).trans (congrArg Neg.neg (hx g)) }
  have dv := W.card_addSubgroup_dvd_card
  rw [card_space] at dv
  have hc := hp.card_modEq_card_fixedPoints (V 5)
  rw [card_space] at hc
  refine ⟨dv, ?_, hc⟩
  by_contra! hn
  rw [← card_space] at hn
  have hb := (@Subtype.val_injective _ (fixedPoints P (V 5))).bijective_of_nat_card_le hn
  have hP : P = ⊥ := by
    apply (eq_bot_iff_forall P).mpr
    intro x hx
    apply LinearEquiv.ext
    intro v
    obtain ⟨⟨w, hw⟩, rfl⟩ := hb.2 v
    exact hw ⟨x,hx⟩
  rw [hP, card_bot] at hd
  exact (Fact.out : p.Prime).not_dvd_one hd

theorem fixed_seven (P : Subgroup (BinaryLinearGroup 5))
    (hp : IsPGroup 7 P) (hd : 7 ∣ Nat.card P) :
    Nat.card ↥(fixedPoints P (V 5)) = 4 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨ha,hb,hc⟩ := fixed_size P hp hd
  generalize Nat.card ↥(fixedPoints P (V 5)) = n at *
  interval_cases n <;> first | rfl | contradiction

theorem fixed_five (P : Subgroup (BinaryLinearGroup 5))
    (hp : IsPGroup 5 P) (hd : 5 ∣ Nat.card P) :
    Nat.card ↥(fixedPoints P (V 5)) = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨ha,hb,hc⟩ := fixed_size P hp hd
  generalize Nat.card ↥(fixedPoints P (V 5)) = n at *
  interval_cases n <;> first | rfl | contradiction

theorem five_not_normalize_seven (P Q : Subgroup (BinaryLinearGroup 5))
    (hp : IsPGroup 7 P) (hd : 7 ∣ Nat.card P)
    (hq : IsPGroup 5 Q) (he : 5 ∣ Nat.card Q) (hn : Q ≤ normalizer P) : False := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let W : SubMulAction Q (V 5) :=
    { carrier := fixedPoints P (V 5)
      smul_mem' := by
        intro q x hx p
        have hc := (mem_normalizer_iff.mp (hn (Q.inv_mem q.property)) p.val).mp p.property
        rw [inv_inv] at hc
        have h := hx (⟨q.val⁻¹ * p.val * q.val, hc⟩ : P)
        change (q.val⁻¹ * p.val * q.val) • x = x at h
        change p.val • q.val • x = q.val • x
        rwa [mul_smul, mul_smul, inv_smul_eq_iff] at h }
  have hw : Nat.card W = 4 := fixed_seven P hp hd
  have hv := fixed_five Q hq he
  let f : ↥(fixedPoints Q W) → ↥(fixedPoints Q (V 5)) :=
    fun x => ⟨x.val.val, fun q => congrArg Subtype.val (x.property q)⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun w : ↥(fixedPoints Q (V 5)) => w.val) h))
  have le := Nat.card_le_card_of_injective f hf
  rw [hv] at le
  have hc := hq.card_modEq_card_fixedPoints W
  rw [hw] at hc
  unfold Nat.ModEq at hc
  omega

theorem no_five_normalizer {G : Type} [Group G] [Finite G]
    (ρ : G →* BinaryLinearGroup 5) (hi : Function.Injective ρ)
    (P : Subgroup G) (hp : IsPGroup 7 P) (hd : 7 ∣ Nat.card P) :
    ¬ 5 ∣ Nat.card ↥(normalizer (P : Set G)) := by
  intro h
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let Q : Sylow 5 (normalizer (P : Set G)) := Classical.arbitrary _
  let N := normalizer (P : Set G)
  let f := ρ.comp N.subtype
  have hf : Function.Injective f := hi.comp N.subtype_injective
  apply five_not_normalize_seven (P.map ρ) (Q.1.map f) (hp.map ρ) _ (Q.2.map f)
  · rw [card_map_of_injective hf]
    exact Q.dvd_card_of_dvd_card h
  · rw [show f = ρ.comp N.subtype from rfl, ← map_map]
    exact (map_mono (show Q.1.map N.subtype ≤ N from by
      rintro _ ⟨y, _, rfl⟩
      exact y.property)).trans (le_normalizer_map ρ)
  · rwa [card_map_of_injective hi]

end JankoIntersection

namespace JankoIntersection

noncomputable def Common (J : Type) [Group J] [Finite J] (k : ℕ) : Prop :=
  ∃ (M L : Subgroup J), IsMathieu24 M ∧ Nonempty (L ≃* BinaryLinearGroup 5) ∧
    ∃ f : ↥(coordinateStabilizer 5 k) →* ↥(M ⊓ L), Function.Injective f

noncomputable def Realized (J : Type) [Group J] [Finite J] (k : ℕ) : Prop :=
  ∃ (M L : Subgroup J), IsMathieu24 M ∧ Nonempty (L ≃* BinaryLinearGroup 5) ∧
    Nonempty (↥(M ⊓ L) ≃* ↥(coordinateStabilizer 5 k))

theorem assemble
    (h : ∃ (J : Type) (group : Group J) (finite : Finite J),
      letI := group
      letI := finite
      IsJanko4 J ∧ Common J 1 ∧ Common J 2)
    (exactness : ∀ (J : Type) [Group J] [Finite J] (k : ℕ),
      k = 1 ∨ k = 2 → Common J k → Realized J k) :
    type_of% @OMA.S_mo_501491.main := by
  obtain ⟨J, group, finite, hJ, h₁, h₂⟩ := h
  have first : Realized J 1 := exactness J 1 (.inl rfl) h₁
  have second : Realized J 2 := exactness J 2 (.inr rfl) h₂
  exact ⟨J, group, finite, hJ, first, second⟩

end JankoIntersection

namespace JankoIntersection
open Subgroup

theorem no_index_five {G : Type} [Group G] [Finite G]
    (ρ : G →* BinaryLinearGroup 5) (hi : Function.Injective ρ)
    (hg : 7 ∣ Nat.card G) (H : Subgroup G) (hh : H.index = 5) : False := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hiN : H.normalCore.index ∣ Nat.factorial 5 := by
    rw [← hh, normalCore_eq_ker, index_ker, index_eq_card, ← Nat.card_perm]
    exact card_subgroup_dvd_card _
  have hN : 7 ∣ Nat.card H.normalCore := by
    rw [← H.normalCore.index_mul_card] at hg
    rcases (show Nat.Prime 7 by decide).dvd_mul.mp hg with h | h
    · exact False.elim ((by decide : ¬7 ∣ Nat.factorial 5) (h.trans hiN))
    · exact h
  let P : Sylow 7 H.normalCore := Classical.arbitrary _
  let A := P.1.map H.normalCore.subtype
  let B := normalizer (A : Set G)
  have hA : 7 ∣ Nat.card A := by
    dsimp only [A]
    rw [card_map_of_injective H.normalCore.subtype_injective]
    exact P.dvd_card_of_dvd_card hN
  have hB : B ⊔ H.normalCore = ⊤ := Sylow.normalizer_sup_eq_top P
  have key : H.normalCore.index ∣ Nat.card B := by
    have eq : H.normalCore.relIndex B = H.normalCore.index := by
      rw [← relIndex_sup_right B H.normalCore, hB, relIndex_top_right]
    rw [← eq]
    exact (H.normalCore.subgroupOf B).index_dvd_card
  have h5 : 5 ∣ Nat.card B := by
    rw [← hh]
    exact (index_dvd_of_le H.normalCore_le).trans key
  exact no_five_normalizer ρ hi A (P.2.map _) hA h5

theorem intersection_dvd {J : Type} [Group J] [Finite J] {M L : Subgroup J}
    (hm : IsMathieu24 M) (e : L ≃* BinaryLinearGroup 5) :
    Nat.card ↥(M ⊓ L) ∣ 322560 := by
  have a : Nat.card ↥(M ⊓ L) ∣ Nat.card M := card_dvd_of_le inf_le_left
  have b : Nat.card ↥(M ⊓ L) ∣ Nat.card L := card_dvd_of_le inf_le_right
  rw [hm.2] at a
  rw [Nat.card_congr e.toEquiv, card_five] at b
  exact (show Nat.gcd 244823040 9999360 = 322560 by decide) ▸ Nat.dvd_gcd a b

theorem exactness (J : Type) [Group J] [Finite J] (k : ℕ)
    (hk : k = 1 ∨ k = 2) (h : Common J k) : Realized J k := by
  obtain ⟨M,L,hm,⟨e⟩,f,hf⟩ := h
  have hd := intersection_dvd hm e
  have hr : Nat.card f.range = Nat.card ↥(coordinateStabilizer 5 k) :=
    Nat.card_range_of_injective hf
  have he : Nat.card ↥(M ⊓ L) = Nat.card ↥(coordinateStabilizer 5 k) := by
    have ha := card_dvd_of_injective f hf
    rcases hk with rfl | rfl
    · rw [card_first] at ha ⊢
      exact Nat.dvd_antisymm hd ha
    · rw [card_second] at ha hr ⊢
      have hi := f.range.index_mul_card
      rw [hr] at hi
      have d : f.range.index ∣ 5 := by
        rw [← hi, show (322560 : ℕ) = 5 * 64512 by decide] at hd
        exact (Nat.mul_dvd_mul_iff_right (by decide : 0 < 64512)).mp hd
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp d with h1 | h5
      · rw [h1, one_mul] at hi
        exact hi.symm
      · let r : ↥(M ⊓ L) →* L := inclusion inf_le_right
        have ri : Function.Injective r := inclusion_injective inf_le_right
        have h7 : 7 ∣ Nat.card ↥(M ⊓ L) := dvd_trans (by decide : 7 ∣ 64512) ha
        exact False.elim (no_index_five (e.toMonoidHom.comp r) (e.injective.comp ri) h7 f.range h5)
  have hb := (Nat.bijective_iff_injective_and_card f).mpr ⟨hf, he.symm⟩
  exact ⟨M,L,hm,⟨e⟩,⟨(MulEquiv.ofBijective f hb).symm⟩⟩

noncomputable def Simultaneous : Prop :=
  ∃ (J : Type) (group : Group J) (finite : Finite J),
      letI := group
      letI := finite
      IsJanko4 J ∧ Common J 1 ∧ Common J 2

theorem reduce_to_embeddings :
    (type_of% @OMA.S_mo_501491.main) ↔ Simultaneous := by
  constructor
  · rintro ⟨J, group, finite, hJ, ⟨M,L,hm,hl,⟨e⟩⟩, ⟨N,K,hn,hk,⟨d⟩⟩⟩
    exact ⟨J, group, finite, hJ, ⟨M,L,hm,hl,e.symm.toMonoidHom,e.symm.injective⟩,
      ⟨N,K,hn,hk,d.symm.toMonoidHom,d.symm.injective⟩⟩
  · intro h
    exact assemble h exactness

end JankoIntersection

namespace JankoIntersection

open Equiv Equiv.Perm Subgroup

abbrev FivePerm := Equiv.Perm (Fin 5)

theorem threeCycle {x : FivePerm} (hx : orderOf x = 3) : x.IsThreeCycle := by
  have h : x.IsCycle :=
    Equiv.Perm.isCycle_of_prime_order' (by rw [hx]; decide) (by rw [hx]; decide)
  exact card_support_eq_three_iff.mp (h.orderOf.symm.trans hx)

theorem even_centralizer {x : FivePerm} (hx : orderOf x = 3) :
    centralizer {x} ⊓ alternatingGroup (Fin 5) = zpowers x := by
  have cy := threeCycle hx
  let T := centralizer ({x} : Set FivePerm)
  let A := alternatingGroup (Fin 5)
  have ht : Nat.card T = 6 := by
    unfold T
    rw [Equiv.Perm.nat_card_centralizer, cy.cycleType]
    decide
  have hproper : ¬ T ≤ A := by
    intro h
    have hc := Equiv.Perm.card_le_of_centralizer_le_alternating h
    rw [cy.cycleType] at hc
    exact (by decide : ¬ Fintype.card (Fin 5) ≤ ({3} : Multiset ℕ).sum + 1) hc
  have le : zpowers x ≤ T ⊓ A :=
    zpowers_le.mpr ⟨mem_centralizer_singleton_iff.mpr rfl, cy.mem_alternatingGroup⟩
  symm
  apply eq_of_le_of_card_ge le
  have hlt : Nat.card ↥(T ⊓ A) < Nat.card T := by
    by_contra! hn
    have he : T ⊓ A = T := eq_of_le_of_card_ge inf_le_left hn
    exact hproper (inf_eq_left.mp he)
  have hd : Nat.card ↥(T ⊓ A) ∣ Nat.card T := card_dvd_of_le inf_le_left
  rw [ht] at hlt hd
  rw [Nat.card_zpowers, hx]
  have bound : ∀ n : ℕ, n < 6 → n ∣ 6 → n ≤ 3 := by
    intro n hn
    interval_cases n <;> decide
  exact bound _ hlt hd

theorem conjugate_prime {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hn : ¬ p * p ∣ Nat.card G) (x y : G) (hx : orderOf x = p) (hy : orderOf y = p) :
    ∃ g : G, g * x * g⁻¹ ∈ zpowers y := by
  have syl (a : G) (ha : orderOf a = p) : ∃ P : Sylow p G, P.1 = zpowers a := by
    have hc := (Nat.card_zpowers a).trans ha
    have ha' : IsPGroup p (zpowers a) := IsPGroup.of_card (n := 1) (by simpa using hc)
    have hnd : ¬ p ∣ (zpowers a).index := by
      intro h
      apply hn
      rw [← (zpowers a).card_mul_index, hc]
      exact Nat.mul_dvd_mul_left p h
    exact ⟨ha'.toSylow hnd, rfl⟩
  obtain ⟨P,hP⟩ := syl x hx
  obtain ⟨Q,hQ⟩ := syl y hy
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G P Q
  refine ⟨g, ?_⟩
  rw [← hQ, ← hg, Sylow.coe_subgroup_smul, hP]
  exact smul_mem_pointwise_smul x (MulAut.conj g) _ (mem_zpowers x)

theorem conjugate_inside (H : Subgroup FivePerm) {x y : FivePerm}
    (mx : x ∈ H) (my : y ∈ H) (hx : orderOf x = 3) (hy : orderOf y = 3) :
    ∃ g ∈ H, g * x * g⁻¹ ∈ zpowers y := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hn : ¬ 3 * 3 ∣ Nat.card H := by
    intro h
    have hd := h.trans H.card_subgroup_dvd_card
    rw [Nat.card_perm, Nat.card_fin] at hd
    exact (by decide : ¬3 * 3 ∣ Nat.factorial 5) hd
  have hx' : orderOf (⟨x,mx⟩ : H) = 3 := (Subgroup.orderOf_coe _).symm.trans hx
  have hy' : orderOf (⟨y,my⟩ : H) = 3 := (Subgroup.orderOf_coe _).symm.trans hy
  obtain ⟨g,hg⟩ := conjugate_prime hn _ _ hx' hy'
  have hle : zpowers (⟨y,my⟩ : H) ≤ (zpowers y).comap H.subtype :=
    zpowers_le.mpr (mem_zpowers y)
  exact ⟨g.val, g.property, hle hg⟩

theorem invert_powers {G : Type} [Group G] {t y z : G}
    (h : t * y * t⁻¹ = y⁻¹) (hz : z ∈ zpowers y) : t * z * t⁻¹ = z⁻¹ := by
  obtain ⟨n,rfl⟩ := hz
  change MulAut.conj t (y ^ n) = _
  rw [map_zpow, MulAut.conj_apply, h, inv_zpow]

theorem align_rotations {x y t : FivePerm} (hx : orderOf x = 3) (hy : orderOf y = 3)
    (tx : t * x * t⁻¹ = x⁻¹) (ty : t * y * t⁻¹ = y⁻¹) :
    ∃ g ∈ closure ({x,y} : Set FivePerm),
      g * x * g⁻¹ ∈ zpowers y ∧ g * t * g⁻¹ * t⁻¹ ∈ zpowers y := by
  obtain ⟨g,hg,hz⟩ := conjugate_inside (closure {x,y})
    (subset_closure (by simp : x ∈ ({x,y} : Set FivePerm)))
    (subset_closure (by simp : y ∈ ({x,y} : Set FivePerm))) hx hy
  refine ⟨g,hg,hz,?_⟩
  let z := g * x * g⁻¹
  let u := g * t * g⁻¹
  have hu : u * z * u⁻¹ = z⁻¹ := by
    change (MulAut.conj g t) * (MulAut.conj g x) * (MulAut.conj g t)⁻¹ = (MulAut.conj g x)⁻¹
    rw [← map_inv, ← map_mul, ← map_mul, tx, map_inv]
  have ht : t * z * t⁻¹ = z⁻¹ := invert_powers ty hz
  have ho : orderOf z = 3 :=
    (orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x).trans hx
  apply (zpowers_le.mpr hz : zpowers z ≤ zpowers y)
  rw [← even_centralizer ho]
  refine ⟨mem_centralizer_singleton_iff.mpr ?_, mem_alternatingGroup.mpr ?_⟩
  · change u * t⁻¹ * z = z * (u * t⁻¹)
    have hu' : u * z⁻¹ * u⁻¹ = z := by simpa [mul_assoc] using congrArg Inv.inv hu
    have ht' : t⁻¹ * z * t = z⁻¹ := by
      have h : t * z⁻¹ * t⁻¹ = z := by simpa [mul_assoc] using congrArg Inv.inv ht
      calc
        _ = t⁻¹ * (t * z⁻¹ * t⁻¹) * t := by rw [h]
        _ = z⁻¹ := by group
    apply mul_right_cancel (b := (u * t⁻¹)⁻¹)
    rw [mul_assoc z, mul_inv_cancel, mul_one]
    calc
      _ = u * (t⁻¹ * z * t) * u⁻¹ := by group
      _ = z := by rw [ht',hu']
  · rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    exact mul_inv_eq_one.mpr (by simp [mul_comm (sign g) (sign t), mul_assoc])

end JankoIntersection

namespace JankoIntersection

open Subgroup

theorem lift_rotation {C : Type} [Group C] (π : C →* FivePerm) (B : Subgroup C)
    (hB : π.ker ≤ B) {x z : C} (hx : x ∈ B) (hz : π z ∈ zpowers (π x)) : z ∈ B := by
  obtain ⟨n, hn⟩ := hz
  change π x ^ n = π z at hn
  have h : z * (x ^ n)⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hn, mul_inv_cancel]
  simpa using B.mul_mem (hB h) (B.zpow_mem hx n)

theorem lift_alignment {C : Type} [Group C] (π : C →* FivePerm)
    (B N : Subgroup C) (hB : π.ker ≤ B) {x y t : C}
    (mx : x ∈ B) (mt : t ∈ B) (nx : x ∈ N) (ny : y ∈ N)
    (hx : orderOf (π x) = 3) (hy : orderOf (π y) = 3)
    (tx : π t * π x * (π t)⁻¹ = (π x)⁻¹)
    (ty : π t * π y * (π t)⁻¹ = (π y)⁻¹) :
    ∃ g ∈ N, g * y * g⁻¹ ∈ B ∧ g * t * g⁻¹ ∈ B := by
  obtain ⟨w,hw,hy',ht'⟩ := align_rotations hy hx ty tx
  have hle : closure ({π y,π x} : Set FivePerm) ≤ N.map π := by
    rw [closure_le]
    rintro z (rfl | hz)
    · exact ⟨y,ny,rfl⟩
    · exact ⟨x,nx,hz.symm⟩
  obtain ⟨g,hg,rfl⟩ := hle hw
  refine ⟨g,hg,lift_rotation π B hB mx ?_,?_⟩
  · simpa only [map_mul, map_inv] using hy'
  · have hc : g * t * g⁻¹ * t⁻¹ ∈ B := lift_rotation π B hB mx (by
      simpa only [map_mul, map_inv] using ht')
    simpa using B.mul_mem hc mt

theorem move_plane {J C : Type} [Group J] [Group C]
    (M D : Subgroup J) (ι : C →* J) (π : C →* FivePerm)
    (hD : D ≤ M) (hk : π.ker ≤ M.comap ι) {x y t : C}
    (mx : ι x ∈ M) (mt : ι t ∈ M)
    (nx : ι x ∈ normalizer D) (ny : ι y ∈ normalizer D)
    (hx : orderOf (π x) = 3) (hy : orderOf (π y) = 3)
    (tx : π t * π x * (π t)⁻¹ = (π x)⁻¹)
    (ty : π t * π y * (π t)⁻¹ = (π y)⁻¹) :
    ∃ g : J, D ⊔ closure ({ι y,ι t} : Set J) ≤ M.comap (MulAut.conj g).toMonoidHom := by
  obtain ⟨g,hg,hy',ht'⟩ := lift_alignment π (M.comap ι)
    ((normalizer (D : Set J)).comap ι) hk mx mt nx ny hx hy tx ty
  refine ⟨ι g, sup_le ?_ ?_⟩
  · intro d hd
    exact hD ((mem_normalizer_iff.mp (show ι g ∈ normalizer D from hg) d).mp hd)
  · rw [closure_le]
    change ι (g * y * g⁻¹) ∈ M at hy'
    change ι (g * t * g⁻¹) ∈ M at ht'
    simp only [map_mul, map_inv] at hy' ht'
    rintro z (rfl | hz)
    · exact hy'
    · rw [Set.mem_singleton_iff.mp hz]
      exact ht'

theorem mathieu_comap {J : Type} [Group J] [Finite J] (M : Subgroup J)
    (hM : IsMathieu24 M) (g : J) :
    IsMathieu24 (M.comap (MulAut.conj g).toMonoidHom) := by
  let e := MulAut.conj g
  let f : ↥(M.comap e.toMonoidHom) →* M :=
    { toFun a := ⟨e a.val, a.property⟩
      map_one' := Subtype.ext (map_one e)
      map_mul' a b := Subtype.ext (map_mul e _ _) }
  have hf : Function.Bijective f := by
    constructor
    · exact fun a b h => Subtype.ext (e.injective (congrArg (fun m : M => m.val) h))
    · intro m
      refine ⟨⟨e.symm m.val, ?_⟩, Subtype.ext (e.apply_symm_apply m.val)⟩
      change e (e.symm m.val) ∈ M
      rw [e.apply_symm_apply]
      exact m.property
  have : IsSimpleGroup M := hM.1
  exact ⟨MulEquiv.isSimpleGroup (MulEquiv.ofBijective f hf),
    (Nat.card_eq_of_bijective f hf).trans hM.2⟩

theorem common_of_contained {J : Type} [Group J] [Finite J]
    {M L P : Subgroup J} {k : ℕ}
    (hm : IsMathieu24 M) (e : L ≃* BinaryLinearGroup 5)
    (d : P ≃* ↥(coordinateStabilizer 5 k)) (hM : P ≤ M) (hL : P ≤ L) : Common J k := by
  let i : P →* ↥(M ⊓ L) := inclusion (le_inf hM hL)
  exact ⟨M,L,hm,⟨e⟩,i.comp d.symm.toMonoidHom,
    (inclusion_injective (le_inf hM hL)).comp d.symm.injective⟩

end JankoIntersection

namespace JankoIntersection

open MulAction Subgroup

theorem twice (a : ZMod 2) : a + a = 0 := by
  have aux : ∀ b : ZMod 2, b + b = 0 := by decide
  exact aux a

noncomputable def rotate : BinaryLinearGroup 2 where
  toFun x := ![x 1, x 0 + x 1]
  invFun x := ![x 0 + x 1, x 0]
  left_inv x := by
    funext i
    fin_cases i <;> simp [add_left_comm (x 1) (x 0), twice]
  right_inv x := by
    funext i
    fin_cases i <;> simp [add_comm (x 0) (x 1), add_assoc, twice]
  map_add' x y := by
    funext i
    fin_cases i <;> simp [add_add_add_comm]
  map_smul' a x := by
    funext i
    fin_cases i <;> simp [mul_add]

noncomputable def reflect : BinaryLinearGroup 2 where
  toFun x := ![x 0 + x 1, x 1]
  invFun x := ![x 0 + x 1, x 1]
  left_inv x := by funext i; fin_cases i <;> simp [add_assoc, twice]
  right_inv x := by funext i; fin_cases i <;> simp [add_assoc, twice]
  map_add' x y := by funext i; fin_cases i <;> simp [add_add_add_comm]
  map_smul' a x := by funext i; fin_cases i <;> simp [mul_add]

theorem rotate_order : orderOf rotate = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply orderOf_eq_prime
  · apply LinearEquiv.ext
    intro v
    have h : ∀ x : V 2, rotate (rotate (rotate x)) = x := by decide
    exact h v
  · intro h
    have e := congrArg (fun g : BinaryLinearGroup 2 => g ![1,0] 0) h
    exact (by decide : (0 : ZMod 2) ≠ 1) e

theorem reflect_order : orderOf reflect = 2 := by
  apply orderOf_eq_prime
  · apply LinearEquiv.ext
    intro v
    exact reflect.symm_apply_apply v
  · intro h
    have e := congrArg (fun g : BinaryLinearGroup 2 => g ![0,1] 0) h
    exact (by decide : (1 : ZMod 2) ≠ 0) e

theorem reflect_rotate : reflect * rotate * reflect⁻¹ = rotate⁻¹ := by
  apply LinearEquiv.ext
  intro v
  have h : ∀ x : V 2, reflect (rotate (reflect x)) = rotate.symm x := by decide
  exact h v

theorem generate_two (H : Subgroup (BinaryLinearGroup 2)) (hr : rotate ∈ H)
    (ht : reflect ∈ H) : H = ⊤ := by
  have : Finite (BinaryLinearGroup 2) := Nat.finite_of_card_ne_zero (by rw [card_linear]; decide)
  have a : Nat.card ↥(zpowers rotate) ∣ Nat.card H := card_dvd_of_le (zpowers_le.mpr hr)
  have b : Nat.card ↥(zpowers reflect) ∣ Nat.card H := card_dvd_of_le (zpowers_le.mpr ht)
  rw [Nat.card_zpowers, rotate_order] at a
  rw [Nat.card_zpowers, reflect_order] at b
  apply eq_of_le_of_card_ge le_top
  rw [card_top, card_linear]
  have h : 3 * 2 ∣ Nat.card H := (by decide : Nat.Coprime 3 2).mul_dvd_of_dvd_of_dvd a b
  exact (show (∏ i : Fin 2, (2 ^ 2 - 2 ^ i.val : ℕ)) = 3 * 2 by decide).le.trans
    (Nat.le_of_dvd Nat.card_pos h)

noncomputable def diagonal : BinaryLinearGroup 2 →* BinaryLinearGroup 5 where
  toFun a := (toStabilizer (k := 2) (m := 3) (a, 1, 0)).val
  map_one' := by
    apply LinearEquiv.ext
    intro z
    obtain ⟨⟨u,v⟩,rfl⟩ := (join 2 3).surjective z
    rw [toStabilizer_apply]; simp
  map_mul' a b := by
    apply LinearEquiv.ext
    intro z
    obtain ⟨⟨u,v⟩,rfl⟩ := (join 2 3).surjective z
    rw [LinearEquiv.mul_apply, toStabilizer_apply, toStabilizer_apply, toStabilizer_apply]
    simp

theorem diagonal_apply (a : BinaryLinearGroup 2) (u : V 2) (v : V 3) :
    diagonal a (join 2 3 (u,v)) = join 2 3 (a u,v) := by
  change (toStabilizer (k := 2) (m := 3) (a, 1, 0)).val _ = _
  rw [toStabilizer_apply]
  simp

theorem diagonal_injective : Function.Injective diagonal := by
  intro a b h
  apply LinearEquiv.ext
  intro u
  have he := congrArg (fun g : BinaryLinearGroup 5 => g (join 2 3 (u,0))) h
  simp only [diagonal_apply] at he
  exact congrArg Prod.fst ((join 2 3).injective he)

noncomputable def fixedPlane : Subgroup (BinaryLinearGroup 5) :=
  fixingSubgroup (BinaryLinearGroup 5) (coordinateVectors 5 2 : Set (V 5))

theorem fixedPlane_iff {g : BinaryLinearGroup 5} :
    g ∈ fixedPlane ↔ ∀ u : V 2, g (join 2 3 (u,0)) = join 2 3 (u,0) := by
  rw [fixedPlane, mem_fixingSubgroup_iff]
  constructor
  · intro h u
    exact h _ ((join_mem (k := 2) (m := 3) (u,0)).mpr rfl)
  · intro h z hz
    obtain ⟨⟨u,v⟩,rfl⟩ := (join 2 3).surjective z
    have hv : v = 0 := (join_mem (u,v)).mp hz
    subst v
    exact h u

theorem join_mem_one (u : V 2) (v : V 3) :
    join 2 3 (u,v) ∈ coordinateVectors 5 1 ↔ u 1 = 0 ∧ v = 0 := by
  have h2 : join 2 3 (u,v) ∈ coordinateVectors 5 2 ↔ v = 0 := join_mem (u,v)
  simp only [coordinateVectors, Finset.mem_filter, Finset.mem_univ, true_and] at h2 ⊢
  constructor
  · intro h
    exact ⟨h 1 (by decide), h2.mp (fun i hi => h i (by omega))⟩
  · rintro ⟨hu,hv⟩ i hi
    by_cases hi' : 2 ≤ i.val
    · exact h2.mpr hv i hi'
    have he : i = 1 := Fin.ext (by simp; omega)
    subst i
    exact hu

theorem fixedPlane_le : fixedPlane ≤ coordinateStabilizer 5 1 := by
  intro g hg
  have h (v : V 5) (hv : v ∈ coordinateVectors 5 1) : g v = v := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (join 2 3).surjective v
    rw [(join_mem_one x y).mp hv |>.2]
    exact (fixedPlane_iff.mp hg) x
  apply mem_stabilizer_finset.mpr
  intro v
  change g v ∈ _ ↔ _
  constructor
  · intro hv
    have he := g.injective (h (g v) hv)
    rwa [he] at hv
  · intro hv
    rwa [h v hv]

theorem reflection_mem_point : diagonal reflect ∈ coordinateStabilizer 5 1 := by
  apply mem_stabilizer_finset.mpr
  intro z
  obtain ⟨⟨u,v⟩,rfl⟩ := (join 2 3).surjective z
  rw [LinearEquiv.smul_def, diagonal_apply, join_mem_one, join_mem_one]
  rfl

theorem rotate_normalizes : diagonal rotate ∈ normalizer fixedPlane := by
  rw [mem_normalizer_iff]
  intro h
  rw [fixedPlane_iff, fixedPlane_iff]
  constructor
  · intro hh u
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, ← map_inv, diagonal_apply, hh,
      diagonal_apply]
    simp
  · intro hh u
    specialize hh (rotate u)
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, ← map_inv, diagonal_apply,
      show rotate⁻¹ (rotate u) = u from rotate.symm_apply_apply u] at hh
    exact (diagonal rotate).injective (hh.trans (diagonal_apply rotate u 0).symm)

theorem generated_plane (B : Subgroup (BinaryLinearGroup 5))
    (hd : fixedPlane ≤ B) (hr : diagonal rotate ∈ B) (ht : diagonal reflect ∈ B) :
    coordinateStabilizer 5 2 ≤ B := by
  have hdg : ∀ a, diagonal a ∈ B := by
    intro a
    change a ∈ B.comap diagonal
    rw [generate_two (B.comap diagonal) hr ht]
    exact mem_top a
  intro g hg
  let q : ↥(coordinateStabilizer (2 + 3) 2) := ⟨g,hg⟩
  let a := (blocks q).1
  have he (u : V 2) : g (join 2 3 (u,0)) = join 2 3 (a u,0) := by
    change q.val _ = _
    conv => lhs; rw [← toStabilizer_blocks q]
    rw [toStabilizer_apply]
    simp [a]
  have h : (diagonal a)⁻¹ * g ∈ fixedPlane := by
    rw [fixedPlane_iff]
    intro u
    rw [LinearEquiv.mul_apply, he, ← diagonal_apply]; simp
  simpa using B.mul_mem (hdg a) (hd h)

end JankoIntersection

namespace JankoIntersection

open Subgroup

theorem conjugator {J : Type} [Group J] (x y t : J)
    (hx : x ^ 3 = 1) (hy : y ^ 3 = 1) (hxy : (x * y) ^ 2 = 1)
    (tx : t * x * t⁻¹ = x⁻¹) (ty : t * y * t⁻¹ = y⁻¹) :
    let g := y * x⁻¹
    g * y * g⁻¹ = x⁻¹ ∧ g * t * g⁻¹ = x⁻¹ * t := by
  have red (a : J) (ha : a ^ 3 = 1) : a * a = a⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← sq, ← pow_succ, ha]
  have red' (a : J) (ha : a ^ 3 = 1) : a⁻¹ * a⁻¹ = a := by
    rw [← mul_inv_rev, red a ha, inv_inv]
  have h1 : y * x * y = x⁻¹ := by
    apply mul_left_cancel (a := x)
    rw [mul_inv_cancel, ← hxy, sq]
    group
  have h2 : x * y * x = y⁻¹ := by
    apply mul_right_cancel (b := y)
    rw [inv_mul_cancel, ← hxy, sq]
    group
  dsimp only
  constructor
  · calc
      y * x⁻¹ * y * (y * x⁻¹)⁻¹ = y * x⁻¹ * y * x * y⁻¹ := by group
      _ = y * x * (x * y * x) * y⁻¹ := by rw [← red x hx]; group
      _ = y * x * y := by rw [h2, mul_assoc (y * x), red' y hy]
      _ = x⁻¹ := h1
  · calc
      y * x⁻¹ * t * (y * x⁻¹)⁻¹ =
          y * x⁻¹ * (t * x * t⁻¹) * (t * y * t⁻¹)⁻¹ * t := by group
      _ = y * x * y * t := by rw [tx, ty, inv_inv, mul_assoc y, red' x hx]
      _ = x⁻¹ * t := by rw [h1]

theorem common_of_map {J : Type} [Group J] [Finite J] {M : Subgroup J}
    (hm : IsMathieu24 M) (e : BinaryLinearGroup 5 →* J) (hi : Function.Injective e)
    {k : ℕ} (h : coordinateStabilizer 5 k ≤ M.comap e) : Common J k := by
  exact common_of_contained hm (MonoidHom.ofInjective hi).symm
    ((coordinateStabilizer 5 k).equivMapOfInjective e hi).symm
    (map_le_iff_le_comap.mpr h) (map_le_range e _)

theorem from_local_configuration {J : Type} [Group J] [Finite J]
    (hJ : IsJanko4 J) (M : Subgroup J) (hm : IsMathieu24 M)
    (e : BinaryLinearGroup 5 →* J) (hi : Function.Injective e)
    (hp : coordinateStabilizer 5 1 ≤ M.comap e)
    (x : J) (mx : x ∈ M) (nx : x ∈ normalizer (fixedPlane.map e))
    (hx : x ^ 3 = 1)
    (tx : e (diagonal reflect) * x * (e (diagonal reflect))⁻¹ = x⁻¹)
    (hxy : (x * e (diagonal rotate)) ^ 2 = 1) :
    type_of% @OMA.S_mo_501491.main := by
  let y := e (diagonal rotate)
  let t := e (diagonal reflect)
  let g := y * x⁻¹
  let D := fixedPlane.map e
  let N := M.comap (MulAut.conj g).toMonoidHom
  have hd : D ≤ M := map_le_iff_le_comap.mpr (fixedPlane_le.trans hp)
  have mt : t ∈ M := hp reflection_mem_point
  have ny : y ∈ normalizer D := le_normalizer_map e ⟨diagonal rotate, rotate_normalizes, rfl⟩
  have ng : g ∈ normalizer D := (normalizer (D : Set J)).mul_mem ny ((normalizer (D : Set J)).inv_mem nx)
  have hy : y ^ 3 = 1 := by
    have h := pow_orderOf_eq_one rotate
    rw [rotate_order] at h
    dsimp [y]
    rw [← map_pow, ← map_pow, h, map_one, map_one]
  have ty : t * y * t⁻¹ = y⁻¹ := by
    have h := congrArg (fun z => e (diagonal z)) reflect_rotate
    simpa only [map_mul, map_inv] using h
  obtain ⟨gy,gt⟩ := conjugator x y t hx hy hxy tx ty
  have hn : coordinateStabilizer 5 2 ≤ N.comap e := by
    apply generated_plane
    · intro d hd'
      exact hd ((mem_normalizer_iff.mp ng (e d)).mp ⟨d,hd',rfl⟩)
    · change g * y * g⁻¹ ∈ M
      rw [show g * y * g⁻¹ = x⁻¹ from gy]
      exact M.inv_mem mx
    · change g * t * g⁻¹ ∈ M
      rw [show g * t * g⁻¹ = x⁻¹ * t from gt]
      exact M.mul_mem (M.inv_mem mx) mt
  exact reduce_to_embeddings.mpr ⟨J, inferInstance, inferInstance, hJ,
    common_of_map hm e hi hp, common_of_map (mathieu_comap M hm g) e hi hn⟩

end JankoIntersection



namespace JankoIntersection.Bin

noncomputable def stripes : Nat → Nat
  | 0 => 0
  | i+1 => (stripes i <<< 112) + 1

noncomputable def dotRows (a b n : Nat) : Nat :=
  Nat.rec 0 (fun i acc => Nat.xor acc (Nat.mul (Nat.land (Nat.shiftRight a i) (stripes 112))
    (Nat.land (Nat.shiftRight b (Nat.mul 112 i)) (2^112-1)))) n

theorem dotRows_zero (a b : Nat) : dotRows a b 0 = 0 := rfl

theorem dotRows_succ (a b i : Nat) : dotRows a b (i+1) = dotRows a b i ^^^
    (((a >>> i) &&& stripes 112) * ((b >>> (112*i)) &&& (2^112-1))) := rfl

noncomputable def mm (a b : Nat) := dotRows a b 112

abbrev Mat := Matrix (Fin 112) (Fin 112) (ZMod 2)
abbrev GL112 := Matˣ

noncomputable def digit (v : Bool) : ZMod 2 := if v then 1 else 0

noncomputable def mat (x : Nat) : Mat := fun i j => digit (x.testBit (112*i.val+j.val))

theorem digit_xor (x y : Bool) : digit (x ^^ y) = digit x + digit y := by
  cases x <;> cases y <;> decide

theorem stripe_succ (i x : Nat) : x &&& stripes (i+1) =
    2^112 * (x / 2^112 &&& stripes i) + x % 2 := by
  have hr : stripes (i+1) = 2^112 * stripes i + 1 := by
    rw [stripes, Nat.shiftLeft_eq, Nat.mul_comm]
  have hd : stripes (i+1) / 2^112 = stripes i := by
    rw [hr, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by decide), Nat.add_zero]
  have hm : stripes (i+1) % 2^112 = 1 := by
    rw [hr, Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide)]
  conv => lhs; rw [← Nat.div_add_mod (x &&& stripes (i+1)) (2^112)]
  rw [Nat.and_div_two_pow, hd, Nat.and_mod_two_pow, hm]
  have h : ∀ a : Nat, a &&& 1 = a % 2 := fun a => Nat.and_two_pow_sub_one_eq_mod a 1
  rw [h, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^112)]

theorem stripe_mul (n x y i j : Nat) (hi : i < n) (hj : j < 112) (hy : y < 2^112) :
    ((x &&& stripes n) * y).testBit (112*i+j) =
      (x.testBit (112*i) && y.testBit j) := by
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    rw [stripe_succ, Nat.add_mul, Nat.mul_assoc]
    have h : x % 2 * y < 2^112 := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]; exact hy
    rw [Nat.testBit_two_pow_mul_add _ h]
    cases i with
    | zero =>
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [hj, h]
    | succ i =>
      rw [if_neg (by omega), show 112*(i+1)+j-112 = 112*i+j by omega,
        ih _ _ (by omega), Nat.testBit_div_two_pow, Nat.mul_succ]

theorem dotRows_spec (n a b i j : Nat) (hi : i < 112) (hj : j < 112) :
    digit ((dotRows a b n).testBit (112*i+j)) =
    ∑ k ∈ Finset.range n, digit (a.testBit (112*i+k)) * digit (b.testBit (112*k+j)) := by
  induction n with
  | zero => simp [dotRows_zero,digit]
  | succ n ih =>
    rw [dotRows_succ, Nat.testBit_xor, digit_xor, Finset.sum_range_succ, ih,
      Nat.and_two_pow_sub_one_eq_mod, stripe_mul _ _ _ _ _ hi hj (Nat.mod_lt _ (by decide)),
      Nat.testBit_shiftRight, Nat.add_comm n, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      decide_eq_true hj, Bool.true_and]
    generalize a.testBit (112*i+n) = u
    generalize b.testBit (112*n+j) = v
    apply congrArg (_ + ·)
    cases u <;> cases v <;> decide

theorem mm_spec (a b : Nat) : mat (mm a b) = mat a * mat b := by
  ext i j
  rw [Matrix.mul_apply]
  unfold mat mm
  rw [dotRows_spec _ _ _ _ _ i.isLt j.isLt, ← Fin.sum_univ_eq_sum_range]

noncomputable def ident : Nat → Nat
  | 0 => 0
  | i+1 => (ident i <<< 113) + 1

noncomputable def eye := ident 112


theorem ident_bit (n k : Nat) : (ident n).testBit k =
    decide (k % 113 = 0 ∧ k < 113*n) := by
  induction n generalizing k with
  | zero => simp [ident]
  | succ n ih =>
    rw [ident, Nat.shiftLeft_eq, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ (by decide)]
    split
    · rw [Bool.eq_iff_iff, Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq]
      omega
    · rw [ih, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      omega

theorem eye_spec : mat eye = 1 := by
  ext i j
  rw [Matrix.one_apply]
  simp only [mat, eye, ident_bit, digit, decide_eq_true_eq]
  have h : (112*i.val+j.val) % 113 = 0 ∧ 112*i.val+j.val < 113*112 ↔ i = j := by
    rw [Fin.ext_iff]
    omega
  simp only [h]

end JankoIntersection.Bin

namespace JankoIntersection.Bin

open Subgroup Matrix

noncomputable def readU (a : Nat) : GL112 := by
  classical
  exact if h : IsUnit (mat a) then h.unit else 1

noncomputable def OK (xs : List Nat) := ∀ a ∈ xs, IsUnit (mat a)

noncomputable def grp (xs : List Nat) : Subgroup GL112 := closure (readU '' {a | a ∈ xs})

theorem valid {a : Nat} (ha : IsUnit (mat a)) : (readU a : Mat) = mat a := by
  unfold readU
  rw [dif_pos ha,IsUnit.unit_spec]

theorem unit_of_inv (a b : Nat) (h : mm a b = eye) : IsUnit (mat a) := by
  have he : mat a * mat b = 1 := by rw [← mm_spec,h,eye_spec]
  exact ⟨⟨mat a,mat b,he,mul_eq_one_comm.mp he⟩,rfl⟩

theorem eye_unit : IsUnit (mat eye) := by rw [eye_spec]; exact isUnit_one

theorem read_eye : readU eye = 1 := Units.ext (by rw [valid eye_unit,eye_spec]; rfl)

theorem read_mul {a b : Nat} (ha : IsUnit (mat a)) (hb : IsUnit (mat b)) :
    readU (mm a b) = readU a * readU b := by
  apply Units.ext
  rw [Units.val_mul,valid ha,valid hb,valid (by rw [mm_spec]; exact ha.mul hb),mm_spec]

theorem isGen {xs : List Nat} {a : Nat} (ha : a ∈ xs) : readU a ∈ grp xs :=
  subset_closure ⟨a,ha,rfl⟩

theorem grp_le {xs : List Nat} {H : Subgroup GL112} :
    grp xs ≤ H ↔ ∀ a ∈ xs, readU a ∈ H := by
  rw [grp,closure_le]
  exact ⟨fun h a ha => h ⟨a,ha,rfl⟩,by rintro h _ ⟨a,ha,rfl⟩; exact h a ha⟩

theorem group_ind {xs : List Nat} {p : GL112 → Prop}
    (base : p 1) (step : ∀ g, p g → ∀ a ∈ xs, p (g * readU a))
    {g : GL112} (hg : g ∈ grp xs) : p g := by
  change g ∈ (Subgroup.closure (readU '' {a | a ∈ xs})).toSubmonoid at hg
  rw [closure_toSubmonoid_of_finite] at hg
  induction hg using Submonoid.closure_induction_right with
  | one => exact base
  | mul_right x _ y hy ih =>
    obtain ⟨a,ha,rfl⟩ := hy
    exact step x ih a ha

abbrev Word := List Nat

noncomputable def word (xs : List Nat) : Word → Nat
  | [] => eye
  | i::is => mm (xs.getD i eye) (word xs is)

theorem get_mem (xs : List Nat) (i : Nat) : xs.getD i eye ∈ xs ∨ xs.getD i eye = eye := by
  by_cases h : i < xs.length
  · left
    simp [List.getD, List.getElem?_eq_getElem h]
  · right
    simp [List.getD, List.getElem?_eq_none (by omega : xs.length ≤ i)]

theorem word_spec {xs : List Nat} (h : OK xs) (w : Word) :
    IsUnit (mat (word xs w)) ∧ readU (word xs w) ∈ grp xs := by
  induction w with
  | nil => exact ⟨eye_unit,by rw [word,read_eye]; exact one_mem _⟩
  | cons i w ih =>
    have h1 : IsUnit (mat (xs.getD i eye)) ∧ readU (xs.getD i eye) ∈ grp xs := by
      rcases get_mem xs i with hi | hi
      · exact ⟨h _ hi,isGen hi⟩
      · rw [hi, read_eye]
        exact ⟨eye_unit, one_mem _⟩
    rw [word,mm_spec,read_mul h1.1 ih.1]
    exact ⟨h1.1.mul ih.1,(grp xs).mul_mem h1.2 ih.2⟩

theorem word_mem {xs : List Nat} (h : OK xs) (w : Word) {a : Nat} (he : word xs w = a) :
    readU a ∈ grp xs := he ▸ (word_spec h w).2

theorem word_list {xs : List Nat} (h : OK xs) (ws : List Word) :
    OK (ws.map (word xs)) ∧ grp (ws.map (word xs)) ≤ grp xs := by
  rw [grp_le]
  constructor <;> intro a ha <;> obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
  · exact (word_spec h w).1
  · exact (word_spec h w).2

noncomputable def atRow (i a : Nat) := (a >>> (112*i)) &&& (2^112-1)

noncomputable def vec (a : Nat) : Fin 112 → ZMod 2 := fun j => digit (a.testBit j.val)

theorem atRow_eq (a : Nat) (i : Fin 112) :
    vec (atRow i.val a) = (mat a).row i := by
  funext j
  simp only [vec, atRow, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true j.isLt, Bool.and_true, Nat.testBit_shiftRight, mat, Matrix.row]

theorem digit_inj : Function.Injective digit := by
  intro a b h
  cases a <;> cases b <;> simp [digit] at h ⊢

theorem atRow_inj (i : Fin 112) {a b : Nat} (h : (mat a).row i = (mat b).row i) :
    atRow i.val a = atRow i.val b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 112
  · rw [← atRow_eq, ← atRow_eq] at h
    exact digit_inj (congrFun h ⟨k,hk⟩)
  · simp only [atRow,Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_false hk,Bool.and_false]

theorem row_mul (A B : Mat) (i : Fin 112) : (A * B).row i = A.row i ᵥ* B := by
  rfl

theorem grp_fix {xs : List Nat} (ho : OK xs) (i : Fin 112)
    (hf : ∀ a ∈ xs, atRow i.val a = atRow i.val eye) :
    ∀ g ∈ grp xs, (g : Mat).row i = (1 : Mat).row i := by
  intro g hg
  apply group_ind (p := fun u => (u : Mat).row i = (1 : Mat).row i) rfl _ hg
  intro x hx a ha
  have he := congrArg vec (hf a ha)
  rw [atRow_eq, atRow_eq, eye_spec] at he
  rw [Units.val_mul, valid (ho _ ha), row_mul, hx, ← row_mul, one_mul, he]

noncomputable def matchAll {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a::as, b::bs => f a b && matchAll f as bs
  | _, _ => false

theorem matchAll_get {α β : Type} {f : α → β → Bool} {as : List α} {bs : List β}
    (h : matchAll f as bs = true) {x : α} (hx : x ∈ as) : ∃ y, f x y = true := by
  induction as generalizing bs with
  | nil => simp at hx
  | cons a as ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      rw [matchAll, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b,h.1⟩
      · exact ih h.2 hx

abbrev Edges := List (List (Nat × Word))

noncomputable def transitions (A B T : List Nat) (edges : Edges) : Bool :=
  matchAll (fun t es => matchAll (fun a e =>
    mm t a == mm (word B e.2) (T.getD e.1 eye)) A es) T edges

theorem cover {A B T : List Nat} (hA : OK A) (hB : OK B) (hT : OK T) (idT : eye ∈ T)
    (edges : Edges) (he : transitions A B T edges = true) :
    ∀ g ∈ grp A, ∃ b ∈ grp B, ∃ t ∈ T, g = b * readU t := by
  intro g hg
  apply group_ind (p := fun u => ∃ b ∈ grp B, ∃ t ∈ T, u = b * readU t) _ _ hg
  · exact ⟨1,one_mem _,eye,idT,by rw [read_eye,one_mul]⟩
  · rintro u ⟨b,hb,t,ht,rfl⟩ a ha
    unfold transitions at he
    obtain ⟨es,hes⟩ := matchAll_get he ht
    obtain ⟨⟨j,w⟩,hw⟩ := matchAll_get hes ha
    have htr : T.getD j eye ∈ T := (get_mem T j).elim id (fun h => h.symm ▸ idT)
    have hx : mm t a = mm (word B w) (T.getD j eye) := eq_of_beq hw
    obtain ⟨ho,hm⟩ := word_spec hB w
    exact ⟨_,(grp B).mul_mem hb hm,_,htr,by
      rw [mul_assoc,← read_mul (hT t ht) (hA a ha),hx,read_mul ho (hT _ htr),mul_assoc]⟩

end JankoIntersection.Bin



namespace JankoIntersection

open Subgroup

variable {G : Type} [Group G] [Finite G] {ι : Type} [Fintype ι]

noncomputable def BiInvariant (H : Subgroup G) (f : G → ℕ) : Prop :=
  (∀ h : H, ∀ g, f (h.val * g) = f g) ∧ (∀ h : H, ∀ g, f (g * h.val) = f g)

noncomputable def Balanced (H : Subgroup G) [Fintype H] (s : G) (r : ι → G) (d : ι → ℕ) : Prop :=
  ∀ f : G → ℕ, BiInvariant H f →
    ∑ i, d i * ∑ h : H, f (r i * h.val * s) = Fintype.card H * ∑ i, d i * f (r i)

omit [Finite G] in
theorem balanced_matrix (H : Subgroup G) [Fintype H] (s : G) (r : ι → G) (d : ι → ℕ)
    {n : ℕ} (hn : 0 < n) (T : ι → ι → ℕ)
    (stationary : ∀ j, ∑ i, d i * T i j = n * d j)
    (steps : ∀ i, ∀ f : G → ℕ, BiInvariant H f →
      n * ∑ h : H, f (r i * h.val * s) = Fintype.card H * ∑ j, T i j * f (r j)) :
    Balanced H s r d := by
  intro f hf
  apply Nat.eq_of_mul_eq_mul_left hn
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm n (d _) (∑ _ : H, _), steps _ f hf,
    mul_left_comm (d _) (Fintype.card H), ← Finset.mul_sum]
  rw [mul_left_comm n (Fintype.card H)]
  congr 1
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, stationary]

theorem harmonic_constant (H J : Subgroup G) [Fintype H] (s : G)
    (hJ : J = closure (insert s (H : Set G))) (hs : s⁻¹ = s) (u : G → ℕ)
    (lh : ∀ h : H, ∀ g, u (h.val * g) = u g)
    (harm : ∀ g, ∑ h : H, u (s * h.val * g) = Fintype.card H * u g) :
    ∀ g ∈ J, u g = u 1 := by
  classical
  let := Fintype.ofFinite J
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun j : J => u j.val)
    Finset.univ_nonempty
  have sub : H ≤ J := by rw [hJ]; exact fun _ hx => subset_closure (Or.inr hx)
  have sj : s ∈ J := by rw [hJ]; exact subset_closure (Or.inl rfl)
  have step (g : G) (hg : g ∈ J) (he : u g = u a.val) : u (s*g) = u a.val := by
    have hle : ∀ h ∈ (Finset.univ : Finset H), u (s * h.val * g) ≤ u a.val := by
      intro h _
      exact ha ⟨_, J.mul_mem (J.mul_mem sj (sub h.property)) hg⟩ (Finset.mem_univ _)
    have heq : ∑ h : H, u (s * h.val * g) = ∑ _h : H, u a.val := by
      rw [harm, he, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    simpa using (Finset.sum_eq_sum_iff_of_le hle).mp heq 1 (Finset.mem_univ _)
  have carry (x : G) (hx : x ∈ J) : ∀ g ∈ J, u g = u a.val → u (x * g) = u a.val := by
    rw [hJ] at hx
    have aux (y : G) (hy : y ∈ insert s (H : Set G)) (g : G) (hg : g ∈ J)
        (he : u g = u a.val) : u (y*g) = u a.val ∧ u (y⁻¹*g) = u a.val := by
      rcases hy with rfl | hy
      · rw [hs]; exact ⟨step g hg he,step g hg he⟩
      · exact ⟨(lh ⟨y,hy⟩ g).trans he,(lh ⟨y⁻¹,H.inv_mem hy⟩ g).trans he⟩
    induction hx using Subgroup.closure_induction_right with
    | one => simp
    | mul_right x _ y hy ih =>
      intro g hg he
      rw [mul_assoc]
      exact ih _ (J.mul_mem (by rw [hJ]; exact subset_closure hy) hg) (aux y hy g hg he).1
    | mul_inv_cancel x _ y hy ih =>
      intro g hg he
      rw [mul_assoc]
      exact ih _ (J.mul_mem (J.inv_mem (by rw [hJ]; exact subset_closure hy)) hg)
        (aux y hy g hg he).2
  have h1 : u 1 = u a.val := by simpa using carry _ (J.inv_mem a.property) a.val a.property rfl
  intro g hg
  simpa only [mul_one, ← h1] using carry g hg 1 J.one_mem h1

theorem balanced_card (H J : Subgroup G) [Fintype H] (s : G) (r : ι → G) (d : ι → ℕ)
    (hJ : J = closure (insert s (H : Set G))) (hs : s⁻¹ = s) (hr : ∀ i, r i ∈ J)
    (hb : Balanced H s r d) (B : Subgroup G) (hle : H ≤ B) (hBJ : B ≤ J) :
    letI := Classical.propDecidable
    Nat.card J * (∑ i, if r i ∈ B then d i else 0) = Nat.card B * (∑ i, d i) := by
  classical
  let := Fintype.ofFinite J
  let F : G → ℕ := fun x => if x ∈ B then 1 else 0
  have left (h : H) (x : G) : F (h.val * x) = F x := by
    simp only [F, B.mul_mem_cancel_left (hle h.property)]
  let u : G → ℕ := fun g => ∑ i, d i * ∑ h : H, F (r i * h.val * g)
  have lh (a : H) (g : G) : u (a.val * g) = u g := by
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (d i * ·)
    apply Fintype.sum_equiv (Equiv.mulRight a)
    intro h
    simp [mul_assoc]
  have harm (g : G) : ∑ h : H, u (s * h.val * g) = Fintype.card H * u g := by
    let f : G → ℕ := fun t => ∑ h : H, F (t * h.val * g)
    have hf : BiInvariant H f := by
      constructor
      · intro h x
        simp only [f, mul_assoc, left]
      · intro h x
        apply Fintype.sum_equiv (Equiv.mulLeft h)
        intro a
        simp [mul_assoc]
    unfold u
    rw [Finset.sum_comm]
    rw [← show ∑ i, d i * ∑ h : H, f (r i * h.val * s) =
        Fintype.card H * ∑ i, d i * ∑ h : H, F (r i * h.val * g) from hb f hf]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
    apply congrArg (d i * ·)
    rw [Finset.sum_comm]
    simp only [f,mul_assoc]
  have h1 := harmonic_constant H J s hJ hs u lh harm
  have ut : u 1 = Fintype.card H * ∑ i, if r i ∈ B then d i else 0 := by
    unfold u
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [F, mul_one, B.mul_mem_cancel_right (hle (Subtype.property _))]
    by_cases h : r i ∈ B <;> simp [h, mul_comm]
  have cnt : ∑ j : J, F j.val = Nat.card B := by
    let e : {j : J // j.val ∈ B} ≃ B :=
      ⟨fun j => ⟨j.val.val,j.property⟩,fun b => ⟨⟨b.val,hBJ b.property⟩,b.property⟩,
        fun _ => rfl,fun _ => rfl⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [F]
  have hu (i : ι) (h : H) : ∑ j : J, F (r i * h.val * j.val) = Nat.card B := by
    rw [← cnt]
    exact Equiv.sum_comp (Equiv.mulLeft (⟨_,J.mul_mem (hr i) (hBJ (hle h.property))⟩ : J))
      (fun x : J => F x.val)
  have tot : ∑ j : J, u j.val = (∑ i, d i) * (Fintype.card H * Nat.card B) := by
    unfold u
    rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hu, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have eq : (∑ j : J, u j.val) = Nat.card J * u 1 := by
    simp_rw [show ∀ j : J, u j.val = u 1 from fun j => h1 _ j.property, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  rw [eq, ut] at tot
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := H))
  convert tot using 1 <;> ac_rfl

end JankoIntersection

namespace JankoIntersection

open Subgroup

variable {G : Type} [Group G] [Finite G] {ι : Type} [Fintype ι]

noncomputable def MaxBetween (H J : Subgroup G) := ∀ B : Subgroup G, H ≤ B → B ≤ J → B = H ∨ B = J

noncomputable def Exclusive (d : ι → ℕ) := ∀ S : Finset ι, (∑ i ∈ S, d i) ∣ (∑ i, d i) →
  (∑ i ∈ S, d i) = 1 ∨ (∑ i ∈ S, d i) = ∑ i, d i

theorem balanced_maximal (H J : Subgroup G) [Fintype H] (s : G) (r : ι → G) (d : ι → ℕ)
    (hJ : J = closure (insert s (H : Set G))) (hs : s⁻¹ = s) (hr : ∀ i, r i ∈ J)
    (hb : Balanced H s r d) (i₀ : ι) (root : ∀ i, r i ∈ H ↔ i = i₀)
    (h0 : d i₀ = 1) (ex : Exclusive d) :
    Nat.card J = Nat.card H * ∑ i, d i ∧ MaxBetween H J := by
  classical
  have sub : H ≤ J := by rw [hJ]; exact fun _ hx => subset_closure (Or.inr hx)
  have hcard : Nat.card J = Nat.card H * ∑ i, d i := by
    simpa only [root,Finset.sum_ite_eq',Finset.mem_univ, if_true,h0,mul_one] using
      balanced_card H J s r d hJ hs hr hb H le_rfl sub
  refine ⟨hcard, ?_⟩
  intro B hB hBJ
  let S := Finset.univ.filter fun i => r i ∈ B
  have he : Nat.card J * (∑ i ∈ S, d i) = Nat.card B * (∑ i, d i) := by
    unfold S
    rw [Finset.sum_filter]
    exact balanced_card H J s r d hJ hs hr hb B hB hBJ
  have hpos : 0 < ∑ i, d i := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,mul_zero] at hcard
    exact Nat.card_pos.ne' hcard
  have eq : Nat.card H * (∑ i ∈ S, d i) = Nat.card B := by
    rw [hcard,mul_assoc,mul_comm (∑ i, d i),← mul_assoc] at he
    exact Nat.eq_of_mul_eq_mul_right hpos he
  have hd := card_dvd_of_le hBJ
  rw [hcard,← eq] at hd
  rcases ex S ((Nat.mul_dvd_mul_iff_left Nat.card_pos).mp hd) with h|h
  · left
    rw [h,mul_one] at eq
    exact (eq_of_le_of_card_ge hB eq.ge).symm
  · right
    rw [h,← hcard] at eq
    exact eq_of_le_of_card_ge hBJ eq.le

theorem simple_from_actions (H J : Subgroup G) (p : ℕ) (cop : Nat.Coprime p (Nat.card H))
    (large : 1 < Nat.card J) (hle : H ≤ J) (hm : MaxBetween H J)
    (core : ∀ X : Subgroup G, X ≤ H → J ≤ normalizer (X : Set G) → X = ⊥)
    (kill : ∀ X : Subgroup G, X ≤ J → J ≤ normalizer (X : Set G) →
      (∀ g ∈ J, g ^ p = 1 → g ∈ X) → J ≤ X) :
    IsSimpleGroup J := by
  have hn : Nontrivial J := Finite.one_lt_card_iff_nontrivial.mp large
  refine { toNontrivial := hn, eq_bot_or_eq_top_of_normal := ?_ }
  intro N hN
  let X := N.map J.subtype
  have xs : X ≤ J := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have nor : J ≤ normalizer (X : Set G) := by
    intro g hg
    rw [mem_normalizer_iff]
    intro x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,hN.conj_mem y hy ⟨g,hg⟩,rfl⟩
    · rintro ⟨y,hy,he⟩
      refine ⟨_,hN.conj_mem y hy (⟨g,hg⟩ : J)⁻¹,?_⟩
      change g⁻¹ * J.subtype y * g⁻¹⁻¹ = _
      rw [he]; group
  let φ := QuotientGroup.mk' N
  let Z := (H.subgroupOf J).map φ
  let B := (Z.comap φ).map J.subtype
  have hHB : H ≤ B := by
    intro x hx
    exact ⟨⟨x,hle hx⟩,⟨⟨x,hle hx⟩,hx,rfl⟩,rfl⟩
  have hBJ : B ≤ J := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  rcases hm B hHB hBJ with h | h
  · left
    have hX : X ≤ H := by
      rintro _ ⟨x,hx,rfl⟩
      rw [← h]
      exact ⟨x,show φ x ∈ Z by
        rw [show φ x = 1 from (QuotientGroup.eq_one_iff x).mpr hx];exact Z.one_mem,rfl⟩
    apply (eq_bot_iff_forall N).mpr
    intro x hx
    have hx' : x.val ∈ X := ⟨x,hx,rfl⟩
    rw [core X hX nor,mem_bot] at hx'
    exact Subtype.ext hx'
  · right
    have hd : Nat.card Z ∣ Nat.card H := by
      have hc := card_map_dvd (H.subgroupOf J) φ
      rw [Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv] at hc
      exact hc
    have hkill : J ≤ X := by
      apply kill X xs nor
      intro g hg hp
      let j : J := ⟨g,hg⟩
      have hz : φ j ∈ Z := by
        obtain ⟨x,hx,he⟩ := (show g ∈ B from h.symm ▸ hg)
        exact (show x = j from Subtype.ext he) ▸ (show φ x ∈ Z from hx)
      let z : Z := ⟨φ j,hz⟩
      have hz1 : z ^ p = 1 := by
        apply Subtype.ext
        change φ j ^ p = _
        rw [← map_pow,show j ^ p = 1 from Subtype.ext hp,map_one];rfl
      have hm1 : orderOf z = 1 := Nat.eq_one_of_dvd_coprimes cop (orderOf_dvd_of_pow_eq_one hz1)
        ((orderOf_dvd_natCard z).trans hd)
      exact ⟨j,(QuotientGroup.eq_one_iff j).mp (congrArg Subtype.val (orderOf_eq_one_iff.mp hm1)),rfl⟩
    apply eq_top_iff.mpr
    intro j _
    obtain ⟨x,hx,he⟩ := hkill j.property
    exact (show x = j from Subtype.ext he) ▸ hx

end JankoIntersection

namespace JankoIntersection

open Subgroup

variable {G : Type} [Group G] {ι : Type} [Fintype ι] {n : ℕ}

/-- At each source, a transversal with certified targets and a separating label. -/
noncomputable def Transition [DecidableEq ι] (H B : Subgroup G) (s : G) (r : ι → G)
    (T : ι → ι → ℕ) (i : ι) (n : ℕ) : Prop :=
  ∃ (u : Fin n → G) (t : Fin n → ι),
    (∀ k, u k ∈ H) ∧
    (∀ j, (Finset.univ.filter (fun k => t k = j)).card = T i j) ∧
    (∀ k, ∃ a b : H, r i * u k * s = a.val * r (t k) * b.val) ∧
    (∀ k l, ∀ b c : B, u k * b.val = u l * c.val → k = l)

theorem transition_eq [DecidableEq ι] (H B : Subgroup G) [Fintype H] [Fintype B]
    (s : G) (r : ι → G) (T : ι → ι → ℕ) (i : ι) (hsub : B ≤ H)
    (hd : ∀ b : B, ∃ h : H, b.val * s = s * h.val)
    (hc : Fintype.card H ≤ n * Fintype.card B)
    (tr : Transition H B s r T i n)
    (f : G → ℕ) (hf : BiInvariant H f) :
    n * ∑ h : H, f (r i * h.val * s) = Fintype.card H * ∑ j, T i j * f (r j) := by
  obtain ⟨u,t,hu,ht,he,hsep⟩ := tr
  let φ : Fin n × B → H :=
    fun p => ⟨u p.1 * p.2.val, H.mul_mem (hu p.1) (hsub p.2.property)⟩
  have hin : Function.Injective φ := by
    rintro ⟨k,b⟩ ⟨l,c⟩ h
    have heq : u k * b.val = u l * c.val := congrArg Subtype.val h
    have := hsep k l b c heq
    subst l
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel heq))
  have hbj := hin.bijective_of_nat_card_le (by
    rw [Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact hc)
  let e := Equiv.ofBijective φ hbj
  have hcard : Fintype.card H = n * Fintype.card B := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  have hmove (k : Fin n) (b : B) : f (r i * (e (k,b)).val * s) = f (r (t k)) := by
    change f (r i * (u k * b.val) * s) = _
    obtain ⟨h,hh⟩ := hd b
    obtain ⟨a,c,hac⟩ := he k
    rw [← mul_assoc, mul_assoc _ b.val, hh, ← mul_assoc, hf.2 h, hac, hf.2 c, hf.1 a]
  have tsum : ∑ k, f (r (t k)) = ∑ j, T i j * f (r j) := by
    calc
      _ = ∑ k, ∑ j, if t k = j then f (r j) else 0 := by simp
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_filter, Finset.sum_const, ht, smul_eq_mul]
  rw [← Equiv.sum_comp e (fun h : H => f (r i * h.val * s)), Fintype.sum_prod_type]
  simp_rw [hmove,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rw [← Finset.mul_sum,tsum,hcard,mul_assoc]

theorem transition_zero [DecidableEq ι] (H : Subgroup G) [Fintype H]
    (s : G) (r : ι → G) (T : ι → ι → ℕ) (i j : ι)
    (hi : r i = 1) (hj : r j = s) (ht : ∀ k, T i k = if j = k then n else 0)
    (f : G → ℕ) (hf : BiInvariant H f) :
    n * ∑ h : H, f (r i * h.val * s) = Fintype.card H * ∑ k, T i k * f (r k) := by
  simp only [hi,one_mul,hf.1,ht,ite_mul,zero_mul]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.sum_ite_eq,hj,mul_left_comm]

theorem dc_maximal [DecidableEq ι] [Finite G] (H J B : Subgroup G)
    (s : G) (r : ι → G) (d : ι → ℕ) (T : ι → ι → ℕ)
    (hJ : J = closure (insert s (H : Set G))) (hs : s⁻¹ = s) (hr : ∀ i, r i ∈ J)
    (i₀ i₁ : ι) (hr₀ : r i₀ = 1) (hr₁ : r i₁ = s)
    (root : ∀ i, r i ∈ H ↔ i = i₀) (h0 : d i₀ = 1) (ex : Exclusive d)
    (hn : 0 < n) (ht0 : ∀ j, T i₀ j = if i₁ = j then n else 0)
    (stationary : ∀ j, ∑ i, d i * T i j = n * d j)
    (hsub : B ≤ H) (hd : ∀ b : B, ∃ h : H, b.val * s = s * h.val)
    (hc : Nat.card H ≤ n * Nat.card B)
    (steps : ∀ i, i ≠ i₀ → Transition H B s r T i n) :
    Nat.card J = Nat.card H * ∑ i, d i ∧ MaxBetween H J := by
  classical
  let := Fintype.ofFinite H
  let := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  apply balanced_maximal H J s r d hJ hs hr _ i₀ root h0 ex
  apply balanced_matrix H s r d hn T stationary
  intro i
  by_cases hi : i = i₀
  · subst i
    exact transition_zero H s r T _ _ hr₀ hr₁ ht0
  · exact transition_eq H B s r T i hsub hd hc (steps i hi)

end JankoIntersection
namespace JankoIntersection

noncomputable def kWeight : Fin 4 → ℕ := ![1,30,280,448]
noncomputable def kTable : Fin 4 → Fin 4 → ℕ := ![![0,30,0,0],![1,1,28,0],![0,3,3,24],![0,0,15,15]]

set_option maxHeartbeats 1500000 in
theorem kTest : (∀ j, ∑ i, kWeight i * kTable i j = 30 * kWeight j) ∧
    (∀ k, kTable 0 k = if (1 : Fin 4) = k then 30 else 0) ∧
    (∑ i, kWeight i) = 759 ∧ kWeight 0 = 1 ∧ Exclusive kWeight := by
  unfold Exclusive
  decide +kernel


noncomputable def jWeight : Fin 7 → ℕ := ![1,32643072,82575360,54405120,3400320,15180,28336]
noncomputable def jTable : Fin 7 → Fin 7 → ℕ := ![![0,0,0,0,0,15180,0],![0,3125,7040,4680,330,5,0],![0,2783,7337,4807,253,0,0],![0,2808,7296,4735,335,0,6],![0,3168,6144,5360,463,18,27],![1,10752,0,0,4032,311,84],![0,0,0,11520,3240,45,375]]

set_option maxHeartbeats 1500000 in
theorem jTest : (∀ j, ∑ i, jWeight i * jTable i j = 15180 * jWeight j) ∧
    (∀ k, jTable 0 k = if (5 : Fin 7) = k then 15180 else 0) ∧
    (∑ i, jWeight i) = 173067389 ∧ jWeight 0 = 1 ∧ Exclusive jWeight := by
  unfold Exclusive
  decide +kernel

end JankoIntersection
namespace JankoIntersection.Bin

open Matrix Subgroup

/-! Packed lists of rows times one matrix. -/

noncomputable def dotN (st a b n : Nat) : Nat :=
  Nat.rec 0 (fun i acc => Nat.xor acc (Nat.mul (Nat.land (Nat.shiftRight a i) st)
    (Nat.land (Nat.shiftRight b (Nat.mul 112 i)) (2^112-1)))) n

theorem dotN_zero (st a b : Nat) : dotN st a b 0 = 0 := rfl

theorem dotN_succ (st a b i : Nat) : dotN st a b (i+1) = dotN st a b i ^^^
    (((a >>> i) &&& st) * ((b >>> (112*i)) &&& (2^112-1))) := rfl

noncomputable def stripeQ (n : Nat) : Nat := (2^(112*n) - 1) / (2^112 - 1)

noncomputable def bulk (n a b : Nat) : Nat := dotN (stripeQ n) a b 112

theorem stripes_arith {s x c : Nat} (hx : 1 ≤ x) (hc : 1 ≤ c) (h : s * (c-1) = x - 1) :
    (s * c + 1) * (c-1) = x * c - 1 := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hc
  rw [Nat.add_sub_cancel] at h ⊢
  rw [Nat.add_sub_cancel] at h
  rw [show (y+1)*(d+1) = (s * d * (d+1) + d) + 1 by rw [h]; ring, Nat.add_sub_cancel]
  ring

theorem stripes_mul (n : Nat) : stripes n * (2^112 - 1) = 2^(112*n) - 1 := by
  induction n with
  | zero => rw [stripes, Nat.zero_mul]; rfl
  | succ n ih =>
    have h1 : stripes (n+1) = stripes n * 2^112 + 1 := by rw [stripes, Nat.shiftLeft_eq]
    have h2 : 2^(112*(n+1)) = 2^(112*n) * 2^112 := Nat.pow_add 2 (112*n) 112
    rw [h1, h2]
    exact stripes_arith Nat.one_le_two_pow Nat.one_le_two_pow ih

theorem stripeQ_eq (n : Nat) : stripeQ n = stripes n := by
  rw [stripeQ, ← stripes_mul n]
  exact Nat.mul_div_cancel _ (by decide)

theorem dotN_spec (n m a b i j : Nat) (hi : i < n) (hj : j < 112) :
    digit ((dotN (stripes n) a b m).testBit (112*i+j)) =
    ∑ k ∈ Finset.range m, digit (a.testBit (112*i+k)) * digit (b.testBit (112*k+j)) := by
  induction m with
  | zero => simp [dotN_zero,digit]
  | succ m ih =>
    rw [dotN_succ, Nat.testBit_xor, digit_xor, Finset.sum_range_succ, ih,
      Nat.and_two_pow_sub_one_eq_mod, stripe_mul _ _ _ _ _ hi hj (Nat.mod_lt _ (by decide)),
      Nat.testBit_shiftRight, Nat.add_comm m, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      decide_eq_true hj, Bool.true_and]
    generalize a.testBit (112*i+m) = u
    generalize b.testBit (112*m+j) = v
    apply congrArg (_ + ·)
    cases u <;> cases v <;> decide

theorem dotN_lt (n a b m : Nat) : dotN (stripes n) a b m < 2^(112*n) := by
  induction m with
  | zero => exact Nat.two_pow_pos _
  | succ m ih =>
    rw [dotN_succ]
    apply Nat.xor_lt_two_pow ih
    calc _ ≤ stripes n * (2^112 - 1) := Nat.mul_le_mul Nat.and_le_right Nat.and_le_right
      _ < _ := by rw [stripes_mul]; exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)

theorem vec_atRow (a k : Nat) (j : Fin 112) : vec (atRow k a) j = digit (a.testBit (112*k+j.val)) := by
  simp only [vec, atRow, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true j.isLt,
    Bool.and_true, Nat.testBit_shiftRight]

theorem bulk_row (n a b k : Nat) (hk : k < n) :
    vec (atRow k (bulk n a b)) = vec (atRow k a) ᵥ* mat b := by
  funext j
  rw [vec_atRow, bulk, stripeQ_eq, dotN_spec _ _ _ _ _ _ hk j.isLt]
  simp only [vecMul, dotProduct, vec_atRow, mat]
  exact (Fin.sum_univ_eq_sum_range
    (fun i => digit (a.testBit (112*k+i)) * digit (b.testBit (112*i+j.val))) 112).symm

theorem bulk_lt (n a b : Nat) : bulk n a b < 2^(112*n) := by
  rw [bulk, stripeQ_eq]; exact dotN_lt _ _ _ _

theorem atRow_low {x n k : Nat} (hk : k < n) : atRow k (x % 2^(112*n)) = atRow k x := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [atRow, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow]
  by_cases hj : j < 112
  · rw [decide_eq_true (show 112*k+j < 112*n by omega), Bool.true_and]
  · simp [hj]

theorem atRow_append {x y n k : Nat} (hx : x < 2^(112*n)) :
    atRow k (x ||| (y <<< (112*n))) = if k < n then atRow k x else atRow (k-n) y := by
  apply Nat.eq_of_testBit_eq
  intro j
  split <;> rename_i h <;>
    simp only [atRow, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
      Nat.testBit_or, Nat.testBit_shiftLeft]
  · by_cases hj : j < 112
    · rw [decide_eq_false (show ¬ 112*k+j ≥ 112*n by omega)]; simp
    · simp [hj]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide)
      (show 112*n ≤ 112*k+j by omega))), decide_eq_true (show 112*k+j ≥ 112*n by omega),
      Bool.false_or, Bool.true_and, show 112*k+j-112*n = 112*(k-n)+j by omega]


end JankoIntersection.Bin

namespace JankoIntersection.Bin

open Matrix Subgroup

/-! Orbit recipes: each step appends the first `k` rows times the chosen element. -/

noncomputable def run (gs : List Nat) : List (Nat × Nat) → Nat → Nat → Nat
  | [], _, M => M
  | r::rs, n, M => run gs rs (n+r.2)
      (M ||| ((bulk r.2 (M % 2^(112*r.2)) (gs.getD r.1 eye)) <<< (112*n)))

noncomputable def runLen : List (Nat × Nat) → Nat → Nat
  | [], n => n
  | r::rs, n => runLen rs (n+r.2)

noncomputable def runOK : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | r::rs, n => Nat.ble r.2 n && runOK rs (n+r.2)

/-- The rows of `M` are images of `w` under inverses of elements carrying `r` to target `r'`. -/
noncomputable def Pts (H : Subgroup GL112) (s r r' : GL112) (w : Fin 112 → ZMod 2) (n M : Nat) : Prop :=
  M < 2^(112*n) ∧ ∀ k < n, ∃ u ∈ H, (∃ a ∈ H, ∃ b ∈ H, r * u * s = a * r' * b) ∧
    vec (atRow k M) = w ᵥ* ((u⁻¹ : GL112) : Mat)

/-- Elements of the stabilizer of the coset of `r`. -/
noncomputable def Stabs (H : Subgroup GL112) (r : GL112) (gs : List Nat) : Prop :=
  ∀ a ∈ gs, IsUnit (mat a) ∧ readU a ∈ H ∧ ∃ b ∈ H, r * readU a = b * r

theorem Stabs.get {H : Subgroup GL112} {r : GL112} {gs : List Nat} (h : Stabs H r gs) (i : Nat) :
    IsUnit (mat (gs.getD i eye)) ∧ readU (gs.getD i eye) ∈ H ∧
      ∃ b ∈ H, r * readU (gs.getD i eye) = b * r := by
  rcases get_mem gs i with hi | hi
  · exact h _ hi
  · rw [hi, read_eye]
    exact ⟨eye_unit, one_mem _, 1, one_mem _, by simp⟩

theorem run_pts {H : Subgroup GL112} {s r r' : GL112} {w : Fin 112 → ZMod 2} {gs : List Nat}
    (hg : Stabs H r gs) (rs : List (Nat × Nat)) (n M : Nat) (ok : runOK rs n = true)
    (h : Pts H s r r' w n M) : Pts H s r r' w (runLen rs n) (run gs rs n M) := by
  induction rs generalizing n M with
  | nil => exact h
  | cons p rs ih =>
    obtain ⟨j,k⟩ := p
    simp only [runOK, Bool.and_eq_true, Nat.ble_eq] at ok
    apply ih _ _ ok.2
    obtain ⟨hlt,hp⟩ := h
    obtain ⟨g1,g2,g',g3,g4⟩ := hg.get j
    refine ⟨?_, ?_⟩
    · apply Nat.or_lt_two_pow
      · exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
      · rw [Nat.shiftLeft_eq, Nat.mul_add, pow_add, Nat.mul_comm]
        exact Nat.mul_lt_mul_of_pos_left (bulk_lt _ _ _) (Nat.two_pow_pos _)
    · intro i hi
      try dsimp only at hi ⊢
      rw [atRow_append hlt]
      split <;> rename_i hin
      · exact hp i hin
      · have hik : i - n < k := by omega
        obtain ⟨u,hu,⟨a,ha,b,hb,hab⟩,hv⟩ := hp (i-n) (by omega)
        refine ⟨(readU (gs.getD j eye))⁻¹ * u, H.mul_mem (H.inv_mem g2) hu,
          ⟨g'⁻¹ * a, H.mul_mem (H.inv_mem g3) ha, b, hb, ?_⟩, ?_⟩
        · have hr : r * (readU (gs.getD j eye))⁻¹ = g'⁻¹ * r := by
            rw [mul_inv_eq_iff_eq_mul, mul_assoc, g4, inv_mul_cancel_left]
          rw [← mul_assoc r, hr, mul_assoc g'⁻¹, mul_assoc g'⁻¹, hab]
          simp only [mul_assoc]
        · rw [bulk_row _ _ _ _ hik, atRow_low hik, hv, _root_.mul_inv_rev, inv_inv, Units.val_mul,
            ← valid g1, vecMul_vecMul]


end JankoIntersection.Bin

namespace JankoIntersection.Bin

open Matrix Subgroup

/-! Distinctness of labels through a bitmap with a poison bit. -/

noncomputable def poison : Nat := 2^32768

noncomputable def merge (a b : Nat) : Nat := cond (Nat.beq (Nat.land a b) 0) (Nat.lor a b) poison

noncomputable def bitmap (f : Nat → Nat) (d : Nat) : Nat → Nat → Nat :=
  Nat.rec (fun n M => cond (Nat.beq n 0) 0 (Nat.shiftLeft 1 (f (Nat.land M (2^112-1)))))
    (fun d ih n M => cond (Nat.ble n (Nat.pow 2 d)) (ih n M)
      (merge (ih (Nat.pow 2 d) (Nat.mod M (Nat.pow 2 (Nat.mul 112 (Nat.pow 2 d)))))
        (ih (Nat.sub n (Nat.pow 2 d)) (Nat.shiftRight M (Nat.mul 112 (Nat.pow 2 d)))))) d

theorem bitmap_zero (f : Nat → Nat) (n M : Nat) :
    bitmap f 0 n M = cond (Nat.beq n 0) 0 (1 <<< f (atRow 0 M)) := rfl

theorem bitmap_succ (f : Nat → Nat) (d n M : Nat) :
    bitmap f (d+1) n M = cond (Nat.ble n (2^d)) (bitmap f d n M)
      (merge (bitmap f d (2^d) (M % 2^(112*2^d))) (bitmap f d (n-2^d) (M >>> (112*2^d)))) := rfl

theorem poison_bit : poison.testBit 32768 = true := by decide +kernel

theorem merge_clean_at {a b p q : Nat} (hp : p.testBit q = true)
    (h : (cond (Nat.beq (a &&& b) 0) (a ||| b) p).testBit q = false) :
    a.testBit q = false ∧ b.testBit q = false ∧
      cond (Nat.beq (a &&& b) 0) (a ||| b) p = a ||| b ∧ a &&& b = 0 := by
  cases hc : Nat.beq (a &&& b) 0 with
  | false =>
    rw [hc, cond_false, hp] at h
    exact absurd h (by decide)
  | true =>
    rw [hc, cond_true, Nat.testBit_or, Bool.or_eq_false_iff] at h
    exact ⟨h.1, h.2, cond_true _ _, Nat.eq_of_beq_eq_true hc⟩

theorem merge_clean {a b : Nat} (h : (merge a b).testBit 32768 = false) :
    a.testBit 32768 = false ∧ b.testBit 32768 = false ∧ merge a b = a ||| b ∧ a &&& b = 0 :=
  merge_clean_at (p := poison) (q := 32768) poison_bit h

theorem atRow_shift (M h k : Nat) : atRow k (M >>> (112*h)) = atRow (h+k) M := by
  unfold atRow
  rw [← Nat.shiftRight_add, ← Nat.mul_add]

theorem disjoint_bits {a b i : Nat} (h : a &&& b = 0) (ha : a.testBit i = true) :
    b.testBit i = false := by
  have := congrArg (fun x => x.testBit i) h
  simpa [Nat.testBit_and, ha] using this

theorem bitmap_spec (f : Nat → Nat) (d n M : Nat) (hn : n ≤ 2^d)
    (h : (bitmap f d n M).testBit 32768 = false) :
    (∀ k < n, (bitmap f d n M).testBit (f (atRow k M)) = true) ∧
    (∀ k < n, ∀ l < n, f (atRow k M) = f (atRow l M) → k = l) := by
  induction d generalizing n M with
  | zero =>
    have hn' : n ≤ 1 := by simpa using hn
    refine ⟨?_, fun k hk l hl _ => by omega⟩
    intro k hk
    obtain rfl : n = 1 := by omega
    obtain rfl : k = 0 := by omega
    rw [bitmap_zero, show Nat.beq 1 0 = false from rfl, cond_false, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow_self]
  | succ d ih =>
    rw [bitmap_succ] at h ⊢
    cases hc : Nat.ble n (2^d) with
    | true =>
      rw [hc] at h
      exact ih _ _ (Nat.le_of_ble_eq_true hc) h
    | false =>
      rw [hc] at h
      simp only [cond_false] at h ⊢
      have hgt : 2^d < n := by
        by_contra hh
        rw [Nat.ble_eq_true_of_le (not_lt.mp hh)] at hc
        exact Bool.noConfusion hc
      have hp : 2^(d+1) = 2^d + 2^d := by rw [pow_succ]; omega
      obtain ⟨h1,h2,he,hd⟩ := merge_clean h
      obtain ⟨p1,q1⟩ := ih _ _ le_rfl h1
      obtain ⟨p2,q2⟩ := ih (n-2^d) _ (by omega) h2
      have r1 : ∀ k < 2^d, atRow k (M % 2^(112*2^d)) = atRow k M := fun k hk => atRow_low hk
      have r2 : ∀ k, 2^d ≤ k → atRow (k-2^d) (M >>> (112*2^d)) = atRow k M := by
        intro k hk
        rw [atRow_shift, Nat.add_sub_cancel' hk]
      have b1 : ∀ k < 2^d, (bitmap f d (2^d) (M % 2^(112*2^d))).testBit (f (atRow k M)) = true :=
        fun k hk => by have := p1 k hk; rwa [r1 k hk] at this
      have b2 : ∀ k < n, 2^d ≤ k →
          (bitmap f d (n-2^d) (M >>> (112*2^d))).testBit (f (atRow k M)) = true :=
        fun k hk hl => by have := p2 (k-2^d) (by omega); rwa [r2 k hl] at this
      rw [he]
      constructor
      · intro k hk
        rw [Nat.testBit_or]
        by_cases hl : k < 2^d
        · rw [b1 k hl, Bool.true_or]
        · rw [b2 k hk (not_lt.mp hl), Bool.or_true]
      · intro k hk l hl hkl
        by_cases hk' : k < 2^d <;> by_cases hl' : l < 2^d
        · exact q1 k hk' l hl' (by rw [r1 k hk', r1 l hl', hkl])
        · have := disjoint_bits hd (b1 k hk')
          rw [hkl, b2 l hl (not_lt.mp hl')] at this
          exact Bool.noConfusion this
        · have := disjoint_bits hd (b1 l hl')
          rw [← hkl, b2 k hk (not_lt.mp hk')] at this
          exact Bool.noConfusion this
        · have := q2 (k-2^d) (by omega) (l-2^d) (by omega)
            (by rw [r2 k (not_lt.mp hk'), r2 l (not_lt.mp hl'), hkl])
          omega

noncomputable def bitmaps (f : Nat → Nat) (d : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p::ps => merge (bitmap f d p.1 p.2) (bitmaps f d ps)

theorem bitmaps_spec (f : Nat → Nat) (d : Nat) (ps : List (Nat × Nat)) (hn : ∀ p ∈ ps, p.1 ≤ 2^d)
    (h : (bitmaps f d ps).testBit 32768 = false) :
    (∀ e : Fin ps.length, ∀ k < (ps.get e).1,
      (bitmaps f d ps).testBit (f (atRow k (ps.get e).2)) = true) ∧
    (∀ e e' : Fin ps.length, ∀ k < (ps.get e).1, ∀ l < (ps.get e').1,
      f (atRow k (ps.get e).2) = f (atRow l (ps.get e').2) → e = e' ∧ k = l) := by
  induction ps with
  | nil => exact ⟨fun e => e.elim0, fun e => e.elim0⟩
  | cons p ps ih =>
    rw [bitmaps] at h ⊢
    obtain ⟨h1,h2,he,hd⟩ := merge_clean h
    obtain ⟨p1,q1⟩ := bitmap_spec f d p.1 p.2 (hn p List.mem_cons_self) h1
    obtain ⟨p2,q2⟩ := ih (fun q hq => hn q (List.mem_cons_of_mem _ hq)) h2
    rw [he]
    constructor
    · intro e
      refine Fin.cases ?_ (fun e => ?_) e
      · intro k hk
        rw [Nat.testBit_or]
        rw [Bool.or_eq_true]
        exact Or.inl (p1 k hk)
      · intro k hk
        rw [Nat.testBit_or]
        rw [Bool.or_eq_true]
        exact Or.inr (p2 e k hk)
    · intro e e'
      refine Fin.cases ?_ (fun e => ?_) e <;> refine Fin.cases ?_ (fun e' => ?_) e'
      · intro k hk l hl hkl
        exact ⟨rfl, q1 k hk l hl hkl⟩
      · intro k hk l hl hkl
        have := disjoint_bits hd (p1 k hk)
        rw [show f (atRow k p.2) = _ from hkl] at this
        exact Bool.noConfusion ((p2 e' l hl).symm.trans this)
      · intro k hk l hl hkl
        have := disjoint_bits hd (p1 l hl)
        rw [show f (atRow l p.2) = _ from hkl.symm] at this
        exact Bool.noConfusion ((p2 e k hk).symm.trans this)
      · intro k hk l hl hkl
        obtain ⟨h1,h2⟩ := q2 e e' k hk l hl hkl
        exact ⟨congrArg Fin.succ h1, h2⟩


end JankoIntersection.Bin

namespace JankoIntersection.Bin

open Matrix Subgroup

/-! From checked orbit lists to `Transition`. -/

theorem transition_of_lists {ι : Type} [Fintype ι] [DecidableEq ι] (H B : Subgroup GL112)
    (s : GL112) (r : ι → GL112) (T : ι → ι → ℕ) (i : ι) (n : ℕ) (w : Fin 112 → ZMod 2)
    (fixes : ∀ b ∈ B, w ᵥ* ((b⁻¹ : GL112) : Mat) = w)
    (tj : List ι) (ps : List (Nat × Nat)) (hl : ps.length = tj.length)
    (pts : ∀ e : Fin ps.length, Pts H s (r i) (r (tj.get (e.cast hl))) w (ps.get e).1 (ps.get e).2)
    (f : Nat → Nat) (d : Nat) (hd : ∀ p ∈ ps, p.1 ≤ 2^d)
    (hf : (bitmaps f d ps).testBit 32768 = false)
    (hn : ∑ e : Fin ps.length, (ps.get e).1 = n)
    (ht : ∀ j, ∑ e : Fin ps.length, (if tj.get (e.cast hl) = j then (ps.get e).1 else 0) = T i j) :
    Transition H B s r T i n := by
  classical
  have key : ∀ e : Fin ps.length, ∀ k : Fin (ps.get e).1, ∃ u ∈ H,
      (∃ a ∈ H, ∃ b ∈ H, r i * u * s = a * r (tj.get (e.cast hl)) * b) ∧
        vec (atRow k.val (ps.get e).2) = w ᵥ* ((u⁻¹ : GL112) : Mat) :=
    fun e k => (pts e).2 k.val k.isLt
  choose u hu hab hv using key
  have hc : Fintype.card (Σ e : Fin ps.length, Fin (ps.get e).1) = n := by
    rw [← hn, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun e _ => Fintype.card_fin _
  obtain ⟨E⟩ : Nonempty ((Σ e : Fin ps.length, Fin (ps.get e).1) ≃ Fin n) :=
    ⟨Fintype.equivFinOfCardEq hc⟩
  refine ⟨fun k => u (E.symm k).1 (E.symm k).2, fun k => tj.get ((E.symm k).1.cast hl),
    fun k => hu _ _, ?_, ?_, ?_⟩
  · intro j
    rw [← ht j]
    have h1 : (Finset.univ.filter (fun k : Fin n => tj.get ((E.symm k).1.cast hl) = j)).card =
        (Finset.univ.filter (fun k : (Σ e : Fin ps.length, Fin (ps.get e).1) => tj.get (k.1.cast hl) = j)).card := by
      apply Finset.card_bij (fun k _ => E.symm k)
      · intro k hk; simpa using hk
      · intro a _ b _ h; exact E.symm.injective h
      · intro b hb; exact ⟨E b, by simpa using hb, by simp⟩
    rw [h1, Finset.card_filter, ← Finset.univ_sigma_univ, Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro e _
    simp only [Finset.sum_boole, Finset.filter_const, Nat.cast_id]
    split <;> simp
  · intro k
    obtain ⟨a,ha,b,hb,h⟩ := hab (E.symm k).1 (E.symm k).2
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,h⟩
  · intro k l b c h
    have hw : vec (atRow (E.symm k).2.val (ps.get (E.symm k).1).2) =
        vec (atRow (E.symm l).2.val (ps.get (E.symm l).1).2) := by
      rw [hv, hv]
      have hx := congrArg (fun g : GL112 => w ᵥ* ((g⁻¹ : GL112) : Mat)) h
      simp only [_root_.mul_inv_rev, Units.val_mul, ← vecMul_vecMul] at hx
      rwa [fixes _ b.property, fixes _ c.property] at hx
    have hrow : atRow (E.symm k).2.val (ps.get (E.symm k).1).2 =
        atRow (E.symm l).2.val (ps.get (E.symm l).1).2 := by
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < 112
      · exact digit_inj (congrFun hw ⟨j,hj⟩)
      · simp only [atRow,Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_false hj,
          Bool.and_false]
    obtain ⟨h1,h2⟩ := (bitmaps_spec f d ps hd hf).2 _ _ _ (E.symm k).2.isLt _ (E.symm l).2.isLt
      (congrArg f hrow)
    have sig : ∀ a b : (Σ e : Fin ps.length, Fin (ps.get e).1),
        a.1 = b.1 → a.2.val = b.2.val → a = b := by
      rintro ⟨a1,a2⟩ ⟨b1,b2⟩ h1 h2
      dsimp only at h1 h2
      subst h1
      exact congrArg (Sigma.mk a1) (Fin.ext h2)
    exact E.symm.injective (sig _ _ h1 h2)


end JankoIntersection.Bin

namespace JankoIntersection.Bin

open Matrix Subgroup

/-! Words over a table with abbreviations, and the starting point of an orbit. -/

noncomputable def chain (tab : List Nat) : Word → Nat → Nat
  | [], A => A
  | i::is, A => mm (tab.getD i eye) (chain tab is A)

noncomputable def expand : List (Nat × Nat) → List Nat → List Nat
  | [], T => T
  | p::ps, T => expand ps (mm (T.getD p.1 eye) (T.getD p.2 eye) :: T)

/-- Every entry is an invertible matrix in `H`. -/
noncomputable def InH (H : Subgroup GL112) (T : List Nat) : Prop := ∀ a ∈ T, IsUnit (mat a) ∧ readU a ∈ H

theorem InH.get {H : Subgroup GL112} {T : List Nat} (h : InH H T) (i : Nat) :
    IsUnit (mat (T.getD i eye)) ∧ readU (T.getD i eye) ∈ H := by
  rcases get_mem T i with hi | hi
  · exact h _ hi
  · rw [hi, read_eye]; exact ⟨eye_unit, one_mem _⟩

theorem expand_inH {H : Subgroup GL112} (ps : List (Nat × Nat)) (T : List Nat) (h : InH H T) :
    InH H (expand ps T) := by
  induction ps generalizing T with
  | nil => exact h
  | cons p ps ih =>
    apply ih
    intro a ha
    rcases List.mem_cons.mp ha with ha | ha
    · rw [ha, mm_spec, read_mul (h.get _).1 (h.get _).1]
      exact ⟨(h.get _).1.mul (h.get _).1, H.mul_mem (h.get _).2 (h.get _).2⟩
    · exact h a ha

theorem chain_spec {H : Subgroup GL112} {T : List Nat} (h : InH H T) (w : Word) (A : Nat)
    (hA : IsUnit (mat A)) : IsUnit (mat (chain T w A)) ∧
      ∃ g ∈ H, readU (chain T w A) = g * readU A := by
  induction w with
  | nil => exact ⟨hA, 1, one_mem _, by simp only [chain, one_mul]⟩
  | cons i w ih =>
    obtain ⟨h1,g,hg,h2⟩ := ih
    rw [chain, mm_spec, read_mul (h.get i).1 h1, h2]
    exact ⟨(h.get i).1.mul h1, _, H.mul_mem (h.get i).2 hg, (mul_assoc _ _ _).symm⟩

/-- `ri = c * rj * d * s * h` starts an orbit at `w * h`. -/
noncomputable def edgeStart (T : List Nat) (s ri rj : Nat) (c d h : Word) : Bool :=
  Nat.beq (chain T c (mm rj (chain T d (mm s (chain T h eye))))) ri

theorem start_pts {H : Subgroup GL112} {T : List Nat} (hT : InH H T) {s ri rj wn : Nat}
    (us : IsUnit (mat s)) (ss : readU s * readU s = 1) (ui : IsUnit (mat ri)) (uj : IsUnit (mat rj))
    (hw : wn < 2^112) (c d h : Word) (he : edgeStart T s ri rj c d h = true) :
    Pts H (readU s) (readU ri) (readU rj) (vec wn) 1 (bulk 1 wn (chain T h eye)) := by
  refine ⟨bulk_lt _ _ _, ?_⟩
  intro k hk
  obtain rfl : k = 0 := by omega
  have he := Nat.eq_of_beq_eq_true he
  obtain ⟨h1,g1,m1,e1⟩ := chain_spec hT h eye eye_unit
  rw [read_eye, mul_one] at e1
  have h2 : IsUnit (mat (mm s (chain T h eye))) := by rw [mm_spec]; exact us.mul h1
  obtain ⟨h3,g2,m2,e2⟩ := chain_spec hT d _ h2
  have h4 : IsUnit (mat (mm rj (chain T d (mm s (chain T h eye))))) := by
    rw [mm_spec]; exact uj.mul h3
  obtain ⟨h5,g3,m3,e3⟩ := chain_spec hT c _ h4
  rw [he, read_mul uj h3, e2, read_mul us h1, e1] at e3
  refine ⟨g1⁻¹, H.inv_mem m1, ⟨g3, m3, g2, m2, ?_⟩, ?_⟩
  · rw [e3]
    calc _ = g3 * readU rj * g2 * (readU s * (g1 * g1⁻¹) * readU s) := by group
      _ = _ := by rw [mul_inv_cancel, mul_one, ss, mul_one]
  · have h0 : atRow 0 wn = wn := by
      unfold atRow
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_zero, Nat.shiftRight_zero]
      exact Nat.mod_eq_of_lt hw
    rw [bulk_row 1 wn _ 0 (by decide), h0, inv_inv, ← e1, valid h1]

/-- A stabilizer element `a` with `ri * a = b * ri`, both given by words. -/
noncomputable def stabCheck (T : List Nat) (ri : Nat) (a b : Word) : Bool :=
  Nat.beq (mm ri (chain T a eye)) (chain T b ri)

theorem stab_ok {H : Subgroup GL112} {T : List Nat} (hT : InH H T) {ri : Nat}
    (ui : IsUnit (mat ri)) (a b : Word) (h : stabCheck T ri a b = true) :
    IsUnit (mat (chain T a eye)) ∧ readU (chain T a eye) ∈ H ∧
      ∃ g ∈ H, readU ri * readU (chain T a eye) = g * readU ri := by
  obtain ⟨h1,g1,m1,e1⟩ := chain_spec hT a eye eye_unit
  obtain ⟨h2,g2,m2,e2⟩ := chain_spec hT b ri ui
  rw [read_eye, mul_one] at e1
  refine ⟨h1, by rw [e1]; exact m1, g2, m2, ?_⟩
  rw [← read_mul ui h1, Nat.eq_of_beq_eq_true h, e2]

/-- Closing a stabilizer list under products along pairs. -/
theorem expand_stabs {H : Subgroup GL112} {r : GL112} (ps : List (Nat × Nat)) (T : List Nat)
    (h : Stabs H r T) : Stabs H r (expand ps T) := by
  induction ps generalizing T with
  | nil => exact h
  | cons p ps ih =>
    apply ih
    intro a ha
    rcases List.mem_cons.mp ha with ha | ha
    · obtain ⟨u1,m1,b1,n1,e1⟩ := h.get p.1
      obtain ⟨u2,m2,b2,n2,e2⟩ := h.get p.2
      rw [ha, mm_spec, read_mul u1 u2]
      exact ⟨u1.mul u2, H.mul_mem m1 m2, b1*b2, H.mul_mem n1 n2, by
        rw [← mul_assoc, e1, mul_assoc, e2, mul_assoc]⟩
    · exact h a ha

end JankoIntersection.Bin



namespace JankoIntersection.Bin

open Subgroup Matrix

noncomputable def RowFix (i : Fin 112) (g : GL112) := (g : Mat).row i = (1 : Mat).row i

/-- Index of a subgroup from a transversal separated by a left invariant label. -/
theorem transversal_card {G X : Type} [Group G] (A B : Subgroup G) (n : Nat) (t : Fin n → G)
    (hb : B ≤ A) (ht : ∀ k, t k ∈ A) (r : G → X) (inv : ∀ b ∈ B, ∀ g, r (b * g) = r g)
    (one : ∀ j k, r (t j) = r (t k) → j = k) (cov : ∀ g ∈ A, ∃ b ∈ B, ∃ k, g = b * t k)
    (j0 : Fin n) (h0 : t j0 = 1) :
    Nat.card A = Nat.card B * n ∧ ∀ g ∈ A, r g = r 1 → g ∈ B := by
  let F : ↥B × Fin n → ↥A := fun a => ⟨a.1.val * t a.2, A.mul_mem (hb a.1.property) (ht a.2)⟩
  have hi : Function.Injective F := by
    rintro ⟨a,j⟩ ⟨b,k⟩ h
    have hh : a.val * t j = b.val * t k := congrArg Subtype.val h
    have hjk : j = k := one j k (by
      rw [← inv a.val a.property (t j), ← inv b.val b.property (t k), hh])
    subst hjk
    exact Prod.ext (Subtype.ext (mul_right_cancel hh)) rfl
  have hs : Function.Surjective F := by
    rintro ⟨g,hg⟩
    obtain ⟨b,hm,k,hk⟩ := cov g hg
    exact ⟨(⟨b,hm⟩,k),Subtype.ext hk.symm⟩
  constructor
  · rw [← Nat.card_eq_of_bijective F ⟨hi,hs⟩, Nat.card_prod, Nat.card_fin]
  · intro g hg hf
    obtain ⟨b,hm,k,hk⟩ := cov g hg
    have hk0 : k = j0 := one k j0 (by rw [← inv b hm (t k), ← hk, hf, h0])
    rw [hk, hk0, h0, mul_one]
    exact hm

noncomputable def rowOf (i : Fin 112) (g : GL112) : Fin 112 → ZMod 2 := (g : Mat).row i

theorem rowOf_mul (i : Fin 112) {b : GL112} (hb : RowFix i b) (g : GL112) :
    rowOf i (b * g) = rowOf i g := by
  unfold RowFix at hb
  unfold rowOf
  rw [Units.val_mul, row_mul, hb, ← row_mul, one_mul]

theorem fac_one {T : List Nat} (hT : OK T) (i : Fin 112) (uniq : (T.map (atRow i.val)).Nodup)
    {t : Fin T.length → GL112} (ht : ∀ k, t k = readU (T.get k)) (j k : Fin T.length)
    (h : rowOf i (t j) = rowOf i (t k)) : j = k := by
  rw [ht, ht] at h
  unfold rowOf at h
  rw [valid (hT _ (List.get_mem _ _)), valid (hT _ (List.get_mem _ _))] at h
  exact (List.Nodup.of_map _ uniq).get_inj_iff.mp
    (List.inj_on_of_nodup_map uniq (List.get_mem _ _) (List.get_mem _ _) (atRow_inj i h))

theorem fac_inv {B : List Nat} (hB : OK B) (i : Fin 112)
    (fixB : ∀ b ∈ B, atRow i.val b = atRow i.val eye) (b : GL112) (hm : b ∈ grp B) (g : GL112) :
    rowOf i (b * g) = rowOf i g := rowOf_mul i (grp_fix hB i fixB b hm) g

theorem fac_cov {A B T : List Nat} (hA : OK A) (hB : OK B) (hT : OK T) (idT : eye ∈ T)
    (edges : Edges) (he : transitions A B T edges = true)
    {t : Fin T.length → GL112} (ht : ∀ k, t k = readU (T.get k)) (g : GL112) (hg : g ∈ grp A) :
    ∃ b ∈ grp B, ∃ k : Fin T.length, g = b * t k := by
  obtain ⟨b,hm,u,hu,e⟩ := cover hA hB hT idT edges he g hg
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp hu
  exact ⟨b,hm,k,by rw [e, ht, hk]⟩

theorem fac_mem {A T : List Nat} (h : grp T ≤ grp A) {t : Fin T.length → GL112}
    (ht : ∀ k, t k = readU (T.get k)) (k : Fin T.length) : t k ∈ grp A := by
  rw [ht]
  exact h (isGen (List.get_mem _ _))

theorem fac_base {T : List Nat} (idT : eye ∈ T) {t : Fin T.length → GL112}
    (ht : ∀ k, t k = readU (T.get k)) : ∃ j0 : Fin T.length, t j0 = 1 := by
  obtain ⟨j0,hj0⟩ := List.mem_iff_get.mp idT
  exact ⟨j0, by rw [ht, hj0, read_eye]⟩

theorem fac_fix {i : Fin 112} {g : GL112} (hf : RowFix i g) : rowOf i g = rowOf i 1 := by
  unfold RowFix at hf
  unfold rowOf
  rw [hf, Units.val_one]

theorem factor {A B T : List Nat} (hA : OK A) (hB : OK B) (hT : OK T) (idT : eye ∈ T)
    (edges : Edges) (he : transitions A B T edges = true)
    (hb : grp B ≤ grp A) (ht : grp T ≤ grp A) (i : Fin 112)
    (fixB : ∀ b ∈ B, atRow i.val b = atRow i.val eye)
    (uniq : (T.map (atRow i.val)).Nodup) :
    Nat.card (grp A) = Nat.card (grp B) * T.length ∧
      ∀ g ∈ grp A, RowFix i g → g ∈ grp B := by
  obtain ⟨t,e⟩ : ∃ t : Fin T.length → GL112, ∀ k, t k = readU (T.get k) := ⟨_, fun _ => rfl⟩
  obtain ⟨j0,hj0⟩ := fac_base idT e
  have key := transversal_card (grp A) (grp B) T.length t hb (fac_mem ht e) (rowOf i)
    (fac_inv hB i fixB) (fac_one hT i uniq e) (fac_cov hA hB hT idT edges he e) j0 hj0
  exact ⟨key.1, fun g hg hf => key.2 g hg (fac_fix hf)⟩

noncomputable def stepTest (A B T : List Nat) (e : Edges) (i : Fin 112) (n : Nat) : Bool :=
  decide (eye ∈ T) && decide (T.length = n) &&
  B.all (fun b => atRow i.val b == atRow i.val eye) &&
  decide (T.map (atRow i.val)).Nodup && transitions A B T e

theorem checked_step {A B : List Nat} (hA : OK A) (bw tw : List Word) (e : Edges)
    (i : Fin 112) (n : Nat) (hb : bw.map (word A) = B)
    (check : stepTest A B (tw.map (word A)) e i n = true) :
    OK B ∧ grp B ≤ grp A ∧ Nat.card (grp A) = Nat.card (grp B) * n ∧
      ∀ g ∈ grp A, RowFix i g → g ∈ grp B := by
  obtain ⟨ob,eb⟩ := hb ▸ word_list hA bw
  obtain ⟨ot,et⟩ := word_list hA tw
  simp only [stepTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at check
  obtain ⟨⟨⟨⟨idT,len⟩,fixB⟩,uniq⟩,trans⟩ := check
  rw [← len]
  exact ⟨ob,eb,factor hA ob ot idT e trans eb et i fixB uniq⟩

end JankoIntersection.Bin


namespace JankoIntersection.Bin

open Matrix Subgroup

noncomputable def ix (i : Fin 5) : Fin 112 := ⟨i.val, by omega⟩

theorem ix_inj : Function.Injective ix := fun i j h =>
  Fin.ext (show (ix i).val = (ix j).val from congrArg Fin.val h)

noncomputable def low (A : Mat) := ∀ i : Fin 5, ∀ j : Fin 112, 5 ≤ j.val → A (ix i) j = 0

noncomputable def cut (A : Mat) : Matrix (Fin 5) (Fin 5) (ZMod 2) := fun i j => A (ix i) (ix j)

theorem cut_one : cut 1 = 1 := by
  ext i j
  simp [cut,Matrix.one_apply,ix_inj.eq_iff]

theorem low_one : low 1 := by
  intro i j hj
  exact Matrix.one_apply_ne (fun h => (show (ix i).val < 5 from i.isLt).not_ge
    (h.symm ▸ hj))

theorem low_mul {A B : Mat} (ha : low A) (hb : low B) : low (A * B) := by
  intro i j hj
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : 5 ≤ k.val
  · rw [ha i k h,zero_mul]
  · have he : B k j = 0 := hb ⟨k.val,by omega⟩ j hj
    rw [he,mul_zero]

theorem cut_mul {A : Mat} (ha : low A) (B : Mat) : cut (A * B) = cut A * cut B := by
  ext i j
  change (A * B) (ix i) (ix j) = _
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let S := Finset.univ.image ix
  have hsub : S ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image ix_inj.injOn]; rfl
  · intro k _ hk
    have h : 5 ≤ k.val := by
      by_contra! hn
      exact hk (Finset.mem_image.mpr ⟨⟨k.val,hn⟩,Finset.mem_univ _,rfl⟩)
    rw [ha i k h,zero_mul]

noncomputable def smallRow (a : Nat) := decide (a < 32)
noncomputable def lowCheck (a : Nat) := (List.range 5).all fun i => smallRow (atRow i a)

theorem low_check {a : Nat} (h : lowCheck a = true) : low (mat a) := by
  intro i j hj
  have hi := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  have lt : atRow (ix i).val a < 2 ^ j.val := lt_of_lt_of_le
    (show atRow i.val a < 2 ^ 5 from of_decide_eq_true hi) (Nat.pow_le_pow_right (by decide) hj)
  change (mat a).row (ix i) j = _
  rw [← atRow_eq]
  simp [vec,Nat.testBit_lt_two_pow lt,digit]

theorem low_group {xs : List Nat} (ho : OK xs) (hc : xs.all lowCheck = true)
    (g : GL112) (hg : g ∈ grp xs) : low g.val := by
  apply group_ind (p := fun x => low x.val) low_one _ hg
  intro x hx a ha
  rw [Units.val_mul,valid (ho a ha)]
  exact low_mul hx (low_check (List.all_eq_true.mp hc _ ha))

noncomputable def action5 (H : Subgroup GL112) (hl : ∀ g ∈ H, low (g : Mat)) :
    H →* BinaryLinearGroup 5 where
  toFun g :=
    { toFun v := v ᵥ* cut ((g.val⁻¹ : GL112) : Mat)
      invFun v := v ᵥ* cut (g.val : Mat)
      left_inv v := by
        change v ᵥ* cut ((g.val⁻¹ : GL112) : Mat) ᵥ* cut (g.val : Mat) = v
        rw [vecMul_vecMul, ← cut_mul (hl _ (H.inv_mem g.property)), ← Units.val_mul,
          inv_mul_cancel,Units.val_one,cut_one,vecMul_one]
      right_inv v := by
        change v ᵥ* cut (g.val : Mat) ᵥ* cut ((g.val⁻¹ : GL112) : Mat) = v
        rw [vecMul_vecMul, ← cut_mul (hl _ g.property), ← Units.val_mul, mul_inv_cancel,
          Units.val_one,cut_one,vecMul_one]
      map_add' := fun v w => add_vecMul _ v w
      map_smul' := fun c v => smul_vecMul c v _ }
  map_one' := by
    apply LinearEquiv.ext
    intro v
    change v ᵥ* cut (((1 : GL112)⁻¹ : GL112) : Mat) = v
    rw [inv_one,Units.val_one,cut_one,vecMul_one]
  map_mul' g h := by
    apply LinearEquiv.ext
    intro v
    change v ᵥ* cut (((g.val * h.val)⁻¹ : GL112) : Mat) =
      v ᵥ* cut ((h.val⁻¹ : GL112) : Mat) ᵥ* cut ((g.val⁻¹ : GL112) : Mat)
    rw [vecMul_vecMul, _root_.mul_inv_rev,Units.val_mul,cut_mul (hl _ (H.inv_mem h.property))]

theorem rowFix_of_cut {g : GL112} (hg : low g.val) (he : cut g.val = 1) (i : Fin 5) :
    RowFix (ix i) g := by
  funext j
  by_cases h : 5 ≤ j.val
  · exact (hg i j h).trans (low_one i j h).symm
  · rw [← cut_one] at he
    exact congrFun (congrFun he i) ⟨j.val,by omega⟩

theorem eq_cut {g : GL112} (h : ∀ v, v ᵥ* cut (g : Mat) = v) : cut g.val = 1 := by
  ext i j
  have he := h (Pi.single i 1)
  rw [single_vecMul,one_smul] at he
  simpa [Matrix.row,Pi.single_apply,Matrix.one_apply,eq_comm] using congrFun he j

end JankoIntersection.Bin



namespace JankoIntersection

open Subgroup

theorem common_inside {G : Type} [Group G] [Finite G] (M L J : Subgroup G)
    (hm : IsMathieu24 M) (hMJ : M ≤ J) (hLJ : L ≤ J)
    (e : BinaryLinearGroup 5 ≃* L) {k : ℕ}
    (hp : ∀ a ∈ coordinateStabilizer 5 k, (e a).val ∈ M) : Common J k := by
  let A := M.subgroupOf J
  let i := inclusion hLJ
  have hA : IsMathieu24 A := by
    let := hm.1
    exact ⟨MulEquiv.isSimpleGroup (subgroupOfEquivOfLe hMJ),
      (Nat.card_congr (subgroupOfEquivOfLe hMJ).toEquiv).trans hm.2⟩
  let f := i.comp e.toMonoidHom
  have hi : Function.Injective f := (inclusion_injective hLJ).comp e.injective
  exact common_of_map hA f hi (fun a ha => hp a ha)

theorem inside_configuration {G : Type} [Group G] [Finite G] (M L J D : Subgroup G)
    (hj : IsJanko4 J) (hm : IsMathieu24 M) (hMJ : M ≤ J) (hLJ : L ≤ J)
    (e : BinaryLinearGroup 5 ≃* L)
    (hp : ∀ a ∈ coordinateStabilizer 5 1, (e a).val ∈ M)
    (hd : ∀ a ∈ fixedPlane, (e a).val ∈ D)
    (g : G) (hg : g ∈ J) (ng : ∀ a ∈ D, g * a * g⁻¹ ∈ M)
    (hy : g * (e (diagonal rotate)).val * g⁻¹ ∈ M)
    (ht : g * (e (diagonal reflect)).val * g⁻¹ ∈ M) :
    type_of% @OMA.S_mo_501491.main := by
  let N := M.comap (MulAut.conj g).toMonoidHom
  have hn : IsMathieu24 N := mathieu_comap M hm g
  have hnj : N ≤ J := by
    intro a ha
    have hga : g * a * g⁻¹ ∈ J := hMJ ha
    simpa [mul_assoc] using J.mul_mem (J.mul_mem (J.inv_mem hg) hga) hg
  let f := L.subtype.comp e.toMonoidHom
  have hb : coordinateStabilizer 5 2 ≤ N.comap f :=
    generated_plane (N.comap f) (fun a ha => ng _ (hd a ha)) hy ht
  exact reduce_to_embeddings.mpr ⟨J, inferInstance, inferInstance, hj,
    common_inside M L J hm hMJ hLJ e hp,
    common_inside N L J hn hnj hLJ e (fun _ ha => hb ha)⟩

end JankoIntersection


namespace JankoIntersection.Bin
open Subgroup
noncomputable def pa : Nat := 0x292cccdb39ddd6744bcd358ae8dfd794b7188b87dbf0354ba63f011d3b3a94452a736d2c77de5fa13ea1ed4ff73937ff932d1c92e4888defffafb272faa664d60ff9e926c7cc12a9d08dcc969e40ccab7f4d5cade4438457e55e45898557e25117987a2900260002b7d124cdb71f62d61b33cb6dc78763f2eda9e8ef9465fba6a4ce967938f5f9387908a038494b072d22cce3d80b160e9a84744915ed0c7ed5a417e818ddec6d04c43f6a36d82f5e457d8b4a7b16480ef9d398c292edbe45bf0350b1b96db78f4bc9f28b2a4bafdd0eedf67328b97af934b25a5aae15b341bdcdda10ed77b9746e2093dceeb6240a9d18ad83ab831c54ccde148b0438237a01952f26b1cfa67bc12735c96086196e16ae44bc1595504836553504441052121081ada901ccbdafd987d142344f885a302649d538770f79c16eb4fd70d49fb44b9574d20171a914f20d48af80ef0aee674723461a862030ad0365fe8a893f02de37313204bfb53b9ba361a1ba4051c8e5f25706f32cf524e7ec2d290de44d6ce931b9592213d18fd867f1615da605c0e552fddefc8b9d6a7c78620124208bb8cc6cbccd2ee80a4fdb6542ae5a2cfa68f16feedb6557cb270cc3915c1c272f886a2f21700566e413bf95bf083874292896ed0c3d8da171016a4f0865818ae64edd8c3ce045a1d5d23fe9cdcd52b179c78d6896f050b024c080979e5da589fe8a18b24c3982d4aee3315d2cc0825fca66c8b37342dd5b30b0ebb6dd3bd86cb083753f3a399ceae34d42f02e85b1daecdd86cb8f7f7965a11037c3ddebc53aeb5617caa45056e82aa990bb8472d2bafd39f8982405ee5c52dc3eb1f1f5fb1783bb7ac74e813a145d881f03460b7b6598a665a30fff5bdcb2e046cac2af9221c8d18db0c88d46ef40a913a56dc4905186490d1de22f48bbbf3343106b8a01b5509376c159957cc259d5e3139f1fee6e1fc266081e47e3e5d4da2ddb0f1e9c69adfd1198dc56bc01ee6122da9250363fddd9300c138a58cd36f94b735c66612c801eca7a3fe50d9bb29570f5690a138982734b12679cf9e9d7267feb0a8506ba724938c4479a99a5861002aba2737fba88321581131dff754c867e2401ef72455ff829625db424666bc32134ccf87ba4aecac953d00f25d98175cfc427d32ced421017040f6c911db603519ecea981e63625891fcd88ab743551d57d0c48982eb5600b02b117936982c7079a1e91dfeb2aab10222b1e1c7b1f662659cb5d312747b80e72d6f816515549b0cfd0358cc687215aeebf0edb42f506acd8a1d1918c4f1929cb239d5f52752c247c669de461d2dec0da56a6d7c5e4b30757f6ef63e49230f813e2179260681fdd1ea1e3de1428e1151cfa47481397fb4267f83f1a7de42fa324f139cebf45c3ec0aadeb627519c796062903e67d90b4e978fd1ecae99ac7f289a81f5e5ee783b5928bfb96dc4b59e0b5ed32751dc79965fe189463539e5333e619c4b1ecf30ccc9d5312a8569a4500ab8b5ac2d5584e17628cf58ae8ab909a6c98336b41d23862f33ac58cbf8a9d3678db935282d75dff54b35942139e48a4d15d9dbbd31d01c9e5a6aaa1cb3e42fd6c45cacc86c9d3501e0955d0f0db0c4b5baf4f4918ed06158d9154e64e112471baf56b243859b17655eed440bc86e37901a1d5dbf77383bdc6bc9ae769c687d6b3db438f2f6c59ccf72c9373e25260a94ef69d70bcac7adb3ffadedfba7b498776673d36532db3dac3b9154813feddefc4fc61d20367b96411c0c4f8740313179c41a5f8c01bf72f5d7745a9e204985440f6589a0c6788f76e8b1a4a33eb5db94bf92fdac7c0729cb01d34c9d0102b1327f497a4e8c81794984c2c4582a34fb34d67532cda659ebef490788afdce8b677a1f92e3d3b8f08c7c4b8644d514d84ae91ea0296f2db0c001df6041cd18fd5bba5f212d6ed779f4adfbb2e22ce2dfdf59037224c955d2f3352afbc1bff697c01450db7e0b8d8d252f363ffdd90073d564faeb9736ad6031a1574a0ede698f0cb1000578d634e141d1c3ecbbe652aa9b2e8f66240252b43439118b4f4ee9e995da780020039e3ec321d96f850000000000000000000000000020000000000000000000000000000d000000000000000000000000000f000000000000000000000000001f000000000000000000000000001b0000000000000000000000000001
theorem pa_unit : IsUnit (mat pa) := unit_of_inv pa
  0x9acb49e75f1dc6ae3bf2c337f5c2474a6c6ae69fc4c4b9b500770a91c4cf4904b2e509be19e7070f6b4acd25b42cfcbf0d84717a4325707b29d94de6695a053056288575b2f2ad2da940c24793efc4c6c22c554402795586a8bed7cb8ce67cc3f88d68de06bc89d0e7aa3742290a3ddb3995cc2b784e9ca9dc4178ef3fc4fcaab63702d50db3cf41223786a474627cf0a9cda8ff19f359d9425342ff0edb1a8e8ef106c9b834bf988f692b356b5925d42d797b8684b07cd69c85bcc58723b53fed7f8fc9c8a1366f9505aef36fa5174893e0b19a3708e7e434d62d9ae30e4f94cb9e08daa34ec48a10068c29cd2e36c2fabc2f7ef77716e6c508064c361028cbb9b29b760c5621df777fe473da9eeae9b6ec23456977d1d99502a6d3fd32b438a69940b7813b00addd05ce0ea0c1edff94c1f332119e30d45299841b1f824e6018e91a131052ff88e48035d7fb77de55637c52760e6bbf406d88e222b5315bab4093dbadfce14c0675c2a7e5cdfb1adb574c80006ba8d27924868e036c9a7cc8701cf2dac848aadf47a41ef89ce6e15991922d657d8d724f01702d1b80382b1db22c8781abb577200c6dc8343eb3cff4f57676b1f30ea80afa3d692f560504fc3455c090b08704f3e01a793e008c16131ca899102224b3481c1cd53215f0cc41486dece7d3583be267e27668419039b876ba5dafb2408a6ca3fcd5c723d261f7b1768f09be7cd3355808f859c1a341c420eb81527897bb6766b36f85ad2cbc6dba2c288a4f90c2a7ad5f09683576c59b4adddc7e04c8cfdf8858e57fcb133ad0fd19d3142b192b36ae7616d7bb07e5807d7bb5c74ca9619843fb482b53d3a382c6f990acb2796b9705696be3c463aa129c573c66609a4e31f7210ac17576635329b40d8e463404581f8fdbd935c3395691869f7edbc0218bc7abcf7f4fca390897d0e4aade7a2037f437f92f3fc21c78fdaf21956d37129a027abd40f265a36a752334a87a8375d1e0cca25a9e967d1d0449fd6798353568bc40741e99dcf6135906474bce07f7880f2d1f69a1a55807a963da45fb1544078421761aaeac81a9fd0341533484a296a3c931a5f324ac2852fe48a143d9634f4f8f8c071268cb478eb52715c7dd83b4c623c1011eefb542472fc512177e93c7b6586b135c65d9b9e4fd515010423e593512fcc449a1bcf8e3e1db10ac11c53904fdb1c4f29167d3201f68cf5abf521b6b48d5fc7e27d957ebd54c25d522567f4ec17648256dd3fa89c8d39b1e7f956700d32c6c60089555fd26dc588b09589df0d2f48ea237ae8d9d0df50eea9c9a03f9831bc47e5df6eb58fb4cd1e7c52cc2a93194d4430f05040ed6118088b5181f70c945af7c76f1f009ebfdef8070f864c0ffc7ff8bac7f63dad94b197f8349603afd267df3a9b2d70c5c9589be1c5e966c4d641d133b3622be323dde0fc8bd257b82cc370304574922d00429a79da2d67bb5369a38c603bbd63e95393fa9064477a7bd02ddcb45da9c691ad3be45244f573de57da3c84aa14278d62298f35a7fc6ae5cd80d212d74c1e47b6cbd429647711701fcb6280176a5a930397f23c6019ffe0548199c9e6eaef618aad2c7d72686e057207585ee4f270fcd7e33340c888ba1bdb5315ec3cb9d4da93ffdf24aa49f2f95ae5f75cf39b24f07aa5304f42346a09c995fd7a185dfb07b33c9b43e28e4ab2bd6605dfd3841b157cc67eb06345c51fe3571ac1612fb20a434f696a089b54e2a7e8b06fabd546e38664f967aefed1b9541cbe847f926df826c1e3cb4fea078a7f8b46b0266d3a8a66968b25ea29c15dc497b012abb6bea62209675782584b51a11910c588dc6526751ca366fc73e235cc4cbd954774308b335cb1c57f1edeecc5e983f9a75f114571dfd6205cac051434fe9de89c958cf100cbfbc66d1bf396503f4aeba58f49a08222ec0a90c9cc4b96005ba81e2a42fe370601460c866a2d9296f8999e6b7b58cd69cce187c77fc5507fa814d1f580a1b3064ddaef447fa96f9321423c6bb79863c6b46100ac76176a682951262a50ba0811317ec03add3b2defadf70609ef08bdb373364ba1824c350000000000000000000000000020000000000000000000000000000c0000000000000000000000000017000000000000000000000000000600000000000000000000000000180000000000000000000000000001 (by decide +kernel)
noncomputable def pb : Nat := 0xd657b64c2c0023f12320fafbd122fa29a3d7ea21a33c247af50ba9b6aab2973449a7cd47fea61b96acc286167f8273e016c6bff48ad62df212063787e95d5b03ed18812f6ce140d27f06d53e2818f8ae28066d926da0bdb137e38b0296b1a176700fc674c9dfc653e0bab9d6e305a4993dddd0bc923463a1da785e09787688eadb50bb981c9515420855350415658b1167715e5c1d9f9de4af2d55f681b6a14ef97988fe3df9364af438544a312b651b52a4d025fd2be4a797b4713e5d3448771a603c5a4698caef157d0c58db2b97e62089c998a55115e07b8ed7cdb0a6ca23af70912d630f07792d624e19ef9bbf63e03667ab5d5d9a4ca98a3ba26186d7e98915e5d99962a676d59852ffc158a5698475e11ebe8e1b3ac7793ec8de8f3697307bea2bcd0378001ec3375feedd0e78ee38792a34fbb3a3f65601f606220e5110c1e96c36f84d63a4c06626a37367b6384c1cf20d1bb15ab56d2812cd2370fa3637950de5e4198569ec4c1b022713f467943a0198d836ca66bf20ecf6884fb0a5ab8dea50595c9c88a7b6b118ca311917cd33ac4471bd73c96f08ef6f3d042f2557567e45417f1c9e24ef718a5d28e17c56045a9be9e7168d2508bd803e89003ed666f26521a8582c3e686aa9b62e63cd712186dbc11d38c2c65ce800ef42667719184d6af1314837ff6efd7b5c4a3079ff64463c85f5811ecf4c51c041c0e2545cd569ab310db641d17cb3ad28b1900186854054f8d7d7cefe43ca4b4e6a671abed8abb090e95c34c3352ce19c0316055f823ba9403e25c271197a0045a44f183e51aca3109b5e5ea0a0f818c32fe6112f0860a158a4d1175d0c3ef85b74b919f4c36935463c6b4b17a1ea3e731332d24883f87f8d64a34767f392d45640f2aeccd1975e81ad7f2fd0497208eb3c478b398640cc4ff66e618aa376a631c4c88ac2178950efc1031cc32d3ce9a2fb5ccb327eec7d9539e8995764ec83f69470d3fb2c59bb0ec932f6a40c0336cb4e16a0f345e141c825b6bec5fa0e38ad8a4c4f9aa75a5088ce895e138135b38dd118b6f9d4a3e6febb76a10c722d62121b82bbff8a86253fa7f021360b55a5adf70b550c37a6867c0560a053c70792fb90fadc9865b65ec3f7a6510cca8def3ca7137b0a3b90263407d2496cd595684a050de1150fdd4f834f15942a717e1e828b5fa0cdc489699c1662437188c1bb9f2bb1d1c0033914a455e3f230bd4aee785bc5d85daf7a7da957245e9110bfa640ad294093995df6cae84d3774e4754eddb8ee16edb990d3f5f67ae6e7b321d92f5fc506cb24e08b432e49e88c3ce32246339535a84d476995dffe8b64a20fa01e5dbbd123762c6dded401f06a7b97700dbeb9db71b9a44e579694490fccbfa430f307e17d06a0331de2e353a50b96f65ff52bbd94eb2494569514179a63de9f7660ea2c0581559ebd2b04c800a254b433bc500c35c2a31baf5663a508ed6b9c74952c50a3d63c7defcacd94349170edb887e4f6542caea187475541d15ff6c689721aa8f5f4d0ce449586d488d3dd4710cce56e99feb2f7b4b471b38f5e798b7df437a6e62431b72c6d7ba161919664e83e28d9e1896f208caf86d8c7764fdc5b35d59ed7bd44b4ceece76fb7eac959ad4b087a1df032a112f15c5ffb070c76436ab008590c32ee77dbfef3963dafad8ea0fa2f8e5ee5e0cf5504e07c2bb713e40a27ea8e51fb475b314dadb5f5761ede1bb21575a797173b6ba270dd87dce998995950f659f0f0a7db3eecb1f1709f5cf722cacb44c743f7293d3ee21d1a5e47a7f53bc0496a1aab8f49976ac663c2d2faaad4dd0d28ae0cd065af17f49218cd4205da71ac56de814efc8600a0e8a12aeae236fb9c91be02c9df455a0756aae3dc8a238e554bf24748bb4a9c6aa39d6daf7c815aba11857cc2d5f15aeba1a632062b4a019585a13ebc64a590a747075ec42a634fc691db481adb09a32064b71f4736de9ae338d05ff314dc97108e6d19c1007f5b98fd85b6b8358b86f4b3173dd3522b8f712cda2a6b28f4c96e2156dcb300a7b5cc177ee85d3682a6a777f6e01c3af50f1cc0a59fad2e62bd6a5800000000000000000000000000200000000000000000000000000017000000000000000000000000001d000000000000000000000000000200000000000000000000000000040000000000000000000000000001
theorem pb_unit : IsUnit (mat pb) := unit_of_inv pb
  0xed5a4fc6704a767e03f2f13ad05f7be6bb2f534ed114e3d77abfe6bb7ddde661751b369679ba61d10475ffa6caa652fd2d6b7643eb41f1b267c7b0aaf608f6b9535dc922a1849e4f8351951b8aebb9e14eb9fe4fb2c2fc148b5b8401313cdfe9451733003d00661108f3d4c654be850e4c36cee02625b7f33f81ea3461ef50a224c0ad19c0d070a9170ab9cca8920fe9625ef2a02b7829f551deca738689455c3f7cb2a00283b438528a9a0691c527143b70ab546d529ca07066b2330aeb41b039133239ffb9da467c9d07beafcb521b4a33b09900c027909b38bbe52874944d94213337935915882aa0301a00cd152d8698e951eeb27b00efb32ee616e1eee1b128528569193f28d77a709a83250ca57c8b02c225d6d37bb5a081e203f5fb7fa1bf78418a6ebbfc8d0d23e0af3eedc0eba5d01ef6c277a8273df48c76f1bf6b5c80ea6521b601da7932b65c38f6153b6e33ee1f275d5821d40ad0655b3b17bef45aeaf00d0da23fe722fafccf5a157c6540712c34e9109f07165937d9ef318fda78980153437d5135aeff98cf18d6d0e1b59182359d1ce0e2300ca94cee08ed22c0906cc8cb8f0bf13229da465a8a5bcf126147a3ec2a354a15565bdf362ddf2015004783de1f1e54b9ade82de6b291e24f02d4248fabbd4dd0b017b9c88fa6dc30ef49bf436339617a6622f765b7bbdc081e2ee18cb4df74502fe8ecad717432de1726b1f3ed3fcf272305a568aa30c9bad45cef71a1678c12bfd65e148737f6c479ed92e696fc4b802e8bd9c5053e2e73a594d4efc0232fff9c3388e51321c263cb4671b7dde8f9ac59c1e158c3a7332935778b0a411fc0e806e9dd50b2b0174b861a2d2b413a49fb3991ec2079f15f4ab541b2e48866066a936f7da5847894aa663d7b79ead97643c4b813f3d310195fd6b0bc7c28dc003a850c4c4c37c2901979d64c33c436ed0d1e2a11b824e0f2528ee1ef354bf891e05f0e1b7bba30c86804c43182979be96b40ff518e97545754a24ad0e5b5b9375824b3c52598ac3d1a6a0ca734c32280f4e5bf6a15eb05730b6b11c42cc7821397d9c239ea83c259394708e3210425a5eaa9983ecfb62c39f998e98e3398162727f9c1cdaccd2da048b2a48fddb799fc9a2b9fb3ba6c11c78aaf7d9351ca3ca340b3df14fabb5156f116540b47ee6f920d2403c04f88d1ef09701d74ef712b5561abfc637f3b8137f4d80ce0f8891060eb433ed584906f30c82b8c9d53723847c41e64014bc651cda677b05e3ba01bc3becc3fb5034d4b65b0811a2fe6e1f1928ea93bf0f46081b879df1a0301ba5efb27bbe16231b7f02c31ac3a487a0f62055ef6d9a4f92fe339d72550125d7c00a93e6db4ca7743c618081f801cb9ce029928d5b75a31206a828d355da61c979b13c6a19c8a08f1f40b97292821e03291775d9a4ce2fb67f54c519cc7500d7f2a5b123471c4d951d05b529ffaa1259117b2db5d0a85686ef62346be656d9fae65af6a2240fd532fb3348e74d30a526e27ee2f39a8d85b60edfaa7ae76a331a99a0dcfb45c2ed042971b456a514364f7c30904e378685535385b300534927c0b41bffbe675f1cd92a188104809baf52c814bb9e6bbd90f4411bf5280420318136b6234bca6dd28c2ceb7106833fb4251aa1c4cf4df3955d20c209ea8a83ca1a9e5cda449313f7ebe9d35e99eb3b5c9034552abaac62474b91ea00e2d477da635495b87b7ed36820106a12a382ad68b441ebd456d105c7d7a4f4ccd813d160ae5f554dbfdfe75771c1b43841e52b0cce96feac1b0d5fc13aca999008c4691cf2cfe17cac0806a88d9acbf9f8ff2539ba3df6816552d1b1546fcd03fac19bf24e0808d1a5e955618f769958f3d0ebb3b755941a0025f6ebf1a876bd8011d25df86dd487606a7d552526b9716ab29103738736198f39f1c5eaf87faee0af9757c2a0761ef18ca0a38eef732265642000e05cf7380463cb3713780e7ef35ac83953ff0b9f6c1a05aba21cdcbea2dec207d987502d59571c271645fac31d8bd01cbf8623fb999143a753fcfb33af9f9711ba9020f9cca3bb7b1493b744254ffecbe14d7b7dec12000000000000000000000000000200000000000000000000000000017000000000000000000000000001c000000000000000000000000000200000000000000000000000000040000000000000000000000000001 (by decide +kernel)
noncomputable def ss : Nat := 0xa4a56e1eb29b5600ccfa216ce68e8c272f99298cf93f9b2cc7d78bc0db7b9f02c4cd983b564a1fcc4e2bd88c97ddfd6c9c150535f1713da7df1174a8076c26aa77ec766aed613b105136be693e95fb60b6679817d86e3b8a79c9f08b31c9de855f64c8406a7e77f559bf3b650934e5610088216c5f5bf11f69de470c06c6bfd2ba1c3e3975fa801de4fa3cbc4b985a3226041c334415fa5e67a12eb736dd2690aa8bde8f1e354eed0aad7b2e0f49d65f5f0c4ce1f93cb7ad11a4d6cd1aefdc1726d701c69ae8d5a7e4fa0770e398430ce8e6a669c0c47d7bed3e99d778fab706b1fa02d62444883721bfa2ee76aad0171cb6b8c204abf2e5dd4611332138ce209fe24777e639fde9b4fbd109ec88e011944dd7d4168d0874e8c6b2fd8f80ec60c616bea2bcd7588b5a997bccfbab18a36307eaf57151e02b4c821bd25b897d77564eb1e757c954483bd70b65ed08f0adb7db5785ae6a0dfc375f03989ac76ca7114fdc28bd4f16411935e9928880967622e73c7dbaaf24198dfcf4e4a3ac196a30f48276842a2217f9584febfed5388e723650e0ec20ad64396ac650c488ab0210942df03c70f3f630fc8deee212a1c4cb5fc478df610673d6259ad6a1600dfa1b7b74331e178af0433723b8e97eb165bc3d59edffa192f2932cac796d332603603f4f12dd9b5b21fcf579f0410212b3023295bb6467253e17376a6d1c114cae9822d5dc3ccbd96417707cf919424a91dedc88ea9030b9410c8d940a336536e5bf17c82f88ce17e580ff670a6137e3e714591d45932952fb7f294b8d94a21416d2c534a1dae7bd240a13aa6fa6d33d6f432aa2ce61196ba00d7e1151e213497db4cbb3a628f0b1ca24d664e27a2613d96fc97dc2d6f255beb11a98a2a272ff61ed0a370d15870b319aa3415dda8f827e6a42dbc7e47f52784dda75daf53143056f8f37ab4665e789e583e80e92ea4d2930bae11a072a2eb21268b46325fcb9cf40f005449aa169aa824b6a79211f00664fa90146e3e4ac2c46a7eeeef8813124e98bc8771c1ec027f95768ab79d3887f3d6a4038fb78460d03b7af18d81e11ddac9e929d9ba2badced451354892da4149510033f794f3346fce001226c2a95d5cbe75a197a095411da71452ba5b742291ecb9b6a46fde962d4915e0afeee12c7671961e4cad5ac2424f8c3636fe7215123032d84625d6fdb684f6c8a8e513cf6f54215c5d4c80d0f71486fd7f6991928c4fcfa230a6e1dc307a67a2c12ce6d140d5060d92678173563e6f11a6dc39c44192f58fe879b46eede4d7d7ecdbb0fcfc4668af2a93baae1c68e7a57717462af575aedb6dc0f2f748c04c732b7052412cb58e73518010c0ac89f77bf0c66a8b367f0be7ab4963e2cf46b8d421c01881fa7f50c41a8bdd8e0d7c2d90c3b4fd5c67aef69719e2566871e7e1fa7b0d3a2a4aef4795b6769a50c97cc37f3580dee98f0e6f90df2e48e895c1ef2ebd1f51e15b03a532ce58ac31101d87ffd9c3de39ce3fad0a02360f746f69189e8e27b582353a61da618a9cb346772abfc6056b3c3f613b6786374f5d5117c2187bc8ce8017d7e4781fa699e523aad2dfeda202db884c834c954f4ca14d543c57754824cbe552881a86736bb288e38264eaafd7ed32b95ef0f5d21820e7861abced51b51f8de57141276820ba4a0d5506f05fbcaad59ae265ccf8f72d2ca98cf91c271632679df15d18e4baa0b4f265a275d97d26d0bf6cb807d54fa968fff7d6f473bfcbdd8f1b460bea3381a45b9388020ab399c52049823583c3eff6cb34009189484592ea0c7cac6862676d9819d1921af1f7ba5ea681409d7cca46d6a95c006bcedcff92cc20be33dcb7b4941a471c8349fcff100c2bb5da7c77286cfbb5f04ffe4edb77484abaff23f76fb38a8726da5fb0015760d20933f430da3f638284eab2085d7d6dd58b946bf3c6bb719d81168159506ad0a2a4c73367377e5477d87d3f7fff7f1f4e00cd75ab73993eefd512cfb1d1b4408c7ea4ef940fb0438475945c71f69f310d8cf379caa530078b6d677f4391e181e7a97df81a603535b342c9c0dbeb51dc8d4c98bef6854aa7101000000000000000000000000002300000000000000000000000000100000000000000000000000000008000000000000000000000000000400000000000000000000000000010000000000000000000000000002
theorem ss_unit : IsUnit (mat ss) := unit_of_inv ss ss (by decide +kernel)
noncomputable def xx : Nat := 0x7872f01290bc31f31bde1bff255c545f0debc988d8fe074ec6a8c4440800e4f0dcbf4e2ddd01fd51d4f97251dcb500010d5e2743a7f5a5b553ab78e0f4a9058424ec1b7ff8dae7768f6ec8522424f93d83dad0d42d0f4cbbb481a479963f9ecaa8026a31d6a0174608dbf13ca81fe9e2a69b9dbb7cb6765e5273d14da556018c2bcb6f728ee187e743b2f52991899b2e24b7c53b29996427117bf05949cf5d75ccf46d52647d9af6e1a7981d0da7538f4ed53f748ccbca362018b38301b40d0ca6809d8a5913a6ef84a1ac5de1da8eecd093fdb9fdcb33a797bbbf2a159ebe1680612ee52d4ab5810df2a7a5d5d8dcb8c60749dbde43c770a85f3f5072c965269abf7598025de9904fcb44ba751c7a0c468b74b142183d54a12d3153d23c8b0221658d3d7e88308ddce815e5ddadb44fff4e8c33145dd91dfe79eae1419ab496eef1ed2b9ec6a0d2f77b2651c7769038b55b6463404aa123d750980f7e8a1a15af2e1689f91244e1057eab4129c61ce6a668fd2dd877b8b6151f6f7207edd65c6641f2e3af1d1bee85658b3479545b1e782b5b65883d8d3ed19acb992cd447caaeecd02bfa805611c8a15bd3c02dc6c23e2d11ef77c2a73ac51dbf055b6c6be37cd4b007a6afff3a01894cb9df0f1f2b6f51f2bb055ab21268d0136715c9a617a3917e3ad294467bfb4f903f9f6ad5067198142eb08943d5da724a9e97811aa10074067a7aa94acbc6b160d8471f62ea014e04f7cb92dcef60bf205fb3739031f902385fd9606975257d100278d2a07829aec78f42a5026806794880e714cafcfa5bd75abb42136878fe87007cd4a4bbd9742d01ed5dec18600a119cacb50c53f5d8aeb25fff7d7970e4e06b2feaf2dc37527d6da363ca8fa0e5b2751ec26ef28c81569e17b11081f8802bd5b0335ab6435226c347a9873f12818821af90567191365fbc1009bcd3dff6149400b3b7ae6043b0e6fd92068938cb1829cdb80d4c3acda2756ad65e4bd0f23478f91e2b7eb6145b115d5cfdb87d6b2ef3aa17bb4f5f6858e68d8e9cc8b2442f9bf35248546634b8ca9504b81a0f631530f2aecddee18309b9059bd23501c2b3eb64ef3f7700cd2f9e05b039a81c38febc61458b12a58b8bef724b468c5be09340dec6021b3066589c3c2389eeb1880da789f9f5ca872f48c3bf6ccb3f78a2314be4c01559778a38bbf7b444578090ace04bbdeaee06981b02af0cbbf7bd360fedf1e225fb3c9590760e1f25c65c84e846e342c8e19a87d358dda97fdb3d55289468ae78deed648d9476bd6742a48ef90283c1fbf3a554e84cef94516889e8751457ab9f431c0211716279ad472ff39d3201c9201860cc38291a3fa5f1f9dfd65e5d3d8e55c0867aed365e2fde700388fcda78a71f49e2d1075c5a14c1dbbf9a76f21a6d6e7fa6f148a828234229475ae9c66d79a4597ace5599914306079efd4365eecbe19a98dde4e24864f92ac2f4d481feb7d984911368008565f3f5e4ae47eb3caa7a775d0d7b1e6c11caaac3aa574f38e68f0adc1c0de91f949215f3c612d3eb6da3f127e2c35c2a14a2937318bf9b5048c5633b7027ff5e1ff8832ca48ea1d33d4ee10b5ef8708bdad6fec93033ea058955146c215650eacc6d5e8ef8a5776610ae273749c710cd6934b16b757d4a188bd4458ac59076fd1306313b1c25aa862f5f8f456bae3e66250bbabcae15963623590abf374fb7a35625a910f6ed0517c4fa1dfd56ae2199f1bebfda307fc13be59a880a005b35e9fdf99de5801e8d6abc44a641e54567e5eff556425eecee89f49c3527e3cefaa1d47d5c24bcc9332d406e88b34e9340539ae2e56b15cbafb137613fe6296a44bd32a9bd9fc2e7d220d4a34540111b7be9c79a9044e7eeaefe1bec0df63391e503dd0a51399a6f50ede2ead68092526b7753bfc9f6cfc88695f9ec7a1cc67b94c6f53170f9a56a9a4cfc67305a3195c6e338e5f21cb88e4baa710b08fef0d6d4647ac275d92791dff8c5116052dbae51c8e5cffa52d8b0c231d39e1147223b4c6bd4970d890a7a8a55adc154aa96a8eab5aea40029563222ac26d591d15f1c29386153a6dfe45a00000000000000000000000000208a9dc3fdf002f973f829db52f075dee5d7cf5e87ef798818cef35d9e32730230b8fd3250428fbf55e8fe00000000000000000000000000035311d44ba2288c23dc44e185c87b
theorem xx_unit : IsUnit (mat xx) := unit_of_inv xx (mm xx xx) (by decide +kernel)
noncomputable def tt : Nat := 0x1414255325f1dedb63f2d3b02a3a8aab81c8ed66a4453837f46b19097501215f3ff452e770c1ec55415726c3435343808de00ccc6e6c39df9636229b49e243b8480e20a91ff66a928d872536517da42853000b9e9c1f3091c2271737733593ddcf8d74cca79d9b8fd1a6131bafc539317be59e649c8a4b30c39af93bed9906aaf49e85899d7e2320d01e1bed1daa063d4f51fbdd9fb1bee342e9665b3af164649d475d3a9ed6a368f98d6b93fa504d50a4651dcfda09cbc48f56ab316f8f38afc089d3ea252a6cee5f6aa0f82d0a2b9336bf60954fef02c1d5123426bf8357d95b19d96d7b1b3e944542430a486028e6836b8c5aa2427f6c5ffee0ae5dae4b35f26ef39198da3141ebf1b7ce2ff1a2d10e14ea0369d5c3db080208200b96417641d451c858ede18cd0753fa3c2d2a2dcff0cb567e9de096ea9869ebdd828c5dc1edc9a070aeab564f2756d464a5e7c9765321392502392ef6bb2bfc3ddd579c74ada07a98cf75f4e9bb13f414cb0fa60577af44d5ee1959ab7e56faae8b8fad66e3b58cb1b082976c531c16efe0944a256a6cb047d644dba23ca0f67f313e15827ecafd4e42d662cc67018ee50d89af705cc24f823132a4744538aaade3535830f36573a050b6caef7e10cdaa3e0cf662dc763e64151167fc18f74a4e20cf03664dd52032512517209079b8f8f28a2b7d1049000f130299d84551b0b08ec87d972a429d3bcdaf7d8bf32188c2fc86526553c8da2c977a3ff27ef074beb00c0fd638778622bfc67d674eb6e9029b1e836beb58bd3ca7c689ed62e4c69f3631a87269476353401eddc5cbb0c79c8790ad8cdb6769b3fe1991149a2b9fed313ca8454ac6121d0f47e74d3e2f9e8c2fda9d15cb342a1e38b8c5b9197c413a63fa1db0e17ecd8abae009ca75e7c6d6037f4e1756117204e0bf50a49fae7ee34770e8c9f9a1d9ad7b66d2702d041c9c1611c954021cdcd6a239b0c3cf9f59b4189468e9823c3d4901837e8972169ead62c7927c98ab6726c62ece1f4da7ce86e800119773cdfd87843003cc473edfe515e8617420351b4256bc4afaa077edff6f0078780c6c0a4f0db6c07d6d4f5d914a0a35e7f6ca218735cd3ae679d38962e3f46df3d8aac52d58d771b547f1f0a844fe8aa06a85e2c74a975143f5375ae133ef99197e288571a657185a07036b7b6e7a436283e5597228eb13a91dc828eaba1b98af30a9a2c518c09a547b7fcb0d5fb76a8232597db0c5d4460a21b88036d4c2ccac99d5ec519049157c4f57e9d38763cad0a41f9c7d90dfba29bcccded3f2f2f4dc13035b84a2a62dabe60a9b9e1d019c8d0f9c949b074a0466325d2f25da3c23bd2cf918b16f5ed68a70a13f3b989eacfeb15691cdbf67eb1ed58425e191799e11dda0f1b13b99bc936221575f812286f5a86629fe64ec0e5f46b175c062db99e33d4d427866bf4c16fe48fc4b71a383959d912f9f0ea975adac642f1e4038b11e132d6895091513a374497b4c984cf5c5b2d6f24e7cf1678bf6b2d381f5adf130511cb147881f8796d3710be7a25ae59dde5da8f083fdf9b944bca3f739d98e202c7a21502fcbcec307e179e15569a9d3b4573e32e3e823d47637a2f2cd397d714b12fd173aed7d1bfea16a7e1ad3353d43a373d6541995e7f9454271e686c90b6d2f2cfdc06b46ec8d7649fd80f4ee25120e4eb5dc5a09f3128eb213eae3b846b6bf58f1debe651a9880361711a45e80eb3200b301fc2bf94a5394f68ab8f370c1ca5a608031d05f00c24666bc133726514278767c55873a73e40bf11b4d0ed708e192a40f1fd373f3063a7c19ae07214601b3a285fff3582189c1db748cdc5423197242a0e2b1009a38bc0e8b8dd8940c9285d78d89efd3f756cf195fd05f0764098563a23e17093efd8824b59339681f3698d8c1cb7c0807e0122363495c4ee094b89d2d925d361b6da489c0aa4913997ca2b7e907370c81f6319f92b8fda12b61e8a8da67c0b71843f1143a93374b6801ec46b6e172e887f8ebc5d4e3c6c6f77979f7381e9debf2a9d77348280d53d703ab0674455733519c7b5abde367edf530163f26ee4a5171f3bdd000000000000000000000000002000000000000000000000000000100000000000000000000000000008000000000000000000000000000400000000000000000000000000030000000000000000000000000001
theorem tt_unit : IsUnit (mat tt) := unit_of_inv tt tt (by decide +kernel)
noncomputable def emb : List Nat := [
  0x8a0481afb330df3f58bac0d24ef0a3863a4fc78eeffab3ddcde6c1e5a13029e07ddb7d5fa9e73a5c60a08c5fb77db61ccb6da3380591e96080f7f6df098a74397623f87b22d1e3c7f762d414d84e1517ad1026bc0df3db75442140bdd734e7cf1e91fd124caa03fc38a5dbca693eee51cb40d6f3a64ac373e4cdceca94a65e1c8c142afcafdf2539ba75ae7e52301693052982c1b68b547fad8d9a4ad73bf1467c94b2d345072780048161a288d631bb81a29a120f4055b29b130bb9f251dc118c1af7dc2156c96a60da22f1eeb1e47c927f5aa4949f16679c911d2c7c0d6df884193d1d934143a3a1ffa3b8b17966da927964c8cef9cac8559ab8891d617f7b182e229d6e1bd71b9546a9b031bfa120f08ea58af76f63ef23be23837ff212a7889c880abafd2cb6bfd97b70b35ac4a40abd827a51a77342bdb57a5f8c14aef1a46b55619f297d1652f252fd71d722fc4764fca6c0c86aa0d795d6c8949d436891cf836d89f658112f83892813e0b16a9c7cf6f9864fb24759866040371ce514e515c2244978f61b7c04eb4a78ede4ec6209d3e16a4b17663d09ff8ddee66cfc79e1064b8210315e6d94d6be384963d498deeb245d9bd5d9d1eacffdf5fc6277684d64a4cb7f531f0a03fe0f82c0949322d30b7fd502019ac952015ee09b176a8cf028754ad820a4cf09c5bd4b10b100ca6e5871e473a8a445cac20da99307bcabca512ed968f76b4da39e2f806d4e1b8c4100fdcec4a06566f51b80a864525cdd4364823bec6132f79e98ee859eb701ec18b5b4ef9ed44249d8000e394543e4dc35db37397cfc2b5d18aa8766b564120a0066c968da7ecc7ce4845a72f79653702c8f95a4b7955abad0a1ebc0c32906bafaf41854f738b874bb510ac32b87234589e31e1fea06ba1a811965da530bbe7f51ee5a2f55ba77097e97b2a186eafa5e163ac548205c58bb82518481511c69461ea86295eb844524727c50d5144ce9f4473385429e2e2197ac86dd19056a66da9df36e6f42a744f32d7eb65b3b366830bdc2d07e9f9336b334b2c2a5aec83fcd26cc27f7a15ffceb65066a485ab70f1acd2b587563db311ecdc471f2ac265ccbdad0c986642b7e4b2740b01ffa8ea8283391e48323d9590a4ef50d9dae60b60e3b221e2540a6c227571f59a4cd92da4f53b3a1624bad1dd70cc919dd9caf23f1d3320ce62870a5d0e397aa51c2e9d9b394e8a8fbccc17bafd81da63a750cbe9ba172a747a5d7c8682281c52627b55aefdf807b49c9333dffa52d0b390aff2d40f88864eedb167ba55e7b69348f83987ff84e1f8b1a024295635e589a9b1b6dcfa428bae33fcc2f910600e13b89bc3245df4e2b9b353e43f80749acb11e37561699421ab53faef4d81c1136c9276e7564e7763b6eff98ec5426bdf147a00b3ebacb44fd0e1b21740f44f5cfd6962a32f8c5069d60f70f2c6c7d07e6808d2a35e953edd1853130d1d4c70f32d0b738be122f1340cc6a1fe2251bac86ec434e806b9b81b9db91c4fa59166ef3789bb46262acd3987a280d210efeadbe03d99ec5f54795a09b803968a752bc81d80a56e18be3f6bd88412e932dc06204b480144b58d520bec9a74fabcc75479b0905b05dea46b2ae585559d59ed8d7db57044046daf1807545597f7abf72bbe36eeffc8eccba1ca86920266d7847b38877f1b90054afe60fc9e2b95ecbd7ecd4c40879401d2cb484a9a8f4ae5f31bebced17916b87878fade7be34955a00a4530f2302cbdbcb63fe33c4fa0f35489c83b962a5f4ff3b0a8623de971065cb868190aca7b6d4c96f44de8d7e3306c20025a9f13a41a95609dce2dac9c6442a89ed852d43844b45df85a127999365bb8a9147f4978311a151087087cf3b1e0862010f8df87dad77709cd19131010a93c2f25c47b26f0ac1032d7b5b475981e48fc9568dc27a468aa6e56bdc487e401d094ab1aa55053c369de2ab3b357d4605809eae3ec7c59c8fd8a4dd7d2aa7262fc7b54bec3ee7bdd5a46165ac11ac9b1089d6a171d6fd634dbff8d796ca38be327b7d22637019fe07cdbfe819f08a7177fcd8a0b2a6bf484e8a6f0cce699b772a70b2000000000000000000000000002000000000000000000000000000100000000000000000000000000008000000000000000000000000000400000000000000000000000000030000000000000000000000000001,
  0x77c442bf8a563e1f2327f59549a81866cfb82556a2ba1f35f9be2840ae1a10e86a9c3b57df83045993cf9d523dfd1238cfd8a3851b3fda83fa47fd35cb80deaacac82c19bd821acab4a16e912d486f46cd28fe2ba9365b21b5b6dcc2a950903f654215cc65ce6da213542a6dba7523fdf1f0ec0fe6a8554fb8641bf65a50a5bb9960eff83c2749e55f3e14a085658ff8d5d1266cbabcfb202ce61a96ce3859fe2b75a8173c59afa258ae8c47b73882be69e19561715db780981c7a98ae2e7a4f4e445dea3d0fd9ca8f380da260d765dacc0a99c00d8eaf955f92291a6b67208dcd0d9e6e0795e87457585cc83e00ef35642f30551fc51e505a674bad93f7b0e5b781f08bfc4cabac9c378ea63d1127464e323d6484afb9b469338ca74cea2959cd61ab028772a5501ff60396587a87875629bf57883b21b0674d5a2a1a6b69b0e42096bd66a850ffd8b7c5b2dcd83a07d422be20ec04f702c51e65488489489f3d868f0981dd376f23fbd1f80820dae61d02bea843d6b9b0a56999839c8767a98f0222bbf16ff525a3018d61fddaf6d4c8b06d75b919c8dc2f3138252d78ae15d6a467c205566ce2f99b517283cb71a7991ae12649250faf80f23d53de34e98399be4f638f661c024a38b57c9b37920356a451eb8b0a050402084a6d829a37911aca489f81b31f8f903861026dab9c9eacf8cb61cfb7f5b305bfe084741aa9db8f35da2b5c3cc75414d7a388181a9ab8d38bb89e88c14ea15f8d9b462c7f089bb103bf2365f00304c87e930d2b478b8eaa8d33d1c2b2d830976ea93924e3c246611c59f6775927c9c109c8553fe3a3f99ddc0dfa8e12875e6e51a408e5c08b6b2019aa8d9bc4a892f0ad936bdfd298351e92bdb81ebac466d65289125699853de52f3ce1d78e75091796df2b9faea5535aad2b1b68f2b6f323570d28d65d92b163b5a2e9ce0f92ed81636ead22e6ea44ec8a3a009e2f13a7e29d80a5836cc97f08feef01e4b3cadcb6233ef83d11636e5e4f23078c5f728b5a8f703cd5989db4efac248542be41771fe4d89e7d9a594c01237edff7ed4e3f5cf371dd1e4a5dc5c8ab3c638b9fba5772280fca5affb8eb2fbc7d6740edd6e8f1416931a2d8a2728e68e4946b6c5e8c0d57b100fb09c3e3ef51a4ac82b271da01216ee90a454292d657a04acdb807be1d83d41c06cb9b6ef5a880bcd3e8a6c2090226574a4166e2f37c7c4d65dedab0600e72be38da6e5f3341c6382eb599e9f8a561354cdfc79814d7596fd45eeedfff2af94a1efe59ba9ef90462113b32b2ca38b9beb3534f09300ee8ccb3f746483a48fa9e67c13aa17f19942e9bebe63c7472acd5639cf9c909d818e11446e5256c6652870a389b41c794994ad7736921829e8f84a3ac530cdfd475ef7e9a7e01961ae7243125b430dfcf5ee1cf8c9cf6a600ed58895575208ddec5f24d5dc7c5036be510c2933a012d14fcac2bef7fd5003dfa4361b021ff1a21e4915dba1fd6c28112014aab5dbc1b79c7be934efe2618ed7ec9e4223a2666f5532ae597b588c49aa61f50fbac1220d9c50654299add61c3ec2fc59463880ae7d5140cc77245fa65e06d2b22275918b543dae754f090964a99a665904eb60ef9d99c24d250c52b5292216dd0a4606d2fa5a9e5d0baab4ec7a0529884ef33692033c6ada28affcfe18739b123a4f3065be8f8a8ad38447c81848a0f98ab6f0b4b159069d4510953a9891127b1a829bcc9b66b4d44d3809ed7dcfadd5cc9d2c56271d1329ddc1b6c7a2168327884c81c2a0fb4acfa9dec2b5be6efe3c55833cd5a51ec0d884af65fec166938f314e47736701d8d73d8d264628b27cf9ce25d41b74603b45113cce60afd69abd6f4a35a31df072e78944435d2b907249eb5b38c38d67280031d9af95508bf94a00761e205aff70e4725e5d941a1dd80f9859b9d3e4d438f009095cf9ad02934413c52bf969afadccf3d6ebd4c0d5ea1e12be3028e8b9b02e81fb5a3b367594fb1a98f28efc8de1527f214c9931cc063c12ea1b32f14566eb5bd815a1ebaf43c1a948570e0384fbeee0888a9dbc64d528aec1e8ac28673a1c0aafd6b3b645e00000000000000000000000000209f0714d52f123b9fecbec52a67a0cebdfad7d675d9fb5b8c749820ed3696ad4c5b882d5b20f8d71ac9c25311d44ba2288c23dc44e185c8780000000000000000000000000021,
  0x90aa5911f4cef8736b3ffcc92e5d69b50c9ebe75f5ad3c4fdc7e9885f15e2899a92afa39aadd5b3ea1db193a8694908ce073dc2ba375ad8c924dc427dc8f3bce6694398c7a243c0ce67839c44af5d3600bf4e8a79fbe8faca756df577ae5fe44d83080c2204e16c5588576048291894d069924f13a2baf135d2ac07b613c627c4b5da8907a01593373f3cf0e677f04b30e39ebd117a7ffe15153be30c43bdfb71c66a46de17b978a6ce8443ca0521ce0368042061d7f300d129ab94b523a19df989ceab36ad7291fd10f2f119611cd98c3c02f4ce13af0ca4af050edad4712615270ac5dec8677de10e601224a96d4fdced0a72e3dbdc0066ba8c728b7c9e2554ecf883a4595ea4e5ad698a3245f9210556714f20010ce106c620d092878a5e142d337a548f5f467fc64adddb423d4a63379b0f322065d117fd98c8c1d6a1fe823c551e6c12e64f7dbaebf9c692ead1cfb381822730a766cde1101cc068aecb5b561840f7c5149dd616d3d0fc6e3a12161b873db9a0bdef7a298d269a5aed37a945246a5d6f26b7761564f2fa779a3da954579c47780e5aaf7450aca3b4ba6848a6c5a53a7c8ec38d825fc18c448c5a3a7f42ac05fc9b6ee43e981bcd82482db98d2d44656f8a431a988e3e64a851df9545cc2de0c446eb29ab95a003c6cd20f0d8b392dbdbb850f96eb1c150738967a366309d452d7cfae3a3daf9029e2672b51aceaac59f3769e06e03475d5882898dfd0d9d93ec7f17e784b9b404263f6ce9b00fe04bbbe8a181b1585678a220835713ee53fcbcd9204026208909b0a8324740fcd2d707b1ee312118f914084e3788037a10d592edba5532441bc77468c062cb3bfd39bf1e2d6cef1b7f112501204d81367e41ae78c3c72aa4f692b1b31f39bacc77f8fc4feacc8212674ee870da799ba95b42fa01eb918694418ba0619810e800118ad94dd09f96b24b9dd766a0912e6b618663fc947a51b8238d608686dd27c048503dbc174c1666e2b3a87b242790ad4866d16829c129804efb7afa1694660b98ac33de8e8c8f6d5875f782e717885ce7d2d6ef8e188123413c5d8b8d6a2d91fcda7f2bace20a2746c8f5e71fde08fdc4dada6dbc998a42e6ccfe3ac7dbde97ef794f1d10b33a48b0c11a622e06cc627f60da82525bf4032a3d7640773d0207baec7c66537361954ff5145ea34b6aa86c2f6c94931a732dd916df27c4808dda31e0a56839df439542b21aeb98cb701871e1e630c70fcc28422eeeb35b78ff3fc3619b7f1dd2dacfa1942ec58618620532688e72a11c0a992cd904835fa8e0fa030b3136cb78762c31424497066a3672dcbd11b479727fb2601e07bca603be01e873d13b68938a3a4b27a001d51eae2fc28ebdff81bb7ce4ba4ea9564a1e1fb7dc3c9b9152ec49342f8b52884416553da235d33a1baadff7c9b6b27c54a4bc4604c9cacc01f877532a3be4c0dd6014eb7e28caf4f5b1315681998afc41439274b3ef97a2d5771e3db34d75223fef43ca312619e884db1dcc3b6e37388cb27bf2920f6b40d38ce5760f816d113d0d16ff67a4f21ae194a7f166171cfd6e6c1f8b70a13e080a69bf071764b6ea22a33057d2a4f939624ee2c6b23794e962a29e3bbea5d504808ea5aa792d45ade94e22d3a46e4e4d421bd6ee95404a15255256beced5dde058bc0e89f5123964b17e5985569a4b71274db486e89979fe72b6fdea6221b1ea325d1c45aa8862b37e19d62cafc35aa6fc9c15a2a927787d47e31d8529375d70f9c734f3fd09cdf4f4188d0cd5f018177bfc1fa955d41c12cb3aa2417723ee69f8001ce7300107380389b565f1b481637d2cc34d7e01c30b83a7a2d224a16f8d947b6fd6d5f50b88555d5236593e8349ae576147d6032e7fa39b5d35c6a9d2a8625fe90c441f6cf49498643366e110ba26a44e5edf699a5cf7b5746dea8053b94905b987beb074ea268091cb38825b745d4fa54d0f3de4b1c4f103878f30ef5fdd6c41852e2255a617c947553aca11fcb095bc8cc961c2e24332e407fd86421cab9f58914c22301876da08dd162a12b20707f395efe32e2868ea1f2f5e3a4c3a5573d4a5c8e000000000000000000000000002000000000000000000000000000110000000000000000000000000008000000000000000000000000000500000000000000000000000000020000000000000000000000000001,
  0x817b9e2d5408e0dcc219a9e3b8499d7ed361e5b682ac7091a4506483e7243e2986a9bc93a834bbde40c3d1d18d5e81bd6fb72d5090423962dc23fe4811e18fb996e54af7b4266b06d1de45a12f8c736201940ca8e9f4cabfccc39a3e50f6af4c2ec0ada0cb60a1f7eb148e502f5619edabbe686f462de3062663240c6abf30d5ed5c76bbc2c4cc4bc45ebbc58be9f0db007dc9b96d7ef113259fe78fb2feaa2fd85ab08ac3f4708d19e1dca0488dc839ae51578db28d5619bf35e37d5dac5503da316987d911cb8909bef1327f8d8f0c10623c9489a78f03ce3b8350bac7307cb6367e4cacb20ba23b418625827a3736febb01c381611d893e177559170e6d22c18439c37c2d83da1d10ad2e7761d37fea77bfe20f574bad9a6531b5caf9d383303de8ac6b1b8902e858300dbee8aceb219f793cb570b11d52e0456ea86de1e0817aa08a81cc4f22aec557b992003d23761c4c27ae7d6dfa2bd9a9568f3639739689a2f165b979b5fea12d2c1a44b1787a632df99e6af35a612d3c83d56209a392c35f3bf87b9be76e6105ac731ae53b7bc5283b4f82661a6ff26b63e854e336d9bc64bea3f2cb88df02e0fd967044df6db7ca6b885b52788c13c67cdd19982567b2caee9844d5269a187c58a482dbb2cfa758ffa9630e669e99fb0c5601299029d62e2908830c83f4dea79d7672cc2f3069a877d296dab846e5ac264a3dfdce230415bdf2e7fefa6adb1c4c4ab1dfed059e3248a085765088aed1606ea0ad28faa169c00b26b0fbc77b42ede7b91539b2fa80fe5104d5393852ccb4505d43b9d5b97215b034e1898610e3017f6f014fd4d352fe84dd568ee4e3a39bbd60ae502033f039e11174fd5203c0beb0d1197b024bf5676d0eab7b0050e865027c51c45fdbf0dc3d851125b7fff1a3054f6eba7a23de1e20772d34be767757965cf1614c8e4cdb869f2dd84d68db4e6afe0eb7fe0f8edbb8cf5a21f8b5a9015aa37e25ae99f0c9adf800dc7b7f92fbdc95c24e4e24c4fd0ff1d9645bb4dce4cb19328ea62ba353b44b511d38edd2882e7ec4e7dc02563e154d9914fffca51fe0725c35febdd30424c34c5ef4867a5b612072709abec52a6e74120e8611491cb9ab38cd53ffa0c28d63d3372c75743078d32cac07e147af3e5c83a3495d0693b0a2870c4555efb66d197733fb86ebb1a523a4e82aa3f73782d233a44288ab88a5593b78105f9c5eeee54e69bbd601f43853dad60377f4c7c3674e64cb5d3cba2708fc42bb0a90cd431646afbd14bb4a138f161c9ae44bb3e37d57ea93981842fc6dad4861a008ceaa980cbb9a7ef3cda7f3b035019da3a4f6c372c09cd06b8d891b99e96304e6a85cb64a8e04de4fdc83b8bd1388e4537d19e38f29e4ea2b3c12df64ecc7d3737e56bc55e023f799f3d6a33bc52755ad553944037a866fd09a36e08667ae38599ed1947252ef2ecb346e392d2806561bbb99bcd0a3f99f25d3cd2397b22c23890fc830ad07bc7a11388845c4101eb1ef8682b609f5c65170e6e2d1561af9541010b6847d79bf987e52a8d98d8822250bfab71253ad86c9847186d350bcd2273efe6d428e56ec0bfa9a48c933ad30f1c571d10ab09f9a92ea958dc4af382fb9695175855b71c00e7a1c5db40ed7f996ddeaaf148f3268fd57f02d86784860b0fb86d4c0d53b6453e39632c2dd3dfcb768c96cdef19432197834ac014b5372ad961e23b882f8392d0847178292966f3f584f1479789e4514589f12f173e3ed5466f844f879c9a570f75eebb568d515ce58b93befe07ce7c980787192479b3ff426c2066f4e86f26e1aeed089ec1e1cef7473ed07730f25373e50648095faca1013e4c03a172656a3a0b7c900001ea62a8d5b75ea7790dcfb46b60370e060d3f49784237370acda78859062faf2e12dc26b2b88ce3d9b96342a9bed320811e88161c4a8dd05129eca005295dbf27422eb726c7bcaab8d117f04e0e65945a89536029671fcb5cdc57f6aab283c4559bbea2fad817227d467008965a94258b547124ba8680e238f26230d3c2de747692527a339966b479d558f706f942fdf9cbc3e0d2f16d312265b7128ee000000000000000000000000002000000000000000000000000000110000000000000000000000000008000000000000000000000000000500000000000000000000000000030000000000000000000000000001,
  0x692e03a1bc8f48ca1cd90ca7ceae544000e7c8d92ab5c7e54412eb336b2784d8d978a096542a7f39da2cbc3fa1465dc83b8f999734b1e992abebe0df7d28b59a21f9f650c77eeb38ce45c23c1b974066549a3a4d2d08a6ae891c124a84df0ac443abd7fef4ab0a44325713f47cbdaceff5a8cbd09274b31329a3883851a03bc9d1b0096940f0db368cd5aab17163796f6bf7907cfdb3dc62a94cc5d99e364369a23acf7d65d6ee3d87640d5e8a4b9dca3cfd38b4318b8dfca5d82bbbdd5704b6cd866c39f4cbcfacef483f43db4e8a6f48b04676e0c4c8d0fd97697027d2fbd1b977a48db72ec1b113199d18efec8157837cb0fdeb8f64316b6faf8e40ddf2c638bee416f5441793d5bfde5e4c1c16e823a1f2c15a553a6b54271d73d689542c8af02db48424586b7e10dc7a3cf6afb8c5e25e0303f79214fbc3b5a2f7db498ebbe7dba4c88ad0e877b499e8eb4d7aa727bc5c8f1607b53bb22cf376b5d2fbefb1d5e96ad811f769cd29921a3dcd09831c85ae34379f592c14beb6e855da2f064f74b4d94fbfd67c6d99f0681ead8d84da7c1010a646d86efa4f9f7b4d28b1f1226e9964ea667b927a7e1e946ac4d0bff154045e4b85baddac43b4523ff0748dcf6651ed00743d3855b9c4fdc14e22150049fcd5c883191fb28969d783de795a44337b53a015a253cc0d738419e73298456cb6a3de34fc693e5832c49e99f5cf4f56cbb3439de011c6ae3a33cf20f77367f9e9558e298729c81e8e0302be8f5f3dc99d65a2a5860c8ce7ebe8f6ca03f61b1fcc7ca01016cbda4d6e0fe9564856dc7a544ffc45bbbc03d56f8f0a6380cbf21d89091df4b56f1f45a4ee1a55ff4eaa25668a3bf420555c8f287df83e372e48e3104a51019e341b922c1114d3ffebeb10d764f4b6d52b4c555e45959730c299f6b32884a8c24845110c7aa2f9807cf7c92889fbdde6c800fa9179f7dc484323d61e705bfb8539f44d3b489ea077c04773e7f7da40f7bdeb4dc10143edc912bae019bdc05bbda299e717afa374df8a1e1b20fdedc3af58e80c08103fea72149d0a7b95f9bfdbe85458f19cde62ce759106b010e52ce2f14bee11745d065b5e780a2340db88a6183d43777c7d3cf6fd96fc2abfdf3843b6327d0384e4c5340e616a7e8c452c6f7bc1f68bc570ac69e43fb1d60aabe252d2e279cbdb25ba4ae285dd2b93bd4c244ee6244a920a2cabdce27b906eed05b3a4fee9fe1ab834052f147d3eaa0a760988ee1ad7ecc90f2a7d20a35af869b2c5b4adeaba7316abc9150d7ed5f8dde996c2acc229e45bb3a76f3d6d04acb6bf5c96cbbe67042d90c6a8a32f7a72a7e9ed590938f69eb7878b5f26657a09785d0493665b6cff07ef5c86b9283c838dedabce688b294b779c0eb0c3ac7a40995ac210b270cf4ebc14278021cdb837676bf229aedf5b19435122b90f3f2e330224e5e408bd9a186787b9376715b845434c3db6b046cc4aec3acb8d5f44ed6a5631dfba9a8c376a1a86b5080e656df4ad7a5da5de5aebb3b1deeadd25dbca59896087cdd3703671de6907a2e3f11a789ef23bc1acd125196dfb84232e9899f65e764c9ee4eec8d902637cdcf732fbe128d920ebe0c9df7334fe6493a659c70e7fec2e97939c71a5cdbae0b4ee866db13c797dd80d5e4c4d0be1fa76b61ef159debb5860ad59a6993287e6f2e5ea2bc8f3c5b3783ea496886f664219b4af2ad6f34cb0f40f4c01a24e2c3dcbf7d53c615eb73367cebfa26a508341ff6b61585614ac91716ac85288dd9c9c8aab4d44de8545de905f5f7a05783a2a4ff32eaf21109e7976c3e5f4b83d5bb6f3d4fe2ea14f7152a1e98d84e0afd02ec05c90b7a07285aa44e6e8b45cb630b7e09912df65069db550a04ac00f7608afd63e31816ed8c127b16e47b5332415c5bf3ad4bb1ab34ea3666be28ec4ee05272f2ea2e2de5c4b374a565b4a37cc6447a28525e638c2724807abbd3710f6dc2322c99e727fdc77a1bb75aafa3d3b4136a661280d0ef84b5e9474640e1efe1c9c5b9894c49c55de4b67595131ce44ad8ef009ceb4494d07d636354a4c9dc0cdfc46fde2a8158df424c20e04cee8000000000000000000000000002000000000000000000000000000100000000000000000000000000009000000000000000000000000000400000000000000000000000000020000000000000000000000000001,
  0x411a499538d666ec8fd3e4e9713a5d39a20bf7f6ce7e2bfd29f683a1bcab62ccfbf9f40dff165e8530c874d316d907e6c89f8bd0698fe0204f3d439b11e7fe847799425c45e045e2684b32accb1738a1796f84106cf9131c532aa70b582ba0e881c44673fbedeef2a5e14d25c55ce0c1b05820db5674e80d3bc4629f96f0047164d55bc4d8ddf60556a208b668f25d0af4f51a9dffbfc80a59e86f328a630e829adea362db24f739c061bd034080945473cb42d2ef0f7565668d4c62f18a2890b9b24dbbc58bc50f2ec0c467853c413a3fab10f718f78a5dc8686b2c74136e5ab1149a2b41167bb8ab327523a757f23320eb61b4c3de0570bc39d248bc4cca04530cfadca06ea1daf04ea7ad2316d9cdd0e3c2ee899721c68372c4503538d56857db1e420782148ce6bbc1d3d58d49829992b25aae7e30de8fb7f4c91c34817a566a33288de37b494fca352ec979f3f2657e0818a0cd2b27a41953fd08a41ab7067c732f621d67f1c6c536d0f2808e40b077eb2a9300dd495bb655c68ca18f1fda0e4099002f2c5da498b535aecc73d09f46ec248199e45bdfb2f5350d75bf5644e0faa3bd76bd58bee64d25744225724ecc0d3f0b7301f0887ae51509e97e78e9ed9a082df637c2c43cee7d73cec9d55d34dba44b1360c1686561f46a85e7d709c6680b1c08594f09818dde368655b8fe38484f677d59fc97010f135a4003ad3f1e63dd11ee0ff59633c507e9d96dab3f28d98ace7c37aaa0d59c04778072f130e12c6b9c3c5af256d6abebf6197a712da133c71d1c46f960be7d7ec20f8e04dea55042a774934a819728bf6e710de2e80aefcaa93e6de575b0902adb30aa95930f962bb27272d59d02d53ddaf26b9b7403ce3cac98f634c87dfc762059aa838af980d2ce674b3bdba438751ee7d3ac68185f5b4b6e76655fb740b23b00598d2dfd90ffe65cfe5a6cdf4504adeb292e9e6dedcf1090424e538ff8b500fea3559986fa4b41b9349cffd1e190d40aead1611d54ff6c39c621d5c05e7f3bda594779a09386399da3bc57c59688b59b19958e9fb33eefa77e35f792871aa2eee47acae1f2b17ed4a96534d903cf1f62921159dce860a3a427ab162e40d399b21751af546e5da7803efa6072d15aebcce2a81bd5ddb499e622b991e7197e6437478db7179c914c5c001d2c464245a691bbb628bd988bb1a9b87894add2703729e752b74567d2104962921f29284160cc6a7c56b210f533b7777c5e892542686cf5b24856fadcb80c8fed5cb2344565f5f7d52311d2d0f209590845add3dfb6bd0cc6ef6f39d7828178351a5517e63436a48cc8cf455ee5ec3994ff3e7976221a0efdccf723e74cb7fdfa8e87244758cea1c282c5520e0cb25d6399a2320608ebe5fdab173e15e6d5d1a9c0f9f92657ec15f23e85bc84b1edb0d9bb603a59a007110d42b35d6e014161478a0ce3a9f3cdd715557856f61fc808dec4734ea7552dc256d6715075a0bfe8c0b36200753dd04ab8c697488734eef65ba9e0a70f54c381431ee0da7d79b230d42700b69e219b90ac43d275c16dcda76c15db340ded76840ca03a8ed5cb0fd5491e2e448761591d008b2b93e9e188424f42d9e5f187486aedcefbc57224f38e366921d9976174f1f64de1e3ba670155d48e933369e5c94f6c0e3ff5049fc2867b808b6a90c28e701653a186792bbab7f33a633a6542f9d1eb545148f70bd728da225739d1ef38a89b7f97fac36932d902aed36e219a713d3d95b17cc45e5eed7abacee6d228846c0be31ed68b01c90e67af19a9147273d5d00a9cfa8c8653e5c67ee74c31a8ae8902f30fa12d74d8eecd5eb827e703b277641ed3a86d83f800b07e20f5830afbf728e0cc8ab2e6f8008cd3329ac80a50bced2bbfc0d6e70515298b74554f59bcf58d32806d3bb2e64475a306ae6bcd6cd70ef1d061ce4ed032a7c97c3cbb02e5b619a8be0e39b19804b63a0ef70924e800aeb71c5eee097728dcc02de7ba55e8d47ec1ef47393e53cd20b5fe362408b758f37e2b76547f982cfbd683ee89ebfd38e8a3f27b61f08226655cb45e440e231fe40ad0d3c186fff818be2b2941000000000000000000000000002000000000000000000000000000100000000000000000000000000008000000000000000000000000000400000000000000000000000000030000000000000000000000000001,
  0xf173ec910abf59acfd3f913222ba0510b46593aea94b9caa27d4b8d8db46dd537c9fdf194910c440c8b4b70e357986ddf4aa421b1255b0bfaa0823cf8d96bf362dd0ba93e695f1101bf3c0abb52d842a1c46fcd9c2d2a3488ab3ab852c5e79d04e0fb027ee55c3ff4d2a65500722b0fd6655d18ce97b3b9f4ebe74373d75cc9d951da906015fdebaf6ab84cc7243ffc3a628490ca4cbdc1a43652c7921153e3b5d2e1729c5d1d001533fb5fefa3d120c091e567c608981674bca517d51d8f8871ad6e3621823914fad1d2ea53ba0f5bf355beea58b71b86fb469b6ee49e922ac62dcb7f82117b8a9437ccecf865ba363ee7aa53c02dfc79684f922a14e1b80bad198e7d05122983e908110f7e8e87a83e82cb6a33d7148a7f4a61ba74e008920c6bbae7875c128f3c08baaea8afd3610220cfc8ecf704f7068e7a64a927397340dfb6aadcc2021eff0e735ced410a3dc4c98c7784fbc8adac49d3289c3643804e18af435b45466cbb6f33693c3706204730121f1aad2f5e259dc934025f779a3ce11c6978ecfebc02d4733681d649a8a0c72e88ca053bdf9facdec47b9dad6384781a769128e446b246b96cd4d74b8d6e0627b04140759b942b1ee93f69415c8f7a89d4d33259bab450afe7b02292a5768421ac0b9943f06b70c1fff0a4611028e780b42c5ecd7fbb5923cc7eea841b66aec2f5477f97fc0729750a0c7b23bef49d92c65e3cf32b22f1795dbf0bdb1dd9c742c69ed4aa95cad56f2ff7ebd3544f60818d1f65b8cfd7a9298f9410d4e2eed5d56996e29dcfedc22e8966db9326ec0233836a7782c8c0286060ca85f77a1128425258fc23844d22692059feae39cd4b12e47e2fce39eac676dd8f16cc84c2446c5962b2cfeaa61c596c40b0b82728e82666e539e69448fc496dede53e6fdb139dc0ac53b687255324b0e6bec44d4968e4ce2d1716ac3ad8f46c7d1f939949d85112774b922c91785d4b13a0c371faac95b266c11417bb0668a05263086c8f2bf742be9420e3b3823aa08e1ec0eefe6f2734a8e2c34fafdc82740d307b93d33c02d774d8c810b647ccaeb35349eee6682dcf3e3edd602f6c23dfa398049e341b6cc8c62f0c106497397f76cbc3e8ab2ba6ec3b6c846cf4bd30a042dc61581cfcb0902e2cc6f7909dbc3f70ab50d0ad0bd6da4c6773d210659a4df867f57d3a0d4ea5d707687c12f06835133ecc9073a5d80d57d83cbcc78ec32db5ee51995a14904285ddcf19cac66467cd20290c0fcd097d3339f2aff1a915e3d22579ae28b8f5dbefbddc28ee8d0fcdacb7815b801d858fe42be23220ba40c3887fc7a134ccf86168a4b98021f8a0be68a405a546fad43ada84454057e8e527745fb2a35be52d5de84ab8d00579365d7308ea292af0a24210d7a4f9c59460bb5ed0b1c4c9f8973cbdb918e7ad6d8b6ffcc43203b00859182b7ef4f2a90b9ff9e369cea61a757fac7ddb31901c91ed1de157db4940e3eff2b0c8c8c6b83db0676b394db1731eff2526c335523d1c568e4ec2b0771ab581ed18f326598ea7280f35aa2f8205e8e36e3352bf1fb7a7389d670c27fd7c2cc428257815ae0040743e2a10ae2acb1e527f17a5fa70a3baf3f27d7be8b499caee90468746fdcc00ff03044333c38803423f56e33854f0209d25a748da1cb0aac05f2e9ea9ba672c0f25ba098ad3526f949559424416a4b73c9b60725268d13862cd3972386d76c7796dc0cfb8b6858781f01a4b969eca207437725e562d68d4e672e70c4a0b015369c0bfc4f71b638009b9fc2a9b41b146b27a741e2dd28458531543d478fc2f3e9ac6678eca7abf6d6135e44cc7b15c645abce8443d44b77794bdcd3c0e52fd8228e50e38d5c9662926685cbd52f3e396322c22aa39b182ac5363d4769cb6e933be63c7c6b8a6a8191747daba96e2fcdb7b504858afe0df9368feb0488fd28efa3d97c54494f8e93f5b363afad85c5d6a7568a6bdf56d45fd7427ca488919cd9cd79af6761e493e71e80fc795fb09066dffd1fb77a53641383cd60857744b1152ab3c2afea9bcdbae40201625237eafc3c904eb46bb029ffe366a0a316e9a5e6b2555100000000000000000000000000209f0714d52f123b9fecbec52a6781cebdfad7d675d9fb5b8c749820ed3696ad4c5b882d5b20f8d71ac9c25311d44ba2288c23dc44e185c8590000000000000000000000000021,
  0x79e72479c227ea8145fd62f49b076c3e558e577de09c79639b54b52a6a8b7cfd940f024c073838362c01c45df7bf170f9360f6753b222b57935ff4e1bd8d11a3408c66e11c061600bbc3da7f1abee0b8f8290808af65e1e8787f5381aefb8f75a87ffcbfb87a2333b677612ded7991e3998ca6d207b87eae135735f83769a4acb81a585486ce12c17787d79add056d3c7148d20cc69ac741b0c00b35a5d97c8321f07d0a35c6dd7bc6cbdfeeb0502094dbbcea71eefb864b26e08f2156f09da747efab9f0fceef698da7894f3bc1151a6479d30fb36a027ec74e0001c98d2d4ded157b7278d576ff2bd091d24aaeeef684d64324e2d4ddcfb13534aceaa48fa3419e093303473127db29cfa828db5bf610f81412f54a209b59939d403d6eb5979ac71fef3101195fd86783c692f95fce6c38620db6225ea3a181dfd1d6074aabd9ac233f9bd846ac783a94d0cf01ee1f48c56583a0428ca66065cc321ca78d4c5ce6c3ec9b5116bceb0fc54f902cf18decd9469c69b5ab1e296bebb0d68b326434dc6b3db7152a729e852b8e9f3a22086a6da1a5b450131a09c0553e44c2abdd51ed2dd767ebdd62707bfa08d5b64fdf113e9360dd1212e97dc69da3cb04024cb18a3c2cd839517ff4d9758708f6c237ab47e80e0aaa9a8719eba7656e645ae6908b2bc48e84930583d9fcd32c5de6562fcc44531130ba9f06edfd4f759bb2d038c3255d2f605212bdf11ecb12eae673fd59351d369e188dc221e73a92f10e0a0fdd5f2e9a9a7680570357ddcfad7383c5f57aa2af498d3eb3ae8021eb046138dc49f1c7edfbc4fa534a420cd5305ab2c9c25dc4c16b506b9891b8856972ceec5a70f237faac56b78458874adf00e3eda06c12ac743d343273f4422cc35339febb7a342be9cc5ec136454271daf4144302f30ec5515b94160dd23cbfcbf9cda7768fdb318c7a2cd7df03c444dc65dba78f9bf3c1cd09229b9d5d55ef47fc7abd2120b77f24d048219593d43865efd456c237351ed12a387d1cb415296f5fd144d78721a2a4cdd6e5d85c540a98e1c97cff5238184bf92a5bcbcb1263b19ca3b0e269f801477815b473387d1979f9b2b2761d9d638cdcc17271fd59ddb11bfb0fcb4a1008a84b6252afa52ba7e3730d44bfc778dcaf6c8fcd4e315fe411d47734b0a2032a75a1f6430125cb4faad1d727ab73b78ba8df816da58e34ed39ffb9faed9e0348d5347e210ae5434ca77654a7cc787d131fd7e112e08794d8ac826c02b6a38fdad870200a1c613147b15389dbd14a7b8066523facd03a06830a29976ac2f732f2dcff713f9c16f004eeec46ae53090c50e69fcfe148a259015227c4d22c1c9b69723baea0c1e5345cdaafef59f9ca5e9fe3e3b8153d068a9a542f77ece8de9169a124a53a3ee6bc8e2140d1cfd1c07b95c8fc0eeca19d22562e81d9826be3f195f5e828671031e7a4d9d30dd130e8df9832919889b234557ca750a396aea4da5a98d226e012359f4e6c1370c5de5349ee39347b5ad521a05d4ab352028da939f225f8409b6461e670c305e501bcc9d82b963151b07cbcb3bd9d7455fb28e3246592ec4a5f3b23377b54cb1421eab7d19c92ac487be9cde86e84d3c3380de9a3eb229e170c3df12548d91f35eb1dbe9ce5d8aaddbbc0dfcc0944654d2a18d333c63a29d4dbec6fbe5831ce52e4807f432c36d007fbcf23f6da139c414ad3e416d83d1a30436d0ad65cee962e6c920d145a4f4bf9371f12f417aa923c9c50498bc2588720c0108fa78432b90af88305c0ae28f41c96d9320a55782eee077c693e915daeada3b60cae7cf53478b9bb61ebd1ffda3d55ec730b8d8ffac446339be795df7d0bc0e43ca3d3474410cd40210ad9ce364c6e6435cad1bb81fa5d9acdc9a1684a2763e9da2b620e0b782b30f2fd4cebf50861f3e3eab05856fae3eced75ee0e88a29d2336d0528a2b57f604dc1241257bd82b1d3c6489576aba16b5ed9202c24e761977bdf0d186f4157bbedd28e271516dec6fb241310a2e124251a7c295121c1114d3252de639ca5cd36b78d3a541962a113f0c824278897262957d03d38ffae8ed8638b39f000000000000000000000000002000000000000000000000000000100000000000000000000000000008000000000000000000000000000400000000000000000000000000020000000000000000000000000001,
  0x97d51b3fb0a38d51d54f3ca521e9d529292018495fd900d8824167bf15506a5c6f40815f77fabddcaca446fe1f7a85a45aa55784b96fb966422e5edcf1c6de491a25c16caa1ba64d11967e8c06c45a9905ec5bc34d0449461e93e8620afe387f691e9ce471075175b6947086eb727cb5af70a4e1bce712a590b6e3a5ae2c726842eebe2b3dfe9a1b15e947155db3c9639c6eb3e004b04abb1147c6cedc32709cb486ec133c14cc0a6da76ee4cc8080d3b332397b7ca0e6dbb6c52ad6b0b041a6e118b9081570fea58df7a057cae93ed21579566cd7f7defa5c4eb51d9be3927ed35c5bddafcafaf08037a1335f7d06091fa6dcb2f47836aa5816e052591378562be0f7b37d5c5fff19ac117a03a90462812d8e96d9664d1111ebe47b0179a3a8e34afd1b67f1a2ff550b47086df1c33f8bb29a44ff92a71f0037ed371913473dff78b7f9fb337901b953dbc3674a1f6a886d97bc1b8400abc0705e1326c5531c00d046d039ce1063951803f5d00da70ae74dcdad40a3205907c500dbe384993f864c5e2a8dee2a79c8f57f99f57708e85ddd550e0cf32fb06e6a9343b7378f3e4ff7f864eeaf90342822b6bf6774d74e87c8364b7db701318769b212084deb19230432e067596957b09bcde12211b27926c817c5e43d9f5c6528b2ab0384b537191021b70df676236ab2aba8d4f5839a90a7c61b99885378f1f235bb1c04f59898eee73096ec60afbe89bad242c28734f1ff0b7998b27af2448939a30680df79daf42874f84eae4c5cdf0339775c35d27f661007a6efb9034ffa672cf0a46ec3b2697009a22007357ec5b5956dd6cf4ee6b6489637dc904fba6503005e08728528237a3294360a540953821426e9710f150db8618499d23981b2077d9f6a79f7cc04998650e2a79472fa0ed0263e3bcc5e0c6da451de3b7c1fc5cf52e1b977687def3a1c88180fe2f044cde2e31ce648138428ab4756e00e12a431039adcf66d10463e3ae4baf55b19173cfad3b8550e17cdd0d1f3f69d0fd73b9c04f75ed81b5a99940ca62d9139625963708117d50497b68c6d4bad60c98f2e93a2a2854d98dbbe04875476246d435981a441c69c11ffdb26bd6f1e94f5787bb1e06f346e359a3e819b0b7b68d1a09d5bac23e4b1a9155007f49fdf758497a653fb7958e4d309f4be276c1848b59777400ce624b68861c10056fc53e2568bb66bbbc59ae3b9dd580634010d8b0a3b28d918ee28d8a5684eb6e85ec830c6a7b6b32df26a0e5e17aedab0572739bc4814e873f6c2cb1ae2854f30d0517214e3fe330e371dd4ff5b0975b4f89b0d5256b739ab16a9c59303be2c1aa4a19735d862ed8cf81109acd4c5042c04530d792d54a1cf731a9becd2535cfa08e38d76cecbf5e60083d768a27bdc884a63fa88890322b15cbbedb69d9fa84ca9d1f416d3e8467753d4e498fb82665661c5fe846a7a8f2c18e6032d067759f265aa08fb83f9fe911e9cd00d5c4730d50e131644c13a2f13c669ac07a17acf92cf1c870742891e8bdb27c02fc79143423ad1bfe5d525820b30d304d1a96f868cc042daa4ab7efc2d538666d23da8241a5ae2f86c56c43e85bfd1fa86afb6cf63c09bbd720260523c879adc7bcdb9da4e961ccedafef937fad0a50aab549002033d6bb7e7cc5dd88c99ca94b4717454f0d284e57a334d577f88f6b3732ecfe06ae6776e0628c4f9e7cb04575285c8f3ba4414c6a199e36a0eba716aa57d5541b103198276296c9af875cfc8216873e72f2f8d29dc2411f97fd47e80d08e4295358fc67da7b97f47bfb750981da6dbfb443f02663bc0a13b19cc4c4e846a15684a95bb6cca67646a002b7c8d0d096350cd627767c8202532e2ba75731b45e6b9ab446bce6bb002df6dffbc30136455da88619eff1b4539bf75f8c473dfb3fc65c1de864b22c78d89772dab0a2e8c3d83c9543855b1f8f5b42fb6b22ce8e30c85696e1820b52def4eabdb37afdbd8066f104d75215faa2fba7c6d86bffcee7fe54b41d621cf53e8b2498fff9401c50a2647492d56fc7b427890eab804f997df44e380dac15107cd06aa6826a76d7a77cdbf12ff59e6703ddbfc00000000000000000000000000209f0714d52f123b9fecbec52a6781cebdfad7d675d9fb5b8c749820ed3696ad4c5b882d5b20f8d71ac9c25311d44ba2288c23dc44e185c8780000000000000000000000000021,
  0xc19306f0bfef72244d8670a452337b1d7b47d2c0073ddacf5b2c49ff51f83fd63a5c3ac6c8d7d28b0ef34bf09cc60a444e15a2a32bf78c9a1f4836b96ab4c806cf2b45e0636c4816b253f541edae68f2287cd4c1bac9dc2e603ae8beb7c923b27180fab103b12e8a38946b0a99047747ed12cadb911a44bcc918ca40f86b04e6ab9f043b6c2b5c80af478d4f608f9c7719049939c3fc1c2a00eb510024c536ffc0663bf882b4819fd0c2c04a5e770402811a676ee028c1cc1f369d378f7ecd69956582404bb9eb4c76cb319a2be05ee65d4e325afd68f002ff307380e6b0165a62b4e3fda4585281f8721bc261e17dae743b46264bdefb21c2001b1fa65eeefb86d00ab3ae4e342cdd96723a59d9bb0f81c84840ab80e3299485933997d52b64042726ef6f12bd51c1265b90950a7dd6cb912803bfe36b5bb955187a135033b867725c420c25a31b576d8188445a7673448e3c002064baf3715ade0cb74d68f5bdab63a374494d8dc7c1a93ac731a6914492e5419c63266fcd3c809af535db6b1aba30d5a3bf2e6dd226dd7d273205b028985a748e8dcb54b136ad279da8f704721e2b61ba58a493cf9b6021c544b1a1d3d1d5f76562df48d7689d61ce7e1b53606823c67204dffbc2d2d60d5ff466d144d3a79c482acfd0bdbcb6a8fd4610a124468f7c7feae78d3baf31bef6898ab919585ce14aa0b0e4e3de7c85e34d13b6b7d1f58d18d9f79e744cab50686a80994941bef0dbd54de37e408a21de003dd1ccaeed68fa7c0e95a21804d01fa3d372955f5ef6d93a462e175b2ad251b1b84b817aae928adcab209b0099e039cf23bbb0813365c7b484acdcfb9251fde733102af9f704dbb8c262ce6e79454c314bb75582a595a442524606df261b00c0076523485e7d767e083eee63062be2b6a579fe0590a4fc1054b4aea7772c97297358a141850e69d14fd6c84a52fc510ade5c59732c1e8b88dec7673c48f4addd62f4795270e76a6ead28cfbffa24fb24b3b2a370041cf38b47c41118daafcfe21183850fd7257b3459758037bfe893256f7c484eb022bd9d428e9efa18ca1e178d7ff3d7825f4dea732da2ae364e60a354393fe406b230282cb5d5aa2157fea05433d4aa9ab161b43842bd43742316438ef25d402598a6ace6d5beda8cb96360a89ed7ca3d7332966dfdbcf901ac11981a1cf68b35f6c8a8fe3926eb36cf54c83b940a814857cc9c543a6ac09833e1501c31606af1ac629db6be666aa42bd6ae16bab3e06043cb9a531d5c0981b409ae60a54ea4086668e4f863d46a01a0ae500d999a2a5ac5e0bbb9992e94c2dc6cfc794a70e2996a817f7d5b98c5a0a046e6e9565c17275bc9952a2057a7f9f6477dfc0802b893964768fdda2e8409d7f62c39fa3c5571c62f31b38323c2daa1798a78557a6e53445f58821f11ea0b4cc6f2ea6bba40e21f7c254a0c9964e444eacd2812ddbdc3d1978bdf60ef56ed81213a553d37627689fecbab34024e70f92246b4b118f48d649d487c732e9235afafedf1ff7c98f610e03e52d1c26db08b8771ec35a6ca910bd98705f5b71595e71e8ec2da392b35d1eb835472f19b9daf83551de25f24bfa2537f2b589fa47f91b61f4b0e492fd694f0b17ff740d415705e842465eace7127d1b79826c0825a30261015fddbd67aea20f4df87deb56e9f6247b2424e2475f4af55d6c490c0a745a17da48947531fe186829413c91fe54e4163e0fe22c7428ed066c82f5880fd4e9f8d31c7013471c932c421433624ebc51719ed19cd6c035f442c1108f4f0290661d88e9205dbea941bcafc1ece0e858a1861fd4cd5a91db35a27959ce9e824081cac730cb39913a49413a2a0d31b35bb52d70159bef674fccd4d4329caa81dbde73c37ed2cea729e16a5e1d32b04b78684da80becbd9433d5d44ae85364501feaae2fb41c5eb2935830a1c9fb862c72c6f8bc0deddd7992be897218f3e66763df4950cb386997318c5553e820ef5ccecc4611818099430eb4c52c8577878cc013c34b9c86d4d6f508f90066af9c466f34e818650fbf8854268e00a77c1b1adc1ade5df10f7b9a554d5eed77fabf1dac4000000000000000000000000002000000000000000000000000000100000000000000000000000000009000000000000000000000000000500000000000000000000000000020000000000000000000000000001,
  0xd89ad72f6659b02c83bfa6db4b3fba058c89c1e2956c10edfe2f95d29c26a87349a6c5cd0faf63203fc81e50779bc415bd5405d96d0b2d1b57ebbca49701d1ed04f1d80bc24af225ded9797b25b77f44adea83b8545d0795fb16a31e89f8139a7eafab0269a23d852bd631037c191ee221dd433458c8d5d20461118fca1a6440a3ff779e12d52993f132782a97eb497eeb1d21fcb8f7c733251dc56e8f4d024961a729b2aa607510f4642927190a87dc6be897526131b55af35f49bd91628ed669de5d4539ae8fbf09885340daed49953fe991e1b819d81be5007ff3d51a15b9be6573ab96639d8d6cd74ea6329614c4faf0fd4579242d92a92b26b521d28a4992b7ebe209833a10b271736374a215845955a5ea551837a941a391a8219f300cbd3ccacca6abc23aad17461661dda001efa5e70bb303082719bb49f3791519fb1720ff47283081f8e8600908c0e5681848d7b45040aa5a87bcf8b3c90f6ed8513253ca4ce8fa35654e7e77aa486e2e6082520c7f653ae80c2a4b70f76d1be2c7ce34f4f079ecbda19d75c00cf916b9e86fcf511eb429d7cc2e6f6ddf3207708c01cc86a950e3ab9e4861c91de7a86cc0658202f9c553c2e4400f983f8c0fb9c5780144960fe98df6f44b4694c52092daf150bfbf361f9a2941426b654f1364a917cf3ae8036c58966dbd135432a1edfbca62a9f57895a7af0af453ecf2db8dc72b351fca7fe43fdb709cfdf58196e3ce8235e5fd809d2b34e087cc0a900d84815c0c8aafbd26d6546755052b565aece78bc742189502b7618fe21c1b1641aa66be71ae76321efa9e845f206c2af5e3ef48aa5e9ca891a0ca4542dd272d69a3cb3c4711ec28513ec483fa0eeffe67577a2cdfeff830614f64c4bbb258a05eeac0728e3b146cc900c11d534e897d290d63903fb79b04891cd96bcde572fce12a02cbffe703dd224bec05299b2824f79e26b659964619b61b74348ce4fa3b5d39a8768e060e884361d5503526da03e7579693507c671a9b76a922815b5496e11d75cd2d7a10e069b8076bbe2be6cf7847f8e9f9d51774a434e8c3f1218238fc6c7bef83b11183c990760f3246f77b2f789109cb924b380b063a65dc2aeb88873a04b3db489a060d29b3f91707e754fcee95a1a40af4263f070b4c4aa66f19674615346360d376de0a8a36a9c610f1249325c0760e7d1073a51ab0df217de5a95a3d3348f05f99f937e6f506e265048bf06d37da9b8affa37a2c634f1e46d55558387e611697266c33987e883b8287c2b301248a8f53267cc395704e2f7ceff3fb6b5c7251591719cf424a61a2f394a8cdcc3ef77687d5ed2219b539eec7e05de17ef11b79b8df952435e54cc4dc634e988c3660560add269209145a3093c12365c254ac54586677984d0ee5fcb48006a167cee961b63e5f0f7a6e2b51b3d38eee37190aa85081445edfd125ccaab98b920570d72b0316550825afd633a8327a8eb259a89b5c73f4866c56b496a435a9a62b19a7321c4ec0e394b998ff44fe7f49f68732dbeb306fa4d6dcc91ff58a31efb6c5b4debd716f63040f7cc730ffd0dc1e1408bd8ef15ad91a5fad9ed154564555c23d3ec1468a78c520519c68022bde89a321bbe7f65105d1e8f319b808796b24fca20f713b117073df74aa686c7e83e68e5847e477a961c714152ae26f2d09d907a7cd5da9af26fc46bab27c268ab427c4ba8aacc7a29d0502578b6dd6fd1ea509b0326b7af63b314d62635f2d5302e5b8ad9ab23b1f6349d2a09c14d83977541a2924a77ad64181b7cc42bebd0b6b412439aaeb79b3be50ec4f0650b5c1649b9514872bd98643a23f7118945723ecbb59eb6cc7bda4094aedb01a595f9d2ec58723c07cb8a8f8bef1d9d8a1667ca8a909cc3da6a9ea5ac75c40a00245fa0ff3543b1698a7e14529e053cae3e008ddabb02bbd760f46cadd252775a13f3fc0c1627078e46230d06d47de8fbcb5c05c7821ad1c33db4ac320f79b9b7d80ca91fe2bd210c42b7420fbf9d19de70ebfe974ff1738fdc53e0582c1537dc045ea1cd1e1cf7de600c34549a528a385e7b7a84d95d34c050035b8ffd56c8fe5000000000000000000000000002000000000000000000000000000100000000000000000000000000008000000000000000000000000000400000000000000000000000000030000000000000000000000000001]
noncomputable def gP : List Nat := [pa,pb]
noncomputable def gL : List Nat := [pa,pb,ss]
noncomputable def gK : List Nat := [pa,pb,xx]
noncomputable def gH : List Nat := gK ++ emb
noncomputable def gJ : List Nat := gH ++ [ss]
/-- the involution `x*t` generating K over P -/
noncomputable def uu : Nat := mm xx tt

end JankoIntersection.Bin


namespace JankoIntersection.Bin
open Subgroup
noncomputable def level0 : List Nat := [pa,pb,ss]
noncomputable def level1 : List Nat := [pa,pb]
theorem lvlOK0 : OK level0 := by
  intro a ha
  simp only [level0,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact pa_unit
  · exact pb_unit
  · exact ss_unit
noncomputable def words4 : List Word := [[0],[1],[0,0],[0,1],[1,0],[1,1],[0,0,0],[0,0,1],[0,1,0],[0,1,1],[1,0,0],[1,0,1],[1,1,0],[1,1,1],[0,0,0,0],[0,0,0,1],[0,0,1,0],[0,0,1,1],[0,1,0,0],[0,1,0,1],[0,1,1,0],[0,1,1,1],[1,0,0,0],[1,0,0,1],[1,0,1,0],[1,0,1,1],[1,1,0,0],[1,1,0,1],[1,1,1,0],[1,1,1,1]]

noncomputable def stepTest2 (A B T : List Nat) (ex : List Word) (e : Edges) (i : Fin 112) (n : Nat) : Bool :=
  decide (eye ∈ T) && decide (T.length = n) &&
  B.all (fun b => atRow i.val b == atRow i.val eye) &&
  decide (T.map (atRow i.val)).Nodup && transitions A (ex.map (word B)) T e

theorem checked_step2 {A B : List Nat} (hA : OK A) (bw tw ex : List Word) (e : Edges)
    (i : Fin 112) (n : Nat) (hb : bw.map (word A) = B)
    (check : stepTest2 A B (tw.map (word A)) ex e i n = true) :
    OK B ∧ grp B ≤ grp A ∧ Nat.card (grp A) = Nat.card (grp B) * n ∧
      ∀ g ∈ grp A, RowFix i g → g ∈ grp B := by
  obtain ⟨ob,eb⟩ := hb ▸ word_list hA bw
  obtain ⟨ot,et⟩ := word_list hA tw
  obtain ⟨oc,ec⟩ := word_list ob ex
  simp only [stepTest2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at check
  obtain ⟨⟨⟨⟨idT,len⟩,fixB⟩,uniq⟩,trans⟩ := check
  have fixC : ∀ b ∈ ex.map (word B), atRow i.val b = atRow i.val eye := by
    intro b hb'
    apply atRow_inj i
    rw [← valid (oc b hb'),eye_spec]
    exact grp_fix ob i fixB _ (ec (isGen hb'))
  obtain ⟨h1,h2⟩ := factor hA oc ot idT e trans (ec.trans eb) et i fixC uniq
  have same : grp (ex.map (word B)) = grp B :=
    le_antisymm ec (fun g hg => h2 g (eb hg) (grp_fix ob i fixB g hg))
  rw [same] at h1
  rw [← len]
  exact ⟨ob,eb,h1,fun g hg hf => ec (h2 g hg hf)⟩

noncomputable def lower0 : List Word := [[0],[1]]
noncomputable def reps0 : List Word := [[],[2],[2,0],[2,1],[2,0,0],[2,0,1],[2,1,0],[2,0,0,1],[2,0,1,1],[2,1,0,0],[2,1,0,1],[2,0,0,1,0],[2,0,0,1,1],[2,0,0,1,2],[2,0,1,1,1],[2,1,0,0,0],[2,1,0,1,0],[2,1,0,1,1],[2,0,0,1,0,0],[2,0,0,1,0,1],[2,0,0,1,1,0],[2,0,0,1,1,1],[2,0,0,1,2,1],[2,1,0,0,0,2],[2,1,0,1,0,0],[2,1,0,1,0,1],[2,1,0,1,1,2],[2,0,0,1,0,0,1],[2,0,0,1,2,1,1],[2,1,0,1,0,0,0],[2,0,0,1,0,0,1,0]]
noncomputable def edges0 : Edges := [
  [(0,[0]),(0,[1]),(1,[])],
  [(2,[]),(3,[]),(0,[])],
  [(4,[]),(5,[]),(2,[14,22,27,15,16,0])],
  [(6,[]),(1,[15,23,14,22,23,0]),(3,[19,24,24,24])],
  [(1,[25,18,18,19,6]),(7,[]),(4,[24,24,23,20])],
  [(7,[19,24,24,23]),(8,[]),(5,[14,18,18,23,16,26])],
  [(9,[]),(10,[]),(6,[15,24,18,18,16,0])],
  [(11,[]),(12,[]),(13,[])],
  [(12,[20,24,24,23]),(14,[]),(12,[14,25,18,18,19,6])],
  [(15,[]),(9,[16,25,24,24,16,1]),(9,[20,15,15,0])],
  [(16,[]),(17,[]),(14,[16,15,15,16,20,3])],
  [(18,[]),(19,[]),(11,[15,16,14,22,18,24])],
  [(20,[]),(21,[]),(8,[15,20,22,22,24,0])],
  [(14,[22,23,14,18,24,4]),(22,[]),(7,[])],
  [(21,[18,20,18,18,22,0]),(2,[]),(10,[23,14,25,16,18,2])],
  [(17,[22,16,16,16,1]),(20,[16,15,19,24,19,14]),(23,[])],
  [(24,[]),(25,[]),(18,[18,22,24,20])],
  [(23,[15,19,16,18,24,24,1]),(24,[14,22,16,18,23,10]),(26,[])],
  [(25,[16,16,15,24,14,1]),(27,[]),(16,[22,24,26,23,18,1])],
  [(27,[22,18,15,15,26,2]),(11,[16,15,15,16,15,1]),(25,[19,18,27,14,18,6])],
  [(8,[18,16,17,24,26,11]),(15,[18,16,16,17,19]),(20,[15,25,2])],
  [(19,[16,21,19,7]),(4,[]),(21,[18,25,16,22,24,8])],
  [(26,[16,19,17,21,14,3]),(28,[]),(22,[15,18,16,15,15,27])],
  [(3,[26,24,24,5]),(23,[18,18,25,18,22,0]),(15,[])],
  [(29,[]),(6,[16,15,14,24,12]),(24,[15,18,23,16,26,11])],
  [(13,[18,24,24,16,24,17]),(16,[15,24,14,22,24,0]),(19,[19,19,18,24,16,4])],
  [(22,[24,15,21,14,22,1]),(13,[14,19,26,18,11]),(17,[])],
  [(30,[]),(18,[15,24,14,22,24,0]),(27,[14,27,26,8])],
  [(5,[22,24,24,24,17]),(26,[18,15,16,18,7]),(28,[18,25,16,22,24,8])],
  [(10,[24,15,15,23,5]),(30,[15,20,16,19,14,1]),(29,[16,16,18,23])],
  [(28,[18,19,18,24,18,3]),(29,[14,18,24,20,28,3]),(30,[28,23,16,18,19])]]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
noncomputable def test0 : stepTest2 level0 level1 (reps0.map (word level0)) words4 edges0 0 31 = true := by decide +kernel
theorem factor0 : OK level1 ∧ grp level1 ≤ grp level0 ∧
    Nat.card (grp level0) = Nat.card (grp level1) * 31 ∧
    ∀ g ∈ grp level0, RowFix 0 g → g ∈ grp level1 :=
  checked_step2 lvlOK0 lower0 reps0 words4 edges0 0 31 (by decide +kernel) test0
theorem lvlOK1 : OK level1 := factor0.1
noncomputable def lower1 : List Word := [[0,1,0,1,0,1,0,0,0,1],[1,0,1,0,1,0,0,1,0,0]]
noncomputable def level2 : List Nat := lower1.map (word level1)
noncomputable def reps1 : List Word := [[],[0],[1],[0,0],[0,1],[1,0],[0,0,1],[0,1,1],[1,0,0],[1,0,1],[0,0,1,0],[0,0,1,1],[0,1,1,1],[1,0,0,0],[1,0,1,0],[1,0,1,1],[0,0,1,0,0],[0,0,1,0,1],[0,0,1,1,0],[0,0,1,1,1],[1,0,1,0,0],[1,0,1,0,1],[1,0,1,1,0],[0,0,1,0,0,1],[1,0,1,0,0,0],[1,0,1,0,1,0],[0,0,1,0,0,1,0],[1,0,1,0,1,0,1],[0,0,1,0,0,1,0,0],[1,0,1,0,1,0,1,0]]
noncomputable def edges1 : Edges := [
  [(1,[]),(2,[])],
  [(3,[]),(4,[])],
  [(5,[]),(0,[15,27,27,26])],
  [(0,[20,18,26,10]),(6,[])],
  [(6,[17,29,21,9]),(7,[])],
  [(8,[]),(9,[])],
  [(10,[]),(11,[])],
  [(11,[21,21,21]),(12,[])],
  [(13,[]),(8,[26,18,20,2])],
  [(14,[]),(15,[])],
  [(16,[]),(17,[])],
  [(18,[]),(19,[])],
  [(19,[18,20,18]),(1,[])],
  [(15,[20,20,24]),(18,[21,28,28,5])],
  [(20,[]),(21,[])],
  [(22,[]),(20,[19,21,16,2])],
  [(21,[26,28,18]),(23,[])],
  [(23,[18,29,21,4]),(10,[17,25,25,22])],
  [(7,[16,21,19,1]),(13,[17,17,23,16])],
  [(17,[16,29,23,0]),(3,[])],
  [(24,[]),(5,[17,19,16,3])],
  [(25,[]),(14,[15,17,17,23,13])],
  [(2,[29,20,21,6]),(22,[20,17,21,2])],
  [(26,[]),(16,[15,17,17,23,13])],
  [(9,[17,28,29,25]),(26,[18,21,22,1])],
  [(12,[17,28,29,9]),(27,[])],
  [(28,[]),(24,[15,15,28,3])],
  [(29,[]),(28,[19,26,1])],
  [(4,[25,26,20,5]),(29,[15,15,25])],
  [(27,[26,27,0]),(25,[17,28,17,1])]]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
noncomputable def test1 : stepTest2 level1 level2 (reps1.map (word level1)) words4 edges1 1 30 = true := by decide +kernel
theorem factor1 : OK level2 ∧ grp level2 ≤ grp level1 ∧
    Nat.card (grp level1) = Nat.card (grp level2) * 30 ∧
    ∀ g ∈ grp level1, RowFix 1 g → g ∈ grp level2 :=
  checked_step2 lvlOK1 lower1 reps1 words4 edges1 1 30 rfl test1
theorem lvlOK2 : OK level2 := factor1.1
noncomputable def lower2 : List Word := [[0,1,0,1],[0,1,1,0,1,0],[1,0,1,1,1,0,0],[0,0,1,0,1,0,0,0],[0,0,1,1,0,0,1,1],[0,1,1,0,0,0,1,0]]
noncomputable def level3 : List Nat := lower2.map (word level2)
noncomputable def reps2 : List Word := [[],[0],[1],[0,0],[0,1],[1,0],[1,1],[0,0,0],[0,0,1],[0,1,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1],[0,0,0,1],[0,0,1,0],[0,0,1,1],[0,1,0,0],[0,1,1,0],[0,1,1,1],[1,0,1,1],[1,1,1,0],[1,1,1,1],[0,0,1,1,0],[0,1,1,1,0],[0,1,1,1,1],[1,1,1,1,1],[0,1,1,1,1,1]]
noncomputable def edges2 : Edges := [
  [(1,[]),(2,[])],
  [(3,[]),(4,[])],
  [(5,[]),(6,[])],
  [(7,[]),(8,[])],
  [(9,[]),(10,[])],
  [(2,[1,3,5]),(11,[])],
  [(12,[]),(13,[])],
  [(0,[]),(14,[])],
  [(15,[]),(16,[])],
  [(17,[]),(0,[0])],
  [(18,[]),(19,[])],
  [(4,[1]),(20,[])],
  [(6,[1,2,5,0,5]),(5,[0,1,5])],
  [(21,[]),(22,[])],
  [(14,[4,2,4]),(17,[2,1,3])],
  [(13,[2,5,2]),(1,[3])],
  [(23,[]),(12,[1,2,1,4,5,4])],
  [(11,[1]),(23,[0,3,4])],
  [(10,[5,1]),(7,[1])],
  [(24,[]),(25,[])],
  [(20,[2,2,2,3]),(3,[2])],
  [(8,[5,2,5]),(24,[1,4,2,3])],
  [(22,[5,2,5,1]),(26,[])],
  [(26,[4]),(21,[2,3,5,2])],
  [(19,[3,4,2]),(18,[5,0,1])],
  [(16,[1,2,5,4,2]),(27,[])],
  [(25,[1,2,3,5,2,1]),(9,[0])],
  [(27,[0,5,2,4,5]),(15,[3])]]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
noncomputable def test2 : stepTest level2 level3 (reps2.map (word level2)) edges2 2 28 = true := by decide +kernel
theorem factor2 : OK level3 ∧ grp level3 ≤ grp level2 ∧
    Nat.card (grp level2) = Nat.card (grp level3) * 28 ∧
    ∀ g ∈ grp level2, RowFix 2 g → g ∈ grp level3 :=
  checked_step lvlOK2 lower2 reps2 edges2 2 28 rfl test2
theorem lvlOK3 : OK level3 := factor2.1
noncomputable def lower3 : List Word := [[0],[2,2],[2,3,4],[1,2,1,2]]
noncomputable def level4 : List Nat := lower3.map (word level3)
noncomputable def reps3 : List Word := [[],[1],[2],[3],[4],[5],[1,2],[1,3],[1,4],[1,5],[2,5],[3,5],[4,5],[5,2],[5,4],[1,3,5],[1,4,5],[1,5,2],[2,5,2],[3,5,2],[4,5,2],[5,2,1],[5,2,4],[5,4,2]]
noncomputable def edges3 : Edges := [
  [(0,[0]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])],
  [(1,[0]),(0,[]),(6,[]),(7,[]),(8,[]),(9,[])],
  [(2,[0]),(6,[1,3]),(0,[1]),(4,[2]),(3,[2]),(10,[])],
  [(3,[0]),(7,[]),(4,[0,2]),(0,[]),(2,[2]),(11,[])],
  [(4,[0]),(8,[]),(3,[0,1,2]),(2,[2]),(0,[]),(12,[])],
  [(11,[0]),(12,[1]),(13,[]),(11,[]),(14,[]),(8,[1])],
  [(6,[0]),(2,[1,3]),(1,[1]),(8,[1,2,3]),(7,[1,2,3]),(14,[0,1,2])],
  [(7,[0]),(3,[]),(8,[0,1,2,3]),(1,[]),(6,[1,2,3]),(15,[])],
  [(8,[0]),(4,[]),(7,[0,2,3]),(6,[1,2,3]),(1,[]),(16,[])],
  [(15,[0]),(16,[1]),(17,[]),(15,[]),(10,[0,2,3]),(4,[1])],
  [(12,[0,2]),(11,[1,2]),(18,[]),(12,[2]),(9,[0,2,3]),(7,[1,2])],
  [(5,[0]),(10,[1,2]),(19,[]),(5,[]),(16,[0,3]),(6,[2,3])],
  [(10,[0,2]),(5,[1]),(20,[]),(10,[2]),(15,[0,3]),(1,[1])],
  [(19,[0]),(21,[]),(10,[0,2,3]),(13,[0]),(22,[]),(21,[2,3])],
  [(16,[3]),(15,[0,1,3]),(23,[]),(16,[0,3]),(5,[]),(3,[0,1,3])],
  [(9,[0]),(14,[0,1,3]),(22,[0]),(9,[]),(12,[0,3]),(2,[1,2])],
  [(14,[3]),(9,[1]),(21,[0]),(14,[0,3]),(11,[0,3]),(0,[1])],
  [(22,[]),(20,[0]),(14,[]),(17,[0]),(19,[0]),(20,[0,1,2])],
  [(20,[0,2]),(22,[2]),(5,[0,2,3]),(18,[0]),(21,[2]),(22,[1,3])],
  [(13,[0]),(23,[3]),(12,[0,3]),(19,[0]),(17,[0]),(23,[0,2])],
  [(18,[0,2]),(17,[0]),(11,[0,3]),(20,[0]),(23,[3]),(17,[1,2,3])],
  [(23,[0,3]),(13,[]),(15,[3]),(21,[0]),(18,[2]),(13,[0,2])],
  [(17,[]),(18,[2]),(16,[3]),(22,[0]),(13,[]),(18,[0,1])],
  [(21,[0,3]),(19,[3]),(9,[]),(23,[0]),(20,[3]),(19,[2,3])]]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
noncomputable def test3 : stepTest level3 level4 (reps3.map (word level3)) edges3 3 24 = true := by decide +kernel
theorem factor3 : OK level4 ∧ grp level4 ≤ grp level3 ∧
    Nat.card (grp level3) = Nat.card (grp level4) * 24 ∧
    ∀ g ∈ grp level3, RowFix 3 g → g ∈ grp level4 :=
  checked_step lvlOK3 lower3 reps3 edges3 3 24 rfl test3
theorem lvlOK4 : OK level4 := factor3.1
noncomputable def lower4 : List Word := []
noncomputable def level5 : List Nat := lower4.map (word level4)
noncomputable def reps4 : List Word := [[],[0],[1],[2],[3],[0,1],[0,2],[0,3],[1,2],[1,3],[2,3],[0,1,2],[0,1,3],[0,2,3],[1,2,3],[0,1,2,3]]
noncomputable def edges4 : Edges := [
  [(1,[]),(2,[]),(3,[]),(4,[])],
  [(0,[]),(5,[]),(6,[]),(7,[])],
  [(5,[]),(0,[]),(8,[]),(9,[])],
  [(6,[]),(8,[]),(0,[]),(10,[])],
  [(7,[]),(9,[]),(10,[]),(0,[])],
  [(2,[]),(1,[]),(11,[]),(12,[])],
  [(3,[]),(11,[]),(1,[]),(13,[])],
  [(4,[]),(12,[]),(13,[]),(1,[])],
  [(11,[]),(3,[]),(2,[]),(14,[])],
  [(12,[]),(4,[]),(14,[]),(2,[])],
  [(13,[]),(14,[]),(4,[]),(3,[])],
  [(8,[]),(6,[]),(5,[]),(15,[])],
  [(9,[]),(7,[]),(15,[]),(5,[])],
  [(10,[]),(15,[]),(7,[]),(6,[])],
  [(15,[]),(10,[]),(9,[]),(8,[])],
  [(14,[]),(13,[]),(12,[]),(11,[])]]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
noncomputable def test4 : stepTest level4 level5 (reps4.map (word level4)) edges4 4 16 = true := by decide +kernel
theorem factor4 : OK level5 ∧ grp level5 ≤ grp level4 ∧
    Nat.card (grp level4) = Nat.card (grp level5) * 16 ∧
    ∀ g ∈ grp level4, RowFix 4 g → g ∈ grp level5 :=
  checked_step lvlOK4 lower4 reps4 edges4 4 16 rfl test4
theorem lvlOK5 : OK level5 := factor4.1

theorem bot5 : grp level5 = ⊥ := by
  change grp [] = ⊥
  simp [grp]

theorem card_D : Nat.card (grp level2) = 10752 := by
  rw [factor2.2.2.1, factor3.2.2.1, factor4.2.2.1, bot5, card_bot]

theorem card_P : Nat.card (grp level1) = 322560 := by
  rw [factor1.2.2.1,card_D]

theorem card_L : Nat.card (grp level0) = 9999360 := by
  rw [factor0.2.2.1,card_P]

theorem five_faithful {g : GL112} (h : g ∈ grp level0)
    (hf : ∀ i : Fin 112, i.val < 5 → RowFix i g) : g = 1 := by
  have h1 := factor0.2.2.2 g h (hf 0 (by decide))
  have h2 := factor1.2.2.2 g h1 (hf 1 (by decide))
  have h3 := factor2.2.2.2 g h2 (hf 2 (by decide))
  have h4 := factor3.2.2.2 g h3 (hf 3 (by decide))
  have h5 := factor4.2.2.2 g h4 (hf 4 (by decide))
  rwa [bot5, mem_bot] at h5

end JankoIntersection.Bin


namespace JankoIntersection.Bin.X1

open Matrix Subgroup

theorem lowL : ∀ g ∈ grp gL, low (g : Mat) :=
  low_group (xs := gL) lvlOK0 (by decide +kernel)

theorem action_injective : Function.Injective (action5 (grp gL) lowL) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have h : cut ((g.val⁻¹ : GL112) : Mat) = 1 :=
    eq_cut fun v => congrArg (fun a : BinaryLinearGroup 5 => a v) hg
  have hl := lowL _ ((grp gL).inv_mem g.property)
  have hx : g.val⁻¹ = 1 := five_faithful ((grp gL).inv_mem g.property)
    (fun i hi => rowFix_of_cut hl h ⟨i.val,hi⟩)
  exact Subtype.ext (inv_eq_one.mp hx)

theorem action_bijective : Function.Bijective (action5 (grp gL) lowL) := by
  have : Finite (BinaryLinearGroup 5) := Nat.finite_of_card_ne_zero (by rw [card_five]; decide)
  exact (Nat.bijective_iff_injective_and_card _).mpr
    ⟨action_injective,(show Nat.card (grp gL) = 9999360 from card_L).trans card_five.symm⟩

noncomputable def aL : ↥(grp gL) ≃* BinaryLinearGroup 5 :=
  MulEquiv.ofBijective (action5 (grp gL) lowL) action_bijective

noncomputable def eL : BinaryLinearGroup 5 ≃* ↥(grp gL) := aL.symm

theorem action5_back (H : Subgroup GL112) (hl : ∀ g ∈ H, low (g : Mat)) (g : ↥H) (v : V 5) :
    (action5 H hl g v) ᵥ* cut (g.val : Mat) = v :=
  (action5 H hl g).symm_apply_apply v

theorem aL_back (g : ↥(grp gL)) (v : V 5) : (aL g v) ᵥ* cut (g.val : Mat) = v :=
  action5_back (grp gL) lowL g v

theorem eL_apply (a : BinaryLinearGroup 5) (v : V 5) :
    v ᵥ* cut (((eL a).val⁻¹ : GL112) : Mat) = a v :=
  congrArg (fun b : BinaryLinearGroup 5 => b v) (aL.apply_symm_apply a)

theorem row_of_vec {g : GL112} (hg : low g.val) (i : Fin 5)
    (h : (Pi.single i 1 : V 5) ᵥ* cut (g : Mat) = Pi.single i 1) : RowFix (ix i) g := by
  funext j
  by_cases hj : 5 ≤ j.val
  · exact (hg i j hj).trans (low_one i j hj).symm
  · rw [single_vecMul,one_smul] at h
    refine (congrFun h ⟨j.val,by omega⟩).trans ?_
    change _ = (1 : Mat) (ix i) j
    rw [Pi.single_apply, Matrix.one_apply]
    by_cases he : ix i = j
    · rw [if_pos he,if_pos (Fin.ext (show j.val = i.val from (congrArg Fin.val he).symm))]
    · rw [if_neg he,if_neg (fun hh => he (Fin.ext (show i.val = j.val from (congrArg Fin.val hh).symm)))]

theorem first_fixed {a : BinaryLinearGroup 5} (ha : a ∈ coordinateStabilizer 5 1) :
    a (Pi.single 0 1) = Pi.single 0 1 := by
  have hm : a (Pi.single 0 1) ∈ coordinateVectors 5 1 :=
    (MulAction.mem_stabilizer_finset.mp ha (Pi.single 0 1)).mpr (by decide +kernel)
  have key : ∀ v : V 5, v ∈ coordinateVectors 5 1 → v = 0 ∨ v = Pi.single 0 1 := by
    decide +kernel
  rcases key _ hm with h | h
  · have hz : (Pi.single 0 1 : V 5) = 0 := a.injective (h.trans a.map_zero.symm)
    exact absurd hz (by decide +kernel)
  · exact h

theorem eL_point (a : BinaryLinearGroup 5) (ha : a ∈ coordinateStabilizer 5 1) :
    (eL a).val ∈ grp gP := by
  have hx := (grp gL).inv_mem (eL a).property
  have hr : RowFix 0 (eL a).val⁻¹ :=
    row_of_vec (lowL _ hx) 0 ((eL_apply a _).trans (first_fixed ha))
  exact (grp gP).inv_mem_iff.mp (factor0.2.2.2 _ hx hr)

theorem eL_plane (a : BinaryLinearGroup 5) (ha : a ∈ fixedPlane) :
    (eL a).val ∈ grp level2 := by
  have hx := (grp gL).inv_mem (eL a).property
  have fx (i : Fin 5) (hi : (Pi.single i 1 : V 5) ∈ coordinateVectors 5 2) :
      RowFix (ix i) (eL a).val⁻¹ :=
    row_of_vec (lowL _ hx) i ((eL_apply a _).trans
      ((mem_fixingSubgroup_iff _).mp ha _ (Finset.mem_coe.mpr hi)))
  have h0 : RowFix 0 (eL a).val⁻¹ := fx 0 (by decide +kernel)
  have h1 : RowFix 1 (eL a).val⁻¹ := fx 1 (by decide +kernel)
  exact (grp level2).inv_mem_iff.mp (factor1.2.2.2 _ (factor0.2.2.2 _ hx h0) h1)

theorem identify {y : Nat} (uy : IsUnit (mat y)) (hy : readU y ∈ grp gL)
    (a : BinaryLinearGroup 5) (h : ∀ v : V 5, a (v ᵥ* cut (mat y)) = v) :
    (eL a).val = readU y := by
  have key : aL ⟨readU y,hy⟩ = a := by
    apply LinearEquiv.ext
    intro v
    have hi : (aL ⟨readU y,hy⟩ v) ᵥ* cut (mat y) = v := by
      have hb := aL_back ⟨readU y,hy⟩ v
      dsimp only at hb
      rwa [valid uy] at hb
    exact (h _).symm.trans (congrArg a hi)
  have he : eL a = ⟨readU y,hy⟩ := by rw [← key]; exact aL.symm_apply_apply _
  rw [he]

noncomputable def yy : Nat := mm ss tt
noncomputable def xi : Nat := mm xx xx
noncomputable def gg : Nat := mm yy xi

theorem yy_unit : IsUnit (mat yy) := by rw [yy,mm_spec]; exact ss_unit.mul tt_unit
theorem xi_unit : IsUnit (mat xi) := by rw [xi,mm_spec]; exact xx_unit.mul xx_unit
theorem gg_unit : IsUnit (mat gg) := by rw [gg,mm_spec]; exact yy_unit.mul xi_unit

theorem tt_word : word gP [0,0,0,0,0,1,1,0,1,1] = tt := by decide +kernel

theorem ttP : readU tt ∈ grp gP := word_mem (xs := gP) lvlOK1 _ tt_word

theorem grp_mono {xs ys : List Nat} (h : xs ⊆ ys) : grp xs ≤ grp ys :=
  grp_le.mpr fun _ ha => isGen (h ha)

theorem PleK : grp gP ≤ grp gK :=
  grp_mono (show gP ⊆ gP ++ [xx] from List.subset_append_left _ _)
theorem KleH : grp gK ≤ grp gH := grp_mono (List.subset_append_left gK emb)
theorem HleJ : grp gH ≤ grp gJ := grp_mono (List.subset_append_left gH [ss])
theorem KleJ : grp gK ≤ grp gJ := KleH.trans HleJ
theorem PleL : grp gP ≤ grp gL :=
  grp_mono (show gP ⊆ gP ++ [ss] from List.subset_append_left _ _)
theorem ssJ : readU ss ∈ grp gJ :=
  isGen (List.mem_append_right gH (List.mem_singleton.mpr rfl))
theorem ssL : readU ss ∈ grp gL :=
  isGen (show ss ∈ gP ++ [ss] from List.mem_append_right gP (List.mem_singleton.mpr rfl))
theorem xxK : readU xx ∈ grp gK :=
  isGen (show xx ∈ gP ++ [xx] from List.mem_append_right gP (List.mem_singleton.mpr rfl))

theorem LleJ : grp gL ≤ grp gJ := by
  rw [grp_le]
  intro a ha
  rcases List.mem_append.mp (show a ∈ gP ++ [ss] from ha) with h | h
  · exact KleJ (PleK (isGen h))
  · rw [List.mem_singleton.mp h]; exact ssJ

theorem yyL : readU yy ∈ grp gL := by
  rw [yy,read_mul ss_unit tt_unit]
  exact (grp gL).mul_mem ssL (PleL ttP)

theorem yy_cut : cut (mat yy) = !![1,1,0,0,0;1,0,0,0,0;0,0,1,0,0;0,0,0,1,0;0,0,0,0,1] := by
  decide +kernel

theorem tt_cut : cut (mat tt) = !![1,0,0,0,0;1,1,0,0,0;0,0,1,0,0;0,0,0,1,0;0,0,0,0,1] := by
  decide +kernel

theorem eL_rotate : (eL (diagonal rotate)).val = readU yy := by
  apply identify yy_unit yyL
  rw [yy_cut]
  decide +kernel

theorem eL_reflect : (eL (diagonal reflect)).val = readU tt := by
  apply identify tt_unit (PleL ttP)
  rw [tt_cut]
  decide +kernel

theorem conj_closed_gen {G : Type} [Group G] (H : Subgroup G) (S : Set G) (hS : H = closure S)
    (a : G) (h : ∀ b ∈ S, a * b * a⁻¹ ∈ H) : ∀ g ∈ H, a * g * a⁻¹ ∈ H := by
  have hle : H ≤ H.comap (MulAut.conj a).toMonoidHom := by
    conv_lhs => rw [hS]
    exact (closure_le _).mpr h
  exact fun g hg => hle hg

theorem conj_closed {xs : List Nat} (ho : OK xs) {a : Nat} (ha : IsUnit (mat a)) (ws : List Word)
    (h : matchAll (fun b w => mm a b == mm (word xs w) a) xs ws = true) :
    ∀ g ∈ grp xs, readU a * g * (readU a)⁻¹ ∈ grp xs := by
  apply conj_closed_gen (grp xs) (readU '' {b | b ∈ xs}) rfl (readU a)
  rintro x ⟨b,hb,hx⟩
  obtain ⟨w,hw⟩ := matchAll_get h hb
  obtain ⟨uw,mw⟩ := word_spec ho w
  have hm : mm a b = mm (word xs w) a := eq_of_beq hw
  have he : readU a * readU b = readU (word xs w) * readU a := by
    rw [← read_mul ha (ho b hb), ← read_mul uw ha, hm]
  rw [← hx, he, mul_inv_cancel_right]
  exact mw

theorem xxD : ∀ g ∈ grp level2, readU xx * g * (readU xx)⁻¹ ∈ grp level2 :=
  conj_closed lvlOK2 xx_unit [[0,0,0,1,1,1,0,0,1,1,1,0,0,1,1,1],[1,1,0,1,0]]
    (by decide +kernel)

theorem yyD : ∀ g ∈ grp level2, readU yy * g * (readU yy)⁻¹ ∈ grp level2 :=
  conj_closed lvlOK2 yy_unit [[0,0,0,1,0,1,1,0,1],[1,0,1,1,0,0,0,1,1,0,1,1,1]]
    (by decide +kernel)

theorem local_test : mm gg yy = mm xi gg ∧ mm gg tt = mm (mm xi tt) gg := by
  decide +kernel

theorem DleP : grp level2 ≤ grp gP := factor1.2.1

theorem final_assembly (hj : IsJanko4 ↥(grp gJ)) (hm : IsMathieu24 ↥(grp gK)) :
    type_of% @OMA.S_mo_501491.main := by
  have hi : readU xi = readU xx * readU xx := read_mul xx_unit xx_unit
  have hg : readU gg = readU yy * readU xi := read_mul yy_unit xi_unit
  have h1 : readU gg * readU yy = readU xi * readU gg := by
    rw [← read_mul gg_unit yy_unit, ← read_mul xi_unit gg_unit, local_test.1]
  have h2 : readU gg * readU tt = readU xi * readU tt * readU gg := by
    rw [← read_mul gg_unit tt_unit, ← read_mul xi_unit tt_unit, ← read_mul _ gg_unit,
      local_test.2]
    rw [mm_spec]; exact xi_unit.mul tt_unit
  have hik : readU xi ∈ grp gK := by rw [hi]; exact (grp gK).mul_mem xxK xxK
  refine inside_configuration (grp gK) (grp gL) (grp gJ) (grp level2) hj hm KleJ LleJ eL
    (fun a ha => PleK (eL_point a ha)) eL_plane (readU gg) ?_ ?_ ?_ ?_
  · rw [hg]; exact (grp gJ).mul_mem (LleJ yyL) (KleJ hik)
  · intro a ha
    have h := PleK (DleP (yyD _ (xxD _ (xxD a ha))))
    rw [hg,hi]
    simpa only [_root_.mul_inv_rev,mul_assoc] using h
  · rw [eL_rotate,h1,mul_inv_cancel_right]; exact hik
  · rw [eL_reflect,h2,mul_inv_cancel_right]; exact (grp gK).mul_mem hik (PleK ttP)

end JankoIntersection.Bin.X1


namespace JankoIntersection.Bin.X1

open Matrix Subgroup

noncomputable def bpow (a : Nat) : List Bool → Nat
  | [] => eye
  | b::bs => cond b (mm (mm (bpow a bs) (bpow a bs)) a) (mm (bpow a bs) (bpow a bs))

noncomputable def bitval : List Bool → Nat
  | [] => 0
  | b::bs => 2 * bitval bs + cond b 1 0

theorem bpow_spec {a : Nat} (ha : IsUnit (mat a)) (bs : List Bool) :
    IsUnit (mat (bpow a bs)) ∧ readU (bpow a bs) = readU a ^ bitval bs := by
  induction bs with
  | nil => exact ⟨eye_unit,read_eye.trans (pow_zero _).symm⟩
  | cons b bs ih =>
    obtain ⟨hu,he⟩ := ih
    have h1 : IsUnit (mat (mm (bpow a bs) (bpow a bs))) := by rw [mm_spec]; exact hu.mul hu
    have h2 : readU (mm (bpow a bs) (bpow a bs)) = readU a ^ (2 * bitval bs) := by
      rw [read_mul hu hu,he,← pow_add,two_mul]
    cases b with
    | false => exact ⟨h1,h2⟩
    | true =>
      refine ⟨?_,?_⟩
      · change IsUnit (mat (mm (mm (bpow a bs) (bpow a bs)) a))
        rw [mm_spec]; exact h1.mul ha
      · change readU (mm (mm (bpow a bs) (bpow a bs)) a) = readU a ^ (2 * bitval bs + 1)
        rw [read_mul h1 ha,h2,pow_succ]

theorem power_kill {xs : List Nat} (ho : OK xs) (bs : List Bool) (ws : List Word)
    (h : matchAll (fun a w => bpow (word xs w) bs == eye && bpow (mm (word xs w) a) bs == eye)
      xs ws = true) (X J : Subgroup GL112) (hJ : grp xs ≤ J)
    (hX : ∀ g ∈ J, g ^ bitval bs = 1 → g ∈ X) : grp xs ≤ X := by
  rw [grp_le]
  intro a ha
  obtain ⟨w,hw⟩ := matchAll_get h ha
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨uw,mw⟩ := word_spec ho w
  have ua := ho a ha
  have uwa : IsUnit (mat (mm (word xs w) a)) := by rw [mm_spec]; exact uw.mul ua
  have p1 : readU (word xs w) ^ bitval bs = 1 := by
    rw [← (bpow_spec uw bs).2,eq_of_beq h1,read_eye]
  have p2 : (readU (word xs w) * readU a) ^ bitval bs = 1 := by
    rw [← read_mul uw ua,← (bpow_spec uwa bs).2,eq_of_beq h2,read_eye]
  exact (X.mul_mem_cancel_left (hX _ (hJ mw) p1)).mp
    (hX _ (hJ ((grp xs).mul_mem mw (isGen ha))) p2)

theorem gK_OK : OK gK := by
  intro a ha
  rcases List.mem_append.mp (show a ∈ gP ++ [xx] from ha) with h | h
  · exact lvlOK1 a h
  · rw [List.mem_singleton.mp h]; exact xx_unit

theorem kill_K (X : Subgroup GL112) (hX : ∀ g ∈ grp gK, g ^ 23 = 1 → g ∈ X) : grp gK ≤ X := by
  have hb : bitval [true,true,true,false,true] = 23 := by decide
  exact power_kill gK_OK [true,true,true,false,true]
    [[2,0,0,1,2,2,0,0,1],[0,0,0,1,0,2],[2,0,2,2,1,0,1,1,1]] (by decide +kernel)
    X (grp gK) le_rfl (by rw [hb]; exact hX)

theorem conj_row {i : Fin 112} {p g : GL112} (h : RowFix i (p * g * p⁻¹)) :
    (p : Mat).row i ᵥ* (g : Mat) = (p : Mat).row i := by
  have he : ((p * g : GL112) : Mat) = ((p * g * p⁻¹ : GL112) : Mat) * (p : Mat) := by
    rw [← Units.val_mul,inv_mul_cancel_right]
  have h' : ((p * g * p⁻¹ : GL112) : Mat).row i = (1 : Mat).row i := h
  calc (p : Mat).row i ᵥ* (g : Mat) = ((p * g : GL112) : Mat).row i := by
        rw [Units.val_mul,row_mul]
    _ = ((p * g * p⁻¹ : GL112) : Mat).row i ᵥ* (p : Mat) := by rw [he,row_mul]
    _ = (p : Mat).row i := by rw [h',← row_mul,one_mul]

theorem row_test {i : Fin 112} {u a : Nat} (h : atRow i.val (mm u a) = atRow i.val u) :
    (mat u).row i ᵥ* mat a = (mat u).row i := by
  rw [← row_mul,← mm_spec,← atRow_eq,h,atRow_eq]

theorem uu_unit : IsUnit (mat uu) := by rw [uu,mm_spec]; exact xx_unit.mul tt_unit

theorem uuK : readU uu ∈ grp gK := by
  rw [uu,read_mul xx_unit tt_unit]
  exact (grp gK).mul_mem xxK (PleK ttP)

theorem point_test : (reps1.map (word level1)).all (fun t =>
    t == eye || !(atRow (0 : Fin 112).val (mm uu t) == atRow (0 : Fin 112).val uu)) = true := by
  decide +kernel

theorem plane_test : level2.all (fun b =>
    atRow (0 : Fin 112).val (mm uu b) == atRow (0 : Fin 112).val uu) = true := by
  decide +kernel

theorem point_stab {g : GL112} (hg : g ∈ grp gP)
    (hf : (mat uu).row 0 ᵥ* (g : Mat) = (mat uu).row 0) : g ∈ grp level2 := by
  have check := test1
  simp only [stepTest2, Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨idT,_⟩,_⟩,_⟩,trans⟩ := check
  obtain ⟨ot,_⟩ := word_list lvlOK1 reps1
  obtain ⟨oc,ec⟩ := word_list lvlOK2 words4
  obtain ⟨b,hb',t,ht,rfl⟩ := cover lvlOK1 oc ot idT edges1 trans g hg
  have hb : b ∈ grp level2 := ec hb'
  have hbf : (mat uu).row 0 ᵥ* (b : Mat) = (mat uu).row 0 := by
    apply group_ind (p := fun x => (mat uu).row 0 ᵥ* (x : Mat) = (mat uu).row 0) _ _ hb
    · exact vecMul_one _
    · intro x hx a ha
      rw [Units.val_mul,← vecMul_vecMul,hx,valid (lvlOK2 a ha)]
      exact row_test (eq_of_beq (List.all_eq_true.mp plane_test a ha))
  rw [Units.val_mul,← vecMul_vecMul,hbf,valid (ot t ht),← row_mul,← mm_spec] at hf
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp point_test t ht) with h | h
  · rw [eq_of_beq h,read_eye,mul_one]; exact hb
  · rw [atRow_inj 0 hf] at h
    simp at h

noncomputable def spanWords : List Word := [[],[1],[0,0,1,0,0,1,0,0],[1,0,1,0,0,0]]

theorem span_test : ∀ k : Fin 4, atRow (1 : Fin 112).val (word gP (spanWords.getD k.val [])) =
    atRow (k.val+1) eye := by
  decide +kernel

theorem point_row {g : GL112} (hg : g ∈ grp gP) : RowFix 0 g :=
  grp_fix (xs := gP) lvlOK1 0 (by decide +kernel) g hg

theorem line_row {g : GL112} (hg : g ∈ grp level2) : RowFix 1 g :=
  grp_fix (xs := level2) lvlOK2 1 (by decide +kernel) g hg

theorem core_K (X : Subgroup GL112) (hX : X ≤ grp gP)
    (nor : grp gK ≤ normalizer (X : Set GL112)) : X = ⊥ := by
  have conj {k g : GL112} (hk : k ∈ grp gK) (hg : g ∈ X) : k * g * k⁻¹ ∈ X :=
    (mem_normalizer_iff.mp (nor hk) g).mp hg
  have hD : ∀ g ∈ X, g ∈ grp level2 := by
    intro g hg
    apply point_stab (hX hg)
    have h := conj_row (point_row (hX (conj uuK hg)))
    rwa [valid uu_unit] at h
  rw [eq_bot_iff_forall]
  intro g hg
  apply five_faithful (PleL (hX hg))
  intro i hi
  by_cases h0 : i.val = 0
  · rw [show i = 0 from Fin.ext h0]
    exact point_row (hX hg)
  obtain ⟨uw,mw⟩ := word_spec (xs := gP) lvlOK1 (spanWords.getD (i.val-1) [])
  have h := conj_row (line_row (hD _ (conj (PleK mw) hg)))
  have ht : atRow (1 : Fin 112).val (word gP (spanWords.getD (i.val-1) [])) = atRow i.val eye :=
    (span_test ⟨i.val-1,by omega⟩).trans
      (congrArg (fun k => atRow k eye) (show i.val-1+1 = i.val by omega))
  have he : (mat (word gP (spanWords.getD (i.val-1) []))).row 1 = (1 : Mat).row i := by
    rw [← atRow_eq,ht,← eye_spec]
    exact atRow_eq eye i
  rw [valid uw,he,← row_mul,one_mul] at h
  exact h

theorem K_simple (hc : Nat.card (grp gK) = 244823040)
    (hm : MaxBetween (grp gP) (grp gK)) : IsSimpleGroup ↥(grp gK) := by
  apply simple_from_actions (grp gP) (grp gK) 23 _ (by rw [hc]; decide) PleK hm core_K
    (fun X _ _ hX => kill_K X hX)
  rw [show Nat.card (grp gP) = 322560 from card_P]
  norm_num

end JankoIntersection.Bin.X1


namespace JankoIntersection.Bin.X2
open Subgroup Matrix

theorem emb_sq : ∀ e ∈ emb, mm e e = eye := by decide +kernel
theorem okE : OK emb := fun e he => unit_of_inv e e (emb_sq e he)
theorem okP : OK gP := by
  intro a ha
  simp only [gP,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl
  · exact pa_unit
  · exact pb_unit
theorem okL : OK gL := by
  intro a ha
  simp only [gL,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact pa_unit
  · exact pb_unit
  · exact ss_unit
theorem okK : OK gK := by
  intro a ha
  simp only [gK,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact pa_unit
  · exact pb_unit
  · exact xx_unit
theorem okH : OK gH := by
  intro a ha
  rcases List.mem_append.mp (show a ∈ gK ++ emb from ha) with h|h
  · exact okK a h
  · exact okE a h
theorem okJ : OK gJ := by
  intro a ha
  rcases List.mem_append.mp (show a ∈ gH ++ [ss] from ha) with h|h
  · exact okH a h
  · rw [List.mem_singleton.mp h]
    exact ss_unit

theorem row_eq {a b : Nat} {i : Fin 112} (h : atRow i.val a = atRow i.val b) :
    (mat a).row i = (mat b).row i := by
  rw [← atRow_eq, ← atRow_eq, h]

theorem fix_left {xs : List Nat} (ho : OK xs) (W : Nat) (i : Fin 112)
    (hf : ∀ a ∈ xs, atRow i.val (mm W a) = atRow i.val W) :
    ∀ g ∈ grp xs, (mat W * (g : Mat)).row i = (mat W).row i := by
  intro g hg
  apply group_ind (p := fun u => (mat W * (u : Mat)).row i = (mat W).row i) _ _ hg
  · rw [Units.val_one, mul_one]
  · intro x hx a ha
    rw [Units.val_mul, valid (ho _ ha), ← mul_assoc, row_mul, hx, ← row_mul, ← mm_spec]
    exact row_eq (hf a ha)

/-- commuting involutions separated by the rows of W -/
noncomputable def indep (W : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | a::xs, i => mm a a == eye && xs.all (fun b => mm a b == mm b a &&
      atRow i (mm W b) == atRow i W) && !(atRow i (mm W a) == atRow i W) && indep W xs (i+1)

theorem indep_card (W : Nat) (xs : List Nat) : ∀ i, i + xs.length ≤ 112 →
    indep W xs i = true → OK xs ∧ Nat.card ↥(grp xs) = 2 ^ xs.length := by
  induction xs with
  | nil =>
    intro i _ _
    refine ⟨fun a ha => absurd ha List.not_mem_nil, ?_⟩
    have h : grp [] = ⊥ := by simp [grp]
    rw [h, card_bot]; rfl
  | cons a xs ih =>
    intro i hi h
    rw [List.length_cons] at hi
    simp only [indep, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne] at h
    obtain ⟨⟨⟨h2,hc⟩,hn⟩,hr⟩ := h
    obtain ⟨ox,cx⟩ := ih (i+1) (by omega) hr
    have ua : IsUnit (mat a) := unit_of_inv a a h2
    have oa : OK (a::xs) := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ua
      · exact ox b hb
    refine ⟨oa, ?_⟩
    have aa : readU a * readU a = 1 := by rw [← read_mul ua ua, h2, read_eye]
    have comm : ∀ b ∈ xs, readU a * readU b = readU b * readU a := by
      intro b hb
      rw [← read_mul ua (ox b hb), (hc b hb).1, read_mul (ox b hb) ua]
    have na : readU a ∉ grp xs := by
      intro hm
      have hf := fix_left ox W ⟨i,by omega⟩ (fun b hb => (hc b hb).2) _ hm
      rw [valid ua, ← mm_spec] at hf
      exact hn (atRow_inj _ hf)
    have sub : grp xs ≤ grp (a::xs) := grp_le.mpr fun b hb => isGen (List.mem_cons_of_mem _ hb)
    have ma : readU a ∈ grp (a::xs) := isGen List.mem_cons_self
    let F : Bool × ↥(grp xs) → ↥(grp (a::xs)) := fun p =>
      match p with
      | (false,b) => ⟨b.val, sub b.property⟩
      | (true,b) => ⟨b.val * readU a, mul_mem (sub b.property) ma⟩
    have hinj : Function.Injective F := by
      rintro ⟨u,b⟩ ⟨w,c⟩ he
      have hv := congrArg Subtype.val he
      cases u <;> cases w
      · exact Prod.ext rfl (Subtype.ext hv)
      · refine absurd ?_ na
        have hv' : b.val = c.val * readU a := hv
        rw [show readU a = c.val⁻¹ * b.val by rw [hv', inv_mul_cancel_left]]
        exact mul_mem (inv_mem c.property) b.property
      · refine absurd ?_ na
        have hv' : b.val * readU a = c.val := hv
        rw [show readU a = b.val⁻¹ * c.val by rw [← hv', inv_mul_cancel_left]]
        exact mul_mem (inv_mem b.property) c.property
      · have hv' : b.val * readU a = c.val * readU a := hv
        exact Prod.ext rfl (Subtype.ext (mul_right_cancel hv'))
    have hsur : Function.Surjective F := by
      rintro ⟨g,hg⟩
      have key : ∃ b ∈ grp xs, g = b ∨ g = b * readU a := by
        apply group_ind (p := fun u => ∃ b ∈ grp xs, u = b ∨ u = b * readU a) _ _ hg
        · exact ⟨1,one_mem _,Or.inl rfl⟩
        · rintro u ⟨b,hb,hu⟩ c hcm
          rcases List.mem_cons.mp hcm with rfl|hcm
          · rcases hu with rfl|rfl
            · exact ⟨_,hb,Or.inr rfl⟩
            · exact ⟨b,hb,Or.inl (by rw [mul_assoc,aa,mul_one])⟩
          · refine ⟨b * readU c, mul_mem hb (isGen hcm), ?_⟩
            rcases hu with rfl|rfl
            · exact Or.inl rfl
            · exact Or.inr (by rw [mul_assoc,comm c hcm,mul_assoc])
      obtain ⟨b,hb,rfl|rfl⟩ := key
      · exact ⟨(false,⟨_,hb⟩),rfl⟩
      · exact ⟨(true,⟨b,hb⟩),rfl⟩
    rw [← Nat.card_eq_of_bijective F ⟨hinj,hsur⟩, Nat.card_prod, cx, List.length_cons, pow_succ,
      mul_comm]
    congr 1
    simp

noncomputable def wE : Nat := 0xbea06a49149f00c4f3b97d5a7b70fd95233203ae2a31b8aaf94b24bf283ba40157fba930f8feeb93f6964d3bf0f0a0a2e5d6665c1751aa077c3f3eaa20cf95c58c1200e87c7f9f5c8935a3851c981a6e01c561533328d9e5d5dbf3cae3268dd3045a5da8e5cef4c79e4d27e6a85cd1b896ab6bb0ace19927bfb4860d3ce154049aab77343cf574eceb7b8ae8537aec53c13a9bf79e6735ae7f9e
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
noncomputable def indepE : indep wE emb 0 = true := by decide +kernel

theorem card_E : Nat.card ↥(grp emb) = 2048 :=
  (indep_card wE emb 0 (by decide) indepE).2

noncomputable def conjTest (k : Nat) (xs : List Nat) (ws : List Word) : Bool :=
  matchAll (fun a w => mm k a == mm (word xs w) k) xs ws

theorem norm_word {xs : List Nat} (ho : OK xs) {k : Nat} (uk : IsUnit (mat k)) (ws : List Word)
    (h : conjTest k xs ws = true) : readU k ∈ normalizer (grp xs : Set GL112) := by
  apply mem_normalizer_fintype
  intro n hn
  change _ ∈ grp xs
  apply group_ind (p := fun n => readU k * n * (readU k)⁻¹ ∈ grp xs) _ _ hn
  · rw [mul_one, mul_inv_cancel]
    exact one_mem _
  · intro g hg a ha
    obtain ⟨w,hw⟩ := matchAll_get h ha
    have he : mm k a = mm (word xs w) k := eq_of_beq hw
    have h1 : readU k * readU a = readU (word xs w) * readU k := by
      rw [← read_mul uk (ho a ha), he, read_mul (word_spec ho w).1 uk]
    have h2 : readU k * (g * readU a) * (readU k)⁻¹ =
        (readU k * g * (readU k)⁻¹) * readU (word xs w) := by
      rw [eq_comm, eq_mul_inv_iff_mul_eq, mul_assoc _ _ (readU k), ← h1]
      group
    rw [h2]
    exact mul_mem hg (word_spec ho w).2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
noncomputable def zn0 : conjTest pa emb [[0,1,3,4,5,6,7,10],[0,1,2,3,4,9,10],[1,2,3,4,5,8,10],[0,1,4,6,7,9],[0,1,2,3,6,7,9],[1,2,4,5,6,7,10],[3,4,6,10],[0,1,3,4,6,9,10],[0,2,4,6,7,9],[1,3,4,6,7,9,10],[0,1,3,4,6]] = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
noncomputable def zn1 : conjTest pb emb [[3,6,8],[0,3,5,8],[2,3,5,6,8],[1,2,3,4,5,6,7,9],[1,2,6,7,9,10],[3,7,10],[0,3,5,6,9,10],[0,5,6,8,10],[5,6,9,10],[2,4,9,10],[0,3,6,8,10]] = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
noncomputable def zn2 : conjTest xx emb [[4,8,9],[1,4,5,9],[0,1,4,5,6,7,10],[0,1,2,5,7,9],[0,1,2,3,6,7,10],[0,3,6,7,10],[1,3,4,6,7,9,10],[0,3,6,7,8,10],[1,3,4,5,9,10],[0,1,4,5,6,7,9,10],[6,7,9,10]] = true := by decide +kernel

theorem normK : grp gK ≤ normalizer (grp emb : Set GL112) := by
  rw [grp_le]
  intro a ha
  simp only [gK,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact norm_word okE pa_unit _ zn0
  · exact norm_word okE pb_unit _ zn1
  · exact norm_word okE xx_unit _ zn2

theorem disjoint_E (hs : IsSimpleGroup ↥(grp gK)) (hc : Nat.card ↥(grp gK) = 244823040) :
    Disjoint (grp emb) (grp gK) := by
  have hn : ((grp emb).subgroupOf (grp gK)).Normal := normal_subgroupOf_of_le_normalizer normK
  rcases hs.eq_bot_or_eq_top_of_normal _ hn with h|h
  · exact subgroupOf_eq_bot.mp h
  · have hd := card_dvd_of_le (subgroupOf_eq_top.mp h)
    rw [hc, card_E] at hd
    exact absurd hd (by norm_num)

theorem K_le_H : grp gK ≤ grp gH := grp_le.mpr fun _ h => isGen (List.mem_append_left _ h)
theorem E_le_H : grp emb ≤ grp gH := grp_le.mpr fun _ h => isGen (List.mem_append_right _ h)

theorem H_sup : grp gH = grp emb ⊔ grp gK := by
  apply le_antisymm
  · rw [grp_le]
    intro a ha
    rcases List.mem_append.mp (show a ∈ gK ++ emb from ha) with h|h
    · exact mem_sup_right (isGen h)
    · exact mem_sup_left (isGen h)
  · exact sup_le E_le_H K_le_H

theorem card_H (hs : IsSimpleGroup ↥(grp gK)) (hc : Nat.card ↥(grp gK) = 244823040) :
    Nat.card ↥(grp gH) = 501397585920 := by
  have hset := coe_mul_of_right_le_normalizer_left (grp emb) (grp gK) normK
  rw [← H_sup] at hset
  let F : ↥(grp emb) × ↥(grp gK) → ↥(grp gH) := fun p =>
    ⟨p.1.val * p.2.val, mul_mem (E_le_H p.1.property) (K_le_H p.2.property)⟩
  have hi : Function.Injective F := by
    intro p q h
    have hv := congrArg Subtype.val h
    dsimp only [F] at hv
    exact mul_injective_of_disjoint (disjoint_E hs hc) hv
  have hj : Function.Surjective F := by
    rintro ⟨g,hg⟩
    have hg' : g ∈ (grp gH : Set GL112) := hg
    rw [hset] at hg'
    obtain ⟨e,he,k,hk,rfl⟩ := Set.mem_mul.mp hg'
    exact ⟨(⟨e,he⟩,⟨k,hk⟩),rfl⟩
  rw [← Nat.card_eq_of_bijective F ⟨hi,hj⟩, Nat.card_prod, card_E, hc]

end JankoIntersection.Bin.X2


namespace JankoIntersection.Bin.X2
open Subgroup Matrix

theorem fix_v : ∀ g ∈ grp gH, (g : Mat).row 5 = (1 : Mat).row 5 :=
  grp_fix okH 5 (by decide +kernel)

theorem row_eq2 {a b : Nat} {i j : Fin 112} (h : atRow i.val a = atRow j.val b) :
    (mat a).row i = (mat b).row j := by
  rw [← atRow_eq, ← atRow_eq, h]

theorem getD_spec {xs : List Nat} (h : OK xs) (i : Nat) :
    IsUnit (mat (xs.getD i eye)) ∧ readU (xs.getD i eye) ∈ grp xs := by
  rcases get_mem xs i with hi | hi
  · exact ⟨h _ hi,isGen hi⟩
  · rw [hi, read_eye]
    exact ⟨eye_unit, one_mem _⟩

/-- row i+k of R is a generator image of an earlier row -/
noncomputable def spin (R : Nat) (xs : List Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | e::l, i => decide (e.2 < i) && atRow i R == atRow e.2 (mm R (xs.getD e.1 eye)) &&
      spin R xs l (i+1)

theorem spin_spec {xs : List Nat} (ho : OK xs) (R : Nat) (S : (Fin 112 → ZMod 2) → Prop)
    (hS : ∀ w, S w → ∀ g ∈ grp xs, S (w ᵥ* (g : Mat))) (l : List (Nat × Nat)) :
    ∀ i, i + l.length = 112 → spin R xs l i = true →
      (∀ k : Fin 112, k.val < i → S ((mat R).row k)) → ∀ k, S ((mat R).row k) := by
  induction l with
  | nil =>
    intro i hi _ h k
    rw [List.length_nil] at hi
    exact h k (by omega)
  | cons e l ih =>
    intro i hi hs h
    rw [List.length_cons] at hi
    simp only [spin, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    obtain ⟨⟨hj,he⟩,hr⟩ := hs
    apply ih (i+1) (by omega) hr
    intro k hk
    by_cases hki : k.val < i
    · exact h k hki
    · have hkk : k = ⟨i,by omega⟩ := Fin.ext (show k.val = i by omega)
      have hh : atRow (⟨i,by omega⟩ : Fin 112).val R =
        atRow (⟨e.2,by omega⟩ : Fin 112).val (mm R (xs.getD e.1 eye)) := he
      obtain ⟨hu,hm⟩ := getD_spec ho e.1
      rw [hkk, ← atRow_eq, hh, atRow_eq, mm_spec, row_mul, ← valid hu]
      exact hS _ (h _ hj) _ hm

noncomputable def spinR : Nat := 0x769e73276461ac3ce45dbdbff1178ea62cbac5aa3f49d4134c30374c9280444f35047fb58d7c9ab4ea52de48bc729e88f03011a3778f0f5ecd5de35357d5a7031a98f4fab586755b3dbc9c0b8900028560d6fc02655a55dc0d9d5302bfa5f960ce9d9fe7d9a2af9335c2ff02538313be9923e2e8e9e481b09d69f88d0243ae2d42c7819b06b1f4906edd46a39e6c372acd86054ff405fe9c66285cd37aa4385a053fe400caff3c26426e776bbe8ecebb6ceafe115756af5625c565f74d099d4ec22b6629fe22105dc8638aa3c07f180e5398c5a70515221002fc696293fa6f2196c38a478b33c0a13a3d2d37c66fdd3f2a56c9cf5ecdd3a460fe3b95d86aa2d6db2ec34611c12028842d3556fb8cda99a5f6130a5dcd9db82648f23992e124d9dfda99aa8b45fe2bfafefbc2a5576e14ce90f513ff23d54881a24482bf601f564744ecf43de28782cb111f75a89a297dd9459e3e3cb7c49ff998c0e9435c449156f57272259fe1f539513f327552adbe70520ccf306b27544d3d1c982187aa4f10b06c1ad2c604fcb908681f2709202a283bc8a79c9ddb7966034ec2c01d125536331c1c1261129e9c4c19e7b61b6937dcc8b44d5dd2743a6e844938adb04f76ee4d0544495b18501cf0e292d5c13bdeff5ca8abda2257e6510a92eabf5439223279dcc91cb1d40c9156a9937080d91a6827a4b414cc68dc8bb86beab34e083d75568dc7926d97ca06d8b59ab3a4a7834a3aab9244765474b15f89fb7eb18bd7c8f94a558b7aee31738020e46450c4d101090ce718a7c4ceb33b8d5e0304617b325af3a9645112a69cb8dfa9267db246c54b11f301ed6e7d768bc244955f2ed1d9f7e5a2a36ba109067f4af2661610d29b5c9b81d643e7dd83357610853fff02b4452ffa9116467f27105363fd68c3b4ba5b8cab0bd133f83f42e1475d721ee598507f81757ad4451c4ca0e80ac0ea00ce2400ad4e81b64935e90ea993c98c7471aed03a8e2b96831d4d7b469edac98a7c16886816940cab7efadffcc4388aa754036b6c6d81b7528ee55b0cda539b4f6ef676b96fc6abc6fa72b28a45163286b8066b9fe6ffe2635af9662d4c5f6e34eee4beb9c3ce095f65006f858ad488e901b40f2bd3d0c859702678c5a01707edc604d0295a28d4bd3f3ffe0d1fb7026c17a747f8547045416016b1037ced3d97eeb07f470d36bc43ad87422750a030f6aa06616e370a61a2c19455f9ea8f9928001d9bb8c98afec912d2e06bc095ac4562af6eb1aee363593ebbd485d10847cc465eb1f687774d4cd96118803d3ebe5f4416be6a88723a0f302b8b59bb5b1a2b63b550faf6ff25480b2d32e74d887229f0679566281d980d6de0f3398c0bd01c7fa8fe30007a1dbcd2f34e9dbf20466f484001197f9669370511a3ff4136246b73521425b52277c4b61ad45a487253388036e8c68e85d4f89ef9598bb82d487151e9da97b891b5593bae406cccd9cfc8b87e2cc97c203ba1612ddf67e3863affd32a093122ef5c08a3c5aaf3221da0928f788afd80565262a7e31d61ec9fd3273088cb551f7a38c3d7374be241c2e53e697c99a2ab469637bbe1926361e71717b29087327ed5eed7c70487fdedabdcd89c390bb63c81f7c184677de81ed5efce2a5aaf2f840b2e40a0612204dc9c5b3c6544f5e0336333fbb3ef63c1b08f9ec7df107809883aec2b808d543a95988baab192ef517867b5a4f2b6ac1f841aaae05eb7ec7a2bfeac58817976601da317527d7e4f1887fd25655fd3e9ee2d4ad676d9bc12c5481fc6b973fef74e903db8cdcaca436112804148acbf56474e9318e02b78a855ae23ab3a83d02fd57883a73042072156f2a6bbb30fc5e81296c3537fe0b805096a81cdfa7ca60c76b9abb00bd1b9d191d527865b79f624f8f237b8c0680522e6feb1cfc3274d601d4e33907e8ee413ca378ff89827ec98dcdbb2222e75cb3b01cce430caec96d5ffe67add29ca9771a6b5433696ad4c5b882d5b20f8d71ac9c302ab3a495b4f6e476b7650378f156162d67b1ad5be739ecb5ed020a5000000000000000000000000003e54781432ae85160a703115a1adc8000000000000000000000000002e5311d44ba2288c23dc44e185c8580000000000000000000000000025000000000000000000000000003a00000000000000000000000000230000000000000000000000000020
noncomputable def spinI : Nat := 0xee1dac410f304051ca099040f887d88d2a4e26594efcbffb3ceb25beb2f0c6838298765cb97b20f521a8631b173ec116f4260ddb869b64d55d1deba3a7ad1322b1f619daa2b7b70fc074ae8314047f692a59acc5473aa783d824afb3261f3110b235eb05861629ec99f7179635970368e7f476aa9d48babd5ec6c529f0981d844ecc4ed5a1163df23edc770a66ab22e706cd34dd563a00ebb8d56eee180bdd3c4c72eda48779b965937126cd5a3db7ed0528d39e8246058a416bc07af57f810c7a0f6007b6b15cb559baad302a48b2f74b0d5fe2c83639817a02dd9b62f3d6268289b1732fd18103434c3f5770b8dc8e2f9cab99c4dcb09f3fc7c169d78ff26a0a8d0d6bec7eec321f4d1b50a4aad72f3108baec1b841cf25a51a654e8fc0c34dd0ea1252e14a35a230f1dfd30d15587e610927bd9d5369c1faafa9deb7a4bcf46c1acc34eb318a58e77d4ef89c94eeee35555b6c8236aca125e03d0daeb5011f9583af37caf7440b61a50097336aaa05701135026588625e8ba65cf5297677a53dfd34740d957634c52a804078eaf8772b5f7734ec78231cee4a2bd4978ceeeb6a56490ccbbe40434e9ba495ea153067a8c50fcd87de48da4a94a5e7e3ccf222995204464f67fd1364fb7b7d9f900a0a2eced0d02931c2e482fea0ff6ddcc099853ab5caa8e5ad3e1d49df1bae606e07700648340c5011aacd29130d92af8b5939691aae15fe6ed56cad4575b2e6926239b3ecbe21892961725e95d724165bc4987898f47048a193947bdc4851474def5bba1f66bc8fa0407bbf33edb1e23108b450b247eac97d4cceb4d965f08cc63edc6199914db6a861dcc5b0a62e09b6b36ed4d3a6ae8b3c795d463247e0f20dc061afb8309445849725ad16af3d9726232558ccfd5b44e7983ea94144a30d4f60e3ca3560f415cb38237aee4205b534f8e5e2c6acbb5db812b7ff5007f7abf9e0aeb846ab0fad781fb92e8a727fc95a839b568e43f53a0ca3d7d032b9730c358e3696b657b59ad1d7057268d99fde03e8aed625a78a4bde3ef5d1bbbf786c883cf72fb64de5b45ae7cf70bfb15bb6b0930b67e0bc60a2ce12b134973a1bd1901b08ece69fa37f22a2a8e06e3a89bca5cf65df1d77835a9130e05736431ea6c49353710bc7456e24e1507eb81c3a8dfd37439ae859816b8662c929ffef499a6952466044ccb1726b1f717fb729e18230aafece26019366f00d3d7103b2b415b2701a1063d0e1663eb0d51493412d32ebb3a8789a7ad8f0d5820dbdd5eb31e60f0e1e18a5ef75981b621142861cd5a73071237979c478d6783a3013d7afa5faf44c9653649f8e3a64ab9d5f29b75ebad673f5fde0bca3271c8b7d98a6be16001a80b364ae3fe19a84d4666dbbaeeea25dddeb6260987489677a4fb0db88312b0649fcb660798ef8b742b89a30b5702eb52036de4a23aadad47e215cd5ff4552e9a9420e6e0b2c619ddfe08ba61cec7c29d216abb120be9569e082ce020d3f569b3244dd1307fc4bcde80a1b97f03e10fea89844f4a6d790ba657ed3fd3a94d6a8e7265e6bba9028a2ae0a6e75043fe117a16554388870fc113e380ec7ce8944b37ad36484f822be07bf9e2238fccec80904e9e64dfb0b53a06f3e1e7c765d3cc45ec2f28dd6707daa3aed720470b5729f98f96d298d99469bcfb5df2b527ed69e8764e20e7e2f6c35d15ba0a23fd27ac2aee1f7d2000f93516936a017af39d3c28c0b461bf9fef20faa80b433148dccfe5847ed8b1cb220058e9ff324af8bfaf58cc4bd7b3e5df56d6551df6e6426afdb6c34b0cc0ca2ebf371dc8482ab984ea9448cf704474175e3631be2ad51423a211b99c3dfb139b03626957d66b7d1c722fdd76bf9aeadc6d8b83d9ceca652af20f9587434bb799e05cf8e831e6122fbdc24f2fc80da228189b383204366059a528841a54b226a51689bd2115ae1ad325878b725c65acca4f3c155a0cb3e8e6c3ea44895e1ed732270d5cecb226e2646a0737dcfcd6f7dd1ee4adae2eb54a2996059a92bd8e2d0b1da0821730cb6780f24e20119d975578002b863713a54a8fd21e018434cb3266e7378e28d573000000000000000000000000000100000000000000000000000000a0000000000000000000000000002b0000000000000000000000000084000000000000000000000000008e000000000000000000000000008d
theorem spin_inv : mm spinR spinI = eye := by decide +kernel
noncomputable def gS : List Nat := [pa,pb,xx,ss]
theorem okS : OK gS := by
  intro a ha
  simp only [gS,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact pa_unit
  · exact pb_unit
  · exact xx_unit
  · exact ss_unit
noncomputable def spinL : List (Nat × Nat) := [(3,0),(0,1),(1,1),(2,1),(1,2),(2,2),(0,3),(2,3),(0,4),(1,4),(2,5),(0,6),(1,6),(2,6),(0,8),(1,8),(2,8),(1,9),(2,9),(2,10),(0,11),(1,11),(2,11),(1,12),(0,13),(2,13),(3,13),(1,14),(0,15),(1,15),(2,15),(3,15),(0,16),(2,18),(1,19),(0,20),(0,21),(1,21),(2,21),(3,21),(0,22),(2,22),(3,22),(0,23),(0,24),(2,24),(3,24),(0,25),(1,25),(2,25),(3,25),(0,26),(1,26),(3,26),(0,27),(2,28),(3,28),(3,29),(0,31),(2,31),(3,31),(0,34),(3,37),(2,38),(3,38),(1,39),(3,39),(1,40),(0,42),(3,42),(2,45),(3,45),(3,46),(0,47),(3,50),(3,52),(0,54),(2,55),(1,61),(3,64),(3,66),(1,67),(2,68),(3,69),(0,70),(3,71),(0,73),(2,74),(0,75),(1,75),(0,76),(2,76),(2,77),(0,78),(0,80),(0,81),(2,81),(2,82),(3,82),(0,83),(1,83),(0,87),(2,87),(1,88),(2,91),(2,96),(0,98),(3,98),(1,106),(3,107),(2,109)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
noncomputable def spin_ok : spin spinR gS spinL 1 = true := by decide +kernel
theorem spin_root : atRow (0 : Fin 112).val spinR = atRow (5 : Fin 112).val eye := by decide +kernel

theorem H_le_J : grp gH ≤ grp gJ := grp_le.mpr fun _ h => isGen (List.mem_append_left _ h)
theorem s_mem_J : readU ss ∈ grp gJ := isGen (List.mem_append_right _ List.mem_cons_self)
theorem S_le_J : grp gS ≤ grp gJ := by
  rw [grp_le]
  intro a ha
  simp only [gS,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact H_le_J (K_le_H (isGen (by simp [gK])))
  · exact H_le_J (K_le_H (isGen (by simp [gK])))
  · exact H_le_J (K_le_H (isGen (by simp [gK])))
  · exact s_mem_J

theorem core_J (X : Subgroup GL112) (hX : X ≤ grp gH)
    (hn : grp gJ ≤ normalizer (X : Set GL112)) : X = ⊥ := by
  rw [eq_bot_iff_forall]
  intro x hx
  let S : (Fin 112 → ZMod 2) → Prop := fun w => ∀ y ∈ X, w ᵥ* (y : Mat) = w
  have hS : ∀ w, S w → ∀ g ∈ grp gS, S (w ᵥ* (g : Mat)) := by
    intro w hw g hg y hy
    have hc : g * y * g⁻¹ ∈ X := (mem_normalizer_iff.mp (hn (S_le_J hg)) y).mp hy
    have h1 := hw _ hc
    rw [vecMul_vecMul, ← Units.val_mul, show g * y = (g * y * g⁻¹) * g by group, Units.val_mul,
      ← vecMul_vecMul, h1]
  have h0 : ∀ k : Fin 112, k.val < 1 → S ((mat spinR).row k) := by
    intro k hk y hy
    have hk0 : k = 0 := Fin.ext (show k.val = 0 by omega)
    rw [hk0, row_eq2 spin_root, eye_spec, ← row_mul, one_mul]
    exact fix_v y (hX hy)
  have hall := spin_spec okS spinR S hS spinL 1 (by decide +kernel) spin_ok h0
  have hR : mat spinR * (x : Mat) = mat spinR * 1 := by
    rw [mul_one]
    ext i j
    exact congrFun (hall i x hx) j
  exact Units.ext ((unit_of_inv _ _ spin_inv).mul_left_cancel hR)

noncomputable def sq5 (a : Nat) : Nat :=
  let b := mm a a
  let c := mm b b
  let d := mm c c
  let e := mm d d
  mm e e

theorem read_sq {a : Nat} (h : IsUnit (mat a)) :
    IsUnit (mat (mm a a)) ∧ readU (mm a a) = readU a ^ 2 :=
  ⟨by rw [mm_spec]; exact h.mul h, by rw [read_mul h h, pow_two]⟩

theorem pow31 {a : Nat} (h : IsUnit (mat a)) (he : sq5 a = a) : readU a ^ 31 = 1 := by
  obtain ⟨h1,e1⟩ := read_sq h
  obtain ⟨h2,e2⟩ := read_sq h1
  obtain ⟨h3,e3⟩ := read_sq h2
  obtain ⟨h4,e4⟩ := read_sq h3
  obtain ⟨h5,e5⟩ := read_sq h4
  have hx : readU (sq5 a) = readU a ^ 32 := e5.trans (by
    rw [e4,e3,e2,e1]
    simp only [← pow_mul, Nat.reduceMul])
  rw [he] at hx
  have hy : readU a ^ 31 * readU a = 1 * readU a := by
    rw [← pow_succ, one_mul]
    exact hx.symm
  exact mul_right_cancel hy

noncomputable def ws31 : List Word := [[0,1,0,2,0,2,0,1],[0,0,1,0,2,0,0,0,0],[1,2,0,0,0,0,2]]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
noncomputable def test31 : matchAll (fun a w => sq5 (word gL w) == word gL w &&
    sq5 (mm (word gL w) a) == mm (word gL w) a) gL ws31 = true := by decide +kernel

theorem L_le_J : grp gL ≤ grp gJ := by
  rw [grp_le]
  intro a ha
  simp only [gL,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact H_le_J (K_le_H (isGen (by simp [gK])))
  · exact H_le_J (K_le_H (isGen (by simp [gK])))
  · exact s_mem_J

noncomputable def cws : List Word := [[4,5,9],[6,7,9],[2,4,10],[3,4,10],[0,3,6,8],[3,5,6,8],[0,4,8,9],[3,5,7,10],[0,1,3,5,8],[0,3,6,8,10],[0,3,5,9,10]]
noncomputable def cpairs : List (Nat × Nat) := [(2,1),(2,10),(1,9),(0,6),(1,0),(1,2),(2,0),(1,5),(1,1),(2,7),(1,6)]
noncomputable def ews : List Word := [[0,3,10],[1,5,7,8,10],[0,1,2,3,5,6,7,10],[0,1,5,6,7,10],[0,1,3,4,5,6,7,9,10],[0,3,4,5,10],[0,1,3,7],[1,3,6,9],[0,4,5,6],[0,1,6,7,9],[4,9]]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem comm_test : matchAll (fun c (e : Nat × Nat) => mm (gK.getD e.1 eye) (emb.getD e.2 eye) ==
    mm (mm c (emb.getD e.2 eye)) (gK.getD e.1 eye)) (cws.map (word emb)) cpairs = true := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem comm_gen : matchAll (fun a w => word (cws.map (word emb)) w == a) emb ews = true := by
  decide +kernel
theorem pa_ne : atRow (1 : Fin 112).val pa ≠ atRow (1 : Fin 112).val eye := by decide +kernel

theorem kill_J (hs : IsSimpleGroup ↥(grp gK)) (X : Subgroup GL112)
    (hn : grp gJ ≤ normalizer (X : Set GL112))
    (hk : ∀ g ∈ grp gJ, g ^ 31 = 1 → g ∈ X) : grp gJ ≤ X := by
  have hL : ∀ a ∈ gL, readU a ∈ X := by
    intro a ha
    obtain ⟨w,hw⟩ := matchAll_get test31 ha
    simp only [Bool.and_eq_true, beq_iff_eq] at hw
    obtain ⟨u,m⟩ := word_spec okL w
    have ua := okL a ha
    have um : IsUnit (mat (mm (word gL w) a)) := by rw [mm_spec]; exact u.mul ua
    have m2 : readU (mm (word gL w) a) ∈ grp gL := by
      rw [read_mul u ua]; exact mul_mem m (isGen ha)
    have x1 := hk _ (L_le_J m) (pow31 u hw.1)
    have x2 := hk _ (L_le_J m2) (pow31 um hw.2)
    rw [read_mul u ua] at x2
    exact (X.mul_mem_cancel_left x1).mp x2
  have hKJ : grp gK ≤ grp gJ := K_le_H.trans H_le_J
  have hK : grp gK ≤ X := by
    have hN : (X.subgroupOf (grp gK)).Normal := normal_subgroupOf_of_le_normalizer (hKJ.trans hn)
    rcases hs.eq_bot_or_eq_top_of_normal _ hN with h|h
    · have h1 : readU pa = 1 := disjoint_def.mp (subgroupOf_eq_bot.mp h)
        (hL pa (by simp [gL])) (isGen (by simp [gK]))
      refine absurd (atRow_inj 1 ?_) pa_ne
      rw [← valid pa_unit, h1, eye_spec, Units.val_one]
    · exact subgroupOf_eq_top.mp h
  have oc := (word_list okE cws).1
  have hC : grp (cws.map (word emb)) ≤ X := by
    rw [grp_le]
    intro c hc
    obtain ⟨e,he⟩ := matchAll_get comm_test hc
    have he' := eq_of_beq he
    obtain ⟨uk,mk⟩ := getD_spec okK e.1
    obtain ⟨ue,me⟩ := getD_spec okE e.2
    have uc := oc c hc
    have hg : readU (gK.getD e.1 eye) * readU (emb.getD e.2 eye) =
        readU c * readU (emb.getD e.2 eye) * readU (gK.getD e.1 eye) := by
      rw [← read_mul uk ue, he', read_mul (by rw [mm_spec]; exact uc.mul ue) uk, read_mul uc ue]
    have h2 := (mem_normalizer_iff.mp (hn (H_le_J (E_le_H me))) _).mp (X.inv_mem (hK mk))
    have h3 := X.mul_mem (hK mk) h2
    have h4 : readU c = readU (gK.getD e.1 eye) *
        (readU (emb.getD e.2 eye) * (readU (gK.getD e.1 eye))⁻¹ * (readU (emb.getD e.2 eye))⁻¹) := by
      rw [← mul_assoc, ← mul_assoc, hg]
      group
    rw [h4]
    exact h3
  rw [grp_le]
  intro a ha
  rcases List.mem_append.mp (show a ∈ gH ++ [ss] from ha) with h|h
  · rcases List.mem_append.mp (show a ∈ gK ++ emb from h) with h|h
    · exact hK (isGen h)
    · obtain ⟨w,hw⟩ := matchAll_get comm_gen h
      exact hC (word_mem oc w (eq_of_beq hw))
  · rw [List.mem_singleton.mp h]
    exact hL ss (by simp [gL])

theorem J_simple (hs : IsSimpleGroup ↥(grp gK)) (hH : Nat.card ↥(grp gH) = 501397585920)
    (hJ : Nat.card ↥(grp gJ) = 86775571046077562880) (hm : MaxBetween (grp gH) (grp gJ)) :
    IsSimpleGroup ↥(grp gJ) :=
  simple_from_actions (grp gH) (grp gJ) 31 (by rw [hH]; norm_num) (by rw [hJ]; norm_num) H_le_J hm
    core_J (fun X _ hn hk => kill_J hs X hn hk)

end JankoIntersection.Bin.X2


namespace JankoIntersection.Bin.X2
open Subgroup Matrix

noncomputable def f9 : List Nat := ([[2],[0,3],[4],[0,5],[0,1,6],[7],[1,8],[9],[0,10]] : List Word).map (word emb)
noncomputable def w9 : Nat := 0xedb1be02b6b78ce72ffd9cdfb30afd95233203ae2a31b8aaf94b24bf283ba40157fba930f8feeb93f6974d3bf0f0a0a2e5d6665c1751aa077c3f3eaa20cf95c58c1200e87c7f9f5c8935a3851c981a6e01c561533328d9e5d5dbf3cae3268dd3045a5da8e5cef4c79e4d27e6a85cd1b896ab6bb0ace19927bfb4860d3ce1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
noncomputable def indep9 : indep w9 f9 0 = true := by decide +kernel
theorem ok9 : OK f9 := (indep_card w9 f9 0 (by decide +kernel) indep9).1
theorem card_f9 : Nat.card ↥(grp f9) = 512 := (indep_card w9 f9 0 (by decide +kernel) indep9).2
theorem f9_le : grp f9 ≤ grp emb := (word_list okE _).2

noncomputable def xe : Nat := mm xx (word emb [0,1])
noncomputable def te : Nat := mm tt (word emb [0])
noncomputable def cone : List Nat := [xe,te]
noncomputable def xt : List Nat := [xx,tt]
theorem tt_word : word gP [0,0,0,0,0,1,1,0,1,1] = tt := by decide +kernel
theorem tt_mem : readU tt ∈ grp gP := word_mem okP _ tt_word
theorem P_le_K : grp gP ≤ grp gK := by
  rw [grp_le]
  intro a ha
  simp only [gP,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl
  · exact isGen (by simp [gK])
  · exact isGen (by simp [gK])
theorem ok_xt : OK xt := by
  intro a ha
  simp only [xt,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl
  · exact xx_unit
  · exact tt_unit
theorem xt_le : grp xt ≤ grp gK := by
  rw [grp_le]
  intro a ha
  simp only [xt,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl
  · exact isGen (by simp [gK])
  · exact P_le_K tt_mem
theorem cone_ok : OK cone ∧ grp cone ≤ grp gH := by
  have h1 := word_spec okE [0,1]
  have h2 := word_spec okE [0]
  have u1 : IsUnit (mat xe) := by unfold xe; rw [mm_spec]; exact xx_unit.mul h1.1
  have u2 : IsUnit (mat te) := by unfold te; rw [mm_spec]; exact tt_unit.mul h2.1
  constructor
  · intro a ha
    simp only [cone,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with h|h
    · rw [h]; exact u1
    · rw [h]; exact u2
  · rw [grp_le]
    intro a ha
    simp only [cone,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with h|h
    · rw [h]; unfold xe
      rw [read_mul xx_unit h1.1]
      exact mul_mem (K_le_H (isGen (by simp [gK]))) (E_le_H h1.2)
    · rw [h]; unfold te
      rw [read_mul tt_unit h2.1]
      exact mul_mem (K_le_H (P_le_K tt_mem)) (E_le_H h2.2)

theorem ss_sq : mm ss ss = eye := by decide +kernel
noncomputable def swapTest (xs : List Nat) (ws : List Word) : Bool :=
  matchAll (fun a w => mm (mm ss a) ss == word gH w) xs ws
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
noncomputable def swap_D : swapTest level2 [[1,0,0,0,0,1,0,0,1,1,0,0,1,0,0,1,0,0,0],[0,0,0,0,1,0,1,0,0,1,0,1,0,1,0,0,1,1,1,0,0,0,0,1]] = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
noncomputable def swap_c : swapTest cone [[4,5,11,13,0,0,1,0,0,1,1,0,0,1,0,0,0,1,0,0,1,0,0,0,0,2],[5,7,8,9,11,12,13,0,0,1,1,0,0,0,0]] = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
noncomputable def swap_f : swapTest f9 [[4,5,6,7,9,0,0,1,0,1,0,1,1,1,0,1,0,1,1,1,0,0,1],[3,4,5,7,8,9,10,13,0,0,1,0,1,0,1,0,1,0,1,1,1,0,0,1,1,1],[3,4,10,11,13,0,0,0,0,0,1,0,0,0,0,1,0,0,0,1,0,0,1,0],[3,4,5,6,8,9,10,0,0,0,0,0,0,1,1],[3,4,9,0,0,1,0,0,0,1,1,0,1,0,0,0,1,0,0,1,0,0,0,0],[3,6,8,10,13,0,0,1,1,0,0,1,1,0,0],[3,5,8,9,10,11,13,0,0,1,0,0,1,1,0,0,1,0,0,0,1,0,0,1,0,0,0,0],[4,5,6,7,8,9,10,12,13,1,0,1,0,1,0,0,0,1,0,1,0,1,0,1,0,1,0,0,0,1,0,0,1,0],[5,6,7,9,11,1,1]] = true := by decide +kernel

/-- the intersection of H and its conjugate by s -/
noncomputable def fiber : Subgroup GL112 :=
  grp gH ⊓ (grp gH).comap (MulAut.conj (readU ss)).toMonoidHom

theorem conj_of_inf {G : Type} [Group G] (H : Subgroup G) (a b : G)
    (h : b ∈ H ⊓ H.comap (MulAut.conj a).toMonoidHom) : a * b * a⁻¹ ∈ H :=
  (mem_inf.mp h).2

theorem inf_of_conj {G : Type} [Group G] (H : Subgroup G) (a b : G) (hb : b ∈ H)
    (h : a * b * a⁻¹ ∈ H) : b ∈ H ⊓ H.comap (MulAut.conj a).toMonoidHom :=
  mem_inf.mpr ⟨hb, h⟩

theorem fiber_conj {b : GL112} (h : b ∈ fiber) : readU ss * b * (readU ss)⁻¹ ∈ grp gH := by
  unfold fiber at h
  exact conj_of_inf (grp gH) (readU ss) b h

theorem swap_le {xs : List Nat} (ho : OK xs) (hx : grp xs ≤ grp gH) (ws : List Word)
    (h : swapTest xs ws = true) : grp xs ≤ fiber := by
  rw [grp_le]
  intro a ha
  show readU a ∈ fiber
  unfold fiber
  refine inf_of_conj (grp gH) (readU ss) (readU a) (hx (isGen ha)) ?_
  obtain ⟨w,hw⟩ := matchAll_get h ha
  have he : mm (mm ss a) ss = word gH w := eq_of_beq hw
  have hs : (readU ss)⁻¹ = readU ss := by
    rw [inv_eq_iff_mul_eq_one, ← read_mul ss_unit ss_unit, ss_sq, read_eye]
  rw [hs, ← read_mul ss_unit (ho a ha),
    ← read_mul (by rw [mm_spec]; exact ss_unit.mul (ho a ha)) ss_unit, he]
  exact (word_spec okH w).2

theorem D_le_K : grp level2 ≤ grp gK := (word_list okP lower1).2.trans P_le_K
theorem ok_D : OK level2 := (word_list okP lower1).1

noncomputable def sixW : List Word := [[],[0],[0,0],[1],[0,1],[0,0,1]]
noncomputable def sixE : List Word := [[],[0,1],[1,6,7],[0],[0,1,7],[3,4,5,6,8,9,10]]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
noncomputable def six_test : matchAll (fun w e =>
    word cone w == mm (word xt w) (word emb e)) sixW sixE = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem six_rows : (sixW.map fun w =>
    (atRow 0 (word xt w), atRow 1 (word xt w))).Nodup := by decide +kernel
theorem D_row0 : ∀ g ∈ grp level2, (g : Mat).row 0 = (1 : Mat).row 0 :=
  grp_fix ok_D 0 (by decide +kernel)
theorem D_row1 : ∀ g ∈ grp level2, (g : Mat).row 1 = (1 : Mat).row 1 :=
  grp_fix ok_D 1 (by decide +kernel)

theorem rows_eq {d d' : GL112} (hd : d ∈ grp level2) (hd' : d' ∈ grp level2) {a b : Nat}
    (ha : IsUnit (mat a)) (hb : IsUnit (mat b)) (h : d * readU a = d' * readU b) :
    (atRow 0 a, atRow 1 a) = (atRow 0 b, atRow 1 b) := by
  have hm : (d : Mat) * mat a = (d' : Mat) * mat b := by
    rw [← valid ha, ← valid hb, ← Units.val_mul, ← Units.val_mul, h]
  have key : ∀ i : Fin 112, (d : Mat).row i = (1 : Mat).row i →
      (d' : Mat).row i = (1 : Mat).row i → atRow i.val a = atRow i.val b := by
    intro i h1 h2
    apply atRow_inj i
    have := congrArg (fun M : Mat => M.row i) hm
    simp only [row_mul, h1, h2] at this
    rwa [← row_mul, ← row_mul, one_mul, one_mul] at this
  exact Prod.ext (key 0 (D_row0 d hd) (D_row0 d' hd')) (key 1 (D_row1 d hd) (D_row1 d' hd'))

/-- A lower bound for a group containing products of a part of `E`, a part of `K` and lifts. -/
theorem fiber_count {G : Type} [Group G] {N : ℕ} (A D S E K : Subgroup G) [Finite S]
    (hd : Disjoint E K) (hA : A ≤ E) (hD : D ≤ K) (nor : K ≤ normalizer (E : Set G))
    (x e c : Fin N → G) (hx : ∀ i, x i ∈ K) (he : ∀ i, e i ∈ E) (hc : ∀ i, c i = x i * e i)
    (cS : ∀ i, c i ∈ S) (AS : A ≤ S) (DS : D ≤ S)
    (sep : ∀ d ∈ D, ∀ d' ∈ D, ∀ i j, d * x i = d' * x j → i = j) :
    Nat.card A * Nat.card D * N ≤ Nat.card S := by
  let F : (↥A × ↥D) × Fin N → ↥S := fun p =>
    ⟨p.1.1.val * p.1.2.val * c p.2,
      mul_mem (mul_mem (AS p.1.1.property) (DS p.1.2.property)) (cS p.2)⟩
  have hF : Function.Injective F := by
    rintro ⟨⟨a,d⟩,i⟩ ⟨⟨a',d'⟩,j⟩ h
    have hv : a.val * d.val * c i = a'.val * d'.val * c j := congrArg Subtype.val h
    have norm : ∀ (u : ↥A) (z : ↥D) (n : Fin N), u.val * z.val * c n =
        (u.val * ((z.val * x n) * e n * (z.val * x n)⁻¹)) * (z.val * x n) := by
      intro u z n
      rw [hc n]
      group
    have hm : ∀ (z : ↥D) (n : Fin N), (z.val * x n) * e n * (z.val * x n)⁻¹ ∈ E := fun z n =>
      (mem_normalizer_iff.mp (nor (mul_mem (hD z.property) (hx n))) (e n)).mp (he n)
    rw [norm a d i, norm a' d' j] at hv
    have hh := mul_injective_of_disjoint hd
      (a₁ := (⟨_, mul_mem (hA a.property) (hm d i)⟩, ⟨_, mul_mem (hD d.property) (hx i)⟩))
      (a₂ := (⟨_, mul_mem (hA a'.property) (hm d' j)⟩, ⟨_, mul_mem (hD d'.property) (hx j)⟩)) hv
    have hE := congrArg Subtype.val (Prod.mk.inj hh).1
    have hK : d.val * x i = d'.val * x j := congrArg Subtype.val (Prod.mk.inj hh).2
    have hij : i = j := sep _ d.property _ d'.property i j hK
    subst hij
    have hdd : d = d' := Subtype.ext (mul_right_cancel hK)
    subst hdd
    have haa : a = a' := Subtype.ext (mul_right_cancel hE)
    rw [haa]
  have hle := Nat.card_le_card_of_injective F hF
  rwa [Nat.card_prod, Nat.card_prod, Nat.card_fin] at hle

theorem six_get (i j : Fin sixW.length)
    (h : (atRow 0 (word xt (sixW.get i)), atRow 1 (word xt (sixW.get i))) =
      (atRow 0 (word xt (sixW.get j)), atRow 1 (word xt (sixW.get j)))) : i = j := by
  have hn := List.inj_on_of_nodup_map six_rows (List.get_mem sixW i) (List.get_mem sixW j) h
  exact List.nodup_iff_injective_get.mp (by decide) hn

theorem six_lift (i : Fin sixW.length) : ∃ e ∈ grp emb,
    readU (word cone (sixW.get i)) = readU (word xt (sixW.get i)) * e := by
  obtain ⟨w,hw⟩ := matchAll_get six_test (List.get_mem sixW i)
  refine ⟨_,(word_spec okE w).2, ?_⟩
  rw [← read_mul (word_spec ok_xt _).1 (word_spec okE w).1, ← eq_of_beq hw]

theorem card_fiber (hd : Disjoint (grp emb) (grp gK)) :
    501397585920 ≤ 15180 * Nat.card ↥fiber := by
  have f1 : grp f9 ≤ fiber := swap_le ok9 (f9_le.trans E_le_H) _ swap_f
  have f2 : grp level2 ≤ fiber := swap_le ok_D (D_le_K.trans K_le_H) _ swap_D
  have f3 : grp cone ≤ fiber := swap_le cone_ok.1 cone_ok.2 _ swap_c
  obtain ⟨c,ec⟩ : ∃ c : Fin sixW.length → GL112, ∀ i, c i = readU (word cone (sixW.get i)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨x,ex⟩ : ∃ x : Fin sixW.length → GL112, ∀ i, x i = readU (word xt (sixW.get i)) :=
    ⟨_, fun _ => rfl⟩
  have hs : ∀ i, ∃ e ∈ grp emb, c i = x i * e := by
    intro i
    rw [ec, ex]
    exact six_lift i
  choose e he hc using hs
  have hx : ∀ i, x i ∈ grp gK := by
    intro i
    rw [ex]
    exact xt_le (word_spec ok_xt _).2
  have cS : ∀ i, c i ∈ fiber := by
    intro i
    rw [ec]
    exact f3 (word_spec cone_ok.1 _).2
  have sep : ∀ d ∈ grp level2, ∀ d' ∈ grp level2, ∀ i j, d * x i = d' * x j → i = j := by
    intro d h d' h' i j hh
    rw [ex, ex] at hh
    exact six_get i j (rows_eq h h' (word_spec ok_xt _).1 (word_spec ok_xt _).1 hh)
  have hle := fiber_count (grp f9) (grp level2) fiber (grp emb) (grp gK) hd f9_le D_le_K normK
    x e c hx he hc cS f1 f2 sep
  rw [card_f9, card_D, show sixW.length = 6 from rfl] at hle
  omega

theorem index_bound (hs : IsSimpleGroup ↥(grp gK)) (hc : Nat.card ↥(grp gK) = 244823040) :
    ∃ B : Subgroup GL112, B ≤ grp gH ∧
      (∀ b : ↥B, ∃ h : ↥(grp gH), b.val * readU ss = readU ss * h.val) ∧
      501397585920 ≤ 15180 * Nat.card ↥B := by
  refine ⟨fiber, inf_le_left, ?_, card_fiber (disjoint_E hs hc)⟩
  intro b
  refine ⟨⟨_, fiber_conj b.property⟩, ?_⟩
  have hs' : readU ss * readU ss = 1 := by
    rw [← read_mul ss_unit ss_unit, ss_sq, read_eye]
  change b.val * readU ss = readU ss * (readU ss * b.val * (readU ss)⁻¹)
  rw [← mul_assoc, ← mul_assoc, hs', one_mul, eq_mul_inv_iff_mul_eq, mul_assoc, hs', mul_one]

end JankoIntersection.Bin.X2


namespace JankoIntersection.Bin.X2
open Subgroup Matrix

theorem ss_inv : (readU ss)⁻¹ = readU ss := by
  rw [inv_eq_iff_mul_eq_one, ← read_mul ss_unit ss_unit, ss_sq, read_eye]

theorem J_gen : grp gJ = Subgroup.closure (insert (readU ss) (grp gH : Set GL112)) := by
  apply le_antisymm
  · rw [grp_le]
    intro a ha
    rcases List.mem_append.mp (show a ∈ gH ++ [ss] from ha) with h|h
    · exact subset_closure (Or.inr (isGen h))
    · rw [List.mem_singleton.mp h]
      exact subset_closure (Or.inl rfl)
  · rw [closure_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with h | h
    · rw [h]; exact s_mem_J
    · exact H_le_J h

end JankoIntersection.Bin.X2


namespace JankoIntersection.Bin

open Matrix Subgroup

abbrev StartRow := Nat × Nat × Word × Word × Word

/-- The word equation of an orbit start together with its base row. -/
noncomputable def startRow (T : List Nat) (s w : Nat) (R : List Nat) (i : Nat) (e : StartRow) : Bool :=
  Nat.beq (bulk 1 w (chain T e.2.2.2.2 eye)) e.2.1 &&
    edgeStart T s (R.getD i eye) (R.getD e.1 eye) e.2.2.1 e.2.2.2.1 e.2.2.2.2

/-- One row of the double coset certificate gives its transition. -/
theorem row_transition {k : ℕ} {H : Subgroup GL112} (B : Subgroup GL112) {T : List Nat}
    (hT : InH H T) {s w : Nat} (us : IsUnit (mat s)) (ss1 : readU s * readU s = 1)
    (hw : w < 2^112) (fixes : ∀ b ∈ B, vec w ᵥ* ((b⁻¹ : GL112) : Mat) = vec w)
    {R : List Nat} (hR : ∀ i, IsUnit (mat (R.getD i eye))) (M : Fin k → Fin k → ℕ) (i : Fin k)
    (stabs : List (Word × Word)) (macs : List (Nat × Nat))
    (orbs : List (Nat × Nat × List (Nat × Nat))) (starts : List StartRow)
    (h1 : (stabs.all fun p => stabCheck T (R.getD i.val eye) p.1 p.2) = true)
    (h2 : starts.all (startRow T s w R i.val) = true)
    (h3 : orbs.map (fun e => (e.1,e.2.1)) = starts.map (fun e => (e.1,e.2.1)))
    (f : Nat → Nat) (d : Nat)
    (h4 : (bitmaps f d (orbs.map fun e => (runLen e.2.2 1,
      run (expand macs (stabs.map fun p => chain T p.1 eye)) e.2.2 1 e.2.1))).testBit 32768 = false)
    (h5 : (orbs.all fun e => runOK e.2.2 1 && Nat.ble (runLen e.2.2 1) (2^d)) = true)
    (h6 : (List.range k).map (fun j => ((orbs.filter fun e => Nat.beq e.1 j).map
      fun e => runLen e.2.2 1).sum) = (List.finRange k).map (M i))
    (h7 : (orbs.all fun e => Nat.blt e.1 k) = true) :
    Transition H B (readU s) (fun j : Fin k => readU (R.getD j.val eye)) M i (∑ j, M i j) := by
  classical
  have hS : Stabs H (readU (R.getD i.val eye)) (expand macs (stabs.map fun p => chain T p.1 eye)) := by
    apply expand_stabs
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    exact stab_ok hT (hR _) _ _ (List.all_eq_true.mp h1 p hp)
  have lt : ∀ e ∈ orbs, e.1 < k := fun e he => by
    have := List.all_eq_true.mp h7 e he
    simpa [Nat.blt_eq] using this
  have col : ∀ j : Fin k, ((orbs.filter fun e => Nat.beq e.1 j.val).map
      fun e => runLen e.2.2 1).sum = M i j := by
    intro j
    have := List.getElem_of_eq h6 (i := j.val) (by simp)
    simpa using this
  let tj : List (Fin k) := orbs.pmap (fun e h => (⟨e.1,h⟩ : Fin k)) lt
  let ps : List (Nat × Nat) := orbs.map fun e => (runLen e.2.2 1,
      run (expand macs (stabs.map fun p => chain T p.1 eye)) e.2.2 1 e.2.1)
  have hl : ps.length = tj.length := by simp [ps,tj]
  have ho : ps.length = orbs.length := by simp [ps]
  have g1 : ∀ e : Fin ps.length, ps.get e = (runLen (orbs.get (e.cast ho)).2.2 1,
      run (expand macs (stabs.map fun p => chain T p.1 eye)) (orbs.get (e.cast ho)).2.2 1
        (orbs.get (e.cast ho)).2.1) := by intro e; simp [ps]
  have g2 : ∀ e : Fin ps.length, (tj.get (e.cast hl)).val = (orbs.get (e.cast ho)).1 := by
    intro e; simp [tj]
  have ht : ∀ j, ∑ e : Fin ps.length, (if tj.get (e.cast hl) = j then (ps.get e).1 else 0) = M i j := by
    intro j
    rw [← col j]
    have : ∀ l : List (Nat × Nat × List (Nat × Nat)),
        ((l.filter fun e => Nat.beq e.1 j.val).map fun e => runLen e.2.2 1).sum =
        ∑ e : Fin l.length, (if (l.get e).1 = j.val then runLen (l.get e).2.2 1 else 0) := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        refine Eq.trans ?_ (Fin.sum_univ_succ (n := l.length)
          (fun e => if ((a::l).get e).1 = j.val then runLen ((a::l).get e).2.2 1 else 0)).symm
        rw [List.filter_cons]
        by_cases hj : a.1 = j.val
        · have hb : Nat.beq a.1 j.val = true := by rw [hj]; exact Nat.beq_refl _
          simp only [hb, if_true, List.map_cons, List.sum_cons, ih]
          simp [hj]
        · have hb : Nat.beq a.1 j.val = false := by
            rw [← Bool.not_eq_true]; exact fun h => hj (Nat.eq_of_beq_eq_true h)
          simp only [hb]
          simpa [hj] using ih
    rw [this]
    apply Fintype.sum_equiv (finCongr ho)
    intro e
    rw [g1 e]
    simp only [Fin.ext_iff, g2 e] <;> rfl
  refine transition_of_lists H B (readU s) _ M i _ (vec w) fixes tj ps hl ?_ f d ?_ h4 ?_ ht
  · intro e
    rw [g1 e]
    have hm : orbs.get (e.cast ho) ∈ orbs := List.get_mem _ _
    have hb := List.all_eq_true.mp h5 _ hm
    rw [Bool.and_eq_true] at hb
    apply run_pts hS _ _ _ hb.1
    have hq : ((orbs.get (e.cast ho)).1,(orbs.get (e.cast ho)).2.1) ∈
        starts.map (fun e => (e.1,e.2.1)) := by
      rw [← h3]; exact List.mem_map.mpr ⟨_,hm,rfl⟩
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hq
    have hc := List.all_eq_true.mp h2 q hq
    rw [startRow, Bool.and_eq_true] at hc
    have e1 : q.1 = (orbs.get (e.cast ho)).1 := congrArg Prod.fst he
    have e2 : q.2.1 = (orbs.get (e.cast ho)).2.1 := congrArg Prod.snd he
    show Pts H (readU s) (readU (R.getD i.val eye))
      (readU (R.getD (tj.get (e.cast hl)).val eye)) (vec w) 1 (orbs.get (e.cast ho)).2.1
    rw [g2 e, ← e1, ← e2, ← Nat.eq_of_beq_eq_true hc.1]
    exact start_pts hT us ss1 (hR _) (hR _) hw _ _ _ hc.2
  · intro p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    have hb := List.all_eq_true.mp h5 e he
    rw [Bool.and_eq_true] at hb
    exact Nat.le_of_ble_eq_true hb.2
  · have : ∀ e : Fin ps.length, (ps.get e).1 =
        ∑ j, (if tj.get (e.cast hl) = j then (ps.get e).1 else 0) := by
      intro e; simp
    rw [Finset.sum_congr rfl fun e _ => this e, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => ht j

end JankoIntersection.Bin


namespace JankoIntersection.Bin

noncomputable def kMac : List (Nat × Nat) := [(1,1),(1,2),(3,2),(2,1),(5,2),(2,5),(4,6),(5,2),(5,7),(4,8),(11,9),(3,3),(6,11),(12,13)]
noncomputable def kTab : List Nat := expand kMac gP
noncomputable def kReps : List Nat := [eye,uu,mm uu (mm pa uu),mm uu (mm pa (mm uu (mm pb uu)))]
noncomputable def kHash (r : Nat) : Nat := r % 32

end JankoIntersection.Bin


namespace JankoIntersection.Bin

noncomputable def k1Stabs : List (Word × Word) := [([15,6,10],[15,6,10]),([0,5,5],[0,5,5]),([2,7,2],[4,6,7,4,1]),([4,6,12,10],[4,6,12,10]),([12,8,8,12],[12,8,8,12])]
noncomputable def k1Mac : List (Nat × Nat) := [(1,4),(1,3),(2,5),(1,6),(5,1),(3,1),(1,6),(0,7),(2,6)]
noncomputable def k1Pool : List Nat := expand k1Mac (k1Stabs.map fun p => chain kTab p.1 eye)
noncomputable def k1Start0 : List StartRow := [(0,1684852578123121073323278661437562,[],[],[]),
  (2,3472928069869009115273182472249721,[6,11,4,2],[7,8,9,14],[10]),
  (1,1684852578123121073323278661437563,[8,14,2,9,12],[13,1,9],[8,12])]
noncomputable def k1Orbs : List (Nat × Nat × List (Nat × Nat)) := [(0,1684852578123121073323278661437562,[]),
  (2,3472928069869009115273182472249721,[(0,1),(8,2),(5,4),(3,8),(2,10),(1,2)]),
  (1,1684852578123121073323278661437563,[])]
noncomputable def k1Rows : List (Nat × Nat) := k1Orbs.map fun e => (runLen e.2.2 1, run k1Pool e.2.2 1 e.2.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def k1_stabs : (k1Stabs.all fun p => stabCheck kTab (kReps.getD 1 eye) p.1 p.2) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def k1_start0 : (k1Start0.all (startRow kTab uu 1684852578123121073323278661437562 kReps 1)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def k1_distinct : (bitmaps kHash 5 k1Rows).testBit 32768 = false := by decide +kernel

theorem k1_ok : (k1Orbs.all fun e => runOK e.2.2 1 && Nat.ble (runLen e.2.2 1) (2^5)) = true := by decide +kernel

theorem k1_match : k1Orbs.map (fun e => (e.1,e.2.1)) = (k1Start0).map (fun e => (e.1,e.2.1)) := by decide +kernel

theorem k1_sums : (List.range 4).map (fun j => ((k1Orbs.filter fun e => Nat.beq e.1 j).map fun e => runLen e.2.2 1).sum) = [1,1,28,0] := by decide +kernel

end JankoIntersection.Bin


namespace JankoIntersection.Bin

noncomputable def k2Stabs : List (Word × Word) := [([4,7,2,15],[6,8]),([2,2,9,4,6],[10,11]),([15,7,4,2],[2,15,8,6]),([14,12,2,2],[2,14,12,2]),([11,4,6,9],[5,4,6,9])]
noncomputable def k2Mac : List (Nat × Nat) := [(0,0),(1,3),(0,3),(7,7),(7,4),(0,7),(4,0),(5,0),(4,7),(10,9),(4,2)]
noncomputable def k2Pool : List Nat := expand k2Mac (k2Stabs.map fun p => chain kTab p.1 eye)
noncomputable def k2Start0 : List StartRow := [(1,1684852578123121073323278661437562,[],[14],[]),
  (2,54130873810597601619490492616494,[10,2,10,2,11],[0],[14]),
  (3,2059256629235745887063378533220764,[7,6,2,14],[2,7,7,13],[8])]
noncomputable def k2Orbs : List (Nat × Nat × List (Nat × Nat)) := [(1,1684852578123121073323278661437562,[(11,1),(10,1)]),
  (2,54130873810597601619490492616494,[(0,1),(13,1)]),
  (3,2059256629235745887063378533220764,[(2,1),(8,2),(1,4),(11,8),(10,8)])]
noncomputable def k2Rows : List (Nat × Nat) := k2Orbs.map fun e => (runLen e.2.2 1, run k2Pool e.2.2 1 e.2.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def k2_stabs : (k2Stabs.all fun p => stabCheck kTab (kReps.getD 2 eye) p.1 p.2) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def k2_start0 : (k2Start0.all (startRow kTab uu 1684852578123121073323278661437562 kReps 2)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def k2_distinct : (bitmaps kHash 5 k2Rows).testBit 32768 = false := by decide +kernel

theorem k2_ok : (k2Orbs.all fun e => runOK e.2.2 1 && Nat.ble (runLen e.2.2 1) (2^5)) = true := by decide +kernel

theorem k2_match : k2Orbs.map (fun e => (e.1,e.2.1)) = (k2Start0).map (fun e => (e.1,e.2.1)) := by decide +kernel

theorem k2_sums : (List.range 4).map (fun j => ((k2Orbs.filter fun e => Nat.beq e.1 j).map fun e => runLen e.2.2 1).sum) = [0,3,3,24] := by decide +kernel

end JankoIntersection.Bin


namespace JankoIntersection.Bin

noncomputable def k3Stabs : List (Word × Word) := [([2,7,7,13],[4,7,6,9]),([10,8,2,3,2],[6,5,7,15])]
noncomputable def k3Mac : List (Nat × Nat) := [(0,0),(2,0),(0,2),(0,3),(2,3),(2,6),(4,0),(1,2),(7,1),(9,1),(9,6)]
noncomputable def k3Pool : List Nat := expand k3Mac (k3Stabs.map fun p => chain kTab p.1 eye)
noncomputable def k3Start0 : List StartRow := [(2,1684852578123121073323278661437562,[],[15],[]),
  (3,1107187976191638612318259760515559,[9,6,4],[15,2,2,8,7],[15])]
noncomputable def k3Orbs : List (Nat × Nat × List (Nat × Nat)) := [(2,1684852578123121073323278661437562,[(1,1),(0,2),(10,4),(2,5),(11,2)]),
  (3,1107187976191638612318259760515559,[(8,1),(2,2),(3,4),(10,4),(4,3)])]
noncomputable def k3Rows : List (Nat × Nat) := k3Orbs.map fun e => (runLen e.2.2 1, run k3Pool e.2.2 1 e.2.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def k3_stabs : (k3Stabs.all fun p => stabCheck kTab (kReps.getD 3 eye) p.1 p.2) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def k3_start0 : (k3Start0.all (startRow kTab uu 1684852578123121073323278661437562 kReps 3)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def k3_distinct : (bitmaps kHash 5 k3Rows).testBit 32768 = false := by decide +kernel

theorem k3_ok : (k3Orbs.all fun e => runOK e.2.2 1 && Nat.ble (runLen e.2.2 1) (2^5)) = true := by decide +kernel

theorem k3_match : k3Orbs.map (fun e => (e.1,e.2.1)) = (k3Start0).map (fun e => (e.1,e.2.1)) := by decide +kernel

theorem k3_sums : (List.range 4).map (fun j => ((k3Orbs.filter fun e => Nat.beq e.1 j).map fun e => runLen e.2.2 1).sum) = [0,0,15,15] := by decide +kernel

end JankoIntersection.Bin


namespace JankoIntersection.Bin

noncomputable def jMac : List (Nat × Nat) := [(2,1),(0,14),(0,0),(0,2),(0,5),(0,8),(0,5),(0,8),(1,7),(0,11),(0,22),(0,1),(13,5),(0,11),(0,14),(0,11),(13,25),(0,13),(0,0),(0,15),(10,11),(0,19),(0,14),(0,6),(8,5),(0,27),(0,2),(0,7),(20,15),(0,28),(0,31),(0,22),(9,8),(0,33),(0,25),(0,25),(31,20),(0,17),(0,35),(0,45),(5,19),(0,43),(0,39),(0,13),(7,37),(0,3),(0,29),(0,30),(39,21),(0,7),(0,22),(0,50),(49,14),(0,8),(0,4),(0,16),(32,0),(0,8),(0,7),(0,15),(26,21),(0,8),(0,57),(0,39),(0,4),(0,27),(0,31),(0,51),(56,2),(0,2)]
noncomputable def jTab : List Nat := expand jMac gH
noncomputable def jr1 : Nat := 0x2c055ad96d65054fc1fcc5ef8eaa64552f67e567e2395e776e74b6da2223b20467e2a5ad65bd423c8f1d836110e192bfc989bd0a94b6b923f6649272331b115ee669f5f8b6458650d87b1ebc939daf6ee7f241e34f6a01d088311f1b7c3f790c7539309d5e6122ede67f48165f50225111865699b1b285c91fade5fd0c0385be1c689c8f87978934f865f8d2c0168ec07c8e13ad1b8b6602a647d6fe94b14d6d5f4ded2a69ef25b176b8d7db3be0ca766c88bf4ea12a1872ab444edc772f8adcf8271ea7a2dbef71afccce664e988cd1fb2b3d3ad269e53b3efa89c575000f12624a85447d0b338e35b287d35e90b8d7d661c76338fd0143f33fc014f1907d62bd4991484cd9304163d098300cdadc440e1fa74576ebeaad88a00a8222506f283a0535f8fa1fabaf8bbeefa915a323403f68e46f53395054df6d91eab033003a12835e07d888f756146a1d65b937ad8d730dde6ee37ed48561dc9a8a1c3e5176ba7492d2f55061ce51ad4800f5967d577511f67970d7331d105a9576a3631e3015cbf751ec7bfb15b150f0bb5762c2d721ea9d23c54a310b2979cacdcb00d2e152f63b72d5fda62762eca192580b69fca73ebd118816e7fb21a51469ddef3baea1be0e90b906887536006bedc6846bbd3789b6ce6fa99597df6fbcac7c7a2f0dbae53044d06a233c4133f9c799a14657ad2da16bca84d78f8797cceb506f8ea7074d2f3d8b138465081139e188154b96c23e7db8e7c868f5f4800e8243513b9082397f1ab6d0ea49ace1aa06cfc4b3487f6ea9d2e58e37ff641b1f984198f4e08675a7f543198e61671a3cabf134d592238e6795295a7121e9996f55f42ab028100f9ceb9006944850f5d97ea8bf32612270bb3609a49fb7913a5729a9decccbc919678191e48206da83287aa896e1a3587f0b672e0c3e7500a14301e129f1e0aa3a5092e7e3670d9d61a2ff1c03cd67e88a810ca6f2f5b38e0db3bc923612d1a0b31567771daf60cf476d232de76d255277469a77bb4ec8dab5539a12d6ac1c3043fbcc6cecbf49d803f2a779f8eb19ce7ccd441cde05c4a7281f5bfba2229ed21758022c9c1d204c1edddb3c857c64f8b3aa70cbe1bcadd559c19ec4e9e67125b77dd295e04720d545378fba7c900e257c653e3bc0c6d5efdb3688676051659449c4a217ff3c211c4a94d914966ffd29bf6a34f9bae7378cb1bfd5498bf1bf892902087d702035029175dff694d4a5528a949d378ab1c17520370024fc6321ae7cc4f781e33efaf7d1c1d1ccb4ae724fc405e2e1e28f9cebc018e293d6256809673621888b0b9b24a487c67ad7eb59fe5f83ed693f7a5ae7a9120a91caf738b3ee0bd7dfb6d2fda56a3fdaca94089abf2de239e1a945f99eeda4e4aa60f5f4cb23400e7b4f3d4e58b1ee06aa85197accfdd328f414dbc584f0762bd422b6004f3347f7d477704d16565f3168d7f78c4deca866101d970315c7c84c57b52352ca4745508b5dc1a8b4d050101df21b95e06bf63e1dc1f02d4f868a27f4c9a706a0704b5a678a665f72c75ff8bcea63d04593426790baeb5ece79c8612d40da7abb0827ce29e9912f7a7fa5fec38ce9b14600c78b33a4df6bbb1f84aa7e015b9c07cfa2ee5159a52c83e07b071f1ae67dead74e1f0d41d546d1d991167b1155dabb4989a156b6dd3b744f3029357d51e16e8baeb6e885390b4c11682673dbad557c8688040edf7c813e12dee0eaab9e7e1d34295202b525f006fd51fa7c5b999cc2c3bf3e529c8b385607cb82784c3770c6be0d23e0d24ff094a07de195b34e3d70456635c39d647678b9bd39ba0d95c32a03a41e16b5d4dd25010ef53d2bfcb8f3051034aca5ecd08d07711066c6efa988090e4e3cb2ac2a16db6d0948c8a9b1fe84dc03ce1d3ff84a84d2447f68d06265819ed9f960ff3ca0273b0379112e4e7d21777eb5a282a231adb4e4d5c41bec54247ba5c281d225626e2b6cf8495d649d3dbbe8acb9ed752f68dd6cfeca8037071abf4d9c1fe4ca081722a56fa3b23ef96c398da1501a02e5339b9bf0d3ac345b27c8c62ea3a19342ced325d17485139993896174fcf51c2fce6b3de0ce62e0af129a47d1ca5e536958ce0db9bada0bcd78213f2d4f48b449ede73cc35f8b7192c13d2480e4833db8f19df4b8c5303f84423ad46a1ecbe32e1c988df1bc3a655720d4a6eeb03eedda484ba4bb657492
noncomputable def jr2 : Nat := 0x8a4e17292bc89cfac22e492a7129a209f502ed692fecaa8ec0e9ee4ff9b7bcd1af7e72e875b30123470a6b0ecc96961df452abae170fcf8bc457fa3bfc294a7295702623a5261055851ba4246adee7c3ebaa7eb0f4fc4db6054cb6a6fb269b24570efa914e69ebbf8f22a792689d1f9c30403a042d5737783ab0bcc9b4a319ed9c711efa992d70f8b57b01f1b4a2b13b88afe40499b87aa99bb3658386e94c177c9664193292072b8dda5dc38a8e784cf85e59feb83be038f60815996d14ee28aa67f96d16f7463b01f26730f5bd028fc6df6060b02e4c60f222c02a2dc729af3e2cc0c95662306ee1c22d30a46e287e026f4752dbc4a0a634be2622a08ca61fefd2a3a80ee07a8514865f029a8b9eb2be21c3d2befaee71fbe696fc391e5948ba91475dccc564064c45180fc65426eb12b7a3d27f320c669786eca32c1bdab9da9a2ac54f2cd4fbec1b518bf3a7bf746b6023b0ae195b5574db6538bc8162ab7832362237271b4efc5a98c4379cf1f76dc886b1e5f56d61bba7a83f764a5dac8eb2a6ae432b0c4e8bc202b6ca99b4e4090fec9b21b994bf0b902b19fa204da97cad960b25856b24c16ded606d11843309b25faf84782d3fe5fd0054e7b30354eb6e07ac053d10be0c2685718cde19491c7f81a9d7716852f3a69860fc222fb949a0536296e437eb3d9e6336a52367699f8f193f5ff408edea8e2acd9cd722094939273320e7c06bace5ece1702a71845ccd89447fc7a2e6f28e74f58d813b8386cb8d51b25cef395c013df3dadf18454c9d438ad534bf6bd1f5e1b66463342eead97143c55c6db5c3e709bcff523d636e53e6b6fc0411b660d2925a9776e44c106d6c044e3c5d729d9f0c769f5f535d171ca28a54fa3caab9ea3c55d4523d574829ce1370a9e36780ed4645b79747196508ffb0a111ebf7f7498d9735900ce1ffe90911c925010cfb8a3de214e4c1ecc3d7bac34940126e99ce801ef935c43043db38782a5997937afa504409c94708c1b74fc9406db68d71faa96336c3060324a702923c885fe4ed306880dc926b31aed4264daf942d4e569d51cf608fd947c2ff2247f0c6cc764b86f8df4522e6d4ad91c8dfae804e07e741440d96a478348cbb281535ccd95cfbc2b5fa72102e2ac3fc084f16ff67a065397deca7661fefeb69d2032d4944c6a678b6052b4d75e6aa7ec7f45802e3dd58d7b5e7196064737a7ae4a65c7733e6f20c0bf7842a6cf44d3703dfb8538bda031d4d13da1a894da5c0dd30784b707dc6c1a3b8efc1b78227e997710140e3d9b2e394ba221769717767cd9a8a477b1f053d37f92c80222f9fd36bf31282ed2d4f67b024e34228eff5e580c3b41e2bff62584c144004d5d899bcdf66b14c6bf522a8c24f801037ff572a2be7102160dbf95763efb24404929089a5b97d8d748b9b3773186914796c99fe434fcf32cf646f1f431445d40a7188a1456878b6fba9ab32e30385c0c05f17b404a5f6825263119b0f9e8e64d9d1f6832794f779051dba28c983ab542686c8d4fe1960ede2e4c67f79de160efecb2f1ae91020ba5ce7dfb18afe2be0e65434743ca3514fe230b45dcad60338a4f87dec0e5e49f250d54a3239ad4417aa08ed8108f6659cdbaca0d2a06270fd6addc0981658ee3dde8704b8ed10dab37e347130d112d58a47fee2719732f52e64777b3662282262951e60f9ae082070ad761c5d447083335bc52a39d708aca401f0584ed6138ed2c23f2ea7bed79e2f7729487f2b1ae31a2d0f7116b42793094f40abf7f36370108a2d6c0f189a7f5163fa8d325362eb23b651168349a762fe0f537ae006cd9d5419f64bdafef2ab91140640972380ea0fb4472129ffce6156c4a1fc2e742158237d0518d6d8c73e4956d99b6558807a507e6866ca2fb3bd43e61aa36c5de36bab8483e802d552aa683e99782af46d5d4da0ddf4433ea1e2401f5e9456ca7fdf5f3cab3deb0c4cb578dc78fef11d80c6e11cee6da867c149bdb86dc9c1c8511815191d2c0e310d00b4f3d365646663a4c861b0f3ca1938e86e384cbb37bae3500bf1526b7fce1fb759d566880ee3c8ce3bda4c037820fc09d164cdd4daa41b0120688df9ece27e252579b60f97cd3c4130f3738cdb52e0c47e45645fab6b3f474b6c8a3d58dd1c3fc5c923ab7e9d0dfb6fd636138c6032ee7787eb87230c411e25d59f325934b28be35c7
noncomputable def jr3 : Nat := 0xfc5fe99773befbead3d78ed27dc7e0d54a1c0988bfd0124130da7c161b14a5cfd5910a2009e6dfa7b2bee3d6ef6b79dc1c989f589f58a644d43c96fafffe3978f3f2d5fa00c03347e65ac802101bac9c78451d27fb0dbc9888df95fb465c169913cc7ee85ca0b4cd0decdd38dd6b93a6a49aa0041911991554f49fe7b0fa65d1222ce23d2b825164e3060831fe7790cc004591c69c97f18929da7e7b4ec2ddb8bd3d01f75429ef05d86e99b5b0ead82b0f4294709aac46d2ff87c928c37457719eeeb3ee91e1670439f8656d121b7fa6c34a1b4cb2614be9dc7a97b213cc8cc734f1b4634b5274e89c00fff019976be149e9b128a3b207ee3be0c165fa983834cbb09fd69e754ce127ffa2f513ded53210dd7987261a3fc74012aaaf572f50c479a456692dc202069ba4b5e3c572a6f51e241e96a5cdb18ecd8b37f2c069cfb38d455728dbd2660a5f556037734c0dc6ba424fa20707897964ec05634eb9cab70c52962743141ef7e73ec25351dcae742172bdc4e5c12f88c4ba885903d14a92ed8614b6f35a9c757eb959d1cad753dcb8ad9a2aeaf7ffa0a13225e5909cd3d4ebde7e342eb2fa03fafba1e26a709461746e58c28ad99c8257ffd0b3d2eea327a12f56facbba7478bfaf39e0408a4fe4a74d68258febca4eec86edc935824c075c64213330fbab38cfa2377a74a95639e79afff56334a94d0fa2d765033183f6a908d968bb8d469d8888ed524f8baea76c5a17d7da4620a5209cbc7256e113b25b35d99d40c06b08bfa7a9386a926e868d1de8d507311dbc12c665ddc904dbfb64749dc0f20138f7d0b36dd97c20c5fde1ada66530b870d51e6697096f5720d8f45814d646c801dc610f099631769abbf6f4923434ff633521faa5798ab01dd6319232c8283b8405510b888153cf4d71b94de6f819a7a90ba42ba188066cc0ae987a6217622b6d1ad770524ab11c155a3c1159cccfb6d320d9f0fcca81e3b719d28b05e987dcbe186939fd1391933e4624b7a6ed77df7f2c5ce40b1e3421dd9c5d716ea1017b0d45909f52bb6cccf4670e0c2e07b9567c7c479a0dc87e718d8ed338cc1f04bfb76846ce4b43620f602f3cdae7282ab7c5dc48c8dc35a9a20977b4e50399e3260b4faf4bfa94835b8802f96f1f2cc4c8eed9274887d5c806e776de66114b5bbbad60a5723bbc51074b2eac9f5ecd7079f57bb32c3a8eb3dce786f17721eb4ed3fe0ea65722331263afebc0dbd804c6803cf09b1d690987843ab2f38acb82f4284d96142bc9d3b8df56cea7055d15b80c52d188d350b4472d90b1545d09b9ae5ea6f9677244f9e358bcd8355767aa6fd5edd9daf2cf5fb4f83b8b43119ce6421860e7f9e7e6cf896fda184e5da524630e33c291af5714022ff398dec38f4f6abd0963021586b083b51453a5fe30fcf5e5e7ade3e873f8eba7d931e9ff51258d73eb713182ec82800b8682b09a02749f1a7f3dacde457ef13f730ee150f3ab5c69da138569d0393a802db1de5ecbc33a7638b3829a31741693eb149907aad8124312042df005e7868c68485137dc972592ddd541b27afadc9a217011216c2573230d47a985a292d22eadda7d30424dbc750239226520d3ca25682738f23fe635e8a9ef3d66027e0f76505bf390d5c05b3507e5033a2d62e3e7b893a141798a4ee9f6440cbeb0e9a96a683ef8555a14500578b9b93fd252ce6caf0846403c873802b8687de7e7dba2bf45c2a0603ba9bf91f47dd2d46ad46ae01197bee2b7f51fd33c9f1c96983105b36343e7835d75b60f60f493d2dbc57c193761af11db423f3eabcf5b575b75da283ec1a27e593169ae58c72ac088b24005fbd4a2bfa934a1ed95aa80584a4c135e873cb3cbca0d7ce3c3d088d7f65a28f699feb2607cbd0f715a4de683228d3d8f39e585b9426573ee70aabe548992278a74109a4bcba18a718e24936360fa9669c83f2b63f62865fab847ac63053e1c3ae2a1e781a294590ab45858c4fe757e8bf0eedb9f9ac10b9f1bf637c818ea54f1d3c200fce654327b7de5895887c26708137e20e71e5cc90a9cb0679f06560a1473921c6cde1c6b4689437d91539c97c44977d68a9a226aa0e83d725cacae0fe760aa2af9c4e56f695ebe32ede0ed926b2e98f6518e63c2ea92e479341009f34ae3266877aa4a3d057aa10be1b1fd90bd0cac71c21bb867e0db34d23771b4e70c9e7c
noncomputable def jr4 : Nat := 0x54594ca03dac085ab5c781997a92f056a3896e236d1dbb083fea4c2cd66c6a08d80f071283917c8b4f65c57b8e4244c39bb477fcd5652db5658cae82ac14fc58a22bf623a6dddfe59d2fda5671c4857601d610b03b1b3faf9f281c38e5656c40f84f198d53a0b353c89f747c665567092daf4bfc4ef44d88f8b039b6a9a1eea9e041a5632bfef8f67900bdcfe6175041877ec307057e01fe98fbc1aa0171dd8ff7542dda148a3e6c1bd9b3cebd4d57b968bff9937f2f4de2b3220fd7a628390ee994dd676cb6af74d7e75bc4bac9170d807de5ca87f824d1ce91d9c29e3a9f1ce9a2acc5e17ccdb00318b6976c7cc3f27bd7ab3a63db3fa480bc443ce1b884a16dd919208d238ecf02fde60eaad165346c2a00130fd74d8372da15290b474f87960d06a30e08b3c66c12ac2080d294dd4e1fb2112414901743e1737a1bf8bd64d6eaa6f9bdc39da159716c74f2ec643c8f6a93a383a1ab65f4521647a8d43935d33703d96bde04beded73a6f88ddee1ff9eac72b4aed95884ffcb7d2694abce6518f6d7037303e0f8c1f2502d79cd284cfa44d7c0e0dc28bf9203a9afa0395b088316177637817f6aca0d8525c3ce074f4319717438f4235dae97aaaaad0bddc82a3ee8b508d472e7b366e645c2895e0d512287bfa4192f24f90d90de433d07acb3c6691e01b7e463ff071683e71ddccdbfeffd4e687f255285b0af53aaa85f6515217ff9592b34c76deec08e8abb83661736c2871d7faa22ecd13d0c9d67702aadaa16b2e57d1204e36bf87efe3e726b9b7b3b81c94183bd399b7a21ada3cc274ffab1451da7a59198d365848660b50c5c199d450a648fdeaeb43362dfb8a596296afb2e963a6937bbe90892a3240972d1c7f98d91af59d38f2c73216f66b0a8068afc65b69247ccb76f159d0f414b9582b6379ea788f3b7cd0e379c74818c51c9ce34a1aef6c75aed829d5171b64158385c6fe0fd1ea9294d83aa0cd54d1047a0d515446ab83c0596576b9e10a7dbe21c2364bf4d4c2828c4026d3ee9dd5e1e8fb6be7dbf73ea23699127e2b51d86931d29a71a2e059b34768dc2bff59df30f353f6c793abe615d928cb0a9d392814c4ccd13409b0e9f3a4b3effd6b7f45793396d109304e88c2444578e058b317baaeb4fb4da3978982ee1c94d402bf91fa3b0207b4c1580bd4cc29be16bb85a677989fae5471a54a99dc025c29c1c0eefbfc65e6ad9b3b7e34a92dc441cc6bc1cbd970d8369fdf5a0d63954893ecd889b2b5dc49d9618bf02dc4e7a0a9027755883085d9a8b0ab1d44d632dfa3b4aa7324d12a8d24fbdd59331dafd4f91a4ddfc36a6888efea1324a6be8af997b26e7826b15f2571ae091e8b19a8a207b299363374885f0fe239eac3a86c5aab516004044642347ddc1d4c44db52d830e683a6a27048cd5b3cc183faa2a0473c5ced3b259e0d55acfa358b0918a9dcc79157b27e6ad8578fa9ff3efb0907b2919343c46a4addb984270907f77b78f112e9dce0acc867a6ea53d9cad2347a1e6be556474f222c1cab0b9e59a13f1852701dabdd281055129e02aa4a8fcfae2b45497ece5956d5e49ca678f2441d084bcc6ede1fba3130860cf459a5b57df63a0356a13796f4a306a4f2aa9878aa9482b9720407f8d4bf514506c0b99a2267bc3c641d281f76d946b5f4d69275e7c0e7cfd7039192f462f4c2dbba055f36ef01d3ff9d27095a1defe09a88651ebe03a13dec6c19d465ebc7119e62e45dd3128cc0fb32399b19aba7a200937e185b7685c1a7870c78c55090a79fdb712c26db7e624c771cf61564a69d292bb6b714815ebc2ae3420ea28ee72546a52a5dbbd5590d1d4b6d7fb7d18f707e43829830d08f2c05f090ccd75e7b2fe2692db4907e57708eb9c8086c7d13e76d62ca55aaa9ca473323e3ef23d4c78e12caa09defad4652f3cb7568326c45ca1ced880c6b3c84d37967de34da1bf0c8bbc9e52c051b6d23cdbc41afbacfab006182916fd8cbf62c9b69805398dadb6f25de5349d3f624344cff2c64f55e7f05a6f5eb19cc161dea08d69ff63d93866b7bd9577dbe293da140b97c42f8d5fd8eae61e9a0799e4c895f0fa13400a51a1734943b4557b41f4fca45a8e9a9f7511217c4618c8a9b1410af7d988afe9e2e41856b8edadc967d6d5a16d32d8bdbdc0a5891ac94dd88f1d7794d580211a1a203d6650a352e372a2567dd0ec8
noncomputable def jr6 : Nat := 0x3a8f7642e07dbf613e893db6dcc8d435c84d31ff42dc0e6c789af494579a5cf86d764d6ded7f81faa15e4ea97eaa6725ce98997401663f655f9654de8987c495dcf613ccc92632d92f62cdb108737fd85e104d6775128c172f2cbba2c95afdf938e09f5094366377f2a8107dfffeaaa1ff0d036c365304a2d18949877358a7aa301d11ceeb1374e2faccfb423de951593ba1894088b94bbba22b037d062229e4ca096bf5173d111f583f7fe3f689c49d21f24493ed73ca40f692252c41af592904885d00f970a02506ebc0d5966c7985d66e6fedee83f67fca4676911ff906d20eb3160d9d216226e095f9dbb3b0a5a7b8c98b8dd7d18bf2d825da1a3be56182232f497a3070e911fdf51c2ba08f1debda3567ccbf1625a4099fba7396593784da7f20257690a085251e77df05de9fbe07a0386b6be82b3d7554f52ec52834f108c97702f073fe50b73d27e00a3eb1e5bb7d14055c1eecb8068daa780f73ef4debc7412eac9744e5900ca550f7f1136b426369e1ac4c9653540819ce847751daaca8c66ae6aea6d78fe79082858bea3b5be703bd6df17c0b456b8a22b3336a5bb590ff28baa73ed7d9e09eab23506d50ca587a2889f96fc7f0c4a61c0f35ba455ead7355a7aee5cf0a056078211d361b837a749caa863fb95559c1520406dd9281c43af67b33b33ca76b4e594709c5ba85f8fbeeadb01dab889f16076bbe7b3f1f3a5e23cd3c91a402abca8430e0205f91860b11e820a11d48a5c6b3b7bf375fdd72f92dd29b956669cfabee8cd38a0e273446b3bec92c32e66a1ce05389549f33b146a27dff2c33ed55a97a941739a931a673631a74d9496b09cbcfac14d431086d31c6b9e33bfe5b5acfb6b23138fb5373a5f82ca7a28a42d79fa2545e5e683b94af65040112022d596c89462927aa76b2fda28deb92d9e9b6b0b0df3b0b3a91c6f645a336ac040d6be9aa605c80227d6b3f7e41932b087b9df4bd42d638ed7886a27edee863fbcb8e446feced2c15e9485e8317fc405703ed67527e72dce162d5e028d0236c5e496112716456d4858bce9a6c6e9362e5f9308f3013e5d25af3b328ae0d27070c1787c22b3a68662df65b8651466cf93359a4932cac928a81a48b426249a85e866f85d37b97bbe50cff4df436df4d7ba17269dd02b19e28859599e20966417eec0c9f7e519b683f4d9bb0f92a580977a5eff4c585e9ebf8b604fd04055611e264e4dbcdd4234e80884482a6319a04e40bec476161c547a70f562b11e865a12dd95a255d00c0b94a3b51c99f8304e6b9c596acd7419497ccb4dbeaf9ce340a433c31a3d8715a951ee5030fd7ca8918516706d1074e4aef664d39f2d0b115ef3b0300f7f642871b3a17f5286d846dab6081e45ee90dbaba4eeb27ff16fdc2b93619edaea6a36ec21bbeb4345a63328297eac9ddd538cbe521d12fa408222bad5f878200edf88ea40684f006a8a225d8b2297e27a955ee904c4ae06c0a988604af0a3349215109d1d3cf74f4ebbb95f1ae79e0184611e7306618dbf17082b73cae62425997df01a7211c472dd293f3bc0f1ad8495e3c72efdf06b7d590d008a640cd4668503f43d326cdac01763b4ee3196a4517d103297270a6aac10020600a0cf4383f2f765139f8e0acf1b5d17aa70fb078e158f49602b80e1b2a1954a448984a72817aed1b1f3114bd79b642d5af063bfe4848dbcb78a9c4fc12b5e941c1b867f6b065574862ed873fef9b1998105b0b94c7ac6d8ab304d61766a8eb2b77a01ae42a0229146ecb5d09d721a99cfe1c6b22d62c0d0f4c80779a46ebb2de886891e0b689d8823a62f857b9b831d601b0f12dbe523e48630182584ba26a1b39edac927854ae0a85bc3270786ca2a666e40360e10355bbefe1b777d303baad855aab159a283014eaa270031048dd1420e18f4bd1a3960950a71376e5148cfe50cb2813ee32fceb99fc1ed04e706133817c91b8a458ba4e74b6f49f95f64252bca913cb48b132fbe06365ec11dde9023965df8d30883181b51d0c00c953d0b2ce1f46acac67bc84a53ee3a697c53b690da25480c5cb12c64e80aecf567be2f5e939d6ec46782dc7c4ae1f68bd658ea045dba7ab3d5887400f61e6fd01a2d90b2435f72990e587e8fd42a10216ec3311129547ec75021a37012b94eb25722a0688d69898be7f629f38702510a67b200dd9d5241847ec5cf52b0318
noncomputable def jReps : List Nat := [eye,jr1,jr2,jr3,jr4,ss,jr6]
noncomputable def jHashT : Nat := 0x775c634966cffcb5bf1a4cf65c0b50df2c05da3acae2a1a856498a9bd3e51d3f26af4fc107c58b359267230554469411ef25919d637cfb60329d08ed2ce4ff2e677339b2107c9d0d13f7404a5588565d7f3813024091374044341a449de2277d1cfbf2b292dc46324566ae5bc40305650b7e79feca0f9904ed3c8e97374c0e2426b1fdab4244854b7716bca17fcf26901c64fdd7f66b1c64003da88bc5968c8aca5c127eb977699813188933b1458fdbc31e3f2726809300913ecfd5a4fde7c3b85466b788a5928269d43893fd9e9811efed3aaaf99ffa4e2428e2e98df315c53b586aab3c93a70e2f5cf8dea8659c5042e98da129996ad37d909cca6eb9a08c945471b49516351b16e484715b5beb133a3a45f7e2554edbec9088f7e28d10faf8202a63e4744841169c46dfdaa05e40946a0c87af34917a503d6548da85600cd9594b06f65bea4174d85c24cc90cebfb37d17169c1d4813fd9b08d19f327b29693e6f041774125f36cd968ae1409efc73649d4d9e34c81493ab30481c2018a9ccc422bf5a1a100f3ccf4dcc8abca7c06e70be0a6355d22ca3c25667d2bb9c0645988f838f8933b54ce83fc44333f7ebfbd1fdcd2e2e9dcced6c1ae9a6b6ddb16f0611dd078c18e9f4c79385cab46a04f75dce2e0d0abbc879e09db6bdf6ce29f39dcee7b4f07e0365d21c1feac2770bb72043264c00466723b41cb2dfa31e3eecb7a59ea0f1218693dbaa7a9a22cf60106307b9b99b7c81c360bb74cf8229c406420c4ad83df41859d46b783b03e08374311e31c8524da8366414b79872d977c8e0b52c64886357e5fd58e02be862cc4dcbb25a7046cda9e3cd0408a6fec9382d60a0040cb7847ae0e5c3479be8565baacb681987f1bec988f3994aac7ebace3a6ac5ffcbc0584de3048a6e07fbb825b55eafcefbce1381146f16d8f487e52a31f3d516b581078ae62f59b12f1cf7cb1cdb613202c4d97103eafc26c44df2e1971af0c3494732e52c1482b8c77ae88e024c9f912870819c2cd7cbc6781ed37058399dac1069a0561781470b38fe742075666de574adabca1a0616b76ed30f94e74764d337a412cfc814316cd275313960fde4214497cd41580772dea741382fb166eeb0b42b75e3810cefa9d52b9b7363ff2a5c92bbb0e78aab825c7b9114da7ea9078bd34954b090d4d49b6fab74c0cd5ab3bab564197b6cd96675f132b31d6acb9703d87f627a53cfb49fba1ec4f8b56db4cb2ec295df752e31ba8236db86a897e62b74630986b67b9ae340fcc2e9e5e888a8106b2281778c2565034ec77bcd2766b4183095f27491db7915c8c66c0f6bc703fe8400dfbf1076ac130d15d21c4e368ccc07516d9ee926d1fae7f87746d1386b58d8ddee822c8599e2319954eeac391b476f43ba7547326b7ea9001f1a51715f401b06bb78f9127bd261849ea0c37beeb0c163a4dbb070fa5c3956c8355a9db1a4cba77d80616c698aaf5c5d3690efae2e11a23a02eac4c55b18a2fefe2b965e555c20ed32acf9c4db87f9f8af6287166c7a4d93964ef7b5c8d677d01617566031ea4e5e694eabea520d227926c962eb025161e0391c910f428d40cc370bd6fd7b9af2ec10c637dbccf9f60e0db52cb0c3d981dc01d3bb2d1b3ffbdbf1e7e123c3db9b761b95ff09fdb962e70d9dc372efc929d950a3a4c41b85eb317baf6354753a0e94497f77b7d3ec2f4a10cc56a9583660d147bc86b673c39a0a2b814bd23b22fbd2230045195db1add561aea88c80bd692cce480638f0d7e524846386386678907e05e1d37ab01b3e1dda1f1259228f96cde5b60441742ff8d21a2bbb69dbf4189d57728e01e29f037b703b697c625c1dbb0ce61eead69bc0c0428c5f2423bd4f1643f033c12a6798a1d8de83c96ed02acffc1ec7bbe66cd1c75deaaf91b1c0b4333b2561655b92edba5b2db99b6a8db15517b12a3808f2a302c9444e49f3695a17629e8a749442d5fad1e7b997f88507c6c182ef1ead68ce37c735ad49bab1ffdd70656c24fd7d974e9525c7a034ecabbea616df030693a59ad3b55d4b902d43f64eca45778482c21c750e5d6301e1a7c1cdd7ed6f95797df9948d5fbb8e0d8bf6ff20a7511db88026f0736936c9f49faba2d292400385596773b7222aece544645c0f6b761b715942a6e9cda8a4f4f7222a14f1416fe68feed361e6adc89bd7540a37a059544d91c0307ac2a47ed375ac5152443aa1ccbd473c05c2ab61dde06c17194d7f37ccf7c9b89731d21be090ca210dcb0a5ad43ffdef101ab1da0bfb4f09f1ddad638f7511533b690cacd7e9b257d21353ac8ed881469ff5d4f0d50a11ba13887c45727cca8d42f9455d2cbe8608d030038c2f21fe3a535c729222db742a82d63f93a5f9339756f06762c4589388b64af704076974a35978620ba718100bf86bc0ca97eff7213bf70a1da90a5e785a51ce318c7c2091cd29fdf5511f6fd1cbe0e8ce60e7730d18838642eb90d1dba296c7f9268e34b4eee6939e4649ddb867258e83dbe705f08a7177565fa2969ba9d7948d61474e61692c0cf77caae72a1d6338442c7974de6958c44e2a82abee365e1823184cde021a8f5319549d625b58a245c5f2f9a9268c28ddf8d01d06b25edb6e594ab7d6ca220d4281fe6f6bc91cb77214d5f55379434e1c593b7592216bfb21d2fe7233dbcf63bf7d64dfc33380ecccb7ef8a57c029e11e8969d4ad97066679645852bed56019bb5a06f523efbabd564e7f84e2ef3ad7f5cf8305bb73fb156115e50335b407eddfbc14fb91139d4b1ab4d2594b7c39cf3b3bdf81ecd3ade6c4f7278ae2535883ada5bc196a68281ac579e6c1130331c89c441b6bc43ba53fcfdc3b7ba3d1d67c6779e23c5c898ada250c1f4aa0f8bc785f66d2ddc795aa2b87b391b814dd9b3889efeac0e910bbab7d97f927ab128239ca3a43f7d2583080e539f5d9ba66cbfbf55124cd07d677bdd87d8dc1117bcd3ad42172d9b4faca883ea7c6a6e6a7df607b334fd9e5efd1815a2123fe3997b182427f9b645f5001c847abcb7ae72da71edb6f112fc2101c2b673be3c558f5e6596af1686fb3bcbb91a2d93397c397ace2d1954b77a18bb6e8c0d32b713718e3cadcd4b82c2efc2a54caff835ca007650891aa41e1e5c685fd9e1c1ac0ed5470e4117443245bdf8c087178c79dd7eb733088da6af53a9d3ff5ed4489e56ce0c70203c75cd355fb95183e08a44b23f26dc4c934796ec43bae09d66a2988073a949df2c98226ca0eeab2905762c40044b8cfcf3f9f4cd030ff8d2740cb794b56200d855daef1a036f5bbd66d7c4d3ef4bb437c07b03fb700be46ee7ce034fe79bb488e12d4eea7dbdc5e71444aa7276a8f3202d82b17e55e0a7361becb53e56132dceb3bff9f406c5d1e80830106414b6297c5fb470c1f91354bcb9438134416031c4bf8b14f94cc9fb1c383e612c27538792e309631e129d57afbffe779364034a2fd62d9d873baa2f8cb441f971f7c3f704eac0c7940cd7e6b49a2069a4f67ca534446d4dc77b036243fd1b879e839d15fa038bce3c3aa772f2c124cbff135cc3ef8daa7c7f99bef25e0bd7fdb68392e89f81d45dd39f3adbd39da55321544a08cab08e8318f6d02bee6670d08cf3bf8e27b14a449366a4f2e000b5a54e04f39a49264aa47814d40339288ac7f3e01a3fd44beee9a886e1236306872d8dc89eabbebe735a9f079ebf2a631cce0ae50493added8fbe187846aeef269e9b000194e27095fd904b65aec427e670e3dfa1648196dcb80dfb3cd8d637b22539f82b148bb13a77467788447e5d0b2f056b5de4153ecf6d4a12cbc5c7547b477ea6b7fdd3461f15c341d7f72e489b2e02bd42d333ac5a295525ea517b01a7011ab726f4cf2795180cb4c4991019a44b20a74c60aa5207af41020fbe73c7fdbbbbb9ecfaea7262b0c274ac3c86e9232b1a04028e6ea79677bdb934ca3334d7f13c81164d990ea5edd92f26184c2fedc8ab6ccff7751ab191207ab81bf91fa7dd014111206f6a16d815f9fc9804f062a5305c13db3a3fe0ae035cdf368e20d524a901af24f14bfe9a59d82c1920455b95ffbe45c3344ca149833b57f85e4c9c77bbb6a89eefd551e08e695e2390daf5f58a2e61f12459e8a661dc65b82af468e53ac15f45ec19960fef93024f0a705fb0e6b58f04d885aaca9b8923db7da1c4a798f52535747e8c9afa5a6ffbff199d49f1c727537e2a1d2cc7d11ed49ffaa9172d416a300c5139e5637c4c4e76fbb0e5cc96a76b4a01616a2db4b1469ab7975a0b2405b86fcc2cd64a30fbe6429211e14df9e33aeb74309fde0465953585ebeb40e25b9ea7a4f298529a32cc9c070b91d5b41d66791e2271be625e73cf67b49e8a47cd7944ded1e06405ad514b49eb21297ef01a0d6084d6c45bd6aa2004c8b7def7ecb576de8213536ec68f0721febdf5231207840368d149d92fd77ab0bd874c49fe7d3972140b26057b0ae7db7032aa86f941ed5fe53e2e3b3dcc41b7fd49cf6eaf3b1e7ddb617bc0a0042723338e357b5f935f539bfd175c9683fbbf79d0bd86a1346c3743ea25294af384771d2ea165066297dda5501f0be9afdf96c608c23b263213922135df3a658fc194b33a652f630dfe935df4fcd25781ae9b9fe7026a437b8672983607a90166b809056edb650d84032db071e66b826dadbe1961ccd3f5a8cd5ae0083d06cc13bf90fea0b9491b754d09546622bb88547450ef484142a203bc83bec5072df4f82f62ec4c711181b4877ea6dc9c52db69508a6a5fb33eb81057901442a9d4df5289ea1736ffc48bbd2f52182a4bdab5c8cb6cb6ad5b0747f7cc2329e80224f9e5b9fa3d93393366171d8b80e4bbcc6da9ca9ba21228f0e27648075863eafa132866ca28164030f4a599662889064d554594636fbec5d7635650c3edcb3a186970bf4a0938f8bd1082c3d41f3bce9374ad2c2e52b2fa6f04be1256f478d9fc831baeea7d3a94304106f17f735d57d06fa942190ccc856426a0532e32e4620f01b2bcb4821fa9a0cdf68dd9aef6f6f633284e457c62e2c00e66511194eaf387937d487faa3ac43df5e0796d7cb28c1e4b4e9df2d0ee9d71b902a65c15d5fe8310693fbfc13eb1ad6682be6a5f1cb04c4b52b4ed82e4cc68ac3fa80dfe027805f16eea1a992369b390ba7b02d8f6a69f760c6ef6529042f25cd1c1d6c4d878961d0ee6a0355f1070b7eb6d6242da4d79c91dd81cdaa0c65b6990da915a76409b21b9397ce5c002bbc475d37b1a4dfa0b10d7ad02aa2bfe4be65cd9856d9896ad22cf62dfa263171e1ed7efa9c7a2de9ac3a87c4fa36cbfa866f5c4605a45b24d5efb0d8b45290fa71ebed4726c37560b2c9932405998920f8492fa6baaee8eee2398fa6e6c9855ad41404e000230508d6cd122ceba039807
noncomputable def jHash (r : Nat) : Nat := Nat.xor (Nat.mod (Nat.mod r 780776621591) 32768)
  (Nat.mod (Nat.shiftRight jHashT (Nat.mul 15 (Nat.mod (Nat.div (Nat.mod r 780776621591) 32768) 2048))) 32768)

end JankoIntersection.Bin


namespace JankoIntersection.Bin

noncomputable def j1Stabs : List (Word × Word) := [([18,64,20,41,72,14],[1,2,59,39,54,67]),([60,0,39,59,23,83],[34,8,13,36,49,24])]
noncomputable def j1Mac : List (Nat × Nat) := [(1,0),(0,2),(0,0),(0,0),(2,5),(0,4),(1,5),(5,8),(2,6),(7,3),(1,0),(0,8),(9,1),(3,10),(0,5),(4,11),(17,10),(6,12),(18,0),(0,13),(1,10),(0,7),(0,8),(0,2),(18,18),(0,0),(13,10),(17,13),(11,9),(19,6),(22,6),(32,2),(14,8),(25,29),(18,14),(22,29),(20,13),(7,0),(0,38),(5,29),(33,38),(42,25),(41,13),(38,24),(17,12),(20,17),(4,46),(47,17),(40,42),(46,43),(15,43)]
noncomputable def j1Pool : List Nat := expand j1Mac (j1Stabs.map fun p => chain jTab p.1 eye)
noncomputable def j1Start0 : List StartRow := [(1,1684852578123121073323278661437561,[42,31,19,40,54],[7,31,38,3,25,37],[81]),
  (1,5107660204569678284781533017382021,[49,51,59,0,80],[41,28,28,13,63,72],[7]),
  (3,3058605469534179114932678621949974,[63,26,63,37,73],[55,78,3,60,29,17],[62]),
  (2,3333863038198654570327379617876243,[36,35,22,9,4],[54,6,57,59,17,52],[40]),
  (2,3530597109957542860448018471097011,[14,70,11,56,2],[28,16,42,65,82,6],[3]),
  (2,4921553089230116653601934417060024,[2,13,63,50,71],[24,60,1,44,64,13],[63]),
  (3,193443122601888563318990419129495,[17,58,14,35,64],[54,80,52,71,3,19],[54]),
  (4,1684852578123121073323278661437528,[0,20,17,22,6],[28,68,61,3,15,21],[72]),
  (3,58,[41,66,45,34,8],[19,17,72,69,17,3],[70]),
  (1,1361124769628495984415368536553646,[81,14,34,78,48],[53,24,46,2,64],[9,38])]
noncomputable def j1Start1 : List StartRow := [(4,1111820366509131706114112371760301,[13,15,72,56,41],[17,63,20,50,76,57],[46,35]),
  (1,4425082276242263883559715543568521,[1,46,11,33,32],[65,42,82,8],[0,15]),
  (1,1864423246676689696390740276145956,[67,38,27,45,49],[0,10,59,36,40,54],[32,35]),
  (1,35,[49,78,70,71,48],[31,1,32,19,74],[]),
  (4,6710796039519327391290808280259,[4,1,56,83,19],[11,57,15,41,27,49],[29,53]),
  (1,461637435572925923877400315677702,[21,78,1,28,21],[21,14,7,60,17,40],[35]),
  (3,2439891983317482179152053709624493,[58,79,19,12,37],[71,59,44,9,72,39],[29,46]),
  (1,3015407772151058762922683234356333,[60,10,70,28,59],[10,81,14,23,49,63],[26,66]),
  (5,3592807940786561383134250330597752,[82,45,71,6,28],[24,13,8,3,3,62],[72,32,35])]
noncomputable def j1Orbs : List (Nat × Nat × List (Nat × Nat)) := [(1,1684852578123121073323278661437561,[(47,1),(39,2),(36,4),(27,8),(18,16),(20,32),(44,64),(49,80),(34,32)]),
  (1,5107660204569678284781533017382021,[(47,1),(39,2),(38,4),(36,8),(27,16),(31,32),(29,64),(17,128),(12,256),(2,512),(18,768),(13,128)]),
  (3,3058605469534179114932678621949974,[(47,1),(39,2),(38,4),(36,8),(27,16),(31,32),(29,64),(13,128),(37,256),(33,512),(17,1024),(4,1536),(26,256)]),
  (2,3333863038198654570327379617876243,[(51,1),(52,1),(47,3),(39,6),(38,12),(36,24),(27,48),(31,96),(29,192),(45,384),(26,768),(25,384),(49,1920)]),
  (2,3530597109957542860448018471097011,[(47,1),(39,2),(38,4),(36,8),(27,16),(31,32),(29,64),(7,128),(51,256),(9,512),(17,768),(11,128)]),
  (2,4921553089230116653601934417060024,[(47,1),(39,2),(38,4),(36,8),(27,16),(29,32),(52,64),(46,128),(15,256),(5,512),(26,256)]),
  (3,193443122601888563318990419129495,[(20,1),(22,1),(39,3),(38,6),(36,12),(45,24),(26,48),(25,24),(49,120)]),
  (4,1684852578123121073323278661437528,[(47,1),(39,2),(36,4),(27,8),(19,16),(6,32),(52,64),(3,112)]),
  (3,58,[(39,1),(38,2),(36,4),(27,8),(45,16),(26,32),(25,16),(34,80),(12,160),(52,160)]),
  (1,1361124769628495984415368536553646,[(47,1),(39,2),(38,4),(27,8),(45,16),(26,32),(25,16),(49,80)]),
  (4,1111820366509131706114112371760301,[(45,1),(26,2),(25,1),(19,5),(12,10),(52,10)]),
  (1,4425082276242263883559715543568521,[(39,1),(36,2),(5,4),(6,8),(22,16),(3,28)]),
  (1,1864423246676689696390740276145956,[(3,1),(37,2),(19,4),(51,5),(0,2)]),
  (1,35,[(47,1),(39,2),(36,4),(27,8),(14,16),(28,32),(19,64),(33,128),(50,96),(51,96),(22,32)]),
  (4,6710796039519327391290808280259,[(47,1),(1,2),(52,4),(9,8),(28,16),(2,28)]),
  (1,461637435572925923877400315677702,[(47,1),(39,2),(36,4),(8,8),(21,16),(51,32),(43,64),(19,80),(5,32)]),
  (3,2439891983317482179152053709624493,[(47,1),(36,2),(27,4),(5,8),(2,16),(33,32),(10,56)]),
  (1,3015407772151058762922683234356333,[(45,1),(26,2),(25,1),(49,5)]),
  (5,3592807940786561383134250330597752,[(45,1),(26,2),(25,1)])]
noncomputable def j1Rows : List (Nat × Nat) := j1Orbs.map fun e => (runLen e.2.2 1, run j1Pool e.2.2 1 e.2.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j1_stabs : (j1Stabs.all fun p => stabCheck jTab (jReps.getD 1 eye) p.1 p.2) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j1_start0 : (j1Start0.all (startRow jTab ss 35 jReps 1)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j1_start1 : (j1Start1.all (startRow jTab ss 35 jReps 1)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j1_distinct : (bitmaps jHash 14 j1Rows).testBit 32768 = false := by decide +kernel

theorem j1_ok : (j1Orbs.all fun e => runOK e.2.2 1 && Nat.ble (runLen e.2.2 1) (2^14)) = true := by decide +kernel

theorem j1_match : j1Orbs.map (fun e => (e.1,e.2.1)) = (j1Start0 ++ j1Start1).map (fun e => (e.1,e.2.1)) := by decide +kernel

theorem j1_sums : (List.range 7).map (fun j => ((j1Orbs.filter fun e => Nat.beq e.1 j).map fun e => runLen e.2.2 1).sum) = [0,3125,7040,4680,330,5,0] := by decide +kernel

end JankoIntersection.Bin


namespace JankoIntersection.Bin

noncomputable def j2Stabs : List (Word × Word) := [([24,61,28,25,37,6],[1,10,66,43,34]),([70,51,28,40,63,71],[73,20,37,40,60,9])]
noncomputable def j2Mac : List (Nat × Nat) := [(0,0),(0,2),(0,3),(0,1),(3,0),(2,0),(0,7),(0,0),(0,0),(0,0),(0,0),(7,7),(0,0),(0,0),(5,8),(7,9),(5,7),(16,9),(14,0),(18,13),(1,20),(1,10),(0,14),(3,5),(22,24),(6,14),(21,4),(5,2),(21,5),(6,2),(6,28),(3,14),(20,17),(19,34),(8,17),(14,5),(14,0),(5,4)]
noncomputable def j2Pool : List Nat := expand j2Mac (j2Stabs.map fun p => chain jTab p.1 eye)
noncomputable def j2Start0 : List StartRow := [(2,34,[15,68,28,37,1],[34,77,35,5,55,54],[73]),
  (2,1902307889029675489092100226052240,[65,7,5,26,45],[43,18,43,24,30,50],[0]),
  (2,2053387427912951740154071821495200,[48,16,22,20,82],[77,15,54,8,54,59],[16]),
  (2,5002334263874798591635341328044155,[31,42,16,13,12],[6,63,70,34,46,54],[67]),
  (3,4243782903826887200679414355512145,[73,43,12,0,40],[26,57,21,23,77,66],[23]),
  (1,35,[28,31,24,72,0],[67,37,61,48,20,54],[]),
  (3,37,[5,27,72,38,71],[60,28,68,27,2],[48]),
  (1,1365672585637817423885571020824773,[48,10,8,53,56],[31,58,22,0,15,77],[22]),
  (3,3341370220035430683197757069564139,[25,47,7,59,5],[36,50,26,13,48,9],[47]),
  (4,3373927159542991786521565976795828,[16,45,41,1,53],[11,79,47,47,23],[83,12])]
noncomputable def j2Start1 : List StartRow := [(2,58,[56,9,5,9,23],[38,14,12,46,12,14],[70]),
  (1,4380498433497232334374030746426730,[76,32,46,67,0],[36,15,64,14,57,44],[10]),
  (2,1665400959665181662426800170813619,[6,66,60,40,28],[81,63,57,21,63,17],[52])]
noncomputable def j2Orbs : List (Nat × Nat × List (Nat × Nat)) := [(2,34,[(36,1),(14,2),(22,2),(31,6),(30,12),(29,24),(28,48),(27,42),(34,138),(26,276),(25,552),(24,414)]),
  (2,1902307889029675489092100226052240,[(22,1),(37,2),(1,2),(31,6),(30,12),(29,24),(28,48),(27,42),(34,138),(26,276),(25,552),(24,414)]),
  (2,2053387427912951740154071821495200,[(17,1),(5,1),(31,3),(30,6),(29,12),(28,24),(27,21),(34,69),(26,138),(25,276),(24,207)]),
  (2,5002334263874798591635341328044155,[(7,1),(3,2),(17,4),(5,4),(31,12),(30,24),(29,48),(28,96),(27,84),(34,276),(26,552),(25,1104),(24,828)]),
  (3,4243782903826887200679414355512145,[(39,1),(23,2),(33,4),(32,4),(31,12),(30,24),(29,48),(28,96),(27,84),(34,276),(26,552),(25,1104),(24,828)]),
  (1,35,[(4,1),(31,2),(30,4),(29,8),(28,16),(27,14),(34,46),(26,92),(25,184),(24,138)]),
  (3,37,[(1,1),(18,2),(31,4),(30,8),(29,16),(28,32),(27,28),(34,92),(26,184),(25,368),(24,276)]),
  (1,1365672585637817423885571020824773,[(12,1),(1,1),(10,3),(31,6),(30,12),(29,24),(28,48),(27,42),(34,138),(26,276),(25,552),(24,414)]),
  (3,3341370220035430683197757069564139,[(37,1),(2,1),(31,3),(30,6),(29,12),(28,24),(27,21),(34,69),(26,138),(25,276),(24,207)]),
  (4,3373927159542991786521565976795828,[(31,1),(30,2),(29,4),(28,8),(27,7),(34,23),(26,46),(25,92),(24,69)]),
  (2,58,[(31,1),(30,2),(29,4),(28,8),(27,7),(34,23),(26,46),(25,92),(24,69)]),
  (1,4380498433497232334374030746426730,[(0,1),(9,1),(31,3),(30,6),(29,12),(28,24),(27,21),(34,69),(26,138),(25,276),(24,207)]),
  (2,1665400959665181662426800170813619,[(31,1),(30,2),(29,4),(28,8),(27,7),(34,23),(26,46),(25,92),(24,69)])]
noncomputable def j2Rows : List (Nat × Nat) := j2Orbs.map fun e => (runLen e.2.2 1, run j2Pool e.2.2 1 e.2.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j2_stabs : (j2Stabs.all fun p => stabCheck jTab (jReps.getD 2 eye) p.1 p.2) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j2_start0 : (j2Start0.all (startRow jTab ss 35 jReps 2)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j2_start1 : (j2Start1.all (startRow jTab ss 35 jReps 2)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j2_distinct : (bitmaps jHash 14 j2Rows).testBit 32768 = false := by decide +kernel

theorem j2_ok : (j2Orbs.all fun e => runOK e.2.2 1 && Nat.ble (runLen e.2.2 1) (2^14)) = true := by decide +kernel

theorem j2_match : j2Orbs.map (fun e => (e.1,e.2.1)) = (j2Start0 ++ j2Start1).map (fun e => (e.1,e.2.1)) := by decide +kernel

theorem j2_sums : (List.range 7).map (fun j => ((j2Orbs.filter fun e => Nat.beq e.1 j).map fun e => runLen e.2.2 1).sum) = [0,2783,7337,4807,253,0,0] := by decide +kernel

end JankoIntersection.Bin


namespace JankoIntersection.Bin

noncomputable def j3Stabs : List (Word × Word) := [([9,44,18,10,70,26],[21,81,47,25,56,41]),([2,42,36,66,56,80],[75,10,61,25,17,48])]
noncomputable def j3Mac : List (Nat × Nat) := [(0,0),(2,2),(0,0),(0,1),(4,0),(0,5),(0,0),(7,1),(0,3),(0,4),(7,6),(9,4),(0,1),(1,12),(0,3),(4,6),(0,14),(7,6),(19,0),(0,0),(0,0),(19,19)]
noncomputable def j3Pool : List Nat := expand j3Mac (j3Stabs.map fun p => chain jTab p.1 eye)
noncomputable def j3Start0 : List StartRow := [(3,157112436926860749944348833476508,[8,63,39,41,24],[1,49,39,6,77,44],[24]),
  (1,35,[51,78,46,39,77],[11,5,27,5,47,14],[]),
  (2,4055983476078687792040465756144154,[61,49,20,6,4],[70,61,81,19,30,65],[15]),
  (2,3468372952557347921166843837109779,[27,18,80,57,53],[80,39,6,48,3,75],[20]),
  (2,3280001353399071245281331898886338,[45,21,32,21,34],[35,16,22,79,8,70],[46]),
  (1,1734124657406329236381197687749900,[12,72,27,70,38],[17,21,43,4,62,78],[2]),
  (3,3235655510454775716078082198608451,[70,12,81,42,50],[70,79,9,35,30,44],[5]),
  (3,3476484852385852435646583470025582,[80,25,18,56,72],[10,74,52,19,8],[8]),
  (3,3138511255751674424130635817917641,[53,16,48,4,75],[11,67,33,0,48,61],[37,10]),
  (3,4243782903826887200679414355512145,[33,76,5,19,28],[10,45,28,36,46],[23])]
noncomputable def j3Start1 : List StartRow := [(1,4551241038172348204478150087343731,[78,15,58,18,47],[27,52,30,36,48,24],[15,59]),
  (3,3663780708464131698059432700536137,[28,52,7,18,20],[55,25,40,48,14,37],[3,7]),
  (4,3817966675955220042673222654003596,[56,46,8,31,61],[43,8,56,57,28,50],[42]),
  (3,2244616973847894175907486812778642,[39,19,71,46,37],[53,70,35,80,38,72],[2,37]),
  (1,3174869829333642463291983550483607,[37,43,48,61,36],[53,63,25,81,68,36],[35,5]),
  (4,1924542444105352543589462482316551,[72,33,73,37,67],[24,26,36,16,39,75],[12,56]),
  (6,4473562204385084400213986783466128,[35,74,77,21,10],[22,14,13,24,0,44],[78,11]),
  (4,2117789456119598461534074200872753,[55,74,43,40,29],[27,51,73,25,37,16],[2,31]),
  (3,5005522345660796463170175173077131,[2,30,73,29,57],[54,12,59,6,36,12],[6,28]),
  (3,3945783571181557118493327924117962,[16,6,12,54,23],[49,17,39,40,33,45],[59,11])]
noncomputable def j3Start2 : List StartRow := [(4,3590132951934703047036855042257029,[73,43,75,28,7],[65,71,78,47,15,68],[50,2,37]),
  (3,2918975733508312701964965308886286,[57,18,47,29,45],[46,2,16,61,1,64],[11]),
  (3,649706959572188643292163613631229,[39,44,12,62,66],[60,15,39,56,66,8],[55,71,2])]
noncomputable def j3Orbs : List (Nat × Nat × List (Nat × Nat)) := [(3,157112436926860749944348833476508,[(15,1),(13,2),(9,4),(5,8),(21,16),(7,32),(18,64),(16,128),(2,256),(1,256),(20,768),(0,768)]),
  (1,35,[(15,1),(13,2),(9,4),(5,8),(21,16),(7,32),(18,64),(16,128),(2,256),(1,256),(20,768),(0,768)]),
  (2,4055983476078687792040465756144154,[(15,1),(13,2),(9,4),(5,8),(21,16),(7,32),(18,64),(16,128),(2,256),(1,256),(20,768),(0,768),(22,2304)]),
  (2,3468372952557347921166843837109779,[(15,1),(13,2),(9,4),(5,8),(21,16),(7,32),(18,64),(2,128),(1,128),(20,384),(0,384)]),
  (2,3280001353399071245281331898886338,[(15,1),(13,2),(9,4),(5,8),(21,16),(7,32),(18,64),(16,128),(2,256),(1,256),(23,768)]),
  (1,1734124657406329236381197687749900,[(9,1),(5,2),(21,4),(7,8),(2,16),(1,16),(20,48),(0,48)]),
  (3,3235655510454775716078082198608451,[(15,1),(13,2),(9,4),(5,8),(21,16),(7,32),(2,64),(1,64),(20,192),(0,192),(22,576)]),
  (3,3476484852385852435646583470025582,[(15,1),(13,2),(9,4),(21,8),(16,16),(2,32),(1,32),(20,96),(0,96)]),
  (3,3138511255751674424130635817917641,[(15,1),(9,2),(5,4),(18,8),(16,16),(2,32),(1,32),(20,96),(0,96)]),
  (3,4243782903826887200679414355512145,[(15,1),(13,2),(5,4),(21,8),(18,16),(16,32),(2,64),(1,64),(20,192),(0,192)]),
  (1,4551241038172348204478150087343731,[(15,1),(9,2),(7,4),(18,8),(16,16),(2,32),(1,32),(20,96),(0,96)]),
  (3,3663780708464131698059432700536137,[(15,1),(13,2),(21,4),(7,8),(20,16),(0,16)]),
  (4,3817966675955220042673222654003596,[(15,1),(13,2),(9,4),(21,8),(16,16),(2,32),(1,32),(20,96),(0,96)]),
  (3,2244616973847894175907486812778642,[(13,1),(21,2),(2,4),(1,4),(20,12),(0,12)]),
  (1,3174869829333642463291983550483607,[(9,1),(5,2),(7,4),(2,8),(1,8),(20,24),(0,24)]),
  (4,1924542444105352543589462482316551,[(18,1),(16,2),(23,4)]),
  (6,4473562204385084400213986783466128,[(18,1),(2,2),(1,2)]),
  (4,2117789456119598461534074200872753,[(9,1),(7,2),(2,4),(1,4),(20,12),(0,12)]),
  (3,5005522345660796463170175173077131,[(18,1),(16,2),(2,4),(1,4),(23,12)]),
  (3,3945783571181557118493327924117962,[(18,1),(16,2),(2,4),(1,4)]),
  (4,3590132951934703047036855042257029,[(2,1),(1,1)]),
  (3,2918975733508312701964965308886286,[(18,1),(2,2),(1,2)]),
  (3,649706959572188643292163613631229,[])]
noncomputable def j3Rows : List (Nat × Nat) := j3Orbs.map fun e => (runLen e.2.2 1, run j3Pool e.2.2 1 e.2.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j3_stabs : (j3Stabs.all fun p => stabCheck jTab (jReps.getD 3 eye) p.1 p.2) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j3_start0 : (j3Start0.all (startRow jTab ss 35 jReps 3)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j3_start1 : (j3Start1.all (startRow jTab ss 35 jReps 3)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j3_start2 : (j3Start2.all (startRow jTab ss 35 jReps 3)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j3_distinct : (bitmaps jHash 14 j3Rows).testBit 32768 = false := by decide +kernel

theorem j3_ok : (j3Orbs.all fun e => runOK e.2.2 1 && Nat.ble (runLen e.2.2 1) (2^14)) = true := by decide +kernel

theorem j3_match : j3Orbs.map (fun e => (e.1,e.2.1)) = (j3Start0 ++ j3Start1 ++ j3Start2).map (fun e => (e.1,e.2.1)) := by decide +kernel

theorem j3_sums : (List.range 7).map (fun j => ((j3Orbs.filter fun e => Nat.beq e.1 j).map fun e => runLen e.2.2 1).sum) = [0,2808,7296,4735,335,0,6] := by decide +kernel

end JankoIntersection.Bin


namespace JankoIntersection.Bin

noncomputable def j4Stabs : List (Word × Word) := [([78,71,4,2,21,65],[14,9,66,54,30,12]),([10,49,55,67,40,50],[77,59,39,2,72,62])]
noncomputable def j4Mac : List (Nat × Nat) := [(0,0),(2,2),(2,0),(0,3),(0,3),(0,1),(2,1),(7,2),(0,5),(6,2),(0,2),(0,0),(13,4),(0,0),(0,0),(0,1),(4,14),(0,8),(19,1),(0,20),(21,4),(0,2),(16,4),(0,0),(14,19),(0,2),(0,23),(26,26),(14,14)]
noncomputable def j4Pool : List Nat := expand j4Mac (j4Stabs.map fun p => chain jTab p.1 eye)
noncomputable def j4Start0 : List StartRow := [(2,35,[22,32,24,81,71],[17,58,26,31,56,77],[]),
  (1,37,[43,71,14,63,44],[2,81,22,50,10,11],[71]),
  (1,1407864479678348210192580305474013,[71,65,38,18,31],[11,56,10,51,69,19],[23,63]),
  (3,3252447918489802387815963090139633,[8,31,28,49,2],[37,53,24,56,83,77],[38]),
  (3,964302598747208923020123628965071,[60,65,7,65,24],[5,38,67,36,3,36],[70,4]),
  (4,2713946485030515325285555057939823,[19,76,1,48,80],[45,12,55,3,52,36],[29]),
  (1,1902307889029675489092100226052240,[40,78,3,17,5],[15,30,64,44,29,59],[0]),
  (4,1691820391563705344561082007647998,[74,68,32,63,40],[52,54,25,49,8,74],[18,29]),
  (3,3879031060250743490483166537099148,[79,7,15,73,16],[33,7,33,59,76,63],[7,20]),
  (6,3961055840095609669264867965036846,[24,47,48,40,3],[60,21,1,5,69,26],[56,11])]
noncomputable def j4Start1 : List StartRow := [(4,3555303775937920594336691523501942,[9,43,45,60,19],[69,30,17,36,54,81],[4,14]),
  (3,486499937094546320660106780435525,[72,69,51,75,71],[80,25,40,75,35,3],[36,37]),
  (4,4473562204385084400213986783466128,[52,4,42,48,45],[82,31,13,50,3,29],[78,11]),
  (4,3945783571181557118493327924117962,[25,18,37,8,10],[20,40,22,64,30,15],[79,11]),
  (5,2918975733508312701964965308886286,[28,34,67,67,45],[61,39,59,72,27,68],[11]),
  (6,1683927439041608922222882004271569,[56,49,35,50],[82,23,64,41,36],[8,26]),
  (4,296503724695580170083879207723342,[31,19,2,56,20],[66,43,47,72,36,67],[73,42,26])]
noncomputable def j4Orbs : List (Nat × Nat × List (Nat × Nat)) := [(2,35,[(17,1),(9,2),(5,4),(2,8),(23,16),(22,32),(20,64),(18,128),(28,256),(1,256),(27,768),(25,1536),(29,3072)]),
  (1,37,[(9,1),(5,2),(2,4),(7,8),(23,16),(22,32),(28,64),(1,64),(27,192),(25,384),(15,768),(0,768)]),
  (1,1407864479678348210192580305474013,[(5,1),(13,2),(23,4),(20,8),(18,16),(28,32),(1,32),(15,96),(0,96)]),
  (3,3252447918489802387815963090139633,[(9,1),(5,2),(2,4),(13,8),(23,16),(22,32),(20,64),(18,128),(28,256),(1,256),(27,768),(15,1536),(0,1536)]),
  (3,964302598747208923020123628965071,[(17,1),(5,2),(2,4),(23,8),(22,16),(28,32),(1,32),(25,96),(15,192),(0,192)]),
  (4,2713946485030515325285555057939823,[(5,1),(13,2),(23,4),(20,8),(18,16),(28,32),(1,32),(15,96),(0,96)]),
  (1,1902307889029675489092100226052240,[(9,1),(5,2),(2,4),(23,8),(22,16),(28,32),(1,32),(27,96),(15,192),(0,192)]),
  (4,1691820391563705344561082007647998,[(23,1),(22,2),(28,4),(1,4),(25,12),(15,24),(0,24)]),
  (3,3879031060250743490483166537099148,[(5,1),(2,2),(13,4),(7,8),(27,16),(25,32),(29,64)]),
  (6,3961055840095609669264867965036846,[(23,1),(22,2),(25,4),(15,8),(0,8)]),
  (4,3555303775937920594336691523501942,[(2,1),(13,2),(28,4),(1,4),(27,12),(25,24)]),
  (3,486499937094546320660106780435525,[(5,1),(2,2),(28,4),(1,4),(27,12),(25,24)]),
  (4,4473562204385084400213986783466128,[(23,1),(22,2),(28,4),(1,4),(15,12),(0,12)]),
  (4,3945783571181557118493327924117962,[(23,1),(28,2),(1,2),(15,6),(0,6)]),
  (5,2918975733508312701964965308886286,[(23,1),(28,2),(1,2),(15,6),(0,6)]),
  (6,1683927439041608922222882004271569,[(28,1),(1,1)]),
  (4,296503724695580170083879207723342,[])]
noncomputable def j4Rows : List (Nat × Nat) := j4Orbs.map fun e => (runLen e.2.2 1, run j4Pool e.2.2 1 e.2.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j4_stabs : (j4Stabs.all fun p => stabCheck jTab (jReps.getD 4 eye) p.1 p.2) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j4_start0 : (j4Start0.all (startRow jTab ss 35 jReps 4)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j4_start1 : (j4Start1.all (startRow jTab ss 35 jReps 4)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j4_distinct : (bitmaps jHash 14 j4Rows).testBit 32768 = false := by decide +kernel

theorem j4_ok : (j4Orbs.all fun e => runOK e.2.2 1 && Nat.ble (runLen e.2.2 1) (2^14)) = true := by decide +kernel

theorem j4_match : j4Orbs.map (fun e => (e.1,e.2.1)) = (j4Start0 ++ j4Start1).map (fun e => (e.1,e.2.1)) := by decide +kernel

theorem j4_sums : (List.range 7).map (fun j => ((j4Orbs.filter fun e => Nat.beq e.1 j).map fun e => runLen e.2.2 1).sum) = [0,3168,6144,5360,463,18,27] := by decide +kernel

end JankoIntersection.Bin


namespace JankoIntersection.Bin

noncomputable def j5Stabs : List (Word × Word) := [([11,14,10,63,8,74],[11,14,10,63,8,74]),([32,29,23,43,10,5],[0,35,79,26,22,64])]
noncomputable def j5Mac : List (Nat × Nat) := [(0,0),(0,0),(2,0),(1,1),(1,0),(6,6),(0,0),(8,0),(1,1),(1,0),(9,1),(0,0),(0,0),(12,10),(8,3),(10,2),(0,16),(12,0),(0,18),(5,9),(0,11),(6,6),(0,7),(18,0),(0,24),(15,2),(0,27),(22,0),(0,28),(3,20),(0,0),(26,0),(0,32),(23,2),(0,35),(25,2),(0,37),(27,2),(0,39),(29,2),(0,41),(20,20),(42,42),(0,0),(29,29)]
noncomputable def j5Pool : List Nat := expand j5Mac (j5Stabs.map fun p => chain jTab p.1 eye)
noncomputable def j5Start0 : List StartRow := [(5,1684852578123121073323278661437528,[9,56,3,10,22],[10,39,12,76,66,49],[79]),
  (1,193443122601888563318990419129495,[43,65,10,41,37],[24,38,36,51,57],[54]),
  (4,5160948407259011518828491077839346,[7,25,70,35,80],[1,16,18,47,50,22],[19]),
  (6,4921553089230116653601934417060024,[65,60,18,23,73],[53,13,60,22,1,65],[63]),
  (5,3898419430855733806374889774258621,[45,59,38,59,74],[33,42,26,45,77,42],[39]),
  (5,1665400959665181662426800170813619,[72,73,41,21,63],[10,3,53,21,70,82],[52]),
  (0,35,[],[],[])]
noncomputable def j5Orbs : List (Nat × Nat × List (Nat × Nat)) := [(5,1684852578123121073323278661437528,[(24,1),(3,1)]),
  (1,193443122601888563318990419129495,[(28,1),(26,2),(14,4),(12,8),(10,16),(8,32),(6,64),(4,128),(24,256),(3,256),(31,768),(45,1536),(2,3072),(1,4608)]),
  (4,5160948407259011518828491077839346,[(32,1),(14,2),(12,4),(10,8),(8,16),(16,32),(24,64),(3,64),(45,192),(2,384),(1,576),(30,1344),(0,1344)]),
  (6,4921553089230116653601934417060024,[(14,1),(12,2),(24,4),(3,4),(45,12),(2,24),(1,36)]),
  (5,3898419430855733806374889774258621,[(14,1),(12,2),(20,4),(18,8),(31,16),(45,32),(2,64),(1,96)]),
  (5,1665400959665181662426800170813619,[(12,1),(20,2),(24,4),(3,4),(45,12),(2,24),(1,36)]),
  (0,35,[])]
noncomputable def j5Rows : List (Nat × Nat) := j5Orbs.map fun e => (runLen e.2.2 1, run j5Pool e.2.2 1 e.2.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j5_stabs : (j5Stabs.all fun p => stabCheck jTab (jReps.getD 5 eye) p.1 p.2) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j5_start0 : (j5Start0.all (startRow jTab ss 35 jReps 5)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j5_distinct : (bitmaps jHash 14 j5Rows).testBit 32768 = false := by decide +kernel

theorem j5_ok : (j5Orbs.all fun e => runOK e.2.2 1 && Nat.ble (runLen e.2.2 1) (2^14)) = true := by decide +kernel

theorem j5_match : j5Orbs.map (fun e => (e.1,e.2.1)) = (j5Start0).map (fun e => (e.1,e.2.1)) := by decide +kernel

theorem j5_sums : (List.range 7).map (fun j => ((j5Orbs.filter fun e => Nat.beq e.1 j).map fun e => runLen e.2.2 1).sum) = [1,10752,0,0,4032,311,84] := by decide +kernel

end JankoIntersection.Bin


namespace JankoIntersection.Bin

noncomputable def j6Stabs : List (Word × Word) := [([21,18,25,48,61,80],[63,7,71,67,36,82]),([31,39,52,20,17,11],[29,58,14,36,7,80])]
noncomputable def j6Mac : List (Nat × Nat) := [(0,0),(1,0),(1,1),(0,0),(2,0),(6,6),(7,0),(1,1),(0,0),(2,0),(5,10),(10,1),(0,0),(0,0),(1,0),(13,16),(14,2),(11,9),(11,5),(3,3),(15,5),(0,21),(12,7),(0,24),(19,0),(0,25),(16,2),(0,28),(23,2),(0,29),(25,12),(0,31),(27,0),(0,33),(24,2),(30,1),(0,36),(27,3),(0,39),(13,5),(0,0),(38,38),(25,25),(23,23),(0,37),(16,16),(36,35),(46,39),(37,14),(22,37),(2,9),(18,42),(15,18),(31,41),(20,30),(19,8),(6,11),(9,38),(4,49),(23,4),(8,27),(20,14),(47,30),(11,19),(55,25),(5,1),(47,38),(0,21),(56,33),(43,1),(38,46),(65,26),(49,49),(34,74),(18,65),(16,52),(13,8),(0,73),(61,8),(26,41),(11,4),(10,15),(33,7),(11,3),(1,6),(4,3)]
noncomputable def j6Pool : List Nat := expand j6Mac (j6Stabs.map fun p => chain jTab p.1 eye)
noncomputable def j6Start0 : List StartRow := [(3,35,[83,24,70,39,31],[67,7,55,40,68,72],[]),
  (4,1177114252592040809874865936569354,[32,32,14,70,33],[7,42,41,79,3,20],[4]),
  (4,720151599832168275023127993415439,[29,32,0,54,69],[50,59,69,1,63,83],[24,39]),
  (6,1190308709877658593024639901440691,[18,27,62,17,12],[1,33,3,24,56,10],[65,12]),
  (5,5033197466856795946958240689079141,[70,47,0,22,16],[53,25,27,19,44],[66,20]),
  (6,5019116305439512178234584809087434,[24,82,13,47,39],[38,51,57,0,4],[43,47])]
noncomputable def j6Orbs : List (Nat × Nat × List (Nat × Nat)) := [(3,35,[(45,1),(71,2),(64,4),(62,8),(60,16),(58,32),(56,64),(68,128),(83,256),(44,256),(69,768),(43,768),(34,2304),(63,4608),(53,2304)]),
  (4,1177114252592040809874865936569354,[(71,1),(64,2),(62,4),(60,8),(68,16),(52,32),(83,64),(44,64),(66,192),(42,192),(28,384),(73,960),(72,960)]),
  (4,720151599832168275023127993415439,[(71,1),(62,2),(58,4),(83,8),(44,8),(25,24),(35,48),(76,96),(69,96),(29,72)]),
  (6,1190308709877658593024639901440691,[(71,1),(64,2),(68,4),(83,8),(44,8),(69,24),(43,24),(79,48),(87,120),(24,120)]),
  (5,5033197466856795946958240689079141,[(69,1),(43,1),(0,3),(2,6),(13,12),(21,12),(1,3),(7,4),(6,1),(12,1)]),
  (6,5019116305439512178234584809087434,[(38,1),(66,2),(73,4),(72,4),(28,3)])]
noncomputable def j6Rows : List (Nat × Nat) := j6Orbs.map fun e => (runLen e.2.2 1, run j6Pool e.2.2 1 e.2.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j6_stabs : (j6Stabs.all fun p => stabCheck jTab (jReps.getD 6 eye) p.1 p.2) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j6_start0 : (j6Start0.all (startRow jTab ss 35 jReps 6)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
noncomputable def j6_distinct : (bitmaps jHash 14 j6Rows).testBit 32768 = false := by decide +kernel

theorem j6_ok : (j6Orbs.all fun e => runOK e.2.2 1 && Nat.ble (runLen e.2.2 1) (2^14)) = true := by decide +kernel

theorem j6_match : j6Orbs.map (fun e => (e.1,e.2.1)) = (j6Start0).map (fun e => (e.1,e.2.1)) := by decide +kernel

theorem j6_sums : (List.range 7).map (fun j => ((j6Orbs.filter fun e => Nat.beq e.1 j).map fun e => runLen e.2.2 1).sum) = [0,0,0,11520,3240,45,375] := by decide +kernel

end JankoIntersection.Bin


namespace JankoIntersection.Bin.X3

open Matrix Subgroup

theorem emb_sq : (emb.all fun e => Nat.beq (mm e e) eye) = true := by decide +kernel

theorem gP_ok : OK gP := by
  intro a ha
  simp only [gP, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  exacts [pa_unit, pb_unit]

theorem gH_ok : OK gH := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · simp only [gK, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    exacts [pa_unit, pb_unit, xx_unit]
  · exact unit_of_inv a a (Nat.eq_of_beq_eq_true (List.all_eq_true.mp emb_sq a h))

theorem jTab_in : InH (grp gH) jTab := expand_inH _ _ fun a ha => ⟨gH_ok a ha, isGen ha⟩

theorem kTab_in : InH (grp gP) kTab := expand_inH _ _ fun a ha => ⟨gP_ok a ha, isGen ha⟩

theorem ss_mm : mm ss ss = eye := by decide +kernel

theorem uu_mm : mm uu uu = eye := by decide +kernel

theorem ss_sq : readU ss * readU ss = 1 := by
  rw [← read_mul ss_unit ss_unit, ss_mm, read_eye]

theorem uu_unit : IsUnit (mat uu) := unit_of_inv uu uu uu_mm

theorem uu_sq : readU uu * readU uu = 1 := by
  rw [← read_mul uu_unit uu_unit, uu_mm, read_eye]

/-- A start equation makes the source representative an element of the big group. -/
theorem start_unit {H J : Subgroup GL112} {T : List Nat} (hT : InH H T) (hHJ : H ≤ J)
    {s w : Nat} {R : List Nat} {i : Nat} {e : StartRow} (h : startRow T s w R i e = true)
    (us : IsUnit (mat s)) (sJ : readU s ∈ J)
    (hj : IsUnit (mat (R.getD e.1 eye)) ∧ readU (R.getD e.1 eye) ∈ J) :
    IsUnit (mat (R.getD i eye)) ∧ readU (R.getD i eye) ∈ J := by
  rw [startRow, Bool.and_eq_true] at h
  have he := Nat.eq_of_beq_eq_true h.2
  obtain ⟨h1,g1,m1,e1⟩ := chain_spec hT e.2.2.2.2 eye eye_unit
  rw [read_eye, mul_one] at e1
  have h2 : IsUnit (mat (mm s (chain T e.2.2.2.2 eye))) := by rw [mm_spec]; exact us.mul h1
  obtain ⟨h3,g2,m2,e2⟩ := chain_spec hT e.2.2.2.1 _ h2
  have h4 : IsUnit (mat (mm (R.getD e.1 eye)
      (chain T e.2.2.2.1 (mm s (chain T e.2.2.2.2 eye))))) := by
    rw [mm_spec]; exact hj.1.mul h3
  obtain ⟨h5,g3,m3,e3⟩ := chain_spec hT e.2.2.1 _ h4
  rw [he] at h5 e3
  refine ⟨h5, ?_⟩
  rw [e3, read_mul hj.1 h3, e2, read_mul us h1, e1]
  exact J.mul_mem (hHJ m3) (J.mul_mem hj.2 (J.mul_mem (hHJ m2) (J.mul_mem sJ (hHJ m1))))

theorem gH_le : grp gH ≤ grp gJ := by
  rw [grp_le]
  exact fun a ha => isGen (List.mem_append_left _ ha)

theorem ss_in : readU ss ∈ grp gJ := isGen (List.mem_append_right _ (List.mem_singleton.mpr rfl))

theorem kReps_unit (i : Nat) : IsUnit (mat (kReps.getD i eye)) := by
  have h := get_mem kReps i
  generalize kReps.getD i eye = a at h ⊢
  rcases h with h | h
  · simp only [kReps, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> rw [h] <;> try simp only [mm_spec, eye_spec]
    · exact isUnit_one
    · exact uu_unit
    · exact uu_unit.mul (pa_unit.mul uu_unit)
    · exact uu_unit.mul (pa_unit.mul (uu_unit.mul (pb_unit.mul uu_unit)))
  · rw [h]; exact eye_unit

theorem jr1_ok : IsUnit (mat jr1) ∧ readU jr1 ∈ grp gJ :=
  start_unit (R := jReps) (i := 1) jTab_in gH_le
    (List.all_eq_true.mp j1_start1 _ (List.get_mem j1Start1 ⟨8, by decide⟩)) ss_unit ss_in
    ⟨ss_unit, ss_in⟩

theorem jr2_ok : IsUnit (mat jr2) ∧ readU jr2 ∈ grp gJ :=
  start_unit (R := jReps) (i := 2) jTab_in gH_le
    (List.all_eq_true.mp j2_start0 _ (List.get_mem j2Start0 ⟨5, by decide⟩)) ss_unit ss_in
    jr1_ok

theorem jr3_ok : IsUnit (mat jr3) ∧ readU jr3 ∈ grp gJ :=
  start_unit (R := jReps) (i := 3) jTab_in gH_le
    (List.all_eq_true.mp j3_start0 _ (List.get_mem j3Start0 ⟨1, by decide⟩)) ss_unit ss_in
    jr1_ok

theorem jr4_ok : IsUnit (mat jr4) ∧ readU jr4 ∈ grp gJ :=
  start_unit (R := jReps) (i := 4) jTab_in gH_le
    (List.all_eq_true.mp j4_start1 _ (List.get_mem j4Start1 ⟨4, by decide⟩)) ss_unit ss_in
    ⟨ss_unit, ss_in⟩

theorem jr6_ok : IsUnit (mat jr6) ∧ readU jr6 ∈ grp gJ :=
  start_unit (R := jReps) (i := 6) jTab_in gH_le
    (List.all_eq_true.mp j6_start0 _ (List.get_mem j6Start0 ⟨4, by decide⟩)) ss_unit ss_in
    ⟨ss_unit, ss_in⟩

theorem jReps_ok (i : Nat) : IsUnit (mat (jReps.getD i eye)) ∧ readU (jReps.getD i eye) ∈ grp gJ := by
  have h := get_mem jReps i
  generalize jReps.getD i eye = a at h ⊢
  have he : IsUnit (mat eye) ∧ readU eye ∈ grp gJ :=
    ⟨eye_unit, by rw [read_eye]; exact one_mem _⟩
  rcases h with h | h
  · simp only [jReps, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h <;> rw [h]
    exacts [he, jr1_ok, jr2_ok, jr3_ok, jr4_ok, ⟨ss_unit, ss_in⟩, jr6_ok]
  · rw [h]; exact he

theorem krow1 (B : Subgroup GL112)
    (fixes : ∀ b ∈ B, vec 1684852578123121073323278661437562 ᵥ* ((b⁻¹ : GL112) : Mat) = vec 1684852578123121073323278661437562) :
    Transition (grp gP) B (readU uu) (fun j : Fin 4 => readU (kReps.getD j.val eye))
      kTable 1 30 := by
  have h := row_transition B kTab_in uu_unit uu_sq (w := 1684852578123121073323278661437562) (by decide) fixes
    (R := kReps) (kReps_unit) kTable 1 k1Stabs k1Mac k1Orbs k1Start0
    k1_stabs k1_start0 k1_match kHash 5 k1_distinct k1_ok
    (k1_sums.trans (by decide +kernel)) (by decide +kernel)
  rwa [show (∑ j, kTable 1 j) = 30 by decide +kernel] at h

theorem krow2 (B : Subgroup GL112)
    (fixes : ∀ b ∈ B, vec 1684852578123121073323278661437562 ᵥ* ((b⁻¹ : GL112) : Mat) = vec 1684852578123121073323278661437562) :
    Transition (grp gP) B (readU uu) (fun j : Fin 4 => readU (kReps.getD j.val eye))
      kTable 2 30 := by
  have h := row_transition B kTab_in uu_unit uu_sq (w := 1684852578123121073323278661437562) (by decide) fixes
    (R := kReps) (kReps_unit) kTable 2 k2Stabs k2Mac k2Orbs k2Start0
    k2_stabs k2_start0 k2_match kHash 5 k2_distinct k2_ok
    (k2_sums.trans (by decide +kernel)) (by decide +kernel)
  rwa [show (∑ j, kTable 2 j) = 30 by decide +kernel] at h

theorem krow3 (B : Subgroup GL112)
    (fixes : ∀ b ∈ B, vec 1684852578123121073323278661437562 ᵥ* ((b⁻¹ : GL112) : Mat) = vec 1684852578123121073323278661437562) :
    Transition (grp gP) B (readU uu) (fun j : Fin 4 => readU (kReps.getD j.val eye))
      kTable 3 30 := by
  have h := row_transition B kTab_in uu_unit uu_sq (w := 1684852578123121073323278661437562) (by decide) fixes
    (R := kReps) (kReps_unit) kTable 3 k3Stabs k3Mac k3Orbs k3Start0
    k3_stabs k3_start0 k3_match kHash 5 k3_distinct k3_ok
    (k3_sums.trans (by decide +kernel)) (by decide +kernel)
  rwa [show (∑ j, kTable 3 j) = 30 by decide +kernel] at h

theorem jrow1 (B : Subgroup GL112)
    (fixes : ∀ b ∈ B, vec 35 ᵥ* ((b⁻¹ : GL112) : Mat) = vec 35) :
    Transition (grp gH) B (readU ss) (fun j : Fin 7 => readU (jReps.getD j.val eye))
      jTable 1 15180 := by
  have h := row_transition B jTab_in ss_unit ss_sq (w := 35) (by decide) fixes
    (R := jReps) (fun i => (jReps_ok i).1) jTable 1 j1Stabs j1Mac j1Orbs (j1Start0 ++ j1Start1)
    j1_stabs (by rw [List.all_append, Bool.and_eq_true]; exact ⟨j1_start0,j1_start1⟩) j1_match jHash 14 j1_distinct j1_ok
    (j1_sums.trans (by decide +kernel)) (by decide +kernel)
  rwa [show (∑ j, jTable 1 j) = 15180 by decide +kernel] at h

theorem jrow2 (B : Subgroup GL112)
    (fixes : ∀ b ∈ B, vec 35 ᵥ* ((b⁻¹ : GL112) : Mat) = vec 35) :
    Transition (grp gH) B (readU ss) (fun j : Fin 7 => readU (jReps.getD j.val eye))
      jTable 2 15180 := by
  have h := row_transition B jTab_in ss_unit ss_sq (w := 35) (by decide) fixes
    (R := jReps) (fun i => (jReps_ok i).1) jTable 2 j2Stabs j2Mac j2Orbs (j2Start0 ++ j2Start1)
    j2_stabs (by rw [List.all_append, Bool.and_eq_true]; exact ⟨j2_start0,j2_start1⟩) j2_match jHash 14 j2_distinct j2_ok
    (j2_sums.trans (by decide +kernel)) (by decide +kernel)
  rwa [show (∑ j, jTable 2 j) = 15180 by decide +kernel] at h

theorem jrow3 (B : Subgroup GL112)
    (fixes : ∀ b ∈ B, vec 35 ᵥ* ((b⁻¹ : GL112) : Mat) = vec 35) :
    Transition (grp gH) B (readU ss) (fun j : Fin 7 => readU (jReps.getD j.val eye))
      jTable 3 15180 := by
  have h := row_transition B jTab_in ss_unit ss_sq (w := 35) (by decide) fixes
    (R := jReps) (fun i => (jReps_ok i).1) jTable 3 j3Stabs j3Mac j3Orbs (j3Start0 ++ j3Start1 ++ j3Start2)
    j3_stabs (by rw [List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]; exact ⟨⟨j3_start0,j3_start1⟩,j3_start2⟩) j3_match jHash 14 j3_distinct j3_ok
    (j3_sums.trans (by decide +kernel)) (by decide +kernel)
  rwa [show (∑ j, jTable 3 j) = 15180 by decide +kernel] at h

theorem jrow4 (B : Subgroup GL112)
    (fixes : ∀ b ∈ B, vec 35 ᵥ* ((b⁻¹ : GL112) : Mat) = vec 35) :
    Transition (grp gH) B (readU ss) (fun j : Fin 7 => readU (jReps.getD j.val eye))
      jTable 4 15180 := by
  have h := row_transition B jTab_in ss_unit ss_sq (w := 35) (by decide) fixes
    (R := jReps) (fun i => (jReps_ok i).1) jTable 4 j4Stabs j4Mac j4Orbs (j4Start0 ++ j4Start1)
    j4_stabs (by rw [List.all_append, Bool.and_eq_true]; exact ⟨j4_start0,j4_start1⟩) j4_match jHash 14 j4_distinct j4_ok
    (j4_sums.trans (by decide +kernel)) (by decide +kernel)
  rwa [show (∑ j, jTable 4 j) = 15180 by decide +kernel] at h

theorem jrow5 (B : Subgroup GL112)
    (fixes : ∀ b ∈ B, vec 35 ᵥ* ((b⁻¹ : GL112) : Mat) = vec 35) :
    Transition (grp gH) B (readU ss) (fun j : Fin 7 => readU (jReps.getD j.val eye))
      jTable 5 15180 := by
  have h := row_transition B jTab_in ss_unit ss_sq (w := 35) (by decide) fixes
    (R := jReps) (fun i => (jReps_ok i).1) jTable 5 j5Stabs j5Mac j5Orbs j5Start0
    j5_stabs j5_start0 j5_match jHash 14 j5_distinct j5_ok
    (j5_sums.trans (by decide +kernel)) (by decide +kernel)
  rwa [show (∑ j, jTable 5 j) = 15180 by decide +kernel] at h

theorem jrow6 (B : Subgroup GL112)
    (fixes : ∀ b ∈ B, vec 35 ᵥ* ((b⁻¹ : GL112) : Mat) = vec 35) :
    Transition (grp gH) B (readU ss) (fun j : Fin 7 => readU (jReps.getD j.val eye))
      jTable 6 15180 := by
  have h := row_transition B jTab_in ss_unit ss_sq (w := 35) (by decide) fixes
    (R := jReps) (fun i => (jReps_ok i).1) jTable 6 j6Stabs j6Mac j6Orbs j6Start0
    j6_stabs j6_start0 j6_match jHash 14 j6_distinct j6_ok
    (j6_sums.trans (by decide +kernel)) (by decide +kernel)
  rwa [show (∑ j, jTable 6 j) = 15180 by decide +kernel] at h

end JankoIntersection.Bin.X3


namespace JankoIntersection.Bin

open Subgroup Matrix

/-- If `s b⁻¹ s⁻¹` fixes basis row `i` then `b⁻¹` fixes row `i` of `s`. -/
theorem fixes_row {i : Fin 112} {s b : GL112} (h : RowFix i (s * b⁻¹ * s⁻¹)) :
    (s : Mat).row i ᵥ* ((b⁻¹ : GL112) : Mat) = (s : Mat).row i := by
  have e : ((s * b⁻¹ : GL112) : Mat) = ((s * b⁻¹ * s⁻¹ : GL112) : Mat) * (s : Mat) := by
    rw [← Units.val_mul, inv_mul_cancel_right]
  calc (s : Mat).row i ᵥ* ((b⁻¹ : GL112) : Mat) = ((s * b⁻¹ : GL112) : Mat).row i := by
        rw [Units.val_mul, row_mul]
    _ = _ := by rw [e, row_mul, show ((s * b⁻¹ * s⁻¹ : GL112) : Mat).row i = (1 : Mat).row i from h,
        ← row_mul, one_mul]

theorem uuD : ∀ g ∈ grp level2, readU uu * g * (readU uu)⁻¹ ∈ grp level2 :=
  X1.conj_closed lvlOK2 X3.uu_unit [[0,0,0,1,1,1,0,0,1,1,1,0,0,1,1,1],[1]] (by decide +kernel)

theorem uu_inv : (readU uu)⁻¹ = readU uu := by
  rw [inv_eq_iff_mul_eq_one]; exact X3.uu_sq

theorem ss_inv' : (readU ss)⁻¹ = readU ss := by
  rw [inv_eq_iff_mul_eq_one]; exact X3.ss_sq

theorem ttK : readU tt ∈ grp gK := X1.PleK X1.ttP

theorem uuK : readU uu ∈ grp gK := by
  rw [uu, read_mul xx_unit tt_unit]
  exact (grp gK).mul_mem X1.xxK ttK

theorem K_gen : grp gK = Subgroup.closure (insert (readU uu) (grp gP : Set GL112)) := by
  have hP : grp gP ≤ Subgroup.closure (insert (readU uu) (grp gP : Set GL112)) :=
    fun _ h => subset_closure (Or.inr h)
  have hu : readU uu ∈ Subgroup.closure (insert (readU uu) (grp gP : Set GL112)) :=
    subset_closure (Or.inl rfl)
  apply le_antisymm
  · rw [grp_le]
    intro a ha
    simp only [gK, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact hP (isGen (by simp [gP]))
    · exact hP (isGen (by simp [gP]))
    · have hx : readU xx = readU uu * (readU tt)⁻¹ := by
        rw [uu, read_mul xx_unit tt_unit, mul_inv_cancel_right]
      rw [hx]
      exact mul_mem hu (inv_mem (hP X1.ttP))
  · rw [closure_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with h | h
    · rw [h]; exact uuK
    · exact X1.PleK h

theorem kReps_mem (i : Nat) : readU (kReps.getD i eye) ∈ grp gK := by
  have pK : readU pa ∈ grp gK := isGen (by simp [gK])
  have qK : readU pb ∈ grp gK := isGen (by simp [gK])
  have u1 := X3.uu_unit
  have a2 : IsUnit (mat (mm pa uu)) := by rw [mm_spec]; exact pa_unit.mul u1
  have b2 : IsUnit (mat (mm pb uu)) := by rw [mm_spec]; exact pb_unit.mul u1
  have b3 : IsUnit (mat (mm uu (mm pb uu))) := by rw [mm_spec]; exact u1.mul b2
  have b4 : IsUnit (mat (mm pa (mm uu (mm pb uu)))) := by rw [mm_spec]; exact pa_unit.mul b3
  have he : readU eye ∈ grp gK := by rw [read_eye]; exact one_mem _
  rcases get_mem kReps i with h | h
  · generalize kReps.getD i eye = a at h ⊢
    simp only [kReps, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> rw [h]
    · exact he
    · exact uuK
    · rw [read_mul u1 a2, read_mul pa_unit u1]
      exact mul_mem uuK (mul_mem pK uuK)
    · rw [read_mul u1 b4, read_mul pa_unit b3, read_mul u1 b2, read_mul pb_unit u1]
      exact mul_mem uuK (mul_mem pK (mul_mem uuK (mul_mem qK uuK)))
  · rw [h]; exact he

theorem kRoots : ∀ i : Fin 4, i ≠ 0 →
    atRow (0 : Fin 112).val (kReps.getD i.val eye) ≠ atRow (0 : Fin 112).val eye := by
  decide +kernel

theorem jRoots : ∀ i : Fin 7, i ≠ 0 →
    atRow (5 : Fin 112).val (jReps.getD i.val eye) ≠ atRow (5 : Fin 112).val eye := by
  decide +kernel

theorem P_row0 : ∀ g ∈ grp gP, RowFix 0 g := grp_fix X3.gP_ok 0 (by decide +kernel)

theorem H_row5 : ∀ g ∈ grp gH, RowFix 5 g := grp_fix X3.gH_ok 5 (by decide +kernel)

/-- A representative moving the base row lies outside the smaller group. -/
theorem outside {A : Subgroup GL112} {i : Fin 112} (hA : ∀ g ∈ A, RowFix i g) {a : Nat}
    (ua : IsUnit (mat a)) (h : atRow i.val a ≠ atRow i.val eye) : readU a ∉ A := by
  intro ha
  apply h
  apply atRow_inj
  rw [eye_spec, ← valid ua]
  exact hA _ ha

theorem uu_row : (vec 1684852578123121073323278661437562 : Fin 112 → ZMod 2) =
    (readU uu : Mat).row 0 := by
  rw [valid X3.uu_unit, ← atRow_eq]
  exact congrArg vec (show 1684852578123121073323278661437562 = atRow (0 : Fin 112).val uu by decide +kernel)

theorem ss_row : (vec 35 : Fin 112 → ZMod 2) = (readU ss : Mat).row 5 := by
  rw [valid ss_unit, ← atRow_eq]
  exact congrArg vec (show 35 = atRow (5 : Fin 112).val ss by decide +kernel)

theorem kOne : readU (kReps.getD (1 : Fin 4).val eye) = readU uu :=
  congrArg readU (show kReps.getD (1 : Fin 4).val eye = uu by decide +kernel)

theorem K_dc : Nat.card ↥(grp gK) = 244823040 ∧ MaxBetween (grp gP) (grp gK) := by
  have cP : Nat.card ↥(grp gP) = 322560 := card_P
  have fixes : ∀ b ∈ grp level2, vec 1684852578123121073323278661437562 ᵥ* ((b⁻¹ : GL112) : Mat) =
      vec 1684852578123121073323278661437562 := by
    intro b hb
    rw [uu_row]
    exact fixes_row (P_row0 _ (X1.DleP (uuD _ (inv_mem hb))))
  have h := dc_maximal (grp gP) (grp gK) (grp level2) (readU uu)
    (fun j : Fin 4 => readU (kReps.getD j.val eye)) kWeight kTable K_gen uu_inv
    (fun i => kReps_mem i.val) 0 1 read_eye kOne
    (fun i => ⟨fun hi => by
        by_contra hne
        exact outside P_row0 (X3.kReps_unit i.val) (kRoots i hne) hi,
      fun hi => by subst hi; show readU eye ∈ _; rw [read_eye]; exact one_mem _⟩)
    kTest.2.2.2.1 kTest.2.2.2.2 (n := 30) (by decide) kTest.2.1 kTest.1 X1.DleP
    (fun b => ⟨⟨_, X1.DleP (uuD _ b.property)⟩, by
      show b.val * readU uu = readU uu * (readU uu * b.val * (readU uu)⁻¹)
      rw [← mul_assoc, ← mul_assoc, X3.uu_sq, one_mul, uu_inv]⟩)
    (by have := card_D; omega) (by
      intro i hi
      fin_cases i
      · exact absurd rfl hi
      · exact X3.krow1 _ fixes
      · exact X3.krow2 _ fixes
      · exact X3.krow3 _ fixes)
  rw [cP, kTest.2.2.1] at h
  exact ⟨h.1.trans (by norm_num), h.2⟩

theorem K_is_simple : IsSimpleGroup ↥(grp gK) := X1.K_simple K_dc.1 K_dc.2

theorem H_card : Nat.card ↥(grp gH) = 501397585920 := X2.card_H K_is_simple K_dc.1

theorem J_dc : Nat.card ↥(grp gJ) = 86775571046077562880 ∧ MaxBetween (grp gH) (grp gJ) := by
  obtain ⟨B,hB,hd,hc⟩ := X2.index_bound K_is_simple K_dc.1
  have fixes : ∀ b ∈ B, vec 35 ᵥ* ((b⁻¹ : GL112) : Mat) = vec 35 := by
    intro b hb
    rw [ss_row]
    apply fixes_row
    apply H_row5
    obtain ⟨h,hh⟩ := hd ⟨b⁻¹, B.inv_mem hb⟩
    have hh' : b⁻¹ * readU ss = readU ss * h.val := hh
    rw [mul_assoc, ss_inv', hh', ← mul_assoc, X3.ss_sq, one_mul]
    exact h.property
  have h := dc_maximal (grp gH) (grp gJ) B (readU ss)
    (fun j : Fin 7 => readU (jReps.getD j.val eye)) jWeight jTable X2.J_gen ss_inv'
    (fun i => (X3.jReps_ok i.val).2) 0 5 read_eye rfl
    (fun i => ⟨fun hi => by
        by_contra hne
        exact outside H_row5 (X3.jReps_ok i.val).1 (jRoots i hne) hi,
      fun hi => by subst hi; show readU eye ∈ _; rw [read_eye]; exact one_mem _⟩)
    jTest.2.2.2.1 jTest.2.2.2.2 (n := 15180) (by decide) jTest.2.1 jTest.1 hB hd
    (by rw [H_card]; exact hc) (by
      intro i hi
      fin_cases i
      · exact absurd rfl hi
      · exact X3.jrow1 _ fixes
      · exact X3.jrow2 _ fixes
      · exact X3.jrow3 _ fixes
      · exact X3.jrow4 _ fixes
      · exact X3.jrow5 _ fixes
      · exact X3.jrow6 _ fixes)
  rw [H_card, jTest.2.2.1] at h
  exact ⟨h.1.trans (by norm_num), h.2⟩

theorem answer : type_of% @OMA.S_mo_501491.main :=
  X1.final_assembly ⟨X2.J_simple K_is_simple H_card J_dc.1 J_dc.2, J_dc.1⟩ ⟨K_is_simple, K_dc.1⟩

end JankoIntersection.Bin

theorem OMA.solution : type_of% @OMA.S_mo_501491.main := JankoIntersection.Bin.answer

