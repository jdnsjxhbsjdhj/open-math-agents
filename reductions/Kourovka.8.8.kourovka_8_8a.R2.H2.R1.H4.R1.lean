import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1

open Monoid.Coprod

private def TF (G : Type) [Group G] : Prop :=
  ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1

private def Exp {G : Type} [Group G] (g u : G) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧
    (u * g ^ n * u⁻¹ = g ^ n ∨ u * g ^ n * u⁻¹ = (g ^ n)⁻¹)

private def Suit {G : Type} [Group G] (H P : Subgroup G) : Prop :=
  ∃ x ∈ P, ∃ y ∈ P,
    (∀ m : ℤ, m ≠ 0 → ∀ h ∈ H, ¬ IsConj (x ^ m) h) ∧
    (∀ n : ℤ, n ≠ 0 → ∀ h ∈ H, ¬ IsConj (y ^ n) h) ∧
    (∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ¬ IsConj (x ^ m) (y ^ n)) ∧
    ∀ u, Exp x u → Exp y u → u = 1

private def word {W A : Type} [Group W] (letter : A → W) (l : List (A × Bool)) : W :=
  (l.map fun (s, b) => cond b (letter s) (letter s)⁻¹).prod

private def area {W G A : Type} [Group W] [Group G] (p : W →* G) (letter : A → W) : Prop :=
  ∃ (R : Set W) (C : ℕ), Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
    ∀ l : List (A × Bool), p (word letter l) = 1 →
      ∃ L : List (W × W), L.length ≤ C * l.length ∧
        (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧
        word letter l = (L.map fun (u, r) => u * r * u⁻¹).prod

private abbrev W (m : ℕ) {G : Type} [Group G] (H : Subgroup G) :=
  Monoid.Coprod (FreeGroup (Fin m)) H

private def baseLetter (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (s : Fin m ⊕ H) : W m H :=
  s.elim (fun i => inl (FreeGroup.of i)) inr

private def RH {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∃ (m : ℕ) (X : Fin m → G),
    area (lift (FreeGroup.lift X) H.subtype) (baseLetter m H)

private abbrev W₂ (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (x : G) :=
  Monoid.Coprod (W m H) (Subgroup.zpowers x)

private abbrev W₃ (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (x y : G) :=
  Monoid.Coprod (W₂ m H x) (Subgroup.zpowers y)

private def tripleLetter (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (x y : G)
    (s : ((Fin m ⊕ H) ⊕ Subgroup.zpowers x) ⊕ Subgroup.zpowers y) : W₃ m H x y :=
  s.elim (fun z => inl (z.elim (fun a => inl (baseLetter m H a)) inr)) inr

private def RH₃ {G : Type} [Group G] (H : Subgroup G) (x y : G) : Prop :=
  ∃ (m : ℕ) (X : Fin m → G),
    area (lift (lift (lift (FreeGroup.lift X) H.subtype) (Subgroup.zpowers x).subtype)
      (Subgroup.zpowers y).subtype) (tripleLetter m H x y)

private theorem move_area {U V G A B : Type} [Group U] [Group V] [Group G]
    {p : U →* G} {q : V →* G} {a : A → U} {b : B → V}
    (f : V →* U) (e : A → B) (hp : p.comp f = q)
    (he : ∀ i, f (b (e i)) = a i) (h : area q b) : area p a := by
  obtain ⟨R, C, hsurj, hfin, hrel, hfill⟩ := h
  have hcomm (v : V) : p (f v) = q v := DFunLike.congr_fun hp v
  refine ⟨f '' R, C, ?_, hfin.image _, ?_, ?_⟩
  · intro g
    obtain ⟨v, rfl⟩ := hsurj g
    exact ⟨f v, hcomm v⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (hcomm v).trans (hrel v hv)
  · intro l hl
    let l' := l.map fun z => (e z.1, z.2)
    have hw : f (word b l') = word a l := by
      dsimp [word, l']
      rw [map_list_prod, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      rintro ⟨i, sign⟩ _
      cases sign <;> simp [he]
    obtain ⟨L, hL, hmem, hprod⟩ := hfill l' (by rw [← hcomm, hw, hl])
    refine ⟨L.map (fun z => (f z.1, f z.2)), by simpa [l'] using hL, ?_, ?_⟩
    · intro z hz
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      rcases hmem r hr with h₁ | h₂
      · exact Or.inl ⟨r.2, h₁, rfl⟩
      · exact Or.inr ⟨r.2⁻¹, h₂, map_inv f r.2⟩
    · rw [← hw, hprod, map_list_prod, List.map_map, List.map_map]
      simp only [Function.comp_def, map_mul, map_inv]

private theorem zpow_injective {G : Type} [Group G] (ht : TF G) {g : G}
    (hg : g ≠ 1) : Function.Injective (fun n : ℤ => g ^ n) := by
  rw [injective_zpow_iff_not_isOfFinOrder, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  exact hg (ht g n hn.ne' hpow)

private theorem powersEquiv {G : Type} [Group G] (ht : TF G) (g : G) (hg : g ≠ 1) :
    ∃ e : Multiplicative ℤ ≃* Subgroup.zpowers g,
      e (Multiplicative.ofAdd (1 : ℤ)) = ⟨g, Subgroup.mem_zpowers g⟩ := by
  have hi := zpow_injective ht hg
  let e : Multiplicative ℤ ≃* Subgroup.zpowers g :=
    MulEquiv.ofBijective (zpowersHom G g).rangeRestrict
      ⟨fun _ _ h => hi (congrArg Subtype.val h), MonoidHom.rangeRestrict_surjective _⟩
  refine ⟨e, Subtype.ext ?_⟩
  change g ^ (1 : ℤ) = g
  simp

/-- Expand each cyclic peripheral letter into a power of a new ordinary generator.
The relative area bound counts relators, so it is unchanged by this expansion. -/
private theorem removeCyclic :
    ∀ (G : Type) [Group G] (H : Subgroup G) (x y : G),
      TF G → x ≠ 1 → y ≠ 1 → RH₃ H x y → RH H := by
  intro G _ H x y ht hx hy h
  obtain ⟨m, X, harea⟩ := h
  obtain ⟨ex, hex⟩ := powersEquiv ht x hx
  obtain ⟨ey, hey⟩ := powersEquiv ht y hy
  let ix : Fin (m + 2) := Fin.natAdd m (0 : Fin 2)
  let iy : Fin (m + 2) := Fin.natAdd m (1 : Fin 2)
  let Y : Fin (m + 2) → G := Fin.addCases X fun j : Fin 2 => if j = 0 then x else y
  let i₀ : W m H →* W (m + 2) H :=
    lift (FreeGroup.lift fun j => inl (FreeGroup.of (Fin.castAdd 2 j))) inr
  let p : W (m + 2) H →* G := lift (FreeGroup.lift Y) H.subtype
  let fx : Subgroup.zpowers x →* W (m + 2) H :=
    (zpowersHom _ (inl (FreeGroup.of ix))).comp ex.symm.toMonoidHom
  let fy : Subgroup.zpowers y →* W (m + 2) H :=
    (zpowersHom _ (inl (FreeGroup.of iy))).comp ey.symm.toMonoidHom
  have mapCyclic {g : G} (eg : Multiplicative ℤ ≃* Subgroup.zpowers g)
      (heg : eg (Multiplicative.ofAdd (1 : ℤ)) = ⟨g, Subgroup.mem_zpowers g⟩)
      (j : Fin (m + 2)) (hj : Y j = g) :
      p.comp ((zpowersHom (W (m + 2) H) (inl (FreeGroup.of j))).comp eg.symm.toMonoidHom) =
        (Subgroup.zpowers g).subtype := by
    ext a
    obtain ⟨n, rfl⟩ := eg.surjective a
    have hn : eg n = (eg (Multiplicative.ofAdd (1 : ℤ))) ^ n.toAdd := by
      rw [← map_zpow]
      congr 1
      rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one]
      rfl
    change p (((zpowersHom _ (inl (FreeGroup.of j))).comp eg.symm.toMonoidHom) (eg n)) =
      (eg n : G)
    conv_rhs => rw [hn, heg]
    simp [p, zpowersHom_apply, hj]
  have hpx : p.comp fx = (Subgroup.zpowers x).subtype := mapCyclic ex hex ix (by simp [Y, ix])
  have hpy : p.comp fy = (Subgroup.zpowers y).subtype := mapCyclic ey hey iy (by simp [Y, iy])
  have hp₀ : p.comp i₀ = lift (FreeGroup.lift X) H.subtype := by
    dsimp only [i₀]
    rw [comp_lift]
    congr 1
    · apply FreeGroup.ext_hom
      intro j
      simp [p, Y]
  let f : W₃ m H x y →* W (m + 2) H := lift (lift i₀ fx) fy
  let e (s : Fin (m + 2) ⊕ H) :
      ((Fin m ⊕ H) ⊕ Subgroup.zpowers x) ⊕ Subgroup.zpowers y :=
    s.elim (Fin.addCases (fun j => Sum.inl (Sum.inl (Sum.inl j))) (fun j =>
      if j = 0 then Sum.inl (Sum.inr (ex (Multiplicative.ofAdd (1 : ℤ))))
      else Sum.inr (ey (Multiplicative.ofAdd (1 : ℤ)))))
      (fun z => Sum.inl (Sum.inl (Sum.inr z)))
  refine ⟨m + 2, Y, move_area f e ?_ ?_ harea⟩
  · change p.comp f = _
    dsimp only [f]
    rw [comp_lift, comp_lift, hp₀, hpx, hpy]
  · rintro (j | z)
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp [e, f, i₀, tripleLetter, baseLetter]
      · fin_cases k <;> simp [e, f, fx, fy, ix, iy, tripleLetter, baseLetter, zpowersHom_apply]
    · rfl

private def disjointConjugates {G : Type} [Group G] (A B : Subgroup G) : Prop :=
  ∀ g u : G, u ∈ A → g * u * g⁻¹ ∈ B → u = 1

private def malnormal {G : Type} [Group G] (A : Subgroup G) : Prop :=
  ∀ g u : G, u ∈ A → g * u * g⁻¹ ∈ A → u ≠ 1 → g ∈ A

open scoped Pointwise

private def cosetZero {G : Type} [Group G] (A : Subgroup G) : G ⧸ A :=
  QuotientGroup.mk 1

private theorem smul_cosetZero_iff {G : Type} [Group G] (A : Subgroup G) (g : G) :
    g • cosetZero A = cosetZero A ↔ g ∈ A := by
  rw [cosetZero, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
  simp

private noncomputable def translate {G : Type} [Group G] (A : Subgroup G) :
    G →* MulAut (Multiplicative ((G ⧸ A) →₀ ℤ)) where
  toFun g := (Finsupp.domCongr (MulAction.toPerm g)).toMultiplicative
  map_one' := by
    ext f c
    change (Finsupp.domCongr (MulAction.toPerm (1 : G)) f.toAdd) c = f.toAdd c
    simp
  map_mul' g h := by
    ext f c
    change (Finsupp.domCongr (MulAction.toPerm (g * h)) f.toAdd) c =
      (Finsupp.domCongr (MulAction.toPerm g)
        (Finsupp.domCongr (MulAction.toPerm h) f.toAdd)) c
    simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, mul_inv_rev, mul_smul]

private theorem translate_apply {G : Type} [Group G] (A : Subgroup G)
    (g : G) (f : Multiplicative ((G ⧸ A) →₀ ℤ)) (c : G ⧸ A) :
    (translate A g f).toAdd c = f.toAdd (g⁻¹ • c) := by
  simp [translate, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

private noncomputable def cyclicLift {G : Type} [Group G] {x : G}
    (e : Multiplicative ℤ ≃* Subgroup.zpowers x) :
    Subgroup.zpowers x →* SemidirectProduct _ _ (translate (Subgroup.zpowers x)) where
  toFun a := ⟨Multiplicative.ofAdd (Finsupp.single (cosetZero (Subgroup.zpowers x))
    (e.symm a).toAdd), (a : G)⟩
  map_one' := by ext <;> simp
  map_mul' a b := by
    refine SemidirectProduct.ext ?_ rfl
    let z := cosetZero (Subgroup.zpowers x)
    change Finsupp.single z (e.symm (a * b)).toAdd =
      Finsupp.single z (e.symm a).toAdd +
        (translate (Subgroup.zpowers x) (a : G)
          (Multiplicative.ofAdd (Finsupp.single z (e.symm b).toAdd))).toAdd
    apply Finsupp.ext
    intro c
    rw [Finsupp.add_apply, translate_apply]
    have hfix := (smul_cosetZero_iff (Subgroup.zpowers x) (a : G)).mpr a.property
    have heq : cosetZero (Subgroup.zpowers x) = (a : G)⁻¹ • c ↔
        cosetZero (Subgroup.zpowers x) = c := by
      constructor
      · intro h
        simpa [hfix, smul_smul] using congrArg (fun d : G ⧸ Subgroup.zpowers x => (a : G) • d) h
      · rintro rfl
        calc
          cosetZero (Subgroup.zpowers x) = (a : G)⁻¹ • ((a : G) • cosetZero (Subgroup.zpowers x)) :=
            (inv_smul_smul ..).symm
          _ = (a : G)⁻¹ • cosetZero (Subgroup.zpowers x) := congrArg _ hfix
    simp [z, Finsupp.single_apply, heq, ite_add]

/-- The cyclic exponent cocycle, with one integer coordinate per left coset. -/
private structure Deriv {U G : Type} [Group U] [Group G] (p : U →* G)
    (A : Subgroup G) where
  toFun : U → (G ⧸ A) →₀ ℤ
  on_one : toFun 1 = 0
  on_mul : ∀ (v w : U) (c : G ⧸ A),
    toFun (v * w) c = toFun v c + toFun w ((p v)⁻¹ • c)

private noncomputable def Deriv.ofHom {U G : Type} [Group U] [Group G] {p : U →* G} {A : Subgroup G}
    (f : U →* SemidirectProduct _ _ (translate A)) (hf : SemidirectProduct.rightHom.comp f = p) :
    Deriv p A where
  toFun v := (f v).left.toAdd
  on_one := by simp
  on_mul v w c := by
    have hv : (f v).right = p v := DFunLike.congr_fun hf v
    rw [map_mul, SemidirectProduct.mul_left, toAdd_mul,
      Finsupp.add_apply, translate_apply, hv]

private theorem Deriv.on_inv {U G : Type} [Group U] [Group G] {p : U →* G} {A : Subgroup G}
    (d : Deriv p A) (v : U) (c : G ⧸ A) :
    d.toFun v⁻¹ c = - d.toFun v (p v • c) := by
  have h := d.on_mul v⁻¹ v c
  rw [inv_mul_cancel, d.on_one, Finsupp.zero_apply, map_inv, inv_inv] at h
  omega

private theorem Deriv.on_kernel_conj {U G : Type} [Group U] [Group G]
    {p : U →* G} {A : Subgroup G} (d : Deriv p A) (v r : U) (hr : p r = 1) (c : G ⧸ A) :
    d.toFun (v * r * v⁻¹) c = d.toFun r ((p v)⁻¹ • c) := by
  rw [d.on_mul, d.on_mul, d.on_inv, map_mul, hr, mul_one, smul_inv_smul]
  omega

private theorem finitude_bounds {α T : Type} (R : Set T) (hfin : R.Finite) (D : T → α →₀ ℤ) :
    ∃ B : ℕ, ∀ t ∈ R, ∀ c, (D t c).natAbs ≤ B := by
  classical
  let b (t : T) := ∑ c ∈ (D t).support, (D t c).natAbs
  refine ⟨∑ t ∈ hfin.toFinset, b t, fun t ht c => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hfin.mem_toFinset.mpr ht))
  by_cases hc : c ∈ (D t).support
  · change (D t c).natAbs ≤ ∑ j ∈ (D t).support, (D t j).natAbs
    exact Finset.single_le_sum (f := fun j => (D t j).natAbs) (fun _ _ => Nat.zero_le _) hc
  · rw [Finsupp.notMem_support_iff.mp hc]
    exact Nat.zero_le _

private theorem Deriv.bound_area {U G A : Type} [Group U] [Group G]
    {p : U →* G} {S : Subgroup G} (d : Deriv p S) (letter : A → U) (ha : area p letter) :
    ∃ B : ℕ, ∀ l : List (A × Bool), p (word letter l) = 1 → ∀ c,
      (d.toFun (word letter l) c).natAbs ≤ B * l.length := by
  obtain ⟨R, C, _, hfin, hrel, harea⟩ := ha
  obtain ⟨M, hM⟩ := finitude_bounds R hfin d.toFun
  have hbound (L : List (U × U)) (hL : ∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) (c : G ⧸ S) :
      (d.toFun (L.map fun (u, r) => u * r * u⁻¹).prod c).natAbs ≤ M * L.length := by
    induction L with
    | nil => simp [d.on_one]
    | cons q L ih =>
      obtain ⟨u, r⟩ := q
      have hsmall : p r = 1 ∧ ∀ c, (d.toFun r c).natAbs ≤ M := by
        rcases hL (u, r) (by simp) with hr | hr
        · exact ⟨hrel r hr, hM r hr⟩
        · have hp := hrel r⁻¹ hr
          rw [map_inv, inv_eq_one] at hp
          refine ⟨hp, fun c => ?_⟩
          have hb := hM r⁻¹ hr ((p r)⁻¹ • c)
          simpa [d.on_inv, smul_inv_smul] using hb
      have hkernel : p (u * r * u⁻¹) = 1 := by simp [hsmall.1]
      simp only [List.map_cons, List.prod_cons,
        List.length_cons, Nat.mul_succ]
      rw [d.on_mul, hkernel, inv_one, one_smul, d.on_kernel_conj u r hsmall.1]
      have htail := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
      exact le_trans (Int.natAbs_add_le ..) (by
        simpa [Nat.add_comm] using Nat.add_le_add (hsmall.2 _) htail)
  refine ⟨M * C, fun l hl c => ?_⟩
  obtain ⟨L, hlen, hrel', hword⟩ := harea l hl
  rw [hword, Nat.mul_assoc]
  exact (hbound L hrel' c).trans (Nat.mul_le_mul_left _ hlen)

private theorem Deriv.conjugacy_difference {U G : Type} [Group U] [Group G]
    {p : U →* G} {A : Subgroup G} (d : Deriv p A) (v a b : U) (c : G ⧸ A)
    (hab : p (v * a * v⁻¹) = p b) (hf : (p b)⁻¹ • c = c) :
    d.toFun ((v * a * v⁻¹) * b⁻¹) c = d.toFun a ((p v)⁻¹ • c) - d.toFun b c := by
  have hv : p v * (p (v * a))⁻¹ = (p b)⁻¹ := by
    rw [← hab]
    simp only [map_mul, map_inv, mul_inv_rev, inv_inv]
  rw [d.on_mul, hab, d.on_inv, smul_inv_smul, d.on_mul, d.on_mul, d.on_inv,
    smul_smul, hv, hf]
  omega

private theorem word_append {U A : Type} [Group U] (a : A → U) (l r : List (A × Bool)) :
    word a (l ++ r) = word a l * word a r := by
  simp [word, List.prod_append]

/-- A conjugacy of peripheral elements gives null words of bounded relative length
even when the exponents grow. The coefficient at the translated cyclic coset grows
with the exponent unless the two peripheral contributions cancel. -/
private theorem bounded_conjugacy {U G L : Type} [Group U] [Group G]
    {p : U →* G} {x : G} (d : Deriv p (Subgroup.zpowers x))
    (e : Multiplicative ℤ ≃* Subgroup.zpowers x) (letter : L → U)
    (harea : area p letter) (hword : ∀ v, ∃ l, word letter l = v)
    (i : Subgroup.zpowers x → L)
    (hi : ∀ a, p (letter (i a)) = (a : G))
    (hd : ∀ a, d.toFun (letter (i a)) =
      Finsupp.single (cosetZero (Subgroup.zpowers x)) (e.symm a).toAdd)
    (B : Subgroup G) (j : B → L) (hj : ∀ b, p (letter (j b)) = (b : G))
    (g u : G) (hu : u ∈ Subgroup.zpowers x) (hb : g * u * g⁻¹ ∈ B)
    (hz : ∀ b, d.toFun (letter (j b)) (g • cosetZero (Subgroup.zpowers x)) = 0) : u = 1 := by
  obtain ⟨M, hM⟩ := d.bound_area letter harea
  obtain ⟨v, hv⟩ := harea.choose_spec.choose_spec.1 g
  obtain ⟨l, hl⟩ := hword v
  obtain ⟨l', hl'⟩ := hword v⁻¹
  let z := cosetZero (Subgroup.zpowers x)
  let c := g • z
  let a : Subgroup.zpowers x := ⟨u, hu⟩
  let b : B := ⟨g * u * g⁻¹, hb⟩
  let k : ℕ := M * (l.length + 1 + l'.length + 1) + 1
  let w := l ++ [(i (a ^ k), true)] ++ l' ++ [(j (b ^ k), false)]
  have hw : word letter w = v * letter (i (a ^ k)) * v⁻¹ * (letter (j (b ^ k)))⁻¹ := by
    simp only [w, word_append, hl, hl']
    simp [word]
  have hp : p (v * letter (i (a ^ k)) * v⁻¹) = p (letter (j (b ^ k))) := by
    simp [hi, hj, hv, a, b, conj_pow]
  have hbfix : (p (letter (j (b ^ k))))⁻¹ • c = c := by
    have ha : u ^ k ∈ Subgroup.zpowers x := (Subgroup.zpowers x).pow_mem hu k
    have hf : (u ^ k)⁻¹ • z = z :=
      (smul_cosetZero_iff _ _).mpr ((Subgroup.zpowers x).inv_mem ha)
    rw [← hp]
    simp [c, hv, hi, a, mul_inv_rev, mul_smul, hf]
  have hkernel : p (word letter w) = 1 := by
    rw [hw, map_mul, hp, map_inv, mul_inv_cancel]
  have hcoeff : d.toFun (word letter w) c = ((e.symm a).toAdd : ℤ) * (k : ℤ) := by
    rw [hw, d.conjugacy_difference _ _ _ _ hp hbfix, hv, hd, hz]
    simp [c, z, mul_comm]
  have hlim := hM w hkernel c
  rw [hcoeff, Int.natAbs_mul] at hlim
  have hnonzero : (e.symm a).toAdd = 0 := by
    by_contra hne
    have ha : 1 ≤ (e.symm a).toAdd.natAbs := by omega
    have hk : k ≤ (e.symm a).toAdd.natAbs * k := by
      simpa using Nat.mul_le_mul_right k ha
    have : k ≤ M * (l.length + 1 + l'.length + 1) :=
      hk.trans (by simpa [w, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hlim)
    omega
  have he : e.symm a = 1 := hnonzero
  exact congrArg Subtype.val (e.symm.injective (he.trans (map_one e.symm).symm))

private theorem triple_words {G : Type} [Group G] (H : Subgroup G) (x y : G) (m : ℕ)
    (v : W₃ m H x y) : ∃ l, word (tripleLetter m H x y) l = v := by
  let P (v : W₃ m H x y) := ∃ l, word (tripleLetter m H x y) l = v
  have hmul {a b : W₃ m H x y} (ha : P a) (hb : P b) : P (a * b) := by
    obtain ⟨l, hl⟩ := ha
    obtain ⟨r, hr⟩ := hb
    exact ⟨l ++ r, by rw [word_append, hl, hr]⟩
  change P v
  induction v using Monoid.Coprod.induction_on with
  | inr b => exact ⟨[(Sum.inr b, true)], by simp [word, tripleLetter]⟩
  | mul a b ha hb => exact hmul ha hb
  | inl a =>
    induction a using Monoid.Coprod.induction_on with
    | inr b => exact ⟨[(Sum.inl (Sum.inr b), true)], by simp [word, tripleLetter]⟩
    | mul a b ha hb => simpa only [map_mul] using hmul ha hb
    | inl a =>
      induction a using Monoid.Coprod.induction_on with
      | inr b => exact ⟨[(Sum.inl (Sum.inl (Sum.inr b)), true)], by
          simp [word, tripleLetter, baseLetter]⟩
      | mul a b ha hb => simpa only [map_mul] using hmul ha hb
      | inl a =>
        induction a using FreeGroup.induction_on with
        | C1 => exact ⟨[], by simp [word]⟩
        | of i => exact ⟨[(Sum.inl (Sum.inl (Sum.inl i)), true)], by
            simp [word, tripleLetter, baseLetter]⟩
        | inv_of i _ => exact ⟨[(Sum.inl (Sum.inl (Sum.inl i)), false)], by
            simp [word, tripleLetter, baseLetter]⟩
        | mul a b ha hb => simpa only [map_mul] using hmul ha hb

private theorem peripheral_x {G : Type} [Group G] (H : Subgroup G) (x y : G)
    (ht : TF G) (h : RH₃ H x y) :
    disjointConjugates (Subgroup.zpowers x) H ∧
    disjointConjugates (Subgroup.zpowers x) (Subgroup.zpowers y) ∧
    malnormal (Subgroup.zpowers x) := by
  by_cases hx : x = 1
  · subst x
    refine ⟨fun g u hu _ => ?_, fun g u hu _ => ?_, fun g u hu _ hn => ?_⟩
    · simpa using hu
    · simpa using hu
    · exact False.elim (hn (by simpa using hu))
  obtain ⟨m, X, harea⟩ := h
  obtain ⟨e, _⟩ := powersEquiv ht x hx
  let A := Subgroup.zpowers x
  let Y := Subgroup.zpowers y
  let base : W m H →* G := lift (FreeGroup.lift X) H.subtype
  let p : W₃ m H x y →* G := lift (lift base A.subtype) Y.subtype
  let f : W₃ m H x y →* SemidirectProduct _ _ (translate A) :=
    lift (lift (SemidirectProduct.inr.comp base) (cyclicLift e))
      (SemidirectProduct.inr.comp Y.subtype)
  have hcomp : SemidirectProduct.rightHom.comp f = p := by
    dsimp only [f, p]
    simp only [comp_lift, ← MonoidHom.comp_assoc, SemidirectProduct.rightHom_comp_inr,
      MonoidHom.id_comp]
    rfl
  let d : @Deriv (W₃ m H x y) G _ _ p A :=
    @Deriv.ofHom (W₃ m H x y) G _ _ p A f hcomp
  let letter := tripleLetter m H x y
  let i (a : A) : ((Fin m ⊕ H) ⊕ A) ⊕ Y := Sum.inl (Sum.inr a)
  have limit := bounded_conjugacy d e letter harea (triple_words H x y m) i
    (fun a => by rfl) (fun a => by rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro g u hu hg
    exact limit H (fun b => Sum.inl (Sum.inl (Sum.inr b))) (fun _ => rfl) g u hu hg (fun _ => rfl)
  · intro g u hu hg
    exact limit Y Sum.inr (fun _ => rfl) g u hu hg (fun _ => rfl)
  · intro g u hu hg hne
    by_contra hga
    have hbase : g • cosetZero A ≠ cosetZero A :=
      mt (smul_cosetZero_iff A g).mp hga
    apply hne (limit A i (fun _ => rfl) g u hu hg ?_)
    intro a
    change Finsupp.single (cosetZero A) (e.symm a).toAdd (g • cosetZero A) = 0
    simp [Ne.symm hbase]

private theorem swap_peripherals {G : Type} [Group G] {H : Subgroup G} {x y : G}
    (h : RH₃ H x y) : RH₃ H y x := by
  obtain ⟨m, X, hr⟩ := h
  let i₀ : W m H →* W₂ m H y := inl
  let i₁ : W₂ m H y →* W₃ m H y x := inl
  let j₀ : Subgroup.zpowers y →* W₂ m H y := inr
  let ix : Subgroup.zpowers x →* W₃ m H y x := inr
  let f₀ : W₂ m H x →* W₃ m H y x := Monoid.Coprod.lift (M := W m H) (N := ↥(Subgroup.zpowers x))
    (P := W₃ m H y x) (i₁.comp i₀) ix
  let f : W₃ m H x y →* W₃ m H y x := Monoid.Coprod.lift (M := W₂ m H x) (N := ↥(Subgroup.zpowers y))
    (P := W₃ m H y x) f₀ (i₁.comp j₀)
  let e : (((Fin m ⊕ H) ⊕ Subgroup.zpowers y) ⊕ Subgroup.zpowers x) →
      (((Fin m ⊕ H) ⊕ Subgroup.zpowers x) ⊕ Subgroup.zpowers y)
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr a) => .inr a
    | .inr a => .inl (.inr a)
  refine ⟨m, X, move_area f e ?_ ?_ hr⟩
  · change (lift (lift (lift (FreeGroup.lift X) H.subtype) (Subgroup.zpowers y).subtype)
      (Subgroup.zpowers x).subtype).comp f = _
    apply DFunLike.ext
    intro w
    induction w using Monoid.Coprod.induction_on with
    | inr y => rfl
    | mul u v hu hv =>
      rw [map_mul, map_mul, hu, hv]
    | inl u =>
      induction u using Monoid.Coprod.induction_on with
      | inl w => rfl
      | inr x => rfl
      | mul u v hu hv =>
        rw [map_mul, map_mul, map_mul, hu, hv]
  · rintro ((a | a) | a) <;> rfl

private theorem peripheral_separation {G : Type} [Group G] (H : Subgroup G) (x y : G)
    (ht : TF G) (h : RH₃ H x y) :
    disjointConjugates (Subgroup.zpowers x) H ∧
    disjointConjugates (Subgroup.zpowers y) H ∧
    disjointConjugates (Subgroup.zpowers x) (Subgroup.zpowers y) ∧
    malnormal (Subgroup.zpowers x) ∧ malnormal (Subgroup.zpowers y) := by
  obtain ⟨hxH, hxy, hx⟩ := peripheral_x H x y ht h
  obtain ⟨hyH, _, hy⟩ := peripheral_x H y x ht (swap_peripherals h)
  exact ⟨hxH, hyH, hxy, hx, hy⟩

private theorem zpow_ne_one {G : Type} [Group G] (ht : TF G) {x : G} (hx : x ≠ 1)
    {m : ℤ} (hm : m ≠ 0) : x ^ m ≠ 1 := by
  have hi := zpow_injective ht hx
  intro h
  exact hm (hi (h.trans (zpow_zero x).symm))

private theorem separated_power {G : Type} [Group G] (ht : TF G) {x : G} (hx : x ≠ 1)
    {H : Subgroup G} (hs : disjointConjugates (Subgroup.zpowers x) H)
    (m : ℤ) (hm : m ≠ 0) (h : G) (hh : h ∈ H) : ¬ IsConj (x ^ m) h := by
  intro hc
  obtain ⟨u, hu⟩ := isConj_iff.mp hc
  exact zpow_ne_one ht hx hm (hs u _ (Subgroup.zpow_mem_zpowers x m) (hu.symm ▸ hh))

private theorem exp_mem {G : Type} [Group G] (ht : TF G) {x : G} (hx : x ≠ 1)
    (hm : malnormal (Subgroup.zpowers x)) {u : G} (hu : Exp x u) :
    u ∈ Subgroup.zpowers x := by
  obtain ⟨n, hn, he⟩ := hu
  have hp := (Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers x) n
  apply hm u (x ^ n) hp _ (fun hz => hx (ht x n hn hz))
  rcases he with h | h
  · exact h.symm ▸ hp
  · exact h.symm ▸ (Subgroup.zpowers x).inv_mem hp

private theorem suitable_of_peripherals {G : Type} [Group G] (H : Subgroup G) (x y : G)
    (ht : TF G) (hx : x ≠ 1) (hy : y ≠ 1) (hr : RH₃ H x y) : Suit H ⊤ := by
  obtain ⟨hxh, hyh, hxy, hmx, hmy⟩ := peripheral_separation H x y ht hr
  refine ⟨x, Subgroup.mem_top _, y, Subgroup.mem_top _, separated_power ht hx hxh,
    separated_power ht hy hyh, ?_, ?_⟩
  · intro m n hm _
    exact separated_power ht hx hxy m hm _ (Subgroup.zpow_mem_zpowers y n)
  · intro u hu hv
    have ux := exp_mem ht hx hmx hu
    have uy := exp_mem ht hy hmy hv
    exact hxy 1 u ux (by simpa using uy)

private def Frame {G : Type} [Group G] (H : Subgroup G) (x y : G) : Prop :=
  x ≠ 1 ∧ y ≠ 1 ∧
    (∀ h ∈ H, ¬ IsConj x h) ∧ (∀ h ∈ H, ¬ IsConj y h) ∧
    (∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ¬ IsConj (x ^ m) (y ^ n)) ∧
    (∀ u, Exp x u → u ∈ Subgroup.zpowers x) ∧
    (∀ u, Exp y u → u ∈ Subgroup.zpowers y)

private def tailWord {G : Type} [Group G] (x y : G) (n : ℕ) : G :=
  ((List.range n).map fun j => x ^ (n + j) * y ^ (n + j)).prod

private abbrev kernelFor {G : Type} [Group G] (t x y : G) (n : ℕ) : Subgroup G :=
  Subgroup.normalClosure {t * tailWord x y n}

private abbrev fillingMap {G : Type} [Group G] (t x y : G) (n : ℕ) :
    G →* (G ⧸ kernelFor t x y n) :=
  QuotientGroup.mk' _

private def CyclicDisjoint {G : Type} [Group G] (x y : G) : Prop :=
  ∀ u ∈ Subgroup.zpowers x, u ∈ Subgroup.zpowers y → u = 1

private theorem avoid_powers {G : Type} [Group G] {x : G} {F : Set G}
    (ht : TF G) (hx : x ≠ 1) (hF : F.Finite) :
    ∃ B : ℕ, ∀ k ≥ B, x ^ k ∉ F := by
  have hi : Function.Injective (fun k : ℕ => x ^ k) := by
    rw [injective_pow_iff_not_isOfFinOrder, isOfFinOrder_iff_pow_eq_one]
    rintro ⟨k, hk, he⟩
    exact hx (ht x k hk.ne' he)
  obtain ⟨B, hB⟩ := (hF.preimage hi.injOn).bddAbove
  refine ⟨B + 1, fun k hk h => ?_⟩
  have hle : k ≤ B := hB h
  omega

private def TailDistinct {G : Type} [Group G] (x : G) (n : ℕ) : Prop :=
  ∀ i j : ℕ, i < n → j < n →
    (x ^ (n + i) = x ^ (n + j) → i = j) ∧ x ^ (n + i) ≠ (x ^ (n + j))⁻¹

private theorem tail_distinct {G : Type} [Group G] {x : G} (ht : TF G) (hx : x ≠ 1)
    {n : ℕ} (_hn : 0 < n) : TailDistinct x n := by
  intro i j _ _
  have hi := zpow_injective ht hx
  constructor
  · intro h
    have he : x ^ ((n + i : ℕ) : ℤ) = x ^ ((n + j : ℕ) : ℤ) := by
      simpa only [zpow_natCast] using h
    have := hi he
    omega
  · intro h
    have he : x ^ ((n + i : ℕ) : ℤ) = x ^ (-((n + j : ℕ) : ℤ)) := by
      simpa only [zpow_neg, zpow_natCast] using h
    have := hi he
    omega

private def CleanTail {G : Type} [Group G] (x y : G) (F : Set G) (n : ℕ) : Prop :=
  (∀ j < n, x ^ (n + j) ∉ F ∧ y ^ (n + j) ∉ F) ∧
    0 < n ∧ TailDistinct x n ∧ TailDistinct y n

private theorem CleanTail.shrink {G : Type} [Group G] {x y : G} {F F' : Set G} {n : ℕ}
    (h : CleanTail x y F' n) (hs : F ⊆ F') : CleanTail x y F n :=
  ⟨fun j hj => ⟨fun hx => (h.1 j hj).1 (hs hx), fun hy => (h.1 j hj).2 (hs hy)⟩, h.2⟩

private theorem choose_clean_index {G : Type} [Group G] {x y : G} {F : Set G}
    (ht : TF G) (hx : x ≠ 1) (hy : y ≠ 1) (hF : F.Finite) (N : ℕ) :
    ∃ n ≥ N, CleanTail x y F n := by
  obtain ⟨a, ha⟩ := avoid_powers ht hx hF
  obtain ⟨b, hb⟩ := avoid_powers ht hy hF
  let n := max (N + 1) (max a b)
  have hn : N + 1 ≤ n := le_max_left _ _
  have hn0 : 0 < n := by omega
  refine ⟨n, by omega, fun j _ => ⟨ha _ ?_, hb _ ?_⟩, hn0, tail_distinct ht hx hn0,
    tail_distinct ht hy hn0⟩
  · exact (le_max_left a b).trans ((le_max_right (N + 1) _).trans (Nat.le_add_right _ _))
  · exact (le_max_right a b).trans ((le_max_right (N + 1) _).trans (Nat.le_add_right _ _))

/-- Osin 2010, Lemma 2.3. A suitable subgroup contains two noncommensurable
loxodromic elements that generate their maximal elementary subgroups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (H P : Subgroup G),
    TF G → RH H → Suit H P →
    ∃ x ∈ P, ∃ y ∈ P, Frame H x y

/-- Osin 2010, Theorem 2.1, applied to each member of the frame in order. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (x y : G),
    TF G → RH H → Frame H x y → RH₃ H x y

/-- Osin 2010, Theorem 7.5 and Lemma 5.1. Large consecutive exponents
make the relator long and avoid the finite forbidden set of peripheral letters. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (t x y : G),
    Group.FG G → TF G → x ≠ 1 → y ≠ 1 → RH₃ H x y → CyclicDisjoint x y →
    ∃ (N : ℕ) (F : Set G), F.Finite ∧ ∀ n ≥ N,
      CleanTail x y F n →
      let η := fillingMap t x y n
      Set.InjOn η (H : Set G) ∧ η x ≠ 1 ∧ η y ≠ 1 ∧
        RH₃ (H.map η) (η x) (η y)

/-- Osin 2010, Theorem 7.5 and Lemma 6.3. Beyond a cutoff the same relator
family introduces no elements of finite order. -/
def H4 : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (t x y : G),
    Group.FG G → TF G → x ≠ 1 → y ≠ 1 → RH₃ H x y → CyclicDisjoint x y →
    ∃ (N : ℕ) (F : Set G), F.Finite ∧ ∀ n ≥ N,
      CleanTail x y F n →
      TF (G ⧸ kernelFor t x y n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1.H4 := by
  intro h1 h2 h3 h4 G instG H P t hfg ht hr hs
  obtain ⟨x, hxP, y, hyP, hframe⟩ := h1 G H P ht hr hs
  have hx := hframe.1
  have hy := hframe.2.1
  have htriple := h2 G H x y ht hr hframe
  have hxy := (peripheral_separation H x y ht htriple).2.2.1
  have hdisjoint : CyclicDisjoint x y := by
    intro u hu hv
    exact hxy 1 u hu (by simpa using hv)
  obtain ⟨a, F₁, hF₁, ha⟩ := h3 G H t x y hfg ht hx hy htriple hdisjoint
  obtain ⟨b, F₂, hF₂, hb⟩ := h4 G H t x y hfg ht hx hy htriple hdisjoint
  obtain ⟨n, hn, hclean⟩ := choose_clean_index ht hx hy (hF₁.union hF₂) (max a b)
  let K := G ⧸ kernelFor t x y n
  let η : G →* K := fillingMap t x y n
  obtain ⟨hinj, hηx, hηy, hRH⟩ :=
    ha n ((le_max_left a b).trans hn) (hclean.shrink Set.subset_union_left)
  have htf := hb n ((le_max_right a b).trans hn) (hclean.shrink Set.subset_union_right)
  have hword : tailWord x y n ∈ P := by
    apply P.list_prod_mem
    intro g hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
    exact P.mul_mem (P.pow_mem hxP _) (P.pow_mem hyP _)
  have heq : η (t * tailWord x y n) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have hmap : η t ∈ P.map η := by
    refine ⟨(tailWord x y n)⁻¹, P.inv_mem hword, ?_⟩
    rw [map_inv]
    exact (eq_inv_of_mul_eq_one_left (by simpa only [map_mul] using heq)).symm
  exact ⟨K, inferInstance, η, QuotientGroup.mk_surjective, hmap, hinj, htf,
    removeCyclic K (H.map η) (η x) (η y) htf hηx hηy hRH,
    suitable_of_peripherals (H.map η) (η x) (η y) htf hηx hηy hRH⟩

end OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1
