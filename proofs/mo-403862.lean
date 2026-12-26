import OMAStatements.S_mo_403862

open OMA.S_mo_403862

namespace OMA.P403862

section cocycles

variable {W G : Type} [Group W] [Group G] {α : W →* MulAut G}

theorem cocycle_one {c : W → G} (hc : IsCocycle α c) : c 1 = 1 := by
  have h := hc 1 1
  rw [mul_one, map_one, MulAut.one_apply] at h
  exact left_eq_mul.1 h

/-- The L-homomorphism of a cocycle. -/
def toHom (c : {c : W → G // IsCocycle α c}) :
    {φ : W →* SemidirectProduct G W α // SemidirectProduct.rightHom.comp φ = MonoidHom.id W} :=
  ⟨{ toFun := fun w => ⟨c.1 w, w⟩
     map_one' := SemidirectProduct.ext (cocycle_one c.2) rfl
     map_mul' := fun v w => SemidirectProduct.ext (c.2 v w) rfl }, MonoidHom.ext fun _ => rfl⟩

theorem right_eq
    (φ : {φ : W →* SemidirectProduct G W α // SemidirectProduct.rightHom.comp φ = MonoidHom.id W})
    (w : W) : (φ.1 w).right = w :=
  DFunLike.congr_fun φ.2 w

/-- The cocycle of an L-homomorphism. -/
def ofHom (φ : {φ : W →* SemidirectProduct G W α // SemidirectProduct.rightHom.comp φ = MonoidHom.id W}) :
    {c : W → G // IsCocycle α c} :=
  ⟨fun w => (φ.1 w).left, fun v w => by
    show (φ.1 (v * w)).left = (φ.1 v).left * α v (φ.1 w).left
    rw [map_mul, SemidirectProduct.mul_left, right_eq φ v]⟩

/-- Cocycles are the L-homomorphisms. -/
def homEquiv : {c : W → G // IsCocycle α c} ≃
    {φ : W →* SemidirectProduct G W α // SemidirectProduct.rightHom.comp φ = MonoidHom.id W} where
  toFun := toHom
  invFun := ofHom
  left_inv := fun _ => rfl
  right_inv := fun φ => Subtype.ext (MonoidHom.ext fun w =>
    SemidirectProduct.ext rfl (right_eq φ w).symm)

theorem twist_cocycle (g : G) (c : W → G) (hc : IsCocycle α c) : IsCocycle α (twist α g c) := by
  intro v w
  simp only [twist]
  rw [hc v w, map_mul α v w, MulAut.mul_apply, map_mul (α v), map_mul (α v), map_inv (α v)]
  group

theorem act_inj (A : LocSys α) (x : A.P) {g h : G} (e : A.act x g = A.act x h) : g = h := by
  have h1 : A.act x (g * h⁻¹) = x := by
    rw [← A.act_mul, e, A.act_mul, mul_inv_cancel, A.act_one]
  have h2 := A.free x _ h1
  exact mul_inv_eq_one.1 h2

theorem exists_cocycle (A : LocSys α) :
    ∃ (c : W → G) (hc : IsCocycle α c), Nonempty (LocSys.Iso (std α c hc) A) := by
  obtain ⟨x0⟩ := A.inh
  choose c hcw using fun w => A.trans x0 (A.mon w x0)
  have hc : IsCocycle α c := by
    intro v w
    apply act_inj A x0
    rw [hcw, A.mon_mul, ← hcw w, A.semi, ← hcw v, A.act_mul]
  refine ⟨c, hc, ⟨?_⟩⟩
  exact
    { e := Equiv.ofBijective (fun g : G => A.act x0 g)
        ⟨fun g h e => act_inj A x0 e, fun y => A.trans x0 y⟩
      e_act := fun (x : G) g => by
        show A.act x0 (x * g) = A.act (A.act x0 x) g
        rw [A.act_mul]
      e_mon := fun w (x : G) => by
        show A.act x0 (c w * α w x) = A.mon w (A.act x0 x)
        rw [A.semi, ← hcw w, A.act_mul] }

/-- The underlying map of an isomorphism between the local systems of two cocycles. -/
def isoFun {c c' : W → G} {hc : IsCocycle α c} {hc' : IsCocycle α c'}
    (i : LocSys.Iso (std α c hc) (std α c' hc')) : G → G := fun x => i.e x

theorem isoFun_act {c c' : W → G} {hc : IsCocycle α c} {hc' : IsCocycle α c'}
    (i : LocSys.Iso (std α c hc) (std α c' hc')) (x g : G) : isoFun i (x * g) = isoFun i x * g :=
  i.e_act x g

theorem isoFun_mon {c c' : W → G} {hc : IsCocycle α c} {hc' : IsCocycle α c'}
    (i : LocSys.Iso (std α c hc) (std α c' hc')) (w : W) (x : G) :
    isoFun i (c w * α w x) = c' w * α w (isoFun i x) :=
  i.e_mon w x

/-- An isomorphism between the local systems of two cocycles is left multiplication by an element of `G`. -/
theorem isoFun_eq {c c' : W → G} {hc : IsCocycle α c} {hc' : IsCocycle α c'}
    (i : LocSys.Iso (std α c hc) (std α c' hc')) (x : G) : isoFun i x = isoFun i 1 * x := by
  have h := isoFun_act i 1 x
  rwa [one_mul] at h

theorem iso_twist {c c' : W → G} {hc : IsCocycle α c} {hc' : IsCocycle α c'}
    (i : LocSys.Iso (std α c hc) (std α c' hc')) : c' = twist α (isoFun i 1) c := by
  funext w
  have h := isoFun_mon i w 1
  rw [map_one, mul_one, isoFun_eq i (c w)] at h
  show c' w = isoFun i 1 * c w * (α w (isoFun i 1))⁻¹
  rw [h, mul_inv_cancel_right]

/-- Left multiplication by `g` as an isomorphism of local systems. -/
def isoOf {c c' : W → G} (hc : IsCocycle α c) (hc' : IsCocycle α c') (g : G) (hg : c' = twist α g c) :
    LocSys.Iso (std α c hc) (std α c' hc') where
  e := (Equiv.mulLeft g : G ≃ G)
  e_act := fun (x : G) h => by
    show g * (x * h) = g * x * h
    rw [mul_assoc]
  e_mon := fun w (x : G) => by
    show g * (c w * α w x) = c' w * α w (g * x)
    rw [hg]
    simp only [twist]
    rw [map_mul (α w)]
    group

theorem iso_ext {A B : LocSys α} (i j : LocSys.Iso A B) (h : i.e = j.e) : i = j := by
  rcases i with ⟨e1, a1, m1⟩
  rcases j with ⟨e2, a2, m2⟩
  have h' : e1 = e2 := h
  subst h'
  rfl

theorem iso_equiv {c c' : W → G} (hc : IsCocycle α c) (hc' : IsCocycle α c') :
    Nonempty (LocSys.Iso (std α c hc) (std α c' hc') ≃ {g : G // c' = twist α g c}) := by
  refine ⟨{ toFun := fun i => ⟨isoFun i 1, iso_twist i⟩
            invFun := fun g => isoOf hc hc' g.1 g.2
            left_inv := ?_
            right_inv := ?_ }⟩
  · intro i
    apply iso_ext
    apply Equiv.ext
    intro (x : G)
    show isoFun i 1 * x = isoFun i x
    exact (isoFun_eq i x).symm
  · intro g
    apply Subtype.ext
    show g.1 * 1 = g.1
    exact mul_one g.1

end cocycles

section tame

theorem periodic_of_image_eq {β : Type} [DecidableEq β] (s : Finset β) (f : β → β)
    (hf : s.image f = s) (x : β) (hx : x ∈ s) : ∃ k, 1 ≤ k ∧ k ≤ s.card ∧ f^[k] x = x := by
  have hmaps : ∀ a ∈ s, f a ∈ s := by
    intro a ha
    have := Finset.mem_image_of_mem f ha
    rwa [hf] at this
  have hinj : Set.InjOn f s := Finset.card_image_iff.1 (by rw [hf])
  have hiter : ∀ i : ℕ, ∀ a ∈ s, f^[i] a ∈ s := by
    intro i
    induction i with
    | zero => intro a ha; exact ha
    | succ i ih =>
      intro a ha
      rw [Function.iterate_succ_apply']
      exact hmaps _ (ih a ha)
  have hinji : ∀ i : ℕ, ∀ a ∈ s, ∀ b ∈ s, f^[i] a = f^[i] b → a = b := by
    intro i
    induction i with
    | zero => intro a _ b _ h; exact h
    | succ i ih =>
      intro a ha b hb h
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
      exact hinj ha hb (ih _ (hmaps a ha) _ (hmaps b hb) h)
  have hcard : s.card < (Finset.range (s.card + 1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_self _
  obtain ⟨i, hi, j, hj, hij, he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := fun i => f^[i] x)
      (fun i _ => hiter i x hx)
  have main : ∀ i j : ℕ, i < j → j ∈ Finset.range (s.card + 1) → f^[i] x = f^[j] x →
      ∃ k, 1 ≤ k ∧ k ≤ s.card ∧ f^[k] x = x := by
    intro i j hlt hj he
    have hj' : j < s.card + 1 := Finset.mem_range.1 hj
    refine ⟨j - i, by omega, by omega, ?_⟩
    have h1 : j = i + (j - i) := by omega
    rw [h1, Function.iterate_add_apply] at he
    exact (hinji i x hx _ (hiter (j - i) x hx) he).symm
  rcases lt_or_gt_of_ne hij with h | h
  · exact main i j h hj he
  · exact main j i h hi he.symm

theorem iterate_pow {K : Type} [Monoid K] (q k : ℕ) (x : K) : (fun y : K => y ^ q)^[k] x = x ^ (q ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, ← pow_mul, pow_succ]

theorem tame {K : Type} [Field K] [IsAlgClosed K] (n q : ℕ) (hq : 0 < q)
    (F T : Matrix (Fin n) (Fin n) K) (hF : IsUnit F) (hT : IsUnit T) (hFT : F * T = T ^ q * F)
    (x : K) (hx : x ∈ spectrum K T) : ∃ k, 1 ≤ k ∧ k ≤ n ∧ x ^ (q ^ k - 1) = 1 := by
  classical
  obtain ⟨u, rfl⟩ := hF
  have hconj : T ^ q = (u : Matrix (Fin n) (Fin n) K) * T * (↑u⁻¹ : Matrix (Fin n) (Fin n) K) := by
    rw [hFT, mul_assoc, Units.mul_inv, mul_one]
  have hspec : spectrum K T = (fun y : K => y ^ q) '' spectrum K T := by
    rw [← spectrum.map_pow_of_pos T hq, hconj, spectrum.units_conjugate]
  have hne : T.charpoly ≠ 0 := (Matrix.charpoly_monic T).ne_zero
  have hs : ∀ y : K, y ∈ T.charpoly.roots.toFinset ↔ y ∈ spectrum K T := by
    intro y
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Matrix.mem_spectrum_iff_isRoot_charpoly]
  have himg : T.charpoly.roots.toFinset.image (fun y : K => y ^ q) = T.charpoly.roots.toFinset := by
    ext y
    rw [hs, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [hspec]
      exact ⟨a, (hs a).1 ha, rfl⟩
    · intro hy
      rw [hspec] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      exact ⟨a, (hs a).2 ha, rfl⟩
  obtain ⟨k, hk1, hk2, hk3⟩ :=
    periodic_of_image_eq T.charpoly.roots.toFinset (fun y : K => y ^ q) himg x ((hs x).2 hx)
  have hcard : T.charpoly.roots.toFinset.card ≤ n := by
    calc T.charpoly.roots.toFinset.card ≤ Multiset.card T.charpoly.roots := Multiset.toFinset_card_le _
      _ ≤ T.charpoly.natDegree := Polynomial.card_roots' _
      _ = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [iterate_pow] at hk3
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact (spectrum.zero_notMem_iff K).2 hT hx
  have hpos : 1 ≤ q ^ k := Nat.one_le_pow _ _ hq
  refine ⟨k, hk1, le_trans hk2 hcard, ?_⟩
  have h1 : x ^ (q ^ k - 1) * x = 1 * x := by
    rw [← pow_succ, Nat.sub_add_cancel hpos, hk3, one_mul]
  exact mul_right_cancel₀ hx0 h1

end tame

end OMA.P403862

open OMA.P403862

theorem OMA.solution : type_of% @OMA.S_mo_403862.main := by
  refine ⟨?_, fun K _ _ n q hq F T hF hT hFT x hx => tame n q hq F T hF hT hFT x hx⟩
  intro W G _ _ α
  refine ⟨⟨homEquiv, fun c w => rfl, ?_⟩, twist_cocycle, exists_cocycle, fun c c' hc hc' => iso_equiv hc hc'⟩
  intro g c c' hcc w
  apply SemidirectProduct.ext
  · show c'.1 w = (SemidirectProduct.inl g * (⟨c.1 w, w⟩ : SemidirectProduct G W α)
        * (SemidirectProduct.inl g)⁻¹).left
    rw [hcc]
    simp [twist, SemidirectProduct.mul_left, SemidirectProduct.inv_left]
  · show w = (SemidirectProduct.inl g * (⟨c.1 w, w⟩ : SemidirectProduct G W α)
        * (SemidirectProduct.inl g)⁻¹).right
    simp
