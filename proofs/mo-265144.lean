import OMAStatements.S_mo_265144

open unitInterval

namespace OMA.S_mo_265144

section top

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

theorem surj (p : C(E, B)) (hp : LowSerre p) (e : E) (hF : PathConnectedSpace (p ⁻¹' {p e})) :
    Function.Surjective (FundamentalGroup.map p e) := by
  intro a
  obtain ⟨g, rfl⟩ := Quotient.exists_rep a
  obtain ⟨c, hc0, hc⟩ := hp.path e g.toContinuousMap g.source
  have h1 : p (c 1) = p e := (hc 1).trans g.target
  let s : Path (⟨c 1, h1⟩ : p ⁻¹' {p e}) ⟨e, rfl⟩ := PathConnectedSpace.somePath _ _
  let c' : Path e (c 1) := ⟨c, hc0, rfl⟩
  let s' : Path (c 1) e := s.map continuous_subtype_val
  refine ⟨(Quotient.mk _ (c'.trans s') : Path.Homotopic.Quotient e e), ?_⟩
  have key : (c'.trans s').map p.continuous = g.trans (Path.refl (p e)) := by
    ext t
    simp only [Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs with h
    · exact hc _
    · exact (s _).2
  change (Quotient.mk _ ((c'.trans s').map p.continuous) : Path.Homotopic.Quotient (p e) (p e))
    = Quotient.mk _ g
  rw [key]
  exact Quotient.sound ⟨Path.Homotopy.transRefl g⟩

theorem inj (p : C(E, B)) (hp : LowSerre p) (e : E) (hF : SimplyConnectedSpace (p ⁻¹' {p e})) :
    Function.Injective (FundamentalGroup.map p e) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  obtain ⟨g, rfl⟩ := Quotient.exists_rep a
  have ha' : (g.map p.continuous).Homotopic (Path.refl (p e)) := Quotient.exact ha
  obtain ⟨H⟩ := ha'
  let h : C(I × I, B) := ⟨fun x => H (x.2, x.1), by fun_prop⟩
  let f : C(ThreeSides, E) := ⟨fun x => g x.1.1, by fun_prop⟩
  obtain ⟨h', h1, h2⟩ := hp.square h f (by
    rintro ⟨⟨x, t⟩, ht⟩
    change p (g x) = H (t, x)
    rcases ht with ht | ht | ht
    · change t = 0 at ht
      subst ht
      exact (H.apply_zero x).symm
    · change x = 0 at ht
      subst ht
      rw [H.source, g.source]
    · change x = 1 at ht
      subst ht
      rw [H.target, g.target])
  have b0 : ∀ x, h' (x, 0) = g x := fun x => h1 ⟨(x, 0), Or.inl rfl⟩
  have b1 : ∀ t, h' (0, t) = e := fun t => (h1 ⟨(0, t), Or.inr (Or.inl rfl)⟩).trans g.source
  have b2 : ∀ t, h' (1, t) = e := fun t => (h1 ⟨(1, t), Or.inr (Or.inr rfl)⟩).trans g.target
  have b3 : ∀ x, p (h' (x, 1)) = p e := fun x => (h2 (x, 1)).trans (H.apply_one x)
  let d : Path (⟨e, rfl⟩ : p ⁻¹' {p e}) ⟨e, rfl⟩ :=
    { toFun := fun x => ⟨h' (x, 1), b3 x⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (b1 1)
      target' := Subtype.ext (b2 1) }
  have hd : (d.map continuous_subtype_val).Homotopic (Path.refl e) := by
    have := (SimplyConnectedSpace.paths_homotopic d (Path.refl _)).map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(p ⁻¹' {p e}, E))
    exact this
  have hg : g.Homotopic (d.map continuous_subtype_val) := by
    refine ⟨⟨⟨⟨fun x => h' (x.2, x.1), by fun_prop⟩, ?_, ?_⟩, ?_⟩⟩
    · intro x; exact b0 x
    · intro x; rfl
    · rintro t x (rfl | rfl)
      · exact (b1 t).trans g.source.symm
      · exact (b2 t).trans g.target.symm
  exact Quotient.sound (hg.trans hd)

theorem bij (p : C(E, B)) (hp : LowSerre p) (e : E) (hF : SimplyConnectedSpace (p ⁻¹' {p e})) :
    Function.Bijective (FundamentalGroup.map p e) :=
  ⟨inj p hp e hF, surj p hp e inferInstance⟩

theorem snd_bij (Y M : Type) [TopologicalSpace Y] [TopologicalSpace M] [SimplyConnectedSpace Y]
    (x : Y × M) :
    Function.Bijective (FundamentalGroup.map (ContinuousMap.snd : C(Y × M, M)) x) := by
  obtain ⟨y, m⟩ := x
  constructor
  · intro a b hab
    have h1 : Path.Homotopic.projRight (a : Path.Homotopic.Quotient (y, m) (y, m))
        = Path.Homotopic.projRight (b : Path.Homotopic.Quotient (y, m) (y, m)) := hab
    have h2 : Path.Homotopic.projLeft (a : Path.Homotopic.Quotient (y, m) (y, m))
        = Path.Homotopic.projLeft (b : Path.Homotopic.Quotient (y, m) (y, m)) :=
      Subsingleton.elim _ _
    have ea := Path.Homotopic.prod_projLeft_projRight
      (a : Path.Homotopic.Quotient (y, m) (y, m))
    have eb := Path.Homotopic.prod_projLeft_projRight
      (b : Path.Homotopic.Quotient (y, m) (y, m))
    rw [h1, h2] at ea
    exact ea.symm.trans eb
  · intro q
    refine ⟨Path.Homotopic.prod (Path.Homotopic.Quotient.refl y)
      (q : Path.Homotopic.Quotient m m), ?_⟩
    exact Path.Homotopic.projRight_prod _ _

theorem comp_bij (E Y M : Type) [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace M]
    [SimplyConnectedSpace Y] (p : C(E, Y × M)) (hp : LowSerre p) (e : E)
    (hF : SimplyConnectedSpace (p ⁻¹' {p e})) :
    Function.Bijective (FundamentalGroup.map (ContinuousMap.snd.comp p) e) := by
  have h := (snd_bij Y M (p e)).comp (bij p hp e hF)
  have e : ⇑(FundamentalGroup.map (ContinuousMap.snd.comp p) e)
      = ⇑(FundamentalGroup.map (ContinuousMap.snd : C(Y × M, M)) (p e)) ∘
        ⇑(FundamentalGroup.map p e) := by
    funext a
    obtain ⟨g, rfl⟩ := Quotient.exists_rep a
    rfl
  rw [e]
  exact h

end top

section grp

variable {G ι : Type} [Group G]

theorem conj_mem_iff (N : Subgroup G) [N.Normal] (c x : G) : c * x * c⁻¹ ∈ N ↔ x ∈ N := by
  constructor
  · intro h
    have := (inferInstance : N.Normal).conj_mem _ h c⁻¹
    simpa [mul_assoc] using this
  · exact fun h => (inferInstance : N.Normal).conj_mem _ h c

theorem pow_gcd_mem (N : Subgroup G) [N.Normal] {κ : Type} [Fintype κ] (m : κ → ℕ) (x : G)
    (h : ∀ j, x ^ m j ∈ N) : x ^ (Finset.univ.gcd m) ∈ N := by
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  apply orderOf_dvd_iff_pow_eq_one.1
  refine Finset.dvd_gcd fun j _ => orderOf_dvd_iff_pow_eq_one.2 ?_
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact h j

theorem up_eq (κ : ι → Type) [∀ i, Fintype (κ i)] (mu : ι → G)
    (m : ∀ i, κ i → ℕ) (c : ∀ i, κ i → G) :
    upstairs mu m c = downstairs (fun i => mu i ^ (Finset.univ.gcd (m i))) := by
  have n1 : (upstairs mu m c).Normal := Subgroup.normalClosure_normal
  have n2 : (downstairs (fun i => mu i ^ (Finset.univ.gcd (m i)))).Normal :=
    Subgroup.normalClosure_normal
  apply le_antisymm
  · refine Subgroup.normalClosure_le_normal ?_
    rintro x ⟨i, j, rfl⟩
    refine (conj_mem_iff _ _ _).2 ?_
    obtain ⟨k, hk⟩ := Finset.gcd_dvd (f := m i) (Finset.mem_univ j)
    rw [hk, pow_mul]
    exact Subgroup.pow_mem _ (Subgroup.subset_normalClosure (Set.mem_range_self i)) k
  · refine Subgroup.normalClosure_le_normal ?_
    rintro x ⟨i, rfl⟩
    refine pow_gcd_mem _ (m i) (mu i) fun j => ?_
    exact (conj_mem_iff _ (c i j) _).1 (Subgroup.subset_normalClosure ⟨i, j, rfl⟩)

theorem down_le (mu : ι → G) (n : ι → ℕ) : downstairs (fun i => mu i ^ n i) ≤ downstairs mu := by
  have n2 : (downstairs mu).Normal := Subgroup.normalClosure_normal
  refine Subgroup.normalClosure_le_normal ?_
  rintro x ⟨i, rfl⟩
  exact Subgroup.pow_mem _ (Subgroup.subset_normalClosure (Set.mem_range_self i)) _

theorem sharp (κ : Type) [Fintype κ] (m : κ → ℕ) (c : κ → Multiplicative ℤ) :
    upstairs (ι := Unit) (fun _ => Multiplicative.ofAdd (1 : ℤ)) (fun _ => m) (fun _ => c)
        = downstairs (ι := Unit) (fun _ => Multiplicative.ofAdd (1 : ℤ)) ↔
      Finset.univ.gcd m = 1 := by
  rw [up_eq]
  constructor
  · intro h
    have h1 : Multiplicative.ofAdd (1 : ℤ) ∈
        downstairs (ι := Unit) (fun _ => Multiplicative.ofAdd (1 : ℤ) ^ (Finset.univ.gcd m)) := by
      rw [h]; exact Subgroup.subset_normalClosure ⟨(), rfl⟩
    have h2 : downstairs (ι := Unit)
        (fun _ => Multiplicative.ofAdd (1 : ℤ) ^ (Finset.univ.gcd m))
        ≤ Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ) ^ (Finset.univ.gcd m)) := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro x ⟨i, rfl⟩
      exact Subgroup.mem_zpowers _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (h2 h1)
    have h3 := congrArg Multiplicative.toAdd hk
    simp only [toAdd_zpow, toAdd_pow, toAdd_ofAdd, smul_eq_mul, nsmul_eq_mul, mul_one] at h3
    have h4 : ((Finset.univ.gcd m : ℕ) : ℤ) ∣ 1 := ⟨k, by rw [← h3]; ring⟩
    exact Nat.dvd_one.1 (by exact_mod_cast h4)
  · intro h
    simp only [h, pow_one]

end grp

end OMA.S_mo_265144

open OMA.S_mo_265144 in
theorem OMA.solution : type_of% @OMA.S_mo_265144.main := by
  refine ⟨fun E B _ _ p hp e => ⟨surj p hp e, bij p hp e⟩, comp_bij, ?_, sharp⟩
  intro G ι _ κ _ mu m c
  refine ⟨up_eq κ mu m c, ?_, fun h => ?_⟩
  · rw [up_eq]; exact down_le mu _
  · rw [up_eq]; simp only [h, pow_one]
