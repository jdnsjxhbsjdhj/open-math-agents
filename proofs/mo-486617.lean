import OMAStatements.S_mo_486617
import Mathlib

open TensorProduct OMA.S_mo_486617

section
variable {k : Type} [Field k] {Q : Quiv}

/-- The simple representation at a vertex. -/
def simpleRep (k : Type) [Field k] (Q : Quiv) (i : Q.ι) : Rep k Q where
  V j := PLift (j = i) → k
  map _ := 0

lemma finrank_simple (i j : Q.ι) :
    Module.finrank k ((simpleRep k Q i).V j) = if j = i then 1 else 0 := by
  show Module.finrank k (PLift (j = i) → k) = _
  rw [Module.finrank_pi]
  split
  · next h =>
    have : Unique (PLift (j = i)) := ⟨⟨⟨h⟩⟩, fun _ => Subsingleton.elim _ _⟩
    exact Fintype.card_unique
  · next h =>
    have : IsEmpty (PLift (j = i)) := ⟨fun p => h p.down⟩
    exact Fintype.card_eq_zero

variable {A : Type} [CommRing A] (χ : Rep k Q → A)
  (hadd : ∀ X Y Z, ShortExact X Y Z → χ Y = χ X + χ Z)
include hadd

lemma chi_zero (X : Rep k Q) (h : ∀ i, Subsingleton (X.V i)) : χ X = 0 := by
  have := hadd X X X
    { f := fun _ => LinearMap.id
      g := fun _ => LinearMap.id
      f_comm := fun _ _ => rfl
      g_comm := fun _ _ => rfl
      inj := fun _ => Function.injective_id
      surj := fun _ => Function.surjective_id
      exact := fun i => Subsingleton.elim _ _ }
  linear_combination -this

lemma chi_iso (X Y : Rep k Q) (f : ∀ i, X.V i ≃ₗ[k] Y.V i)
    (hf : ∀ a x, f _ (X.map a x) = Y.map a (f _ x)) : χ X = χ Y := by
  let Z : Rep k Q := { V := fun _ => PUnit, map := fun _ => 0 }
  have h := hadd X Y Z
    { f := fun i => (f i).toLinearMap
      g := fun _ => 0
      f_comm := hf
      g_comm := fun _ _ => rfl
      inj := fun i => (f i).injective
      surj := fun i z => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩
      exact := fun i => by rw [LinearEquiv.range, LinearMap.ker_zero] }
  rw [chi_zero χ hadd Z (fun _ => inferInstanceAs (Subsingleton PUnit)), add_zero] at h
  exact h.symm

/-- An additive class map is determined by the dimension vector. -/
lemma chi_dim (hQ : Q.Acyclic) (X : Rep k Q) :
    χ X = ∑ i, Module.finrank k (X.V i) • χ (simpleRep k Q i) := by
  classical
  obtain ⟨rank, hrank⟩ := hQ
  induction hn : ∑ i, Module.finrank k (X.V i) generalizing X with
  | zero =>
    have h0 : ∀ i, Module.finrank k (X.V i) = 0 := fun i =>
      Finset.sum_eq_zero_iff.mp hn i (Finset.mem_univ _)
    rw [chi_zero χ hadd X (fun i => Module.finrank_zero_iff.mp (h0 i))]
    simp [h0]
  | succ n ih =>
    have hne : (Finset.univ.filter fun i => 0 < Module.finrank k (X.V i)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      have : ∑ i, Module.finrank k (X.V i) = 0 :=
        Finset.sum_eq_zero fun i hi => Nat.eq_zero_of_not_pos (h hi)
      omega
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ rank hne
    rw [Finset.mem_filter] at hi
    have hsink : ∀ a, Q.src a = i → Subsingleton (X.V (Q.tgt a)) := by
      intro a ha
      refine (Module.finrank_zero_iff (R := k)).mp (Nat.eq_zero_of_not_pos fun hp => ?_)
      have h1 := hmax (Q.tgt a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      have h2 := hrank a
      rw [ha] at h2
      omega
    have : Nontrivial (X.V i) := Module.finrank_pos_iff.mp hi.2
    obtain ⟨v, hv⟩ := exists_ne (0 : X.V i)
    let f : ∀ j, (simpleRep k Q i).V j →ₗ[k] X.V j := fun j =>
      if h : j = i then
        LinearMap.smulRight (LinearMap.proj (R := k) (φ := fun _ : PLift (j = i) => k) ⟨h⟩) (h ▸ v)
      else 0
    have finj : ∀ j, Function.Injective (f j) := by
      intro j
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      funext p
      obtain ⟨h⟩ := p
      subst h
      simp only [f, dif_pos, LinearMap.smulRight_apply, LinearMap.proj_apply] at hc
      exact (smul_eq_zero.mp hc).resolve_right hv
    have fcomm : ∀ a x, f _ ((simpleRep k Q i).map a x) = X.map a (f _ x) := by
      intro a x
      show f _ 0 = _
      rw [map_zero]
      by_cases h : Q.src a = i
      · have := hsink a h
        exact Subsingleton.elim _ _
      · simp [f, h]
    have hstab : ∀ a, LinearMap.range (f (Q.src a)) ≤
        (LinearMap.range (f (Q.tgt a))).comap (X.map a) := by
      rintro a _ ⟨x, rfl⟩
      exact ⟨_, fcomm a x⟩
    let Z : Rep k Q :=
      { V := fun j => X.V j ⧸ LinearMap.range (f j)
        map := fun a => Submodule.mapQ _ _ (X.map a) (hstab a) }
    have hses := hadd (simpleRep k Q i) X Z
      { f := f
        g := fun j => (LinearMap.range (f j)).mkQ
        f_comm := fcomm
        g_comm := fun _ _ => rfl
        inj := finj
        surj := fun j => Submodule.mkQ_surjective _
        exact := fun j => (Submodule.ker_mkQ _).symm }
    have hdim : ∀ j, Module.finrank k (X.V j) =
        Module.finrank k (Z.V j) + Module.finrank k ((simpleRep k Q i).V j) := by
      intro j
      have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range (f j))
      rw [LinearMap.finrank_range_of_inj (finj j)] at h1
      exact h1.symm
    have hZ : ∑ j, Module.finrank k (Z.V j) = n := by
      have : ∑ j, Module.finrank k (X.V j) =
          ∑ j, Module.finrank k (Z.V j) + 1 := by
        rw [Finset.sum_congr rfl fun j _ => hdim j, Finset.sum_add_distrib]
        simp [finrank_simple]
      omega
    rw [hses, ih Z hZ]
    conv_rhs => arg 2; ext j; rw [hdim j, add_smul, finrank_simple]
    rw [Finset.sum_add_distrib, add_comm]
    simp [ite_smul]

end

lemma mo486617_reduced (k : Type) [Field k] (Q : Quiv) (hQ : Q.Acyclic)
    (A : Type) [CommRing A] [IsAddTorsionFree A] (c : ClassMap k Q A) : IsReduced A := by
  classical
  set e : Q.ι → A := fun i => c.χ (simpleRep k Q i) with he
  have hdim := chi_dim c.χ c.additive hQ
  have horth : ∀ i j, e i * e j = if i = j then e i else 0 := by
    intro i j
    rw [he]
    simp only
    rw [← c.mul]
    split
    · next h =>
      subst h
      rw [hdim, Finset.sum_eq_single i]
      · have : Module.finrank k ((tensor (simpleRep k Q i) (simpleRep k Q i)).V i) = 1 := by
          show Module.finrank k (_ ⊗[k] _) = 1
          rw [Module.finrank_tensorProduct, finrank_simple, if_pos rfl]
        rw [this, one_smul]
      · intro j _ hj
        have : Module.finrank k ((tensor (simpleRep k Q i) (simpleRep k Q i)).V j) = 0 := by
          show Module.finrank k (_ ⊗[k] _) = 0
          rw [Module.finrank_tensorProduct, finrank_simple, if_neg hj, zero_mul]
        rw [this, zero_smul]
      · simp
    · next h =>
      rw [hdim]
      refine Finset.sum_eq_zero fun v _ => ?_
      have : Module.finrank k ((tensor (simpleRep k Q i) (simpleRep k Q j)).V v) = 0 := by
        show Module.finrank k (_ ⊗[k] _) = 0
        rw [Module.finrank_tensorProduct, finrank_simple, finrank_simple]
        by_cases h1 : v = i
        · have : v ≠ j := fun h2 => h (h1.symm.trans h2)
          simp [this]
        · simp [h1]
      rw [this, zero_smul]
  have hspan : ∀ a : A, ∃ n : Q.ι → ℤ, a = ∑ i, n i • e i := by
    intro a
    obtain ⟨X, Y, rfl⟩ := c.generates a
    refine ⟨fun i => (Module.finrank k (X.V i) : ℤ) - Module.finrank k (Y.V i), ?_⟩
    rw [hdim X, hdim Y]
    simp only [sub_smul, Finset.sum_sub_distrib, natCast_zsmul, he]
  rw [isReduced_iff_pow_one_lt 2 one_lt_two]
  intro a ha
  obtain ⟨n, rfl⟩ := hspan a
  have hzero : ∀ i, n i • e i = 0 := by
    intro i
    have h1 : (∑ j, n j • e j) * e i = n i • e i := by
      rw [Finset.sum_mul, Finset.sum_eq_single i]
      · rw [smul_mul_assoc, horth, if_pos rfl]
      · intro j _ hj
        rw [smul_mul_assoc, horth, if_neg hj, smul_zero]
      · simp
    have h2 : (n i * n i) • e i = 0 := by
      have h3 : ((∑ j, n j • e j) * e i) ^ 2 = 0 := by
        rw [mul_pow, ha, zero_mul]
      rw [h1, pow_two, smul_mul_smul_comm, horth, if_pos rfl] at h3
      exact h3
    rcases (smul_eq_zero.mp h2) with h | h
    · rw [mul_self_eq_zero.mp h, zero_smul]
    · rw [h, smul_zero]
  exact Finset.sum_eq_zero fun i _ => hzero i

theorem OMA.solution : type_of% @OMA.S_mo_486617.main := by
  refine ⟨fun k _ Q hQ A _ _ c => mo486617_reduced k Q hQ A c, ?_, ?_⟩
  · intro k _ Q hQ
    refine ⟨fun c => ?_⟩
    have : IsAddTorsionFree (DualNumber ℤ) := inferInstanceAs (IsAddTorsionFree (ℤ × ℤ))
    have := mo486617_reduced k Q hQ _ c
    have h : (DualNumber.eps : DualNumber ℤ) = 0 :=
      IsReduced.eq_zero _ ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩
    have := congrArg TrivSqZeroExt.snd h
    simp at this
  · intro k _ Q
    refine ⟨⟨fun X i => (Module.finrank k (X.V i) : ℤ), ?_, ?_, ?_, ?_⟩, fun X i => rfl⟩
    · intro X Y Z s
      funext i
      have h1 := LinearMap.finrank_range_add_finrank_ker (s.g i)
      rw [← s.exact i, LinearMap.finrank_range_of_inj (s.inj i),
        LinearMap.range_eq_top.mpr (s.surj i), finrank_top] at h1
      simp only [Pi.add_apply]
      omega
    · intro X Y
      funext i
      show ((Module.finrank k (X.V i ⊗[k] Y.V i) : ℕ) : ℤ) = _
      rw [Module.finrank_tensorProduct]
      simp
    · funext i
      show ((Module.finrank k k : ℕ) : ℤ) = 1
      simp
    · intro a
      let mk : (Q.ι → ℕ) → Rep k Q := fun d => { V := fun i => Fin (d i) → k, map := fun _ => 0 }
      refine ⟨mk fun i => (a i).toNat, mk fun i => (-a i).toNat, ?_⟩
      funext i
      show a i = (Module.finrank k (Fin (a i).toNat → k) : ℤ) -
        (Module.finrank k (Fin (-a i).toNat → k) : ℤ)
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun]
      omega
