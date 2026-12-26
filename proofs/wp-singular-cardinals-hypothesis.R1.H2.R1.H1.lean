-- Credit: @longvvy
import OMAReductions.R_wp_singular_cardinals_hypothesis_R1_H2_R1
import Mathlib

open Cardinal Ordinal Order

namespace SCH

/-! ## Shared definitions (DO NOT CHANGE) -/

/-- `ω_j` as an ordinal -/
noncomputable def om (j : ℕ) : Ordinal.{0} := (aleph (j : Ordinal.{0})).ord
/-- `ω_ω` as an ordinal -/
noncomputable def Om : Ordinal.{0} := (aleph omega0).ord
/-- `κ_n = ℵ_{m+n+1}` -/
noncomputable def kap (m : ℕ) (n : ℕ) : Cardinal.{0} := aleph ((m + n + 1 : ℕ) : Ordinal.{0})

/-! ## Part A1 : pure cardinal pigeonhole -/

private theorem a1_decomp {G : Type} (hG : ℵ₀ ≤ #G) :
    ∃ (ι : Type) (F : ι → Set G), #ι = ((#G).ord).cof ∧ (∀ i, #(F i) < #G) ∧
      (⋃ i, F i = Set.univ) ∧ (∀ A : Set G, #A < #ι → ∃ i, A ⊆ F i) := by
  set c : Cardinal.{0} := #G with hc
  set α := c.ord.ToType with hα
  have hcard : #α = c := by rw [hα, mk_toType, card_ord]
  obtain ⟨e⟩ : Nonempty (G ≃ α) := Cardinal.eq.1 (by rw [← hc, hcard])
  obtain ⟨s, hs, hscard⟩ := Order.exists_cof_eq α
  have hcofα : Order.cof α = c.ord.cof := Ordinal.cof_toType _
  have hord : ord #α = typeLT α := by
    rw [hcard]; exact (type_toType _).symm
  have hαinf : ℵ₀ ≤ #α := by rw [hcard]; exact hG
  refine ⟨s, fun i => e ⁻¹' (Set.Iic i.1), by rw [hscard, hcofα], ?_, ?_, ?_⟩
  · intro i
    calc #(e ⁻¹' (Set.Iic i.1)) ≤ #(Set.Iic i.1) :=
          Cardinal.mk_preimage_of_injective _ _ e.injective
      _ < #α := mk_Iic_lt i.1 hord hαinf
      _ = c := hcard
  · apply Set.eq_univ_of_forall
    intro g
    obtain ⟨b, hb, hgb⟩ := hs (e g)
    exact Set.mem_iUnion.2 ⟨⟨b, hb⟩, hgb⟩
  · intro A hA
    choose t ht using fun a : A => hs (e a.1)
    have hT : ¬ IsCofinal (Set.range t) := by
      intro hcof
      have h1 := Order.cof_le hcof
      have h2 : #(Set.range t) ≤ #A := by
        simpa using Cardinal.mk_range_le (f := t)
      rw [hscard] at hA
      exact absurd (lt_of_le_of_lt (h1.trans h2) hA) (by simp)
    obtain ⟨x, hx⟩ := not_isCofinal_iff.1 hT
    obtain ⟨b, hb, hxb⟩ := hs x
    refine ⟨⟨b, hb⟩, fun a ha => ?_⟩
    have h1 := hx (t ⟨a, ha⟩) ⟨_, rfl⟩
    have h2 := (ht ⟨a, ha⟩).2
    show e a ≤ b
    exact h2.trans (h1.trans_le hxb).le

theorem exists_union_lt {G : Type} {τ : Cardinal.{0}} (hτ : ℵ₀ ≤ τ) (hG : #G = τ) :
    ∃ (ι : Type) (F : ι → Set G), #ι = (τ.ord).cof ∧ (∀ i, #(F i) < τ) ∧ ⋃ i, F i = Set.univ := by
  subst hG
  obtain ⟨ι, F, h1, h2, h3, -⟩ := a1_decomp hτ
  exact ⟨ι, F, h1, h2, h3⟩

theorem no_chain {ι G : Type} {θ η lam : Cardinal.{0}}
    (hθ : θ.IsRegular) (hη : η.IsRegular) (hlam0 : ℵ₀ ≤ lam) (hlamθ : lam < θ)
    (hιθ : #ι = θ) (hG : #G < θ)
    (gap : ∀ ν : Cardinal.{0}, lam ≤ ν → ν < θ → (ν.ord).cof ≠ η)
    (Z : ι → Set G) (hZ : ∀ α, #(Z α) = η)
    (hS : ∀ H : Set G, #H < lam → #{α | #↥(Z α ∩ H) = η} < θ) : False := by
  classical
  let S : Set G → Set ι := fun H => {α | #↥(Z α ∩ H) = η}
  have hSuniv : S Set.univ = Set.univ := by
    ext α; simp [S, hZ]
  have hne : ∃ ν : Cardinal.{0}, ∃ H : Set G, #H = ν ∧ θ ≤ #(S H) :=
    ⟨_, Set.univ, rfl, by rw [hSuniv, mk_univ, hιθ]⟩
  obtain ⟨H, hHν, hθS⟩ := csInf_mem hne
  set ν : Cardinal.{0} := sInf {ν : Cardinal.{0} | ∃ H : Set G, #H = ν ∧ θ ≤ #(S H)} with hνdef
  have hHν : #H = ν := hHν
  have hmin : ∀ H' : Set G, #H' < ν → #(S H') < θ := by
    intro H' h
    by_contra hh
    exact absurd (csInf_le' (s := {ν : Cardinal.{0} | ∃ H : Set G, #H = ν ∧ θ ≤ #(S H)})
      ⟨H', rfl, not_lt.1 hh⟩) (not_le.2 h)
  have hlamν : lam ≤ ν := by
    by_contra h
    exact absurd (hS H (hHν ▸ not_le.1 h)) (not_lt.2 hθS)
  have hνθ : ν < θ := by rw [← hHν]; exact (mk_set_le H).trans_lt hG
  have hτne := gap ν hlamν hνθ
  have hHinf : ℵ₀ ≤ #H := by rw [hHν]; exact hlam0.trans hlamν
  obtain ⟨κ, F, hκ, hF, hU, hdir⟩ := a1_decomp hHinf
  rw [hHν] at hκ hF
  let K : κ → Set G := fun i => ((↑) : H → G) '' F i
  have hKcard : ∀ i, #(K i) < ν := fun i => (mk_image_le).trans_lt (hF i)
  have hKH : ∀ i, K i ⊆ H := by
    rintro i _ ⟨x, -, rfl⟩; exact x.2
  have hKU : ∀ a ∈ H, ∃ i, a ∈ K i := by
    intro a ha
    have : (⟨a, ha⟩ : H) ∈ ⋃ i, F i := by rw [hU]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 this
    exact ⟨i, ⟨a, ha⟩, hi, rfl⟩
  have hKdir : ∀ A : Set G, A ⊆ H → #A < #κ → ∃ i, A ⊆ K i := by
    intro A hAH hA
    have hle : #(((↑) : H → G) ⁻¹' A) ≤ #A :=
      Cardinal.mk_preimage_of_injective _ _ Subtype.val_injective
    obtain ⟨i, hi⟩ := hdir _ (hle.trans_lt hA)
    exact ⟨i, fun a ha => ⟨⟨a, hAH ha⟩, hi (show (⟨a, hAH ha⟩ : H) ∈ _ from ha), rfl⟩⟩
  have hη0 : ℵ₀ ≤ η := hη.1
  have key : ∀ α ∈ S H, ∃ i, α ∈ S (K i) := by
    intro α hα
    have hA : #↥(Z α ∩ H) = η := hα
    rcases lt_or_gt_of_ne (hκ ▸ hτne : #κ ≠ η) with hlt | hgt
    · -- pigeonhole
      let f : ↥(Z α ∩ H) → κ := fun a => Classical.choose (hKU a.1 a.2.2)
      have hf : ∀ a, a.1 ∈ K (f a) := fun a => Classical.choose_spec (hKU a.1 a.2.2)
      obtain ⟨i, hi⟩ := infinite_pigeonhole_card f η (hA.ge) hη0 (by rwa [hη.cof_ord])
      refine ⟨i, ?_⟩
      show #↥(Z α ∩ K i) = η
      apply le_antisymm
      · rw [← hZ α]; exact mk_le_mk_of_subset Set.inter_subset_left
      · refine hi.trans (Cardinal.mk_le_of_injective (f := fun x : ↥(f ⁻¹' {i}) =>
          (⟨x.1.1, x.1.2.1, by have := hf x.1; rw [show f x.1 = i from x.2] at this; exact this⟩ :
            ↥(Z α ∩ K i))) ?_)
        intro x y hxy
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun z : ↥(Z α ∩ K i) => z.1) hxy
    · obtain ⟨i, hi⟩ := hKdir (Z α ∩ H) Set.inter_subset_right (by rw [hA]; exact hgt)
      refine ⟨i, ?_⟩
      show #↥(Z α ∩ K i) = η
      rw [← hA]
      congr 2
      ext a
      exact ⟨fun h => ⟨h.1, hKH i h.2⟩, fun h => ⟨h.1, hi h⟩⟩
  have hκθ : #κ < θ := by
    rw [hκ]; exact (Ordinal.cof_ord_le ν).trans_lt hνθ
  have hsub : S H ⊆ ⋃ i, S (K i) := by
    intro α hα
    obtain ⟨i, hi⟩ := key α hα
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  have hlt : #(⋃ i, S (K i)) < θ :=
    mk_iUnion_le_sum_mk.trans_lt
      (sum_lt_of_isRegular hθ hκθ (fun i => hmin _ (hKcard i)))
  exact absurd ((mk_le_mk_of_subset hsub).trans_lt hlt) (not_lt.2 hθS)


/-! ## Part A2 : Hausdorff-type cardinal arithmetic -/

theorem a2_regular_pow {κ l : Cardinal.{0}} (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ)
    (hl : ∀ c < κ, c ≤ l) : κ ^ ℵ₀ ≤ κ * l ^ ℵ₀ := by
  classical
  let α := κ.ord.ToType
  have hα : #α = κ := by rw [mk_toType, card_ord]
  have hbd : ∀ f : ℕ → α, ∃ b : α, ∀ n, f n < b := by
    intro f
    have h1 : lsub.{0, 0} (fun n => ((ToType.toOrd (f n) : Set.Iio κ.ord) : Ordinal.{0})) < κ.ord :=
      lsub_lt_ord_of_isRegular hκ (by rw [mk_nat]; exact hκ0) (fun n => (ToType.toOrd (f n)).2)
    refine ⟨ToType.mk ⟨_, h1⟩, fun n => ?_⟩
    calc f n = ToType.mk (ToType.toOrd (f n)) := (ToType.mk.apply_symm_apply _).symm
      _ < ToType.mk ⟨_, h1⟩ :=
        ToType.mk.lt_iff_lt.2 (show ((ToType.toOrd (f n) : Set.Iio κ.ord) : Ordinal.{0}) < _ from
          lt_lsub _ n)
  choose b hb using hbd
  let Ψ : (Σ b : α, ℕ → {y : α // y < b}) → (ℕ → α) := fun p n => (p.2 n).1
  have hsurj : Function.Surjective Ψ := fun f => ⟨⟨b f, fun n => ⟨f n, hb f n⟩⟩, rfl⟩
  have h1 : #(ℕ → α) ≤ #(Σ b : α, ℕ → {y : α // y < b}) := mk_le_of_surjective hsurj
  rw [mk_sigma] at h1
  have h2 : (Cardinal.sum fun x : α => #(ℕ → {y : α // y < x})) ≤
      Cardinal.sum fun _ : α => l ^ ℵ₀ := by
    refine sum_le_sum _ _ fun x => ?_
    rw [mk_arrow]
    simp only [Cardinal.lift_id, mk_eq_aleph0]
    refine power_le_power_right (hl _ ?_)
    first | exact Cardinal.mk_Iio_lt x | exact Cardinal.mk_Iio_toType_ord_lt x | exact Ordinal.mk_Iio_lt x
  rw [sum_const'] at h2
  have h3 : #(ℕ → α) = κ ^ ℵ₀ := by
    rw [mk_arrow]
    simp [hα]
  rw [hα] at h2
  rw [← h3]
  exact h1.trans h2

theorem a2_lt_aleph_succ {o : Ordinal.{0}} {c : Cardinal.{0}} (h : c < aleph (o + 1)) :
    c ≤ aleph o := by
  rw [← succ_aleph] at h
  exact Order.lt_succ_iff.1 h

theorem aleph_nat_pow_aleph0 (j : ℕ) :
    (aleph (j : Ordinal.{0})) ^ ℵ₀ = max (aleph (j : Ordinal.{0})) 𝔠 := by
  induction j with
  | zero =>
    simp [aleph_zero, aleph0_power_aleph0, aleph0_le_continuum]
  | succ j ih =>
    have hcast : ((j + 1 : ℕ) : Ordinal.{0}) = (j : Ordinal.{0}) + 1 := by push_cast; rfl
    rw [hcast]
    have hreg := isRegular_aleph_add_one (j : Ordinal.{0})
    have hj0 : ℵ₀ ≤ aleph (j : Ordinal.{0}) := aleph0_le_aleph _
    have hlt : aleph (j : Ordinal.{0}) < aleph ((j : Ordinal.{0}) + 1) := by
      rw [aleph_lt_aleph]; exact Order.lt_add_one_iff.2 le_rfl
    have hk0 : ℵ₀ < aleph ((j : Ordinal.{0}) + 1) := lt_of_le_of_lt hj0 hlt
    have hup := a2_regular_pow hreg hk0 (fun c hc => a2_lt_aleph_succ hc)
    rw [ih] at hup
    have hκ : ℵ₀ ≤ aleph ((j : Ordinal.{0}) + 1) := hk0.le
    have hc0 : (ℵ₀ : Cardinal.{0}) ≤ 𝔠 := aleph0_le_continuum
    have hne : max (aleph (j : Ordinal.{0})) 𝔠 ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le aleph0_pos (hj0.trans (le_max_left _ _)))
    have hmul := mul_eq_max_of_aleph0_le_left hκ hne
    apply le_antisymm
    · refine hup.trans ?_
      rw [hmul]
      exact max_le (le_max_left _ _) (max_le (hlt.le.trans (le_max_left _ _)) (le_max_right _ _))
    · refine max_le (self_le_power _ one_le_aleph0) ?_
      · rw [← two_power_aleph0]
        exact power_le_power_right (ofNat_lt_aleph0.le.trans hκ)

theorem a2_lt_aleph_omega {σ : Cardinal.{0}} (hσ : σ < aleph omega0) : ∃ n : ℕ,
    σ < aleph (n : Ordinal.{0}) := by
  rcases lt_or_ge σ ℵ₀ with h | h
  · exact ⟨0, h.trans_le (aleph0_le_aleph _)⟩
  · obtain ⟨o, rfl⟩ := mem_range_aleph_iff.2 h
    rw [aleph_lt_aleph] at hσ
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hσ
    refine ⟨n + 1, ?_⟩
    rw [aleph_lt_aleph]
    exact_mod_cast Nat.lt_succ_self n

theorem a2_hc_zero.{u} (hc : Cardinal.continuum.{u} < Cardinal.aleph.{u} omega0) :
    Cardinal.continuum.{0} < Cardinal.aleph.{0} omega0 := by
  rw [← Cardinal.lift_lt.{0, u}, lift_continuum, lift_aleph, Ordinal.lift_omega0]
  exact hc

theorem pow_aleph0_lt (hc : 𝔠 < aleph omega0) {σ : Cardinal.{0}} (hσ : σ < aleph omega0) :
    σ ^ ℵ₀ < aleph omega0 := by
  have hc := a2_hc_zero hc
  obtain ⟨n, hn⟩ := a2_lt_aleph_omega hσ
  have h1 : σ ^ ℵ₀ ≤ (aleph (n : Ordinal.{0})) ^ ℵ₀ := power_le_power_right hn.le
  rw [aleph_nat_pow_aleph0] at h1
  exact h1.trans_lt (max_lt (aleph_lt_aleph.2 (Ordinal.natCast_lt_omega0 n)) hc)

theorem pi_enum (m : ℕ) (hm : 𝔠 < aleph (m : Ordinal.{0})) :
    ∃ (ι : Type) (b : ι → ℕ → Ordinal.{0}), #ι = (aleph omega0) ^ ℵ₀ ∧ Function.Injective b ∧
      (∀ i n, b i n < om (m + n + 1)) ∧
      ∀ f : ℕ → Ordinal.{0}, (∀ n, f n < om (m + n + 1)) → ∃ i, b i = f := by
  classical
  let α : ℕ → Type := fun n => (om (m + n + 1)).ToType
  have hcard : ∀ n, #(α n) = kap m n := fun n => by
    simp only [α, om, kap, mk_toType, card_ord]
  have hι : #(∀ n, α n) = Cardinal.prod (kap m) := by
    rw [mk_pi]; congr 1; funext n; exact hcard n
  have hkap_pow : ∀ n, (kap m n) ^ ℵ₀ = kap m n := fun n => by
    unfold kap
    rw [aleph_nat_pow_aleph0]
    refine max_eq_left (hm.le.trans ?_)
    rw [aleph_le_aleph]
    have : m ≤ m + n + 1 := by omega
    exact_mod_cast this
  have hup : #(∀ n, α n) ≤ (aleph omega0) ^ ℵ₀ := by
    rw [hι]
    have : Cardinal.prod (kap m) ≤ Cardinal.prod (fun _ : ℕ => aleph omega0) :=
      prod_le_prod _ _ fun n => by
        unfold kap
        rw [aleph_le_aleph]
        exact (Ordinal.natCast_lt_omega0 _).le
    rw [prod_const', mk_nat] at this
    exact this
  have hne : ∀ k, Nonempty (α k) := fun k => by
    rw [← mk_ne_zero_iff, hcard]
    exact (aleph_pos _).ne'
  have hlow : aleph omega0 ≤ #(∀ n, α n) := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨n, hn⟩ := a2_lt_aleph_omega hcon
    have hinj : #(α n) ≤ #(∀ k, α k) := by
      refine mk_le_of_injective (f := fun x => Function.update (fun k => (hne k).some) n x) ?_
      exact Function.update_injective _ n
    rw [hcard] at hinj
    have : aleph (n : Ordinal.{0}) ≤ kap m n := by
      unfold kap
      rw [aleph_le_aleph]
      have : n ≤ m + n + 1 := by omega
      exact_mod_cast this
    exact absurd (hn.trans_le (this.trans hinj)) (lt_irrefl _)
  have hself : #(ℕ → ∀ n, α n) = #(∀ n, α n) := by
    have e : (ℕ → ∀ n, α n) ≃ ∀ n, (ℕ → α n) := Equiv.piComm (fun (_ : ℕ) n => α n)
    rw [mk_congr e, mk_pi, hι]
    congr 1
    funext n
    rw [mk_arrow]
    simp only [Cardinal.lift_id, mk_eq_aleph0, hcard]
    exact hkap_pow n
  have hcard' : #(∀ n, α n) = (aleph omega0) ^ ℵ₀ := by
    refine le_antisymm hup ?_
    calc (aleph omega0) ^ ℵ₀ ≤ (#(∀ n, α n)) ^ ℵ₀ := power_le_power_right hlow
      _ = #(ℕ → ∀ n, α n) := by rw [mk_arrow]; simp
      _ = #(∀ n, α n) := hself
  refine ⟨∀ n, α n, fun i n => ((ToType.toOrd (i n) : Set.Iio (om (m + n + 1))) : Ordinal.{0}),
    hcard', ?_, ?_, ?_⟩
  · intro i₁ i₂ h
    funext n
    have := congrFun h n
    exact ToType.mk.symm.injective (Subtype.ext this)
  · intro i n
    exact (ToType.toOrd (i n)).2
  · intro f hf
    refine ⟨fun n => ToType.mk ⟨f n, hf n⟩, ?_⟩
    funext n
    simp

theorem lt_pow_aleph_omega : aleph omega0 < (aleph omega0) ^ ℵ₀ := by
  have h := lt_power_cof_ord (aleph0_le_aleph omega0)
  rwa [ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0] at h


/-! ## Part B : pointwise cofinality of products -/

def PiOn (κ : ℕ → Cardinal.{0}) (Y : Set ℕ) (f : ℕ → Ordinal.{0}) : Prop :=
  ∀ n ∈ Y, f n < (κ n).ord

def IsCofFam (κ : ℕ → Cardinal.{0}) (Y : Set ℕ) {ι : Type} (g : ι → ℕ → Ordinal.{0}) : Prop :=
  (∀ i, PiOn κ Y (g i)) ∧ ∀ f, PiOn κ Y f → ∃ i, ∀ n ∈ Y, f n ≤ g i n

noncomputable def dd (κ : ℕ → Cardinal.{0}) (Y : Set ℕ) : Cardinal.{0} :=
  sInf {c | ∃ (ι : Type) (g : ι → ℕ → Ordinal.{0}), #ι = c ∧ IsCofFam κ Y g}

/-- sup of fewer than `c` ordinals below `c.ord` stays below `c.ord`. -/
theorem b_iSup_lt {ι : Type} (f : ι → Ordinal.{0}) {c : Cardinal.{0}} (hc : c.IsRegular)
    (hι : #ι < c) (hf : ∀ i, f i < c.ord) : (⨆ i, f i) < c.ord :=
  Ordinal.iSup_lt_of_lt_cof (by rwa [hc.cof_ord]) hf

theorem b_succ_lt {c : Cardinal.{0}} (hc : c.IsRegular) {x : Ordinal.{0}} (hx : x < c.ord) :
    x + 1 < c.ord :=
  (isSuccLimit_ord hc.aleph0_le).add_one_lt hx

theorem b_ord_pos {c : Cardinal.{0}} (hc : 0 < c) : 0 < c.ord := by
  simpa using hc

theorem exists_cof (κ : ℕ → Cardinal.{0}) (Y : Set ℕ) :
    ∃ (ι : Type) (g : ι → ℕ → Ordinal.{0}), #ι = dd κ Y ∧ IsCofFam κ Y g := by
  classical
  have hne : {c | ∃ (ι : Type) (g : ι → ℕ → Ordinal.{0}), #ι = c ∧ IsCofFam κ Y g}.Nonempty := by
    refine ⟨_, (∀ n : Y, ((κ n).ord).ToType), fun x n =>
      if h : n ∈ Y then typein (α := ((κ n).ord).ToType) (· < ·) (x ⟨n, h⟩) else 0, rfl, ?_, ?_⟩
    · intro x n hn
      simp only [hn, dite_true]
      exact typein_lt_self _
    · intro f hf
      refine ⟨fun n => enum (α := ((κ n).ord).ToType) (· < ·)
        ⟨f n, by rw [type_toType]; exact hf n n.2⟩, fun n hn => ?_⟩
      beta_reduce
      rw [dif_pos hn]
      exact (typein_enum _ _).ge
  exact csInf_mem hne

theorem dd_le {κ : ℕ → Cardinal.{0}} {Y : Set ℕ} {ι : Type} {g : ι → ℕ → Ordinal.{0}}
    (h : IsCofFam κ Y g) : dd κ Y ≤ #ι :=
  csInf_le' ⟨ι, g, rfl, h⟩

theorem dd_mono {κ : ℕ → Cardinal.{0}} (hκ : ∀ n, 0 < κ n) {Y Y' : Set ℕ} (h : Y ⊆ Y') :
    dd κ Y ≤ dd κ Y' := by
  classical
  obtain ⟨ι, g, hι, hg⟩ := exists_cof κ Y'
  rw [← hι]
  refine dd_le ⟨fun i n hn => hg.1 i n (h hn), fun f hf => ?_⟩
  obtain ⟨i, hi⟩ := hg.2 (fun n => if n ∈ Y then f n else 0) (by
    intro n hn
    by_cases hY : n ∈ Y
    · simp only [hY, if_true]; exact hf n hY
    · simp only [hY, if_false]; exact b_ord_pos (hκ n))
  exact ⟨i, fun n hn => by simpa [hn] using hi n (h hn)⟩

theorem b_step1 {κ : ℕ → Cardinal.{0}} (hκ : ∀ n, (κ n).IsRegular ∧ 𝔠 < κ n)
    {θ : Cardinal.{0}} {ι : Type} (hι : #ι ≤ θ) (f : ι → ℕ → Ordinal.{0})
    (hf : ∀ i, PiOn κ Set.univ (f i)) :
    ∃ h : ℕ → Ordinal.{0}, (∀ n, h n < (κ n).ord) ∧
      ∀ i, dd κ {n | h n ≤ f i n} ≤ θ := by
  classical
  have key : ∀ Y : {Y : Set ℕ // θ < dd κ Y}, ∃ hY : ℕ → Ordinal.{0}, PiOn κ Y.1 hY ∧
      ∀ i, ¬ ∀ n ∈ Y.1, hY n ≤ f i n := by
    intro Y
    by_contra hcon
    push Not at hcon
    have hcof : IsCofFam κ Y.1 f :=
      ⟨fun i n _ => hf i n (Set.mem_univ n), fun g hg => by
        obtain ⟨i, hi⟩ := hcon g hg
        exact ⟨i, hi⟩⟩
    exact absurd (dd_le hcof |>.trans hι) (not_le.2 Y.2)
  choose hY hYpi hYnd using key
  let h : ℕ → Ordinal.{0} := fun n => ⨆ Y : {Y : Set ℕ // θ < dd κ Y},
    (if n ∈ Y.1 then hY Y n + 1 else 0)
  have hlt : ∀ n, h n < (κ n).ord := by
    intro n
    refine b_iSup_lt _ (hκ n).1 ?_ ?_
    · calc #{Y : Set ℕ // θ < dd κ Y} ≤ #(Set ℕ) := mk_subtype_le _
        _ = 𝔠 := mk_set_nat
        _ < κ n := (hκ n).2
    · intro Y
      by_cases hn : n ∈ Y.1
      · simp only [hn, if_true]; exact b_succ_lt (hκ n).1 (hYpi Y n hn)
      · simp only [hn, if_false]; exact b_ord_pos (hκ n).1.pos
  refine ⟨h, hlt, fun i => ?_⟩
  by_contra hcon
  have hθY : θ < dd κ {n | h n ≤ f i n} := not_le.1 hcon
  apply hYnd ⟨_, hθY⟩ i
  intro n hn
  have h1 : hY ⟨_, hθY⟩ n + 1 ≤ h n := by
    have : (if n ∈ ({n | h n ≤ f i n} : Set ℕ) then hY ⟨_, hθY⟩ n + 1 else 0) ≤ h n :=
      Ordinal.le_iSup (fun Y : {Y : Set ℕ // θ < dd κ Y} =>
        (if n ∈ Y.1 then hY Y n + 1 else 0)) ⟨_, hθY⟩
    simpa [hn] using this
  exact (lt_add_one _).le.trans (h1.trans hn)

theorem cover {κ : ℕ → Cardinal.{0}} (hκ : ∀ n, (κ n).IsRegular ∧ 𝔠 < κ n)
    {θ : Cardinal.{0}} (hθ : θ.IsRegular) (hcθ : 𝔠 < θ) (hd : ∀ Y, dd κ Y ≠ θ)
    {ι : Type} (hι : #ι ≤ θ) (f : ι → ℕ → Ordinal.{0}) (hf : ∀ i, PiOn κ Set.univ (f i)) :
    ∃ (ι' : Type) (g : ι' → ℕ → Ordinal.{0}), #ι' < θ ∧ (∀ j, PiOn κ Set.univ (g j)) ∧
      ∀ i, ∃ j, ∀ n, f i n < g j n := by
  classical
  obtain ⟨h, hlt, hle⟩ := b_step1 hκ hι f hf
  have hlt' : ∀ i, dd κ {n | h n ≤ f i n} < θ := fun i => (hle i).lt_of_ne (hd _)
  let J := {Y : Set ℕ // dd κ Y < θ}
  have hJ : ∀ Y : J, ∃ (ιY : Type) (gY : ιY → ℕ → Ordinal.{0}), #ιY = dd κ Y.1 ∧
      IsCofFam κ Y.1 gY := fun Y => exists_cof κ Y.1
  choose ιY gY hιY hgY using hJ
  refine ⟨Σ Y : J, ιY Y, fun p n =>
    max (h n) (if n ∈ p.1.1 then gY p.1 p.2 n else 0) + 1, ?_, ?_, ?_⟩
  · rw [mk_sigma]
    have hJc : #J < θ := calc #J ≤ #(Set ℕ) := mk_subtype_le _
        _ = 𝔠 := mk_set_nat
        _ < θ := hcθ
    exact sum_lt_of_isRegular hθ hJc (fun Y => by rw [hιY]; exact Y.2)
  · intro p n _
    apply b_succ_lt (hκ n).1
    refine max_lt (hlt n) ?_
    by_cases hn : n ∈ p.1.1
    · simp only [hn, if_true]; exact (hgY p.1).1 p.2 n hn
    · simp only [hn, if_false]; exact b_ord_pos (hκ n).1.pos
  · intro i
    let Y : J := ⟨_, hlt' i⟩
    obtain ⟨j, hj⟩ := (hgY Y).2 (f i) (fun n hn => hf i n (Set.mem_univ n))
    refine ⟨⟨Y, j⟩, fun n => ?_⟩
    by_cases hn : n ∈ Y.1
    · have := hj n hn
      show f i n < max (h n) (if n ∈ Y.1 then gY Y j n else 0) + 1
      simp only [hn, if_true]
      exact lt_of_le_of_lt (this.trans (le_max_right _ _)) (lt_add_one _)
    · have hn' : f i n < h n := not_le.1 hn
      show f i n < max (h n) (if n ∈ Y.1 then gY Y j n else 0) + 1
      exact lt_of_lt_of_le hn' ((le_max_left _ _).trans le_self_add)

theorem not_union {κ : ℕ → Cardinal.{0}} (hκ : ∀ n, (κ n).IsRegular ∧ 𝔠 < κ n)
    {ι : Type} (hι : #ι ≤ 𝔠) {ι' : ι → Type} (g : ∀ i, ι' i → ℕ → Ordinal.{0})
    (hF : ∀ i, #(ι' i) < dd κ Set.univ) :
    ¬ IsCofFam κ Set.univ (fun p : Σ i, ι' i => g p.1 p.2) := by
  classical
  intro ⟨hpi, hc⟩
  have key : ∀ i, ∃ f : ℕ → Ordinal.{0}, PiOn κ Set.univ f ∧ ∀ j, ¬ ∀ n, f n ≤ g i j n := by
    intro i
    by_contra hcon
    push Not at hcon
    have hcof : IsCofFam κ Set.univ (g i) :=
      ⟨fun j => hpi ⟨i, j⟩, fun f hf => by
        obtain ⟨j, hj⟩ := hcon f hf
        exact ⟨j, fun n _ => hj n⟩⟩
    exact absurd (dd_le hcof) (not_le.2 (hF i))
  choose f hfpi hfnd using key
  let F : ℕ → Ordinal.{0} := fun n => ⨆ i, f i n
  have hF' : PiOn κ Set.univ F := by
    intro n _
    exact b_iSup_lt _ (hκ n).1 (lt_of_le_of_lt hι (hκ n).2) (fun i => hfpi i n (Set.mem_univ n))
  obtain ⟨⟨i, j⟩, hij⟩ := hc F hF'
  exact hfnd i j (fun n => (Ordinal.le_iSup (fun i => f i n) i).trans (hij n (Set.mem_univ n)))


/-! ## Part C : closure operator -/

structure EUSpec (m : ℕ) (E U : ℕ → Ordinal.{0} → Ordinal.{0} → Ordinal.{0}) : Prop where
  E_lt : ∀ n γ ξ, E n γ ξ < om (m + n + 1)
  U_lt : ∀ n γ ζ, U n γ ζ < om (m + n)
  EU : ∀ n γ, γ < om (m + n + 1) → ∀ ζ, ζ < γ → E n γ (U n γ ζ) = ζ

theorem c_om_pos (j : ℕ) : 0 < om j := by
  unfold om
  exact Cardinal.ord_pos.2 (aleph_pos _)

theorem c_om_mono {i j : ℕ} (h : i ≤ j) : om i ≤ om j := by
  unfold om
  apply Cardinal.ord_le_ord.2
  apply aleph_le_aleph.2
  exact_mod_cast h

theorem c_card_om (j : ℕ) : (om j).card = aleph (j : Ordinal.{0}) := by
  unfold om
  exact Cardinal.card_ord _

theorem c_lt_om_iff {x : Ordinal.{0}} {j : ℕ} : x < om j ↔ x.card < aleph (j : Ordinal.{0}) := by
  unfold om
  exact Cardinal.lt_ord

theorem c_card_le_of_lt {n m : ℕ} {γ : Ordinal.{0}} (h : γ < om (m + n + 1)) :
    γ.card ≤ aleph ((m + n : ℕ) : Ordinal.{0}) := by
  rw [c_lt_om_iff] at h
  have : aleph ((m + n + 1 : ℕ) : Ordinal.{0}) = Order.succ (aleph ((m + n : ℕ) : Ordinal.{0})) := by
    rw [Cardinal.succ_aleph, Nat.cast_succ]
  rw [this] at h
  exact Order.lt_succ_iff.1 h

theorem exists_EU (m : ℕ) : ∃ E U : ℕ → Ordinal.{0} → Ordinal.{0} → Ordinal.{0}, EUSpec m E U := by
  have key : ∀ (n : ℕ) (γ : Ordinal.{0}), ∃ f : Ordinal.{0} → Ordinal.{0},
      (∀ ζ, f ζ < om (m + n)) ∧ (γ < om (m + n + 1) → Set.InjOn f (Set.Iio γ)) := by
    intro n γ
    by_cases hγ : γ < om (m + n + 1)
    · have hle : #(Set.Iio γ) ≤ #(Set.Iio (om (m + n))) := by
        rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal, c_card_om]
        exact Cardinal.lift_le.2 (c_card_le_of_lt hγ)
      obtain ⟨g⟩ := (Cardinal.le_def _ _).1 hle
      classical
      refine ⟨fun ζ => if h : ζ < γ then (g ⟨ζ, h⟩).1 else 0, ?_, ?_⟩
      · intro ζ
        by_cases h : ζ < γ
        · simp only [h, dite_true]
          exact (g ⟨ζ, h⟩).2
        · simp only [h, dite_false]
          exact c_om_pos _
      · intro _ a ha b hb hab
        have ha' : a < γ := ha
        have hb' : b < γ := hb
        simp only [ha', hb', dite_true] at hab
        have := g.injective (Subtype.ext hab)
        exact congrArg Subtype.val this
    · exact ⟨fun _ => 0, fun _ => c_om_pos _, fun h => absurd h hγ⟩
  choose f hf1 hf2 using key
  classical
  refine ⟨fun n γ ξ => if h : γ < om (m + n + 1) ∧ ∃ ζ, ζ < γ ∧ f n γ ζ = ξ then
      Classical.choose h.2 else 0, fun n γ ζ => f n γ ζ, ⟨?_, ?_, ?_⟩⟩
  · intro n γ ξ
    by_cases h : γ < om (m + n + 1) ∧ ∃ ζ, ζ < γ ∧ f n γ ζ = ξ
    · simp only [h, and_self, dite_true]
      exact (Classical.choose_spec h.2).1.trans h.1
    · simp only [h, dite_false]
      exact c_om_pos _
  · intro n γ ζ
    exact hf1 n γ ζ
  · intro n γ hγ ζ hζ
    have h : γ < om (m + n + 1) ∧ ∃ ζ', ζ' < γ ∧ f n γ ζ' = f n γ ζ := ⟨hγ, ζ, hζ, rfl⟩
    simp only [h, and_self, dite_true]
    have hs := Classical.choose_spec h.2
    exact hf2 n γ hγ hs.1 hζ hs.2

structure IsClosed (E U : ℕ → Ordinal.{0} → Ordinal.{0} → Ordinal.{0}) (S : Set Ordinal.{0}) :
    Prop where
  succ_mem : ∀ x ∈ S, Order.succ x ∈ S
  E_mem : ∀ n x y, x ∈ S → y ∈ S → E n x y ∈ S
  U_mem : ∀ n x y, x ∈ S → y ∈ S → U n x y ∈ S

/-- one step of the closure -/
def c_step (E U : ℕ → Ordinal.{0} → Ordinal.{0} → Ordinal.{0}) (S : Set Ordinal.{0}) :
    Set Ordinal.{0} :=
  S ∪ Order.succ '' S ∪ (⋃ n, Set.image2 (E n) S S) ∪ (⋃ n, Set.image2 (U n) S S)

/-- closure of `X` -/
noncomputable def cl (E U : ℕ → Ordinal.{0} → Ordinal.{0} → Ordinal.{0}) (X : Set Ordinal.{0}) :
    Set Ordinal.{0} := ⋃ k : ℕ, (c_step E U)^[k] X

theorem c_sub_step (E U) (S : Set Ordinal.{0}) : S ⊆ c_step E U S := by
  intro x hx
  exact Or.inl (Or.inl (Or.inl hx))

theorem c_iter_mono (E U) (X : Set Ordinal.{0}) {a b : ℕ} (h : a ≤ b) :
    (c_step E U)^[a] X ⊆ (c_step E U)^[b] X := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (c_sub_step E U _)

theorem subset_cl (E U) (X : Set Ordinal.{0}) : X ⊆ cl E U X := by
  intro x hx
  exact Set.mem_iUnion.2 ⟨0, hx⟩

theorem isClosed_cl (E U) (X : Set Ordinal.{0}) : IsClosed E U (cl E U X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion.2 ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inl (Or.inr ⟨x, hk, rfl⟩))
  · intro n x y hx hy
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
    obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hy
    refine Set.mem_iUnion.2 ⟨max a b + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨n, ⟨x, c_iter_mono E U X (le_max_left a b) ha, y,
      c_iter_mono E U X (le_max_right a b) hb, rfl⟩⟩))
  · intro n x y hx hy
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
    obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hy
    refine Set.mem_iUnion.2 ⟨max a b + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inr (Set.mem_iUnion.2 ⟨n, ⟨x, c_iter_mono E U X (le_max_left a b) ha, y,
      c_iter_mono E U X (le_max_right a b) hb, rfl⟩⟩)

theorem cl_min {E U} {S X : Set Ordinal.{0}} (hS : IsClosed E U S) (hX : X ⊆ S) :
    cl E U X ⊆ S := by
  have : ∀ k : ℕ, (c_step E U)^[k] X ⊆ S := by
    intro k
    induction k with
    | zero => exact hX
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro x hx
      rcases hx with ((hx | ⟨y, hy, rfl⟩) | hx) | hx
      · exact ih hx
      · exact hS.succ_mem _ (ih hy)
      · obtain ⟨n, a, ha, b, hb, rfl⟩ := Set.mem_iUnion.1 hx |>.imp fun n h => h
        exact hS.E_mem n a b (ih ha) (ih hb)
      · obtain ⟨n, a, ha, b, hb, rfl⟩ := Set.mem_iUnion.1 hx |>.imp fun n h => h
        exact hS.U_mem n a b (ih ha) (ih hb)
  intro x hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
  exact this k hk

theorem cl_mono {E U} {X Y : Set Ordinal.{0}} (h : X ⊆ Y) : cl E U X ⊆ cl E U Y :=
  cl_min (isClosed_cl E U Y) (h.trans (subset_cl E U Y))

theorem c_iUnion_le {ι : Type} [Countable ι] {A : ι → Set Ordinal.{0}} {c : Cardinal.{1}}
    (hc : ℵ₀ ≤ c) (h : ∀ i, #(A i) ≤ c) : #(⋃ i, A i) ≤ c := by
  have h1 := Cardinal.mk_iUnion_le_lift A
  simp only [Cardinal.lift_uzero] at h1
  have h2 : (⨆ i, #(A i)) ≤ c := ciSup_le' h
  have h3 : Cardinal.lift.{1, 0} #ι ≤ c := by
    refine le_trans ?_ hc
    rw [← Cardinal.lift_aleph0.{1, 0}]
    exact Cardinal.lift_le.2 (Cardinal.mk_le_aleph0)
  calc #(⋃ i, A i) ≤ _ := h1
    _ ≤ c * c := mul_le_mul' h3 h2
    _ = c := Cardinal.mul_eq_self hc

theorem c_step_card (E U) (S : Set Ordinal.{0}) : #(c_step E U S) ≤ max #S ℵ₀ := by
  set c : Cardinal.{1} := max #S ℵ₀ with hc
  have hc0 : ℵ₀ ≤ c := le_max_right _ _
  have hSc : #S ≤ c := le_max_left _ _
  have himg : ∀ f : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}, #(Set.image2 f S S) ≤ c := by
    intro f
    calc #(Set.image2 f S S) ≤ #S * #S := Cardinal.mk_image2_le
      _ ≤ c * c := mul_le_mul' hSc hSc
      _ = c := Cardinal.mul_eq_self hc0
  unfold c_step
  have hB : #(Order.succ '' S) ≤ c := Cardinal.mk_image_le.trans hSc
  have hC : #(⋃ n, Set.image2 (E n) S S) ≤ c := c_iUnion_le hc0 (fun n => himg (E n))
  have hD : #(⋃ n, Set.image2 (U n) S S) ≤ c := c_iUnion_le hc0 (fun n => himg (U n))
  have h2 : #(↥(S ∪ Order.succ '' S : Set Ordinal.{0})) ≤ c :=
    (Cardinal.mk_union_le _ _).trans ((add_le_add hSc hB).trans_eq (Cardinal.add_eq_self hc0))
  have h3 : #(↥(S ∪ Order.succ '' S ∪ ⋃ n, Set.image2 (E n) S S : Set Ordinal.{0})) ≤ c :=
    (Cardinal.mk_union_le _ _).trans ((add_le_add h2 hC).trans_eq (Cardinal.add_eq_self hc0))
  exact (Cardinal.mk_union_le _ _).trans ((add_le_add h3 hD).trans_eq (Cardinal.add_eq_self hc0))

theorem card_cl_le (E U) (X : Set Ordinal.{0}) : #(cl E U X) ≤ max #X ℵ₀ := by
  have hk : ∀ k : ℕ, #((c_step E U)^[k] X) ≤ max #X ℵ₀ := by
    intro k
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine (c_step_card E U _).trans ?_
      exact max_le ih (le_max_right _ _)
  exact c_iUnion_le (le_max_right _ _) hk

theorem c_om_lt_Om (j : ℕ) : om j < Om := by
  unfold om Om
  apply Cardinal.ord_lt_ord.2
  apply aleph_lt_aleph.2
  exact Ordinal.natCast_lt_omega0 j

theorem c_Om_limit : Order.IsSuccLimit Om := by
  unfold Om
  exact Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph _)

theorem cl_subset_Iio {m : ℕ} {E U} (h : EUSpec m E U) {X : Set Ordinal.{0}}
    (hX : X ⊆ Set.Iio Om) : cl E U X ⊆ Set.Iio Om := by
  refine cl_min ⟨?_, ?_, ?_⟩ hX
  · intro x hx
    exact c_Om_limit.succ_lt hx
  · intro n x y _ _
    exact (h.E_lt n x y).trans (c_om_lt_Om _)
  · intro n x y _ _
    exact (h.U_lt n x y).trans (c_om_lt_Om _)

theorem chi_lt (m n : ℕ) {X : Set Ordinal.{0}} (hX : #X ≤ Cardinal.lift.{1} (aleph (m : Ordinal.{0}))) :
    sSup (X ∩ Set.Iio (om (m + n + 1))) < om (m + n + 1) := by
  have hreg : (aleph ((m + n + 1 : ℕ) : Ordinal.{0})).IsRegular := by
    rw [Nat.cast_succ]
    exact isRegular_aleph_add_one _
  apply Ordinal.sSup_lt_of_lt_cof
  · have hc : (om (m + n + 1)).cof = aleph ((m + n + 1 : ℕ) : Ordinal.{0}) := hreg.cof_ord
    rw [← Ordinal.lift_cof, hc]
    calc #(↥(X ∩ Set.Iio (om (m + n + 1)) : Set Ordinal.{0})) ≤ #X := Cardinal.mk_le_mk_of_subset Set.inter_subset_left
      _ ≤ Cardinal.lift.{1} (aleph (m : Ordinal.{0})) := hX
      _ < Cardinal.lift.{1} (aleph ((m + n + 1 : ℕ) : Ordinal.{0})) := by
        apply Cardinal.lift_lt.2
        apply aleph_lt_aleph.2
        exact_mod_cast (by omega : m < m + n + 1)
  · intro i hi
    exact hi.2

theorem dagger {m : ℕ} {E U} (h : EUSpec m E U) {X X' : Set Ordinal.{0}}
    (hX : IsClosed E U X) (hX' : IsClosed E U X') (hsub : X ⊆ X') (hX'lt : X' ⊆ Set.Iio Om)
    (hm : Set.Iio (om m) ⊆ X)
    (hχ : ∀ n, sSup (X ∩ Set.Iio (om (m + n + 1))) = sSup (X' ∩ Set.Iio (om (m + n + 1)))) :
    X' ⊆ X := by
  have P : ∀ n : ℕ, ∀ x ∈ X', x < om (m + n) → x ∈ X := by
    intro n
    induction n with
    | zero =>
      intro x _ hx
      exact hm (by simpa using hx)
    | succ n ih =>
      intro x hxX' hx
      have hlim : Order.IsSuccLimit (om (m + n + 1)) := by
        unfold om
        exact Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph _)
      have hx' : x < om (m + n + 1) := hx
      have hsx : Order.succ x < om (m + n + 1) := hlim.succ_lt hx'
      have hbdd : BddAbove (X' ∩ Set.Iio (om (m + n + 1))) := ⟨om (m + n + 1), fun y hy => hy.2.le⟩
      have h1 : Order.succ x ≤ sSup (X' ∩ Set.Iio (om (m + n + 1))) :=
        le_csSup hbdd ⟨hX'.succ_mem x hxX', hsx⟩
      have h2 : x < sSup (X ∩ Set.Iio (om (m + n + 1))) := by
        rw [hχ n]
        exact lt_of_lt_of_le (Order.lt_succ x) h1
      have hne : (X ∩ Set.Iio (om (m + n + 1))).Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne, csSup_empty] at h2
        exact not_lt_bot h2
      obtain ⟨γ, ⟨hγX, hγκ⟩, hxγ⟩ := exists_lt_of_lt_csSup hne h2
      have hγκ' : γ < om (m + n + 1) := hγκ
      have hu : U n γ x ∈ X' := hX'.U_mem n γ x (hsub hγX) hxX'
      have hu2 : U n γ x ∈ X := ih _ hu (h.U_lt n γ x)
      have := hX.E_mem n γ _ hγX hu2
      rwa [h.EU n γ hγκ' x hxγ] at this
  intro x hx
  have hxO := hX'lt hx
  have hcard : x.card < aleph omega0 := by
    unfold Om at hxO
    exact Cardinal.lt_ord.1 hxO
  rw [Cardinal.aleph_limit Ordinal.isSuccLimit_omega0] at hcard
  have hne0 : Nonempty (Set.Iio omega0) := ⟨⟨0, Ordinal.omega0_pos⟩⟩
  have hbd : BddAbove (Set.range fun a : Set.Iio omega0 => aleph (a : Ordinal.{0})) :=
    Cardinal.bddAbove_of_small
  obtain ⟨⟨a, ha⟩, hlt⟩ := (lt_ciSup_iff hbd).1 hcard
  obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.1 ha
  have hxj : x < om j := c_lt_om_iff.2 hlt
  exact P j x hx (hxj.trans_le (c_om_mono (Nat.le_add_left j m)))


/-! ## Part E1 : the interval lemma -/

section E1basic
open Set

open scoped Classical in
noncomputable def chiT (m : ℕ) (X : Set Ordinal.{0}) (n : ℕ) : Ordinal.{0} :=
  if sSup (X ∩ Iio (om (m + n + 1))) < om (m + n + 1) then sSup (X ∩ Iio (om (m + n + 1))) else 0

theorem om_isSuccLimit (j : ℕ) : IsSuccLimit (om j) :=
  Cardinal.isSuccLimit_ord (aleph0_le_aleph _)

theorem om_pos (j : ℕ) : 0 < om j := (om_isSuccLimit j).bot_lt

theorem om_lt_Om (j : ℕ) : om j < Om := by
  unfold om Om
  rw [Cardinal.ord_lt_ord, aleph_lt_aleph]
  exact Ordinal.nat_lt_omega0 j

theorem om_mono {i j : ℕ} (h : i ≤ j) : om i ≤ om j := by
  unfold om
  rw [Cardinal.ord_le_ord, aleph_le_aleph]
  exact_mod_cast h

theorem Om_isSuccLimit : IsSuccLimit Om := Cardinal.isSuccLimit_ord (aleph0_le_aleph _)

theorem mk_Iio_om (m : ℕ) : #(Iio (om m)) = Cardinal.lift.{1} (aleph (m : Ordinal.{0})) := by
  rw [Cardinal.mk_Iio_ordinal]
  unfold om
  rw [Cardinal.card_ord]

theorem chiT_lt (m : ℕ) (X : Set Ordinal.{0}) (n : ℕ) : chiT m X n < om (m + n + 1) := by
  unfold chiT
  split_ifs with h
  · exact h
  · exact om_pos _

theorem chiT_eq {m : ℕ} {X : Set Ordinal.{0}} (hX : #X ≤ Cardinal.lift.{1} (aleph (m : Ordinal.{0})))
    (n : ℕ) : chiT m X n = sSup (X ∩ Iio (om (m + n + 1))) := by
  unfold chiT
  rw [if_pos]
  exact chi_lt m n hX

theorem e1_exists_family {ι : Type} (cl' : Set Ordinal.{0} → Set Ordinal.{0})
    (base : ι → Set Ordinal.{0}) (pick : (ι → Set Ordinal.{0}) → ι → ℕ → Ordinal.{0}) :
    ∃ XX : Ordinal.{0} → ι → Set Ordinal.{0}, ∀ ξ α, XX ξ α =
      cl' (base α) ∪ ⋃ ζ, ⋃ (_ : ζ < ξ), cl' (XX ζ α ∪ Set.range (pick (XX ζ) α)) := by
  refine ⟨WellFounded.fix (C := fun _ => ι → Set Ordinal.{0}) Ordinal.lt_wf
    (fun ξ rec α => cl' (base α) ∪ ⋃ ζ, ⋃ (h : ζ < ξ),
      cl' (rec ζ h α ∪ Set.range (pick (rec ζ h) α))), ?_⟩
  intro ξ α
  rw [WellFounded.fix_eq]

end E1basic

section E1key
open Set

structure KeyHyp {ι : Type} (m : ℕ) (E U : ℕ → Ordinal.{0} → Ordinal.{0} → Ordinal.{0})
    (η : Cardinal.{0}) (b : ι → ℕ → Ordinal.{0}) (XX : Ordinal.{0} → ι → Set Ordinal.{0})
    (gg : Ordinal.{0} → ι → ℕ → Ordinal.{0}) : Prop where
  EU : EUSpec m E U
  hη : ℵ₀ < η
  hηm : η ≤ aleph (m : Ordinal.{0})
  hb : ∀ α n, b α n < om (m + n + 1)
  hXX : ∀ ξ α, XX ξ α = cl E U (Iio (om m) ∪ range (b α)) ∪
    ⋃ ζ, ⋃ (_ : ζ < ξ), cl E U (XX ζ α ∪ range (gg ζ α))
  gt : ∀ ζ α n, chiT m (XX ζ α) n < gg ζ α n
  lt : ∀ ζ α n, gg ζ α n < om (m + n + 1)

namespace KeyHyp

variable {ι : Type} {m : ℕ} {E U : ℕ → Ordinal.{0} → Ordinal.{0} → Ordinal.{0}} {η : Cardinal.{0}}
  {b : ι → ℕ → Ordinal.{0}} {XX : Ordinal.{0} → ι → Set Ordinal.{0}}
  {gg : Ordinal.{0} → ι → ℕ → Ordinal.{0}}
  (h : KeyHyp m E U η b XX gg)
include h

theorem base_subset (ξ : Ordinal.{0}) (α : ι) :
    cl E U (Iio (om m) ∪ range (b α)) ⊆ XX ξ α := by
  rw [h.hXX ξ α]; exact subset_union_left

theorem T_subset {ζ ξ : Ordinal.{0}} {α : ι} (hlt : ζ < ξ) :
    cl E U (XX ζ α ∪ range (gg ζ α)) ⊆ XX ξ α := by
  rw [h.hXX ξ α]
  intro x hx
  right
  exact mem_iUnion₂.2 ⟨ζ, hlt, hx⟩

theorem mono {ζ ξ : Ordinal.{0}} (α : ι) (hle : ζ ≤ ξ) : XX ζ α ⊆ XX ξ α := by
  intro x hx
  rw [h.hXX ζ α] at hx
  rw [h.hXX ξ α]
  rcases hx with hx | hx
  · exact Or.inl hx
  · right
    obtain ⟨z, hz, hx⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨z, lt_of_lt_of_le hz hle, hx⟩

theorem gen_subset {ζ ξ : Ordinal.{0}} {α : ι} (hlt : ζ < ξ) : range (gg ζ α) ⊆ XX ξ α :=
  fun x hx => h.T_subset hlt (subset_cl E U _ (Or.inr hx))

theorem base_gen (ξ : Ordinal.{0}) (α : ι) : Iio (om m) ∪ range (b α) ⊆ XX ξ α :=
  (subset_cl E U _).trans (h.base_subset ξ α)

theorem T_mono {ζ ζ' : Ordinal.{0}} (α : ι) (hle : ζ ≤ ζ') :
    cl E U (XX ζ α ∪ range (gg ζ α)) ⊆ cl E U (XX ζ' α ∪ range (gg ζ' α)) := by
  apply cl_min (isClosed_cl E U _)
  intro x hx
  rcases hx with hx | hx
  · exact subset_cl E U _ (Or.inl (h.mono α hle hx))
  · rcases eq_or_lt_of_le hle with heq | hlt
    · subst heq; exact subset_cl E U _ (Or.inr hx)
    · exact subset_cl E U _ (Or.inl (h.gen_subset hlt hx))

theorem mem_cases {ξ : Ordinal.{0}} {α : ι} {x : Ordinal.{0}} (hx : x ∈ XX ξ α) :
    x ∈ cl E U (Iio (om m) ∪ range (b α)) ∨
      ∃ ζ, ζ < ξ ∧ x ∈ cl E U (XX ζ α ∪ range (gg ζ α)) := by
  rw [h.hXX ξ α] at hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · right
    obtain ⟨z, hz, hx⟩ := mem_iUnion₂.1 hx
    exact ⟨z, hz, hx⟩

theorem base_le_T (ζ : Ordinal.{0}) (α : ι) :
    cl E U (Iio (om m) ∪ range (b α)) ⊆ cl E U (XX ζ α ∪ range (gg ζ α)) :=
  fun x hx => subset_cl E U _ (Or.inl (h.base_subset ζ α hx))

theorem pair {ξ : Ordinal.{0}} {α : ι} {x y : Ordinal.{0}} (hx : x ∈ XX ξ α) (hy : y ∈ XX ξ α) :
    ∃ C, IsClosed E U C ∧ C ⊆ XX ξ α ∧ x ∈ C ∧ y ∈ C := by
  rcases h.mem_cases hx with hx | ⟨ζ, hζ, hx⟩ <;> rcases h.mem_cases hy with hy | ⟨ζ', hζ', hy⟩
  · exact ⟨_, isClosed_cl E U _, h.base_subset ξ α, hx, hy⟩
  · exact ⟨_, isClosed_cl E U _, h.T_subset hζ', h.base_le_T ζ' α hx, hy⟩
  · exact ⟨_, isClosed_cl E U _, h.T_subset hζ, hx, h.base_le_T ζ α hy⟩
  · rcases le_total ζ ζ' with hle | hle
    · exact ⟨_, isClosed_cl E U _, h.T_subset hζ', h.T_mono α hle hx, hy⟩
    · exact ⟨_, isClosed_cl E U _, h.T_subset hζ, hx, h.T_mono α hle hy⟩

theorem closed (ξ : Ordinal.{0}) (α : ι) : IsClosed E U (XX ξ α) where
  succ_mem x hx := by
    obtain ⟨C, hC, hsub, hxC, -⟩ := h.pair hx hx
    exact hsub (hC.succ_mem x hxC)
  E_mem n x y hx hy := by
    obtain ⟨C, hC, hsub, hxC, hyC⟩ := h.pair hx hy
    exact hsub (hC.E_mem n x y hxC hyC)
  U_mem n x y hx hy := by
    obtain ⟨C, hC, hsub, hxC, hyC⟩ := h.pair hx hy
    exact hsub (hC.U_mem n x y hxC hyC)

theorem subset_Iio (ξ : Ordinal.{0}) (α : ι) : XX ξ α ⊆ Iio Om := by
  induction ξ using Ordinal.induction with
  | h ξ IH =>
    rw [h.hXX ξ α]
    have hb : (Iio (om m) ∪ range (b α)) ⊆ Iio Om := by
      rintro x (hx | ⟨n, rfl⟩)
      · exact hx.trans (om_lt_Om m)
      · exact (h.hb α n).trans (om_lt_Om _)
    intro x hx
    rcases hx with hx | hx
    · exact cl_subset_Iio h.EU hb hx
    · obtain ⟨z, hz, hx⟩ := mem_iUnion₂.1 hx
      refine cl_subset_Iio h.EU ?_ hx
      rintro y (hy | ⟨n, rfl⟩)
      · exact IH z hz hy
      · exact (h.lt z α n).trans (om_lt_Om _)


theorem size (α : ι) : ∀ ξ : Ordinal.{0}, ξ ≤ η.ord →
    #(XX ξ α) ≤ Cardinal.lift.{1} (aleph (m : Ordinal.{0})) := by
  intro ξ
  induction ξ using Ordinal.induction with
  | h ξ IH =>
    intro hξ
    set A : Cardinal.{1} := Cardinal.lift.{1} (aleph (m : Ordinal.{0})) with hA
    have hA0 : ℵ₀ ≤ A := Cardinal.aleph0_le_lift.2 (aleph0_le_aleph _)
    have hcount : ∀ S : Set Ordinal.{0}, #S ≤ A → #(cl E U S) ≤ A :=
      fun S hS => (card_cl_le E U S).trans (max_le hS hA0)
    have hrange : ∀ g : ℕ → Ordinal.{0}, #(range g) ≤ A :=
      fun g => ((Set.countable_range g).le_aleph0).trans hA0
    have hbase : #(cl E U (Iio (om m) ∪ range (b α))) ≤ A := by
      apply hcount
      refine (Cardinal.mk_union_le _ _).trans ?_
      rw [mk_Iio_om]
      exact Cardinal.add_le_of_le hA0 le_rfl (hrange _)
    rw [h.hXX ξ α]
    refine (Cardinal.mk_union_le _ _).trans ?_
    refine Cardinal.add_le_of_le hA0 hbase ?_
    have heq : (⋃ ζ, ⋃ (_ : ζ < ξ), cl E U (XX ζ α ∪ range (gg ζ α))) =
        ⋃ ζ : Iio ξ, cl E U (XX ζ α ∪ range (gg (ζ : Ordinal.{0}) α)) := by
      ext x
      simp only [mem_iUnion, mem_Iio, exists_prop, Subtype.exists]
    rw [heq]
    refine (Cardinal.mk_iUnion_le _).trans ?_
    have h1 : #(Iio ξ) ≤ A := by
      rw [Cardinal.mk_Iio_ordinal, hA]
      apply Cardinal.lift_le.2
      calc ξ.card ≤ (η.ord).card := Ordinal.card_le_card hξ
        _ = η := Cardinal.card_ord η
        _ ≤ _ := h.hηm
    have h2 : (⨆ ζ : Iio ξ, #(cl E U (XX ζ α ∪ range (gg (ζ : Ordinal.{0}) α)))) ≤ A := by
      apply ciSup_le'
      intro ζ
      apply hcount
      refine (Cardinal.mk_union_le _ _).trans ?_
      exact Cardinal.add_le_of_le hA0 (IH ζ ζ.2 (ζ.2.le.trans hξ)) (hrange _)
    calc _ ≤ A * A := mul_le_mul' h1 h2
      _ = A := Cardinal.mul_eq_self hA0

theorem exists_lt_of_mem {α : ι} {x : Ordinal.{0}} (hx : x ∈ XX η.ord α) :
    ∃ ξ, ξ < η.ord ∧ x ∈ XX ξ α := by
  have hlim : IsSuccLimit η.ord := Cardinal.isSuccLimit_ord h.hη.le
  rcases h.mem_cases hx with hx | ⟨ζ, hζ, hx⟩
  · exact ⟨0, hlim.bot_lt, h.base_subset 0 α hx⟩
  · exact ⟨Order.succ ζ, hlim.succ_lt hζ, h.T_subset (Order.lt_succ ζ) hx⟩

theorem chiT_XX {ξ : Ordinal.{0}} {α : ι} (hξ : ξ ≤ η.ord) (n : ℕ) :
    chiT m (XX ξ α) n = sSup (XX ξ α ∩ Iio (om (m + n + 1))) :=
  chiT_eq (h.size α ξ hξ) n

theorem gg_mono {ζ ξ : Ordinal.{0}} {α : ι} (hζ : ζ ≤ ξ) (hξ : ξ < η.ord) (n : ℕ) :
    gg ζ α n ≤ gg ξ α n := by
  rcases eq_or_lt_of_le hζ with rfl | hlt
  · exact le_rfl
  · have hmem : gg ζ α n ∈ XX ξ α := h.gen_subset hlt ⟨n, rfl⟩
    have hlt1 : gg ζ α n < om (m + n + 1) := h.lt ζ α n
    have hs : Order.succ (gg ζ α n) ∈ XX ξ α := (h.closed ξ α).succ_mem _ hmem
    have hs1 : Order.succ (gg ζ α n) < om (m + n + 1) := (om_isSuccLimit _).succ_lt hlt1
    have h5 : Order.succ (gg ζ α n) ≤ sSup (XX ξ α ∩ Iio (om (m + n + 1))) :=
      le_csSup ⟨om (m + n + 1), fun x hx => hx.2.le⟩ ⟨hs, hs1⟩
    have h6 := h.gt ξ α n
    rw [h.chiT_XX hξ.le n] at h6
    exact ((Order.lt_succ _).trans_le h5 |>.trans h6).le

theorem key (α : ι) (I : Set Ordinal.{0}) (hI1 : ∀ ξ ∈ I, ξ < η.ord)
    (hI2 : ∀ ζ, ζ < η.ord → ∃ ξ ∈ I, ζ ≤ ξ) :
    range (b α) ⊆ cl E U (Iio (om m) ∪ ⋃ ξ ∈ I, range (gg ξ α)) := by
  set X := XX η.ord α with hXdef
  set X' := cl E U (Iio (om m) ∪ ⋃ ξ ∈ I, range (gg ξ α)) with hX'def
  have hXc : IsClosed E U X := h.closed _ _
  have hX'c : IsClosed E U X' := isClosed_cl E U _
  have hgen : (Iio (om m) ∪ ⋃ ξ ∈ I, range (gg ξ α)) ⊆ X := by
    rintro x (hx | hx)
    · exact h.base_gen _ _ (Or.inl hx)
    · obtain ⟨ξ, hξ, hx⟩ := mem_iUnion₂.1 hx
      exact h.gen_subset (hI1 ξ hξ) hx
  have hX'X : X' ⊆ X := cl_min hXc hgen
  have hX'lt : X' ⊆ Iio Om := by
    apply cl_subset_Iio h.EU
    rintro x (hx | hx)
    · exact hx.trans (om_lt_Om m)
    · obtain ⟨ξ, hξ, ⟨n, rfl⟩⟩ := mem_iUnion₂.1 hx
      exact (h.lt ξ α n).trans (om_lt_Om _)
  have hm' : Iio (om m) ⊆ X' := fun x hx => subset_cl E U _ (Or.inl hx)
  have hXlt : X ⊆ Iio Om := h.subset_Iio _ _
  have hχ : ∀ n, sSup (X' ∩ Iio (om (m + n + 1))) = sSup (X ∩ Iio (om (m + n + 1))) := by
    intro n
    have bdd : ∀ S : Set Ordinal.{0}, BddAbove (S ∩ Iio (om (m + n + 1))) :=
      fun S => ⟨om (m + n + 1), fun x hx => hx.2.le⟩
    apply le_antisymm
    · exact csSup_le_csSup' (bdd X) (inter_subset_inter_left _ hX'X)
    · apply csSup_le'
      rintro x ⟨hxX, hxk⟩
      obtain ⟨ξ, hξ, hxξ⟩ := h.exists_lt_of_mem hxX
      obtain ⟨ξ', hξ'I, hle⟩ := hI2 ξ hξ
      have h1 : x ≤ sSup (XX ξ α ∩ Iio (om (m + n + 1))) := le_csSup (bdd _) ⟨hxξ, hxk⟩
      have h2 := h.gt ξ α n
      rw [h.chiT_XX hξ.le n] at h2
      have h3 := h.gg_mono (α := α) hle (hI1 ξ' hξ'I) n
      have h4 : gg ξ' α n ∈ X' ∩ Iio (om (m + n + 1)) :=
        ⟨subset_cl E U _ (Or.inr (mem_iUnion₂.2 ⟨ξ', hξ'I, ⟨n, rfl⟩⟩)), h.lt ξ' α n⟩
      exact (h1.trans_lt h2).le.trans (h3.trans (le_csSup (bdd _) h4))
  have hsub := dagger h.EU hX'c hXc hX'X hXlt hm' hχ
  rintro x ⟨n, rfl⟩
  exact hsub (h.base_gen _ _ (Or.inr ⟨n, rfl⟩))

end KeyHyp

end E1key

section E1outer
open Set

theorem kap_regular (m n : ℕ) : (kap m n).IsRegular := by
  have : ((m + n + 1 : ℕ) : Ordinal.{0}) = Order.succ ((m + n : ℕ) : Ordinal.{0}) := by
    rw [Nat.cast_succ, Order.succ_eq_add_one]
  unfold kap
  rw [this]
  exact Cardinal.isRegular_aleph_succ _

theorem c_lt_kap {m : ℕ} (hm : 𝔠 < aleph (m : Ordinal.{0})) (n : ℕ) : 𝔠 < kap m n := by
  refine hm.trans_le ?_
  unfold kap
  rw [aleph_le_aleph]
  exact_mod_cast (by omega : m ≤ m + n + 1)

theorem e1_dtot {m : ℕ} (hm : 𝔠 < aleph (m : Ordinal.{0})) {θ : Cardinal.{0}}
    (hθ : θ.IsRegular) (hcθ : 𝔠 < θ) (hno : ∀ Y, dd (kap m) Y ≠ θ) {ι : Type} (hι : #ι ≤ θ)
    (f : ι → ℕ → Ordinal.{0}) :
    ∃ (J : Type) (g : J → ℕ → Ordinal.{0}) (s : ι → J), #J < θ ∧
      (∀ j n, g j n < om (m + n + 1)) ∧
      ((∀ α n, f α n < om (m + n + 1)) → ∀ α n, f α n < g (s α) n) := by
  classical
  by_cases hf : ∀ α n, f α n < om (m + n + 1)
  · have hκ : ∀ n, (kap m n).IsRegular ∧ 𝔠 < kap m n :=
      fun n => ⟨kap_regular m n, c_lt_kap hm n⟩
    obtain ⟨ι', g, hι', hg, hcov⟩ := cover hκ hθ hcθ hno hι f (fun i n _ => hf i n)
    choose s hs using hcov
    exact ⟨ι', g, s, hι', fun j n => hg j n (mem_univ n), fun _ α n => hs α n⟩
  · refine ⟨PUnit, fun _ _ => 0, fun _ => PUnit.unit, ?_, fun _ n => om_pos _, fun h => absurd h hf⟩
    rw [Cardinal.mk_punit]
    exact lt_of_lt_of_le Cardinal.one_lt_aleph0 hθ.aleph0_le

theorem e1_card_T {E U : ℕ → Ordinal.{0} → Ordinal.{0} → Ordinal.{0}} {G : Type}
    (gfun : G → ℕ → Ordinal.{0}) (H : Set G) (m : ℕ) :
    #(cl E U (Iio (om m) ∪ ⋃ x ∈ H, range (gfun x))) ≤
      Cardinal.lift.{1} (aleph (m : Ordinal.{0}) + #H * ℵ₀ + ℵ₀) := by
  refine (card_cl_le E U _).trans (max_le ?_ ?_)
  · refine (Cardinal.mk_union_le _ _).trans ?_
    rw [mk_Iio_om]
    have heq : (⋃ x ∈ H, range (gfun x)) = range (fun p : H × ℕ => gfun p.1 p.2) := by
      ext y
      simp only [mem_iUnion, mem_range, Prod.exists, Subtype.exists, exists_prop]
    rw [heq]
    have h1 : #(range (fun p : H × ℕ => gfun p.1 p.2)) ≤ Cardinal.lift.{1} (#H * ℵ₀) := by
      have := Cardinal.mk_range_le_lift (f := fun p : H × ℕ => gfun p.1 p.2)
      simpa [Cardinal.mk_prod] using this
    calc _ ≤ Cardinal.lift.{1} (aleph (m : Ordinal.{0})) + Cardinal.lift.{1} (#H * ℵ₀) :=
          add_le_add le_rfl h1
      _ ≤ _ := by
          rw [← Cardinal.lift_add]
          exact Cardinal.lift_le.2 (le_self_add)
  · exact Cardinal.aleph0_le_lift.2 (le_add_self)

end E1outer

section E1main
open Set

theorem interval {m : ℕ} (hm : 𝔠 < aleph (m : Ordinal.{0})) {θ η : Cardinal.{0}}
    (hθ : θ.IsRegular) (hlam : aleph omega0 < θ) (hθτ : θ ≤ (aleph omega0) ^ ℵ₀)
    (hη : η.IsRegular) (hωη : ℵ₀ < η) (hηm : η ≤ aleph (m : Ordinal.{0}))
    (gap : ∀ ν : Cardinal.{0}, aleph omega0 ≤ ν → ν < θ → (ν.ord).cof ≠ η) :
    ∃ Y : Set ℕ, dd (kap m) Y = θ := by
  classical
  by_contra hno
  push_neg at hno
  have hmω : aleph (m : Ordinal.{0}) < aleph omega0 := by
    rw [aleph_lt_aleph]; exact Ordinal.natCast_lt_omega0 m
  have hcω : 𝔠 < aleph omega0 := hm.trans hmω
  have hcθ : 𝔠 < θ := hcω.trans hlam
  have hηθ : η < θ := (hηm.trans_lt hmω).trans hlam
  obtain ⟨ι₀, b₀, hι₀, hb₀i, hb₀l, -⟩ := pi_enum m hm
  obtain ⟨emb⟩ : Nonempty (θ.out ↪ ι₀) := by
    rw [← Cardinal.le_def, Cardinal.mk_out, hι₀]; exact hθτ
  let ι : Type := θ.out
  let b : ι → ℕ → Ordinal.{0} := fun α => b₀ (emb α)
  have hbi : Function.Injective b := hb₀i.comp emb.injective
  have hbl : ∀ α n, b α n < om (m + n + 1) := fun α n => hb₀l _ n
  have hιθ : #ι = θ := Cardinal.mk_out θ
  have hD := fun f : ι → ℕ → Ordinal.{0} => e1_dtot hm hθ hcθ hno hιθ.le f
  choose J g s hJ hg hs using hD
  obtain ⟨E, U, hEU⟩ := exists_EU m
  let pick : (ι → Set Ordinal.{0}) → ι → ℕ → Ordinal.{0} := fun X α n =>
    g (fun β => chiT m (X β)) (s (fun β => chiT m (X β)) α) n
  obtain ⟨XX, hXX⟩ := e1_exists_family (cl E U) (fun α => Iio (om m) ∪ range (b α)) pick
  let gg : Ordinal.{0} → ι → ℕ → Ordinal.{0} := fun ζ α n => pick (XX ζ) α n
  have hK : KeyHyp m E U η b XX gg := by
    refine ⟨hEU, hωη, hηm, hbl, hXX, ?_, ?_⟩
    · intro ζ α n
      exact hs (fun β => chiT m (XX ζ β)) (fun β n => chiT_lt m _ n) α n
    · intro ζ α n
      exact hg _ _ n
  let ordOf : η.ord.ToType → Ordinal.{0} := fun ξ => Ordinal.typein (α := η.ord.ToType) (· < ·) ξ
  let F : Ordinal.{0} → ι → ℕ → Ordinal.{0} := fun ζ β => chiT m (XX ζ β)
  let G : Type := Σ ξ : η.ord.ToType, J (F (ordOf ξ))
  let gfun : G → ℕ → Ordinal.{0} := fun x => g (F (ordOf x.1)) x.2
  let Z : ι → Set G := fun α =>
    range (fun ξ : η.ord.ToType => (⟨ξ, s (F (ordOf ξ)) α⟩ : G))
  have hZ : ∀ α, #(Z α) = η := by
    intro α
    have hinj : Function.Injective
        (fun ξ : η.ord.ToType => (⟨ξ, s (F (ordOf ξ)) α⟩ : G)) :=
      fun a b hab => congrArg Sigma.fst hab
    rw [Cardinal.mk_range_eq _ hinj, Cardinal.mk_toType, Cardinal.card_ord]
  have hG : #G < θ := by
    rw [Cardinal.mk_sigma]
    refine Cardinal.sum_lt_of_isRegular hθ ?_ (fun ξ => hJ _)
    rw [Cardinal.mk_toType, Cardinal.card_ord]
    exact hηθ
  have hS : ∀ H : Set G, #H < aleph omega0 → #{α | #↥(Z α ∩ H) = η} < θ := by
    intro H hH
    set T : Set Ordinal.{0} := cl E U (Iio (om m) ∪ ⋃ x ∈ H, range (gfun x)) with hT
    have hmem : ∀ α, #↥(Z α ∩ H) = η → ∀ n, b α n ∈ T := by
      intro α hα
      let I : Set Ordinal.{0} :=
        {ζ | ∃ ξ : η.ord.ToType, ordOf ξ = ζ ∧ (⟨ξ, s (F (ordOf ξ)) α⟩ : G) ∈ H}
      have hI1 : ∀ ζ ∈ I, ζ < η.ord := by
        rintro ζ ⟨ξ, rfl, -⟩
        exact Ordinal.typein_lt_self ξ
      have hI2 : ∀ ζ, ζ < η.ord → ∃ ξ ∈ I, ζ ≤ ξ := by
        intro ζ hζ
        by_contra hcon
        push_neg at hcon
        obtain ⟨i, hi⟩ : ∃ i : η.ord.ToType, ordOf i = ζ :=
          Ordinal.typein_surj (α := η.ord.ToType) (· < ·) (o := ζ) (by simpa using hζ)
        have hsub : Z α ∩ H ⊆ range (fun ξ : Iio i => (⟨ξ.1, s (F (ordOf ξ.1)) α⟩ : G)) := by
          rintro _ ⟨⟨ξ, rfl⟩, hH'⟩
          have h1 : ordOf ξ < ζ := hcon _ ⟨ξ, rfl, hH'⟩
          rw [← hi] at h1
          exact ⟨⟨ξ, (Ordinal.typein_lt_typein (· < ·)).1 h1⟩, rfl⟩
        have h1 : #↥(Z α ∩ H) ≤ #(Iio i) :=
          (Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_range_le
        have h2 := Cardinal.mk_Iio_toType_ord_lt (c := η) i
        rw [hα] at h1
        exact absurd (h1.trans_lt h2) (lt_irrefl _)
      have hk := hK.key α I hI1 hI2
      intro n
      refine cl_mono ?_ (hk ⟨n, rfl⟩)
      intro x hx
      rcases hx with hx | hx
      · exact Or.inl hx
      · right
        obtain ⟨ζ, hζ, hx⟩ := mem_iUnion₂.1 hx
        obtain ⟨ξ, rfl, hξH⟩ := hζ
        exact mem_iUnion₂.2 ⟨⟨ξ, s (F (ordOf ξ)) α⟩, hξH, hx⟩
    set σ : Cardinal.{0} := aleph (m : Ordinal.{0}) + #H * ℵ₀ + ℵ₀ with hσ
    have hσlt : σ < aleph omega0 := by
      have h0 : ℵ₀ < aleph omega0 := by
        simpa using (aleph_lt_aleph.2 Ordinal.omega0_pos : aleph 0 < aleph omega0)
      refine Cardinal.add_lt_of_lt (aleph0_le_aleph _) (Cardinal.add_lt_of_lt (aleph0_le_aleph _) hmω ?_) h0
      exact Cardinal.mul_lt_of_lt (aleph0_le_aleph _) hH h0
    have hTsize : #T ≤ Cardinal.lift.{1} σ := e1_card_T gfun H m
    let φ : ↥{α | #↥(Z α ∩ H) = η} → (ℕ → ↥T) := fun a n => ⟨b a.1 n, hmem a.1 a.2 n⟩
    have hφ : Function.Injective φ := by
      intro a a' h
      apply Subtype.ext
      apply hbi
      funext n
      exact congrArg Subtype.val (congrFun h n)
    have h1 : Cardinal.lift.{1} #↥{α | #↥(Z α ∩ H) = η} ≤ #(ℕ → ↥T) := by
      have := Cardinal.lift_mk_le'.2 ⟨⟨φ, hφ⟩⟩
      simpa using this
    have h2 : #(ℕ → ↥T) ≤ Cardinal.lift.{1} (σ ^ ℵ₀) := by
      rw [Cardinal.mk_arrow, Cardinal.lift_power]
      simp only [Cardinal.lift_id, Cardinal.mk_nat, Cardinal.lift_aleph0]
      exact power_le_power_right (by simpa using hTsize)
    have h3 : #{α | #↥(Z α ∩ H) = η} ≤ σ ^ ℵ₀ := Cardinal.lift_le.1 (h1.trans h2)
    exact h3.trans_lt ((pow_aleph0_lt hcω hσlt).trans hlam)
  exact no_chain (ι := ι) (G := G) hθ hη (aleph0_le_aleph _) hlam hιθ hG gap Z hZ hS

end E1main


/-! ## Part E2 : final assembly -/

theorem e2_gap {m : ℕ} {η θ : Cardinal.{0}}
    (hηm : η ≤ aleph (m : Ordinal.{0})) (hθ : θ ≤ aleph η.ord) :
    ∀ ν : Cardinal.{0}, aleph omega0 ≤ ν → ν < θ → (ν.ord).cof ≠ η := by
  intro ν hν hνθ
  have hν0 : ℵ₀ ≤ ν := (aleph0_le_aleph _).trans hν
  obtain ⟨a, rfl⟩ := mem_range_aleph_iff.2 hν0
  have ha1 : omega0 ≤ a := aleph_le_aleph.1 hν
  have ha2 : a < η.ord := aleph_lt_aleph.1 (hνθ.trans_le hθ)
  rcases zero_or_succ_or_isSuccLimit a with rfl | ⟨b, rfl⟩ | hl
  · exact absurd ha1 (by simp)
  · rw [(isRegular_aleph_succ b).cof_ord]
    intro h
    have h2 : aleph (m : Ordinal.{0}) < aleph omega0 := aleph_lt_aleph.2 (nat_lt_omega0 m)
    exact absurd (hηm.trans_lt h2) (not_lt.2 (h ▸ hν))
  · rw [ord_aleph, cof_omega hl]
    intro h
    have h1 : a.cof ≤ a.card := cof_le_card a
    have h3 : a.card < η := Cardinal.lt_ord.1 ha2
    exact absurd (h ▸ h1) (not_le.2 h3)

theorem e2_exists_m (hc : (𝔠 : Cardinal.{0}) < aleph.{0} omega0) :
    ∃ m : ℕ, (𝔠 : Cardinal.{0}) < aleph (m : Ordinal.{0}) := by
  obtain ⟨o, ho⟩ := mem_range_aleph_iff.2 (aleph0_le_continuum.{0})
  rw [← ho] at hc
  obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.1 (aleph_lt_aleph.1 hc)
  refine ⟨j + 1, ?_⟩
  rw [← ho]
  apply aleph_lt_aleph.2
  exact_mod_cast Nat.lt_succ_self j

theorem e2_kap_reg (m n : ℕ) : (kap m n).IsRegular := by
  unfold kap
  push_cast
  exact isRegular_aleph_add_one _

theorem e2_kap_gt {m : ℕ} (hm : 𝔠 < aleph (m : Ordinal.{0})) (n : ℕ) : 𝔠 < kap m n := by
  refine hm.trans_le ?_
  unfold kap
  apply aleph_le_aleph.2
  exact_mod_cast (by omega : m ≤ m + n + 1)

theorem e2_lt {m : ℕ} (hm : 𝔠 < aleph (m : Ordinal.{0})) :
    (aleph.{0} omega0) ^ ℵ₀ < aleph (Order.succ (𝔠 : Cardinal.{0})).ord := by
  have hη : (Order.succ 𝔠).IsRegular := isRegular_succ aleph0_le_continuum
  have hωη : ℵ₀ < Order.succ 𝔠 := aleph0_le_continuum.trans_lt (Order.lt_succ 𝔠)
  have hηm : Order.succ 𝔠 ≤ aleph (m : Ordinal.{0}) := Order.succ_le_of_lt hm
  by_contra hcon
  have hτ : aleph (Order.succ 𝔠).ord ≤ (aleph omega0) ^ ℵ₀ := not_lt.1 hcon
  have hP : Ordinal.IsPrincipal (· + ·) (Order.succ 𝔠).ord :=
    isPrincipal_add_ord hωη.le
  have hLim : Order.IsSuccLimit (Order.succ 𝔠).ord := isSuccLimit_ord hωη.le
  have hωlt : omega0 < (Order.succ 𝔠).ord := by
    rw [Cardinal.lt_ord, card_omega0]; exact hωη
  have key : ∀ j : Set.Iio (Order.succ 𝔠).ord, ∃ Y : Set ℕ,
      dd (kap m) Y = aleph (Order.succ (omega0 + j.1)) := by
    intro j
    have hjlt : omega0 + j.1 < (Order.succ 𝔠).ord := hP hωlt j.2
    have hsl : Order.succ (omega0 + j.1) < (Order.succ 𝔠).ord := hLim.succ_lt hjlt
    have hθle : aleph (Order.succ (omega0 + j.1)) ≤ aleph (Order.succ 𝔠).ord :=
      (aleph_lt_aleph.2 hsl).le
    refine interval hm (isRegular_aleph_succ _) ?_ (hθle.trans hτ) hη hωη hηm
      (e2_gap hηm hθle)
    exact aleph_lt_aleph.2 (Order.lt_succ_iff.2 (le_self_add))
  choose Y hY using key
  have hinj : Function.Injective Y := by
    intro j j' h
    have h1 : aleph (Order.succ (omega0 + j.1)) = aleph (Order.succ (omega0 + j'.1)) := by
      rw [← hY j, ← hY j', h]
    have h2 := Order.succ_injective (aleph.injective h1)
    exact Subtype.ext (add_left_cancel h2)
  have h1 := Cardinal.lift_mk_le_lift_mk_of_injective hinj
  rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord, Cardinal.lift_lift, Cardinal.mk_set, Cardinal.mk_nat,
    Cardinal.two_power_aleph0, Cardinal.lift_le] at h1
  exact absurd h1 (not_le.2 (Order.lt_succ 𝔠))

theorem e2_dd {m : ℕ} (hm : 𝔠 < aleph (m : Ordinal.{0})) :
    dd (kap m) Set.univ = (aleph.{0} omega0) ^ ℵ₀ := by
  have hη : (Order.succ (𝔠 : Cardinal.{0})).IsRegular := isRegular_succ aleph0_le_continuum
  have hωη : ℵ₀ < Order.succ (𝔠 : Cardinal.{0}) :=
    aleph0_le_continuum.trans_lt (Order.lt_succ 𝔠)
  have hηm : Order.succ (𝔠 : Cardinal.{0}) ≤ aleph (m : Ordinal.{0}) := Order.succ_le_of_lt hm
  have hτ := e2_lt hm
  have hpos : ∀ n, 0 < kap m n := fun n => (e2_kap_reg m n).pos
  apply le_antisymm
  · obtain ⟨ι, b, hι, hinj, hb, hcov⟩ := pi_enum m hm
    have hcof : IsCofFam (kap m) Set.univ b := by
      refine ⟨fun i n _ => ?_, fun f hf => ?_⟩
      · exact hb i n
      · obtain ⟨i, hi⟩ := hcov f (fun n => hf n trivial)
        exact ⟨i, fun n _ => by subst hi; exact le_rfl⟩
    exact (dd_le hcof).trans hι.le
  · by_contra hlt
    rw [not_le] at hlt
    have hlam : aleph.{0} omega0 < (aleph.{0} omega0) ^ ℵ₀ := lt_pow_aleph_omega
    have hθreg : (Order.succ (max (dd (kap m) Set.univ) (aleph.{0} omega0))).IsRegular :=
      isRegular_succ ((aleph0_le_aleph _).trans (le_max_right _ _))
    have hlt1 : aleph.{0} omega0 < Order.succ (max (dd (kap m) Set.univ) (aleph.{0} omega0)) :=
      lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ _)
    have hθτ : Order.succ (max (dd (kap m) Set.univ) (aleph.{0} omega0)) ≤
        (aleph.{0} omega0) ^ ℵ₀ := Order.succ_le_of_lt (max_lt hlt hlam)
    obtain ⟨Y, hY⟩ := interval hm hθreg hlt1 hθτ hη hωη hηm (e2_gap hηm (hθτ.trans hτ.le))
    have h2 := dd_mono hpos (Set.subset_univ Y)
    rw [hY] at h2
    exact absurd h2 (not_le.2 (lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _)))

theorem final : (2 : Cardinal.{0}) ^ ℵ₀ < aleph omega0 →
    ∃ μ : Cardinal.{0}, (aleph.{0} omega0) ^ ℵ₀ = Order.succ μ := by
  intro h
  rw [Cardinal.two_power_aleph0] at h
  obtain ⟨m, hm⟩ := e2_exists_m h
  have hτ := e2_lt hm
  have hdd := e2_dd hm
  have hlam : aleph.{0} omega0 < (aleph.{0} omega0) ^ ℵ₀ := lt_pow_aleph_omega
  obtain ⟨α, hα⟩ := mem_range_aleph_iff.2 (((aleph0_le_aleph (omega0 : Ordinal.{0})).trans hlam.le))
  have hαlt : α < (Order.succ (𝔠 : Cardinal.{0})).ord := by
    apply aleph_lt_aleph.1; rw [hα]; exact hτ
  have hωα : omega0 < α := by
    apply aleph_lt_aleph.1; rw [hα]; exact hlam
  rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨b, rfl⟩ | hl
  · exact absurd hωα (by simp)
  · exact ⟨aleph b, by rw [← hα, aleph_succ]⟩
  · exfalso
    obtain ⟨G, g, hG, hg⟩ := exists_cof (kap m) Set.univ
    rw [hdd] at hG
    have hτ0 : ℵ₀ ≤ (aleph.{0} omega0) ^ ℵ₀ := (aleph0_le_aleph (omega0 : Ordinal.{0})).trans hlam.le
    obtain ⟨ι', F, hι', hFlt, hU⟩ := exists_union_lt hτ0 hG
    have hι'le : #ι' ≤ 𝔠 := by
      rw [hι', ← hα, ord_aleph, cof_omega hl]
      exact Order.lt_succ_iff.1
        (lt_of_le_of_lt (cof_le_card α) (Cardinal.lt_ord.1 hαlt))
    have hκ : ∀ n, (kap m n).IsRegular ∧ 𝔠 < kap m n :=
      fun n => ⟨e2_kap_reg m n, e2_kap_gt hm n⟩
    refine not_union (ι' := fun i => ↥(F i)) hκ hι'le (fun i (x : ↥(F i)) => g x.1)
      (fun i => by rw [hdd]; exact hFlt i) ?_
    refine ⟨fun p => hg.1 p.2.1, fun f hf => ?_⟩
    obtain ⟨x, hx⟩ := hg.2 f hf
    have hxU : x ∈ ⋃ i, F i := by rw [hU]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hxU
    exact ⟨⟨i, ⟨x, hi⟩⟩, hx⟩


end SCH

theorem OMA.solution : OMA.R_wp_singular_cardinals_hypothesis_R1_H2_R1.H1 := SCH.final
