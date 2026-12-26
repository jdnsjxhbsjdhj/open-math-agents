import OMAStatements.S_mo_410674
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_410674

variable {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module ℤ_[p] M]

lemma built_li {rho : ℤ_[p]ˣ →* Module.End ℤ_[p] M} {n : ℕ} {F : Submodule ℤ_[p] M}
    (h : Built rho n F) :
    ∃ v : Fin n → M, LinearIndependent ℤ_[p] v ∧ Submodule.span ℤ_[p] (Set.range v) = F := by
  induction h with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type, by simp⟩
  | cell m b hF hfree hact ih =>
    obtain ⟨v, hv, hs⟩ := ih
    refine ⟨Fin.cons b v, LinearIndependent.finCons' b v hv ?_, ?_⟩
    · intro c y hy h0
      apply hfree
      rw [← hs, eq_neg_of_add_eq_zero_left h0]
      exact Submodule.neg_mem _ hy
    · rw [Fin.range_cons, Submodule.span_insert, hs, sup_comm]

lemma built_rank {rho : ℤ_[p]ˣ →* Module.End ℤ_[p] M} {n : ℕ}
    (h : Built rho n ⊤) : n = Module.finrank ℤ_[p] M := by
  obtain ⟨v, hv, hs⟩ := built_li h
  have := finrank_span_eq_card hv
  rw [hs, finrank_top] at this
  simpa using this.symm

lemma mem_step {F : Submodule ℤ_[p] M} {b x : M} :
    x ∈ F ⊔ Submodule.span ℤ_[p] {b} ↔ ∃ c : ℤ_[p], x - c • b ∈ F := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨c, by simpa using hy⟩
  · rintro ⟨c, hc⟩
    exact ⟨_, hc, c • b, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, by simp⟩

lemma built_inv {rho : ℤ_[p]ˣ →* Module.End ℤ_[p] M} {n : ℕ} {F : Submodule ℤ_[p] M}
    (h : Built rho n F) (g : ℤ_[p]ˣ) : ∀ x ∈ F, rho g x ∈ F := by
  induction h with
  | zero => intro x hx; simp_all
  | @cell n F m b hF hfree hact ih =>
    intro x hx
    obtain ⟨c, hc⟩ := mem_step.1 hx
    refine mem_step.2 ⟨c * ((g ^ m : ℤ_[p]ˣ) : ℤ_[p]), ?_⟩
    have h1 := F.add_mem (ih _ hc) (F.smul_mem c (hact g))
    convert h1 using 1
    rw [map_sub, map_smul, smul_sub, smul_smul]
    abel

lemma built_comap {rho : ℤ_[p]ˣ →* Module.End ℤ_[p] M} {n : ℕ} {F : Submodule ℤ_[p] M}
    (h : Built rho n F) {M' : Type} [AddCommGroup M'] [Module ℤ_[p] M']
    (rho' : ℤ_[p]ˣ →* Module.End ℤ_[p] M') (i : M' →ₗ[ℤ_[p]] M)
    (hi : Function.Injective i) (hc : ∀ g x, i (rho' g x) = rho g (i x)) :
    ∃ k, Built rho' k (F.comap i) := by
  induction h with
  | zero =>
    refine ⟨0, ?_⟩
    have : (⊥ : Submodule ℤ_[p] M).comap i = ⊥ := LinearMap.ker_eq_bot.2 hi
    rw [this]; exact Built.zero
  | @cell n F m b hF hfree hact ih =>
    obtain ⟨k, hk⟩ := ih
    let I : Ideal ℤ_[p] :=
      { carrier := {c | ∃ x, i x - c • b ∈ F}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro c d ⟨x, hx⟩ ⟨y, hy⟩
          refine ⟨x + y, ?_⟩
          convert F.add_mem hx hy using 1
          rw [map_add, add_smul]; abel
        smul_mem' := by
          rintro r c ⟨x, hx⟩
          refine ⟨r • x, ?_⟩
          convert F.smul_mem r hx using 1
          rw [map_smul, smul_sub, smul_smul, smul_eq_mul] }
    obtain ⟨c0, hc0⟩ := (IsPrincipalIdealRing.principal I).principal
    obtain ⟨x0, hx0⟩ : c0 ∈ I := by rw [hc0]; exact Submodule.mem_span_singleton_self c0
    have key : ∀ x c, i x - c • b ∈ F → ∃ r : ℤ_[p], c = r * c0 := by
      intro x c hx
      have : c ∈ I := ⟨x, hx⟩
      rw [hc0] at this
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 this
      exact ⟨r, hr.symm⟩
    by_cases h0 : c0 = 0
    · refine ⟨k, ?_⟩
      convert hk using 1
      ext x
      simp only [Submodule.mem_comap]
      refine ⟨fun hx => ?_, fun hx => Submodule.mem_sup_left hx⟩
      obtain ⟨c, hx⟩ := mem_step.1 hx
      obtain ⟨r, hr⟩ := key x c hx
      simpa [hr, h0] using hx
    · refine ⟨k + 1, ?_⟩
      have e : (F ⊔ Submodule.span ℤ_[p] {b}).comap i
          = F.comap i ⊔ Submodule.span ℤ_[p] {x0} := by
        ext x
        rw [Submodule.mem_comap, mem_step, mem_step]
        constructor
        · rintro ⟨c, hx⟩
          obtain ⟨r, rfl⟩ := key x c hx
          refine ⟨r, ?_⟩
          rw [Submodule.mem_comap]
          convert F.sub_mem hx (F.smul_mem r hx0) using 1
          rw [map_sub, map_smul, smul_sub, smul_smul]; abel
        · rintro ⟨r, hx⟩
          refine ⟨r * c0, ?_⟩
          rw [Submodule.mem_comap] at hx
          convert F.add_mem hx (F.smul_mem r hx0) using 1
          rw [map_sub, map_smul, smul_sub, smul_smul]; abel
      rw [e]
      refine Built.cell m x0 hk ?_ ?_
      · intro r hr
        rw [Submodule.mem_comap, map_smul] at hr
        have h2 : (r * c0) • b ∈ F := by
          convert F.sub_mem hr (F.smul_mem r hx0) using 1
          rw [smul_sub, smul_smul]; abel
        exact (mul_eq_zero.1 (hfree _ h2)).resolve_right h0
      · intro g
        rw [Submodule.mem_comap, map_sub, map_smul, hc]
        have h1 := F.add_mem (F.sub_mem (built_inv hF g _ hx0)
          (F.smul_mem ((g ^ m : ℤ_[p]ˣ) : ℤ_[p]) hx0)) (F.smul_mem c0 (hact g))
        convert h1 using 1
        rw [map_sub, map_smul]
        module

lemma built_sub {rho : ℤ_[p]ˣ →* Module.End ℤ_[p] M} {n : ℕ}
    (h : Built rho n ⊤) {M' : Type} [AddCommGroup M'] [Module ℤ_[p] M']
    (rho' : ℤ_[p]ˣ →* Module.End ℤ_[p] M') (i : M' →ₗ[ℤ_[p]] M)
    (hi : Function.Injective i) (hc : ∀ g x, i (rho' g x) = rho g (i x)) :
    Built rho' (Module.finrank ℤ_[p] M') ⊤ := by
  obtain ⟨k, hk⟩ := built_comap h rho' i hi hc
  rw [Submodule.comap_top] at hk
  rwa [← built_rank hk]

lemma diag_apply {k : ℕ} (psi : Fin k → (ℤ_[p]ˣ →* ℤ_[p]ˣ)) (g : ℤ_[p]ˣ) (x : Fin k → ℤ_[p])
    (j : Fin k) : diagRep psi g x j = ((psi j g : ℤ_[p]ˣ) : ℤ_[p]) * x j := rfl

lemma diag_single {k : ℕ} (psi : Fin k → (ℤ_[p]ˣ →* ℤ_[p]ˣ)) (g : ℤ_[p]ˣ) (j : Fin k) :
    diagRep psi g (Pi.single j 1) = ((psi j g : ℤ_[p]ˣ) : ℤ_[p]) • Pi.single j 1 := by
  ext l
  rw [diag_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : l = j
  · subst h; rfl
  · simp [h]

def fil (p : ℕ) [Fact p.Prime] (k j : ℕ) : Submodule ℤ_[p] (Fin k → ℤ_[p]) where
  carrier := {x | ∀ l : Fin k, j ≤ l.1 → x l = 0}
  zero_mem' := by intro l _; rfl
  add_mem' := by intro x y hx hy l hl; simp [hx l hl, hy l hl]
  smul_mem' := by intro r x hx l hl; simp [hx l hl]

lemma mem_fil {k j : ℕ} {x : Fin k → ℤ_[p]} :
    x ∈ fil p k j ↔ ∀ l : Fin k, j ≤ l.1 → x l = 0 := Iff.rfl

lemma built_diag {k : ℕ} (w : Fin k → ℤ) :
    ∀ j ≤ k, Built (diagRep (p := p) fun j => twist (w j)) j (fil p k j) := by
  intro j
  induction j with
  | zero =>
    intro _
    have : fil p k 0 = ⊥ := by
      ext x
      rw [mem_fil, Submodule.mem_bot]
      exact ⟨fun h => funext fun l => h l (Nat.zero_le _), fun h l _ => by simp [h]⟩
    rw [this]; exact Built.zero
  | succ j ih =>
    intro hj
    let a : Fin k := ⟨j, hj⟩
    have e : fil p k (j + 1) = fil p k j ⊔ Submodule.span ℤ_[p] {Pi.single a 1} := by
      ext x
      rw [mem_step]
      constructor
      · intro h
        refine ⟨x a, fun l hl => ?_⟩
        by_cases hla : l = a
        · subst hla; simp
        · have : j + 1 ≤ l.1 := by
            have : l.1 ≠ j := fun h => hla (Fin.ext h)
            omega
          simp [h l this, hla]
      · rintro ⟨c, hc⟩ l hl
        have hla : l ≠ a := by
          rintro rfl
          simp [a] at hl
        have := hc l (by omega)
        simpa [hla] using this
    rw [e]
    refine Built.cell (w a) _ (ih (by omega)) ?_ ?_
    · intro r hr
      have := hr a le_rfl
      simpa using this
    · intro g
      rw [diag_single]
      have : (twist (w a) : ℤ_[p]ˣ →* ℤ_[p]ˣ) g = g ^ (w a) := rfl
      rw [this, sub_self]
      exact Submodule.zero_mem _

lemma built_diag_top {k : ℕ} (w : Fin k → ℤ) :
    Built (diagRep (p := p) fun j => twist (w j)) k ⊤ := by
  have := built_diag (p := p) w k le_rfl
  convert this
  symm
  rw [eq_top_iff]
  intro x _ l hl
  exact absurd l.2 (by omega)

lemma no_eigen {rho : ℤ_[p]ˣ →* Module.End ℤ_[p] M} {n : ℕ} {F : Submodule ℤ_[p] M}
    (h : Built rho n F) (chi : ℤ_[p]ˣ →* ℤ_[p]ˣ) (hchi : ∀ m : ℤ, chi ≠ twist m) (v : M)
    (hv : ∀ g, rho g v = ((chi g : ℤ_[p]ˣ) : ℤ_[p]) • v) : v ∈ F → v = 0 := by
  induction h with
  | zero => intro h; simpa using h
  | @cell n F m b hF hfree hact ih =>
    intro hx
    obtain ⟨c, hc⟩ := mem_step.1 hx
    by_cases h0 : c = 0
    · exact ih (by simpa [h0] using hc)
    · exfalso
      apply hchi m
      ext g
      have h1 := F.sub_mem (F.sub_mem (F.smul_mem ((chi g : ℤ_[p]ˣ) : ℤ_[p]) hc)
        (built_inv hF g _ hc)) (F.smul_mem c (hact g))
      have h2 : (c * (((g ^ m : ℤ_[p]ˣ) : ℤ_[p]) - ((chi g : ℤ_[p]ˣ) : ℤ_[p]))) • b ∈ F := by
        convert h1 using 1
        rw [map_sub, map_smul, hv]
        module
      have h3 := (mul_eq_zero.1 (hfree _ h2)).resolve_left h0
      have h4 : (twist m : ℤ_[p]ˣ →* ℤ_[p]ˣ) g = g ^ m := rfl
      rw [h4, sub_eq_zero.1 h3]

noncomputable def qchi (p : ℕ) [Fact p.Prime] : ℤ_[p]ˣ →* ℤ_[p]ˣ :=
  ((Units.map (Int.castRingHom ℤ_[p] : ℤ →* ℤ_[p])).comp
    (quadraticChar (ZMod p)).toUnitHom).comp (Units.map (PadicInt.toZMod (p := p) : ℤ_[p] →* ZMod p))

lemma qchi_val (g : ℤ_[p]ˣ) :
    ((qchi p g : ℤ_[p]ˣ) : ℤ_[p]) = ((quadraticChar (ZMod p) (PadicInt.toZMod (g : ℤ_[p])) : ℤ) : ℤ_[p]) := by
  simp [qchi]

lemma qchi_one {g : ℤ_[p]ˣ} (h : ‖(g : ℤ_[p]) - 1‖ < 1) : qchi p g = 1 := by
  have h1 : (g : ℤ_[p]) - 1 ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
    exact PadicInt.mem_nonunits.2 h
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h1
  ext
  rw [qchi_val, h1]
  simp

lemma qchi_cont : Continuous (qchi p) := by
  apply continuous_of_continuousAt_one
  have : ∀ᶠ g : ℤ_[p]ˣ in nhds 1, qchi p g = 1 := by
    have ho : IsOpen {g : ℤ_[p]ˣ | ‖(g : ℤ_[p]) - 1‖ < 1} :=
      isOpen_lt ((Units.continuous_val.sub continuous_const).norm) continuous_const
    filter_upwards [ho.mem_nhds (by simp)] with g hg using qchi_one hg
  exact (continuousAt_const (y := (1 : ℤ_[p]ˣ))).congr (this.mono fun g hg => hg.symm)

lemma qchi_ne (hp : p ≠ 2) (m : ℤ) : qchi p ≠ twist m := by
  intro h
  have hpp : p.Prime := Fact.out
  have hu : IsUnit (((1 + p : ℕ) : ℤ_[p])) := by
    rw [PadicInt.isUnit_iff]
    by_contra hne
    have h1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne
    rw [PadicInt.norm_natCast_lt_one_iff] at h1
    have : p ∣ 1 := (Nat.dvd_add_left (dvd_refl p)).1 h1
    exact hpp.one_lt.ne' (Nat.dvd_one.1 this)
  obtain ⟨u, hu⟩ := hu
  have h1 : qchi p u = 1 := by
    apply qchi_one
    rw [hu]
    push_cast
    rw [add_sub_cancel_left]
    exact PadicInt.norm_natCast_lt_one_iff.2 (dvd_refl p)
  have hpow : ∀ n : ℕ, u ^ n = 1 → n = 0 := by
    intro n hn
    have h2 := congrArg (Units.val) hn
    rw [Units.val_pow_eq_pow_val, hu, Units.val_one] at h2
    have h3 : (1 + p) ^ n = 1 := by exact_mod_cast h2
    by_contra h0
    have := Nat.one_lt_pow h0 (show 1 < 1 + p by have := hpp.pos; omega)
    omega
  have hm : m = 0 := by
    rw [h] at h1
    have h2 : u ^ m = 1 := h1
    have h3 : u ^ m.natAbs = 1 := by
      rcases Int.natAbs_eq m with h4 | h4
      · rw [h4, zpow_natCast] at h2; exact h2
      · rw [h4, zpow_neg, inv_eq_one, zpow_natCast] at h2; exact h2
    exact Int.natAbs_eq_zero.1 (hpow _ h3)
  subst hm
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨x, hx⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) a
  have hxu : IsUnit x := by
    by_contra hn
    have : x ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
      rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]; exact hn
    rw [RingHom.mem_ker, hx] at this
    subst this
    simp at ha
  obtain ⟨g, rfl⟩ := hxu
  have h5 : qchi p g = 1 := by rw [h]; exact zpow_zero g
  have h6 := qchi_val g
  rw [h5, hx, ha] at h6
  have h7 : ((1 : ℤ) : ℤ_[p]) = ((-1 : ℤ) : ℤ_[p]) := by simpa using h6
  have := Int.cast_injective h7
  omega

end OMA_Helpers

open OMA_Helpers OMA.S_mo_410674 in
theorem OMA.solution : type_of% @OMA.S_mo_410674.main := by
  refine ⟨?_, ?_⟩
  · intro p _ M _ _ rho
    refine ⟨fun n h => built_rank h, ?_, ?_⟩
    · intro k w i hi hc
      exact built_sub (built_diag_top w) rho i hi hc
    · intro M' _ _ rho' i n hi hc h
      exact built_sub h rho' i hi hc
  · intro p _ hp
    refine ⟨qchi p, qchi_cont, qchi_ne hp, ?_, ?_⟩
    · intro M _ _ rho n h v hv
      exact no_eigen h _ (qchi_ne hp) v hv trivial
    · rintro k psi ⟨i, hi⟩ n h
      have := no_eigen h _ (qchi_ne hp) (Pi.single i 1)
        (fun g => by rw [diag_single, hi]) trivial
      have h2 := congrFun this i
      simp at h2
