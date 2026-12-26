import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Recursive reduction `mo-462593.R1.H2.R1.H1.R1.H1.R1` of `mo-462593.R1.H2.R1.H1.R1.H1`
(Burger-Mozes 2000, Theorem 6.3: existence of a finitely presented torsion-free infinite simple
lattice on a product of two 2-colored regular locally finite trees of degrees at least 6).

We decompose `mo-462593.R1.H2.R1.H1.R1.H1` into three clean hypotheses:
1. `H1`: Existence of a finitely presented, non-residually-finite, free cocompact color-preserving
   lattice `Γ` on a product of two 2-colored regular locally finite trees of degrees at least 6
   whose projections are pointwise dense in the color-preserving tree automorphism groups.
2. `H2`: Tits (1970) structural theorem for the color-preserving automorphism group of a
   `k`-regular 2-colored tree (`k ≥ 6`): it has no proper finite-index subgroups, is locally
   2-transitive, and has infinite vertex stabilizers.
3. `H3`: Burger-Mozes / Bader-Shalom Normal Subgroup Theorem for faithful cocompact
   color-preserving lattices on a product of two locally finite trees of degrees at least 6.

Inside `theorem main`, we formally prove:
- Reidemeister-Schreier theorem: every finite-index subgroup of a finitely presented group is
  finitely presented (via a shortest-word Schreier transversal and cocycle isomorphism
  `PresentedGroup S_tree ≃* K` for finite-index subgroups of `FreeGroup (Fin n)`),
- preservation of pointwise density in the color-preserving tree automorphism group under
  passing to finite-index subgroups,
- inheritance of local 2-transitivity, non-discreteness, and cocompactness on finite-index
  subgroups, and
- that the finite residual `S = ⨅ (K : Subgroup Γ) (_ : K.FiniteIndex), K` of `Γ` has finite
  index (by `H3` on `Γ`), has no proper finite-index subgroups, is just-infinite (by `H3` on `S`),
  is finitely presented (by Reidemeister-Schreier), infinite, simple, free, cocompact, and has
  nontrivial projections.
-/

namespace OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1

open Function Equiv Subgroup

/-- Every finite-index subgroup of a finitely generated free group is finitely presented
(Reidemeister-Schreier for free groups via a shortest-word Schreier transversal). -/
private lemma isFinitelyPresented_subgroup_freeGroup
    {n : ℕ} (K : Subgroup (FreeGroup (Fin n))) [K.FiniteIndex] :
    Group.IsFinitelyPresented K := by
  classical
  let F := FreeGroup (Fin n)
  let Q := F ⧸ K
  have hFinQ : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype Q := Fintype.ofFinite Q
  let q0 : Q := (1 : F)
  let act : F → Q → Q := fun w q => w • q
  have hact_one : ∀ q : Q, act 1 q = q := fun q => one_smul F q
  have hact_mul : ∀ w1 w2 : F, ∀ q : Q, act (w1 * w2) q = act w1 (act w2 q) :=
    fun w1 w2 q => mul_smul w1 w2 q
  have hact_mk : ∀ (w x : F), act w (x : Q) = ((w * x : F) : Q) := fun _ _ => rfl
  have hstab_q0 : ∀ w : F, act w q0 = q0 ↔ w ∈ K := by
    intro w
    change ((w * 1 : F) : Q) = ((1 : F) : Q) ↔ w ∈ K
    rw [mul_one, QuotientGroup.eq, mul_one]
    exact K.inv_mem_iff
  have hex_len : ∀ q : Q, ∃ m : ℕ, ∃ w : F, w.toWord.length = m ∧ act w q0 = q := by
    intro q
    refine ⟨(Quotient.out q).toWord.length, Quotient.out q, rfl, ?_⟩
    rw [hact_mk, mul_one]
    exact Quotient.out_eq q
  let distQ : Q → ℕ := fun q => Nat.find (hex_len q)
  have hdist_spec : ∀ q : Q, ∃ w : F, w.toWord.length = distQ q ∧ act w q0 = q :=
    fun q => Nat.find_spec (hex_len q)
  have hdist_min : ∀ (q : Q) (w : F), act w q0 = q → distQ q ≤ w.toWord.length :=
    fun q w hw => Nat.find_min' (hex_len q) ⟨w, rfl, hw⟩
  have hdist_q0 : distQ q0 = 0 := by
    have hle : distQ q0 ≤ (1 : F).toWord.length := hdist_min q0 1 (hact_one q0)
    have h1 : (1 : F).toWord.length = 0 := by simp
    omega
  have hdist_eq_zero : ∀ q : Q, distQ q = 0 → q = q0 := by
    intro q h0
    obtain ⟨w, hwlen, hwq⟩ := hdist_spec q
    rw [h0] at hwlen
    have hnil : w.toWord = [] := List.eq_nil_of_length_eq_zero hwlen
    have hw1 : w = 1 := by
      rw [← FreeGroup.mk_toWord (x := w), hnil]
      rfl
    rw [hw1, hact_one] at hwq
    exact hwq.symm
  have hstep_pred : ∀ q : Q, distQ q ≠ 0 →
      ∃ (a : Fin n) (b : Bool) (p : Q),
        distQ p < distQ q ∧
        act (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) p = q := by
    intro q hne
    obtain ⟨w, hwlen, hwq⟩ := hdist_spec q
    cases hword : w.toWord with
    | nil =>
      rw [hword] at hwlen
      exact False.elim (hne hwlen.symm)
    | cons hd tl =>
      rcases hd with ⟨a, b⟩
      let w' : F := FreeGroup.mk tl
      let p : Q := act w' q0
      have hlen_w' : w'.toWord.length ≤ tl.length := by
        simpa [w', FreeGroup.toWord_mk] using FreeGroup.Red.length_le (FreeGroup.reduce.red (L := tl))
      have hlen_eq : tl.length + 1 = distQ q := by
        simpa [hword] using hwlen
      have hdist_p_lt : distQ p < distQ q := by
        have hle := hdist_min p w' rfl
        omega
      have hw_eq : w = (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) * w' := by
        have hmk : w = FreeGroup.mk ((a, b) :: tl) := by
          rw [← hword]
          exact (FreeGroup.mk_toWord (x := w)).symm
        rw [hmk]
        change FreeGroup.mk ([(a, b)] ++ tl) = _
        rw [← FreeGroup.mul_mk]
        cases b <;> rfl
      refine ⟨a, b, p, hdist_p_lt, ?_⟩
      rw [← hwq, hw_eq, hact_mul]
  let rep : Q → F :=
    WellFounded.fix (InvImage.wf distQ Nat.lt_wfRel.wf) fun q ih =>
      if h0 : distQ q = 0 then
        1
      else
        let h := hstep_pred q h0
        let a := h.choose
        let b := h.choose_spec.choose
        let p := h.choose_spec.choose_spec.choose
        let hlt : distQ p < distQ q := h.choose_spec.choose_spec.choose_spec.1
        (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) * ih p hlt
  have hrep_q0 : rep q0 = 1 := by
    dsimp only [rep]
    rw [WellFounded.fix_eq]
    simp [hdist_q0]
  have hrep_act : ∀ q : Q, act (rep q) q0 = q := by
    intro q
    induction q using (InvImage.wf distQ Nat.lt_wfRel.wf).induction with
    | h q ih =>
      dsimp only [rep]
      rw [WellFounded.fix_eq]
      by_cases h0 : distQ q = 0
      · rw [dif_pos h0, hact_one, hdist_eq_zero q h0]
      · rw [dif_neg h0]
        set h := hstep_pred q h0
        set a := h.choose
        set b := h.choose_spec.choose
        set p := h.choose_spec.choose_spec.choose
        have hlt : distQ p < distQ q := h.choose_spec.choose_spec.choose_spec.1
        have hact_p : act (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) p = q :=
          h.choose_spec.choose_spec.choose_spec.2
        change act ((if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) * rep p) q0 = q
        rw [hact_mul, ih p hlt, hact_p]
  let genK : Fin n × Q → F := fun ap =>
    (rep (act (FreeGroup.of ap.1) ap.2))⁻¹ * FreeGroup.of ap.1 * rep ap.2
  have hgenK_mem : ∀ ap : Fin n × Q, genK ap ∈ K := by
    intro ap
    rw [← hstab_q0]
    simp only [genK, hact_mul, hrep_act]
    set q' : Q := act (FreeGroup.of ap.1) ap.2
    calc act (rep q')⁻¹ q'
        = act (rep q')⁻¹ (act (rep q') q0) := by rw [hrep_act q']
      _ = act ((rep q')⁻¹ * rep q') q0 := by rw [hact_mul]
      _ = q0 := by rw [inv_mul_cancel, hact_one]
  let S_tree : Set (FreeGroup (Fin n × Q)) :=
    { x | ∃ ap : Fin n × Q, genK ap = 1 ∧ x = FreeGroup.of ap }
  have hS_tree_fin : S_tree.Finite := by
    have hsub : S_tree ⊆ Set.range (FreeGroup.of : Fin n × Q → FreeGroup (Fin n × Q)) := by
      rintro _ ⟨ap, _, rfl⟩
      exact ⟨ap, rfl⟩
    exact (Set.finite_range _).subset hsub
  have _ : Finite S_tree := hS_tree_fin.to_subtype
  let P := PresentedGroup S_tree
  have _ : Group.IsFinitelyPresented P := inferInstance
  let π : FreeGroup (Fin n × Q) →* P := PresentedGroup.mk S_tree
  have hπ_tree : ∀ ap : Fin n × Q, genK ap = 1 → π (FreeGroup.of ap) = 1 := by
    intro ap hap
    change QuotientGroup.mk' (Subgroup.normalClosure S_tree) (FreeGroup.of ap) = 1
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact Subgroup.subset_normalClosure ⟨ap, hap, rfl⟩
  let ψ0 : FreeGroup (Fin n × Q) →* K :=
    FreeGroup.lift fun ap => ⟨genK ap, hgenK_mem ap⟩
  have hψ0_ker : Subgroup.normalClosure S_tree ≤ ψ0.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨ap, hap, rfl⟩
    change ψ0 (FreeGroup.of ap) = 1
    exact Subtype.ext (by simpa [ψ0] using hap)
  let ψ : P →* K := QuotientGroup.lift (Subgroup.normalClosure S_tree) ψ0 hψ0_ker
  have hψ_of : ∀ ap : Fin n × Q, (ψ (π (FreeGroup.of ap))).1 = genK ap := fun ap => by
    change (ψ0 (FreeGroup.of ap)).1 = genK ap
    simp [ψ0]
  let step : Fin n → Perm (Q × P) := fun a =>
    { toFun := fun qp => (act (FreeGroup.of a) qp.1, π (FreeGroup.of (a, qp.1)) * qp.2)
      invFun := fun qp =>
        (act (FreeGroup.of a)⁻¹ qp.1,
         (π (FreeGroup.of (a, act (FreeGroup.of a)⁻¹ qp.1)))⁻¹ * qp.2)
      left_inv := fun ⟨q, p⟩ => by
        simp only [Prod.mk.injEq]
        have hq : act (FreeGroup.of a)⁻¹ (act (FreeGroup.of a) q) = q := by
          rw [← hact_mul, inv_mul_cancel, hact_one]
        refine ⟨hq, ?_⟩
        rw [hq]
        group
      right_inv := fun ⟨q, p⟩ => by
        simp only [Prod.mk.injEq]
        have hq : act (FreeGroup.of a) (act (FreeGroup.of a)⁻¹ q) = q := by
          rw [← hact_mul, mul_inv_cancel, hact_one]
        refine ⟨hq, ?_⟩
        group }
  let Φ : F →* Perm (Q × P) := FreeGroup.lift step
  have hΦ_of : ∀ a : Fin n, Φ (FreeGroup.of a) = step a := fun a => FreeGroup.lift_apply_of
  have hΦ_fst : ∀ (w : F) (q : Q) (p : P), (Φ w (q, p)).1 = act w q := by
    intro w
    refine FreeGroup.induction_on (C := fun w => ∀ q p, (Φ w (q, p)).1 = act w q) w
      (fun q p => by simp [Φ, hact_one])
      (fun a q p => by rw [hΦ_of]; rfl)
      (fun a _ q p => by rw [map_inv, hΦ_of]; rfl)
      (fun x y hx hy q p => by
        simp only [map_mul, Perm.mul_apply, hact_mul]
        rw [hx, hy])
  have hΦ_snd : ∀ (w : F) (q : Q) (p : P), (Φ w (q, p)).2 = (Φ w (q, 1)).2 * p := by
    intro w
    refine FreeGroup.induction_on (C := fun w => ∀ q p, (Φ w (q, p)).2 = (Φ w (q, 1)).2 * p) w
      (fun q p => by simp [Φ])
      (fun a q p => by rw [hΦ_of]; simp [step])
      (fun a _ q p => by rw [map_inv, hΦ_of]; simp [step])
      (fun x y hx hy q p => by
        simp only [map_mul, Perm.mul_apply]
        have h1 : Φ y (q, p) = (act y q, (Φ y (q, 1)).2 * p) :=
          Prod.ext (hΦ_fst y q p) (hy q p)
        have h2 : Φ y (q, 1) = (act y q, (Φ y (q, 1)).2) :=
          Prod.ext (hΦ_fst y q 1) rfl
        rw [h1, h2, hx (act y q) ((Φ y (q, 1)).2 * p), hx (act y q) (Φ y (q, 1)).2, mul_assoc])
  let coc : F → Q → P := fun w q => (Φ w (q, 1)).2
  have hcoc_one : ∀ q : Q, coc 1 q = 1 := fun q => by simp [coc, Φ]
  have hcoc_of : ∀ (a : Fin n) (q : Q), coc (FreeGroup.of a) q = π (FreeGroup.of (a, q)) :=
    fun a q => by simp [coc, hΦ_of, step]
  have hcoc_of_inv : ∀ (a : Fin n) (q : Q),
      coc (FreeGroup.of a)⁻¹ q = (π (FreeGroup.of (a, act (FreeGroup.of a)⁻¹ q)))⁻¹ :=
    fun a q => by
      dsimp only [coc]
      rw [map_inv, hΦ_of]
      change (π (FreeGroup.of (a, act (FreeGroup.of a)⁻¹ q)))⁻¹ * 1 = _
      rw [mul_one]
  have hcoc_mul : ∀ (w1 w2 : F) (q : Q), coc (w1 * w2) q = coc w1 (act w2 q) * coc w2 q := by
    intro w1 w2 q
    simp only [coc, map_mul, Perm.mul_apply]
    have h2 : Φ w2 (q, 1) = (act w2 q, (Φ w2 (q, 1)).2) := Prod.ext (hΦ_fst w2 q 1) rfl
    rw [h2, hΦ_snd w1 (act w2 q) (Φ w2 (q, 1)).2]
  have hcoc_rep : ∀ q : Q, coc (rep q) q0 = 1 := by
    intro q
    induction q using (InvImage.wf distQ Nat.lt_wfRel.wf).induction with
    | h q ih =>
      dsimp only [rep]
      rw [WellFounded.fix_eq]
      by_cases h0 : distQ q = 0
      · rw [dif_pos h0]
        exact hcoc_one q0
      · rw [dif_neg h0]
        set h := hstep_pred q h0
        set a := h.choose
        set b := h.choose_spec.choose
        set p := h.choose_spec.choose_spec.choose
        have hlt : distQ p < distQ q := h.choose_spec.choose_spec.choose_spec.1
        have hact_p : act (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) p = q :=
          h.choose_spec.choose_spec.choose_spec.2
        have hrep_q_eq : rep q = (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) * rep p := by
          dsimp only [rep]
          rw [WellFounded.fix_eq, dif_neg h0]
        change coc ((if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) * rep p) q0 = 1
        rw [hcoc_mul, hrep_act p, ih p hlt, mul_one]
        cases hb : b with
        | true =>
          simp only [hb, ite_true] at hact_p hrep_q_eq ⊢
          rw [hcoc_of]
          apply hπ_tree (a, p)
          simp only [genK, hact_p, hrep_q_eq]
          rw [mul_assoc, inv_mul_cancel]
        | false =>
          simp only [hb, Bool.false_eq_true, ite_false] at hact_p hrep_q_eq ⊢
          rw [hcoc_of_inv, hact_p]
          have htree : genK (a, q) = 1 := by
            have haq : act (FreeGroup.of a) q = p := by
              rw [← hact_p, ← hact_mul, mul_inv_cancel, hact_one]
            simp only [genK, haq, hrep_q_eq]
            rw [mul_assoc, mul_inv_cancel_left, inv_mul_cancel]
          rw [hπ_tree (a, q) htree, inv_one]
  have hcoc_rep_inv : ∀ q : Q, coc (rep q)⁻¹ q = 1 := by
    intro q
    have h1 : coc ((rep q)⁻¹ * rep q) q0 = 1 := by
      rw [inv_mul_cancel, hcoc_one]
    rw [hcoc_mul, hrep_act q, hcoc_rep q, mul_one] at h1
    exact h1
  let θ : K →* P :=
    { toFun := fun k => coc k.1 q0
      map_one' := hcoc_one q0
      map_mul' := fun k1 k2 => by
        change coc (k1.1 * k2.1) q0 = coc k1.1 q0 * coc k2.1 q0
        rw [hcoc_mul, (hstab_q0 k2.1).mpr k2.2] }
  have hθψ : ∀ x : P, θ (ψ x) = x := by
    intro x
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective S_tree x
    change (θ.comp (ψ.comp π)) w = π w
    refine FreeGroup.induction_on (C := fun w => (θ.comp (ψ.comp π)) w = π w) w
      (by simp)
      (fun ap => by
        simp only [MonoidHom.comp_apply, θ, MonoidHom.coe_mk, OneHom.coe_mk, hψ_of]
        simp only [genK, hcoc_mul, hrep_act, hcoc_rep, hcoc_of, hcoc_rep_inv, mul_one, one_mul])
      (fun ap ih => by simp [map_inv, ih])
      (fun w1 w2 ih1 ih2 => by simp [map_mul, ih1, ih2])
  have hψ_surj : Surjective ψ := by
    let M : Subgroup F := ψ.range.map K.subtype
    have hM_gen : ∀ ap : Fin n × Q, genK ap ∈ M := by
      intro ap
      exact ⟨ψ (π (FreeGroup.of ap)), ⟨π (FreeGroup.of ap), rfl⟩, hψ_of ap⟩
    have hM_all : ∀ (w : F) (q : Q), (rep (act w q))⁻¹ * w * rep q ∈ M := by
      intro w
      refine FreeGroup.induction_on (C := fun w => ∀ q, (rep (act w q))⁻¹ * w * rep q ∈ M) w
        (fun q => by rw [hact_one, mul_one, inv_mul_cancel]; exact M.one_mem)
        (fun a q => hM_gen (a, q))
        (fun a _ q => by
          have hmem := M.inv_mem (hM_gen (a, act (FreeGroup.of a)⁻¹ q))
          have hq : act (FreeGroup.of a) (act (FreeGroup.of a)⁻¹ q) = q := by
            rw [← hact_mul, mul_inv_cancel, hact_one]
          simp only [genK, hq] at hmem
          have heq : (rep (act (FreeGroup.of a)⁻¹ q))⁻¹ * (FreeGroup.of a)⁻¹ * rep q =
              ((rep q)⁻¹ * FreeGroup.of a * rep (act (FreeGroup.of a)⁻¹ q))⁻¹ := by
            rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
          rw [heq]
          exact hmem)
        (fun x y hx hy q => by
          have h1 := hx (act y q)
          have h2 := hy q
          have hprod := M.mul_mem h1 h2
          rw [hact_mul]
          have heq : (rep (act x (act y q)))⁻¹ * (x * y) * rep q =
              ((rep (act x (act y q)))⁻¹ * x * rep (act y q)) *
                ((rep (act y q))⁻¹ * y * rep q) := by
            simp only [mul_assoc, mul_inv_cancel_left]
          rw [heq]
          exact hprod)
    intro k
    have hk : k.1 ∈ M := by
      have h := hM_all k.1 q0
      rw [(hstab_q0 k.1).mpr k.2, hrep_q0] at h
      simpa using h
    rcases hk with ⟨k', ⟨p, rfl⟩, hk'⟩
    exact ⟨p, Subtype.ext hk'⟩
  have hψ_bij : Bijective ψ := ⟨LeftInverse.injective hθψ, hψ_surj⟩
  exact Group.IsFinitelyPresented.equiv (MulEquiv.ofBijective ψ hψ_bij)

/-- Reidemeister-Schreier theorem: every finite-index subgroup of a finitely presented group
is finitely presented. -/
private lemma isFinitelyPresented_of_finiteIndex
    {G : Type} [Group G] [hG : Group.IsFinitelyPresented G]
    (H : Subgroup G) [H.FiniteIndex] : Group.IsFinitelyPresented H := by
  classical
  obtain ⟨n, φ, hφ_surj, R, hR_fin, hR_nc⟩ := hG.out
  let F := FreeGroup (Fin n)
  let K : Subgroup F := H.comap φ
  have hK_fi : K.FiniteIndex := by
    have _ : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
    let f : F ⧸ K → G ⧸ H :=
      Quotient.lift (fun x : F => (φ x : G ⧸ H)) fun x y hxy => by
        have hxy' : φ (x⁻¹ * y) ∈ H := (QuotientGroup.leftRel_apply).mp hxy
        rw [map_mul, map_inv] at hxy'
        exact QuotientGroup.eq.mpr hxy'
    have hf_inj : Injective f := by
      intro q1 q2 hq
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q1
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q2
      change (φ x : G ⧸ H) = (φ y : G ⧸ H) at hq
      rw [QuotientGroup.eq] at hq
      exact QuotientGroup.eq.mpr (by simpa [K, map_mul, map_inv] using hq)
    have _ : Finite (F ⧸ K) := Finite.of_injective f hf_inj
    exact Subgroup.finiteIndex_of_finite_quotient
  have _ : Group.IsFinitelyPresented K := isFinitelyPresented_subgroup_freeGroup K
  let φK : K →* H :=
    { toFun := fun k => ⟨φ k.1, k.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y => Subtype.ext (map_mul φ x.1 y.1) }
  have hφK_surj : Surjective φK := by
    intro h
    obtain ⟨x, hx⟩ := hφ_surj h.1
    exact ⟨⟨x, show φ x ∈ H from hx.symm ▸ h.2⟩, Subtype.ext hx⟩
  have hφK_ker : φK.ker.IsFinitelyNormallyGenerated := by
    have _ : Finite (F ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
    let _ : Fintype (F ⧸ K) := Fintype.ofFinite (F ⧸ K)
    let T : Set F := Set.range (fun q : F ⧸ K => (Quotient.out q : F)⁻¹)
    have hT_fin : T.Finite := Set.finite_range _
    have hT_cov : ∀ f : F, ∃ k : K, ∃ t ∈ T, f = k.1 * t := by
      intro f
      let q : F ⧸ K := (f⁻¹ : F)
      let t : F := (Quotient.out q : F)⁻¹
      have hqt : ((Quotient.out q : F) : F ⧸ K) = (f⁻¹ : F) := Quotient.out_eq q
      rw [QuotientGroup.eq] at hqt
      have hkt : f * t⁻¹ ∈ K := by
        have hinv : ((Quotient.out q : F)⁻¹ * f⁻¹)⁻¹ ∈ K := K.inv_mem hqt
        rw [mul_inv_rev, inv_inv, inv_inv] at hinv
        have htinv : t⁻¹ = Quotient.out q := inv_inv _
        rwa [htinv]
      exact ⟨⟨f * t⁻¹, hkt⟩, t, ⟨q, rfl⟩, (inv_mul_cancel_right f t).symm⟩
    have hR_le_ker : ∀ r ∈ R, r ∈ φ.ker := fun r hr => by
      rw [← hR_nc]
      exact Subgroup.subset_normalClosure hr
    let S_rel : Set K :=
      { k : K | ∃ t ∈ T, ∃ r ∈ R, k.1 = t * r * t⁻¹ }
    have hS_rel_fin : S_rel.Finite := by
      have hfin_prod : (T ×ˢ R).Finite := hT_fin.prod hR_fin
      let f_prod : T ×ˢ R → K := fun x =>
        ⟨x.1.1 * x.1.2 * x.1.1⁻¹, by
          have hr : x.1.2 ∈ φ.ker := hR_le_ker x.1.2 x.2.2
          have hconj : x.1.1 * x.1.2 * x.1.1⁻¹ ∈ φ.ker :=
            φ.normal_ker.conj_mem _ hr x.1.1
          change φ (x.1.1 * x.1.2 * x.1.1⁻¹) ∈ H
          rw [MonoidHom.mem_ker.mp hconj]
          exact H.one_mem⟩
      have hsub : S_rel ⊆ Set.range f_prod := by
        rintro ⟨k, hk⟩ ⟨t, ht, r, hr, hkr⟩
        exact ⟨⟨(t, r), ht, hr⟩, Subtype.ext hkr.symm⟩
      have _ : Finite (T ×ˢ R) := hfin_prod.to_subtype
      exact (Set.finite_range f_prod).subset hsub
    refine ⟨S_rel, hS_rel_fin, le_antisymm ?_ ?_⟩
    · refine Subgroup.normalClosure_le_normal ?_
      rintro ⟨k, hk⟩ ⟨t, _, r, hr, hkr⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      apply Subtype.ext
      change φ k = 1
      have hconj : t * r * t⁻¹ ∈ φ.ker := φ.normal_ker.conj_mem _ (hR_le_ker r hr) t
      change k = t * r * t⁻¹ at hkr
      rw [hkr]
      exact MonoidHom.mem_ker.mp hconj
    · intro k hk
      have hk_ker : k.1 ∈ φ.ker := by
        change φ k.1 = 1
        exact congrArg Subtype.val (MonoidHom.mem_ker.mp hk)
      rw [← hR_nc] at hk_ker
      let N_F : Subgroup F := (Subgroup.normalClosure S_rel).map K.subtype
      suffices hkN : k.1 ∈ N_F by
        rcases hkN with ⟨k', hk', hkk'⟩
        exact Subtype.ext hkk' ▸ hk'
      have hN_le : Subgroup.normalClosure R ≤ N_F := by
        change Subgroup.closure (Group.conjugatesOfSet R) ≤ N_F
        rw [Subgroup.closure_le]
        intro x hx
        rw [Group.mem_conjugatesOfSet_iff] at hx
        rcases hx with ⟨r, hr, hconj⟩
        rw [isConj_iff] at hconj
        rcases hconj with ⟨f, rfl⟩
        obtain ⟨k0, t, ht, rfl⟩ := hT_cov f
        have htr_ker : t * r * t⁻¹ ∈ φ.ker := φ.normal_ker.conj_mem _ (hR_le_ker r hr) t
        have htr_K : t * r * t⁻¹ ∈ K := by
          change φ (t * r * t⁻¹) ∈ H
          rw [MonoidHom.mem_ker.mp htr_ker]
          exact H.one_mem
        let x0 : K := ⟨t * r * t⁻¹, htr_K⟩
        have hx0_mem : x0 ∈ Subgroup.normalClosure S_rel :=
          Subgroup.subset_normalClosure ⟨t, ht, r, hr, rfl⟩
        have hconj_mem : k0 * x0 * k0⁻¹ ∈ Subgroup.normalClosure S_rel :=
          (Subgroup.normalClosure_normal (G := K) (s := S_rel)).conj_mem _ hx0_mem k0
        refine ⟨k0 * x0 * k0⁻¹, hconj_mem, ?_⟩
        change k0.1 * (t * r * t⁻¹) * k0.1⁻¹ = (k0.1 * t) * r * (k0.1 * t)⁻¹
        rw [mul_inv_rev]
        simp only [mul_assoc]
      exact hN_le hk_ker
  exact Group.IsFinitelyPresented.of_surjective φK hφK_surj hφK_ker

/-- Every nonempty tree in which every vertex has at least 2 neighbors is infinite. -/
private lemma infinite_of_tree_deg_ge_two {U : Type} {L : SimpleGraph U}
    (hTree : L.IsTree) (hDeg : ∀ u, (L.neighborSet u).Finite ∧ 2 ≤ Nat.card (L.neighborSet u)) :
    Infinite U := by
  classical
  obtain ⟨v0⟩ := hTree.connected.nonempty
  have hnext : ∀ u v : U, ∃ w : U, L.Adj v w ∧ w ≠ u := by
    intro u v
    by_contra hno
    push Not at hno
    have hsub : Set.range (Subtype.val : L.neighborSet v → U) ⊆ ({u} : Set U) := by
      rintro _ ⟨⟨w, hw⟩, rfl⟩
      exact Set.mem_singleton_iff.mpr (hno w hw)
    have _ : Finite (L.neighborSet v) := (hDeg v).1.to_subtype
    have hle : Nat.card (L.neighborSet v) ≤ Nat.card ({u} : Set U) := by
      rw [← Nat.card_range_of_injective (Subtype.val_injective : Injective
        (Subtype.val : L.neighborSet v → U))]
      exact Nat.card_mono (Set.toFinite _) hsub
    have h1 : Nat.card ({u} : Set U) = 1 := by simp
    have h2 := (hDeg v).2
    omega
  let step : U × U → U × U := fun p => (p.2, (hnext p.1 p.2).choose)
  let rayPair : ℕ → U × U := fun n => Nat.rec (v0, (hnext v0 v0).choose) (fun _ p => step p) n
  let f : ℕ → U := fun n => (rayPair n).1
  have hadj : ∀ n, L.Adj (f n) (f (n + 1)) := by
    intro n
    cases n with
    | zero => exact (hnext v0 v0).choose_spec.1
    | succ k => exact (hnext (rayPair k).1 (rayPair k).2).choose_spec.1
  have hnoback : ∀ n, f (n + 2) ≠ f n := fun n =>
    (hnext (rayPair n).1 (rayPair n).2).choose_spec.2
  have hwalk : ∀ d a : ℕ, ∃ p : L.Walk (f a) (f (a + d)), p.IsPath ∧
      (d = 0 ∨ ∃ (p' : L.Walk (f (a + 1)) (f (a + d))),
        p = SimpleGraph.Walk.cons (hadj a) p') := by
    intro d
    induction d with
    | zero =>
      intro a
      exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, Or.inl rfl⟩
    | succ d ih =>
      intro a
      obtain ⟨p, hp, hshape⟩ := ih (a + 1)
      have hnotmem : f a ∉ p.support := by
        intro hmem
        rcases hshape with rfl | ⟨p', rfl⟩
        · have hpnil : p = SimpleGraph.Walk.nil :=
            (hTree.existsUnique_path (f (a + 1)) (f (a + 1))).unique hp SimpleGraph.Walk.IsPath.nil
          rw [hpnil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
          exact (hadj a).ne hmem
        · have htu : (SimpleGraph.Walk.cons (hadj (a + 1)) p').takeUntil (f a) hmem =
              (hadj a).symm.toWalk :=
            (hTree.existsUnique_path (f (a + 1)) (f a)).unique
              (hp.takeUntil hmem) (hadj a).symm.isPath_toWalk
          have hmem' : f a ∈ p'.support := by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
            exact hmem.resolve_left (hadj a).ne
          rw [SimpleGraph.Walk.takeUntil_cons hmem' (hadj a).ne.symm] at htu
          have hsup := congrArg SimpleGraph.Walk.support htu
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Adj.toWalk,
            SimpleGraph.Walk.support_nil, List.cons.injEq] at hsup
          have hsup2 : f (a + 2) :: (p'.takeUntil (f a) hmem').support.tail = [f a] := by
            rw [SimpleGraph.Walk.cons_tail_support]
            exact hsup.2
          exact hnoback a (List.cons.inj hsup2).1
      have hEq : f (a + 1 + d) = f (a + (d + 1)) := congrArg f (show a + 1 + d = a + (d + 1) by omega)
      generalize hz : f (a + (d + 1)) = z at hEq ⊢
      subst hEq
      exact ⟨SimpleGraph.Walk.cons (hadj a) p, SimpleGraph.Walk.IsPath.cons hp hnotmem,
        Or.inr ⟨p, rfl⟩⟩
  refine Infinite.of_injective f ?_
  intro m n hmn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    obtain ⟨p, hp, hshape⟩ := hwalk (d + 1) m
    rcases hshape with h0 | ⟨p', rfl⟩
    · exact Nat.succ_ne_zero d h0
    · have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      have hend : f (m + (d + 1)) ∈ p'.support := SimpleGraph.Walk.end_mem_support p'
      rw [show m + d + 1 = m + (d + 1) by omega] at hmn
      exact hnd.1 (Eq.subst (motive := fun x => x ∈ p'.support) hmn.symm hend)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    obtain ⟨p, hp, hshape⟩ := hwalk (d + 1) n
    rcases hshape with h0 | ⟨p', rfl⟩
    · exact Nat.succ_ne_zero d h0
    · have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      have hend : f (n + (d + 1)) ∈ p'.support := SimpleGraph.Walk.end_mem_support p'
      rw [show n + d + 1 = n + (d + 1) by omega] at hmn
      exact hnd.1 (Eq.subst (motive := fun x => x ∈ p'.support) hmn hend)

/-- Pointwise density in a subgroup `A ≤ Perm U` is inherited by every finite-index subgroup
`Λ ≤ Γ` whenever `A` has no proper finite-index subgroups. -/
private lemma dense_of_finiteIndex
    {Γ U : Type} [Group Γ] (A : Subgroup (Perm U))
    (σ : Γ →* Perm U) (hσ_mem : ∀ g, σ g ∈ A)
    (hdense : ∀ α ∈ A, ∀ F : Finset U, ∃ g : Γ, ∀ u ∈ F, σ g u = α u)
    (hNoFI : ∀ K : Subgroup A, K.FiniteIndex → K = ⊤)
    (Λ : Subgroup Γ) [Λ.FiniteIndex] :
    ∀ α ∈ A, ∀ F : Finset U, ∃ l : Λ, ∀ u ∈ F, σ l.1 u = α u := by
  classical
  let K_clo : Subgroup A :=
    { carrier := { α : A | ∀ F : Finset U, ∃ l : Λ, ∀ u ∈ F, σ l.1 u = α.1 u }
      one_mem' := fun F => ⟨1, fun _ _ => by simp⟩
      mul_mem' := by
        intro α β hα hβ F
        obtain ⟨l2, hl2⟩ := hβ F
        obtain ⟨l1, hl1⟩ := hα (F.image β.1)
        refine ⟨l1 * l2, fun u hu => ?_⟩
        simp only [Subgroup.coe_mul, map_mul, Perm.mul_apply, hl2 u hu]
        exact hl1 (β.1 u) (Finset.mem_image_of_mem β.1 hu)
      inv_mem' := by
        intro α hα F
        obtain ⟨l, hl⟩ := hα (F.image α.1.symm)
        refine ⟨l⁻¹, fun u hu => ?_⟩
        have h1 : σ l.1 (α.1.symm u) = u := by
          have := hl (α.1.symm u) (Finset.mem_image_of_mem α.1.symm hu)
          simpa using this
        have h2 := congrArg (σ l.1).symm h1
        simpa [map_inv] using h2.symm }
  have hK_fi : K_clo.FiniteIndex := by
    have _ : Finite (Γ ⧸ Λ) := Subgroup.finite_quotient_of_finiteIndex
    let _ : Fintype (Γ ⧸ Λ) := Fintype.ofFinite (Γ ⧸ Λ)
    let R : Finset Γ := Finset.univ.image (fun q : Γ ⧸ Λ => (Quotient.out q : Γ))
    have hR_cov : ∀ g : Γ, ∃ r ∈ R, ∃ l : Λ, g = r * l.1 := by
      intro g
      let q : Γ ⧸ Λ := (g : Γ ⧸ Λ)
      let r : Γ := Quotient.out q
      have hr : r ∈ R := Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
      have hqr : (r : Γ ⧸ Λ) = (g : Γ ⧸ Λ) := Quotient.out_eq q
      rw [QuotientGroup.eq] at hqr
      exact ⟨r, hr, ⟨r⁻¹ * g, hqr⟩, by group⟩
    have hcoset : ∀ α : A, ∃ r ∈ R, (⟨σ r, hσ_mem r⟩ : A)⁻¹ * α ∈ K_clo := by
      intro α
      by_contra hno
      push Not at hno
      have hbad : ∀ r : R, ∃ F : Finset U, ∀ l : Λ, ¬ ∀ u ∈ F, σ l.1 u = ((σ r.1)⁻¹ * α.1) u := by
        intro r
        have hnr := hno r.1 r.2
        change ¬ ∀ F : Finset U, ∃ l : Λ, ∀ u ∈ F, σ l.1 u = ((σ r.1)⁻¹ * α.1) u at hnr
        obtain ⟨F, hF⟩ := Classical.not_forall.mp hnr
        exact ⟨F, fun l hl => hF ⟨l, hl⟩⟩
      let F_all : Finset U := Finset.univ.biUnion fun r : R => (hbad r).choose
      obtain ⟨g, hg⟩ := hdense α.1 α.2 F_all
      obtain ⟨r, hr, l, rfl⟩ := hR_cov g
      have hfail := (hbad ⟨r, hr⟩).choose_spec l
      apply hfail
      intro u hu
      have hu_all : u ∈ F_all :=
        Finset.mem_biUnion.mpr ⟨⟨r, hr⟩, Finset.mem_univ _, hu⟩
      have hgu : σ r (σ l.1 u) = α.1 u := by
        simpa [map_mul, Perm.mul_apply] using hg u hu_all
      have hinv := congrArg (σ r).symm hgu
      simpa [Perm.mul_apply] using hinv
    let φ : R → A ⧸ K_clo := fun r => ((⟨σ r.1, hσ_mem r.1⟩ : A) : _)
    have hφ_surj : Surjective φ := by
      intro q
      obtain ⟨α, rfl⟩ := Quotient.exists_rep q
      obtain ⟨r, hr, hmem⟩ := hcoset α
      refine ⟨⟨r, hr⟩, ?_⟩
      exact QuotientGroup.eq.mpr hmem
    have _ : Finite (A ⧸ K_clo) := Finite.of_surjective φ hφ_surj
    exact Subgroup.finiteIndex_of_finite_quotient
  have hK_top : K_clo = ⊤ := hNoFI K_clo hK_fi
  intro α hα F
  have hmem : (⟨α, hα⟩ : A) ∈ K_clo := by rw [hK_top]; trivial
  exact hmem F

/-- Local 2-transitivity and non-discreteness pass from `A ≤ Perm U` to any pointwise-dense
subgroup action. -/
private lemma loc2trans_and_nondiscrete_of_dense
    {Λ U : Type} [Group Λ] {L : SimpleGraph U} (A : Subgroup (Perm U))
    (σ : Λ →* Perm U)
    (hdense : ∀ α ∈ A, ∀ F : Finset U, ∃ l : Λ, ∀ u ∈ F, σ l u = α u)
    (h2t : ∀ v a b a' b', L.Adj v a → L.Adj v b → a ≠ b →
      L.Adj v a' → L.Adj v b' → a' ≠ b' →
      ∃ α ∈ A, α v = v ∧ α a = a' ∧ α b = b')
    (hInfStab : ∀ v, Infinite {α : A // α.1 v = v}) :
    (∀ v, Infinite (Set.range (fun g : {g : Λ // σ g v = v} => σ g.1))) ∧
    (∀ v a b a' b', L.Adj v a → L.Adj v b → a ≠ b →
      L.Adj v a' → L.Adj v b' → a' ≠ b' →
      ∃ l : Λ, σ l v = v ∧ σ l a = a' ∧ σ l b = b') := by
  classical
  constructor
  · intro v
    by_contra hnotinf
    have hfin_range : (Set.range (fun g : {g : Λ // σ g v = v} => σ g.1)).Finite :=
      Set.finite_coe_iff.mp (not_infinite_iff_finite.mp hnotinf)
    let S_set : Set (Perm U) := Set.range (fun g : {g : Λ // σ g v = v} => σ g.1)
    have hex_out : ∃ α : {α : A // α.1 v = v}, α.1.1 ∉ S_set := by
      by_contra hall
      push Not at hall
      have _ : Infinite {α : A // α.1 v = v} := hInfStab v
      have _ : Finite S_set := hfin_range.to_subtype
      have _ : Finite {α : A // α.1 v = v} :=
        Finite.of_injective (fun x : {α : A // α.1 v = v} =>
          (⟨x.1.1, hall x⟩ : S_set))
          (fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun z : S_set => z.1) hab)))
      exact not_finite {α : A // α.1 v = v}
    obtain ⟨⟨α, hαv⟩, hα_out⟩ := hex_out
    have hdiff : ∀ π : S_set, ∃ u : U, α.1 u ≠ π.1 u := by
      intro π
      by_contra hall
      push Not at hall
      exact hα_out (by
        have heq : α.1 = π.1 := Perm.ext hall
        rw [heq]
        exact π.2)
    let _ : Fintype S_set := hfin_range.fintype
    let F : Finset U := insert v (Finset.univ.image fun π : S_set => (hdiff π).choose)
    obtain ⟨l, hl⟩ := hdense α.1 α.2 F
    have hlv : σ l v = v := (hl v (Finset.mem_insert_self v _)).trans hαv
    have hmem : σ l ∈ S_set := ⟨⟨l, hlv⟩, rfl⟩
    let π0 : S_set := ⟨σ l, hmem⟩
    have hu_mem : (hdiff π0).choose ∈ F :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ π0))
    exact (hdiff π0).choose_spec (hl _ hu_mem).symm
  · intro v a b a' b' hva hvb hab hva' hvb' ha'b'
    obtain ⟨α, hα, hαv, hαa, hαb⟩ := h2t v a b a' b' hva hvb hab hva' hvb' ha'b'
    obtain ⟨l, hl⟩ := hdense α hα ({v, a, b} : Finset U)
    refine ⟨l, ?_, ?_, ?_⟩
    · exact (hl v (by simp)).trans hαv
    · exact (hl a (by simp)).trans hαa
    · exact (hl b (by simp)).trans hαb

/-- Cocompactness of a group action on `U 0 × U 1` passes to any finite-index subgroup. -/
private lemma cocompact_of_finiteIndex
    {Γ U0 U1 : Type} [Group Γ] (σ0 : Γ →* Perm U0) (σ1 : Γ →* Perm U1)
    (hCoc : ∃ E : Finset (U0 × U1), ∀ u v, ∃ g : Γ, (σ0 g u, σ1 g v) ∈ E)
    (Λ : Subgroup Γ) [Λ.FiniteIndex] :
    ∃ E' : Finset (U0 × U1), ∀ u v, ∃ l : Λ, (σ0 l.1 u, σ1 l.1 v) ∈ E' := by
  classical
  rcases hCoc with ⟨E, hE⟩
  have _ : Finite (Γ ⧸ Λ) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (Γ ⧸ Λ) := Fintype.ofFinite (Γ ⧸ Λ)
  let R : Finset Γ := Finset.univ.image (fun q : Γ ⧸ Λ => (Quotient.out q : Γ))
  let E' : Finset (U0 × U1) :=
    R.biUnion fun r => E.image fun p => (σ0 r⁻¹ p.1, σ1 r⁻¹ p.2)
  refine ⟨E', fun u v => ?_⟩
  obtain ⟨g, hg⟩ := hE u v
  let q : Γ ⧸ Λ := (g : Γ ⧸ Λ)
  let r : Γ := Quotient.out q
  have hr : r ∈ R := Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
  have hqr : (r : Γ ⧸ Λ) = (g : Γ ⧸ Λ) := Quotient.out_eq q
  rw [QuotientGroup.eq] at hqr
  refine ⟨⟨r⁻¹ * g, hqr⟩, Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr
    ⟨(σ0 g u, σ1 g v), hg, ?_⟩⟩⟩
  simp [map_mul, map_inv, Perm.mul_apply]

/-- `H1`: Existence of a finitely presented, non-residually-finite, free cocompact
color-preserving lattice `Γ` on a product of two 2-colored regular locally finite trees of
degrees at least 6 whose projections are pointwise dense in the color-preserving tree
automorphism groups. -/
def H1 : Prop :=
  ∃ (Γ : Type) (_ : Group Γ), Group.IsFinitelyPresented Γ ∧
    (∃ g₀ : Γ, g₀ ≠ 1 ∧ ∀ K : Subgroup Γ, K.FiniteIndex → g₀ ∈ K) ∧
    ∃ (U : Fin 2 → Type) (L : ∀ i, SimpleGraph (U i)) (d : ∀ i, U i → Bool)
      (σ : ∀ i, Γ →* Perm (U i)),
      (∀ i, (L i).IsTree ∧ (∀ u v, (L i).Adj u v → d i u ≠ d i v ∧ ∀ g, (L i).Adj (σ i g u) (σ i g v)) ∧
        (∀ g u, d i (σ i g u) = d i u) ∧
        (∃ k : ℕ, 6 ≤ k ∧ ∀ u, ((L i).neighborSet u).Finite ∧ Nat.card ((L i).neighborSet u) = k) ∧
        (∀ α : Perm (U i), (∀ u v, (L i).Adj u v ↔ (L i).Adj (α u) (α v)) →
          (∀ u, d i (α u) = d i u) → ∀ F : Finset (U i), ∃ g : Γ, ∀ u ∈ F, σ i g u = α u)) ∧
      (∀ g u v, σ 0 g u = u → σ 1 g v = v → g = 1) ∧
      (∃ E : Finset (U 0 × U 1), ∀ u v, ∃ g, (σ 0 g u, σ 1 g v) ∈ E)

/-- `H2`: Tits (1970) structural theorem for the color-preserving automorphism group of a
`k`-regular 2-colored tree (`k ≥ 6`): it has no proper finite-index subgroups, is locally
2-transitive, and has infinite vertex stabilizers. -/
def H2 : Prop :=
  ∀ (U : Type) (L : SimpleGraph U) (d : U → Bool) (k : ℕ),
    L.IsTree → (∀ u v, L.Adj u v → d u ≠ d v) →
    6 ≤ k → (∀ u, (L.neighborSet u).Finite ∧ Nat.card (L.neighborSet u) = k) →
    ∀ (A : Subgroup (Perm U)),
      (∀ f : Perm U, f ∈ A ↔ (∀ u v, L.Adj u v ↔ L.Adj (f u) (f v)) ∧ ∀ u, d (f u) = d u) →
      (∀ K : Subgroup A, K.FiniteIndex → K = ⊤) ∧
      (∀ v a b a' b', L.Adj v a → L.Adj v b → a ≠ b →
        L.Adj v a' → L.Adj v b' → a' ≠ b' →
        ∃ α ∈ A, α v = v ∧ α a = a' ∧ α b = b') ∧
      (∀ v, Infinite {α : A // α.1 v = v})

/-- `H3`: Burger-Mozes / Bader-Shalom Normal Subgroup Theorem for faithful cocompact
color-preserving lattices on a product of two locally finite trees of degrees at least 6. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] (V : Fin 2 → Type) (T : ∀ i, SimpleGraph (V i))
    (c : ∀ i, V i → Bool) (ρ : ∀ i, G →* Perm (V i)),
    (∀ i, (T i).IsTree ∧ (∀ u v, (T i).Adj u v → c i u ≠ c i v) ∧
      (∀ g u v, (T i).Adj u v → (T i).Adj (ρ i g u) (ρ i g v)) ∧
      (∀ g u, c i (ρ i g u) = c i u) ∧
      (∀ v, ((T i).neighborSet v).Finite ∧ 6 ≤ Nat.card ((T i).neighborSet v)) ∧
      (∀ v, Infinite (Set.range (fun g : {g : G // ρ i g v = v} => ρ i g.1))) ∧
      (∀ v a b a' b', (T i).Adj v a → (T i).Adj v b → a ≠ b →
        (T i).Adj v a' → (T i).Adj v b' → a' ≠ b' →
        ∃ g, ρ i g v = v ∧ ρ i g a = a' ∧ ρ i g b = b')) →
    (∀ g, (∀ i, ρ i g = 1) → g = 1) →
    (∀ v0 v1, Finite {g : G | ρ 0 g v0 = v0 ∧ ρ 1 g v1 = v1}) →
    (∃ F : Finset (V 0 × V 1), ∀ p : V 0 × V 1, ∃ g : G, (ρ 0 g p.1, ρ 1 g p.2) ∈ F) →
    ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N.FiniteIndex

theorem main : H1 → H2 → H3 → OMA.R_mo_462593_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3
  rcases h1 with ⟨Γ, hΓ, hFPΓ, ⟨g₀, hg₀_ne, hg₀_mem⟩, U, L, d, σ, hL, hFree, hCoc⟩
  let _ : Group Γ := hΓ
  let A : ∀ i, Subgroup (Perm (U i)) := fun i =>
    { carrier := { f : Perm (U i) |
        (∀ u v, (L i).Adj u v ↔ (L i).Adj (f u) (f v)) ∧ ∀ u, d i (f u) = d i u }
      mul_mem' := fun {f g} hf hg =>
        ⟨fun u v => (hg.1 u v).trans (hf.1 (g u) (g v)), fun u => by simp [Perm.mul_apply, hf.2, hg.2]⟩
      one_mem' := ⟨fun _ _ => Iff.rfl, fun _ => rfl⟩
      inv_mem' := fun {f} hf =>
        ⟨fun u v => by simpa using (hf.1 (f⁻¹ u) (f⁻¹ v)).symm,
         fun u => by have h := hf.2 (f⁻¹ u); simpa using h.symm⟩ }
  have hσ_mem : ∀ i g, σ i g ∈ A i := by
    intro i g
    refine ⟨fun u v => ⟨fun huv => ((hL i).2.1 u v huv).2 g, fun huv => ?_⟩, (hL i).2.2.1 g⟩
    have hinv := ((hL i).2.1 _ _ huv).2 g⁻¹
    simpa [map_inv] using hinv
  have hTits : ∀ i,
      (∀ K : Subgroup (A i), K.FiniteIndex → K = ⊤) ∧
      (∀ v a b a' b', (L i).Adj v a → (L i).Adj v b → a ≠ b →
        (L i).Adj v a' → (L i).Adj v b' → a' ≠ b' →
        ∃ α ∈ A i, α v = v ∧ α a = a' ∧ α b = b') ∧
      (∀ v, Infinite {α : A i // α.1 v = v}) := by
    intro i
    rcases (hL i).2.2.2.1 with ⟨k, hk, hdeg⟩
    exact h2 (U i) (L i) (d i) k (hL i).1 (fun u v huv => ((hL i).2.1 u v huv).1) hk hdeg
      (A i) (fun _ => Iff.rfl)
  have hInfU : ∀ i, Infinite (U i) := by
    intro i
    rcases (hL i).2.2.2.1 with ⟨k, hk, hdeg⟩
    exact infinite_of_tree_deg_ge_two (hL i).1
      (fun u => ⟨(hdeg u).1, by rw [(hdeg u).2]; omega⟩)
  have hJustInf_fi : ∀ (Λ : Subgroup Γ) [Λ.FiniteIndex],
      ∀ N : Subgroup Λ, N.Normal → N ≠ ⊥ → N.FiniteIndex := by
    intro Λ _
    let σΛ : ∀ i, Λ →* Perm (U i) := fun i => (σ i).comp Λ.subtype
    have hTreesΛ : ∀ i, (L i).IsTree ∧ (∀ u v, (L i).Adj u v → d i u ≠ d i v) ∧
        (∀ g u v, (L i).Adj u v → (L i).Adj (σΛ i g u) (σΛ i g v)) ∧
        (∀ g u, d i (σΛ i g u) = d i u) ∧
        (∀ v, ((L i).neighborSet v).Finite ∧ 6 ≤ Nat.card ((L i).neighborSet v)) ∧
        (∀ v, Infinite (Set.range (fun g : {g : Λ // σΛ i g v = v} => σΛ i g.1))) ∧
        (∀ v a b a' b', (L i).Adj v a → (L i).Adj v b → a ≠ b →
          (L i).Adj v a' → (L i).Adj v b' → a' ≠ b' →
          ∃ g, σΛ i g v = v ∧ σΛ i g a = a' ∧ σΛ i g b = b') := by
      intro i
      have hdenseΛ : ∀ α ∈ A i, ∀ F : Finset (U i),
          ∃ l : Λ, ∀ u ∈ F, σΛ i l u = α u :=
        dense_of_finiteIndex (A i) (σ i) (hσ_mem i)
          (fun α hα => (hL i).2.2.2.2 α hα.1 hα.2) (hTits i).1 Λ
      have h2t_nd := loc2trans_and_nondiscrete_of_dense (A i) (σΛ i) hdenseΛ (hTits i).2.1 (hTits i).2.2
      rcases (hL i).2.2.2.1 with ⟨k, hk, hdeg⟩
      refine ⟨(hL i).1, fun u v huv => ((hL i).2.1 u v huv).1,
        fun g u v huv => ((hL i).2.1 u v huv).2 g.1,
        fun g u => (hL i).2.2.1 g.1 u,
        fun v => ⟨(hdeg v).1, by rw [(hdeg v).2]; exact hk⟩,
        h2t_nd.1, h2t_nd.2⟩
    have hFaithΛ : ∀ g : Λ, (∀ i, σΛ i g = 1) → g = 1 := by
      intro g hg
      obtain ⟨u0⟩ := (hL 0).1.connected.nonempty
      obtain ⟨u1⟩ := (hL 1).1.connected.nonempty
      have h0 : σ 0 g.1 u0 = u0 := by
        have := congrArg (fun π : Perm (U 0) => π u0) (hg 0)
        simpa [σΛ] using this
      have h1 : σ 1 g.1 u1 = u1 := by
        have := congrArg (fun π : Perm (U 1) => π u1) (hg 1)
        simpa [σΛ] using this
      exact Subtype.ext (hFree g.1 u0 u1 h0 h1)
    have hFinStabΛ : ∀ v0 v1, Finite {g : Λ | σΛ 0 g v0 = v0 ∧ σΛ 1 g v1 = v1} := by
      intro v0 v1
      have hsub : Subsingleton {g : Λ | σΛ 0 g v0 = v0 ∧ σΛ 1 g v1 = v1} :=
        ⟨fun a b => Subtype.ext (Subtype.ext
          ((hFree a.1.1 v0 v1 a.2.1 a.2.2).trans (hFree b.1.1 v0 v1 b.2.1 b.2.2).symm))⟩
      exact Finite.of_subsingleton
    have hCocΛ : ∃ F : Finset (U 0 × U 1), ∀ p : U 0 × U 1,
        ∃ g : Λ, (σΛ 0 g p.1, σΛ 1 g p.2) ∈ F := by
      obtain ⟨E', hE'⟩ := cocompact_of_finiteIndex (σ 0) (σ 1) hCoc Λ
      exact ⟨E', fun p => hE' p.1 p.2⟩
    exact h3 Λ U L d σΛ hTreesΛ hFaithΛ hFinStabΛ hCocΛ
  let S : Subgroup Γ := ⨅ (K : Subgroup Γ) (_ : K.FiniteIndex), K
  have hS_mem : ∀ x : Γ, x ∈ S ↔ ∀ K : Subgroup Γ, K.FiniteIndex → x ∈ K := by
    intro x
    simp [S]
  have hS_normal : S.Normal := by
    refine ⟨fun x hx g => ?_⟩
    rw [hS_mem] at hx ⊢
    intro K hK
    have _ : K.FiniteIndex := hK
    have hnc_fi : K.normalCore.FiniteIndex := Subgroup.finiteIndex_normalCore K
    have hx_nc : x ∈ K.normalCore := hx K.normalCore hnc_fi
    exact Subgroup.normalCore_le K ((Subgroup.normalCore_normal K).conj_mem x hx_nc g)
  have hS_ne_bot : S ≠ ⊥ := by
    intro hbot
    have hg0_S : g₀ ∈ S := (hS_mem g₀).mpr hg₀_mem
    rw [hbot, Subgroup.mem_bot] at hg0_S
    exact hg₀_ne hg0_S
  have hS_fi : S.FiniteIndex := by
    let S_top : Subgroup (⊤ : Subgroup Γ) := S.subgroupOf (⊤ : Subgroup Γ)
    have hS_top_norm : S_top.Normal := by
      refine ⟨fun x hx g => ?_⟩
      exact hS_normal.conj_mem x.1 hx g.1
    have hS_top_ne : S_top ≠ ⊥ := by
      intro hbot
      apply hS_ne_bot
      ext x
      have hmem : (⟨x, trivial⟩ : (⊤ : Subgroup Γ)) ∈ S_top ↔
          (⟨x, trivial⟩ : (⊤ : Subgroup Γ)) ∈ (⊥ : Subgroup (⊤ : Subgroup Γ)) := by
        rw [hbot]
      simpa [S_top, Subgroup.mem_subgroupOf, Subtype.ext_iff] using hmem
    have _ : (⊤ : Subgroup Γ).FiniteIndex := inferInstance
    have hS_top_fi : S_top.FiniteIndex := hJustInf_fi ⊤ S_top hS_top_norm hS_top_ne
    have _ : Finite ((⊤ : Subgroup Γ) ⧸ S_top) := Subgroup.finite_quotient_of_finiteIndex
    let e : (⊤ : Subgroup Γ) ⧸ S_top → Γ ⧸ S :=
      Quotient.lift (fun x : (⊤ : Subgroup Γ) => (x.1 : Γ ⧸ S)) fun x y hxy => by
        have hxy' : x⁻¹ * y ∈ S_top := (QuotientGroup.leftRel_apply).mp hxy
        exact QuotientGroup.eq.mpr hxy'
    have he_surj : Surjective e := by
      intro q
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact ⟨((⟨x, trivial⟩ : (⊤ : Subgroup Γ)) : (⊤ : Subgroup Γ) ⧸ S_top), rfl⟩
    have _ : Finite (Γ ⧸ S) := Finite.of_surjective e he_surj
    exact Subgroup.finiteIndex_of_finite_quotient
  have hFPS : Group.IsFinitelyPresented S := isFinitelyPresented_of_finiteIndex S
  have hCocS : ∃ E' : Finset (U 0 × U 1), ∀ u v, ∃ s : S, (σ 0 s.1 u, σ 1 s.1 v) ∈ E' :=
    cocompact_of_finiteIndex (σ 0) (σ 1) hCoc S
  have hS_no_fi : ∀ K : Subgroup S, K.FiniteIndex → K = ⊤ := by
    intro K hK
    have _ : K.FiniteIndex := hK
    have hKS_fi : (K.map S.subtype).FiniteIndex := by
      have _ : Finite (Γ ⧸ S) := Subgroup.finite_quotient_of_finiteIndex
      have _ : Finite (S ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
      let f : (Γ ⧸ S) × (S ⧸ K) → Γ ⧸ (K.map S.subtype) := fun p =>
        Quotient.liftOn p.2 (fun s : S => ((Quotient.out p.1 : Γ) * s.1 : Γ ⧸ K.map S.subtype))
          fun s1 s2 h12 => by
            have h12' : s1⁻¹ * s2 ∈ K := (QuotientGroup.leftRel_apply).mp h12
            refine QuotientGroup.eq.mpr ?_
            refine ⟨s1⁻¹ * s2, h12', ?_⟩
            change (s1.1)⁻¹ * s2.1 = ((Quotient.out p.1 : Γ) * s1.1)⁻¹ * ((Quotient.out p.1 : Γ) * s2.1)
            group
      have hf_surj : Surjective f := by
        intro q
        obtain ⟨g, rfl⟩ := Quotient.exists_rep q
        let qS : Γ ⧸ S := (g : Γ ⧸ S)
        have hqr : ((Quotient.out qS : Γ) : Γ ⧸ S) = (g : Γ ⧸ S) := Quotient.out_eq qS
        rw [QuotientGroup.eq] at hqr
        let s : S := ⟨(Quotient.out qS : Γ)⁻¹ * g, hqr⟩
        refine ⟨(qS, (s : S ⧸ K)), ?_⟩
        change (((Quotient.out qS : Γ) * ((Quotient.out qS : Γ)⁻¹ * g) : Γ) : Γ ⧸ K.map S.subtype) = _
        rw [mul_inv_cancel_left]
      have _ : Finite (Γ ⧸ (K.map S.subtype)) := Finite.of_surjective f hf_surj
      exact Subgroup.finiteIndex_of_finite_quotient
    rw [eq_top_iff]
    intro s _
    have hs_mem : s.1 ∈ K.map S.subtype := (hS_mem s.1).mp s.2 (K.map S.subtype) hKS_fi
    rcases hs_mem with ⟨s', hs', hs'eq⟩
    exact Subtype.ext hs'eq ▸ hs'
  have hInfS : Infinite S := by
    by_contra hnotinf
    have _ : Finite S := not_infinite_iff_finite.mp hnotinf
    rcases hCocS with ⟨E', hE'⟩
    obtain ⟨u1⟩ := (hL 1).1.connected.nonempty
    let img : Set (U 0) := ⋃ s : S, (fun p : U 0 × U 1 => (σ 0 s.1)⁻¹ p.1) '' (E' : Set (U 0 × U 1))
    have himg_fin : img.Finite :=
      Set.finite_iUnion fun _ => E'.finite_toSet.image _
    have huniv : (Set.univ : Set (U 0)) ⊆ img := by
      intro u0 _
      obtain ⟨s, hs⟩ := hE' u0 u1
      refine Set.mem_iUnion.mpr ⟨s, (σ 0 s.1 u0, σ 1 s.1 u1), hs, ?_⟩
      simp
    have hU0_fin : (Set.univ : Set (U 0)).Finite := himg_fin.subset huniv
    have _ : Finite (U 0) := Set.finite_univ_iff.mp hU0_fin
    exact not_finite (U 0)
  have hSimpS : IsSimpleGroup S := by
    have _ : Nontrivial S := inferInstance
    refine ⟨fun N hN => ?_⟩
    by_cases hbot : N = ⊥
    · exact Or.inl hbot
    · exact Or.inr (hS_no_fi N (hJustInf_fi S N hN hbot))
  let σS : ∀ i, S →* Perm (U i) := fun i => (σ i).comp S.subtype
  have hσS_nt : ∀ i, σS i ≠ 1 := by
    intro i htriv
    rcases hCocS with ⟨E', hE'⟩
    fin_cases i
    · obtain ⟨u1⟩ := (hL 1).1.connected.nonempty
      have hsub : (Set.univ : Set (U 0)) ⊆ Prod.fst '' (E' : Set (U 0 × U 1)) := by
        intro u0 _
        obtain ⟨s, hs⟩ := hE' u0 u1
        have hfix : σ 0 s.1 u0 = u0 := by
          have h0 : σ 0 s.1 = 1 := by
            have := DFunLike.congr_fun htriv s
            simpa [σS] using this
          simp [h0]
        exact ⟨(σ 0 s.1 u0, σ 1 s.1 u1), hs, hfix⟩
      have _ : Finite (U 0) := Set.finite_univ_iff.mp ((E'.finite_toSet.image Prod.fst).subset hsub)
      exact not_finite (U 0)
    · obtain ⟨u0⟩ := (hL 0).1.connected.nonempty
      have hsub : (Set.univ : Set (U 1)) ⊆ Prod.snd '' (E' : Set (U 0 × U 1)) := by
        intro u1 _
        obtain ⟨s, hs⟩ := hE' u0 u1
        have hfix : σ 1 s.1 u1 = u1 := by
          have h1 : σ 1 s.1 = 1 := by
            have := DFunLike.congr_fun htriv s
            simpa [σS] using this
          simp [h1]
        exact ⟨(σ 0 s.1 u0, σ 1 s.1 u1), hs, hfix⟩
      have _ : Finite (U 1) := Set.finite_univ_iff.mp ((E'.finite_toSet.image Prod.snd).subset hsub)
      exact not_finite (U 1)
  refine ⟨S, inferInstance, hFPS, hInfS, hSimpS, U, L, d, σS, ?_, ?_, hCocS⟩
  · intro i
    exact ⟨(hL i).1,
      fun u v huv => ⟨((hL i).2.1 u v huv).1, fun s => ((hL i).2.1 u v huv).2 s.1⟩,
      fun s u => (hL i).2.2.1 s.1 u,
      (hL i).2.2.2.1,
      hσS_nt i⟩
  · intro s u v h0 h1
    exact Subtype.ext (hFree s.1 u v h0 h1)

end OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1
