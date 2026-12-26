import OMAStatements.S_mo_295254
import Mathlib

open OMA.S_mo_295254

section Sl2Helpers

variable {H : Type*} [AddCommGroup H] [Module ℚ H] {e f h : Module.End ℚ H}

private lemma mem_ws_iff (m : ℤ) (v : H) :
    v ∈ weightSpace H h m ↔ h v = (m : ℚ) • v := by
  rw [weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

private lemma he_apply (hhe : h * e - e * h = (2 : ℚ) • e) (v : H) :
    h (e v) = e (h v) + (2 : ℚ) • e v := by
  have h1 := LinearMap.congr_fun hhe v
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply] at h1
  exact eq_add_of_sub_eq' h1

private lemma hf_apply (hhf : h * f - f * h = (-2 : ℚ) • f) (v : H) :
    h (f v) = f (h v) - (2 : ℚ) • f v := by
  have h1 := LinearMap.congr_fun hhf v
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply] at h1
  have h2 := eq_add_of_sub_eq' h1
  rw [h2]; module

private lemma ef_apply (hef : e * f - f * e = h) (v : H) :
    e (f v) = f (e v) + h v := by
  have h1 := LinearMap.congr_fun hef v
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply] at h1
  exact eq_add_of_sub_eq' h1

private lemma ws_e (hhe : h * e - e * h = (2 : ℚ) • e) {m : ℤ} {v : H}
    (hv : v ∈ weightSpace H h m) : e v ∈ weightSpace H h (m + 2) := by
  rw [mem_ws_iff] at hv ⊢
  rw [he_apply hhe, hv, map_smul]; push_cast; module

private lemma ws_f (hhf : h * f - f * h = (-2 : ℚ) • f) {m : ℤ} {v : H}
    (hv : v ∈ weightSpace H h m) : f v ∈ weightSpace H h (m - 2) := by
  rw [mem_ws_iff] at hv ⊢
  rw [hf_apply hhf, hv, map_smul]; push_cast; module

private lemma ws_e_pow (hhe : h * e - e * h = (2 : ℚ) • e) (r : ℕ) {m : ℤ} {v : H}
    (hv : v ∈ weightSpace H h m) : (e ^ r) v ∈ weightSpace H h (m + 2 * r) := by
  induction r with
  | zero => simpa using hv
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply]
    have h1 := ws_e hhe ih
    convert h1 using 2; push_cast; ring

private lemma ws_f_pow (hhf : h * f - f * h = (-2 : ℚ) • f) (r : ℕ) {m : ℤ} {v : H}
    (hv : v ∈ weightSpace H h m) : (f ^ r) v ∈ weightSpace H h (m - 2 * r) := by
  induction r with
  | zero => simpa using hv
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply]
    have h1 := ws_f hhf ih
    convert h1 using 2; push_cast; ring

private lemma h_e_pow (hhe : h * e - e * h = (2 : ℚ) • e) (r : ℕ) (v : H) :
    h ((e ^ r) v) = (e ^ r) (h v) + ((2 * r : ℕ) : ℚ) • (e ^ r) v := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, he_apply hhe, ih, map_add, map_smul]
    push_cast; module

private lemma h_f_pow (hhf : h * f - f * h = (-2 : ℚ) • f) (r : ℕ) (v : H) :
    h ((f ^ r) v) = (f ^ r) (h v) - ((2 * r : ℕ) : ℚ) • (f ^ r) v := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, hf_apply hhf, ih, map_sub, map_smul]
    push_cast; module

private lemma er_f_comm (hhe : h * e - e * h = (2 : ℚ) • e) (hef : e * f - f * e = h)
    (r : ℕ) (v : H) :
    (e ^ r) (f v) - f ((e ^ r) v) =
      (r : ℚ) • (e ^ (r - 1)) (h v + ((r : ℚ) - 1) • v) := by
  induction r with
  | zero => simp
  | succ r ih =>
    cases r with
    | zero =>
      simp only [pow_zero, Nat.sub_self, Module.End.one_apply, Nat.cast_one, zero_add, pow_one,
        one_smul, sub_self, zero_smul, add_zero]
      exact sub_eq_of_eq_add' (ef_apply hef v)
    | succ r =>
      have h1 : (e ^ (r + 2)) (f v) - f ((e ^ (r + 2)) v) =
          e ((e ^ (r + 1)) (f v) - f ((e ^ (r + 1)) v)) +
            (e (f ((e ^ (r + 1)) v)) - f (e ((e ^ (r + 1)) v))) := by
        rw [show r + 2 = (r + 1) + 1 by omega, pow_succ', Module.End.mul_apply,
          Module.End.mul_apply, map_sub]
        abel
      rw [h1, ih]
      have h2 : e (f ((e ^ (r + 1)) v)) - f (e ((e ^ (r + 1)) v)) = h ((e ^ (r + 1)) v) := by
        exact sub_eq_of_eq_add' (ef_apply hef _)
      rw [h2, h_e_pow hhe (r + 1) v]
      have hstep : e ((e ^ r) (h v + (((r + 1 : ℕ) : ℚ) - 1) • v)) =
          (e ^ (r + 1)) (h v + (((r + 1 : ℕ) : ℚ) - 1) • v) := by
        rw [pow_succ', Module.End.mul_apply]
      rw [Nat.add_sub_cancel, map_smul, hstep]
      have hgoal_rhs : ((r + 2 : ℕ) : ℚ) • (e ^ (r + 1)) (h v + (((r + 2 : ℕ) : ℚ) - 1) • v) =
          ((r + 2 : ℕ) : ℚ) • (e ^ (r + 1)) (h v) +
            (((r + 2 : ℕ) : ℚ) * ((r + 1 : ℕ) : ℚ)) • (e ^ (r + 1)) v := by
        rw [map_add, map_smul, smul_add, smul_smul]; push_cast; ring_nf
      rw [map_add, map_smul, smul_add, smul_smul]
      simp only [Nat.add_sub_cancel] at hgoal_rhs ⊢
      rw [hgoal_rhs]; push_cast; module

private lemma e_fr_comm (hhf : h * f - f * h = (-2 : ℚ) • f) (hef : e * f - f * e = h)
    (r : ℕ) (v : H) :
    e ((f ^ r) v) - (f ^ r) (e v) =
      (r : ℚ) • (f ^ (r - 1)) (h v - ((r : ℚ) - 1) • v) := by
  have hhe' : (-h) * f - f * (-h) = (2 : ℚ) • f := by
    ext x; simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, map_neg]
    have := hf_apply hhf x; rw [this]; module
  have hef' : f * e - e * f = -h := by
    ext x; simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply]
    have := ef_apply hef x; rw [this]; abel
  have hres := er_f_comm (e := f) (f := e) (h := -h) hhe' hef' r v
  have hneg : f ((f ^ (r - 1)) (e v)) = f ((f ^ (r - 1)) (e v)) := rfl
  have : (f ^ r) (e v) - e ((f ^ r) v) =
      (r : ℚ) • (f ^ (r - 1)) ((-h) v + ((r : ℚ) - 1) • v) := hres
  have := congrArg Neg.neg this
  simpa only [neg_sub, ← smul_neg, ← map_neg, LinearMap.neg_apply, neg_add_rev, neg_neg,
    sub_eq_add_neg, add_comm] using this

private lemma er_f_ws (hhe : h * e - e * h = (2 : ℚ) • e) (hef : e * f - f * e = h)
    (r : ℕ) {m : ℤ} {v : H} (hv : v ∈ weightSpace H h m) :
    (e ^ r) (f v) - f ((e ^ r) v) = ((r : ℚ) * ((m : ℚ) + r - 1)) • (e ^ (r - 1)) v := by
  rw [er_f_comm hhe hef r v, (mem_ws_iff m v).mp hv]
  have hlin : (m : ℚ) • v + ((r : ℚ) - 1) • v = ((m : ℚ) + r - 1) • v := by module
  rw [hlin, map_smul, smul_smul]

private lemma e_fr_ws (hhf : h * f - f * h = (-2 : ℚ) • f) (hef : e * f - f * e = h)
    (r : ℕ) {m : ℤ} {v : H} (hv : v ∈ weightSpace H h m) :
    e ((f ^ r) v) - (f ^ r) (e v) = ((r : ℚ) * ((m : ℚ) - r + 1)) • (f ^ (r - 1)) v := by
  rw [e_fr_comm hhf hef r v, (mem_ws_iff m v).mp hv]
  have hlin : (m : ℚ) • v - ((r : ℚ) - 1) • v = ((m : ℚ) - r + 1) • v := by module
  rw [hlin, map_smul, smul_smul]

private lemma ws_linearIndep [FiniteDimensional ℚ H] {s : Finset ℤ} :
    ∀ {w : ℤ → H},
      (∀ m ∈ s, w m ∈ weightSpace H h m) → (∑ m ∈ s, w m = 0) →
      ∀ m ∈ s, w m = 0 := by
  induction s using Finset.strongInduction with
  | H s ih =>
    intro w hw hsum
    by_cases hs : s.Nonempty
    · obtain ⟨m0, hm0⟩ := hs
      let s' := s.erase m0
      have hssub : s' ⊂ s := Finset.erase_ssubset hm0
      have hact : ∑ m ∈ s, ((m : ℚ) - (m0 : ℚ)) • w m = 0 := by
        have h1 : h (∑ m ∈ s, w m) = 0 := by rw [hsum, map_zero]
        rw [map_sum] at h1
        have h2 : ∑ m ∈ s, (m : ℚ) • w m = 0 := by
          convert h1 using 1
          apply Finset.sum_congr rfl; intro m hm; exact ((mem_ws_iff m _).mp (hw m hm)).symm
        calc ∑ m ∈ s, ((m : ℚ) - (m0 : ℚ)) • w m
            = ∑ m ∈ s, (m : ℚ) • w m - (m0 : ℚ) • ∑ m ∈ s, w m := by
              simp_rw [sub_smul, Finset.sum_sub_distrib, Finset.smul_sum]
          _ = 0 - (m0 : ℚ) • 0 := by rw [h2, hsum]
          _ = 0 := by simp
      have hact' : ∑ m ∈ s', ((m : ℚ) - (m0 : ℚ)) • w m = 0 := by
        rw [← Finset.add_sum_erase s _ hm0] at hact
        simpa [sub_self] using hact
      have hzero' := ih s' hssub (fun m hm => Submodule.smul_mem _ _ (hw m (Finset.mem_of_mem_erase hm))) hact'
      have hwm_s' : ∀ m ∈ s', w m = 0 := by
        intro m hm
        have hne : (m : ℚ) - (m0 : ℚ) ≠ 0 := by
          intro heq
          have : m = m0 := by exact_mod_cast sub_eq_zero.mp heq
          exact (Finset.ne_of_mem_erase hm) this
        exact (smul_eq_zero.mp (hzero' m hm)).resolve_left hne
      have hwm0 : w m0 = 0 := by
        rw [← Finset.add_sum_erase s w hm0] at hsum
        have hs0 : ∑ m ∈ s', w m = 0 := Finset.sum_eq_zero hwm_s'
        rw [hs0, add_zero] at hsum
        exact hsum
      intro m hm
      by_cases hmeq : m = m0
      · rwa [hmeq]
      · exact hwm_s' m (Finset.mem_erase.mpr ⟨hmeq, hm⟩)
    · intro m hm; exact absurd ⟨m, hm⟩ hs

private lemma exists_weight_bound [FiniteDimensional ℚ H] :
    ∃ M : ℕ, ∀ m : ℤ, (M : ℤ) < |m| → weightSpace H h m = ⊥ := by
  let S : Set ℤ := {m : ℤ | weightSpace H h m ≠ ⊥}
  have hfin : S.Finite := by
    by_contra hinf
    have hinf' : S.Infinite := hinf
    let n := Module.finrank ℚ H + 1
    obtain ⟨t, htS, htcard⟩ := hinf'.exists_subset_card_eq n
    have hpick : ∀ m : t, ∃ v : H, v ∈ weightSpace H h m.1 ∧ v ≠ 0 := by
      intro m
      have hne : weightSpace H h m.1 ≠ ⊥ := htS m.2
      exact Submodule.exists_mem_ne_zero_of_ne_bot hne
    choose vec hvec_mem hvec_ne using hpick
    have hli : LinearIndependent ℚ vec := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum_eq : ∑ m ∈ t, (if hm : m ∈ t then g ⟨m, hm⟩ • vec ⟨m, hm⟩ else 0) = 0 := by
        rw [← Finset.sum_attach t]
        simpa using hg
      have hzero := ws_linearIndep (h := h) (s := t)
        (w := fun m => if hm : m ∈ t then g ⟨m, hm⟩ • vec ⟨m, hm⟩ else 0)
        (fun m hm => by simp only [dif_pos hm]; exact Submodule.smul_mem _ _ (hvec_mem ⟨m, hm⟩))
        hsum_eq
      intro m
      have hm := hzero m.1 m.2
      simp only [dif_pos m.2] at hm
      exact (smul_eq_zero.mp hm).resolve_right (hvec_ne m)
    have hle : Fintype.card t ≤ Module.finrank ℚ H := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, htcard] at hle
    omega
  refine ⟨(hfin.toFinset.sup (fun m : ℤ => m.natAbs)), ?_⟩
  intro m hm
  by_contra hne
  have hmem : m ∈ hfin.toFinset := hfin.mem_toFinset.mpr hne
  have hle : m.natAbs ≤ hfin.toFinset.sup (fun x : ℤ => x.natAbs) :=
    Finset.le_sup (f := fun x : ℤ => x.natAbs) hmem
  have : |m| ≤ ((hfin.toFinset.sup (fun x : ℤ => x.natAbs) : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hle
  omega

private lemma e_pow_inj_of_f_zero (hhe : h * e - e * h = (2 : ℚ) • e) (hef : e * f - f * e = h)
    {k : ℕ} {v : H} (hv : v ∈ weightSpace H h (-(k : ℤ))) (hfv : f v = 0)
    (hek : (e ^ k) v = 0) : v = 0 := by
  suffices hdesc : ∀ d : ℕ, d ≤ k → (e ^ (k - d)) v = 0 by
    simpa using hdesc k le_rfl
  intro d hd
  induction d with
  | zero => simpa using hek
  | succ d ih =>
    have hprev : (e ^ (k - d)) v = 0 := ih (by omega)
    set r := k - d with hr_def
    have hr_pos : 1 ≤ r := by omega
    have hr_le : r ≤ k := by omega
    have hcomm := er_f_ws hhe hef r hv
    rw [hfv, map_zero, hprev, map_zero, sub_self] at hcomm
    have hcoeff_pos : (0 : ℚ) < (r : ℚ) * ((-(k : ℤ) : ℚ) + r - 1) ∨
        (r : ℚ) * ((-(k : ℤ) : ℚ) + r - 1) < 0 := by
      right
      have h1 : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr_pos
      have h2 : (-(k : ℤ) : ℚ) + (r : ℚ) - 1 < 0 := by
        have : (r : ℚ) ≤ (k : ℚ) := by exact_mod_cast hr_le
        push_cast; linarith
      nlinarith
    have hcoeff_ne : (r : ℚ) * ((-(k : ℤ) : ℚ) + r - 1) ≠ 0 := by
      rcases hcoeff_pos with hp | hn
      · exact hp.ne'
      · exact hn.ne
    have hzero := (smul_eq_zero.mp hcomm.symm).resolve_left hcoeff_ne
    have : r - 1 = k - (d + 1) := by omega
    rwa [this] at hzero

private lemma f_zero_of_ef_eq (hhf : h * f - f * h = (-2 : ℚ) • f) (hef : e * f - f * e = h)
    [FiniteDimensional ℚ H] {k : ℕ} {u : H}
    (hu : u ∈ weightSpace H h (-(k : ℤ) - 2)) (hrel : e (f u) + ((k : ℚ) + 2) • u = 0) :
    u = 0 := by
  obtain ⟨M, hM⟩ := exists_weight_bound (H := H) (h := h)
  have hstep : ∀ j : ℕ, e ((f ^ (j + 1)) u) =
      -(((j + 1 : ℕ) : ℚ) * ((k : ℚ) + j + 2)) • (f ^ j) u := by
    intro j
    induction j with
    | zero =>
      simp only [Nat.zero_add, pow_one, pow_zero, Module.End.one_apply, Nat.cast_one, one_mul,
        Nat.cast_zero, add_zero, neg_smul]
      exact eq_neg_of_add_eq_zero_left hrel
    | succ j ih =>
      have hcomm := e_fr_ws hhf hef 1 (ws_f_pow hhf (j + 1) hu)
      simp only [pow_one, Nat.sub_self, pow_zero, Module.End.one_apply, Nat.cast_one, one_mul] at hcomm
      have hfe : e ((f ^ (j + 2)) u) = f (e ((f ^ (j + 1)) u)) +
          (((-(k : ℤ) - 2 - 2 * ((j + 1 : ℕ) : ℤ)) : ℤ) : ℚ) • (f ^ (j + 1)) u := by
        have h1 : f ((f ^ (j + 1)) u) = (f ^ (j + 2)) u := by
          change (f * f ^ (j + 1)) u = (f ^ (j + 2)) u
          rw [← pow_succ']
        rw [← h1]
        have heq := eq_add_of_sub_eq hcomm
        rw [heq]; push_cast; module
      have hfj : f ((f ^ j) u) = (f ^ (j + 1)) u := by
        change (f * f ^ j) u = (f ^ (j + 1)) u; rw [← pow_succ']
      rw [hfe, ih, map_smul, hfj]; push_cast; module
  suffices hvan : ∀ j : ℕ, (f ^ j) u = 0 by simpa using hvan 0
  have hlarge : ∃ N : ℕ, ∀ j ≥ N, (f ^ j) u = 0 := by
    refine ⟨M + 1, ?_⟩
    intro j hj
    have hmem := ws_f_pow hhf j hu
    have hbig : (M : ℤ) < |(-(k : ℤ) - 2 - 2 * (j : ℤ))| := by
      rw [abs_of_neg (by omega)]; omega
    rw [hM _ hbig, Submodule.mem_bot] at hmem
    exact hmem
  obtain ⟨N, hN⟩ := hlarge
  have hdesc : ∀ d : ℕ, d ≤ N → (f ^ (N - d)) u = 0 := by
    intro d hd
    induction d with
    | zero => simpa using hN N le_rfl
    | succ d ih =>
      have hprev : (f ^ (N - d)) u = 0 := ih (by omega)
      set j := N - (d + 1) with hj_def
      have hj1 : j + 1 = N - d := by omega
      have hst := hstep j
      rw [hj1, hprev, map_zero] at hst
      have hcoeff_ne : -(((j + 1 : ℕ) : ℚ) * ((k : ℚ) + j + 2)) ≠ 0 := by
        have h1 : (0 : ℚ) < ((j + 1 : ℕ) : ℚ) := by positivity
        have h2 : (0 : ℚ) < (k : ℚ) + (j : ℚ) + 2 := by positivity
        nlinarith
      rw [← hj1] at hst
      exact (smul_eq_zero.mp hst.symm).resolve_left hcoeff_ne
  intro j
  by_cases hj : j ≤ N
  · have := hdesc (N - j) (by omega)
    have heq : N - (N - j) = j := by omega
    rwa [heq] at this
  · exact hN j (by omega)

private lemma sl2_inj_all [FiniteDimensional ℚ H]
    (hhe : h * e - e * h = (2 : ℚ) • e) (hhf : h * f - f * h = (-2 : ℚ) • f)
    (hef : e * f - f * e = h) :
    ∀ k : ℕ, ∀ v ∈ weightSpace H h (-(k : ℤ)), (e ^ k) v = 0 → v = 0 := by
  obtain ⟨M, hM⟩ := exists_weight_bound (H := H) (h := h)
  have hdesc : ∀ d : ℕ, ∀ k : ℕ, M + 1 ≤ k + d →
      ∀ v ∈ weightSpace H h (-(k : ℤ)), (e ^ k) v = 0 → v = 0 := by
    intro d
    induction d with
    | zero =>
      intro k hk v hv _
      have h0 : weightSpace H h (-(k : ℤ)) = ⊥ := hM _ (by rw [abs_of_neg (by omega)]; omega)
      rwa [h0, Submodule.mem_bot] at hv
    | succ d ih =>
      intro k hk v hv hek
      by_cases hkM : M + 1 ≤ k + d
      · exact ih k hkM v hv hek
      · have hinj2 := ih (k + 2) (by omega)
        have hek1 : (e ^ (k + 1)) v = 0 := by
          rw [pow_succ', Module.End.mul_apply, hek, map_zero]
        have hcomm := er_f_ws hhe hef (k + 1) hv
        have hc0 : ((k + 1 : ℕ) : ℚ) * (((-(k : ℤ) : ℤ) : ℚ) + ((k + 1 : ℕ) : ℚ) - 1) = 0 := by
          push_cast; ring
        rw [hc0, zero_smul, hek1, map_zero, sub_zero] at hcomm
        have hfv_mem : f v ∈ weightSpace H h (-((k + 2 : ℕ) : ℤ)) := by
          have := ws_f hhf hv; convert this using 2; push_cast; ring
        have hek2 : (e ^ (k + 2)) (f v) = 0 := by
          rw [show k + 2 = (k + 1) + 1 by omega, pow_succ', Module.End.mul_apply, hcomm, map_zero]
        have hfv : f v = 0 := hinj2 (f v) hfv_mem hek2
        exact e_pow_inj_of_f_zero hhe hef hv hfv hek
  intro k
  exact hdesc (M + 1) k (by omega)

private lemma sl2_bijective_all [FiniteDimensional ℚ H]
    (hhe : h * e - e * h = (2 : ℚ) • e) (hhf : h * f - f * h = (-2 : ℚ) • f)
    (hef : e * f - f * e = h) (k : ℕ) :
    (∀ v ∈ weightSpace H h (-(k : ℤ)), (e ^ k) v = 0 → v = 0) ∧
    (∀ y ∈ weightSpace H h (k : ℤ), ∃ v ∈ weightSpace H h (-(k : ℤ)), (e ^ k) v = y) := by
  have hinj_e := sl2_inj_all hhe hhf hef k
  have hhe' : (-h) * f - f * (-h) = (2 : ℚ) • f := by
    ext x; simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, map_neg]
    rw [hf_apply hhf x]; module
  have hhf' : (-h) * e - e * (-h) = (-2 : ℚ) • e := by
    ext x; simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, map_neg]
    rw [he_apply hhe x]; module
  have hef' : f * e - e * f = -h := by
    ext x; simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply]
    rw [ef_apply hef x]; abel
  have hinj_f := sl2_inj_all hhe' hhf' hef' k
  have hws_neg : weightSpace H (-h) (-(k : ℤ)) = weightSpace H h (k : ℤ) := by
    ext x; simp only [mem_ws_iff, LinearMap.neg_apply]; push_cast
    constructor
    · intro hx; have := congrArg Neg.neg hx; simpa using this
    · intro hx; rw [hx]; module
  let φ : weightSpace H h (-(k : ℤ)) →ₗ[ℚ] weightSpace H h (k : ℤ) :=
    (e ^ k).restrict (p := weightSpace H h (-(k : ℤ))) (q := weightSpace H h (k : ℤ)) (fun x hx => by
      have := ws_e_pow hhe k hx; convert this using 2; ring)
  let ψ : weightSpace H h (k : ℤ) →ₗ[ℚ] weightSpace H h (-(k : ℤ)) :=
    (f ^ k).restrict (p := weightSpace H h (k : ℤ)) (q := weightSpace H h (-(k : ℤ))) (fun x hx => by
      have := ws_f_pow hhf k hx; convert this using 2; ring)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    apply Subtype.ext; apply sub_eq_zero.mp
    apply hinj_e (a.1 - b.1) (Submodule.sub_mem _ a.2 b.2)
    have := congrArg Subtype.val hab
    change (e ^ k) a.1 = (e ^ k) b.1 at this
    rw [map_sub, this, sub_self]
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    apply Subtype.ext; apply sub_eq_zero.mp
    have hmem : a.1 - b.1 ∈ weightSpace H (-h) (-(k : ℤ)) := by
      rw [hws_neg]; exact Submodule.sub_mem _ a.2 b.2
    apply hinj_f (a.1 - b.1) hmem
    have := congrArg Subtype.val hab
    change (f ^ k) a.1 = (f ^ k) b.1 at this
    rw [map_sub, this, sub_self]
  have hdim_eq : Module.finrank ℚ (weightSpace H h (-(k : ℤ))) =
      Module.finrank ℚ (weightSpace H h (k : ℤ)) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hφ_inj)
      (LinearMap.finrank_le_finrank_of_injective hψ_inj)
  have hφ_surj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hφ_inj
  refine ⟨hinj_e, ?_⟩
  intro y hy
  obtain ⟨x, hx⟩ := hφ_surj ⟨y, hy⟩
  exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

private lemma sl2_main_all [FiniteDimensional ℚ H]
    (hhe : h * e - e * h = (2 : ℚ) • e) (hhf : h * f - f * h = (-2 : ℚ) • f)
    (hef : e * f - f * e = h) :
    (∀ k : ℕ, (∀ v ∈ weightSpace H h (-(k : ℤ)), (e ^ k) v = 0 → v = 0) ∧
      (∀ y ∈ weightSpace H h (k : ℤ), ∃ v ∈ weightSpace H h (-(k : ℤ)), (e ^ k) v = y)) ∧
    (∀ k : ℕ, (∀ v ∈ weightSpace H h (-(k : ℤ)), v ∈ LinearMap.ker (e ^ (k + 1)) ↔ v ∈ LinearMap.ker f) ∧
      (∀ v ∈ weightSpace H h (-(k : ℤ)), ∃ p ∈ primSpace H e h k, ∃ u ∈ weightSpace H h (-(k : ℤ) - 2), v = p + e u) ∧
      primSpace H e h k ⊓ (weightSpace H h (-(k : ℤ) - 2)).map e = ⊥) := by
  refine ⟨fun k => sl2_bijective_all hhe hhf hef k, ?_⟩
  intro k
  obtain ⟨hinj2, hsurj2⟩ := sl2_bijective_all hhe hhf hef (k + 2)
  have hneg_eq : -(k : ℤ) - 2 = -((k + 2 : ℕ) : ℤ) := by omega
  have hsplit : ∀ v ∈ weightSpace H h (-(k : ℤ)),
      ∃ p ∈ primSpace H e h k, ∃ u ∈ weightSpace H h (-(k : ℤ) - 2), v = p + e u := by
    intro v hv
    have hek1_mem : (e ^ (k + 1)) v ∈ weightSpace H h ((k + 2 : ℕ) : ℤ) := by
      have := ws_e_pow hhe (k + 1) hv
      convert this using 2; push_cast; ring
    obtain ⟨u, hu, hu_eq⟩ := hsurj2 _ hek1_mem
    have hu' : u ∈ weightSpace H h (-(k : ℤ) - 2) := by rwa [hneg_eq]
    refine ⟨v - e u, ⟨Submodule.sub_mem _ hv ?_, ?_⟩, u, hu', by abel⟩
    · have := ws_e hhe hu'; convert this using 2; ring
    · change (e ^ (k + 1)) (v - e u) = 0
      rw [map_sub]
      have : (e ^ (k + 1)) (e u) = (e ^ (k + 2)) u := by
        change (e ^ (k + 1) * e) u = (e ^ (k + 2)) u; rw [← pow_succ]
      rw [this, hu_eq, sub_self]
  have hdisj : primSpace H e h k ⊓ (weightSpace H h (-(k : ℤ) - 2)).map e = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨_, hxker⟩, ⟨u, hu, rfl⟩⟩
    have hu' : u ∈ weightSpace H h (-((k + 2 : ℕ) : ℤ)) := by rwa [← hneg_eq]
    have hek2 : (e ^ (k + 2)) u = 0 := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, Module.End.mul_apply]
      exact hxker
    rw [hinj2 u hu' hek2, map_zero]
    rfl
  have hkereq : ∀ v ∈ weightSpace H h (-(k : ℤ)),
      v ∈ LinearMap.ker (e ^ (k + 1)) ↔ v ∈ LinearMap.ker f := by
    intro v hv
    have hfw : ∀ w ∈ weightSpace H h (-(k : ℤ)), (e ^ (k + 1)) w = 0 → f w = 0 := by
      intro w hw hek1
      have hcomm := er_f_ws hhe hef (k + 1) hw
      have hc0 : ((k + 1 : ℕ) : ℚ) * (((-(k : ℤ) : ℤ) : ℚ) + ((k + 1 : ℕ) : ℚ) - 1) = 0 := by
        push_cast; ring
      rw [hc0, zero_smul, hek1, map_zero, sub_zero] at hcomm
      have hfw_mem : f w ∈ weightSpace H h (-((k + 2 : ℕ) : ℤ)) := by
        have := ws_f hhf hw; convert this using 2; push_cast; ring
      have hfk2 : (e ^ (k + 2)) (f w) = 0 := by
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ', Module.End.mul_apply, hcomm, map_zero]
      exact hinj2 (f w) hfw_mem hfk2
    constructor
    · intro hker; exact hfw v hv hker
    · intro hfk
      rw [LinearMap.mem_ker] at hfk ⊢
      obtain ⟨p, hp, u, hu, rfl⟩ := hsplit v hv
      have hfp : f p = 0 := hfw p hp.1 hp.2
      have hfeu : f (e u) = 0 := by rw [map_add, hfp, zero_add] at hfk; exact hfk
      have hrel : e (f u) + ((k : ℚ) + 2) • u = 0 := by
        have hefu := ef_apply hef u
        rw [hfeu, zero_add, (mem_ws_iff _ u).mp hu] at hefu
        rw [hefu]; push_cast; module
      have hu0 : u = 0 := f_zero_of_ef_eq hhf hef hu hrel
      rw [hu0, map_zero, add_zero]
      exact hp.2
  exact ⟨hkereq, hsplit, hdisj⟩

private lemma submodule_weight_mem (h : Module.End ℚ H) (C : Submodule ℚ H)
    (hC : ∀ v ∈ C, h v ∈ C) {s : Finset ℤ} :
    ∀ {w : ℤ → H},
      (∀ m ∈ s, w m ∈ weightSpace H h m) →
      (∑ m ∈ s, w m ∈ C) →
      ∀ m ∈ s, w m ∈ C := by
  induction s using Finset.strongInduction with
  | H s ih =>
    intro w hw hmem
    by_cases hs : s.Nonempty
    · obtain ⟨m0, hm0⟩ := hs
      let s' := s.erase m0
      have hssub : s' ⊂ s := Finset.erase_ssubset hm0
      have hshift_mem : h (∑ m ∈ s, w m) - (m0 : ℚ) • ∑ m ∈ s, w m ∈ C :=
        C.sub_mem (hC _ hmem) (C.smul_mem _ hmem)
      have hshift_eq : h (∑ m ∈ s, w m) - (m0 : ℚ) • ∑ m ∈ s, w m =
          ∑ m ∈ s', ((m : ℚ) - (m0 : ℚ)) • w m := by
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        have heq1 : ∑ m ∈ s, (h (w m) - (m0 : ℚ) • w m) =
            ∑ m ∈ s, ((m : ℚ) - (m0 : ℚ)) • w m := by
          apply Finset.sum_congr rfl; intro m hm
          rw [(mem_ws_iff m _).mp (hw m hm), sub_smul]
        rw [heq1, ← Finset.add_sum_erase s _ hm0]
        simp only [sub_self, zero_smul, zero_add]; rfl
      rw [hshift_eq] at hshift_mem
      have hres := ih s' hssub
        (fun m hm => Submodule.smul_mem _ _ (hw m (Finset.mem_of_mem_erase hm))) hshift_mem
      have hwm_s' : ∀ m ∈ s', w m ∈ C := by
        intro m hm
        have hne : (m : ℚ) - (m0 : ℚ) ≠ 0 := by
          intro heq
          exact (Finset.ne_of_mem_erase hm) (by exact_mod_cast sub_eq_zero.mp heq)
        have hsm := C.smul_mem ((m : ℚ) - (m0 : ℚ))⁻¹ (hres m hm)
        simpa [smul_smul, inv_mul_cancel₀ hne] using hsm
      have hwm0 : w m0 ∈ C := by
        have heq_m : w m0 + ∑ m ∈ s', w m = ∑ m ∈ s, w m := Finset.add_sum_erase s w hm0
        have hs'mem : ∑ m ∈ s', w m ∈ C := C.sum_mem hwm_s'
        have := C.sub_mem hmem hs'mem
        rwa [← heq_m, add_sub_cancel_right] at this
      intro m hm
      by_cases hmeq : m = m0
      · rwa [hmeq]
      · exact hwm_s' m (Finset.mem_erase.mpr ⟨hmeq, hm⟩)
    · intro m hm; exact absurd ⟨m, hm⟩ hs

end Sl2Helpers

theorem OMA.solution : type_of% @OMA.S_mo_295254.main := by
  intro H _ _ _ e f h hhe hhf hef hdecomp
  have hmain := sl2_main_all hhe hhf hef
  refine ⟨fun m v hv => ⟨ws_e hhe hv, ws_f hhf hv⟩, ?_, hmain.2, ?_⟩
  · intro k
    exact ⟨fun v hv => by have := ws_e_pow hhe k hv; convert this using 2; push_cast; ring,
      (hmain.1 k).1, (hmain.1 k).2⟩
  · intro C heC hfC k
    have hhC : ∀ v ∈ C, h v ∈ C := by
      intro v hv
      have := ef_apply hef v
      have heq : h v = e (f v) - f (e v) := by rw [this]; abel
      rw [heq]; exact C.sub_mem (heC _ (hfC _ hv)) (hfC _ (heC _ hv))
    let eC : Module.End ℚ C := e.restrict heC
    let fC : Module.End ℚ C := f.restrict hfC
    let hC : Module.End ℚ C := h.restrict hhC
    have hheC : hC * eC - eC * hC = (2 : ℚ) • eC := by
      apply LinearMap.ext; intro x; apply Subtype.ext
      exact LinearMap.congr_fun hhe x.1
    have hhfC : hC * fC - fC * hC = (-2 : ℚ) • fC := by
      apply LinearMap.ext; intro x; apply Subtype.ext
      exact LinearMap.congr_fun hhf x.1
    have hefC : eC * fC - fC * eC = hC := by
      apply LinearMap.ext; intro x; apply Subtype.ext
      exact LinearMap.congr_fun hef x.1
    have hpow_val : ∀ (r : ℕ) (x : C), ((eC ^ r) x).1 = (e ^ r) x.1 := by
      intro r x
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
        exact congrArg e ih
    have hmem_wsC : ∀ (m : ℤ) (x : C), x ∈ weightSpace C hC m ↔ x.1 ∈ weightSpace H h m := by
      intro m x
      simp only [mem_ws_iff, Subtype.ext_iff]
      rfl
    have hbijC := sl2_bijective_all hheC hhfC hefC k
    refine ⟨?_, ?_, ?_⟩
    · intro x ⟨hxC, hxw⟩
      refine ⟨?_, ?_⟩
      · have hek_mem : ∀ r : ℕ, (e ^ r) x ∈ C := by
          intro r; induction r with
          | zero => exact hxC
          | succ r ih => rw [pow_succ', Module.End.mul_apply]; exact heC _ ih
        exact hek_mem k
      · have := ws_e_pow hhe k hxw
        rw [show -(k : ℤ) + 2 * (k : ℤ) = (k : ℤ) by ring] at this
        exact this
    · intro x ⟨hxC, hxw⟩ hek0
      have hx' : (⟨x, hxC⟩ : C) ∈ weightSpace C hC (-(k : ℤ)) := (hmem_wsC _ _).mpr hxw
      have h0 : (eC ^ k) ⟨x, hxC⟩ = 0 := Subtype.ext (by rw [hpow_val]; exact hek0)
      exact congrArg Subtype.val (hbijC.1 ⟨x, hxC⟩ hx' h0)
    · intro y ⟨hyC, hyw⟩
      have hy' : (⟨y, hyC⟩ : C) ∈ weightSpace C hC (k : ℤ) := (hmem_wsC _ _).mpr hyw
      obtain ⟨x, hx, hxe⟩ := hbijC.2 ⟨y, hyC⟩ hy'
      refine ⟨x.1, ⟨x.2, (hmem_wsC _ _).mp hx⟩, ?_⟩
      have := congrArg Subtype.val hxe
      rwa [hpow_val] at this
