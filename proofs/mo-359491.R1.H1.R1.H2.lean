import OMAReductions.R_mo_359491_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_359491_R1_H1_R1_H2

open Classical
open OMA.S_mo_359491

private lemma card_sdiff_image_mul_eq_filter {G : Type} [Group G] [DecidableEq G]
    (U : Finset G) (y : G) :
    ((U.image (y * ·)) \ U).card = (U.filter (fun u => y * u ∉ U)).card := by
  refine Finset.card_bij (fun v _ => y⁻¹ * v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_sdiff, Finset.mem_image] at hv
    rcases hv with ⟨⟨u, hu, rfl⟩, hnot⟩
    simp only [Finset.mem_filter, inv_mul_cancel_left]
    exact ⟨hu, hnot⟩
  · intro v₁ _ v₂ _ h
    exact mul_left_cancel h
  · intro u hu
    simp only [Finset.mem_filter] at hu
    refine ⟨y * u, ?_, inv_mul_cancel_left y u⟩
    simp only [Finset.mem_sdiff, Finset.mem_image]
    exact ⟨⟨u, hu.1, rfl⟩, hu.2⟩

private lemma card_sdiff_add_inter_image_mul {G : Type} [Group G] [DecidableEq G]
    (U : Finset G) (y : G) :
    ((U.image (y * ·)) \ U).card + (U ∩ U.image (y * ·)).card = U.card := by
  have h1 := Finset.card_sdiff_add_card_inter (U.image (y * ·)) U
  rw [Finset.inter_comm] at h1
  rw [Finset.card_image_of_injective U (mul_right_injective y)] at h1
  exact h1

private def ball {Γ : Type} [Group Γ] [DecidableEq Γ] (T : Finset Γ) : ℕ → Finset Γ
  | 0 => {1}
  | n + 1 => (ball T n).biUnion (fun w => T.image (fun t => t * w))

private lemma one_mem_ball {Γ : Type} [Group Γ] [DecidableEq Γ] {T : Finset Γ} (h1 : (1 : Γ) ∈ T) :
    ∀ n, (1 : Γ) ∈ ball T n
  | 0 => Finset.mem_singleton_self 1
  | n + 1 => by
      simp only [ball, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨1, one_mem_ball h1 n, 1, h1, mul_one 1⟩

private lemma mul_mem_ball_succ {Γ : Type} [Group Γ] [DecidableEq Γ] {T : Finset Γ}
    {n : ℕ} {t w : Γ} (ht : t ∈ T) (hw : w ∈ ball T n) : t * w ∈ ball T (n + 1) := by
  simp only [ball, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨w, hw, t, ht, rfl⟩

private lemma ball_subset_succ {Γ : Type} [Group Γ] [DecidableEq Γ] {T : Finset Γ}
    (h1 : (1 : Γ) ∈ T) (n : ℕ) : ball T n ⊆ ball T (n + 1) := by
  intro w hw
  simpa [one_mul] using mul_mem_ball_succ h1 hw

private lemma ball_mono {Γ : Type} [Group Γ] [DecidableEq Γ] {T : Finset Γ}
    (h1 : (1 : Γ) ∈ T) {m n : ℕ} (hmn : m ≤ n) : ball T m ⊆ ball T n := by
  induction hmn with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (ball_subset_succ h1 _)

private lemma subset_ball_one {Γ : Type} [Group Γ] [DecidableEq Γ] {T : Finset Γ} :
    T ⊆ ball T 1 := by
  intro t ht
  simpa [mul_one] using mul_mem_ball_succ (n := 0) ht (Finset.mem_singleton_self (1 : Γ))

private def Reach {Γ Q : Type} [Group Q] (V : Finset Q) (T : Finset Γ) (φ : Γ → Q) :
    ℕ → Q → Q → Prop
  | 0, u, v => u ∈ V ∧ u = v
  | n + 1, u, v => ∃ z, Reach V T φ n u z ∧ v ∈ V ∧ ∃ t ∈ T, φ t * z = v

private lemma reach_mem_left {Γ Q : Type} [Group Q] {V : Finset Q} {T : Finset Γ} {φ : Γ → Q}
    {n : ℕ} {u v : Q} (h : Reach V T φ n u v) : u ∈ V := by
  induction n generalizing v with
  | zero => exact h.1
  | succ n ih =>
      rcases h with ⟨z, hz, _⟩
      exact ih hz

private lemma reach_mem_right {Γ Q : Type} [Group Q] {V : Finset Q} {T : Finset Γ} {φ : Γ → Q}
    {n : ℕ} {u v : Q} (h : Reach V T φ n u v) : v ∈ V := by
  cases n with
  | zero => rw [← h.2]; exact h.1
  | succ n => rcases h with ⟨_, _, hv, _⟩; exact hv

private lemma reach_step_left {Γ Q : Type} [Group Q] {V : Finset Q} {T : Finset Γ} {φ : Γ → Q}
    {n : ℕ} {u z v : Q} (hu : u ∈ V) {t : Γ} (ht : t ∈ T) (hstep : φ t * u = z)
    (h : Reach V T φ n z v) : Reach V T φ (n + 1) u v := by
  induction n generalizing v with
  | zero =>
      rcases h with ⟨hz, rfl⟩
      exact ⟨u, ⟨hu, rfl⟩, hz, t, ht, hstep⟩
  | succ n ih =>
      rcases h with ⟨w, hw, hv, t', ht', htw⟩
      exact ⟨w, ih hw, hv, t', ht', htw⟩

private lemma reach_trans {Γ Q : Type} [Group Q] {V : Finset Q} {T : Finset Γ} {φ : Γ → Q}
    {m n : ℕ} {u v w : Q} (h1 : Reach V T φ m u v) (h2 : Reach V T φ n v w) :
    Reach V T φ (m + n) u w := by
  induction n generalizing w with
  | zero =>
      rcases h2 with ⟨_, rfl⟩
      exact h1
  | succ n ih =>
      rcases h2 with ⟨z, hz, hw, t, ht, htz⟩
      exact ⟨z, ih hz, hw, t, ht, htz⟩

private lemma reach_symm {Γ Q : Type} [Group Γ] [Group Q] {V : Finset Q} {T : Finset Γ}
    {φ : Γ → Q} (hTinv : ∀ t ∈ T, t⁻¹ ∈ T) (hφinv : ∀ t ∈ T, φ t⁻¹ = (φ t)⁻¹)
    {n : ℕ} {u v : Q} (h : Reach V T φ n u v) : Reach V T φ n v u := by
  induction n generalizing v with
  | zero =>
      rcases h with ⟨hu, rfl⟩
      exact ⟨hu, rfl⟩
  | succ n ih =>
      rcases h with ⟨z, hz, hv, t, ht, htz⟩
      have hback : φ t⁻¹ * v = z := by
        rw [hφinv t ht, ← htz, inv_mul_cancel_left]
      exact reach_step_left hv (hTinv t ht) hback (ih hz)

private lemma reach_succ {Γ Q : Type} [Group Γ] [Group Q] {V : Finset Q} {T : Finset Γ}
    {φ : Γ → Q} (h1 : (1 : Γ) ∈ T) (hφ1 : φ 1 = 1)
    {n : ℕ} {u v : Q} (h : Reach V T φ n u v) : Reach V T φ (n + 1) u v :=
  ⟨v, h, reach_mem_right h, 1, h1, by rw [hφ1, one_mul]⟩

private lemma reach_mono {Γ Q : Type} [Group Γ] [Group Q] {V : Finset Q} {T : Finset Γ}
    {φ : Γ → Q} (h1 : (1 : Γ) ∈ T) (hφ1 : φ 1 = 1)
    {m n : ℕ} (hmn : m ≤ n) {u v : Q} (h : Reach V T φ m u v) : Reach V T φ n u v := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact reach_succ h1 hφ1 ih

private lemma reach_exists_path {Γ Q : Type} [Group Q] {V : Finset Q} {T : Finset Γ} {φ : Γ → Q}
    {n : ℕ} {u v : Q} (h : Reach V T φ n u v) :
    ∃ p : Fin (n + 1) → Q, p 0 = u ∧ p (Fin.last n) = v ∧
      (∀ i, p i ∈ V) ∧ ∀ i : Fin n, ∃ t ∈ T, φ t * p i.castSucc = p i.succ := by
  induction n generalizing v with
  | zero =>
      rcases h with ⟨hu, rfl⟩
      refine ⟨fun _ => u, rfl, rfl, fun _ => hu, fun i => Fin.elim0 i⟩
  | succ n ih =>
      rcases h with ⟨z, hz, hv, t, ht, htz⟩
      obtain ⟨p, hp0, hplast, hpV, hpstep⟩ := ih hz
      refine ⟨Fin.snoc (α := fun _ => Q) p v, ?_, ?_, ?_, ?_⟩
      · have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
        rw [h0, Fin.snoc_castSucc, hp0]
      · simp [Fin.snoc_last]
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa [Fin.snoc_last] using hv
        · intro j
          simpa [Fin.snoc_castSucc] using hpV j
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · refine ⟨t, ht, ?_⟩
          rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hplast]
          exact htz
        · intro j
          rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hpstep j

private lemma reach_of_path {Γ Q : Type} [Group Q] {V : Finset Q} {T : Finset Γ} {φ : Γ → Q}
    {n : ℕ} (p : Fin (n + 1) → Q) (hpV : ∀ i, p i ∈ V)
    (hpstep : ∀ i : Fin n, ∃ t ∈ T, φ t * p i.castSucc = p i.succ) :
    ∀ k (hk : k ≤ n), Reach V T φ k (p 0) (p ⟨k, Nat.lt_succ_of_le hk⟩) := by
  intro k
  induction k with
  | zero =>
      intro _
      exact ⟨hpV 0, rfl⟩
  | succ k ih =>
      intro hk
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have hprev := ih hk'
      obtain ⟨t, ht, hstep⟩ := hpstep ⟨k, hk⟩
      refine ⟨p ⟨k, Nat.lt_succ_of_le hk'⟩, hprev, hpV ⟨k + 1, Nat.lt_succ_of_le hk⟩, t, ht, ?_⟩
      exact hstep

private lemma reach_of_path_segment {Γ Q : Type} [Group Q] {V : Finset Q} {T : Finset Γ}
    {φ : Γ → Q} {n : ℕ} (p : Fin (n + 1) → Q) (hpV : ∀ i, p i ∈ V)
    (hpstep : ∀ i : Fin n, ∃ t ∈ T, φ t * p i.castSucc = p i.succ) :
    ∀ d a (ha : a + d ≤ n),
      Reach V T φ d (p ⟨a, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right a d) ha)⟩)
        (p ⟨a + d, Nat.lt_succ_of_le ha⟩) := by
  intro d
  induction d with
  | zero =>
      intro a ha
      exact ⟨hpV ⟨a, Nat.lt_succ_of_le (by omega)⟩, rfl⟩
  | succ d ih =>
      intro a ha
      have ha' : a + d ≤ n := by omega
      have hprev := ih a ha'
      obtain ⟨t, ht, hstep⟩ := hpstep ⟨a + d, by omega⟩
      exact ⟨p ⟨a + d, Nat.lt_succ_of_le ha'⟩, hprev,
        hpV ⟨a + (d + 1), Nat.lt_succ_of_le ha⟩, t, ht, hstep⟩

private lemma reach_lt_card {Γ Q : Type} [Group Q] {V : Finset Q} {T : Finset Γ} {φ : Γ → Q}
    {u v : Q} (h : ∃ n, Reach V T φ n u v) :
    ∃ n < V.card, Reach V T φ n u v := by
  classical
  let n := Nat.find h
  have hn : Reach V T φ n u v := Nat.find_spec h
  have hmin : ∀ k < n, ¬ Reach V T φ k u v := fun k hk => Nat.find_min h hk
  refine ⟨n, ?_, hn⟩
  by_contra hge
  push Not at hge
  obtain ⟨p, hp0, hplast, hpV, hpstep⟩ := reach_exists_path hn
  let f : Fin (n + 1) → ↥V := fun i => ⟨p i, hpV i⟩
  have hcard : Fintype.card ↥V < Fintype.card (Fin (n + 1)) := by
    simp only [Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hpeq : p i = p j := congrArg Subtype.val hfeq
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hfeq.symm hpeq.symm (by omega)
  have h1 : Reach V T φ i.1 u (p i) := by
    have hr := reach_of_path p hpV hpstep i.1 (Nat.le_of_lt_succ i.2)
    simpa [hp0] using hr
  have h2 : Reach V T φ (n - j.1) (p j) v := by
    have hjle : j.1 + (n - j.1) ≤ n := by omega
    have hr := reach_of_path_segment p hpV hpstep (n - j.1) j.1 hjle
    have hjl : (⟨j.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right j.1 (n - j.1)) hjle)⟩ :
        Fin (n + 1)) = j := by
      ext; rfl
    have hlast : (⟨j.1 + (n - j.1), Nat.lt_succ_of_le hjle⟩ : Fin (n + 1)) = Fin.last n := by
      ext; simp [Fin.last]; omega
    rw [hjl, hlast, hplast] at hr
    exact hr
  rw [← hpeq] at h2
  have hshort : Reach V T φ (i.1 + (n - j.1)) u v := reach_trans h1 h2
  exact hmin (i.1 + (n - j.1)) (by omega) hshort

private lemma reach_to_ball {Γ Q : Type} [Group Γ] [Group Q] [DecidableEq Γ]
    {V : Finset Q} {T : Finset Γ} {φ : Γ → Q} {M : ℕ}
    (h1 : (1 : Γ) ∈ T) (hφ1 : φ 1 = 1)
    (hφstep : ∀ t ∈ T, ∀ w ∈ ball T M, φ (t * w) = φ t * φ w)
    {n : ℕ} (hn : n ≤ M) {u v : Q} (h : Reach V T φ n u v) :
    ∃ w ∈ ball T n, φ w * u = v := by
  induction n generalizing v with
  | zero =>
      rcases h with ⟨_, rfl⟩
      exact ⟨1, Finset.mem_singleton_self 1, by rw [hφ1, one_mul]⟩
  | succ n ih =>
      rcases h with ⟨z, hz, _, t, ht, htz⟩
      obtain ⟨w, hw, hwu⟩ := ih (Nat.le_of_succ_le hn) hz
      have hwM : w ∈ ball T M := ball_mono h1 (Nat.le_of_succ_le hn) hw
      refine ⟨t * w, mul_mem_ball_succ ht hw, ?_⟩
      rw [hφstep t ht w hwM, mul_assoc, hwu, htz]

private theorem solution_proof : OMA.R_mo_359491_R1_H1_R1.H2 := by
  intro Γ _ hNF
  unfold OMA.S_mo_359491.Folner at hNF
  push Not at hNF
  obtain ⟨S, ε, hε, hNoF⟩ := hNF
  have hSne : S.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    obtain ⟨s, hs, _⟩ := hNoF {1} (Finset.singleton_nonempty 1)
    rw [hEmp] at hs
    simp at hs
  set δ : ℝ := min ε 1 / ((S.card : ℝ) + 1)
  set k₀ : ℝ := 1 - δ
  have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
  have hScard_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSne.card_pos
  have hδ_pos : 0 < δ := div_pos hmin_pos (by linarith)
  have hδ_lt1 : δ < 1 := by
    rw [div_lt_one (by linarith)]
    have : min ε 1 ≤ 1 := min_le_right ε 1
    linarith
  have hk₀0 : 0 < k₀ := by linarith
  have hk₀1 : k₀ < 1 := by linarith
  have hSδ_le : (S.card : ℝ) * (1 - k₀) ≤ ε := by
    have h1 : 1 - k₀ = δ := by dsimp [k₀]; ring
    rw [h1]
    dsimp [δ]
    rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < (S.card : ℝ) + 1)]
    have hmin_le : min ε 1 ≤ ε := min_le_left ε 1
    nlinarith
  set T : Finset Γ := insert 1 (S ∪ S.image (·⁻¹))
  have h1T : (1 : Γ) ∈ T := Finset.mem_insert_self 1 _
  have hST : S ⊆ T := fun s hs => Finset.mem_insert_of_mem (Finset.mem_union_left _ hs)
  have hTinv : ∀ t ∈ T, t⁻¹ ∈ T := by
    intro t ht
    simp only [T, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at ht ⊢
    rcases ht with rfl | hs | ⟨s, hs, rfl⟩
    · left; exact inv_one
    · right; right; exact ⟨t, hs, rfl⟩
    · right; left; simpa using hs
  refine ⟨S, k₀, hSne, hk₀0, hk₀1, fun M => ?_⟩
  set B : Finset Γ := ball T (M + 1)
  have hSB : S ⊆ B :=
    hST.trans (subset_ball_one.trans (ball_mono h1T (Nat.succ_le_succ (Nat.zero_le M))))
  refine ⟨B, hSB, fun Q _ φ hφinj hφmul V hVne hVinter => ?_⟩
  by_contra hltM
  push Not at hltM
  have h1B : (1 : Γ) ∈ B := one_mem_ball h1T (M + 1)
  have hTB : T ⊆ B := subset_ball_one.trans (ball_mono h1T (Nat.succ_le_succ (Nat.zero_le M)))
  have hBM : ball T M ⊆ B := ball_mono h1T (Nat.le_succ M)
  have hφ1 : φ 1 = 1 := by
    have h := hφmul 1 h1B 1 h1B
    rw [mul_one] at h
    exact mul_eq_left.mp h.symm
  have hφinv : ∀ t ∈ T, φ t⁻¹ = (φ t)⁻¹ := by
    intro t ht
    have h := hφmul t (hTB ht) t⁻¹ (hTB (hTinv t ht))
    rw [mul_inv_cancel, hφ1] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  have hφstep : ∀ t ∈ T, ∀ w ∈ ball T M, φ (t * w) = φ t * φ w :=
    fun t ht w hw => hφmul t (hTB ht) w (hBM hw)
  let Conn : Q → Q → Prop := fun u v => ∃ n, Reach V T φ n u v
  have hConn_refl : ∀ u ∈ V, Conn u u := fun u hu => ⟨0, hu, rfl⟩
  have hConn_symm : ∀ {u v}, Conn u v → Conn v u := fun ⟨n, hn⟩ =>
    ⟨n, reach_symm hTinv hφinv hn⟩
  have hConn_trans : ∀ {u v w}, Conn u v → Conn v w → Conn u w :=
    fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, reach_trans hm hn⟩
  let Comp : Q → Finset Q := fun u => V.filter (fun v => Conn u v)
  let Comps : Finset (Finset Q) := V.image Comp
  have hComp_sub : ∀ u, Comp u ⊆ V := fun u => Finset.filter_subset _ V
  have hComp_eq : ∀ {x y}, Conn x y → Comp x = Comp y := by
    intro x y hxy
    ext v
    simp only [Comp, Finset.mem_filter]
    constructor
    · rintro ⟨hv, hxv⟩; exact ⟨hv, hConn_trans (hConn_symm hxy) hxv⟩
    · rintro ⟨hv, hyv⟩; exact ⟨hv, hConn_trans hxy hyv⟩
  have hComps_disj : Set.PairwiseDisjoint (Comps : Set (Finset Q)) id := by
    intro C₁ hC₁ C₂ hC₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_coe, Comps, Finset.mem_image] at hC₁ hC₂
    rcases hC₁ with ⟨x, _, rfl⟩
    rcases hC₂ with ⟨y, _, rfl⟩
    simp only [id_eq, Comp, Finset.mem_filter] at hv₁ hv₂
    exact hne (hComp_eq (hConn_trans hv₁.2 (hConn_symm hv₂.2)))
  have hComps_union : Comps.biUnion id = V := by
    ext v
    simp only [Finset.mem_biUnion, id_eq, Comps, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, _, rfl⟩, hv⟩
      exact hComp_sub x hv
    · intro hv
      exact ⟨Comp v, ⟨v, hv, rfl⟩, Finset.mem_filter.mpr ⟨hv, hConn_refl v hv⟩⟩
  have hVcard_sum : V.card = ∑ C ∈ Comps, C.card := by
    rw [← hComps_union, Finset.card_biUnion hComps_disj]
    rfl
  have hClosed : ∀ C ∈ Comps, ∀ s ∈ S, ∀ u ∈ C, φ s * u ∈ V → φ s * u ∈ C := by
    intro C hC s hs u hu hsuV
    simp only [Comps, Finset.mem_image] at hC
    rcases hC with ⟨x, _, rfl⟩
    simp only [Comp, Finset.mem_filter] at hu ⊢
    refine ⟨hsuV, hConn_trans hu.2 ⟨1, u, ⟨hu.1, rfl⟩, hsuV, s, hST hs, rfl⟩⟩
  have hBdry_sum : ∀ s ∈ S,
      ((V.image (φ s * ·)) \ V).card = ∑ C ∈ Comps, ((C.image (φ s * ·)) \ C).card := by
    intro s hs
    rw [card_sdiff_image_mul_eq_filter]
    have hD_eq : V.filter (fun u => φ s * u ∉ V) =
        Comps.biUnion (fun C => C.filter (fun u => φ s * u ∉ C)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨huV, hnotV⟩
        refine ⟨Comp u, Finset.mem_image_of_mem Comp huV,
          Finset.mem_filter.mpr ⟨huV, hConn_refl u huV⟩, ?_⟩
        intro hmem
        exact hnotV (hComp_sub u hmem)
      · rintro ⟨C, hC, huC, hnotC⟩
        have huV : u ∈ V := by
          simp only [Comps, Finset.mem_image] at hC
          rcases hC with ⟨x, _, rfl⟩
          exact hComp_sub x huC
        refine ⟨huV, fun hsuV => hnotC (hClosed C hC s hs u huC hsuV)⟩
    rw [hD_eq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun C _ => (card_sdiff_image_mul_eq_filter C (φ s)).symm
    · intro C₁ hC₁ C₂ hC₂ hne
      have hdisj := hComps_disj hC₁ hC₂ hne
      exact Finset.disjoint_left.mpr fun u hu₁ hu₂ =>
        Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₂).1
  have hVbd : ∀ s ∈ S,
      (((V.image (φ s * ·)) \ V).card : ℝ) < (1 - k₀) * (V.card : ℝ) := by
    intro s hs
    have hlt := hVinter s hs
    have hadd := card_sdiff_add_inter_image_mul V (φ s)
    have haddR : (((V.image (φ s * ·)) \ V).card : ℝ) +
        ((V ∩ V.image (φ s * ·)).card : ℝ) = (V.card : ℝ) := by
      exact_mod_cast hadd
    linarith
  have hsum_lt :
      ∑ C ∈ Comps, ∑ s ∈ S, (((C.image (φ s * ·)) \ C).card : ℝ) <
        ∑ C ∈ Comps, ε * (C.card : ℝ) := by
    have h1 := Finset.sum_lt_sum_of_nonempty hSne hVbd
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (S.card : ℝ) * ((1 - k₀) * (V.card : ℝ)) ≤ ε * (V.card : ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hSδ_le (Nat.cast_nonneg _)
    have hswap :
        ∑ C ∈ Comps, ∑ s ∈ S, (((C.image (φ s * ·)) \ C).card : ℝ) =
          ∑ s ∈ S, (((V.image (φ s * ·)) \ V).card : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hb := hBdry_sum s hs
      exact_mod_cast hb.symm
    have hVsumR : (V.card : ℝ) = ∑ C ∈ Comps, (C.card : ℝ) := by
      exact_mod_cast hVcard_sum
    rw [hswap, ← Finset.mul_sum, ← hVsumR]
    exact lt_of_lt_of_le h1 h2
  have hexC : ∃ C ∈ Comps,
      ∑ s ∈ S, (((C.image (φ s * ·)) \ C).card : ℝ) < ε * (C.card : ℝ) := by
    by_contra hall
    push Not at hall
    have hge := Finset.sum_le_sum hall
    linarith
  obtain ⟨C, hCmem, hC_lt⟩ := hexC
  obtain ⟨c₀, hc₀V, rfl⟩ := Finset.mem_image.mp hCmem
  let F : Finset Γ := (ball T M).filter (fun w => φ w * c₀ ∈ Comp c₀)
  have hFne : F.Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨one_mem_ball h1T M, ?_⟩⟩
    rw [hφ1, one_mul]
    exact Finset.mem_filter.mpr ⟨hc₀V, hConn_refl c₀ hc₀V⟩
  have hFcard : F.card = (Comp c₀).card := by
    refine Finset.card_bij (fun w _ => φ w * c₀) ?_ ?_ ?_
    · intro w hw
      exact (Finset.mem_filter.mp hw).2
    · intro w₁ hw₁ w₂ hw₂ heq
      have hφeq : φ w₁ = φ w₂ := mul_right_cancel heq
      exact hφinj (hBM (Finset.mem_filter.mp hw₁).1) (hBM (Finset.mem_filter.mp hw₂).1) hφeq
    · intro v hv
      have hconn : Conn c₀ v := (Finset.mem_filter.mp hv).2
      obtain ⟨n, hnlt, hnreach⟩ := reach_lt_card hconn
      have hnM : n ≤ M := by omega
      obtain ⟨w, hwball, hwu⟩ := reach_to_ball h1T hφ1 hφstep hnM hnreach
      refine ⟨w, Finset.mem_filter.mpr ⟨ball_mono h1T hnM hwball, ?_⟩, hwu⟩
      rw [hwu]
      exact hv
  have hFlift_mem : ∀ s ∈ S, ∀ w ∈ F, s * w ∈ F ↔ φ s * (φ w * c₀) ∈ Comp c₀ := by
    intro s hs w hw
    have hwball : w ∈ ball T M := (Finset.mem_filter.mp hw).1
    constructor
    · intro hswF
      have hmem : φ (s * w) * c₀ ∈ Comp c₀ := (Finset.mem_filter.mp hswF).2
      rwa [hφstep s (hST hs) w hwball, mul_assoc] at hmem
    · intro hmem
      have hconn : Conn c₀ (φ s * (φ w * c₀)) := (Finset.mem_filter.mp hmem).2
      obtain ⟨n, hnlt, hnreach⟩ := reach_lt_card hconn
      have hnM : n ≤ M := by omega
      obtain ⟨w', hw'ball, hw'eq⟩ := reach_to_ball h1T hφ1 hφstep hnM hnreach
      have hsw_eq : φ (s * w) * c₀ = φ w' * c₀ := by
        rw [hφstep s (hST hs) w hwball, mul_assoc, hw'eq]
      have hφeq : φ (s * w) = φ w' := mul_right_cancel hsw_eq
      have hswB : s * w ∈ B := mul_mem_ball_succ (hST hs) hwball
      have hw'B : w' ∈ B := hBM (ball_mono h1T hnM hw'ball)
      have heq : s * w = w' := hφinj hswB hw'B hφeq
      rw [heq]
      refine Finset.mem_filter.mpr ⟨ball_mono h1T hnM hw'ball, ?_⟩
      rw [hw'eq]
      exact hmem
  have hFbd_eq : ∀ s ∈ S,
      ((F.image (s * ·)) \ F).card = (((Comp c₀).image (φ s * ·)) \ Comp c₀).card := by
    intro s hs
    rw [card_sdiff_image_mul_eq_filter, card_sdiff_image_mul_eq_filter]
    refine Finset.card_bij (fun w _ => φ w * c₀) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      refine ⟨(Finset.mem_filter.mp hw.1).2, ?_⟩
      intro hmem
      exact hw.2 ((hFlift_mem s hs w hw.1).mpr hmem)
    · intro w₁ hw₁ w₂ hw₂ heq
      have hφeq : φ w₁ = φ w₂ := mul_right_cancel heq
      have h1' : w₁ ∈ ball T M := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).1
      have h2' : w₂ ∈ ball T M := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).1
      exact hφinj (hBM h1') (hBM h2') hφeq
    · intro v hv
      simp only [Finset.mem_filter] at hv
      have hconn : Conn c₀ v := (Finset.mem_filter.mp hv.1).2
      obtain ⟨n, hnlt, hnreach⟩ := reach_lt_card hconn
      have hnM : n ≤ M := by omega
      obtain ⟨w, hwball, hwu⟩ := reach_to_ball h1T hφ1 hφstep hnM hnreach
      have hwF : w ∈ F := Finset.mem_filter.mpr ⟨ball_mono h1T hnM hwball, by rw [hwu]; exact hv.1⟩
      refine ⟨w, Finset.mem_filter.mpr ⟨hwF, ?_⟩, hwu⟩
      intro hswF
      have hmem := (hFlift_mem s hs w hwF).mp hswF
      rw [hwu] at hmem
      exact hv.2 hmem
  obtain ⟨s, hs, hsgt⟩ := hNoF F hFne
  have hterm : ((((Comp c₀).image (φ s * ·)) \ Comp c₀).card : ℝ) ≤
      ∑ s' ∈ S, ((((Comp c₀).image (φ s' * ·)) \ Comp c₀).card : ℝ) :=
    Finset.single_le_sum (f := fun s' => ((((Comp c₀).image (φ s' * ·)) \ Comp c₀).card : ℝ))
      (fun s' _ => Nat.cast_nonneg _) hs
  have hFbdR : (((F.image (s * ·)) \ F).card : ℝ) =
      ((((Comp c₀).image (φ s * ·)) \ Comp c₀).card : ℝ) := by
    exact_mod_cast hFbd_eq s hs
  have hFcardR : (F.card : ℝ) = ((Comp c₀).card : ℝ) := by
    exact_mod_cast hFcard
  rw [hFcardR, hFbdR] at hsgt
  linarith

end OMA.P_mo_359491_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_359491_R1_H1_R1.H2 :=
  OMA.P_mo_359491_R1_H1_R1_H2.solution_proof
