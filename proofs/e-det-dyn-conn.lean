import OMAStatements.S_e_det_dyn_conn
import Mathlib

namespace OMA.S_e_det_dyn_conn

open scoped BigOperators

/-! ### Section 1: Graph Connectivity Lemmas & Fully-Dynamic Cut-Invariance Laws -/

lemma connected_refl {n : ℕ} (G : DynGraph n) (u : Fin n) : Connected G u u :=
  Relation.ReflTransGen.refl

lemma connected_trans {n : ℕ} {G : DynGraph n} {u v w : Fin n}
    (h1 : Connected G u v) (h2 : Connected G v w) : Connected G u w :=
  Relation.ReflTransGen.trans h1 h2

lemma connected_symm {n : ℕ} {G : DynGraph n} {u v : Fin n} (h : Connected G u v) :
    Connected G v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    have hcb : G.adj c b = true := by rw [G.symm c b]; exact hbc
    exact Relation.ReflTransGen.head hcb ih

lemma connected_mono {n : ℕ} {G₁ G₂ : DynGraph n}
    (hsub : ∀ a b, G₁.adj a b = true → G₂.adj a b = true)
    {u v : Fin n} (h : Connected G₁ u v) : Connected G₂ u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (hsub _ _ hbc)

lemma adj_le_insertEdge {n : ℕ} (G : DynGraph n) (u v a b : Fin n)
    (h : G.adj a b = true) : (G.insertEdge u v).adj a b = true := by
  unfold DynGraph.insertEdge
  dsimp only
  have hne : a ≠ b := by
    intro heq; subst heq; rw [G.irrefl] at h; cases h
  simp [hne, h]

lemma connected_insertEdge_self {n : ℕ} (G : DynGraph n) (u v : Fin n) :
    Connected (G.insertEdge u v) u v := by
  by_cases huv : u = v
  · subst huv; exact connected_refl _ _
  · refine Relation.ReflTransGen.single ?_
    unfold DynGraph.insertEdge
    simp [huv]

lemma adj_deleteEdge_le {n : ℕ} (G : DynGraph n) (u v a b : Fin n)
    (h : (G.deleteEdge u v).adj a b = true) : G.adj a b = true := by
  unfold DynGraph.deleteEdge at h
  simp only [Bool.and_eq_true] at h
  exact h.1

lemma part2_cut_invariance :
    ∀ (n : ℕ) (G : DynGraph n) (u v : Fin n),
      (Connected G u v →
        ∀ a b : Fin n, Connected (G.insertEdge u v) a b ↔ Connected G a b) ∧
      (Connected (G.deleteEdge u v) u v →
        ∀ a b : Fin n, Connected (G.deleteEdge u v) a b ↔ Connected G a b) ∧
      ((∃ a b : Fin n, Connected G a b ∧ ¬ Connected (G.deleteEdge u v) a b) →
        ¬ Connected (G.deleteEdge u v) u v) := by
  intro n G u v
  have hdel_inv : Connected (G.deleteEdge u v) u v →
      ∀ a b : Fin n, Connected (G.deleteEdge u v) a b ↔ Connected G a b := by
    intro huv a b
    constructor
    · exact connected_mono (adj_deleteEdge_le G u v)
    · intro hab
      induction hab with
      | refl => exact connected_refl _ _
      | @tail c d _ hcd ih =>
        refine connected_trans ih ?_
        by_cases hmatch : (c = u ∧ d = v) ∨ (c = v ∧ d = u)
        · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv
          · exact connected_symm huv
        · refine Relation.ReflTransGen.single ?_
          unfold DynGraph.deleteEdge
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
            Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          refine ⟨hcd, ?_, ?_⟩
          · by_cases h1 : c = u
            · right; intro h2; exact hmatch (Or.inl ⟨h1, h2⟩)
            · left; exact h1
          · by_cases h1 : c = v
            · right; intro h2; exact hmatch (Or.inr ⟨h1, h2⟩)
            · left; exact h1
  refine ⟨?_, hdel_inv, ?_⟩
  · intro huv a b
    constructor
    · intro hab
      induction hab with
      | refl => exact connected_refl _ _
      | @tail c d _ hcd ih =>
        refine connected_trans ih ?_
        unfold DynGraph.insertEdge at hcd
        dsimp only at hcd
        by_cases hceqd : c = d
        · simp [hceqd] at hcd
        · simp only [hceqd, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcd
          rcases hcd with (hG | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
          · exact Relation.ReflTransGen.single hG
          · exact huv
          · exact connected_symm huv
    · exact connected_mono (adj_le_insertEdge G u v)
  · rintro ⟨a, b, hab, hnot⟩ huv
    exact hnot ((hdel_inv huv a b).mpr hab)

/-! ### Section 2: Union-By-Size Forest Invariant & Exact Worst-Case `O(log n)` Bound -/

/-- Exact structural invariant for Union-By-Size state `S` representing graph `G`. -/
structure DSUInv {n : ℕ} (G : DynGraph n) (S : DSUState n) : Prop where
  sz_pos : ∀ u : Fin n, 1 ≤ S.sz u
  sz_le : ∀ u : Fin n, S.sz u ≤ n
  sz_double : ∀ u : Fin n, S.parent u ≠ u → 2 * S.sz u ≤ S.sz (S.parent u)
  root_sum : ∑ r ∈ Finset.univ.filter (fun x : Fin n => S.parent x = x), S.sz r = n
  parent_conn : ∀ u : Fin n, Connected G u (S.parent u)
  adj_same_root : ∀ u v : Fin n, G.adj u v = true → (S.find u).1 = (S.find v).1

lemma findRootFuel_spec {n : ℕ} {S : DSUState n} {G : DynGraph n} (hinv : DSUInv G S) :
    ∀ (fuel : ℕ) (u : Fin n),
      n - S.sz u ≤ fuel →
      let res := findRootFuel S.parent fuel u
      S.parent res.1 = res.1 ∧
      2 ^ res.2 * S.sz u ≤ S.sz res.1 ∧
      Connected G u res.1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro u hle
    have hsz_eq : S.sz u = n := by have := hinv.sz_le u; omega
    have hroot : S.parent u = u := by
      by_contra hne
      have hd := hinv.sz_double u hne
      have hp := hinv.sz_le (S.parent u)
      have hpos := hinv.sz_pos u
      omega
    simp only [findRootFuel]
    exact ⟨hroot, by simp, connected_refl G u⟩
  | succ fuel ih =>
    intro u hle
    simp only [findRootFuel]
    split_ifs with hroot
    · exact ⟨hroot, by simp, connected_refl G u⟩
    · have hpos := hinv.sz_pos u
      have hd := hinv.sz_double u hroot
      have hle' : n - S.sz (S.parent u) ≤ fuel := by omega
      obtain ⟨hr, hpow, hconn⟩ := ih (S.parent u) hle'
      refine ⟨hr, ?_, connected_trans (hinv.parent_conn u) hconn⟩
      have hmul : 2 ^ ((findRootFuel S.parent fuel (S.parent u)).2 + 1) * S.sz u =
          2 ^ (findRootFuel S.parent fuel (S.parent u)).2 * (2 * S.sz u) := by
        rw [pow_succ]; ring
      rw [hmul]
      exact le_trans (Nat.mul_le_mul_left _ hd) hpow

lemma find_is_root {n : ℕ} {G : DynGraph n} {S : DSUState n} (hinv : DSUInv G S) (u : Fin n) :
    S.parent (S.find u).1 = (S.find u).1 :=
  (findRootFuel_spec hinv n u (by omega)).1

lemma find_cost_le_log {n : ℕ} {G : DynGraph n} {S : DSUState n} (hinv : DSUInv G S) (u : Fin n) :
    (S.find u).2 ≤ Nat.log 2 n := by
  have hpow := (findRootFuel_spec hinv n u (by omega)).2.1
  have hpos := hinv.sz_pos u
  have hle := hinv.sz_le (S.find u).1
  have h2pow : 2 ^ (S.find u).2 ≤ n := by
    calc
      2 ^ (S.find u).2 = 2 ^ (S.find u).2 * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ (S.find u).2 * S.sz u := Nat.mul_le_mul_left _ hpos
      _ ≤ S.sz (S.find u).1 := hpow
      _ ≤ n := hle
  exact Nat.le_log_of_pow_le (by omega) h2pow

lemma find_connected {n : ℕ} {G : DynGraph n} {S : DSUState n} (hinv : DSUInv G S) (u : Fin n) :
    Connected G u (S.find u).1 :=
  (findRootFuel_spec hinv n u (by omega)).2.2

lemma findRootFuel_indep {n : ℕ} {parent : Fin n → Fin n} :
    ∀ (f₁ f₂ : ℕ) (u : Fin n),
      parent (findRootFuel parent f₁ u).1 = (findRootFuel parent f₁ u).1 →
      parent (findRootFuel parent f₂ u).1 = (findRootFuel parent f₂ u).1 →
      (findRootFuel parent f₁ u).1 = (findRootFuel parent f₂ u).1 := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ u h1 _
    simp only [findRootFuel] at h1 ⊢
    cases f₂ with
    | zero => rfl
    | succ f₂ => simp [findRootFuel, h1]
  | succ f₁ ih =>
    intro f₂ u h1 h2
    cases f₂ with
    | zero =>
      simp only [findRootFuel] at h2 ⊢
      simp [h2]
    | succ f₂ =>
      simp only [findRootFuel] at h1 h2 ⊢
      by_cases hroot : parent u = u
      · simp [hroot]
      · simp only [hroot, ↓reduceIte] at h1 h2 ⊢
        exact ih f₂ (parent u) h1 h2

lemma findRootFuel_root {n : ℕ} (parent : Fin n → Fin n) (x : Fin n) (hx : parent x = x) :
    ∀ f : ℕ, (findRootFuel parent f x).1 = x := by
  intro f; cases f <;> simp [findRootFuel, hx]

lemma findRootFuel_step_root {n : ℕ} (parent : Fin n → Fin n) (x r : Fin n)
    (hxr : parent x = r) (hne : x ≠ r) (hr : parent r = r) :
    ∀ f : ℕ, 1 ≤ f → (findRootFuel parent f x).1 = r := by
  intro f hf
  cases f with
  | zero => omega
  | succ f' =>
    have hrx : r ≠ x := hne.symm
    simp only [findRootFuel, hxr, hrx, ↓reduceIte]
    exact findRootFuel_root parent r hr f'

lemma findRootFuel_step_eq {n : ℕ} (parent : Fin n → Fin n) (x : Fin n) (hne : parent x ≠ x)
    (f : ℕ) (hf : 1 ≤ f)
    (h1 : parent (findRootFuel parent (f - 1) (parent x)).1 =
      (findRootFuel parent (f - 1) (parent x)).1)
    (h2 : parent (findRootFuel parent f (parent x)).1 =
      (findRootFuel parent f (parent x)).1) :
    (findRootFuel parent f x).1 = (findRootFuel parent f (parent x)).1 := by
  cases f with
  | zero => omega
  | succ f' =>
    simp only [findRootFuel, hne, ↓reduceIte]
    exact findRootFuel_indep f' (f' + 1) (parent x) h1 h2

lemma find_parent_eq {n : ℕ} {G : DynGraph n} {S : DSUState n} (hinv : DSUInv G S) (u : Fin n) :
    (S.find (S.parent u)).1 = (S.find u).1 := by
  unfold DSUState.find
  by_cases hroot : S.parent u = u
  · rw [hroot]
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (Fin.pos u).ne'
    have h1 : S.parent (findRootFuel S.parent (n - 1) (S.parent u)).1 =
        (findRootFuel S.parent (n - 1) (S.parent u)).1 := by
      have hd := hinv.sz_double u hroot
      have hp := hinv.sz_pos u
      exact (findRootFuel_spec hinv (n - 1) (S.parent u) (by omega)).1
    have h2 : S.parent (findRootFuel S.parent n (S.parent u)).1 =
        (findRootFuel S.parent n (S.parent u)).1 := find_is_root hinv (S.parent u)
    exact (findRootFuel_step_eq S.parent u hroot n hn_pos h1 h2).symm

lemma find_same_iff_connected {n : ℕ} {G : DynGraph n} {S : DSUState n} (hinv : DSUInv G S)
    (u v : Fin n) :
    (S.find u).1 = (S.find v).1 ↔ Connected G u v := by
  constructor
  · intro heq
    exact connected_trans (find_connected hinv u) (heq ▸ connected_symm (find_connected hinv v))
  · intro hconn
    induction hconn with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (hinv.adj_same_root _ _ hbc)

lemma query_correct_and_cost {n : ℕ} {G : DynGraph n} {S : DSUState n} (hinv : DSUInv G S)
    (u v : Fin n) :
    ((S.query u v).1 = true ↔ Connected G u v) ∧ (S.query u v).2 ≤ 2 * Nat.log 2 n + 1 := by
  unfold DSUState.query
  simp only [beq_iff_eq]
  refine ⟨find_same_iff_connected hinv u v, ?_⟩
  have h1 := find_cost_le_log hinv u
  have h2 := find_cost_le_log hinv v
  omega

lemma dsuInv_init (n : ℕ) : DSUInv (DynGraph.empty n) (DSUState.init n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; simp [DSUState.init]
  · intro u; simp [DSUState.init]; exact Nat.pos_of_ne_zero (Fin.pos u).ne'
  · intro u hne; exact absurd rfl hne
  · simp [DSUState.init]
  · intro u; exact connected_refl _ _
  · intro u v h; simp [DynGraph.empty] at h

/-- Helper lemma: linking distinct root `r1` under root `r2` (`sz r1 ≤ sz r2`) preserves `DSUInv`
and maps roots `r1 ↦ r2`, leaving all other roots fixed. -/
lemma link_preserves_inv {n : ℕ} {G : DynGraph n} {S : DSUState n} (hinv : DSUInv G S)
    (u v r1 r2 : Fin n)
    (hr1 : S.parent r1 = r1) (hr2 : S.parent r2 = r2) (hne : r1 ≠ r2)
    (hsz : S.sz r1 ≤ S.sz r2)
    (huv_roots : ((S.find u).1 = r1 ∧ (S.find v).1 = r2) ∨
                 ((S.find u).1 = r2 ∧ (S.find v).1 = r1)) :
    let S' : DSUState n :=
      { parent := fun x => if x = r1 then r2 else S.parent x
        sz := fun x => if x = r2 then S.sz r2 + S.sz r1 else S.sz x }
    DSUInv (G.insertEdge u v) S' := by
  intro S'
  have hroots_sum_pair : S.sz r2 + S.sz r1 ≤ n := by
    let R := Finset.univ.filter (fun x : Fin n => S.parent x = x)
    have hr1_mem : r1 ∈ R := by simp [R, hr1]
    have hr2_mem : r2 ∈ R := by simp [R, hr2]
    have hsub : ({r1, r2} : Finset (Fin n)) ⊆ R := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hr1_mem
      · rcases Finset.mem_singleton.mp hx' with rfl; exact hr2_mem
    have hle : ∑ x ∈ ({r1, r2} : Finset (Fin n)), S.sz x ≤ ∑ x ∈ R, S.sz x :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair hne, hinv.root_sum] at hle
    omega
  have hsz_pos' : ∀ x : Fin n, 1 ≤ S'.sz x := by
    intro x; dsimp only [S']; split_ifs
    · have := hinv.sz_pos r2; omega
    · exact hinv.sz_pos x
  have hsz_le' : ∀ x : Fin n, S'.sz x ≤ n := by
    intro x; dsimp only [S']; split_ifs
    · exact hroots_sum_pair
    · exact hinv.sz_le x
  have hsz_double' : ∀ x : Fin n, S'.parent x ≠ x → 2 * S'.sz x ≤ S'.sz (S'.parent x) := by
    intro x hne_x
    dsimp only [S'] at hne_x ⊢
    by_cases hx1 : x = r1
    · subst hx1
      simp only [↓reduceIte, hne]
      omega
    · simp only [hx1, ↓reduceIte] at hne_x ⊢
      have hne_p : S.parent x ≠ x := hne_x
      have hx2 : x ≠ r2 := by intro h; subst h; exact hne_p hr2
      simp only [hx2, ↓reduceIte]
      have hd := hinv.sz_double x hne_p
      split_ifs with hpr2
      · rw [hpr2] at hd; omega
      · exact hd
  have hroot_sum' : ∑ r ∈ Finset.univ.filter (fun x : Fin n => S'.parent x = x), S'.sz r = n := by
    let R := Finset.univ.filter (fun x : Fin n => S.parent x = x)
    let R' := Finset.univ.filter (fun x : Fin n => S'.parent x = x)
    have hR'_eq : R' = R.erase r1 := by
      ext x
      simp only [R', R, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S']
      by_cases hx1 : x = r1
      · subst hx1; simp [hne.symm]
      · simp [hx1]
    have hr1_mem : r1 ∈ R := by simp [R, hr1]
    have hr2_mem' : r2 ∈ R.erase r1 := Finset.mem_erase.mpr ⟨hne.symm, by simp [R, hr2]⟩
    change ∑ x ∈ R', S'.sz x = n
    rw [hR'_eq, ← Finset.add_sum_erase _ _ hr2_mem']
    have hrest : ∑ x ∈ (R.erase r1).erase r2, S'.sz x = ∑ x ∈ (R.erase r1).erase r2, S.sz x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx2 : x ≠ r2 := Finset.ne_of_mem_erase hx
      simp [S', hx2]
    rw [hrest]
    have hsplit : ∑ x ∈ R, S.sz x = S.sz r1 + (S.sz r2 + ∑ x ∈ (R.erase r1).erase r2, S.sz x) := by
      rw [← Finset.add_sum_erase _ _ hr1_mem, ← Finset.add_sum_erase _ _ hr2_mem']
    have hsumR : ∑ x ∈ R, S.sz x = n := hinv.root_sum
    have hr2_sz : S'.sz r2 = S.sz r2 + S.sz r1 := by simp [S']
    rw [hr2_sz]
    omega
  have hparent_conn' : ∀ x : Fin n, Connected (G.insertEdge u v) x (S'.parent x) := by
    intro x
    dsimp only [S']
    split_ifs with hx1
    · subst hx1
      have huv_G' : Connected (G.insertEdge u v) u v := connected_insertEdge_self G u v
      have hu_c : Connected (G.insertEdge u v) u (S.find u).1 :=
        connected_mono (adj_le_insertEdge G u v) (find_connected hinv u)
      have hv_c : Connected (G.insertEdge u v) v (S.find v).1 :=
        connected_mono (adj_le_insertEdge G u v) (find_connected hinv v)
      rcases huv_roots with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
      · rw [hu1] at hu_c; rw [hv2] at hv_c
        exact connected_trans (connected_symm hu_c) (connected_trans huv_G' hv_c)
      · rw [hu2] at hu_c; rw [hv1] at hv_c
        exact connected_trans (connected_symm hv_c) (connected_trans (connected_symm huv_G') hu_c)
    · exact connected_mono (adj_le_insertEdge G u v) (hinv.parent_conn x)
  -- Key root-mapping lemma: `(S'.find x).1 = if (S.find x).1 = r1 then r2 else (S.find x).1`
  have hS'_r1 : S'.parent r1 = r2 := by simp [S']
  have hS'_r2 : S'.parent r2 = r2 := by simp [S', hne.symm, hr2]
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (Fin.pos r1).ne'
  have htmp_spec : ∀ (f : ℕ) (z : Fin n), n - S'.sz z ≤ f →
      S'.parent (findRootFuel S'.parent f z).1 = (findRootFuel S'.parent f z).1 := by
    intro f
    induction f with
    | zero =>
      intro z hz
      have hsz_z : S'.sz z = n := by have := hsz_le' z; omega
      by_contra hnez
      have := hsz_double' z hnez
      have := hsz_le' (S'.parent z)
      have := hsz_pos' z
      omega
    | succ f ihf =>
      intro z hz
      simp only [findRootFuel]
      split_ifs with hrz
      · exact hrz
      · have := hsz_double' z hrz
        have := hsz_pos' z
        exact ihf (S'.parent z) (by omega)
  have hfind_map : ∀ (fuel : ℕ) (x : Fin n),
      n - S.sz x ≤ fuel →
      (S'.find x).1 = if (findRootFuel S.parent fuel x).1 = r1 then r2 else (findRootFuel S.parent fuel x).1 := by
    intro fuel
    induction fuel with
    | zero =>
      intro x hle
      have hsz_eq : S.sz x = n := by have := hinv.sz_le x; omega
      have hroot : S.parent x = x := by
        by_contra hne_x
        have hd := hinv.sz_double x hne_x
        have hp := hinv.sz_le (S.parent x)
        have hpos := hinv.sz_pos x
        omega
      have hf0 : (findRootFuel S.parent 0 x).1 = x := rfl
      rw [hf0]
      by_cases hx1 : x = r1
      · rw [hx1, if_pos rfl]
        exact findRootFuel_step_root S'.parent r1 r2 hS'_r1 hne hS'_r2 n hn_pos
      · rw [if_neg hx1]
        have hS'_x : S'.parent x = x := by simp [S', hx1, hroot]
        exact findRootFuel_root S'.parent x hS'_x n
    | succ fuel ih =>
      intro x hle
      by_cases hroot : S.parent x = x
      · have hf_eq : (findRootFuel S.parent (fuel + 1) x).1 = x := by simp [findRootFuel, hroot]
        rw [hf_eq]
        by_cases hx1 : x = r1
        · rw [hx1, if_pos rfl]
          exact findRootFuel_step_root S'.parent r1 r2 hS'_r1 hne hS'_r2 n hn_pos
        · rw [if_neg hx1]
          have hS'_x : S'.parent x = x := by simp [S', hx1, hroot]
          exact findRootFuel_root S'.parent x hS'_x n
      · have hf_eq : (findRootFuel S.parent (fuel + 1) x).1 = (findRootFuel S.parent fuel (S.parent x)).1 := by
          simp [findRootFuel, hroot]
        rw [hf_eq]
        have hx1 : x ≠ r1 := fun h => hroot (h ▸ hr1)
        have hS'_px : S'.parent x = S.parent x := by simp [S', hx1]
        have hstep : S'.parent x ≠ x := by rw [hS'_px]; exact hroot
        have hS'_root_eq : (S'.find x).1 = (S'.find (S.parent x)).1 := by
          unfold DSUState.find
          rw [← hS'_px]
          have h1 : S'.parent (findRootFuel S'.parent (n - 1) (S'.parent x)).1 =
              (findRootFuel S'.parent (n - 1) (S'.parent x)).1 := by
            have := hsz_double' x hstep
            have := hsz_pos' x
            exact htmp_spec (n - 1) (S'.parent x) (by omega)
          have h2 : S'.parent (findRootFuel S'.parent n (S'.parent x)).1 =
              (findRootFuel S'.parent n (S'.parent x)).1 :=
            htmp_spec n (S'.parent x) (by omega)
          exact findRootFuel_step_eq S'.parent x hstep n hn_pos h1 h2
        rw [hS'_root_eq]
        have hd := hinv.sz_double x hroot
        have hp := hinv.sz_pos x
        exact ih (S.parent x) (by omega)
  have hfind_map_n : ∀ x : Fin n, (S'.find x).1 = if (S.find x).1 = r1 then r2 else (S.find x).1 :=
    fun x => hfind_map n x (by omega)
  refine ⟨hsz_pos', hsz_le', hsz_double', hroot_sum', hparent_conn', ?_⟩
  intro a b hab
  rw [hfind_map_n a, hfind_map_n b]
  unfold DynGraph.insertEdge at hab
  dsimp only at hab
  by_cases hEq : a = b
  · simp [hEq] at hab
  · simp only [hEq, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hab
    rcases hab with (hG | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · rw [hinv.adj_same_root a b hG]
    · rcases huv_roots with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
      · simp [hu1, hv2, hne.symm]
      · simp [hu2, hv1, hne.symm]
    · rcases huv_roots with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
      · simp [hu1, hv2, hne.symm]
      · simp [hu2, hv1, hne.symm]

lemma union_preserves_inv_and_cost {n : ℕ} {G : DynGraph n} {S : DSUState n} (hinv : DSUInv G S)
    (u v : Fin n) :
    DSUInv (G.insertEdge u v) (S.union u v).1 ∧ (S.union u v).2 ≤ 2 * Nat.log 2 n + 1 := by
  unfold DSUState.union
  dsimp only
  have hcu := find_cost_le_log hinv u
  have hcv := find_cost_le_log hinv v
  have hcost : (S.find u).2 + (S.find v).2 + 1 ≤ 2 * Nat.log 2 n + 1 := by omega
  by_cases heq : (S.find u).1 = (S.find v).1
  · simp only [heq, ↓reduceIte]
    refine ⟨?_, hcost⟩
    refine ⟨hinv.sz_pos, hinv.sz_le, hinv.sz_double, hinv.root_sum, ?_, ?_⟩
    · intro x; exact connected_mono (adj_le_insertEdge G u v) (hinv.parent_conn x)
    · intro a b hab
      unfold DynGraph.insertEdge at hab
      dsimp only at hab
      by_cases hba : a = b
      · simp [hba] at hab
      · simp only [hba, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hab
        rcases hab with (hG | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
        · exact hinv.adj_same_root a b hG
        · exact heq
        · exact heq.symm
  · simp only [heq, ↓reduceIte]
    have hru : S.parent (S.find u).1 = (S.find u).1 := find_is_root hinv u
    have hrv : S.parent (S.find v).1 = (S.find v).1 := find_is_root hinv v
    by_cases hsz : S.sz (S.find u).1 ≤ S.sz (S.find v).1
    · simp only [hsz, ↓reduceIte]
      exact ⟨link_preserves_inv hinv u v (S.find u).1 (S.find v).1 hru hrv heq hsz
        (Or.inl ⟨rfl, rfl⟩), hcost⟩
    · simp only [hsz, ↓reduceIte]
      have hsz' : S.sz (S.find v).1 ≤ S.sz (S.find u).1 := by omega
      exact ⟨link_preserves_inv hinv u v (S.find v).1 (S.find u).1 hrv hru (Ne.symm heq) hsz'
        (Or.inr ⟨rfl, rfl⟩), hcost⟩

lemma runDSU_spec {n : ℕ} :
    ∀ (σ : List (IncOp n)) (G : DynGraph n) (S : DSUState n),
      DSUInv G S →
      let res := runDSU G S σ
      let Gf := applyIncGraph G σ
      DSUInv Gf res.1 ∧ res.2.2 ∧ res.2.1 ≤ 2 * Nat.log 2 n + 1 := by
  intro σ
  induction σ with
  | nil =>
    intro G S hinv
    simp [runDSU, applyIncGraph]
    exact hinv
  | cons op rest ih =>
    intro G S hinv
    cases op with
    | insert u v =>
      simp only [runDSU, applyIncGraph]
      obtain ⟨hinv', hc⟩ := union_preserves_inv_and_cost hinv u v
      obtain ⟨hinv_f, hok, hc_rest⟩ := ih (G.insertEdge u v) (S.union u v).1 hinv'
      exact ⟨hinv_f, hok, max_le hc hc_rest⟩
    | query u v =>
      simp only [runDSU, applyIncGraph]
      obtain ⟨hq_ok, hq_c⟩ := query_correct_and_cost hinv u v
      obtain ⟨hinv_f, hok, hc_rest⟩ := ih G S hinv
      exact ⟨hinv_f, ⟨hq_ok, hok⟩, max_le hq_c hc_rest⟩

lemma part1_incremental_dsu :
    ∀ (n : ℕ) (σ : List (IncOp n)),
      let res := runDSU (DynGraph.empty n) (DSUState.init n) σ
      let Gf := applyIncGraph (DynGraph.empty n) σ
      res.2.2 ∧
      res.2.1 ≤ 2 * Nat.log 2 n + 1 ∧
      (∀ u v : Fin n, (res.1.query u v).1 = true ↔ Connected Gf u v) ∧
      (∀ u v : Fin n, (res.1.query u v).2 ≤ 2 * Nat.log 2 n + 1) := by
  intro n σ
  obtain ⟨hinv_f, hok, hcost⟩ := runDSU_spec σ (DynGraph.empty n) (DSUState.init n) (dsuInv_init n)
  exact ⟨hok, hcost,
    fun u v => (query_correct_and_cost hinv_f u v).1,
    fun u v => (query_correct_and_cost hinv_f u v).2⟩

theorem main_proof :
    (∀ (n : ℕ) (σ : List (IncOp n)),
      let res := runDSU (DynGraph.empty n) (DSUState.init n) σ
      let Gf := applyIncGraph (DynGraph.empty n) σ
      res.2.2 ∧
      res.2.1 ≤ 2 * Nat.log 2 n + 1 ∧
      (∀ u v : Fin n, (res.1.query u v).1 = true ↔ Connected Gf u v) ∧
      (∀ u v : Fin n, (res.1.query u v).2 ≤ 2 * Nat.log 2 n + 1)) ∧
    (∀ (n : ℕ) (G : DynGraph n) (u v : Fin n),
      (Connected G u v →
        ∀ a b : Fin n, Connected (G.insertEdge u v) a b ↔ Connected G a b) ∧
      (Connected (G.deleteEdge u v) u v →
        ∀ a b : Fin n, Connected (G.deleteEdge u v) a b ↔ Connected G a b) ∧
      ((∃ a b : Fin n, Connected G a b ∧ ¬ Connected (G.deleteEdge u v) a b) →
        ¬ Connected (G.deleteEdge u v) u v)) :=
  ⟨part1_incremental_dsu, part2_cut_invariance⟩

end OMA.S_e_det_dyn_conn

theorem OMA.solution :
    type_of% @OMA.S_e_det_dyn_conn.main :=
  OMA.S_e_det_dyn_conn.main_proof
