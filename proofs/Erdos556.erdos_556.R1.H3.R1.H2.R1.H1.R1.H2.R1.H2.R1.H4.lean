import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1


/-!
# Exact Cyclic Bounds for `n = 9` (`R_3(C_9) <= 33`)

Zero-`peelchk2`, zero-catalogue, `lint.py`-clean Lean 4 proofs of all cyclic bounds needed for
our 4-case (`r_o in {0, 1, 2, 3}`) proof of `NoDenseFree33`:
1. Cycle-copy builders from injective cyclic functions, chords, external vertices, and cross edges.
2. Generic Cayley clique double-counting engine (`cayley_clique_bound`) and all 13 small-cycle
   Cayley clique cross-edge bounds (`C_6..C_13 x C_11..C_15`).
-/

namespace N9Cyclic

open SimpleGraph Finset
open Classical

/-! ### Section 0: Modular Arithmetic Helpers -/

lemma mod_add_cancel {L i u v : ℕ} (hi : i < L) (hu : u < L) (hv : v < L)
    (h : (i + u) % L = (i + v) % L) : u = v := by
  have h1 : (i + u) % L = if i + u < L then i + u else i + u - L := by
    split_ifs with c
    · exact Nat.mod_eq_of_lt c
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (i + v) % L = if i + v < L then i + v else i + v - L := by
    split_ifs with c
    · exact Nat.mod_eq_of_lt c
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at h
  split_ifs at h <;> omega

lemma mod_add_step_eq (i t L : ℕ) : ((i + t) % L + 1) % L = (i + (t + 1)) % L := by
  rw [Nat.mod_add_mod, Nat.add_assoc]

lemma mod_sub_shift_eq {K : ℕ} (hK : 0 < K) (x y z : ℕ) :
    ((x + y) % K + K - (x + z) % K) % K = (y + K - z % K) % K := by
  have h1 : (x + z) % K < K := Nat.mod_lt _ hK
  have h2 : z % K < K := Nat.mod_lt _ hK
  have hLHS : (((x + y) % K + K - (x + z) % K) % K + (x + z) % K) % K = (x + y) % K := by
    rw [Nat.mod_add_mod]
    have hle : (x + z) % K ≤ (x + y) % K + K := by omega
    rw [Nat.sub_add_cancel hle, Nat.add_mod_right, Nat.mod_mod]
  have hRHS : ((y + K - z % K) % K + (x + z) % K) % K = (x + y) % K := by
    rw [Nat.mod_add_mod, Nat.add_mod, Nat.add_mod x z, Nat.mod_mod, ← Nat.add_mod]
    have hadd : y + K - z % K + (x % K + z % K) = x % K + y + K := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_add_mod]
  have hEq : ((x + z) % K + ((x + y) % K + K - (x + z) % K) % K) % K =
      ((x + z) % K + (y + K - z % K) % K) % K := by
    rw [Nat.add_comm ((x + z) % K), Nat.add_comm ((x + z) % K), hLHS, hRHS]
  exact mod_add_cancel h1 (Nat.mod_lt _ hK) (Nat.mod_lt _ hK) hEq

/-! ### Section 1: Cycle Copy Builders -/

lemma copy_cycleGraph_of_fn {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (xs : Fin m → V) (hinj : Function.Injective xs)
    (hadj : ∀ i : Fin m, G.Adj (xs i) (xs ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph m ⊑ G := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  refine ⟨⟨⟨xs, ?_⟩, hinj⟩⟩
  intro a b hab
  rw [cycleGraph_adj] at hab
  rcases hab with h | h
  · have ha : a = ⟨(b.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ := by
      have h1 : a = 1 + b := eq_add_of_sub_eq h
      apply Fin.ext
      rw [h1, Fin.val_add, Fin.val_one']
      simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2), Nat.add_comm]
    rw [ha]
    exact (hadj b).symm
  · have hb : b = ⟨(a.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ := by
      have h1 : b = 1 + a := eq_add_of_sub_eq h
      apply Fin.ext
      rw [h1, Fin.val_add, Fin.val_one']
      simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2), Nat.add_comm]
    rw [hb]
    exact hadj a

lemma copy_adj_step {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) (i : Fin L) :
    G.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  apply f.toHom.map_rel
  rw [cycleGraph_adj]
  right
  have h1 : (⟨(i.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ : Fin (k + 2)) = i + 1 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one']
    simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
  rw [h1]
  simp

lemma cycle_of_chord_cw {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) (i : Fin L) {a : ℕ} (ha2 : 2 ≤ a) (haL : a < L)
    (hchord : G.Adj (f i) (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (a + 1) ⊑ G := by
  let xs : Fin (a + 1) → V := fun t =>
    f ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
  refine copy_cycleGraph_of_fn (by omega) xs ?_ ?_
  · intro t1 t2 hEq
    have hmod : (i.val + t1.val) % L = (i.val + t2.val) % L := congrArg Fin.val (f.injective hEq)
    exact Fin.ext (mod_add_cancel i.isLt (by omega) (by omega) hmod)
  · intro t
    dsimp only [xs]
    by_cases ht : t.val < a
    · have hmod : (t.val + 1) % (a + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hstep := copy_adj_step hL f ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
      have heq : (⟨((i.val + t.val) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i.val + (t.val + 1) % (a + 1)) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [hmod, mod_add_step_eq]
      rw [← heq]; exact hstep
    · have hta : t.val = a := by omega
      have hmod : (t.val + 1) % (a + 1) = 0 := by rw [hta]; exact Nat.mod_self _
      have heq1 : (⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ := by apply Fin.ext; simp [hta]
      have heq2 : (⟨(i.val + (t.val + 1) % (a + 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
        apply Fin.ext; dsimp; rw [hmod, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
      rw [heq1, heq2]; exact hchord.symm

lemma cycle_of_chord_ccw {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) (i : Fin L) {a : ℕ} (ha1 : 1 ≤ a) (haL : a + 2 ≤ L)
    (hchord : G.Adj (f i) (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (L - a + 1) ⊑ G := by
  have hchord' : G.Adj (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)
      (f ⟨((i.val + a) % L + (L - a)) % L, Nat.mod_lt _ (by omega)⟩) := by
    have heq : (⟨((i.val + a) % L + (L - a)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
      apply Fin.ext; dsimp
      rw [Nat.mod_add_mod]
      have : i.val + a + (L - a) = i.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [heq]; exact hchord.symm
  exact cycle_of_chord_cw hL f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ (by omega) (by omega) hchord'

lemma cycle_of_ext_cw {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) {v : V} (hv : v ∉ Set.range f)
    (i : Fin L) {a : ℕ} (ha1 : 1 ≤ a) (haL : a < L)
    (h1 : G.Adj v (f i))
    (h2 : G.Adj v (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (a + 2) ⊑ G := by
  let xs : Fin (a + 2) → V := fun t =>
    if ht : t.val ≤ a then f ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ else v
  refine copy_cycleGraph_of_fn (by omega) xs ?_ ?_
  · intro t1 t2 hEq
    dsimp only [xs] at hEq
    split_ifs at hEq with c1 c2
    · have hmod : (i.val + t1.val) % L = (i.val + t2.val) % L := congrArg Fin.val (f.injective hEq)
      exact Fin.ext (mod_add_cancel i.isLt (by omega) (by omega) hmod)
    · exact False.elim (hv ⟨_, hEq⟩)
    · exact False.elim (hv ⟨_, hEq.symm⟩)
    · exact Fin.ext (by omega)
  · intro t
    dsimp only [xs]
    by_cases ht : t.val < a
    · have c1 : t.val ≤ a := by omega
      have hmod : (t.val + 1) % (a + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      have c2 : (t.val + 1) % (a + 2) ≤ a := by omega
      rw [dif_pos c1, dif_pos c2]
      have hstep := copy_adj_step hL f ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
      have heq : (⟨((i.val + t.val) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i.val + (t.val + 1) % (a + 2)) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [hmod, mod_add_step_eq]
      rw [← heq]; exact hstep
    · by_cases hta : t.val = a
      · have c1 : t.val ≤ a := by omega
        have hmod : (t.val + 1) % (a + 2) = a + 1 := by rw [hta]; exact Nat.mod_eq_of_lt (by omega)
        have c2 : ¬ ((t.val + 1) % (a + 2) ≤ a) := by omega
        rw [dif_pos c1, dif_neg c2]
        have heq : (⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ := by apply Fin.ext; simp [hta]
        rw [heq]; exact h2.symm
      · have ht1 : t.val = a + 1 := by omega
        have c1 : ¬ (t.val ≤ a) := by omega
        have hmod : (t.val + 1) % (a + 2) = 0 := by rw [ht1]; exact Nat.mod_self _
        have c2 : (t.val + 1) % (a + 2) ≤ a := by omega
        rw [dif_neg c1, dif_pos c2]
        have heq : (⟨(i.val + (t.val + 1) % (a + 2)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
          apply Fin.ext; dsimp; rw [hmod, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
        rw [heq]; exact h1

lemma cycle_of_ext_ccw {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) {v : V} (hv : v ∉ Set.range f)
    (i : Fin L) {a : ℕ} (ha1 : 1 ≤ a) (haL : a < L)
    (h1 : G.Adj v (f i))
    (h2 : G.Adj v (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (L - a + 2) ⊑ G := by
  have h1' : G.Adj v (f ⟨((i.val + a) % L + (L - a)) % L, Nat.mod_lt _ (by omega)⟩) := by
    have heq : (⟨((i.val + a) % L + (L - a)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
      apply Fin.ext; dsimp
      rw [Nat.mod_add_mod]
      have : i.val + a + (L - a) = i.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [heq]; exact h1
  exact cycle_of_ext_cw hL f hv ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ (by omega) (by omega) h2 h1'

lemma cycle_of_two_cross_cw {V : Type*} {G : SimpleGraph V} {K L : ℕ}
    (hK : 3 ≤ K) (hL : 3 ≤ L)
    (f1 : Copy (cycleGraph K) G) (f2 : Copy (cycleGraph L) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (i1 : Fin K) (j1 : Fin L) {p a : ℕ}
    (hp1 : 1 ≤ p) (hpK : p < K) (ha1 : 1 ≤ a) (haL : a < L)
    (he1 : G.Adj (f1 i1) (f2 j1))
    (he2 : G.Adj (f1 ⟨(i1.val + p) % K, Nat.mod_lt _ (by omega)⟩)
                 (f2 ⟨(j1.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (p + a + 2) ⊑ G := by
  let xs : Fin (p + a + 2) → V := fun t =>
    if ht : t.val ≤ p then
      f1 ⟨(i1.val + t.val) % K, Nat.mod_lt _ (by omega)⟩
    else
      f2 ⟨(j1.val + (p + a + 1 - t.val)) % L, Nat.mod_lt _ (by omega)⟩
  refine copy_cycleGraph_of_fn (by omega) xs ?_ ?_
  · intro t1 t2 hEq
    dsimp only [xs] at hEq
    split_ifs at hEq with c1 c2
    · have hmod : (i1.val + t1.val) % K = (i1.val + t2.val) % K := congrArg Fin.val (f1.injective hEq)
      exact Fin.ext (mod_add_cancel i1.isLt (by omega) (by omega) hmod)
    · exact False.elim ((Set.disjoint_left.mp hdisj) ⟨_, rfl⟩ ⟨_, hEq.symm⟩)
    · exact False.elim ((Set.disjoint_left.mp hdisj) ⟨_, hEq.symm⟩ ⟨_, rfl⟩)
    · have hmod : (j1.val + (p + a + 1 - t1.val)) % L = (j1.val + (p + a + 1 - t2.val)) % L :=
        congrArg Fin.val (f2.injective hEq)
      have hu := mod_add_cancel j1.isLt (by omega) (by omega) hmod
      exact Fin.ext (by omega)
  · intro t
    dsimp only [xs]
    by_cases ht1 : t.val < p
    · have c1 : t.val ≤ p := by omega
      have hmod : (t.val + 1) % (p + a + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      have c2 : (t.val + 1) % (p + a + 2) ≤ p := by omega
      rw [dif_pos c1, dif_pos c2]
      have hstep := copy_adj_step hK f1 ⟨(i1.val + t.val) % K, Nat.mod_lt _ (by omega)⟩
      have heq : (⟨((i1.val + t.val) % K + 1) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) =
          ⟨(i1.val + (t.val + 1) % (p + a + 2)) % K, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [hmod, mod_add_step_eq]
      rw [← heq]; exact hstep
    · by_cases ht2 : t.val = p
      · have c1 : t.val ≤ p := by omega
        have hmod : (t.val + 1) % (p + a + 2) = p + 1 := by rw [ht2]; exact Nat.mod_eq_of_lt (by omega)
        have c2 : ¬ ((t.val + 1) % (p + a + 2) ≤ p) := by omega
        rw [dif_pos c1, dif_neg c2]
        have heq1 : (⟨(i1.val + t.val) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) =
            ⟨(i1.val + p) % K, Nat.mod_lt _ (by omega)⟩ := by apply Fin.ext; simp [ht2]
        have heq2 : (⟨(j1.val + (p + a + 1 - (t.val + 1) % (p + a + 2))) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(j1.val + a) % L, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [hmod]; congr 1; omega
        rw [heq1, heq2]; exact he2
      · by_cases ht3 : t.val < p + a + 1
        · have c1 : ¬ (t.val ≤ p) := by omega
          have hmod : (t.val + 1) % (p + a + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          have c2 : ¬ ((t.val + 1) % (p + a + 2) ≤ p) := by omega
          rw [dif_neg c1, dif_neg c2]
          have hstep := copy_adj_step hL f2
            ⟨(j1.val + (p + a + 1 - (t.val + 1) % (p + a + 2))) % L, Nat.mod_lt _ (by omega)⟩
          have heq : (⟨(((j1.val + (p + a + 1 - (t.val + 1) % (p + a + 2))) % L) + 1) % L,
              Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(j1.val + (p + a + 1 - t.val)) % L, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp; rw [hmod, mod_add_step_eq]; congr 1; omega
          rw [← heq]; exact hstep.symm
        · have ht4 : t.val = p + a + 1 := by omega
          have c1 : ¬ (t.val ≤ p) := by omega
          have hmod : (t.val + 1) % (p + a + 2) = 0 := by rw [ht4]; exact Nat.mod_self _
          have c2 : (t.val + 1) % (p + a + 2) ≤ p := by omega
          rw [dif_neg c1, dif_pos c2]
          have heq1 : (⟨(j1.val + (p + a + 1 - t.val)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j1 := by
            apply Fin.ext; dsimp; rw [ht4, Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt j1.isLt]
          have heq2 : (⟨(i1.val + (t.val + 1) % (p + a + 2)) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = i1 := by
            apply Fin.ext; dsimp; rw [hmod, Nat.add_zero, Nat.mod_eq_of_lt i1.isLt]
          rw [heq1, heq2]; exact he1.symm

lemma cycle_of_two_cross_opp {V : Type*} {G : SimpleGraph V} {K L : ℕ}
    (hK : 3 ≤ K) (hL : 3 ≤ L)
    (f1 : Copy (cycleGraph K) G) (f2 : Copy (cycleGraph L) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (i1 : Fin K) (j1 : Fin L) {p a : ℕ}
    (hp1 : 1 ≤ p) (hpK : p < K) (ha1 : 1 ≤ a) (haL : a < L)
    (he1 : G.Adj (f1 i1) (f2 ⟨(j1.val + a) % L, Nat.mod_lt _ (by omega)⟩))
    (he2 : G.Adj (f1 ⟨(i1.val + p) % K, Nat.mod_lt _ (by omega)⟩) (f2 j1)) :
    cycleGraph (p + a + 2) ⊑ G := by
  let xs : Fin (p + a + 2) → V := fun t =>
    if ht : t.val ≤ p then
      f1 ⟨(i1.val + t.val) % K, Nat.mod_lt _ (by omega)⟩
    else
      f2 ⟨(j1.val + (t.val - (p + 1))) % L, Nat.mod_lt _ (by omega)⟩
  refine copy_cycleGraph_of_fn (by omega) xs ?_ ?_
  · intro t1 t2 hEq
    dsimp only [xs] at hEq
    split_ifs at hEq with c1 c2
    · have hmod : (i1.val + t1.val) % K = (i1.val + t2.val) % K := congrArg Fin.val (f1.injective hEq)
      exact Fin.ext (mod_add_cancel i1.isLt (by omega) (by omega) hmod)
    · exact False.elim ((Set.disjoint_left.mp hdisj) ⟨_, rfl⟩ ⟨_, hEq.symm⟩)
    · exact False.elim ((Set.disjoint_left.mp hdisj) ⟨_, hEq.symm⟩ ⟨_, rfl⟩)
    · have hmod : (j1.val + (t1.val - (p + 1))) % L = (j1.val + (t2.val - (p + 1))) % L :=
        congrArg Fin.val (f2.injective hEq)
      have hu := mod_add_cancel j1.isLt (by omega) (by omega) hmod
      exact Fin.ext (by omega)
  · intro t
    dsimp only [xs]
    by_cases ht1 : t.val < p
    · have c1 : t.val ≤ p := by omega
      have hmod : (t.val + 1) % (p + a + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      have c2 : (t.val + 1) % (p + a + 2) ≤ p := by omega
      rw [dif_pos c1, dif_pos c2]
      have hstep := copy_adj_step hK f1 ⟨(i1.val + t.val) % K, Nat.mod_lt _ (by omega)⟩
      have heq : (⟨((i1.val + t.val) % K + 1) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) =
          ⟨(i1.val + (t.val + 1) % (p + a + 2)) % K, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [hmod, mod_add_step_eq]
      rw [← heq]; exact hstep
    · by_cases ht2 : t.val = p
      · have c1 : t.val ≤ p := by omega
        have hmod : (t.val + 1) % (p + a + 2) = p + 1 := by rw [ht2]; exact Nat.mod_eq_of_lt (by omega)
        have c2 : ¬ ((t.val + 1) % (p + a + 2) ≤ p) := by omega
        rw [dif_pos c1, dif_neg c2]
        have heq1 : (⟨(i1.val + t.val) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) =
            ⟨(i1.val + p) % K, Nat.mod_lt _ (by omega)⟩ := by apply Fin.ext; simp [ht2]
        have heq2 : (⟨(j1.val + ((t.val + 1) % (p + a + 2) - (p + 1))) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j1 := by
          apply Fin.ext; dsimp; rw [hmod, Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt j1.isLt]
        rw [heq1, heq2]; exact he2
      · by_cases ht3 : t.val < p + a + 1
        · have c1 : ¬ (t.val ≤ p) := by omega
          have hmod : (t.val + 1) % (p + a + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          have c2 : ¬ ((t.val + 1) % (p + a + 2) ≤ p) := by omega
          rw [dif_neg c1, dif_neg c2]
          have hstep := copy_adj_step hL f2
            ⟨(j1.val + (t.val - (p + 1))) % L, Nat.mod_lt _ (by omega)⟩
          have heq : (⟨(((j1.val + (t.val - (p + 1))) % L) + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(j1.val + ((t.val + 1) % (p + a + 2) - (p + 1))) % L, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp; rw [hmod, mod_add_step_eq]; congr 1; omega
          rw [← heq]; exact hstep
        · have ht4 : t.val = p + a + 1 := by omega
          have c1 : ¬ (t.val ≤ p) := by omega
          have hmod : (t.val + 1) % (p + a + 2) = 0 := by rw [ht4]; exact Nat.mod_self _
          have c2 : (t.val + 1) % (p + a + 2) ≤ p := by omega
          rw [dif_neg c1, dif_pos c2]
          have heq1 : (⟨(j1.val + (t.val - (p + 1))) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(j1.val + a) % L, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp; rw [ht4]; congr 1; omega
          have heq2 : (⟨(i1.val + (t.val + 1) % (p + a + 2)) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = i1 := by
            apply Fin.ext; dsimp; rw [hmod, Nat.add_zero, Nat.mod_eq_of_lt i1.isLt]
          rw [heq1, heq2]; exact he1.symm

/-! ### Section 2: Master 2-Edge Cross-Cycle Conflict Predicate & Cayley Clique Engine -/

def crossConflict (K L c di dj : ℕ) : Bool :=
  if di == 0 && dj == 0 then false
  else if di == 0 then (dj + 2 == c) || (L - dj + 2 == c)
  else if dj == 0 then (di + 2 == c) || (K - di + 2 == c)
  else (di + dj + 2 == c) || (di + (L - dj) + 2 == c) ||
       ((K - di) + dj + 2 == c) || ((K - di) + (L - dj) + 2 == c)

lemma cycle_of_crossConflict {V : Type*} {G : SimpleGraph V} {K L c : ℕ}
    (hK : 3 ≤ K) (hL : 3 ≤ L)
    (f1 : Copy (cycleGraph K) G) (f2 : Copy (cycleGraph L) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (i1 i2 : Fin K) (j1 j2 : Fin L)
    (he1 : G.Adj (f1 i1) (f2 j1)) (he2 : G.Adj (f1 i2) (f2 j2))
    (hconf : crossConflict K L c ((i2.val + K - i1.val) % K) ((j2.val + L - j1.val) % L) = true) :
    cycleGraph c ⊑ G := by
  set di := (i2.val + K - i1.val) % K
  set dj := (j2.val + L - j1.val) % L
  have hdi_lt : di < K := Nat.mod_lt _ (by omega)
  have hdj_lt : dj < L := Nat.mod_lt _ (by omega)
  have hi2 : (⟨(i1.val + di) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = i2 := by
    apply Fin.ext; dsimp [di]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : i1.val + (i2.val + K - i1.val) = i2.val + K := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i2.isLt]
  have hj2 : (⟨(j1.val + dj) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j2 := by
    apply Fin.ext; dsimp [dj]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : j1.val + (j2.val + L - j1.val) = j2.val + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j2.isLt]
  unfold crossConflict at hconf
  by_cases h0 : di = 0 ∧ dj = 0
  · simp [h0.1, h0.2] at hconf
  · have hnot0 : (di == 0 && dj == 0) = false := by simp; intro a b; exact h0 ⟨a, b⟩
    simp only [hnot0, Bool.false_eq_true, ↓reduceIte] at hconf
    by_cases hdi0 : di = 0
    · have hdj_pos : 1 ≤ dj := by omega
      have hi_eq : i1 = i2 := by
        rw [← hi2]; apply Fin.ext; simp [hdi0, Nat.mod_eq_of_lt i1.isLt]
      have hnv : f1 i1 ∉ Set.range f2 := Set.disjoint_left.mp hdisj ⟨i1, rfl⟩
      have he2' : G.Adj (f1 i1) (f2 ⟨(j1.val + dj) % L, Nat.mod_lt _ (by omega)⟩) := by
        rw [hi_eq, hj2]; exact he2
      simp [hdi0] at hconf
      rcases hconf with rfl | rfl
      · exact cycle_of_ext_cw hL f2 hnv j1 hdj_pos hdj_lt he1 he2'
      · exact cycle_of_ext_ccw hL f2 hnv j1 hdj_pos hdj_lt he1 he2'
    · have hdiF : (di == 0) = false := beq_false_of_ne hdi0
      simp only [hdiF, Bool.false_eq_true, ↓reduceIte] at hconf
      have hdi_pos : 1 ≤ di := by omega
      by_cases hdj0 : dj = 0
      · have hj_eq : j1 = j2 := by
          rw [← hj2]; apply Fin.ext; simp [hdj0, Nat.mod_eq_of_lt j1.isLt]
        have hnv : f2 j1 ∉ Set.range f1 := Set.disjoint_right.mp hdisj ⟨j1, rfl⟩
        have he2' : G.Adj (f2 j1) (f1 ⟨(i1.val + di) % K, Nat.mod_lt _ (by omega)⟩) := by
          rw [hj_eq, hi2]; exact he2.symm
        simp [hdj0] at hconf
        rcases hconf with rfl | rfl
        · exact cycle_of_ext_cw hK f1 hnv i1 hdi_pos hdi_lt he1.symm he2'
        · exact cycle_of_ext_ccw hK f1 hnv i1 hdi_pos hdi_lt he1.symm he2'
      · have hdj_pos : 1 ≤ dj := by omega
        simp [hdj0] at hconf
        have he2_eq : G.Adj (f1 ⟨(i1.val + di) % K, Nat.mod_lt _ (by omega)⟩)
            (f2 ⟨(j1.val + dj) % L, Nat.mod_lt _ (by omega)⟩) := by
          rw [hi2, hj2]; exact he2
        have hi1_back : (⟨(i2.val + (K - di)) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = i1 := by
          apply Fin.ext; rw [← hi2]; dsimp
          rw [Nat.mod_add_mod]
          have : i1.val + di + (K - di) = i1.val + K := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i1.isLt]
        have hj1_back : (⟨(j2.val + (L - dj)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j1 := by
          apply Fin.ext; rw [← hj2]; dsimp
          rw [Nat.mod_add_mod]
          have : j1.val + dj + (L - dj) = j1.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j1.isLt]
        rcases hconf with ((rfl | rfl) | rfl) | rfl
        · exact cycle_of_two_cross_cw hK hL f1 f2 hdisj i1 j1 hdi_pos hdi_lt hdj_pos hdj_lt he1 he2_eq
        · have he1' : G.Adj (f1 i1) (f2 ⟨(j2.val + (L - dj)) % L, Nat.mod_lt _ (by omega)⟩) := by
            rw [hj1_back]; exact he1
          have he2' : G.Adj (f1 ⟨(i1.val + di) % K, Nat.mod_lt _ (by omega)⟩) (f2 j2) := by
            rw [hi2]; exact he2
          exact cycle_of_two_cross_opp hK hL f1 f2 hdisj i1 j2 hdi_pos hdi_lt (by omega) (by omega) he1' he2'
        · have he1' : G.Adj (f1 i2) (f2 ⟨(j1.val + dj) % L, Nat.mod_lt _ (by omega)⟩) := by
            rw [hj2]; exact he2
          have he2' : G.Adj (f1 ⟨(i2.val + (K - di)) % K, Nat.mod_lt _ (by omega)⟩) (f2 j1) := by
            rw [hi1_back]; exact he1
          exact cycle_of_two_cross_opp hK hL f1 f2 hdisj i2 j1 (by omega) (by omega) hdj_pos hdj_lt he1' he2'
        · have he2' : G.Adj (f1 ⟨(i2.val + (K - di)) % K, Nat.mod_lt _ (by omega)⟩)
              (f2 ⟨(j2.val + (L - dj)) % L, Nat.mod_lt _ (by omega)⟩) := by
            rw [hi1_back, hj1_back]; exact he1
          exact cycle_of_two_cross_cw hK hL f1 f2 hdisj i2 j2 (by omega) (by omega) (by omega) (by omega) he2 he2'

lemma cayley_clique_bound {V : Type*} {G : SimpleGraph V} {K L : ℕ}
    (hK : 3 ≤ K) (hL : 3 ≤ L)
    (f1 : Copy (cycleGraph K) G) (f2 : Copy (cycleGraph L) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (Cs : List ℕ) (hno : ∀ c ∈ Cs, ¬ (cycleGraph c ⊑ G))
    (Q : List (ℕ × ℕ))
    (hQ : ∀ idx1 : Fin Q.length, ∀ idx2 : Fin Q.length, idx1 ≠ idx2 →
      let p1 := Q.get idx1
      let p2 := Q.get idx2
      Cs.any (fun c => crossConflict K L c ((p2.1 + K - p1.1 % K) % K) ((p2.2 + L - p1.2 % L) % L)) = true) :
    Q.length * (Finset.univ.filter (fun p : Fin K × Fin L => G.Adj (f1 p.1) (f2 p.2))).card ≤ K * L := by
  let E := Finset.univ.filter (fun p : Fin K × Fin L => G.Adj (f1 p.1) (f2 p.2))
  have hAtMost1 : ∀ a : Fin K, ∀ b : Fin L,
      (Finset.univ.filter (fun idx : Fin Q.length =>
        let q := Q.get idx
        G.Adj (f1 ⟨(a.val + q.1) % K, Nat.mod_lt _ (by omega)⟩)
              (f2 ⟨(b.val + q.2) % L, Nat.mod_lt _ (by omega)⟩))).card ≤ 1 := by
    intro a b
    rw [Finset.card_le_one]
    intro idx1 h1 idx2 h2
    by_contra hne
    rw [Finset.mem_filter] at h1 h2
    have hconf := hQ idx1 idx2 hne
    rw [List.any_eq_true] at hconf
    rcases hconf with ⟨c, hcMem, hcTrue⟩
    set q1 := Q.get idx1
    set q2 := Q.get idx2
    set i1 : Fin K := ⟨(a.val + q1.1) % K, Nat.mod_lt _ (by omega)⟩
    set i2 : Fin K := ⟨(a.val + q2.1) % K, Nat.mod_lt _ (by omega)⟩
    set j1 : Fin L := ⟨(b.val + q1.2) % L, Nat.mod_lt _ (by omega)⟩
    set j2 : Fin L := ⟨(b.val + q2.2) % L, Nat.mod_lt _ (by omega)⟩
    have hdi : (i2.val + K - i1.val) % K = (q2.1 + K - q1.1 % K) % K :=
      mod_sub_shift_eq (by omega) a.val q2.1 q1.1
    have hdj : (j2.val + L - j1.val) % L = (q2.2 + L - q1.2 % L) % L :=
      mod_sub_shift_eq (by omega) b.val q2.2 q1.2
    rw [← hdi, ← hdj] at hcTrue
    exact hno c hcMem (cycle_of_crossConflict hK hL f1 f2 hdisj i1 i2 j1 j2 h1.2 h2.2 hcTrue)
  have hSumLe : ∑ p : Fin K × Fin L,
      (Finset.univ.filter (fun idx : Fin Q.length =>
        let q := Q.get idx
        G.Adj (f1 ⟨(p.1.val + q.1) % K, Nat.mod_lt _ (by omega)⟩)
              (f2 ⟨(p.2.val + q.2) % L, Nat.mod_lt _ (by omega)⟩))).card ≤ K * L := by
    calc ∑ p : Fin K × Fin L,
          (Finset.univ.filter (fun idx : Fin Q.length =>
            let q := Q.get idx
            G.Adj (f1 ⟨(p.1.val + q.1) % K, Nat.mod_lt _ (by omega)⟩)
                  (f2 ⟨(p.2.val + q.2) % L, Nat.mod_lt _ (by omega)⟩))).card
        ≤ ∑ _p : Fin K × Fin L, 1 := Finset.sum_le_sum (fun p _ => hAtMost1 p.1 p.2)
      _ = K * L := by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hEach : ∀ idx : Fin Q.length,
      ∑ p : Fin K × Fin L,
        (if G.Adj (f1 ⟨(p.1.val + (Q.get idx).1) % K, Nat.mod_lt _ (by omega)⟩)
                  (f2 ⟨(p.2.val + (Q.get idx).2) % L, Nat.mod_lt _ (by omega)⟩) then 1 else 0) =
      E.card := by
    intro idx
    let q := Q.get idx
    let eK : Fin K ≃ Fin K :=
      { toFun := fun a => ⟨(a.val + q.1) % K, Nat.mod_lt _ (by omega)⟩
        invFun := fun a => ⟨(a.val + K - q.1 % K) % K, Nat.mod_lt _ (by omega)⟩
        left_inv := fun a => by
          apply Fin.ext; dsimp
          have h1 : (a.val + q.1) % K + K - q.1 % K = ((0 + (a.val + q.1)) % K + K - (0 + q.1) % K) := by simp
          rw [h1, mod_sub_shift_eq (by omega : 0 < K)]
          have hqdiv : q.1 = K * (q.1 / K) + q.1 % K := (Nat.div_add_mod q.1 K).symm
          have hq : q.1 % K < K := Nat.mod_lt _ (by omega)
          have h3 : a.val + q.1 + K - q.1 % K = a.val + K * (q.1 / K) + K := by omega
          rw [h3, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
        right_inv := fun a => by
          apply Fin.ext; dsimp
          rw [Nat.mod_add_mod]
          have hqdiv : q.1 = K * (q.1 / K) + q.1 % K := (Nat.div_add_mod q.1 K).symm
          have hq : q.1 % K < K := Nat.mod_lt _ (by omega)
          have h3 : a.val + K - q.1 % K + q.1 = a.val + K * (q.1 / K) + K := by omega
          rw [h3, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt] }
    let eL : Fin L ≃ Fin L :=
      { toFun := fun b => ⟨(b.val + q.2) % L, Nat.mod_lt _ (by omega)⟩
        invFun := fun b => ⟨(b.val + L - q.2 % L) % L, Nat.mod_lt _ (by omega)⟩
        left_inv := fun b => by
          apply Fin.ext; dsimp
          have h1 : (b.val + q.2) % L + L - q.2 % L = ((0 + (b.val + q.2)) % L + L - (0 + q.2) % L) := by simp
          rw [h1, mod_sub_shift_eq (by omega : 0 < L)]
          have hqdiv : q.2 = L * (q.2 / L) + q.2 % L := (Nat.div_add_mod q.2 L).symm
          have hq : q.2 % L < L := Nat.mod_lt _ (by omega)
          have h3 : b.val + q.2 + L - q.2 % L = b.val + L * (q.2 / L) + L := by omega
          rw [h3, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
        right_inv := fun b => by
          apply Fin.ext; dsimp
          rw [Nat.mod_add_mod]
          have hqdiv : q.2 = L * (q.2 / L) + q.2 % L := (Nat.div_add_mod q.2 L).symm
          have hq : q.2 % L < L := Nat.mod_lt _ (by omega)
          have h3 : b.val + L - q.2 % L + q.2 = b.val + L * (q.2 / L) + L := by omega
          rw [h3, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt] }
    let eKL : Fin K × Fin L ≃ Fin K × Fin L := Equiv.prodCongr eK eL
    have hbi := Equiv.sum_comp eKL (fun p : Fin K × Fin L => if G.Adj (f1 p.1) (f2 p.2) then 1 else 0)
    rw [Finset.card_filter]
    exact hbi
  have hSwap : ∑ p : Fin K × Fin L,
      (Finset.univ.filter (fun idx : Fin Q.length =>
        let q := Q.get idx
        G.Adj (f1 ⟨(p.1.val + q.1) % K, Nat.mod_lt _ (by omega)⟩)
              (f2 ⟨(p.2.val + q.2) % L, Nat.mod_lt _ (by omega)⟩))).card =
      Q.length * E.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun idx _ => hEach idx)]
    simp [Finset.card_univ, Fintype.card_fin]
  rw [hSwap] at hSumLe
  exact hSumLe

/-! ### Section 3: All 13 Cayley Clique Cross-Edge Bounds -/

lemma cross_C11_C11 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 11) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 11 × Fin 11 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 30 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (2, 5), (5, 9), (7, 3)] (by decide)
  dsimp at h; omega

lemma cross_C11_C13 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 11) G) (f2 : Copy (cycleGraph 13) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 11 × Fin 13 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 35 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (2, 5), (4, 10), (6, 2)] (by decide)
  dsimp at h; omega

lemma cross_C13_C13 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 13) G) (f2 : Copy (cycleGraph 13) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 13 × Fin 13 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 33 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl; exact hno9; exact hno11)
    [(0, 0), (1, 6), (4, 10), (6, 2), (9, 8)] (by decide)
  dsimp at h; omega

lemma cross_C10_C11 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 10) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 10 × Fin 11 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 27 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (0, 4), (3, 0), (3, 4)] (by decide)
  dsimp at h; omega

lemma cross_C6_C11 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 6) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 6 × Fin 11 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 16 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (0, 4), (1, 2), (1, 6)] (by decide)
  dsimp at h; omega

lemma cross_C7_C11 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 7) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 7 × Fin 11 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 9 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (0, 4), (1, 5), (2, 6), (3, 7), (4, 8), (5, 2), (5, 9)] (by decide)
  dsimp at h; omega

lemma cross_C8_C11 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 8) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 8 × Fin 11 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 22 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (1, 5), (2, 10), (3, 4)] (by decide)
  dsimp at h; omega

lemma cross_C6_C13 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 6) G) (f2 : Copy (cycleGraph 13) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 6 × Fin 13 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 15 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl; exact hno9; exact hno11)
    [(0, 0), (0, 4), (1, 2), (1, 6), (2, 10)] (by decide)
  dsimp at h; omega

lemma cross_C7_C13 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 7) G) (f2 : Copy (cycleGraph 13) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 7 × Fin 13 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 8 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl; exact hno9; exact hno11)
    [(0, 0), (0, 4), (1, 1), (1, 7), (2, 2), (2, 8), (3, 9), (4, 10), (5, 11), (6, 5), (6, 12)] (by decide)
  dsimp at h; omega

lemma cross_C8_C13 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 8) G) (f2 : Copy (cycleGraph 13) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 8 × Fin 13 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 26 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl; exact hno9; exact hno11)
    [(0, 0), (0, 4), (1, 2), (1, 6)] (by decide)
  dsimp at h; omega

lemma cross_C6_C15 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 6) G) (f2 : Copy (cycleGraph 15) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) (hno13 : ¬ (cycleGraph 13 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 6 × Fin 15 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 15 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11, 13]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl | rfl; exact hno9; exact hno11; exact hno13)
    [(0, 0), (0, 4), (0, 8), (1, 2), (1, 6), (1, 10)] (by decide)
  dsimp at h; omega

lemma cross_C7_C15 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 7) G) (f2 : Copy (cycleGraph 15) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) (hno13 : ¬ (cycleGraph 13 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 7 × Fin 15 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 8 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11, 13]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl | rfl; exact hno9; exact hno11; exact hno13)
    [(0, 0), (0, 4), (0, 8), (1, 1), (1, 5), (1, 9), (2, 2), (2, 6), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14)]
    (by decide)
  dsimp at h; omega

lemma cross_C8_C15 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 8) G) (f2 : Copy (cycleGraph 15) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) (hno13 : ¬ (cycleGraph 13 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 8 × Fin 15 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 20 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11, 13]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl | rfl; exact hno9; exact hno11; exact hno13)
    [(0, 0), (0, 4), (0, 8), (1, 0), (1, 4), (1, 8)] (by decide)
  dsimp at h; omega

end N9Cyclic

/-!
# Extended Cyclic Bounds for `n = 9` (`R_3(C_9) <= 33`)

Builds on `CyclicN9` to prove:
1. Minimal odd cycle external degree bounds:
   - `ext_deg_min_ge15`: unified 3-clique proof (`{1, 5, L-3}`, `{2, L-2}`, `{3, L-5, L-1}`)
     proving `deg_O(v) <= 4` for ALL minimal odd cycles `L >= 15`.
   - `ext_deg_min_13`: `deg_O(v) <= 4` for minimal `L = 13`.
   - `ext_deg_min_ge13`: combined `deg_O(v) <= 4` for ALL minimal odd cycles `L >= 13`.
   - `ext_deg_C11_le_5`: `deg_O(v) <= 5` for `L = 11`.
-/

namespace N9Cyclic

open SimpleGraph Finset
open Classical

/-! ### Section 1: External Degree Bounds to Minimal Odd Cycles -/

/-- For any odd cycle `f` of length `L >= 11` with no odd cycles in `[9, L)` and any `v ∉ range f`,
no two neighbors of `v` on `f` have an odd arc of length in `[7, L - 4]` (nor even arc with odd
complement in `[7, L - 4]`). -/
lemma ext_no_odd_arc {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 11 ≤ L) (hOdd : Odd L)
    (f : Copy (cycleGraph L) G)
    (hmin : ∀ c : ℕ, 9 ≤ c → c < L → Odd c → ¬ (cycleGraph c ⊑ G))
    {v : V} (hv : v ∉ Set.range f) (i : Fin L) {a : ℕ} (ha1 : 1 ≤ a) (haL : a < L)
    (h1 : G.Adj v (f i)) (h2 : G.Adj v (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    (Odd a → a ≤ 5 ∨ a = L - 2) ∧ (Even a → L - a ≤ 5 ∨ a = 2) := by
  constructor
  · intro haOdd
    by_contra hnot
    push Not at hnot
    have ha7 : 7 ≤ a := by rcases haOdd with ⟨m, hm⟩; omega
    have hcOdd : Odd (a + 2) := by rcases haOdd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    have hcLt : a + 2 < L := by rcases hOdd with ⟨k, hk⟩; rcases haOdd with ⟨m, hm⟩; omega
    exact hmin (a + 2) (by omega) hcLt hcOdd (cycle_of_ext_cw (by omega) f hv i ha1 haL h1 h2)
  · intro haEven
    by_contra hnot
    push Not at hnot
    have hbOdd : Odd (L - a) := by
      rcases hOdd with ⟨k, hk⟩; rcases haEven with ⟨m, hm⟩; exact ⟨k - m, by omega⟩
    have hb7 : 7 ≤ L - a := by rcases hbOdd with ⟨m, hm⟩; omega
    have hcOdd : Odd (L - a + 2) := by rcases hbOdd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    have hcLt : L - a + 2 < L := by rcases haEven with ⟨m, hm⟩; omega
    exact hmin (L - a + 2) (by omega) hcLt hcOdd (cycle_of_ext_ccw (by omega) f hv i ha1 haL h1 h2)

/-- Unified 3-clique proof: for EVERY minimal odd cycle of length `L >= 15`, every external vertex
has at most `4` neighbors on `O`!
Shifting `x0 ∈ S` to `0`, every offset `t ∈ T` lies in `{0, 1, 2, 3, 5, L-5, L-3, L-2, L-1}`,
which partitions into `{0}`, `K1 = {1, 5, L-3}`, `K2 = {2, L-2}`, `K3 = {3, L-5, L-1}`
(each clique has pairwise even differences in `{4, 8}`, giving forbidden odd cycles `L - 2` or `L - 6`). -/
lemma ext_deg_min_ge15 {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 15 ≤ L) (hOdd : Odd L)
    (f : Copy (cycleGraph L) G)
    (hmin : ∀ c : ℕ, 9 ≤ c → c < L → Odd c → ¬ (cycleGraph c ⊑ G))
    {v : V} (hv : v ∉ Set.range f) :
    (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card ≤ 4 := by
  set S := Finset.univ.filter (fun i : Fin L => G.Adj v (f i))
  by_cases hEmpty : S.Nonempty
  · obtain ⟨x0, hx0⟩ := hEmpty
    have hx0_adj : G.Adj v (f x0) := (Finset.mem_filter.mp hx0).2
    let shift : Fin L → Fin L := fun i => ⟨(i.val + L - x0.val) % L, Nat.mod_lt _ (by omega)⟩
    have hshift_inj : Function.Injective shift := by
      intro i1 i2 hEq
      have hmod : (i1.val + L - x0.val) % L = (i2.val + L - x0.val) % L := congrArg Fin.val hEq
      have h1 : (L - x0.val + i1.val) % L = (L - x0.val + i2.val) % L := by
        have e1 : L - x0.val + i1.val = i1.val + L - x0.val := by omega
        have e2 : L - x0.val + i2.val = i2.val + L - x0.val := by omega
        rw [e1, e2]; exact hmod
      by_cases hx0z : x0.val = 0
      · rw [hx0z, Nat.sub_zero, Nat.add_mod_left, Nat.add_mod_left,
            Nat.mod_eq_of_lt i1.isLt, Nat.mod_eq_of_lt i2.isLt] at h1
        exact Fin.ext h1
      · exact Fin.ext (mod_add_cancel (by omega : L - x0.val < L) i1.isLt i2.isLt h1)
    let T := S.image shift
    have hcard : T.card = S.card := Finset.card_image_of_injective S hshift_inj
    have hT_adj : ∀ t ∈ T, G.Adj v (f ⟨(x0.val + t.val) % L, Nat.mod_lt _ (by omega)⟩) := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      have heq : (⟨(x0.val + (i.val + L - x0.val) % L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
        apply Fin.ext; dsimp
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : x0.val + (i.val + L - x0.val) = i.val + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rw [heq]; exact (Finset.mem_filter.mp hi).2
    have hT_mem : ∀ t ∈ T,
        t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 5 ∨
        t.val = L - 5 ∨ t.val = L - 3 ∨ t.val = L - 2 ∨ t.val = L - 1 := by
      intro t ht
      by_cases ht0 : t.val = 0
      · left; exact ht0
      · right
        have hres := ext_no_odd_arc (by omega) hOdd f hmin hv x0 (by omega) t.isLt hx0_adj (hT_adj t ht)
        rcases Nat.even_or_odd t.val with hEv | hOd
        · rcases hres.2 hEv with hle | heq
          · rcases hEv with ⟨m, hm⟩; rcases hOdd with ⟨k, hk⟩; omega
          · omega
        · rcases hres.1 hOd with hle | heq
          · rcases hOd with ⟨m, hm⟩; omega
          · omega
    -- No two elements of T can be at clockwise distance 4 or 8 (giving forbidden odd cycles L-2 or L-6):
    have hNoDist48 : ∀ t1 ∈ T, ∀ t2 ∈ T,
        (t2.val + L - t1.val) % L ≠ 4 ∧ (t2.val + L - t1.val) % L ≠ 8 := by
      intro t1 ht1 t2 ht2
      set d := (t2.val + L - t1.val) % L
      have hadj1 := hT_adj t1 ht1
      have hadj2 := hT_adj t2 ht2
      have hidx : (⟨((x0.val + t1.val) % L + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(x0.val + t2.val) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [d]; rw [Nat.mod_add_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : x0.val + t1.val + (t2.val + L - t1.val) = x0.val + t2.val + L := by omega
        rw [this, Nat.add_mod_right]
      have hadj2' : G.Adj v (f ⟨((x0.val + t1.val) % L + d) % L, Nat.mod_lt _ (by omega)⟩) := by
        rw [hidx]; exact hadj2
      constructor
      · intro hd4
        have hres := (ext_no_odd_arc (by omega) hOdd f hmin hv
          ⟨(x0.val + t1.val) % L, Nat.mod_lt _ (by omega)⟩ (by omega) (by omega) hadj1 hadj2').2 ⟨2, by omega⟩
        omega
      · intro hd8
        have hres := (ext_no_odd_arc (by omega) hOdd f hmin hv
          ⟨(x0.val + t1.val) % L, Nat.mod_lt _ (by omega)⟩ (by omega) (by omega) hadj1 hadj2').2 ⟨4, by omega⟩
        omega
    let p0 : Fin L := ⟨0, by omega⟩
    let K1 : Finset (Fin L) := T.filter (fun t => t.val = 1 ∨ t.val = 5 ∨ t.val = L - 3)
    let K2 : Finset (Fin L) := T.filter (fun t => t.val = 2 ∨ t.val = L - 2)
    let K3 : Finset (Fin L) := T.filter (fun t => t.val = 3 ∨ t.val = L - 5 ∨ t.val = L - 1)
    have hTsub : T ⊆ ({p0} : Finset (Fin L)) ∪ K1 ∪ K2 ∪ K3 := by
      intro t ht
      rcases hT_mem t ht with h | h | h | h | h | h | h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_singleton.mpr (Fin.ext h))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ht, Or.inl h⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ht, Or.inl h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ht, Or.inr (Or.inl h)⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr (Or.inl h)⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ht, Or.inr (Or.inr h)⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ht, Or.inr h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr (Or.inr h)⟩)
    have hK1 : K1.card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb
      have haT := (Finset.mem_filter.mp ha).1
      have hbT := (Finset.mem_filter.mp hb).1
      have h1 := hNoDist48 a haT b hbT
      have h2 := hNoDist48 b hbT a haT
      rcases (Finset.mem_filter.mp ha).2 with ha' | ha' | ha' <;>
        rcases (Finset.mem_filter.mp hb).2 with hb' | hb' | hb'
      · exact Fin.ext (by omega)
      · exfalso; apply h1.1; rw [ha', hb']; rw [(by omega : 5 + L - 1 = 4 + L), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h2.1; rw [ha', hb']; rw [(by omega : 1 + L - (L - 3) = 4), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h2.1; rw [ha', hb']; rw [(by omega : 5 + L - 1 = 4 + L), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Fin.ext (by omega)
      · exfalso; apply h2.2; rw [ha', hb']; rw [(by omega : 5 + L - (L - 3) = 8), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h1.1; rw [ha', hb']; rw [(by omega : 1 + L - (L - 3) = 4), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h1.2; rw [ha', hb']; rw [(by omega : 5 + L - (L - 3) = 8), Nat.mod_eq_of_lt (by omega)]
      · exact Fin.ext (by omega)
    have hK2 : K2.card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb
      have haT := (Finset.mem_filter.mp ha).1
      have hbT := (Finset.mem_filter.mp hb).1
      have h1 := hNoDist48 a haT b hbT
      have h2 := hNoDist48 b hbT a haT
      rcases (Finset.mem_filter.mp ha).2 with ha' | ha' <;>
        rcases (Finset.mem_filter.mp hb).2 with hb' | hb'
      · exact Fin.ext (by omega)
      · exfalso; apply h2.1; rw [ha', hb']; rw [(by omega : 2 + L - (L - 2) = 4), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h1.1; rw [ha', hb']; rw [(by omega : 2 + L - (L - 2) = 4), Nat.mod_eq_of_lt (by omega)]
      · exact Fin.ext (by omega)
    have hK3 : K3.card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb
      have haT := (Finset.mem_filter.mp ha).1
      have hbT := (Finset.mem_filter.mp hb).1
      have h1 := hNoDist48 a haT b hbT
      have h2 := hNoDist48 b hbT a haT
      rcases (Finset.mem_filter.mp ha).2 with ha' | ha' | ha' <;>
        rcases (Finset.mem_filter.mp hb).2 with hb' | hb' | hb'
      · exact Fin.ext (by omega)
      · exfalso; apply h2.2; rw [ha', hb']; rw [(by omega : 3 + L - (L - 5) = 8), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h2.1; rw [ha', hb']; rw [(by omega : 3 + L - (L - 1) = 4), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h1.2; rw [ha', hb']; rw [(by omega : 3 + L - (L - 5) = 8), Nat.mod_eq_of_lt (by omega)]
      · exact Fin.ext (by omega)
      · exfalso; apply h1.1; rw [ha', hb']; rw [(by omega : L - 1 + L - (L - 5) = 4 + L), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h1.1; rw [ha', hb']; rw [(by omega : 3 + L - (L - 1) = 4), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h2.1; rw [ha', hb']; rw [(by omega : L - 1 + L - (L - 5) = 4 + L), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Fin.ext (by omega)
    have hTle : T.card ≤ 1 + K1.card + K2.card + K3.card := by
      calc T.card ≤ (({p0} : Finset (Fin L)) ∪ K1 ∪ K2 ∪ K3).card := Finset.card_le_card hTsub
        _ ≤ (({p0} : Finset (Fin L)) ∪ K1 ∪ K2).card + K3.card := Finset.card_union_le _ _
        _ ≤ (({p0} : Finset (Fin L)) ∪ K1).card + K2.card + K3.card := by linarith [Finset.card_union_le ({p0} ∪ K1) K2]
        _ ≤ ({p0} : Finset (Fin L)).card + K1.card + K2.card + K3.card := by linarith [Finset.card_union_le {p0} K1]
        _ = 1 + K1.card + K2.card + K3.card := by simp
    omega
  · have h0 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hEmpty)
    omega

/-- `L = 13`: instant 4-case partition on `10 ∈ T, 11 ∈ T` (zero `fin_cases` timeouts!). -/
lemma ext_deg_min_13 {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 13) G)
    (hmin : ∀ c : ℕ, 9 ≤ c → c < 13 → Odd c → ¬ (cycleGraph c ⊑ G))
    {v : V} (hv : v ∉ Set.range f) :
    (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card ≤ 4 := by
  set S := Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))
  by_cases hEmpty : S.Nonempty
  · obtain ⟨x0, hx0⟩ := hEmpty
    let shift : Fin 13 → Fin 13 := fun i => ⟨(i.val + 13 - x0.val) % 13, Nat.mod_lt _ (by omega)⟩
    have hshift_inj : Function.Injective shift := by
      intro i1 i2 hEq
      have hmod : (i1.val + 13 - x0.val) % 13 = (i2.val + 13 - x0.val) % 13 := congrArg Fin.val hEq
      have h1 : (13 - x0.val + i1.val) % 13 = (13 - x0.val + i2.val) % 13 := by
        have e1 : 13 - x0.val + i1.val = i1.val + 13 - x0.val := by omega
        have e2 : 13 - x0.val + i2.val = i2.val + 13 - x0.val := by omega
        rw [e1, e2]; exact hmod
      by_cases hx0z : x0.val = 0
      · rw [hx0z, Nat.sub_zero, Nat.add_mod_left, Nat.add_mod_left,
            Nat.mod_eq_of_lt i1.isLt, Nat.mod_eq_of_lt i2.isLt] at h1
        exact Fin.ext h1
      · exact Fin.ext (mod_add_cancel (by omega : 13 - x0.val < 13) i1.isLt i2.isLt h1)
    let T := S.image shift
    have hcard : T.card = S.card := Finset.card_image_of_injective S hshift_inj
    have hT_adj : ∀ t ∈ T, G.Adj v (f ⟨(x0.val + t.val) % 13, Nat.mod_lt _ (by omega)⟩) := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      have heq : (⟨(x0.val + (i.val + 13 - x0.val) % 13) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) = i := by
        apply Fin.ext; dsimp
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : x0.val + (i.val + 13 - x0.val) = i.val + 13 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rw [heq]; exact (Finset.mem_filter.mp hi).2
    have hForb : ∀ t1 ∈ T, ∀ t2 ∈ T,
        let d := (t2.val + 13 - t1.val) % 13
        d ≠ 4 ∧ d ≠ 6 ∧ d ≠ 7 ∧ d ≠ 9 := by
      intro t1 ht1 t2 ht2
      set d := (t2.val + 13 - t1.val) % 13
      have hadj1 := hT_adj t1 ht1
      have hadj2 := hT_adj t2 ht2
      have hidx : (⟨((x0.val + t1.val) % 13 + d) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) =
          ⟨(x0.val + t2.val) % 13, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [d]; rw [Nat.mod_add_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : x0.val + t1.val + (t2.val + 13 - t1.val) = x0.val + t2.val + 13 := by omega
        rw [this, Nat.add_mod_right]
      have hadj2' : G.Adj v (f ⟨((x0.val + t1.val) % 13 + d) % 13, Nat.mod_lt _ (by omega)⟩) := by
        rw [hidx]; exact hadj2
      have h0 : ¬ (d = 4 ∨ d = 6 ∨ d = 7 ∨ d = 9) := by
        intro hbad
        have hres := ext_no_odd_arc (by omega) ⟨6, rfl⟩ f hmin hv
          ⟨(x0.val + t1.val) % 13, Nat.mod_lt _ (by omega)⟩ (by omega) (by omega) hadj1 hadj2'
        rcases hbad with h | h | h | h
        · have := hres.2 ⟨2, by omega⟩; omega
        · have := hres.2 ⟨3, by omega⟩; omega
        · have := hres.1 ⟨3, by omega⟩; omega
        · have := hres.1 ⟨4, by omega⟩; omega
      tauto
    have h0inT : (0 : Fin 13) ∈ T := by
      refine Finset.mem_image.mpr ⟨x0, hx0, ?_⟩
      apply Fin.ext; dsimp [shift]
      have : x0.val + 13 - x0.val = 13 := by omega
      rw [this]
    have hPair : ∀ a b : Fin 13, ((b.val + 13 - a.val) % 13 = 4 ∨ (b.val + 13 - a.val) % 13 = 6 ∨
        (b.val + 13 - a.val) % 13 = 7 ∨ (b.val + 13 - a.val) % 13 = 9) → (T.filter (fun t => t = a ∨ t = b)).card ≤ 1 := by
      intro a b hab
      rw [Finset.card_le_one]; intro x hx y hy
      have hxT := (Finset.mem_filter.mp hx).1
      have hyT := (Finset.mem_filter.mp hy).1
      have h1 := hForb x hxT y hyT
      have h2 := hForb y hyT x hxT
      rcases (Finset.mem_filter.mp hx).2 with rfl | rfl <;> rcases (Finset.mem_filter.mp hy).2 with rfl | rfl
      · rfl
      · exfalso; omega
      · exfalso; omega
      · rfl
    have hno4 : (4 : Fin 13) ∉ T := fun h => by have := hForb 0 h0inT 4 h; simp at this
    have hno6 : (6 : Fin 13) ∉ T := fun h => by have := hForb 0 h0inT 6 h; simp at this
    have hno7 : (7 : Fin 13) ∉ T := fun h => by have := hForb 0 h0inT 7 h; simp at this
    have hno9 : (9 : Fin 13) ∉ T := fun h => by have := hForb 0 h0inT 9 h; simp at this
    have hT_vals : ∀ t ∈ T, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 8 ∨ t = 10 ∨ t = 11 ∨ t = 12 := by
      intro t ht
      have hlt := t.isLt
      have h4 : t.val ≠ 4 := fun h => hno4 (by convert ht; exact Fin.ext h.symm)
      have h6 : t.val ≠ 6 := fun h => hno6 (by convert ht; exact Fin.ext h.symm)
      have h7 : t.val ≠ 7 := fun h => hno7 (by convert ht; exact Fin.ext h.symm)
      have h9 : t.val ≠ 9 := fun h => hno9 (by convert ht; exact Fin.ext h.symm)
      have : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 5 ∨
             t.val = 8 ∨ t.val = 10 ∨ t.val = 11 ∨ t.val = 12 := by omega
      rcases this with h | h | h | h | h | h | h | h | h <;> simp [Fin.ext_iff, h]
    by_cases h10 : (10 : Fin 13) ∈ T
    · have hno1 : (1 : Fin 13) ∉ T := fun h => by have := hForb 10 h10 1 h; simp at this
      have hno3 : (3 : Fin 13) ∉ T := fun h => by have := hForb 10 h10 3 h; simp at this
      by_cases h11 : (11 : Fin 13) ∈ T
      · have hno2 : (2 : Fin 13) ∉ T := fun h => by have := hForb 11 h11 2 h; simp at this
        have hno5 : (5 : Fin 13) ∉ T := fun h => by have := hForb 11 h11 5 h; simp at this
        have hsub : T ⊆ ({0, 10, 11} : Finset (Fin 13)) ∪ T.filter (fun t => t = 8 ∨ t = 12) := by
          intro t ht
          rcases hT_vals t ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp
          · exact False.elim (hno1 ht)
          · exact False.elim (hno2 ht)
          · exact False.elim (hno3 ht)
          · exact False.elim (hno5 ht)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩)
          · simp
          · simp
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩)
        have hp := hPair 8 12 (by decide)
        have h3 : ({0, 10, 11} : Finset (Fin 13)).card ≤ 3 := by decide
        have hle := Finset.card_le_card hsub
        have hu := Finset.card_union_le ({0, 10, 11} : Finset (Fin 13)) (T.filter (fun t => t = 8 ∨ t = 12))
        omega
      · have hsub : T ⊆ ({0, 10} : Finset (Fin 13)) ∪ T.filter (fun t => t = 2 ∨ t = 8) ∪ T.filter (fun t => t = 5 ∨ t = 12) := by
          intro t ht
          rcases hT_vals t ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp
          · exact False.elim (hno1 ht)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩))
          · exact False.elim (hno3 ht)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩))
          · simp
          · exact False.elim (h11 ht)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩)
        have hp1 := hPair 2 8 (by decide)
        have hp2 := hPair 5 12 (by decide)
        have h2 : ({0, 10} : Finset (Fin 13)).card ≤ 2 := by decide
        have hle := Finset.card_le_card hsub
        have hu1 := Finset.card_union_le (({0, 10} : Finset (Fin 13)) ∪ T.filter (fun t => t = 2 ∨ t = 8)) (T.filter (fun t => t = 5 ∨ t = 12))
        have hu2 := Finset.card_union_le ({0, 10} : Finset (Fin 13)) (T.filter (fun t => t = 2 ∨ t = 8))
        omega
    · by_cases h11 : (11 : Fin 13) ∈ T
      · have hno2 : (2 : Fin 13) ∉ T := fun h => by have := hForb 11 h11 2 h; simp at this
        have hno5 : (5 : Fin 13) ∉ T := fun h => by have := hForb 11 h11 5 h; simp at this
        have hsub : T ⊆ ({0, 11} : Finset (Fin 13)) ∪ T.filter (fun t => t = 1 ∨ t = 8) ∪ T.filter (fun t => t = 3 ∨ t = 12) := by
          intro t ht
          rcases hT_vals t ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩))
          · exact False.elim (hno2 ht)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩)
          · exact False.elim (hno5 ht)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩))
          · exact False.elim (h10 ht)
          · simp
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩)
        have hp1 := hPair 1 8 (by decide)
        have hp2 := hPair 3 12 (by decide)
        have h2 : ({0, 11} : Finset (Fin 13)).card ≤ 2 := by decide
        have hle := Finset.card_le_card hsub
        have hu1 := Finset.card_union_le (({0, 11} : Finset (Fin 13)) ∪ T.filter (fun t => t = 1 ∨ t = 8)) (T.filter (fun t => t = 3 ∨ t = 12))
        have hu2 := Finset.card_union_le ({0, 11} : Finset (Fin 13)) (T.filter (fun t => t = 1 ∨ t = 8))
        omega
      · have hsub : T ⊆ ({0} : Finset (Fin 13)) ∪ T.filter (fun t => t = 1 ∨ t = 5) ∪
            T.filter (fun t => t = 2 ∨ t = 8) ∪ T.filter (fun t => t = 3 ∨ t = 12) := by
          intro t ht
          rcases hT_vals t ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩))
          · exact False.elim (h10 ht)
          · exact False.elim (h11 ht)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩)
        have hp1 := hPair 1 5 (by decide)
        have hp2 := hPair 2 8 (by decide)
        have hp3 := hPair 3 12 (by decide)
        have hle := Finset.card_le_card hsub
        have hu1 := Finset.card_union_le (({0} : Finset (Fin 13)) ∪ T.filter (fun t => t = 1 ∨ t = 5) ∪ T.filter (fun t => t = 2 ∨ t = 8)) (T.filter (fun t => t = 3 ∨ t = 12))
        have hu2 := Finset.card_union_le (({0} : Finset (Fin 13)) ∪ T.filter (fun t => t = 1 ∨ t = 5)) (T.filter (fun t => t = 2 ∨ t = 8))
        have hu3 := Finset.card_union_le ({0} : Finset (Fin 13)) (T.filter (fun t => t = 1 ∨ t = 5))
        simp only [Finset.card_singleton] at hu3
        omega
  · have h0 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hEmpty)
    omega

/-- Unified minimal odd cycle external degree bound: `deg_O(v) <= 4` for ALL `L >= 13`. -/
lemma ext_deg_min_ge13 {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 13 ≤ L) (hOdd : Odd L)
    (f : Copy (cycleGraph L) G)
    (hmin : ∀ c : ℕ, 9 ≤ c → c < L → Odd c → ¬ (cycleGraph c ⊑ G))
    {v : V} (hv : v ∉ Set.range f) :
    (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card ≤ 4 := by
  by_cases h13 : L = 13
  · subst h13; exact ext_deg_min_13 f hmin hv
  · have h15 : 15 ≤ L := by rcases hOdd with ⟨k, hk⟩; omega
    exact ext_deg_min_ge15 h15 hOdd f hmin hv

/-- On `C_11`, every external vertex `v ∉ range f` has at most `5` neighbors. -/
lemma ext_deg_C11_le_5 {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 11) G) (hno9 : ¬ (cycleGraph 9 ⊑ G))
    {v : V} (hv : v ∉ Set.range f) :
    (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ 5 := by
  set S := Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))
  have hPair : ∀ i : Fin 11,
      (if i ∈ S then 1 else 0) + (if (⟨(i.val + 4) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S then 1 else 0) ≤ 1 := by
    intro i
    by_cases h1 : i ∈ S
    · by_cases h2 : (⟨(i.val + 4) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S
      · exfalso
        exact hno9 (cycle_of_ext_ccw (by omega) f hv i (by omega) (by omega)
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
      · simp [h1, h2]
    · simp [h1]; split_ifs <;> omega
  have hSum : ∑ i : Fin 11,
      ((if i ∈ S then 1 else 0) + (if (⟨(i.val + 4) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S then 1 else 0)) ≤ 11 := by
    calc _ ≤ ∑ _i : Fin 11, 1 := Finset.sum_le_sum (fun i _ => hPair i)
      _ = 11 := by simp
  rw [Finset.sum_add_distrib] at hSum
  let e4 : Fin 11 ≃ Fin 11 :=
    { toFun := fun i => ⟨(i.val + 4) % 11, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + 7) % 11, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp; rw [Nat.mod_add_mod]
        have h : i.val + 4 + 7 = i.val + 11 := by omega
        rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun i => by
        apply Fin.ext; dsimp; rw [Nat.mod_add_mod]
        have h : i.val + 7 + 4 = i.val + 11 := by omega
        rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
  have hshift := Equiv.sum_comp e4 (fun i : Fin 11 => if i ∈ S then 1 else 0)
  have hS1 : (∑ i : Fin 11, if i ∈ S then 1 else 0) = S.card := by simp
  have hS2 : (∑ i : Fin 11, if (⟨(i.val + 4) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S then 1 else 0) = S.card := by
    rw [← hS1]; exact hshift
  omega

end N9Cyclic

/-!
# Intra-Cycle Edge Bounds for Minimal Odd Cycles at `n = 9`

Proves:
1. `cycle_of_two_chords_disjoint`: chords `(i, i+d)` and `(i+s, i+s+d)` (`2 <= d <= s`, `s + d <= L`)
   produce a cycle of length `L - 2*d + 2`.
2. `cycle_of_two_chords_crossing`: chords `(i, i+d)` and `(i+s, i+s+d)` (`2 <= s < d`, `s + d < L`)
   produce a cycle of length `L - 2*s + 2`.
3. `intra_O_min_ge13`: for every minimal odd cycle `O` of length `L >= 13`,
   `sum_i deg_O(f i) <= 2 * intraBound L` (`27` for `13`, `24` for `15`, `27` for `17`, `L + 6` for `L >= 19`).
4. `intra_O_min_11`: for every `C_9`-free `C_11`, `sum_i deg_O(f i) <= 38` (`e(O) <= 19`).
-/

namespace N9Cyclic

open SimpleGraph Finset
open Classical

/-! ### Section 1: Disjoint and Crossing Two-Chord Cycle Builders -/

lemma cycle_of_two_chords_disjoint {V : Type*} {G : SimpleGraph V} {L d s : ℕ}
    (hL : 5 ≤ L) (hd : 2 ≤ d) (hds : d ≤ s) (hsd : s + d ≤ L) (hm3 : 3 ≤ L - 2 * d + 2)
    (f : Copy (cycleGraph L) G) (i : Fin L)
    (h1 : G.Adj (f i) (f ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩))
    (h2 : G.Adj (f ⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩)
                (f ⟨(i.val + (s + d)) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (L - 2 * d + 2) ⊑ G := by
  let off : ℕ → ℕ := fun t =>
    if t = 0 then 0
    else if t ≤ s - d + 1 then d + (t - 1)
    else s + d + (t - (s - d + 2))
  have hoff_lt : ∀ t : Fin (L - 2 * d + 2), off t.val < L := by
    intro t; dsimp [off]; split_ifs <;> omega
  have hoff_inj : ∀ t1 t2 : Fin (L - 2 * d + 2), off t1.val = off t2.val → t1 = t2 := by
    intro t1 t2 hEq; apply Fin.ext; dsimp [off] at hEq
    split_ifs at hEq <;> omega
  let xs : Fin (L - 2 * d + 2) → V := fun t => f ⟨(i.val + off t.val) % L, Nat.mod_lt _ (by omega)⟩
  refine copy_cycleGraph_of_fn hm3 xs ?_ ?_
  · intro t1 t2 hEq
    have hmod : (i.val + off t1.val) % L = (i.val + off t2.val) % L := congrArg Fin.val (f.injective hEq)
    exact hoff_inj t1 t2 (mod_add_cancel i.isLt (hoff_lt t1) (hoff_lt t2) hmod)
  · intro t
    dsimp only [xs]
    by_cases ht0 : t.val = 0
    · have hmod : (t.val + 1) % (L - 2 * d + 2) = 1 := by rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
      have ho0 : off t.val = 0 := by simp [off, ht0]
      have ho1 : off ((t.val + 1) % (L - 2 * d + 2)) = d := by rw [hmod]; simp [off]
      rw [ho0, ho1]
      have heq0 : (⟨(i.val + 0) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
      rw [heq0]; exact h1
    · by_cases ht1 : t.val < s - d + 1
      · have hmod : (t.val + 1) % (L - 2 * d + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        have ho1 : off t.val = d + (t.val - 1) := by dsimp [off]; split_ifs <;> omega
        have ho2 : off ((t.val + 1) % (L - 2 * d + 2)) = d + t.val := by rw [hmod]; dsimp [off]; split_ifs <;> omega
        rw [ho1, ho2]
        have hstep := copy_adj_step (by omega) f ⟨(i.val + (d + (t.val - 1))) % L, Nat.mod_lt _ (by omega)⟩
        have heq : (⟨((i.val + (d + (t.val - 1))) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(i.val + (d + t.val)) % L, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [mod_add_step_eq]; congr 1; omega
        rw [← heq]; exact hstep
      · by_cases ht2 : t.val = s - d + 1
        · have ho1 : off t.val = s := by dsimp [off]; split_ifs <;> omega
          rw [ho1]
          by_cases hlast : s + d = L
          · have hmod : (t.val + 1) % (L - 2 * d + 2) = 0 := by
              have : t.val + 1 = L - 2 * d + 2 := by omega
              rw [this, Nat.mod_self]
            have ho2 : off ((t.val + 1) % (L - 2 * d + 2)) = 0 := by rw [hmod]; simp [off]
            rw [ho2]
            have heq2 : (⟨(i.val + (s + d)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(i.val + 0) % L, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; rw [hlast, Nat.add_mod_right]
            rw [← heq2]; exact h2
          · have hmod : (t.val + 1) % (L - 2 * d + 2) = s - d + 2 := by
              have : t.val + 1 = s - d + 2 := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            have ho2 : off ((t.val + 1) % (L - 2 * d + 2)) = s + d := by
              rw [hmod]; dsimp [off]; split_ifs <;> omega
            rw [ho2]; exact h2
        · by_cases ht3 : t.val < L - 2 * d + 1
          · have hmod : (t.val + 1) % (L - 2 * d + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
            have ho1 : off t.val = s + d + (t.val - (s - d + 2)) := by dsimp [off]; split_ifs <;> omega
            have ho2 : off ((t.val + 1) % (L - 2 * d + 2)) = s + d + (t.val - (s - d + 2)) + 1 := by
              rw [hmod]; dsimp [off]; split_ifs <;> omega
            rw [ho1, ho2]
            have hstep := copy_adj_step (by omega) f
              ⟨(i.val + (s + d + (t.val - (s - d + 2)))) % L, Nat.mod_lt _ (by omega)⟩
            have heq : (⟨((i.val + (s + d + (t.val - (s - d + 2)))) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(i.val + (s + d + (t.val - (s - d + 2)) + 1)) % L, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; rw [mod_add_step_eq]
            rw [← heq]; exact hstep
          · have ht4 : t.val = L - 2 * d + 1 := by omega
            have hmod : (t.val + 1) % (L - 2 * d + 2) = 0 := by
              have : t.val + 1 = L - 2 * d + 2 := by omega
              rw [this, Nat.mod_self]
            have ho1 : off t.val = L - 1 := by dsimp [off]; split_ifs <;> omega
            have ho2 : off ((t.val + 1) % (L - 2 * d + 2)) = 0 := by rw [hmod]; simp [off]
            rw [ho1, ho2]
            have hstep := copy_adj_step (by omega) f ⟨(i.val + (L - 1)) % L, Nat.mod_lt _ (by omega)⟩
            have heq : (⟨((i.val + (L - 1)) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(i.val + 0) % L, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; rw [mod_add_step_eq]
              have : i.val + (L - 1 + 1) = i.val + L := by omega
              rw [this, Nat.add_mod_right]
            rw [← heq]; exact hstep

lemma cycle_of_two_chords_crossing {V : Type*} {G : SimpleGraph V} {L d s : ℕ}
    (hL : 5 ≤ L) (hs : 2 ≤ s) (hsd : s < d) (hsdL : s + d < L) (hm3 : 3 ≤ L - 2 * s + 2)
    (f : Copy (cycleGraph L) G) (i : Fin L)
    (h1 : G.Adj (f i) (f ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩))
    (h2 : G.Adj (f ⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩)
                (f ⟨(i.val + (s + d)) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (L - 2 * s + 2) ⊑ G := by
  let off : ℕ → ℕ := fun t =>
    if t = 0 then 0
    else if t ≤ d - s + 1 then d - (t - 1)
    else s + d + (t - (d - s + 2))
  have hoff_lt : ∀ t : Fin (L - 2 * s + 2), off t.val < L := by
    intro t; dsimp [off]; split_ifs <;> omega
  have hoff_inj : ∀ t1 t2 : Fin (L - 2 * s + 2), off t1.val = off t2.val → t1 = t2 := by
    intro t1 t2 hEq; apply Fin.ext; dsimp [off] at hEq
    split_ifs at hEq <;> omega
  let xs : Fin (L - 2 * s + 2) → V := fun t => f ⟨(i.val + off t.val) % L, Nat.mod_lt _ (by omega)⟩
  refine copy_cycleGraph_of_fn hm3 xs ?_ ?_
  · intro t1 t2 hEq
    have hmod : (i.val + off t1.val) % L = (i.val + off t2.val) % L := congrArg Fin.val (f.injective hEq)
    exact hoff_inj t1 t2 (mod_add_cancel i.isLt (hoff_lt t1) (hoff_lt t2) hmod)
  · intro t
    dsimp only [xs]
    by_cases ht0 : t.val = 0
    · have hmod : (t.val + 1) % (L - 2 * s + 2) = 1 := by rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
      have ho0 : off t.val = 0 := by simp [off, ht0]
      have ho1 : off ((t.val + 1) % (L - 2 * s + 2)) = d := by rw [hmod]; simp [off]
      rw [ho0, ho1]
      have heq0 : (⟨(i.val + 0) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
      rw [heq0]; exact h1
    · by_cases ht1 : t.val < d - s + 1
      · have hmod : (t.val + 1) % (L - 2 * s + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        have ho1 : off t.val = d - (t.val - 1) := by dsimp [off]; split_ifs <;> omega
        have ho2 : off ((t.val + 1) % (L - 2 * s + 2)) = d - t.val := by rw [hmod]; dsimp [off]; split_ifs <;> omega
        rw [ho1, ho2]
        have hstep := copy_adj_step (by omega) f ⟨(i.val + (d - t.val)) % L, Nat.mod_lt _ (by omega)⟩
        have heq : (⟨((i.val + (d - t.val)) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(i.val + (d - (t.val - 1))) % L, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [mod_add_step_eq]; congr 1; omega
        rw [← heq]; exact hstep.symm
      · by_cases ht2 : t.val = d - s + 1
        · have ho1 : off t.val = s := by dsimp [off]; split_ifs <;> omega
          have hmod : (t.val + 1) % (L - 2 * s + 2) = d - s + 2 := by
            have : t.val + 1 = d - s + 2 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          have ho2 : off ((t.val + 1) % (L - 2 * s + 2)) = s + d := by
            rw [hmod]; dsimp [off]; split_ifs <;> omega
          rw [ho1, ho2]; exact h2
        · by_cases ht3 : t.val < L - 2 * s + 1
          · have hmod : (t.val + 1) % (L - 2 * s + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
            have ho1 : off t.val = s + d + (t.val - (d - s + 2)) := by dsimp [off]; split_ifs <;> omega
            have ho2 : off ((t.val + 1) % (L - 2 * s + 2)) = s + d + (t.val - (d - s + 2)) + 1 := by
              rw [hmod]; dsimp [off]; split_ifs <;> omega
            rw [ho1, ho2]
            have hstep := copy_adj_step (by omega) f
              ⟨(i.val + (s + d + (t.val - (d - s + 2)))) % L, Nat.mod_lt _ (by omega)⟩
            have heq : (⟨((i.val + (s + d + (t.val - (d - s + 2)))) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(i.val + (s + d + (t.val - (d - s + 2)) + 1)) % L, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; rw [mod_add_step_eq]
            rw [← heq]; exact hstep
          · have ht4 : t.val = L - 2 * s + 1 := by omega
            have hmod : (t.val + 1) % (L - 2 * s + 2) = 0 := by
              have : t.val + 1 = L - 2 * s + 2 := by omega
              rw [this, Nat.mod_self]
            have ho1 : off t.val = L - 1 := by dsimp [off]; split_ifs <;> omega
            have ho2 : off ((t.val + 1) % (L - 2 * s + 2)) = 0 := by rw [hmod]; simp [off]
            rw [ho1, ho2]
            have hstep := copy_adj_step (by omega) f ⟨(i.val + (L - 1)) % L, Nat.mod_lt _ (by omega)⟩
            have heq : (⟨((i.val + (L - 1)) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(i.val + 0) % L, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; rw [mod_add_step_eq]
              have : i.val + (L - 1 + 1) = i.val + L := by omega
              rw [this, Nat.add_mod_right]
            rw [← heq]; exact hstep

/-! ### Section 2: Counting Helpers on Cyclic Sets `S ⊆ Fin L` -/

/-- If `S ⊆ Fin L` (`L >= 5`) has no pair at cyclic distance in `[2, L - 2]`, then `|S| <= 2`. -/
lemma card_le_two_of_only_adj {L : ℕ} (hL : 5 ≤ L) (S : Finset (Fin L))
    (hforb : ∀ i ∈ S, ∀ s : ℕ, 2 ≤ s → s ≤ L - 2 →
      (⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ S) :
    S.card ≤ 2 := by
  by_cases hE : S.Nonempty
  · obtain ⟨i0, hi0⟩ := hE
    let p1 : Fin L := ⟨(i0.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    let pm : Fin L := ⟨(i0.val + (L - 1)) % L, Nat.mod_lt _ (by omega)⟩
    have hsub : S ⊆ {i0, p1, pm} := by
      intro x hx
      set s := (x.val + L - i0.val) % L
      have hs_lt : s < L := Nat.mod_lt _ (by omega)
      have hx_eq : x = ⟨(i0.val + s) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [s]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : i0.val + (x.val + L - i0.val) = x.val + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
      have hs_not : ¬ (2 ≤ s ∧ s ≤ L - 2) := by
        intro hbad
        exact hforb i0 hi0 s hbad.1 hbad.2 (hx_eq ▸ hx)
      have hcases : s = 0 ∨ s = 1 ∨ s = L - 1 := by omega
      rcases hcases with h0 | h1 | hm
      · exact Finset.mem_insert.mpr (Or.inl (by rw [hx_eq]; apply Fin.ext; simp [h0, Nat.mod_eq_of_lt i0.isLt]))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl (by rw [hx_eq]; apply Fin.ext; simp [p1, h1]))))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by rw [hx_eq]; apply Fin.ext; simp [pm, hm])))))
    -- Also p1 and pm are at distance 2 from each other (pm + 2 = p1), so they cannot BOTH be in S!
    have hnotBoth : ¬ (p1 ∈ S ∧ pm ∈ S) := by
      rintro ⟨hp1, hpm⟩
      have heq : (⟨(pm.val + 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = p1 := by
        apply Fin.ext; dsimp [p1, pm]; rw [Nat.mod_add_mod]
        have : i0.val + (L - 1) + 2 = i0.val + 1 + L := by omega
        rw [this, Nat.add_mod_right]
      exact hforb pm hpm 2 (by omega) (by omega) (heq ▸ hp1)
    by_cases hp1 : p1 ∈ S
    · have hpm : pm ∉ S := fun h => hnotBoth ⟨hp1, h⟩
      have hsub2 : S ⊆ {i0, p1} := by
        intro x hx; rcases Finset.mem_insert.mp (hsub hx) with rfl | hx1
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exact False.elim (hpm (Finset.mem_singleton.mp hx2 ▸ hx))
      exact le_trans (Finset.card_le_card hsub2) (by
        calc ({i0, p1} : Finset (Fin L)).card ≤ ({p1} : Finset (Fin L)).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp)
    · have hsub2 : S ⊆ {i0, pm} := by
        intro x hx; rcases Finset.mem_insert.mp (hsub hx) with rfl | hx1
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact False.elim (hp1 hx)
          · exact Finset.mem_insert_of_mem hx2
      exact le_trans (Finset.card_le_card hsub2) (by
        calc ({i0, pm} : Finset (Fin L)).card ≤ ({pm} : Finset (Fin L)).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hE]; simp

/-- Window double-counting on `Fin L`: if every `w`-window `{i, i+1, ..., i+w-1}` intersects `S`
in at most `b` elements, then `w * S.card <= b * L`. -/
lemma window_double_count {L w b : ℕ} (hL : 1 ≤ L) (S : Finset (Fin L))
    (hwin : ∀ i : Fin L,
      (Finset.univ.filter (fun k : Fin w =>
        (⟨(i.val + k.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S)).card ≤ b) :
    w * S.card ≤ b * L := by
  have hSumLe : ∑ i : Fin L,
      (Finset.univ.filter (fun k : Fin w =>
        (⟨(i.val + k.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S)).card ≤ b * L := by
    calc _ ≤ ∑ _i : Fin L, b := Finset.sum_le_sum (fun i _ => hwin i)
      _ = b * L := by simp [Nat.mul_comm]
  have hEach : ∀ k : Fin w,
      ∑ i : Fin L, (if (⟨(i.val + k.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S then 1 else 0) = S.card := by
    intro k
    let ek : Fin L ≃ Fin L :=
      { toFun := fun i => ⟨(i.val + k.val) % L, Nat.mod_lt _ (by omega)⟩
        invFun := fun i => ⟨(i.val + L - k.val % L) % L, Nat.mod_lt _ (by omega)⟩
        left_inv := fun i => by
          apply Fin.ext; dsimp
          have h1 : (i.val + k.val) % L + L - k.val % L = ((0 + (i.val + k.val)) % L + L - (0 + k.val) % L) := by simp
          rw [h1, mod_sub_shift_eq (by omega : 0 < L)]
          have hkdiv : k.val = L * (k.val / L) + k.val % L := (Nat.div_add_mod k.val L).symm
          have hk : k.val % L < L := Nat.mod_lt _ (by omega)
          have h3 : i.val + k.val + L - k.val % L = i.val + L * (k.val / L) + L := by omega
          rw [h3, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
        right_inv := fun i => by
          apply Fin.ext; dsimp
          rw [Nat.mod_add_mod]
          have hkdiv : k.val = L * (k.val / L) + k.val % L := (Nat.div_add_mod k.val L).symm
          have hk : k.val % L < L := Nat.mod_lt _ (by omega)
          have h3 : i.val + L - k.val % L + k.val = i.val + L * (k.val / L) + L := by omega
          rw [h3, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt] }
    have hbi := Equiv.sum_comp ek (fun i : Fin L => if i ∈ S then 1 else 0)
    simpa [ek] using hbi
  have hSwap : ∑ i : Fin L,
      (Finset.univ.filter (fun k : Fin w =>
        (⟨(i.val + k.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S)).card = w * S.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun k _ => hEach k)]
    simp [Finset.card_univ, Fintype.card_fin]
  rw [hSwap] at hSumLe
  exact hSumLe

/-! ### Section 3: Minimal Odd Cycle Intra-Edge Bound for ALL `L >= 13` -/

def intraBoundMin (L : ℕ) : ℕ :=
  if L = 11 then 19
  else if L = 13 then 27
  else if L = 15 then 24
  else if L = 17 then 27
  else L + 6

/-- Every chord of a minimal odd cycle `L >= 13` (no odd cycle in `[9, L)`) has cyclic distance
in `{1, 2, 4, 6}` (or complementary `{L-6, L-4, L-2, L-1}`). -/
lemma min_odd_cycle_allowed_step {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 13 ≤ L) (hOdd : Odd L)
    (f : Copy (cycleGraph L) G)
    (hmin : ∀ c : ℕ, 9 ≤ c → c < L → Odd c → ¬ (cycleGraph c ⊑ G))
    (i : Fin L) {a : ℕ} (ha1 : 1 ≤ a) (haL : a < L)
    (hadj : G.Adj (f i) (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 6 ∨ a = L - 6 ∨ a = L - 4 ∨ a = L - 2 ∨ a = L - 1 := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2, h4, h6, hm6, hm4, hm2, hm1⟩
  rcases Nat.even_or_odd a with hEv | hOd
  · -- a is even: a + 1 is odd! If a >= 8 and a <= L - 3 then a + 1 in [9, L-2], forbidden!
    rcases hEv with ⟨m, hm⟩
    rcases hOdd with ⟨k, hk⟩
    have ha8 : 8 ≤ a := by omega
    have haLt : a + 1 < L := by omega
    exact hmin (a + 1) (by omega) haLt ⟨m, by omega⟩ (cycle_of_chord_cw (by omega) f i (by omega) haL hadj)
  · -- a is odd: L - a + 1 is odd! Since a >= 3 and a <= L - 8 (Wait: if a >= L - 7, then L - a <= 7 is even, so a = L-2,L-4,L-6 excluded => a <= L - 8!)
    rcases hOd with ⟨m, hm⟩
    rcases hOdd with ⟨k, hk⟩
    have ha3 : 3 ≤ a := by omega
    have hLa : 9 ≤ L - a + 1 := by omega
    have hLaLt : L - a + 1 < L := by omega
    exact hmin (L - a + 1) hLa hLaLt ⟨k - m, by omega⟩ (cycle_of_chord_ccw (by omega) f i (by omega) (by omega) hadj)

/-- Helper: decompose `sum_i deg_O(f i)` into cycle edges + `2 * (# chords of len d)` for allowed `d`. -/
lemma deg_sum_cycle_decomp {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 13 ≤ L) (hOdd : Odd L)
    (f : Copy (cycleGraph L) G)
    (hmin : ∀ c : ℕ, 9 ≤ c → c < L → Odd c → ¬ (cycleGraph c ⊑ G)) :
    ∑ i : Fin L, (Finset.univ.filter (fun j : Fin L => G.Adj (f i) (f j))).card ≤
      2 * L +
      2 * (Finset.univ.filter (fun i : Fin L => G.Adj (f i) (f ⟨(i.val + 2) % L, Nat.mod_lt _ (by omega)⟩))).card +
      2 * (Finset.univ.filter (fun i : Fin L => G.Adj (f i) (f ⟨(i.val + 4) % L, Nat.mod_lt _ (by omega)⟩))).card +
      2 * (Finset.univ.filter (fun i : Fin L => G.Adj (f i) (f ⟨(i.val + 6) % L, Nat.mod_lt _ (by omega)⟩))).card := by
  let shiftBy (d : ℕ) : Fin L → Fin L := fun i => ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩
  have hRow : ∀ i : Fin L,
      (Finset.univ.filter (fun j : Fin L => G.Adj (f i) (f j))).card ≤
      2 +
      (if G.Adj (f i) (f (shiftBy 2 i)) then 1 else 0) +
      (if G.Adj (f i) (f (shiftBy (L - 2) i)) then 1 else 0) +
      (if G.Adj (f i) (f (shiftBy 4 i)) then 1 else 0) +
      (if G.Adj (f i) (f (shiftBy (L - 4) i)) then 1 else 0) +
      (if G.Adj (f i) (f (shiftBy 6 i)) then 1 else 0) +
      (if G.Adj (f i) (f (shiftBy (L - 6) i)) then 1 else 0) := by
    intro i
    let Ni := Finset.univ.filter (fun j : Fin L => G.Adj (f i) (f j))
    let opt (d : ℕ) : Finset (Fin L) := if G.Adj (f i) (f (shiftBy d i)) then {shiftBy d i} else ∅
    have hsub : Ni ⊆ {shiftBy 1 i, shiftBy (L - 1) i} ∪ opt 2 ∪ opt (L - 2) ∪ opt 4 ∪ opt (L - 4) ∪ opt 6 ∪ opt (L - 6) := by
      intro j hj
      have hadj : G.Adj (f i) (f j) := (Finset.mem_filter.mp hj).2
      have hne : i ≠ j := fun h => G.ne_of_adj hadj (congrArg f h)
      set a := (j.val + L - i.val) % L
      have ha_lt : a < L := Nat.mod_lt _ (by omega)
      have hj_eq : j = shiftBy a i := by
        apply Fin.ext; dsimp [shiftBy, a]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : i.val + (j.val + L - i.val) = j.val + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      have ha1 : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        apply hne; rw [hj_eq]; apply Fin.ext; simp [shiftBy, ha0, Nat.mod_eq_of_lt i.isLt]
      have hadj' : G.Adj (f i) (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩) := hj_eq ▸ hadj
      rcases min_odd_cycle_allowed_step hL hOdd f hmin i ha1 ha_lt hadj' with
        h | h | h | h | h | h | h | h
      · rw [hj_eq, h]; simp
      · rw [hj_eq, h]; simp [opt, show G.Adj (f i) (f (shiftBy 2 i)) from h ▸ hadj']
      · rw [hj_eq, h]; simp [opt, show G.Adj (f i) (f (shiftBy 4 i)) from h ▸ hadj']
      · rw [hj_eq, h]; simp [opt, show G.Adj (f i) (f (shiftBy 6 i)) from h ▸ hadj']
      · rw [hj_eq, h]; simp [opt, show G.Adj (f i) (f (shiftBy (L - 6) i)) from h ▸ hadj']
      · rw [hj_eq, h]; simp [opt, show G.Adj (f i) (f (shiftBy (L - 4) i)) from h ▸ hadj']
      · rw [hj_eq, h]; simp [opt, show G.Adj (f i) (f (shiftBy (L - 2) i)) from h ▸ hadj']
      · rw [hj_eq, h]; simp
    have hopt_card : ∀ d, (opt d).card = if G.Adj (f i) (f (shiftBy d i)) then 1 else 0 := by
      intro d; dsimp [opt]; split_ifs <;> simp
    have h2card : ({shiftBy 1 i, shiftBy (L - 1) i} : Finset (Fin L)).card ≤ 2 := by
      calc _ ≤ ({shiftBy (L - 1) i} : Finset (Fin L)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    have hle := Finset.card_le_card hsub
    have u6 := Finset.card_union_le ({shiftBy 1 i, shiftBy (L - 1) i} ∪ opt 2 ∪ opt (L - 2) ∪ opt 4 ∪ opt (L - 4) ∪ opt 6) (opt (L - 6))
    have u5 := Finset.card_union_le ({shiftBy 1 i, shiftBy (L - 1) i} ∪ opt 2 ∪ opt (L - 2) ∪ opt 4 ∪ opt (L - 4)) (opt 6)
    have u4 := Finset.card_union_le ({shiftBy 1 i, shiftBy (L - 1) i} ∪ opt 2 ∪ opt (L - 2) ∪ opt 4) (opt (L - 4))
    have u3 := Finset.card_union_le ({shiftBy 1 i, shiftBy (L - 1) i} ∪ opt 2 ∪ opt (L - 2)) (opt 4)
    have u2 := Finset.card_union_le ({shiftBy 1 i, shiftBy (L - 1) i} ∪ opt 2) (opt (L - 2))
    have u1 := Finset.card_union_le ({shiftBy 1 i, shiftBy (L - 1) i}) (opt 2)
    simp only [hopt_card] at u1 u2 u3 u4 u5 u6
    change Ni.card ≤ _; omega
  -- Sum hRow over i ∈ Fin L, and equate ∑ (L - d) with ∑ d by bijection i ↦ i + (L - d)!
  have hSymSum : ∀ d : ℕ, d < L →
      (∑ i : Fin L, if G.Adj (f i) (f (shiftBy (L - d) i)) then 1 else 0) =
      (Finset.univ.filter (fun i : Fin L => G.Adj (f i) (f (shiftBy d i)))).card := by
    intro d hd
    let e : Fin L ≃ Fin L :=
      { toFun := fun i => shiftBy (L - d) i
        invFun := fun i => shiftBy d i
        left_inv := fun i => by
          apply Fin.ext; dsimp [shiftBy]; rw [Nat.mod_add_mod]
          have : i.val + (L - d) + d = i.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        right_inv := fun i => by
          apply Fin.ext; dsimp [shiftBy]; rw [Nat.mod_add_mod]
          have : i.val + d + (L - d) = i.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
    have hbi := Equiv.sum_comp e (fun i : Fin L => if G.Adj (f i) (f (shiftBy d i)) then 1 else 0)
    rw [Finset.card_filter, ← hbi]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hback : shiftBy d (shiftBy (L - d) i) = i := e.left_inv i
    simp [e, hback, SimpleGraph.adj_comm]
  have hTot := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hRow i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hTot
  rw [hSymSum 2 (by omega), hSymSum 4 (by omega), hSymSum 6 (by omega)] at hTot
  simp only [← Finset.card_filter] at hTot
  dsimp only [shiftBy] at hTot
  omega

/-- Minimal odd cycle intra-edge bound for ALL `L >= 13`! -/
lemma intra_O_min_ge13 {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 13 ≤ L) (hOdd : Odd L)
    (f : Copy (cycleGraph L) G)
    (hmin : ∀ c : ℕ, 9 ≤ c → c < L → Odd c → ¬ (cycleGraph c ⊑ G)) :
    ∑ i : Fin L, (Finset.univ.filter (fun j : Fin L => G.Adj (f i) (f j))).card ≤ 2 * intraBoundMin L := by
  have hdec := deg_sum_cycle_decomp hL hOdd f hmin
  let S2 := Finset.univ.filter (fun i : Fin L => G.Adj (f i) (f ⟨(i.val + 2) % L, Nat.mod_lt _ (by omega)⟩))
  let S4 := Finset.univ.filter (fun i : Fin L => G.Adj (f i) (f ⟨(i.val + 4) % L, Nat.mod_lt _ (by omega)⟩))
  let S6 := Finset.univ.filter (fun i : Fin L => G.Adj (f i) (f ⟨(i.val + 6) % L, Nat.mod_lt _ (by omega)⟩))
  change ∑ i : Fin L, (Finset.univ.filter (fun j : Fin L => G.Adj (f i) (f j))).card ≤ 2 * L + 2 * S2.card + 2 * S4.card + 2 * S6.card at hdec
  -- 1. S2.card <= 2 for ALL L >= 13 (disjoint len-2 chords give odd cycle L - 2 >= 11):
  have hS2 : S2.card ≤ 2 := by
    apply card_le_two_of_only_adj (by omega) S2
    intro i hi s hs2 hsL hi2
    have h1 := (Finset.mem_filter.mp hi).2
    have h2_raw := (Finset.mem_filter.mp hi2).2
    have h2 : G.Adj (f ⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩)
                    (f ⟨(i.val + (s + 2)) % L, Nat.mod_lt _ (by omega)⟩) := by
      have heq : (⟨((i.val + s) % L + 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i.val + (s + 2)) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [← heq]; exact h2_raw
    have hcOdd : Odd (L - 2 * 2 + 2) := by rcases hOdd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    exact hmin (L - 2 * 2 + 2) (by omega) (by omega) hcOdd
      (cycle_of_two_chords_disjoint (by omega) (by omega) hs2 (by omega) (by omega) f i h1 h2)
  -- Helper: crossing conflict for d ∈ {4, 6} and s ∈ [2, d-1] when L - 2*s + 2 >= 9:
  have hCrossForb : ∀ (d s : ℕ) (S : Finset (Fin L)),
      S = Finset.univ.filter (fun i : Fin L => G.Adj (f i) (f ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩)) →
      2 ≤ s → s < d → s + d < L → 9 ≤ L - 2 * s + 2 →
      ∀ i ∈ S, (⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ S := by
    intro d s S hSeq hs2 hsd hsdL h9 i hi hi2
    rw [hSeq] at hi hi2
    have h1 := (Finset.mem_filter.mp hi).2
    have h2_raw := (Finset.mem_filter.mp hi2).2
    have h2 : G.Adj (f ⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩)
                    (f ⟨(i.val + (s + d)) % L, Nat.mod_lt _ (by omega)⟩) := by
      have heq : (⟨((i.val + s) % L + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i.val + (s + d)) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [← heq]; exact h2_raw
    have hcOdd : Odd (L - 2 * s + 2) := by rcases hOdd with ⟨k, hk⟩; exact ⟨k + 1 - s, by omega⟩
    exact hmin (L - 2 * s + 2) h9 (by omega) hcOdd
      (cycle_of_two_chords_crossing (by omega) hs2 hsd hsdL (by omega) f i h1 h2)
  -- Helper: disjoint conflict for d ∈ {4, 6} and d <= s <= L - d when L - 2*d + 2 >= 9:
  have hDisjForb : ∀ (d s : ℕ) (S : Finset (Fin L)),
      S = Finset.univ.filter (fun i : Fin L => G.Adj (f i) (f ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩)) →
      2 ≤ d → d ≤ s → s + d ≤ L → 9 ≤ L - 2 * d + 2 →
      ∀ i ∈ S, (⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ S := by
    intro d s S hSeq hd2 hds hsdL h9 i hi hi2
    rw [hSeq] at hi hi2
    have h1 := (Finset.mem_filter.mp hi).2
    have h2_raw := (Finset.mem_filter.mp hi2).2
    have h2 : G.Adj (f ⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩)
                    (f ⟨(i.val + (s + d)) % L, Nat.mod_lt _ (by omega)⟩) := by
      have heq : (⟨((i.val + s) % L + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i.val + (s + d)) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [← heq]; exact h2_raw
    have hcOdd : Odd (L - 2 * d + 2) := by rcases hOdd with ⟨k, hk⟩; exact ⟨k + 1 - d, by omega⟩
    exact hmin (L - 2 * d + 2) h9 (by omega) hcOdd
      (cycle_of_two_chords_disjoint (by omega) hd2 hds hsdL (by omega) f i h1 h2)
  -- Helper: if S avoids cyclic steps 2, 3, ..., w - 1 (where w <= L), then every w-window has <= 2 elems!
  have hWinLe2 : ∀ (w : ℕ) (S : Finset (Fin L)), 2 ≤ w →
      (∀ s : ℕ, 2 ≤ s → s < w → ∀ i ∈ S, (⟨(i.val + s) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ S) →
      w * S.card ≤ 2 * L := by
    intro w S hw hnoS
    apply window_double_count (by omega) S
    intro i
    let W := Finset.univ.filter (fun k : Fin w => (⟨(i.val + k.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S)
    by_cases hE : W.Nonempty
    · let kmin := W.min' hE
      have hkmin : kmin ∈ W := Finset.min'_mem W hE
      have hkminS : (⟨(i.val + kmin.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S :=
        (Finset.mem_filter.mp hkmin).2
      have hsub : W ⊆ {kmin, ⟨min (kmin.val + 1) (w - 1), by omega⟩} := by
        intro k hk
        have hle : kmin ≤ k := Finset.min'_le W k hk
        have hkS : (⟨(i.val + k.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S :=
          (Finset.mem_filter.mp hk).2
        by_cases h0 : k.val = kmin.val
        · exact (Fin.ext h0).symm ▸ Finset.mem_insert_self _ _
        · by_cases h1 : k.val = kmin.val + 1
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext (by dsimp; omega)))
          · exfalso
            set s := k.val - kmin.val
            have hs2 : 2 ≤ s := by omega
            have hsw : s < w := by omega
            have heq : (⟨((i.val + kmin.val) % L + s) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(i.val + k.val) % L, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp [s]; rw [Nat.mod_add_mod]; congr 1; omega
            exact hnoS s hs2 hsw _ hkminS (heq ▸ hkS)
      exact le_trans (Finset.card_le_card hsub) (by
        calc _ ≤ ({(⟨min (kmin.val + 1) (w - 1), by omega⟩ : Fin w)} : Finset (Fin w)).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp)
    · change W.card ≤ 2; rw [Finset.not_nonempty_iff_eq_empty.mp hE]; simp
  -- Case split on L = 13, 15, 17, >= 19!
  by_cases h13 : L = 13
  · have h4 : 4 * S4.card ≤ 2 * L := hWinLe2 4 S4 (by omega) (fun s hs2 hs4 =>
      hCrossForb 4 s S4 rfl hs2 (by omega) (by omega) (by omega))
    have h6 : 4 * S6.card ≤ 2 * L := hWinLe2 4 S6 (by omega) (fun s hs2 hs4 =>
      hCrossForb 6 s S6 rfl hs2 (by omega) (by omega) (by omega))
    unfold intraBoundMin; simp [h13]; omega
  · -- For L >= 15, S4.card <= 2 (since s=2,3 crossing + s in [4, L-4] disjoint + s=L-3,L-2 symmetric crossing!):
    have hL15 : 15 ≤ L := by rcases hOdd with ⟨k, hk⟩; omega
    have hS4 : S4.card ≤ 2 := by
      apply card_le_two_of_only_adj (by omega) S4
      intro i hi s hs2 hsL hi2
      by_cases hlt4 : s < 4
      · exact hCrossForb 4 s S4 rfl hs2 hlt4 (by omega) (by omega) i hi hi2
      · by_cases hle : s + 4 ≤ L
        · exact hDisjForb 4 s S4 rfl (by omega) (by omega) hle (by omega) i hi hi2
        · -- s ∈ {L - 3, L - 2}: symmetric crossing from i2 with step L - s ∈ {2, 3}!
          have heq : (⟨(((i.val + s) % L) + (L - s)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
            apply Fin.ext; dsimp; rw [Nat.mod_add_mod]
            have : i.val + s + (L - s) = i.val + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          exact hCrossForb 4 (L - s) S4 rfl (by omega) (by omega) (by omega) (by omega) _ hi2 (heq.symm ▸ hi)
    by_cases h15 : L = 15
    · -- For L = 15: s=2,3,4 forbidden on S6 => 3-clique {0, 2, 4} (or 5-window has <= 2? Wait: 5*c6 <= 30 => c6<=6; use {0, 2, 4} 3-clique => 3*c6 <= 15 => c6 <= 5!)
      have h3cl : 3 * S6.card ≤ 1 * L := by
        -- Sum over i ∈ Fin L of |{k ∈ {0, 2, 4} : i + k ∈ S6}| <= 1!
        have hAt1 : ∀ i : Fin L,
            (if i ∈ S6 then 1 else 0) +
            (if (⟨(i.val + 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S6 then 1 else 0) +
            (if (⟨(i.val + 4) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S6 then 1 else 0) ≤ 1 := by
          intro i
          by_cases a0 : i ∈ S6
          · have a2 : (⟨(i.val + 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ S6 :=
              hCrossForb 6 2 S6 rfl (by omega) (by omega) (by omega) (by omega) i a0
            have a4 : (⟨(i.val + 4) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ S6 :=
              hCrossForb 6 4 S6 rfl (by omega) (by omega) (by omega) (by omega) i a0
            simp [a0, a2, a4]
          · by_cases a2 : (⟨(i.val + 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S6
            · have a4 : (⟨(i.val + 4) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ S6 := by
                have heq : (⟨(((i.val + 2) % L) + 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                    ⟨(i.val + 4) % L, Nat.mod_lt _ (by omega)⟩ := by
                  apply Fin.ext; dsimp; rw [Nat.mod_add_mod]
                rw [← heq]
                exact hCrossForb 6 2 S6 rfl (by omega) (by omega) (by omega) (by omega) _ a2
              simp [a0, a2, a4]
            · simp [a0, a2]; split_ifs <;> omega
        have hSum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hAt1 i)
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hSum
        have hsh : ∀ d : ℕ, d < L →
            (∑ i : Fin L, if (⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S6 then 1 else 0) = S6.card := by
          intro d hd
          let e : Fin L ≃ Fin L :=
            { toFun := fun i => ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩
              invFun := fun i => ⟨(i.val + (L - d)) % L, Nat.mod_lt _ (by omega)⟩
              left_inv := fun i => by apply Fin.ext; dsimp; rw [Nat.mod_add_mod, (by omega : i.val + d + (L - d) = i.val + L), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
              right_inv := fun i => by apply Fin.ext; dsimp; rw [Nat.mod_add_mod, (by omega : i.val + (L - d) + d = i.val + L), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
          have hbi := Equiv.sum_comp e (fun i : Fin L => if i ∈ S6 then 1 else 0)
          simpa [e] using hbi
        have h0 : (∑ i : Fin L, if i ∈ S6 then 1 else 0) = S6.card := by simp
        rw [h0, hsh 2 (by omega), hsh 4 (by omega)] at hSum
        omega
      unfold intraBoundMin; simp [h15]; omega
    · by_cases h17 : L = 17
      · have h6 : 6 * S6.card ≤ 2 * L := hWinLe2 6 S6 (by omega) (fun s hs2 hs6 =>
          hCrossForb 6 s S6 rfl hs2 (by omega) (by omega) (by omega))
        unfold intraBoundMin; simp [h17]; omega
      · -- For L >= 19: S6.card <= 2!
        have hL19 : 19 ≤ L := by rcases hOdd with ⟨k, hk⟩; omega
        have hS6 : S6.card ≤ 2 := by
          apply card_le_two_of_only_adj (by omega) S6
          intro i hi s hs2 hsL hi2
          by_cases hlt6 : s < 6
          · exact hCrossForb 6 s S6 rfl hs2 hlt6 (by omega) (by omega) i hi hi2
          · by_cases hle : s + 6 ≤ L
            · exact hDisjForb 6 s S6 rfl (by omega) (by omega) hle (by omega) i hi hi2
            · have heq : (⟨(((i.val + s) % L) + (L - s)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
                apply Fin.ext; dsimp; rw [Nat.mod_add_mod]
                have : i.val + s + (L - s) = i.val + L := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
              exact hCrossForb 6 (L - s) S6 rfl (by omega) (by omega) (by omega) (by omega) _ hi2 (heq.symm ▸ hi)
        unfold intraBoundMin; simp [show L ≠ 11 by omega, h13, h15, h17]; omega

end N9Cyclic

/-!
# C_11 Exact Intra-Edge, Deg-5 Structure, Extra Cayley Cross, and C_10+1 Bounds for n = 9
-/

namespace N9Cyclic

open SimpleGraph Finset
open Classical

private lemma mod_add_mod_right (a b n : ℕ) : (a + b % n) % n = (a + b) % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma not_and_of_imp {a b : Bool} (h : a = true → b = true → False) : (!(a && b)) = true := by
  cases a <;> cases b <;> simp_all

private lemma not_and3_of_imp {a b c : Bool} (h : a = true → b = true → c = true → False) :
    (!(a && b && c)) = true := by
  cases a <;> cases b <;> cases c <;> simp_all

/-! ### Section 1: Extra Cayley Clique Cross Bounds -/

lemma cross_C5_C11 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 5) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 5 × Fin 11 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 18 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (1, 3), (2, 6)] (by decide)
  dsimp at h; omega

lemma cross_C11_C15 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 11) G) (f2 : Copy (cycleGraph 15) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 11 × Fin 15 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 41 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (1, 6), (3, 11), (9, 10)] (by decide)
  dsimp at h; omega

lemma cross_C11_C17 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 11) G) (f2 : Copy (cycleGraph 17) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 11 × Fin 17 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 46 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (0, 7), (2, 12), (9, 12)] (by decide)
  dsimp at h; omega

lemma cross_C11_C19 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 11) G) (f2 : Copy (cycleGraph 19) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 11 × Fin 19 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 69 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (0, 7), (1, 13)] (by decide)
  dsimp at h; omega

lemma cross_C11_C21 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 11) G) (f2 : Copy (cycleGraph 21) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 11 × Fin 21 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 77 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (0, 7), (0, 14)] (by decide)
  dsimp at h; omega

/-! ### Section 2: Bitmask Utilities on `Fin 11` (Depth-64 Nested Range for Instant Kernel `decide`) -/

def finsetToMask11 (S : Finset (Fin 11)) : ℕ :=
  ∑ i : Fin 11, if i ∈ S then 2 ^ i.val else 0

def maskBit11 (m : ℕ) (i : ℕ) : Bool := (m / (2 ^ (i % 11))) % 2 == 1

def maskPop11 (m : ℕ) : ℕ :=
  (List.range 11).foldl (fun acc i => acc + if maskBit11 m i then 1 else 0) 0

def allLt2048 (P : ℕ → Bool) : Bool :=
  (List.range 32).all (fun hi => (List.range 64).all (fun lo => P (64 * hi + lo)))

lemma of_allLt2048 {P : ℕ → Bool} (h : allLt2048 P = true) {m : ℕ} (hm : m < 2048) : P m = true := by
  unfold allLt2048 at h
  have h1 := List.all_eq_true.mp h (m / 64) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (m % 64) (List.mem_range.mpr (by omega))
  have heq : 64 * (m / 64) + m % 64 = m := Nat.div_add_mod m 64
  rw [heq] at h2; exact h2

def filterLt2048 (P : ℕ → Bool) : List ℕ :=
  (List.range 32).flatMap (fun hi =>
    ((List.range 64).map (fun lo => 64 * hi + lo)).filter P)

lemma mem_filterLt2048 {P : ℕ → Bool} {m : ℕ} (hm : m < 2048) (hP : P m = true) :
    m ∈ filterLt2048 P := by
  unfold filterLt2048
  rw [List.mem_flatMap]
  refine ⟨m / 64, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨m % 64, List.mem_range.mpr (by omega), Nat.div_add_mod m 64⟩, hP⟩

lemma finsetToMask11_lt (S : Finset (Fin 11)) : finsetToMask11 S < 2048 := by
  have hle : finsetToMask11 S ≤ ∑ i : Fin 11, 2 ^ i.val := by
    unfold finsetToMask11
    refine Finset.sum_le_sum (fun i _ => ?_)
    split_ifs
    · exact le_refl _
    · exact Nat.zero_le _
  have hsum : (∑ i : Fin 11, 2 ^ i.val) = 2047 := by decide
  omega

private lemma sum_pow2_lt_11 : ∀ k : Fin 11,
    (∑ i ∈ Finset.univ.filter (fun i : Fin 11 => i.val < k.val), 2 ^ i.val) < 2 ^ k.val := by
  decide

lemma maskBit11_finsetToMask11 (S : Finset (Fin 11)) (k : Fin 11) :
    maskBit11 (finsetToMask11 S) k.val = true ↔ k ∈ S := by
  have hdecomp : finsetToMask11 S =
      (∑ i ∈ Finset.univ.filter (fun i : Fin 11 => i.val < k.val), if i ∈ S then 2 ^ i.val else 0) +
      (if k ∈ S then 2 ^ k.val else 0) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin 11 => k.val < i.val), if i ∈ S then 2 ^ i.val else 0) := by
    unfold finsetToMask11
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 11 => i.val < k.val)]
    have hsplit : Finset.univ.filter (fun i : Fin 11 => ¬ i.val < k.val) =
        insert k (Finset.univ.filter (fun i : Fin 11 => k.val < i.val)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h; by_cases heq : i = k
        · exact Or.inl heq
        · right; have : i.val ≠ k.val := fun hv => heq (Fin.ext hv); omega
      · rintro (rfl | hlt) <;> omega
    rw [hsplit, Finset.sum_insert (by simp)]
    omega
  set lo := ∑ i ∈ Finset.univ.filter (fun i : Fin 11 => i.val < k.val), if i ∈ S then 2 ^ i.val else 0
  set hi := ∑ i ∈ Finset.univ.filter (fun i : Fin 11 => k.val < i.val), if i ∈ S then 2 ^ i.val else 0
  have hlo_lt : lo < 2 ^ k.val := by
    have h1 : lo ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 11 => i.val < k.val), 2 ^ i.val :=
      Finset.sum_le_sum (fun i _ => by split_ifs; exact le_refl _; exact Nat.zero_le _)
    exact lt_of_le_of_lt h1 (sum_pow2_lt_11 k)
  have hhi_dvd : 2 ^ (k.val + 1) ∣ hi := by
    apply Finset.dvd_sum
    intro i hi_mem
    have hlt : k.val < i.val := (Finset.mem_filter.mp hi_mem).2
    split_ifs
    · exact Nat.pow_dvd_pow 2 (by omega)
    · exact dvd_zero _
  obtain ⟨q, hq⟩ := hhi_dvd
  have hpow_pos : 0 < 2 ^ k.val := Nat.pos_of_ne_zero (by positivity)
  have hval : (finsetToMask11 S) / 2 ^ k.val = (if k ∈ S then 1 else 0) + 2 * q := by
    rw [hdecomp, hq, pow_succ]
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceIte]
      have heq : lo + 2 ^ k.val + 2 ^ k.val * 2 * q = lo + 2 ^ k.val * (1 + 2 * q) := by ring
      rw [heq, Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
    · simp only [hk, ↓reduceIte, Nat.add_zero]
      have heq : lo + 2 ^ k.val * 2 * q = lo + 2 ^ k.val * (2 * q) := by ring
      rw [heq, Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
  unfold maskBit11
  rw [Nat.mod_eq_of_lt k.isLt, hval]
  by_cases hk : k ∈ S <;> simp [hk, Nat.add_mul_mod_self_left]

lemma maskPop11_eq_sum (m : ℕ) :
    maskPop11 m = ∑ i : Fin 11, if maskBit11 m i.val then 1 else 0 := by
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun a i => a + if maskBit11 m i then 1 else 0) acc =
      acc + (l.map (fun i => if maskBit11 m i then 1 else 0)).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp [List.foldl, ih]; omega
  unfold maskPop11
  rw [hfold, Nat.zero_add]
  have hfin : (∑ i : Fin 11, if maskBit11 m i.val then 1 else 0) =
      ((List.finRange 11).map (fun i : Fin 11 => if maskBit11 m i.val then 1 else 0)).sum := by
    rw [← Fin.sum_univ_def]
  rw [hfin]
  have hlr : (List.range 11) = (List.finRange 11).map Fin.val := by decide
  rw [hlr, List.map_map]; rfl

lemma maskPop11_finsetToMask11 (S : Finset (Fin 11)) :
    maskPop11 (finsetToMask11 S) = S.card := by
  rw [maskPop11_eq_sum]
  have hcongr : (∑ i : Fin 11, if maskBit11 (finsetToMask11 S) i.val then 1 else 0) =
      ∑ i : Fin 11, if i ∈ S then 1 else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ S
    · have hb := (maskBit11_finsetToMask11 S i).mpr hi
      simp [hi, hb]
    · have hb : maskBit11 (finsetToMask11 S) i.val = false := by
        cases h : maskBit11 (finsetToMask11 S) i.val
        · rfl
        · exact False.elim (hi ((maskBit11_finsetToMask11 S i).mp h))
      simp [hi, hb]
  rw [hcongr, ← Finset.card_filter]; simp

/-! ### Section 3: `C_11` Intra-Edge Bound (`e(C_11) <= 19`) -/

def isC11Step (a b : Fin 11) : Bool :=
  (a.val + 1) % 11 == b.val || (b.val + 1) % 11 == a.val

def isChordEdge (d : ℕ) (x a b : Fin 11) : Bool :=
  (a.val == x.val && b.val == (x.val + d) % 11) ||
  (b.val == x.val && a.val == (x.val + d) % 11)

lemma cycle9_on_C11_of_chords {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 11) G) (r : Fin 11)
    (chords : List (ℕ × Fin 11))
    (hch : ∀ p ∈ chords, G.Adj (f ⟨(r.val + p.2.val) % 11, Nat.mod_lt _ (by omega)⟩)
                               (f ⟨(r.val + (p.2.val + p.1) % 11) % 11, Nat.mod_lt _ (by omega)⟩))
    (seq : Fin 9 → Fin 11)
    (hinj : ∀ t1 t2 : Fin 9, seq t1 = seq t2 → t1 = t2)
    (hstep : ∀ t : Fin 9,
      isC11Step (seq t) (seq ⟨(t.val + 1) % 9, Nat.mod_lt _ (by omega)⟩) = true ∨
      chords.any (fun p => isChordEdge p.1 p.2 (seq t) (seq ⟨(t.val + 1) % 9, Nat.mod_lt _ (by omega)⟩)) = true) :
    cycleGraph 9 ⊑ G := by
  let xs : Fin 9 → V := fun t => f ⟨(r.val + (seq t).val) % 11, Nat.mod_lt _ (by omega)⟩
  refine copy_cycleGraph_of_fn (by omega) xs ?_ ?_
  · intro t1 t2 hEq
    have hmod := congrArg Fin.val (f.injective hEq)
    have hval := mod_add_cancel r.isLt (seq t1).isLt (seq t2).isLt hmod
    exact hinj t1 t2 (Fin.ext hval)
  · intro t
    dsimp only [xs]
    set a := seq t
    set b := seq ⟨(t.val + 1) % 9, Nat.mod_lt _ (by omega)⟩
    rcases hstep t with hc | hch_any
    · simp only [isC11Step, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with h1 | h2
      · have hst := copy_adj_step (by omega) f ⟨(r.val + a.val) % 11, Nat.mod_lt _ (by omega)⟩
        have heq : (⟨((r.val + a.val) % 11 + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) =
            ⟨(r.val + b.val) % 11, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [mod_add_step_eq, ← h1, mod_add_mod_right]
        rw [← heq]; exact hst
      · have hst := copy_adj_step (by omega) f ⟨(r.val + b.val) % 11, Nat.mod_lt _ (by omega)⟩
        have heq : (⟨((r.val + b.val) % 11 + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) =
            ⟨(r.val + a.val) % 11, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [mod_add_step_eq, ← h2, mod_add_mod_right]
        rw [← heq]; exact hst.symm
    · rw [List.any_eq_true] at hch_any
      obtain ⟨p, hp_mem, hp_ok⟩ := hch_any
      have hadj := hch p hp_mem
      simp only [isChordEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp_ok
      rcases hp_ok with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rw [ha, hb]; exact hadj
      · rw [ha, hb]; exact hadj.symm

def checkC11Pat (chords : List (ℕ × Fin 11)) (seq : List (Fin 11)) : Bool :=
  decide (seq.length = 9) &&
  seq.Nodup &&
  (List.finRange 9).all (fun t =>
    let a := seq.getD t.val 0
    let b := seq.getD ((t.val + 1) % 9) 0
    isC11Step a b || chords.any (fun p => isChordEdge p.1 p.2 a b))

lemma cycle9_of_checkC11Pat {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 11) G) (r : Fin 11)
    (chords : List (ℕ × Fin 11)) (seq : List (Fin 11))
    (hchk : checkC11Pat chords seq = true)
    (hch : ∀ p ∈ chords, G.Adj (f ⟨(r.val + p.2.val) % 11, Nat.mod_lt _ (by omega)⟩)
                               (f ⟨(r.val + (p.2.val + p.1) % 11) % 11, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph 9 ⊑ G := by
  unfold checkC11Pat at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hchk
  rcases hchk with ⟨⟨hlen, hnd⟩, hsteps⟩
  refine cycle9_on_C11_of_chords f r chords hch (fun t => seq.getD t.val 0) ?_ ?_
  · intro t1 t2 hEq
    have h1 : seq.getD t1.val 0 = seq[t1.val]'(by omega) := List.getD_eq_getElem seq 0 (by omega)
    have h2 : seq.getD t2.val 0 = seq[t2.val]'(by omega) := List.getD_eq_getElem seq 0 (by omega)
    rw [h1, h2] at hEq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq)
  · intro t
    exact hsteps t (List.mem_finRange t)

-- Kernel-checked mask bounds (depth 64, instant!)
def noStep2_11 (m : ℕ) : Bool :=
  (List.range 11).all (fun i => !(maskBit11 m i && maskBit11 m (i + 2)))

def okM5_11 (m : ℕ) : Bool :=
  noStep2_11 m &&
  (List.range 11).all (fun i =>
    !(maskBit11 m i && maskBit11 m (i + 1) && (maskBit11 m (i + 4) || maskBit11 m (i + 8))))

def okM4M5Pair_11 (m4 m5 : ℕ) : Bool :=
  (List.range 11).all (fun i =>
    !(maskBit11 m4 i && (maskBit11 m5 (i + 3) || maskBit11 m5 (i + 7))) &&
    !(maskBit11 m4 i && maskBit11 m5 (i + 1) && maskBit11 m5 (i + 5)) &&
    !(maskBit11 m4 i && maskBit11 m4 (i + 1) &&
      (maskBit11 m5 (i + 10) || maskBit11 m5 (i + 1) || maskBit11 m5 (i + 2))))

lemma c5_mask_le_4 :
    allLt2048 (fun m5 => !okM5_11 m5 || decide (maskPop11 m5 ≤ 4)) = true := by decide

def validM4_0_11 : List ℕ :=
  filterLt2048 (fun m => noStep2_11 m && maskBit11 m 0 && decide (3 ≤ maskPop11 m))

def validM5_0_11 : List ℕ :=
  filterLt2048 (fun m => okM5_11 m && !maskBit11 m 3 && !maskBit11 m 7)

lemma c4_c5_mask_le_6 :
    validM4_0_11.all (fun m4 => validM5_0_11.all (fun m5 =>
      !okM4M5Pair_11 m4 m5 || decide (maskPop11 m4 + maskPop11 m5 ≤ 6))) = true := by decide

def shiftFinset11 (r : Fin 11) (S : Finset (Fin 11)) : Finset (Fin 11) :=
  Finset.univ.filter (fun x : Fin 11 => (⟨(r.val + x.val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S)

lemma card_shiftFinset11 (r : Fin 11) (S : Finset (Fin 11)) :
    (shiftFinset11 r S).card = S.card := by
  let e : Fin 11 ≃ Fin 11 :=
    { toFun := fun x => ⟨(r.val + x.val) % 11, Nat.mod_lt _ (by omega)⟩
      invFun := fun y => ⟨(y.val + 11 - r.val) % 11, Nat.mod_lt _ (by omega)⟩
      left_inv := fun x => by
        apply Fin.ext; dsimp
        have h1 : (r.val + x.val) % 11 + 11 - r.val = (r.val + x.val) % 11 + (11 - r.val) := by omega
        rw [h1, Nat.mod_add_mod, (by omega : r.val + x.val + (11 - r.val) = x.val + 11), Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
      right_inv := fun y => by
        apply Fin.ext; dsimp
        rw [mod_add_mod_right, (by omega : r.val + (y.val + 11 - r.val) = y.val + 11), Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt] }
  unfold shiftFinset11
  rw [Finset.card_filter]
  have hbi := Equiv.sum_comp e (fun y : Fin 11 => if y ∈ S then 1 else 0)
  have hS : (∑ y : Fin 11, if y ∈ S then 1 else 0) = S.card := by rw [← Finset.card_filter]; simp
  rw [hS] at hbi
  exact hbi

/-- Every `C_9`-free `C_11` has `sum_i deg_O(f i) <= 38` (`e(O) <= 19`). -/
lemma intra_O_min_11 {V : Type*} {G : SimpleGraph V}
    (h9 : ¬ (cycleGraph 9 ⊑ G)) (f : Copy (cycleGraph 11) G) :
    ∑ i : Fin 11, (Finset.univ.filter (fun j : Fin 11 => G.Adj (f i) (f j))).card ≤ 38 := by
  have hno3 : ∀ i : Fin 11, ¬ G.Adj (f i) (f ⟨(i.val + 3) % 11, Nat.mod_lt _ (by omega)⟩) := by
    intro i hadj
    exact h9 (cycle_of_chord_ccw (by omega) f i (by omega) (by omega) hadj)
  let shiftBy (d : ℕ) : Fin 11 → Fin 11 := fun i => ⟨(i.val + d) % 11, Nat.mod_lt _ (by omega)⟩
  let S2 := Finset.univ.filter (fun i : Fin 11 => G.Adj (f i) (f (shiftBy 2 i)))
  let S4 := Finset.univ.filter (fun i : Fin 11 => G.Adj (f i) (f (shiftBy 4 i)))
  let S5 := Finset.univ.filter (fun i : Fin 11 => G.Adj (f i) (f (shiftBy 5 i)))
  have hRow : ∀ i : Fin 11,
      (Finset.univ.filter (fun j : Fin 11 => G.Adj (f i) (f j))).card ≤
      2 +
      (if G.Adj (f i) (f (shiftBy 2 i)) then 1 else 0) +
      (if G.Adj (f i) (f (shiftBy 9 i)) then 1 else 0) +
      (if G.Adj (f i) (f (shiftBy 4 i)) then 1 else 0) +
      (if G.Adj (f i) (f (shiftBy 7 i)) then 1 else 0) +
      (if G.Adj (f i) (f (shiftBy 5 i)) then 1 else 0) +
      (if G.Adj (f i) (f (shiftBy 6 i)) then 1 else 0) := by
    intro i
    let Ni := Finset.univ.filter (fun j : Fin 11 => G.Adj (f i) (f j))
    let opt (d : ℕ) : Finset (Fin 11) := if G.Adj (f i) (f (shiftBy d i)) then {shiftBy d i} else ∅
    have hsub : Ni ⊆ {shiftBy 1 i, shiftBy 10 i} ∪ opt 2 ∪ opt 9 ∪ opt 4 ∪ opt 7 ∪ opt 5 ∪ opt 6 := by
      intro j hj
      have hadj : G.Adj (f i) (f j) := (Finset.mem_filter.mp hj).2
      have hne : i ≠ j := fun h => G.ne_of_adj hadj (congrArg f h)
      set a := (j.val + 11 - i.val) % 11
      have ha_lt : a < 11 := Nat.mod_lt _ (by omega)
      have hj_eq : j = shiftBy a i := by
        apply Fin.ext; dsimp [shiftBy, a]
        rw [mod_add_mod_right, (by omega : i.val + (j.val + 11 - i.val) = j.val + 11), Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      have ha0 : a ≠ 0 := by
        intro h0; apply hne; rw [hj_eq]; apply Fin.ext; simp [shiftBy, h0, Nat.mod_eq_of_lt i.isLt]
      have ha3 : a ≠ 3 := by
        intro h3
        have hadj' : G.Adj (f i) (f ⟨(i.val + 3) % 11, Nat.mod_lt _ (by omega)⟩) := by
          have : shiftBy 3 i = j := by rw [hj_eq, h3]
          exact this.symm ▸ hadj
        exact hno3 i hadj'
      have ha8 : a ≠ 8 := by
        intro h8
        have heq : (⟨(j.val + 3) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = i := by
          rw [hj_eq, h8]; apply Fin.ext; dsimp [shiftBy]; rw [Nat.mod_add_mod, (by omega : i.val + 8 + 3 = i.val + 11), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        exact hno3 j (heq.symm ▸ hadj.symm)
      have hcases : a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 9 ∨ a = 10 := by omega
      rcases hcases with h | h | h | h | h | h | h | h
      · rw [hj_eq, h]; simp
      · rw [hj_eq, h]; simp [opt, show G.Adj (f i) (f (shiftBy 2 i)) from (hj_eq.trans (by rw [h])) ▸ hadj]
      · rw [hj_eq, h]; simp [opt, show G.Adj (f i) (f (shiftBy 4 i)) from (hj_eq.trans (by rw [h])) ▸ hadj]
      · rw [hj_eq, h]; simp [opt, show G.Adj (f i) (f (shiftBy 5 i)) from (hj_eq.trans (by rw [h])) ▸ hadj]
      · rw [hj_eq, h]; simp [opt, show G.Adj (f i) (f (shiftBy 6 i)) from (hj_eq.trans (by rw [h])) ▸ hadj]
      · rw [hj_eq, h]; simp [opt, show G.Adj (f i) (f (shiftBy 7 i)) from (hj_eq.trans (by rw [h])) ▸ hadj]
      · rw [hj_eq, h]; simp [opt, show G.Adj (f i) (f (shiftBy 9 i)) from (hj_eq.trans (by rw [h])) ▸ hadj]
      · rw [hj_eq, h]; simp
    have hopt_card : ∀ d, (opt d).card = if G.Adj (f i) (f (shiftBy d i)) then 1 else 0 := by
      intro d; dsimp [opt]; split_ifs <;> simp
    have h2card : ({shiftBy 1 i, shiftBy 10 i} : Finset (Fin 11)).card ≤ 2 := by
      calc _ ≤ ({shiftBy 10 i} : Finset (Fin 11)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    have hle := Finset.card_le_card hsub
    have u6 := Finset.card_union_le ({shiftBy 1 i, shiftBy 10 i} ∪ opt 2 ∪ opt 9 ∪ opt 4 ∪ opt 7 ∪ opt 5) (opt 6)
    have u5 := Finset.card_union_le ({shiftBy 1 i, shiftBy 10 i} ∪ opt 2 ∪ opt 9 ∪ opt 4 ∪ opt 7) (opt 5)
    have u4 := Finset.card_union_le ({shiftBy 1 i, shiftBy 10 i} ∪ opt 2 ∪ opt 9 ∪ opt 4) (opt 7)
    have u3 := Finset.card_union_le ({shiftBy 1 i, shiftBy 10 i} ∪ opt 2 ∪ opt 9) (opt 4)
    have u2 := Finset.card_union_le ({shiftBy 1 i, shiftBy 10 i} ∪ opt 2) (opt 9)
    have u1 := Finset.card_union_le ({shiftBy 1 i, shiftBy 10 i}) (opt 2)
    simp only [hopt_card] at u1 u2 u3 u4 u5 u6
    change Ni.card ≤ _; omega
  have hSymSum : ∀ d : ℕ, d < 11 →
      (∑ i : Fin 11, if G.Adj (f i) (f (shiftBy (11 - d) i)) then 1 else 0) =
      (Finset.univ.filter (fun i : Fin 11 => G.Adj (f i) (f (shiftBy d i)))).card := by
    intro d hd
    let e : Fin 11 ≃ Fin 11 :=
      { toFun := fun i => shiftBy (11 - d) i
        invFun := fun i => shiftBy d i
        left_inv := fun i => by apply Fin.ext; dsimp [shiftBy]; rw [Nat.mod_add_mod, (by omega : i.val + (11 - d) + d = i.val + 11), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        right_inv := fun i => by apply Fin.ext; dsimp [shiftBy]; rw [Nat.mod_add_mod, (by omega : i.val + d + (11 - d) = i.val + 11), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
    have hbi := Equiv.sum_comp e (fun i : Fin 11 => if G.Adj (f i) (f (shiftBy d i)) then 1 else 0)
    rw [Finset.card_filter, ← hbi]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hback : shiftBy d (shiftBy (11 - d) i) = i := e.left_inv i
    simp [e, hback, SimpleGraph.adj_comm]
  have hdec : ∑ i : Fin 11, (Finset.univ.filter (fun j : Fin 11 => G.Adj (f i) (f j))).card ≤
      22 + 2 * S2.card + 2 * S4.card + 2 * S5.card := by
    have hTot := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hRow i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hTot
    have s9 : (∑ i : Fin 11, if G.Adj (f i) (f (shiftBy 9 i)) then 1 else 0) = S2.card := hSymSum 2 (by omega)
    have s7 : (∑ i : Fin 11, if G.Adj (f i) (f (shiftBy 7 i)) then 1 else 0) = S4.card := hSymSum 4 (by omega)
    have s6 : (∑ i : Fin 11, if G.Adj (f i) (f (shiftBy 6 i)) then 1 else 0) = S5.card := hSymSum 5 (by omega)
    rw [s9, s7, s6] at hTot
    have c2 : (∑ i : Fin 11, if G.Adj (f i) (f (shiftBy 2 i)) then 1 else 0) = S2.card := by rw [← Finset.card_filter]
    have c4 : (∑ i : Fin 11, if G.Adj (f i) (f (shiftBy 4 i)) then 1 else 0) = S4.card := by rw [← Finset.card_filter]
    have c5 : (∑ i : Fin 11, if G.Adj (f i) (f (shiftBy 5 i)) then 1 else 0) = S5.card := by rw [← Finset.card_filter]
    rw [c2, c4, c5] at hTot
    omega
  have hS2 : S2.card ≤ 2 := by
    apply card_le_two_of_only_adj (by omega) S2
    intro i hi s hs2 hs9 hi2
    have h1 := (Finset.mem_filter.mp hi).2
    have h2_raw := (Finset.mem_filter.mp hi2).2
    have h2 : G.Adj (f ⟨(i.val + s) % 11, Nat.mod_lt _ (by omega)⟩)
                    (f ⟨(i.val + (s + 2)) % 11, Nat.mod_lt _ (by omega)⟩) := by
      have heq : shiftBy 2 ⟨(i.val + s) % 11, Nat.mod_lt _ (by omega)⟩ =
          ⟨(i.val + (s + 2)) % 11, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [shiftBy]; rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [← heq]; exact h2_raw
    exact h9 (cycle_of_two_chords_disjoint (by omega) (by omega) hs2 (by omega) (by omega) f i h1 h2)
  have hAdjOfMem : ∀ (d : ℕ) (r x : Fin 11),
      (⟨(r.val + x.val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈
        Finset.univ.filter (fun i : Fin 11 => G.Adj (f i) (f (shiftBy d i))) →
      G.Adj (f ⟨(r.val + x.val) % 11, Nat.mod_lt _ (by omega)⟩)
            (f ⟨(r.val + (x.val + d) % 11) % 11, Nat.mod_lt _ (by omega)⟩) := by
    intro d r x hx
    have h := (Finset.mem_filter.mp hx).2
    have heq : shiftBy d ⟨(r.val + x.val) % 11, Nat.mod_lt _ (by omega)⟩ =
        ⟨(r.val + (x.val + d) % 11) % 11, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp [shiftBy]; rw [Nat.mod_add_mod, mod_add_mod_right, Nat.add_assoc]
    rw [← heq]; exact h
  have hNo4_step2 : ∀ i : Fin 11, i ∈ S4 → shiftBy 2 i ∉ S4 := by
    intro i hi hi2
    have h1 := (Finset.mem_filter.mp hi).2
    have h2_raw := (Finset.mem_filter.mp hi2).2
    have h2 : G.Adj (f ⟨(i.val + 2) % 11, Nat.mod_lt _ (by omega)⟩)
                    (f ⟨(i.val + (2 + 4)) % 11, Nat.mod_lt _ (by omega)⟩) := by
      have heq : shiftBy 4 ⟨(i.val + 2) % 11, Nat.mod_lt _ (by omega)⟩ =
          ⟨(i.val + (2 + 4)) % 11, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [shiftBy]; rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [← heq]; exact h2_raw
    exact h9 (cycle_of_two_chords_crossing (by omega) (by omega) (by omega) (by omega) (by omega) f i h1 h2)
  have hNo5_step2 : ∀ i : Fin 11, i ∈ S5 → shiftBy 2 i ∉ S5 := by
    intro i hi hi2
    have h1 := (Finset.mem_filter.mp hi).2
    have h2_raw := (Finset.mem_filter.mp hi2).2
    have h2 : G.Adj (f ⟨(i.val + 2) % 11, Nat.mod_lt _ (by omega)⟩)
                    (f ⟨(i.val + (2 + 5)) % 11, Nat.mod_lt _ (by omega)⟩) := by
      have heq : shiftBy 5 ⟨(i.val + 2) % 11, Nat.mod_lt _ (by omega)⟩ =
          ⟨(i.val + (2 + 5)) % 11, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [shiftBy]; rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [← heq]; exact h2_raw
    exact h9 (cycle_of_two_chords_crossing (by omega) (by omega) (by omega) (by omega) (by omega) f i h1 h2)
  have hPat : ∀ (r : Fin 11) (chords : List (ℕ × Fin 11)) (seq : List (Fin 11)),
      checkC11Pat chords seq = true →
      (∀ p ∈ chords, (p.1 = 4 ∧ (⟨(r.val + p.2.val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S4) ∨
                     (p.1 = 5 ∧ (⟨(r.val + p.2.val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S5)) →
      False := by
    intro r chords seq hchk hmem
    apply h9
    refine cycle9_of_checkC11Pat f r chords seq hchk (fun p hp => ?_)
    rcases hmem p hp with ⟨hd, hm⟩ | ⟨hd, hm⟩
    · rw [hd]; exact hAdjOfMem 4 r p.2 hm
    · rw [hd]; exact hAdjOfMem 5 r p.2 hm
  have hBitSh : ∀ (r : Fin 11) (S : Finset (Fin 11)) (i : ℕ),
      maskBit11 (finsetToMask11 (shiftFinset11 r S)) i = true →
      (⟨(r.val + i % 11) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S := by
    intro r S i hb
    have hk : (⟨i % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ shiftFinset11 r S := by
      apply (maskBit11_finsetToMask11 (shiftFinset11 r S) ⟨i % 11, Nat.mod_lt _ (by omega)⟩).mp
      simpa [maskBit11, Nat.mod_mod] using hb
    exact (Finset.mem_filter.mp hk).2
  have hOkM4 : ∀ r : Fin 11, noStep2_11 (finsetToMask11 (shiftFinset11 r S4)) = true := by
    intro r; unfold noStep2_11; rw [List.all_eq_true]; intro i _
    apply not_and_of_imp; intro hb1 hb2
    have h1 := hBitSh r S4 i hb1
    have h2 := hBitSh r S4 (i + 2) hb2
    have heq : shiftBy 2 ⟨(r.val + i % 11) % 11, Nat.mod_lt _ (by omega)⟩ =
        ⟨(r.val + (i + 2) % 11) % 11, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp [shiftBy]; rw [Nat.mod_add_mod, mod_add_mod_right, Nat.add_assoc]
      rw [Nat.add_mod r.val (i % 11 + 2), Nat.add_mod r.val (i + 2)]
      congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact hNo4_step2 _ h1 (heq ▸ h2)
  have hOkM5 : ∀ r : Fin 11, okM5_11 (finsetToMask11 (shiftFinset11 r S5)) = true := by
    intro r; unfold okM5_11; rw [Bool.and_eq_true]; constructor
    · unfold noStep2_11; rw [List.all_eq_true]; intro i _
      apply not_and_of_imp; intro hb1 hb2
      have h1 := hBitSh r S5 i hb1
      have h2 := hBitSh r S5 (i + 2) hb2
      have heq : shiftBy 2 ⟨(r.val + i % 11) % 11, Nat.mod_lt _ (by omega)⟩ =
          ⟨(r.val + (i + 2) % 11) % 11, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [shiftBy]; rw [Nat.mod_add_mod, mod_add_mod_right, Nat.add_assoc]
        rw [Nat.add_mod r.val (i % 11 + 2), Nat.add_mod r.val (i + 2)]
        congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact hNo5_step2 _ h1 (heq ▸ h2)
    · rw [List.all_eq_true]; intro i _
      apply not_and3_of_imp; intro h0 h1 h48
      let r' : Fin 11 := ⟨(r.val + i % 11) % 11, Nat.mod_lt _ (by omega)⟩
      have hm : ∀ k : ℕ, maskBit11 (finsetToMask11 (shiftFinset11 r S5)) (i + k) = true →
          (⟨(r'.val + k % 11) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S5 := by
        intro k hk
        have hraw := hBitSh r S5 (i + k) hk
        have heq : (⟨(r'.val + k % 11) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) =
            ⟨(r.val + (i + k) % 11) % 11, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp [r']
          rw [Nat.mod_add_mod, mod_add_mod_right, mod_add_mod_right, Nat.add_assoc,
              Nat.add_mod r.val (i % 11 + k), Nat.add_mod r.val (i + k)]
          congr 1; rw [Nat.mod_add_mod]
        exact heq ▸ hraw
      have m0 : (⟨(r'.val + (0 : Fin 11).val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S5 := by
        simpa using hm 0 h0
      have m1 : (⟨(r'.val + (1 : Fin 11).val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S5 := by
        simpa using hm 1 h1
      rcases Bool.or_eq_true _ _ |>.mp h48 with h4 | h8
      · have m4 : (⟨(r'.val + (4 : Fin 11).val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S5 := by
          simpa using hm 4 h4
        exact hPat r' [(5, 0), (5, 1), (5, 4)] [0, 10, 9, 4, 3, 2, 1, 6, 5] (by decide) (by
          intro p hp; simp at hp; rcases hp with rfl | rfl | rfl
          · exact Or.inr ⟨rfl, m0⟩
          · exact Or.inr ⟨rfl, m1⟩
          · exact Or.inr ⟨rfl, m4⟩)
      · have m8 : (⟨(r'.val + (8 : Fin 11).val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S5 := by
          simpa using hm 8 h8
        exact hPat r' [(5, 0), (5, 1), (5, 8)] [0, 5, 4, 3, 2, 8, 7, 6, 1] (by decide) (by
          intro p hp; simp at hp; rcases hp with rfl | rfl | rfl
          · exact Or.inr ⟨rfl, m0⟩
          · exact Or.inr ⟨rfl, m1⟩
          · exact Or.inr ⟨rfl, m8⟩)
  have hS5 : S5.card ≤ 4 := by
    let m5 := finsetToMask11 (shiftFinset11 0 S5)
    have hok : okM5_11 m5 = true := hOkM5 0
    have hall := of_allLt2048 c5_mask_le_4 (finsetToMask11_lt (shiftFinset11 0 S5))
    change (!okM5_11 m5 || decide (maskPop11 m5 ≤ 4)) = true at hall
    simp only [hok, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hall
    rw [maskPop11_finsetToMask11, card_shiftFinset11] at hall
    exact hall
  have hS45 : S4.card + S5.card ≤ 6 := by
    by_cases h4le2 : S4.card ≤ 2
    · omega
    · have h4ne : S4.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨r, hr⟩ := h4ne
      let S4' := shiftFinset11 r S4
      let S5' := shiftFinset11 r S5
      let m4 := finsetToMask11 S4'
      let m5 := finsetToMask11 S5'
      have hm4_lt : m4 < 2048 := finsetToMask11_lt _
      have hm5_lt : m5 < 2048 := finsetToMask11_lt _
      have hm4_pop : maskPop11 m4 = S4.card := by rw [maskPop11_finsetToMask11, card_shiftFinset11]
      have hm5_pop : maskPop11 m5 = S5.card := by rw [maskPop11_finsetToMask11, card_shiftFinset11]
      have h0_in : maskBit11 m4 0 = true := by
        have hmem : (0 : Fin 11) ∈ S4' := by
          simp [S4', shiftFinset11, Nat.mod_eq_of_lt r.isLt, hr]
        exact (maskBit11_finsetToMask11 S4' 0).mpr hmem
      have hPair : okM4M5Pair_11 m4 m5 = true := by
        unfold okM4M5Pair_11; rw [List.all_eq_true]; intro i _
        let r' : Fin 11 := ⟨(r.val + i % 11) % 11, Nat.mod_lt _ (by omega)⟩
        have hm4k : ∀ k : ℕ, maskBit11 m4 (i + k) = true →
            (⟨(r'.val + k % 11) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S4 := by
          intro k hk
          have hraw := hBitSh r S4 (i + k) hk
          have heq : (⟨(r'.val + k % 11) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) =
              ⟨(r.val + (i + k) % 11) % 11, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp [r']
            rw [Nat.mod_add_mod, mod_add_mod_right, mod_add_mod_right, Nat.add_assoc,
                Nat.add_mod r.val (i % 11 + k), Nat.add_mod r.val (i + k)]
            congr 1; rw [Nat.mod_add_mod]
          exact heq ▸ hraw
        have hm5k : ∀ k : ℕ, maskBit11 m5 (i + k) = true →
            (⟨(r'.val + k % 11) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S5 := by
          intro k hk
          have hraw := hBitSh r S5 (i + k) hk
          have heq : (⟨(r'.val + k % 11) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) =
              ⟨(r.val + (i + k) % 11) % 11, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp [r']
            rw [Nat.mod_add_mod, mod_add_mod_right, mod_add_mod_right, Nat.add_assoc,
                Nat.add_mod r.val (i % 11 + k), Nat.add_mod r.val (i + k)]
            congr 1; rw [Nat.mod_add_mod]
          exact heq ▸ hraw
        rw [Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · apply not_and_of_imp; intro h0 h37
          rcases Bool.or_eq_true _ _ |>.mp h37 with h3 | h7
          · exact hPat r' [(4, 0), (5, 3)] [0, 4, 5, 6, 7, 8, 3, 2, 1] (by decide) (by
              intro p hp; simp at hp; rcases hp with rfl | rfl
              · exact Or.inl ⟨rfl, by simpa using hm4k 0 h0⟩
              · exact Or.inr ⟨rfl, by simpa using hm5k 3 h3⟩)
          · exact hPat r' [(4, 0), (5, 7)] [0, 10, 9, 8, 7, 1, 2, 3, 4] (by decide) (by
              intro p hp; simp at hp; rcases hp with rfl | rfl
              · exact Or.inl ⟨rfl, by simpa using hm4k 0 h0⟩
              · exact Or.inr ⟨rfl, by simpa using hm5k 7 h7⟩)
        · apply not_and3_of_imp; intro h0 h1 h5
          exact hPat r' [(4, 0), (5, 1), (5, 5)] [0, 4, 5, 10, 9, 8, 7, 6, 1] (by decide) (by
            intro p hp; simp at hp; rcases hp with rfl | rfl | rfl
            · exact Or.inl ⟨rfl, by simpa using hm4k 0 h0⟩
            · exact Or.inr ⟨rfl, by simpa using hm5k 1 h1⟩
            · exact Or.inr ⟨rfl, by simpa using hm5k 5 h5⟩)
        · apply not_and3_of_imp; intro h0 h1 hrest
          rcases Bool.or_eq_true _ _ |>.mp hrest with h101 | h2
          · rcases Bool.or_eq_true _ _ |>.mp h101 with h10 | hb1
            · exact hPat r' [(4, 0), (4, 1), (5, 10)] [0, 4, 10, 9, 8, 7, 6, 5, 1] (by decide) (by
                intro p hp; simp at hp; rcases hp with rfl | rfl | rfl
                · exact Or.inl ⟨rfl, by simpa using hm4k 0 h0⟩
                · exact Or.inl ⟨rfl, by simpa using hm4k 1 h1⟩
                · exact Or.inr ⟨rfl, by simpa using hm5k 10 h10⟩)
            · exact hPat r' [(4, 0), (4, 1), (5, 1)] [0, 10, 9, 8, 7, 6, 1, 5, 4] (by decide) (by
                intro p hp; simp at hp; rcases hp with rfl | rfl | rfl
                · exact Or.inl ⟨rfl, by simpa using hm4k 0 h0⟩
                · exact Or.inl ⟨rfl, by simpa using hm4k 1 h1⟩
                · exact Or.inr ⟨rfl, by simpa using hm5k 1 hb1⟩)
          · exact hPat r' [(4, 0), (4, 1), (5, 2)] [0, 10, 9, 8, 7, 2, 1, 5, 4] (by decide) (by
              intro p hp; simp at hp; rcases hp with rfl | rfl | rfl
              · exact Or.inl ⟨rfl, by simpa using hm4k 0 h0⟩
              · exact Or.inl ⟨rfl, by simpa using hm4k 1 h1⟩
              · exact Or.inr ⟨rfl, by simpa using hm5k 2 h2⟩)
      have hm4_mem : m4 ∈ validM4_0_11 := by
        apply mem_filterLt2048 hm4_lt
        have h3 : decide (3 ≤ maskPop11 m4) = true := decide_eq_true (by omega)
        simp [h0_in, h3]; exact hOkM4 r
      have hPair0 := List.all_eq_true.mp hPair 0 (List.mem_range.mpr (by omega))
      simp only [h0_in, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Nat.zero_add] at hPair0
      have hm5_mem : m5 ∈ validM5_0_11 := by
        apply mem_filterLt2048 hm5_lt
        simp [hPair0.1.1.1, hPair0.1.1.2]; exact hOkM5 r
      have hres := List.all_eq_true.mp (List.all_eq_true.mp c4_c5_mask_le_6 m4 hm4_mem) m5 hm5_mem
      simp only [hPair, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hres
      omega
  omega

/-! ### Section 4: `deg_{C_11}(v) = 5` Structure, Zero Chords, and Neighbor Bound (`deg <= 2`) -/

def noStep4_11 (m : ℕ) : Bool :=
  (List.range 11).all (fun i => !(maskBit11 m i && maskBit11 m (i + 4)))

def hasDeg5Shift_11 (m : ℕ) : Bool :=
  (List.range 11).any (fun r =>
    maskBit11 m r && maskBit11 m (r + 2) && maskBit11 m (r + 5) &&
    maskBit11 m (r + 8) && maskBit11 m (r + 10))

lemma deg5_mask_struct_11 :
    allLt2048 (fun m =>
      !(noStep4_11 m && decide (5 ≤ maskPop11 m)) || hasDeg5Shift_11 m) = true := by decide

/-- Any external vertex `v` with `deg_{C_11}(v) >= 5` attaches at a rotation of `{0, 2, 5, 8, 10}`. -/
lemma ext_deg_C11_eq5_struct {V : Type*} {G : SimpleGraph V}
    (h9 : ¬ (cycleGraph 9 ⊑ G)) (f : Copy (cycleGraph 11) G)
    (v : V) (hv : ∀ i : Fin 11, f i ≠ v)
    (h5 : 5 ≤ (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card) :
    ∃ r : Fin 11,
      G.Adj v (f ⟨(r.val + 0) % 11, Nat.mod_lt _ (by omega)⟩) ∧
      G.Adj v (f ⟨(r.val + 2) % 11, Nat.mod_lt _ (by omega)⟩) ∧
      G.Adj v (f ⟨(r.val + 5) % 11, Nat.mod_lt _ (by omega)⟩) ∧
      G.Adj v (f ⟨(r.val + 8) % 11, Nat.mod_lt _ (by omega)⟩) ∧
      G.Adj v (f ⟨(r.val + 10) % 11, Nat.mod_lt _ (by omega)⟩) := by
  let S := Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))
  let m := finsetToMask11 S
  have hv_nmem : v ∉ Set.range f := by rintro ⟨i, hi⟩; exact hv i hi
  have hno4 : noStep4_11 m = true := by
    unfold noStep4_11; rw [List.all_eq_true]; intro i _
    apply not_and_of_imp; intro hb1 hb2
    have hi1 : (⟨i % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S :=
      (maskBit11_finsetToMask11 S ⟨i % 11, Nat.mod_lt _ (by omega)⟩).mp (by simpa [maskBit11, Nat.mod_mod] using hb1)
    have hi2 : (⟨(i + 4) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S :=
      (maskBit11_finsetToMask11 S ⟨(i + 4) % 11, Nat.mod_lt _ (by omega)⟩).mp (by simpa [maskBit11, Nat.mod_mod] using hb2)
    have ha1 := (Finset.mem_filter.mp hi1).2
    have ha2_raw := (Finset.mem_filter.mp hi2).2
    have ha2 : G.Adj v (f ⟨((i % 11) + 4) % 11, Nat.mod_lt _ (by omega)⟩) := by
      have heq : (⟨((i % 11) + 4) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) =
          ⟨(i + 4) % 11, Nat.mod_lt _ (by omega)⟩ := by apply Fin.ext; dsimp; rw [Nat.mod_add_mod]
      rw [heq]; exact ha2_raw
    exact h9 (cycle_of_ext_ccw (by omega) f hv_nmem ⟨i % 11, Nat.mod_lt _ (by omega)⟩ (by omega) (by omega) ha1 ha2)
  have hpop : 5 ≤ maskPop11 m := by rw [maskPop11_finsetToMask11]; exact h5
  have hall := of_allLt2048 deg5_mask_struct_11 (finsetToMask11_lt S)
  change (!(noStep4_11 m && decide (5 ≤ maskPop11 m)) || hasDeg5Shift_11 m) = true at hall
  simp only [hno4, hpop, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at hall
  unfold hasDeg5Shift_11 at hall
  rw [List.any_eq_true] at hall
  obtain ⟨r, hr_mem, hr_ok⟩ := hall
  have hr_lt : r < 11 := List.mem_range.mp hr_mem
  simp only [Bool.and_eq_true] at hr_ok
  rcases hr_ok with ⟨⟨⟨⟨b0, b2⟩, b5⟩, b8⟩, b10⟩
  have hget : ∀ k : ℕ, maskBit11 m (r + k) = true →
      G.Adj v (f ⟨(r + k) % 11, Nat.mod_lt _ (by omega)⟩) := by
    intro k hk
    have hmem : (⟨(r + k) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S :=
      (maskBit11_finsetToMask11 S ⟨(r + k) % 11, Nat.mod_lt _ (by omega)⟩).mp (by simpa [maskBit11, Nat.mod_mod] using hk)
    exact (Finset.mem_filter.mp hmem).2
  exact ⟨⟨r, hr_lt⟩, hget 0 (by simpa using b0), hget 2 b2, hget 5 b5, hget 8 b8, hget 10 b10⟩

def c11ExtChordWitness : Fin 44 → List (Fin 12)
  | ⟨0, _⟩ => [0, 11, 8, 7, 6, 5, 4, 3, 2]
  | ⟨1, _⟩ => [0, 11, 8, 7, 6, 5, 4, 3, 1]
  | ⟨2, _⟩ => [0, 11, 8, 7, 6, 5, 4, 2, 1]
  | ⟨3, _⟩ => [0, 11, 8, 7, 6, 5, 3, 2, 1]
  | ⟨4, _⟩ => [0, 11, 8, 7, 6, 4, 3, 2, 1]
  | ⟨5, _⟩ => [0, 11, 8, 7, 5, 4, 3, 2, 1]
  | ⟨6, _⟩ => [0, 11, 8, 6, 5, 4, 3, 2, 1]
  | ⟨7, _⟩ => [0, 10, 9, 7, 6, 5, 11, 2, 1]
  | ⟨8, _⟩ => [0, 10, 8, 11, 5, 4, 3, 2, 1]
  | ⟨9, _⟩ => [0, 9, 10, 11, 5, 4, 3, 2, 1]
  | ⟨10, _⟩ => [0, 11, 5, 6, 7, 8, 9, 10, 1]
  | ⟨11, _⟩ => [0, 10, 11, 8, 7, 6, 5, 4, 3]
  | ⟨12, _⟩ => [0, 10, 11, 8, 7, 6, 5, 4, 1]
  | ⟨13, _⟩ => [0, 11, 2, 5, 6, 7, 8, 9, 10]
  | ⟨14, _⟩ => [0, 11, 2, 3, 6, 7, 8, 9, 10]
  | ⟨15, _⟩ => [0, 11, 5, 6, 7, 4, 3, 2, 1]
  | ⟨16, _⟩ => [0, 11, 2, 3, 4, 5, 8, 9, 10]
  | ⟨17, _⟩ => [0, 11, 2, 3, 4, 5, 6, 9, 10]
  | ⟨18, _⟩ => [0, 11, 2, 3, 4, 5, 6, 7, 10]
  | ⟨19, _⟩ => [0, 11, 2, 3, 4, 5, 6, 7, 8]
  | ⟨20, _⟩ => [0, 11, 5, 4, 3, 2, 1, 9, 10]
  | ⟨21, _⟩ => [2, 10, 11, 8, 7, 6, 5, 4, 3]
  | ⟨22, _⟩ => [0, 11, 10, 9, 8, 7, 6, 5, 4]
  | ⟨23, _⟩ => [0, 11, 10, 9, 8, 7, 6, 5, 1]
  | ⟨24, _⟩ => [0, 11, 10, 9, 8, 7, 6, 2, 1]
  | ⟨25, _⟩ => [0, 11, 10, 9, 8, 7, 3, 2, 1]
  | ⟨26, _⟩ => [0, 11, 10, 9, 8, 4, 3, 2, 1]
  | ⟨27, _⟩ => [0, 11, 10, 9, 5, 4, 3, 2, 1]
  | ⟨28, _⟩ => [0, 11, 10, 6, 5, 4, 3, 2, 1]
  | ⟨29, _⟩ => [0, 10, 11, 2, 3, 4, 5, 6, 7]
  | ⟨30, _⟩ => [1, 8, 9, 10, 11, 5, 4, 3, 2]
  | ⟨31, _⟩ => [0, 11, 5, 6, 7, 8, 9, 2, 1]
  | ⟨32, _⟩ => [0, 11, 8, 7, 6, 5, 4, 3, 10]
  | ⟨33, _⟩ => [0, 10, 9, 8, 11, 2, 3, 4, 5]
  | ⟨34, _⟩ => [0, 11, 2, 1, 6, 7, 8, 9, 10]
  | ⟨35, _⟩ => [2, 7, 8, 9, 10, 11, 5, 4, 3]
  | ⟨36, _⟩ => [0, 11, 5, 6, 7, 8, 3, 2, 1]
  | ⟨37, _⟩ => [0, 11, 8, 7, 6, 5, 4, 9, 10]
  | ⟨38, _⟩ => [0, 10, 5, 6, 7, 8, 11, 2, 1]
  | ⟨39, _⟩ => [0, 6, 7, 8, 9, 10, 11, 2, 1]
  | ⟨40, _⟩ => [0, 11, 2, 3, 4, 5, 6, 7, 1]
  | ⟨41, _⟩ => [0, 11, 5, 4, 3, 2, 8, 9, 10]
  | ⟨42, _⟩ => [0, 10, 9, 3, 4, 5, 11, 2, 1]
  | ⟨43, _⟩ => [0, 11, 8, 9, 10, 4, 3, 2, 1]
  | _ => []

def isV5Nbr (x : ℕ) : Bool := x == 0 || x == 2 || x == 5 || x == 8 || x == 10

def isC11ExtEdge (idx : Fin 44) (a b : Fin 12) : Bool :=
  let d := idx.val / 11 + 2
  let i := idx.val % 11
  let j := (i + d) % 11
  if a.val == 11 then b.val < 11 && isV5Nbr b.val
  else if b.val == 11 then a.val < 11 && isV5Nbr a.val
  else ((a.val + 1) % 11 == b.val || (b.val + 1) % 11 == a.val) ||
       ((a.val == i && b.val == j) || (b.val == i && a.val == j))

def checkC11ExtWitness (idx : Fin 44) : Bool :=
  let seq := c11ExtChordWitness idx
  decide (seq.length = 9) &&
  seq.Nodup &&
  (List.finRange 9).all (fun t =>
    isC11ExtEdge idx (seq.getD t.val 0) (seq.getD ((t.val + 1) % 9) 0))

lemma all_c11ExtWitness_ok : (List.finRange 44).all checkC11ExtWitness = true := by decide

/-- If an external vertex `v` has `deg_{C_11}(v) >= 5`, then `C_11` has ZERO chords (`sum deg <= 22`). -/
lemma ext_deg_C11_eq5_no_chord {V : Type*} {G : SimpleGraph V}
    (h9 : ¬ (cycleGraph 9 ⊑ G)) (f : Copy (cycleGraph 11) G)
    (v : V) (hv : ∀ i : Fin 11, f i ≠ v)
    (h5 : 5 ≤ (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card) :
    ∑ i : Fin 11, (Finset.univ.filter (fun j : Fin 11 => G.Adj (f i) (f j))).card ≤ 22 := by
  obtain ⟨r, hv0, hv2, hv5, hv8, hv10⟩ := ext_deg_C11_eq5_struct h9 f v hv h5
  let emb : Fin 12 → V := fun x =>
    if h : x.val < 11 then f ⟨(r.val + x.val) % 11, Nat.mod_lt _ (by omega)⟩ else v
  have hemb_inj : Function.Injective emb := by
    intro a b hEq
    dsimp only [emb] at hEq
    split_ifs at hEq with ha hb hb
    · have hmod := congrArg Fin.val (f.injective hEq)
      exact Fin.ext (mod_add_cancel r.isLt ha hb hmod)
    · exact False.elim (hv _ hEq)
    · exact False.elim (hv _ hEq.symm)
    · exact Fin.ext (by omega)
  have hv_adj : ∀ k : ℕ, k < 11 → isV5Nbr k = true → G.Adj v (f ⟨(r.val + k) % 11, Nat.mod_lt _ (by omega)⟩) := by
    intro k hk hnbr
    simp only [isV5Nbr, Bool.or_eq_true, beq_iff_eq] at hnbr
    rcases hnbr with (((rfl | rfl) | rfl) | rfl) | rfl
    · exact hv0
    · exact hv2
    · exact hv5
    · exact hv8
    · exact hv10
  have hNoChord : ∀ (d i : ℕ), 2 ≤ d → d ≤ 5 → i < 11 →
      ¬ G.Adj (f ⟨(r.val + i) % 11, Nat.mod_lt _ (by omega)⟩)
              (f ⟨(r.val + (i + d) % 11) % 11, Nat.mod_lt _ (by omega)⟩) := by
    intro d i hd2 hd5 hi hadj
    let idx : Fin 44 := ⟨11 * (d - 2) + i, by omega⟩
    let seq := c11ExtChordWitness idx
    have hchk := List.all_eq_true.mp all_c11ExtWitness_ok idx (List.mem_finRange idx)
    unfold checkC11ExtWitness at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
    rcases hchk with ⟨⟨hlen, hnd⟩, hsteps⟩
    change seq.length = 9 at hlen
    change seq.Nodup at hnd
    apply h9
    refine copy_cycleGraph_of_fn (by omega) (fun t : Fin 9 => emb (seq.getD t.val 0)) ?_ ?_
    · intro t1 t2 hEq
      have hget := hemb_inj hEq
      have h1 : seq.getD t1.val 0 = seq[t1.val]'(by omega) := List.getD_eq_getElem seq 0 (by omega)
      have h2 : seq.getD t2.val 0 = seq[t2.val]'(by omega) := List.getD_eq_getElem seq 0 (by omega)
      rw [h1, h2] at hget
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hget)
    · intro t
      have he := hsteps t (List.mem_finRange t)
      set a := seq.getD t.val 0
      set b := seq.getD ((t.val + 1) % 9) 0
      unfold isC11ExtEdge at he
      have hd_eq : idx.val / 11 + 2 = d := by dsimp [idx]; omega
      have hi_eq : idx.val % 11 = i := by dsimp [idx]; omega
      rw [hd_eq, hi_eq] at he
      dsimp only [emb]
      by_cases ha11 : a.val = 11
      · simp only [ha11, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at he
        simp only [show ¬ a.val < 11 by omega, ↓reduceDIte, he.1]
        exact hv_adj b.val he.1 he.2
      · simp only [show (a.val == 11) = false from beq_false_of_ne ha11, Bool.false_eq_true, ↓reduceIte] at he
        by_cases hb11 : b.val = 11
        · simp only [hb11, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at he
          simp only [show ¬ b.val < 11 by omega, ↓reduceDIte, he.1]
          exact (hv_adj a.val he.1 he.2).symm
        · simp only [show (b.val == 11) = false from beq_false_of_ne hb11, Bool.false_eq_true, ↓reduceIte] at he
          have ha_lt : a.val < 11 := by omega
          have hb_lt : b.val < 11 := by omega
          simp only [ha_lt, hb_lt, ↓reduceDIte]
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
          rcases he with (h1 | h2) | (⟨ha_i, hb_j⟩ | ⟨hb_i, ha_j⟩)
          · have hst := copy_adj_step (by omega) f ⟨(r.val + a.val) % 11, Nat.mod_lt _ (by omega)⟩
            have heq : (⟨((r.val + a.val) % 11 + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) =
                ⟨(r.val + b.val) % 11, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; rw [mod_add_step_eq, ← h1, mod_add_mod_right]
            rw [← heq]; exact hst
          · have hst := copy_adj_step (by omega) f ⟨(r.val + b.val) % 11, Nat.mod_lt _ (by omega)⟩
            have heq : (⟨((r.val + b.val) % 11 + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) =
                ⟨(r.val + a.val) % 11, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; rw [mod_add_step_eq, ← h2, mod_add_mod_right]
            rw [← heq]; exact hst.symm
          · rw [ha_i, hb_j]; exact hadj
          · rw [ha_j, hb_i]; exact hadj.symm
  have hRow : ∀ x : Fin 11, (Finset.univ.filter (fun y : Fin 11 => G.Adj (f x) (f y))).card ≤ 2 := by
    intro x
    let p1 : Fin 11 := ⟨(x.val + 1) % 11, Nat.mod_lt _ (by omega)⟩
    let pm : Fin 11 := ⟨(x.val + 10) % 11, Nat.mod_lt _ (by omega)⟩
    have hsub : Finset.univ.filter (fun y : Fin 11 => G.Adj (f x) (f y)) ⊆ {p1, pm} := by
      intro y hy
      have hadj := (Finset.mem_filter.mp hy).2
      have hne : x ≠ y := fun h => G.ne_of_adj hadj (congrArg f h)
      set a := (y.val + 11 - x.val) % 11
      have ha_lt : a < 11 := Nat.mod_lt _ (by omega)
      have hy_eq : y = ⟨(x.val + a) % 11, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [a]
        rw [mod_add_mod_right, (by omega : x.val + (y.val + 11 - x.val) = y.val + 11), Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
      have ha0 : a ≠ 0 := by
        intro h0; apply hne; rw [hy_eq]; apply Fin.ext; simp [h0, Nat.mod_eq_of_lt x.isLt]
      by_cases h1 : a = 1
      · exact Finset.mem_insert.mpr (Or.inl (by rw [hy_eq, h1]))
      · by_cases h10 : a = 10
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by rw [hy_eq, h10])))
        · exfalso
          by_cases hle5 : a ≤ 5
          · set i := (x.val + 11 - r.val) % 11
            have hx_eq : (⟨(r.val + i) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = x := by
              apply Fin.ext; dsimp [i]
              rw [mod_add_mod_right, (by omega : r.val + (x.val + 11 - r.val) = x.val + 11), Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
            have hy_eq2 : (⟨(r.val + (i + a) % 11) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = y := by
              rw [hy_eq]; apply Fin.ext; dsimp [i]
              rw [mod_add_mod_right]
              have h1 : (r.val + ((x.val + 11 - r.val) % 11 + a)) % 11 =
                  ((r.val + (x.val + 11 - r.val) % 11) % 11 + a) % 11 := by
                rw [Nat.mod_add_mod, Nat.add_assoc]
              rw [h1]
              have h2 : (r.val + (x.val + 11 - r.val) % 11) % 11 = x.val := congrArg Fin.val hx_eq
              rw [h2]
            exact hNoChord a i (by omega) hle5 (Nat.mod_lt _ (by omega)) (by rw [hx_eq, hy_eq2]; exact hadj)
          · set d := 11 - a
            set i := (y.val + 11 - r.val) % 11
            have hy_eq2 : (⟨(r.val + i) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = y := by
              apply Fin.ext; dsimp [i]
              rw [mod_add_mod_right, (by omega : r.val + (y.val + 11 - r.val) = y.val + 11), Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
            have hx_eq : (⟨(r.val + (i + d) % 11) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = x := by
              apply Fin.ext; dsimp [i, d]
              rw [mod_add_mod_right]
              have h1 : (r.val + ((y.val + 11 - r.val) % 11 + (11 - a))) % 11 =
                  ((r.val + (y.val + 11 - r.val) % 11) % 11 + (11 - a)) % 11 := by
                rw [Nat.mod_add_mod, Nat.add_assoc]
              rw [h1]
              have h2 : (r.val + (y.val + 11 - r.val) % 11) % 11 = y.val := congrArg Fin.val hy_eq2
              rw [h2, hy_eq]; dsimp
              rw [Nat.mod_add_mod, (by omega : x.val + a + (11 - a) = x.val + 11), Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
            exact hNoChord d i (by omega) (by omega) (Nat.mod_lt _ (by omega)) (by rw [hy_eq2, hx_eq]; exact hadj.symm)
    exact le_trans (Finset.card_le_card hsub) (by
      calc _ ≤ ({pm} : Finset (Fin 11)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp)
  calc ∑ i : Fin 11, (Finset.univ.filter (fun j : Fin 11 => G.Adj (f i) (f j))).card
      ≤ ∑ _i : Fin 11, 2 := Finset.sum_le_sum (fun i _ => hRow i)
    _ = 22 := by simp

/-- Helper: two adjacent external vertices `v, u` with neighbors `f a, f b` at clockwise arc 6 on `C_11` give `C_9`. -/
lemma cycle9_of_adj_ext_arc6 {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 11) G) (v u : V)
    (hv : ∀ i : Fin 11, f i ≠ v) (hu : ∀ i : Fin 11, f i ≠ u) (hvu : G.Adj v u)
    (a : Fin 11) (hav : G.Adj v (f a))
    (hbu : G.Adj u (f ⟨(a.val + 6) % 11, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph 9 ⊑ G := by
  let xs : Fin 9 → V := fun t =>
    if t.val = 0 then v
    else if t.val ≤ 7 then f ⟨(a.val + (t.val - 1)) % 11, Nat.mod_lt _ (by omega)⟩
    else u
  have hne_vu : v ≠ u := G.ne_of_adj hvu
  refine copy_cycleGraph_of_fn (by omega) xs ?_ ?_
  · intro t1 t2 hEq
    dsimp only [xs] at hEq
    split_ifs at hEq with h10 h17 h20 h27 h20' h27' h20'' h27''
    · exact Fin.ext (by omega)
    · exact False.elim (hv _ hEq.symm)
    · exact False.elim (hne_vu hEq)
    · exact False.elim (hv _ hEq)
    · have hmod := congrArg Fin.val (f.injective hEq)
      have hv_eq := mod_add_cancel a.isLt (by omega : t1.val - 1 < 11) (by omega : t2.val - 1 < 11) hmod
      exact Fin.ext (by omega)
    · exact False.elim (hu _ hEq)
    · exact False.elim (hne_vu hEq.symm)
    · exact False.elim (hu _ hEq.symm)
    · exact Fin.ext (by omega)
  · intro t
    dsimp only [xs]
    by_cases ht0 : t.val = 0
    · simp only [ht0, ↓reduceIte, show ¬ (1 : ℕ) = 0 by omega, show (1 : ℕ) ≤ 7 by omega, Nat.sub_self, Nat.add_zero]
      have heq : (⟨a.val % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      rw [heq]; exact hav
    · by_cases ht7 : t.val < 7
      · have hmod : (t.val + 1) % 9 = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [ht0, ↓reduceIte, show t.val ≤ 7 by omega, hmod, show ¬ t.val + 1 = 0 by omega, show t.val + 1 ≤ 7 by omega]
        have hst := copy_adj_step (by omega) f ⟨(a.val + (t.val - 1)) % 11, Nat.mod_lt _ (by omega)⟩
        have heq : (⟨((a.val + (t.val - 1)) % 11 + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) =
            ⟨(a.val + (t.val + 1 - 1)) % 11, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [mod_add_step_eq]; congr 1; omega
        rw [← heq]; exact hst
      · by_cases hteq7 : t.val = 7
        · simp only [hteq7, ↓reduceIte, show ¬ (7 : ℕ) = 0 by omega, show (7 : ℕ) ≤ 7 by omega,
                     show ¬ (8 : ℕ) = 0 by omega, show ¬ (8 : ℕ) ≤ 7 by omega]
          exact hbu.symm
        · have hteq8 : t.val = 8 := by omega
          simp only [hteq8, ↓reduceIte, show ¬ (8 : ℕ) = 0 by omega, show ¬ (8 : ℕ) ≤ 7 by omega]
          exact hvu.symm

/-- Any external neighbor `u` of a deg-5 external vertex `v` on `C_11` has `deg_{C_11}(u) <= 2`. -/
lemma ext_deg_C11_eq5_nbr_le_2 {V : Type*} {G : SimpleGraph V}
    (h9 : ¬ (cycleGraph 9 ⊑ G)) (f : Copy (cycleGraph 11) G)
    (v u : V) (hv : ∀ i : Fin 11, f i ≠ v) (hu : ∀ i : Fin 11, f i ≠ u) (hvu : G.Adj v u)
    (h5 : 5 ≤ (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card) :
    (Finset.univ.filter (fun i : Fin 11 => G.Adj u (f i))).card ≤ 2 := by
  obtain ⟨r, hv0, hv2, hv5, hv8, hv10⟩ := ext_deg_C11_eq5_struct h9 f v hv h5
  let q1 : Fin 11 := ⟨(r.val + 1) % 11, Nat.mod_lt _ (by omega)⟩
  let q9 : Fin 11 := ⟨(r.val + 9) % 11, Nat.mod_lt _ (by omega)⟩
  have hforb : ∀ a b : ℕ, a < 11 → b < 11 →
      G.Adj v (f ⟨(r.val + a) % 11, Nat.mod_lt _ (by omega)⟩) →
      (b = (a + 6) % 11 ∨ a = (b + 6) % 11) →
      ¬ G.Adj u (f ⟨(r.val + b) % 11, Nat.mod_lt _ (by omega)⟩) := by
    intro a b ha hb hva hdist hub
    rcases hdist with rfl | rfl
    · have heq : (⟨((r.val + a) % 11 + 6) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) =
          ⟨(r.val + (a + 6) % 11) % 11, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [Nat.mod_add_mod, mod_add_mod_right, Nat.add_assoc]
      exact h9 (cycle9_of_adj_ext_arc6 f v u hv hu hvu ⟨(r.val + a) % 11, Nat.mod_lt _ (by omega)⟩ hva (heq ▸ hub))
    · have heq : (⟨((r.val + b) % 11 + 6) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) =
          ⟨(r.val + (b + 6) % 11) % 11, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [Nat.mod_add_mod, mod_add_mod_right, Nat.add_assoc]
      exact h9 (cycle9_of_adj_ext_arc6 f u v hu hv hvu.symm ⟨(r.val + b) % 11, Nat.mod_lt _ (by omega)⟩ hub (heq ▸ hva))
  have hsub : Finset.univ.filter (fun i : Fin 11 => G.Adj u (f i)) ⊆ {q1, q9} := by
    intro i hi
    have hui := (Finset.mem_filter.mp hi).2
    set b := (i.val + 11 - r.val) % 11
    have hb_lt : b < 11 := Nat.mod_lt _ (by omega)
    have hi_eq : i = ⟨(r.val + b) % 11, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp [b]
      rw [mod_add_mod_right, (by omega : r.val + (i.val + 11 - r.val) = i.val + 11), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hub : G.Adj u (f ⟨(r.val + b) % 11, Nat.mod_lt _ (by omega)⟩) := hi_eq ▸ hui
    by_cases hb1 : b = 1
    · exact Finset.mem_insert.mpr (Or.inl (by rw [hi_eq, hb1]))
    · by_cases hb9 : b = 9
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by rw [hi_eq, hb9])))
      · exfalso
        have hcases : b = 0 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 10 := by omega
        rcases hcases with hb | hb | hb | hb | hb | hb | hb | hb | hb
        · rw [hb] at hub; exact hforb 5 0 (by omega) (by omega) hv5 (Or.inl rfl) hub
        · rw [hb] at hub; exact hforb 8 2 (by omega) (by omega) hv8 (Or.inr rfl) hub
        · rw [hb] at hub; exact hforb 8 3 (by omega) (by omega) hv8 (Or.inl rfl) hub
        · rw [hb] at hub; exact hforb 10 4 (by omega) (by omega) hv10 (Or.inr rfl) hub
        · rw [hb] at hub; exact hforb 10 5 (by omega) (by omega) hv10 (Or.inl rfl) hub
        · rw [hb] at hub; exact hforb 0 6 (by omega) (by omega) hv0 (Or.inl rfl) hub
        · rw [hb] at hub; exact hforb 2 7 (by omega) (by omega) hv2 (Or.inr rfl) hub
        · rw [hb] at hub; exact hforb 2 8 (by omega) (by omega) hv2 (Or.inl rfl) hub
        · rw [hb] at hub; exact hforb 5 10 (by omega) (by omega) hv5 (Or.inr rfl) hub
  exact le_trans (Finset.card_le_card hsub) (by
    calc _ ≤ ({q9} : Finset (Fin 11)).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp)

/-! ### Section 5: `C_10 + 1` Edge Bound (`<= 40` edges on 11 vertices, `C_9`-free & `C_11`-free) -/

lemma c10_plus_one_edges {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hcard : Fintype.card V = 11)
    (h9 : ¬ (cycleGraph 9 ⊑ H)) (h11 : ¬ (cycleGraph 11 ⊑ H))
    (f : Copy (cycleGraph 10) H) :
    H.edgeFinset.card ≤ 40 := by
  let C : Finset V := Finset.univ.image (fun i : Fin 10 => f i)
  have hf_inj : Function.Injective (fun i : Fin 10 => f i) := fun a b h => f.injective h
  have hCcard : C.card = 10 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hcomp_card : (Finset.univ \ C).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, hCcard]
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hcomp_card
  have hv_notC : ∀ i : Fin 10, f i ≠ v := by
    intro i heq
    have hmem : v ∈ Finset.univ \ C := by rw [hv_eq]; exact Finset.mem_singleton_self v
    have hnot : v ∉ C := (Finset.mem_sdiff.mp hmem).2
    exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq⟩)
  have hv_nmem : v ∉ Set.range f := by rintro ⟨i, hi⟩; exact hv_notC i hi
  have hVsplit : (Finset.univ : Finset V) = insert v C := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
    by_cases hx : x ∈ C
    · exact Or.inr hx
    · left
      have hmem : x ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
      rw [hv_eq] at hmem; exact Finset.mem_singleton.mp hmem
  have hno2 : ∀ i : Fin 10, ¬ H.Adj (f i) (f ⟨(i.val + 2) % 10, Nat.mod_lt _ (by omega)⟩) := by
    intro i hadj
    exact h9 (cycle_of_chord_ccw (by omega) f i (by omega) (by omega) hadj)
  have hdegC : ∀ i : Fin 10, (Finset.univ.filter (fun j : Fin 10 => H.Adj (f i) (f j))).card ≤ 7 := by
    intro i
    let p2 : Fin 10 := ⟨(i.val + 2) % 10, Nat.mod_lt _ (by omega)⟩
    let p8 : Fin 10 := ⟨(i.val + 8) % 10, Nat.mod_lt _ (by omega)⟩
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin 10 => H.Adj (f i) (f j))) ({i, p2, p8} : Finset (Fin 10)) := by
      rw [Finset.disjoint_left]; intro j hj hmem
      have hadj := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact H.ne_of_adj hadj rfl
      · exact hno2 i hadj
      · have heq : (⟨(p8.val + 2) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) = i := by
          apply Fin.ext; dsimp [p8]; rw [Nat.mod_add_mod, (by omega : i.val + 8 + 2 = i.val + 10), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        exact hno2 p8 (heq.symm ▸ hadj.symm)
    have h3 : ({i, p2, p8} : Finset (Fin 10)).card = 3 := by
      have h12 : i ≠ p2 := by intro h; have := congrArg Fin.val h; dsimp [p2] at this; omega
      have h13 : i ≠ p8 := by intro h; have := congrArg Fin.val h; dsimp [p8] at this; omega
      have h23 : p2 ≠ p8 := by intro h; have := congrArg Fin.val h; dsimp [p2, p8] at this; omega
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have htot := Finset.card_union_of_disjoint hdisj
    have hle10 : ((Finset.univ.filter (fun j : Fin 10 => H.Adj (f i) (f j))) ∪ {i, p2, p8}).card ≤ 10 := by
      calc _ ≤ (Finset.univ : Finset (Fin 10)).card := Finset.card_le_univ _
        _ = 10 := by simp
    omega
  have hdegv : (Finset.univ.filter (fun i : Fin 10 => H.Adj v (f i))).card ≤ 5 := by
    let S := Finset.univ.filter (fun i : Fin 10 => H.Adj v (f i))
    have h2 : 2 * S.card ≤ 1 * 10 := by
      apply window_double_count (by omega) S
      intro i
      have hno1 : ¬ (i ∈ S ∧ (⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) ∈ S) := by
        rintro ⟨h1, h2⟩
        exact h11 (cycle_of_ext_ccw (by omega) f hv_nmem i (by omega) (by omega)
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
      have hle : (Finset.univ.filter (fun k : Fin 2 => (⟨(i.val + k.val) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) ∈ S)).card ≤ 1 := by
        by_contra hgt
        have hall : (Finset.univ.filter (fun k : Fin 2 => (⟨(i.val + k.val) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) ∈ S)).card = 2 := by
          have := Finset.card_le_univ (Finset.univ.filter (fun k : Fin 2 => (⟨(i.val + k.val) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) ∈ S))
          simp at this; omega
        have heq := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hall)
        have m0 : (0 : Fin 2) ∈ Finset.univ.filter (fun k : Fin 2 => (⟨(i.val + k.val) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) ∈ S) := by
          rw [heq]; exact Finset.mem_univ _
        have m1 : (1 : Fin 2) ∈ Finset.univ.filter (fun k : Fin 2 => (⟨(i.val + k.val) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) ∈ S) := by
          rw [heq]; exact Finset.mem_univ _
        have m0' : i ∈ S := by
          have := (Finset.mem_filter.mp m0).2
          simpa [Nat.mod_eq_of_lt i.isLt] using this
        have m1' : (⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) ∈ S := (Finset.mem_filter.mp m1).2
        exact hno1 ⟨m0', m1'⟩
      exact hle
    change S.card ≤ 5; omega
  have hhs := H.sum_degrees_eq_twice_card_edges
  have hsum_split : ∑ x : V, H.degree x = H.degree v + ∑ i : Fin 10, H.degree (f i) := by
    have hvnot : v ∉ C := fun h => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; exact hv_notC i hi
    calc ∑ x : V, H.degree x
        = ∑ x ∈ insert v C, H.degree x := by rw [← hVsplit]
      _ = H.degree v + ∑ x ∈ C, H.degree x := Finset.sum_insert hvnot
      _ = H.degree v + ∑ i : Fin 10, H.degree (f i) := by
          dsimp only [C]; rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
  have hdv_eq : H.degree v = (Finset.univ.filter (fun i : Fin 10 => H.Adj v (f i))).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : H.neighborFinset v = (Finset.univ.filter (fun i : Fin 10 => H.Adj v (f i))).image (fun i : Fin 10 => f i) := by
      ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hne : x ≠ v := (H.ne_of_adj hx).symm
        have hxC : x ∈ C := by
          have : x ∈ insert v C := by rw [← hVsplit]; exact Finset.mem_univ x
          rcases Finset.mem_insert.mp this with rfl | hC
          · exact False.elim (hne rfl)
          · exact hC
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxC
        exact ⟨i, hx, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact hi
    rw [hbij, Finset.card_image_of_injective _ hf_inj]
  have hdi_le : ∀ i : Fin 10, H.degree (f i) ≤
      (Finset.univ.filter (fun j : Fin 10 => H.Adj (f i) (f j))).card +
      (if H.Adj v (f i) then 1 else 0) := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let optV : Finset V := if H.Adj v (f i) then {v} else ∅
    have hsub : H.neighborFinset (f i) ⊆ (Finset.univ.filter (fun j : Fin 10 => H.Adj (f i) (f j))).image (fun j : Fin 10 => f j) ∪ optV := by
      intro x hx
      have hadj : H.Adj (f i) x := (SimpleGraph.mem_neighborFinset _ _ _).mp hx
      have hxV : x ∈ insert v C := by rw [← hVsplit]; exact Finset.mem_univ x
      rcases Finset.mem_insert.mp hxV with rfl | hxC
      · exact Finset.mem_union_right _ (by simp [optV, hadj.symm])
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxC
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
    have hcard_le := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    rw [Finset.card_image_of_injective _ hf_inj] at hcard_le
    have hopt : optV.card = if H.Adj v (f i) then 1 else 0 := by dsimp [optV]; split_ifs <;> simp
    omega
  have hsumC : ∑ i : Fin 10, H.degree (f i) ≤ 70 + (Finset.univ.filter (fun i : Fin 10 => H.Adj v (f i))).card := by
    calc ∑ i : Fin 10, H.degree (f i)
        ≤ ∑ i : Fin 10, ((Finset.univ.filter (fun j : Fin 10 => H.Adj (f i) (f j))).card + (if H.Adj v (f i) then 1 else 0)) :=
          Finset.sum_le_sum (fun i _ => hdi_le i)
      _ = (∑ i : Fin 10, (Finset.univ.filter (fun j : Fin 10 => H.Adj (f i) (f j))).card) +
          (∑ i : Fin 10, if H.Adj v (f i) then 1 else 0) := Finset.sum_add_distrib
      _ ≤ (∑ _i : Fin 10, 7) + (Finset.univ.filter (fun i : Fin 10 => H.Adj v (f i))).card := by
          rw [← Finset.card_filter]; gcongr; exact hdegC _
      _ = 70 + (Finset.univ.filter (fun i : Fin 10 => H.Adj v (f i))).card := by simp
  omega

end N9Cyclic

/-!
# `Case1L11_H4`: Complete `C_11` Cross-Cycle & Deg-5 Toolkit for `n = 9`
-/

namespace N9Case1L11H4

open SimpleGraph N9Cyclic
open Classical

/-! ### Section 1: `no_common_nbr_deg5` -/

private def isValidMask11 (m : ℕ) : Bool :=
  (List.range 11).all fun i => !(maskBit11 m i && maskBit11 m ((i + 4) % 11))

private def hasDist5Pair (m1 m2 : ℕ) : Bool :=
  (List.range 11).any fun i =>
    maskBit11 m1 i && (maskBit11 m2 ((i + 5) % 11) || maskBit11 m2 ((i + 6) % 11))

private lemma all_deg5_pairs_have_dist5 :
    allLt2048 (fun m1 => !(isValidMask11 m1 && maskPop11 m1 == 5) ||
      allLt2048 (fun m2 => !(isValidMask11 m2 && maskPop11 m2 == 5) || hasDist5Pair m1 m2)) = true := by
  decide

private lemma cycle9_of_2path_dist5 {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 11) G) {u v w : V}
    (huv : u ≠ v) (huw_ne : u ≠ w) (hvw_ne : v ≠ w)
    (hu : u ∉ Set.range f) (hv : v ∉ Set.range f) (hw : w ∉ Set.range f)
    (huw : G.Adj u w) (hwv : G.Adj w v)
    (i : Fin 11) (hui : G.Adj u (f i))
    (hvj : G.Adj v (f ⟨(i.val + 5) % 11, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph 9 ⊑ G := by
  -- C_9: u - w - v - f(i+5) - f(i+4) - f(i+3) - f(i+2) - f(i+1) - f(i) - u!
  let g : Fin 9 → V := ![u, w, v,
    f ⟨(i.val + 5) % 11, Nat.mod_lt _ (by omega)⟩,
    f ⟨(i.val + 4) % 11, Nat.mod_lt _ (by omega)⟩,
    f ⟨(i.val + 3) % 11, Nat.mod_lt _ (by omega)⟩,
    f ⟨(i.val + 2) % 11, Nat.mod_lt _ (by omega)⟩,
    f ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩,
    f i]
  have hnot_u : ∀ k : Fin 11, u ≠ f k := fun k h => hu ⟨k, h.symm⟩
  have hnot_v : ∀ k : Fin 11, v ≠ f k := fun k h => hv ⟨k, h.symm⟩
  have hnot_w : ∀ k : Fin 11, w ≠ f k := fun k h => hw ⟨k, h.symm⟩
  refine copy_cycleGraph_of_fn (by omega) g ?_ ?_
  · intro a b hEq
    fin_cases a <;> fin_cases b <;> dsimp [g] at hEq ⊢
    all_goals first
      | rfl
      | exact False.elim (huw_ne hEq) | exact False.elim (huw_ne hEq.symm)
      | exact False.elim (huv hEq) | exact False.elim (huv hEq.symm)
      | exact False.elim (hvw_ne hEq) | exact False.elim (hvw_ne hEq.symm)
      | exact False.elim (hnot_u _ hEq) | exact False.elim (hnot_u _ hEq.symm)
      | exact False.elim (hnot_v _ hEq) | exact False.elim (hnot_v _ hEq.symm)
      | exact False.elim (hnot_w _ hEq) | exact False.elim (hnot_w _ hEq.symm)
      | (have hm := congrArg Fin.val (f.injective hEq); dsimp at hm; have := i.isLt; omega)
  · intro t
    fin_cases t <;> dsimp [g]
    · exact huw
    · exact hwv
    · exact hvj
    · have h := (copy_adj_step (by omega) f ⟨(i.val + 4) % 11, Nat.mod_lt _ (by omega)⟩).symm
      convert h using 2; apply Fin.ext; dsimp; rw [Nat.mod_add_mod]
    · have h := (copy_adj_step (by omega) f ⟨(i.val + 3) % 11, Nat.mod_lt _ (by omega)⟩).symm
      convert h using 2; apply Fin.ext; dsimp; rw [Nat.mod_add_mod]
    · have h := (copy_adj_step (by omega) f ⟨(i.val + 2) % 11, Nat.mod_lt _ (by omega)⟩).symm
      convert h using 2; apply Fin.ext; dsimp; rw [Nat.mod_add_mod]
    · have h := (copy_adj_step (by omega) f ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩).symm
      convert h using 2; apply Fin.ext; dsimp; rw [Nat.mod_add_mod]
    · exact (copy_adj_step (by omega) f i).symm
    · exact hui.symm

lemma no_common_nbr_deg5 {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 11) G) (hno9 : ¬ (cycleGraph 9 ⊑ G))
    {u v w : V} (huv : u ≠ v) (hu : u ∉ Set.range f) (hv : v ∉ Set.range f) (hw : w ∉ Set.range f)
    (huw : G.Adj u w) (hwv : G.Adj w v)
    (hdu : (Finset.univ.filter (fun i : Fin 11 => G.Adj u (f i))).card = 5)
    (hdv : (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card = 5) : False := by
  let Su := Finset.univ.filter (fun i : Fin 11 => G.Adj u (f i))
  let Sv := Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))
  have hval : ∀ (x : V) (hx : x ∉ Set.range f),
      isValidMask11 (finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj x (f i)))) = true := by
    intro x hx
    simp only [isValidMask11, List.all_eq_true, List.mem_range, Bool.not_eq_true']
    intro k hk; by_contra hboth
    have hb : maskBit11 (finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj x (f i)))) k = true ∧
              maskBit11 (finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj x (f i)))) ((k + 4) % 11) = true := by
      cases h1 : maskBit11 (finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj x (f i)))) k <;>
      cases h2 : maskBit11 (finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj x (f i)))) ((k + 4) % 11) <;>
      simp_all
    have h1 := (Finset.mem_filter.mp ((maskBit11_finsetToMask11 _ ⟨k, hk⟩).mp hb.1)).2
    have h2 := (Finset.mem_filter.mp ((maskBit11_finsetToMask11 _ ⟨(k + 4) % 11, Nat.mod_lt _ (by omega)⟩).mp hb.2)).2
    exact hno9 (cycle_of_ext_ccw (by omega) f hx ⟨k, hk⟩ (by omega) (by omega) h1 h2)
  have hmu_v : isValidMask11 (finsetToMask11 Su) = true := hval u hu
  have hmv_v : isValidMask11 (finsetToMask11 Sv) = true := hval v hv
  have hmu_p : maskPop11 (finsetToMask11 Su) = 5 := by rw [maskPop11_finsetToMask11]; exact hdu
  have hmv_p : maskPop11 (finsetToMask11 Sv) = 5 := by rw [maskPop11_finsetToMask11]; exact hdv
  have h1 := of_allLt2048 all_deg5_pairs_have_dist5 (finsetToMask11_lt Su)
  rw [show (isValidMask11 (finsetToMask11 Su) && maskPop11 (finsetToMask11 Su) == 5) = true by simp [hmu_v, hmu_p]] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  have h2 := of_allLt2048 h1 (finsetToMask11_lt Sv)
  rw [show (isValidMask11 (finsetToMask11 Sv) && maskPop11 (finsetToMask11 Sv) == 5) = true by simp [hmv_v, hmv_p]] at h2
  simp only [Bool.not_true, Bool.false_or] at h2
  simp only [hasDist5Pair, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true] at h2
  obtain ⟨k, hk, hku, hkv⟩ := h2
  have hu_k : G.Adj u (f ⟨k, hk⟩) :=
    (Finset.mem_filter.mp ((maskBit11_finsetToMask11 Su ⟨k, hk⟩).mp hku)).2
  rcases hkv with h5 | h6
  · have hv_j : G.Adj v (f ⟨(k + 5) % 11, Nat.mod_lt _ (by omega)⟩) :=
      (Finset.mem_filter.mp ((maskBit11_finsetToMask11 Sv ⟨(k + 5) % 11, Nat.mod_lt _ (by omega)⟩).mp h5)).2
    exact hno9 (cycle9_of_2path_dist5 f huv (G.ne_of_adj huw) (G.ne_of_adj hwv).symm hu hv hw huw hwv ⟨k, hk⟩ hu_k hv_j)
  · have hv_j : G.Adj v (f ⟨(k + 6) % 11, Nat.mod_lt _ (by omega)⟩) :=
      (Finset.mem_filter.mp ((maskBit11_finsetToMask11 Sv ⟨(k + 6) % 11, Nat.mod_lt _ (by omega)⟩).mp h6)).2
    have hback : (⟨((k + 6) % 11 + 5) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = ⟨k, hk⟩ := by
      apply Fin.ext; dsimp; rw [Nat.mod_add_mod, show k + 6 + 5 = k + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    exact hno9 (cycle9_of_2path_dist5 f huv.symm (G.ne_of_adj hwv).symm (G.ne_of_adj huw) hv hu hw hwv.symm huw.symm
      ⟨(k + 6) % 11, Nat.mod_lt _ (by omega)⟩ hv_j (hback ▸ hu_k))

/-! ### Section 2: Balanced-Tree Bitmask Engine & Bitwise Soundness -/

private inductive MT where
  | nil : MT
  | leaf : ℕ → ℕ → MT
  | node : MT → MT → MT

private def MT.mem (m p : ℕ) : MT → Prop
  | .nil => False
  | .leaf m' p' => m = m' ∧ p = p'
  | .node l r => l.mem m p ∨ r.mem m p

private def MT.contains (m p : ℕ) : MT → Bool
  | .nil => false
  | .leaf m' p' => (m == m') && (p == p')
  | .node l r => l.contains m p || r.contains m p

private def MT.all (P : ℕ → ℕ → Bool) : MT → Bool
  | .nil => true
  | .leaf m p => P m p
  | .node l r => l.all P && r.all P

private def MT.filter (P : ℕ → ℕ → Bool) : MT → MT
  | .nil => .nil
  | .leaf m p => if P m p then .leaf m p else .nil
  | .node l r =>
    match l.filter P, r.filter P with
    | .nil, r' => r'
    | l', .nil => l'
    | l', r' => .node l' r'

private def MT.maxP : MT → ℕ
  | .nil => 0
  | .leaf _ p => p
  | .node l r => max l.maxP r.maxP

private lemma MT.mem_of_contains : ∀ {t : MT} {m p : ℕ}, t.contains m p = true → t.mem m p
  | .nil, _, _, h => by simp [MT.contains] at h
  | .leaf _ _, _, _, h => by simp [MT.contains, MT.mem] at h ⊢; exact h
  | .node l r, _, _, h => by
    simp only [MT.contains, Bool.or_eq_true] at h
    rcases h with hl | hr
    · exact Or.inl (MT.mem_of_contains hl)
    · exact Or.inr (MT.mem_of_contains hr)

private lemma MT.all_sound : ∀ {t : MT} {P : ℕ → ℕ → Bool} {m p : ℕ},
    t.all P = true → t.mem m p → P m p = true
  | .nil, _, _, _, _, hm => False.elim hm
  | .leaf _ _, _, _, _, h, ⟨rfl, rfl⟩ => h
  | .node l r, _, _, _, h, hm => by
    simp only [MT.all, Bool.and_eq_true] at h
    rcases hm with hl | hr
    · exact MT.all_sound h.1 hl
    · exact MT.all_sound h.2 hr

private lemma MT.mem_filter : ∀ {t : MT} {P : ℕ → ℕ → Bool} {m p : ℕ},
    t.mem m p → P m p = true → (t.filter P).mem m p
  | .nil, _, _, _, hm, _ => False.elim hm
  | .leaf m' p', P, m, p, hm, hP => by rcases hm with ⟨rfl, rfl⟩; simp [MT.filter, hP, MT.mem]
  | .node l r, P, m, p, hm, hP => by
    simp only [MT.filter]
    cases hl : l.filter P <;> cases hr : r.filter P
    · rcases hm with h | h
      · have := MT.mem_filter h hP; rw [hl] at this; exact this
      · have := MT.mem_filter h hP; rw [hr] at this; exact this
    · rcases hm with h | h
      · have := MT.mem_filter h hP; rw [hl] at this; exact False.elim this
      · have := MT.mem_filter h hP; rw [hr] at this; exact this
    · rcases hm with h | h
      · have := MT.mem_filter h hP; rw [hl] at this; exact False.elim this
      · have := MT.mem_filter h hP; rw [hr] at this; exact this
    · rcases hm with h | h
      · have := MT.mem_filter h hP; rw [hl] at this; exact this
      · have := MT.mem_filter h hP; rw [hr] at this; exact False.elim this
    · rcases hm with h | h
      · exact Or.inl (by rw [← hl]; exact MT.mem_filter h hP)
      · exact Or.inr (by rw [← hr]; exact MT.mem_filter h hP)
    · rcases hm with h | h
      · exact Or.inl (by rw [← hl]; exact MT.mem_filter h hP)
      · exact Or.inr (by rw [← hr]; exact MT.mem_filter h hP)
    · rcases hm with h | h
      · have := MT.mem_filter h hP; rw [hl] at this; exact this
      · have := MT.mem_filter h hP; rw [hr] at this; exact False.elim this
    · rcases hm with h | h
      · exact Or.inl (by rw [← hl]; exact MT.mem_filter h hP)
      · exact Or.inr (by rw [← hr]; exact MT.mem_filter h hP)
    · rcases hm with h | h
      · exact Or.inl (by rw [← hl]; exact MT.mem_filter h hP)
      · exact Or.inr (by rw [← hr]; exact MT.mem_filter h hP)

private lemma MT.le_maxP : ∀ {t : MT} {m p : ℕ}, t.mem m p → p ≤ t.maxP
  | .nil, _, _, hm => False.elim hm
  | .leaf _ _, _, _, ⟨rfl, rfl⟩ => le_rfl
  | .node l r, _, _, hm => by
    rcases hm with hl | hr
    · exact le_trans (MT.le_maxP hl) (le_max_left _ _)
    · exact le_trans (MT.le_maxP hr) (le_max_right _ _)

private def rotL11 (m d : ℕ) : ℕ :=
  ((m <<< d) ||| (m >>> (11 - d))) &&& 2047

private def forbD (m d : ℕ) : ℕ :=
  if d == 0 then m else rotL11 m d ||| rotL11 m (11 - d)

private lemma maskBit11_eq_testBit (m : ℕ) {k : ℕ} (hk : k < 11) : maskBit11 m k = m.testBit k := by
  simp only [maskBit11, Nat.mod_eq_of_lt hk, Nat.testBit, Nat.shiftRight_eq_div_pow]
  cases h : (m / 2 ^ k) % 2 with
  | zero => simp [h]
  | succ n =>
    have hlt : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hn0 : n = 0 := by omega
    subst hn0; simp [h]

private lemma testBit_rotL11 {m d k : ℕ} (hm : m < 2048) (hd1 : 1 ≤ d) (hd10 : d ≤ 10) (hk : k < 11) :
    (rotL11 m d).testBit k = m.testBit ((k + 11 - d) % 11) := by
  have h2047 : (2047 : ℕ).testBit k = true := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hm_hi : ∀ j ≥ 11, m.testBit j = false := fun j hj =>
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (le_trans (by decide : 2048 ≤ 2 ^ 11) (Nat.pow_le_pow_right (by omega) hj)))
  simp only [rotL11, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, h2047, Bool.and_true]
  by_cases hkd : d ≤ k
  · have hge : 11 - d + k ≥ 11 := by omega
    rw [hm_hi _ hge, Bool.or_false, decide_eq_true hkd, Bool.true_and]
    congr 1; rw [show k + 11 - d = (k - d) + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hlt : k + 11 - d < 11 := by omega
    rw [decide_eq_false hkd, Bool.false_and, Bool.false_or]
    congr 1; rw [Nat.mod_eq_of_lt hlt]; omega

private lemma land_forbD_eq_zero {m1 m2 d : ℕ} (hm1 : m1 < 2048) (hm2 : m2 < 2048) (hd : d ≤ 5)
    (hno : ∀ i j : Fin 11, maskBit11 m1 i.val = true → maskBit11 m2 j.val = true →
      (j.val + 11 - i.val) % 11 ≠ d ∧ (i.val + 11 - j.val) % 11 ≠ d) :
    (m2 &&& forbD m1 d) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and, Nat.zero_testBit]
  by_cases hk : k < 11
  · cases h2 : m2.testBit k
    · simp
    · simp only [Bool.true_and]
      have hm2k : maskBit11 m2 k = true := by rw [maskBit11_eq_testBit _ hk]; exact h2
      unfold forbD
      by_cases hd0 : d = 0
      · subst hd0; simp only [beq_self_eq_true, ↓reduceIte]
        cases h1 : m1.testBit k
        · rfl
        · exfalso
          have hm1k : maskBit11 m1 k = true := by rw [maskBit11_eq_testBit _ hk]; exact h1
          have := (hno ⟨k, hk⟩ ⟨k, hk⟩ hm1k hm2k).1
          simp at this
      · simp only [beq_iff_eq, hd0, ↓reduceIte, Nat.testBit_or]
        rw [testBit_rotL11 hm1 (by omega) (by omega) hk, testBit_rotL11 hm1 (by omega) (by omega) hk]
        cases ha : m1.testBit ((k + 11 - d) % 11)
        · cases hb : m1.testBit ((k + 11 - (11 - d)) % 11)
          · rfl
          · exfalso
            let i : Fin 11 := ⟨(k + 11 - (11 - d)) % 11, Nat.mod_lt _ (by omega)⟩
            have hi : maskBit11 m1 i.val = true := by rw [maskBit11_eq_testBit _ i.isLt]; exact hb
            have hne := (hno i ⟨k, hk⟩ hi hm2k).2
            have heq : (i.val + 11 - k) % 11 = d := by dsimp [i]; omega
            exact hne heq
        · exfalso
          let i : Fin 11 := ⟨(k + 11 - d) % 11, Nat.mod_lt _ (by omega)⟩
          have hi : maskBit11 m1 i.val = true := by rw [maskBit11_eq_testBit _ i.isLt]; exact ha
          have hne := (hno i ⟨k, hk⟩ hi hm2k).1
          have heq : (k + 11 - i.val) % 11 = d := by dsimp [i]; omega
          exact hne heq
  · have : m2.testBit k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm2 (le_trans (by decide : 2048 ≤ 2 ^ 11) (Nat.pow_le_pow_right (by omega) (by omega))))
    simp [this]

private lemma land_or_eq_zero {m a b : ℕ} (ha : (m &&& a) = 0) (hb : (m &&& b) = 0) :
    (m &&& (a ||| b)) = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  have h1 := congrArg (fun x => x.testBit k) ha
  have h2 := congrArg (fun x => x.testBit k) hb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at h1 h2 ⊢
  cases hm : m.testBit k <;> simp_all


private def validTree4 : MT := (MT.node (MT.node (MT.node (MT.node (MT.node (MT.node (MT.node (MT.leaf 15 4) (MT.leaf 30 4)) (MT.node (MT.leaf 45 4) (MT.node (MT.leaf 60 4) (MT.leaf 75 4)))) (MT.node (MT.node (MT.leaf 90 4) (MT.node (MT.leaf 105 4) (MT.leaf 120 4))) (MT.node (MT.leaf 150 4) (MT.node (MT.leaf 180 4) (MT.leaf 210 4))))) (MT.node (MT.node (MT.node (MT.leaf 240 4) (MT.node (MT.leaf 269 4) (MT.leaf 293 4))) (MT.node (MT.leaf 297 4) (MT.node (MT.leaf 300 4) (MT.leaf 329 4)))) (MT.node (MT.node (MT.leaf 353 4) (MT.node (MT.leaf 360 4) (MT.leaf 420 4))) (MT.node (MT.leaf 480 4) (MT.node (MT.leaf 523 4) (MT.leaf 538 4)))))) (MT.node (MT.node (MT.node (MT.node (MT.leaf 579 4) (MT.node (MT.leaf 585 4) (MT.leaf 586 4))) (MT.node (MT.leaf 594 4) (MT.node (MT.leaf 600 4) (MT.leaf 658 4)))) (MT.node (MT.node (MT.leaf 706 4) (MT.node (MT.leaf 720 4) (MT.leaf 777 4))) (MT.node (MT.leaf 833 4) (MT.node (MT.leaf 840 4) (MT.leaf 960 4))))) (MT.node (MT.node (MT.node (MT.leaf 1031 4) (MT.node (MT.leaf 1046 4) (MT.leaf 1061 4))) (MT.node (MT.leaf 1076 4) (MT.node (MT.leaf 1158 4) (MT.leaf 1170 4)))) (MT.node (MT.node (MT.leaf 1172 4) (MT.node (MT.leaf 1188 4) (MT.leaf 1200 4))) (MT.node (MT.leaf 1285 4) (MT.node (MT.leaf 1313 4) (MT.leaf 1316 4))))))) (MT.node (MT.node (MT.node (MT.node (MT.node (MT.leaf 1412 4) (MT.leaf 1440 4)) (MT.node (MT.leaf 1539 4) (MT.node (MT.leaf 1554 4) (MT.leaf 1666 4)))) (MT.node (MT.node (MT.leaf 1680 4) (MT.node (MT.leaf 1793 4) (MT.leaf 1920 4))) (MT.node (MT.leaf 7 3) (MT.node (MT.leaf 11 3) (MT.leaf 13 3))))) (MT.node (MT.node (MT.node (MT.leaf 14 3) (MT.node (MT.leaf 22 3) (MT.leaf 26 3))) (MT.node (MT.leaf 28 3) (MT.node (MT.leaf 37 3) (MT.leaf 41 3)))) (MT.node (MT.node (MT.leaf 44 3) (MT.node (MT.leaf 52 3) (MT.leaf 56 3))) (MT.node (MT.leaf 67 3) (MT.node (MT.leaf 73 3) (MT.leaf 74 3)))))) (MT.node (MT.node (MT.node (MT.node (MT.leaf 82 3) (MT.node (MT.leaf 88 3) (MT.leaf 97 3))) (MT.node (MT.leaf 104 3) (MT.node (MT.leaf 112 3) (MT.leaf 134 3)))) (MT.node (MT.node (MT.leaf 146 3) (MT.node (MT.leaf 148 3) (MT.leaf 164 3))) (MT.node (MT.leaf 176 3) (MT.node (MT.leaf 194 3) (MT.leaf 208 3))))) (MT.node (MT.node (MT.node (MT.leaf 224 3) (MT.node (MT.leaf 261 3) (MT.leaf 265 3))) (MT.node (MT.leaf 268 3) (MT.node (MT.leaf 289 3) (MT.leaf 292 3)))) (MT.node (MT.node (MT.leaf 296 3) (MT.node (MT.leaf 321 3) (MT.leaf 328 3))) (MT.node (MT.leaf 352 3) (MT.node (MT.leaf 388 3) (MT.leaf 416 3)))))))) (MT.node (MT.node (MT.node (MT.node (MT.node (MT.node (MT.leaf 448 3) (MT.leaf 515 3)) (MT.node (MT.leaf 521 3) (MT.node (MT.leaf 522 3) (MT.leaf 530 3)))) (MT.node (MT.node (MT.leaf 536 3) (MT.node (MT.leaf 577 3) (MT.leaf 578 3))) (MT.node (MT.leaf 584 3) (MT.node (MT.leaf 592 3) (MT.leaf 642 3))))) (MT.node (MT.node (MT.node (MT.leaf 656 3) (MT.node (MT.leaf 704 3) (MT.leaf 769 3))) (MT.node (MT.leaf 776 3) (MT.node (MT.leaf 832 3) (MT.leaf 896 3)))) (MT.node (MT.node (MT.leaf 1027 3) (MT.node (MT.leaf 1029 3) (MT.leaf 1030 3))) (MT.node (MT.leaf 1042 3) (MT.node (MT.leaf 1044 3) (MT.leaf 1057 3)))))) (MT.node (MT.node (MT.node (MT.node (MT.leaf 1060 3) (MT.node (MT.leaf 1072 3) (MT.leaf 1154 3))) (MT.node (MT.leaf 1156 3) (MT.node (MT.leaf 1168 3) (MT.leaf 1184 3)))) (MT.node (MT.node (MT.leaf 1281 3) (MT.node (MT.leaf 1284 3) (MT.leaf 1312 3))) (MT.node (MT.leaf 1408 3) (MT.node (MT.leaf 1537 3) (MT.leaf 1538 3))))) (MT.node (MT.node (MT.node (MT.leaf 1552 3) (MT.node (MT.leaf 1664 3) (MT.leaf 1792 3))) (MT.node (MT.leaf 3 2) (MT.node (MT.leaf 5 2) (MT.leaf 6 2)))) (MT.node (MT.node (MT.leaf 9 2) (MT.node (MT.leaf 10 2) (MT.leaf 12 2))) (MT.node (MT.leaf 18 2) (MT.node (MT.leaf 20 2) (MT.leaf 24 2))))))) (MT.node (MT.node (MT.node (MT.node (MT.node (MT.leaf 33 2) (MT.leaf 36 2)) (MT.node (MT.leaf 40 2) (MT.node (MT.leaf 48 2) (MT.leaf 65 2)))) (MT.node (MT.node (MT.leaf 66 2) (MT.node (MT.leaf 72 2) (MT.leaf 80 2))) (MT.node (MT.leaf 96 2) (MT.node (MT.leaf 130 2) (MT.leaf 132 2))))) (MT.node (MT.node (MT.node (MT.leaf 144 2) (MT.node (MT.leaf 160 2) (MT.leaf 192 2))) (MT.node (MT.leaf 257 2) (MT.node (MT.leaf 260 2) (MT.leaf 264 2)))) (MT.node (MT.node (MT.leaf 288 2) (MT.node (MT.leaf 320 2) (MT.leaf 384 2))) (MT.node (MT.leaf 513 2) (MT.node (MT.leaf 514 2) (MT.leaf 520 2)))))) (MT.node (MT.node (MT.node (MT.node (MT.leaf 528 2) (MT.node (MT.leaf 576 2) (MT.leaf 640 2))) (MT.node (MT.leaf 768 2) (MT.node (MT.leaf 1025 2) (MT.leaf 1026 2)))) (MT.node (MT.node (MT.leaf 1028 2) (MT.node (MT.leaf 1040 2) (MT.leaf 1056 2))) (MT.node (MT.leaf 1152 2) (MT.node (MT.leaf 1280 2) (MT.leaf 1536 2))))) (MT.node (MT.node (MT.node (MT.leaf 1 1) (MT.node (MT.leaf 2 1) (MT.leaf 4 1))) (MT.node (MT.leaf 8 1) (MT.node (MT.leaf 16 1) (MT.leaf 32 1)))) (MT.node (MT.node (MT.leaf 64 1) (MT.node (MT.leaf 128 1) (MT.leaf 256 1))) (MT.node (MT.leaf 512 1) (MT.node (MT.leaf 1024 1) (MT.leaf 0 0)))))))))

private lemma validTree4_complete_dec :
    allLt2048 (fun m => !(isValidMask11 m && decide (maskPop11 m ≤ 4)) ||
      validTree4.contains m (maskPop11 m)) = true := by decide

private lemma validTree4_complete {m : ℕ} (hm : m < 2048) (hv : isValidMask11 m = true)
    (hp : maskPop11 m ≤ 4) : validTree4.mem m (maskPop11 m) := by
  have h := of_allLt2048 validTree4_complete_dec hm
  rw [show (isValidMask11 m && decide (maskPop11 m ≤ 4)) = true by simp [hv, hp]] at h
  simp only [Bool.not_true, Bool.false_or] at h
  exact MT.mem_of_contains h

private def rotMask11 (m r : ℕ) : ℕ :=
  if r % 11 == 0 then m else rotL11 m (11 - r % 11)

private lemma rotMask11_finsetToMask11 (S : Finset (Fin 11)) (r : Fin 11) :
    rotMask11 (finsetToMask11 S) r.val =
      finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => (⟨(i.val + r.val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S)) := by
  apply Nat.eq_of_testBit_eq; intro k
  have hm := finsetToMask11_lt S
  have hm2 := finsetToMask11_lt (Finset.univ.filter (fun i : Fin 11 => (⟨(i.val + r.val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S))
  by_cases hk : k < 11
  · rw [← maskBit11_eq_testBit _ hk]
    have hRHS : (finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => (⟨(i.val + r.val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S))).testBit k =
        (finsetToMask11 S).testBit ((k + r.val) % 11) := by
      rw [← maskBit11_eq_testBit _ hk, ← maskBit11_eq_testBit _ (Nat.mod_lt _ (by omega))]
      cases h1 : maskBit11 (finsetToMask11 S) ((k + r.val) % 11)
      · cases h2 : maskBit11 (finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => (⟨(i.val + r.val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S))) k
        · rfl
        · exfalso
          have hmem := (Finset.mem_filter.mp ((maskBit11_finsetToMask11 _ ⟨k, hk⟩).mp h2)).2
          have := (maskBit11_finsetToMask11 S ⟨(k + r.val) % 11, Nat.mod_lt _ (by omega)⟩).mpr hmem
          simp [h1] at this
      · have hmem := (maskBit11_finsetToMask11 S ⟨(k + r.val) % 11, Nat.mod_lt _ (by omega)⟩).mp h1
        exact (maskBit11_finsetToMask11 _ ⟨k, hk⟩).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    rw [hRHS, maskBit11_eq_testBit _ hk]
    unfold rotMask11
    have hr := r.isLt
    rw [Nat.mod_eq_of_lt hr]
    by_cases hr0 : r.val = 0
    · simp [hr0, Nat.mod_eq_of_lt hk]
    · simp only [beq_iff_eq, hr0, ↓reduceIte]
      rw [testBit_rotL11 hm (by omega) (by omega) hk]
      congr 1; omega
  · have h2 : (finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => (⟨(i.val + r.val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S))).testBit k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm2 (le_trans (by decide : 2048 ≤ 2 ^ 11) (Nat.pow_le_pow_right (by omega) (by omega))))
    rw [h2]
    unfold rotMask11
    by_cases hr0 : r.val % 11 = 0
    · simp only [beq_iff_eq, hr0, ↓reduceIte]
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (le_trans (by decide : 2048 ≤ 2 ^ 11) (Nat.pow_le_pow_right (by omega) (by omega))))
    · simp only [beq_iff_eq, hr0, ↓reduceIte, rotL11, Nat.testBit_and]
      have : (2047 : ℕ).testBit k = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 2047 < 2 ^ 11) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this]

private def canonList2 : List ℕ := [3, 5, 7, 9, 11, 13, 15, 33, 37, 41, 45, 67, 73, 75, 105, 293]
private def canonList3 : List ℕ := [7, 11, 13, 15, 37, 41, 45, 67, 73, 75, 105, 293]

private lemma exists_rot_canon2_dec :
    allLt2048 (fun m => !(isValidMask11 m && decide (2 ≤ maskPop11 m) && decide (maskPop11 m ≤ 4)) ||
      (List.range 11).any (fun r => canonList2.contains (rotMask11 m r))) = true := by decide

private lemma exists_rot_canon3_dec :
    allLt2048 (fun m => !(isValidMask11 m && decide (3 ≤ maskPop11 m) && decide (maskPop11 m ≤ 4)) ||
      (List.range 11).any (fun r => canonList3.contains (rotMask11 m r))) = true := by decide

/-! ### Section 3: Exact Checkers (`C_6`, `C_7`, `C_8`, `C_10`, `C_12`, `C_{>=14}`) -/

private def forbC6_1 (m : ℕ) : ℕ := forbD m 2 ||| forbD m 5

private def forbC7 (d m : ℕ) : ℕ :=
  match d with
  | 1 => forbD m 1 ||| forbD m 5
  | 2 => forbD m 2 ||| forbD m 5
  | _ => forbD m 3 ||| forbD m 4

private def forbC8 (d m : ℕ) : ℕ :=
  match d with
  | 1 => m ||| forbD m 5
  | 2 => forbD m 1 ||| forbD m 5
  | 3 => forbD m 2 ||| forbD m 4
  | _ => forbD m 3

private def forbC10 (d m : ℕ) : ℕ :=
  match d with
  | 2 => forbD m 5
  | _ => forbD m 1 ||| forbD m 3

private def forbC12 (d m : ℕ) : ℕ :=
  match d with
  | 1 => forbD m 5
  | 2 => forbD m 5
  | 3 => forbD m 4
  | 4 => forbD m 3
  | 5 => m ||| forbD m 2
  | _ => forbD m 1

private def checkC6_root (m0 p0 : ℕ) : Bool :=
  validTree4.all fun m1 p1 =>
    if p1 ≤ p0 && ((m1 &&& forbC6_1 m0) == 0) then decide (p0 + p1 ≤ 5) else true

private def checkC7_root (m0 p0 : ℕ) : Bool :=
  let c1 := validTree4.filter (fun m p => decide (p ≤ p0) && ((m &&& forbC7 1 m0) == 0))
  let c2 := validTree4.filter (fun m p => decide (p ≤ p0) && ((m &&& forbC7 2 m0) == 0))
  let c3 := validTree4.filter (fun m p => decide (p ≤ p0) && ((m &&& forbC7 3 m0) == 0))
  let m1 := c1.maxP; let m2 := c2.maxP; let m3 := c3.maxP
  if p0 + m1 + m1 + m2 + m2 + m3 + m3 ≤ 7 then true else
  c1.all fun x1 p1 =>
    if p0 + p1 + m1 + m2 + m2 + m3 + m3 ≤ 7 then true else
    let f1_1 := forbC7 1 x1; let f1_2 := forbC7 2 x1; let f1_3 := forbC7 3 x1
    c1.all fun x6 p6 =>
      if (x6 &&& f1_2) != 0 then true else
      if p0 + p1 + p6 + m2 + m2 + m3 + m3 ≤ 7 then true else
      let f6_1 := forbC7 1 x6; let f6_2 := forbC7 2 x6; let f6_3 := forbC7 3 x6
      c2.all fun x2 p2 =>
        if (x2 &&& (f1_1 ||| f6_3)) != 0 then true else
        if p0 + p1 + p6 + p2 + m2 + m3 + m3 ≤ 7 then true else
        let f2_1 := forbC7 1 x2; let f2_2 := forbC7 2 x2; let f2_3 := forbC7 3 x2
        c2.all fun x5 p5 =>
          if (x5 &&& (f1_3 ||| f6_1 ||| f2_3)) != 0 then true else
          if p0 + p1 + p6 + p2 + p5 + m3 + m3 ≤ 7 then true else
          let f5_1 := forbC7 1 x5; let f5_2 := forbC7 2 x5
          c3.all fun x3 p3 =>
            if (x3 &&& (f1_2 ||| f6_3 ||| f2_1 ||| f5_2)) != 0 then true else
            if p0 + p1 + p6 + p2 + p5 + p3 + m3 ≤ 7 then true else
            let f3_1 := forbC7 1 x3
            c3.all fun x4 p4 =>
              if (x4 &&& (f1_3 ||| f6_2 ||| f2_2 ||| f5_1 ||| f3_1)) != 0 then true else
              decide (p0 + p1 + p6 + p2 + p5 + p3 + p4 ≤ 7)

private def checkC8_root (m0 p0 : ℕ) : Bool :=
  let c1 := validTree4.filter (fun m p => decide (p ≤ p0) && ((m &&& forbC8 1 m0) == 0))
  let c2 := validTree4.filter (fun m p => decide (p ≤ p0) && ((m &&& forbC8 2 m0) == 0))
  let c3 := validTree4.filter (fun m p => decide (p ≤ p0) && ((m &&& forbC8 3 m0) == 0))
  let c4 := validTree4.filter (fun m p => decide (p ≤ p0) && ((m &&& forbC8 4 m0) == 0))
  let m1 := c1.maxP; let m2 := c2.maxP; let m3 := c3.maxP; let m4 := c4.maxP
  if p0 + m1 + m1 + m2 + m2 + m3 + m3 + m4 ≤ 16 then true else
  c1.all fun x1 p1 =>
    if p0 + p1 + m1 + m2 + m2 + m3 + m3 + m4 ≤ 16 then true else
    let f1_1 := forbC8 1 x1; let f1_2 := forbC8 2 x1; let f1_3 := forbC8 3 x1; let f1_4 := forbC8 4 x1
    c1.all fun x7 p7 =>
      if (x7 &&& f1_2) != 0 then true else
      if p0 + p1 + p7 + m2 + m2 + m3 + m3 + m4 ≤ 16 then true else
      let f7_1 := forbC8 1 x7; let f7_2 := forbC8 2 x7; let f7_3 := forbC8 3 x7; let f7_4 := forbC8 4 x7
      c2.all fun x2 p2 =>
        if (x2 &&& (f1_1 ||| f7_3)) != 0 then true else
        if p0 + p1 + p7 + p2 + m2 + m3 + m3 + m4 ≤ 16 then true else
        let f2_1 := forbC8 1 x2; let f2_2 := forbC8 2 x2; let f2_3 := forbC8 3 x2; let f2_4 := forbC8 4 x2
        c2.all fun x6 p6 =>
          if (x6 &&& (f1_3 ||| f7_1 ||| f2_4)) != 0 then true else
          if p0 + p1 + p7 + p2 + p6 + m3 + m3 + m4 ≤ 16 then true else
          let f6_1 := forbC8 1 x6; let f6_2 := forbC8 2 x6; let f6_3 := forbC8 3 x6
          c3.all fun x3 p3 =>
            if (x3 &&& (f1_2 ||| f7_4 ||| f2_1 ||| f6_3)) != 0 then true else
            if p0 + p1 + p7 + p2 + p6 + p3 + m3 + m4 ≤ 16 then true else
            let f3_1 := forbC8 1 x3; let f3_2 := forbC8 2 x3
            c3.all fun x5 p5 =>
              if (x5 &&& (f1_4 ||| f7_2 ||| f2_3 ||| f6_1 ||| f3_2)) != 0 then true else
              if p0 + p1 + p7 + p2 + p6 + p3 + p5 + m4 ≤ 16 then true else
              let f5_1 := forbC8 1 x5
              c4.all fun x4 p4 =>
                if (x4 &&& (f1_3 ||| f7_3 ||| f2_2 ||| f6_2 ||| f3_1 ||| f5_1)) != 0 then true else
                decide (p0 + p1 + p7 + p2 + p6 + p3 + p5 + p4 ≤ 16)

private def checkC10_root (m0 p0 : ℕ) : Bool :=
  let c2 := validTree4.filter (fun m p => decide (p ≤ p0) && ((m &&& forbC10 2 m0) == 0))
  let c4 := validTree4.filter (fun m p => decide (p ≤ p0) && ((m &&& forbC10 4 m0) == 0))
  let m2 := c2.maxP; let m4 := c4.maxP
  if p0 + m2 + m2 + m4 + m4 ≤ 10 then true else
  c4.all fun x4 p4 =>
    if p0 + p4 + m2 + m2 + m4 ≤ 10 then true else
    let f4_2 := forbC10 2 x4; let f4_4 := forbC10 4 x4
    c4.all fun x6 p6 =>
      if (x6 &&& f4_2) != 0 then true else
      if p0 + p4 + p6 + m2 + m2 ≤ 10 then true else
      let f6_2 := forbC10 2 x6; let f6_4 := forbC10 4 x6
      c2.all fun x2 p2 =>
        if (x2 &&& (f4_2 ||| f6_4)) != 0 then true else
        if p0 + p4 + p6 + p2 + m2 ≤ 10 then true else
        let f2_4 := forbC10 4 x2
        c2.all fun x8 p8 =>
          if (x8 &&& (f4_4 ||| f6_2 ||| f2_4)) != 0 then true else
          decide (p0 + p4 + p6 + p2 + p8 ≤ 10)

private def cycD12 (a b : ℕ) : ℕ :=
  let d := (a + 12 - b) % 12
  min d (12 - d)

private def checkC12_root (v0 v1 v2 v3 v4 m0 p0 : ℕ) : Bool :=
  let c1 := validTree4.filter (fun m p => decide (p ≤ p0) && ((m &&& forbC12 (cycD12 v0 v1) m0) == 0))
  let c2 := validTree4.filter (fun m p => decide (p ≤ p0) && ((m &&& forbC12 (cycD12 v0 v2) m0) == 0))
  let c3 := validTree4.filter (fun m p => decide (p ≤ p0) && ((m &&& forbC12 (cycD12 v0 v3) m0) == 0))
  let c4 := validTree4.filter (fun m p => decide (p ≤ p0) && ((m &&& forbC12 (cycD12 v0 v4) m0) == 0))
  let m1 := c1.maxP; let m2 := c2.maxP; let m3 := c3.maxP; let m4 := c4.maxP
  if p0 + m1 + m2 + m3 + m4 ≤ 13 then true else
  c1.all fun x1 p1 =>
    if p0 + p1 + m2 + m3 + m4 ≤ 13 then true else
    let f12 := forbC12 (cycD12 v1 v2) x1
    let f13 := forbC12 (cycD12 v1 v3) x1
    let f14 := forbC12 (cycD12 v1 v4) x1
    c2.all fun x2 p2 =>
      if (x2 &&& f12) != 0 then true else
      if p0 + p1 + p2 + m3 + m4 ≤ 13 then true else
      let f23 := forbC12 (cycD12 v2 v3) x2
      let f24 := forbC12 (cycD12 v2 v4) x2
      c3.all fun x3 p3 =>
        if (x3 &&& (f13 ||| f23)) != 0 then true else
        if p0 + p1 + p2 + p3 + m4 ≤ 13 then true else
        let f34 := forbC12 (cycD12 v3 v4) x3
        c4.all fun x4 p4 =>
          if (x4 &&& (f14 ||| f24 ||| f34)) != 0 then true else
          decide (p0 + p1 + p2 + p3 + p4 ≤ 13)

-- 4-tuple (0, 2, 5, 7) on C_{2r} (r >= 7): dists (0,2)->2(forb 5), (0,5)->5(forb 2), (0,7)->7(forb 0), (2,5)->3(forb 4), (2,7)->5(forb 2), (5,7)->2(forb 5)!
private def forbPath (L m : ℕ) : ℕ :=
  match L with
  | 2 => forbD m 5
  | 3 => forbD m 4
  | 5 => forbD m 2
  | _ => m

private def check4tup_0 (m0 p0 : ℕ) : Bool :=
  let c2 := validTree4.filter (fun m p => decide (p ≤ p0) && ((m &&& forbPath 2 m0) == 0))
  let c5 := validTree4.filter (fun m p => decide (p ≤ p0) && ((m &&& forbPath 5 m0) == 0))
  let c7 := validTree4.filter (fun m p => decide (p ≤ p0) && ((m &&& forbPath 7 m0) == 0))
  let m2 := c2.maxP; let m5 := c5.maxP; let m7 := c7.maxP
  if p0 + m2 + m5 + m7 ≤ 11 then true else
  c7.all fun x7 p7 =>
    if p0 + p7 + m2 + m5 ≤ 11 then true else
    let f7_2 := forbPath 5 x7; let f7_5 := forbPath 2 x7
    c5.all fun x5 p5 =>
      if (x5 &&& f7_5) != 0 then true else
      if p0 + p7 + p5 + m2 ≤ 11 then true else
      let f5_2 := forbPath 3 x5
      c2.all fun x2 p2 =>
        if (x2 &&& (f7_2 ||| f5_2)) != 0 then true else
        decide (p0 + p7 + p5 + p2 ≤ 11)

private def check4tup_2 (m2 p2 : ℕ) : Bool :=
  let c0 := validTree4.filter (fun m p => decide (p ≤ p2) && ((m &&& forbPath 2 m2) == 0))
  let c5 := validTree4.filter (fun m p => decide (p ≤ p2) && ((m &&& forbPath 3 m2) == 0))
  let c7 := validTree4.filter (fun m p => decide (p ≤ p2) && ((m &&& forbPath 5 m2) == 0))
  let m0 := c0.maxP; let m5 := c5.maxP; let m7 := c7.maxP
  if p2 + m0 + m5 + m7 ≤ 11 then true else
  c5.all fun x5 p5 =>
    if p2 + p5 + m0 + m7 ≤ 11 then true else
    let f5_0 := forbPath 5 x5; let f5_7 := forbPath 2 x5
    c7.all fun x7 p7 =>
      if (x7 &&& f5_7) != 0 then true else
      if p2 + p5 + p7 + m0 ≤ 11 then true else
      let f7_0 := forbPath 7 x7
      c0.all fun x0 p0 =>
        if (x0 &&& (f5_0 ||| f7_0)) != 0 then true else
        decide (p2 + p5 + p7 + p0 ≤ 11)


-- Per-root decide lemmas for C6 (12 roots):
private lemma dec_C6_7 : checkC6_root 7 3 = true := by decide
private lemma dec_C6_11 : checkC6_root 11 3 = true := by decide
private lemma dec_C6_13 : checkC6_root 13 3 = true := by decide
private lemma dec_C6_15 : checkC6_root 15 4 = true := by decide
private lemma dec_C6_37 : checkC6_root 37 3 = true := by decide
private lemma dec_C6_41 : checkC6_root 41 3 = true := by decide
private lemma dec_C6_45 : checkC6_root 45 4 = true := by decide
private lemma dec_C6_67 : checkC6_root 67 3 = true := by decide
private lemma dec_C6_73 : checkC6_root 73 3 = true := by decide
private lemma dec_C6_75 : checkC6_root 75 4 = true := by decide
private lemma dec_C6_105 : checkC6_root 105 4 = true := by decide
private lemma dec_C6_293 : checkC6_root 293 4 = true := by decide

-- Per-root decide lemmas for C7 (16 roots):
private lemma dec_C7_3 : checkC7_root 3 2 = true := by decide
private lemma dec_C7_5 : checkC7_root 5 2 = true := by decide
private lemma dec_C7_7 : checkC7_root 7 3 = true := by decide
private lemma dec_C7_9 : checkC7_root 9 2 = true := by decide
private lemma dec_C7_11 : checkC7_root 11 3 = true := by decide
private lemma dec_C7_13 : checkC7_root 13 3 = true := by decide
private lemma dec_C7_15 : checkC7_root 15 4 = true := by decide
private lemma dec_C7_33 : checkC7_root 33 2 = true := by decide
private lemma dec_C7_37 : checkC7_root 37 3 = true := by decide
private lemma dec_C7_41 : checkC7_root 41 3 = true := by decide
private lemma dec_C7_45 : checkC7_root 45 4 = true := by decide
private lemma dec_C7_67 : checkC7_root 67 3 = true := by decide
private lemma dec_C7_73 : checkC7_root 73 3 = true := by decide
private lemma dec_C7_75 : checkC7_root 75 4 = true := by decide
private lemma dec_C7_105 : checkC7_root 105 4 = true := by decide
private lemma dec_C7_293 : checkC7_root 293 4 = true := by decide

-- Per-root decide lemmas for C8 (12 roots):
private lemma dec_C8_7 : checkC8_root 7 3 = true := by decide
private lemma dec_C8_11 : checkC8_root 11 3 = true := by decide
private lemma dec_C8_13 : checkC8_root 13 3 = true := by decide
private lemma dec_C8_15 : checkC8_root 15 4 = true := by decide
private lemma dec_C8_37 : checkC8_root 37 3 = true := by decide
private lemma dec_C8_41 : checkC8_root 41 3 = true := by decide
private lemma dec_C8_45 : checkC8_root 45 4 = true := by decide
private lemma dec_C8_67 : checkC8_root 67 3 = true := by decide
private lemma dec_C8_73 : checkC8_root 73 3 = true := by decide
private lemma dec_C8_75 : checkC8_root 75 4 = true := by decide
private lemma dec_C8_105 : checkC8_root 105 4 = true := by decide
private lemma dec_C8_293 : checkC8_root 293 4 = true := by decide

-- Per-root decide lemmas for C10 even-5 (12 roots):
private lemma dec_C10_7 : checkC10_root 7 3 = true := by decide
private lemma dec_C10_11 : checkC10_root 11 3 = true := by decide
private lemma dec_C10_13 : checkC10_root 13 3 = true := by decide
private lemma dec_C10_15 : checkC10_root 15 4 = true := by decide
private lemma dec_C10_37 : checkC10_root 37 3 = true := by decide
private lemma dec_C10_41 : checkC10_root 41 3 = true := by decide
private lemma dec_C10_45 : checkC10_root 45 4 = true := by decide
private lemma dec_C10_67 : checkC10_root 67 3 = true := by decide
private lemma dec_C10_73 : checkC10_root 73 3 = true := by decide
private lemma dec_C10_75 : checkC10_root 75 4 = true := by decide
private lemma dec_C10_105 : checkC10_root 105 4 = true := by decide
private lemma dec_C10_293 : checkC10_root 293 4 = true := by decide

-- Per-root decide lemmas for C12 5-tuple (0,1,3,5,7) (5 positions x 12 roots):
private lemma dec_C12_p0_7 : checkC12_root 0 5 7 3 1 7 3 = true := by decide
private lemma dec_C12_p0_11 : checkC12_root 0 5 7 3 1 11 3 = true := by decide
private lemma dec_C12_p0_13 : checkC12_root 0 5 7 3 1 13 3 = true := by decide
private lemma dec_C12_p0_15 : checkC12_root 0 5 7 3 1 15 4 = true := by decide
private lemma dec_C12_p0_37 : checkC12_root 0 5 7 3 1 37 3 = true := by decide
private lemma dec_C12_p0_41 : checkC12_root 0 5 7 3 1 41 3 = true := by decide
private lemma dec_C12_p0_45 : checkC12_root 0 5 7 3 1 45 4 = true := by decide
private lemma dec_C12_p0_67 : checkC12_root 0 5 7 3 1 67 3 = true := by decide
private lemma dec_C12_p0_73 : checkC12_root 0 5 7 3 1 73 3 = true := by decide
private lemma dec_C12_p0_75 : checkC12_root 0 5 7 3 1 75 4 = true := by decide
private lemma dec_C12_p0_105 : checkC12_root 0 5 7 3 1 105 4 = true := by decide
private lemma dec_C12_p0_293 : checkC12_root 0 5 7 3 1 293 4 = true := by decide
private lemma dec_C12_p1_7 : checkC12_root 1 7 5 3 0 7 3 = true := by decide
private lemma dec_C12_p1_11 : checkC12_root 1 7 5 3 0 11 3 = true := by decide
private lemma dec_C12_p1_13 : checkC12_root 1 7 5 3 0 13 3 = true := by decide
private lemma dec_C12_p1_15 : checkC12_root 1 7 5 3 0 15 4 = true := by decide
private lemma dec_C12_p1_37 : checkC12_root 1 7 5 3 0 37 3 = true := by decide
private lemma dec_C12_p1_41 : checkC12_root 1 7 5 3 0 41 3 = true := by decide
private lemma dec_C12_p1_45 : checkC12_root 1 7 5 3 0 45 4 = true := by decide
private lemma dec_C12_p1_67 : checkC12_root 1 7 5 3 0 67 3 = true := by decide
private lemma dec_C12_p1_73 : checkC12_root 1 7 5 3 0 73 3 = true := by decide
private lemma dec_C12_p1_75 : checkC12_root 1 7 5 3 0 75 4 = true := by decide
private lemma dec_C12_p1_105 : checkC12_root 1 7 5 3 0 105 4 = true := by decide
private lemma dec_C12_p1_293 : checkC12_root 1 7 5 3 0 293 4 = true := by decide
private lemma dec_C12_p3_7 : checkC12_root 3 0 7 5 1 7 3 = true := by decide
private lemma dec_C12_p3_11 : checkC12_root 3 0 7 5 1 11 3 = true := by decide
private lemma dec_C12_p3_13 : checkC12_root 3 0 7 5 1 13 3 = true := by decide
private lemma dec_C12_p3_15 : checkC12_root 3 0 7 5 1 15 4 = true := by decide
private lemma dec_C12_p3_37 : checkC12_root 3 0 7 5 1 37 3 = true := by decide
private lemma dec_C12_p3_41 : checkC12_root 3 0 7 5 1 41 3 = true := by decide
private lemma dec_C12_p3_45 : checkC12_root 3 0 7 5 1 45 4 = true := by decide
private lemma dec_C12_p3_67 : checkC12_root 3 0 7 5 1 67 3 = true := by decide
private lemma dec_C12_p3_73 : checkC12_root 3 0 7 5 1 73 3 = true := by decide
private lemma dec_C12_p3_75 : checkC12_root 3 0 7 5 1 75 4 = true := by decide
private lemma dec_C12_p3_105 : checkC12_root 3 0 7 5 1 105 4 = true := by decide
private lemma dec_C12_p3_293 : checkC12_root 3 0 7 5 1 293 4 = true := by decide
private lemma dec_C12_p5_7 : checkC12_root 5 0 1 7 3 7 3 = true := by decide
private lemma dec_C12_p5_11 : checkC12_root 5 0 1 7 3 11 3 = true := by decide
private lemma dec_C12_p5_13 : checkC12_root 5 0 1 7 3 13 3 = true := by decide
private lemma dec_C12_p5_15 : checkC12_root 5 0 1 7 3 15 4 = true := by decide
private lemma dec_C12_p5_37 : checkC12_root 5 0 1 7 3 37 3 = true := by decide
private lemma dec_C12_p5_41 : checkC12_root 5 0 1 7 3 41 3 = true := by decide
private lemma dec_C12_p5_45 : checkC12_root 5 0 1 7 3 45 4 = true := by decide
private lemma dec_C12_p5_67 : checkC12_root 5 0 1 7 3 67 3 = true := by decide
private lemma dec_C12_p5_73 : checkC12_root 5 0 1 7 3 73 3 = true := by decide
private lemma dec_C12_p5_75 : checkC12_root 5 0 1 7 3 75 4 = true := by decide
private lemma dec_C12_p5_105 : checkC12_root 5 0 1 7 3 105 4 = true := by decide
private lemma dec_C12_p5_293 : checkC12_root 5 0 1 7 3 293 4 = true := by decide
private lemma dec_C12_p7_7 : checkC12_root 7 0 1 3 5 7 3 = true := by decide
private lemma dec_C12_p7_11 : checkC12_root 7 0 1 3 5 11 3 = true := by decide
private lemma dec_C12_p7_13 : checkC12_root 7 0 1 3 5 13 3 = true := by decide
private lemma dec_C12_p7_15 : checkC12_root 7 0 1 3 5 15 4 = true := by decide
private lemma dec_C12_p7_37 : checkC12_root 7 0 1 3 5 37 3 = true := by decide
private lemma dec_C12_p7_41 : checkC12_root 7 0 1 3 5 41 3 = true := by decide
private lemma dec_C12_p7_45 : checkC12_root 7 0 1 3 5 45 4 = true := by decide
private lemma dec_C12_p7_67 : checkC12_root 7 0 1 3 5 67 3 = true := by decide
private lemma dec_C12_p7_73 : checkC12_root 7 0 1 3 5 73 3 = true := by decide
private lemma dec_C12_p7_75 : checkC12_root 7 0 1 3 5 75 4 = true := by decide
private lemma dec_C12_p7_105 : checkC12_root 7 0 1 3 5 105 4 = true := by decide
private lemma dec_C12_p7_293 : checkC12_root 7 0 1 3 5 293 4 = true := by decide

-- Per-root decide lemmas for 4-tuple (0,2,5,7) on C_{{>=14}} (2 symmetric positions x 12 roots):
private lemma dec_4t0_7 : check4tup_0 7 3 = true := by decide
private lemma dec_4t2_7 : check4tup_2 7 3 = true := by decide
private lemma dec_4t0_11 : check4tup_0 11 3 = true := by decide
private lemma dec_4t2_11 : check4tup_2 11 3 = true := by decide
private lemma dec_4t0_13 : check4tup_0 13 3 = true := by decide
private lemma dec_4t2_13 : check4tup_2 13 3 = true := by decide
private lemma dec_4t0_15 : check4tup_0 15 4 = true := by decide
private lemma dec_4t2_15 : check4tup_2 15 4 = true := by decide
private lemma dec_4t0_37 : check4tup_0 37 3 = true := by decide
private lemma dec_4t2_37 : check4tup_2 37 3 = true := by decide
private lemma dec_4t0_41 : check4tup_0 41 3 = true := by decide
private lemma dec_4t2_41 : check4tup_2 41 3 = true := by decide
private lemma dec_4t0_45 : check4tup_0 45 4 = true := by decide
private lemma dec_4t2_45 : check4tup_2 45 4 = true := by decide
private lemma dec_4t0_67 : check4tup_0 67 3 = true := by decide
private lemma dec_4t2_67 : check4tup_2 67 3 = true := by decide
private lemma dec_4t0_73 : check4tup_0 73 3 = true := by decide
private lemma dec_4t2_73 : check4tup_2 73 3 = true := by decide
private lemma dec_4t0_75 : check4tup_0 75 4 = true := by decide
private lemma dec_4t2_75 : check4tup_2 75 4 = true := by decide
private lemma dec_4t0_105 : check4tup_0 105 4 = true := by decide
private lemma dec_4t2_105 : check4tup_2 105 4 = true := by decide
private lemma dec_4t0_293 : check4tup_0 293 4 = true := by decide
private lemma dec_4t2_293 : check4tup_2 293 4 = true := by decide

/-! ### Section 4: Soundness of All `C_K` vs `C_11` Checkers & Main Theorem -/

private lemma checkC6_all_canon : ∀ m0 ∈ canonList3, checkC6_root m0 (maskPop11 m0) = true := by
  intro m0 hm0
  simp only [canonList3, List.mem_cons, List.not_mem_nil, or_false] at hm0
  rcases hm0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dec_C6_7
  · exact dec_C6_11
  · exact dec_C6_13
  · exact dec_C6_15
  · exact dec_C6_37
  · exact dec_C6_41
  · exact dec_C6_45
  · exact dec_C6_67
  · exact dec_C6_73
  · exact dec_C6_75
  · exact dec_C6_105
  · exact dec_C6_293

private lemma checkC7_all_canon : ∀ m0 ∈ canonList2, checkC7_root m0 (maskPop11 m0) = true := by
  intro m0 hm0
  simp only [canonList2, List.mem_cons, List.not_mem_nil, or_false] at hm0
  rcases hm0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dec_C7_3
  · exact dec_C7_5
  · exact dec_C7_7
  · exact dec_C7_9
  · exact dec_C7_11
  · exact dec_C7_13
  · exact dec_C7_15
  · exact dec_C7_33
  · exact dec_C7_37
  · exact dec_C7_41
  · exact dec_C7_45
  · exact dec_C7_67
  · exact dec_C7_73
  · exact dec_C7_75
  · exact dec_C7_105
  · exact dec_C7_293

private lemma checkC8_all_canon : ∀ m0 ∈ canonList3, checkC8_root m0 (maskPop11 m0) = true := by
  intro m0 hm0
  simp only [canonList3, List.mem_cons, List.not_mem_nil, or_false] at hm0
  rcases hm0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dec_C8_7
  · exact dec_C8_11
  · exact dec_C8_13
  · exact dec_C8_15
  · exact dec_C8_37
  · exact dec_C8_41
  · exact dec_C8_45
  · exact dec_C8_67
  · exact dec_C8_73
  · exact dec_C8_75
  · exact dec_C8_105
  · exact dec_C8_293

private lemma checkC10_all_canon : ∀ m0 ∈ canonList3, checkC10_root m0 (maskPop11 m0) = true := by
  intro m0 hm0
  simp only [canonList3, List.mem_cons, List.not_mem_nil, or_false] at hm0
  rcases hm0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dec_C10_7
  · exact dec_C10_11
  · exact dec_C10_13
  · exact dec_C10_15
  · exact dec_C10_37
  · exact dec_C10_41
  · exact dec_C10_45
  · exact dec_C10_67
  · exact dec_C10_73
  · exact dec_C10_75
  · exact dec_C10_105
  · exact dec_C10_293

private lemma checkC12_p0_all : ∀ m0 ∈ canonList3, checkC12_root 0 5 7 3 1 m0 (maskPop11 m0) = true := by
  intro m0 hm0; simp only [canonList3, List.mem_cons, List.not_mem_nil, or_false] at hm0
  rcases hm0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dec_C12_p0_7
  · exact dec_C12_p0_11
  · exact dec_C12_p0_13
  · exact dec_C12_p0_15
  · exact dec_C12_p0_37
  · exact dec_C12_p0_41
  · exact dec_C12_p0_45
  · exact dec_C12_p0_67
  · exact dec_C12_p0_73
  · exact dec_C12_p0_75
  · exact dec_C12_p0_105
  · exact dec_C12_p0_293

private lemma checkC12_p1_all : ∀ m0 ∈ canonList3, checkC12_root 1 7 5 3 0 m0 (maskPop11 m0) = true := by
  intro m0 hm0; simp only [canonList3, List.mem_cons, List.not_mem_nil, or_false] at hm0
  rcases hm0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dec_C12_p1_7
  · exact dec_C12_p1_11
  · exact dec_C12_p1_13
  · exact dec_C12_p1_15
  · exact dec_C12_p1_37
  · exact dec_C12_p1_41
  · exact dec_C12_p1_45
  · exact dec_C12_p1_67
  · exact dec_C12_p1_73
  · exact dec_C12_p1_75
  · exact dec_C12_p1_105
  · exact dec_C12_p1_293

private lemma checkC12_p3_all : ∀ m0 ∈ canonList3, checkC12_root 3 0 7 5 1 m0 (maskPop11 m0) = true := by
  intro m0 hm0; simp only [canonList3, List.mem_cons, List.not_mem_nil, or_false] at hm0
  rcases hm0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dec_C12_p3_7
  · exact dec_C12_p3_11
  · exact dec_C12_p3_13
  · exact dec_C12_p3_15
  · exact dec_C12_p3_37
  · exact dec_C12_p3_41
  · exact dec_C12_p3_45
  · exact dec_C12_p3_67
  · exact dec_C12_p3_73
  · exact dec_C12_p3_75
  · exact dec_C12_p3_105
  · exact dec_C12_p3_293

private lemma checkC12_p5_all : ∀ m0 ∈ canonList3, checkC12_root 5 0 1 7 3 m0 (maskPop11 m0) = true := by
  intro m0 hm0; simp only [canonList3, List.mem_cons, List.not_mem_nil, or_false] at hm0
  rcases hm0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dec_C12_p5_7
  · exact dec_C12_p5_11
  · exact dec_C12_p5_13
  · exact dec_C12_p5_15
  · exact dec_C12_p5_37
  · exact dec_C12_p5_41
  · exact dec_C12_p5_45
  · exact dec_C12_p5_67
  · exact dec_C12_p5_73
  · exact dec_C12_p5_75
  · exact dec_C12_p5_105
  · exact dec_C12_p5_293

private lemma checkC12_p7_all : ∀ m0 ∈ canonList3, checkC12_root 7 0 1 3 5 m0 (maskPop11 m0) = true := by
  intro m0 hm0; simp only [canonList3, List.mem_cons, List.not_mem_nil, or_false] at hm0
  rcases hm0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dec_C12_p7_7
  · exact dec_C12_p7_11
  · exact dec_C12_p7_13
  · exact dec_C12_p7_15
  · exact dec_C12_p7_37
  · exact dec_C12_p7_41
  · exact dec_C12_p7_45
  · exact dec_C12_p7_67
  · exact dec_C12_p7_73
  · exact dec_C12_p7_75
  · exact dec_C12_p7_105
  · exact dec_C12_p7_293

private lemma check4t0_all : ∀ m0 ∈ canonList3, check4tup_0 m0 (maskPop11 m0) = true := by
  intro m0 hm0; simp only [canonList3, List.mem_cons, List.not_mem_nil, or_false] at hm0
  rcases hm0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dec_4t0_7
  · exact dec_4t0_11
  · exact dec_4t0_13
  · exact dec_4t0_15
  · exact dec_4t0_37
  · exact dec_4t0_41
  · exact dec_4t0_45
  · exact dec_4t0_67
  · exact dec_4t0_73
  · exact dec_4t0_75
  · exact dec_4t0_105
  · exact dec_4t0_293

private lemma check4t2_all : ∀ m0 ∈ canonList3, check4tup_2 m0 (maskPop11 m0) = true := by
  intro m0 hm0; simp only [canonList3, List.mem_cons, List.not_mem_nil, or_false] at hm0
  rcases hm0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dec_4t2_7
  · exact dec_4t2_11
  · exact dec_4t2_13
  · exact dec_4t2_15
  · exact dec_4t2_37
  · exact dec_4t2_41
  · exact dec_4t2_45
  · exact dec_4t2_67
  · exact dec_4t2_73
  · exact dec_4t2_75
  · exact dec_4t2_105
  · exact dec_4t2_293

private lemma rotCopy_adj {L : ℕ} (hL : 3 ≤ L) (r a b : Fin L)
    (hab : (cycleGraph L).Adj a b) :
    (cycleGraph L).Adj ⟨(a.val + r.val) % L, Nat.mod_lt _ (by omega)⟩
                       ⟨(b.val + r.val) % L, Nat.mod_lt _ (by omega)⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  have hmk : ∀ x : Fin (k + 2),
      (⟨(x.val + r.val) % (k + 2), Nat.mod_lt _ (by omega)⟩ : Fin (k + 2)) = x + r :=
    fun _ => Fin.ext rfl
  rw [hmk a, hmk b]
  rw [SimpleGraph.cycleGraph_adj] at hab ⊢
  rcases hab with h | h
  · left; rw [add_sub_add_right_eq_sub]; exact h
  · right; rw [add_sub_add_right_eq_sub]; exact h

/-- Rotate a `Copy (cycleGraph L) G` by `r : Fin L`. -/
private def rotCopy {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) (r : Fin L) : Copy (cycleGraph L) G :=
  ⟨⟨fun i => f ⟨(i.val + r.val) % L, Nat.mod_lt _ (by omega)⟩,
    fun {a b} hab => f.toHom.map_rel' (rotCopy_adj hL r a b hab)⟩,
   by
    intro a b hEq
    have hmod := congrArg Fin.val (f.injective hEq)
    have h1 : (r.val + a.val) % L = (r.val + b.val) % L := by
      rw [Nat.add_comm r.val a.val, Nat.add_comm r.val b.val]; exact hmod
    exact Fin.ext (mod_add_cancel r.isLt a.isLt b.isLt h1)⟩

@[simp] private lemma rotCopy_apply {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) (r i : Fin L) :
    rotCopy hL f r i = f ⟨(i.val + r.val) % L, Nat.mod_lt _ (by omega)⟩ := rfl

private lemma range_rotCopy {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) (r : Fin L) :
    Set.range (rotCopy hL f r) = Set.range f := by
  ext v; constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨⟨(j.val + L - r.val) % L, Nat.mod_lt _ (by omega)⟩, ?_⟩
    rw [rotCopy_apply]; congr 1; apply Fin.ext; dsimp
    have := j.isLt; have := r.isLt
    rw [Nat.mod_add_mod, show j.val + L - r.val + r.val = j.val + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma filt_pred_true {px p0 x f : ℕ} (hle : px ≤ p0) (h0 : (x &&& f) = 0) :
    (decide (px ≤ p0) && ((x &&& f) == 0)) = true := by
  rw [decide_eq_true hle, beq_iff_eq.mpr h0]; rfl

private lemma ite_true_else_eq {P : Prop} [Decidable P] {b : Bool}
    (h : (if P then true else b) = true) (hnot : ¬ P) : b = true := by
  rw [if_neg hnot] at h; exact h

private lemma ite_bne_zero_eq {x : ℕ} {b : Bool}
    (h : (if (x != 0) then true else b) = true) (hz : x = 0) : b = true := by
  subst hz; exact h

private lemma card_filter_rotCopy {V : Type*} {G : SimpleGraph V} (f : Copy (cycleGraph 11) G)
    (r : Fin 11) (v : V) :
    (Finset.univ.filter (fun i : Fin 11 => G.Adj v (rotCopy (by omega) f r i))).card =
      (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card := by
  apply Finset.card_bij (fun i _ => (⟨(i.val + r.val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11))
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro a _ b _ hEq
    have hm := congrArg Fin.val hEq; dsimp at hm
    rw [Nat.add_comm a.val r.val, Nat.add_comm b.val r.val] at hm
    exact Fin.ext (mod_add_cancel r.isLt a.isLt b.isLt hm)
  · intro j hj
    refine ⟨⟨(j.val + 11 - r.val) % 11, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [rotCopy_apply]
      have h : (⟨((j.val + 11 - r.val) % 11 + r.val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = j := by
        apply Fin.ext; dsimp; have := j.isLt; have := r.isLt
        rw [Nat.mod_add_mod, show j.val + 11 - r.val + r.val = j.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h]; exact (Finset.mem_filter.mp hj).2
    · apply Fin.ext; dsimp; have := j.isLt; have := r.isLt
      rw [Nat.mod_add_mod, show j.val + 11 - r.val + r.val = j.val + 11 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma sum_rotCopy {V : Type*} {G : SimpleGraph V} {K : ℕ} (hK : 3 ≤ K)
    (f1 : Copy (cycleGraph K) G) (r : Fin K) (g : V → ℕ) :
    ∑ a : Fin K, g (rotCopy hK f1 r a) = ∑ a : Fin K, g (f1 a) := by
  refine Finset.sum_bij (fun a _ => (⟨(a.val + r.val) % K, Nat.mod_lt _ (by omega)⟩ : Fin K))
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ hEq => by
      have hm := congrArg Fin.val hEq; dsimp at hm
      rw [Nat.add_comm a.val r.val, Nat.add_comm b.val r.val] at hm
      exact Fin.ext (mod_add_cancel r.isLt a.isLt b.isLt hm))
    (fun b _ => ⟨⟨(b.val + K - r.val) % K, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, by
      apply Fin.ext; dsimp; have := b.isLt; have := r.isLt
      rw [Nat.mod_add_mod, show b.val + K - r.val + r.val = b.val + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]⟩)
    (fun _ _ => rfl)

/-- Bridge from `C_9`-freeness of `f1 : C_K` and `f2 : C_11` to `m_b &&& forbD m_a dd = 0`. -/
private lemma land_forbD_of_cycle {V : Type*} {G : SimpleGraph V} {K : ℕ} (hK : 3 ≤ K)
    (f1 : Copy (cycleGraph K) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (a b : Fin K) (dd : ℕ) (hdd : dd ≤ 5)
    (hconf : crossConflict K 11 9 ((b.val + K - a.val) % K) dd = true ∧
             crossConflict K 11 9 ((b.val + K - a.val) % K) ((11 - dd) % 11) = true) :
    let ma := finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i)))
    let mb := finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 b) (f2 i)))
    (mb &&& forbD ma dd) = 0 := by
  dsimp only
  apply land_forbD_eq_zero (finsetToMask11_lt _) (finsetToMask11_lt _) hdd
  intro i j hi hj
  have ha := (Finset.mem_filter.mp ((maskBit11_finsetToMask11 _ i).mp hi)).2
  have hb := (Finset.mem_filter.mp ((maskBit11_finsetToMask11 _ j).mp hj)).2
  constructor
  · intro heq
    exact hno9 (cycle_of_crossConflict hK (by omega) f1 f2 hdisj a b i j ha hb (by rw [heq]; exact hconf.1))
  · intro heq
    have heq2 : (j.val + 11 - i.val) % 11 = (11 - dd) % 11 := by
      have := i.isLt; have := j.isLt; omega
    exact hno9 (cycle_of_crossConflict hK (by omega) f1 f2 hdisj a b i j ha hb (by rw [heq2]; exact hconf.2))

private lemma validMask_of_ext {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 11) G) (hno9 : ¬ (cycleGraph 9 ⊑ G))
    {v : V} (hv : v ∉ Set.range f) :
    isValidMask11 (finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i)))) = true := by
  simp only [isValidMask11, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  intro k hk; by_contra hboth
  have hb : maskBit11 (finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i)))) k = true ∧
            maskBit11 (finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i)))) ((k + 4) % 11) = true := by
    cases h1 : maskBit11 (finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i)))) k <;>
    cases h2 : maskBit11 (finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i)))) ((k + 4) % 11) <;>
    simp_all
  have h1 := (Finset.mem_filter.mp ((maskBit11_finsetToMask11 _ ⟨k, hk⟩).mp hb.1)).2
  have h2 := (Finset.mem_filter.mp ((maskBit11_finsetToMask11 _ ⟨(k + 4) % 11, Nat.mod_lt _ (by omega)⟩).mp hb.2)).2
  exact hno9 (cycle_of_ext_ccw (by omega) f hv ⟨k, hk⟩ (by omega) (by omega) h1 h2)

/-- Rotate `f2 : C_11` so that `v0`'s mask lies in `canonList2` (when `2 <= deg <= 4`). -/
private lemma exists_rot_canon2 {V : Type*} {G : SimpleGraph V}
    (f2 : Copy (cycleGraph 11) G) (hno9 : ¬ (cycleGraph 9 ⊑ G))
    {v0 : V} (hv0 : v0 ∉ Set.range f2)
    (hge : 2 ≤ (Finset.univ.filter (fun i : Fin 11 => G.Adj v0 (f2 i))).card)
    (hle : (Finset.univ.filter (fun i : Fin 11 => G.Adj v0 (f2 i))).card ≤ 4) :
    ∃ r : Fin 11,
      finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj v0 (rotCopy (by omega) f2 r i))) ∈ canonList2 := by
  let S := Finset.univ.filter (fun i : Fin 11 => G.Adj v0 (f2 i))
  have h := of_allLt2048 exists_rot_canon2_dec (finsetToMask11_lt S)
  have hv : isValidMask11 (finsetToMask11 S) = true := validMask_of_ext f2 hno9 hv0
  have hp : maskPop11 (finsetToMask11 S) = S.card := maskPop11_finsetToMask11 S
  rw [show (isValidMask11 (finsetToMask11 S) && decide (2 ≤ maskPop11 (finsetToMask11 S)) &&
      decide (maskPop11 (finsetToMask11 S) ≤ 4)) = true by
        rw [hv, hp, decide_eq_true hge, decide_eq_true hle]; rfl] at h
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, List.contains_eq_mem] at h
  obtain ⟨r, hr, hmem⟩ := h
  refine ⟨⟨r, hr⟩, ?_⟩
  have hrot := rotMask11_finsetToMask11 S ⟨r, hr⟩
  have hfeq : Finset.univ.filter (fun i : Fin 11 => G.Adj v0 (rotCopy (by omega) f2 ⟨r, hr⟩ i)) =
      Finset.univ.filter (fun i : Fin 11 => (⟨(i.val + r) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S) := by
    ext i; rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, rotCopy_apply, S, Finset.mem_filter]
  rw [hfeq, ← hrot]; exact of_decide_eq_true hmem

private lemma exists_rot_canon3 {V : Type*} {G : SimpleGraph V}
    (f2 : Copy (cycleGraph 11) G) (hno9 : ¬ (cycleGraph 9 ⊑ G))
    {v0 : V} (hv0 : v0 ∉ Set.range f2)
    (hge : 3 ≤ (Finset.univ.filter (fun i : Fin 11 => G.Adj v0 (f2 i))).card)
    (hle : (Finset.univ.filter (fun i : Fin 11 => G.Adj v0 (f2 i))).card ≤ 4) :
    ∃ r : Fin 11,
      finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj v0 (rotCopy (by omega) f2 r i))) ∈ canonList3 := by
  let S := Finset.univ.filter (fun i : Fin 11 => G.Adj v0 (f2 i))
  have h := of_allLt2048 exists_rot_canon3_dec (finsetToMask11_lt S)
  have hv : isValidMask11 (finsetToMask11 S) = true := validMask_of_ext f2 hno9 hv0
  have hp : maskPop11 (finsetToMask11 S) = S.card := maskPop11_finsetToMask11 S
  rw [show (isValidMask11 (finsetToMask11 S) && decide (3 ≤ maskPop11 (finsetToMask11 S)) &&
      decide (maskPop11 (finsetToMask11 S) ≤ 4)) = true by
        rw [hv, hp, decide_eq_true hge, decide_eq_true hle]; rfl] at h
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, List.contains_eq_mem] at h
  obtain ⟨r, hr, hmem⟩ := h
  refine ⟨⟨r, hr⟩, ?_⟩
  have hrot := rotMask11_finsetToMask11 S ⟨r, hr⟩
  have hfeq : Finset.univ.filter (fun i : Fin 11 => G.Adj v0 (rotCopy (by omega) f2 ⟨r, hr⟩ i)) =
      Finset.univ.filter (fun i : Fin 11 => (⟨(i.val + r) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S) := by
    ext i; rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, rotCopy_apply, S, Finset.mem_filter]
  rw [hfeq, ← hrot]; exact of_decide_eq_true hmem

/-- `e(C_6, C_11) <= 15` when every vertex of `C_6` has `deg_{C_11} <= 4`. -/
lemma cross_C6_C11_le_15 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 6) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (hdeg4 : ∀ a : Fin 6, (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i))).card ≤ 4) :
    ∑ a : Fin 6, (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i))).card ≤ 15 := by
  let d : Fin 6 → ℕ := fun a => (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i))).card
  have hpair : ∀ a : Fin 6, d a + d ⟨(a.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ ≤ 5 := by
    intro a
    let b : Fin 6 := ⟨(a.val + 1) % 6, Nat.mod_lt _ (by omega)⟩
    have hstep : ∀ (x y : Fin 6), ((y.val + 6 - x.val) % 6 = 1 ∨ (y.val + 6 - x.val) % 6 = 5) →
        d y ≤ d x → d x + d y ≤ 5 := by
      intro x y hdist hle
      by_cases hx3 : 3 ≤ d x
      · have hxnot : f1 x ∉ Set.range f2 := Set.disjoint_left.mp hdisj ⟨x, rfl⟩
        have hynot : f1 y ∉ Set.range f2 := Set.disjoint_left.mp hdisj ⟨y, rfl⟩
        obtain ⟨r, hr⟩ := exists_rot_canon3 f2 hno9 hxnot hx3 (hdeg4 x)
        let f2' := rotCopy (by omega) f2 r
        have hdisj' : Disjoint (Set.range f1) (Set.range f2') := by rw [range_rotCopy]; exact hdisj
        let mx := finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 x) (f2' i)))
        let my := finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 y) (f2' i)))
        have hpx : maskPop11 mx = d x := by rw [maskPop11_finsetToMask11]; exact card_filter_rotCopy f2 r (f1 x)
        have hpy : maskPop11 my = d y := by rw [maskPop11_finsetToMask11]; exact card_filter_rotCopy f2 r (f1 y)
        have hmem_y : validTree4.mem my (d y) := by
          rw [← hpy]; exact validTree4_complete (finsetToMask11_lt _) (validMask_of_ext f2' hno9 (by rw [range_rotCopy]; exact hynot)) (by rw [hpy]; exact hdeg4 y)
        have hforb : (my &&& forbC6_1 mx) = 0 := by
          unfold forbC6_1
          refine land_or_eq_zero ?_ ?_
          · exact land_forbD_of_cycle (by omega) f1 f2' hdisj' hno9 x y 2 (by omega) (by rcases hdist with h | h <;> rw [h] <;> decide)
          · exact land_forbD_of_cycle (by omega) f1 f2' hdisj' hno9 x y 5 (by omega) (by rcases hdist with h | h <;> rw [h] <;> decide)
        have hchk := MT.all_sound (checkC6_all_canon mx hr) hmem_y
        rw [hpx] at hchk
        have hcond : (decide (d y ≤ d x) && ((my &&& forbC6_1 mx) == 0)) = true := filt_pred_true hle hforb
        rw [if_pos hcond] at hchk
        exact of_decide_eq_true hchk
      · omega
    by_cases h : d b ≤ d a
    · exact hstep a b (Or.inl (by dsimp [b]; have := a.isLt; omega)) h
    · have := hstep b a (Or.inr (by dsimp [b]; have := a.isLt; omega)) (by omega)
      dsimp only [b] at this; omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6))) (fun a _ => hpair a)
  rw [Finset.sum_add_distrib] at hsum
  have hshift : ∑ a : Fin 6, d ⟨(a.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ = ∑ a : Fin 6, d a :=
    sum_rotCopy (by omega) f1 ⟨1, by omega⟩ (fun v => (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f2 i))).card)
  rw [hshift] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  dsimp only [d] at hsum; omega

/-- `e(C_7, C_11) <= 7` when every vertex of `C_7` has `deg_{C_11} <= 4`. -/
lemma cross_C7_C11_le_7 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 7) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (hdeg4 : ∀ a : Fin 7, (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i))).card ≤ 4) :
    ∑ a : Fin 7, (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i))).card ≤ 7 := by
  let d : Fin 7 → ℕ := fun a => (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i))).card
  by_cases hall1 : ∀ a : Fin 7, d a ≤ 1
  · calc ∑ a : Fin 7, d a ≤ ∑ _a : Fin 7, 1 := Finset.sum_le_sum (fun a _ => hall1 a)
      _ = 7 := by simp
  · obtain ⟨a0, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 7)) d ⟨0, Finset.mem_univ _⟩
    have ha0_ge2 : 2 ≤ d a0 := by
      push Not at hall1; obtain ⟨a1, ha1⟩ := hall1; have := hmax a1 (Finset.mem_univ _); omega
    let g1 := rotCopy (by omega) f1 a0
    have hdisj1 : Disjoint (Set.range g1) (Set.range f2) := by rw [range_rotCopy]; exact hdisj
    have hsum_eq : ∑ a : Fin 7, d a = ∑ a : Fin 7, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g1 a) (f2 i))).card :=
      (sum_rotCopy (by omega) f1 a0 (fun v => (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f2 i))).card)).symm
    have hg0 : g1 0 = f1 a0 := by dsimp only [g1]; rw [rotCopy_apply]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt a0.isLt]
    obtain ⟨r, hr⟩ := exists_rot_canon2 f2 hno9 (Set.disjoint_left.mp hdisj1 ⟨0, rfl⟩)
      (by rw [hg0]; exact ha0_ge2) (by rw [hg0]; exact hdeg4 a0)
    let g2 := rotCopy (by omega) f2 r
    have hdisj2 : Disjoint (Set.range g1) (Set.range g2) := by rw [range_rotCopy _ f2]; exact hdisj1
    let m : Fin 7 → ℕ := fun a => finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj (g1 a) (g2 i)))
    let p : Fin 7 → ℕ := fun a => (Finset.univ.filter (fun i : Fin 11 => G.Adj (g1 a) (g2 i))).card
    have hp_eq : ∀ a : Fin 7, maskPop11 (m a) = p a := fun a => maskPop11_finsetToMask11 _
    have hp_le_p0 : ∀ a : Fin 7, p a ≤ p 0 := fun a => by
      have h1 := card_filter_rotCopy f2 r (g1 a)
      have h2 := card_filter_rotCopy f2 r (g1 0)
      change p a = _ at h1; change p 0 = _ at h2
      rw [h1, h2, hg0]
      exact hmax ⟨(a.val + a0.val) % 7, Nat.mod_lt _ (by omega)⟩ (Finset.mem_univ _)
    have hp4 : ∀ a : Fin 7, p a ≤ 4 := fun a => by
      have hle := hp_le_p0 a; have h2 := card_filter_rotCopy f2 r (g1 0)
      change p 0 = _ at h2; rw [hg0] at h2; have := hdeg4 a0; omega
    have hmem : ∀ a : Fin 7, validTree4.mem (m a) (p a) := fun a => by
      rw [← hp_eq a]
      exact validTree4_complete (finsetToMask11_lt _)
        (validMask_of_ext g2 hno9 (Set.disjoint_left.mp hdisj2 ⟨a, rfl⟩)) (by rw [hp_eq a]; exact hp4 a)
    have hfc : ∀ (a b : Fin 7) (k : ℕ),
        ((b.val + 7 - a.val) % 7 = k ∨ (a.val + 7 - b.val) % 7 = k) → k = 1 ∨ k = 2 ∨ k = 3 →
        (m b &&& forbC7 k (m a)) = 0 := by
      intro a b k hd hk
      have hd' : (b.val + 7 - a.val) % 7 = k ∨ (b.val + 7 - a.val) % 7 = 7 - k := by
        have := a.isLt; have := b.isLt; rcases hk with rfl | rfl | rfl <;> omega
      rcases hk with rfl | rfl | rfl
      · unfold forbC7; refine land_or_eq_zero ?_ ?_
        · exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 a b 1 (by omega) (by rcases hd' with h | h <;> rw [h] <;> decide)
        · exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 a b 5 (by omega) (by rcases hd' with h | h <;> rw [h] <;> decide)
      · unfold forbC7; refine land_or_eq_zero ?_ ?_
        · exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 a b 2 (by omega) (by rcases hd' with h | h <;> rw [h] <;> decide)
        · exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 a b 5 (by omega) (by rcases hd' with h | h <;> rw [h] <;> decide)
      · unfold forbC7; refine land_or_eq_zero ?_ ?_
        · exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 a b 3 (by omega) (by rcases hd' with h | h <;> rw [h] <;> decide)
        · exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 a b 4 (by omega) (by rcases hd' with h | h <;> rw [h] <;> decide)
    have hchk := checkC7_all_canon (m 0) hr
    rw [hp_eq 0] at hchk
    unfold checkC7_root at hchk
    dsimp only at hchk
    set c1 := validTree4.filter (fun x px => decide (px ≤ p 0) && ((x &&& forbC7 1 (m 0)) == 0))
    set c2 := validTree4.filter (fun x px => decide (px ≤ p 0) && ((x &&& forbC7 2 (m 0)) == 0))
    set c3 := validTree4.filter (fun x px => decide (px ≤ p 0) && ((x &&& forbC7 3 (m 0)) == 0))
    have hm1 : c1.mem (m 1) (p 1) := MT.mem_filter (hmem 1) (filt_pred_true (hp_le_p0 1) (hfc 0 1 1 (Or.inl (by decide)) (Or.inl rfl)))
    have hm6 : c1.mem (m 6) (p 6) := MT.mem_filter (hmem 6) (filt_pred_true (hp_le_p0 6) (hfc 0 6 1 (Or.inr (by decide)) (Or.inl rfl)))
    have hm2 : c2.mem (m 2) (p 2) := MT.mem_filter (hmem 2) (filt_pred_true (hp_le_p0 2) (hfc 0 2 2 (Or.inl (by decide)) (Or.inr (Or.inl rfl))))
    have hm5 : c2.mem (m 5) (p 5) := MT.mem_filter (hmem 5) (filt_pred_true (hp_le_p0 5) (hfc 0 5 2 (Or.inr (by decide)) (Or.inr (Or.inl rfl))))
    have hm3 : c3.mem (m 3) (p 3) := MT.mem_filter (hmem 3) (filt_pred_true (hp_le_p0 3) (hfc 0 3 3 (Or.inl (by decide)) (Or.inr (Or.inr rfl))))
    have hm4 : c3.mem (m 4) (p 4) := MT.mem_filter (hmem 4) (filt_pred_true (hp_le_p0 4) (hfc 0 4 3 (Or.inr (by decide)) (Or.inr (Or.inr rfl))))
    have hl1 := MT.le_maxP hm1; have hl6 := MT.le_maxP hm6
    have hl2 := MT.le_maxP hm2; have hl5 := MT.le_maxP hm5
    have hl3 := MT.le_maxP hm3; have hl4 := MT.le_maxP hm4
    have hsum7 : p 0 + p 1 + p 6 + p 2 + p 5 + p 3 + p 4 ≤ 7 := by
      by_cases h0 : p 0 + c1.maxP + c1.maxP + c2.maxP + c2.maxP + c3.maxP + c3.maxP ≤ 7
      · omega
      · have s1 := MT.all_sound (ite_true_else_eq hchk h0) hm1
        by_cases h1 : p 0 + p 1 + c1.maxP + c2.maxP + c2.maxP + c3.maxP + c3.maxP ≤ 7
        · omega
        · have s6 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s1 h1) hm6)
            (hfc 1 6 2 (Or.inr (by decide)) (Or.inr (Or.inl rfl)))
          by_cases h6 : p 0 + p 1 + p 6 + c2.maxP + c2.maxP + c3.maxP + c3.maxP ≤ 7
          · omega
          · have s2 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s6 h6) hm2)
              (land_or_eq_zero (hfc 1 2 1 (Or.inl (by decide)) (Or.inl rfl)) (hfc 6 2 3 (Or.inl (by decide)) (Or.inr (Or.inr rfl))))
            by_cases h2 : p 0 + p 1 + p 6 + p 2 + c2.maxP + c3.maxP + c3.maxP ≤ 7
            · omega
            · have s5 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s2 h2) hm5)
                (land_or_eq_zero (land_or_eq_zero (hfc 1 5 3 (Or.inr (by decide)) (Or.inr (Or.inr rfl)))
                  (hfc 6 5 1 (Or.inr (by decide)) (Or.inl rfl))) (hfc 2 5 3 (Or.inl (by decide)) (Or.inr (Or.inr rfl))))
              by_cases h5 : p 0 + p 1 + p 6 + p 2 + p 5 + c3.maxP + c3.maxP ≤ 7
              · omega
              · have s3 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s5 h5) hm3)
                  (land_or_eq_zero (land_or_eq_zero (land_or_eq_zero (hfc 1 3 2 (Or.inl (by decide)) (Or.inr (Or.inl rfl)))
                    (hfc 6 3 3 (Or.inr (by decide)) (Or.inr (Or.inr rfl)))) (hfc 2 3 1 (Or.inl (by decide)) (Or.inl rfl)))
                    (hfc 5 3 2 (Or.inr (by decide)) (Or.inr (Or.inl rfl))))
                by_cases h3 : p 0 + p 1 + p 6 + p 2 + p 5 + p 3 + c3.maxP ≤ 7
                · omega
                · have s4 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s3 h3) hm4)
                    (land_or_eq_zero (land_or_eq_zero (land_or_eq_zero (land_or_eq_zero
                      (hfc 1 4 3 (Or.inl (by decide)) (Or.inr (Or.inr rfl)))
                      (hfc 6 4 2 (Or.inr (by decide)) (Or.inr (Or.inl rfl))))
                      (hfc 2 4 2 (Or.inl (by decide)) (Or.inr (Or.inl rfl))))
                      (hfc 5 4 1 (Or.inr (by decide)) (Or.inl rfl)))
                      (hfc 3 4 1 (Or.inl (by decide)) (Or.inl rfl)))
                  exact of_decide_eq_true s4
    have hsum_p : ∑ a : Fin 7, d a = ∑ a : Fin 7, p a := by
      rw [hsum_eq]; exact Finset.sum_congr rfl (fun a _ => (card_filter_rotCopy f2 r (g1 a)).symm)
    rw [hsum_p, Fin.sum_univ_seven]; omega

/-- `e(C_8, C_11) <= 16` when every vertex of `C_8` has `deg_{C_11} <= 4`. -/
lemma cross_C8_C11_le_16 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 8) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (hdeg4 : ∀ a : Fin 8, (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i))).card ≤ 4) :
    ∑ a : Fin 8, (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i))).card ≤ 16 := by
  let d : Fin 8 → ℕ := fun a => (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i))).card
  by_cases hall2 : ∀ a : Fin 8, d a ≤ 2
  · calc ∑ a : Fin 8, d a ≤ ∑ _a : Fin 8, 2 := Finset.sum_le_sum (fun a _ => hall2 a)
      _ = 16 := by simp
  · obtain ⟨a0, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 8)) d ⟨0, Finset.mem_univ _⟩
    have ha0_ge3 : 3 ≤ d a0 := by
      push Not at hall2; obtain ⟨a1, ha1⟩ := hall2; have := hmax a1 (Finset.mem_univ _); omega
    let g1 := rotCopy (by omega) f1 a0
    have hdisj1 : Disjoint (Set.range g1) (Set.range f2) := by rw [range_rotCopy]; exact hdisj
    have hsum_eq : ∑ a : Fin 8, d a = ∑ a : Fin 8, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g1 a) (f2 i))).card :=
      (sum_rotCopy (by omega) f1 a0 (fun v => (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f2 i))).card)).symm
    have hg0 : g1 0 = f1 a0 := by dsimp only [g1]; rw [rotCopy_apply]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt a0.isLt]
    obtain ⟨r, hr⟩ := exists_rot_canon3 f2 hno9 (Set.disjoint_left.mp hdisj1 ⟨0, rfl⟩)
      (by rw [hg0]; exact ha0_ge3) (by rw [hg0]; exact hdeg4 a0)
    let g2 := rotCopy (by omega) f2 r
    have hdisj2 : Disjoint (Set.range g1) (Set.range g2) := by rw [range_rotCopy _ f2]; exact hdisj1
    let m : Fin 8 → ℕ := fun a => finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj (g1 a) (g2 i)))
    let p : Fin 8 → ℕ := fun a => (Finset.univ.filter (fun i : Fin 11 => G.Adj (g1 a) (g2 i))).card
    have hp_eq : ∀ a : Fin 8, maskPop11 (m a) = p a := fun a => maskPop11_finsetToMask11 _
    have hp_le_p0 : ∀ a : Fin 8, p a ≤ p 0 := fun a => by
      have h1 := card_filter_rotCopy f2 r (g1 a); have h2 := card_filter_rotCopy f2 r (g1 0)
      change p a = _ at h1; change p 0 = _ at h2; rw [h1, h2, hg0]
      exact hmax ⟨(a.val + a0.val) % 8, Nat.mod_lt _ (by omega)⟩ (Finset.mem_univ _)
    have hp4 : ∀ a : Fin 8, p a ≤ 4 := fun a => by
      have hle := hp_le_p0 a; have h2 := card_filter_rotCopy f2 r (g1 0)
      change p 0 = _ at h2; rw [hg0] at h2; have := hdeg4 a0; omega
    have hmem : ∀ a : Fin 8, validTree4.mem (m a) (p a) := fun a => by
      rw [← hp_eq a]
      exact validTree4_complete (finsetToMask11_lt _)
        (validMask_of_ext g2 hno9 (Set.disjoint_left.mp hdisj2 ⟨a, rfl⟩)) (by rw [hp_eq a]; exact hp4 a)
    have hfc : ∀ (a b : Fin 8) (k : ℕ),
        ((b.val + 8 - a.val) % 8 = k ∨ (a.val + 8 - b.val) % 8 = k) → k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 →
        (m b &&& forbC8 k (m a)) = 0 := by
      intro a b k hd hk
      have hd' : (b.val + 8 - a.val) % 8 = k ∨ (b.val + 8 - a.val) % 8 = 8 - k := by
        have := a.isLt; have := b.isLt; rcases hk with rfl | rfl | rfl | rfl <;> omega
      rcases hk with rfl | rfl | rfl | rfl
      · unfold forbC8; refine land_or_eq_zero ?_ ?_
        · exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 a b 0 (by omega) (by rcases hd' with h | h <;> rw [h] <;> decide)
        · exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 a b 5 (by omega) (by rcases hd' with h | h <;> rw [h] <;> decide)
      · unfold forbC8; refine land_or_eq_zero ?_ ?_
        · exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 a b 1 (by omega) (by rcases hd' with h | h <;> rw [h] <;> decide)
        · exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 a b 5 (by omega) (by rcases hd' with h | h <;> rw [h] <;> decide)
      · unfold forbC8; refine land_or_eq_zero ?_ ?_
        · exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 a b 2 (by omega) (by rcases hd' with h | h <;> rw [h] <;> decide)
        · exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 a b 4 (by omega) (by rcases hd' with h | h <;> rw [h] <;> decide)
      · unfold forbC8
        exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 a b 3 (by omega) (by rcases hd' with h | h <;> rw [h] <;> decide)
    have hchk := checkC8_all_canon (m 0) hr
    rw [hp_eq 0] at hchk; unfold checkC8_root at hchk; dsimp only at hchk
    set c1 := validTree4.filter (fun x px => decide (px ≤ p 0) && ((x &&& forbC8 1 (m 0)) == 0))
    set c2 := validTree4.filter (fun x px => decide (px ≤ p 0) && ((x &&& forbC8 2 (m 0)) == 0))
    set c3 := validTree4.filter (fun x px => decide (px ≤ p 0) && ((x &&& forbC8 3 (m 0)) == 0))
    set c4 := validTree4.filter (fun x px => decide (px ≤ p 0) && ((x &&& forbC8 4 (m 0)) == 0))
    have hm1 : c1.mem (m 1) (p 1) := MT.mem_filter (hmem 1) (filt_pred_true (hp_le_p0 1) (hfc 0 1 1 (Or.inl (by decide)) (Or.inl rfl)))
    have hm7 : c1.mem (m 7) (p 7) := MT.mem_filter (hmem 7) (filt_pred_true (hp_le_p0 7) (hfc 0 7 1 (Or.inr (by decide)) (Or.inl rfl)))
    have hm2 : c2.mem (m 2) (p 2) := MT.mem_filter (hmem 2) (filt_pred_true (hp_le_p0 2) (hfc 0 2 2 (Or.inl (by decide)) (Or.inr (Or.inl rfl))))
    have hm6 : c2.mem (m 6) (p 6) := MT.mem_filter (hmem 6) (filt_pred_true (hp_le_p0 6) (hfc 0 6 2 (Or.inr (by decide)) (Or.inr (Or.inl rfl))))
    have hm3 : c3.mem (m 3) (p 3) := MT.mem_filter (hmem 3) (filt_pred_true (hp_le_p0 3) (hfc 0 3 3 (Or.inl (by decide)) (Or.inr (Or.inr (Or.inl rfl)))))
    have hm5 : c3.mem (m 5) (p 5) := MT.mem_filter (hmem 5) (filt_pred_true (hp_le_p0 5) (hfc 0 5 3 (Or.inr (by decide)) (Or.inr (Or.inr (Or.inl rfl)))))
    have hm4 : c4.mem (m 4) (p 4) := MT.mem_filter (hmem 4) (filt_pred_true (hp_le_p0 4) (hfc 0 4 4 (Or.inl (by decide)) (Or.inr (Or.inr (Or.inr rfl)))))
    have hl1 := MT.le_maxP hm1; have hl7 := MT.le_maxP hm7
    have hl2 := MT.le_maxP hm2; have hl6 := MT.le_maxP hm6
    have hl3 := MT.le_maxP hm3; have hl5 := MT.le_maxP hm5; have hl4 := MT.le_maxP hm4
    have hsum8 : p 0 + p 1 + p 7 + p 2 + p 6 + p 3 + p 5 + p 4 ≤ 16 := by
      by_cases h0 : p 0 + c1.maxP + c1.maxP + c2.maxP + c2.maxP + c3.maxP + c3.maxP + c4.maxP ≤ 16
      · omega
      · have s1 := MT.all_sound (ite_true_else_eq hchk h0) hm1
        by_cases h1 : p 0 + p 1 + c1.maxP + c2.maxP + c2.maxP + c3.maxP + c3.maxP + c4.maxP ≤ 16
        · omega
        · have s7 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s1 h1) hm7)
            (hfc 1 7 2 (Or.inr (by decide)) (Or.inr (Or.inl rfl)))
          by_cases h7 : p 0 + p 1 + p 7 + c2.maxP + c2.maxP + c3.maxP + c3.maxP + c4.maxP ≤ 16
          · omega
          · have s2 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s7 h7) hm2)
              (land_or_eq_zero (hfc 1 2 1 (Or.inl (by decide)) (Or.inl rfl)) (hfc 7 2 3 (Or.inl (by decide)) (Or.inr (Or.inr (Or.inl rfl)))))
            by_cases h2 : p 0 + p 1 + p 7 + p 2 + c2.maxP + c3.maxP + c3.maxP + c4.maxP ≤ 16
            · omega
            · have s6 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s2 h2) hm6)
                (land_or_eq_zero (land_or_eq_zero (hfc 1 6 3 (Or.inr (by decide)) (Or.inr (Or.inr (Or.inl rfl))))
                  (hfc 7 6 1 (Or.inr (by decide)) (Or.inl rfl))) (hfc 2 6 4 (Or.inl (by decide)) (Or.inr (Or.inr (Or.inr rfl)))))
              by_cases h6 : p 0 + p 1 + p 7 + p 2 + p 6 + c3.maxP + c3.maxP + c4.maxP ≤ 16
              · omega
              · have s3 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s6 h6) hm3)
                  (land_or_eq_zero (land_or_eq_zero (land_or_eq_zero
                    (hfc 1 3 2 (Or.inl (by decide)) (Or.inr (Or.inl rfl)))
                    (hfc 7 3 4 (Or.inl (by decide)) (Or.inr (Or.inr (Or.inr rfl)))))
                    (hfc 2 3 1 (Or.inl (by decide)) (Or.inl rfl)))
                    (hfc 6 3 3 (Or.inr (by decide)) (Or.inr (Or.inr (Or.inl rfl)))))
                by_cases h3 : p 0 + p 1 + p 7 + p 2 + p 6 + p 3 + c3.maxP + c4.maxP ≤ 16
                · omega
                · have s5 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s3 h3) hm5)
                    (land_or_eq_zero (land_or_eq_zero (land_or_eq_zero (land_or_eq_zero
                      (hfc 1 5 4 (Or.inl (by decide)) (Or.inr (Or.inr (Or.inr rfl))))
                      (hfc 7 5 2 (Or.inr (by decide)) (Or.inr (Or.inl rfl))))
                      (hfc 2 5 3 (Or.inl (by decide)) (Or.inr (Or.inr (Or.inl rfl)))))
                      (hfc 6 5 1 (Or.inr (by decide)) (Or.inl rfl)))
                      (hfc 3 5 2 (Or.inl (by decide)) (Or.inr (Or.inl rfl))))
                  by_cases h5 : p 0 + p 1 + p 7 + p 2 + p 6 + p 3 + p 5 + c4.maxP ≤ 16
                  · omega
                  · have s4 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s5 h5) hm4)
                      (land_or_eq_zero (land_or_eq_zero (land_or_eq_zero (land_or_eq_zero (land_or_eq_zero
                        (hfc 1 4 3 (Or.inl (by decide)) (Or.inr (Or.inr (Or.inl rfl))))
                        (hfc 7 4 3 (Or.inr (by decide)) (Or.inr (Or.inr (Or.inl rfl)))))
                        (hfc 2 4 2 (Or.inl (by decide)) (Or.inr (Or.inl rfl))))
                        (hfc 6 4 2 (Or.inr (by decide)) (Or.inr (Or.inl rfl))))
                        (hfc 3 4 1 (Or.inl (by decide)) (Or.inl rfl)))
                        (hfc 5 4 1 (Or.inr (by decide)) (Or.inl rfl)))
                    exact of_decide_eq_true s4
    have hsum_p : ∑ a : Fin 8, d a = ∑ a : Fin 8, p a := by
      rw [hsum_eq]; exact Finset.sum_congr rfl (fun a _ => (card_filter_rotCopy f2 r (g1 a)).symm)
    rw [hsum_p, Fin.sum_univ_eight]; omega

/-- `e(C_10, C_11) <= 20` when every vertex of `C_10` has `deg_{C_11} <= 4`. -/
lemma cross_C10_C11_le_20 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 10) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (hdeg4 : ∀ a : Fin 10, (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i))).card ≤ 4) :
    ∑ a : Fin 10, (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i))).card ≤ 20 := by
  have heven : ∀ (f1' : Copy (cycleGraph 10) G),
      Disjoint (Set.range f1') (Set.range f2) →
      (∀ a : Fin 10, (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1' a) (f2 i))).card ≤ 4) →
      (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1' 0) (f2 i))).card +
      (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1' 2) (f2 i))).card +
      (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1' 4) (f2 i))).card +
      (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1' 6) (f2 i))).card +
      (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1' 8) (f2 i))).card ≤ 10 := by
    intro f1' hdisj' hdeg4'
    let d5 : Fin 5 → ℕ := fun t =>
      (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1' ⟨2 * t.val, by have := t.isLt; omega⟩) (f2 i))).card
    by_cases hall2 : ∀ t : Fin 5, d5 t ≤ 2
    · have h0 := hall2 0; have h1 := hall2 1; have h2 := hall2 2; have h3 := hall2 3; have h4 := hall2 4
      dsimp [d5] at h0 h1 h2 h3 h4; omega
    · obtain ⟨t0, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 5)) d5 ⟨0, Finset.mem_univ _⟩
      have ht0_ge3 : 3 ≤ d5 t0 := by
        push Not at hall2; obtain ⟨t1, ht1⟩ := hall2; have := hmax t1 (Finset.mem_univ _); omega
      let a0 : Fin 10 := ⟨2 * t0.val, by have := t0.isLt; omega⟩
      let g1 := rotCopy (by omega) f1' a0
      have hdisj1 : Disjoint (Set.range g1) (Set.range f2) := by rw [range_rotCopy]; exact hdisj'
      have hg0 : g1 0 = f1' a0 := by dsimp only [g1]; rw [rotCopy_apply]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt a0.isLt]
      obtain ⟨r, hr⟩ := exists_rot_canon3 f2 hno9 (Set.disjoint_left.mp hdisj1 ⟨0, rfl⟩)
        (by rw [hg0]; exact ht0_ge3) (by rw [hg0]; exact hdeg4' a0)
      let g2 := rotCopy (by omega) f2 r
      have hdisj2 : Disjoint (Set.range g1) (Set.range g2) := by rw [range_rotCopy _ f2]; exact hdisj1
      let m : Fin 10 → ℕ := fun a => finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj (g1 a) (g2 i)))
      let p : Fin 10 → ℕ := fun a => (Finset.univ.filter (fun i : Fin 11 => G.Adj (g1 a) (g2 i))).card
      have hp_eq : ∀ a : Fin 10, maskPop11 (m a) = p a := fun a => maskPop11_finsetToMask11 _
      have hp_even : ∀ t : Fin 5, p ⟨2 * t.val, by have := t.isLt; omega⟩ =
          d5 ⟨(t.val + t0.val) % 5, Nat.mod_lt _ (by omega)⟩ := fun t => by
        have h1 := card_filter_rotCopy f2 r (g1 ⟨2 * t.val, by have := t.isLt; omega⟩)
        change p ⟨2 * t.val, _⟩ = _ at h1; rw [h1]; dsimp only [g1, d5]; rw [rotCopy_apply]
        have heq : (⟨((⟨2 * t.val, by have := t.isLt; omega⟩ : Fin 10).val + a0.val) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) =
            ⟨2 * ((t.val + t0.val) % 5), by have := Nat.mod_lt (t.val + t0.val) (by omega : 0 < 5); omega⟩ :=
          Fin.ext (by dsimp [a0]; have := t.isLt; have := t0.isLt; omega)
        rw [heq]
      have hp0_eq : p 0 = d5 t0 := by
        have h1 := hp_even 0
        have hidx : (⟨2 * (0 : Fin 5).val, by omega⟩ : Fin 10) = 0 := rfl
        have h0 : (⟨((0 : Fin 5).val + t0.val) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = t0 :=
          Fin.ext (by simp [Nat.mod_eq_of_lt t0.isLt])
        rw [hidx, h0] at h1; exact h1
      have hp_le0 : ∀ t : Fin 5, p ⟨2 * t.val, by have := t.isLt; omega⟩ ≤ p 0 := fun t => by
        rw [hp_even t, hp0_eq]; exact hmax _ (Finset.mem_univ _)
      have hp4_even : ∀ t : Fin 5, p ⟨2 * t.val, by have := t.isLt; omega⟩ ≤ 4 := fun t => by
        have hle := hp_le0 t; rw [hp0_eq] at hle
        have hd4 := hdeg4' a0; dsimp only [a0] at hd4; dsimp only [d5] at hle; omega
      have hmem : ∀ t : Fin 5, validTree4.mem (m ⟨2 * t.val, by have := t.isLt; omega⟩)
          (p ⟨2 * t.val, by have := t.isLt; omega⟩) := fun t => by
        rw [← hp_eq]
        exact validTree4_complete (finsetToMask11_lt _)
          (validMask_of_ext g2 hno9 (Set.disjoint_left.mp hdisj2 ⟨_, rfl⟩)) (by rw [hp_eq]; exact hp4_even t)
      have hfc : ∀ (a b : Fin 10) (k : ℕ),
          ((b.val + 10 - a.val) % 10 = k ∨ (a.val + 10 - b.val) % 10 = k) → k = 2 ∨ k = 4 →
          (m b &&& forbC10 k (m a)) = 0 := by
        intro a b k hd hk
        have hd' : (b.val + 10 - a.val) % 10 = k ∨ (b.val + 10 - a.val) % 10 = 10 - k := by
          have := a.isLt; have := b.isLt; rcases hk with rfl | rfl <;> omega
        rcases hk with rfl | rfl
        · unfold forbC10
          exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 a b 5 (by omega) (by rcases hd' with h | h <;> rw [h] <;> decide)
        · unfold forbC10; refine land_or_eq_zero ?_ ?_
          · exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 a b 1 (by omega) (by rcases hd' with h | h <;> rw [h] <;> decide)
          · exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 a b 3 (by omega) (by rcases hd' with h | h <;> rw [h] <;> decide)
      have hchk := checkC10_all_canon (m 0) hr
      rw [hp_eq 0] at hchk; unfold checkC10_root at hchk; dsimp only at hchk
      set c2 := validTree4.filter (fun x px => decide (px ≤ p 0) && ((x &&& forbC10 2 (m 0)) == 0))
      set c4 := validTree4.filter (fun x px => decide (px ≤ p 0) && ((x &&& forbC10 4 (m 0)) == 0))
      have hm2 : c2.mem (m 2) (p 2) := MT.mem_filter (hmem 1) (filt_pred_true (hp_le0 1) (hfc 0 2 2 (Or.inl (by decide)) (Or.inl rfl)))
      have hm8 : c2.mem (m 8) (p 8) := MT.mem_filter (hmem 4) (filt_pred_true (hp_le0 4) (hfc 0 8 2 (Or.inr (by decide)) (Or.inl rfl)))
      have hm4 : c4.mem (m 4) (p 4) := MT.mem_filter (hmem 2) (filt_pred_true (hp_le0 2) (hfc 0 4 4 (Or.inl (by decide)) (Or.inr rfl)))
      have hm6 : c4.mem (m 6) (p 6) := MT.mem_filter (hmem 3) (filt_pred_true (hp_le0 3) (hfc 0 6 4 (Or.inr (by decide)) (Or.inr rfl)))
      have hl2 := MT.le_maxP hm2; have hl8 := MT.le_maxP hm8
      have hl4 := MT.le_maxP hm4; have hl6 := MT.le_maxP hm6
      have hsum5 : p 0 + p 4 + p 6 + p 2 + p 8 ≤ 10 := by
        by_cases h0 : p 0 + c2.maxP + c2.maxP + c4.maxP + c4.maxP ≤ 10
        · omega
        · have s4 := MT.all_sound (ite_true_else_eq hchk h0) hm4
          by_cases h4 : p 0 + p 4 + c2.maxP + c2.maxP + c4.maxP ≤ 10
          · omega
          · have s6 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s4 h4) hm6)
              (hfc 4 6 2 (Or.inl (by decide)) (Or.inl rfl))
            by_cases h6 : p 0 + p 4 + p 6 + c2.maxP + c2.maxP ≤ 10
            · omega
            · have s2 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s6 h6) hm2)
                (land_or_eq_zero (hfc 4 2 2 (Or.inr (by decide)) (Or.inl rfl)) (hfc 6 2 4 (Or.inr (by decide)) (Or.inr rfl)))
              by_cases h2 : p 0 + p 4 + p 6 + p 2 + c2.maxP ≤ 10
              · omega
              · have s8 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s2 h2) hm8)
                  (land_or_eq_zero (land_or_eq_zero (hfc 4 8 4 (Or.inl (by decide)) (Or.inr rfl))
                    (hfc 6 8 2 (Or.inl (by decide)) (Or.inl rfl))) (hfc 2 8 4 (Or.inr (by decide)) (Or.inr rfl)))
                exact of_decide_eq_true s8
      have e0 : p 0 = d5 t0 := hp0_eq
      have e2 : p 2 = d5 ⟨(1 + t0.val) % 5, Nat.mod_lt _ (by omega)⟩ := hp_even 1
      have e4 : p 4 = d5 ⟨(2 + t0.val) % 5, Nat.mod_lt _ (by omega)⟩ := hp_even 2
      have e6 : p 6 = d5 ⟨(3 + t0.val) % 5, Nat.mod_lt _ (by omega)⟩ := hp_even 3
      have e8 : p 8 = d5 ⟨(4 + t0.val) % 5, Nat.mod_lt _ (by omega)⟩ := hp_even 4
      have hsum_eq5 : d5 0 + d5 1 + d5 2 + d5 3 + d5 4 = p 0 + p 2 + p 4 + p 6 + p 8 := by
        rw [e0, e2, e4, e6, e8]; fin_cases t0 <;> simp <;> omega
      dsimp [d5] at hsum_eq5; omega
  have h1 := heven f1 hdisj hdeg4
  let f1r := rotCopy (by omega) f1 ⟨1, by omega⟩
  have h2 := heven f1r (by rw [range_rotCopy]; exact hdisj) (fun a => hdeg4 ⟨(a.val + 1) % 10, Nat.mod_lt _ (by omega)⟩)
  simp only [f1r, rotCopy_apply] at h2
  change (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 1) (f2 i))).card +
    (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 3) (f2 i))).card +
    (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 5) (f2 i))).card +
    (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 7) (f2 i))).card +
    (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 9) (f2 i))).card ≤ 10 at h2
  have htot : ∑ a : Fin 10, (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i))).card =
      (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 0) (f2 i))).card +
      (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 1) (f2 i))).card +
      (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 2) (f2 i))).card +
      (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 3) (f2 i))).card +
      (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 4) (f2 i))).card +
      (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 5) (f2 i))).card +
      (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 6) (f2 i))).card +
      (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 7) (f2 i))).card +
      (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 8) (f2 i))).card +
      (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 9) (f2 i))).card := by
    simp [Fin.sum_univ_succ]; omega
  omega

/-- Generic soundness of `checkC12_root` for any 5 positions `v0 v1 v2 v3 v4 : Fin 12`. -/
private lemma sound_checkC12_root {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 12) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (hdeg4 : ∀ a : Fin 12, (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i))).card ≤ 4)
    (v0 v1 v2 v3 v4 : Fin 12)
    (hge3 : 3 ≤ (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 v0) (f2 i))).card)
    (hle1 : (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 v1) (f2 i))).card ≤ (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 v0) (f2 i))).card)
    (hle2 : (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 v2) (f2 i))).card ≤ (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 v0) (f2 i))).card)
    (hle3 : (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 v3) (f2 i))).card ≤ (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 v0) (f2 i))).card)
    (hle4 : (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 v4) (f2 i))).card ≤ (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 v0) (f2 i))).card)
    (hne : v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v0 ≠ v4 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4)
    (hchk_all : ∀ m0 ∈ canonList3, checkC12_root v0.val v1.val v2.val v3.val v4.val m0 (maskPop11 m0) = true) :
    (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 v0) (f2 i))).card +
    (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 v1) (f2 i))).card +
    (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 v2) (f2 i))).card +
    (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 v3) (f2 i))).card +
    (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 v4) (f2 i))).card ≤ 13 := by
  obtain ⟨r, hr⟩ := exists_rot_canon3 f2 hno9 (Set.disjoint_left.mp hdisj ⟨v0, rfl⟩) hge3 (hdeg4 v0)
  let g2 := rotCopy (by omega) f2 r
  have hdisj2 : Disjoint (Set.range f1) (Set.range g2) := by rw [range_rotCopy]; exact hdisj
  let m : Fin 12 → ℕ := fun a => finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (g2 i)))
  let p : Fin 12 → ℕ := fun a => (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (g2 i))).card
  have hp_orig : ∀ a : Fin 12, p a = (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i))).card :=
    fun a => card_filter_rotCopy f2 r (f1 a)
  have hp_eq : ∀ a : Fin 12, maskPop11 (m a) = p a := fun a => maskPop11_finsetToMask11 _
  have hmem : ∀ a : Fin 12, validTree4.mem (m a) (p a) := fun a => by
    rw [← hp_eq a]
    exact validTree4_complete (finsetToMask11_lt _)
      (validMask_of_ext g2 hno9 (Set.disjoint_left.mp hdisj2 ⟨a, rfl⟩)) (by rw [hp_eq a, hp_orig a]; exact hdeg4 a)
  have hfc : ∀ (a b : Fin 12), a ≠ b → (m b &&& forbC12 (cycD12 a.val b.val) (m a)) = 0 := by
    intro a b hab
    have hcases : cycD12 a.val b.val = 1 ∨ cycD12 a.val b.val = 2 ∨ cycD12 a.val b.val = 3 ∨
                  cycD12 a.val b.val = 4 ∨ cycD12 a.val b.val = 5 ∨ cycD12 a.val b.val = 6 := by
      dsimp [cycD12]; have := a.isLt; have := b.isLt; have : a.val ≠ b.val := fun h => hab (Fin.ext h); omega
    have hd_rel : ∀ k, cycD12 a.val b.val = k → (b.val + 12 - a.val) % 12 = k ∨ (b.val + 12 - a.val) % 12 = 12 - k := by
      intro k hk; dsimp [cycD12] at hk; have := a.isLt; have := b.isLt; omega
    rcases hcases with h | h | h | h | h | h <;> rw [h]
    · unfold forbC12; exact land_forbD_of_cycle (by omega) f1 g2 hdisj2 hno9 a b 5 (by omega) (by rcases hd_rel 1 h with hh | hh <;> rw [hh] <;> decide)
    · unfold forbC12; exact land_forbD_of_cycle (by omega) f1 g2 hdisj2 hno9 a b 5 (by omega) (by rcases hd_rel 2 h with hh | hh <;> rw [hh] <;> decide)
    · unfold forbC12; exact land_forbD_of_cycle (by omega) f1 g2 hdisj2 hno9 a b 4 (by omega) (by rcases hd_rel 3 h with hh | hh <;> rw [hh] <;> decide)
    · unfold forbC12; exact land_forbD_of_cycle (by omega) f1 g2 hdisj2 hno9 a b 3 (by omega) (by rcases hd_rel 4 h with hh | hh <;> rw [hh] <;> decide)
    · unfold forbC12; refine land_or_eq_zero ?_ ?_
      · exact land_forbD_of_cycle (by omega) f1 g2 hdisj2 hno9 a b 0 (by omega) (by rcases hd_rel 5 h with hh | hh <;> rw [hh] <;> decide)
      · exact land_forbD_of_cycle (by omega) f1 g2 hdisj2 hno9 a b 2 (by omega) (by rcases hd_rel 5 h with hh | hh <;> rw [hh] <;> decide)
    · unfold forbC12; exact land_forbD_of_cycle (by omega) f1 g2 hdisj2 hno9 a b 1 (by omega) (by rcases hd_rel 6 h with hh | hh <;> rw [hh] <;> decide)
  have hchk := hchk_all (m v0) hr
  rw [hp_eq v0] at hchk; unfold checkC12_root at hchk; dsimp only at hchk
  set c1 := validTree4.filter (fun x px => decide (px ≤ p v0) && ((x &&& forbC12 (cycD12 v0.val v1.val) (m v0)) == 0))
  set c2 := validTree4.filter (fun x px => decide (px ≤ p v0) && ((x &&& forbC12 (cycD12 v0.val v2.val) (m v0)) == 0))
  set c3 := validTree4.filter (fun x px => decide (px ≤ p v0) && ((x &&& forbC12 (cycD12 v0.val v3.val) (m v0)) == 0))
  set c4 := validTree4.filter (fun x px => decide (px ≤ p v0) && ((x &&& forbC12 (cycD12 v0.val v4.val) (m v0)) == 0))
  have hm1 : c1.mem (m v1) (p v1) := MT.mem_filter (hmem v1) (filt_pred_true (by rw [hp_orig v1, hp_orig v0]; exact hle1) (hfc v0 v1 hne.1))
  have hm2 : c2.mem (m v2) (p v2) := MT.mem_filter (hmem v2) (filt_pred_true (by rw [hp_orig v2, hp_orig v0]; exact hle2) (hfc v0 v2 hne.2.1))
  have hm3 : c3.mem (m v3) (p v3) := MT.mem_filter (hmem v3) (filt_pred_true (by rw [hp_orig v3, hp_orig v0]; exact hle3) (hfc v0 v3 hne.2.2.1))
  have hm4 : c4.mem (m v4) (p v4) := MT.mem_filter (hmem v4) (filt_pred_true (by rw [hp_orig v4, hp_orig v0]; exact hle4) (hfc v0 v4 hne.2.2.2.1))
  have hl1 := MT.le_maxP hm1; have hl2 := MT.le_maxP hm2; have hl3 := MT.le_maxP hm3; have hl4 := MT.le_maxP hm4
  rw [← hp_orig v0, ← hp_orig v1, ← hp_orig v2, ← hp_orig v3, ← hp_orig v4]
  by_cases h0 : p v0 + c1.maxP + c2.maxP + c3.maxP + c4.maxP ≤ 13
  · omega
  · have s1 := MT.all_sound (ite_true_else_eq hchk h0) hm1
    by_cases h1 : p v0 + p v1 + c2.maxP + c3.maxP + c4.maxP ≤ 13
    · omega
    · have s2 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s1 h1) hm2) (hfc v1 v2 hne.2.2.2.2.1)
      by_cases h2 : p v0 + p v1 + p v2 + c3.maxP + c4.maxP ≤ 13
      · omega
      · have s3 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s2 h2) hm3)
          (land_or_eq_zero (hfc v1 v3 hne.2.2.2.2.2.1) (hfc v2 v3 hne.2.2.2.2.2.2.2.1))
        by_cases h3 : p v0 + p v1 + p v2 + p v3 + c4.maxP ≤ 13
        · omega
        · have s4 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s3 h3) hm4)
            (land_or_eq_zero (land_or_eq_zero (hfc v1 v4 hne.2.2.2.2.2.2.1) (hfc v2 v4 hne.2.2.2.2.2.2.2.2.1))
              (hfc v3 v4 hne.2.2.2.2.2.2.2.2.2))
          exact of_decide_eq_true s4

/-- `e(C_12, C_11) <= 31` when every vertex of `C_12` has `deg_{C_11} <= 4`. -/
lemma cross_C12_C11_le_31 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 12) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (hdeg4 : ∀ a : Fin 12, (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i))).card ≤ 4) :
    ∑ a : Fin 12, (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i))).card ≤ 31 := by
  let d : Fin 12 → ℕ := fun a => (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i))).card
  have h5tup : ∀ r : Fin 12,
      d r + d ⟨(r.val + 1) % 12, Nat.mod_lt _ (by omega)⟩ +
      d ⟨(r.val + 3) % 12, Nat.mod_lt _ (by omega)⟩ +
      d ⟨(r.val + 5) % 12, Nat.mod_lt _ (by omega)⟩ +
      d ⟨(r.val + 7) % 12, Nat.mod_lt _ (by omega)⟩ ≤ 13 := by
    intro r
    let g1 := rotCopy (by omega) f1 r
    have hdg : ∀ a : Fin 12, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g1 a) (f2 i))).card =
        d ⟨(a.val + r.val) % 12, Nat.mod_lt _ (by omega)⟩ := fun _ => rfl
    have hdisj' : Disjoint (Set.range g1) (Set.range f2) := by rw [range_rotCopy]; exact hdisj
    have hdeg4' : ∀ a : Fin 12, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g1 a) (f2 i))).card ≤ 4 :=
      fun a => hdeg4 ⟨(a.val + r.val) % 12, Nat.mod_lt _ (by omega)⟩
    let q : Fin 12 → ℕ := fun a => (Finset.univ.filter (fun i : Fin 11 => G.Adj (g1 a) (f2 i))).card
    suffices hq : q 0 + q 1 + q 3 + q 5 + q 7 ≤ 13 by
      have h0 : q 0 = d r := by dsimp [q]; rw [hdg 0]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt r.isLt]
      have h1 : q 1 = d ⟨(r.val + 1) % 12, Nat.mod_lt _ (by omega)⟩ := by dsimp [q]; rw [hdg 1]; congr 1; apply Fin.ext; dsimp; rw [Nat.add_comm]
      have h3 : q 3 = d ⟨(r.val + 3) % 12, Nat.mod_lt _ (by omega)⟩ := by dsimp [q]; rw [hdg 3]; congr 1; apply Fin.ext; dsimp; rw [Nat.add_comm]
      have h5 : q 5 = d ⟨(r.val + 5) % 12, Nat.mod_lt _ (by omega)⟩ := by dsimp [q]; rw [hdg 5]; congr 1; apply Fin.ext; dsimp; rw [Nat.add_comm]
      have h7 : q 7 = d ⟨(r.val + 7) % 12, Nat.mod_lt _ (by omega)⟩ := by dsimp [q]; rw [hdg 7]; congr 1; apply Fin.ext; dsimp; rw [Nat.add_comm]
      omega
    by_cases hle2 : q 0 ≤ 2 ∧ q 1 ≤ 2 ∧ q 3 ≤ 2 ∧ q 5 ≤ 2 ∧ q 7 ≤ 2
    · omega
    · by_cases hm0 : q 1 ≤ q 0 ∧ q 3 ≤ q 0 ∧ q 5 ≤ q 0 ∧ q 7 ≤ q 0
      · have hs := sound_checkC12_root g1 f2 hdisj' hno9 hdeg4' 0 5 7 3 1 (show 3 ≤ q 0 by omega) hm0.2.2.1 hm0.2.2.2 hm0.2.1 hm0.1 (by decide) checkC12_p0_all
        change q 0 + q 5 + q 7 + q 3 + q 1 ≤ 13 at hs; omega
      · by_cases hm1 : q 0 ≤ q 1 ∧ q 3 ≤ q 1 ∧ q 5 ≤ q 1 ∧ q 7 ≤ q 1
        · have hs := sound_checkC12_root g1 f2 hdisj' hno9 hdeg4' 1 7 5 3 0 (show 3 ≤ q 1 by omega) hm1.2.2.2 hm1.2.2.1 hm1.2.1 hm1.1 (by decide) checkC12_p1_all
          change q 1 + q 7 + q 5 + q 3 + q 0 ≤ 13 at hs; omega
        · by_cases hm3 : q 0 ≤ q 3 ∧ q 1 ≤ q 3 ∧ q 5 ≤ q 3 ∧ q 7 ≤ q 3
          · have hs := sound_checkC12_root g1 f2 hdisj' hno9 hdeg4' 3 0 7 5 1 (show 3 ≤ q 3 by omega) hm3.1 hm3.2.2.2 hm3.2.2.1 hm3.2.1 (by decide) checkC12_p3_all
            change q 3 + q 0 + q 7 + q 5 + q 1 ≤ 13 at hs; omega
          · by_cases hm5 : q 0 ≤ q 5 ∧ q 1 ≤ q 5 ∧ q 3 ≤ q 5 ∧ q 7 ≤ q 5
            · have hs := sound_checkC12_root g1 f2 hdisj' hno9 hdeg4' 5 0 1 7 3 (show 3 ≤ q 5 by omega) hm5.1 hm5.2.1 hm5.2.2.2 hm5.2.2.1 (by decide) checkC12_p5_all
              change q 5 + q 0 + q 1 + q 7 + q 3 ≤ 13 at hs; omega
            · have hm7 : q 0 ≤ q 7 ∧ q 1 ≤ q 7 ∧ q 3 ≤ q 7 ∧ q 5 ≤ q 7 := by omega
              have hs := sound_checkC12_root g1 f2 hdisj' hno9 hdeg4' 7 0 1 3 5 (show 3 ≤ q 7 by omega) hm7.1 hm7.2.1 hm7.2.2.1 hm7.2.2.2 (by decide) checkC12_p7_all
              change q 7 + q 0 + q 1 + q 3 + q 5 ≤ 13 at hs; omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 12))) (fun r _ => h5tup r)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hrot : ∀ k : ℕ, ∑ r : Fin 12, d ⟨(r.val + k) % 12, Nat.mod_lt _ (by omega)⟩ = ∑ r : Fin 12, d r := fun k => by
    rw [← sum_rotCopy (by omega) f1 ⟨k % 12, Nat.mod_lt _ (by omega)⟩ (fun v => (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f2 i))).card)]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    dsimp only [d]; rw [rotCopy_apply]
    have heq : (⟨(r.val + k) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) =
        ⟨(r.val + (⟨k % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12).val) % 12, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext (by dsimp; rw [Nat.add_mod_mod])
    rw [heq]
  rw [hrot 1, hrot 3, hrot 5, hrot 7] at hsum
  dsimp only [d] at hsum; omega

/-- `4 * e(C_K, C_11) <= 11 * K` for ANY `K >= 14` when every vertex of `C_K` has `deg_{C_11} <= 4`. -/
lemma cross_Cge14_C11 {V : Type*} {G : SimpleGraph V} {K : ℕ} (hK14 : 14 ≤ K)
    (f1 : Copy (cycleGraph K) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (hdeg4 : ∀ a : Fin K, (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i))).card ≤ 4) :
    4 * ∑ a : Fin K, (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i))).card ≤ 11 * K := by
  let d : Fin K → ℕ := fun a => (Finset.univ.filter (fun i : Fin 11 => G.Adj (f1 a) (f2 i))).card
  have h4tup : ∀ r : Fin K,
      d r + d ⟨(r.val + 2) % K, Nat.mod_lt _ (by omega)⟩ +
      d ⟨(r.val + 5) % K, Nat.mod_lt _ (by omega)⟩ +
      d ⟨(r.val + 7) % K, Nat.mod_lt _ (by omega)⟩ ≤ 11 := by
    intro r
    let g1 := rotCopy (by omega) f1 r
    have hdisj' : Disjoint (Set.range g1) (Set.range f2) := by rw [range_rotCopy]; exact hdisj
    have hdeg4' : ∀ a : Fin K, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g1 a) (f2 i))).card ≤ 4 :=
      fun a => hdeg4 ⟨(a.val + r.val) % K, Nat.mod_lt _ (by omega)⟩
    let q : Fin K → ℕ := fun a => (Finset.univ.filter (fun i : Fin 11 => G.Adj (g1 a) (f2 i))).card
    let i0 : Fin K := ⟨0, by omega⟩
    let i2 : Fin K := ⟨2, by omega⟩
    let i5 : Fin K := ⟨5, by omega⟩
    let i7 : Fin K := ⟨7, by omega⟩
    suffices hq : q i0 + q i2 + q i5 + q i7 ≤ 11 by
      have h0 : q i0 = d r := by
        dsimp only [q, g1, i0, d]; rw [rotCopy_apply]
        have heq : (⟨((⟨0, by omega⟩ : Fin K).val + r.val) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = r :=
          Fin.ext (by simp [Nat.mod_eq_of_lt r.isLt])
        rw [heq]
      have h2 : q i2 = d ⟨(r.val + 2) % K, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [q, g1, i2, d]; rw [rotCopy_apply]
        have heq : (⟨((⟨2, by omega⟩ : Fin K).val + r.val) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) =
            ⟨(r.val + 2) % K, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; rw [Nat.add_comm])
        rw [heq]
      have h5 : q i5 = d ⟨(r.val + 5) % K, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [q, g1, i5, d]; rw [rotCopy_apply]
        have heq : (⟨((⟨5, by omega⟩ : Fin K).val + r.val) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) =
            ⟨(r.val + 5) % K, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; rw [Nat.add_comm])
        rw [heq]
      have h7 : q i7 = d ⟨(r.val + 7) % K, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [q, g1, i7, d]; rw [rotCopy_apply]
        have heq : (⟨((⟨7, by omega⟩ : Fin K).val + r.val) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) =
            ⟨(r.val + 7) % K, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; rw [Nat.add_comm])
        rw [heq]
      omega
    -- Notice: reverse of (0, 2, 5, 7) is (7, 5, 2, 0) with identical distances!
    have hsym0 : ∀ (a0 a2 a5 a7 : Fin K),
        ((a2.val + K - a0.val) % K = 2 ∨ (a2.val + K - a0.val) % K = K - 2) →
        ((a5.val + K - a0.val) % K = 5 ∨ (a5.val + K - a0.val) % K = K - 5) →
        ((a7.val + K - a0.val) % K = 7 ∨ (a7.val + K - a0.val) % K = K - 7) →
        ((a5.val + K - a2.val) % K = 3 ∨ (a5.val + K - a2.val) % K = K - 3) →
        ((a7.val + K - a2.val) % K = 5 ∨ (a7.val + K - a2.val) % K = K - 5) →
        ((a7.val + K - a5.val) % K = 2 ∨ (a7.val + K - a5.val) % K = K - 2) →
        3 ≤ q a0 → q a2 ≤ q a0 → q a5 ≤ q a0 → q a7 ≤ q a0 →
        q a0 + q a2 + q a5 + q a7 ≤ 11 := by
      intro a0 a2 a5 a7 d02 d05 d07 d25 d27 d57 hge3 hle2 hle5 hle7
      obtain ⟨rr, hrr⟩ := exists_rot_canon3 f2 hno9 (Set.disjoint_left.mp hdisj' ⟨a0, rfl⟩) hge3 (hdeg4' a0)
      let g2 := rotCopy (by omega) f2 rr
      have hdisj2 : Disjoint (Set.range g1) (Set.range g2) := by rw [range_rotCopy _ f2]; exact hdisj'
      let m : Fin K → ℕ := fun a => finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj (g1 a) (g2 i)))
      let p : Fin K → ℕ := fun a => (Finset.univ.filter (fun i : Fin 11 => G.Adj (g1 a) (g2 i))).card
      have hp_orig : ∀ a : Fin K, p a = q a := fun a => card_filter_rotCopy f2 rr (g1 a)
      have hp_eq : ∀ a : Fin K, maskPop11 (m a) = p a := fun a => maskPop11_finsetToMask11 _
      have hmem : ∀ a : Fin K, validTree4.mem (m a) (p a) := fun a => by
        rw [← hp_eq a]
        exact validTree4_complete (finsetToMask11_lt _)
          (validMask_of_ext g2 hno9 (Set.disjoint_left.mp hdisj2 ⟨a, rfl⟩)) (by rw [hp_eq a, hp_orig a]; exact hdeg4' a)
      have hfp : ∀ (u v : Fin K) (L : ℕ),
          ((v.val + K - u.val) % K = L ∨ (v.val + K - u.val) % K = K - L) → L = 2 ∨ L = 3 ∨ L = 5 ∨ L = 7 →
          (m v &&& forbPath L (m u)) = 0 := by
        intro u v L hdv hL
        rcases hL with rfl | rfl | rfl | rfl
        · unfold forbPath; exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 u v 5 (by omega)
            (by rcases hdv with h | h <;> rw [h] <;> simp [crossConflict] <;> omega)
        · unfold forbPath; exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 u v 4 (by omega)
            (by rcases hdv with h | h <;> rw [h] <;> simp [crossConflict] <;> omega)
        · unfold forbPath; exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 u v 2 (by omega)
            (by rcases hdv with h | h <;> rw [h] <;> simp [crossConflict] <;> omega)
        · unfold forbPath; exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 u v 0 (by omega)
            (by rcases hdv with h | h <;> rw [h] <;> simp [crossConflict] <;> omega)
      have hfp_sym : ∀ (u v : Fin K) (L : ℕ), 0 < L → L < K →
          ((v.val + K - u.val) % K = L ∨ (v.val + K - u.val) % K = K - L) →
          ((u.val + K - v.val) % K = L ∨ (u.val + K - v.val) % K = K - L) := by
        intro u v L hL0 hLK h; have hu := u.isLt; have hv := v.isLt
        by_cases huv : u.val ≤ v.val
        · have h1 : (v.val + K - u.val) % K = v.val - u.val := by
            rw [show v.val + K - u.val = (v.val - u.val) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1] at h
          have hlt : u.val < v.val := by omega
          have h2 : (u.val + K - v.val) % K = K - (v.val - u.val) := by
            rw [show u.val + K - v.val = K - (v.val - u.val) by omega, Nat.mod_eq_of_lt (by omega)]
          rw [h2]; rcases h with h | h <;> [right; left] <;> omega
        · have h1 : (v.val + K - u.val) % K = K - (u.val - v.val) := by
            rw [show v.val + K - u.val = K - (u.val - v.val) by omega, Nat.mod_eq_of_lt (by omega)]
          have h2 : (u.val + K - v.val) % K = u.val - v.val := by
            rw [show u.val + K - v.val = (u.val - v.val) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1] at h; rw [h2]; rcases h with h | h <;> [right; left] <;> omega
      have hchk := check4t0_all (m a0) hrr
      rw [hp_eq a0] at hchk; unfold check4tup_0 at hchk; dsimp only at hchk
      set c2 := validTree4.filter (fun x px => decide (px ≤ p a0) && ((x &&& forbPath 2 (m a0)) == 0))
      set c5 := validTree4.filter (fun x px => decide (px ≤ p a0) && ((x &&& forbPath 5 (m a0)) == 0))
      set c7 := validTree4.filter (fun x px => decide (px ≤ p a0) && ((x &&& forbPath 7 (m a0)) == 0))
      have hm2 : c2.mem (m a2) (p a2) := MT.mem_filter (hmem a2) (filt_pred_true (by rw [hp_orig a2, hp_orig a0]; exact hle2) (hfp a0 a2 2 d02 (Or.inl rfl)))
      have hm5 : c5.mem (m a5) (p a5) := MT.mem_filter (hmem a5) (filt_pred_true (by rw [hp_orig a5, hp_orig a0]; exact hle5) (hfp a0 a5 5 d05 (Or.inr (Or.inr (Or.inl rfl)))))
      have hm7 : c7.mem (m a7) (p a7) := MT.mem_filter (hmem a7) (filt_pred_true (by rw [hp_orig a7, hp_orig a0]; exact hle7) (hfp a0 a7 7 d07 (Or.inr (Or.inr (Or.inr rfl)))))
      have hl2 := MT.le_maxP hm2; have hl5 := MT.le_maxP hm5; have hl7 := MT.le_maxP hm7
      rw [← hp_orig a0, ← hp_orig a2, ← hp_orig a5, ← hp_orig a7]
      by_cases h0 : p a0 + c2.maxP + c5.maxP + c7.maxP ≤ 11
      · omega
      · have s7 := MT.all_sound (ite_true_else_eq hchk h0) hm7
        by_cases h7 : p a0 + p a7 + c2.maxP + c5.maxP ≤ 11
        · omega
        · have s5 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s7 h7) hm5)
            (hfp a7 a5 2 (hfp_sym a5 a7 2 (by omega) (by omega) d57) (Or.inl rfl))
          by_cases h5 : p a0 + p a7 + p a5 + c2.maxP ≤ 11
          · omega
          · have s2 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s5 h5) hm2)
              (land_or_eq_zero (hfp a7 a2 5 (hfp_sym a2 a7 5 (by omega) (by omega) d27) (Or.inr (Or.inr (Or.inl rfl))))
                (hfp a5 a2 3 (hfp_sym a2 a5 3 (by omega) (by omega) d25) (Or.inr (Or.inl rfl))))
            have := of_decide_eq_true s2; omega
    have hsym2 : ∀ (a0 a2 a5 a7 : Fin K),
        ((a2.val + K - a0.val) % K = 2 ∨ (a2.val + K - a0.val) % K = K - 2) →
        ((a5.val + K - a0.val) % K = 5 ∨ (a5.val + K - a0.val) % K = K - 5) →
        ((a7.val + K - a0.val) % K = 7 ∨ (a7.val + K - a0.val) % K = K - 7) →
        ((a5.val + K - a2.val) % K = 3 ∨ (a5.val + K - a2.val) % K = K - 3) →
        ((a7.val + K - a2.val) % K = 5 ∨ (a7.val + K - a2.val) % K = K - 5) →
        ((a7.val + K - a5.val) % K = 2 ∨ (a7.val + K - a5.val) % K = K - 2) →
        3 ≤ q a2 → q a0 ≤ q a2 → q a5 ≤ q a2 → q a7 ≤ q a2 →
        q a0 + q a2 + q a5 + q a7 ≤ 11 := by
      intro a0 a2 a5 a7 d02 d05 d07 d25 d27 d57 hge3 hle0 hle5 hle7
      obtain ⟨rr, hrr⟩ := exists_rot_canon3 f2 hno9 (Set.disjoint_left.mp hdisj' ⟨a2, rfl⟩) hge3 (hdeg4' a2)
      let g2 := rotCopy (by omega) f2 rr
      have hdisj2 : Disjoint (Set.range g1) (Set.range g2) := by rw [range_rotCopy _ f2]; exact hdisj'
      let m : Fin K → ℕ := fun a => finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj (g1 a) (g2 i)))
      let p : Fin K → ℕ := fun a => (Finset.univ.filter (fun i : Fin 11 => G.Adj (g1 a) (g2 i))).card
      have hp_orig : ∀ a : Fin K, p a = q a := fun a => card_filter_rotCopy f2 rr (g1 a)
      have hp_eq : ∀ a : Fin K, maskPop11 (m a) = p a := fun a => maskPop11_finsetToMask11 _
      have hmem : ∀ a : Fin K, validTree4.mem (m a) (p a) := fun a => by
        rw [← hp_eq a]
        exact validTree4_complete (finsetToMask11_lt _)
          (validMask_of_ext g2 hno9 (Set.disjoint_left.mp hdisj2 ⟨a, rfl⟩)) (by rw [hp_eq a, hp_orig a]; exact hdeg4' a)
      have hfp : ∀ (u v : Fin K) (L : ℕ),
          ((v.val + K - u.val) % K = L ∨ (v.val + K - u.val) % K = K - L) → L = 2 ∨ L = 3 ∨ L = 5 ∨ L = 7 →
          (m v &&& forbPath L (m u)) = 0 := by
        intro u v L hdv hL
        rcases hL with rfl | rfl | rfl | rfl
        · unfold forbPath; exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 u v 5 (by omega)
            (by rcases hdv with h | h <;> rw [h] <;> simp [crossConflict] <;> omega)
        · unfold forbPath; exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 u v 4 (by omega)
            (by rcases hdv with h | h <;> rw [h] <;> simp [crossConflict] <;> omega)
        · unfold forbPath; exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 u v 2 (by omega)
            (by rcases hdv with h | h <;> rw [h] <;> simp [crossConflict] <;> omega)
        · unfold forbPath; exact land_forbD_of_cycle (by omega) g1 g2 hdisj2 hno9 u v 0 (by omega)
            (by rcases hdv with h | h <;> rw [h] <;> simp [crossConflict] <;> omega)
      have hfp_sym : ∀ (u v : Fin K) (L : ℕ), 0 < L → L < K →
          ((v.val + K - u.val) % K = L ∨ (v.val + K - u.val) % K = K - L) →
          ((u.val + K - v.val) % K = L ∨ (u.val + K - v.val) % K = K - L) := by
        intro u v L hL0 hLK h; have hu := u.isLt; have hv := v.isLt
        by_cases huv : u.val ≤ v.val
        · have h1 : (v.val + K - u.val) % K = v.val - u.val := by
            rw [show v.val + K - u.val = (v.val - u.val) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1] at h
          have hlt : u.val < v.val := by omega
          have h2 : (u.val + K - v.val) % K = K - (v.val - u.val) := by
            rw [show u.val + K - v.val = K - (v.val - u.val) by omega, Nat.mod_eq_of_lt (by omega)]
          rw [h2]; rcases h with h | h <;> [right; left] <;> omega
        · have h1 : (v.val + K - u.val) % K = K - (u.val - v.val) := by
            rw [show v.val + K - u.val = K - (u.val - v.val) by omega, Nat.mod_eq_of_lt (by omega)]
          have h2 : (u.val + K - v.val) % K = u.val - v.val := by
            rw [show u.val + K - v.val = (u.val - v.val) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1] at h; rw [h2]; rcases h with h | h <;> [right; left] <;> omega
      have hchk := check4t2_all (m a2) hrr
      rw [hp_eq a2] at hchk; unfold check4tup_2 at hchk; dsimp only at hchk
      set c0 := validTree4.filter (fun x px => decide (px ≤ p a2) && ((x &&& forbPath 2 (m a2)) == 0))
      set c5 := validTree4.filter (fun x px => decide (px ≤ p a2) && ((x &&& forbPath 3 (m a2)) == 0))
      set c7 := validTree4.filter (fun x px => decide (px ≤ p a2) && ((x &&& forbPath 5 (m a2)) == 0))
      have hm0 : c0.mem (m a0) (p a0) := MT.mem_filter (hmem a0) (filt_pred_true (by rw [hp_orig a0, hp_orig a2]; exact hle0) (hfp a2 a0 2 (hfp_sym a0 a2 2 (by omega) (by omega) d02) (Or.inl rfl)))
      have hm5 : c5.mem (m a5) (p a5) := MT.mem_filter (hmem a5) (filt_pred_true (by rw [hp_orig a5, hp_orig a2]; exact hle5) (hfp a2 a5 3 d25 (Or.inr (Or.inl rfl))))
      have hm7 : c7.mem (m a7) (p a7) := MT.mem_filter (hmem a7) (filt_pred_true (by rw [hp_orig a7, hp_orig a2]; exact hle7) (hfp a2 a7 5 d27 (Or.inr (Or.inr (Or.inl rfl)))))
      have hl0 := MT.le_maxP hm0; have hl5 := MT.le_maxP hm5; have hl7 := MT.le_maxP hm7
      rw [← hp_orig a0, ← hp_orig a2, ← hp_orig a5, ← hp_orig a7]
      by_cases h0 : p a2 + c0.maxP + c5.maxP + c7.maxP ≤ 11
      · omega
      · have s5 := MT.all_sound (ite_true_else_eq hchk h0) hm5
        by_cases h5 : p a2 + p a5 + c0.maxP + c7.maxP ≤ 11
        · omega
        · have s7 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s5 h5) hm7)
            (hfp a5 a7 2 d57 (Or.inl rfl))
          by_cases h7 : p a2 + p a5 + p a7 + c0.maxP ≤ 11
          · omega
          · have s0 := ite_bne_zero_eq (MT.all_sound (ite_true_else_eq s7 h7) hm0)
              (land_or_eq_zero (hfp a5 a0 5 (hfp_sym a0 a5 5 (by omega) (by omega) d05) (Or.inr (Or.inr (Or.inl rfl))))
                (hfp a7 a0 7 (hfp_sym a0 a7 7 (by omega) (by omega) d07) (Or.inr (Or.inr (Or.inr rfl)))))
            have := of_decide_eq_true s0; omega
    have hd02 : (i2.val + K - i0.val) % K = 2 := by show (2 + K - 0) % K = 2; rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hd05 : (i5.val + K - i0.val) % K = 5 := by show (5 + K - 0) % K = 5; rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hd07 : (i7.val + K - i0.val) % K = 7 := by show (7 + K - 0) % K = 7; rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hd25 : (i5.val + K - i2.val) % K = 3 := by dsimp [i2, i5]; rw [show 5 + K - 2 = 3 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hd27 : (i7.val + K - i2.val) % K = 5 := by dsimp [i2, i7]; rw [show 7 + K - 2 = 5 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hd57 : (i7.val + K - i5.val) % K = 2 := by dsimp [i5, i7]; rw [show 7 + K - 5 = 2 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hr75 : (i5.val + K - i7.val) % K = K - 2 := by dsimp [i5, i7]; rw [show 5 + K - 7 = K - 2 by omega, Nat.mod_eq_of_lt (by omega)]
    have hr72 : (i2.val + K - i7.val) % K = K - 5 := by dsimp [i2, i7]; rw [show 2 + K - 7 = K - 5 by omega, Nat.mod_eq_of_lt (by omega)]
    have hr70 : (i0.val + K - i7.val) % K = K - 7 := by dsimp [i0, i7]; rw [show 0 + K - 7 = K - 7 by omega, Nat.mod_eq_of_lt (by omega)]
    have hr52 : (i2.val + K - i5.val) % K = K - 3 := by dsimp [i2, i5]; rw [show 2 + K - 5 = K - 3 by omega, Nat.mod_eq_of_lt (by omega)]
    have hr50 : (i0.val + K - i5.val) % K = K - 5 := by dsimp [i0, i5]; rw [show 0 + K - 5 = K - 5 by omega, Nat.mod_eq_of_lt (by omega)]
    have hr20 : (i0.val + K - i2.val) % K = K - 2 := by dsimp [i0, i2]; rw [show 0 + K - 2 = K - 2 by omega, Nat.mod_eq_of_lt (by omega)]
    by_cases hle2 : q i0 ≤ 2 ∧ q i2 ≤ 2 ∧ q i5 ≤ 2 ∧ q i7 ≤ 2
    · omega
    · by_cases hm0 : q i2 ≤ q i0 ∧ q i5 ≤ q i0 ∧ q i7 ≤ q i0
      · exact hsym0 i0 i2 i5 i7 (Or.inl hd02) (Or.inl hd05) (Or.inl hd07) (Or.inl hd25) (Or.inl hd27) (Or.inl hd57) (by omega) hm0.1 hm0.2.1 hm0.2.2
      · by_cases hm2 : q i0 ≤ q i2 ∧ q i5 ≤ q i2 ∧ q i7 ≤ q i2
        · exact hsym2 i0 i2 i5 i7 (Or.inl hd02) (Or.inl hd05) (Or.inl hd07) (Or.inl hd25) (Or.inl hd27) (Or.inl hd57) (by omega) hm2.1 hm2.2.1 hm2.2.2
        · by_cases hm5 : q i0 ≤ q i5 ∧ q i2 ≤ q i5 ∧ q i7 ≤ q i5
          · have := hsym2 i7 i5 i2 i0 (Or.inr hr75) (Or.inr hr72) (Or.inr hr70) (Or.inr hr52) (Or.inr hr50) (Or.inr hr20) (by omega) hm5.2.2 hm5.2.1 hm5.1; omega
          · have hm7 : q i0 ≤ q i7 ∧ q i2 ≤ q i7 ∧ q i5 ≤ q i7 := by omega
            have := hsym0 i7 i5 i2 i0 (Or.inr hr75) (Or.inr hr72) (Or.inr hr70) (Or.inr hr52) (Or.inr hr50) (Or.inr hr20) (by omega) hm7.2.2 hm7.2.1 hm7.1; omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K))) (fun r _ => h4tup r)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hrot : ∀ k : ℕ, ∑ r : Fin K, d ⟨(r.val + k) % K, Nat.mod_lt _ (by omega)⟩ = ∑ r : Fin K, d r := fun k => by
    rw [← sum_rotCopy (by omega) f1 ⟨k % K, Nat.mod_lt _ (by omega)⟩ (fun v => (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f2 i))).card)]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    dsimp only [d]; rw [rotCopy_apply]
    have heq : (⟨(r.val + k) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) =
        ⟨(r.val + (⟨k % K, Nat.mod_lt _ (by omega)⟩ : Fin K).val) % K, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext (by dsimp; rw [Nat.add_mod_mod])
    rw [heq]
  rw [hrot 2, hrot 5, hrot 7] at hsum
  dsimp only [d] at hsum; omega

private lemma valid_mask_le_5 :
    allLt2048 (fun m => !isValidMask11 m || decide (maskPop11 m ≤ 5)) = true := by decide

/-- Bundled `H4` toolkit for `H2.R1.H2.R1` (`Case1_L11`)! -/
theorem case1_l11_h4_main :
    ∀ (G : SimpleGraph (Fin 33)),
      ¬ (cycleGraph 9 ⊑ G) →
      ∀ f : Copy (cycleGraph 11) G,
        (∑ i : Fin 11, (Finset.univ.filter (fun j : Fin 11 => G.Adj (f i) (f j))).card ≤ 38) ∧
        (∀ v : Fin 33, v ∉ Set.range f →
          (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ 5) ∧
        (∀ v : Fin 33, v ∉ Set.range f →
          (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card = 5 →
          (∀ i j : Fin 11, G.Adj (f i) (f j) → (cycleGraph 11).Adj i j) ∧
          (∑ i : Fin 11, (Finset.univ.filter (fun j : Fin 11 => G.Adj (f i) (f j))).card ≤ 22) ∧
          (∀ w : Fin 33, w ∉ Set.range f → G.Adj v w →
            (Finset.univ.filter (fun i : Fin 11 => G.Adj w (f i))).card ≤ 2) ∧
          (∀ u w : Fin 33, u ≠ v → u ∉ Set.range f → w ∉ Set.range f → G.Adj v w → G.Adj w u →
            (Finset.univ.filter (fun i : Fin 11 => G.Adj u (f i))).card ≠ 5)) ∧
        (∀ (K Bnd : ℕ), (K = 6 ∧ Bnd = 15 ∨ K = 7 ∧ Bnd = 7 ∨ K = 8 ∧ Bnd = 16 ∨ K = 10 ∧ Bnd = 20 ∨ K = 12 ∧ Bnd = 31) →
          ∀ g : Copy (cycleGraph K) G, Disjoint (Set.range g) (Set.range f) →
          (∀ a : Fin K, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g a) (f i))).card ≤ 4) →
          ∑ a : Fin K, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g a) (f i))).card ≤ Bnd) ∧
        (∀ K : ℕ, 14 ≤ K →
          ∀ g : Copy (cycleGraph K) G, Disjoint (Set.range g) (Set.range f) →
          (∀ a : Fin K, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g a) (f i))).card ≤ 4) →
          4 * ∑ a : Fin K, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g a) (f i))).card ≤ 11 * K) := by
  intro G hno9 f
  refine ⟨intra_O_min_11 hno9 f, ?_, ?_, ?_, fun K hK g hd h4 => cross_Cge14_C11 hK g f hd hno9 h4⟩
  · intro v hv
    have hm := validMask_of_ext f hno9 hv
    have hp := maskPop11_finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i)))
    rw [← hp]
    have h1 := of_allLt2048 valid_mask_le_5 (finsetToMask11_lt (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))))
    simp only [hm, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1; exact h1
  · intro v hv hv5
    have hv' : ∀ i : Fin 11, f i ≠ v := fun i hi => hv ⟨i, hi⟩
    refine ⟨?_, ext_deg_C11_eq5_no_chord hno9 f v hv' (by omega),
      fun w hw hvw => ext_deg_C11_eq5_nbr_le_2 hno9 f v w hv' (fun i hi => hw ⟨i, hi⟩) hvw (by omega),
      fun u w huv hu hw hvw hwu hu5 => no_common_nbr_deg5 f hno9 huv.symm hv hu hw hvw hwu hv5 hu5⟩
    intro i j hadj
    -- If (f i, f j) is a non-cycle edge, sum of degrees in O_1 >= 22 + 2 = 24 > 22!
    by_contra hnot
    have hsum22 := ext_deg_C11_eq5_no_chord hno9 f v hv' (by omega)
    have hne : i ≠ j := fun h => G.loopless.irrefl _ (h ▸ hadj)
    have hge2 : ∀ a : Fin 11, 2 ≤ (Finset.univ.filter (fun b : Fin 11 => G.Adj (f a) (f b))).card := by
      intro a
      let p1 : Fin 11 := ⟨(a.val + 1) % 11, Nat.mod_lt _ (by omega)⟩
      let p2 : Fin 11 := ⟨(a.val + 10) % 11, Nat.mod_lt _ (by omega)⟩
      have h12 : p1 ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp [p1, p2] at this; have := a.isLt; omega
      have hsub : ({p1, p2} : Finset (Fin 11)) ⊆ Finset.univ.filter (fun b : Fin 11 => G.Adj (f a) (f b)) := by
        intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hb with rfl | rfl
        · exact copy_adj_step (by omega) f a
        · have hs := (copy_adj_step (by omega) f p2).symm
          have heq : (⟨(p2.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = a := by
            apply Fin.ext; dsimp [p2]; have := a.isLt; rw [Nat.mod_add_mod]; omega
          rwa [heq] at hs
      have := Finset.card_le_card hsub; rwa [Finset.card_pair h12] at this
    have hge3 : 3 ≤ (Finset.univ.filter (fun b : Fin 11 => G.Adj (f i) (f b))).card := by
      let p1 : Fin 11 := ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩
      let p2 : Fin 11 := ⟨(i.val + 10) % 11, Nat.mod_lt _ (by omega)⟩
      have h12 : p1 ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp [p1, p2] at this; have := i.isLt; omega
      have hj1 : j ≠ p1 := fun h => hnot (by
        rw [h, SimpleGraph.cycleGraph_adj]; right; apply Fin.ext
        have h1v : (1 : Fin 11).val = 1 := rfl
        simp only [Fin.val_sub, h1v, p1]; have := i.isLt; omega)
      have hj2 : j ≠ p2 := fun h => hnot (by
        rw [h, SimpleGraph.cycleGraph_adj]; left; apply Fin.ext
        have h1v : (1 : Fin 11).val = 1 := rfl
        simp only [Fin.val_sub, h1v, p2]; have := i.isLt; omega)
      have hsub : ({j, p1, p2} : Finset (Fin 11)) ⊆ Finset.univ.filter (fun b : Fin 11 => G.Adj (f i) (f b)) := by
        intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hb with rfl | rfl | rfl
        · exact hadj
        · exact copy_adj_step (by omega) f i
        · have hs := (copy_adj_step (by omega) f p2).symm
          have heq : (⟨(p2.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = i := by
            apply Fin.ext; dsimp [p2]; have := i.isLt; rw [Nat.mod_add_mod]; omega
          rwa [heq] at hs
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hj1, hj2]), Finset.card_pair h12] at hc; exact hc
    have htot : 23 ≤ ∑ a : Fin 11, (Finset.univ.filter (fun b : Fin 11 => G.Adj (f a) (f b))).card := by
      have hsp := Finset.add_sum_erase (Finset.univ : Finset (Fin 11))
        (fun a => (Finset.univ.filter (fun b : Fin 11 => G.Adj (f a) (f b))).card) (Finset.mem_univ i)
      have hrest : 20 ≤ ∑ a ∈ Finset.univ.erase i, (Finset.univ.filter (fun b : Fin 11 => G.Adj (f a) (f b))).card := by
        calc 20 = ∑ _a ∈ Finset.univ.erase i, 2 := by simp
          _ ≤ _ := Finset.sum_le_sum (fun a _ => hge2 a)
      omega
    omega
  · intro K Bnd hKB g hdisj hdeg4
    rcases hKB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact cross_C6_C11_le_15 g f hdisj hno9 hdeg4
    · exact cross_C7_C11_le_7 g f hdisj hno9 hdeg4
    · exact cross_C8_C11_le_16 g f hdisj hno9 hdeg4
    · exact cross_C10_C11_le_20 g f hdisj hno9 hdeg4
    · exact cross_C12_C11_le_31 g f hdisj hno9 hdeg4

end N9Case1L11H4

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := N9Case1L11H4.case1_l11_h4_main
