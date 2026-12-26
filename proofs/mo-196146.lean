import OMAStatements.S_mo_196146
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_196146

theorem D_succ_right (B : Bicomplex) (n : ℕ) (x : Tot B n) (p q : ℕ) (h : p + (q + 1) = n + 1) :
    totD B n x p (q + 1) h = B.d0 p q (x p q (by omega)) + d1Part B n x p (q + 1) h := rfl

theorem D_succ_left (B : Bicomplex) (n : ℕ) (x : Tot B n) (p q : ℕ) (h : (p + 1) + q = n + 1) :
    totD B n x (p + 1) q h = d0Part B n x (p + 1) q h + B.d1 p q (x p q (by omega)) := rfl

theorem d1Part_zero (B : Bicomplex) (n : ℕ) (x : Tot B n) (p q : ℕ) (h : p + q = n + 1)
    (hx : ∀ p' q' h', p' < p → x p' q' h' = 0) : d1Part B n x p q h = 0 := by
  cases p with
  | zero => rfl
  | succ p =>
    change B.d1 p q (x p q _) = 0
    rw [hx p q _ (Nat.lt_succ_self p), map_zero]

theorem edge_self (B : Bicomplex) (n : ℕ) (a : B.C n 0) (h : n + 0 = n) :
    edgeIncl B n a n 0 h = a :=
  (dif_pos (⟨rfl, rfl⟩ : n = n ∧ 0 = 0)).trans rfl

theorem edge_succ (B : Bicomplex) (n : ℕ) (a : B.C n 0) (p q : ℕ) (h : p + (q + 1) = n) :
    edgeIncl B n a p (q + 1) h = 0 :=
  dif_neg (fun e : p = n ∧ q + 1 = 0 => Nat.succ_ne_zero q e.2)

theorem D_sq (B : Bicomplex) (n : ℕ) (x : Tot B n) : totD B (n + 1) (totD B n x) = 0 := by
  funext p q h
  change _ = (0 : B.C p q)
  rcases p with _ | p
  · rcases q with _ | _ | q
    · omega
    · omega
    · rw [D_succ_right, D_succ_right]
      change B.d0 _ _ (B.d0 _ _ _ + 0) + 0 = 0
      rw [add_zero, add_zero, B.d0_sq]
  · rcases q with _ | q
    · rcases p with _ | p
      · omega
      · rw [D_succ_left, D_succ_left]
        change 0 + B.d1 _ _ (0 + B.d1 _ _ _) = 0
        rw [zero_add, zero_add, B.d1_sq]
    · rw [D_succ_right]
      change B.d0 (p + 1) q (totD B n x (p + 1) q _) + B.d1 p (q + 1) (totD B n x p (q + 1) _) = 0
      rw [D_succ_right, D_succ_left, map_add, map_add]
      have e0 : B.d0 (p + 1) q (d0Part B n x (p + 1) q (by omega)) = 0 := by
        cases q with
        | zero => exact map_zero _
        | succ q => exact B.d0_sq _ _ _
      have e1 : B.d1 p (q + 1) (d1Part B n x p (q + 1) (by omega)) = 0 := by
        cases p with
        | zero => exact map_zero _
        | succ p => exact B.d1_sq _ _ _
      rw [e0, e1, zero_add, add_zero]
      exact B.anticomm _ _ _

theorem D_edge (B : Bicomplex) (m : ℕ) (b : B.C m 0) (hb : B.d0 m 0 b = 0) :
    totD B m (edgeIncl B m b) = edgeIncl B (m + 1) (B.d1 m 0 b) := by
  funext p q h
  rcases q with _ | q
  · obtain rfl : p = m + 1 := by omega
    rw [D_succ_left, edge_self, edge_self]
    exact zero_add _
  · rw [D_succ_right, edge_succ]
    have e1 : d1Part B m (edgeIncl B m b) p (q + 1) h = 0 := by
      cases p with
      | zero => rfl
      | succ p =>
        change B.d1 p (q + 1) (edgeIncl B m b p (q + 1) _) = 0
        rw [edge_succ, map_zero]
    rw [e1, add_zero]
    rcases q with _ | q
    · obtain rfl : p = m := by omega
      rw [edge_self, hb]
    · rw [edge_succ, map_zero]

theorem single (B : Bicomplex) (k r : ℕ) (z : B.C k r) :
    ∃ s : Tot B (k + r), (∀ p q h, p < k → s p q h = 0) ∧ s k r rfl = z := by
  refine ⟨fun p q _ => if e : p = k ∧ q = r then e.1 ▸ e.2 ▸ z else 0, ?_, ?_⟩
  · intro p q h hp
    have : ¬ (p = k ∧ q = r) := by omega
    simp [this]
  · simp

theorem reduce (B : Bicomplex) (hB : VerticalAcyclic B) (m : ℕ) (x : Tot B (m + 1))
    (hx : ∀ p q h, totD B (m + 1) x p (q + 1) h = 0) (k : ℕ) (hk : k ≤ m + 1) :
    ∃ w : Tot B m, ∀ p q h, p < k → (x - totD B m w) p q h = 0 := by
  induction k with
  | zero => exact ⟨0, fun p q h hp => absurd hp (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih (by omega)
    obtain ⟨r, rfl⟩ : ∃ r, m = k + r := ⟨m - k, by omega⟩
    have h1 : totD B (k + r + 1) (x - totD B (k + r) w) = totD B (k + r + 1) x := by
      rw [map_sub, D_sq, sub_zero]
    have h2 := hx k (r + 1) (by omega)
    rw [← h1, D_succ_right, d1Part_zero _ _ _ _ _ _ hw, add_zero] at h2
    obtain ⟨z, hz⟩ := hB k r _ h2
    obtain ⟨s, hs, hsz⟩ := single B k r z
    refine ⟨w + s, fun p q h hp => ?_⟩
    have e : (x - totD B (k + r) (w + s)) p q h =
        (x - totD B (k + r) w) p q h - totD B (k + r) s p q h := by
      rw [map_add, ← sub_sub]; rfl
    rw [e]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
    · rw [hw p q h hp, zero_sub, neg_eq_zero]
      rcases q with _ | q
      · omega
      · rw [D_succ_right, hs _ _ _ hp, map_zero, zero_add]
        exact d1Part_zero _ _ _ _ _ _ fun p' q' h' hp' => hs _ _ _ (hp'.trans hp)
    · obtain rfl : q = r + 1 := by omega
      rw [D_succ_right, d1Part_zero _ _ _ _ _ _ hs, add_zero, hsz, hz, sub_self]

theorem eq_edge (B : Bicomplex) (n : ℕ) (x : Tot B n) (hx : ∀ p q h, p < n → x p q h = 0) :
    x = edgeIncl B n (x n 0 rfl) := by
  funext p q h
  rcases q with _ | q
  · obtain rfl : p = n := by omega
    rw [edge_self]
  · rw [edge_succ, hx _ _ _ (by omega)]

theorem edge_d0 (B : Bicomplex) (n : ℕ) (a : B.C n 0)
    (h : totD B n (edgeIncl B n a) n 1 rfl = 0) : B.d0 n 0 a = 0 := by
  rw [D_succ_right, edge_self, d1Part_zero, add_zero] at h
  · exact h
  · intro p q h' hp
    obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    exact edge_succ _ _ _ _ _ _

theorem edge_inj (B : Bicomplex) (n : ℕ) (a b : B.C n 0) (h : edgeIncl B n a = edgeIncl B n b) :
    a = b := by
  have := congrFun (congrFun (congrFun h n) 0) rfl
  rwa [edge_self, edge_self] at this

theorem decomp (B : Bicomplex) (hB : VerticalAcyclic B) (m : ℕ) (x : Tot B (m + 1))
    (hx : ∀ p q h, totD B (m + 1) x p (q + 1) h = 0) :
    ∃ (a : B.C (m + 1) 0) (w : Tot B m), B.d0 (m + 1) 0 a = 0 ∧
      x = edgeIncl B (m + 1) a + totD B m w ∧
      totD B (m + 1) x = edgeIncl B (m + 2) (B.d1 (m + 1) 0 a) := by
  obtain ⟨w, hw⟩ := reduce B hB m x hx (m + 1) le_rfl
  have e := eq_edge B _ _ hw
  generalize (x - totD B m w) (m + 1) 0 rfl = a at e
  have e2 : totD B (m + 1) x = totD B (m + 1) (edgeIncl B (m + 1) a) := by
    rw [← e, map_sub, D_sq, sub_zero]
  have h0 : B.d0 (m + 1) 0 a = 0 := edge_d0 B _ a (by rw [← e2]; exact hx _ _ _)
  exact ⟨a, w, h0, sub_eq_iff_eq_add.mp e, e2.trans (D_edge B _ a h0)⟩

end OMA_Helpers

open OMA.S_mo_196146 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_196146.main := by
  refine ⟨D_sq, ?_, D_edge, ?_⟩
  · intro B n a h0 h1
    rw [D_edge B n a h0, h1, map_zero]
  · intro B hB
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have e := eq_edge B 0 x (fun p q h hp => absurd hp (Nat.not_lt_zero _))
      generalize x 0 0 rfl = a at e
      subst e
      have h0 := edge_d0 B 0 a (by rw [hx]; rfl)
      refine ⟨a, h0, ?_, rfl⟩
      rw [D_edge B 0 a h0] at hx
      exact edge_inj B _ _ _ (hx.trans (map_zero _).symm)
    · intro m x hx
      obtain ⟨a, w, h0, e, h1⟩ := decomp B hB m x (fun p q h => by rw [hx]; rfl)
      exact ⟨a, w, h0, edge_inj B _ _ _ (h1.symm.trans (hx.trans (map_zero _).symm)), e⟩
    · rintro m a - - ⟨y, hy⟩
      rcases m with _ | m
      · have e := eq_edge B 0 y (fun p q h hp => absurd hp (Nat.not_lt_zero _))
        generalize y 0 0 rfl = b at e
        subst e
        have h0 := edge_d0 B 0 b (by rw [hy]; exact edge_succ _ _ _ _ _ _)
        rw [D_edge B 0 b h0] at hy
        exact ⟨b, h0, edge_inj B _ _ _ hy⟩
      · obtain ⟨b, w, h0, e, h1⟩ := decomp B hB m y
          (fun p q h => by rw [hy]; exact edge_succ _ _ _ _ _ _)
        exact ⟨b, h0, edge_inj B _ _ _ (h1.symm.trans hy)⟩
