import OMAStatements.S_mo_509473
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_509473
universe u
variable {G : Type u} [Group G]

theorem map_ratio {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (f : BarObj G n) (a b : Fin (m + 1)) :
    ((barMap α f).1 a)⁻¹ * (barMap α f).1 b = (f.1 (α a))⁻¹ * f.1 (α b) := by
  simp [barMap, mul_assoc]

theorem symm_ratio {n : ℕ} (g : Fin n → G) (k : ℕ) (hk : k < n) (a b : Fin (n + 1))
    (ha : a.1 = k) (hb : b.1 = k + 1) :
    (((barEquiv G n).symm g).1 a)⁻¹ * ((barEquiv G n).symm g).1 b = g ⟨k, hk⟩ := by
  have h := congrFun ((barEquiv G n).apply_symm_apply g) ⟨k, hk⟩
  have ha' : a = (⟨k, hk⟩ : Fin n).castSucc := Fin.ext ha
  have hb' : b = (⟨k, hk⟩ : Fin n).succ := Fin.ext hb
  rw [ha', hb']
  exact h

theorem sA_val {n : ℕ} (i : Fin (n + 1)) (c : Fin n) :
    (i.succAbove c).1 = if c.1 < i.1 then c.1 else c.1 + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

theorem pA_val {n : ℕ} (i : Fin n) (c : Fin (n + 1)) :
    (i.predAbove c).1 = if c.1 ≤ i.1 then c.1 else c.1 - 1 := by
  by_cases h : c ≤ i.castSucc
  · rw [Fin.predAbove_of_le_castSucc _ _ h]
    have h' : c.1 ≤ i.1 := h
    simp [h']
  · rw [Fin.predAbove_of_castSucc_lt _ _ (lt_of_not_ge h)]
    have h' : ¬ c.1 ≤ i.1 := h
    simp [h']

theorem face_equiv {n : ℕ} (i : Fin (n + 2)) (f : BarObj G (n + 1)) (j : Fin n) :
    barEquiv G n (barFace i f) j =
      (f.1 (i.succAbove j.castSucc))⁻¹ * f.1 (i.succAbove j.succ) :=
  map_ratio _ f _ _

theorem degen_equiv {n : ℕ} (i : Fin (n + 1)) (f : BarObj G n) (j : Fin (n + 1)) :
    barEquiv G (n + 1) (barDegen i f) j =
      (f.1 (i.predAbove j.castSucc))⁻¹ * f.1 (i.predAbove j.succ) :=
  map_ratio _ f _ _

theorem face_ratio {n : ℕ} (i : Fin (n + 2)) (f : BarObj G (n + 1)) (a b : Fin (n + 1)) :
    ((barFace i f).1 a)⁻¹ * (barFace i f).1 b =
      (f.1 (i.succAbove a))⁻¹ * f.1 (i.succAbove b) :=
  map_ratio _ f _ _

theorem exists_other {n : ℕ} (hn : 1 ≤ n) (k b : Fin (n + 2)) : ∃ i, i ≠ k ∧ i ≠ b := by
  have h : ∃ i : ℕ, i < 3 ∧ i ≠ k.1 ∧ i ≠ b.1 := by
    by_cases h0 : 0 ≠ k.1 ∧ 0 ≠ b.1
    · exact ⟨0, by omega, h0⟩
    by_cases h1 : 1 ≠ k.1 ∧ 1 ≠ b.1
    · exact ⟨1, by omega, h1⟩
    exact ⟨2, by omega, by omega, by omega⟩
  obtain ⟨i, h3, h1, h2⟩ := h
  exact ⟨⟨i, by omega⟩, fun h => h1 (congrArg Fin.val h), fun h => h2 (congrArg Fin.val h)⟩

theorem uniq {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 2)) (s t : BarObj G (n + 1))
    (h : ∀ i, i ≠ k → barFace i s = barFace i t) : s = t := by
  have key : ∀ b, (s.1 k)⁻¹ * s.1 b = (t.1 k)⁻¹ * t.1 b := by
    intro b
    obtain ⟨i, hk, hb⟩ := exists_other hn k b
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hk.symm
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb.symm
    rw [← face_ratio, ← face_ratio, h i hk]
  have h0 := key 0
  rw [s.2, t.2, mul_one, mul_one] at h0
  apply Subtype.ext
  funext b
  have := key b
  rw [h0] at this
  exact mul_left_cancel this

theorem compat {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 2))
    (F : ∀ i : Fin (n + 2), i ≠ k → BarObj G n) (hF : IsBarHorn k F)
    (i j : Fin (n + 2)) (hi : i ≠ k) (hj : j ≠ k) (hij : i < j)
    (a b a' b' : Fin (n + 1)) (ha : i.succAbove a = j.succAbove a')
    (hb : i.succAbove b = j.succAbove b') :
    ((F i hi).1 a)⁻¹ * (F i hi).1 b = ((F j hj).1 a')⁻¹ * (F j hj).1 b' := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := hF i j hi hj hij
  dsimp only at h
  have hij' : i.1 < j.1 := hij
  have lift : ∀ a a' : Fin (m + 2), i.succAbove a = j.succAbove a' →
      ∃ c : Fin (m + 1), (⟨i.1, by omega⟩ : Fin (m + 2)).succAbove c = a' ∧
        (⟨j.1 - 1, by omega⟩ : Fin (m + 2)).succAbove c = a := by
    intro a a' h
    have h := congrArg Fin.val h
    rw [sA_val, sA_val] at h
    refine ⟨⟨if a'.1 < i.1 then a'.1 else a'.1 - 1, ?_⟩, ?_, ?_⟩
    · split_ifs at h ⊢ <;> omega
    · apply Fin.ext
      rw [sA_val]
      dsimp only
      split_ifs at h ⊢ <;> omega
    · apply Fin.ext
      rw [sA_val]
      dsimp only
      split_ifs at h ⊢ <;> omega
  obtain ⟨c, hc1, hc2⟩ := lift a a' ha
  obtain ⟨d, hd1, hd2⟩ := lift b b' hb
  have e1 := face_ratio ⟨i.1, by omega⟩ (F j hj) c d
  have e2 := face_ratio ⟨j.1 - 1, by omega⟩ (F i hi) c d
  rw [hc1, hd1] at e1
  rw [hc2, hd2] at e2
  rw [← e1, ← e2, h]

theorem filler {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 2))
    (F : ∀ i : Fin (n + 2), i ≠ k → BarObj G n) (hF : IsBarHorn k F) :
    ∃ s : BarObj G (n + 1), ∀ i (hi : i ≠ k), barFace i s = F i hi := by
  have ex : ∀ b : Fin (n + 2), ∃ t : G, ∀ i (hi : i ≠ k) (a' b' : Fin (n + 1)),
      i.succAbove a' = k → i.succAbove b' = b → ((F i hi).1 a')⁻¹ * (F i hi).1 b' = t := by
    intro b
    obtain ⟨i, hk, hb⟩ := exists_other hn k b
    obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hk.symm
    obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hb.symm
    refine ⟨((F i hk).1 a')⁻¹ * (F i hk).1 b', ?_⟩
    intro j hj a'' b'' ha hb
    rcases lt_trichotomy i j with h | h | h
    · exact (compat hn k F hF i j hk hj h _ _ _ _ (ha'.trans ha.symm) (hb'.trans hb.symm)).symm
    · subst h
      rw [Fin.succAbove_right_injective (ha.trans ha'.symm),
        Fin.succAbove_right_injective (hb.trans hb'.symm)]
    · exact compat hn k F hF j i hj hk h _ _ _ _ (ha.trans ha'.symm) (hb.trans hb'.symm)
  choose t ht using ex
  refine ⟨⟨fun b => (t 0)⁻¹ * t b, by simp⟩, ?_⟩
  intro i hi
  apply Subtype.ext
  funext c
  obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hi.symm
  change ((t 0)⁻¹ * t (i.succAbove 0))⁻¹ * ((t 0)⁻¹ * t (i.succAbove c)) = _
  rw [← ht _ i hi a' 0 ha' rfl, ← ht _ i hi a' c ha' rfl, (F i hi).2]
  group

theorem edge_ext (x y : BarObj G 1) : x = y ↔ x.1 1 = y.1 1 := by
  constructor
  · rintro rfl; rfl
  · intro h
    apply Subtype.ext
    funext c
    fin_cases c
    · exact x.2.trans y.2.symm
    · exact h

theorem f2 (s : BarObj G 2) : (barFace 2 s).1 1 = s.1 1 := by
  change (s.1 0)⁻¹ * s.1 1 = _
  rw [s.2]; simp
theorem f1 (s : BarObj G 2) : (barFace 1 s).1 1 = s.1 2 := by
  change (s.1 0)⁻¹ * s.1 2 = _
  rw [s.2]; simp
theorem f0 (s : BarObj G 2) : (barFace 0 s).1 1 = (s.1 1)⁻¹ * s.1 2 := rfl

theorem mulSpec (x y z : BarObj G 1) : LoopMulSpec x y z ↔ z.1 1 = x.1 1 * y.1 1 := by
  constructor
  · rintro ⟨s, rfl, rfl, rfl⟩
    rw [f0, f1, f2]; group
  · intro h
    refine ⟨⟨![1, x.1 1, z.1 1], rfl⟩, (edge_ext _ _).2 ((f2 _).trans rfl),
      (edge_ext _ _).2 ((f0 _).trans ?_), (edge_ext _ _).2 ((f1 _).trans rfl)⟩
    change (x.1 1)⁻¹ * z.1 1 = _
    rw [h]; group

theorem homot (x y : BarObj G 1) : LoopHomotopic x y ↔ x = y := by
  have h : LoopHomotopic x y ↔ LoopMulSpec x (barBase G 1) y :=
    ⟨fun ⟨s, a, b, c⟩ => ⟨s, a, c, b⟩, fun ⟨s, a, b, c⟩ => ⟨s, a, c, b⟩⟩
  rw [h, mulSpec, edge_ext]
  change y.1 1 = x.1 1 * 1 ↔ _
  rw [mul_one]
  exact eq_comm

def edgeEquiv (G : Type u) [Group G] : BarObj G 1 ≃ G where
  toFun x := x.1 1
  invFun g := ⟨![1, g], rfl⟩
  left_inv x := (edge_ext _ _).2 rfl
  right_inv g := rfl

end OMA_Helpers

open OMA.S_mo_509473 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_509473.main := by
  intro G _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨edgeEquiv G, homot, mulSpec, rfl⟩, ?_⟩
  · intro n g j
    rw [face_equiv]
    exact symm_ratio g (j.1 + 1) (by omega) _ _ (by simp) (by simp)
  · intro n g j
    rw [face_equiv]
    exact symm_ratio g j.1 (by omega) _ _ (by simp) (by simp)
  · intro n i g j h0 h1
    rw [face_equiv]
    split_ifs with h2 h3
    · apply symm_ratio <;> rw [sA_val] <;>
        simp only [Fin.val_castSucc, Fin.val_succ] <;> split_ifs <;> omega
    · rw [← symm_ratio g j.1 (by omega) (i.succAbove j.castSucc) ⟨j.1 + 1, by omega⟩
        (by rw [sA_val]; simp only [Fin.val_castSucc]; split_ifs <;> omega) rfl,
        ← symm_ratio g (j.1 + 1) (by omega) ⟨j.1 + 1, by omega⟩ (i.succAbove j.succ)
        rfl (by rw [sA_val]; simp only [Fin.val_succ]; split_ifs <;> omega)]
      group
    · apply symm_ratio <;> rw [sA_val] <;>
        simp only [Fin.val_castSucc, Fin.val_succ] <;> split_ifs <;> omega
  · intro n i g j
    rw [degen_equiv]
    split_ifs with h2 h3
    · apply symm_ratio <;> rw [pA_val] <;>
        simp only [Fin.val_castSucc, Fin.val_succ] <;> split_ifs <;> omega
    · have : i.predAbove j.castSucc = i.predAbove j.succ := by
        apply Fin.ext
        rw [pA_val, pA_val]
        simp only [Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> omega
      rw [this, inv_mul_cancel]
    · apply symm_ratio <;> rw [pA_val] <;>
        simp only [Fin.val_castSucc, Fin.val_succ] <;> split_ifs <;> omega
  · intro x y
    apply Subtype.ext
    funext c
    have hc : c = 0 := Fin.ext (Nat.lt_one_iff.mp c.2)
    rw [hc, x.2, y.2]
  · intro n k F hn hF
    obtain ⟨s, hs⟩ := filler hn k F hF
    exact ⟨s, hs, fun t ht => uniq hn k t s fun i hi => (ht i hi).trans (hs i hi).symm⟩
  · intro n hn x y
    exact Subtype.ext (uniq hn 0 _ _ fun i _ => (x.2 i).trans (y.2 i).symm)
