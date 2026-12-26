import OMAStatements.S_arxiv_2512_04807
import Mathlib

section
open OMA.S_arxiv_2512_04807

variable {α : Type*} {V U A B : Finset α} {w W a b : α → α → ℝ} {x y z : α}

private def capSet (V : Finset α) (w : α → α → ℝ) (x y : α) : Set ℝ :=
  {E | ∃ f : α → ℝ, f x = 1 ∧ f y = 0 ∧ E = dirichletEnergy V w f}

private lemma eNonneg (hw : IsConductance V w) (f : α → ℝ) : 0 ≤ dirichletEnergy V w f :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun u hu => Finset.sum_nonneg fun v hv =>
    mul_nonneg (hw.1 u hu v hv) (sq_nonneg _))

private lemma cBdd (h : ∀ f, 0 ≤ dirichletEnergy V w f) : BddBelow (capSet V w x y) :=
  ⟨0, by rintro _ ⟨f, -, -, rfl⟩; exact h f⟩

private lemma rEq (h : x ≠ y) : effRes V w x y = (sInf (capSet V w x y))⁻¹ := by
  simp [effRes, h, capSet]

private lemma eAff (c d : ℝ) (f : α → ℝ) :
    dirichletEnergy V w (fun u => c * f u - d) = c ^ 2 * dirichletEnergy V w f := by
  simp only [dirichletEnergy, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma eCong {f g : α → ℝ} (h : ∀ u ∈ V, f u = g u) :
    dirichletEnergy V w f = dirichletEnergy V w g := by
  unfold dirichletEnergy
  congr 1
  exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by rw [h u hu, h v hv]

private lemma rSymm (x y : α) : effRes V w x y = effRes V w y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  rw [rEq h, rEq h.symm]
  congr 2
  ext
  constructor <;> rintro ⟨f, h1, h2, rfl⟩ <;>
    refine ⟨fun u => -1 * f u - -1, ?_, ?_, by rw [eAff]; ring⟩ <;> simp [h1, h2]

private lemma eTerm (hw : IsConductance V w) (f : α → ℝ) {u v : α} (hu : u ∈ V) (hv : v ∈ V) :
    w u v * (f u - f v) ^ 2 ≤ 2 * dirichletEnergy V w f := by
  have h := fun a (ha : a ∈ V) b hb => mul_nonneg (hw.1 a ha b hb) (sq_nonneg (f a - f b))
  have := (Finset.single_le_sum (h u hu) hv).trans
    (Finset.single_le_sum (fun a ha => Finset.sum_nonneg (h a ha)) hu)
  unfold dirichletEnergy
  linarith

private lemma eReach (hw : IsConductance V w)
    (h : Relation.ReflTransGen (fun u v => u ∈ V ∧ v ∈ V ∧ 0 < w u v) x y) :
    ∃ c, 0 < c ∧ ∀ f : α → ℝ, c * (f x - f y) ^ 2 ≤ dirichletEnergy V w f := by
  induction h with
  | refl => exact ⟨1, one_pos, fun f => by simpa using eNonneg hw f⟩
  | @tail b d _ h ih =>
    obtain ⟨c, hc, H⟩ := ih
    have m := lt_min hc (half_pos h.2.2)
    refine ⟨min c (w b d / 2) / 4, by positivity, fun f => ?_⟩
    nlinarith [H f, eTerm hw f h.1 h.2.1,
      mul_le_mul_of_nonneg_right (min_le_left c (w b d / 2)) (sq_nonneg (f x - f b)),
      mul_le_mul_of_nonneg_right (min_le_right c (w b d / 2)) (sq_nonneg (f b - f d)),
      mul_nonneg m.le (sq_nonneg (f x - 2 * f b + f d))]

private lemma eLb (hw : IsConductance V w) (f : α → ℝ) (x y : α) :
    (f x - f y) ^ 2 * sInf (capSet V w x y) ≤ dirichletEnergy V w f := by
  by_cases h : f x - f y = 0
  · simp [h, eNonneg hw]
  have := csInf_le (cBdd (eNonneg hw)) ⟨fun u => (f x - f y)⁻¹ * f u - (f x - f y)⁻¹ * f y,
    (mul_sub _ _ _).symm.trans (inv_mul_cancel₀ h), sub_self _, rfl⟩
  rw [eAff, inv_pow] at this
  exact (mul_le_mul_of_nonneg_left this (sq_nonneg _)).trans_eq
    (mul_inv_cancel_left₀ (pow_ne_zero 2 h) _)

variable [DecidableEq α]

private lemma cNonempty (V : Finset α) (w : α → α → ℝ) (h : x ≠ y) : (capSet V w x y).Nonempty :=
  ⟨_, fun u => if u = x then 1 else 0, by simp, by simp [h.symm], rfl⟩

private lemma cPos (hw : IsConductance V w) (hc : IsConnected V w) (hx : x ∈ V) (hy : y ∈ V)
    (h : x ≠ y) : 0 < sInf (capSet V w x y) := by
  obtain ⟨c, h0, H⟩ := eReach hw (hc x hx y hy)
  refine h0.trans_le (le_csInf (cNonempty V w h) ?_)
  rintro _ ⟨f, h1, h2, rfl⟩
  simpa [h1, h2] using H f

private lemma cUb (hs : ∀ f, dirichletEnergy U W f = dirichletEnergy A a f + dirichletEnergy B b f)
    (hU : ∀ f, 0 ≤ dirichletEnergy U W f) (hi : ∀ u ∈ A, u ∈ B → u = z) (x y : α)
    (p q : α → ℝ) (h : p z = q z) (hx : (if x ∈ A then p x else q x) = 1)
    (hy : (if y ∈ A then p y else q y) = 0) :
    sInf (capSet U W x y) ≤ dirichletEnergy A a p + dirichletEnergy B b q := by
  refine csInf_le (cBdd hU) ⟨fun u => if u ∈ A then p u else q u, hx, hy, ?_⟩
  rw [hs]
  congr 1 <;> refine eCong fun u hu => ?_
  · exact (if_pos hu).symm
  · exact (ite_eq_right_iff.2 fun h' => by rw [hi u h' hu, h]).symm

private lemma rSame (hs : ∀ f, dirichletEnergy U W f = dirichletEnergy A a f + dirichletEnergy B b f)
    (hU : ∀ f, 0 ≤ dirichletEnergy U W f) (hi : ∀ u ∈ A, u ∈ B → u = z)
    (ha : IsConductance A a) (hb : IsConductance B b) (hx : x ∈ A) (hy : y ∈ A) :
    effRes U W x y = effRes A a x y := by
  rcases eq_or_ne x y with rfl | h
  · simp [effRes]
  rw [rEq h, rEq h]
  congr 1
  refine le_antisymm (le_csInf (cNonempty _ _ h) ?_) (le_csInf (cNonempty _ _ h) ?_) <;>
    rintro _ ⟨g, gx, gy, rfl⟩
  · exact le_trans (cUb hs hU hi x y g (fun _ => g z) rfl (by simp [hx, gx]) (by simp [hy, gy]))
      (by simp [dirichletEnergy])
  · rw [hs]
    linarith [csInf_le (cBdd (eNonneg ha)) ⟨g, gx, gy, rfl⟩, eNonneg hb g]

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_04807.main := by
  intro α _ A B z F G hI hF cF hG cG x hx y hy
  simp only [Finset.ext_iff, Finset.mem_inter, Finset.mem_singleton] at hI
  obtain ⟨hA, hB⟩ := (hI z).2 rfl
  have hi : ∀ u ∈ A, u ∈ B → u = z := fun u h h' => (hI u).1 ⟨h, h'⟩
  have hs : ∀ f, dirichletEnergy (A ∪ B) (glueConductance A B F G) f =
      dirichletEnergy A F f + dirichletEnergy B G f := fun f => by
    have h : ∀ u v, glueConductance A B F G u v * (f u - f v) ^ 2 =
        (if u ∈ A ∧ v ∈ A then F u v * (f u - f v) ^ 2 else 0) +
          if u ∈ B ∧ v ∈ B then G u v * (f u - f v) ^ 2 else 0 := fun u v => by
      unfold glueConductance
      split_ifs with h1 h2
      · rw [hi u h1.1 h2.1, hi v h1.2 h2.2]; simp
      all_goals simp
    simp [dirichletEnergy, h, Finset.sum_add_distrib, ite_and, mul_add]
  have hU := fun f => (add_nonneg (eNonneg hF f) (eNonneg hG f)).trans_eq (hs f).symm
  have cross : ∀ p ∈ A, ∀ q ∈ B, p ∉ B → q ∉ A →
      effRes (A ∪ B) (glueConductance A B F G) p q = effRes A F p z + effRes B G z q := by
    intro p hp q hq hpB hqA
    have h1 : p ≠ z := fun h => hpB (h ▸ hB)
    have h2 : z ≠ q := fun h => hqA (h ▸ hA)
    have h3 : p ≠ q := fun h => hqA (h ▸ hp)
    rw [rEq h3, rEq h1, rEq h2]
    have e1 := @Real.lt_sInf_add_pos _ (cNonempty A F h1)
    have e2 := @Real.lt_sInf_add_pos _ (cNonempty B G h2)
    have l1 := fun f => eLb hF f p z
    have l2 := fun f => eLb hG f z q
    have hP := cPos hF cF hp hA h1
    have hQ := cPos hG cG hB hq h2
    generalize sInf (capSet A F p z) = P, sInf (capSet B G z q) = Q at *
    have hD := add_pos hP hQ
    rw [inv_add_inv hP.ne' hQ.ne', ← inv_div, inv_inj]
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (le_csInf (cNonempty _ _ h3) ?_)
    · obtain ⟨_, ⟨g, gp, gz, rfl⟩, hg⟩ := e1 hε
      obtain ⟨_, ⟨k, kz, kq, rfl⟩, hk⟩ := e2 hε
      have := cUb hs hU hi p q (fun u => (1 - P / (P + Q)) * g u - -(P / (P + Q)))
        (fun u => P / (P + Q) * k u - 0) (by simp [gz, kz]) (by simp [hp, gp]) (by simp [hqA, kq])
      rw [eAff, eAff] at this
      have s1 : 0 < 1 - P / (P + Q) := by rw [sub_pos, div_lt_one hD]; linarith
      have : (1 - P / (P + Q)) ^ 2 * P + (P / (P + Q)) ^ 2 * Q = P * Q / (P + Q) := by
        field_simp; ring
      linarith [mul_le_mul_of_nonneg_left hg.le (sq_nonneg (1 - P / (P + Q))),
        mul_le_mul_of_nonneg_left hk.le (sq_nonneg (P / (P + Q))),
        mul_pos (mul_pos (div_pos hP hD) s1) hε]
    · rintro _ ⟨f, fp, fq, rfl⟩
      rw [hs, div_le_iff₀ hD]
      nlinarith [sq_nonneg ((P + Q) * f z - P), fp ▸ l1 f, fq ▸ l2 f]
  rw [Finset.mem_union] at hx hy
  split_ifs with h1 h2 h3
  · exact rSame hs hU hi hF hG h1.1 h1.2
  · exact rSame (fun f => (hs f).trans (add_comm _ _)) hU (fun u h h' => hi u h' h) hG hF h2.1 h2.2
  · exact cross x h3.1 y h3.2 (by tauto) (by tauto)
  · rw [rSymm]
    exact cross y (by tauto) x (by tauto) (by tauto) (by tauto)

end
