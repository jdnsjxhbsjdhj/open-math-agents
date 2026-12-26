import OMAStatements.S_mo_107846
import Mathlib

open Matrix OMA.S_mo_107846
open scoped ComplexOrder

namespace OMA_Helpers

theorem classOp_hist : ∀ (n m : ℕ) (P : Fin n → Matrix (Fin m) (Fin m) ℂ),
    classOp (hist P) = (List.ofFn P).reverse.prod := by
  intro n m
  induction n with
  | zero =>
    intro P
    ext a b
    rw [classOp, ← (Equiv.funUnique (Fin 1) (Fin m)).symm.sum_comp]
    simp [hist, Matrix.one_apply, ite_and, eq_comm]
  | succ n ih =>
    intro P
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, ← ih]
    ext a b
    rw [List.prod_singleton, Matrix.mul_apply]
    simp only [classOp, Finset.sum_mul]
    rw [← (Fin.consEquiv (fun _ : Fin (n+2) => Fin m)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h : ∀ x : Fin m, hist P (fun k => (Fin.cons x y : Fin (n+2) → Fin m) k.succ)
        (fun k => (Fin.cons x y : Fin (n+2) → Fin m) k.castSucc) =
        P 0 (y 0) x * hist (fun i => P i.succ) (fun k => y k.succ) (fun k => y k.castSucc) := by
      intro x
      simp only [hist, Fin.prod_univ_succ, Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero,
        ← Fin.succ_castSucc]
    have hl : ∀ x : Fin m, (Fin.cons x y : Fin (n+2) → Fin m) (Fin.last (n+1)) = y (Fin.last n) := by
      intro x
      rw [← Fin.succ_last, Fin.cons_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, h, hl, Fin.cons_zero]
    by_cases ha : y (Fin.last n) = a <;> simp [ha, ite_and, mul_comm]

theorem one_eq_hist (n m : ℕ) : (1 : HistOp n m) = hist (fun _ => 1) := by
  ext i j
  simp [hist, Matrix.one_apply, Finset.prod_ite_zero, funext_iff]

theorem classOp_one (n m : ℕ) : classOp (1 : HistOp n m) = 1 := by
  rw [one_eq_hist, classOp_hist]
  apply List.prod_eq_one
  simp

theorem classOp_add {n m : ℕ} (X Y : HistOp n m) : classOp (X + Y) = classOp X + classOp Y := by
  ext a b
  simp only [classOp, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

theorem classOp_zero {n m : ℕ} : classOp (0 : HistOp n m) = 0 := by
  ext a b
  simp [classOp]

theorem classOp_compl {n m : ℕ} (X : HistOp n m) : classOp (1 - X) = 1 - classOp X := by
  rw [eq_sub_iff_add_eq, ← classOp_add, sub_add_cancel, classOp_one]

variable {n m : ℕ} {ρ F : Matrix (Fin m) (Fin m) ℂ}

theorem dec_zero_left (Y : HistOp n m) : dec ρ F 0 Y = 0 := by simp [dec, classOp_zero]
theorem dec_zero_right (Y : HistOp n m) : dec ρ F Y 0 = 0 := by simp [dec, classOp_zero]

theorem dec_add (X Y : HistOp n m) : dec ρ F (X + Y) (X + Y) =
    dec ρ F X X + dec ρ F X Y + dec ρ F Y X + dec ρ F Y Y := by
  simp only [dec, classOp_add, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul,
    Matrix.trace_add]
  ring

theorem dec_one : dec ρ F (1 : HistOp n m) 1 = (F * ρ).trace := by
  simp [dec, classOp_one]

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem psd_factor (hF : F.PosSemidef) : ∃ B : Matrix (Fin m) (Fin m) ℂ, F = Bᴴ * B :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hF.nonneg

theorem dec_nonneg (hρ : ρ.PosSemidef) (hF : F.PosSemidef) (X : HistOp n m) :
    0 ≤ dec ρ F X X := by
  obtain ⟨B, rfl⟩ := psd_factor hF
  have h := (hρ.mul_mul_conjTranspose_same (B * classOp X)).trace_nonneg
  rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm] at h
  simpa only [dec, Matrix.mul_assoc] using h

theorem mono (W W' : World n m ρ F) (φ : Form (HistOp n m)) (h : W ≤ W') :
    Forces W φ → Forces W' φ := by
  induction φ with
  | atom P => exact fun hp => ⟨h hp.1, hp.2⟩
  | bot => exact id
  | and φ ψ h1 h2 => exact fun hp => ⟨h1 hp.1, h2 hp.2⟩
  | or φ ψ h1 h2 => exact fun hp => hp.imp h1 h2
  | imp φ ψ _ _ => exact fun hp V hV => hp V (le_trans h hV)

theorem sound (Γ : List (Form (HistOp n m))) (φ : Form (HistOp n m)) (h : Nd Γ φ) :
    ∀ W : World n m ρ F, (∀ ψ ∈ Γ, Forces W ψ) → Forces W φ := by
  induction h with
  | ax h => exact fun W hW => hW _ h
  | botE _ ih => exact fun W hW => (ih W hW).elim
  | andI _ _ h1 h2 => exact fun W hW => ⟨h1 W hW, h2 W hW⟩
  | andL _ ih => exact fun W hW => (ih W hW).1
  | andR _ ih => exact fun W hW => (ih W hW).2
  | orL _ ih => exact fun W hW => Or.inl (ih W hW)
  | orR _ ih => exact fun W hW => Or.inr (ih W hW)
  | orE _ _ _ h1 h2 h3 =>
    exact fun W hW => (h1 W hW).elim
      (fun h => h2 W (List.forall_mem_cons.2 ⟨h, hW⟩)) (fun h => h3 W (List.forall_mem_cons.2 ⟨h, hW⟩))
  | impI _ ih =>
    exact fun W hW V hV h => ih V (List.forall_mem_cons.2 ⟨h, fun ψ hψ => mono W V ψ hV (hW ψ hψ)⟩)
  | impE _ _ h1 h2 => exact fun W hW => h1 W hW W le_rfl (h2 W hW)

theorem max_em (W : World n m ρ F) (hW : IsMax W) (φ : Form (HistOp n m)) :
    Forces W (φ.or φ.neg) := by
  by_cases h : Forces W φ
  · exact Or.inl h
  · exact Or.inr fun V hV hp => h (mono V W φ (hW hV) hp)

theorem exists_max (W : World n m ρ F) : ∃ M, W ≤ M ∧ IsMax M := by
  refine zorn_le_nonempty_Ici₀ W (fun c _ hc y hy => ?_) W le_rfl
  have key : ∀ P ∈ ⋃ V ∈ c, V.carrier, ∀ Q ∈ ⋃ V ∈ c, V.carrier,
      ∃ V ∈ c, P ∈ V.carrier ∧ Q ∈ V.carrier := by
    intro P hP Q hQ
    simp only [Set.mem_iUnion, exists_prop] at hP hQ
    obtain ⟨V, hV, hP⟩ := hP
    obtain ⟨V', hV', hQ⟩ := hQ
    rcases hc.total hV hV' with h | h
    · exact ⟨V', hV', h hP, hQ⟩
    · exact ⟨V, hV, hP, h hQ⟩
  have up : ∀ V ∈ c, ∀ P ∈ V.carrier, P ∈ ⋃ V ∈ c, V.carrier :=
    fun V hV P hP => Set.mem_biUnion hV hP
  refine ⟨⟨⋃ V ∈ c, V.carrier, ?_, ?_, up y hy _ y.one_mem, ?_, ?_, ?_⟩, fun V hV => up V hV⟩
  · intro P hP
    obtain ⟨V, _, h, _⟩ := key P hP P hP
    exact V.proj P h
  · intro P hP Q hQ
    obtain ⟨V, _, h, h'⟩ := key P hP Q hQ
    exact V.comm P h Q h'
  · intro P hP
    obtain ⟨V, hV, h, _⟩ := key P hP P hP
    exact up V hV _ (V.compl_mem P h)
  · intro P hP Q hQ
    obtain ⟨V, hV, h, h'⟩ := key P hP Q hQ
    exact up V hV _ (V.mul_mem P h Q h')
  · intro P hP Q hQ
    obtain ⟨V, _, h, h'⟩ := key P hP Q hQ
    exact V.consistent P h Q h'

theorem gen_cases {A : Type} [Ring A] (P X Y : A) (h2 : P * P = P)
    (hX : X = 0 ∨ X = 1 ∨ X = P ∨ X = 1 - P) (hY : Y = 0 ∨ Y = 1 ∨ Y = P ∨ Y = 1 - P)
    (h : X * Y = 0) : X = 0 ∨ Y = 0 ∨ (X = P ∧ Y = 1 - P) ∨ (X = 1 - P ∧ Y = P) := by
  have h5 : (1 - P) * (1 - P) = 1 - P := by simp [mul_sub, sub_mul, h2]
  rcases hX with a | a | a | a
  · exact Or.inl a
  · rw [a, one_mul] at h; exact Or.inr (Or.inl h)
  · rcases hY with b | b | b | b
    · exact Or.inr (Or.inl b)
    · rw [b, mul_one] at h; exact Or.inl h
    · rw [a, b, h2] at h; exact Or.inl (a.trans h)
    · exact Or.inr (Or.inr (Or.inl ⟨a, b⟩))
  · rcases hY with b | b | b | b
    · exact Or.inr (Or.inl b)
    · rw [b, mul_one] at h; exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨a, b⟩))
    · rw [a, b, h5] at h; exact Or.inl (a.trans h)

/-- The world generated by one projection. -/
def gen (P : HistOp n m) (h1 : Pᴴ = P) (h2 : P * P = P) (h3 : dec ρ F P (1 - P) = 0)
    (h4 : dec ρ F (1 - P) P = 0) : World n m ρ F where
  carrier := {X | X = 0 ∨ X = 1 ∨ X = P ∨ X = 1 - P}
  proj := by
    rintro X (h | h | h | h) <;> rw [h] <;> simp [h1, h2, mul_sub, sub_mul]
  comm := by
    rintro X (h | h | h | h) Y (h' | h' | h' | h') <;> rw [h, h'] <;> simp [mul_sub, sub_mul]
  one_mem := by simp
  compl_mem := by
    rintro X (h | h | h | h) <;> rw [h] <;> simp
  mul_mem := by
    rintro X (h | h | h | h) Y (h' | h' | h' | h') <;> rw [h, h'] <;>
      simp [mul_sub, sub_mul, h2]
  consistent := by
    intro X hX Y hY h
    rcases gen_cases P X Y h2 hX hY h with h | h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, dec_zero_left]
    · rw [h, dec_zero_right]
    · rw [h, h', h3]
    · rw [h, h', h4]

def psi : Fin 3 → ℂ := ![1, 1, 1]
def phi : Fin 3 → ℂ := ![1, 1, -1]
def R : Matrix (Fin 3) (Fin 3) ℂ := vecMulVec psi (star psi)
def G : Matrix (Fin 3) (Fin 3) ℂ := vecMulVec phi (star phi)
def D (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (Pi.single i 1)
def H (i : Fin 3) : HistOp 1 3 := hist (fun _ => D i)

theorem cH (i : Fin 3) : classOp (H i) = D i := by
  rw [H, classOp_hist]; simp

theorem H_mul (i j : Fin 3) : H i * H j = if i = j then H i else 0 := by
  ext a b
  rw [Matrix.mul_apply, ← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
  fin_cases i <;> fin_cases j <;>
    simp [H, hist, D, Matrix.diagonal_apply, Fin.sum_univ_three, Pi.single_apply] <;> grind

theorem H_star (i : Fin 3) : (H i)ᴴ = H i := by
  ext a b
  simp only [H, hist, D, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Pi.single_apply,
    Finset.univ_unique, Finset.prod_singleton]
  split_ifs <;> simp_all

theorem dec_eq (X Y : HistOp 1 3) : dec R G X Y =
    (star phi ⬝ᵥ (classOp X *ᵥ psi)) * star (star phi ⬝ᵥ (classOp Y *ᵥ psi)) := by
  have p0 : psi 0 = 1 := rfl
  have p1 : psi 1 = 1 := rfl
  have p2 : psi 2 = 1 := rfl
  have q0 : phi 0 = 1 := rfl
  have q1 : phi 1 = 1 := rfl
  have q2 : phi 2 = -1 := rfl
  simp only [dec, R, G, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three,
    vecMulVec_apply, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    p0, p1, p2, q0, q1, q2, star_add, star_mul, star_one, star_neg, star_star]
  ring

theorem amp (i : Fin 3) (hi : i ≠ 2) : star phi ⬝ᵥ (D i *ᵥ psi) = 1 := by
  fin_cases i <;> simp_all [D, phi, psi, dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal]

theorem amp1 : star phi ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ psi) = 1 := by
  simp [phi, psi, dotProduct, Fin.sum_univ_three]

theorem dHH (i j : Fin 3) (hi : i ≠ 2) (hj : j ≠ 2) : dec R G (H i) (H j) = 1 := by
  rw [dec_eq, cH, cH, amp i hi, amp j hj]; simp

theorem d1 (i : Fin 3) (hi : i ≠ 2) : dec R G (H i) (1 - H i) = 0 := by
  rw [dec_eq, classOp_compl, cH, Matrix.sub_mulVec, dotProduct_sub, amp i hi, amp1]; simp

theorem d2 (i : Fin 3) (hi : i ≠ 2) : dec R G (1 - H i) (H i) = 0 := by
  rw [dec_eq, classOp_compl, cH, Matrix.sub_mulVec, dotProduct_sub, amp i hi, amp1]; simp

theorem d11 : dec R G (1 : HistOp 1 3) 1 = 1 := by
  rw [dec_eq, classOp_one, amp1]; simp

def WH (i : Fin 3) (hi : i ≠ 2) : World 1 3 R G :=
  gen (H i) (H_star i) (by simp [H_mul]) (d1 i hi) (d2 i hi)

theorem WH_forces (i : Fin 3) (hi : i ≠ 2) : Forces (WH i hi) (.atom (H i)) := by
  refine ⟨Or.inr (Or.inr (Or.inl rfl)), ?_⟩
  rw [prob, dHH i i hi hi, d11]; simp

theorem incompat (W : World 1 3 R G) (h0 : H 0 ∈ W.carrier) (h1 : H 1 ∈ W.carrier) : False := by
  have := W.consistent _ h0 _ h1 (by simp [H_mul])
  rw [dHH 0 1 (by decide) (by decide)] at this
  exact one_ne_zero this

def Wz : World 1 3 R G :=
  gen 0 (by simp) (by simp) (dec_zero_left _) (dec_zero_right _)

theorem Wz_le (i : Fin 3) (hi : i ≠ 2) : Wz ≤ WH i hi := by
  rintro X (h | h | h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inl (h.trans (sub_zero _)))

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_107846.main := by
  refine ⟨classOp_hist, ?_, ?_⟩
  · intro n m ρ F hρ hF h0
    have hd : dec ρ F (1 : HistOp n m) 1 ≠ 0 := by rwa [dec_one]
    refine ⟨fun W => ⟨?_, ?_, ?_⟩, mono, sound, max_em, ?_⟩
    · rw [prob, div_self hd, Complex.one_re]
    · intro P _
      have := div_nonneg (dec_nonneg hρ hF P) (dec_nonneg hρ hF (1 : HistOp n m))
      exact (Complex.le_def.1 this).1
    · intro P hP Q hQ h
      constructor
      · have := W.compl_mem _ (W.mul_mem _ (W.compl_mem P hP) _ (W.compl_mem Q hQ))
        have e : 1 - (1 - P) * (1 - Q) = P + Q := by
          simp only [mul_sub, sub_mul, h, one_mul, mul_one]; abel
        rwa [e] at this
      · rw [prob, dec_add, W.consistent P hP Q hQ h,
          W.consistent Q hQ P hP (by rw [W.comm Q hQ P hP, h]), add_zero, add_zero, add_div,
          Complex.add_re, prob, prob]
    · intro W φ
      constructor
      · intro h M hM hmax
        rcases max_em M hmax φ with h' | h'
        · exact h'
        · exact (h M hM h').elim
      · intro h V hV hn
        obtain ⟨M, hM, hmax⟩ := exists_max V
        exact hn M hM (h M (le_trans hV hM) hmax)
  · have n0 : (0 : Fin 3) ≠ 2 := by decide
    have n1 : (1 : Fin 3) ≠ 2 := by decide
    have f0 := WH_forces 0 n0
    have f1 := WH_forces 1 n1
    have hn : Forces (WH 1 n1) (Form.atom (H 0)).neg :=
      fun V hV h => incompat V h.1 (hV f1.1)
    refine ⟨R, G, H 0, H 1, Wz, WH 0 n0, WH 1 n1, posSemidef_vecMulVec_self_star _,
      posSemidef_vecMulVec_self_star _, ?_, Wz_le 0 n0, Wz_le 1 n1, by simp [H_mul], f0, f1, ?_,
      hn, ?_⟩
    · rw [← dec_one (n := 1), d11]; exact one_ne_zero
    · rintro ⟨W, h, h'⟩
      exact incompat W (h f0.1) (h' f1.1)
    · rintro (h | h)
      · exact h _ (Wz_le 0 n0) f0
      · exact h _ (Wz_le 1 n1) hn
