import OMAStatements.S_mo_447673_roots
import Mathlib

private noncomputable def F {n : ℕ} (x c : Fin n → ℝ) (p t : ℝ) :=
  ∑ i, (x i - t) ^ p * c i

private theorem smoothF {n : ℕ} (x c : Fin n → ℝ) (p t : ℝ)
    (h : ∀ i, t < x i ∨ 0 < p) : ContinuousAt (F x c p) t := by
  unfold F
  exact tendsto_finsetSum _ fun i _ => ((continuousAt_const.sub continuousAt_id).rpow_const
    ((h i).imp (sub_pos.2 · |>.ne') le_of_lt)).mul continuousAt_const

private theorem diffF {n : ℕ} (x c : Fin n → ℝ) (p t : ℝ) (h : ∀ i, t < x i) :
    HasDerivAt (F x c p) (F x (fun i => -p * c i) (p-1) t) t := by
  unfold F
  exact HasDerivAt.fun_sum fun i _ => by
    convert! (((hasDerivAt_id' t).const_sub (x i)).rpow_const (p := p)
      (Or.inl (sub_pos.2 (h i)).ne')).mul_const (c i) using 1
    ring

-- Multiply by (X - s)^(-p) and differentiate: a term with x i = X gets coefficient 0.
private theorem dropLast {n : ℕ} (x c : Fin n → ℝ) (p t X : ℝ) (h : ∀ i, t < x i) (hX : t < X) :
    HasDerivAt (fun s => F x c p s * (X - s) ^ (-p))
      (F x (fun i => c i * p * (x i - X)) (p-1) t * (X - t) ^ (-p-1)) t := by
  have h1 := (sub_pos.2 hX).ne'
  convert! (diffF x c p t h).mul (((hasDerivAt_id' t).const_sub X).rpow_const (p := -p)
    (Or.inl h1)) using 1
  simp only [F, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := (sub_pos.2 (h i)).ne'
  rw [Real.rpow_sub_one h1, Real.rpow_sub_one h2]
  field_simp
  ring

private theorem independent {n : ℕ} (x y c : Fin n → ℝ) (p : ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (hp : p < 1) (hp0 : p ≠ 0)
    (hs : ∀ i j, y i < x j ∨ 0 < p ∧ y i ≤ x j ∧ 1 < n)
    (hz : ∀ i, F x c p (y i) = 0) : c = 0 := by
  induction n generalizing p with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have hl (i j) : y i ≤ x j := (hs i j).elim le_of_lt (·.2.1)
    have hX (i) : y i < x (Fin.last n) :=
      (hs i _).elim id fun ⟨_, _, h⟩ => (hl i 0).trans_lt (hx (by change 0 < n; omega))
    have hr (i : Fin n) : ∃ z ∈ Set.Ioo (y i.castSucc) (y i.succ),
        F (x ∘ Fin.castSucc) (fun i => c i.castSucc * p * (x i.castSucc - x (Fin.last n)))
          (p-1) z = 0 := by
      obtain ⟨z, hz', he⟩ := exists_hasDerivAt_eq_zero (hy Fin.castSucc_lt_succ)
        (fun t ht => ((smoothF x c p t fun j => (hs i.succ j).imp (ht.2.trans_lt ·) (·.1)).mul
          ((continuousAt_const.sub continuousAt_id).rpow_const (p := -p)
            (Or.inl (sub_pos.2 (ht.2.trans_lt (hX _))).ne'))).continuousWithinAt)
        (by simp [hz]) fun t ht => dropLast x c p t _ (fun j => ht.2.trans_le (hl _ j))
          (ht.2.trans (hX _))
      exact ⟨z, hz', by simpa [F, Fin.sum_univ_castSucc,
        (Real.rpow_pos_of_pos (sub_pos.2 (hz'.2.trans (hX _))) _).ne'] using he⟩
    choose z hzi hzero using hr
    have hcs (i : Fin n) : c i.castSucc = 0 := by
      simpa [hp0, sub_eq_zero, (hx (Fin.castSucc_lt_last i)).ne] using congrFun (ih _ z _ _
        (hx.comp Fin.strictMono_castSucc) (fun i j hij => (hzi i).2.trans
          ((hy.monotone (show i.succ ≤ j.castSucc from hij)).trans_lt (hzi j).1))
        (by linarith) (sub_neg.2 hp).ne (fun i j => Or.inl ((hzi i).2.trans_le (hl _ _)))
        hzero) i
    funext i
    refine Fin.lastCases ?_ hcs i
    simpa [F, Fin.sum_univ_castSucc, hcs, (Real.rpow_pos_of_pos (sub_pos.2 (hX 0)) p).ne']
      using hz 0

theorem OMA.solution : type_of% @OMA.S_mo_447673_roots.main := by
  intro n hn a b hab sep
  -- n zeros of a sum give a nonzero vector killing the transposed matrix, which `H` rules out
  have B (l : Fin n → ℝ) (m : ℝ → Fin n → ℝ)
      (H : ∀ x : Fin n → ℝ, StrictMono x → (∀ i j, l j ≤ x i) → ∀ c : Fin n → ℝ,
        (∀ j, ∑ i, m (x i) j * c i = 0) → c = 0)
      (k : Fin n → ℝ) (hk : k ≠ 0) (Z : Finset ℝ)
      (hz : ∀ x ∈ Z, (∀ i, l i ≤ x) ∧ ∑ i, k i * m x i = 0) : Z.card ≤ n - 1 := by
    by_contra! h
    obtain ⟨s, hs, e⟩ := Finset.exists_subset_card_eq (s := Z) (n := n) (by omega)
    have hh (i) := hz _ (hs (s.orderEmbOfFin_mem e i))
    obtain ⟨c, hc, he⟩ := Matrix.exists_mulVec_eq_zero_iff.2
      ((Matrix.exists_vecMul_eq_zero_iff (M := fun j i => m (s.orderEmbOfFin e i) j)).1
        ⟨k, hk, funext fun i => (hh i).2⟩)
    exact hc (H _ (s.orderEmbOfFin e).strictMono (fun i => (hh i).1) c (congrFun he))
  -- n vectors in an (n - 1)-dimensional space are dependent
  have S (m : ℝ → Fin n → ℝ) (Z : Finset ℝ) (hc : Z.card = n - 1) :
      ∃ k : Fin n → ℝ, k ≠ 0 ∧ ∀ x ∈ Z, ∑ i, k i * m x i = 0 := by
    obtain ⟨k, hk, i, hi⟩ := (Fintype.not_linearIndependent_iff (R := ℝ) (v := fun i (x : Z) => m x i)).1
      fun h => by have := h.fintype_card_le_finrank; simp [hc] at this; omega
    exact ⟨k, ne_of_apply_ne (· i) hi, fun x hx => by simpa using congrFun hk ⟨x, hx⟩⟩
  refine ⟨B a _ fun x hx hl c he => independent x a c (1/2) hx
      (fun i j h => (hab i).trans (sep i j h)) (by norm_num) (by norm_num)
      (fun i j => Or.inr ⟨by norm_num, hl j i, hn⟩)
      fun j => by simpa only [F, Real.sqrt_eq_rpow] using he j,
    B b _ fun x hx hl c he => ?_, fun Z hc _ => S _ Z hc, fun Z hc _ => S _ Z hc⟩
  choose y hy hyz using fun i => exists_hasDerivAt_eq_zero (f := F x c (1/2)) (hab i)
    (fun t _ => (smoothF x c _ t fun _ => Or.inr (by norm_num)).continuousWithinAt)
    (by simpa only [F, Real.sqrt_eq_rpow, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      using he i)
    fun t ht => diffF x c _ t fun j => ht.2.trans_le (hl j i)
  have := independent x y _ _ hx (fun i j h => (hy i).2.trans ((sep i j h).trans (hy j).1))
    (by norm_num) (by norm_num) (fun i j => Or.inl ((hy i).2.trans_le (hl j i))) hyz
  exact funext fun i => by simpa using congrFun this i
