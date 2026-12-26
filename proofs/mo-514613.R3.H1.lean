import OMAReductions.R_mo_514613_R3

/- Credit: @bigdegenenergy.
   Use the Toeplitz bordering recurrence, certifying all pivots in the given finite field. -/

namespace PrimeDifferenceCertificate

open Matrix BigOperators

private abbrev K := ZMod 65521

private instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩

private def p (i : ℕ) : K := if i.Prime then 1 else 0

private def B (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => p (Int.natAbs ((i : ℤ) - (j : ℤ)))

private theorem symm (n : ℕ) : (B n)ᵀ = B n := by
  ext i j
  change p (Int.natAbs ((j : ℤ) - (i : ℤ))) = p (Int.natAbs ((i : ℤ) - (j : ℤ)))
  rw [← neg_sub (i : ℤ) (j : ℤ), Int.natAbs_neg]

private theorem entry_shift {n : ℕ} (i j : Fin n) : B (n+1) i.succ j.succ = B n i j := by
  change p (Int.natAbs (((i.val+1 : ℕ) : ℤ) - ((j.val+1 : ℕ) : ℤ))) = _
  simp [B, Matrix.of_apply]

private theorem entry_prefix {n : ℕ} (i j : Fin n) : B (n+1) i.castSucc j.castSucc = B n i j := rfl

private theorem entry_rev {n : ℕ} (i j : Fin n) : B n i.rev j.rev = B n i j := by
  change p (Int.natAbs ((i.rev : ℤ) - (j.rev : ℤ))) = p (Int.natAbs ((i : ℤ) - (j : ℤ)))
  congr 1
  rw [← Int.natAbs_neg ((i : ℤ) - (j : ℤ))]
  congr 1
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.val_rev]
  omega

private theorem apply_rev {n : ℕ} (v : Fin n → K) (i : Fin n) :
    (B n *ᵥ (fun j => v j.rev)) i = (B n *ᵥ v) i.rev := by
  simp only [Matrix.mulVec, dotProduct]
  calc
    _ = ∑ j : Fin n, B n i.rev j.rev * v j.rev := by simp only [entry_rev]
    _ = _ := Equiv.sum_comp Fin.revPerm (fun j => B n i.rev j * v j)

private def ends {n : ℕ} (s d : K) (i : Fin (n+1)) : K :=
  (if i = 0 then s else 0) + (if i = Fin.last n then d else 0)

-- Bit k records whether k is prime. The mask is only used up to 100.
private def mask (k : ℕ) : ℕ := (159085582874019712269820766380 >>> k) % 2

private def bit (k : ℕ) : ℕ := if k ≤ 100 then mask k else if k.Prime then 1 else 0

private theorem bit_cast (k : ℕ) : (bit k : K) = p k := by
  unfold bit
  split
  · rename_i hk
    interval_cases k <;> decide
  · unfold p
    split <;> simp

private def moment (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: v => bit k * a + moment (k+1) v

private theorem moment_sum (v : List ℕ) (k : ℕ) :
    (moment k v : K) = ∑ j : Fin v.length, p (k + j.val) * (v[j.val] : K) := by
  induction v generalizing k with
  | nil => simp [moment]
  | cons a v ih =>
    change ((bit k * a + moment (k+1) v : ℕ) : K) =
      ∑ j : Fin (v.length+1), p (k + j.val) * ((a :: v)[j.val] : K)
    rw [Nat.cast_add, Nat.cast_mul, bit_cast, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, Nat.add_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_right_comm, Nat.add_assoc]

private theorem moment_vector {n : ℕ} (v : List.Vector ℕ n) :
    (moment 1 v.toList : K) = ∑ j : Fin n, p (j.val + 1) * (v.get j : K) := by
  rcases v with ⟨v, rfl⟩
  simpa [List.Vector.get, Nat.add_comm] using moment_sum v 1

private theorem vec_reverse {α : Type*} {n : ℕ} (v : List.Vector α n) (i : Fin n) :
    v.reverse.get i = v.get i.rev := by
  rcases v with ⟨l, rfl⟩
  simp [List.Vector.get, List.Vector.reverse, List.getElem_reverse, Fin.val_rev]
  congr 1
  change l.length - 1 - i.val = l.length - (i.val + 1)
  omega

private def combine (d s x y : ℕ) : ℕ := (d*x + (65521-s)*y) % 65521

private theorem combine_cast (d s x y : ℕ) (hs : s ≤ 65521) :
    (combine d s x y : K) = (d : K)*x - (s : K)*y := by
  rw [combine, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hs]
  have h : ((65521 : ℕ) : K) = 0 := ZMod.natCast_self _
  rw [h]
  ring

private def corr (v : List ℕ) : ℕ := moment 1 v % 65521

private def State (n : ℕ) := ℕ × List.Vector ℕ n

private def advance (a : ℕ × List ℕ) : ℕ × List ℕ :=
  let d := a.1
  let s := corr a.2
  let z := 0 :: a.2
  (combine d s d s, List.zipWith (combine d s) z z.reverse)

private def raw {n : ℕ} (a : State n) : ℕ × List ℕ := (a.1, a.2.toList)

private def next {n : ℕ} (a : State n) : State (n+1) :=
  let d := a.1
  let s := corr a.2.toList
  let z := List.Vector.cons 0 a.2
  (combine d s d s, List.Vector.zipWith (combine d s) z z.reverse)

private theorem next_raw {n : ℕ} (a : State n) : raw (next a) = advance (raw a) := rfl

private def Valid {n : ℕ} (a : State (n+1)) : Prop :=
  ∀ i, (B (n+1) *ᵥ (fun j => (a.2.get j : K))) i = ends 0 a.1 i

private theorem padded {n : ℕ} (a : State (n+1)) (h : Valid a) :
    ∀ i, (B (n+2) *ᵥ (fun j => ((List.Vector.cons 0 a.2).get j : K))) i =
      ends (corr a.2.toList) a.1 i := by
  intro i
  have hsum (i : Fin (n+2)) :
      (B (n+2) *ᵥ (fun j => ((List.Vector.cons 0 a.2).get j : K))) i =
      ∑ j : Fin (n+1), B (n+2) i j.succ * (a.2.get j : K) := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [List.Vector.get_cons_zero, List.Vector.get_cons_succ, Nat.cast_zero, mul_zero,
      zero_add]
  rw [hsum]
  refine Fin.cases ?_ (fun j => ?_) i
  · have hnz : (0 : Fin (n+2)) ≠ Fin.last (n+1) := by
      intro hh
      have := congrArg Fin.val hh
      simp at this
    simp only [ends, if_neg hnz, add_zero, corr, ZMod.natCast_mod, moment_vector]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
  · simp only [entry_shift, ends, Fin.succ_ne_zero, if_false, zero_add,
      ← Fin.succ_last, Fin.succ_inj]
    simpa only [Matrix.mulVec, dotProduct, ends, ite_self, zero_add] using h j

private theorem next_valid {n : ℕ} (a : State (n+1)) (ha : Valid a) : Valid (next a) := by
  let d := a.1
  let s := corr a.2.toList
  let z := List.Vector.cons 0 a.2
  let w : Fin (n+2) → K := fun j => z.get j
  have hs : s ≤ 65521 := (Nat.mod_lt _ (by decide)).le
  have hz := padded a ha
  have hvec : (fun j => ((next a).2.get j : K)) = (d : K) • w - (s : K) • (fun j => w j.rev) := by
    funext i
    change (((List.Vector.zipWith (combine d s) z z.reverse).get i : ℕ) : K) = _
    rw [List.Vector.zipWith_get, vec_reverse, combine_cast _ _ _ _ hs]
    rfl
  intro i
  change (B (n+2) *ᵥ (fun j => ((next a).2.get j : K))) i = ends 0 (combine d s d s : K) i
  rw [hvec, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, combine_cast _ _ _ _ hs]
  change (d : K) * (B (n+2) *ᵥ w) i - (s : K) * (B (n+2) *ᵥ (fun j => w j.rev)) i = _
  rw [apply_rev, show (B (n+2) *ᵥ w) i = _ from hz i,
    show (B (n+2) *ᵥ w) i.rev = _ from hz i.rev]
  have h₀ : i.rev = 0 ↔ i = Fin.last (n+1) := by
    rw [← Fin.rev_last (n+1), Fin.rev_inj]
  have h₁ : i.rev = Fin.last (n+1) ↔ i = 0 := by
    rw [← Fin.rev_zero (n+1), Fin.rev_inj]
  simp only [ends, h₀, h₁]
  split_ifs <;> ring

private theorem det_step {n : ℕ} (h : (B n).det ≠ 0) {a : State (n+1)}
    (ha : Valid a) (hd : (a.1 : K) ≠ 0) : (B (n+1)).det ≠ 0 := by
  intro hz
  obtain ⟨x, hx, hBx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hlast : x (Fin.last n) = 0 := by
    have hh := Matrix.dotProduct_mulVec (fun j => (a.2.get j : K)) (B (n+1)) x
    rw [hBx, dotProduct_zero, ← Matrix.mulVec_transpose, symm] at hh
    rw [show B (n+1) *ᵥ (fun j => (a.2.get j : K)) = ends 0 a.1 from funext ha] at hh
    simp only [ends, ite_self, zero_add, dotProduct, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hd
  let y : Fin n → K := fun i => x i.castSucc
  have hBy : B n *ᵥ y = 0 := by
    funext i
    have hh := congrFun hBx i.castSucc
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, entry_prefix, hlast, y] using hh
  have hy := Matrix.eq_zero_of_mulVec_eq_zero h hBy
  apply hx
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · exact congrFun hy j
  · exact hlast

private def start : State 5 := (2, ⟨[65520, 1, 1, 65520, 1], rfl⟩)

private theorem start_valid : Valid start := by
  intro i
  fin_cases i <;> decide

private theorem det4 : (B 4).det ≠ 0 := by
  intro hz
  obtain ⟨x, hx, hBx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have he (i j : Fin 4) : B 4 i j = (!![0,0,1,1; 0,0,0,1; 1,0,0,0; 1,1,0,0] :
      Matrix (Fin 4) (Fin 4) K) i j := by
    fin_cases i <;> fin_cases j <;> decide
  have h0 : x 2 + x 3 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, he] using congrFun hBx (0 : Fin 4)
  have h1 : x 3 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, he] using congrFun hBx (1 : Fin 4)
  have h2 : x 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, he] using congrFun hBx (2 : Fin 4)
  have h3 : x 0 + x 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, he] using congrFun hBx (3 : Fin 4)
  simp only [h1, add_zero] at h0
  simp only [h2, zero_add] at h3
  apply hx
  funext i
  fin_cases i <;> assumption

private def verify (a : ℕ × List ℕ) (steps : ℕ) : Bool :=
  match steps with
  | 0 => true
  | k+1 => (a.1 % 65521 != 0) && verify (advance a) k

private theorem verify_sound {n : ℕ} (a : State (n+1)) (k : ℕ)
    (h : Valid a) (hd : (B n).det ≠ 0) (hc : verify (raw a) k = true) :
    ∀ j < k, (B (n+1+j)).det ≠ 0 := by
  induction k generalizing n with
  | zero => intro j hj; omega
  | succ k ih =>
    simp only [verify, Bool.and_eq_true, bne_iff_ne, raw] at hc
    have hnon : (a.1 : K) ≠ 0 := by
      intro hz
      exact hc.1 (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp hz))
    have hdet := det_step hd h hnon
    intro j hj
    cases j with
    | zero => exact hdet
    | succ j =>
      have hnext : verify (raw (next a)) k = true := by rw [next_raw]; exact hc.2
      have h' := ih (next a) (next_valid a h) hdet hnext j (by omega)
      rwa [show n+1+(j+1) = n+1+1+j by omega]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem verified : verify (raw start) 96 = true := by
  cbv

theorem result : OMA.R_mo_514613_R3.H1 := by
  intro n hn h100
  change (B n).det ≠ 0
  by_cases h4 : n = 4
  · subst n; exact det4
  · have he : n = 4+1+(n-5) := by omega
    rw [he]
    exact verify_sound start 96 start_valid det4 verified (n-5) (by omega)

end PrimeDifferenceCertificate

theorem OMA.solution : OMA.R_mo_514613_R3.H1 := PrimeDifferenceCertificate.result
