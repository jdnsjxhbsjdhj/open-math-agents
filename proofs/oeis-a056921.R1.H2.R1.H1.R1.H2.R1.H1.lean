import OMAReductions.R_oeis_a056921_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a056921

-- Maintain the two consecutive entries needed for the next update.
private def block : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | n + 1 =>
    let t := block n
    let x := (n+1)*t.2 + t.1
    (x, x+t.2)

private theorem block_eq (n : ℕ) : block n = (a (2*n), a (2*n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [block, ih]
    have he : a (2*(n+1)) = (n+1)*a (2*n+1) + a (2*n) := by
      rw [show 2*(n+1) = 2*n+2 by omega, a, if_pos (by omega),
        show (2*n+2)/2 = n+1 by omega]
    have ho : a (2*(n+1)+1) = a (2*(n+1)) + a (2*n+1) := by
      rw [show 2*(n+1)+1 = 2*n+1+2 by omega, a, if_neg (by omega),
        show 2*n+1+1 = 2*(n+1) by omega]
    rw [ho,he]


-- In pairs of steps the next update uses only the index and two entries.
-- Reducing modulo p makes these updates periodic with period p.
private def run : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, w => w
  | n+1, w =>
    let t := run n w
    let x := (n+1)*t.2+t.1
    (x,x+t.2)

private def linear (n : ℕ) (w : ℕ × ℕ) : ℕ × ℕ :=
  let u := run n (1,0)
  let v := run n (0,1)
  (w.1*u.1 + w.2*v.1, w.1*u.2 + w.2*v.2)

private theorem lin (n : ℕ) (w : ℕ × ℕ) : linear n w = run n w := by
  induction n with
  | zero => simp [linear, run]
  | succ n ih =>
    unfold linear at ih ⊢
    conv_rhs => rw [run]
    rw [← ih]
    simp only [run]
    apply Prod.ext <;> dsimp <;> ring

private def Same (p : ℕ) (u v : ℕ × ℕ) : Prop :=
  u.1 ≡ v.1 [MOD p] ∧ u.2 ≡ v.2 [MOD p]

private theorem shifted (p t : ℕ) (w : ℕ × ℕ) (hw : Same p w (block (p*t))) (i : ℕ) :
    Same p (run i w) (block (p*t+i)) := by
  induction i with
  | zero => exact hw
  | succ i ih =>
    have hi : i+1 ≡ p*t+i+1 [MOD p] := by
      rw [Nat.add_assoc]
      change _ % p = _ % p
      rw [Nat.add_comm (p*t),Nat.add_mul_mod_self_left]
    have h := (hi.mul ih.2).add ih.1
    rw [← Nat.add_assoc,run,block]
    exact ⟨h,h.add ih.2⟩

-- Form the two columns once and reduce each output coordinate.
private def advance (p n : ℕ) (w : ℕ × ℕ) : ℕ × ℕ :=
  let v := linear n w
  (v.1%p,v.2%p)

private theorem advance_ok (p t : ℕ) (w : ℕ × ℕ) (hw : Same p w (block (p*t))) (i : ℕ) :
    Same p (advance p i w) (block (p*t+i)) := by
  unfold advance
  rw [lin]
  simpa only [Same,Nat.ModEq,Nat.mod_mod] using shifted p t w hw i

private def periods (p : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | k+1 => advance p p (periods p k)

private theorem periods_ok (p k : ℕ) : Same p (periods p k) (block (p*k)) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [periods, Nat.mul_succ]
    exact advance_ok p k _ ih p

private def test (p : ℕ) : ℕ :=
  let r := (p-1)/2
  (advance p r (periods p r)).1 % p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem cert : ∀ i : Fin 75, let p := 1003+4*i.val
    p.minFac = p → test p ≠ 0 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a056921_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro p hp hl hu hmod hd
  let i : Fin 75 := ⟨(p-1003)/4,by omega⟩
  have e : p = 1003+4*i.val := by dsimp [i]; omega
  have hn : test p ≠ 0 := by
    rw [e] at hp ⊢
    exact cert i (Nat.prime_def_minFac.mp hp).2
  let r := (p-1)/2
  have hr : p = 2*r+1 := by dsimp [r]; omega
  have index : 2*(p*r+r) = p^2-1 := by
    have h : 2*(p*r+r)+1 = p^2 := by rw [hr]; ring
    omega
  have f := (advance_ok p r _ (periods_ok p r) r).1
  rw [block_eq,index] at f
  have dvd : p ∣ a (p^2-1) := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
  exact hn (Eq.trans f (Nat.mod_eq_zero_of_dvd dvd))
