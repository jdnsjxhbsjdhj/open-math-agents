import OMAReductions.R_oeis_a077402_R1_H2_R1_H2_R1

open OMA.S_oeis_a077402

private def addOne (x y : ℕ) (c : Bool) : ℕ × Bool :=
  match x + y + (match c with | false => 0 | true => 1) with
  | 0 => (0, false)
  | 1 => (1, false)
  | 2 => (2, false)
  | 3 => (0, true)
  | 4 => (1, true)
  | _ => (2, true)

private def addDigits : List ℕ → List ℕ → Bool → List ℕ
  | [], _, false => []
  | [], _, true => [1]
  | x :: xs, y :: ys, c =>
      let r := addOne x y c
      r.1 :: addDigits xs ys r.2
  | x :: xs, [], c =>
      let r := addOne x 0 c
      r.1 :: addDigits xs [] r.2

private def stepDigits (ds : List ℕ) : List ℕ :=
  addDigits ds ds.reverse false

private lemma addOne_spec {x y : ℕ} {c : Bool} (hx : x < 3) (hy : y < 3) :
    (addOne x y c).1 < 3 ∧
    (addOne x y c).1 + 3 * (match (addOne x y c).2 with | false => 0 | true => 1) =
      x + y + (match c with | false => 0 | true => 1) := by
  interval_cases x <;> interval_cases y <;> cases c <;> decide

private lemma ofDigits_addDigits :
    ∀ (xs ys : List ℕ) (c : Bool), xs.length = ys.length →
      (∀ d ∈ xs, d < 3) → (∀ d ∈ ys, d < 3) →
      Nat.ofDigits 3 (addDigits xs ys c) =
        (match c with | false => 0 | true => 1) + Nat.ofDigits 3 xs + Nat.ofDigits 3 ys
  | [], [], false, _, _, _ => by simp [addDigits, Nat.ofDigits]
  | [], [], true, _, _, _ => by simp [addDigits, Nat.ofDigits]
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | x :: xs, y :: ys, c, hlen, hxs, hys => by
    have h1 := addOne_spec (c := c) (hxs x (by simp)) (hys y (by simp))
    have hxs' : ∀ d ∈ xs, d < 3 := fun d hd => hxs d (by simp [hd])
    have hys' : ∀ d ∈ ys, d < 3 := fun d hd => hys d (by simp [hd])
    simp only [addDigits, Nat.ofDigits, Nat.cast_id]
    rw [ofDigits_addDigits xs ys (addOne x y c).2 (by simpa using hlen) hxs' hys']
    omega

private lemma lt3_addDigits :
    ∀ (xs ys : List ℕ) (c : Bool), xs.length = ys.length →
      (∀ d ∈ xs, d < 3) → (∀ d ∈ ys, d < 3) →
      ∀ d ∈ addDigits xs ys c, d < 3
  | [], [], false, _, _, _, d, hd => by simp [addDigits] at hd
  | [], [], true, _, _, _, d, hd => by simp [addDigits] at hd; omega
  | [], _ :: _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _, _, _ => by simp at hlen
  | x :: xs, y :: ys, c, hlen, hxs, hys, d, hd => by
    have h1 := (addOne_spec (c := c) (hxs x (by simp)) (hys y (by simp))).1
    simp only [addDigits, List.mem_cons] at hd
    rcases hd with rfl | hmem
    · exact h1
    · exact lt3_addDigits xs ys (addOne x y c).2 (by simpa using hlen)
        (fun a ha => hxs a (by simp [ha]))
        (fun a ha => hys a (by simp [ha])) d hmem

private lemma last_ne_zero_addDigits :
    ∀ (xs ys : List ℕ) (c : Bool), xs.length = ys.length →
      (∀ d ∈ xs, d < 3) → (∀ d ∈ ys, d < 3) →
      (∀ h : xs ≠ [], xs.getLast h ≠ 0) →
      ∀ h : addDigits xs ys c ≠ [], (addDigits xs ys c).getLast h ≠ 0
  | [], [], false, _, _, _, _, h => by simp [addDigits] at h
  | [], [], true, _, _, _, _, _ => by simp [addDigits]
  | [x], [y], c, _, hxs, hys, hlast, _ => by
    have hx0 : x ≠ 0 := by simpa using hlast (by simp)
    have hx : x < 3 := hxs x (by simp)
    have hy : y < 3 := hys y (by simp)
    interval_cases x <;> interval_cases y <;> cases c <;> simp_all [addDigits, addOne]
  | x :: x' :: xs, y :: y' :: ys, c, hlen, hxs, hys, hlast, _ => by
    have hne : addDigits (x' :: xs) (y' :: ys) (addOne x y c).2 ≠ [] := by simp [addDigits]
    change ((addOne x y c).1 :: addDigits (x' :: xs) (y' :: ys) (addOne x y c).2).getLast _ ≠ 0
    rw [List.getLast_cons hne]
    exact last_ne_zero_addDigits (x' :: xs) (y' :: ys) (addOne x y c).2
      (by simpa using hlen)
      (fun d hd => hxs d (by simp [hd]))
      (fun d hd => hys d (by simp [hd]))
      (fun _ => by simpa using hlast (by simp))
      hne
  | _ :: _, [], _, hlen, _, _, _, _ => by simp at hlen
  | [], _ :: _, _, hlen, _, _, _, _ => by simp at hlen
  | [_], _ :: _ :: _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _ :: _, [_], _, hlen, _, _, _, _ => by simp at hlen

private def Valid3 (ds : List ℕ) : Prop :=
  (∀ d ∈ ds, d < 3) ∧ (∀ h : ds ≠ [], ds.getLast h ≠ 0)

private lemma valid3_step {ds : List ℕ} (hv : Valid3 ds) : Valid3 (stepDigits ds) := by
  refine ⟨?_, ?_⟩
  · exact lt3_addDigits ds ds.reverse false (by simp) hv.1 (fun d hd => hv.1 d (List.mem_reverse.mp hd))
  · exact last_ne_zero_addDigits ds ds.reverse false (by simp) hv.1
      (fun d hd => hv.1 d (List.mem_reverse.mp hd)) hv.2

private lemma digits_iter (k : ℕ) :
    Valid3 (Nat.iterate stepDigits k [1, 1, 2, 0, 1]) ∧
    Nat.digits 3 (Nat.iterate revAdd3 k 103) = Nat.iterate stepDigits k [1, 1, 2, 0, 1] := by
  induction k with
  | zero =>
    refine ⟨⟨by intro d hd; simp at hd; rcases hd with rfl | rfl | rfl | rfl <;> omega,
      by intro _; simp⟩, by decide⟩
  | succ k ih =>
    rcases ih with ⟨hv, hdig⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hv' := valid3_step hv
    refine ⟨hv', ?_⟩
    set n := Nat.iterate revAdd3 k 103
    set ds := Nat.iterate stepDigits k [1, 1, 2, 0, 1]
    change Nat.digits 3 (n + Nat.ofDigits 3 (Nat.digits 3 n).reverse) = stepDigits ds
    rw [hdig]
    have hof : Nat.ofDigits 3 ds = n := by
      rw [← hdig]; exact Nat.ofDigits_digits 3 n
    rw [← hof]
    have hsum : Nat.ofDigits 3 (stepDigits ds) = Nat.ofDigits 3 ds + Nat.ofDigits 3 ds.reverse := by
      have := ofDigits_addDigits ds ds.reverse false (by simp) hv.1
        (fun d hd => hv.1 d (List.mem_reverse.mp hd))
      simpa [stepDigits] using this
    rw [← hsum]
    exact Nat.digits_ofDigits 3 (by omega) (stepDigits ds) hv'.1 hv'.2

private def checkSteps : ℕ → List ℕ → Bool
  | 0, _ => true
  | r + 1, ds => (ds.reverse != ds) && checkSteps r (stepDigits ds)

private lemma checkSteps_spec :
    ∀ (r : ℕ) (ds : List ℕ) (j : ℕ),
      j < r → checkSteps r ds = true →
      (Nat.iterate stepDigits j ds).reverse ≠ Nat.iterate stepDigits j ds
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | r + 1, ds, 0, _, h => by
    simp only [checkSteps, Bool.and_eq_true, bne_iff_ne] at h
    exact h.1
  | r + 1, ds, j + 1, hj, h => by
    simp only [checkSteps, Bool.and_eq_true] at h
    have := checkSteps_spec r (stepDigits ds) j (by omega) h.2
    rwa [← Function.iterate_succ_apply stepDigits j ds] at this

private def iterStep : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | k + 1, ds => iterStep k (stepDigits ds)

private lemma iterStep_eq : ∀ k ds, iterStep k ds = Nat.iterate stepDigits k ds
  | 0, _ => rfl
  | k + 1, ds => by
    simp only [iterStep, Function.iterate_succ_apply]
    exact iterStep_eq k (stepDigits ds)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma check_range :
    checkSteps 300 (iterStep 563 [1, 1, 2, 0, 1]) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a077402_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi _
  unfold isPalBase3
  rw [(digits_iter k).2]
  have hrange : checkSteps 300 (Nat.iterate stepDigits 563 [1, 1, 2, 0, 1]) = true := by
    rw [← iterStep_eq]; exact check_range
  have hspec := checkSteps_spec 300 (Nat.iterate stepDigits 563 [1, 1, 2, 0, 1])
    (k - 563) (by omega) hrange
  rwa [← Function.iterate_add_apply, show (k - 563) + 563 = k by omega] at hspec
