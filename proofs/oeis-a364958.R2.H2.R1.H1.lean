import OMAReductions.R_oeis_a364958_R2_H2_R1

open OMA.S_oeis_a364958

private def eligible (n : ℕ) : Bool :=
  decide (¬ 3 ∣ n ∧ n % 2 = 1 ∧ (Nat.digits 3 n).sum =
    (n.primeFactorsList.filter (fun p : ℕ => p ≠ 3)).length + 1)

set_option maxRecDepth 4096 in
private theorem sieve : (List.range' 92 300).all (fun n =>
    !eligible n || decide (n = 247 ∨ n = 253)) = true := by decide +kernel

-- Adapt @jh005479-sudo’s R2 prefix certificate. We only need terms 4 and 10.
private theorem initial : seqList 10 = [1,2,3,5,4,6,10,8,9,7] := by
  classical
  let verified_step (L : List ℕ) (z : ℕ) : Bool :=
    let n:=L.length+1
    let r:=n-3^Nat.log 3 n
    let y:=L.getD (r-1) 0
    let p:=z/y
    if r=0 then decide (z=n) else
      decide (p.Prime ∧ p≠3 ∧ z=p*y ∧ z∉L) &&
        (List.range p).all (fun q => decide (q.Prime → q≠3 → q*y∈L))

  have verified_step_sound (L : List ℕ) (z : ℕ) (h : verified_step L z=true) : step L=z := by
    let n:=L.length+1
    let r:=n-3^Nat.log 3 n
    let y:=L.getD (r-1) 0
    let p:=z/y
    change (if r=0 then decide (z=n) else decide (p.Prime ∧ p≠3 ∧ z=p*y ∧ z∉L) && (List.range p).all (fun q => decide (q.Prime → q≠3 → q*y∈L))) = true at h
    by_cases stop : r=0
    · have e : z=n := by simpa only [if_pos stop,decide_eq_true_eq] using h
      change (if r=0 then n else _) = z
      rw [if_pos stop,e]
    · have hh : (p.Prime ∧ p≠3 ∧ z=p*y ∧ z∉L) ∧ ∀ q < p,q.Prime → q≠3 → q*y∈L := by
        simpa only [if_neg stop,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] using h
      change (if r=0 then n else _) = z
      rw [if_neg stop]
      let S:= {x : ℕ | ∃ q : ℕ,q.Prime ∧ q≠3 ∧ x=q*y ∧ x∉L}
      have member : z∈S:=⟨p,hh.1⟩
      refine le_antisymm (Nat.sInf_le member) ?_
      obtain ⟨q,hq,q3,eq,un⟩:=Nat.sInf_mem (show S.Nonempty from ⟨z,member⟩)
      have le : p ≤ q := by
        by_contra! lo
        exact un (eq ▸ hh.2 q lo hq q3)
      rw [hh.1.2.2.1,eq];exact Nat.mul_le_mul_right _ le

  have take_next (l : List ℕ) (i : ℕ) (hi : i < l.length) :
      l.take (i+1)=l.take i ++ [l.getD i 0] := by
    induction l generalizing i with
    | nil => simp at hi
    | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i =>
        change x :: xs.take (i+1) = x :: (xs.take i ++ [xs.getD i 0])
        rw [ih i (by simpa using hi)]

  have certificate_sound (tab : List ℕ)
      (checked : (List.range tab.length).all (fun i => verified_step (tab.take i) (tab.getD i 0))=true) :
      seqList tab.length=tab := by
    have specs:=List.all_eq_true.mp checked
    have agree (k : ℕ) (hk : k ≤ tab.length) : seqList k=tab.take k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hi : k < tab.length:=by omega
        have good:=specs k (List.mem_range.mpr hi)
        rw [seqList,ih hi.le,verified_step_sound _ _ good,←take_next tab k hi]
    simpa only [List.take_length] using agree tab.length (le_refl _)
  exact certificate_sound [1,2,3,5,4,6,10,8,9,7] (by dsimp only [verified_step]; decide +kernel)

-- At index j+1 the greedy rule chooses a multiple of the earlier term.
private theorem multiple (j i : ℕ) (hj : 10 ≤ j) (hi : i < 10)
    (hr : j + 1 - 3 ^ Nat.log 3 (j+1) = i+1) :
    [1,2,3,5,4,6,10,8,9,7].getD i 0 ∣ a (j+1) := by
  classical
  let v (n : ℕ) : ℕ := step (seqList n)

  have history (k : ℕ) : seqList k=(List.range k).map v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change seqList k ++ [v k] = _
      rw [ih,List.range_succ,List.map_append];rfl

  have lookup (n r : ℕ) (hr : r < n) : (seqList n).getD r 0=v r := by
    rw [history,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp;omega)];simp

  have original (n : ℕ) : a (n+1)=v n := by
    unfold a;simpa using lookup (n+1) n (by omega)
  have len : (seqList j).length = j := by simp [history]
  rw [← initial, lookup _ _ hi, ← lookup j i (by omega), original]
  simp only [v, step, len, hr, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  let y := (seqList j).getD i 0
  let S := {x : ℕ | ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ x = p*y ∧ x ∉ seqList j}
  change y ∣ sInf S
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨p, _, _, e, _⟩ := Nat.sInf_mem h
  rw [e]
  exact dvd_mul_left _ _

theorem OMA.solution : OMA.R_oeis_a364958_R2_H2_R1.H1 := by
  intro n hlo hhi h3 ho he hfix
  have h := List.all_eq_true.mp sieve n (by rw [List.mem_range'_1]; omega)
  have ok : eligible n = true := decide_eq_true ⟨h3, Nat.odd_iff.mp ho, he⟩
  simp only [ok, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  rcases h with rfl | rfl
  · have hd : 5 ∣ a 247 := multiple 246 3 (by decide) (by decide) (by decide +kernel)
    rw [hfix] at hd
    exact (by decide : ¬ 5 ∣ 247) hd
  · have hd : 7 ∣ a 253 := multiple 252 9 (by decide) (by decide) (by decide +kernel)
    rw [hfix] at hd
    exact (by decide : ¬ 7 ∣ 253) hd
