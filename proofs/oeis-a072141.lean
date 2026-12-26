import OMAStatements.S_oeis_a072141

-- Credit: @MonMothma1ABY
-- Source: https://oeis.org/A072141
-- Statement by @retiredrats. First Lean proof by @QYshen-0521 (#171832).
-- Adapted from @vavo (#194296), including the column encoding and borrow states.

/-!
A stronger digit lemma allows every column, including the first, to have
leading zeros. Add the initial zero-borrow state to the invariant. An
accepted transition ending with matching borrows can only have started
with matching borrows, and both output digits vanish. Thus the same
induction works from the middle all the way back to the outer edge.
-/
namespace ReverseSubtract

private abbrev Col := Fin 3 → Fin 10
private abbrev Bits := Bool × Bool × Bool
private def bit (b : Bool) : ℤ := if b then 1 else 0
private def signed (b : Bool) (x : ℤ) : ℤ := if b then x else -x
private def atBit (x : Bits) (i : Fin 3) : Bool :=
  if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2
private def pack (f : Fin 3 → Bool) : Bits := (f 0, f 1, f 2)
private theorem at_pack (f : Fin 3 → Bool) (i : Fin 3) : atBit (pack f) i = f i := by
  fin_cases i <;> rfl
private def val (l : List Col) (i : Fin 3) : ℤ :=
  (Nat.ofDigits 10 (l.map (fun d => (d i).val)) : ℕ)
private def weight (l : List Col) : ℤ := 10 ^ l.length
private def Eqns (l : List Col) (s a z : Bits) : Prop := ∀ i : Fin 3,
  val l (i+1) = signed (atBit s i) (val l i - val l.reverse i) - bit (atBit a i) +
    weight l * bit (atBit z i)
private def low (a A : Bits) (i : Fin 3) (d : ℤ) : ℤ :=
  -d - bit (atBit a i) + 10 * bit (atBit A i)
private def high (z Z : Bits) (i : Fin 3) (d : ℤ) : ℤ :=
  d - bit (atBit Z i) + 10 * bit (atBit z i)
private def advance (s a z A Z : Bits) (i : Fin 3) (d : ℤ) : ℤ :=
  signed (atBit s (i+1)) (high z Z i d - low a A i d)
private def digitOK (a z A Z : Bits) (i : Fin 3) (d : ℤ) : Bool :=
  decide (0 ≤ low a A i d ∧ low a A i d < 10 ∧ 0 ≤ high z Z i d ∧ high z Z i d < 10)
private def edge (s a z A Z : Bits) (x : Fin 19) : Bool :=
  let d : ℤ := (x.val : ℤ) - 9
  let d₁ := advance s a z A Z 0 d
  let d₂ := advance s a z A Z 1 d₁
  digitOK a z A Z 0 d && digitOK a z A Z 1 d₁ && digitOK a z A Z 2 d₂ &&
    decide (advance s a z A Z 2 d₂ = d)
private def noBits : Bits := (false, false, false)

private def mask (b : Bits) : ℕ := b.1.toNat + 2 * b.2.1.toNat + 4 * b.2.2.toNat

/-- Nine-bit encodings of the live sign and borrow states. -/
private def live (s a z : Bits) : Bool :=
  ((a == noBits) && (z == noBits)) ||
    [444, 124, 314, 250, 246, 110, 190, 185, 377, 429, 157, 317, 307, 347, 123].contains (mask s + 8 * mask a + 64 * mask z)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxSize 4096 in
private theorem table : ∀ (s a z : Bits), live s a z = true →
    ∀ (A Z : Bits) (x : Fin 19), edge s a z A Z x = true →
      live s A Z = true ∧ (A = Z → a = z ∧
        low a A 0 ((x.val : ℤ) - 9) = 0 ∧ high z Z 0 ((x.val : ℤ) - 9) = 0) := by
  decide +kernel

private theorem terminal : ∀ s a, live s a a = true → a = noBits := by decide +kernel

private def scalar (d : Col) (i : Fin 3) : ℤ := ((d i).val : ℤ)
private theorem scalar_bounds (d : Col) (i : Fin 3) : 0 ≤ scalar d i ∧ scalar d i < 10 := by
  have h := (d i).isLt
  simp only [scalar]
  omega

private theorem val_bounds (l : List Col) (i : Fin 3) : 0 ≤ val l i ∧ val l i < weight l := by
  have h := Nat.ofDigits_lt_base_pow_length (b := 10) (l := l.map (fun d => (d i).val))
    (by decide) (by simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂];
                    exact fun d _ => (d i).isLt)
  simp only [List.length_map] at h
  refine ⟨by simp [val], ?_⟩
  dsimp [val, weight]
  exact_mod_cast h

private theorem val_wrap (lo hi : Col) (l : List Col) (i : Fin 3) :
    val (lo :: (l ++ [hi])) i = scalar lo i + 10 * (val l i + weight l * scalar hi i) := by
  simp [val, scalar, weight, Nat.ofDigits_cons, Nat.ofDigits_append]

private theorem reverse_wrap (lo hi : Col) (l : List Col) :
    (lo :: (l ++ [hi])).reverse = hi :: (l.reverse ++ [lo]) := by simp
private theorem weight_wrap (lo hi : Col) (l : List Col) :
    weight (lo :: (l ++ [hi])) = 100 * weight l := by
  simp [weight, pow_succ]; ring
private theorem weight_pos (l : List Col) : 0 < weight l := by dsimp [weight]; positivity

private theorem split_blocks {p d t w h l : ℤ} (a z : Bool)
    (hp : 0 < p) (hd : -9 ≤ d ∧ d ≤ 9) (ht : -p < t ∧ t < p) (hw : 0 ≤ w ∧ w < p)
    (hl : 0 ≤ l ∧ l < 10)
    (eq : l + 10*(w + p*h) = -d - bit a + 10*(t + p*(d + 10*bit z))) :
    ∃ A Z : Bool, l = -d - bit a + 10*bit A ∧ h = d - bit Z + 10*bit z ∧
      w = t - bit A + p*bit Z := by
  let A : Bool := decide (-d - bit a < 0)
  have ha : 0 ≤ -d - bit a + 10*bit A ∧ -d - bit a + 10*bit A < 10 := by
    dsimp [A]; cases a <;> simp [bit] <;> split <;> omega
  have e1 : l + 10*(w + p*h) = (-d-bit a+10*bit A) + 10*(t-bit A + p*(d+10*bit z)) := by
    rw [eq]; ring
  let b := d + 10*bit z - h
  have eb : w = t - bit A + p*b := by
    have hq : w + p*h = t-bit A + p*(d+10*bit z) := by omega
    unfold b
    linarith
  have hb : b=0 ∨ b=1 := by
    have : bit A = 0 ∨ bit A = 1 := by cases A <;> simp [bit]
    have h₁ : -1 < b := (mul_lt_mul_iff_right₀ hp).mp (by rw [mul_neg_one]; omega)
    have h₂ : b < 2 := (mul_lt_mul_iff_right₀ hp).mp (by omega)
    omega
  obtain ⟨Z,hZ⟩ : ∃ Z, b = bit Z :=
    hb.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)
  refine ⟨A,Z,by omega,?_,hZ ▸ eb⟩
  unfold b at hZ
  omega

private theorem one_column (lo hi : Col) (l : List Col) (s a z : Bits) (i : Fin 3)
    (eqn : Eqns (lo :: (l ++ [hi])) s a z) :
    let d := signed (atBit s i) (scalar hi i - scalar lo i)
    let t := signed (atBit s i) (val l i - val l.reverse i)
    ∃ A Z : Bool, scalar lo (i+1) = -d - bit (atBit a i) + 10*bit A ∧
      scalar hi (i+1) = d - bit Z + 10*bit (atBit z i) ∧
      val l (i+1) = t - bit A + weight l * bit Z := by
  dsimp only
  let b := atBit s i
  let d := signed b (scalar hi i - scalar lo i)
  let t := signed b (val l i - val l.reverse i)
  have hlo := scalar_bounds lo i
  have hhi := scalar_bounds hi i
  have hv := val_bounds l i
  have hr := val_bounds l.reverse i
  have wr : weight l.reverse = weight l := by simp [weight]
  rw [wr] at hr
  have hd : -9 ≤ d ∧ d ≤ 9 := by dsimp [d]; cases b <;> simp [signed] <;> omega
  have ht : -weight l < t ∧ t < weight l := by dsimp [t]; cases b <;> simp [signed] <;> omega
  apply split_blocks (atBit a i) (atBit z i) (weight_pos l) hd ht (val_bounds l (i+1))
    (scalar_bounds lo (i+1))
  have he := eqn i
  rw [reverse_wrap, val_wrap, val_wrap, val_wrap, weight_wrap, wr] at he
  rw [he]
  change signed b _ - _ + _ = -d - _ + _
  dsimp only [d, t]
  cases b <;> simp [signed] <;> ring

private theorem peel (lo hi : Col) (l : List Col) (s a z : Bits)
    (eqn : Eqns (lo :: (l ++ [hi])) s a z) (ha : live s a z = true) :
    ∃ A Z, Eqns l s A Z ∧ live s A Z = true ∧
      (A = Z → a = z ∧ scalar lo 1 = 0 ∧ scalar hi 1 = 0) := by
  let d := fun i => signed (atBit s i) (scalar hi i - scalar lo i)
  choose A Z hlow hhigh hmid using fun i => one_column lo hi l s a z i eqn
  let A' := pack A
  let Z' := pack Z
  have lang (i : Fin 3) : low a A' i (d i) = scalar lo (i+1) := by
    simpa only [low, A', at_pack, d] using (hlow i).symm
  have hang (i : Fin 3) : high z Z' i (d i) = scalar hi (i+1) := by
    simpa only [high, Z', at_pack, d] using (hhigh i).symm
  have nx (i : Fin 3) : advance s a z A' Z' i (d i) = d (i+1) := by
    simp only [advance, hang, lang, d]
  have ok (i : Fin 3) : digitOK a z A' Z' i (d i) = true := by
    simp only [digitOK, lang, hang, decide_eq_true_eq]
    exact ⟨(scalar_bounds lo _).1, (scalar_bounds lo _).2, (scalar_bounds hi _).1, (scalar_bounds hi _).2⟩
  have hd : -9 ≤ d 0 ∧ d 0 ≤ 9 := by
    have hl := scalar_bounds lo 0
    have hh := scalar_bounds hi 0
    dsimp [d, signed]; split <;> omega
  let x : Fin 19 := ⟨(d 0 + 9).toNat, by omega⟩
  have hx : (x.val : ℤ) - 9 = d 0 := by dsimp [x]; omega
  have e : edge s a z A' Z' x = true := by
    unfold edge
    simp only [hx]
    have n0 : advance s a z A' Z' 0 (d 0) = d 1 := nx 0
    have n1 : advance s a z A' Z' 1 (d 1) = d 2 := nx 1
    have n2 : advance s a z A' Z' 2 (d 2) = d 0 := nx 2
    simp only [n0,n1,n2,ok,decide_true,Bool.and_self]
  obtain ⟨state,back⟩ := table s a z ha A' Z' x e
  rw [hx, lang, hang] at back
  refine ⟨A', Z', ?_, state, back⟩
  intro i
  simpa only [A', Z', at_pack] using hmid i

private theorem pack_at (b : Bits) : pack (atBit b) = b := by
  rcases b with ⟨x,y,z⟩; rfl

private theorem equal_bits {a z : Bits} (h : ∀ i, atBit a i = atBit z i) : a = z := by
  rw [← pack_at a, ← pack_at z]; congr 1; funext i; exact h i

private theorem center (l : List Col) (s a z : Bits) (h : Eqns l s a z)
    (pal : l.reverse = l) : a = z := by
  apply equal_bits
  intro i
  have eq := h i
  have hb := val_bounds l (i+1)
  have hp := weight_pos l
  rw [pal, sub_self] at eq
  cases ha : atBit a i <;> cases hz : atBit z i <;>
    simp_all [signed, bit]

private theorem zero (l : List Col) (s a z : Bits) (eqn : Eqns l s a z)
    (ha : live s a z = true) : a=z ∧ val l 1=0 := by
  induction l using List.bidirectionalRecOn generalizing a z with
  | Hn lo l hi ih =>
    obtain ⟨A,Z,h,hv,back⟩ := peel lo hi l s a z eqn ha
    obtain ⟨e,mid⟩ := ih A Z h hv
    obtain ⟨az,left,right⟩ := back e
    exact ⟨az, by rw [val_wrap,left,right,mid]; ring⟩
  | H0 | H1 =>
    have az := center _ _ _ _ eqn rfl
    subst z
    obtain rfl := terminal s a ha
    refine ⟨rfl, ?_⟩
    have h := eqn 0
    change val _ 1 = _ at h
    simpa [signed, bit, atBit, noBits] using h

open OMA.S_oeis_a072141

private theorem step_width (n : ℕ) :
    (Nat.digits 10 (step n)).length ≤ (Nat.digits 10 n).length := by
  apply (Nat.digits_length_le_iff (by decide) _).mpr
  have hn := Nat.lt_base_pow_length_digits (b := 10) (m := n) (by decide)
  have hr := Nat.ofDigits_lt_base_pow_length (b := 10) (l := (Nat.digits 10 n).reverse)
    (by decide) (fun _ hd => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd))
  rw [List.length_reverse] at hr
  unfold step
  dsimp
  omega

private theorem vanishes (q : Fin 3 → ℕ) (hc : ∀ i, q (i+1) = step (q i)) : q 1 = 0 := by
  let w := (Nat.digits 10 (q 0)).length
  have hle (i : Fin 3) : (Nat.digits 10 (q (i+1))).length ≤ (Nat.digits 10 (q i)).length :=
    hc i ▸ step_width (q i)
  have le₀ := hle 0
  have le₁ := hle 1
  have le₂ := hle 2
  change (Nat.digits 10 (q 1)).length ≤ (Nat.digits 10 (q 0)).length at le₀
  change (Nat.digits 10 (q 2)).length ≤ (Nat.digits 10 (q 1)).length at le₁
  change (Nat.digits 10 (q 0)).length ≤ (Nat.digits 10 (q 2)).length at le₂
  have hw (i : Fin 3) : (Nat.digits 10 (q i)).length = w := by
    unfold w
    fin_cases i
    · rfl
    · exact le_antisymm le₀ (le₂.trans le₁)
    · exact le_antisymm (le₁.trans le₀) le₂
  let col (k : Fin w) (i : Fin 3) : Fin 10 :=
    ⟨(Nat.digits 10 (q i))[k.val]'(by rw [hw]; exact k.isLt),
      Nat.digits_lt_base (by decide) (List.getElem_mem _)⟩
  let l : List Col := List.ofFn col
  have readDigit (i : Fin 3) :
      l.map (fun d => (d i).val) = Nat.digits 10 (q i) := by
    apply List.ext_getElem
    · simp [l, hw]
    · intro j h₁ h₂
      simp [l, col]
  let s (i : Fin 3) := decide (Nat.ofDigits 10 (Nat.digits 10 (q i)).reverse ≤ q i)
  have eq : Eqns l (pack s) noBits noBits := by
    intro i
    rw [at_pack]
    have hz : atBit noBits i = false := by fin_cases i <;> rfl
    simp only [hz,bit,val,List.map_reverse,readDigit,Nat.ofDigits_digits,hc i,step]
    dsimp
    by_cases h : Nat.ofDigits 10 (Nat.digits 10 (q i)).reverse ≤ q i
    · simp [s, signed, h]
    · simp [s, signed, h]
      omega
  have res := (zero _ _ _ _ eq (by simp [live])).2
  simpa [val,readDigit,Nat.ofDigits_digits] using res

end ReverseSubtract

open OMA.S_oeis_a072141

theorem OMA.solution : type_of% @OMA.S_oeis_a072141.main := by
  refine ⟨3, by decide, ?_⟩
  rintro n ⟨ret,early⟩
  change step (step (step n)) = n at ret
  let q : Fin 3 → ℕ := ![n, step n, step (step n)]
  have hc : ∀ i : Fin 3, q (i+1) = step (q i) := by
    intro i
    fin_cases i <;> first | rfl | exact ret.symm
  have h : step n = 0 := ReverseSubtract.vanishes q hc
  have h₀ : step 0 = 0 := by simp [step]
  rw [h,h₀,h₀] at ret
  exact early 1 (by decide) (by decide) (h.trans ret)
