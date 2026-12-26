import OMAReductions.R_oeis_a383586_R1_H1_R1
import Mathlib

open OMA.S_oeis_a383586

private theorem total_eq (a : State) : total a = a 0 + a 1 + a 2 + a 3 := by
  simp [total, Fin.sum_univ_four]

private theorem perm_hasZero (a : State) (σ : Equiv.Perm (Fin 4))
    (h : hasZero (a ∘ σ)) : hasZero a := by
  rcases h with ⟨i, hi⟩
  exact ⟨σ i, hi⟩

private theorem perm_pour (a b : State) (σ : Equiv.Perm (Fin 4))
    (h : pour (a ∘ σ) b) : ∃ b', pour a b' ∧ b = b' ∘ σ := by
  rcases h with ⟨i, j, hij, hle, rfl⟩
  refine ⟨Function.update (Function.update a (σ i) (2 * a (σ i))) (σ j) (a (σ j) - a (σ i)),
    ⟨σ i, σ j, σ.injective.ne hij, hle, rfl⟩, ?_⟩
  ext k
  by_cases hkj : k = σ.symm (σ j)
  · have : k = j := by simpa using hkj
    subst this; simp [Function.update]
  · have hkj' : k ≠ j := fun e => hkj (by simp [e])
    have hksj : σ k ≠ σ j := σ.injective.ne hkj'
    by_cases hki : k = i
    · subst hki; simp [Function.update, hij, σ.injective.ne hij]
    · have hksi : σ k ≠ σ i := σ.injective.ne hki
      simp [Function.update, hkj', hksj, hki, hksi]

private theorem perm_ce (k : ℕ) (a : State) (σ : Equiv.Perm (Fin 4))
    (h : canEmptyWithin k (a ∘ σ)) : canEmptyWithin k a := by
  induction k generalizing a with
  | zero => exact perm_hasZero a σ h
  | succ k ih =>
    rcases h with hz | ⟨b, hp, hc⟩
    · exact Or.inl (perm_hasZero a σ hz)
    · rcases perm_pour a b σ hp with ⟨b', hp', rfl⟩
      exact Or.inr ⟨b', hp', ih b' hc⟩

private theorem diameterOfSorted (S k : ℕ)
    (h : ∀ w x y : ℕ, 0 < w → w ≤ x → x ≤ y → w + x + y + y ≤ S →
      canEmptyWithin k ![w, x, y, S - w - x - y]) :
    diameterAtMost S k := by
  intro a ha
  let c := a ∘ Tuple.sort a
  have hm : Monotone c := Tuple.monotone_sort a
  have ht : total c = S := (Equiv.sum_comp (Tuple.sort a) a).trans ha
  rw [total_eq] at ht
  have h01 := hm (show (0 : Fin 4) ≤ 1 by decide)
  have h12 := hm (show (1 : Fin 4) ≤ 2 by decide)
  have h23 := hm (show (2 : Fin 4) ≤ 3 by decide)
  have hc : canEmptyWithin k c := by
    by_cases h0 : c 0 = 0
    · cases k with
      | zero => exact ⟨0, h0⟩
      | succ k => exact Or.inl ⟨0, h0⟩
    · have h3 : c 3 = S - c 0 - c 1 - c 2 := by omega
      have he : c = ![c 0, c 1, c 2, S - c 0 - c 1 - c 2] := by
        rw [← h3]
        ext i
        fin_cases i <;> rfl
      have hsorted := h (c 0) (c 1) (c 2) (by omega) h01 h12 (by omega)
      rwa [← he] at hsorted
  exact perm_ce k a (Tuple.sort a) hc

private theorem eq_empty_1 (a : State) (i j : Fin 4) (hij : i ≠ j) (he : a i = a j) :
    canEmptyWithin 4 a := by
  refine Or.inr ⟨Function.update (Function.update a i (2 * a i)) j (a j - a i),
    ⟨i, j, hij, le_of_eq he, rfl⟩, ?_⟩
  exact Or.inl ⟨j, by simp [he]⟩

private def zero4 (a b c d : ℕ) : Bool :=
  (a == 0) || (b == 0) || (c == 0) || (d == 0)

private theorem zero4_sound (a b c d : ℕ) (h : zero4 a b c d = true) :
    hasZero ![a, b, c, d] := by
  simp [zero4, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

private def step4 (m a b c d : ℕ) : Bool × ℕ × ℕ × ℕ × ℕ :=
  match m with
  | 0  => (decide (a ≤ b), 2 * a, b - a, c, d)
  | 1  => (decide (a ≤ c), 2 * a, b, c - a, d)
  | 2  => (decide (a ≤ d), 2 * a, b, c, d - a)
  | 3  => (decide (b ≤ a), a - b, 2 * b, c, d)
  | 4  => (decide (b ≤ c), a, 2 * b, c - b, d)
  | 5  => (decide (b ≤ d), a, 2 * b, c, d - b)
  | 6  => (decide (c ≤ a), a - c, b, 2 * c, d)
  | 7  => (decide (c ≤ b), a, b - c, 2 * c, d)
  | 8  => (decide (c ≤ d), a, b, 2 * c, d - c)
  | 9  => (decide (d ≤ a), a - d, b, c, 2 * d)
  | 10 => (decide (d ≤ b), a, b - d, c, 2 * d)
  | 11 => (decide (d ≤ c), a, b, c - d, 2 * d)
  | _  => (false, a, b, c, d)

private theorem step4_sound (m a b c d : ℕ) (h : (step4 m a b c d).1 = true) :
    pour ![a, b, c, d]
      ![(step4 m a b c d).2.1, (step4 m a b c d).2.2.1,
        (step4 m a b c d).2.2.2.1, (step4 m a b c d).2.2.2.2] := by
  match m with
  | 0 =>
    refine ⟨0, 1, by decide, of_decide_eq_true h, ?_⟩
    ext i; fin_cases i <;> rfl
  | 1 =>
    refine ⟨0, 2, by decide, of_decide_eq_true h, ?_⟩
    ext i; fin_cases i <;> rfl
  | 2 =>
    refine ⟨0, 3, by decide, of_decide_eq_true h, ?_⟩
    ext i; fin_cases i <;> rfl
  | 3 =>
    refine ⟨1, 0, by decide, of_decide_eq_true h, ?_⟩
    ext i; fin_cases i <;> rfl
  | 4 =>
    refine ⟨1, 2, by decide, of_decide_eq_true h, ?_⟩
    ext i; fin_cases i <;> rfl
  | 5 =>
    refine ⟨1, 3, by decide, of_decide_eq_true h, ?_⟩
    ext i; fin_cases i <;> rfl
  | 6 =>
    refine ⟨2, 0, by decide, of_decide_eq_true h, ?_⟩
    ext i; fin_cases i <;> rfl
  | 7 =>
    refine ⟨2, 1, by decide, of_decide_eq_true h, ?_⟩
    ext i; fin_cases i <;> rfl
  | 8 =>
    refine ⟨2, 3, by decide, of_decide_eq_true h, ?_⟩
    ext i; fin_cases i <;> rfl
  | 9 =>
    refine ⟨3, 0, by decide, of_decide_eq_true h, ?_⟩
    ext i; fin_cases i <;> rfl
  | 10 =>
    refine ⟨3, 1, by decide, of_decide_eq_true h, ?_⟩
    ext i; fin_cases i <;> rfl
  | 11 =>
    refine ⟨3, 2, by decide, of_decide_eq_true h, ?_⟩
    ext i; fin_cases i <;> rfl
  | m + 12 => simp [step4] at h

private def run4 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, a, b, c, d => zero4 a b c d
  | k + 1, code, a, b, c, d =>
    if zero4 a b c d then true
    else
      let r := step4 (code % 16) a b c d
      if r.1 then run4 k (code / 16) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 else false

private theorem run4_sound (k code a b c d : ℕ) (h : run4 k code a b c d = true) :
    canEmptyWithin k ![a, b, c, d] := by
  induction k generalizing code a b c d with
  | zero => exact zero4_sound a b c d h
  | succ k ih =>
    unfold run4 at h
    by_cases hz : zero4 a b c d = true
    · exact Or.inl (zero4_sound a b c d hz)
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      set r := step4 (code % 16) a b c d
      by_cases hr : r.1 = true
      · simp only [hr, ↓reduceIte] at h
        exact Or.inr ⟨![r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2],
          step4_sound _ a b c d hr, ih _ _ _ _ _ h⟩
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h

private def checkRow (w x y : ℕ) : List ℕ → Bool
  | [] => true
  | c :: cs => run4 4 c w x y (86 - w - x - y) && checkRow w x (y + 1) cs

private theorem checkRow_sound (w x y : ℕ) (cs : List ℕ)
    (h : checkRow w x y cs = true) (t : ℕ) (ht : t < cs.length) :
    canEmptyWithin 4 ![w, x, y + t, 86 - w - x - (y + t)] := by
  induction cs generalizing y t with
  | nil => cases ht
  | cons c cs ih =>
    simp only [checkRow, Bool.and_eq_true] at h
    cases t with
    | zero => simpa using run4_sound 4 c w x y (86 - w - x - y) h.1
    | succ t =>
      have := ih (y + 1) h.2 t (by simpa using ht)
      have he : y + 1 + t = y + (t + 1) := by omega
      rwa [he] at this

private def checkRows (w x : ℕ) : List (List ℕ) → Bool
  | [] => true
  | r :: rs => checkRow w x (x + 1) r && checkRows w (x + 1) rs

private theorem checkRows_sound (w x : ℕ) (rs : List (List ℕ))
    (h : checkRows w x rs = true) (dx t : ℕ)
    (hdx : dx < rs.length) (ht : t < (rs.getD dx []).length) :
    canEmptyWithin 4 ![w, x + dx, x + dx + 1 + t, 86 - w - (x + dx) - (x + dx + 1 + t)] := by
  induction rs generalizing x dx with
  | nil => cases hdx
  | cons r rs ih =>
    simp only [checkRows, Bool.and_eq_true] at h
    cases dx with
    | zero =>
      have h' : t < r.length := by simpa using ht
      simpa using checkRow_sound w x (x + 1) r h.1 t h'
    | succ dx =>
      have hdx' : dx < rs.length := by simpa using hdx
      have ht' : t < (rs.getD dx []).length := by simpa using ht
      have := ih (x + 1) h.2 dx hdx' ht'
      have he : x + 1 + dx = x + (dx + 1) := by omega
      rwa [he] at this

private theorem checkW_sound (w : ℕ) (rs : List (List ℕ))
    (h : checkRows w (w + 1) rs = true)
    (hlen : ∀ x : ℕ, w < x → (86 - w - x - 1) / 2 ≥ x + 1 →
      x - (w + 1) < rs.length ∧
      (86 - w - x - 1) / 2 - x ≤ (rs.getD (x - (w + 1)) []).length)
    (x y : ℕ) (hwx : w ≤ x) (hxy : x ≤ y) (hs : w + x + y + y ≤ 86) :
    canEmptyWithin 4 ![w, x, y, 86 - w - x - y] := by
  by_cases h1 : w = x
  · exact eq_empty_1 _ 0 1 (by decide) (by simpa using h1)
  by_cases h2 : x = y
  · exact eq_empty_1 _ 1 2 (by decide) (by simpa using h2)
  by_cases h3 : y = 86 - w - x - y
  · exact eq_empty_1 _ 2 3 (by decide) (by simpa using h3)
  have hx : w < x := by omega
  have hy : x + 1 ≤ y := by omega
  have hymax : y ≤ (86 - w - x - 1) / 2 := by omega
  have ⟨hdx, htl⟩ := hlen x hx (by omega)
  have hval := checkRows_sound w (w + 1) rs h (x - (w + 1)) (y - (x + 1)) hdx (by omega)
  have he1 : w + 1 + (x - (w + 1)) = x := by omega
  have he2 : x + 1 + (y - (x + 1)) = y := by omega
  simpa [he1, he2] using hval

private def checkLen (w : ℕ) (rs : List (List ℕ)) : Bool :=
  (w + 1 + rs.length) ≥ (86 - w) / 3 &&
  ((List.range rs.length).all fun dx =>
    let x := w + 1 + dx
    (86 - w - x - 1) / 2 - x ≤ (rs.getD dx []).length)

private theorem checkW_full (w : ℕ) (rs : List (List ℕ))
    (hr : checkRows w (w + 1) rs = true)
    (hl : checkLen w rs = true)
    (x y : ℕ) (hwx : w ≤ x) (hxy : x ≤ y) (hs : w + x + y + y ≤ 86) :
    canEmptyWithin 4 ![w, x, y, 86 - w - x - y] := by
  apply checkW_sound w rs hr _ x y hwx hxy hs
  intro x' hx' hge
  simp only [checkLen, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hl
  have hdx : x' - (w + 1) < rs.length := by omega
  refine ⟨hdx, ?_⟩
  have := hl.2 (x' - (w + 1)) hdx
  have he : w + 1 + (x' - (w + 1)) = x' := by omega
  simpa [he] using this

private def rows86_1 : List (List ℕ) := [
  [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [65,272,17,69,1088,17,17,68,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,2128,130],
  [65,16,16,16,69,16,16,16,16,68,16,16,16,16,136,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16],
  [65,1,1,1104,1,69,1,1,1088,1,1,68,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2128,1,130],
  [65,0,0,0,0,0,69,0,0,0,0,0,0,68,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [65,1042,1041,1096,16656,1104,1029,69,1105,273,2178,2177,1088,273,1028,68,1089,273,273,17744,1364,273,273,1109,273,2130,2128,34048,2082,130],
  [65,1042,1041,1365,272,1140,1104,1029,69,136,272,272,1364,272,1088,272,1028,68,1089,1352,272,1349,272,2130,2128,34048,1109,2080],
  [65,1042,1041,17664,1364,16464,257,1104,1029,69,1105,257,257,34128,1349,257,1088,257,1028,68,1089,2130,2128,34048,1348,2082,130],
  [65,1042,1041,256,256,256,256,256,1104,1029,69,1105,256,256,1352,256,256,256,1088,2130,2128,68,1089,256,2080],
  [65,1042,1041,17,16656,2178,2177,1140,33920,1104,1029,69,1105,17,17408,17,17,2130,2128,34048,1088,17,2082,130],
  [65,1042,1041,16,136,16,17664,16,16,1352,1104,1029,69,1105,16,2130,2128,34048,1362,85,1285,2080],
  [65,1042,1041,2072,2165,1,1096,17664,1,16464,1,1104,1029,69,85,1285,1,1360,2164,2082,130],
  [65,1042,1041,0,1352,0,0,0,1362,85,1285,2130,1104,1029,69,1105,0,0,2080],
  [65,2177,1041,1362,85,1285,16657,1360,18240,2130,2128,34048,17665,1104,1029,69,1105,130],
  [65,1042,1360,33920,16656,21761,17536,2130,2128,34048,17664,34880,16464,33312,1104,2080],
  [65,1042,1041,21760,16656,2130,2128,34048,1096,17537,1464,1346,84,2082,130],
  [65,1042,1041,2130,2128,34048,16657,1346,84,1284,1344,33280,2080],
  [65,1042,2128,1346,84,1284,1344,23425,20544,2213,2082,130],
  [65,1042,1344,22337,16656,23424,21504,1445,33280,2080],
  [65,1042,1041,1464,16656,22336,22336,2082,130],
  [65,1042,1041,16674,16656,33280,2080],
  [65,1042,1041,33313,2082,130],
  [65,1042,1041,2080],
  [65,1042,130],
  [65]
]

private theorem ok86_1 : checkRows 1 2 rows86_1 = true := by decide +kernel
private theorem len86_1 : checkLen 1 rows86_1 = true := by decide +kernel

private def rows86_2 : List (List ℕ) := [
  [16,65,17,1042,288,68,289,1089,272,4,273,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2130,133,2128],
  [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
  [17,65,288,1088,69,1041,272,1028,273,68,4640,1089,17456,34896,1109,2120,34880,34882,4384,1108,4353,17729,4368,260,1093,34130,2133,34129,34082,1092,2130,133,2128,680],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [256,65,1104,1042,272,1041,69,1088,1105,16656,34896,1028,4624,68,4625,1089,4352,17728,4353,17425,1109,34129,17488,34128,34082,21826,2130,133,2128,17729,680],
  [17,65,17,272,17,17,17,69,17,1088,136,17,17,17,17,68,17,17,17,17,17,17,17,17,17,133,2128,2080,130],
  [257,65,272,1042,1104,1041,1029,16448,69,16656,1105,1088,4113,16657,2133,1028,21840,68,4368,1089,1349,17426,2130,133,2128,17728,1109,680],
  [16,65,16,16,16,16,16,16,16,69,16,16,16,16,16,16,16,16,16,68,16,133,16,16,16,130],
  [272,65,273,1042,4608,1041,1104,21824,1029,2120,69,16448,1105,34880,4353,1088,4368,16450,2130,133,2128,68,34048,1089,680],
  [1,65,1,1,1,136,1,1104,1,1,1,69,1,1,1,1,1,133,2128,1,1,2080,130],
  [273,65,2133,1042,16464,1041,4112,2120,1104,16656,1029,16658,69,16657,1105,133,2128,34624,85,1088,1285,680],
  [0,65,0,0,0,0,0,0,0,0,0,0,0,69,0,0,0,0,0,130],
  [372,65,2165,1042,4112,1041,1362,16674,85,1140,1104,133,2128,16657,69,23170,1105,2164,680],
  [136,65,273,85,2120,1041,273,1096,2130,133,2128,1104,2180,1029,2082,69,130],
  [372,65,4112,1042,1360,1041,2130,133,2128,16656,34048,21537,1104,1346,1029,84],
  [372,65,2120,1042,2130,133,2128,272,1096,1346,33280,84,2080,130],
  [372,65,2130,133,2128,1041,17664,84,4368,1284,16464,1344,680],
  [2130,65,2128,84,34048,1041,1464,1344,2082,2080,130],
  [2128,65,1396,1344,1396,1041,1396,1396,1396,1396],
  [372,65,256,1042,256,1041,2080,130],
  [372,65,23120,1042,4368,1041,680],
  [372,65,2082,2080,130],
  [372,65,1314,1042],
  [2080,65],
  [82]
]

private theorem ok86_2 : checkRows 2 3 rows86_2 = true := by decide +kernel
private theorem len86_2 : checkLen 2 rows86_2 = true := by decide +kernel

private def rows86_3 : List (List ℕ) := [
  [304,16,65,69,17,1042,1073,68,1041,832,289,1109,4880,272,2178,1108,273,2177,832,1093,832,832,832,1092,832,4624,832,832,832,832,2082,2130,8736,130,2128],
  [16,48,65,17,69,48,288,48,48,68,48,48,272,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,2080,48,48],
  [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
  [1072,17,65,1029,288,1042,69,257,1041,1105,272,136,784,68,16656,784,1089,784,784,1365,1109,784,4624,1352,784,2130,1364,2080,2128,784],
  [17,1072,65,288,1029,1042,1088,69,1041,272,1105,17712,273,17170,16656,68,17728,16658,1089,21634,16657,4624,21633,2130,2082,22914,2128,130,664],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [356,256,65,1104,257,1042,1029,272,1041,69,1088,769,1105,4608,16656,34128,1028,17744,769,68,8736,2082,2128,1464,130,664],
  [256,17153,65,257,1104,1042,136,1029,1041,273,69,33921,1088,1105,16656,2232,21632,2130,1028,17169,2128,68,22912,34048],
  [17,17,65,17,17,272,17,17,17,17,17,69,17,17,1088,17,17,17,2128,17,17,130,85],
  [356,257,65,768,272,1042,1104,273,1041,1029,4608,768,69,2130,1362,1105,1088,85,2080,768,1285],
  [257,16464,65,272,17153,1042,273,1104,1041,1362,1029,2130,85,69,2128,2082,1105,34048,130,664],
  [16,136,65,16,16,16,16,85,16,16,16,16,16,16,69,16,16,16],
  [356,272,65,16464,273,1042,17153,2130,1041,1104,2128,1360,2082,34048,8704,130,2164],
  [272,21632,65,273,16464,1042,1360,17153,2128,33280,1104,1346,2080,1029,84],
  [1,1360,65,1,1,1,2128,1,1,1,84,1104,130,1],
  [356,273,65,1346,2128,1042,84,34048,1041,2080,2213,10624],
  [273,17152,65,4608,21025,1042,2082,21024,1344,130,664],
  [0,0,65,0,0,0,0,0,0],
  [1344,4096,65,2082,4097,1042,130,1314],
  [356,22336,65,2080,1314,1042],
  [2082,1314,65,130,1313],
  [2080,1313,65],
  [130,82]
]

private theorem ok86_3 : checkRows 3 4 rows86_3 = true := by decide +kernel
private theorem len86_3 : checkLen 3 rows86_3 = true := by decide +kernel

private def rows86_4 : List (List ℕ) := [
  [1029,304,16,65,69,1028,17,1042,1073,68,288,1041,2181,1089,289,8736,17169,2180,272,1108,34881,17425,273,8720,1093,2133,4640,16657,2130,1092,133,8480,2128],
  [1121,16,4,65,4,17,4,1042,4,288,4,68,136,289,4,1089,4,272,4,4,4,273,4,4,4,2082,2130,2080,133,130,2128],
  [16,1088,1029,65,17,4896,69,1042,288,1028,1073,1041,289,68,17170,8722,272,1089,1365,2133,273,34129,33285,16658,2130,1364,133,1108,2128,23168],
  [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
  [1072,372,17,65,1029,1088,288,1042,69,1364,257,1041,1105,1028,272,2180,17170,68,273,16656,2130,1089,133,8480,2128,1448,1109],
  [17936,17,16769,65,1096,288,2178,136,2072,69,2177,1041,34129,272,34082,1028,2232,273,2130,68,133,2080,2128,130,680],
  [17,372,1072,65,288,4880,1029,1042,257,1088,69,1041,272,34128,1105,8482,273,1028,133,2164,2128,68,1362,33824],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [2181,372,256,65,1104,16448,257,1042,1029,34644,272,1041,69,1088,133,8480,85,21282,4608,16656,1285],
  [34848,256,136,65,34128,1104,1096,1042,34832,272,2130,85,133,69,2128,2080,4,130,680],
  [256,372,1362,65,257,17410,85,1042,272,1140,133,1041,2128,21281,69,1448,4608,1088],
  [17,85,17,65,17,17,17,272,133,17,2128,17,2080,1360,130,69],
  [1285,372,257,65,2130,21537,133,1042,1104,1346,273,1041,1029,84,2213],
  [2177,257,2130,65,133,272,2128,1042,1096,84,1448,130,680],
  [257,1346,133,65,272,84,20560,1042,273,1284,1104,1041],
  [133,84,16,65,16,16,16,16,130,16],
  [2128,2161,272,65,1445,1344,273,1042,2229],
  [17937,272,34048,65,17536,130,680],
  [272,372,21760,65,273,20544],
  [2080,1,130,65],
  [17152,372,82],
  [680]
]

private theorem ok86_4 : checkRows 4 5 rows86_4 = true := by decide +kernel
private theorem len86_4 : checkLen 4 rows86_4 = true := by decide +kernel

private def rows86_5 : List (List ℕ) := [
  [1137,1121,304,16,65,69,1028,49,17,1042,1073,68,4896,288,1041,49,1089,1109,289,49,4400,49,4880,272,16656,2130,1365,49,130,1093,2128],
  [304,1029,16,17936,65,1072,69,17,1028,1042,4896,1073,288,68,1041,1072,8480,289,1089,1072,1109,1072,272,2130,2080,33824,8464,273,2128],
  [1088,16,1029,1096,65,4656,17,69,2178,1042,1028,288,1073,2177,1041,68,289,17170,4880,34881,1089,272,17169,1109,1349,130,2128,23168],
  [16,18225,1088,1029,65,17,4896,34896,69,1042,288,33312,1028,1073,1041,289,4880,68,17472,2130,272,2080,1089,33824,2128,273],
  [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
  [1072,17936,4896,17,65,1029,1088,48,288,1042,69,48,1352,257,1041,1105,1028,48,272,48,2128,68,21024],
  [4896,1072,17,2178,65,1096,1029,288,1088,1042,4880,69,257,2130,1041,1362,1105,272,2128,130,85,546],
  [17936,17,1072,136,65,33312,288,1029,4880,1042,1088,257,69,21282,1041,85,272,1105,17712,546],
  [17,4866,16432,1072,65,288,1096,21584,1029,1042,85,2082,1088,69,2128,272,130,546,1105],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [85,34640,4864,256,65,1104,16448,1096,257,1042,2128,1346,34624,130,1041,69],
  [1285,33920,256,2130,65,20561,1104,257,2128,2080,1360,546,84,34048],
  [33920,256,17153,1346,65,1360,2128,1104,84,1042,130,272,1029],
  [256,33280,8448,34832,65,257,2080,546,1104,1042,272],
  [84,17,2128,17,65,17,17,130,17,272],
  [2128,1284,1314,2080,65,34048,1344,1313],
  [2161,546,1344,34048,65,35408,544],
  [2080,257,34320,17536,65],
  [257,130,544,82],
  [82,16],
  [22818]
]

private theorem ok86_5 : checkRows 5 6 rows86_5 = true := by decide +kernel
private theorem len86_5 : checkLen 5 rows86_5 = true := by decide +kernel

private def rows86_6 : List (List ℕ) := [
  [1029,356,353,304,16,65,69,1028,4145,5697,17,1042,1073,68,4656,4896,288,1041,2133,1089,1109,34129,289,546,17169,133,17713,1108,272],
  [280,304,372,16,17936,65,34848,69,832,17,832,1042,832,1073,832,68,832,1041,2082,1352,2130,2080,33824,133,130,1432,2128],
  [353,4,16,4,4,65,4,4,17,4,4,1042,4,4,288,4,4,68,2130,546,289,133,4,1089,2128,544],
  [48,16,48,48,48,65,48,17,48,69,48,48,48,288,48,48,48,48,2080,68,48,130,48,544],
  [16,356,372,1088,1029,65,17,4896,2120,4400,69,1042,288,17216,2130,546,1073,133,289,4880,2128,68,21840],
  [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
  [1072,356,372,4896,17,65,1029,1088,1362,34128,288,1042,69,133,85,4880,2128,544,1105,1028],
  [2178,1072,372,17,1352,65,2177,1029,2130,85,784,133,2080,69,2128,130,784,1041],
  [18257,356,17,34128,85,65,2130,546,288,133,1285,1088,2128,544,69,680,1314],
  [17936,17,372,1072,2130,65,2082,133,34832,2080,2128,544,130,1088,664],
  [17,356,2130,546,1072,65,288,4880,2128,544,1314,84,1360,33824],
  [0,0,0,0,0,0,0,0,0,0,0,0],
  [2120,133,1360,84,256,65,1104,16448,2213,1284,257],
  [2082,1314,2128,256,1396,65,130,1104,1396],
  [2128,544,256,18240,1313,65,680,1344],
  [2080,256,372,130,2229,65],
  [256,356,372,514,82],
  [130,82,17],
  [680,356]
]

private theorem ok86_6 : checkRows 6 7 rows86_6 = true := by decide +kernel
private theorem len86_6 : checkLen 6 rows86_6 = true := by decide +kernel

private def rows86_7 : List (List ℕ) := [
  [1029,5937,1121,1096,304,16,65,69,1028,33920,34336,4898,17,1042,1073,68,2082,4656,4896,288,544,8992,1089,130,34320,34128,2128],
  [1137,1029,304,816,16,1140,65,816,69,816,1028,17,816,1042,4656,1073,1352,68,288,33824,1041,816,816,816,2128],
  [304,1121,1029,16,1096,353,65,17456,2072,69,17,4656,1028,1042,4896,2130,544,288,33824,68,130,1362,2128,530],
  [1088,33312,16,1029,17936,136,65,546,4656,17,69,1352,4896,1042,544,2080,288,1073,2164,4882,2128,68],
  [1121,16,1088,33313,1029,546,65,1140,17,2177,2082,69,544,1042,4400,288,1028,130,85,530,1041],
  [16,34896,18192,546,1088,1029,65,17,4896,2130,544,21009,69,85,288,33824,2128,530,1314],
  [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
  [136,1352,17936,85,4896,17,65,1029,1088,2080,1285,1346,288,514,69,16450],
  [18192,1072,4896,2130,17,1285,65,1346,1029,1314,1088,130,33824,1042,84],
  [1285,2130,544,17,21552,34880,65,20561,2128,514,84,33824,1088],
  [544,2082,17,1072,22353,22353,65,514,130,288,1313,1140],
  [1314,17,84,2080,1072,514,65,1313,288,1284],
  [17,4866,2128,514,1313,130,65,288,4880],
  [0,0,0,0,0,0,0],
  [1464,17410,130,20560,1344,82],
  [1344,17153,82,34048],
  [4864,34048,512],
  [512]
]

private theorem ok86_7 : checkRows 7 8 rows86_7 = true := by decide +kernel
private theorem len86_7 : checkLen 7 rows86_7 = true := by decide +kernel

private def rows86_8 : List (List ℕ) := [
  [1029,1137,280,546,4944,304,16,65,69,1028,21024,544,8992,34337,17,1042,1073,68,21009,530,133,4896,288,1041,2128],
  [5937,546,1121,304,2178,16,136,65,2133,69,33152,2082,2177,17,2130,2080,33824,1073,133,130,34128,288,2128],
  [280,304,1029,372,16,2133,17456,65,34897,17472,69,4401,17,1028,1362,530,133,4896,1073,34881,288,68],
  [4,1121,4,16,4,544,4,65,2082,1362,2130,17,2080,530,133,1042,130,85,2128,288],
  [4145,1088,16,544,1362,34897,17200,65,2130,21281,17,530,69,4896,1314,1042,2128,1330,288],
  [1121,16,353,1088,17936,2082,2130,65,34128,17,133,1314,33824,130,2128,1042,23168],
  [16,21281,85,372,2130,1088,1029,65,17,1330,1285,2180,2128,1448,69,528],
  [1,1,1,1,1,1,1,1,1,1,1,1,1,1],
  [1072,1346,1314,514,133,4896,17,65,2128,84,1313,528,35104],
  [33152,1072,133,2080,23170,17,2128,65,1096,528,18354],
  [133,84,1072,372,17,2161,1360,65,33029,1284],
  [2080,1360,2128,17,130,528,680,65],
  [2128,1284,17,528,1072,2229,82],
  [17936,17,9745,82,33824],
  [17,1328,35104,372],
  [0,0],
  [34048]
]

private theorem ok86_8 : checkRows 8 9 rows86_8 = true := by decide +kernel
private theorem len86_8 : checkLen 8 rows86_8 = true := by decide +kernel

private def rows86_9 : List (List ℕ) := [
  [1029,21024,544,1121,353,8752,304,16,65,69,1028,530,8993,2130,33824,33921,17,1042,130,68,528,664,2128],
  [544,1029,356,353,304,352,16,17936,65,530,69,2130,2080,33824,21281,17,1314,1042,528,1073,2128],
  [1137,2178,304,832,832,16,2082,530,65,2130,2177,69,33824,1314,17,130,85,1042,2128,1330],
  [304,353,136,1029,16,530,17936,2130,65,2080,1314,85,69,17,528,1330,2128,1042],
  [1088,1121,356,16,1029,2130,85,1314,65,8752,33824,1330,17,69,2128,1285,1313],
  [48,85,16,48,48,48,2080,48,65,48,528,17,48,48,69],
  [1121,16,356,1330,1088,2177,1029,1096,65,130,17,8752,84,2213],
  [16,22353,356,2080,17936,8993,528,1313,65,17,4896,22337],
  [1,1,1,1,1,1,1,1,1,1,1],
  [84,1313,528,17936,2128,33824,2213,17,65],
  [528,1072,2128,130,2145,1284,17,82],
  [2128,1284,1072,784,82,17],
  [130,82,356,1072,17],
  [2145,9744,1328],
  [664,34]
]

private theorem ok86_9 : checkRows 9 10 rows86_9 = true := by decide +kernel
private theorem len86_9 : checkLen 9 rows86_9 = true := by decide +kernel

private def rows86_10 : List (List ℕ) := [
  [1029,5681,8273,280,372,4912,2165,304,16,65,69,1028,1314,528,8976,133,4145,2164,17,1042,85],
  [2181,1137,280,136,2082,304,2120,16,2130,65,33824,69,2180,133,130,85,1432,17,2128],
  [1362,280,1029,304,372,2120,16,18192,4449,65,85,133,69,1330,33284,1028,17,23168],
  [280,304,1121,1314,2130,16,2080,528,2177,65,1072,130,1072,69,2128,17],
  [85,2146,2130,4,16,528,4,133,4,65,1313,2145,2128,4,17],
  [2130,1088,2120,16,372,133,9744,1313,130,65,2128,84,9744],
  [1285,2120,16,133,1313,33824,1029,84,2128,65,2213,34],
  [2080,16,34096,84,372,130,2128,2145,1096,65],
  [16,1396,1396,1396,2128,1396,1396,34,82],
  [1,1,1,1,1,1,1],
  [1072,1284,82,34,372,4400],
  [33824,34,48,8976],
  [680,677,1072],
  [22816]
]

private theorem ok86_10 : checkRows 10 11 rows86_10 = true := by decide +kernel
private theorem len86_10 : checkLen 10 rows86_10 = true := by decide +kernel

private def rows86_11 : List (List ℕ) := [
  [2178,18017,1137,1362,1121,1314,4912,2130,304,16,65,69,1028,130,85,1330,1313,34,2128],
  [17472,1029,1314,2146,1352,2130,2080,33824,16,85,65,1330,69,1313,2145,34,2128],
  [17216,4944,1029,1121,85,34897,1096,16,18192,4402,65,35104,1432,34,2128,1285],
  [1137,2130,304,2080,2144,33824,16,1313,17936,1140,65,34,2128,22912],
  [304,34384,1121,17200,1313,16,2177,130,8496,34,65,22337,21808],
  [2080,1313,34128,33824,16,1029,84,34,2128,35616,65],
  [2144,1121,84,16,130,34,2128,2213,1445,82],
  [34096,2232,16,34,1088,33461,82,1029],
  [1121,16,2128,82,18192,1284,1088],
  [16,1284,1360,22305,22305],
  [1,1,1,1],
  [1072,21873],
  [1328]
]

private theorem ok86_11 : checkRows 11 12 rows86_11 = true := by decide +kernel
private theorem len86_11 : checkLen 11 rows86_11 = true := by decide +kernel

private def rows86_12 : List (List ℕ) := [
  [1029,34896,2165,356,2130,372,353,10528,85,304,16,65,69,1028,5665,2164,2128],
  [136,2146,2130,85,1121,2144,1096,304,133,16,17936,65,680,69,2128],
  [2130,1137,1029,356,1313,304,133,34,16,1140,2180,65,2128,84],
  [2080,1313,33824,304,133,34,130,16,1432,84,2128,65],
  [1285,304,133,34,1029,84,16,17216,2128,2145,82],
  [133,34,1121,130,2177,16,2128,82,4],
  [353,1088,22305,356,16,372,1029,2229],
  [130,82,48,16,48,48],
  [2128,1284,16,356,1360],
  [1121,16,353],
  [16,2145]
]

private theorem ok86_12 : checkRows 12 13 rows86_12 = true := by decide +kernel
private theorem len86_12 : checkLen 12 rows86_12 = true := by decide +kernel

private def rows86_13 : List (List ℕ) := [
  [1029,2130,85,1330,1313,34,1096,35104,130,4944,304,16,65,69,2128],
  [2080,1313,1137,34,4912,33120,4944,18225,304,1140,16,17936,65],
  [33824,34,2144,4944,1121,130,304,2177,84,16,2128,82],
  [1285,22305,35104,1029,84,22305,17456,22305,16,22912],
  [84,17200,130,1121,1029,82,2128,16,2145],
  [304,35616,82,352,2128,1029,16],
  [1088,2197,2128,22321,21296,16],
  [2128,1284,1088,35153],
  [34368,1360,32],
  [32]
]

private theorem ok86_13 : checkRows 13 14 rows86_13 = true := by decide +kernel
private theorem len86_13 : checkLen 13 rows86_13 = true := by decide +kernel

private def rows86_14 : List (List ℕ) := [
  [1029,22305,2120,2144,22305,133,372,22305,22305,1140,1285,84,16],
  [21873,1029,34097,133,130,1121,372,84,34128,82,2128],
  [1285,133,1029,84,4944,34128,82,304,2128,32],
  [1396,130,1396,82,1121,304,2128,32],
  [82,280,4242,304,2128,32,2194],
  [280,304,2128,32,677],
  [2128,32,4,4],
  [2177,1088],
  [144]
]

private theorem ok86_14 : checkRows 14 15 rows86_14 = true := by decide +kernel
private theorem len86_14 : checkLen 14 rows86_14 = true := by decide +kernel

private def rows86_15 : List (List ℕ) := [
  [1029,34384,34368,130,356,1285,84,82,32,560,2128],
  [2144,1029,84,33120,82,22816,32,353,560],
  [130,82,1137,1432,32,1121,2128,560],
  [5664,10624,32,1029,2128,353],
  [32,832,2128,2177,304],
  [2128,1284,304],
  [304,658]
]

private theorem ok86_15 : checkRows 15 16 rows86_15 = true := by decide +kernel
private theorem len86_15 : checkLen 15 rows86_15 = true := by decide +kernel

private def rows86_16 : List (List ℕ) := [
  [133,84,82,32,560,9024,2197,372,2128],
  [22816,32,33120,560,1448,2194,2128],
  [144,17472,560,4912,2128,9024],
  [680,560,2128,1426],
  [560,1137,280],
  [609]
]

private theorem ok86_16 : checkRows 16 17 rows86_16 = true := by decide +kernel
private theorem len86_16 : checkLen 16 rows86_16 = true := by decide +kernel

private def rows86_17 : List (List ℕ) := [
  [609,609,609,609,609,609,2128],
  [9024,1029,2194,34096,2128],
  [9024,1426,2128,2226],
  [2128,1284],
  [9024]
]

private theorem ok86_17 : checkRows 17 18 rows86_17 = true := by decide +kernel
private theorem len86_17 : checkLen 17 rows86_17 = true := by decide +kernel

private def rows86_18 : List (List ℕ) := [
  [1029,677,34385,34128,2128],
  [2229,1029,2128],
  [2128,1284]
]

private theorem ok86_18 : checkRows 18 19 rows86_18 = true := by decide +kernel
private theorem len86_18 : checkLen 18 rows86_18 = true := by decide +kernel

private def rows86_19 : List (List ℕ) := [
  [2226,34128,2128],
  [2128]
]

private theorem ok86_19 : checkRows 19 20 rows86_19 = true := by decide +kernel
private theorem len86_19 : checkLen 19 rows86_19 = true := by decide +kernel

private def rows86_20 : List (List ℕ) := [
  [2128]
]

private theorem ok86_20 : checkRows 20 21 rows86_20 = true := by decide +kernel
private theorem len86_20 : checkLen 20 rows86_20 = true := by decide +kernel

private theorem diameter86 : diameterAtMost 86 4 := by
  apply diameterOfSorted
  intro w x y hw hwx hxy hs
  have hmax : w ≤ 21 := by omega
  interval_cases w
  · exact checkW_full 1 rows86_1 ok86_1 len86_1 x y hwx hxy hs
  · exact checkW_full 2 rows86_2 ok86_2 len86_2 x y hwx hxy hs
  · exact checkW_full 3 rows86_3 ok86_3 len86_3 x y hwx hxy hs
  · exact checkW_full 4 rows86_4 ok86_4 len86_4 x y hwx hxy hs
  · exact checkW_full 5 rows86_5 ok86_5 len86_5 x y hwx hxy hs
  · exact checkW_full 6 rows86_6 ok86_6 len86_6 x y hwx hxy hs
  · exact checkW_full 7 rows86_7 ok86_7 len86_7 x y hwx hxy hs
  · exact checkW_full 8 rows86_8 ok86_8 len86_8 x y hwx hxy hs
  · exact checkW_full 9 rows86_9 ok86_9 len86_9 x y hwx hxy hs
  · exact checkW_full 10 rows86_10 ok86_10 len86_10 x y hwx hxy hs
  · exact checkW_full 11 rows86_11 ok86_11 len86_11 x y hwx hxy hs
  · exact checkW_full 12 rows86_12 ok86_12 len86_12 x y hwx hxy hs
  · exact checkW_full 13 rows86_13 ok86_13 len86_13 x y hwx hxy hs
  · exact checkW_full 14 rows86_14 ok86_14 len86_14 x y hwx hxy hs
  · exact checkW_full 15 rows86_15 ok86_15 len86_15 x y hwx hxy hs
  · exact checkW_full 16 rows86_16 ok86_16 len86_16 x y hwx hxy hs
  · exact checkW_full 17 rows86_17 ok86_17 len86_17 x y hwx hxy hs
  · exact checkW_full 18 rows86_18 ok86_18 len86_18 x y hwx hxy hs
  · exact checkW_full 19 rows86_19 ok86_19 len86_19 x y hwx hxy hs
  · exact checkW_full 20 rows86_20 ok86_20 len86_20 x y hwx hxy hs
  · by_cases h1 : 21 = x
    · exact eq_empty_1 _ 0 1 (by decide) (by simpa using h1)
    by_cases h2 : x = y
    · exact eq_empty_1 _ 1 2 (by decide) (by simpa using h2)
    by_cases h3 : y = 86 - 21 - x - y
    · exact eq_empty_1 _ 2 3 (by decide) (by simpa using h3)
    omega

-- Lower bound: ![1, 8, 13, 64] cannot be emptied in ≤ 3 moves.
private def canE : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, c, d => zero4 a b c d
  | k + 1, a, b, c, d =>
    zero4 a b c d ||
    (a ≤ b && canE k (2 * a) (b - a) c d) ||
    (a ≤ c && canE k (2 * a) b (c - a) d) ||
    (a ≤ d && canE k (2 * a) b c (d - a)) ||
    (b ≤ a && canE k (a - b) (2 * b) c d) ||
    (b ≤ c && canE k a (2 * b) (c - b) d) ||
    (b ≤ d && canE k a (2 * b) c (d - b)) ||
    (c ≤ a && canE k (a - c) b (2 * c) d) ||
    (c ≤ b && canE k a (b - c) (2 * c) d) ||
    (c ≤ d && canE k a b (2 * c) (d - c)) ||
    (d ≤ a && canE k (a - d) b c (2 * d)) ||
    (d ≤ b && canE k a (b - d) c (2 * d)) ||
    (d ≤ c && canE k a b (c - d) (2 * d))

private theorem hasZero_zero4 (a b c d : ℕ) (h : hasZero ![a, b, c, d]) :
    zero4 a b c d = true := by
  rcases h with ⟨i, hi⟩
  fin_cases i <;> (simp at hi; simp [zero4, hi])

private theorem canE_complete (k a b c d : ℕ) (h : canEmptyWithin k ![a, b, c, d]) :
    canE k a b c d = true := by
  induction k generalizing a b c d with
  | zero => exact hasZero_zero4 a b c d h
  | succ k ih =>
    rcases h with hz | ⟨b', ⟨i, j, hij, hle, rfl⟩, hc⟩
    · simp [canE, hasZero_zero4 a b c d hz]
    · fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
      · have h' : canEmptyWithin k ![2 * a, b - a, c, d] := by
          convert hc using 1; ext m; fin_cases m <;> rfl
        simp at hle; simp [canE, hle, ih _ _ _ _ h']
      · have h' : canEmptyWithin k ![2 * a, b, c - a, d] := by
          convert hc using 1; ext m; fin_cases m <;> rfl
        simp at hle; simp [canE, hle, ih _ _ _ _ h']
      · have h' : canEmptyWithin k ![2 * a, b, c, d - a] := by
          convert hc using 1; ext m; fin_cases m <;> rfl
        simp at hle; simp [canE, hle, ih _ _ _ _ h']
      · have h' : canEmptyWithin k ![a - b, 2 * b, c, d] := by
          convert hc using 1; ext m; fin_cases m <;> rfl
        simp at hle; simp [canE, hle, ih _ _ _ _ h']
      · have h' : canEmptyWithin k ![a, 2 * b, c - b, d] := by
          convert hc using 1; ext m; fin_cases m <;> rfl
        simp at hle; simp [canE, hle, ih _ _ _ _ h']
      · have h' : canEmptyWithin k ![a, 2 * b, c, d - b] := by
          convert hc using 1; ext m; fin_cases m <;> rfl
        simp at hle; simp [canE, hle, ih _ _ _ _ h']
      · have h' : canEmptyWithin k ![a - c, b, 2 * c, d] := by
          convert hc using 1; ext m; fin_cases m <;> rfl
        simp at hle; simp [canE, hle, ih _ _ _ _ h']
      · have h' : canEmptyWithin k ![a, b - c, 2 * c, d] := by
          convert hc using 1; ext m; fin_cases m <;> rfl
        simp at hle; simp [canE, hle, ih _ _ _ _ h']
      · have h' : canEmptyWithin k ![a, b, 2 * c, d - c] := by
          convert hc using 1; ext m; fin_cases m <;> rfl
        simp at hle; simp [canE, hle, ih _ _ _ _ h']
      · have h' : canEmptyWithin k ![a - d, b, c, 2 * d] := by
          convert hc using 1; ext m; fin_cases m <;> rfl
        simp at hle; simp [canE, hle, ih _ _ _ _ h']
      · have h' : canEmptyWithin k ![a, b - d, c, 2 * d] := by
          convert hc using 1; ext m; fin_cases m <;> rfl
        simp at hle; simp [canE, hle, ih _ _ _ _ h']
      · have h' : canEmptyWithin k ![a, b, c - d, 2 * d] := by
          convert hc using 1; ext m; fin_cases m <;> rfl
        simp at hle; simp [canE, hle, ih _ _ _ _ h']

private theorem not_canE_3 : canE 3 1 8 13 64 = false := by decide +kernel

private theorem canEmptyWithin_mono {k1 k2 : ℕ} (h : k1 ≤ k2) (a : State)
    (hc : canEmptyWithin k1 a) : canEmptyWithin k2 a := by
  induction k1 generalizing k2 a with
  | zero =>
    cases k2 with
    | zero => exact hc
    | succ k2 => exact Or.inl hc
  | succ k1 ih =>
    cases k2 with
    | zero => omega
    | succ k2 =>
      rcases hc with hz | ⟨b, hp, hc⟩
      · exact Or.inl hz
      · exact Or.inr ⟨b, hp, ih (by omega) b hc⟩

theorem OMA.solution : OMA.R_oeis_a383586_R1_H1_R1.H2 := by
  refine ⟨diameter86, ?_⟩
  intro e he hdiam
  have h3 := hdiam ![1, 8, 13, 64] (by simp [total, Fin.sum_univ_four])
  have h3' := canEmptyWithin_mono (show e ≤ 3 by omega) _ h3
  have hb := canE_complete 3 1 8 13 64 h3'
  rw [not_canE_3] at hb
  cases hb
