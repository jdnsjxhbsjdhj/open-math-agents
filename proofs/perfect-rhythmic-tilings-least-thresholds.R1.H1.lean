import OMAReductions.R_perfect_rhythmic_tilings_least_thresholds_R1

/-!
# Proof of `perfect-rhythmic-tilings-least-thresholds.R1.H1`

We prove `∀ n ≥ 43, HasPerfectRhythmicTiling 3 n` via:
1. Two explicit algebraic infinite families with growing minimum difference `≥ 2q - 1`:
   - `even_family` (`q ≥ 4`): `n = 24q - 7`, 12 affine ladders + 50 linear patches.
   - `odd_family`  (`q ≥ 4`): `n = 24q + 10`, 12 affine ladders + 50 linear patches.
2. Gluing small prefix tilings `m ∈ {1, 5, 7..23}` (with `max_diff ≤ 25`) onto the two
   families covers every `n ≥ 329` and most of `[43, 328]`.
3. A linear-time raw-`Nat` bitmask verifier certifies the 19 small tilings and the
   134 remaining finite base cases in `[43, 328]`.
-/

namespace H1Proof

open OMA.S_perfect_rhythmic_tilings_least_thresholds
open OMA.R_perfect_rhythmic_tilings_least_thresholds_R1

/-! ### Core definitions, gluing, and pigeonhole tiling constructor -/

def HasTilingBounds (n lo hi : ℕ) : Prop :=
  ∃ (a d : Fin n → ℕ),
    (∀ i, lo ≤ d i ∧ d i ≤ hi) ∧
    Function.Injective d ∧
    Pairwise (fun i j => Disjoint (progression 3 (a i) (d i)) (progression 3 (a j) (d j))) ∧
    Finset.univ.biUnion (fun i => progression 3 (a i) (d i)) = Finset.Icc 1 (3 * n)

def HasTilingMinDiff (n lo : ℕ) : Prop :=
  ∃ (a d : Fin n → ℕ),
    (∀ i, lo ≤ d i) ∧
    Function.Injective d ∧
    Pairwise (fun i j => Disjoint (progression 3 (a i) (d i)) (progression 3 (a j) (d j))) ∧
    Finset.univ.biUnion (fun i => progression 3 (a i) (d i)) = Finset.Icc 1 (3 * n)

theorem hasTiling_of_minDiff {n lo : ℕ} (hlo : 1 ≤ lo) (h : HasTilingMinDiff n lo) :
    HasPerfectRhythmicTiling 3 n := by
  obtain ⟨a, d, hbd, hinj, hdisj, hcov⟩ := h
  exact ⟨a, d, fun i => by have := hbd i; omega, hinj, hdisj, hcov⟩

theorem hasTiling_of_bounds {n lo hi : ℕ} (hlo : 1 ≤ lo) (h : HasTilingBounds n lo hi) :
    HasPerfectRhythmicTiling 3 n := by
  obtain ⟨a, d, hbd, hinj, hdisj, hcov⟩ := h
  exact ⟨a, d, fun i => by have := (hbd i).1; omega, hinj, hdisj, hcov⟩

theorem glue {m n hi lo : ℕ} (hhi : hi < lo)
    (hm : HasTilingBounds m 1 hi) (hn : HasTilingMinDiff n lo) :
    HasPerfectRhythmicTiling 3 (m + n) := by
  obtain ⟨a1, d1, hbd1, hinj1, hdisj1, hcov1⟩ := hm
  obtain ⟨a2, d2, hbd2, hinj2, hdisj2, hcov2⟩ := hn
  have hmem1 : ∀ i x, x ∈ progression 3 (a1 i) (d1 i) → 1 ≤ x ∧ x ≤ 3 * m := by
    intro i x hx
    have : x ∈ Finset.Icc 1 (3 * m) := hcov1 ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
    exact Finset.mem_Icc.mp this
  have hmem2 : ∀ j x, x ∈ progression 3 (a2 j) (d2 j) → 1 ≤ x ∧ x ≤ 3 * n := by
    intro j x hx
    have : x ∈ Finset.Icc 1 (3 * n) := hcov2 ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩
    exact Finset.mem_Icc.mp this
  let a : Fin (m + n) → ℕ := fun i =>
    if h : i.val < m then a1 ⟨i.val, h⟩ else 3 * m + a2 ⟨i.val - m, by omega⟩
  let d : Fin (m + n) → ℕ := fun i =>
    if h : i.val < m then d1 ⟨i.val, h⟩ else d2 ⟨i.val - m, by omega⟩
  have hshift : ∀ (j : Fin n) (x : ℕ),
      x ∈ progression 3 (3 * m + a2 j) (d2 j) ↔ 3 * m < x ∧ x - 3 * m ∈ progression 3 (a2 j) (d2 j) := by
    intro j x
    simp only [mem_prog]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have h1 : 1 ≤ a2 j := (hmem2 j (a2 j) (mem_prog.mpr ⟨0, by omega, by simp⟩)).1
      exact ⟨by omega, r, hr, by omega⟩
    · rintro ⟨hx, r, hr, hrx⟩
      exact ⟨r, hr, by omega⟩
  refine ⟨a, d, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < m
    · simp only [d, hi, ↓reduceDIte]; have := (hbd1 ⟨i.val, hi⟩).1; omega
    · simp only [d, hi, ↓reduceDIte]; have := hbd2 ⟨i.val - m, by omega⟩; omega
  · intro i j hij
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [d, hi, hj, ↓reduceDIte] at hij
      exact Fin.ext (by simpa using congrArg Fin.val (hinj1 hij))
    · simp only [d, hi, hj, ↓reduceDIte] at hij
      have := (hbd1 ⟨i.val, hi⟩).2; have := hbd2 ⟨j.val - m, by omega⟩; omega
    · simp only [d, hi, hj, ↓reduceDIte] at hij
      have := (hbd1 ⟨j.val, hj⟩).2; have := hbd2 ⟨i.val - m, by omega⟩; omega
    · simp only [d, hi, hj, ↓reduceDIte] at hij
      have hval := congrArg Fin.val (hinj2 hij); dsimp only at hval; exact Fin.ext (by omega)
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [a, d, hi, hj, ↓reduceDIte] at hxi hxj
      have hne : (⟨i.val, hi⟩ : Fin m) ≠ ⟨j.val, hj⟩ := fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
      exact Finset.disjoint_left.mp (hdisj1 hne) hxi hxj
    · simp only [a, d, hi, hj, ↓reduceDIte] at hxi hxj
      have := (hmem1 _ _ hxi).2; have := ((hshift _ _).mp hxj).1; omega
    · simp only [a, d, hi, hj, ↓reduceDIte] at hxi hxj
      have := (hmem1 _ _ hxj).2; have := ((hshift _ _).mp hxi).1; omega
    · simp only [a, d, hi, hj, ↓reduceDIte] at hxi hxj
      have hne : (⟨i.val - m, by omega⟩ : Fin n) ≠ ⟨j.val - m, by omega⟩ :=
        fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      exact Finset.disjoint_left.mp (hdisj2 hne) ((hshift _ _).mp hxi).2 ((hshift _ _).mp hxj).2
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hxi⟩
      by_cases hi : i.val < m
      · simp only [a, d, hi, ↓reduceDIte] at hxi
        have := hmem1 _ _ hxi; omega
      · simp only [a, d, hi, ↓reduceDIte] at hxi
        obtain ⟨hx1, hx2⟩ := (hshift _ _).mp hxi
        have := hmem2 _ _ hx2; omega
    · rintro ⟨hx1, hx2⟩
      by_cases hx : x ≤ 3 * m
      · have : x ∈ Finset.univ.biUnion (fun i => progression 3 (a1 i) (d1 i)) := by
          rw [hcov1, Finset.mem_Icc]; omega
        obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp this
        refine ⟨⟨i.val, by omega⟩, ?_⟩
        simp only [a, d, i.isLt, ↓reduceDIte]; exact hi
      · have : x - 3 * m ∈ Finset.univ.biUnion (fun j => progression 3 (a2 j) (d2 j)) := by
          rw [hcov2, Finset.mem_Icc]; omega
        obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp this
        refine ⟨⟨m + j.val, by omega⟩, ?_⟩
        have hnot : ¬ (m + j.val < m) := by omega
        simp only [a, d, hnot, ↓reduceDIte]
        have hidx : (⟨m + j.val - m, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
        rw [hidx, hshift]; exact ⟨by omega, hj⟩

theorem card_prog3 (a d : ℕ) (hd : 1 ≤ d) : (progression 3 a d).card = 3 := by
  rw [progression, Finset.card_image_of_injOn]
  · decide
  · intro x _ y _ hxy; dsimp only at hxy
    have : x * d = y * d := by omega
    exact Nat.eq_of_mul_eq_mul_right hd this

theorem hasTilingBounds_of_list (n lo hi : ℕ) (hlo : 1 ≤ lo) (tiles : List (ℕ × ℕ))
    (hlen : tiles.length = n)
    (hbd_d : ∀ t ∈ tiles, lo ≤ t.2 ∧ t.2 ≤ hi)
    (hnodup_d : (tiles.map Prod.snd).Nodup)
    (hsub : ∀ t ∈ tiles, 1 ≤ t.1 ∧ t.1 + 2 * t.2 ≤ 3 * n)
    (hcov : ∀ x, 1 ≤ x → x ≤ 3 * n → ∃ t ∈ tiles, x ∈ progression 3 t.1 t.2) :
    HasTilingBounds n lo hi := by
  let a : Fin n → ℕ := fun i => (tiles.get (i.cast hlen.symm)).1
  let d : Fin n → ℕ := fun i => (tiles.get (i.cast hlen.symm)).2
  have hmem : ∀ i : Fin n, (a i, d i) ∈ tiles := fun i => by
    simp [a, d]
  have hbd' : ∀ i, lo ≤ d i ∧ d i ≤ hi := fun i => hbd_d _ (hmem i)
  have hinj : Function.Injective d := by
    intro i j hij
    have hinjL := List.nodup_iff_injective_get.mp hnodup_d
    have hidx : (⟨i.val, by simp [hlen]⟩ : Fin (tiles.map Prod.snd).length) =
                ⟨j.val, by simp [hlen]⟩ := by
      apply hinjL
      simpa [d] using hij
    exact Fin.ext (by simpa using congrArg Fin.val hidx)
  have hcov' : Finset.univ.biUnion (fun i => progression 3 (a i) (d i)) = Finset.Icc 1 (3 * n) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hx⟩
      obtain ⟨r, hr, rfl⟩ := mem_prog.mp hx
      have := hsub _ (hmem i)
      have hle : r * d i ≤ 2 * d i := Nat.mul_le_mul_right _ (by omega)
      omega
    · rintro ⟨hx1, hx2⟩
      obtain ⟨t, ht, hxt⟩ := hcov x hx1 hx2
      obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp ht
      exact ⟨idx.cast hlen, by simpa [a, d] using hxt⟩
  have hdisj : Pairwise (fun i j => Disjoint (progression 3 (a i) (d i)) (progression 3 (a j) (d j))) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    let P : Fin n → Finset ℕ := fun k => progression 3 (a k) (d k)
    let s : Finset (Fin n) := Finset.univ.erase i
    have hunion : Finset.univ.biUnion P = P i ∪ s.biUnion P := by
      rw [← Finset.insert_erase (Finset.mem_univ i), Finset.biUnion_insert]
    have hxinter : x ∈ P i ∩ s.biUnion P := Finset.mem_inter.mpr
      ⟨hxi, Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩, hxj⟩⟩
    have hpos_inter : 1 ≤ (P i ∩ s.biUnion P).card := Finset.card_pos.mpr ⟨x, hxinter⟩
    have hcard_u : (P i ∪ s.biUnion P).card = 3 * n := by
      rw [← hunion, hcov']; simp
    have hcard_p : ∀ k, (P k).card = 3 := fun k => card_prog3 (a k) (d k) (by have := (hbd' k).1; omega)
    have hle_s : (s.biUnion P).card ≤ ∑ k ∈ s, (P k).card := Finset.card_biUnion_le
    have hsum_all : (P i).card + ∑ k ∈ s, (P k).card = 3 * n := by
      rw [Finset.add_sum_erase Finset.univ (fun k => (P k).card) (Finset.mem_univ i)]
      simp [hcard_p]; omega
    have hadd := Finset.card_union_add_card_inter (P i) (s.biUnion P)
    omega
  exact ⟨a, d, hbd', hinj, hdisj, hcov'⟩

/-! ### Piece-chain infrastructure for symbolic affine-ladder families -/

def mkLad (aTop dBot step len : ℕ) : List (ℕ × ℕ) :=
  (List.range len).map (fun k => (aTop - step * k, dBot + 2 * k))

inductive Piece where
  | lad (aTop dBot step len : ℕ)
  | pt (a d : ℕ)

def Piece.toList : Piece → List (ℕ × ℕ)
  | .lad aTop dBot step len => mkLad aTop dBot step len
  | .pt a d => [(a, d)]

def Piece.len : Piece → ℕ
  | .lad _ _ _ len => len
  | .pt _ _ => 1

def Piece.dLo : Piece → ℕ
  | .lad _ dBot _ _ => dBot
  | .pt _ d => d

def Piece.dHi : Piece → ℕ
  | .lad _ dBot _ len => dBot + 2 * (len - 1)
  | .pt _ d => d

def Piece.valid (lo n3 par : ℕ) : Piece → Prop
  | .lad aTop dBot step len =>
      1 ≤ len ∧ (step = 1 ∨ step = 3) ∧ lo ≤ dBot ∧ dBot % 2 = par ∧
      step * (len - 1) + 1 ≤ aTop ∧
      aTop + 2 * dBot + (4 - step) * (len - 1) ≤ n3
  | .pt a d =>
      lo ≤ d ∧ d % 2 = par ∧ 1 ≤ a ∧ a + 2 * d ≤ n3

def allValid (lo n3 par : ℕ) : List Piece → Prop
  | [] => True
  | p :: rest => p.valid lo n3 par ∧ allValid lo n3 par rest

theorem valid_of_allValid {lo n3 par : ℕ} {ps : List Piece} (h : allValid lo n3 par ps) :
    ∀ p ∈ ps, p.valid lo n3 par := by
  induction ps with
  | nil => intro p hp; simp at hp
  | cons q rest ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hr
    · exact h.1
    · exact ih h.2 p hr

def chainOrdered : List Piece → Prop
  | [] => True
  | [_] => True
  | p1 :: p2 :: rest => p1.dHi < p2.dLo ∧ chainOrdered (p2 :: rest)

theorem Piece.length_toList (p : Piece) : p.toList.length = p.len := by
  cases p <;> simp [Piece.toList, Piece.len, mkLad]

theorem pairwise_lt_range (n : ℕ) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    exact ⟨ih, List.pairwise_singleton _ _, fun x hx y hy => by
      simp only [List.mem_range, List.mem_singleton] at hx hy; omega⟩

theorem Piece.diffs_pairwise (p : Piece) : (p.toList.map Prod.snd).Pairwise (· < ·) := by
  cases p with
  | pt a d => simp [Piece.toList]
  | lad aTop dBot step len =>
    simp only [Piece.toList, mkLad, List.map_map, Function.comp_def]
    rw [List.pairwise_map]
    exact (pairwise_lt_range len).imp (fun {a b} h => by omega)

theorem Piece.diffs_mem (p : Piece) {lo n3 par : ℕ} (hv : p.valid lo n3 par) :
    ∀ d ∈ p.toList.map Prod.snd, p.dLo ≤ d ∧ d ≤ p.dHi ∧ d % 2 = par := by
  cases p with
  | pt a d =>
    intro x hx; simp [Piece.toList] at hx; subst hx
    simp only [Piece.dLo, Piece.dHi]; exact ⟨le_rfl, le_rfl, hv.2.1⟩
  | lad aTop dBot step len =>
    intro x hx
    simp only [Piece.toList, mkLad, List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    simp only [Piece.dLo, Piece.dHi]
    have := hv.1; have := hv.2.2.2.1
    omega

theorem Piece.tiles_bounds (p : Piece) {lo n3 par : ℕ} (hv : p.valid lo n3 par) :
    ∀ t ∈ p.toList, lo ≤ t.2 ∧ 1 ≤ t.1 ∧ t.1 + 2 * t.2 ≤ n3 := by
  cases p with
  | pt a d =>
    intro t ht; simp [Piece.toList] at ht; subst ht
    exact ⟨hv.1, hv.2.2.1, hv.2.2.2⟩
  | lad aTop dBot step len =>
    intro t ht
    simp only [Piece.toList, mkLad, List.mem_map, List.mem_range] at ht
    obtain ⟨k, hk, rfl⟩ := ht
    obtain ⟨hlen, hst, hlo, _, ha, htop⟩ := hv
    rcases hst with rfl | rfl
    · refine ⟨by omega, by omega, by omega⟩
    · refine ⟨by omega, by omega, by omega⟩

theorem chain_diffs_ok (ps : List Piece) (lo n3 par : ℕ)
    (hv : ∀ p ∈ ps, p.valid lo n3 par) (hord : chainOrdered ps) :
    ((ps.flatMap Piece.toList).map Prod.snd).Pairwise (· < ·) ∧
    (∀ d ∈ (ps.flatMap Piece.toList).map Prod.snd, d % 2 = par) ∧
    (∀ p0, ps.head? = some p0 → ∀ d ∈ (ps.flatMap Piece.toList).map Prod.snd, p0.dLo ≤ d) := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    have hvp : p.valid lo n3 par := hv p (List.mem_cons_self ..)
    have hvr : ∀ q ∈ rest, q.valid lo n3 par := fun q hq => hv q (List.mem_cons_of_mem _ hq)
    cases rest with
    | nil =>
      refine ⟨?_, ?_, ?_⟩
      · simpa using p.diffs_pairwise
      · intro d hd; simp at hd; exact (p.diffs_mem hvp d (by simpa using hd)).2.2
      · intro p0 hp0 d hd; simp at hp0; subst hp0; simp at hd
        exact (p.diffs_mem hvp d (by simpa using hd)).1
    | cons p2 rest' =>
      obtain ⟨hlt, hord'⟩ := hord
      obtain ⟨hpw_r, hpar_r, hmin_r⟩ := ih hvr hord'
      have hmin_p2 := hmin_r p2 rfl
      have hmap : ((p :: p2 :: rest').flatMap Piece.toList).map Prod.snd =
          p.toList.map Prod.snd ++ ((p2 :: rest').flatMap Piece.toList).map Prod.snd := by
        simp [List.flatMap_cons, List.map_append]
      rw [hmap]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨p.diffs_pairwise, hpw_r, fun x hx y hy => ?_⟩
        have hxhi := (p.diffs_mem hvp x hx).2.1
        have hylo := hmin_p2 y hy
        omega
      · intro d hd
        rcases List.mem_append.mp hd with h1 | h2
        · exact (p.diffs_mem hvp d h1).2.2
        · exact hpar_r d h2
      · intro p0 hp0 d hd
        simp at hp0; subst hp0
        rcases List.mem_append.mp hd with h1 | h2
        · exact (p.diffs_mem hvp d h1).1
        · have := hmin_p2 d h2
          have hp_le : p.dLo ≤ p.dHi := by cases p <;> simp [Piece.dLo, Piece.dHi]
          omega

theorem hasTilingMinDiff_of_pieces (n lo : ℕ) (hlo : 1 ≤ lo)
    (evenPs oddPs : List Piece)
    (hlen : (evenPs.map Piece.len).sum + (oddPs.map Piece.len).sum = n)
    (hv : allValid lo (3 * n) 0 evenPs ∧ allValid lo (3 * n) 1 oddPs)
    (ho0 : chainOrdered evenPs) (ho1 : chainOrdered oddPs)
    (hcov : ∀ x, 1 ≤ x → x ≤ 3 * n →
      ∃ t ∈ (evenPs ++ oddPs).flatMap Piece.toList, x ∈ progression 3 t.1 t.2) :
    HasTilingMinDiff n lo := by
  have hv1 := valid_of_allValid hv.1
  have hv2 := valid_of_allValid hv.2
  let tiles := (evenPs ++ oddPs).flatMap Piece.toList
  have hlen_flat : ∀ ps : List Piece, (ps.flatMap Piece.toList).length = (ps.map Piece.len).sum := by
    intro ps; induction ps with
    | nil => simp
    | cons p ps ih => simp [List.flatMap_cons, ih, Piece.length_toList]
  have hlen_t : tiles.length = n := by
    simp only [tiles, List.flatMap_append, List.length_append, hlen_flat]; exact hlen
  have hbd_all : ∀ t ∈ tiles, lo ≤ t.2 ∧ 1 ≤ t.1 ∧ t.1 + 2 * t.2 ≤ 3 * n := by
    intro t ht
    simp only [tiles, List.mem_flatMap, List.mem_append] at ht
    obtain ⟨p, hp | hp, htp⟩ := ht
    · exact p.tiles_bounds (hv1 p hp) t htp
    · exact p.tiles_bounds (hv2 p hp) t htp
  have hnodup : (tiles.map Prod.snd).Nodup := by
    have h0 := chain_diffs_ok evenPs lo (3 * n) 0 hv1 ho0
    have h1 := chain_diffs_ok oddPs lo (3 * n) 1 hv2 ho1
    simp only [tiles, List.flatMap_append, List.map_append, List.nodup_append]
    refine ⟨h0.1.imp (fun h => ne_of_lt h), h1.1.imp (fun h => ne_of_lt h), fun x hx y hy => ?_⟩
    have hx0 := h0.2.1 x hx; have hy1 := h1.2.1 y hy; omega
  have hb := hasTilingBounds_of_list n lo (3 * n) hlo tiles hlen_t
    (fun t ht => by have := hbd_all t ht; exact ⟨this.1, by omega⟩)
    hnodup (fun t ht => (hbd_all t ht).2) hcov
  obtain ⟨a, d, hbd, hinj, hdisj, hcov'⟩ := hb
  exact ⟨a, d, fun i => (hbd i).1, hinj, hdisj, hcov'⟩

/-! ### Strand and patch coverage lemmas -/

theorem mem_flatMap_of_getElem (ps : List Piece) (idx : ℕ) (hidx : idx < ps.length)
    (t : ℕ × ℕ) (ht : t ∈ (ps[idx]'hidx).toList) :
    t ∈ ps.flatMap Piece.toList :=
  List.mem_flatMap.mpr ⟨ps[idx]'hidx, List.getElem_mem hidx, ht⟩

theorem cov_lad_r0_dec3 (ps : List Piece) (idx : ℕ) (hidx : idx < ps.length) (x : ℕ)
    (h : match ps[idx]'hidx with
         | .lad aTop _ 3 len => 1 ≤ len ∧ 3 * (len - 1) ≤ aTop ∧
             aTop - 3 * (len - 1) ≤ x ∧ x ≤ aTop ∧ (aTop - x) % 3 = 0
         | _ => False) :
    ∃ t ∈ ps.flatMap Piece.toList, x ∈ progression 3 t.1 t.2 := by
  cases hp : ps[idx]'hidx with
  | pt _ _ => rw [hp] at h; exact False.elim h
  | lad aTop dBot step len =>
    rw [hp] at h
    cases step with
    | zero => exact False.elim h
    | succ s1 => cases s1 with
      | zero => exact False.elim h
      | succ s2 => cases s2 with
        | zero => exact False.elim h
        | succ s3 => cases s3 with
          | succ _ => exact False.elim h
          | zero =>
            obtain ⟨h1, h2, h3, h4, h5⟩ := h
            let k := (aTop - x) / 3
            refine ⟨(aTop - 3 * k, dBot + 2 * k), mem_flatMap_of_getElem ps idx hidx _ ?_, mem_prog.mpr ⟨0, by omega, by omega⟩⟩
            rw [hp]; simp only [Piece.toList, mkLad, List.mem_map, List.mem_range]
            exact ⟨k, by omega, rfl⟩

theorem cov_lad_r1_dec1 (ps : List Piece) (idx : ℕ) (hidx : idx < ps.length) (x : ℕ)
    (h : match ps[idx]'hidx with
         | .lad aTop dBot 3 len => 1 ≤ len ∧ 3 * (len - 1) ≤ aTop ∧
             aTop + dBot - (len - 1) ≤ x ∧ x ≤ aTop + dBot
         | _ => False) :
    ∃ t ∈ ps.flatMap Piece.toList, x ∈ progression 3 t.1 t.2 := by
  cases hp : ps[idx]'hidx with
  | pt _ _ => rw [hp] at h; exact False.elim h
  | lad aTop dBot step len =>
    rw [hp] at h
    cases step with
    | zero => exact False.elim h
    | succ s1 => cases s1 with
      | zero => exact False.elim h
      | succ s2 => cases s2 with
        | zero => exact False.elim h
        | succ s3 => cases s3 with
          | succ _ => exact False.elim h
          | zero =>
            obtain ⟨h1, h2, h3, h4⟩ := h
            let k := aTop + dBot - x
            refine ⟨(aTop - 3 * k, dBot + 2 * k), mem_flatMap_of_getElem ps idx hidx _ ?_, mem_prog.mpr ⟨1, by omega, by omega⟩⟩
            rw [hp]; simp only [Piece.toList, mkLad, List.mem_map, List.mem_range]
            exact ⟨k, by omega, rfl⟩

theorem cov_lad_r2_inc1 (ps : List Piece) (idx : ℕ) (hidx : idx < ps.length) (x : ℕ)
    (h : match ps[idx]'hidx with
         | .lad aTop dBot 3 len => 1 ≤ len ∧ 3 * (len - 1) ≤ aTop ∧
             aTop + 2 * dBot ≤ x ∧ x ≤ aTop + 2 * dBot + (len - 1)
         | _ => False) :
    ∃ t ∈ ps.flatMap Piece.toList, x ∈ progression 3 t.1 t.2 := by
  cases hp : ps[idx]'hidx with
  | pt _ _ => rw [hp] at h; exact False.elim h
  | lad aTop dBot step len =>
    rw [hp] at h
    cases step with
    | zero => exact False.elim h
    | succ s1 => cases s1 with
      | zero => exact False.elim h
      | succ s2 => cases s2 with
        | zero => exact False.elim h
        | succ s3 => cases s3 with
          | succ _ => exact False.elim h
          | zero =>
            obtain ⟨h1, h2, h3, h4⟩ := h
            let k := x - (aTop + 2 * dBot)
            refine ⟨(aTop - 3 * k, dBot + 2 * k), mem_flatMap_of_getElem ps idx hidx _ ?_, mem_prog.mpr ⟨2, by omega, by omega⟩⟩
            rw [hp]; simp only [Piece.toList, mkLad, List.mem_map, List.mem_range]
            exact ⟨k, by omega, rfl⟩

theorem cov_lad_r0_dec1 (ps : List Piece) (idx : ℕ) (hidx : idx < ps.length) (x : ℕ)
    (h : match ps[idx]'hidx with
         | .lad aTop _ 1 len => 1 ≤ len ∧ len - 1 ≤ aTop ∧
             aTop - (len - 1) ≤ x ∧ x ≤ aTop
         | _ => False) :
    ∃ t ∈ ps.flatMap Piece.toList, x ∈ progression 3 t.1 t.2 := by
  cases hp : ps[idx]'hidx with
  | pt _ _ => rw [hp] at h; exact False.elim h
  | lad aTop dBot step len =>
    rw [hp] at h
    cases step with
    | zero => exact False.elim h
    | succ s1 => cases s1 with
      | succ _ => exact False.elim h
      | zero =>
        obtain ⟨h1, h2, h3, h4⟩ := h
        let k := aTop - x
        refine ⟨(aTop - 1 * k, dBot + 2 * k), mem_flatMap_of_getElem ps idx hidx _ ?_, mem_prog.mpr ⟨0, by omega, by omega⟩⟩
        rw [hp]; simp only [Piece.toList, mkLad, List.mem_map, List.mem_range]
        exact ⟨k, by omega, rfl⟩

theorem cov_lad_r1_inc1 (ps : List Piece) (idx : ℕ) (hidx : idx < ps.length) (x : ℕ)
    (h : match ps[idx]'hidx with
         | .lad aTop dBot 1 len => 1 ≤ len ∧ len - 1 ≤ aTop ∧
             aTop + dBot ≤ x ∧ x ≤ aTop + dBot + (len - 1)
         | _ => False) :
    ∃ t ∈ ps.flatMap Piece.toList, x ∈ progression 3 t.1 t.2 := by
  cases hp : ps[idx]'hidx with
  | pt _ _ => rw [hp] at h; exact False.elim h
  | lad aTop dBot step len =>
    rw [hp] at h
    cases step with
    | zero => exact False.elim h
    | succ s1 => cases s1 with
      | succ _ => exact False.elim h
      | zero =>
        obtain ⟨h1, h2, h3, h4⟩ := h
        let k := x - (aTop + dBot)
        refine ⟨(aTop - 1 * k, dBot + 2 * k), mem_flatMap_of_getElem ps idx hidx _ ?_, mem_prog.mpr ⟨1, by omega, by omega⟩⟩
        rw [hp]; simp only [Piece.toList, mkLad, List.mem_map, List.mem_range]
        exact ⟨k, by omega, rfl⟩

theorem cov_lad_r2_inc3 (ps : List Piece) (idx : ℕ) (hidx : idx < ps.length) (x : ℕ)
    (h : match ps[idx]'hidx with
         | .lad aTop dBot 1 len => 1 ≤ len ∧ len - 1 ≤ aTop ∧
             aTop + 2 * dBot ≤ x ∧ x ≤ aTop + 2 * dBot + 3 * (len - 1) ∧
             (x - (aTop + 2 * dBot)) % 3 = 0
         | _ => False) :
    ∃ t ∈ ps.flatMap Piece.toList, x ∈ progression 3 t.1 t.2 := by
  cases hp : ps[idx]'hidx with
  | pt _ _ => rw [hp] at h; exact False.elim h
  | lad aTop dBot step len =>
    rw [hp] at h
    cases step with
    | zero => exact False.elim h
    | succ s1 => cases s1 with
      | succ _ => exact False.elim h
      | zero =>
        obtain ⟨h1, h2, h3, h4, h5⟩ := h
        let k := (x - (aTop + 2 * dBot)) / 3
        refine ⟨(aTop - 1 * k, dBot + 2 * k), mem_flatMap_of_getElem ps idx hidx _ ?_, mem_prog.mpr ⟨2, by omega, by omega⟩⟩
        rw [hp]; simp only [Piece.toList, mkLad, List.mem_map, List.mem_range]
        exact ⟨k, by omega, rfl⟩

theorem cov_pt (ps : List Piece) (idx : ℕ) (hidx : idx < ps.length) (x r : ℕ) (hr : r < 3)
    (h : match ps[idx]'hidx with
         | .pt a d => a + r * d = x
         | _ => False) :
    ∃ t ∈ ps.flatMap Piece.toList, x ∈ progression 3 t.1 t.2 := by
  cases hp : ps[idx]'hidx with
  | lad _ _ _ _ => rw [hp] at h; exact False.elim h
  | pt a d =>
    rw [hp] at h
    refine ⟨(a, d), mem_flatMap_of_getElem ps idx hidx _ ?_, mem_prog.mpr ⟨r, hr, h⟩⟩
    rw [hp]; simp [Piece.toList]

/-! ### Linear raw-`Nat` bitmask verifier for finite tilings -/

def nextFree (used p : Nat) : Nat → Nat
  | 0 => p
  | fuel + 1 =>
    match Nat.beq (Nat.land (Nat.shiftRight used p) 1) 0 with
    | true => p
    | false => nextFree used (Nat.add p 1) fuel

def fullMask : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.lor (fullMask k) (Nat.shiftLeft 1 (Nat.add k 1))

def checkTilesGo (n3 hi : Nat) : List Nat → Nat → Nat → Nat → Nat → Bool
  | [], used, _dused, _p, cnt =>
    match Nat.beq cnt n3 with
    | true => Nat.beq used (fullMask n3)
    | false => false
  | d :: rest, used, dused, p, cnt =>
    let a := nextFree used p n3
    match Nat.ble 1 d with
    | false => false
    | true =>
    match Nat.ble d hi with
    | false => false
    | true =>
    let a1 := Nat.add a d
    let a2 := Nat.add a1 d
    match Nat.ble a2 n3 with
    | false => false
    | true =>
    match Nat.beq (Nat.land (Nat.shiftRight dused d) 1) 0 with
    | false => false
    | true =>
    match Nat.beq (Nat.land (Nat.shiftRight used a) 1) 0 with
    | false => false
    | true =>
    match Nat.beq (Nat.land (Nat.shiftRight used a1) 1) 0 with
    | false => false
    | true =>
    match Nat.beq (Nat.land (Nat.shiftRight used a2) 1) 0 with
    | false => false
    | true =>
      let m := Nat.lor (Nat.shiftLeft 1 a) (Nat.lor (Nat.shiftLeft 1 a1) (Nat.shiftLeft 1 a2))
      checkTilesGo n3 hi rest (Nat.lor used m) (Nat.lor dused (Nat.shiftLeft 1 d))
        (Nat.add a 1) (Nat.add cnt 3)

def checkTiling3 (n hi : Nat) (ds : List Nat) : Bool :=
  checkTilesGo (Nat.mul 3 n) hi ds 0 0 1 0

def extractTiles3 (n3 : Nat) : List Nat → Nat → Nat → List (ℕ × ℕ)
  | [], _, _ => []
  | d :: rest, used, p =>
    let a := nextFree used p n3
    let a1 := Nat.add a d
    let a2 := Nat.add a1 d
    let m := Nat.lor (Nat.shiftLeft 1 a) (Nat.lor (Nat.shiftLeft 1 a1) (Nat.shiftLeft 1 a2))
    (a, d) :: extractTiles3 n3 rest (Nat.lor used m) (Nat.add a 1)

private theorem raw_add (a b : Nat) : Nat.add a b = a + b := rfl
private theorem raw_sub (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem raw_mul (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem raw_land (a b : Nat) : Nat.land a b = a &&& b := rfl
private theorem raw_lor (a b : Nat) : Nat.lor a b = a ||| b := rfl
private theorem raw_shl (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
private theorem raw_shr (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
private theorem raw_beq (a b : Nat) : Nat.beq a b = decide (a = b) := by
  cases h : Nat.beq a b
  · simp [show a ≠ b from fun heq => by subst heq; simp at h]
  · simp [Nat.eq_of_beq_eq_true h]
private theorem raw_ble (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  cases h : Nat.ble a b
  · simp [Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h)]
  · simp [Nat.ble_eq.mp h]
private theorem raw_bit0 (m k : Nat) : Nat.beq (Nat.land (Nat.shiftRight m k) 1) 0 = !m.testBit k := by
  rw [raw_beq, raw_land, raw_shr, Nat.and_one_is_mod]
  simp only [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  have : (m >>> k) % 2 < 2 := Nat.mod_lt _ (by omega)
  rcases (show (m >>> k) % 2 = 0 ∨ (m >>> k) % 2 = 1 by omega) with h | h <;> simp [h]
private theorem testBit_shl1 (k x : Nat) : (1 <<< k).testBit x = decide (x = k) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]; simp [eq_comm]
private theorem testBit_fullMask (n3 x : Nat) (hx1 : 1 ≤ x) (hx2 : x ≤ n3) :
    (fullMask n3).testBit x = true := by
  induction n3 with
  | zero => omega
  | succ k ih =>
    unfold fullMask
    rw [raw_lor, raw_shl, raw_add, Nat.testBit_or, testBit_shl1, Bool.or_eq_true, decide_eq_true_eq]
    by_cases h : x = k + 1
    · exact Or.inr h
    · exact Or.inl (ih (by omega))

theorem nextFree_ge (used p fuel : Nat) : p ≤ nextFree used p fuel := by
  induction fuel generalizing p with
  | zero => simp [nextFree]
  | succ f ih =>
    unfold nextFree
    cases h : Nat.beq (Nat.land (Nat.shiftRight used p) 1) 0
    · simp only; rw [raw_add]; have := ih (p + 1); omega
    · exact le_rfl

theorem checkTilesGo_sound (n3 hi : Nat) :
    ∀ ds used dused p cnt,
      1 ≤ p →
      checkTilesGo n3 hi ds used dused p cnt = true →
      let ts := extractTiles3 n3 ds used p
      3 * ts.length + cnt = n3 ∧
      (∀ t ∈ ts, 1 ≤ t.2 ∧ t.2 ≤ hi ∧ 1 ≤ t.1 ∧ t.1 + 2 * t.2 ≤ n3) ∧
      (∀ t ∈ ts, dused.testBit t.2 = false) ∧
      (ts.map Prod.snd).Nodup ∧
      (∀ x, 1 ≤ x → x ≤ n3 → used.testBit x = true ∨ ∃ t ∈ ts, x ∈ progression 3 t.1 t.2) := by
  intro ds
  induction ds with
  | nil =>
    intro used dused p cnt _ hck
    unfold checkTilesGo at hck
    simp only [raw_beq] at hck
    cases hcnt : decide (cnt = n3)
    · rw [hcnt] at hck; simp at hck
    · rw [hcnt] at hck
      have hc : cnt = n3 := of_decide_eq_true hcnt
      have hu : used = fullMask n3 := of_decide_eq_true hck
      refine ⟨by simp [extractTiles3, hc], by simp [extractTiles3], by simp [extractTiles3],
        by simp [extractTiles3], fun x hx1 hx2 => Or.inl (hu ▸ testBit_fullMask n3 x hx1 hx2)⟩
  | cons d rest ih =>
    intro used dused p cnt hp hck
    unfold checkTilesGo at hck; dsimp only at hck
    set a := nextFree used p n3
    have ha1 : 1 ≤ a := le_trans hp (nextFree_ge used p n3)
    simp only [raw_ble, raw_bit0, raw_add] at hck
    cases hd1 : decide (1 ≤ d) <;> rw [hd1] at hck <;> try (simp at hck)
    cases hdhi : decide (d ≤ hi) <;> rw [hdhi] at hck <;> try (simp at hck)
    cases ha2 : decide (a + d + d ≤ n3) <;> rw [ha2] at hck <;> try (simp at hck)
    cases hdu : dused.testBit d <;> rw [hdu] at hck <;> try (simp at hck)
    cases hu0 : used.testBit a <;> rw [hu0] at hck <;> try (simp at hck)
    cases hu1 : used.testBit (a + d) <;> rw [hu1] at hck <;> try (simp at hck)
    cases hu2 : used.testBit (a + d + d) <;> rw [hu2] at hck <;> try (simp at hck)
    have hd1' : 1 ≤ d := of_decide_eq_true hd1
    have hdhi' : d ≤ hi := of_decide_eq_true hdhi
    have ha2' : a + 2 * d ≤ n3 := by have := of_decide_eq_true ha2; omega
    obtain ⟨hlen, hbd, hdu_r, hnd_r, hcov_r⟩ := ih _ _ (a + 1) (cnt + 3) (by omega) hck
    have hts : extractTiles3 n3 (d :: rest) used p =
        (a, d) :: extractTiles3 n3 rest
          (Nat.lor used (Nat.lor (Nat.shiftLeft 1 a) (Nat.lor (Nat.shiftLeft 1 (a + d)) (Nat.shiftLeft 1 (a + d + d)))))
          (a + 1) := by
      simp [extractTiles3, a]
    rw [hts]
    refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨hd1', hdhi', ha1, ha2'⟩
      · exact hbd t ht
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hdu
      · have h := hdu_r t ht
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at h
        exact h.1
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd_r⟩
      intro hmem
      obtain ⟨t, ht, htd⟩ := List.mem_map.mp hmem
      simp only at htd
      have h := hdu_r t ht
      simp only [Nat.testBit_or, testBit_shl1, htd, decide_true, Bool.or_true] at h
      exact Bool.false_ne_true h.symm
    · intro x hx1 hx2
      rcases hcov_r x hx1 hx2 with hu' | ⟨t, ht, hxt⟩
      · simp only [Nat.testBit_or, testBit_shl1, Bool.or_eq_true, decide_eq_true_eq] at hu'
        rcases hu' with hux | (rfl | rfl | rfl)
        · exact Or.inl hux
        · exact Or.inr ⟨(a, d), List.mem_cons_self .., mem_prog.mpr ⟨0, by omega, by omega⟩⟩
        · exact Or.inr ⟨(a, d), List.mem_cons_self .., mem_prog.mpr ⟨1, by omega, by omega⟩⟩
        · exact Or.inr ⟨(a, d), List.mem_cons_self .., mem_prog.mpr ⟨2, by omega, by omega⟩⟩
      · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, hxt⟩

theorem hasTilingBounds_of_check3 (n hi : Nat) (ds : List Nat) (h : checkTiling3 n hi ds = true) :
    HasTilingBounds n 1 hi := by
  unfold checkTiling3 at h
  rw [raw_mul] at h
  obtain ⟨hlen, hbd, _, hnd, hcov⟩ := checkTilesGo_sound (3 * n) hi ds 0 0 1 0 le_rfl h
  apply hasTilingBounds_of_list n 1 hi le_rfl (extractTiles3 (3 * n) ds 0 1) (by omega)
    (fun t ht => ⟨(hbd t ht).1, (hbd t ht).2.1⟩) hnd
    (fun t ht => (hbd t ht).2.2)
    (fun x hx1 hx2 => by
      rcases hcov x hx1 hx2 with h0 | h1
      · simp at h0
      · exact h1)

/-! ### Infinite algebraic families (`even_family` and `odd_family`) -/

def evenEvenPieces (q : ℕ) : List Piece := [
  .pt (62 * q - 19) (2 * q),
  .pt (20 * q - 9) (2 * q + 2),
  .lad (52 * q - 15) (2 * q + 4) 1 (2 * q - 5),
  .pt (4) (6 * q - 6),
  .pt (14 * q - 1) (6 * q - 2),
  .pt (20 * q - 6) (6 * q),
  .pt (48 * q - 9) (8 * q - 4),
  .pt (14 * q - 3) (8 * q - 2),
  .pt (12 * q - 7) (8 * q),
  .lad (6 * q - 7) (8 * q + 2) 3 (2 * q - 4),
  .pt (44 * q - 12) (12 * q - 4),
  .pt (24 * q - 7) (12 * q - 2),
  .lad (20 * q - 12) (12 * q + 2) 3 (2 * q - 5),
  .pt (30 * q - 5) (16 * q - 8),
  .pt (40 * q - 9) (16 * q - 6),
  .pt (20 * q - 11) (16 * q),
  .lad (20 * q - 14) (16 * q + 2) 3 (2 * q - 5),
  .pt (26 * q - 4) (20 * q - 8),
  .pt (22 * q - 6) (20 * q - 6),
  .pt (12 * q - 5) (20 * q - 4),
  .pt (6 * q - 5) (20 * q - 2),
  .lad (6 * q - 8) (20 * q) 3 (2 * q - 4),
  .pt (6 * q + 2) (24 * q - 8),
  .pt (6 * q - 4) (24 * q - 4),
  .pt (6 * q + 6) (28 * q - 14),
  .pt (14 * q + 2) (28 * q - 12),
  .pt (12 * q - 6) (28 * q - 6),
  .lad (12 * q - 9) (28 * q - 4) 3 (2 * q - 5),
  .pt (6 * q + 4) (32 * q - 12),
  .pt (2) (32 * q - 10),
  .lad (6 * q - 6) (32 * q - 6) 3 (2 * q - 4),
  .pt (6) (36 * q - 14)
]

def evenOddPieces (q : ℕ) : List Piece := [
  .pt (48 * q - 10) (2 * q - 1),
  .pt (52 * q - 14) (2 * q + 1),
  .lad (62 * q - 26) (2 * q + 5) 3 (2 * q - 5),
  .pt (56 * q - 11) (6 * q - 5),
  .pt (3) (6 * q - 3),
  .pt (36 * q - 10) (6 * q - 1),
  .pt (44 * q - 11) (6 * q + 1),
  .pt (46 * q - 10) (8 * q - 5),
  .pt (12 * q - 4) (8 * q - 1),
  .pt (14 * q + 1) (10 * q - 5),
  .pt (46 * q - 11) (10 * q - 3),
  .lad (12 * q - 11) (10 * q + 3) 3 (2 * q - 5),
  .pt (5) (14 * q - 5),
  .pt (6 * q - 1) (14 * q - 3),
  .lad (28 * q - 8) (14 * q + 1) 1 (2 * q - 5),
  .pt (26 * q - 3) (18 * q - 7),
  .pt (14 * q - 2) (18 * q - 5),
  .pt (6 * q - 3) (18 * q - 3),
  .pt (20 * q - 8) (18 * q - 1),
  .lad (12 * q - 10) (18 * q + 1) 3 (2 * q - 5),
  .pt (6 * q + 5) (22 * q - 9),
  .pt (1) (22 * q - 5),
  .pt (20 * q - 10) (22 * q - 3),
  .lad (20 * q - 13) (22 * q - 1) 3 (2 * q - 5),
  .pt (12 * q - 2) (26 * q - 9),
  .pt (14 * q - 4) (26 * q - 7),
  .pt (6 * q + 3) (28 * q - 13),
  .pt (14 * q + 3) (28 * q - 11),
  .pt (12 * q - 1) (28 * q - 9),
  .pt (6 * q + 1) (32 * q - 11)
]

def evenPieces (q : ℕ) : List Piece := evenEvenPieces q ++ evenOddPieces q

set_option maxHeartbeats 800000 in
theorem even_family (q : ℕ) (hq : 4 ≤ q) :
    HasTilingMinDiff (24 * q - 7) (2 * q - 1) := by
  apply hasTilingMinDiff_of_pieces (24 * q - 7) (2 * q - 1) (by omega) (evenEvenPieces q) (evenOddPieces q)
  · dsimp only [evenEvenPieces, evenOddPieces, List.map, List.sum, List.foldr, Piece.len]; omega
  · exact ⟨by dsimp only [evenEvenPieces, allValid, Piece.valid]; repeat (first | trivial | exact Or.inl rfl | exact Or.inr rfl | refine ⟨?_, ?_⟩ | omega),
           by dsimp only [evenOddPieces, allValid, Piece.valid]; repeat (first | trivial | exact Or.inl rfl | exact Or.inr rfl | refine ⟨?_, ?_⟩ | omega)⟩
  · dsimp only [evenEvenPieces, Piece.dLo, Piece.dHi, chainOrdered]; repeat (first | trivial | refine ⟨?_, ?_⟩ | omega)
  · dsimp only [evenOddPieces, Piece.dLo, Piece.dHi, chainOrdered]; repeat (first | trivial | refine ⟨?_, ?_⟩ | omega)
  · intro x hx1 hx2
    change ∃ t ∈ (evenPieces q).flatMap Piece.toList, x ∈ progression 3 t.1 t.2
    by_cases hcut : x ≤ 40 * q - 9
    · by_cases hcut : x ≤ 26 * q - 3
      · by_cases hcut : x ≤ 20 * q - 12
        · by_cases hcut : x ≤ 12 * q - 9
          · by_cases hcut : x ≤ 6 * q - 6
            · by_cases hcut : x ≤ 6
              · have hg : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 53 (by show 53 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 29 (by show 29 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 36 (by show 36 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 3 (by show 3 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 44 (by show 44 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 31 (by show 31 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · have hr3 : (x - (7)) % 3 = 0 ∨ (x - (7)) % 3 = 1 ∨ (x - (7)) % 3 = 2 := by omega
                rcases hr3 with hr3 | hr3 | hr3
                · exact cov_lad_r0_dec3 (evenPieces q) 21 (by show 21 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
                · exact cov_lad_r0_dec3 (evenPieces q) 9 (by show 9 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
                · exact cov_lad_r0_dec3 (evenPieces q) 30 (by show 30 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
            · by_cases hcut : x ≤ 6 * q + 6
              · have hg : x = 6 * q - 5 ∨ x = 6 * q - 4 ∨ x = 6 * q - 3 ∨ x = 6 * q - 2 ∨ x = 6 * q - 1 ∨ x = 6 * q ∨ x = 6 * q + 1 ∨ x = 6 * q + 2 ∨ x = 6 * q + 3 ∨ x = 6 * q + 4 ∨ x = 6 * q + 5 ∨ x = 6 * q + 6 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 20 (by show 20 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 23 (by show 23 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 49 (by show 49 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 3 (by show 3 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 45 (by show 45 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 36 (by show 36 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 61 (by show 61 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 22 (by show 22 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 58 (by show 58 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 28 (by show 28 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 52 (by show 52 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 24 (by show 24 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · have hr3 : (x - (6 * q + 7)) % 3 = 0 ∨ (x - (6 * q + 7)) % 3 = 1 ∨ (x - (6 * q + 7)) % 3 = 2 := by omega
                rcases hr3 with hr3 | hr3 | hr3
                · exact cov_lad_r0_dec3 (evenPieces q) 43 (by show 43 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
                · exact cov_lad_r0_dec3 (evenPieces q) 51 (by show 51 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
                · exact cov_lad_r0_dec3 (evenPieces q) 27 (by show 27 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
          · by_cases hcut : x ≤ 14 * q - 5
            · by_cases hcut : x ≤ 12 * q - 1
              · have hg : x = 12 * q - 8 ∨ x = 12 * q - 7 ∨ x = 12 * q - 6 ∨ x = 12 * q - 5 ∨ x = 12 * q - 4 ∨ x = 12 * q - 3 ∨ x = 12 * q - 2 ∨ x = 12 * q - 1 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 3 (by show 3 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 8 (by show 8 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 26 (by show 26 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 19 (by show 19 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 40 (by show 40 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 36 (by show 36 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 56 (by show 56 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 60 (by show 60 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_lad_r1_dec1 (evenPieces q) 9 (by show 9 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
            · by_cases hcut : x ≤ 14 * q + 3
              · have hg : x = 14 * q - 4 ∨ x = 14 * q - 3 ∨ x = 14 * q - 2 ∨ x = 14 * q - 1 ∨ x = 14 * q ∨ x = 14 * q + 1 ∨ x = 14 * q + 2 ∨ x = 14 * q + 3 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 57 (by show 57 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 7 (by show 7 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 48 (by show 48 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 4 (by show 4 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 44 (by show 44 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 41 (by show 41 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 25 (by show 25 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 59 (by show 59 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · have hr3 : (x - (14 * q + 4)) % 3 = 0 ∨ (x - (14 * q + 4)) % 3 = 1 ∨ (x - (14 * q + 4)) % 3 = 2 := by omega
                rcases hr3 with hr3 | hr3 | hr3
                · exact cov_lad_r0_dec3 (evenPieces q) 16 (by show 16 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
                · exact cov_lad_r0_dec3 (evenPieces q) 55 (by show 55 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
                · exact cov_lad_r0_dec3 (evenPieces q) 12 (by show 12 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
        · by_cases hcut : x ≤ 24 * q - 8
          · by_cases hcut : x ≤ 22 * q - 8
            · by_cases hcut : x ≤ 20 * q - 3
              · have hg : x = 20 * q - 11 ∨ x = 20 * q - 10 ∨ x = 20 * q - 9 ∨ x = 20 * q - 8 ∨ x = 20 * q - 7 ∨ x = 20 * q - 6 ∨ x = 20 * q - 5 ∨ x = 20 * q - 4 ∨ x = 20 * q - 3 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 15 (by show 15 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 54 (by show 54 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 1 (by show 1 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 50 (by show 50 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 8 (by show 8 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 5 (by show 5 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 40 (by show 40 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 45 (by show 45 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 4 (by show 4 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_lad_r1_dec1 (evenPieces q) 43 (by show 43 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
            · by_cases hcut : x ≤ 22 * q - 4
              · have hg : x = 22 * q - 7 ∨ x = 22 * q - 6 ∨ x = 22 * q - 5 ∨ x = 22 * q - 4 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 1 (by show 1 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 18 (by show 18 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 7 (by show 7 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 53 (by show 53 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_lad_r2_inc1 (evenPieces q) 9 (by show 9 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
          · by_cases hcut : x ≤ 26 * q - 8
            · by_cases hcut : x ≤ 24 * q - 4
              · have hg : x = 24 * q - 7 ∨ x = 24 * q - 6 ∨ x = 24 * q - 5 ∨ x = 24 * q - 4 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 11 (by show 11 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 49 (by show 49 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 1 (by show 1 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 41 (by show 41 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_lad_r1_dec1 (evenPieces q) 21 (by show 21 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
            · have hg : x = 26 * q - 7 ∨ x = 26 * q - 6 ∨ x = 26 * q - 5 ∨ x = 26 * q - 4 ∨ x = 26 * q - 3 := by omega
              rcases hg with rfl | rfl | rfl | rfl | rfl
              · exact cov_pt (evenPieces q) 20 (by show 20 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_pt (evenPieces q) 5 (by show 5 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_pt (evenPieces q) 4 (by show 4 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_pt (evenPieces q) 17 (by show 17 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_pt (evenPieces q) 47 (by show 47 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
      · by_cases hcut : x ≤ 34 * q - 11
        · by_cases hcut : x ≤ 30 * q - 5
          · by_cases hcut : x ≤ 28 * q - 4
            · by_cases hcut : x ≤ 28 * q - 8
              · exact cov_lad_r0_dec1 (evenPieces q) 46 (by show 46 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
              · have hg : x = 28 * q - 7 ∨ x = 28 * q - 6 ∨ x = 28 * q - 5 ∨ x = 28 * q - 4 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 8 (by show 8 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 40 (by show 40 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 44 (by show 44 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 52 (by show 52 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
            · by_cases hcut : x ≤ 30 * q - 9
              · exact cov_lad_r1_dec1 (evenPieces q) 51 (by show 51 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
              · have hg : x = 30 * q - 8 ∨ x = 30 * q - 7 ∨ x = 30 * q - 6 ∨ x = 30 * q - 5 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 23 (by show 23 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 7 (by show 7 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 22 (by show 22 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 13 (by show 13 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
          · by_cases hcut : x ≤ 32 * q - 6
            · by_cases hcut : x ≤ 32 * q - 10
              · exact cov_lad_r1_dec1 (evenPieces q) 12 (by show 12 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
              · have hg : x = 32 * q - 9 ∨ x = 32 * q - 8 ∨ x = 32 * q - 7 ∨ x = 32 * q - 6 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 19 (by show 19 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 29 (by show 29 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 48 (by show 48 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 5 (by show 5 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
            · exact cov_lad_r2_inc1 (evenPieces q) 43 (by show 43 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
        · by_cases hcut : x ≤ 38 * q - 12
          · by_cases hcut : x ≤ 36 * q - 12
            · by_cases hcut : x ≤ 34 * q - 7
              · have hg : x = 34 * q - 10 ∨ x = 34 * q - 9 ∨ x = 34 * q - 8 ∨ x = 34 * q - 7 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 58 (by show 58 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 41 (by show 41 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 24 (by show 24 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 45 (by show 45 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_lad_r1_dec1 (evenPieces q) 16 (by show 16 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
            · by_cases hcut : x ≤ 36 * q - 8
              · have hg : x = 36 * q - 11 ∨ x = 36 * q - 10 ∨ x = 36 * q - 9 ∨ x = 36 * q - 8 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 15 (by show 15 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 37 (by show 37 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 11 (by show 11 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 31 (by show 31 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_lad_r1_dec1 (evenPieces q) 30 (by show 30 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
          · by_cases hcut : x ≤ 40 * q - 13
            · by_cases hcut : x ≤ 38 * q - 8
              · have hg : x = 38 * q - 11 ∨ x = 38 * q - 10 ∨ x = 38 * q - 9 ∨ x = 38 * q - 8 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 56 (by show 56 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 61 (by show 61 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 50 (by show 50 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 28 (by show 28 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_lad_r1_dec1 (evenPieces q) 27 (by show 27 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
            · have hg : x = 40 * q - 12 ∨ x = 40 * q - 11 ∨ x = 40 * q - 10 ∨ x = 40 * q - 9 := by omega
              rcases hg with rfl | rfl | rfl | rfl
              · exact cov_pt (evenPieces q) 26 (by show 26 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_pt (evenPieces q) 57 (by show 57 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_pt (evenPieces q) 60 (by show 60 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_pt (evenPieces q) 14 (by show 14 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
    · by_cases hcut : x ≤ 54 * q - 12
      · by_cases hcut : x ≤ 48 * q - 13
        · by_cases hcut : x ≤ 44 * q - 9
          · by_cases hcut : x ≤ 42 * q - 8
            · by_cases hcut : x ≤ 42 * q - 14
              · exact cov_lad_r1_dec1 (evenPieces q) 55 (by show 55 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
              · have hg : x = 42 * q - 13 ∨ x = 42 * q - 12 ∨ x = 42 * q - 11 ∨ x = 42 * q - 10 ∨ x = 42 * q - 9 ∨ x = 42 * q - 8 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 54 (by show 54 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 18 (by show 18 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 37 (by show 37 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 25 (by show 25 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 49 (by show 49 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 59 (by show 59 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
            · by_cases hcut : x ≤ 44 * q - 13
              · exact cov_lad_r1_inc1 (evenPieces q) 46 (by show 46 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
              · have hg : x = 44 * q - 12 ∨ x = 44 * q - 11 ∨ x = 44 * q - 10 ∨ x = 44 * q - 9 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 10 (by show 10 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 38 (by show 38 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 47 (by show 47 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 53 (by show 53 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
          · by_cases hcut : x ≤ 46 * q - 9
            · by_cases hcut : x ≤ 46 * q - 14
              · exact cov_lad_r2_inc1 (evenPieces q) 12 (by show 12 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
              · have hg : x = 46 * q - 13 ∨ x = 46 * q - 12 ∨ x = 46 * q - 11 ∨ x = 46 * q - 10 ∨ x = 46 * q - 9 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 13 (by show 13 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 17 (by show 17 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 42 (by show 42 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 39 (by show 39 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 20 (by show 20 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
            · exact cov_lad_r2_inc1 (evenPieces q) 21 (by show 21 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
        · by_cases hcut : x ≤ 52 * q - 15
          · by_cases hcut : x ≤ 50 * q - 14
            · by_cases hcut : x ≤ 48 * q - 9
              · have hg : x = 48 * q - 12 ∨ x = 48 * q - 11 ∨ x = 48 * q - 10 ∨ x = 48 * q - 9 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 37 (by show 37 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 11 (by show 11 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 32 (by show 32 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 6 (by show 6 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_lad_r2_inc1 (evenPieces q) 51 (by show 51 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
            · by_cases hcut : x ≤ 50 * q - 10
              · have hg : x = 50 * q - 13 ∨ x = 50 * q - 12 ∨ x = 50 * q - 11 ∨ x = 50 * q - 10 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 52 (by show 52 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 48 (by show 48 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 32 (by show 32 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 38 (by show 38 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_lad_r0_dec1 (evenPieces q) 2 (by show 2 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
          · by_cases hcut : x ≤ 54 * q - 16
            · by_cases hcut : x ≤ 52 * q - 11
              · have hg : x = 52 * q - 14 ∨ x = 52 * q - 13 ∨ x = 52 * q - 12 ∨ x = 52 * q - 11 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 33 (by show 33 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 19 (by show 19 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 32 (by show 32 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 15 (by show 15 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_lad_r2_inc1 (evenPieces q) 16 (by show 16 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
            · have hg : x = 54 * q - 15 ∨ x = 54 * q - 14 ∨ x = 54 * q - 13 ∨ x = 54 * q - 12 := by omega
              rcases hg with rfl | rfl | rfl | rfl
              · exact cov_pt (evenPieces q) 39 (by show 39 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_pt (evenPieces q) 22 (by show 22 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_pt (evenPieces q) 33 (by show 33 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_pt (evenPieces q) 23 (by show 23 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
      · by_cases hcut : x ≤ 66 * q - 21
        · by_cases hcut : x ≤ 62 * q - 16
          · by_cases hcut : x ≤ 56 * q - 9
            · by_cases hcut : x ≤ 56 * q - 17
              · exact cov_lad_r1_inc1 (evenPieces q) 2 (by show 2 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
              · have hg : x = 56 * q - 16 ∨ x = 56 * q - 15 ∨ x = 56 * q - 14 ∨ x = 56 * q - 13 ∨ x = 56 * q - 12 ∨ x = 56 * q - 11 ∨ x = 56 * q - 10 ∨ x = 56 * q - 9 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 10 (by show 10 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 14 (by show 14 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 42 (by show 42 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 6 (by show 6 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 33 (by show 33 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 35 (by show 35 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 50 (by show 50 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 38 (by show 38 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
            · by_cases hcut : x ≤ 62 * q - 24
              · have hr3 : (x - (56 * q - 8)) % 3 = 0 ∨ (x - (56 * q - 8)) % 3 = 1 ∨ (x - (56 * q - 8)) % 3 = 2 := by omega
                rcases hr3 with hr3 | hr3 | hr3
                · exact cov_lad_r0_dec3 (evenPieces q) 34 (by show 34 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
                · exact cov_lad_r2_inc3 (evenPieces q) 2 (by show 2 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
                · exact cov_lad_r2_inc3 (evenPieces q) 46 (by show 46 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
              · have hg : x = 62 * q - 23 ∨ x = 62 * q - 22 ∨ x = 62 * q - 21 ∨ x = 62 * q - 20 ∨ x = 62 * q - 19 ∨ x = 62 * q - 18 ∨ x = 62 * q - 17 ∨ x = 62 * q - 16 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 58 (by show 58 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 24 (by show 24 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 13 (by show 13 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 39 (by show 39 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 0 (by show 0 < 62; decide) _ 0 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 18 (by show 18 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 47 (by show 47 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 35 (by show 35 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
          · by_cases hcut : x ≤ 64 * q - 16
            · by_cases hcut : x ≤ 64 * q - 21
              · exact cov_lad_r1_dec1 (evenPieces q) 34 (by show 34 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
              · have hg : x = 64 * q - 20 ∨ x = 64 * q - 19 ∨ x = 64 * q - 18 ∨ x = 64 * q - 17 ∨ x = 64 * q - 16 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 56 (by show 56 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 0 (by show 0 < 62; decide) _ 1 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 29 (by show 29 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 6 (by show 6 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 54 (by show 54 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
            · exact cov_lad_r2_inc1 (evenPieces q) 55 (by show 55 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
        · by_cases hcut : x ≤ 70 * q - 23
          · by_cases hcut : x ≤ 68 * q - 22
            · by_cases hcut : x ≤ 66 * q - 17
              · have hg : x = 66 * q - 20 ∨ x = 66 * q - 19 ∨ x = 66 * q - 18 ∨ x = 66 * q - 17 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 17 (by show 17 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 0 (by show 0 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 57 (by show 57 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 42 (by show 42 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_lad_r2_inc1 (evenPieces q) 34 (by show 34 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
            · by_cases hcut : x ≤ 68 * q - 18
              · have hg : x = 68 * q - 21 ∨ x = 68 * q - 20 ∨ x = 68 * q - 19 ∨ x = 68 * q - 18 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 35 (by show 35 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 10 (by show 10 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 60 (by show 60 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 26 (by show 26 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_lad_r2_inc1 (evenPieces q) 27 (by show 27 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
          · by_cases hcut : x ≤ 72 * q - 23
            · by_cases hcut : x ≤ 70 * q - 19
              · have hg : x = 70 * q - 22 ∨ x = 70 * q - 21 ∨ x = 70 * q - 20 ∨ x = 70 * q - 19 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (evenPieces q) 25 (by show 25 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 61 (by show 61 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 28 (by show 28 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
                · exact cov_pt (evenPieces q) 59 (by show 59 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_lad_r2_inc1 (evenPieces q) 30 (by show 30 < 62; decide) x (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
            · have hg : x = 72 * q - 22 ∨ x = 72 * q - 21 := by omega
              rcases hg with rfl | rfl
              · exact cov_pt (evenPieces q) 31 (by show 31 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)
              · exact cov_pt (evenPieces q) 14 (by show 14 < 62; decide) _ 2 (by decide) (by dsimp [evenPieces, evenEvenPieces, evenOddPieces]; omega)

def oddEvenPieces (q : ℕ) : List Piece := [
  .pt (48 * q + 21) (2 * q),
  .pt (48 * q + 20) (2 * q + 2),
  .lad (52 * q + 20) (2 * q + 6) 1 (2 * q - 4),
  .pt (5) (6 * q - 2),
  .pt (50 * q + 24) (6 * q),
  .pt (56 * q + 25) (6 * q + 2),
  .pt (30 * q + 10) (6 * q + 4),
  .pt (44 * q + 17) (6 * q + 6),
  .pt (14 * q + 7) (8 * q + 2),
  .pt (40 * q + 15) (8 * q + 4),
  .pt (6 * q - 2) (8 * q + 6),
  .lad (6 * q - 5) (8 * q + 8) 3 (2 * q - 3),
  .pt (4) (12 * q + 2),
  .pt (1) (12 * q + 4),
  .pt (44 * q + 16) (12 * q + 6),
  .lad (20 * q) (12 * q + 10) 3 (2 * q - 3),
  .pt (30 * q + 13) (16 * q + 6),
  .pt (20 * q + 7) (16 * q + 8),
  .lad (20 * q + 1) (16 * q + 12) 3 (2 * q - 3),
  .pt (14 * q + 10) (20 * q + 6),
  .pt (24 * q + 10) (20 * q + 8),
  .pt (6 * q - 4) (20 * q + 12),
  .lad (6 * q - 7) (20 * q + 14) 3 (2 * q - 4),
  .pt (14 * q + 8) (24 * q + 6),
  .pt (22 * q + 7) (24 * q + 10),
  .pt (6 * q) (24 * q + 12),
  .pt (6 * q + 2) (28 * q + 10),
  .lad (12 * q - 2) (28 * q + 16) 3 (2 * q - 3),
  .pt (6 * q - 1) (32 * q + 16)
]

def oddOddPieces (q : ℕ) : List Piece := [
  .pt (44 * q + 19) (2 * q - 1),
  .pt (66 * q + 26) (2 * q + 1),
  .pt (52 * q + 22) (2 * q + 3),
  .lad (62 * q + 19) (2 * q + 5) 3 (2 * q - 3),
  .pt (2) (6 * q - 1),
  .pt (20 * q + 9) (6 * q + 1),
  .pt (14 * q + 5) (6 * q + 3),
  .pt (56 * q + 26) (8 * q + 1),
  .pt (54 * q + 23) (8 * q + 3),
  .pt (12 * q - 1) (8 * q + 5),
  .pt (20 * q + 3) (8 * q + 7),
  .pt (12 * q + 3) (10 * q + 5),
  .lad (12 * q - 3) (10 * q + 9) 3 (2 * q - 3),
  .pt (6) (14 * q + 3),
  .pt (34 * q + 13) (14 * q + 5),
  .pt (12 * q + 2) (14 * q + 7),
  .pt (6 * q - 3) (14 * q + 9),
  .lad (28 * q + 8) (14 * q + 11) 1 (2 * q - 3),
  .pt (6 * q + 6) (18 * q + 5),
  .pt (32 * q + 12) (18 * q + 7),
  .pt (20 * q + 5) (18 * q + 11),
  .lad (12 * q - 4) (18 * q + 13) 3 (2 * q - 3),
  .pt (28 * q + 11) (22 * q + 9),
  .pt (20 * q + 2) (22 * q + 13),
  .lad (20 * q - 1) (22 * q + 15) 3 (2 * q - 4),
  .pt (14 * q + 11) (26 * q + 7),
  .pt (14 * q + 6) (26 * q + 11),
  .pt (6 * q + 7) (28 * q + 7),
  .pt (6 * q + 5) (30 * q + 11),
  .pt (12 * q + 4) (30 * q + 13),
  .pt (3) (32 * q + 11),
  .pt (6 * q + 4) (32 * q + 13),
  .lad (6 * q - 6) (32 * q + 19) 3 (2 * q - 4)
]

def oddPieces (q : ℕ) : List Piece := oddEvenPieces q ++ oddOddPieces q

set_option maxHeartbeats 800000 in
theorem odd_family (q : ℕ) (hq : 4 ≤ q) :
    HasTilingMinDiff (24 * q + 10) (2 * q - 1) := by
  apply hasTilingMinDiff_of_pieces (24 * q + 10) (2 * q - 1) (by omega) (oddEvenPieces q) (oddOddPieces q)
  · dsimp only [oddEvenPieces, oddOddPieces, List.map, List.sum, List.foldr, Piece.len]; omega
  · exact ⟨by dsimp only [oddEvenPieces, allValid, Piece.valid]; repeat (first | trivial | exact Or.inl rfl | exact Or.inr rfl | refine ⟨?_, ?_⟩ | omega),
           by dsimp only [oddOddPieces, allValid, Piece.valid]; repeat (first | trivial | exact Or.inl rfl | exact Or.inr rfl | refine ⟨?_, ?_⟩ | omega)⟩
  · dsimp only [oddEvenPieces, Piece.dLo, Piece.dHi, chainOrdered]; repeat (first | trivial | refine ⟨?_, ?_⟩ | omega)
  · dsimp only [oddOddPieces, Piece.dLo, Piece.dHi, chainOrdered]; repeat (first | trivial | refine ⟨?_, ?_⟩ | omega)
  · intro x hx1 hx2
    change ∃ t ∈ (oddPieces q).flatMap Piece.toList, x ∈ progression 3 t.1 t.2
    by_cases hcut : x ≤ 40 * q + 18
    · by_cases hcut : x ≤ 26 * q + 11
      · by_cases hcut : x ≤ 20 * q + 1
        · by_cases hcut : x ≤ 12 * q - 2
          · by_cases hcut : x ≤ 6 * q - 5
            · by_cases hcut : x ≤ 6
              · have hg : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 13 (by show 13 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 33 (by show 33 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 59 (by show 59 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 12 (by show 12 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 3 (by show 3 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 42 (by show 42 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · have hr3 : (x - (7)) % 3 = 0 ∨ (x - (7)) % 3 = 1 ∨ (x - (7)) % 3 = 2 := by omega
                rcases hr3 with hr3 | hr3 | hr3
                · exact cov_lad_r0_dec3 (oddPieces q) 11 (by show 11 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
                · exact cov_lad_r0_dec3 (oddPieces q) 22 (by show 22 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
                · exact cov_lad_r0_dec3 (oddPieces q) 61 (by show 61 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
            · by_cases hcut : x ≤ 6 * q + 7
              · have hg : x = 6 * q - 4 ∨ x = 6 * q - 3 ∨ x = 6 * q - 2 ∨ x = 6 * q - 1 ∨ x = 6 * q ∨ x = 6 * q + 1 ∨ x = 6 * q + 2 ∨ x = 6 * q + 3 ∨ x = 6 * q + 4 ∨ x = 6 * q + 5 ∨ x = 6 * q + 6 ∨ x = 6 * q + 7 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 21 (by show 21 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 45 (by show 45 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 10 (by show 10 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 28 (by show 28 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 25 (by show 25 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 33 (by show 33 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 26 (by show 26 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 3 (by show 3 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 60 (by show 60 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 57 (by show 57 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 47 (by show 47 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 56 (by show 56 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · have hr3 : (x - (6 * q + 8)) % 3 = 0 ∨ (x - (6 * q + 8)) % 3 = 1 ∨ (x - (6 * q + 8)) % 3 = 2 := by omega
                rcases hr3 with hr3 | hr3 | hr3
                · exact cov_lad_r0_dec3 (oddPieces q) 50 (by show 50 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
                · exact cov_lad_r0_dec3 (oddPieces q) 41 (by show 41 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
                · exact cov_lad_r0_dec3 (oddPieces q) 27 (by show 27 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
          · by_cases hcut : x ≤ 14 * q + 3
            · by_cases hcut : x ≤ 12 * q + 6
              · have hg : x = 12 * q - 1 ∨ x = 12 * q ∨ x = 12 * q + 1 ∨ x = 12 * q + 2 ∨ x = 12 * q + 3 ∨ x = 12 * q + 4 ∨ x = 12 * q + 5 ∨ x = 12 * q + 6 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 38 (by show 38 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 33 (by show 33 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 3 (by show 3 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 44 (by show 44 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 40 (by show 40 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 58 (by show 58 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 13 (by show 13 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 12 (by show 12 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_lad_r1_dec1 (oddPieces q) 11 (by show 11 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
            · by_cases hcut : x ≤ 14 * q + 11
              · have hg : x = 14 * q + 4 ∨ x = 14 * q + 5 ∨ x = 14 * q + 6 ∨ x = 14 * q + 7 ∨ x = 14 * q + 8 ∨ x = 14 * q + 9 ∨ x = 14 * q + 10 ∨ x = 14 * q + 11 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 10 (by show 10 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 35 (by show 35 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 55 (by show 55 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 8 (by show 8 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 23 (by show 23 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 42 (by show 42 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 19 (by show 19 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 54 (by show 54 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · have hr3 : (x - (14 * q + 12)) % 3 = 0 ∨ (x - (14 * q + 12)) % 3 = 1 ∨ (x - (14 * q + 12)) % 3 = 2 := by omega
                rcases hr3 with hr3 | hr3 | hr3
                · exact cov_lad_r0_dec3 (oddPieces q) 15 (by show 15 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
                · exact cov_lad_r0_dec3 (oddPieces q) 18 (by show 18 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
                · exact cov_lad_r0_dec3 (oddPieces q) 53 (by show 53 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
        · by_cases hcut : x ≤ 24 * q + 7
          · by_cases hcut : x ≤ 22 * q + 6
            · by_cases hcut : x ≤ 20 * q + 9
              · have hg : x = 20 * q + 2 ∨ x = 20 * q + 3 ∨ x = 20 * q + 4 ∨ x = 20 * q + 5 ∨ x = 20 * q + 6 ∨ x = 20 * q + 7 ∨ x = 20 * q + 8 ∨ x = 20 * q + 9 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 52 (by show 52 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 39 (by show 39 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 38 (by show 38 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 49 (by show 49 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 45 (by show 45 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 17 (by show 17 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 35 (by show 35 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 34 (by show 34 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_lad_r1_dec1 (oddPieces q) 41 (by show 41 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
            · by_cases hcut : x ≤ 22 * q + 10
              · have hg : x = 22 * q + 7 ∨ x = 22 * q + 8 ∨ x = 22 * q + 9 ∨ x = 22 * q + 10 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 24 (by show 24 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 40 (by show 40 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 8 (by show 8 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 10 (by show 10 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_lad_r2_inc1 (oddPieces q) 11 (by show 11 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
          · by_cases hcut : x ≤ 26 * q + 7
            · by_cases hcut : x ≤ 24 * q + 11
              · have hg : x = 24 * q + 8 ∨ x = 24 * q + 9 ∨ x = 24 * q + 10 ∨ x = 24 * q + 11 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 12 (by show 12 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 13 (by show 13 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 20 (by show 20 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 47 (by show 47 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_lad_r1_dec1 (oddPieces q) 22 (by show 22 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
            · have hg : x = 26 * q + 8 ∨ x = 26 * q + 9 ∨ x = 26 * q + 10 ∨ x = 26 * q + 11 := by omega
              rcases hg with rfl | rfl | rfl | rfl
              · exact cov_pt (oddPieces q) 21 (by show 21 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_pt (oddPieces q) 44 (by show 44 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_pt (oddPieces q) 34 (by show 34 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_pt (oddPieces q) 35 (by show 35 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
      · by_cases hcut : x ≤ 34 * q + 11
        · by_cases hcut : x ≤ 30 * q + 13
          · by_cases hcut : x ≤ 28 * q + 12
            · by_cases hcut : x ≤ 28 * q + 8
              · exact cov_lad_r0_dec1 (oddPieces q) 46 (by show 46 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
              · have hg : x = 28 * q + 9 ∨ x = 28 * q + 10 ∨ x = 28 * q + 11 ∨ x = 28 * q + 12 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 38 (by show 38 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 39 (by show 39 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 51 (by show 51 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 42 (by show 42 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
            · by_cases hcut : x ≤ 30 * q + 9
              · exact cov_lad_r1_dec1 (oddPieces q) 50 (by show 50 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
              · have hg : x = 30 * q + 10 ∨ x = 30 * q + 11 ∨ x = 30 * q + 12 ∨ x = 30 * q + 13 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 6 (by show 6 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 8 (by show 8 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 25 (by show 25 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 16 (by show 16 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
          · by_cases hcut : x ≤ 32 * q + 14
            · by_cases hcut : x ≤ 32 * q + 10
              · exact cov_lad_r1_dec1 (oddPieces q) 15 (by show 15 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
              · have hg : x = 32 * q + 11 ∨ x = 32 * q + 12 ∨ x = 32 * q + 13 ∨ x = 32 * q + 14 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 34 (by show 34 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 48 (by show 48 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 40 (by show 40 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 59 (by show 59 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
            · exact cov_lad_r2_inc1 (oddPieces q) 41 (by show 41 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
        · by_cases hcut : x ≤ 38 * q + 13
          · by_cases hcut : x ≤ 36 * q + 13
            · by_cases hcut : x ≤ 34 * q + 16
              · have hg : x = 34 * q + 12 ∨ x = 34 * q + 13 ∨ x = 34 * q + 14 ∨ x = 34 * q + 15 ∨ x = 34 * q + 16 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 26 (by show 26 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 43 (by show 43 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 56 (by show 56 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 45 (by show 45 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 19 (by show 19 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_lad_r1_dec1 (oddPieces q) 18 (by show 18 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
            · by_cases hcut : x ≤ 36 * q + 17
              · have hg : x = 36 * q + 14 ∨ x = 36 * q + 15 ∨ x = 36 * q + 16 ∨ x = 36 * q + 17 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 6 (by show 6 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 17 (by show 17 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 57 (by show 57 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 39 (by show 39 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_lad_r1_dec1 (oddPieces q) 61 (by show 61 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
          · by_cases hcut : x ≤ 40 * q + 14
            · by_cases hcut : x ≤ 38 * q + 17
              · have hg : x = 38 * q + 14 ∨ x = 38 * q + 15 ∨ x = 38 * q + 16 ∨ x = 38 * q + 17 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 23 (by show 23 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 28 (by show 28 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 49 (by show 49 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 60 (by show 60 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_lad_r1_dec1 (oddPieces q) 27 (by show 27 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
            · have hg : x = 40 * q + 15 ∨ x = 40 * q + 16 ∨ x = 40 * q + 17 ∨ x = 40 * q + 18 := by omega
              rcases hg with rfl | rfl | rfl | rfl
              · exact cov_pt (oddPieces q) 9 (by show 9 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_pt (oddPieces q) 44 (by show 44 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_pt (oddPieces q) 55 (by show 55 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_pt (oddPieces q) 54 (by show 54 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
    · by_cases hcut : x ≤ 54 * q + 25
      · by_cases hcut : x ≤ 48 * q + 16
        · by_cases hcut : x ≤ 44 * q + 19
          · by_cases hcut : x ≤ 42 * q + 18
            · by_cases hcut : x ≤ 42 * q + 14
              · exact cov_lad_r1_dec1 (oddPieces q) 53 (by show 53 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
              · have hg : x = 42 * q + 15 ∨ x = 42 * q + 16 ∨ x = 42 * q + 17 ∨ x = 42 * q + 18 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 52 (by show 52 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 47 (by show 47 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 58 (by show 58 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 6 (by show 6 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
            · by_cases hcut : x ≤ 44 * q + 15
              · exact cov_lad_r1_inc1 (oddPieces q) 46 (by show 46 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
              · have hg : x = 44 * q + 16 ∨ x = 44 * q + 17 ∨ x = 44 * q + 18 ∨ x = 44 * q + 19 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 14 (by show 14 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 7 (by show 7 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 20 (by show 20 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 29 (by show 29 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
          · by_cases hcut : x ≤ 46 * q + 20
            · by_cases hcut : x ≤ 46 * q + 16
              · exact cov_lad_r2_inc1 (oddPieces q) 15 (by show 15 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
              · have hg : x = 46 * q + 17 ∨ x = 46 * q + 18 ∨ x = 46 * q + 19 ∨ x = 46 * q + 20 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 24 (by show 24 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 29 (by show 29 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 16 (by show 16 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 21 (by show 21 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
            · exact cov_lad_r2_inc1 (oddPieces q) 22 (by show 22 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
        · by_cases hcut : x ≤ 52 * q + 20
          · by_cases hcut : x ≤ 50 * q + 18
            · by_cases hcut : x ≤ 48 * q + 21
              · have hg : x = 48 * q + 17 ∨ x = 48 * q + 18 ∨ x = 48 * q + 19 ∨ x = 48 * q + 20 ∨ x = 48 * q + 21 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 29 (by show 29 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 43 (by show 43 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 9 (by show 9 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 1 (by show 1 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 0 (by show 0 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_lad_r2_inc1 (oddPieces q) 50 (by show 50 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
            · by_cases hcut : x ≤ 50 * q + 24
              · have hg : x = 50 * q + 19 ∨ x = 50 * q + 20 ∨ x = 50 * q + 21 ∨ x = 50 * q + 22 ∨ x = 50 * q + 23 ∨ x = 50 * q + 24 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 48 (by show 48 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 51 (by show 51 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 0 (by show 0 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 1 (by show 1 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 7 (by show 7 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 4 (by show 4 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_lad_r0_dec1 (oddPieces q) 2 (by show 2 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
          · by_cases hcut : x ≤ 54 * q + 21
            · by_cases hcut : x ≤ 52 * q + 24
              · have hg : x = 52 * q + 21 ∨ x = 52 * q + 22 ∨ x = 52 * q + 23 ∨ x = 52 * q + 24 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 0 (by show 0 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 31 (by show 31 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 17 (by show 17 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 1 (by show 1 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_lad_r2_inc1 (oddPieces q) 18 (by show 18 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
            · have hg : x = 54 * q + 22 ∨ x = 54 * q + 23 ∨ x = 54 * q + 24 ∨ x = 54 * q + 25 := by omega
              rcases hg with rfl | rfl | rfl | rfl
              · exact cov_pt (oddPieces q) 19 (by show 19 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_pt (oddPieces q) 37 (by show 37 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_pt (oddPieces q) 25 (by show 25 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_pt (oddPieces q) 31 (by show 31 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
      · by_cases hcut : x ≤ 66 * q + 24
        · by_cases hcut : x ≤ 62 * q + 27
          · by_cases hcut : x ≤ 56 * q + 29
            · by_cases hcut : x ≤ 56 * q + 21
              · exact cov_lad_r1_inc1 (oddPieces q) 2 (by show 2 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
              · have hg : x = 56 * q + 22 ∨ x = 56 * q + 23 ∨ x = 56 * q + 24 ∨ x = 56 * q + 25 ∨ x = 56 * q + 26 ∨ x = 56 * q + 27 ∨ x = 56 * q + 28 ∨ x = 56 * q + 29 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 14 (by show 14 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 9 (by show 9 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 4 (by show 4 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 5 (by show 5 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 36 (by show 36 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 49 (by show 49 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 31 (by show 31 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 7 (by show 7 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
            · by_cases hcut : x ≤ 62 * q + 19
              · have hr3 : (x - (56 * q + 30)) % 3 = 0 ∨ (x - (56 * q + 30)) % 3 = 1 ∨ (x - (56 * q + 30)) % 3 = 2 := by omega
                rcases hr3 with hr3 | hr3 | hr3
                · exact cov_lad_r2_inc3 (oddPieces q) 46 (by show 46 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
                · exact cov_lad_r0_dec3 (oddPieces q) 32 (by show 32 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
                · exact cov_lad_r2_inc3 (oddPieces q) 2 (by show 2 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
              · have hg : x = 62 * q + 20 ∨ x = 62 * q + 21 ∨ x = 62 * q + 22 ∨ x = 62 * q + 23 ∨ x = 62 * q + 24 ∨ x = 62 * q + 25 ∨ x = 62 * q + 26 ∨ x = 62 * q + 27 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 23 (by show 23 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 56 (by show 56 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 26 (by show 26 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 43 (by show 43 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 4 (by show 4 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 16 (by show 16 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 37 (by show 37 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 5 (by show 5 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
          · by_cases hcut : x ≤ 64 * q + 28
            · by_cases hcut : x ≤ 64 * q + 24
              · exact cov_lad_r1_dec1 (oddPieces q) 32 (by show 32 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
              · have hg : x = 64 * q + 25 ∨ x = 64 * q + 26 ∨ x = 64 * q + 27 ∨ x = 64 * q + 28 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 59 (by show 59 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 20 (by show 20 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 36 (by show 36 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 52 (by show 52 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
            · exact cov_lad_r2_inc1 (oddPieces q) 53 (by show 53 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
        · by_cases hcut : x ≤ 70 * q + 26
          · by_cases hcut : x ≤ 68 * q + 25
            · by_cases hcut : x ≤ 66 * q + 28
              · have hg : x = 66 * q + 25 ∨ x = 66 * q + 26 ∨ x = 66 * q + 27 ∨ x = 66 * q + 28 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 54 (by show 54 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 30 (by show 30 < 62; decide) _ 0 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 57 (by show 57 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 55 (by show 55 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_lad_r2_inc1 (oddPieces q) 32 (by show 32 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
            · by_cases hcut : x ≤ 68 * q + 29
              · have hg : x = 68 * q + 26 ∨ x = 68 * q + 27 ∨ x = 68 * q + 28 ∨ x = 68 * q + 29 := by omega
                rcases hg with rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 48 (by show 48 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 30 (by show 30 < 62; decide) _ 1 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 14 (by show 14 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 5 (by show 5 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_lad_r2_inc1 (oddPieces q) 27 (by show 27 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
          · by_cases hcut : x ≤ 72 * q + 27
            · by_cases hcut : x ≤ 70 * q + 31
              · have hg : x = 70 * q + 27 ∨ x = 70 * q + 28 ∨ x = 70 * q + 29 ∨ x = 70 * q + 30 ∨ x = 70 * q + 31 := by omega
                rcases hg with rfl | rfl | rfl | rfl | rfl
                · exact cov_pt (oddPieces q) 24 (by show 24 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 30 (by show 30 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 37 (by show 37 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 60 (by show 60 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
                · exact cov_pt (oddPieces q) 28 (by show 28 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_lad_r2_inc1 (oddPieces q) 61 (by show 61 < 62; decide) x (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; exact ⟨by omega, by omega, by omega, by omega⟩)
            · have hg : x = 72 * q + 28 ∨ x = 72 * q + 29 ∨ x = 72 * q + 30 := by omega
              rcases hg with rfl | rfl | rfl
              · exact cov_pt (oddPieces q) 36 (by show 36 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_pt (oddPieces q) 51 (by show 51 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)
              · exact cov_pt (oddPieces q) 58 (by show 58 < 62; decide) _ 2 (by decide) (by dsimp [oddPieces, oddEvenPieces, oddOddPieces]; omega)

/-! ### Certified small prefix tilings `m ∈ {1, 5, 7..23}` -/

def smallTable : List (Nat × Nat × List Nat) := [
  (1, 1, [1]),
  (5, 7, [7,5,1,4,2]),
  (7, 9, [9,5,3,7,8,6,1]),
  (8, 9, [8,6,9,7,1,3,4,2]),
  (9, 9, [8,1,9,2,4,6,7,5,3]),
  (10, 10, [8,6,4,9,7,10,5,3,2,1]),
  (11, 11, [8,9,10,3,11,6,7,5,4,2,1]),
  (12, 13, [10,12,3,13,7,11,8,5,9,2,4,1]),
  (13, 14, [10,7,11,4,12,14,8,9,13,6,5,2,1]),
  (14, 16, [1,14,10,5,16,11,13,7,15,8,6,3,4,2]),
  (15, 17, [1,3,8,10,17,13,4,16,9,14,11,7,6,5,2]),
  (16, 18, [1,6,12,14,15,18,9,4,13,17,7,10,11,5,8,3]),
  (17, 19, [1,9,13,5,18,15,6,19,7,14,16,10,11,12,2,4,3]),
  (18, 20, [17,10,13,11,2,19,15,20,3,18,9,7,12,8,6,4,5,1]),
  (19, 21, [9,5,17,19,8,16,20,21,18,1,14,7,10,15,13,3,11,6,2]),
  (20, 22, [9,12,1,16,2,21,22,19,20,15,13,5,17,6,18,14,11,4,8,7]),
  (21, 23, [18,14,19,5,12,17,21,23,11,7,22,13,9,16,8,10,2,6,3,4,1]),
  (22, 24, [19,12,24,13,1,14,20,15,4,23,21,17,5,22,7,16,10,11,2,8,6,3]),
  (23, 25, [4,5,17,23,24,9,6,25,20,15,8,22,16,11,14,21,19,7,10,13,12,2,1])
]

theorem smallTable_ok : smallTable.all (fun e => checkTiling3 e.1 e.2.1 e.2.2) = true := by
  decide +kernel

theorem hasTilingBounds_of_smallTable (m hi : Nat)
    (hmem : ∃ ds, (m, hi, ds) ∈ smallTable) : HasTilingBounds m 1 hi := by
  obtain ⟨ds, hmem⟩ := hmem
  have hck := (List.all_eq_true.mp smallTable_ok) (m, hi, ds) hmem
  exact hasTilingBounds_of_check3 m hi ds hck


/-! ### Certified finite base tilings in `[43, 328]` -/

set_option maxHeartbeats 800000 in
def baseTable_0 : List (Nat × List Nat) := [
  (43, [31,38,34,13,40,14,51,53,39,21,15,56,23,24,3,48,32,50,44,42,49,8,11,25,20,7,37,19,30,36,29,33,28,18,27,22,10,17,6,2,1,9,4]),
  (44, [23,49,12,22,44,34,35,6,4,29,27,24,48,40,36,38,41,30,42,50,14,31,45,1,46,43,32,26,17,39,2,16,18,21,15,20,25,19,5,13,11,8,9,3]),
  (45, [48,8,19,29,38,50,31,9,55,57,32,45,33,15,43,16,37,3,56,41,12,36,11,40,26,47,13,28,27,39,35,22,24,20,25,4,18,7,17,21,14,6,1,5,2]),
  (46, [56,62,43,34,66,55,28,13,39,52,19,32,46,42,7,31,37,5,33,6,17,49,24,38,47,29,30,45,26,41,36,25,27,20,35,21,14,22,12,18,10,15,16,11,9,2]),
  (47, [49,13,69,40,9,1,44,24,28,50,58,35,60,30,57,23,3,42,48,39,41,8,2,47,51,38,14,33,46,18,5,43,36,27,21,34,29,31,20,4,10,22,19,11,12,15,7]),
  (48, [60,18,31,70,49,26,32,3,35,6,28,23,54,36,33,41,27,53,58,56,46,8,14,34,20,47,12,25,50,42,19,45,40,9,13,29,30,24,5,21,22,16,17,10,2,4,11,1]),
  (49, [19,35,65,51,23,28,64,39,20,1,52,49,6,29,43,41,48,22,33,54,50,16,58,56,47,31,17,7,45,37,40,36,44,4,42,10,12,32,25,11,27,5,13,9,18,15,14,2,3]),
  (50, [27,52,17,20,36,44,64,58,59,24,67,62,46,42,18,32,47,63,50,39,5,22,54,57,43,45,16,51,53,35,7,21,48,33,8,41,25,26,4,28,19,6,3,12,14,15,13,2,11,1]),
  (51, [29,50,46,19,20,56,31,25,48,55,40,69,70,10,67,15,49,60,52,54,58,17,11,43,22,44,28,33,4,35,51,37,27,45,38,14,23,21,30,13,32,8,26,6,12,16,9,7,3,2,5]),
  (52, [70,35,50,30,54,9,49,42,51,6,20,43,28,16,61,52,39,60,63,25,18,41,11,19,58,57,24,44,27,47,45,32,33,38,36,40,3,21,31,34,29,22,17,10,2,26,14,7,5,8,4,1]),
  (53, [43,24,77,5,56,49,28,75,11,13,52,9,4,22,34,47,50,67,51,30,48,39,58,60,10,32,44,33,53,29,54,46,27,37,1,40,23,19,45,6,21,38,16,17,26,18,20,14,12,15,8,7,3]),
  (54, [9,46,78,21,73,18,48,36,7,53,42,32,54,25,16,72,33,20,63,41,55,23,58,43,62,37,61,56,1,31,49,29,34,47,51,52,40,30,50,13,8,17,39,28,19,24,12,10,6,14,15,2,4,5]),
  (55, [27,80,51,57,7,64,43,16,44,53,24,5,17,62,60,48,46,58,29,39,49,41,45,2,34,37,63,56,52,8,50,40,42,33,25,11,35,32,47,22,30,9,36,38,20,31,26,18,19,21,15,10,4,1,3]),
  (56, [64,56,21,47,55,48,37,68,65,42,19,17,77,54,69,12,9,53,72,33,62,5,43,30,36,46,63,59,35,39,4,51,45,57,58,7,31,34,14,38,16,41,44,28,22,24,10,8,18,23,3,15,11,6,13,1]),
  (57, [72,49,56,37,83,12,20,23,54,18,45,74,47,25,33,68,70,21,52,44,14,57,42,71,16,28,67,35,36,48,34,39,61,38,24,40,58,41,43,30,51,1,32,29,11,19,31,15,2,6,10,5,17,8,4,7,3]),
  (58, [83,81,64,55,4,29,32,40,65,61,54,47,78,13,20,74,62,18,33,58,50,22,15,48,26,73,2,63,44,66,35,56,8,53,39,46,41,19,42,34,49,52,38,28,21,31,14,16,30,27,9,11,23,5,12,6,10,3]),
  (59, [4,56,30,50,43,65,68,12,18,71,46,41,59,79,61,52,75,15,77,23,16,74,5,35,54,11,58,36,63,38,44,64,66,57,32,49,13,34,29,7,47,51,26,42,48,39,21,37,40,14,24,25,22,20,19,6,2,1,3]),
  (60, [14,53,41,38,6,62,60,86,16,51,35,40,50,34,5,68,77,19,13,32,48,56,74,70,20,21,47,66,52,69,39,30,54,59,49,58,29,4,46,33,55,1,37,23,42,28,43,24,15,31,25,7,11,17,12,8,18,2,3,9]),
  (61, [91,66,55,5,68,13,39,27,73,53,83,76,72,6,37,79,18,44,65,70,8,23,16,48,50,51,62,17,69,30,35,60,34,56,58,28,36,15,19,61,46,40,59,52,47,54,29,42,38,20,22,31,4,25,12,11,10,21,3,14,2]),
  (62, [42,14,65,75,12,55,17,81,37,57,49,22,13,62,66,54,67,25,79,30,39,44,36,19,72,26,64,45,58,34,53,4,50,59,40,47,51,60,38,31,63,43,46,2,41,28,48,32,16,35,33,3,23,15,10,8,20,5,9,11,6,1]),
  (63, [35,64,60,33,76,72,88,81,6,41,66,44,51,45,29,74,61,15,34,46,57,37,21,79,63,75,9,32,1,62,43,71,52,27,67,39,12,49,56,59,65,30,55,54,53,26,31,25,48,16,40,19,20,4,23,8,22,7,11,18,14,5,13]),
  (64, [66,32,7,69,48,93,83,80,54,72,46,28,65,60,81,53,9,58,22,8,4,62,43,25,13,75,79,56,77,59,30,1,40,29,67,55,44,20,26,36,64,49,42,33,61,47,50,39,34,41,45,23,37,27,18,10,24,19,2,15,16,14,11,6]),
  (65, [60,24,75,48,84,34,44,50,20,47,31,6,25,71,38,74,5,41,66,61,70,23,79,68,36,49,51,72,21,78,57,58,35,59,11,43,13,69,45,64,32,40,56,53,39,42,55,33,37,52,46,15,30,4,18,10,29,28,17,27,22,7,9,12,2]),
  (66, [93,76,43,96,32,59,56,74,45,86,69,46,36,47,53,68,60,52,11,54,67,34,25,78,35,84,79,5,14,83,65,49,72,28,48,51,75,3,66,8,63,50,38,61,39,62,29,41,37,55,31,40,20,42,26,33,9,18,1,21,2,13,6,4,15,7]),
  (67, [53,14,86,69,13,51,31,41,46,55,77,81,10,88,84,39,26,56,63,37,40,66,17,47,35,57,62,48,50,32,15,70,11,74,75,72,2,58,25,54,67,59,27,61,4,60,49,30,36,22,33,43,21,34,29,24,28,23,7,9,18,20,8,3,16,6,1])
]

set_option maxHeartbeats 2000000 in
private theorem baseTable_0_ok : baseTable_0.all (fun e => checkTiling3 e.1 (3 * e.1) e.2) = true := by
  decide +kernel

set_option maxHeartbeats 800000 in
def baseTable_1 : List (Nat × List Nat) := [
  (68, [35,58,90,73,70,26,23,41,32,85,43,62,79,93,3,69,61,81,71,88,5,44,83,38,15,52,34,50,48,11,68,74,64,18,76,42,65,47,55,72,57,17,7,60,16,49,46,54,39,51,13,30,37,21,14,33,22,24,25,31,2,27,19,20,9,10,8,1]),
  (69, [13,11,92,40,49,33,34,52,39,86,60,31,27,20,41,48,69,37,38,15,63,26,76,35,16,51,62,85,83,56,71,53,75,80,77,59,57,70,65,30,47,44,68,5,64,3,45,22,55,54,18,36,25,23,46,32,29,17,9,28,24,21,14,8,19,10,2,6,4]),
  (70, [77,73,29,54,85,40,89,5,92,72,78,52,90,55,79,82,47,30,13,49,91,18,69,48,35,81,20,57,26,15,9,75,1,51,32,59,43,76,58,46,37,68,74,41,61,67,64,42,44,60,38,33,56,45,17,53,23,50,11,25,6,19,27,10,16,22,2,7,4,3]),
  (71, [53,22,23,67,45,14,51,34,9,98,41,26,91,42,36,39,11,25,94,66,52,32,56,84,65,47,72,89,24,33,76,6,79,68,35,21,73,20,70,60,54,63,38,64,58,69,55,43,29,37,50,28,59,31,46,48,44,30,18,27,15,12,8,19,16,5,10,4,2,7,3]),
  (72, [67,74,47,42,53,32,56,95,76,51,4,97,54,48,79,82,39,7,68,30,52,16,14,87,80,65,63,24,92,85,81,18,70,57,44,41,60,21,34,72,11,77,5,61,58,40,62,45,10,66,50,46,36,38,37,23,29,43,35,15,13,17,33,25,27,31,28,9,19,12,3,1]),
  (73, [62,43,64,29,74,9,91,15,99,80,61,71,76,52,19,78,79,100,45,63,54,2,70,47,10,73,59,7,46,56,39,5,21,82,68,31,65,49,44,53,72,1,75,32,18,36,66,48,50,69,57,58,28,33,22,55,27,40,42,26,37,24,35,30,14,20,16,25,6,11,12,13,8]),
  (74, [110,48,62,26,65,55,88,5,92,105,74,15,94,77,32,46,50,40,67,82,58,78,64,87,69,25,7,51,81,59,86,19,54,10,3,84,76,30,27,47,11,53,36,44,52,45,72,71,56,63,73,41,38,43,57,42,60,35,34,17,39,6,29,14,33,28,22,20,23,1,18,16,8,13]),
  (75, [46,80,24,15,72,67,108,31,91,1,28,26,95,69,40,10,85,62,98,52,87,55,23,4,16,81,84,56,12,64,79,88,39,29,36,18,75,54,9,63,78,53,70,66,77,33,41,50,38,8,51,35,61,57,45,48,44,47,32,59,43,37,49,17,20,34,30,11,21,2,3,13,14,6,5]),
  (76, [37,2,110,68,38,94,98,16,87,53,77,101,88,64,69,67,39,7,40,11,54,4,21,65,41,56,29,59,55,82,71,86,91,35,15,51,60,63,83,19,66,49,14,72,57,62,70,42,78,50,31,73,58,45,36,10,52,17,20,46,32,43,30,22,33,1,24,25,12,27,9,13,23,18,5,6]),
  (77, [57,66,36,28,111,11,17,65,95,37,27,90,96,21,31,29,15,33,92,55,76,71,82,69,93,38,100,3,52,89,47,39,5,61,42,74,62,46,64,18,80,81,58,26,63,40,35,41,75,44,67,73,60,32,49,70,56,59,43,54,51,53,48,50,34,45,23,24,19,25,7,10,22,16,12,9,13]),
  (78, [114,107,70,54,7,19,47,44,99,36,11,72,102,53,20,93,95,27,69,40,57,66,91,50,94,92,26,33,59,18,52,31,67,37,45,42,24,90,16,48,75,86,62,87,1,39,79,61,12,74,25,46,30,68,38,49,58,28,22,35,41,29,34,14,43,32,5,8,21,15,23,4,2,3,13,17,10,6]),
  (79, [118,28,41,24,88,109,15,62,57,47,10,42,27,96,64,91,33,77,69,29,75,106,20,51,98,74,67,81,100,78,56,68,83,85,60,93,87,61,89,12,44,36,17,23,84,86,76,4,43,30,79,63,71,39,40,72,55,65,58,35,37,38,34,54,45,46,16,25,22,8,13,3,6,7,19,5,14,9,1]),
  (80, [65,41,86,54,2,49,103,84,112,75,43,104,52,90,28,53,82,12,9,58,69,76,22,44,106,51,33,67,88,7,99,23,78,47,24,63,37,64,11,77,45,73,92,72,57,81,71,79,42,68,61,16,70,29,74,55,17,56,39,60,48,34,46,18,32,36,31,40,35,30,10,38,20,15,25,4,21,3,5,1]),
  (81, [60,85,71,91,95,36,108,27,67,59,112,41,62,53,73,90,38,101,99,96,12,30,21,87,65,55,16,82,31,47,3,103,72,9,88,92,64,66,48,52,79,63,50,11,89,22,49,51,68,81,61,76,6,74,58,69,44,33,40,32,45,37,4,57,35,13,46,43,15,5,23,20,34,24,19,17,26,18,7,8] ++ [2]),
  (82, [48,51,78,114,39,22,3,62,53,23,108,116,28,10,107,30,90,94,72,63,61,79,73,32,82,96,106,20,101,16,19,70,103,66,86,81,21,97,26,11,83,43,4,29,58,77,84,35,13,59,40,74,75,36,47,18,57,68,52,60,42,64,56,46,27,24,31,33,45,38,34,44,41,6,15,12,14,25,17,8] ++ [5,9]),
  (83, [66,50,122,53,76,49,119,39,40,93,2,105,107,77,83,47,26,34,71,85,91,82,33,24,16,3,80,104,32,97,101,75,62,89,46,54,57,37,51,10,15,18,44,94,81,28,69,45,36,74,87,48,63,65,68,56,59,67,30,60,61,9,52,29,43,55,41,31,38,11,21,42,20,27,8,22,35,23,17,13] ++ [1,6,5]),
  (84, [79,80,19,29,111,72,100,76,48,41,68,88,27,15,70,43,84,45,53,50,97,108,32,104,8,59,94,64,81,36,78,7,66,105,57,24,69,51,90,99,75,73,98,11,86,63,74,35,77,12,55,40,22,60,49,23,62,42,33,67,71,65,54,20,30,31,47,46,34,37,44,39,16,13,3,26,17,25,6,4] ++ [10,14,5,2]),
  (85, [49,5,95,30,60,42,12,22,102,85,109,27,70,29,16,53,10,17,58,69,78,63,114,33,83,99,72,55,26,21,62,36,79,103,74,97,31,66,80,37,96,75,64,47,61,48,88,46,90,77,67,68,57,52,24,56,84,32,3,73,34,38,41,43,51,65,45,50,35,15,44,13,40,19,25,23,18,20,1,14] ++ [6,11,7,9,2])
]

set_option maxHeartbeats 2000000 in
private theorem baseTable_1_ok : baseTable_1.all (fun e => checkTiling3 e.1 (3 * e.1) e.2) = true := by
  decide +kernel

set_option maxHeartbeats 800000 in
def baseTable_2 : List (Nat × List Nat) := [
  (86, [74,124,42,98,78,40,25,106,116,91,85,109,99,77,48,31,45,51,100,54,84,117,37,75,46,67,82,72,12,26,96,105,30,97,43,73,2,28,8,32,103,57,34,90,38,81,92,83,69,86,63,70,65,50,89,5,62,41,80,58,59,60,33,61,71,64,53,10,17,52,29,27,47,14,36,44,15,6,20,22] ++ [18,4,21,3,9,1]),
  (87, [20,115,95,11,79,30,58,48,125,89,41,121,19,122,71,111,65,86,88,6,52,44,67,32,24,50,78,73,108,76,107,87,23,61,53,56,106,85,90,42,36,60,62,9,96,80,81,34,16,51,75,55,18,63,46,92,82,59,40,69,49,54,45,72,5,66,13,31,17,47,26,3,39,33,27,28,38,15,21,10] ++ [14,22,25,4,1,8,2]),
  (88, [17,66,47,113,23,102,115,53,123,73,109,67,89,52,98,112,94,117,11,2,21,68,3,57,33,16,99,106,69,65,105,91,108,34,50,64,83,38,71,24,101,7,63,72,15,62,40,86,77,19,93,42,76,85,58,12,61,78,79,46,48,60,54,74,75,55,44,59,22,49,43,35,51,13,32,26,45,14,37,31] ++ [4,36,20,5,27,18,1,9]),
  (91, [33,51,80,54,49,84,8,102,112,1,128,57,46,100,119,77,27,61,14,74,7,40,37,52,85,81,121,22,101,108,75,82,32,53,72,86,55,98,12,107,65,110,35,31,88,66,76,92,56,69,24,95,13,64,89,90,62,91,68,79,59,60,26,78,58,41,70,73,38,47,25,45,34,21,30,36,11,43,29,3] ++ [23,10,18,19,5,15,9,17,6,4,2]),
  (92, [47,27,83,38,23,16,120,113,78,68,115,127,50,85,1,94,35,62,97,105,101,7,42,80,20,91,69,63,112,87,108,79,19,53,32,114,21,5,86,51,37,59,104,72,99,13,71,64,81,93,98,10,67,41,61,89,49,76,74,40,75,84,17,57,26,73,82,52,65,66,25,56,54,44,60,43,24,58,28,15] ++ [30,34,14,36,33,8,6,11,12,4,3,2]),
  (93, [39,85,114,43,106,95,100,34,1,52,125,130,119,120,87,16,79,25,3,84,20,126,88,65,96,58,22,59,49,50,118,41,91,81,61,11,64,67,32,110,40,55,72,83,68,107,26,98,62,53,56,6,86,66,69,89,80,73,97,54,76,74,71,51,23,30,82,44,75,77,46,47,13,45,31,63,36,37,8,38] ++ [33,35,28,19,27,2,14,29,21,18,12,15,9]),
  (94, [111,28,112,61,76,39,21,67,52,45,8,30,109,2,103,62,23,107,40,3,53,7,58,19,13,92,44,57,29,66,78,105,116,104,98,99,82,106,97,34,31,60,70,65,38,95,85,35,102,51,74,71,54,88,79,50,90,83,91,80,69,6,36,81,77,55,59,47,24,75,48,72,68,73,32,25,15,46,16,42] ++ [12,43,41,20,27,10,18,5,1,4,14,17,11,9]),
  (95, [73,20,1,130,61,82,76,30,111,89,42,99,33,95,97,90,129,124,86,10,29,50,58,126,52,81,36,18,32,121,83,63,102,60,38,68,105,13,57,91,106,84,27,77,114,109,92,80,2,21,47,104,55,70,96,87,40,3,79,65,26,59,69,74,85,78,72,75,41,35,62,51,56,53,45,34,71,54,48,37] ++ [7,46,23,24,16,39,19,5,31,11,12,17,8,9,6]),
  (96, [117,10,136,94,39,137,36,60,30,113,44,128,2,55,118,82,132,26,34,51,108,3,92,72,106,64,70,37,78,85,120,79,75,110,21,93,96,54,16,97,73,53,115,77,71,56,107,111,101,103,112,41,67,89,4,14,43,69,52,23,100,58,88,90,57,59,84,91,63,50,68,81,65,32,76,48,45,20,29,47] ++ [27,38,24,15,28,31,22,18,5,19,1,12,7,6,9,8]),
  (97, [67,129,138,112,90,136,51,79,57,73,122,70,62,93,110,36,94,104,99,107,65,132,40,89,69,39,72,23,31,91,24,6,64,115,71,20,75,54,113,83,60,76,85,82,98,111,108,50,116,101,77,42,68,18,109,5,48,44,96,8,86,102,95,100,46,74,78,88,34,84,26,66,4,43,53,58,52,17,49,28] ++ [37,55,21,30,10,29,41,16,27,19,2,9,25,22,1,12,3]),
  (98, [109,115,47,56,77,37,50,2,86,6,25,38,68,76,81,96,28,114,46,87,54,101,116,119,72,110,93,15,112,31,43,100,44,126,13,123,29,88,122,66,9,106,52,53,98,45,65,105,73,67,84,82,108,85,75,39,99,64,57,95,90,94,48,80,79,91,60,71,62,59,1,12,58,74,78,22,61,51,49,55] ++ [32,42,21,4,24,30,19,10,3,26,36,16,23,17,20,7,11,8]),
  (99, [128,69,93,50,43,13,9,70,109,74,98,88,102,131,141,24,101,46,106,81,12,100,135,107,83,44,42,132,114,76,3,23,90,124,65,95,110,111,87,73,108,18,79,91,118,10,5,116,92,75,28,61,59,47,25,14,1,56,57,78,96,97,55,72,41,62,94,48,85,66,67,60,84,52,71,33,20,51,32,64] ++ [45,37,36,39,54,27,21,35,40,6,29,26,31,16,19,8,4,11,7]),
  (100, [82,99,133,115,34,109,134,110,91,102,84,118,58,74,93,27,23,78,121,28,4,88,19,111,81,89,59,38,120,122,106,46,10,56,131,60,101,108,117,87,42,73,94,92,113,123,41,104,63,15,72,114,1,32,51,85,18,70,47,107,69,98,80,71,67,103,95,90,64,45,65,66,77,68,86,75,54,16,83,44] ++ [30,53,57,39,33,43,7,24,2,11,35,31,22,25,14,3,17,21,12,6]),
  (101, [111,81,112,135,33,56,133,74,20,83,3,87,122,43,93,48,71,30,27,64,17,108,134,90,110,77,61,72,114,124,29,78,126,88,99,2,118,86,62,96,73,103,44,34,117,4,95,120,31,106,26,98,37,6,115,113,66,76,68,70,13,91,59,54,85,32,65,57,35,79,82,5,69,51,45,38,53,47,63,22] ++ [55,42,15,52,41,23,28,36,49,40,11,7,24,8,19,9,18,21,12,14,1])
]

set_option maxHeartbeats 2000000 in
private theorem baseTable_2_ok : baseTable_2.all (fun e => checkTiling3 e.1 (3 * e.1) e.2) = true := by
  decide +kernel

set_option maxHeartbeats 800000 in
def baseTable_3 : List (Nat × List Nat) := [
  (102, [121,102,103,75,110,31,56,44,137,24,45,123,92,39,118,143,33,135,4,83,73,52,87,66,55,133,32,82,101,67,127,89,9,120,91,29,88,81,78,16,41,96,99,68,97,117,106,85,10,11,1,70,37,116,79,77,5,86,108,84,23,54,71,76,58,93,98,90,74,48,59,65,42,64,57,63,46,38,40,19] ++ [43,72,69,53,51,61,27,60,18,36,35,2,26,8,28,20,14,15,17,3,7,12]),
  (103, [46,14,57,144,101,136,35,59,124,119,110,93,74,26,43,81,123,120,56,5,66,108,50,88,12,69,128,131,37,22,129,54,79,115,73,7,103,100,65,82,107,67,6,19,91,75,53,95,105,117,13,28,77,62,109,29,71,60,106,70,76,92,102,40,64,94,63,89,68,51,98,55,86,31,49,52,45,78,83,38] ++ [23,32,17,34,58,30,44,33,42,47,8,16,2,11,20,27,21,25,10,15,3,18,1]),
  (104, [149,122,23,144,135,81,48,100,38,46,98,50,44,96,6,42,94,147,40,140,30,129,36,114,141,101,56,110,93,57,136,91,55,134,89,53,132,87,51,130,85,49,128,3,116,35,2,113,83,47,66,84,109,64,82,107,62,80,105,60,78,103,58,76,112,92,97,9,106,86,1,77,75,73,71,69,67,90,45,70] ++ [88,25,12,65,61,29,31,63,8,34,39,11,26,20,18,16,14,10,24,21,19,17,15,13]),
  (105, [153,47,156,27,40,37,109,143,110,54,55,101,59,142,77,60,18,108,115,84,87,90,5,30,1,113,2,62,127,123,91,104,29,106,83,56,132,21,39,96,126,42,11,72,61,57,76,12,31,22,117,67,73,97,66,78,92,100,70,79,58,98,94,63,85,80,9,65,43,74,64,81,95,88,68,35,10,50,53,45] ++ [15,34,71,52,69,26,44,46,24,51,49,36,25,6,33,23,19,16,20,17,3,7,13,4,8]),
  (108, [40,116,64,118,14,43,152,100,91,77,92,87,140,79,106,39,81,151,32,129,145,11,86,88,56,107,63,142,122,22,3,112,99,62,36,74,18,102,139,76,94,23,84,52,105,98,67,30,57,120,7,19,59,48,119,108,97,85,70,31,61,80,51,115,55,111,50,89,71,68,78,103,101,83,96,38,41,82,73,95] ++ [17,37,66,75,65,53,35,46,26,58,15,47,42,20,10,27,29,25,4,28,8,21,13,1,12,5,9,6]),
  (109, [150,133,34,58,99,32,101,14,91,105,144,8,74,20,145,108,106,77,154,86,23,97,117,33,142,88,148,139,40,24,76,127,38,115,134,95,138,49,3,25,44,98,89,35,112,107,72,96,90,124,68,37,110,128,28,120,6,71,17,64,18,80,73,50,92,94,114,63,75,65,54,104,69,82,85,66,47,56,5,93] ++ [52,60,87,78,61,81,53,48,51,59,67,26,45,12,42,46,22,43,27,16,36,9,21,19,29,4,10,7,1]),
  (110, [55,151,148,142,83,95,156,152,128,56,16,47,72,79,140,42,108,65,86,17,21,112,104,88,67,70,93,1,99,82,113,127,103,7,34,102,85,13,62,141,84,89,39,126,129,63,35,52,41,94,78,53,116,25,107,121,59,100,122,32,109,50,76,118,123,61,66,77,120,111,98,106,81,110,97,40,75,101,69,51] ++ [91,68,73,27,80,54,46,58,44,48,57,37,24,29,14,19,45,28,9,10,31,26,30,6,23,4,11,20,18,2]),
  (111, [84,115,5,66,69,120,103,68,128,142,89,111,22,75,40,45,24,21,79,49,86,132,125,123,48,2,16,29,127,117,15,92,136,109,93,31,62,124,56,135,43,126,72,110,64,130,30,47,134,96,73,78,9,63,80,76,87,20,44,60,99,113,106,94,112,91,105,41,58,65,61,102,107,82,81,70,98,50,88,46] ++ [55,57,33,59,74,54,51,71,38,53,25,23,39,34,11,52,19,42,37,6,7,14,17,27,12,10,13,1,4,8,3]),
  (112, [109,15,158,68,126,35,59,93,90,53,74,123,41,84,160,95,50,42,58,151,29,116,139,80,98,94,32,103,111,106,97,33,18,148,83,37,44,54,146,117,130,52,108,100,1,76,49,110,113,16,30,81,88,99,65,120,36,101,27,57,115,72,107,121,56,38,78,114,77,105,73,104,87,96,85,61,91,79,45,63] ++ [71,7,70,66,67,12,51,43,31,69,47,39,55,62,48,8,22,46,2,26,28,19,40,17,34,25,4,23,10,14,6,9]),
  (115, [51,143,159,25,31,83,110,52,164,108,50,162,106,48,160,104,46,158,102,44,156,100,42,154,45,40,133,151,131,94,112,149,35,81,61,99,144,59,97,142,57,95,140,55,93,138,53,91,136,118,72,87,141,65,130,85,92,54,128,90,117,70,88,115,68,86,113,66,84,111,64,82,109,62,3,126,89,30,125,8] ++ [107,79,77,75,73,71,69,105,56,101,58,80,38,49,76,41,39,47,29,36,22,20,18,16,14,2,23,21,19,17,15,11,9,10,1]),
  (116, [32,9,100,77,148,133,30,74,126,53,143,159,124,165,8,28,50,83,7,89,123,25,43,157,61,57,112,94,98,56,110,75,116,29,35,92,80,128,139,81,55,95,136,119,38,85,70,101,60,54,138,86,118,44,93,111,71,105,117,58,130,79,68,91,5,82,3,12,115,97,64,67,114,120,104,49,88,66,63,40] ++ [73,78,46,90,96,51,65,34,76,72,37,48,41,19,26,59,13,52,39,18,15,47,11,31,36,33,20,2,27,21,16,22,1,17,10,6]),
  (117, [109,107,102,121,144,94,147,79,36,142,66,57,80,123,28,63,56,115,40,108,7,69,159,143,58,49,111,87,127,54,151,32,8,150,81,70,122,113,3,26,103,96,137,117,64,125,91,50,35,105,44,128,106,132,47,74,120,116,60,119,100,72,135,130,18,76,84,88,23,126,97,112,73,16,89,90,83,86,77,101] ++ [95,75,78,98,85,33,71,68,67,92,41,34,42,59,39,61,51,31,21,46,52,22,1,15,45,27,29,17,38,24,10,20,13,12,14,6,4])
]

set_option maxHeartbeats 2000000 in
private theorem baseTable_3_ok : baseTable_3.all (fun e => checkTiling3 e.1 (3 * e.1) e.2) = true := by
  decide +kernel

set_option maxHeartbeats 800000 in
def baseTable_4 : List (Nat × List Nat) := [
  (119, [72,33,79,56,112,173,148,125,103,160,172,93,146,30,40,32,159,67,141,102,145,66,24,60,21,122,86,73,46,138,116,94,87,84,114,82,26,52,152,70,115,80,120,139,108,14,63,140,75,126,47,36,118,111,62,99,6,59,142,31,25,113,97,131,121,96,54,91,68,109,77,37,69,127,65,101,104,123,107,64] ++ [100,78,3,106,28,105,98,85,92,71,48,61,76,23,58,44,51,19,38,35,50,57,17,11,42,45,22,49,9,41,13,10,12,15,16,7,2,1,4]),
  (120, [74,86,142,108,87,169,26,96,131,8,79,72,103,85,144,141,3,145,50,13,99,102,97,51,138,59,116,77,62,115,139,76,17,106,93,20,95,92,68,114,70,148,5,78,109,124,44,19,112,16,105,73,128,123,125,117,66,135,100,81,137,35,113,126,98,55,75,134,132,47,130,21,69,60,1,91,104,67,94,83] ++ [111,57,80,45,64,33,71,107,56,90,63,84,54,53,29,58,40,31,18,61,38,7,36,46,23,42,27,34,30,24,32,43,25,11,10,14,4,9,6,2]),
  (121, [103,29,45,23,161,51,117,138,163,123,4,130,109,44,125,78,36,151,98,160,47,94,101,167,61,96,154,50,6,102,153,31,69,159,81,82,89,136,145,131,9,58,18,39,91,119,140,77,54,80,142,63,26,28,111,122,126,37,84,99,70,134,75,88,73,8,76,71,79,95,127,121,93,48,107,115,2,67,66,46] ++ [68,72,97,74,106,108,57,100,104,87,52,92,35,55,64,56,85,53,86,60,49,59,19,38,21,15,27,30,16,43,33,34,13,3,32,10,1,11,17,12,14]),
  (122, [21,124,92,80,27,165,144,111,10,125,41,150,83,66,145,53,74,76,132,28,133,170,130,140,161,8,146,3,82,115,103,65,156,56,90,1,95,32,11,81,2,155,46,113,93,75,78,119,58,50,143,37,128,48,49,54,64,67,126,40,109,23,117,71,69,44,112,89,123,38,39,99,129,101,68,114,85,106,102,120] ++ [121,73,107,97,91,86,105,62,104,87,55,77,51,88,60,79,84,63,33,18,45,24,31,47,52,26,17,30,9,13,20,42,34,25,35,36,29,14,4,16,12,5]),
  (123, [17,71,157,100,119,123,101,22,57,16,132,85,102,120,61,171,130,114,21,174,108,156,44,107,29,136,137,48,144,167,152,147,41,163,68,54,126,95,139,64,125,140,31,50,24,98,135,112,99,134,77,110,149,151,19,97,92,40,142,25,10,131,39,117,96,91,8,80,76,138,66,106,55,93,128,36,109,38,115,78] ++ [116,105,60,118,13,75,5,59,72,73,69,52,89,84,65,81,49,83,67,56,58,45,63,15,43,1,42,46,26,20,51,27,37,18,28,35,30,7,12,9,11,4,6]),
  (124, [91,112,137,28,59,52,21,54,132,153,72,127,94,95,130,151,12,25,101,136,117,173,31,111,104,24,152,141,156,110,158,42,129,45,84,138,46,140,71,18,58,100,27,55,124,113,75,90,92,105,133,77,107,23,139,81,145,121,149,49,146,123,120,44,9,10,89,97,67,3,102,86,79,125,103,118,126,13,47,65] ++ [22,85,115,63,38,73,88,98,109,41,99,66,83,87,50,60,19,68,80,51,78,70,74,14,69,43,37,57,56,61,17,34,33,36,32,16,30,29,6,15,8,1,2,5]),
  (125, [63,75,116,99,165,141,38,35,67,56,152,42,72,123,117,150,44,177,129,114,51,118,132,82,139,90,14,149,146,81,68,83,18,64,96,105,91,74,97,128,59,12,110,112,163,102,29,130,7,155,133,125,48,54,134,144,109,103,79,145,136,119,127,70,43,2,16,28,95,76,107,94,84,131,88,66,108,80,71,120] ++ [55,10,121,78,111,100,11,101,77,113,9,47,24,61,57,33,36,50,45,41,62,65,4,58,31,32,27,60,39,53,49,15,40,22,19,6,30,26,21,23,13,20,8,1,3]),
  (126, [125,150,122,79,168,169,157,104,144,13,106,33,62,45,20,123,151,78,52,34,117,107,172,138,132,38,57,31,43,41,114,73,116,29,160,48,21,80,76,10,112,109,164,119,95,84,68,137,124,147,111,115,135,69,140,39,27,75,126,145,102,148,70,64,105,96,4,108,89,120,5,65,59,128,74,121,58,94,90,81] ++ [3,101,53,60,50,72,103,93,99,19,85,98,42,71,44,100,88,77,86,51,66,61,46,18,47,40,55,8,25,35,54,24,49,14,12,36,17,11,22,2,23,9,7,16,6,1]),
  (127, [27,130,182,55,147,135,105,45,83,94,43,33,107,125,51,95,74,77,31,102,26,47,159,172,16,137,126,84,85,39,86,148,56,114,138,88,145,40,98,34,100,50,134,20,156,109,155,101,110,2,112,66,18,67,79,118,152,70,144,142,87,46,143,35,53,82,69,120,89,133,128,81,103,108,92,104,111,12,124,65] ++ [63,58,90,68,72,76,73,13,97,64,80,96,71,93,75,41,59,61,60,54,78,42,29,62,49,57,22,24,14,48,44,38,52,9,37,25,17,23,6,8,11,19,21,5,10,3,4]),
  (128, [33,27,17,114,40,132,26,137,88,185,60,182,168,150,115,56,109,164,131,157,149,144,25,69,89,8,97,12,104,52,129,146,169,53,58,48,127,66,9,126,161,165,81,24,145,153,43,45,134,19,110,65,42,85,99,116,46,93,78,121,139,87,119,100,102,16,34,75,21,5,128,130,125,90,111,113,92,83,124,103] ++ [105,84,59,112,70,55,1,101,117,107,94,77,29,49,62,98,50,96,79,71,72,67,86,73,51,68,80,64,47,32,35,63,4,22,38,57,7,36,14,13,28,6,23,18,2,20,10,3]),
  (129, [98,95,105,131,61,150,58,34,155,96,94,124,102,161,127,44,156,41,148,159,125,140,177,60,52,119,114,152,176,83,26,24,132,142,139,51,17,80,36,172,81,145,86,25,47,56,136,104,100,82,21,67,146,68,35,93,160,157,11,84,70,75,130,99,109,147,101,71,72,116,79,85,141,117,91,59,63,97,107,20] ++ [55,74,134,87,65,12,123,113,42,62,90,112,53,111,66,77,50,48,92,78,57,76,69,5,45,23,37,54,64,39,27,49,31,28,16,32,29,40,46,4,38,13,7,3,8,6,9,2,1])
]

set_option maxHeartbeats 2000000 in
private theorem baseTable_4_ok : baseTable_4.all (fun e => checkTiling3 e.1 (3 * e.1) e.2) = true := by
  decide +kernel

set_option maxHeartbeats 800000 in
def baseTable_5 : List (Nat × List Nat) := [
  (132, [140,32,30,145,134,165,60,124,189,58,122,187,56,120,185,54,118,183,52,116,181,50,114,179,48,2,38,154,77,163,180,73,41,115,71,168,113,69,166,111,67,164,109,65,162,107,63,160,105,61,158,103,59,156,148,137,45,99,66,33,75,108,151,95,138,79,82,104,135,80,102,133,78,100,131,76,98,129,74,96] ++ [127,72,94,125,70,92,146,90,142,88,34,42,110,132,119,121,93,91,89,87,85,83,81,86,55,97,51,10,57,35,37,31,26,24,22,20,18,16,47,44,1,36,27,25,23,21,19,17,15,11,12,4]),
  (133, [114,39,193,33,148,157,134,64,140,132,62,182,130,60,125,128,58,99,126,56,116,124,54,7,122,52,3,120,50,173,178,171,46,144,72,155,75,121,176,73,119,174,71,117,172,69,115,170,67,113,168,65,111,166,63,109,164,61,48,142,59,105,159,40,136,158,90,79,66,88,110,143,86,108,141,84,106,139,82,104] ++ [137,80,102,135,78,100,133,76,98,131,74,101,129,81,11,92,70,97,95,93,91,89,87,85,68,41,4,5,2,57,12,44,45,34,38,28,26,24,22,20,18,16,13,49,32,29,27,25,23,21,19,17,14]),
  (134, [47,71,75,42,56,6,2,166,57,180,97,8,3,60,142,170,178,123,159,165,92,87,103,175,136,93,83,163,23,17,69,109,101,79,31,114,86,55,115,88,124,171,16,107,117,113,74,125,157,127,48,39,116,30,20,150,111,158,149,35,78,70,126,90,131,98,105,89,137,147,153,119,145,66,94,76,139,38,5,50] ++ [58,102,53,68,43,118,112,122,52,29,95,64,96,120,100,110,84,77,82,22,106,65,72,51,73,54,59,62,32,63,21,34,19,44,41,28,61,33,37,12,49,25,46,26,7,40,11,15,27,18,10,1,14,4]),
  (136, [160,32,114,136,147,61,134,64,129,132,62,198,130,60,196,128,58,194,126,56,192,124,54,190,122,52,188,120,50,186,178,162,53,138,181,159,157,112,180,156,163,75,121,176,73,119,174,71,117,172,69,115,170,67,113,168,65,111,166,63,109,164,49,118,161,42,57,39,105,3,34,103,158,110,143,86,108,141,84,106] ++ [139,82,104,137,80,102,135,78,100,133,76,98,131,74,66,94,125,11,47,97,95,93,91,89,87,85,81,101,90,35,10,48,13,36,33,72,44,28,26,24,22,20,18,16,12,40,38,29,27,25,23,21,19,17,14,1]),
  (139, [162,205,125,180,61,79,134,64,200,132,62,198,130,60,196,128,58,194,126,56,192,124,54,190,122,52,188,120,50,186,118,2,53,159,114,136,169,156,187,42,75,121,176,73,119,174,71,117,172,69,115,170,67,113,168,65,111,166,63,109,164,175,107,173,129,148,149,45,138,36,147,158,88,110,143,86,108,141,84,106] ++ [139,82,104,137,80,102,135,78,100,133,76,98,131,74,96,15,72,1,35,140,92,68,97,95,93,91,89,87,85,81,103,112,47,105,90,10,57,12,40,28,26,24,22,20,18,16,51,49,39,34,32,29,27,25,23,21,19,17,11]),
  (140, [157,19,115,69,72,4,175,161,24,102,136,127,15,200,183,85,101,190,165,139,131,31,48,134,196,150,22,118,156,55,111,185,3,71,88,40,149,146,166,160,106,172,122,154,147,145,114,138,33,67,103,25,110,133,98,84,26,54,126,66,87,7,36,73,62,94,153,143,83,46,120,96,148,70,13,80,140,99,107,137] ++ [20,132,49,63,117,91,144,112,58,141,119,116,78,56,89,135,124,75,86,100,123,109,79,47,57,59,108,43,82,77,52,18,76,2,68,41,45,21,29,23,60,14,42,35,44,6,53,50,5,38,27,37,8,17,32,28,11,16,1,9]),
  (141, [32,40,148,31,191,158,134,64,200,132,62,198,130,60,196,128,58,194,126,56,192,124,54,190,122,52,188,120,50,186,39,94,171,181,157,101,114,155,156,75,121,176,73,119,174,71,117,172,69,115,170,67,113,168,65,111,166,63,109,164,144,1,159,30,160,2,44,66,110,143,86,108,141,84,106,139,82,104,137,80] ++ [102,135,78,100,133,76,98,131,74,152,127,153,36,149,45,68,59,125,142,138,70,97,95,93,91,89,87,85,103,10,57,112,47,81,49,79,33,35,28,26,24,22,20,18,16,13,55,53,3,29,27,25,23,21,19,17,15,34,11,6,4]),
  (143, [182,205,32,148,66,158,134,64,200,132,62,198,130,60,196,128,58,194,126,56,192,124,54,190,122,52,188,120,50,186,5,77,53,171,114,125,43,191,154,75,121,176,73,119,174,71,117,172,69,115,170,67,113,168,65,111,166,63,109,164,178,107,129,161,116,40,160,149,1,165,110,143,86,108,141,84,106,139,82,104] ++ [137,80,102,135,78,100,133,76,98,131,74,3,152,153,105,12,151,92,138,13,136,97,95,93,91,89,87,85,47,45,10,90,11,14,79,55,34,72,31,28,26,24,22,20,18,16,57,46,39,44,51,29,27,25,23,21,19,17,36,35,2,8,6]),
  (148, [35,16,46,34,172,119,72,148,169,70,146,128,68,144,152,66,142,64,140,54,62,138,65,60,136,8,58,134,47,56,5,45,179,176,49,137,85,48,135,83,133,81,196,131,79,194,129,77,192,127,75,190,125,73,188,123,71,186,121,69,184,168,78,180,167,50,74,165,98,124,161,96,122,159,94,120,157,92,118,155] ++ [90,116,153,88,114,151,86,112,149,84,110,147,82,108,57,143,154,104,40,141,53,117,111,109,107,105,103,101,99,97,95,12,15,80,102,87,7,100,4,43,91,59,10,14,52,63,51,2,32,30,28,26,24,22,20,18,13,3,33,31,29,27,25,23,21,19,17,1]),
  (149, [217,152,1,35,72,148,170,70,146,115,68,144,126,66,142,9,64,140,143,62,138,8,60,136,58,134,47,56,45,91,59,180,57,204,113,176,137,85,200,135,83,198,133,81,196,131,79,194,129,77,192,127,75,190,125,73,188,123,71,186,121,69,184,164,67,160,117,130,104,166,50,74,165,100,98,124,161,96,122,159] ++ [94,120,157,92,118,155,90,116,153,88,114,151,86,112,149,84,110,147,82,108,55,52,141,154,102,37,128,111,109,107,105,103,101,99,97,95,78,16,7,89,87,40,53,12,42,14,39,32,30,28,26,24,22,20,18,13,44,38,2,33,31,29,27,25,23,21,19,17,15])
]

set_option maxHeartbeats 2000000 in
private theorem baseTable_5_ok : baseTable_5.all (fun e => checkTiling3 e.1 (3 * e.1) e.2) = true := by
  decide +kernel

set_option maxHeartbeats 800000 in
def baseTable_6 : List (Nat × List Nat) := [
  (150, [179,16,152,216,35,15,72,148,34,70,146,154,68,144,175,66,142,64,140,62,138,212,60,136,205,58,134,46,56,209,4,59,57,100,87,137,85,200,135,83,198,133,81,196,131,79,194,129,77,192,127,75,190,125,73,188,123,71,186,121,69,184,162,132,169,145,76,38,51,167,178,50,113,98,124,161,96,122,159,94] ++ [120,157,92,118,155,90,116,153,88,114,151,86,112,149,84,110,147,82,108,54,119,40,91,65,126,141,111,109,107,105,103,101,99,97,95,128,115,80,53,3,10,42,89,78,14,12,63,39,11,32,30,28,26,24,22,20,18,1,37,33,31,29,27,25,23,21,19,17,2,13]),
  (151, [166,139,34,160,150,119,72,148,65,70,146,141,68,144,216,66,142,187,64,140,170,62,138,49,60,136,213,58,134,211,56,145,202,182,208,91,1,176,203,177,137,85,200,135,83,198,133,81,196,131,79,194,129,77,192,127,75,190,125,73,188,123,71,186,121,69,184,132,162,143,89,158,168,180,2,74,113,163,98,124] ++ [161,96,122,159,94,120,157,92,118,155,90,116,153,88,114,151,86,112,149,84,110,147,82,108,3,54,154,128,50,41,76,111,109,107,105,103,101,99,97,95,78,115,130,80,63,55,40,38,42,51,37,32,30,28,26,24,22,20,18,15,33,31,29,27,25,23,21,19,17,13,11]),
  (152, [37,152,34,35,67,36,72,148,169,70,146,65,68,144,204,66,142,219,64,140,217,62,138,215,60,136,213,58,134,211,56,132,158,59,208,199,177,126,80,137,85,200,135,83,198,133,81,196,131,79,194,129,77,192,127,75,190,125,73,188,123,71,186,121,69,184,145,130,181,179,167,165,49,164,150,98,124,161,96,122] ++ [159,94,120,157,92,118,155,90,116,153,88,114,151,86,112,149,84,110,147,82,108,57,1,117,76,141,154,39,11,51,111,109,107,105,103,101,99,97,95,115,128,50,89,2,102,41,42,40,13,52,45,32,30,28,26,24,22,20,18,12,44,38,33,31,29,27,25,23,21,19,17,3]),
  (153, [142,57,197,189,87,45,206,53,56,144,123,63,178,15,129,33,186,135,153,119,160,86,46,22,173,139,214,212,51,191,167,91,107,150,55,140,209,27,70,146,182,184,204,188,99,120,137,156,179,116,31,163,128,130,75,134,39,88,66,19,102,29,164,152,28,143,90,42,159,155,131,174,104,36,84,172,154,121,126,83] ++ [170,125,112,175,6,94,148,133,106,149,96,141,115,26,82,132,105,145,52,136,80,93,98,37,138,147,92,71,113,89,124,110,114,127,79,122,78,111,108,58,100,67,73,81,64,76,85,97,41,32,23,69,47,38,68,62,21,35,59,54,40,44,50,17,18,2,11,14,5,10,7,13,1]),
  (156, [83,88,141,57,58,145,189,213,20,137,158,6,91,169,120,49,164,165,33,51,73,220,150,178,109,163,48,10,147,153,193,183,152,80,77,30,207,186,34,78,205,60,142,176,206,197,86,132,151,84,122,126,97,35,100,135,96,70,160,131,16,50,138,155,15,181,46,184,182,187,21,170,157,107,68,98,180,56,168,75] ++ [90,130,52,18,154,89,156,121,111,92,139,127,19,143,118,74,146,108,136,66,124,116,117,87,105,128,43,112,123,134,144,133,72,106,93,82,125,65,69,76,102,119,81,1,71,114,67,64,63,59,9,85,23,29,7,53,47,36,42,38,41,5,32,45,55,39,44,27,17,22,25,24,14,3,12,4]),
  (157, [88,186,163,119,232,168,61,103,138,181,111,100,93,176,62,47,21,135,215,126,115,60,200,15,89,114,101,154,3,6,118,213,98,117,143,14,44,194,50,203,162,52,84,105,167,189,148,175,42,67,127,139,144,140,131,107,165,34,77,192,129,112,97,9,43,102,179,63,106,7,141,155,172,185,37,174,74,78,59,136] ++ [160,1,81,164,142,161,171,91,120,128,110,99,153,147,116,16,152,96,55,104,150,145,57,149,125,30,134,122,2,90,10,137,58,48,109,66,68,94,95,83,64,79,46,71,70,28,80,49,27,85,31,38,82,45,24,51,40,29,73,25,54,20,53,12,19,22,11,41,33,35,17,8,5,23,13,18,4]),
  (158, [149,215,227,37,187,212,158,76,15,156,74,123,154,72,117,152,70,226,150,68,224,148,66,146,64,52,144,62,222,142,60,220,140,58,218,209,210,4,162,185,160,205,182,89,143,208,87,141,206,85,139,204,83,137,202,81,135,200,79,133,198,77,131,196,75,129,194,73,127,192,57,125,136,55,168,47,175,3,93,106] ++ [186,184,130,169,102,128,167,100,126,165,98,124,163,96,122,161,94,120,159,92,118,157,90,116,155,88,114,153,86,112,108,12,16,14,67,40,132,115,113,111,109,107,105,103,101,99,69,39,41,13,56,80,82,43,53,65,51,46,36,34,32,30,28,26,24,22,20,18,35,33,31,29,27,25,23,21,19,1]),
  (160, [41,227,3,36,212,158,76,156,74,234,154,72,232,152,70,230,150,68,228,148,66,226,146,64,224,144,62,222,142,60,220,140,58,218,138,151,61,162,119,184,132,199,211,50,89,143,208,87,141,206,85,139,204,83,137,202,81,135,200,79,133,198,77,131,196,75,129,194,73,127,192,57,190,123,69,175,48,188,121,173] ++ [160,106,91,130,169,102,128,167,100,126,165,98,124,163,96,122,161,94,120,159,92,118,157,90,116,155,88,114,153,86,4,16,110,108,54,80,134,55,117,115,113,111,109,107,105,103,101,99,67,84,43,42,56,65,51,53,34,32,30,28,26,24,22,20,18,13,52,2,37,35,33,31,29,27,25,23,21,19,17,14])
]

set_option maxHeartbeats 2000000 in
private theorem baseTable_6_ok : baseTable_6.all (fun e => checkTiling3 e.1 (3 * e.1) e.2) = true := by
  decide +kernel

set_option maxHeartbeats 800000 in
def baseTable_7 : List (Nat × List Nat) := [
  (165, [95,214,227,239,78,93,158,76,236,156,74,234,154,72,232,152,70,230,150,68,228,148,66,226,146,64,224,144,62,222,142,60,220,140,58,218,63,203,123,4,187,108,213,225,183,221,89,143,208,87,141,206,85,139,204,83,137,202,81,135,200,79,133,198,77,131,196,75,129,194,73,127,192,71,205,177,50,151,136,48] ++ [54,40,80,186,185,130,169,102,128,167,100,126,165,98,124,163,96,122,161,94,120,159,92,118,157,90,116,155,88,114,153,86,3,181,179,175,147,39,121,115,113,111,109,107,105,103,101,99,55,134,106,104,56,112,82,67,41,53,51,46,38,12,34,32,30,28,26,24,22,20,18,14,45,35,33,31,29,27,25,23] ++ [21,19,13,1,2]),
  (167, [191,213,241,36,39,173,158,76,236,156,74,234,154,72,232,152,70,230,150,68,228,148,66,226,146,64,224,144,62,222,142,60,220,140,58,218,4,63,189,214,227,211,51,182,89,143,208,87,141,206,85,139,204,83,137,202,81,135,200,79,133,198,77,131,196,75,129,194,73,127,192,57,190,207,123,108,47,42,160,54] ++ [186,132,171,130,169,102,128,167,100,126,165,98,124,163,96,122,161,94,120,159,92,118,157,90,116,155,88,114,153,86,180,2,177,175,69,95,1,162,52,115,113,111,109,107,105,103,101,99,121,40,145,136,106,55,119,56,80,41,14,38,34,32,30,28,26,24,22,20,18,53,45,3,35,33,31,29,27,25,23,21] ++ [19,16,43,12,6,9,7]),
  (173, [1,249,101,42,84,172,40,82,170,223,80,168,251,78,166,236,76,164,86,74,162,61,72,160,196,70,158,57,68,156,55,66,154,5,64,233,3,165,238,208,131,159,99,232,157,97,230,155,95,228,153,93,226,151,91,224,149,89,222,147,87,220,145,85,218,143,83,216,141,81,214,139,79,212,186,167,150,176,118,207] ++ [192,56,189,114,144,187,112,142,185,110,140,183,108,138,181,106,136,179,104,134,177,102,132,175,100,130,173,98,128,171,96,126,169,94,124,48,17,178,120,14,15,90,129,127,125,123,121,119,117,115,113,111,109,135,67,133,75,103,6,13,4,50,63,105,46,47,44,60,59,52,38,36,34,32,30,28,26,24,22,20] ++ [16,39,37,35,33,31,29,27,25,23,21,19,2]),
  (174, [4,44,40,250,6,84,172,82,170,80,168,178,78,166,76,164,200,74,162,182,72,160,11,70,158,9,68,156,244,66,154,243,64,69,231,150,229,208,205,159,99,232,157,97,230,155,95,228,153,93,226,151,91,224,149,89,222,147,87,220,145,85,218,143,83,216,141,81,214,139,79,212,186,92,61,184,163,73,209,207] ++ [86,192,57,176,190,114,144,187,112,142,185,110,140,183,108,138,181,106,136,179,104,134,177,102,132,175,100,130,173,98,128,171,96,126,169,94,124,167,18,2,135,88,43,46,45,129,127,125,123,121,119,117,115,113,111,109,107,52,58,60,103,50,62,118,90,17,14,67,15,38,36,34,32,30,28,26,24,22,20,59] ++ [51,1,39,37,35,33,31,29,27,25,23,21,19,16]),
  (175, [42,250,18,40,41,6,84,172,196,82,170,80,168,223,78,166,76,164,74,162,198,72,160,249,70,158,247,68,156,245,66,154,243,64,152,167,4,67,204,221,159,99,232,157,97,230,155,95,228,153,93,226,151,91,224,149,89,222,147,87,220,145,85,218,143,83,216,141,81,214,139,79,212,3,133,184,135,208,88,176] ++ [191,205,71,114,144,187,112,142,185,110,140,183,108,138,181,106,136,179,104,134,177,102,132,175,100,130,173,98,128,171,96,126,169,94,124,2,65,61,1,16,178,163,118,120,165,129,127,125,123,121,119,117,115,113,111,109,150,43,92,17,101,103,12,116,49,90,75,14,73,59,52,38,36,34,32,30,28,26,24,22] ++ [20,15,51,44,39,37,35,33,31,29,27,25,23,21,19]),
  (176, [237,206,40,86,174,41,84,172,3,82,170,80,168,78,166,255,76,164,253,74,162,251,72,160,249,70,158,247,68,156,245,66,154,243,64,233,69,4,231,165,148,221,203,159,99,232,157,97,230,155,95,228,153,93,226,151,91,224,149,89,222,147,87,220,145,85,218,143,83,216,141,81,214,139,79,212,186,210,194,167] ++ [133,45,103,207,2,57,114,144,187,112,142,185,110,140,183,108,138,181,106,136,179,104,134,177,102,132,175,100,130,173,98,128,171,96,126,169,94,124,63,92,122,137,16,75,88,60,178,150,163,129,127,125,123,121,119,117,115,113,111,109,90,62,118,43,14,46,47,58,15,44,38,36,34,32,30,28,26,24,22,20] ++ [17,67,59,39,37,35,33,31,29,27,25,23,21,19,1,13]),
  (177, [103,161,235,250,40,41,84,172,261,82,170,259,80,168,257,78,166,255,76,164,253,74,162,251,72,160,249,70,158,247,68,156,245,66,154,243,64,52,69,180,210,67,223,148,204,221,219,159,99,232,157,97,230,155,95,228,153,93,226,151,91,224,149,89,222,147,87,220,145,85,218,143,83,216,141,81,214,139,79,212] ++ [61,196,167,209,193,150,59,176,206,42,114,144,187,112,142,185,110,140,183,108,138,181,106,136,179,104,134,177,102,132,175,100,130,173,98,128,171,96,126,169,94,124,18,45,90,120,135,146,15,129,127,125,123,121,119,117,115,113,111,109,105,75,116,133,62,88,47,48,14,73,16,17,43,38,36,34,32,30,28,26] ++ [24,22,20,58,44,39,37,35,33,31,29,27,25,23,21,19,1]),
  (180, [236,44,101,265,40,184,84,172,261,82,170,259,80,168,257,78,166,255,76,164,253,74,162,251,72,160,249,70,158,247,68,156,245,66,154,243,64,182,2,69,239,178,204,116,56,159,99,232,157,97,230,155,95,228,153,93,226,151,91,224,149,89,222,147,87,220,145,85,218,143,83,216,141,81,214,139,79,212,167,152] ++ [135,208,59,165,194,207,206,190,174,114,144,187,112,142,185,110,140,183,108,138,181,106,136,179,104,134,177,102,132,175,100,130,173,98,128,171,96,126,169,94,124,199,92,47,195,120,75,118,90,45,163,180,14,133,129,127,125,123,121,119,117,115,113,111,109,103,43,46,105,48,17,67,42,38,36,34,32,30,28,26] ++ [24,22,20,51,62,57,39,37,35,33,31,29,27,25,23,21,19,1,15,3])
]

set_option maxHeartbeats 2000000 in
private theorem baseTable_7_ok : baseTable_7.all (fun e => checkTiling3 e.1 (3 * e.1) e.2) = true := by
  decide +kernel

set_option maxHeartbeats 800000 in
def baseTable_8 : List (Nat × List Nat) := [
  (181, [4,46,245,42,243,182,88,180,86,139,178,84,9,176,82,186,174,80,92,172,78,170,76,257,168,74,156,166,72,164,70,251,162,68,252,160,66,250,158,188,217,239,231,61,59,211,135,235,103,165,240,101,163,238,99,161,236,97,159,234,95,157,232,93,155,230,91,153,228,89,151,226,87,149,224,85,147,222,83,145] ++ [220,192,218,94,63,141,190,216,200,184,197,105,150,195,118,148,193,116,146,191,114,144,189,112,142,187,110,140,185,108,138,183,106,136,181,104,134,179,102,132,177,100,130,175,98,128,143,126,17,48,109,169,124,107,133,131,129,127,125,123,121,119,117,115,113,111,14,152,77,6,120,75,49,15,1,62,44,40,38,36] ++ [34,32,30,28,26,24,22,20,2,41,39,37,35,33,31,29,27,25,23,21,16]),
  (182, [262,247,201,152,19,199,182,88,43,180,86,173,178,84,135,176,82,260,174,80,128,172,78,170,76,65,168,74,258,166,72,256,164,70,254,162,68,252,160,66,250,188,156,124,246,239,60,245,229,212,59,103,165,240,101,163,238,99,161,236,97,159,234,95,157,232,93,155,230,91,153,228,89,151,226,87,149,224,85,147] ++ [222,83,145,220,1,171,190,94,3,107,198,120,150,195,118,148,193,116,146,191,114,144,189,112,142,187,110,140,185,108,138,183,106,136,181,104,134,179,102,132,177,100,130,175,98,96,67,143,169,16,17,154,133,131,129,127,125,123,121,119,117,115,113,109,46,47,63,122,62,75,64,92,77,48,14,15,40,38,36,34] ++ [32,30,28,26,24,22,20,61,44,41,39,37,35,33,31,29,27,25,23,21,2,18]),
  (184, [44,247,216,200,43,107,182,88,81,180,86,270,178,84,268,176,82,266,174,80,264,172,78,262,170,76,260,168,74,258,166,72,256,164,70,254,162,68,252,160,66,250,4,5,141,214,105,135,103,165,240,101,163,238,99,161,236,97,159,234,95,157,232,93,155,230,91,153,228,89,151,226,87,149,224,85,147,222,83,145] ++ [220,65,171,215,154,55,201,3,124,184,212,150,195,118,148,193,116,146,191,114,144,189,112,142,187,110,140,185,108,138,183,106,136,181,104,134,179,102,132,177,100,130,175,98,128,143,49,1,186,109,152,48,46,139,62,133,131,129,127,125,123,121,119,117,115,113,79,45,96,63,64,92,77,47,15,59,60,42,40,38] ++ [36,34,32,30,28,26,24,22,20,53,41,39,37,35,33,31,29,27,25,23,21,17,16,14]),
  (191, [246,276,43,214,107,199,182,88,272,180,86,270,178,84,268,176,82,266,174,80,264,172,78,262,170,76,260,168,74,258,166,72,256,164,70,254,162,68,252,160,66,250,5,233,124,216,1,244,59,103,165,240,101,163,238,99,161,236,97,159,234,95,157,232,93,155,230,91,153,228,89,151,226,87,149,224,85,147,222,83] ++ [145,220,235,237,126,202,156,55,139,200,215,46,77,212,213,150,195,118,148,193,116,146,191,114,144,189,112,142,187,110,140,185,108,138,183,106,136,181,104,134,179,102,132,177,100,130,175,98,205,206,49,79,186,15,201,62,17,169,133,131,129,127,125,123,121,119,117,115,113,137,94,63,154,141,122,65,128,48,58,60] ++ [16,44,40,38,36,34,32,30,28,26,24,22,20,61,41,39,37,35,33,31,29,27,25,23,21,19,3,47,6,8,2]),
  (199, [4,183,115,20,46,96,196,94,194,206,92,192,204,90,190,286,88,188,81,86,186,84,184,285,82,182,283,80,180,281,78,178,279,76,176,277,74,174,275,72,273,119,170,3,270,67,234,231,181,113,264,179,111,262,177,109,260,175,107,258,173,105,256,171,103,254,169,101,252,167,99,250,165,97,248,163,95,246,161,93] ++ [244,159,91,242,157,89,240,212,172,104,189,208,235,236,83,217,132,64,215,130,164,213,128,162,211,126,160,209,124,158,207,122,156,205,120,154,203,118,152,201,116,150,199,114,148,197,112,146,195,110,144,193,108,142,191,106,140,54,73,187,155,1,102,168,147,145,143,141,139,137,135,133,131,129,127,125,123,77,85,59] ++ [134,153,66,50,48,51,18,17,44,42,40,38,36,34,32,30,28,26,24,22,16,65,2,49,45,43,41,39,37,35,33,31,29,27,25,23,21,19,15]),
  (200, [200,268,3,98,46,96,196,94,194,206,92,192,288,90,190,291,88,188,289,86,186,287,84,184,285,82,182,283,80,180,281,78,178,279,76,176,277,74,174,275,72,79,263,170,238,204,270,67,232,251,267,64,181,113,264,179,111,262,177,109,260,175,107,258,173,105,256,171,103,254,169,101,252,167,99,250,165,97,248,163] ++ [95,246,161,93,244,159,91,242,157,89,240,70,172,136,104,187,219,237,218,65,216,166,130,164,213,128,162,211,126,160,209,124,158,207,122,156,205,120,154,203,118,152,201,116,150,199,114,148,197,112,146,195,110,144,193,108,142,191,106,140,2,155,69,85,117,83,185,149,147,145,143,141,139,137,135,133,131,129,127,125] ++ [123,102,134,153,119,132,53,17,18,51,49,16,44,42,40,38,36,34,32,30,28,26,24,22,50,1,45,43,41,39,37,35,33,31,29,27,25,23,21,19]),
  (201, [47,268,115,48,198,282,96,196,297,94,194,295,92,192,293,90,190,291,88,188,289,86,186,287,84,184,285,82,182,283,80,180,281,78,178,279,76,176,277,74,174,275,72,5,206,204,69,253,269,234,249,181,113,264,179,111,262,177,109,260,175,107,258,173,105,256,171,103,254,169,101,252,167,99,250,165,97,248,163,95] ++ [246,161,93,244,159,91,242,157,89,240,70,104,170,219,83,235,3,202,132,216,130,164,213,128,162,211,126,160,209,124,158,207,122,156,205,120,154,203,118,152,201,116,150,199,114,148,197,112,146,195,110,144,193,108,142,191,106,140,189,121,19,2,67,166,85,187,185,68,149,147,145,143,141,139,137,135,133,131,129,127] ++ [125,123,119,134,151,100,102,52,54,51,17,46,44,42,40,38,36,34,32,30,28,26,24,22,16,66,1,45,43,41,39,37,35,33,31,29,27,25,23,21,18])
]

set_option maxHeartbeats 2000000 in
private theorem baseTable_8_ok : baseTable_8.all (fun e => checkTiling3 e.1 (3 * e.1) e.2) = true := by
  decide +kernel

set_option maxHeartbeats 800000 in
def baseTable_9 : List (Nat × List Nat) := [
  (204, [286,183,267,98,198,47,96,196,297,94,194,295,92,192,293,90,190,291,88,188,289,86,186,287,84,184,285,82,182,283,80,180,281,78,178,279,76,176,277,74,174,275,72,4,189,119,204,236,270,66,232,266,181,113,264,179,111,262,177,109,260,175,107,258,173,105,256,171,103,254,169,101,252,167,99,250,165,97,248,163] ++ [95,246,161,93,244,159,91,242,157,89,240,138,172,104,253,170,83,51,218,235,168,132,64,215,130,164,213,128,162,211,126,160,209,124,158,207,122,156,205,120,154,203,118,152,201,116,150,199,114,148,197,112,146,195,110,144,193,108,142,191,106,140,225,155,222,136,202,219,17,153,187,147,145,143,141,139,137,135,133,131] ++ [129,127,125,123,185,85,50,117,100,70,102,69,46,44,42,40,38,36,34,32,30,28,26,24,22,20,2,45,43,41,39,37,35,33,31,29,27,25,23,21,3,16,18,1]),
  (205, [228,2,121,276,206,100,91,204,98,9,202,96,159,200,94,261,198,92,196,90,275,194,88,255,192,86,190,84,230,188,82,67,186,80,288,184,78,286,182,76,284,180,74,282,178,263,4,1,174,191,267,238,117,187,272,115,185,270,113,183,268,111,181,266,109,179,264,107,177,262,105,175,260,103,173,258,101,171,256,99] ++ [169,254,97,167,252,95,165,250,93,163,248,161,195,227,218,216,62,243,157,242,85,224,241,136,170,221,134,168,219,132,166,217,130,164,215,128,162,213,126,160,211,124,158,209,122,156,207,120,154,205,118,152,203,116,150,201,114,148,199,112,146,197,110,75,20,193,140,17,208,123,19,151,149,147,145,143,141,139,137,135] ++ [133,131,129,127,60,6,52,16,51,70,106,73,104,102,68,18,46,44,42,40,38,36,34,32,30,28,26,24,22,69,3,47,45,43,41,39,37,35,33,31,29,27,25,23,21]),
  (206, [174,49,191,277,48,242,206,100,9,204,98,161,202,96,281,200,94,198,92,208,196,90,293,194,88,192,86,294,190,84,292,188,82,290,186,80,288,184,78,286,182,76,284,180,74,282,5,263,271,278,121,259,239,66,117,187,272,115,185,270,113,183,268,111,181,266,109,179,264,107,177,262,105,175,260,103,173,258,101,171] ++ [256,99,169,254,97,167,252,95,165,250,93,163,248,218,176,159,227,104,62,54,243,69,157,1,170,221,134,168,219,132,166,217,130,164,215,128,162,213,126,160,211,124,158,209,122,156,207,120,154,205,118,152,203,116,150,201,114,148,199,112,146,197,110,195,20,75,106,55,172,19,71,151,149,147,145,143,141,139,137,135] ++ [133,131,129,127,123,89,85,136,70,73,52,72,53,18,51,16,46,44,42,40,38,36,34,32,30,28,26,24,22,67,50,47,45,43,41,39,37,35,33,31,29,27,25,23,2,17]),
  (208, [4,279,50,48,293,206,100,204,98,306,202,96,304,200,94,302,198,92,300,196,90,298,194,88,296,192,86,294,190,84,292,188,82,290,186,80,288,184,78,286,182,76,284,180,74,282,178,212,263,277,208,174,68,240,238,66,117,187,272,115,185,270,113,183,268,111,181,266,109,179,264,107,177,262,105,175,260,103,173,258] ++ [101,171,256,99,169,254,97,167,252,95,165,250,93,163,248,73,246,1,243,244,157,70,119,223,241,170,221,134,168,219,132,166,217,130,164,215,128,162,213,126,160,211,124,158,209,122,156,207,120,154,205,118,152,203,116,150,201,114,148,199,112,146,197,110,3,21,125,161,53,191,123,106,17,189,151,149,147,145,143,141] ++ [139,137,135,133,131,129,127,155,52,54,89,71,18,55,87,67,51,16,46,44,42,40,38,36,34,32,30,28,26,24,22,19,49,47,45,43,41,39,37,35,33,31,29,27,25,23,20,2]),
  (224, [301,55,6,1,108,220,106,218,230,104,216,102,214,327,100,212,325,98,210,323,96,208,321,94,206,319,92,204,317,90,202,315,88,200,313,86,198,311,84,196,309,82,194,307,80,4,5,228,304,207,281,261,203,127,296,201,125,294,199,123,292,197,121,290,195,119,288,193,117,286,191,115,284,189,113,282,187,111,280,185] ++ [109,278,183,107,276,181,105,274,179,103,272,177,101,270,175,99,268,236,248,116,190,265,93,112,264,244,2,56,73,222,146,184,239,144,182,237,142,180,235,140,178,233,138,176,231,136,174,229,134,172,227,132,170,225,130,168,223,128,166,221,126,164,219,124,162,217,122,160,215,120,158,213,118,156,3,22,209,78,95,226] ++ [154,20,188,165,163,161,159,157,155,153,151,149,147,145,143,141,139,137,135,114,152,133,129,169,150,148,76,58,19,60,57,75,53,50,48,46,44,42,40,38,36,34,32,30,28,26,24,74,54,51,49,47,45,43,41,39,37,35,33,31,29,27,25,23]),
  (225, [300,262,318,54,52,316,108,220,333,106,218,331,104,216,329,102,214,327,100,212,325,98,210,323,96,208,321,94,206,319,92,204,317,90,202,315,88,200,313,86,198,311,84,196,309,82,194,307,80,211,230,4,133,190,302,167,279,203,127,296,201,125,294,199,123,292,197,121,290,195,119,288,193,117,286,191,115,284,189,113] ++ [282,187,111,280,185,109,278,183,107,276,181,105,274,179,103,272,177,101,270,175,99,268,173,97,265,114,75,131,264,169,224,244,74,261,91,222,146,184,239,144,182,237,142,180,235,140,178,233,138,176,231,136,174,229,134,172,227,132,170,225,130,168,223,128,166,221,126,164,219,124,162,217,122,160,215,120,158,213,118,156] ++ [1,2,207,188,154,116,209,165,163,161,159,157,155,153,151,149,147,145,143,141,139,137,171,148,152,129,77,150,58,18,19,56,50,48,46,44,42,40,38,36,34,32,30,28,26,24,21,76,3,51,49,47,45,43,41,39,37,35,33,31,29,27,25,23,20])
]

set_option maxHeartbeats 2000000 in
private theorem baseTable_9_ok : baseTable_9.all (fun e => checkTiling3 e.1 (3 * e.1) e.2) = true := by
  decide +kernel

set_option maxHeartbeats 800000 in
def baseTable_10 : List (Nat × List Nat) := [
  (228, [54,224,186,337,222,316,108,220,333,106,218,331,104,216,329,102,214,327,100,212,325,98,210,323,96,208,321,94,206,319,92,204,317,90,202,315,88,200,313,86,198,311,84,196,309,82,194,307,80,4,135,266,209,207,131,205,260,298,203,127,296,201,125,294,199,123,292,197,121,290,195,119,288,193,117,286,191,115,284,189] ++ [113,282,187,111,280,185,109,278,183,107,276,181,105,274,179,103,272,177,101,270,175,99,268,287,2,171,93,244,246,264,55,74,262,148,72,241,146,184,239,144,182,237,142,180,235,140,178,233,138,176,231,136,174,229,134,172,227,132,170,225,130,168,223,128,166,221,126,164,219,124,162,217,122,160,215,120,158,213,118,156] ++ [250,78,59,249,188,228,226,133,169,165,163,161,159,157,155,153,151,149,147,145,143,141,139,137,192,56,95,150,152,60,58,52,50,48,46,44,42,40,38,36,34,32,30,28,26,24,22,18,75,73,51,49,47,45,43,41,39,37,35,33,31,29,27,25,23,3,19,20]),
  (229, [253,274,9,192,308,12,230,112,133,228,110,226,108,198,224,106,222,104,220,102,95,218,100,114,216,98,214,96,79,212,94,77,210,92,324,208,90,322,206,88,320,204,86,318,202,84,316,200,82,314,303,1,234,301,291,232,173,307,75,267,131,209,304,129,207,302,127,205,300,125,203,298,123,201,296,121,199,294,119,197] ++ [292,117,195,290,115,193,288,113,191,286,111,189,284,109,187,282,107,185,280,105,183,278,103,181,276,217,177,254,240,242,272,175,251,156,269,190,247,150,188,245,148,186,243,146,184,241,144,182,239,142,180,237,140,178,235,138,176,233,136,174,231,134,172,229,132,170,227,130,168,225,128,166,223,126,164,221,124,162,219,122] ++ [160,61,2,213,58,158,194,118,116,211,169,167,165,163,161,159,157,155,153,151,149,147,145,143,141,137,120,99,6,4,76,78,59,97,20,55,52,50,48,46,44,42,40,38,36,34,32,30,28,26,24,57,53,51,49,47,45,43,41,39,37,35,33,31,29,27,25,3,18]),
  (230, [2,253,310,307,230,112,55,228,110,179,226,108,99,224,106,293,222,104,175,220,102,232,218,100,285,216,98,330,214,96,328,212,94,326,210,92,324,208,90,322,206,88,320,204,86,318,202,84,316,200,82,314,139,236,273,177,78,271,213,76,309,289,75,131,209,304,129,207,302,127,205,300,125,203,298,123,201,296,121,199] ++ [294,119,197,292,117,195,290,115,193,288,113,191,286,111,189,284,109,187,282,107,185,280,105,183,278,103,181,276,3,244,242,272,59,156,251,133,268,190,247,150,188,245,148,186,243,146,184,241,144,182,239,142,180,237,140,178,235,138,176,233,136,174,231,134,172,229,132,170,227,130,168,225,128,166,223,126,164,221,124,162] ++ [219,122,4,83,215,61,118,57,194,171,169,167,165,163,161,159,157,155,153,151,149,147,145,143,141,192,58,10,79,97,137,20,135,95,77,18,54,52,50,48,46,44,42,40,38,36,34,32,30,28,26,24,21,1,53,51,49,47,45,43,41,39,37,35,33,31,29,27,25,19]),
  (232, [4,55,309,329,54,230,112,228,110,342,226,108,340,224,106,338,222,104,336,220,102,334,218,100,332,216,98,330,214,96,328,212,94,326,210,92,324,208,90,322,206,88,320,204,86,318,202,84,316,200,82,314,198,293,79,215,270,268,75,307,171,74,131,209,304,129,207,302,127,205,300,125,203,298,123,201,296,121,199,294] ++ [119,197,292,117,195,290,115,193,288,113,191,286,111,189,284,109,187,282,107,185,280,105,183,278,103,181,276,120,273,177,196,252,135,137,58,173,269,133,190,247,150,188,245,148,186,243,146,184,241,144,182,239,142,180,237,140,178,235,138,176,233,136,174,231,134,172,229,132,170,227,130,168,225,128,166,223,126,164,221,124] ++ [162,219,122,1,158,139,175,20,232,156,192,211,169,167,165,163,161,159,157,155,153,151,149,147,145,143,141,116,60,57,152,118,77,97,59,19,52,50,48,46,44,42,40,38,36,34,32,30,28,26,24,22,78,3,53,51,49,47,45,43,41,39,37,35,33,31,29,27,25,23,2,18]),
  (252, [250,62,331,352,60,143,120,244,369,118,242,367,116,240,365,114,238,363,112,236,361,110,234,359,108,232,357,106,230,355,104,228,353,102,226,351,100,224,349,98,222,347,96,220,345,94,218,343,92,216,341,90,214,339,88,212,233,2,210,252,333,288,330,225,141,328,223,139,326,221,137,324,219,135,322,217,133,320,215,131] ++ [318,213,129,316,211,127,314,209,125,312,207,123,310,205,121,308,203,119,306,201,117,304,199,115,302,197,113,300,195,111,298,193,109,296,86,317,128,272,313,291,84,271,292,208,269,80,267,162,204,265,160,202,263,158,200,261,156,198,259,154,196,257,152,194,255,150,192,253,148,190,251,146,188,249,144,186,247,142,184,245] ++ [140,182,243,138,180,241,136,178,239,134,176,237,132,174,235,130,172,87,274,23,147,145,270,166,103,63,187,185,183,181,179,177,175,173,171,169,167,165,163,161,159,157,155,153,151,189,126,124,64,85,22,58,56,54,52,50,48,46,44,42,40,38,36,34,32,30,28,26,105,20,83,1,57,55,53,51,49,47,45,43] ++ [41,39,37,35,33,31,29,27,25,21,24,3])
]

set_option maxHeartbeats 2000000 in
private theorem baseTable_10_ok : baseTable_10.all (fun e => checkTiling3 e.1 (3 * e.1) e.2) = true := by
  decide +kernel

set_option maxHeartbeats 800000 in
def baseTable_11 : List (Nat × List Nat) := [
  (253, [128,341,149,60,278,361,254,124,61,252,122,12,250,120,111,248,118,132,246,116,107,244,114,242,112,277,240,110,315,238,108,176,236,106,234,104,360,232,102,358,230,100,356,228,98,354,226,96,352,224,94,350,222,92,348,220,90,346,5,174,333,321,235,319,340,83,145,231,336,143,229,334,141,227,332,139,225,330,137,223] ++ [328,135,221,326,133,219,324,131,217,322,129,215,320,127,213,318,125,211,316,123,209,314,121,207,312,119,205,310,117,203,308,115,201,306,113,199,304,270,239,300,172,64,170,296,297,210,273,166,208,271,164,206,269,162,204,267,160,202,265,158,200,263,156,198,261,154,196,259,152,194,257,150,192,255,148,190,253,146,188,251] ++ [144,186,249,142,184,247,140,182,245,138,180,243,136,178,241,134,3,153,91,66,193,67,85,214,86,187,185,183,181,179,177,175,173,171,169,167,165,163,161,159,157,155,75,109,9,63,168,147,65,88,130,23,105,21,62,58,56,54,52,50,48,46,44,42,40,38,36,34,32,30,28,26,84,1,59,57,55,53,51,49] ++ [47,45,43,41,39,37,35,33,31,29,27,2,22]),
  (254, [280,63,64,342,340,6,254,124,60,252,122,250,120,111,248,118,246,116,365,244,114,128,242,112,277,240,110,366,238,108,364,236,106,362,234,104,360,232,102,358,230,100,356,228,98,354,226,96,352,224,94,350,222,92,348,220,90,346,218,4,151,237,149,319,338,145,231,336,143,229,334,141,227,332,139,225,330,137,223,328] ++ [135,221,326,133,219,324,131,217,322,129,215,320,127,213,318,125,211,316,123,209,314,121,207,312,119,205,310,117,203,308,115,201,306,113,199,304,268,239,301,299,66,256,298,276,212,297,126,210,273,166,208,271,164,206,269,162,204,267,160,202,265,158,200,263,156,198,261,154,196,259,152,194,257,150,192,255,148,190,253,146] ++ [188,251,144,186,249,142,184,247,140,182,245,138,180,243,136,178,241,134,93,25,174,91,109,21,235,214,130,187,185,183,181,179,177,175,173,171,169,167,165,163,161,159,157,155,85,170,62,132,193,107,105,147,2,65,1,58,56,54,52,50,48,46,44,42,40,38,36,34,32,30,28,26,24,20,61,59,57,55,53,51] ++ [49,47,45,43,41,39,37,35,33,31,29,27,3,23]),
  (256, [4,61,341,363,60,254,124,252,122,378,250,120,376,248,118,374,246,116,372,244,114,370,242,112,368,240,110,366,238,108,364,236,106,362,234,104,360,232,102,358,230,100,356,228,98,354,226,96,352,224,94,350,222,92,348,220,90,346,218,323,87,237,298,296,83,339,189,82,145,231,336,143,229,334,141,227,332,139,225,330] ++ [137,223,328,135,221,326,133,219,324,131,217,322,129,215,320,127,213,318,125,211,316,123,209,314,121,207,312,119,205,310,117,203,308,115,201,306,113,199,304,132,301,195,216,278,149,151,64,191,297,147,210,273,166,208,271,164,206,269,162,204,267,160,202,265,158,200,263,156,198,261,154,196,259,152,194,257,150,192,255,148] ++ [190,253,146,188,251,144,186,249,142,184,247,140,182,245,138,180,243,136,178,241,134,1,174,153,193,22,256,172,212,233,187,185,183,181,179,177,175,173,171,169,167,165,163,161,159,157,155,128,66,63,168,130,85,107,65,21,58,56,54,52,50,48,46,44,42,40,38,36,34,32,30,28,26,24,86,3,59,57,55,53] ++ [51,49,47,45,43,41,39,37,35,33,31,29,27,25,2,20]),
  (276, [274,68,363,386,66,157,132,268,405,130,266,403,128,264,401,126,262,399,124,260,397,122,258,395,120,256,393,118,254,391,116,252,389,114,250,387,112,248,385,110,246,383,108,244,381,106,242,379,104,240,377,102,238,375,100,236,373,98,234,371,96,232,255,2,230,276,365,316,362,247,155,360,245,153,358,243,151,356,241,149] ++ [354,239,147,352,237,145,350,235,143,348,233,141,346,231,139,344,229,137,342,227,135,340,225,133,338,223,131,336,221,129,334,219,127,332,217,125,330,215,123,328,213,121,326,211,119,324,94,347,140,298,343,319,92,297,320,228,295,88,293,178,224,291,176,222,289,174,220,287,172,218,285,170,216,283,168,214,281,166,212,279] ++ [164,210,277,162,208,275,160,206,273,158,204,271,156,202,269,154,200,267,152,198,265,150,196,263,148,194,261,146,192,259,144,190,257,142,188,95,300,25,161,159,296,182,113,69,205,203,201,199,197,195,193,191,189,187,185,183,181,179,177,175,173,171,169,167,165,207,138,136,70,93,24,64,62,60,58,56,54,52,50,48] ++ [46,44,42,40,38,36,34,32,30,28,115,22,91,1,63,61,59,57,55,53,51,49,47,45,43,41,39,37,35,33,31,29,27,23,26,3]),
  (277, [4,330,9,374,67,278,136,276,134,274,132,215,272,130,6,270,128,268,126,266,124,304,264,122,262,120,138,260,118,391,258,116,396,256,114,394,254,112,392,252,110,390,250,108,388,248,106,386,246,104,384,244,102,382,242,100,380,240,98,378,238,213,363,95,375,282,327,209,349,371,322,159,253,368,157,251,366,155,249,364] ++ [153,247,362,151,245,360,149,243,358,147,241,356,145,239,354,143,237,352,141,235,350,139,233,348,137,231,346,135,229,344,133,227,342,131,225,340,129,223,338,127,221,336,125,219,334,123,217,332,294,261,119,329,290,328,234,2,140,302,325,230,299,182,228,297,180,226,295,178,224,293,176,222,291,174,220,289,172,218,287,170] ++ [216,285,168,214,283,166,212,281,164,210,279,162,208,277,160,206,275,158,204,273,156,202,271,154,200,269,152,198,267,150,196,265,148,194,263,146,192,99,167,259,1,69,25,232,70,205,203,201,199,197,195,193,191,189,187,185,183,181,179,177,175,173,171,169,105,211,186,5,163,93,96,22,72,73,92,91,68,64,62,60] ++ [58,56,54,52,50,48,46,44,42,40,38,36,34,32,30,28,23,65,63,61,59,57,55,53,51,49,47,45,43,41,39,37,35,33,31,29,24])
]

set_option maxHeartbeats 2000000 in
private theorem baseTable_11_ok : baseTable_11.all (fun e => checkTiling3 e.1 (3 * e.1) e.2) = true := by
  decide +kernel

set_option maxHeartbeats 800000 in
def baseTable_12 : List (Nat × List Nat) := [
  (278, [282,328,373,68,69,6,278,136,66,276,134,274,132,121,272,130,270,128,144,268,126,397,266,124,257,264,122,402,262,120,400,260,118,398,258,116,396,256,114,394,254,112,392,252,110,390,250,108,388,248,106,386,246,104,384,244,102,382,242,100,380,240,98,378,238,5,329,236,374,324,322,159,253,368,157,251,366,155,249,364] ++ [153,247,362,151,245,360,149,243,358,147,241,356,145,239,354,143,237,352,141,235,350,139,233,348,137,231,346,135,229,344,133,227,342,131,225,340,129,223,338,127,221,336,125,219,334,123,217,332,97,330,292,305,213,303,304,326,209,138,325,230,299,182,228,297,180,226,295,178,224,293,176,222,291,174,220,289,172,218,287,170] ++ [216,285,168,214,283,166,212,281,164,210,279,162,208,277,160,206,275,158,204,273,156,202,271,154,200,269,152,198,267,150,196,265,148,194,263,146,1,259,2,280,234,165,188,73,25,205,203,201,199,197,195,193,191,189,187,185,183,181,179,177,175,173,171,169,23,186,70,117,4,94,91,184,96,140,24,92,64,62,60,58] ++ [56,54,52,50,48,46,44,42,40,38,36,34,32,30,28,22,3,67,65,63,61,59,57,55,53,51,49,47,45,43,41,39,37,35,33,31,29,26]),
  (280, [4,67,373,397,66,278,136,276,134,414,274,132,412,272,130,410,270,128,408,268,126,406,266,124,404,264,122,402,262,120,400,260,118,398,258,116,396,256,114,394,254,112,392,252,110,390,250,108,388,248,106,386,246,104,384,244,102,382,242,100,380,240,98,378,238,353,95,259,326,324,91,371,207,90,159,253,368,157,251,366] ++ [155,249,364,153,247,362,151,245,360,149,243,358,147,241,356,145,239,354,143,237,352,141,235,350,139,233,348,137,231,346,135,229,344,133,227,342,131,225,340,129,223,338,127,221,336,125,219,334,123,217,332,144,329,213,236,304,163,165,70,209,325,161,230,299,182,228,297,180,226,295,178,224,293,176,222,291,174,220,289,172] ++ [218,287,170,216,285,168,214,283,166,212,281,164,210,279,162,208,277,160,206,275,158,204,273,156,202,271,154,200,269,152,198,267,150,196,265,148,194,263,146,1,190,167,211,24,280,188,232,255,205,203,201,199,197,195,193,191,189,187,185,183,181,179,177,175,173,171,169,140,72,69,184,142,93,117,71,23,64,62,60,58] ++ [56,54,52,50,48,46,44,42,40,38,36,34,32,30,28,26,94,3,65,63,61,59,57,55,53,51,49,47,45,43,41,39,37,35,33,31,29,27,2,22]),
  (302, [74,75,431,330,405,3,302,148,300,146,298,144,6,296,142,233,294,140,292,138,231,290,136,288,134,438,286,132,436,284,130,434,282,128,432,280,126,430,278,124,428,276,122,426,274,120,424,272,118,422,270,116,420,268,114,418,266,112,416,264,110,414,262,108,412,260,106,410,258,283,4,354,101,379,100,352,173,275,400,171] ++ [273,398,169,271,396,167,269,394,165,267,392,163,265,390,161,263,388,159,261,386,157,259,384,155,257,382,153,255,380,151,253,378,149,251,376,147,249,374,145,247,372,143,245,370,141,243,368,139,241,366,137,239,364,135,237,362,133,235,360,318,333,316,1,331,77,2,353,250,325,198,248,323,196,246,321,194,244,319,192,242] ++ [317,190,240,315,188,238,313,186,236,311,184,234,309,182,232,307,180,230,305,178,228,303,176,226,301,174,224,299,172,222,297,170,220,295,168,218,293,166,216,291,164,214,289,162,212,287,160,210,285,158,208,29,281,129,105,152,254,80,279,154,127,277,223,221,219,217,215,213,211,209,207,205,203,201,199,197,195,193,191,189] ++ [187,185,183,177,24,102,156,229,78,175,125,179,103,150,79,76,70,68,66,64,62,60,58,56,54,52,50,48,46,44,42,40,38,36,34,32,30,26,99,73,71,69,67,65,63,61,59,57,55,53,51,49,47,45,43,41,39,37,35,33,31,28]),
  (304, [4,73,405,431,72,302,148,300,146,450,298,144,448,296,142,446,294,140,444,292,138,442,290,136,440,288,134,438,286,132,436,284,130,434,282,128,432,280,126,430,278,124,428,276,122,426,274,120,424,272,118,422,270,116,420,268,114,418,266,112,416,264,110,414,262,108,412,260,106,410,258,383,103,281,354,352,99,403,225,98] ++ [173,275,400,171,273,398,169,271,396,167,269,394,165,267,392,163,265,390,161,263,388,159,261,386,157,259,384,155,257,382,153,255,380,151,253,378,149,251,376,147,249,374,145,247,372,143,245,370,141,243,368,139,241,366,137,239,364,135,237,362,133,235,360,156,357,231,256,330,177,179,76,227,353,175,250,325,198,248,323,196] ++ [246,321,194,244,319,192,242,317,190,240,315,188,238,313,186,236,311,184,234,309,182,232,307,180,230,305,178,228,303,176,226,301,174,224,299,172,222,297,170,220,295,168,218,293,166,216,291,164,214,289,162,212,287,160,210,285,158,1,206,181,229,26,304,204,252,277,223,221,219,217,215,213,211,209,207,205,203,201,199,197] ++ [195,193,191,189,187,185,183,152,78,75,200,154,101,127,77,25,70,68,66,64,62,60,58,56,54,52,50,48,46,44,42,40,38,36,34,32,30,28,102,3,71,69,67,65,63,61,59,57,55,53,51,49,47,45,43,41,39,37,35,33,31,29,2,24])
]

set_option maxHeartbeats 2000000 in
private theorem baseTable_12_ok : baseTable_12.all (fun e => checkTiling3 e.1 (3 * e.1) e.2) = true := by
  decide +kernel

set_option maxHeartbeats 800000 in
def baseTable_13 : List (Nat × List Nat) := [
  (328, [4,79,437,465,78,326,160,324,158,486,322,156,484,320,154,482,318,152,480,316,150,478,314,148,476,312,146,474,310,144,472,308,142,470,306,140,468,304,138,466,302,136,464,300,134,462,298,132,460,296,130,458,294,128,456,292,126,454,290,124,452,288,122,450,286,120,448,284,118,446,282,116,444,280,114,442,278,413,111,303] ++ [382,380,107,435,243,106,187,297,432,185,295,430,183,293,428,181,291,426,179,289,424,177,287,422,175,285,420,173,283,418,171,281,416,169,279,414,167,277,412,165,275,410,163,273,408,161,271,406,159,269,404,157,267,402,155,265,400,153,263,398,151,261,396,149,259,394,147,257,392,145,255,390,143,253,388,168,385,249,276,356] ++ [191,193,82,245,381,189,270,351,214,268,349,212,266,347,210,264,345,208,262,343,206,260,341,204,258,339,202,256,337,200,254,335,198,252,333,196,250,331,194,248,329,192,246,327,190,244,325,188,242,323,186,240,321,184,238,319,182,236,317,180,234,315,178,232,313,176,230,311,174,228,309,172,226,307,170,1,222,195,247,28] ++ [328,220,272,299,241,239,237,235,233,231,229,227,225,223,221,219,217,215,213,211,209,207,205,203,201,199,197,164,84,81,216,166,109,137,83,27,76,74,72,70,68,66,64,62,60,58,56,54,52,50,48,46,44,42,40,38,36,34,32,30,110,3,77,75,73,71,69,67,65,63,61,59,57,55,53,51,49,47,45,43] ++ [41,39,37,35,33,31,2,26])
]

set_option maxHeartbeats 2000000 in
private theorem baseTable_13_ok : baseTable_13.all (fun e => checkTiling3 e.1 (3 * e.1) e.2) = true := by
  decide +kernel

def baseTable : List (Nat × List Nat) := baseTable_0 ++ baseTable_1 ++ baseTable_2 ++ baseTable_3 ++ baseTable_4 ++ baseTable_5 ++ baseTable_6 ++ baseTable_7 ++ baseTable_8 ++ baseTable_9 ++ baseTable_10 ++ baseTable_11 ++ baseTable_12 ++ baseTable_13

theorem baseTable_ok : baseTable.all (fun e => checkTiling3 e.1 (3 * e.1) e.2) = true := by
  simp only [baseTable, List.all_append, Bool.and_eq_true, baseTable_0_ok, baseTable_1_ok, baseTable_2_ok, baseTable_3_ok, baseTable_4_ok, baseTable_5_ok, baseTable_6_ok, baseTable_7_ok, baseTable_8_ok, baseTable_9_ok, baseTable_10_ok, baseTable_11_ok, baseTable_12_ok, baseTable_13_ok, and_self]


def smallMaxD : List (Nat × Nat) := smallTable.map (fun e => (e.1, e.2.1))
def baseNs : List Nat := baseTable.map Prod.fst

def canCoverSmall (n : Nat) : Bool :=
  baseNs.any (fun k => k == n) ||
  (List.range 20).any (fun q =>
    4 ≤ q &&
    (n == 24 * q - 7 ||
     n == 24 * q + 10 ||
     smallMaxD.any (fun p => p.2 < 2 * q - 1 && (n == p.1 + (24 * q - 7) || n == p.1 + (24 * q + 10)))))

theorem range_43_328_ok : (List.range' 43 286).all canCoverSmall = true := by
  decide +kernel

theorem hasTiling_of_canCoverSmall (n : Nat) (h : canCoverSmall n = true) :
    HasPerfectRhythmicTiling 3 n := by
  unfold canCoverSmall at h
  rw [Bool.or_eq_true] at h
  rcases h with hbase | hfam
  · rw [List.any_eq_true] at hbase
    obtain ⟨k, hk, hkn⟩ := hbase
    have heq : k = n := by simpa using hkn
    subst heq
    obtain ⟨e, he, hfst⟩ := List.mem_map.mp hk
    have hck := (List.all_eq_true.mp baseTable_ok) e he
    rw [← hfst]
    exact hasTiling_of_bounds le_rfl (hasTilingBounds_of_check3 e.1 (3 * e.1) e.2 hck)
  · rw [List.any_eq_true] at hfam
    obtain ⟨q, _, hq⟩ := hfam
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hq
    obtain ⟨hq4, (rfl | rfl) | hsm⟩ := hq
    · exact hasTiling_of_minDiff (by omega) (even_family q hq4)
    · exact hasTiling_of_minDiff (by omega) (odd_family q hq4)
    · rw [List.any_eq_true] at hsm
      obtain ⟨p, hp, hcond⟩ := hsm
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hmd, rfl | rfl⟩ := hcond
      · obtain ⟨e, he, hpe⟩ := List.mem_map.mp hp
        have hst : HasTilingBounds p.1 1 p.2 :=
          hasTilingBounds_of_smallTable p.1 p.2 ⟨e.2.2, by rcases e with ⟨m, hi, ds⟩; simp at hpe; rcases hpe with ⟨rfl, rfl⟩; exact he⟩
        exact glue hmd hst (even_family q hq4)
      · obtain ⟨e, he, hpe⟩ := List.mem_map.mp hp
        have hst : HasTilingBounds p.1 1 p.2 :=
          hasTilingBounds_of_smallTable p.1 p.2 ⟨e.2.2, by rcases e with ⟨m, hi, ds⟩; simp at hpe; rcases hpe with ⟨rfl, rfl⟩; exact he⟩
        exact glue hmd hst (odd_family q hq4)

theorem hasTiling_ge_329 (n : Nat) (hn : 329 ≤ n) : HasPerfectRhythmicTiling 3 n := by
  have hmod_lt : n % 24 < 24 := Nat.mod_lt n (by decide)
  set q := n / 24
  have hdiv : n = 24 * q + n % 24 := (Nat.div_add_mod n 24).symm
  interval_cases hr : n % 24
  · have hn_eq : n = 7 + (24 * (q) - 7) := by omega
    rw [hn_eq]; exact glue (hi := 9) (by omega)
      (hasTilingBounds_of_smallTable 7 9 ⟨(smallTable[2]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 2 < smallTable.length)⟩)
      (even_family (q) (by omega))
  · have hn_eq : n = 8 + (24 * (q) - 7) := by omega
    rw [hn_eq]; exact glue (hi := 9) (by omega)
      (hasTilingBounds_of_smallTable 8 9 ⟨(smallTable[3]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 3 < smallTable.length)⟩)
      (even_family (q) (by omega))
  · have hn_eq : n = 9 + (24 * (q) - 7) := by omega
    rw [hn_eq]; exact glue (hi := 9) (by omega)
      (hasTilingBounds_of_smallTable 9 9 ⟨(smallTable[4]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 4 < smallTable.length)⟩)
      (even_family (q) (by omega))
  · have hn_eq : n = 10 + (24 * (q) - 7) := by omega
    rw [hn_eq]; exact glue (hi := 10) (by omega)
      (hasTilingBounds_of_smallTable 10 10 ⟨(smallTable[5]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 5 < smallTable.length)⟩)
      (even_family (q) (by omega))
  · have hn_eq : n = 11 + (24 * (q) - 7) := by omega
    rw [hn_eq]; exact glue (hi := 11) (by omega)
      (hasTilingBounds_of_smallTable 11 11 ⟨(smallTable[6]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 6 < smallTable.length)⟩)
      (even_family (q) (by omega))
  · have hn_eq : n = 12 + (24 * (q) - 7) := by omega
    rw [hn_eq]; exact glue (hi := 13) (by omega)
      (hasTilingBounds_of_smallTable 12 13 ⟨(smallTable[7]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 7 < smallTable.length)⟩)
      (even_family (q) (by omega))
  · have hn_eq : n = 13 + (24 * (q) - 7) := by omega
    rw [hn_eq]; exact glue (hi := 14) (by omega)
      (hasTilingBounds_of_smallTable 13 14 ⟨(smallTable[8]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 8 < smallTable.length)⟩)
      (even_family (q) (by omega))
  · have hn_eq : n = 14 + (24 * (q) - 7) := by omega
    rw [hn_eq]; exact glue (hi := 16) (by omega)
      (hasTilingBounds_of_smallTable 14 16 ⟨(smallTable[9]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 9 < smallTable.length)⟩)
      (even_family (q) (by omega))
  · have hn_eq : n = 15 + (24 * (q) - 7) := by omega
    rw [hn_eq]; exact glue (hi := 17) (by omega)
      (hasTilingBounds_of_smallTable 15 17 ⟨(smallTable[10]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 10 < smallTable.length)⟩)
      (even_family (q) (by omega))
  · have hn_eq : n = 16 + (24 * (q) - 7) := by omega
    rw [hn_eq]; exact glue (hi := 18) (by omega)
      (hasTilingBounds_of_smallTable 16 18 ⟨(smallTable[11]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 11 < smallTable.length)⟩)
      (even_family (q) (by omega))
  · have hn_eq : n = 24 * (q) + 10 := by omega
    rw [hn_eq]; exact hasTiling_of_minDiff (by omega) (odd_family (q) (by omega))
  · have hn_eq : n = 1 + (24 * (q) + 10) := by omega
    rw [hn_eq]; exact glue (hi := 1) (by omega)
      (hasTilingBounds_of_smallTable 1 1 ⟨(smallTable[0]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 0 < smallTable.length)⟩)
      (odd_family (q) (by omega))
  · have hn_eq : n = 19 + (24 * (q) - 7) := by omega
    rw [hn_eq]; exact glue (hi := 21) (by omega)
      (hasTilingBounds_of_smallTable 19 21 ⟨(smallTable[14]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 14 < smallTable.length)⟩)
      (even_family (q) (by omega))
  · have hn_eq : n = 20 + (24 * (q) - 7) := by omega
    rw [hn_eq]; exact glue (hi := 22) (by omega)
      (hasTilingBounds_of_smallTable 20 22 ⟨(smallTable[15]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 15 < smallTable.length)⟩)
      (even_family (q) (by omega))
  · have hn_eq : n = 21 + (24 * (q) - 7) := by omega
    rw [hn_eq]; exact glue (hi := 23) (by omega)
      (hasTilingBounds_of_smallTable 21 23 ⟨(smallTable[16]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 16 < smallTable.length)⟩)
      (even_family (q) (by omega))
  · have hn_eq : n = 5 + (24 * (q) + 10) := by omega
    rw [hn_eq]; exact glue (hi := 7) (by omega)
      (hasTilingBounds_of_smallTable 5 7 ⟨(smallTable[1]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 1 < smallTable.length)⟩)
      (odd_family (q) (by omega))
  · have hn_eq : n = 23 + (24 * (q) - 7) := by omega
    rw [hn_eq]; exact glue (hi := 25) (by omega)
      (hasTilingBounds_of_smallTable 23 25 ⟨(smallTable[18]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 18 < smallTable.length)⟩)
      (even_family (q) (by omega))
  · have hn_eq : n = 24 * (q + 1) - 7 := by omega
    rw [hn_eq]; exact hasTiling_of_minDiff (by omega) (even_family (q + 1) (by omega))
  · have hn_eq : n = 1 + (24 * (q + 1) - 7) := by omega
    rw [hn_eq]; exact glue (hi := 1) (by omega)
      (hasTilingBounds_of_smallTable 1 1 ⟨(smallTable[0]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 0 < smallTable.length)⟩)
      (even_family (q + 1) (by omega))
  · have hn_eq : n = 9 + (24 * (q) + 10) := by omega
    rw [hn_eq]; exact glue (hi := 9) (by omega)
      (hasTilingBounds_of_smallTable 9 9 ⟨(smallTable[4]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 4 < smallTable.length)⟩)
      (odd_family (q) (by omega))
  · have hn_eq : n = 10 + (24 * (q) + 10) := by omega
    rw [hn_eq]; exact glue (hi := 10) (by omega)
      (hasTilingBounds_of_smallTable 10 10 ⟨(smallTable[5]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 5 < smallTable.length)⟩)
      (odd_family (q) (by omega))
  · have hn_eq : n = 11 + (24 * (q) + 10) := by omega
    rw [hn_eq]; exact glue (hi := 11) (by omega)
      (hasTilingBounds_of_smallTable 11 11 ⟨(smallTable[6]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 6 < smallTable.length)⟩)
      (odd_family (q) (by omega))
  · have hn_eq : n = 5 + (24 * (q + 1) - 7) := by omega
    rw [hn_eq]; exact glue (hi := 7) (by omega)
      (hasTilingBounds_of_smallTable 5 7 ⟨(smallTable[1]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 1 < smallTable.length)⟩)
      (even_family (q + 1) (by omega))
  · have hn_eq : n = 13 + (24 * (q) + 10) := by omega
    rw [hn_eq]; exact glue (hi := 14) (by omega)
      (hasTilingBounds_of_smallTable 13 14 ⟨(smallTable[8]'(by decide)).2.2, List.getElem_mem (l := smallTable) (by decide : 8 < smallTable.length)⟩)
      (odd_family (q) (by omega))

end H1Proof

theorem OMA.solution : OMA.R_perfect_rhythmic_tilings_least_thresholds_R1.H1 := by
  intro n hn
  by_cases hbig : 329 ≤ n
  · exact H1Proof.hasTiling_ge_329 n hbig
  · have hmem : n ∈ List.range' 43 286 := by
      rw [List.mem_range'_1]; omega
    exact H1Proof.hasTiling_of_canCoverSmall n
      ((List.all_eq_true.mp H1Proof.range_43_328_ok) n hmem)
