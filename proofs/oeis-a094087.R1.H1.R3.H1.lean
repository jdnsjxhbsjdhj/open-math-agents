import OMAReductions.R_oeis_a094087_R1_H1_R3

-- Credit: @billylubanski with Codex (GPT-6).

/-!
# Transfer of line excess via adjacent and companion centers in A094087
Credit: @billylubanski with Codex (GPT-6). A094087 was stated by Sudharsan
Rajendiran, from Richard Bean's conjecture. Our isolated double-row rule,
the use of both axes and a clipped potential build on @bug2k4,
TwoDirections.md, commit 4df77362174dbf13cc3fb45929f504b4c878af0e of
bug2k4/lefttosolve-research. The seven-row rule adds a second transferable
pattern. The resulting bound is weaker than the conjecture for large sides.
-/
namespace TorusBase
open Finset OMA.S_oeis_a094087
private abbrev L := ZMod 11
private abbrev Plane := L → L → ℤ

/- The four occupied excess rows after moving the unique triple slack to index zero. -/
private def b₀ (i : L) : ℤ := if i.val = 1 ∨ i.val = 4 ∨ i.val = 7 ∨ i.val = 10 then 1 else 0
private def ρ (i : L) : ℤ := if i = 0 then 1 else 2 * b₀ i

/- Integer lifts modulo 23. The vectors c = 11 + 3t and s lift
   8^i + 3^i and (8^i - 3^i)/5. Their neighbor sums equal 11 times the
   respective vectors modulo 23. The lifts also give s = 1+t modulo 2. -/
private def t (i : L) : ℤ :=
  match i.val with
  | 0 => -3
  | 1 | 10 => 0
  | 2 | 9 => -10
  | 3 | 8 => -8
  | 4 | 7 => 1
  | _ => 6

private def s (i : L) : ℤ :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 11
  | 3 => 5
  | 4 => -2
  | 5 => 19
  | 6 => -19
  | 7 => 2
  | 8 => -5
  | 9 => -11
  | _ => -1

private def c (i : L) : ℤ := 11 + 3*t i

private def Mode (u : L → ℤ) : Prop :=
  ∀ i : L, 23 ∣ (u (i-1) + u (i+1) - 11*u i)

private lemma mode_c : Mode c := by unfold Mode; decide
private lemma mode_s : Mode s := by unfold Mode; decide
private lemma parity : ∀ i : L, 2 ∣ (s i - 1 - t i) := by decide

private lemma profile_id : ∀ i : L,
    b₀ (i-1) + b₀ i + b₀ (i+1) = 1 + (if i=0 then 1 else 0) ∧
    b₀ (i-1) + 3*b₀ i + b₀ (i+1) - 1 = ρ i := by decide

private lemma table :
    (∑ i, ρ i) = 9 ∧ (∑ i, ρ i * t i) = 1 ∧ (∑ i, ρ i * s i) = 0 ∧
    (∑ i, ρ i * t i ^ 2) = 13 ∧ (∑ i, ρ i * s i ^ 2) = 20 ∧
    23 ∣ (∑ i, c i) ∧ 23 ∣ (∑ i, s i) := by decide

private lemma shift (u : L → ℤ) (a : L) :
    ∑ i, u (i+a) = ∑ i, u i := Equiv.sum_comp (Equiv.addRight a) u

private lemma shift_sub (u : L → ℤ) (a : L) :
    ∑ i, u (i-a) = ∑ i, u i := by
  simpa only [sub_eq_add_neg] using shift u (-a)

private lemma rigid (x : L → ℤ) (hx : ∀ i,
    x (i-1) + x i + x (i+1) = 1 + (if i=0 then 1 else 0)) : x = b₀ := by
  let z := fun i => x i - b₀ i
  have hz (i : L) : z (i-1) + z i + z (i+1) = 0 := by
    dsimp [z]
    linarith [(profile_id i).1, hx i]
  have p (i : L) : z (i+3) = z i := by
    have h := hz (i+1)
    have k := hz (i+2)
    rw [add_sub_cancel_right, show i+1+1 = i+2 by ring] at h
    rw [show i+2-1 = i+1 by ring, show i+2+1 = i+3 by ring] at k
    omega
  have q (i : L) : z (i+1) = z i := by
    have a : ∀ j : L, j+1 = j+3+3+3+3 := by decide
    rw [a i, p, p, p, p]
  funext i
  have k := hz i
  have h := q (i-1)
  rw [sub_add_cancel] at h
  rw [q, ← h] at k
  dsimp [z] at k
  omega

/-- A cover of size at most 26 has only one line profile up to rotation.
    Count positive lines, their excess, and the deficit of negative lines. -/
private lemma profile (h : L → ℤ) (ht : ∑ i, h i ≤ 4)
    (hw : ∀ i, 0 ≤ h (i-1) + 3*h i + h (i+1) - 1) :
    ∃ a, ∀ i : L, h (a+i-1) + 3*h (a+i) + h (a+i+1) - 1 = ρ i := by
  let b := fun i => if 0 < h i then (1:ℤ) else 0
  let e := fun i => max (h i-1) 0
  let d := fun i => max (-h i) 0
  have H (i : L) : 0 ≤ b i ∧ b i ≤ 1 ∧ 0 ≤ e i ∧ 0 ≤ d i ∧
      h i = b i + e i - d i ∧ (0 < d i → b i = 0 ∧ e i = 0) ∧
      (0 < e i → b i = 1) := by
    dsimp [b, e, d]
    split <;> omega
  let B := fun i => b (i-1) + b i + b (i+1) - 1
  let E := fun i => e (i-1) + e (i+1) - 2*d i
  have loc (i : L) : 0 ≤ B i ∧ 0 ≤ E i ∧ (E i = 0 → 0 < d i → 0 < B i) := by
    have h₁ := H (i-1)
    have h₂ := H i
    have h₃ := H (i+1)
    have h₄ := hw i
    dsimp only [B, E]
    omega
  have HB : (∑ i, B i) = 3*(∑ i, b i)-11 := by
    simp only [B, sum_sub_distrib, sum_add_distrib, shift, shift_sub, sum_const,
      card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have HE : (∑ i, E i) = 2*(∑ i, e i)-2*(∑ i, d i) := by
    simp only [E, sum_sub_distrib, sum_add_distrib, shift, shift_sub, ← mul_sum]
    ring
  have sumH : (∑ i, h i) = (∑ i, b i) + (∑ i, e i) - ∑ i, d i := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => (H i).2.2.2.2.1
  have hB : 0 ≤ ∑ i, B i := sum_nonneg fun i _ => (loc i).1
  have hE : 0 ≤ ∑ i, E i := sum_nonneg fun i _ => (loc i).2.1
  have B1 : ∑ i, B i = 1 := by omega
  have E0 (i : L) : E i = 0 :=
    (sum_eq_zero_iff_of_nonneg (s := univ) (f := E) (fun j _ => (loc j).2.1)).mp
      (by omega) i (mem_univ i)
  obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ i, B i ≠ 0 by omega)
  have Ba (i : L) : B i = if i = a then 1 else 0 := by
    have hs : ∑ j, (B j - if j = a then 1 else 0) = 0 := by
      rw [sum_sub_distrib, B1]
      simp
    have hn (j : L) (_ : j ∈ (univ : Finset L)) :
        0 ≤ B j - if j = a then 1 else 0 := by
      split
      · subst j; have := (loc a).1; omega
      · exact sub_nonneg.mpr (loc j).1
    exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp hs i (mem_univ i))
  have marked (i : L) (hi : 0 < d i) : i = a := by
    have k := (loc i).2.2 (E0 i) hi
    by_contra hn
    simp [Ba, hn] at k
  have noE (i : L) : e i = 0 := by
    have p := E0 (i-1)
    have q := E0 (i+1)
    dsimp only [E] at p q
    rw [sub_add_cancel] at p
    rw [add_sub_cancel_right] at q
    have hp := H (i-1-1)
    have hq := H (i+1+1)
    have hi := H i
    by_contra hc
    have he := (marked (i-1) (by omega)).trans (marked (i+1) (by omega)).symm
    exact (show ∀ j : L, j-1 ≠ j+1 by decide) i he
  have hb (i : L) : h i = b i := by
    have p := E0 i
    dsimp only [E] at p
    rw [noE, noE] at p
    have q := H i
    have := noE i
    omega
  have key : (fun i => h (a+i)) = b₀ := by
    apply rigid
    intro i
    have p := Ba (a+i)
    simp only [B, add_eq_left] at p
    rw [← add_sub_assoc a i 1, ← add_assoc a i 1, hb, hb, hb]
    omega
  refine ⟨a, fun i => ?_⟩
  rw [add_sub_assoc a i 1, add_assoc a i 1]
  simpa only [← key] using (profile_id i).2

private def wt (f : Plane) (i j : L) : ℤ :=
  f i j + f i (j-1) + f i (j+1) + f (i-1) j + f (i+1) j - 1

private lemma swap_wt (f : Plane) (i j : L) : wt (Function.swap f) i j = wt f j i := by
  simp only [wt, Function.swap]
  ring

private lemma rows (f : Plane) (hf : ∀ i j, 0 ≤ wt f i j) (ht : ∑ i, ∑ j, f i j ≤ 26) :
    ∃ a, ∀ i, ∑ j, wt f (a+i) j = ρ i := by
  let h := fun i => (∑ j, f i j) - 2
  have he (i : L) : ∑ j, wt f i j = h (i-1) + 3*h i + h (i+1) - 1 := by
    simp only [wt, h, sum_sub_distrib, sum_add_distrib, shift, shift_sub, sum_const,
      card_univ, ZMod.card, nsmul_eq_mul]
    ring
  obtain ⟨a, ha⟩ := profile h (by
    simp only [h, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    omega) (fun i => by rw [← he]; exact sum_nonneg fun j _ => hf i j)
  exact ⟨a, fun i => (he (a+i)).trans (ha i)⟩

private lemma transfer (f u : L → ℤ) :
    (∑ i, f (i-1) * u i) = ∑ i, f i * u (i+1) := by
  simpa only [sub_add_cancel] using shift_sub (fun i => f i * u (i+1)) 1

private lemma transfer' (f u : L → ℤ) :
    (∑ i, f (i+1) * u i) = ∑ i, f i * u (i-1) := by
  simpa only [add_sub_cancel_right] using shift (fun i => f i * u (i-1)) 1

private def dot (w : Plane) (u v : L → ℤ) : ℤ := ∑ i, ∑ j, w i j * (u i * v j)

/-- The cross kills each tensor product of two modes modulo 23. -/
private lemma moments (f : Plane) (u v : L → ℤ) (hu : Mode u) (hv : Mode v)
    (hs : 23 ∣ ∑ i, u i) : 23 ∣ dot (wt f) u v := by
  have he :
      dot (wt f) u v =
        (∑ i, ∑ j, f i j * (u i * v j + u i * v (j+1) + u i * v (j-1) +
            u (i+1) * v j + u (i-1) * v j)) - (∑ i, u i) * (∑ j, v j) := by
    have hy (i : L) :
        (∑ j, f i (j-1) * (u i * v j)) = ∑ j, f i j * (u i * v (j+1)) :=
      transfer (f i) (fun j => u i * v j)
    have hy' (i : L) :
        (∑ j, f i (j+1) * (u i * v j)) = ∑ j, f i j * (u i * v (j-1)) :=
      transfer' (f i) (fun j => u i * v j)
    have hx :
        (∑ i, ∑ j, f (i-1) j * (u i * v j)) = ∑ i, ∑ j, f i j * (u (i+1) * v j) := by
      rw [sum_comm, sum_comm (f := fun i j => f i j * (u (i+1) * v j))]
      exact sum_congr rfl fun j _ => transfer (fun i => f i j) (fun i => u i * v j)
    have hx' :
        (∑ i, ∑ j, f (i+1) j * (u i * v j)) = ∑ i, ∑ j, f i j * (u (i-1) * v j) := by
      rw [sum_comm, sum_comm (f := fun i j => f i j * (u (i-1) * v j))]
      exact sum_congr rfl fun j _ => transfer' (fun i => f i j) (fun i => u i * v j)
    simp only [dot, wt, sub_mul, add_mul, mul_add, one_mul, sum_sub_distrib, sum_add_distrib,
      hy, hy', hx, hx', sum_mul, mul_sum]
    rw [sum_comm (f := fun i j => u i * v j)]
  rw [he]
  refine dvd_sub (dvd_sum fun i _ => dvd_sum fun j _ => dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_left hs _)
  obtain ⟨a, ha⟩ := hu i
  obtain ⟨b, hb⟩ := hv j
  refine ⟨u i * v j + a * v j + b * u i, ?_⟩
  linear_combination v j * ha + u i * hb

private lemma dot_left (w : Plane) (u : L → ℤ) (hr : ∀ i, ∑ j, w i j = ρ i) :
    dot w u 1 = ∑ i, ρ i * u i := by
  simp only [dot, Pi.one_apply, mul_one, ← sum_mul, hr]

private lemma dot_right (w : Plane) (u : L → ℤ) (hc : ∀ j, ∑ i, w i j = ρ j) :
    dot w 1 u = ∑ i, ρ i * u i := by
  unfold dot
  rw [sum_comm]
  simp only [Pi.one_apply, one_mul, ← sum_mul, hc]

private lemma bound (w : Plane) (hw : ∀ i j, 0 ≤ w i j) (u v : L → ℤ) :
    let M := dot w (fun i => u i ^ 2) 1 + dot w 1 (fun j => v j ^ 2)
    (-M) ≤ 2 * dot w u v ∧ 2 * dot w u v ≤ M := by
  have H (a : ℤ) (ha : a = -1 ∨ a = 1) :
      0 ≤ dot w (fun i => u i ^ 2) 1 + dot w 1 (fun j => v j ^ 2) +
        a * (2 * dot w u v) := by
    simp only [dot, Pi.one_apply, mul_one, one_mul, mul_sum, ← sum_add_distrib]
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    rcases ha with rfl | rfl
    · convert mul_nonneg (hw i j) (sq_nonneg (u i - v j)) using 1
      ring
    · convert mul_nonneg (hw i j) (sq_nonneg (u i + v j)) using 1
      ring
  dsimp only
  constructor <;> linarith [H (-1) (Or.inl rfl), H 1 (Or.inr rfl)]

private lemma expansion (w : Plane) (v : L → ℤ) :
    dot w c v = 11 * dot w 1 v + 3 * dot w t v ∧
    dot w v c = 11 * dot w v 1 + 3 * dot w v t := by
  simp only [dot, c, Pi.one_apply, one_mul, mul_one, mul_sum, ← sum_add_distrib]
  constructor <;> apply sum_congr rfl <;> intro i _ <;> apply sum_congr rfl <;> intro j _ <;> ring

/-- The two small moments are forced to be 2 and 0 by their residues
    and the second moments of the margins. Their parities must differ. -/
private lemma contradiction (f : Plane) (hf : ∀ i j, 0 ≤ wt f i j)
    (hr : ∀ i, ∑ j, wt f i j = ρ i) (hc : ∀ j, ∑ i, wt f i j = ρ j) : False := by
  let w := wt f
  obtain ⟨n₀, n₁, n₂, n₃, n₄, nc, ns⟩ := table
  have z : dot w 1 1 = 9 := by simpa [dot_left w 1 hr] using n₀
  have a : dot w t 1 = 1 := (dot_left w t hr).trans n₁
  have b : dot w 1 t = 1 := (dot_right w t hc).trans n₁
  have d : dot w s 1 = 0 := (dot_left w s hr).trans n₂
  have ht := bound w hf t t
  have hu := bound w hf s t
  simp only [dot_left w _ hr, dot_right w _ hc, n₃, n₄] at ht hu
  have hc₁ : 23 ∣ dot w c c := moments f c c mode_c mode_c nc
  have hc₂ : 23 ∣ dot w s c := moments f s c mode_s mode_c ns
  rw [(expansion w c).1, (expansion w 1).2, (expansion w t).2, z, a, b] at hc₁
  rw [(expansion w s).2, d] at hc₂
  have hp : 2 ∣ dot w s t - dot w 1 t - dot w t t := by
    simp only [dot, Pi.one_apply, one_mul, ← sum_sub_distrib]
    refine dvd_sum fun i _ => dvd_sum fun j _ => ?_
    obtain ⟨k, hk⟩ := parity i
    refine ⟨w i j * k * t j, ?_⟩
    linear_combination w i j * t j * hk
  omega

theorem eleven (D : Finset (ZMod 11 × ZMod 11))
    (hD : ∀ v, ∃ d ∈ D, d = v ∨ Adj d v) : 27 ≤ D.card := by
  by_contra h
  let f : Plane := fun i j => if (i,j) ∈ D then 1 else 0
  have nn (i j : L) : 0 ≤ f i j := by
    simp only [f]
    split <;> omega
  have cover (i j : L) : 0 ≤ wt f i j := by
    obtain ⟨⟨u,v⟩, huv, hd⟩ := hD (i,j)
    have he : f u v = 1 := if_pos huv
    simp only [Adj, Prod.mk.injEq] at hd
    have a := nn i j
    have b := nn i (j-1)
    have c := nn i (j+1)
    have d := nn (i-1) j
    have e := nn (i+1) j
    unfold wt
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, h₁ | h₁⟩ | ⟨rfl, h₁ | h₁⟩
    · omega
    all_goals rw [h₁] at he; omega
  have small : (∑ i, ∑ j, f i j) ≤ 26 := by
    have eq : (∑ i, ∑ j, f i j) = D.card := by
      rw [← Fintype.sum_prod_type (fun z : L × L => if z ∈ D then (1:ℤ) else 0)]
      simp only [sum_boole, filter_mem_eq_inter, univ_inter]
    omega
  obtain ⟨a, ha⟩ := rows f cover small
  obtain ⟨b, hb⟩ := rows (Function.swap f)
    (fun i j => by rw [swap_wt]; exact cover j i) (by rw [sum_comm]; exact small)
  let g : Plane := fun i j => f (a+i) (b+j)
  have hg (i j : L) : wt g i j = wt f (a+i) (b+j) := by
    simp only [wt, g, add_assoc, add_sub_assoc]
  apply contradiction g (fun i j => by rw [hg]; exact cover _ _)
  · intro i
    simp only [hg]
    exact (Equiv.sum_comp (Equiv.addLeft b) (wt f (a+i))).trans (ha i)
  · intro j
    simp only [hg]
    have h' := hb j
    simp only [swap_wt] at h'
    exact (Equiv.sum_comp (Equiv.addLeft a) (fun i => wt f i (b+j))).trans h'
end TorusBase

namespace TorusEight
open Finset
variable {m : ℕ} [NeZero m]

/- The isolated-row argument is due to bug2k4, TwoDirections.md.
   Use q for the central row and x, y, u for distances 1, 2, 3 on one side. -/
private structure GSide (q x y u : ℤ → ℤ) : Prop where
  atCol (k : ℤ) :
    0 ≤ x k ∧ 0 ≤ y k ∧ 0 ≤ u k ∧
    x (k-1) + x k + x (k+1) + q k + y k = 1 ∧
    y (k-1) + y k + y (k+1) + x k + u k = 1

private structure GCenter (q w x X : ℤ → ℤ) : Prop where
  atCol (k : ℤ) :
    0 ≤ q k ∧ q k ≤ 1 ∧ 0 ≤ w k ∧
    w k = q (k-1) + q k + q (k+1) + x k + X k - 1

section NeighborRows
variable {q w x y u X Y U : ℤ → ℤ}

private lemma GSide.gap2 (h : GSide q x y u)
    (q₀ : q 0 = 1) (q₂ : q 2 = 1) (qa : q (-1) = 0) (qb : q 1 = 0) (qc : q 3 = 0) :
    x (-2) = 1 ∧ x 4 = 1 := by
  have a := h.atCol (-2)
  have b := h.atCol (-1)
  have c := h.atCol 0
  have d := h.atCol 1
  have e := h.atCol 2
  have f := h.atCol 3
  have g := h.atCol 4
  norm_num at a b c d e f g
  omega

private lemma GSide.gap3 (h : GSide q x y u)
    (q₀ : q 0 = 1) (q₃ : q 3 = 1) (qa : q 1 = 0) (qb : q 2 = 0) : False := by
  have a := h.atCol (-1)
  have b := h.atCol 0
  have c := h.atCol 1
  have d := h.atCol 2
  have e := h.atCol 3
  have f := h.atCol 4
  norm_num at a b c d e f
  omega

private lemma GSide.gap4 (h : GSide q x y u)
    (q₀ : q (-2) = 1) (q₄ : q 2 = 1) (qa : q (-1) = 0) (qb : q 1 = 0) :
    x 0 = 1 := by
  have a := h.atCol (-3)
  have b := h.atCol (-2)
  have c := h.atCol (-1)
  have d := h.atCol 0
  have e := h.atCol 1
  have f := h.atCol 2
  have g := h.atCol 3
  norm_num at a b c d e f g
  omega

private lemma GSide.companion (h : GSide q x y u)
    (q₀ : q 0 = 1) (q₁ : q 1 = 1) (qa : q (-1) = 0) (qb : q (-2) = 0) :
    (u (-1) = 1 ∧ u 0 = 1) ∨ x (-3) = 1 := by
  have a := h.atCol (-3)
  have b := h.atCol (-2)
  have c := h.atCol (-1)
  have d := h.atCol 0
  have e := h.atCol 1
  have f := h.atCol 2
  norm_num at a b c d e f
  omega


private lemma GCenter.short (g : GCenter q w x X)
    (l : GSide q x y u) (r : GSide q X Y U)
    (adj : ∀ k, q k + q (k+1) ≤ 1)
    (trip : w (-2) + w 1 + w 4 ≤ 2) :
    q 0 + q 2 ≤ 1 ∧ q 0 + q 3 ≤ 1 := by
  have a := g.atCol (-3)
  have b := g.atCol (-2)
  have c := g.atCol (-1)
  have d := g.atCol 0
  have e := g.atCol 1
  have f := g.atCol 2
  have p := g.atCol 3
  have h := g.atCol 4
  have i := g.atCol 5
  have s := adj (-1)
  have t := adj 0
  have v := adj 2
  have m := (l.atCol 1).1
  have n := (r.atCol 1).1
  norm_num at a b c d e f p h i s t v
  constructor
  · by_contra hc
    have z : q 0 = 1 ∧ q 2 = 1 ∧ q (-1) = 0 ∧ q 1 = 0 ∧ q 3 = 0 := by omega
    obtain ⟨a₀,a₂,b₁,b₂,b₃⟩ := z
    have hl := l.gap2 a₀ a₂ b₁ b₂ b₃
    have hr := r.gap2 a₀ a₂ b₁ b₂ b₃
    omega
  · by_contra hc
    exact l.gap3 (by omega) (by omega) (by omega) (by omega)

private lemma gFour (a b c d : ℤ) (ab : a+b ≤ 1) (ac : a+c ≤ 1) (ad : a+d ≤ 1)
    (bc : b+c ≤ 1) (bd : b+d ≤ 1) (cd : c+d ≤ 1) : a+b+c+d ≤ 1 := by omega

private lemma GCenter.window (g : GCenter q w x X)
    (l : GSide q x y u) (r : GSide q X Y U)
    (adj : ∀ k, q k + q (k+1) ≤ 1)
    (sh : ∀ k, q k + q (k+2) ≤ 1 ∧ q k + q (k+3) ≤ 1) :
    let N := q (-2) + q (-1) + q 0 + q 1 + q 2
    1 ≤ N ∧ N ≤ 1 + w 0 := by
  have a := g.atCol (-2)
  have b := g.atCol (-1)
  have c := g.atCol 0
  have d := g.atCol 1
  have e := g.atCol 2
  have h := l.atCol 0
  have k := r.atCol 0
  have s := adj (-2)
  have t := adj (-1)
  have p := adj 0
  have v := adj 1
  have i := sh (-2)
  have j := sh (-1)
  have z := sh 0
  norm_num at a b c d e h k s t p v i j z
  have f₁ := gFour _ _ _ _ s i.1 i.2 t j.1 p
  have f₂ := gFour _ _ _ _ t j.1 j.2 p z.1 v
  clear i j z s t p v
  dsimp only
  constructor
  · omega
  · clear h k
    by_contra hn
    have z' : q (-2) = 1 ∧ q 2 = 1 ∧ q (-1) = 0 ∧ q 1 = 0 := by omega
    obtain ⟨a₀,a₄,b₁,b₂⟩ := z'
    have hl := l.gap4 a₀ a₄ b₁ b₂
    have hr := r.gap4 a₀ a₄ b₁ b₂
    omega

private lemma GCenter.companion (g : GCenter q w x X)
    (l : GSide q x y u) (r : GSide q X Y U)
    (pair : q 0 = 1 ∧ q 1 = 1)
    (t₁ : w 0 + w 1 + w (-1) ≤ 2)
    (t₃ : w 0 + w 1 + w (-3) ≤ 2) :
    (u (-1) = 1 ∧ u 0 = 1) ∨ (U (-1) = 1 ∧ U 0 = 1) := by
  have a := g.atCol (-4)
  have b := g.atCol (-3)
  have c := g.atCol (-2)
  have d := g.atCol (-1)
  have e := g.atCol 0
  have f := g.atCol 1
  have h := g.atCol 2
  have i := (l.atCol 0).1
  have j := (l.atCol 1).1
  have k := (l.atCol (-1)).1
  have p := (r.atCol 0).1
  have s := (r.atCol 1).1
  have t := (r.atCol (-1)).1
  norm_num at a b c d e f h
  have z : q (-1) = 0 ∧ q (-2) = 0 := by omega
  have hl := l.companion pair.1 pair.2 z.1 z.2
  have hr := r.companion pair.1 pair.2 z.1 z.2
  omega
end NeighborRows

private def gWalk (v : ZMod m → ℤ) (j : ZMod m) (rev : Bool) (k : ℤ) : ℤ :=
  v (if rev then j - (k : ZMod m) else j + (k : ZMod m))

private lemma gTriple (hm : 16 ≤ m) (v : ZMod m → ℤ)
    (hn : ∀ j, 0 ≤ v j) (hw : ∑ j, v j = 2)
    (j : ZMod m) (rev : Bool) (a b c : ℤ)
    (ha : -3 ≤ a ∧ a ≤ 4) (hb : -3 ≤ b ∧ b ≤ 4) (hc : -3 ≤ c ∧ c ≤ 4)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    gWalk v j rev a + gWalk v j rev b + gWalk v j rev c ≤ 2 := by
  let p := fun k : ℤ => if rev then j - (k : ZMod m) else j + (k : ZMod m)
  have inj (x y : ℤ) (h : x ≠ y) (d : (x-y).natAbs < m) : p x ≠ p y := by
    intro he
    have cast : (x : ZMod m) = (y : ZMod m) := by
      cases rev <;> simpa [p] using he
    have dz : ((↑(x-y) : ZMod m)) = 0 := by rw [Int.cast_sub, cast, sub_self]
    exact h (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp dz) (by simpa using d)))
  have ab := inj a b hab (by omega)
  have ac := inj a c hac (by omega)
  have bc := inj b c hbc (by omega)
  have hh : ∑ k ∈ ({p a, p b, p c} : Finset _), v k ≤ ∑ k, v k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hn i
  rw [sum_insert (by simp [ab, ac]), sum_insert (by simp [bc]), sum_singleton, hw] at hh
  change v (p a) + v (p b) + v (p c) ≤ 2
  rwa [add_assoc]


private def gIndex (j : ZMod m) (rev : Bool) (k : ℤ) : ZMod m :=
  if rev then j - (k : ZMod m) else j + (k : ZMod m)

omit [NeZero m] in
private lemma gStep (v : ZMod m → ℤ) (j : ZMod m) (rev : Bool) (k : ℤ) :
    gWalk v j rev (k-1) + gWalk v j rev (k+1) =
      v (gIndex j rev k - 1) + v (gIndex j rev k + 1) := by
  cases rev
  · simp [gWalk, gIndex, add_sub_assoc, add_assoc]
  · simp only [gWalk, gIndex, if_true, Int.cast_add, Int.cast_sub, Int.cast_one]
    rw [show j - ((k : ZMod m)-1) = j-k+1 by ring,
        show j - ((k : ZMod m)+1) = j-k-1 by ring, add_comm]

omit [NeZero m] in
private lemma gSideOf (q x y u : ZMod m → ℤ)
    (nn : ∀ k, 0 ≤ x k ∧ 0 ≤ y k ∧ 0 ≤ u k)
    (hx : ∀ k, x k + x (k-1) + x (k+1) + q k + y k = 1)
    (hy : ∀ k, y k + y (k-1) + y (k+1) + x k + u k = 1)
    (j : ZMod m) (rev : Bool) :
    GSide (gWalk q j rev) (gWalk x j rev) (gWalk y j rev) (gWalk u j rev) := by
  constructor
  intro k
  let p := gIndex j rev k
  obtain ⟨a,b,c⟩ := nn p
  refine ⟨a, b, c, ?_, ?_⟩
  · change gWalk x j rev (k-1) + x p + gWalk x j rev (k+1) + q p + y p = 1
    linarith only [hx p, gStep x j rev k]
  · change gWalk y j rev (k-1) + y p + gWalk y j rev (k+1) + x p + u p = 1
    linarith only [hy p, gStep y j rev k]

omit [NeZero m] in
private lemma gCenterOf (q w x X : ZMod m → ℤ)
    (bits : ∀ k, q k = 0 ∨ q k = 1)
    (hn : ∀ k, 0 ≤ w k)
    (hw : ∀ k, w k = q k + q (k-1) + q (k+1) + x k + X k - 1)
    (j : ZMod m) (rev : Bool) :
    GCenter (gWalk q j rev) (gWalk w j rev) (gWalk x j rev) (gWalk X j rev) := by
  constructor
  intro k
  let p := gIndex j rev k
  have a := bits p
  refine ⟨show 0 ≤ q p by omega, show q p ≤ 1 by omega, hn p, ?_⟩
  change w p = gWalk q j rev (k-1) + q p + gWalk q j rev (k+1) + x p + X p - 1
  linarith only [hw p, gStep q j rev k]


private lemma gPair {r : ℕ} (hm : m = 5*r+1) (hr : 3 ≤ r)
    (q w x y u X Y U : ZMod m → ℤ)
    (bits : ∀ j, q j = 0 ∨ q j = 1)
    (hn : ∀ j, 0 ≤ w j) (hw : ∑ j, w j = 2)
    (g : ∀ j, GCenter (gWalk q j false) (gWalk w j false)
      (gWalk x j false) (gWalk X j false))
    (l : ∀ j, GSide (gWalk q j false) (gWalk x j false) (gWalk y j false) (gWalk u j false))
    (s : ∀ j, GSide (gWalk q j false) (gWalk X j false) (gWalk Y j false) (gWalk U j false)) :
    ∃ j, q j = 1 ∧ q (j+1) = 1 := by
  by_contra miss
  have adj (j : ZMod m) : q j + q (j+1) ≤ 1 := by
    have := bits j
    have := bits (j+1)
    by_contra h
    exact miss ⟨j, by omega⟩
  have localAdj (j : ZMod m) (k : ℤ) :
      gWalk q j false k + gWalk q j false (k+1) ≤ 1 := by
    simpa [gWalk, add_assoc] using adj (j+k)
  have sh (j : ZMod m) : q j + q (j+2) ≤ 1 ∧ q j + q (j+3) ≤ 1 := by
    have h := (g j).short (l j) (s j) (localAdj j)
      (gTriple (by omega) w hn hw j false (-2) 1 4
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    norm_num [gWalk] at h
    exact h
  let N := fun j => q (j-2) + q (j-1) + q j + q (j+1) + q (j+2)
  have window (j : ZMod m) : 1 ≤ N j ∧ N j ≤ 1 + w j := by
    have h := (g j).window (l j) (s j) (localAdj j) (fun k => by
      simpa [gWalk, add_assoc] using sh (j+k))
    norm_num [gWalk, ← sub_eq_add_neg] at h
    exact h
  have sums (u : ZMod m) : ∑ j, q (j+u) = ∑ j, q j := Equiv.sum_comp (Equiv.addRight u) q
  have diffs (u : ZMod m) : ∑ j, q (j-u) = ∑ j, q j := by
    simpa only [sub_eq_add_neg] using sums (-u)
  have lo : (∑ _ : ZMod m, (1:ℤ)) ≤ ∑ j, N j := sum_le_sum fun j _ => (window j).1
  have hi : (∑ j, N j) ≤ ∑ j, (1+w j) := sum_le_sum fun j _ => (window j).2
  simp only [N, sum_add_distrib, sums, diffs, hw, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, mul_one] at lo hi
  omega

theorem geom_G {r : ℕ} (hm : m = 5*r+1) (hr : 3 ≤ r)
    (f : ZMod m → ZMod m → ℤ)
    (bits : ∀ i j, f i j = 0 ∨ f i j = 1)
    (z : ZMod m → ZMod m → ℤ)
    (hz : ∀ i j, z i j = f i j + f i (j-1) + f i (j+1) + f (i-1) j + f (i+1) j - 1)
    (hn : ∀ i j, 0 ≤ z i j)
    (w : ZMod m → ℤ) (hw : ∀ i, w i = ∑ j, z i j)
    (a : ZMod m)
    (h : w (a-2) = 0 ∧ w (a-1) = 0 ∧ w a = 2 ∧ w (a+1) = 0 ∧ w (a+2) = 0) :
    ∃ j, f a j = 1 ∧ f a (j+1) = 1 ∧
      (∃ b, (b = a-3 ∨ b = a+3) ∧ f b (j-1) = 1 ∧ f b j = 1) ∧
      (∃ b, (b = a-3 ∨ b = a+3) ∧ f b (j+1) = 1 ∧ f b (j+2) = 1) := by
  have bit (i j : ZMod m) : 0 ≤ f i j := by have := bits i j; omega
  have exactRow (i : ZMod m) (hi : w i = 0) (j : ZMod m) :
      f i j + f i (j-1) + f i (j+1) + f (i-1) j + f (i+1) j = 1 := by
    have hzero : z i j = 0 :=
      (sum_eq_zero_iff_of_nonneg (s := univ) (f := z i) (fun j _ => hn i j)).mp
        ((hw i).symm.trans hi) j (mem_univ j)
    rw [hz] at hzero
    omega
  obtain ⟨hm₂,hm₁,h₀,hp₁,hp₂⟩ := h
  have mid : ∑ j, z a j = 2 := (hw a).symm.trans h₀
  have rowL := gSideOf (f a) (f (a-1)) (f (a-2)) (f (a-3))
    (fun k => ⟨bit _ _, bit _ _, bit _ _⟩) (fun k => by
      have h := exactRow (a-1) hm₁ k
      rw [sub_add_cancel, show a-1-1=a-2 by ring] at h
      linarith only [h]) (fun k => by
      have h := exactRow (a-2) hm₂ k
      rw [show a-2-1=a-3 by ring, show a-2+1=a-1 by ring] at h
      linarith only [h])
  have rowR := gSideOf (f a) (f (a+1)) (f (a+2)) (f (a+3))
    (fun k => ⟨bit _ _, bit _ _, bit _ _⟩) (fun k => by
      have h := exactRow (a+1) hp₁ k
      rw [add_sub_cancel_right, show a+1+1=a+2 by ring] at h
      exact h) (fun k => by
      have h := exactRow (a+2) hp₂ k
      rw [show a+2-1=a+1 by ring, show a+2+1=a+3 by ring] at h
      exact h)
  have core := gCenterOf (f a) (z a) (f (a-1)) (f (a+1)) (bits a) (hn a) (hz a)
  obtain ⟨j,hj,hj'⟩ := gPair hm hr (f a) (z a) (f (a-1)) (f (a-2)) (f (a-3))
    (f (a+1)) (f (a+2)) (f (a+3)) (bits a) (hn a) mid
    (fun j => core j false) (fun j => rowL j false) (fun j => rowR j false)
  have aux (p : ZMod m) (rev : Bool)
      (pair : gWalk (f a) p rev 0 = 1 ∧ gWalk (f a) p rev 1 = 1) :
      ∃ b, (b = a-3 ∨ b = a+3) ∧ gWalk (f b) p rev (-1) = 1 ∧ gWalk (f b) p rev 0 = 1 := by
    have hh := gTriple (by omega) (z a) (hn a) mid p rev
    have hc := (core p rev).companion (rowL p rev) (rowR p rev) pair
      (hh 0 1 (-1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hh 0 1 (-3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    rcases hc with hl | hr'
    · exact ⟨a-3, Or.inl rfl, hl⟩
    · exact ⟨a+3, Or.inr rfl, hr'⟩
  refine ⟨j, hj, hj', ?_, ?_⟩
  · simpa [gWalk, sub_eq_add_neg] using aux j false (by simp [gWalk, hj, hj'])
  · obtain ⟨b,hb,hb₁,hb₂⟩ := aux (j+1) true (by simp [gWalk, hj, hj'])
    refine ⟨b,hb,?_,?_⟩
    · simpa [gWalk] using hb₂
    · simpa [gWalk, show j+1+1=j+2 by ring] using hb₁
end TorusEight


/- The seven-row proof uses kernel reduction for all continuations of two fixed windows. -/
namespace TorusEight
open Finset

variable {m : ℕ}


private def side (d x : ℕ) : ℕ := if d = 0 then x % 4 else x / 8
private def mid (x : ℕ) : ℕ := (x / 4) % 2
private def dig (x i : ℕ) : ℕ := if x = i then 1 else 0

private def ext0 (p c y : ℕ) : ℕ :=
  dig p 1 + dig c 1 + dig c 2 + dig y 1

private def ext1 (p c y : ℕ) : ℕ :=
  dig p 2 + dig c 1 + dig c 2 + dig c 3 + dig y 2

private def ext2 (p c y b : ℕ) : ℕ :=
  dig p 3 + dig c 2 + dig c 3 + b + dig y 3

private def sat (p c y b z : ℕ) : Bool :=
  decide (ext0 p c y ≤ 1 ∧ ext1 p c y = 1 ∧
      1 ≤ ext2 p c y b ∧ ext2 p c y b ≤ z+1)

private def scoreC (p c : ℕ) : ℕ :=
  mid p + mid c + dig (side 0 c) 3 + dig (side 1 c) 3

private def chk : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && chk n f

private theorem chk_ok {n i : ℕ} {f : ℕ → Bool} (h : chk n f = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [chk, Bool.and_eq_true] at h
    by_cases hn : i = n
    · exact hn.symm ▸ h.1
    · exact ih h.2 (by omega)

private def walk (k : ℕ) (goal : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, acc => goal acc
  | n+1, p, c, a, b, acc =>
    let aim := if n+1 = k then 2 else 1
    let now := scoreC p c
    if now ≤ aim ∧ aim ≤ now+1 then
      chk 4 fun z =>
        if sat (side 0 p) (side 0 c) z (mid c) a then
          chk 4 fun v =>
            if sat (side 1 p) (side 1 c) v (mid c) b then
              let y := z + 4*(aim-now) + 8*v
              walk k goal n c y
                (a+1-ext2 (side 0 p) (side 0 c) z (mid c))
                (b+1-ext2 (side 1 p) (side 1 c) v (mid c)) (32*acc+y)
            else true
        else true
    else true

private def core (c : ℕ) : Prop := c = 3 ∨ c = 4 ∨ c = 10 ∨ c = 17 ∨ c = 24

private instance coreDec (c : ℕ) : Decidable (core c) := by unfold core; infer_instance

private def periodic (x : ℕ) : Bool :=
  decide (core (x / (32^9) % 32) ∧ x / (32^9) % 32 = x / (32^4) % 32)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem path12 :
    chk 32 (fun p => chk 32 (fun c => walk 0 periodic 12 p c 2 2 (32*p+c))) = true := by
  decide +kernel


private def colAt (x i : ℕ) : ℕ := x / 32^(12-i) % 32

private def rim (x i d : ℕ) : ℕ :=
  1-ext0 (side d (colAt x (i-1))) (side d (colAt x i)) (side d (colAt x (i+1)))

private def hit (x i d : ℕ) : Prop :=
  side d (colAt x i) = 3 ∧ side d (colAt x (i+1)) = 3 ∧
  ((rim x (i-1) d = 1 ∧ rim x i d = 1 ∧
        2 ≤ rim x i (1-d) + rim x (i+1) (1-d) + rim x (i+2) (1-d)) ∨
    (rim x (i+1) d = 1 ∧ rim x (i+2) d = 1 ∧
        2 ≤ rim x (i-1) (1-d) + rim x i (1-d) + rim x (i+1) (1-d)))

private instance hitDec (x i d : ℕ) : Decidable (hit x i d) := by unfold hit; infer_instance

private def known11 (x : ℕ) : Bool :=
  decide (colAt x 0 = colAt x 11 → colAt x 1 = colAt x 12 →
    hit x 6 0 ∨ hit x 8 1 ∨ hit x 8 0 ∨ hit x 5 0 ∨ hit x 3 1 ∨ hit x 3 0)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem path11 :
    chk 32 (fun p => chk 32 (fun c =>
     if core p ∧ core c then walk 6 known11 11 p c 2 2 (32*p+c) else true)) = true := by
  decide +kernel

private def word (X : ℕ → ℕ) : ℕ → ℕ
  | 0 => 32 * X 0 + X 1
  | k+1 => 32 * word X k + X (k+2)

private theorem digits (X : ℕ → ℕ) (ht : ∀ i, X i < 32)
    (n i : ℕ) (hi : i ≤ n+1) :
    word X n / 32^(n+1-i) % 32 = X i := by
  induction n with
  | zero =>
    interval_cases i <;> norm_num [word] <;>
      have h0 := ht 0 <;> have h1 := ht 1 <;> omega
  | succ n ih =>
    by_cases h : i = n + 2
    · subst i
      simp only [Nat.add_assoc, word, Nat.sub_self, pow_zero, Nat.div_one]
      have := ht (n+2)
      omega
    · have k : i ≤ n + 1 := by omega
      rw [show n.succ+1-i = n+1-i+1 by omega, pow_succ, Nat.mul_comm (32 ^ _),
        ← Nat.div_div_eq_div_mul, word]
      have he : (32 * word X n + X (n + 2)) / 32 = word X n := by have := ht (n+2); omega
      rw [he, ih k]

private theorem side_bound {y : ℕ} (hy : y < 32) :
    side 0 y < 4 ∧ side 1 y < 4 ∧ mid y ≤ 1 ∧
      y = side 0 y + 4*mid y + 8*side 1 y := by
  norm_num [side, mid]
  omega

private def valid (p c y a h b : ℕ) : Prop :=
  sat (side 0 p) (side 0 c) (side 0 y) (mid c) a = true ∧
  sat (side 1 p) (side 1 c) (side 1 y) (mid c) b = true ∧
  scoreC p c + mid y = h + 1 ∧
  ext2 (side 0 p) (side 0 c) (side 0 y) (mid c) = a+1 ∧
  ext2 (side 1 p) (side 1 c) (side 1 y) (mid c) = b+1

private theorem sat_mono {p c y b a a' : ℕ} (h : sat p c y b a = true) (ha : a ≤ a') :
    sat p c y b a' = true := by
  simp only [sat, decide_eq_true_eq] at *
  omega

private theorem walk_step {p c y a b x z k n acc : ℕ} {goal : ℕ → Bool}
    (hy : y < 32) (hx : x ≤ a) (hz : z ≤ b)
    (h : valid p c y x (if n+1 = k then 1 else 0) z)
    (ht : walk k goal (n+1) p c a b acc = true) :
    walk k goal n c y (a-x) (b-z) (32*acc+y) = true := by
  obtain ⟨hy0,hy1,hym,hye⟩ := side_bound hy
  obtain ⟨hl,hr,he,hl',hr'⟩ := h
  let aim := if n+1 = k then 2 else 1
  have hmid : scoreC p c + mid y = aim := by unfold aim; split_ifs at * <;> omega
  have hc : scoreC p c ≤ aim ∧ aim ≤ scoreC p c + 1 := by omega
  rw [walk] at ht
  dsimp only at ht
  rw [if_pos hc] at ht
  have h0 := chk_ok ht hy0
  rw [if_pos (sat_mono hl hx)] at h0
  have h1 := chk_ok h0 hy1
  rw [if_pos (sat_mono hr hz)] at h1
  have hc' : side 0 y + 4*(aim-scoreC p c) + 8*side 1 y = y := by omega
  rw [hc', hl', hr', Nat.add_sub_add_right, Nat.add_sub_add_right] at h1
  exact h1

private theorem walk_ok {k : ℕ} {goal : ℕ → Bool} (X A B : ℕ → ℕ) (N : ℕ)
    (hX : ∀ i, X i < 32)
    (hv : ∀ j, j < N → valid (X j) (X (j+1)) (X (j+2)) (A j)
      (if N-j = k then 1 else 0) (B j))
    (ha : ∑ j ∈ range N, A j ≤ 2) (hb : ∑ j ∈ range N, B j ≤ 2)
    (ht : walk k goal N (X 0) (X 1) 2 2 (32*X 0+X 1) = true) :
    goal (word X N) = true := by
  suffices h : ∀ n i a b : ℕ, i+n = N →
      (∑ j ∈ range n, A (i+j)) ≤ a → (∑ j ∈ range n, B (i+j)) ≤ b →
      walk k goal n (X i) (X (i+1)) a b (word X i) = true → goal (word X N) = true by
    exact h N 0 2 2 (by omega) (by simpa using ha) (by simpa using hb) ht
  intro n
  induction n with
  | zero =>
    intro i a b hi _ _ h
    simp only [Nat.add_zero] at hi
    rw [← hi]
    exact h
  | succ n ih =>
    intro i a b hi ha' hb' h
    rw [Finset.sum_range_succ', Nat.add_zero] at ha' hb'
    have hj := hv i (by omega)
    rw [show N-i = n+1 by omega] at hj
    have hnext := walk_step (hX (i+2)) (show A i ≤ a by omega) (show B i ≤ b by omega) hj h
    apply ih (i+1) (a-A i) (b-B i) (by omega)
    · have he : (fun j => A (i+(j+1))) = (fun j => A (i+1+j)) := by
        funext j
        congr 1
        omega
      rw [he] at ha'
      omega
    · have he : (fun j => B (i+(j+1))) = (fun j => B (i+1+j)) := by
        funext j
        congr 1
        omega
      rw [he] at hb'
      omega
    · exact hnext

private def win (X : ZMod m → ℕ) (r : ZMod m) (j : ℕ) : ℕ :=
  X (r + j - 1)

private theorem win_valid (X A H B : ZMod m → ℕ)
    (hv : ∀ x, valid (X (x-1)) (X x) (X (x+1)) (A x) (H x) (B x))
    (r : ZMod m) (j : ℕ) :
    valid (win X r j) (win X r (j+1)) (win X r (j+2)) (A (r+j)) (H (r+j)) (B (r+j)) := by
  unfold win
  rw [show r + (↑(j+1) : ZMod m) - 1 = r+j by push_cast; ring,
      show r + (↑(j+2) : ZMod m) - 1 = r+j+1 by push_cast; ring]
  exact hv _

variable [NeZero m]

private theorem window_sum (F : ZMod m → ℕ) (r : ZMod m) (N : ℕ) (hN : N ≤ m) :
    ∑ j ∈ range N, F (r+j) ≤ ∑ x, F x := by
  let g : ℕ → ZMod m := fun j => r+j
  have hg : Set.InjOn g (range N : Finset ℕ) := by
    intro i hi j hj he
    have h1 : i < m := lt_of_lt_of_le (mem_range.mp hi) hN
    have h2 : j < m := lt_of_lt_of_le (mem_range.mp hj) hN
    have he' : (i : ZMod m) = (j : ZMod m) := add_left_cancel he
    have h := congrArg ZMod.val he'
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using h
  have hsub := Finset.sum_le_sum_of_subset (f := F) (Finset.subset_univ ((range N).image g))
  rw [Finset.sum_image hg] at hsub
  exact hsub

private theorem window_ok {k N : ℕ} {goal : ℕ → Bool} (X A H B : ZMod m → ℕ)
    (r : ZMod m) (hN : N ≤ m) (hX : ∀ x, X x < 32)
    (hv : ∀ x, valid (X (x-1)) (X x) (X (x+1)) (A x) (H x) (B x))
    (ha : ∑ x, A x ≤ 2) (hb : ∑ x, B x ≤ 2)
    (hh : ∀ j : ℕ, j < N → H (r+j) = if N-j = k then 1 else 0)
    (ht : walk k goal N (X (r-1)) (X r) 2 2 (32*X (r-1)+X r) = true) :
    goal (word (win X r) N) = true := by
  apply walk_ok (k := k) (win X r) (fun j => A (r+j)) (fun j => B (r+j)) N
  · exact fun j => hX _
  · intro j hj
    have h := win_valid X A H B hv r j
    rw [hh j hj] at h
    exact h
  · exact (window_sum A r N hN).trans ha
  · exact (window_sum B r N hN).trans hb
  · simpa [win] using ht

private theorem bulk (X A H B : ZMod m → ℕ) (o : ZMod m) (hX : ∀ x, X x < 32)
    (hv : ∀ x, valid (X (x-1)) (X x) (X (x+1)) (A x) (H x) (B x))
    (ha : ∑ x, A x ≤ 2) (hb : ∑ x, B x ≤ 2)
    (hh : ∀ x, H x = if x = o then 1 else 0)
    (s : ℕ) (hs : 1 ≤ s) (hs' : s + 12 ≤ m) :
    core (X (o+s+3)) ∧ X (o+s+3) = X (o+s+8) := by
  have hempty (j : ℕ) (hj : j < 12) :
      H (o+s+j) = if 12-j = 0 then 1 else 0 := by
    have hne : o+s+j ≠ o := by
      intro h
      rw [add_assoc, ← Nat.cast_add, add_eq_left] at h
      have h1 : s+j < m := by omega
      have ht := congrArg ZMod.val h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1, ZMod.val_zero] at ht
      omega
    rw [hh, if_neg hne, if_neg (show 12-j ≠ 0 by omega)]
  have hk := chk_ok (chk_ok path12 (hX (o+s-1))) (hX (o+s))
  have h := window_ok X A H B (o+s) (by omega) hX hv ha hb hempty hk
  simp only [periodic, decide_eq_true_eq] at h
  have ht (i : ℕ) : win X (o+s) i < 32 := hX _
  have h4 := digits (win X (o+s)) ht 12 4 (by decide)
  have h9 := digits (win X (o+s)) ht 12 9 (by decide)
  change word (win X (o+s)) 12 / 32^9 % 32 = X (o+s+4-1) at h4
  change word (win X (o+s)) 12 / 32^4 % 32 = X (o+s+9-1) at h9
  rw [h4, h9] at h
  rw [show o+(s : ZMod m)+4-1 = o+s+3 by ring, show o+(s : ZMod m)+9-1 = o+s+8 by ring] at h
  exact h

private theorem closure {r : ℕ} (hm : m = 5*r + 1) (hr : 3 ≤ r)
    (X A H B : ZMod m → ℕ) (o : ZMod m) (hX : ∀ x, X x < 32)
    (hv : ∀ x, valid (X (x-1)) (X x) (X (x+1)) (A x) (H x) (B x))
    (ha : ∑ x, A x ≤ 2) (hb : ∑ x, B x ≤ 2)
    (hh : ∀ x, H x = if x = o then 1 else 0) :
    core (X (o-6)) ∧ core (X (o-5)) ∧ X (o-6) = X (o+5) ∧ X (o-5) = X (o+6) := by
  have hp := bulk X A H B o hX hv ha hb hh
  have step5 (s n : ℕ) (hs : 1 ≤ s) (hl : s + 5*n + 7 ≤ m) :
      X (o+s+3) = X (o+s+3+5*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih (by omega)]
      have h := (hp (s+5*n) (by omega) (by omega)).2
      push_cast at h ⊢
      convert h using 2 <;> ring
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ r by omega)
  have hx := step5 2 k (by omega) (by omega)
  have hy := step5 3 k (by omega) (by omega)
  have cx := (hp 2 (by omega) (by omega)).1
  have cy := (hp 3 (by omega) (by omega)).1
  have he : ((5*(2+k)+1 : ℕ) : ZMod m) = 0 :=
    (congrArg (fun n : ℕ => (n : ZMod m)) (show 5*(2+k)+1 = m by omega)).trans (ZMod.natCast_self m)
  push_cast at he hx hy cx cy
  rw [show o+2+3 = o+5 by ring, show o+5+5*k = o-6 by
    calc
      _ = o-6 + (5*(2+(k : ZMod m))+1) := by ring
      _ = _ := by rw [add_eq_left]; exact he] at hx
  rw [show o+3+3 = o+6 by ring, show o+6+5*k = o-5 by
    calc
      _ = o-5 + (5*(2+(k : ZMod m))+1) := by ring
      _ = _ := by rw [add_eq_left]; exact he] at hy
  rw [show o+2+3 = o+5 by ring,hx] at cx
  rw [show o+3+3 = o+6 by ring,hy] at cy
  exact ⟨cx,cy,hx.symm,hy.symm⟩

private theorem anchored {r : ℕ} (hm : m = 5*r + 1) (hr : 3 ≤ r)
    (X A H B : ZMod m → ℕ) (o : ZMod m) (hX : ∀ x, X x < 32)
    (hv : ∀ x, valid (X (x-1)) (X x) (X (x+1)) (A x) (H x) (B x))
    (ha : ∑ x, A x ≤ 2) (hb : ∑ x, B x ≤ 2)
    (hh : ∀ x, H x = if x = o then 1 else 0) :
    ∃ i d : ℕ, 3 ≤ i ∧ i ≤ 8 ∧ d ≤ 1 ∧ hit (word (win X (o-5)) 11) i d := by
  obtain ⟨hp,hc,h0,h1⟩ := closure hm hr X A H B o hX hv ha hb hh
  have hcenter (j : ℕ) (hj : j < 11) :
      H (o-5+j) = if 11-j = 6 then 1 else 0 := by
    have he : o-5+j = o ↔ 11-j = 6 := by
      constructor
      · intro h
        have h' : (j : ZMod m) = (↑(5:ℕ) : ZMod m) := by
          rw [show (↑(5:ℕ) : ZMod m) = 5 by norm_num]
          exact add_left_cancel (a := o-5) (by rw [h,sub_add_cancel])
        have ht := congrArg ZMod.val h'
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (show j < m by omega),
          Nat.mod_eq_of_lt (show 5 < m by omega)] at ht
        omega
      · intro h
        rw [show j = 5 by omega]
        norm_num
    simp only [hh, he]
  have hc0 : core (X (o-5-1)) := by rwa [show o-5-1 = o-6 by ring]
  have hs := chk_ok (chk_ok path11 (hX (o-5-1))) (hX (o-5))
  rw [if_pos (And.intro hc0 hc)] at hs
  have h := window_ok X A H B (o-5) (by omega) hX hv ha hb hcenter hs
  let W := word (win X (o-5)) 11
  have hd (j : ℕ) (hj : j ≤ 12) : colAt W j = X (o-5+j-1) :=
    digits (win X (o-5)) (fun i => hX _) 11 j hj
  have h0' : colAt W 0 = colAt W 11 := by
    rw [hd 0 (by decide), hd 11 (by decide)]
    push_cast
    convert h0 using 2 <;> ring
  have h1' : colAt W 1 = colAt W 12 := by
    rw [hd 1 (by decide), hd 12 (by decide)]
    push_cast
    convert h1 using 2 <;> ring
  simp only [known11,decide_eq_true_eq] at h
  rcases h h0' h1' with h|h|h|h|h|h
  · exact ⟨6,0,by decide,by decide,by decide,h⟩
  · exact ⟨8,1,by decide,by decide,by decide,h⟩
  · exact ⟨8,0,by decide,by decide,by decide,h⟩
  · exact ⟨5,0,by decide,by decide,by decide,h⟩
  · exact ⟨3,1,by decide,by decide,by decide,h⟩
  · exact ⟨3,0,by decide,by decide,by decide,h⟩

private def row (a : ZMod m) (d k : ℕ) : ZMod m :=
  if d = 0 then a-k else a+k

private def trit (x y z : ℤ) : ℕ := (x+2*y+3*z).toNat

private def tri (f : ZMod m → ZMod m → ℤ) (a x : ZMod m) (d : ℕ) : ℕ :=
  trit (f (row a d 3) x) (f (row a d 2) x) (f (row a d 1) x)

private def code (f : ZMod m → ZMod m → ℤ) (a x : ZMod m) : ℕ :=
  tri f a x 0 + 4*(f a x).toNat + 8*tri f a x 1

private def quiet (z : ZMod m → ZMod m → ℤ) (a : ZMod m) : Prop :=
  ∀ d x, z (row a d 2) x = 0 ∧ z (row a d 3) x = 0

private theorem trit_spec {x y z : ℤ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (hz : z = 0 ∨ z = 1) (hs : x+y+z ≤ 1) :
    trit x y z < 4 ∧ (dig (trit x y z) 1 : ℤ) = x ∧
      (dig (trit x y z) 2 : ℤ) = y ∧ (dig (trit x y z) 3 : ℤ) = z := by
  unfold trit dig
  split_ifs <;> omega

private def encoded (f : ZMod m → ZMod m → ℤ) (a : ZMod m) : Prop :=
  ∀ x, code f a x < 32 ∧ (mid (code f a x) : ℤ) = f a x ∧
    ∀ d : ℕ, d ≤ 1 →
     (dig (side d (code f a x)) 1 : ℤ) = f (row a d 3) x ∧
     (dig (side d (code f a x)) 2 : ℤ) = f (row a d 2) x ∧
     (dig (side d (code f a x)) 3 : ℤ) = f (row a d 1) x

private def coverEq (f z : ZMod m → ZMod m → ℤ) : Prop :=
  ∀ i j, z i j = f i j + f i (j-1) + f i (j+1) + f (i-1) j + f (i+1) j - 1

omit [NeZero m] in
private theorem along {f z : ZMod m → ZMod m → ℤ} (hz : coverEq f z) (a x : ZMod m)
    (d k : ℕ) :
    z (row a d (k+1)) x =
      f (row a d (k+1)) x + f (row a d (k+1)) (x-1) + f (row a d (k+1)) (x+1)
       + f (row a d k) x + f (row a d (k+2)) x - 1 := by
  rw [hz]
  by_cases hd : d = 0 <;> simp only [row,hd,if_true,if_false] <;> push_cast <;> ring_nf

omit [NeZero m] in
private theorem encode_ok {f z : ZMod m → ZMod m → ℤ} {a : ZMod m}
    (bits : ∀ i j, f i j = 0 ∨ f i j = 1)
    (hz : coverEq f z) (hq : quiet z a) : encoded f a := by
  intro x
  have hs (d : ℕ) : tri f a x d < 4 ∧ (dig (tri f a x d) 1 : ℤ) = f (row a d 3) x ∧
      (dig (tri f a x d) 2 : ℤ) = f (row a d 2) x ∧ (dig (tri f a x d) 3 : ℤ) = f (row a d 1) x := by
    apply trit_spec (bits _ _) (bits _ _) (bits _ _)
    have h : z (row a d 2) x = f (row a d 2) x + f (row a d 2) (x-1) +
        f (row a d 2) (x+1) + f (row a d 1) x + f (row a d 3) x - 1 := along hz a x d 1
    have hl := bits (row a d 2) (x-1)
    have hr := bits (row a d 2) (x+1)
    have hp := (hq d x).1
    omega
  have h0 := (hs 0).1
  have h1 := (hs 1).1
  have hm := bits a x
  have hh (d : ℕ) (hd : d ≤ 1) : side d (code f a x) = tri f a x d := by
    interval_cases d <;> norm_num [side, code] <;> omega
  refine ⟨?_,?_,?_⟩
  · unfold code; omega
  · unfold mid code; omega
  · intro d hd
    rw [hh d hd]
    exact (hs d).2

omit [NeZero m] in
private theorem arm {f z : ZMod m → ZMod m → ℤ} {a : ZMod m}
    (he : encoded f a) (hz : coverEq f z) (hq : quiet z a) (x : ZMod m)
    (d : ℕ) (hd : d ≤ 1) :
    let p := side d (code f a (x-1))
    let c := side d (code f a x)
    let y := side d (code f a (x+1))
    (ext0 p c y : ℤ) + f (row a d 4) x = 1 ∧
    ext1 p c y = 1 ∧
    (ext2 p c y (mid (code f a x)) : ℤ) = z (row a d 1) x + 1 := by
  have h0 := (he (x-1)).2.2 d hd
  have h1 := (he x).2.2 d hd
  have h2 := (he (x+1)).2.2 d hd
  have hm := (he x).2.1
  have c1 := along hz a x d 0
  have c2 := along hz a x d 1
  have c3 := along hz a x d 2
  have hz0 : row a d 0 = a := by simp [row]
  rw [hz0] at c1
  norm_num at c1 c2 c3
  have hq' := hq d x
  dsimp only [ext0,ext1,ext2]
  omega

omit [NeZero m] in
private theorem valid_code {f z : ZMod m → ZMod m → ℤ} {a : ZMod m}
    (bits : ∀ i j, f i j = 0 ∨ f i j = 1) (he : encoded f a) (hz : coverEq f z)
    (hn : ∀ i j, 0 ≤ z i j) (hq : quiet z a) (x : ZMod m) :
    valid (code f a (x-1)) (code f a x) (code f a (x+1))
      (z (a-1) x).toNat (z a x).toNat (z (a+1) x).toNat := by
  have hs (d : ℕ) (hd : d ≤ 1) := arm he hz hq x d hd
  have h0 := hs 0 (by decide)
  have h1 := hs 1 (by decide)
  have b0 := bits (row a 0 4) x
  have b1 := bits (row a 1 4) x
  have n0 := hn (a-1) x
  have n1 := hn (a+1) x
  have hc : scoreC (code f a (x-1)) (code f a x) + mid (code f a (x+1)) =
      (z a x).toNat + 1 := by
    have hp := (he (x-1)).2.1
    have hm := (he x).2.1
    have hy := (he (x+1)).2.1
    have ha := ((he x).2.2 0 (by decide)).2.2
    have hb := ((he x).2.2 1 (by decide)).2.2
    have hz' := hz a x
    have hn' := hn a x
    norm_num [row] at ha hb
    unfold scoreC
    omega
  norm_num [row] at h0 h1 b0 b1
  simp only [valid,sat,decide_eq_true_eq]
  omega

omit [NeZero m] in
private theorem read_rim {f z : ZMod m → ZMod m → ℤ} {a o : ZMod m}
    (bits : ∀ i j, f i j = 0 ∨ f i j = 1) (he : encoded f a) (hz : coverEq f z)
    (hq : quiet z a) {i d : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 11) (hd : d ≤ 1) :
    (rim (word (win (code f a) (o-5)) 11) i d : ℤ) = f (row a d 4) (o-5+i-1) := by
  let W := word (win (code f a) (o-5)) 11
  have hcol (j : ℕ) (hj : j ≤ 12) :
      colAt W j = code f a (o-5+j-1) :=
    digits (win (code f a) (o-5)) (fun x => (he _).1) 11 j hj
  change (rim W i d : ℤ) = _
  unfold rim
  rw [hcol (i-1) (by omega), hcol i (by omega), hcol (i+1) (by omega)]
  rw [show o-5+(↑(i-1):ZMod m)-1 = o-5+i-1-1 by rw [Nat.cast_sub hi]; push_cast; ring,
      show o-5+(↑(i+1):ZMod m)-1 = o-5+i-1+1 by push_cast; ring]
  have ha := (arm he hz hq (o-5+i-1) d hd).1
  have hb := bits (row a d 4) (o-5+i-1)
  omega

omit [NeZero m] in
private theorem read_hit {f z : ZMod m → ZMod m → ℤ} {a o : ZMod m}
    (bits : ∀ i j, f i j = 0 ∨ f i j = 1) (he : encoded f a) (hz : coverEq f z)
    (hq : quiet z a) {i d : ℕ} (hi : 3 ≤ i) (hi' : i ≤ 8) (hd : d ≤ 1)
    (h : hit (word (win (code f a) (o-5)) 11) i d) :
    ∃ j, f (row a d 1) j = 1 ∧ f (row a d 1) (j+1) = 1 ∧
      ((f (row a d 4) (j-1) = 1 ∧ f (row a d 4) j = 1 ∧
       2 ≤ f (row a (1-d) 4) j + f (row a (1-d) 4) (j+1) + f (row a (1-d) 4) (j+2)) ∨
      (f (row a d 4) (j+1) = 1 ∧ f (row a d 4) (j+2) = 1 ∧
       2 ≤ f (row a (1-d) 4) (j-1) + f (row a (1-d) 4) j + f (row a (1-d) 4) (j+1))) := by
  let W := word (win (code f a) (o-5)) 11
  let j := o-5+i-1
  have hcol (k : ℕ) (hk : k ≤ 12) :
      colAt W k = code f a (o-5+k-1) :=
    digits (win (code f a) (o-5)) (fun x => (he _).1) 11 k hk
  have hminus : o-5+(↑(i-1):ZMod m)-1 = j-1 := by
    dsimp [j]
    rw [Nat.cast_sub (show 1 ≤ i by omega)]
    push_cast
    ring
  have hplus : o-5+(↑(i+1):ZMod m)-1 = j+1 := by dsimp [j]; push_cast; ring
  have hplus2 : o-5+(↑(i+2):ZMod m)-1 = j+2 := by dsimp [j]; push_cast; ring
  have range4 (l : ℕ) (hl : l ≤ 1) :
      (rim W (i-1) l : ℤ) = f (row a l 4) (j-1) ∧
      (rim W i l : ℤ) = f (row a l 4) j ∧
      (rim W (i+1) l : ℤ) = f (row a l 4) (j+1) ∧
      (rim W (i+2) l : ℤ) = f (row a l 4) (j+2) := by
    rw [← hminus,← hplus,← hplus2]
    exact ⟨read_rim bits he hz hq (by omega) (by omega) hl,
      read_rim bits he hz hq (by omega) (by omega) hl,
      read_rim bits he hz hq (by omega) (by omega) hl,
      read_rim bits he hz hq (by omega) (by omega) hl⟩
  change hit W i d at h
  obtain ⟨h0,h1,hr⟩ := h
  rw [hcol i (by omega)] at h0
  rw [hcol (i+1) (by omega), hplus] at h1
  have hu := ((he j).2.2 d hd).2.2
  have hv := ((he (j+1)).2.2 d hd).2.2
  change side d (code f a j) = 3 at h0
  rw [h0] at hu
  rw [h1] at hv
  norm_num [dig] at hu hv
  refine ⟨j,hu.symm,hv.symm,?_⟩
  have l1 := range4 d hd
  have l2 := range4 (1-d) (by omega)
  omega

omit [NeZero m] in
private theorem separated (a : ZMod m) (d : ℕ) (hd : d ≤ 1) (hm : 16 ≤ m) :
    (row a d 1 = a-1 ∨ row a d 1 = a+1) ∧
    (row a d 4 = row a d 1 - 3 ∨ row a d 4 = row a d 1 + 3) ∧
    row a d 1 ≠ row a d 4 ∧ row a d 1 ≠ row a (1-d) 4 := by
  have ne (k : ℕ) (h1 : 0 < k) (h2 : k < m) : (k : ZMod m) ≠ 0 := by
    intro h
    have hw := congrArg ZMod.val h
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt h2,ZMod.val_zero] at hw
    omega
  have h3 : (3 : ZMod m) ≠ 0 := ne 3 (by omega) (by omega)
  have h5 : (5 : ZMod m) ≠ 0 := ne 5 (by omega) (by omega)
  interval_cases d <;> norm_num [row]
  · refine ⟨Or.inl (by ring), ?_, ?_⟩
    · intro h; apply h3
      calc
        (3 : ZMod m) = 4-1 := by ring
        _ = 0 := sub_eq_zero.mpr h.symm
    · intro h; apply h5
      calc
        (5 : ZMod m) = (a+4)-(a-1) := by ring
        _ = 0 := sub_eq_zero.mpr h.symm
  · refine ⟨Or.inr (by ring), ?_, ?_⟩
    · intro h; apply h3
      calc
        (3 : ZMod m) = 4-1 := by ring
        _ = 0 := sub_eq_zero.mpr h.symm
    · intro h; apply h5
      calc
        (5 : ZMod m) = (a+1)-(a-4) := by ring
        _ = 0 := sub_eq_zero.mpr h

private theorem pair_sum (F : ZMod m → ℤ) (hn : ∀ i, 0 ≤ F i) {i j : ZMod m}
    (h : i ≠ j) : F i + F j ≤ ∑ k, F k := by
  have he := Finset.sum_le_sum_of_subset_of_nonneg (f := F) (Finset.subset_univ ({i,j} : Finset _))
    (fun a _ _ => hn a)
  simpa [h] using he

private theorem singleton_row (F : ZMod m → ℤ) (hn : ∀ i, 0 ≤ F i)
    (hs : ∑ i, F i = 1) :
    ∃ o : ZMod m, ∀ x, (F x).toNat = if x = o then 1 else 0 := by
  have ex : ∃ o, F o ≠ 0 := by
    by_contra! hh
    simp [hh] at hs
  obtain ⟨o,ho⟩ := ex
  have hp : 0 ≤ F o := hn o
  have hb : F o ≤ ∑ i, F i := single_le_sum (f := F) (fun i _ => hn i) (mem_univ o)
  refine ⟨o,fun x => ?_⟩
  by_cases h : x = o
  · rw [if_pos h,h]; omega
  · rw [if_neg h]
    have he := pair_sum F hn h
    omega

omit [NeZero m] in
private theorem hpair {f z : ZMod m → ZMod m → ℤ}
    (bits : ∀ i j, f i j = 0 ∨ f i j = 1) (hz : coverEq f z)
    (t j : ZMod m) (h : f t j = 1) (h' : f t (j+1) = 1) :
    1 ≤ z t j ∧ 1 ≤ z t (j+1) := by
  have hl := hz t j
  have hr := hz t (j+1)
  rw [add_sub_cancel_right] at hr
  have h1 := bits t (j-1)
  have h2 := bits t (j+1+1)
  have h3 := bits (t-1) j
  have h4 := bits (t+1) j
  have h5 := bits (t-1) (j+1)
  have h6 := bits (t+1) (j+1)
  omega

private theorem columns {f z : ZMod m → ZMod m → ℤ}
    (bits : ∀ i j, f i j = 0 ∨ f i j = 1) (hz : coverEq f z) (hn : ∀ i j, 0 ≤ z i j)
    {t b e j : ZMod m} (h1 : t ≠ b) (h2 : t ≠ e)
    (h : f t j = 1) (h' : f t (j+1) = 1)
    (he : (f b (j-1) = 1 ∧ f b j = 1 ∧ 2 ≤ f e j + f e (j+1) + f e (j+2)) ∨
        (f b (j+1) = 1 ∧ f b (j+2) = 1 ∧ 2 ≤ f e (j-1) + f e j + f e (j+1))) :
    2 ≤ ∑ i, z i j ∧ 2 ≤ ∑ i, z i (j+1) := by
  have hm := hpair bits hz t j h h'
  have hf (u : ZMod m) : 2 ≤ f e (u-1) + f e u + f e (u+1) → 1 ≤ z e u := by
    have hv := hz e u
    have hx := bits (e-1) u
    have hy := bits (e+1) u
    omega
  have hj : j+1+1 = j+2 := by ring
  rcases he with ⟨hb,hb',hs⟩ | ⟨hb,hb',hs⟩
  · have hv := hpair bits hz b (j-1) hb (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at hv
    have hu := hf (j+1)
    rw [add_sub_cancel_right,hj] at hu
    have hx := pair_sum (fun i => z i j) (fun i => hn i j) h1
    have hy := pair_sum (fun i => z i (j+1)) (fun i => hn i (j+1)) h2
    omega
  · have hv := hpair bits hz b (j+1) hb (by rwa [hj])
    have hu := hf j hs
    have hx := pair_sum (fun i => z i j) (fun i => hn i j) h2
    have hy := pair_sum (fun i => z i (j+1)) (fun i => hn i (j+1)) h1
    omega

theorem geom_B {r : ℕ} (hm : m = 5*r+1) (hr : 3 ≤ r)
    (f : ZMod m → ZMod m → ℤ)
    (bits : ∀ i j, f i j = 0 ∨ f i j = 1)
    (z : ZMod m → ZMod m → ℤ)
    (hz : ∀ i j, z i j = f i j + f i (j-1) + f i (j+1) + f (i-1) j + f (i+1) j - 1)
    (hn : ∀ i j, 0 ≤ z i j)
    (w : ZMod m → ℤ) (hw : ∀ i, w i = ∑ j, z i j)
    (a : ZMod m)
    (h : w (a-3) = 0 ∧ w (a-2) = 0 ∧ w (a-1) = 2 ∧ w a = 1 ∧
      w (a+1) = 2 ∧ w (a+2) = 0 ∧ w (a+3) = 0) :
    ∃ t j, (t = a-1 ∨ t = a+1) ∧ f t j = 1 ∧ f t (j+1) = 1 ∧
      2 ≤ ∑ i, z i j ∧ 2 ≤ ∑ i, z i (j+1) ∧
      ∃ b, (b = t-3 ∨ b = t+3) ∧
        ((f b (j-1) = 1 ∧ f b j = 1) ∨ (f b (j+1) = 1 ∧ f b (j+2) = 1)) := by
  obtain ⟨hm3,hm2,hm1,h0,hp1,hp2,hp3⟩ := h
  have hq : quiet z a := by
    have hz' (i x : ZMod m) (hi : w i = 0) : z i x = 0 := by
      have hx : z i x ≤ ∑ j, z i j :=
        single_le_sum (f := z i) (fun j _ => hn i j) (mem_univ x)
      have h1 := hw i
      have h2 := hn i x
      omega
    intro d x
    by_cases hd : d = 0
    · simpa [row,hd] using And.intro (hz' _ x hm2) (hz' _ x hm3)
    · simpa [row,hd] using And.intro (hz' _ x hp2) (hz' _ x hp3)
  have he := encode_ok bits hz hq
  have hsum (i : ZMod m) (hi : w i = 2) : ∑ j, (z i j).toNat ≤ 2 := by
    have ht : ((∑ j, (z i j).toNat : ℕ) : ℤ) = w i := by
      rw [Nat.cast_sum,hw]
      exact Finset.sum_congr rfl (fun j _ => Int.toNat_of_nonneg (hn i j))
    omega
  obtain ⟨o,ho⟩ := singleton_row (z a) (hn a) ((hw a).symm.trans h0)
  obtain ⟨i,d,hi,hi',hd,hit'⟩ := anchored hm hr (code f a)
    (fun j => (z (a-1) j).toNat) (fun j => (z a j).toNat) (fun j => (z (a+1) j).toNat)
    o (fun x => (he x).1) (valid_code bits he hz hn hq) (hsum _ hm1) (hsum _ hp1) ho
  obtain ⟨j,hj,hj',hcomp⟩ := read_hit bits he hz hq hi hi' hd hit'
  obtain ⟨ht,hb,hne,hne'⟩ := separated a d hd (by omega)
  have hcols := columns bits hz hn hne hne' hj hj' hcomp
  refine ⟨row a d 1,j,ht,hj,hj',hcols.1,hcols.2,row a d 4,hb,?_⟩
  exact hcomp.imp (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩)
end TorusEight

namespace TorusEight
open Finset
variable {m : ℕ}

def bonus (w : ZMod m → ℤ) (i : ZMod m) : ℤ :=
  if w (i-5) = 0 ∧ w (i-4) = 0 ∧ w (i-3) = 2 ∧ w (i-2) = 0 ∧ w (i-1) = 0
  then 2
  else if w (i-7) = 0 ∧ w (i-6) = 0 ∧ w (i-5) = 2 ∧ w (i-4) = 1 ∧
      w (i-3) = 2 ∧ w (i-2) = 0 ∧ w (i-1) = 0
  then 1
  else 0



private def pot (t b u : ℕ) : ℤ :=
  ((((0xccccccccaaaacc66cc2ccccccccccccccccccccccccc8accc6a8cc88cc4cccccccccccccccccccccccccaccc68aa6466cc55cc4ccccccccccccc8888cc44cc0cccccccccccccccccccccaccc88caa6a8cc66cc2ccccccccccccccccccccccccccccc88884444cc33cc2ccccccccccccccccccc88cc4ccccccccccccccccccccccccc8accc6a8cc8acc6cccccccccccccccccccccccccaccc8ccc6ccc7ccc8ccc9cabccccccccccccaccc8ccc6ccc7ccc8ccc9cccccccccccaccc8ccc6ccc4ccc5bbb6aaa7756ccccccccccccaccc8ccc689a579946887556ccccccccaccc8ccc689a64869777ca6acc9cccccccccccccaabcc88acaabccaccccccccc9799c955cb1bcb7ccb9ccbaccccccccccccc8804cc8cccacccacccacccaccccccccccccc9737cc8ccc8ccc8ccc8ccc8cccbccccccccc : ℕ) >>> (4*(t*36+b*4+u))) % 16 : ℕ) : ℤ)

private def prevCode (t : ℕ) : ℕ :=
  if t ≤ 8 then t else if t = 11 ∨ t = 14 then 4 else 3

private def step (t b : ℕ) : ℕ :=
  if b = 3 then
    if t = 4 then 9 else if t = 9 then 10 else if t = 11 then 12
    else if t = 12 then 13 else if t = 14 then 15 else if t = 15 then 16 else 3
  else if b = 4 then
    if t = 10 ∨ t = 13 ∨ t = 16 then 11 else if t = 12 then 14 else 4
  else b

private def prize (t b : ℕ) : ℤ :=
  if b = 4 then (if t = 13 then 4 else if t = 16 then 2 else 0) else 0

private def cnt (u : ℕ) : ℤ := if u = 0 then 1 else (u : ℤ)-1

private def penalty (u v : ℕ) : ℤ :=
  if u = 0 then 1 else max 0 (cnt u - 2*cnt v)

private def bound (a b c : ℤ) (u v : ℕ) : ℤ :=
  let l := if a = -3 ∨ b = -3 ∨ c = -3 then 0 else a + 3*b + c - 1
  max (max l (cnt u + cnt v)) (if 2 ≤ u ∨ 2 ≤ v then 2 else 0)

private def estimate (a b c : ℤ) (u v : ℕ) : ℤ :=
  let w := bound a b c u v
  let n := max a 0 + max c 0
  let q := max (-a) 0 + max (-c) 0
  let small := u < 3 ∨ v < 3
  let z := if b < 0 then 2*w-2+3*q else
      if small then max (2*n+q-4) (3*b-w-5+3*n) else 2*n+q-4
  z + 2*(penalty u v + penalty v u + if small then w - cnt u - cnt v else 0)

private def edge (t B C u v : ℕ) : Prop :=
  let a := (prevCode t : ℤ)-3
  let b := (B : ℤ)-3
  let c := (C : ℤ)-3
  (a = 5 ∨ b = 5 ∨ c = 5 ∨ bound a b c u v ≤ a+3*b+c-1) →
  pot (step t B) C v ≤ pot t B u + estimate a b c u v + prize t B

private instance edgeDec (t B C u v : ℕ) : Decidable (edge t B C u v) := by
  unfold edge
  infer_instance

private def scan : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && scan n f

private theorem scan_ok {n i : ℕ} {f : ℕ → Bool} (h : scan n f = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    by_cases hn : i = n
    · exact hn.symm ▸ h.1
    · exact ih h.2 (by omega)

private def rowCheck (t : ℕ) : Bool :=
  scan 9 fun B => scan 9 fun C => scan 4 fun u => scan 4 fun v => decide (edge t B C u v)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked : scan 17 rowCheck = true := by decide +kernel

private theorem edge_ok {t B C u v : ℕ} (ht : t < 17) (hB : B < 9)
    (hC : C < 9) (hu : u < 4) (hv : v < 4) : edge t B C u v := by
  have h := scan_ok checked ht
  unfold rowCheck at h
  exact of_decide_eq_true (scan_ok (scan_ok (scan_ok (scan_ok h hB) hC) hu) hv)

private def clip (x : ℤ) : ℕ := ((max (-3) (min 5 x))+3).toNat

private def legal (x y : ℤ) : Prop :=
  -3 ≤ y ∧ y ≤ 5 ∧ (y = -3 ∨ y ≤ x) ∧ (y = 5 ∨ x ≤ y)

private theorem clip_legal (x : ℤ) : legal x ((clip x : ℤ)-3) := by
  unfold legal clip
  omega

private theorem clip_small (x : ℤ) : clip x < 9 := by unfold clip; omega

private def reprE (u : ℕ) (x : ℤ) : Prop :=
  (u = 0 ∧ x = 1) ∨ (u = 1 ∧ x = 0) ∨ (u = 2 ∧ x = 1) ∨ (u = 3 ∧ 2 ≤ x)

private def tag (x a b : ℤ) : ℕ :=
  if x = 0 then 1 else if a < 2 ∨ b < 2 then 0 else if x = 1 then 2 else 3

private theorem tag_spec {x a b : ℤ} (hx : 0 ≤ x) (ha : x ≤ a) (hb : x ≤ b) :
    reprE (tag x a b) x ∧ (2 ≤ tag x a b → 2 ≤ a ∧ 2 ≤ b) := by
  unfold tag reprE
  split_ifs <;> omega

private def fee (u : ℕ) (x y : ℤ) : ℤ :=
  if u = 0 then x else max 0 (x-2*y)

private theorem fee_nonneg {x : ℤ} (hx : 0 ≤ x) (y : ℤ) (u : ℕ) : 0 ≤ fee u x y := by
  unfold fee
  split <;> omega

private theorem clipped_fee {u v : ℕ} {E F : ℤ} (hu : reprE u E) (hv : reprE v F)
    (hs : u < 3 ∨ v < 3) :
    penalty u v + penalty v u - cnt u - cnt v = fee u E F + fee v F E - E - F := by
  rcases hu with (⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩) <;>
    rcases hv with (⟨rfl,k⟩|⟨rfl,k⟩|⟨rfl,k⟩|⟨rfl,k⟩) <;>
    norm_num [cnt, penalty, fee] <;> omega

private def psi (x : ℤ) : ℤ := 2 * max x 0 + max (-x) 0

private def adj (A B C : ℤ) : ℤ := 4*(B-1)+psi A+psi C-2*psi B

private theorem adj_eq {A B C w : ℤ} (hw : w = A+3*B+C-1) :
    (B < 0 → adj A B C = 2*w-2+3*(max (-A) 0 + max (-C) 0)) ∧
    (0 ≤ B → adj A B C = 2*(max A 0 + max C 0)+max (-A) 0+max (-C) 0-4 ∧
      adj A B C = 3*B-w-5+3*(max A 0 + max C 0)) := by
  unfold adj psi
  omega

private theorem bound_spec {A B C a b c w E F : ℤ} {u v : ℕ}
    (ha : legal A a) (hb : legal B b) (hc : legal C c)
    (hw : w = A+3*B+C-1) (he : reprE u E) (hf : reprE v F)
    (hwc : E+F ≤ w) (hbig : 2 ≤ u ∨ 2 ≤ v → 2 ≤ w) :
    bound a b c u v ≤ w ∧ (a = 5 ∨ b = 5 ∨ c = 5 ∨ bound a b c u v ≤ a+3*b+c-1) := by
  have hu : 0 ≤ cnt u ∧ cnt u ≤ E := by unfold cnt; unfold reprE at he; split <;> omega
  have hv : 0 ≤ cnt v ∧ cnt v ≤ F := by unfold cnt; unfold reprE at hf; split <;> omega
  unfold legal at ha hb hc
  have hl : bound a b c u v ≤ w := by
    dsimp only [bound]
    split_ifs <;> omega
  exact ⟨hl, by omega⟩

private theorem estimate_le {A B C a b c w E F : ℤ} {u v : ℕ}
    (ha : legal A a) (hb : legal B b) (hc : legal C c)
    (hw : w = A+3*B+C-1) (he : reprE u E) (hf : reprE v F)
    (hwc : E+F ≤ w) (hl : bound a b c u v ≤ w) :
    estimate a b c u v ≤ adj A B C + 2*(w-E-F + fee u E F + fee v F E) := by
  have hn : max a 0 + max c 0 ≤ max A 0 + max C 0 := by unfold legal at ha hc; omega
  have hq : max (-a) 0 + max (-c) 0 ≤ max (-A) 0 + max (-C) 0 := by
    unfold legal at ha hc
    omega
  have hneg : b < 0 → 2*bound a b c u v-2+3*(max (-a) 0 + max (-c) 0) ≤ adj A B C := by
    intro h
    have hh := (adj_eq hw).1 (by unfold legal at hb; omega)
    omega
  have hpos : ¬ b < 0 →
      2*(max a 0 + max c 0)+(max (-a) 0 + max (-c) 0)-4 ≤ adj A B C ∧
      3*b-w-5+3*(max a 0 + max c 0) ≤ adj A B C := by
    intro h
    have hh := (adj_eq hw).2 (by unfold legal at hb; omega)
    have hb' : b ≤ B := by unfold legal at hb; omega
    omega
  by_cases hs : u < 3 ∨ v < 3
  · have hp := clipped_fee he hf hs
    simp only [estimate, if_pos hs]
    split
    · have := hneg (by assumption)
      omega
    · have := hpos (by assumption)
      omega
  · have hu : u = 3 ∧ 2 ≤ E := by unfold reprE at he; omega
    have hv : v = 3 ∧ 2 ≤ F := by unfold reprE at hf; omega
    have hpen : penalty u v + penalty v u = 0 := by rw [hu.1,hv.1]; decide
    have hf1 := fee_nonneg (show 0 ≤ E by omega) F u
    have hf2 := fee_nonneg (show 0 ≤ F by omega) E v
    simp only [estimate, if_neg hs]
    split
    · have := hneg (by assumption)
      omega
    · have := hpos (by assumption)
      omega

private def hist8 (a b c d e f g h : ℤ) : ℕ :=
  if a = 1 then
    if b = 0 ∧ c = 0 ∧ d = 1 then 11
    else if b = 0 ∧ c = 1 ∧ d = 0 ∧ e = 0 ∧ f = 1 then 14 else 4
  else if a = 0 ∧ b = 1 then
    if c = 0 ∧ d = 0 ∧ e = 1 then 12
    else if c = 0 ∧ d = 1 ∧ e = 0 ∧ f = 0 ∧ g = 1 then 15 else 9
  else if a = 0 ∧ b = 0 ∧ c = 1 then
    if d = 0 ∧ e = 0 ∧ f = 1 then 13
    else if d = 0 ∧ e = 1 ∧ f = 0 ∧ g = 0 ∧ h = 1 then 16 else 10
  else clip a

private theorem hist8_spec (a b c d e f g h : ℤ) :
    hist8 a b c d e f g h < 17 ∧ prevCode (hist8 a b c d e f g h) = clip a := by
  have ha := clip_small a
  unfold hist8
  split_ifs <;> simp [prevCode, show clip a ≤ 8 by omega] <;> unfold clip <;> omega

private theorem hist8_step (a b c d e f g h x : ℤ) :
    step (hist8 a b c d e f g h) (clip x) = hist8 x a b c d e f g := by
  have ha := clip_small a
  have ha0 : clip a = 3 ↔ a = 0 := by unfold clip; omega
  have ha1 : clip a = 4 ↔ a = 1 := by unfold clip; omega
  by_cases hx : x = 1
  · subst x
    change step _ 4 = _
    have hh : step (clip a) 4 = 4 := by unfold step; split_ifs <;> omega
    simp only [hist8, if_true]
    split_ifs <;> first | rfl | exact hh | (rw [hh]; omega) | (norm_num [step]; omega)
  by_cases hz : x = 0
  · subst x
    change step _ 3 = _
    have hh : a ≠ 1 → step (clip a) 3 = 3 := by intro ha'; unfold step; split_ifs <;> omega
    simp only [hist8, show clip 0 = 3 by rfl, true_and]
    split_ifs <;> first | rfl | omega
  have h3 : clip x ≠ 3 := by unfold clip; omega
  have h4 : clip x ≠ 4 := by unfold clip; omega
  simp [step,h3,h4,hist8,hx,hz]

private def hist (c : ZMod m → ℤ) (i : ZMod m) : ℕ :=
  hist8 (c (i-1)) (c (i-2)) (c (i-3)) (c (i-4)) (c (i-5)) (c (i-6)) (c (i-7)) (c (i-8))

private theorem hist_step (c : ZMod m → ℤ) (i : ZMod m) :
    step (hist c i) (clip (c i)) = hist c (i+1) := by
  unfold hist
  rw [hist8_step]
  congr 2 <;> ring

private theorem hist_prize (c w : ZMod m → ℤ)
    (hw : ∀ i, w i = c (i-1) + 3*c i + c (i+1) - 1) (i : ZMod m) :
    prize (hist c i) (clip (c i)) ≤ 2 * bonus w i := by
  have hm : 0 ≤ bonus w i := by unfold bonus; split_ifs <;> omega
  have hc : clip (c i) = 4 ↔ c i = 1 := by unfold clip; omega
  have he (n : ZMod m) : w (i-n) = c (i-(n+1)) + 3*c (i-n) + c (i-(n-1)) - 1 := by
    rw [hw, show i-n-1 = i-(n+1) by abel, show i-n+1 = i-(n-1) by abel]
  have h1 := he 1
  have h2 := he 2
  have h3 := he 3
  have h4 := he 4
  have h5 := he 5
  have h6 := he 6
  have h7 := he 7
  norm_num at h1 h2 h3 h4 h5 h6 h7
  have hb := clip_small (c (i-1))
  unfold prize
  split_ifs with ht h13 h16
  · have hs : c (i-1) = 0 ∧ c (i-2) = 0 ∧ c (i-3) = 1 ∧ c (i-4) = 0 ∧
        c (i-5) = 0 ∧ c (i-6) = 1 := by
      unfold hist hist8 at h13
      split_ifs at h13 <;> omega
    unfold bonus
    split_ifs <;> omega
  · have hs : c (i-1) = 0 ∧ c (i-2) = 0 ∧ c (i-3) = 1 ∧ c (i-4) = 0 ∧
        c (i-5) = 1 ∧ c (i-6) = 0 ∧ c (i-7) = 0 ∧ c (i-8) = 1 := by
      unfold hist hist8 at h16
      split_ifs at h16 <;> omega
    unfold bonus
    split_ifs <;> omega
  all_goals omega

private def marks (E w : ZMod m → ℤ) (i : ZMod m) : ℕ := tag (E i) (w i) (w (i+1))

private def lf (E w : ZMod m → ℤ) (i : ZMod m) : ℤ :=
  fee (marks E w i) (E i) (E (i-1))

private def rf (E w : ZMod m → ℤ) (i : ZMod m) : ℤ :=
  fee (marks E w i) (E i) (E (i+1))

private def valAt (c w E : ZMod m → ℤ) (i : ZMod m) : ℤ :=
  pot (hist c i) (clip (c i)) (marks E w (i-1))

private theorem marks_spec (E w : ZMod m → ℤ) (hE : ∀ i, 0 ≤ E i)
    (hcap : ∀ i, E (i-1) + E i ≤ w i) (i : ZMod m) :
    reprE (marks E w i) (E i) ∧ (2 ≤ marks E w i → 2 ≤ w i ∧ 2 ≤ w (i+1)) := by
  have hi := hcap i
  have hj := hcap (i+1)
  rw [add_sub_cancel_right] at hj
  exact tag_spec (hE i) (by have := hE (i-1); omega) (by have := hE (i+1); omega)

private theorem local_step (c w E : ZMod m → ℤ)
    (hw : ∀ i, w i = c (i-1) + 3*c i + c (i+1) - 1)
    (hE : ∀ i, 0 ≤ E i) (hcap : ∀ i, E (i-1) + E i ≤ w i) (i : ZMod m) :
    valAt c w E (i+1) ≤ valAt c w E i + adj (c (i-1)) (c i) (c (i+1)) +
       2*(w i-E (i-1)-E i + rf E w (i-1) + lf E w i) + 2*bonus w i := by
  have ht : hist c i < 17 ∧ prevCode (hist c i) = clip (c (i-1)) :=
    hist8_spec _ _ _ _ _ _ _ _
  obtain ⟨hu,ha⟩ := marks_spec E w hE hcap (i-1)
  obtain ⟨hv,hb⟩ := marks_spec E w hE hcap i
  rw [sub_add_cancel] at ha
  have hbig : 2 ≤ marks E w (i-1) ∨ 2 ≤ marks E w i → 2 ≤ w i := by
    rintro (h|h)
    · exact (ha h).2
    · exact (hb h).1
  obtain ⟨hl,hpre⟩ := bound_spec (clip_legal _) (clip_legal _) (clip_legal _)
    (hw i) hu hv (hcap i) hbig
  have est := estimate_le (clip_legal _) (clip_legal _) (clip_legal _)
    (hw i) hu hv (hcap i) hl
  have cu : marks E w (i-1) < 4 := by unfold reprE at hu; omega
  have cv : marks E w i < 4 := by unfold reprE at hv; omega
  have ed := edge_ok ht.1 (clip_small (c i)) (clip_small (c (i+1))) cu cv
  dsimp only [edge] at ed
  rw [ht.2, hist_step] at ed
  specialize ed hpre
  have hp := hist_prize c w hw i
  unfold valAt rf lf
  rw [add_sub_cancel_right,sub_add_cancel]
  rw [add_assoc (pot _ _ _) (adj _ _ _)]
  exact le_trans ed (add_le_add (add_le_add le_rfl est) hp)

private theorem charge {E L R w w' s : ℤ}
    (hzero : w < 2 ∨ w' < 2 → s ≤ 0)
    (hs : s ≤ 2*E) (hL : s ≤ E + 2*L)
    (hR : s ≤ E + 2*R) (hLR : s ≤ 2*L+2*R) :
    fee (tag E w w') E L + fee (tag E w w') E R + s ≤ 2*E := by
  by_cases h : tag E w w' = 0
  · have hz : w < 2 ∨ w' < 2 := by
      unfold tag at h
      split_ifs at h
      omega
    have hs0 := hzero hz
    simp only [fee, if_pos h]
    omega
  · simp only [fee, if_neg h]
    omega

variable [NeZero m]

private theorem shift (f : ZMod m → ℤ) (d : ZMod m) :
    ∑ i, f (i+d) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight d) f

private theorem shift_sub (f : ZMod m → ℤ) (d : ZMod m) :
    ∑ i, f (i-d) = ∑ i, f i := by
  simpa only [sub_eq_add_neg] using shift f (-d)

theorem cyclic_bound {m : ℕ} [NeZero m] (c w E s : ZMod m → ℤ)
    (hw : ∀ i, w i = c (i-1) + 3*c i + c (i+1) - 1)
    (hE : ∀ i, 0 ≤ E i)
    (hcap : ∀ i, E (i-1) + E i ≤ w i)
    (hzero : ∀ i, w i < 2 ∨ w (i+1) < 2 → s i ≤ 0)
    (hs : ∀ i, s i ≤ 2*E i)
    (hL : ∀ i, s i ≤ E i + 2*E (i-1))
    (hR : ∀ i, s i ≤ E i + 2*E (i+1))
    (hLR : ∀ i, s i ≤ 2*E (i-1) + 2*E (i+1)) :
    8*(m:ℤ) + 5*(∑ i, s i) ≤ 7*(∑ i, w i) + 5*(∑ i, bonus w i) := by
  have hch (i : ZMod m) : lf E w i + rf E w i + s i ≤ 2*E i :=
    charge (hzero i) (hs i) (hL i) (hR i) (hLR i)
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hch i)
  have hloc := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ local_step c w E hw hE hcap i)
  have hwt := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hw i)
  have hpm : ∑ i, psi (c (i-1)) = ∑ i, psi (c i) := shift_sub (fun j ↦ psi (c j)) 1
  have hpp : ∑ i, psi (c (i+1)) = ∑ i, psi (c i) := shift (fun j ↦ psi (c j)) 1
  simp only [adj, sum_add_distrib, sum_sub_distrib, ← mul_sum, hpm, hpp,
    shift, shift_sub, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at htotal hloc hwt
  linarith
end TorusEight

namespace TorusEight
open Finset
variable {m : ℕ} [NeZero m]

theorem total_shift (f : ZMod m → ℤ) (a : ZMod m) :
    (∑ i, f (i+a)) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight a) f

theorem total_left (f : ZMod m → ℤ) (a : ZMod m) :
    (∑ i, f (i-a)) = ∑ i, f i := by
  simpa only [sub_eq_add_neg] using total_shift f (-a)

/-- An isolated double excess uses two units in a single row.
The seven-line pattern can use either of its two double rows.
Their available rows are disjoint, even across the cyclic cut. -/
theorem total_bonus (w P : ZMod m → ℤ) (hn : ∀ i, 0 ≤ P i)
    (hg : ∀ i, bonus w i = 2 → 2 ≤ P (i-3))
    (hb : ∀ i, bonus w i = 1 → 1 ≤ P (i-5) + P (i-3)) :
    ∑ i, bonus w i ≤ ∑ i, P i := by
  let loan (i : ZMod m) : ℤ := if bonus w i = 1 then P (i-5) else 0
  have q (i : ZMod m) : (i+2)-5 = i-3 := by ring
  have u (i : ZMod m) : (i+2)-4 = i-2 := by ring
  have excl (i : ZMod m) (h : bonus w (i+2) = 1) : bonus w i = 0 := by
    have hh : w (i-2) = 1 := by
      unfold bonus at h
      split at h
      · contradiction
      split at h
      · rename_i hp
        rw [← u i]
        exact hp.2.2.2.1
      · contradiction
    unfold bonus
    simp [hh]
  have bound (i : ZMod m) : bonus w i ≤ P (i-3) + loan i - loan (i+2) := by
    have plain := hn (i-3)
    unfold loan
    rw [q]
    by_cases ho : bonus w (i+2) = 1
    · simp [ho, excl i ho]
    rw [if_neg ho, sub_zero]
    split
    · rename_i he
      rw [he]
      exact (hb i he).trans_eq (add_comm _ _)
    · rename_i ne
      have cases : bonus w i = 0 ∨ bonus w i = 1 ∨ bonus w i = 2 := by
        unfold bonus
        split
        · simp
        · split <;> simp
      have z := hg i
      omega
  have result := sum_le_sum (s := (univ : Finset (ZMod m))) fun i _ => bound i
  rw [sum_sub_distrib, sum_add_distrib, total_shift loan, total_left, add_sub_cancel_right] at result
  exact result

/-- The capacity at a pair of adjacent rows is paid by the actual neighboring
centers and their companions at horizontal displacement three. -/
theorem cost_of_pairs (w : ZMod m → ℤ) (e : ZMod m → ZMod m → ℤ)
    (he : ∀ i j, 0 ≤ e i j) :
    let E := fun i => ∑ j, e i j
    let A := fun i j => if w i < 2 ∨ w (i+1) < 2 then (0:ℤ) else
      min (e i j) (e (i-1) (j-3) + e (i-1) (j+3)) +
      min (e i j) (e (i+1) (j-3) + e (i+1) (j+3))
    let s := fun i => ∑ j, A i j
    (∀ i j, 0 ≤ A i j) ∧
    (∀ i, w i < 2 ∨ w (i+1) < 2 → s i ≤ 0) ∧
    (∀ i, s i ≤ 2*E i) ∧
    (∀ i, s i ≤ E i + 2*E (i-1)) ∧
    (∀ i, s i ≤ E i + 2*E (i+1)) ∧
    (∀ i, s i ≤ 2*E (i-1) + 2*E (i+1)) := by
  intro E A s
  let d := fun (i j : ZMod m) => e i (j-3) + e i (j+3)
  have dd (i : ZMod m) : (∑ j, d i j) = 2 * E i := by
    dsimp only [d, E]
    rw [sum_add_distrib, total_left, total_shift, two_mul]
  have nn (i j : ZMod m) : 0 ≤ d i j := add_nonneg (he ..) (he ..)
  have ab (i j : ZMod m) :
      0 ≤ A i j ∧ A i j ≤ e i j + e i j ∧ A i j ≤ e i j + d (i-1) j ∧
      A i j ≤ e i j + d (i+1) j ∧ A i j ≤ d (i-1) j + d (i+1) j := by
    have h0 := he i j
    have h1 := nn (i-1) j
    have h2 := nn (i+1) j
    dsimp only [d] at h1 h2
    dsimp only [A,d]
    split <;> omega
  refine ⟨fun i j => (ab i j).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h
    simp only [s, A, if_pos h, sum_const_zero, le_refl]
  · intro i
    have p := sum_le_sum (s := univ) fun j _ => (ab i j).2.1
    rw [sum_add_distrib, ← two_mul] at p
    exact p
  · intro i
    have p := sum_le_sum (s := univ) fun j _ => (ab i j).2.2.1
    rw [sum_add_distrib, dd] at p
    exact p
  · intro i
    have p := sum_le_sum (s := univ) fun j _ => (ab i j).2.2.2.1
    rw [sum_add_distrib, dd] at p
    exact p
  · intro i
    have p := sum_le_sum (s := univ) fun j _ => (ab i j).2.2.2.2
    rw [sum_add_distrib, dd, dd] at p
    exact p


/-- One directional estimate. Only the two explicitly stated strip rules
and the finite arithmetic certificate are used. -/
theorem one_direction {r : ℕ} (hm : m = 5*r+1) (hr : 3 ≤ r)
    (f : ZMod m → ZMod m → ℤ)
    (bits : ∀ i j, f i j = 0 ∨ f i j = 1)
    (z : ZMod m → ZMod m → ℤ)
    (hz : ∀ i j, z i j = f i j + f i (j-1) + f i (j+1) + f (i-1) j + f (i+1) j - 1)
    (hn : ∀ i j, 0 ≤ z i j)
    (w : ZMod m → ℤ) (_hw : ∀ i, w i = ∑ j, z i j)
    (v : ZMod m → ℤ) (hv : ∀ j, v j = ∑ i, z i j)
    (hg : ∀ (a : ZMod m)
        (_h : w (a-2) = 0 ∧ w (a-1) = 0 ∧ w a = 2 ∧ w (a+1) = 0 ∧ w (a+2) = 0),
        ∃ j, f a j = 1 ∧ f a (j+1) = 1 ∧
          (∃ b, (b = a-3 ∨ b = a+3) ∧ f b (j-1) = 1 ∧ f b j = 1) ∧
          (∃ b, (b = a-3 ∨ b = a+3) ∧ f b (j+1) = 1 ∧ f b (j+2) = 1))
    (hb : ∀ (a : ZMod m)
        (_h : w (a-3) = 0 ∧ w (a-2) = 0 ∧ w (a-1) = 2 ∧ w a = 1 ∧
          w (a+1) = 2 ∧ w (a+2) = 0 ∧ w (a+3) = 0),
        ∃ t j, (t = a-1 ∨ t = a+1) ∧ f t j = 1 ∧ f t (j+1) = 1 ∧
          2 ≤ ∑ i, z i j ∧ 2 ≤ ∑ i, z i (j+1) ∧
          ∃ b, (b = t-3 ∨ b = t+3) ∧
            ((f b (j-1) = 1 ∧ f b j = 1) ∨ (f b (j+1) = 1 ∧ f b (j+2) = 1)))
 :
    8*(m:ℤ) + 5*(∑ i, bonus w i) ≤ 7*(∑ i, v i) + 5*(∑ i, bonus v i) := by
  let c := fun j => (∑ i, f i j) - (r:ℤ)
  have hc (j : ZMod m) : v j = c (j-1) + 3*c j + c (j+1) - 1 := by
    have ht : (m:ℤ) = 5*(r:ℤ)+1 := by exact_mod_cast hm
    rw [hv]
    simp only [hz, c, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul]
    have lm := total_left (fun i => f i j) 1
    have lp := total_shift (fun i => f i j) 1
    linarith
  have pos (i j : ZMod m) : 0 ≤ f i j := by rcases bits i j with h|h <;> omega
  let e := fun i j => min (f j i) (f j (i+1))
  let E := fun i => ∑ j, e i j
  let A := fun i j => if v i < 2 ∨ v (i+1) < 2 then (0:ℤ) else
    min (e i j) (e (i-1) (j-3) + e (i-1) (j+3)) +
    min (e i j) (e (i+1) (j-3) + e (i+1) (j+3))
  let s := fun i => ∑ j, A i j
  let P := fun j => ∑ i, A i j
  have he (i j : ZMod m) : 0 ≤ e i j := le_min (pos ..) (pos ..)
  have ee (i : ZMod m) : 0 ≤ E i := sum_nonneg (fun j _ => he i j)
  have cap (i : ZMod m) : E (i-1) + E i ≤ v i := by
    dsimp only [E]
    rw [← sum_add_distrib, hv]
    refine sum_le_sum ?_
    intro j _
    dsimp only [e]
    rw [sub_add_cancel]
    have nz := hn j i
    rcases bits j i with b|b
    · omega
    · have x := hz j i
      have y := pos (j-1) i
      have t := pos (j+1) i
      omega
  obtain ⟨na,za,u,l,o,p⟩ := cost_of_pairs v e he
  have hp (j : ZMod m) : 0 ≤ P j := sum_nonneg (fun i _ => na i j)
  have ap (i j : ZMod m) : A i j ≤ P j :=
    single_le_sum (s := univ) (f := fun k => A k j) (fun k _ => na k j) (mem_univ i)
  have nz3 : (3:ZMod m) ≠ 0 := by
    have hlt : 3 < m := by omega
    have eq : (3:ZMod m).val = 3 := by
      simpa using (ZMod.val_natCast_of_lt hlt)
    intro h
    rw [h, ZMod.val_zero] at eq
    contradiction
  have adj (a j : ZMod m) (h : f a j = 1) (hh : f a (j+1) = 1) :
      1 ≤ z a j ∧ 1 ≤ z a (j+1) := by
    have h1 := hz a j
    have h2 := hz a (j+1)
    rw [add_sub_cancel_right] at h2
    have b1 := pos a (j-1)
    have b2 := pos (a-1) j
    have b3 := pos (a+1) j
    have b4 := pos a (j+1+1)
    have b5 := pos (a-1) (j+1)
    have b6 := pos (a+1) (j+1)
    omega
  have v2 (a b j : ZMod m) (t : b = a-3 ∨ b = a+3)
      (aa : 1 ≤ z a j) (bb : 1 ≤ z b j) : 2 ≤ v j := by
    have ne : a ≠ b := by
      rintro rfl
      rcases t with ht|ht
      · exact nz3 (sub_eq_self.mp ht.symm)
      · exact nz3 (add_eq_left.mp ht.symm)
    have sub : ({a,b} : Finset (ZMod m)) ⊆ univ := subset_univ _
    have pq := sum_le_sum_of_subset_of_nonneg (f := fun i => z i j)
      sub (fun k _ _ => hn k j)
    rw [sum_pair ne] at pq
    rw [hv]
    omega
  have comp (a b j : ZMod m) (t : b = a-3 ∨ b = a+3)
      (x : f b j = 1) (y : f b (j+1) = 1) : 1 ≤ e j (a-3) + e j (a+3) := by
    have h : e j b = 1 := by simp only [e, x, y, min_self]
    have h1 := he j (a-3)
    have h2 := he j (a+3)
    rcases t with rfl|rfl <;> omega

  have pg (i : ZMod m) (q : bonus w i = 2) : 2 ≤ P (i-3) := by
    have h : w (i-5) = 0 ∧ w (i-4) = 0 ∧ w (i-3) = 2 ∧ w (i-2) = 0 ∧ w (i-1) = 0 := by
      unfold bonus at q
      split at q
      · assumption
      · split at q <;> contradiction
    obtain ⟨j,x,y,⟨b,t,qb,rb⟩,⟨d,u,qd,rd⟩⟩ := hg (i-3) (by
      rw [show i-3-2=i-5 by ring, show i-3-1=i-4 by ring,
        show i-3+1=i-2 by ring, show i-3+2=i-1 by ring]
      exact h)
    have h1 := adj (i-3) j x y
    have h2 := adj b (j-1) qb (by simpa using rb)
    rw [sub_add_cancel] at h2
    have h3 := adj d (j+1) qd (by rw [show j+1+1=j+2 by ring]; exact rd)
    have a1 := v2 _ _ _ t h1.1 h2.2
    have a2 := v2 _ _ _ u h1.2 h3.1
    have k1 := comp _ _ (j-1) t qb (by simpa using rb)
    have k2 := comp _ _ (j+1) u qd (by rw [show j+1+1=j+2 by ring]; exact rd)
    have yy : e j (i-3) = 1 := by simp only [e, x, y, min_self]
    apply le_trans _ (ap j (i-3))
    dsimp only [A]
    rw [if_neg (by omega), yy, min_eq_left k1, min_eq_left k2]
    norm_num
  have pb (i : ZMod m) (q : bonus w i = 1) : 1 ≤ P (i-5) + P (i-3) := by
    have h : w (i-7) = 0 ∧ w (i-6) = 0 ∧ w (i-5) = 2 ∧ w (i-4) = 1 ∧
        w (i-3) = 2 ∧ w (i-2) = 0 ∧ w (i-1) = 0 := by
      unfold bonus at q
      split at q
      · contradiction
      · split at q
        · assumption
        · contradiction
    obtain ⟨a,j,t,x,y,a1,a2,b,u,zp⟩ := hb (i-4) (by
      rw [show i-4-3=i-7 by ring, show i-4-2=i-6 by ring, show i-4-1=i-5 by ring,
        show i-4+1=i-3 by ring, show i-4+2=i-2 by ring, show i-4+3=i-1 by ring]
      exact h)
    rw [← hv] at a1 a2
    have yy : e j a = 1 := by simp only [e, x, y, min_self]
    have pay : 1 ≤ A j a := by
      dsimp only [A]
      rw [if_neg (by omega), yy]
      have ll := he (j-1) (a-3)
      have lr := he (j-1) (a+3)
      have rl := he (j+1) (a-3)
      have rr := he (j+1) (a+3)
      rcases zp with ⟨p1,p2⟩|⟨p1,p2⟩
      · have k := comp _ _ (j-1) u p1 (by simpa using p2)
        omega
      · have k := comp _ _ (j+1) u p1 (by rw [show j+1+1=j+2 by ring]; exact p2)
        omega
    have pp := pay.trans (ap j a)
    rw [show i-4-1=i-5 by ring, show i-4+1=i-3 by ring] at t
    have hl := hp (i-5)
    have hr' := hp (i-3)
    rcases t with rfl|rfl <;> omega
  have tot : ∑ i, bonus w i ≤ ∑ i, s i := by
    dsimp only [s]
    rw [sum_comm]
    exact total_bonus w P hp pg pb
  have result := cyclic_bound c v E s hc ee cap za u l o p
  omega


open OMA.S_oeis_a094087

/-- Waste on a square is covered by summing the two directional estimates,
so the transfer terms cancel. -/
theorem square {r : ℕ} (hm : m = 5*r+1) (hr : 3 ≤ r)
    (D : Finset (ZMod m × ZMod m))
    (hD : ∀ v, ∃ d ∈ D, d = v ∨ Adj d v) :
    8*(m:ℤ) ≤ 7*(5*(D.card:ℤ) - (m:ℤ)^2) := by
  let f : ZMod m → ZMod m → ℤ := fun i j => if (i,j) ∈ D then 1 else 0
  let z := fun i j => f i j + f i (j-1) + f i (j+1) + f (i-1) j + f (i+1) j - 1
  let w := fun i => ∑ j, z i j
  let v := fun j => ∑ i, z i j
  have bits (i j : ZMod m) : f i j = 0 ∨ f i j = 1 := by
    unfold f
    split <;> simp
  have nn (i j : ZMod m) : 0 ≤ f i j := by
    rcases bits i j with h|h <;> omega
  have cover (i j : ZMod m) : 0 ≤ z i j := by
    obtain ⟨⟨u,t⟩, hut, hd⟩ := hD (i,j)
    have he : f u t = 1 := if_pos hut
    simp only [Adj, Prod.mk.injEq] at hd
    have a1 := nn i j
    have a2 := nn i (j-1)
    have a3 := nn i (j+1)
    have a4 := nn (i-1) j
    have a5 := nn (i+1) j
    unfold z
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, h₁ | h₁⟩ | ⟨rfl, h₁ | h₁⟩
    · omega
    all_goals rw [h₁] at he; omega
  have hz (i j : ZMod m) :
      z i j = f i j + f i (j-1) + f i (j+1) + f (i-1) j + f (i+1) j - 1 := rfl
  have hz' (i j : ZMod m) :
      z j i = f j i + f (j-1) i + f (j+1) i + f j (i-1) + f j (i+1) - 1 := by
    unfold z
    ring
  have x := one_direction hm hr f bits z hz cover w (fun _ => rfl) v (fun _ => rfl)
    (geom_G hm hr f bits z hz cover w (fun _ => rfl)) (geom_B hm hr f bits z hz cover w (fun _ => rfl))
  have y := one_direction hm hr (Function.swap f) (fun i j => bits j i)
    (Function.swap z) hz' (fun i j => cover j i) v (fun _ => rfl) w (fun _ => rfl)
    (geom_G hm hr (Function.swap f) (fun i j => bits j i) (Function.swap z) hz'
      (fun i j => cover j i) v (fun _ => rfl))
    (geom_B hm hr (Function.swap f) (fun i j => bits j i) (Function.swap z) hz'
      (fun i j => cover j i) v (fun _ => rfl))
  have eq : (∑ i, ∑ j, f i j) = (D.card:ℤ) := by
    rw [← Fintype.sum_prod_type (fun t : ZMod m × ZMod m => if t ∈ D then (1:ℤ) else 0)]
    simp only [sum_boole, filter_mem_eq_inter, univ_inter]
  have tot : (∑ i, w i) = 5*(D.card:ℤ) - (m:ℤ)^2 := by
    have l := total_left (fun i => ∑ j, f i j) 1
    have p := total_shift (fun i => ∑ j, f i j) 1
    simp only [w, hz, sum_sub_distrib, sum_add_distrib, total_left, total_shift,
      sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    linarith
  have sw : (∑ j, v j) = ∑ i, w i := sum_comm
  omega


end TorusEight

namespace TorusEight
open Finset OMA.S_oeis_a094087

/-- For every dominating set on the square torus of side 5r+1 ≥ 11,
seven times the total excess is at least eight times the side. -/
theorem eight_sevenths (r : ℕ) (hr : 2 ≤ r) (D : Finset (ZMod (5*r+1) × ZMod (5*r+1)))
    (hD : ∀ v, ∃ d ∈ D, d = v ∨ Adj d v) :
    8 * ((5*r+1 : ℕ) : ℤ) ≤
      7 * (5 * (D.card : ℤ) - ((5*r+1 : ℕ) : ℤ)^2) := by
  by_cases b : r = 2
  · subst r
    have h : 27 ≤ D.card := TorusBase.eleven D hD
    norm_num
    omega
  · exact square (r := r) rfl (by omega) D hD

/-- A uniform lower bound on the number of centers. -/
theorem lower_card (r : ℕ) (hr : 2 ≤ r) (D : Finset (ZMod (5*r+1) × ZMod (5*r+1)))
    (hD : ∀ v, ∃ d ∈ D, d = v ∨ Adj d v) :
    (5*r+1)*r + (3*(5*r+1)+6)/7 ≤ D.card := by
  have h := eight_sevenths r hr D hD
  have hh : (5*r+1)*r*7 + 3*(5*r+1) ≤ D.card*7 := by
    zify
    push_cast at h
    linarith
  omega

end TorusEight

theorem OMA.solution : OMA.R_oeis_a094087_R1_H1_R3.H1 := by
  intro r hr m D hd
  have u := TorusEight.eight_sevenths r hr D hd
  dsimp only [m]
  zify
  push_cast at u
  linarith
