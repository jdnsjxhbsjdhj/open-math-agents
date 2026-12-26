import Mathlib

/- RO(G)-graded Bredon cohomology of G/H for G = Z/n, H a subgroup of order d, with coefficients in the
   constant Mackey functor Z, in the degrees j - k L and k L - j, where L is the rotation of the
   complex plane by a primitive n-th root of unity and k >= 1.

   Which cofiber sequences to use: S(kL)_+ -> S^0 -> S^(kL), together with the cell filtration of the
   free G-sphere S(kL). It gives S^(kL) one cell of type G/G in dimension 0 and one cell of type G/e in
   each of the dimensions 1, ..., 2k. Its attaching maps are, in turn, the augmentation, 1 - g, the
   norm, 1 - g, the norm, and so on. Smashing with (G/H)_+ gives the cells below.

   For the constant Mackey functor Z the cellular cochains of (G/H)_+ smash S^(kL) are the G-invariant
   integral functions on G/H x (cells), and so are the cellular chains (invariant chains, since the
   transfer from K to L is multiplication by the index). `Ch` is this group, `up` is the coboundary and
   `down` the boundary. The cohomology of the first complex is the reduced group H^j_G((G/H)_+ smash
   S^(kL)) = H^(j - kL)_G(G/H), the homology of the second one is H^(kL - j)_G(G/H).

   The theorem computes both for every n, every subgroup H and every k >= 1:
   H^(j - kL)_G(G/H) is Z for j = 2k, is Z/d for j = 3, 5, ..., 2k - 1 and is 0 otherwise;
   H^(kL - j)_G(G/H) is Z for j = 2k, is Z/d for j = 0, 2, ..., 2k - 2 and is 0 otherwise.
   So the answer depends on d only, as the isomorphism H_G(G/H) = H_H(point) predicts.

   Scope: the degrees a + bL only (not other characters of G, and not the sign representation for even n).
   The passage from the G-space S^(kL) to its cellular complex is explained here and not formalized. -/
namespace OMA.S_mo_187308

/-- Isotropy group of the cells of dimension `j` of `S^(kL)`. -/
def isotropy (n : ℕ) : ℕ → AddSubgroup (ZMod n)
  | 0 => ⊤
  | _ + 1 => ⊥

/-- Integral functions on `G/H x G`. Functions on `G/H x G/K` are those periodic under `K`. -/
abbrev Fn {n : ℕ} (H : AddSubgroup (ZMod n)) : Type := (ZMod n ⧸ H) → ZMod n → ℤ

/-- `G`-invariant functions on `G/H x (cells of dimension j of S^(kL))`. -/
def Ch {n : ℕ} (H : AddSubgroup (ZMod n)) (k j : ℕ) : AddSubgroup (Fn H) where
  carrier := {f | (∀ (g : ZMod n) c x, f ((g : ZMod n ⧸ H) + c) (g + x) = f c x) ∧
    (∀ c x, ∀ y ∈ isotropy n j, f c (x + y) = f c x) ∧ (2 * k < j → f = 0)}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩
  add_mem' := fun {a b} ha hb => ⟨fun g c x => by simp [ha.1, hb.1],
    fun c x y hy => by simp [ha.2.1 c x y hy, hb.2.1 c x y hy],
    fun h => by simp [ha.2.2 h, hb.2.2 h]⟩
  neg_mem' := fun {a} ha => ⟨fun g c x => by simp [ha.1],
    fun c x y hy => by simp [ha.2.1 c x y hy], fun h => by simp [ha.2.2 h]⟩

/-- Dual of `e_x ↦ e_x - e_(x+1)`. -/
def coshift {n : ℕ} (H : AddSubgroup (ZMod n)) : Fn H →+ Fn H :=
  AddMonoidHom.mk' (fun f c x => f c x - f c (x + 1)) fun a b => by
    funext c x; simp only [Pi.add_apply]; ring

/-- The map `e_x ↦ e_x - e_(x+1)` on chains. -/
def shift {n : ℕ} (H : AddSubgroup (ZMod n)) : Fn H →+ Fn H :=
  AddMonoidHom.mk' (fun f c x => f c x - f c (x - 1)) fun a b => by
    funext c x; simp only [Pi.add_apply]; ring

/-- The norm `e_x ↦ ∑ y, e_y`; it is its own dual. -/
def norm {n : ℕ} [NeZero n] (H : AddSubgroup (ZMod n)) : Fn H →+ Fn H :=
  AddMonoidHom.mk' (fun f c _ => ∑ y, f c y) fun a b => by
    funext c x; simp [Finset.sum_add_distrib]

/-- Coboundary from dimension `j` to dimension `j + 1`; for `j = 0` the pullback along `G → G/G`. -/
def up {n : ℕ} [NeZero n] (H : AddSubgroup (ZMod n)) (j : ℕ) : Fn H →+ Fn H :=
  if j = 0 then AddMonoidHom.id _ else if Odd j then coshift H else norm H

/-- Boundary from dimension `j + 1` to dimension `j`; for `j = 0` the pushforward along `G → G/G`. -/
def down {n : ℕ} [NeZero n] (H : AddSubgroup (ZMod n)) (j : ℕ) : Fn H →+ Fn H :=
  if j = 0 then norm H else if Odd j then shift H else norm H

def cocycles {n : ℕ} [NeZero n] (H : AddSubgroup (ZMod n)) (k j : ℕ) : AddSubgroup (Fn H) :=
  if j < 2 * k then Ch H k j ⊓ (up H j).ker else Ch H k j

def coboundaries {n : ℕ} [NeZero n] (H : AddSubgroup (ZMod n)) (k : ℕ) : ℕ → AddSubgroup (Fn H)
  | 0 => ⊥
  | j + 1 => if j < 2 * k then (Ch H k j).map (up H j) else ⊥

def cycles {n : ℕ} [NeZero n] (H : AddSubgroup (ZMod n)) (k : ℕ) : ℕ → AddSubgroup (Fn H)
  | 0 => Ch H k 0
  | j + 1 => Ch H k (j + 1) ⊓ (down H j).ker

def boundaries {n : ℕ} [NeZero n] (H : AddSubgroup (ZMod n)) (k j : ℕ) : AddSubgroup (Fn H) :=
  (Ch H k (j + 1)).map (down H j)

/-- `H^(j - kL)_G(G/H; Z)`. -/
abbrev Coh {n : ℕ} [NeZero n] (H : AddSubgroup (ZMod n)) (k j : ℕ) : Type :=
  cocycles H k j ⧸ (coboundaries H k j).addSubgroupOf (cocycles H k j)

/-- `H^(kL - j)_G(G/H; Z)`. -/
abbrev Hom {n : ℕ} [NeZero n] (H : AddSubgroup (ZMod n)) (k j : ℕ) : Type :=
  cycles H k j ⧸ (boundaries H k j).addSubgroupOf (cycles H k j)

theorem main : ∀ (n : ℕ) [NeZero n] (H : AddSubgroup (ZMod n)) (k : ℕ), 1 ≤ k → ∀ j : ℕ,
    (coboundaries H k j ≤ cocycles H k j ∧ boundaries H k j ≤ cycles H k j) ∧
    ((j = 2 * k → Nonempty (Coh H k j ≃+ ℤ)) ∧
      (Odd j → 3 ≤ j → j < 2 * k → Nonempty (Coh H k j ≃+ ZMod (Nat.card H))) ∧
      (j ≠ 2 * k → ¬ (Odd j ∧ 3 ≤ j ∧ j < 2 * k) → Subsingleton (Coh H k j))) ∧
    ((j = 2 * k → Nonempty (Hom H k j ≃+ ℤ)) ∧
      (Even j → j < 2 * k → Nonempty (Hom H k j ≃+ ZMod (Nat.card H))) ∧
      (j ≠ 2 * k → ¬ (Even j ∧ j < 2 * k) → Subsingleton (Hom H k j))) := by
  sorry

end OMA.S_mo_187308
