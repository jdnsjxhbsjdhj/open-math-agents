import OMAStatements.S_fullerene_patch_real_boundary_polynomially_many

/-!
# Polynomially many fillings of a real fullerene boundary

Credit: @mjkang-estrella
Problem: https://lefttosolve.com/p/fullerene-patch-real-boundary-polynomially-many
Source: P. Bonsma and F. Breuer, Finding Fullerene Patches in Polynomial Time,
https://arxiv.org/abs/0907.2627, Question 3. Statement formalized by @nlhoahiep.
I thank @Harry-Jing and @mrcoven94 for their public problem notes suggesting
gluing to a fixed complement and recovering the seam from a dart. Their proposed
global counting route involves Thurston's enumeration and, for the complement,
the related shallow-patch solution by @Qwert-ly (PR #351671). Neither result is
used here. The depth estimate on the filled side is related to Bonsma and
Breuer's Lemma 3. We give a direct peeling argument in the dart model.

The key new ingredient is local counting with *no* bound on the size of the
complement. For closed maps with F the face successor, J edge reversal,
(FJ)^3 = J^2 = 1, and F^6 = 1 except at a bounded number of darts, the
radius-r word neighbourhood has polynomially many possibilities (World.poly_local).
The translations J F^(-3), F^2 J F commute off the exceptional darts. We describe
their orbits in strips of cyclic rows between marked rows, with piecewise
translations across the cuts. Bounded walks can only test signs of linear
forms with bounded coefficients in a fixed number of strip parameters. We
bound the number of sign patterns by linear independence and the Sauer-Shelah
lemma. This handles even strips whose height or circumference is arbitrarily large.

For an individual patch, the Euler inequality on a connected union of faces
is proved by a linear injection using vertex and face potentials. With at most
five pentagons, peeling either one face or a whole layer strictly reduces
the perimeter. Thus all inner darts are reached in at most 6n steps from the
seam. We glue by reversing the face cycles on the complementary side. The
two patches have 60 pentagonal darts in total. The seam itself is traversed
in at most 5n steps, so matching word neighbourhoods out to 11n+1 yields
an isomorphism fixing all boundary labels.
-/

namespace PatchBound
open Finset Function
noncomputable section
open scoped Classical

/- Bounded observations of a fixed number of integer parameters.
   We count their possible signs using Sauer-Shelah. -/

variable {I : Type} [Fintype I]

def dot (a : I → ℤ) (p : I → ℕ) : ℤ := ∑ i, a i * (p i : ℤ)

def Agrees (p q : I → ℕ) (n : ℕ) : Prop :=
  ∀ a : I → ℤ, (∀ i, (a i).natAbs ≤ n) → (0 < dot a p ↔ 0 < dot a q)

def Twin (p q : I → ℕ) (n x y : ℕ) : Prop :=
  ∃ a : I → ℤ, (∀ i, (a i).natAbs ≤ n) ∧ dot a p = x ∧ dot a q = y

namespace Twin
variable {p q : I → ℕ} {n m r x y z w : ℕ}

lemma zero : Twin p q 0 0 0 :=
  ⟨0, by simp, by simp [dot], by simp [dot]⟩

lemma par (p q : I → ℕ) (i : I) : Twin p q 1 (p i) (q i) := by
  refine ⟨fun j => if i = j then 1 else 0, ?_, ?_, ?_⟩
  · intro j; dsimp only; split <;> simp
  · simp [dot, ite_mul]
  · simp [dot, ite_mul]

lemma mono (h : Twin p q n x y) (hn : n ≤ m) : Twin p q m x y :=
  let ⟨a,b,c⟩ := h; ⟨a, fun i => (b i).trans hn, c⟩

lemma add (h : Twin p q n x y) (k : Twin p q m z w) :
    Twin p q (n+m) (x+z) (y+w) := by
  obtain ⟨a, ha, ax, ay⟩ := h
  obtain ⟨b, hb, bz, bw⟩ := k
  refine ⟨fun i => a i + b i, fun i => (Int.natAbs_add_le ..).trans (Nat.add_le_add (ha i) (hb i)), ?_, ?_⟩
  · rw [Nat.cast_add, ← ax, ← bz]; simp [dot, add_mul, Finset.sum_add_distrib]
  · rw [Nat.cast_add, ← ay, ← bw]; simp [dot, add_mul, Finset.sum_add_distrib]

lemma symm (h : Twin p q n x y) : Twin q p n y x :=
  let ⟨a,b,c,d⟩ := h; ⟨a,b,d,c⟩

lemma lt (h : Twin p q n x y) (k : Twin p q m z w) (g : Agrees p q r)
    (l : n+m ≤ r) : (x < z ↔ y < w) := by
  obtain ⟨a, ha, ax, ay⟩ := h
  obtain ⟨b, hb, bz, bw⟩ := k
  have e := g (fun i => b i - a i) (fun i =>
    (Int.natAbs_sub_le ..).trans ((Nat.add_le_add (hb i) (ha i)).trans (by omega)))
  simp only [dot, sub_mul, Finset.sum_sub_distrib] at *
  omega

lemma eq (h : Twin p q n x y) (k : Twin p q m z w) (g : Agrees p q r)
    (l : n+m ≤ r) : (x = z ↔ y = w) := by
  have := h.lt k g l
  have := k.lt h g (by omega)
  omega

lemma sub (h : Twin p q n x y) (k : Twin p q m z w) (hz : z ≤ x) (hw : w ≤ y) :
    Twin p q (n+m) (x-z) (y-w) := by
  obtain ⟨a, ha, ax, ay⟩ := h
  obtain ⟨b, hb, bz, bw⟩ := k
  refine ⟨fun i => a i - b i, fun i => (Int.natAbs_sub_le ..).trans (Nat.add_le_add (ha i) (hb i)), ?_, ?_⟩
  · rw [Nat.cast_sub hz, ← ax, ← bz]; simp [dot, sub_mul, Finset.sum_sub_distrib]
  · rw [Nat.cast_sub hw, ← ay, ← bw]; simp [dot, sub_mul, Finset.sum_sub_distrib]
end Twin

lemma Agrees.symm {p q : I → ℕ} {n : ℕ} (h : Agrees p q n) : Agrees q p n :=
  fun a ha => (h a ha).symm

lemma profile_dim {A : Type} [Fintype A] [DecidableEq A] (v : A → I → ℤ)
    (F : Finset (Finset A)) (hf : ∀ u ∈ F, ∃ p, ∀ a, a ∈ u ↔ 0 < dot (v a) p) :
    F.vcDim ≤ Fintype.card I := by
  refine Finset.sup_le fun s hs => ?_
  let w : s → I → ℚ := fun a i => (v a.val i : ℚ)
  have li : LinearIndependent ℚ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have nonpos : ∀ d : s → ℚ, (∑ i, d i • w i) = 0 → ∀ i, d i ≤ 0 := by
      intro d hd i
      by_contra! hi
      let t := univ.filter (fun a : s => 0 < d a)
      obtain ⟨u, hu, eu⟩ := (mem_shatterer.mp hs) (t := t.image Subtype.val)
        (by intro j hj; obtain ⟨a, -, rfl⟩ := mem_image.mp hj; exact a.property)
      obtain ⟨p, hp⟩ := hf u hu
      let f : (I → ℚ) →ₗ[ℚ] ℚ :=
        ∑ j, (p j : ℚ) • LinearMap.proj j
      have sign (a : s) : 0 < d a ↔ 0 < f (w a) := by
        have aux : f (w a) = (dot (v a.val) p : ℚ) := by
          simp [f, dot, w, LinearMap.sum_apply, mul_comm]
        rw [aux]
        have k := hp a.val
        have e : a.val ∈ u ↔ 0 < d a := by
          have hh := congrArg (fun r : Finset A => a.val ∈ r) eu
          simpa [t, a.property, Subtype.val_inj] using (Iff.of_eq hh)
        rw [← e, k]
        norm_cast
      have pos : 0 < ∑ a, d a * f (w a) := by
        refine sum_pos' (fun a _ => ?_) ⟨i, mem_univ _, mul_pos hi ((sign i).mp hi)⟩
        by_cases h : 0 < d a
        · exact (mul_pos h ((sign a).mp h)).le
        · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt h) (le_of_not_gt (mt (sign a).mpr h))
      apply_fun f at hd
      simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hd
      exact pos.ne' hd
    intro i
    have := nonpos c hc i
    have := nonpos (-c) (by simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hc, neg_zero]) i
    simp only [Pi.neg_apply] at *
    linarith
  simpa [Module.finrank_pi] using li.fintype_card_le_finrank

lemma profile_bound {k n : ℕ} (p : Fin k → I → ℕ)
    (h : ∀ i j, Agrees (p i) (p j) n → i = j) :
    k ≤ (Fintype.card I + 1) * ((2*n + 1)^Fintype.card I)^Fintype.card I := by
  let T := Icc (-(n : ℤ)) (n : ℤ)
  let A := I → ↥T
  let v : A → I → ℤ := fun a i => (a i).val
  let S := fun i => univ.filter (fun a : A => 0 < dot (v a) (p i))
  let F := univ.image S
  have inj : Injective S := by
    intro i j e
    apply h
    intro a ha
    let b : A := fun l => ⟨a l, mem_Icc.mpr (by have := ha l; omega)⟩
    have := congrArg (fun t : Finset A => b ∈ t) e
    simpa [S, v, b] using (Iff.of_eq this)
  have vc : F.vcDim ≤ Fintype.card I := by
    refine profile_dim v F ?_
    intro u hu; obtain ⟨i, -, rfl⟩ := mem_image.mp hu
    exact ⟨p i, fun a => by simp [S]⟩
  have ca : Fintype.card A = (2*n+1)^Fintype.card I := by
    unfold A; rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc]
    congr 1; omega
  calc
    k = F.card := by simp [F, card_image_of_injective _ inj]
    _ ≤ F.shatterer.card := card_le_card_shatterer _
    _ ≤ _ := card_shatterer_le_sum_vcDim
    _ ≤ ∑ _i ∈ Iic F.vcDim, (Fintype.card A)^Fintype.card I := by
      refine sum_le_sum fun i hi => (Nat.choose_le_pow ..).trans ?_
      exact Nat.pow_le_pow_right (by rw [ca]; positivity) ((mem_Iic.mp hi).trans vc)
    _ ≤ _ := by rw [sum_const, smul_eq_mul, Nat.card_Iic, ca]; gcongr

/- Coordinates on permutation cycles. -/

abbrev Perm (D : Type) := Equiv.Perm D

section Cycles
variable {D : Type} [Finite D] {X : Perm D} {x y z : D}

def Row (X : Perm D) (x y : D) := ∃ n : ℕ, X^[n] x = y

lemma per_pos (X : Perm D) (x : D) : 0 < minimalPeriod X x :=
  minimalPeriod_pos_of_mem_periodicPts (X.injective.mem_periodicPts x)

lemma Row.refl (X : Perm D) (x : D) : Row X x x := ⟨0,rfl⟩

lemma Row.trans (a : Row X x y) (b : Row X y z) : Row X x z := by
  obtain ⟨i,rfl⟩ := a; obtain ⟨j,rfl⟩ := b
  exact ⟨j+i, iterate_add_apply ..⟩

lemma Row.next (a : Row X x y) : Row X x (X y) := a.trans ⟨1,rfl⟩

lemma Row.norm (a : Row X x y) : ∃ i < minimalPeriod X x, X^[i] x = y := by
  obtain ⟨i,rfl⟩ := a
  exact ⟨_, Nat.mod_lt i (per_pos X x), iterate_mod_minimalPeriod_eq⟩

lemma Row.symm (a : Row X x y) : Row X y x := by
  obtain ⟨i,h,rfl⟩ := a.norm
  refine ⟨minimalPeriod X x-i, ?_⟩
  rw [← iterate_add_apply, Nat.sub_add_cancel h.le, iterate_minimalPeriod]

lemma Row.per (a : Row X x y) : minimalPeriod X y = minimalPeriod X x := by
  obtain ⟨i,rfl⟩ := a
  exact minimalPeriod_apply_iterate (X.injective.mem_periodicPts x) _

def offset (X : Perm D) (x y : D) : ℕ :=
  if h : Row X x y then h.norm.choose else minimalPeriod X x

lemma Row.off (a : Row X x y) :
    offset X x y < minimalPeriod X x ∧ X^[offset X x y] x = y := by
  simp only [offset, dif_pos a]
  exact a.norm.choose_spec

lemma off_iff : offset X x y < minimalPeriod X x ↔ Row X x y := by
  refine ⟨fun h => ?_, fun a => a.off.1⟩
  by_contra h'
  simp [offset, h'] at h

lemma orbitStep {Q : D → Prop} (b : Q x) (s : ∀ d, Q d → Q (X d)) (r : Row X x y) : Q y := by
  obtain ⟨i,rfl⟩ := r
  induction i with
  | zero => exact b
  | succ i h => rw [iterate_succ_apply']; exact s _ h

lemma row_complete {Q : D → Prop} (s : ∀ x, Q x → Q (X x)) (x : D) : Q (X x) ↔ Q x :=
  ⟨fun e => orbitStep e s ((Row.refl X x).next.symm), s _⟩

lemma iter_back (X : Perm D) (n : ℕ) (x : D) :
    X^[n] (X.symm^[n] x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, iterate_succ_apply' X.symm, X.apply_symm_apply, ih]

end Cycles

/- Cut the horizontal cycles into cylinders between marked rows.
   Both ends of each failure of commutativity have marked images. -/

structure Board (K D : Type) where
  X : Perm D
  Y : Perm D
  s : K → D
  br : ∀ d, Y (X d) ≠ X (Y d) →
    (∃ i, s i = Y (X d)) ∧ (∃ i, s i = X (Y d))

namespace Board

variable {K D : Type} [Finite D] (B : Board K D)

def mark (d : D) : Prop := ∃ i, Row B.X (B.s i) d

lemma marked (i : K) : B.mark (B.s i) := ⟨_, Row.refl ..⟩

lemma mark_row {d e : D} (h : B.mark d) (r : Row B.X d e) : B.mark e := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i, hi.trans r⟩

lemma mark_x (d : D) : B.mark (B.X d) ↔ B.mark d :=
  row_complete (fun _ h => B.mark_row h ((Row.refl ..).next)) d

lemma mark_yx (d : D) : B.mark (B.Y (B.X d)) ↔ B.mark (B.Y d) := by
  by_cases e : B.Y (B.X d) = B.X (B.Y d)
  · rw [e, B.mark_x]
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := B.br d e
  exact iff_of_true (hi ▸ B.marked i) ((B.mark_x _).mp (hj ▸ B.marked j))

lemma clear {d : D} (h : ¬ B.mark (B.Y d)) (a : ℕ) :
    ¬ B.mark (B.Y (B.X^[a] d)) ∧ B.Y (B.X^[a] d) = B.X^[a] (B.Y d) := by
  induction a with
  | zero => exact ⟨h,rfl⟩
  | succ a ih =>
    rw [iterate_succ_apply', iterate_succ_apply' B.X a (B.Y d), B.mark_yx, ← ih.2]
    refine ⟨ih.1, by_contra fun e => ?_⟩
    obtain ⟨j,hj⟩ := (B.br _ e).2
    exact ih.1 ((B.mark_x _).mp (hj ▸ B.marked j))

lemma has_next (i : K) : ∃ n : ℕ, B.mark (B.Y^[n+1] (B.s i)) := by
  obtain ⟨n,hn,h⟩ := B.Y.injective.mem_periodicPts (B.s i)
  refine ⟨n-1, ?_⟩
  rw [Nat.sub_add_cancel hn,h.eq]
  exact B.marked i

def ht (i : K) := Nat.find (B.has_next i)

def top (i : K) := B.Y^[B.ht i] (B.s i)
def back (i : K) := B.Y.symm (B.s i)

lemma top_next (i : K) : B.mark (B.Y (B.top i)) := by
  unfold top
  rw [← iterate_succ_apply' B.Y]
  exact Nat.find_spec (B.has_next i)

lemma before {i : K} {a : ℕ} (h : a < B.ht i) :
    ¬ B.mark (B.Y (B.Y^[a] (B.s i))) := by
  rw [← iterate_succ_apply' B.Y]
  exact Nat.find_min (B.has_next i) h

lemma level (i : K) (k : ℕ) {a : ℕ} (h : a ≤ B.ht i) :
    B.Y^[a] (B.X^[k] (B.s i)) = B.X^[k] (B.Y^[a] (B.s i)) ∧
    (0 < a → ¬ B.mark (B.Y^[a] (B.X^[k] (B.s i)))) := by
  induction a with
  | zero => exact ⟨rfl,by omega⟩
  | succ a ih =>
    rw [iterate_succ_apply', (ih (by omega)).1, iterate_succ_apply' B.Y a (B.s i)]
    have z := B.clear (B.before h) k
    exact ⟨z.2, fun _ => z.1⟩

lemma width (i : K) {a : ℕ} (h : a ≤ B.ht i) :
    minimalPeriod B.X (B.Y^[a] (B.s i)) = minimalPeriod B.X (B.s i) := by
  have e (k : ℕ) : IsPeriodicPt B.X k (B.Y^[a] (B.s i)) ↔ IsPeriodicPt B.X k (B.s i) := by
    change B.X^[k] _ = _ ↔ B.X^[k] _ = _
    rw [← (B.level i k h).1, (B.Y.injective.iterate a).eq_iff]
  apply le_antisymm
  · exact ((e _).mpr (isPeriodicPt_minimalPeriod ..)).minimalPeriod_le (per_pos ..)
  · exact ((e _).mp (isPeriodicPt_minimalPeriod ..)).minimalPeriod_le (per_pos ..)

lemma top_width (i : K) : minimalPeriod B.X (B.top i) = minimalPeriod B.X (B.s i) :=
  B.width i le_rfl

lemma above (i : K) : ∃ j, Row B.X (B.top i) (B.back j) := by
  by_contra! h
  have free (d : D) (r : Row B.X (B.top i) d) : B.Y (B.X d) = B.X (B.Y d) := by
    by_contra e
    obtain ⟨j, hj⟩ := (B.br d e).1
    apply h j
    unfold back
    rw [hj, B.Y.symm_apply_apply]
    exact r.next
  obtain ⟨j, hj⟩ := B.top_next i
  obtain ⟨a, ha⟩ := hj.symm
  have slide (b : ℕ) : B.Y (B.X^[b] (B.top i)) = B.X^[b] (B.Y (B.top i)) := by
    induction b with
    | zero => rfl
    | succ b ih => rw [iterate_succ_apply', free _ ⟨b,rfl⟩, ih, iterate_succ_apply']
  apply h j
  refine ⟨a, B.Y.injective ?_⟩
  rw [slide, ha, back, B.Y.apply_symm_apply]

lemma below (i : K) : ∃ j, Row B.X (B.top j) (B.back i) := by
  have hex : ∃ n : ℕ, B.mark (B.Y.symm^[n] (B.back i)) := by
    obtain ⟨n,hn,h⟩ := B.Y.symm.injective.mem_periodicPts (B.s i)
    refine ⟨n-1, ?_⟩
    unfold back
    rw [← iterate_succ_apply, show (n-1).succ = n by omega, h.eq]
    exact B.marked i
  let a := Nat.find hex
  obtain ⟨j,k,hk⟩ := Nat.find_spec hex
  have e : B.Y^[a] (B.X^[k] (B.s j)) = B.back i := by
    rw [hk]
    exact iter_back ..
  have l : a ≤ B.ht j := by
    by_contra! lt
    have m : B.mark (B.Y^[B.ht j + 1] (B.X^[k] (B.s j))) := by
      rw [iterate_succ_apply', (B.level j k le_rfl).1]
      exact orbitStep (Q := fun x => B.mark (B.Y x)) (B.top_next j)
        (fun d h => (B.mark_yx d).mpr h) ⟨k,rfl⟩
    apply Nat.find_min hex (m := a - (B.ht j + 1)) (by change _ < a; omega)
    have ee : B.Y.symm^[a-(B.ht j+1)] (B.back i) = B.Y^[B.ht j + 1] (B.X^[k] (B.s j)) := by
      apply B.Y.injective.iterate (a-(B.ht j+1))
      rw [iter_back, ← iterate_add_apply, Nat.sub_add_cancel lt, e]
    rw [ee]
    exact m
  have rev : B.ht j ≤ a := by
    by_contra! h
    have f := (B.level j k (show a+1 ≤ B.ht j by omega)).2 (by omega)
    rw [iterate_succ_apply',e, back, B.Y.apply_symm_apply] at f
    exact f (B.marked i)
  refine ⟨j,k,?_⟩
  rw [show B.top j = B.Y^[a] (B.s j) by rw [top, le_antisymm rev l], ← (B.level j k l).1, e]

lemma level_eq {i j : K} {a b k l : ℕ} (ha : a ≤ B.ht i) (hb : b ≤ B.ht j)
    (e : B.Y^[a] (B.X^[k] (B.s i)) = B.Y^[b] (B.X^[l] (B.s j))) :
    a = b ∧ B.X^[k] (B.s i) = B.X^[l] (B.s j) := by
  have le : ∀ (i j : K) (a b k l : ℕ), a ≤ B.ht i →
      B.Y^[a] (B.X^[k] (B.s i)) = B.Y^[b] (B.X^[l] (B.s j)) → a ≤ b := by
    intro i j a b k l h e
    by_contra! lt
    have r : B.Y^[a-b] (B.X^[k] (B.s i)) = B.X^[l] (B.s j) := by
      apply B.Y.injective.iterate b
      rw [← iterate_add_apply, Nat.add_sub_of_le lt.le,e]
    have f := (B.level i k (show a-b ≤ B.ht i by omega)).2 (by omega)
    rw [r] at f
    exact f ⟨j,l,rfl⟩
  have ab := le_antisymm (le i j a b k l ha e) (le j i b a l k hb e.symm)
  subst b
  exact ⟨rfl, B.Y.injective.iterate a e⟩
end Board

section Jump
variable {K D : Type} [Finite D] (X Y : Perm D)

/-- Last uninterrupted horizontal offset at which a vertical move simply copies the offset. -/
def spanX (x : D) : ℕ :=
  Nat.find (show ∃ n : ℕ, minimalPeriod X x ≤ n ∨ Y (X^[n] x) ≠ X^[n] (Y x) from
    ⟨_,Or.inl le_rfl⟩)

lemma spanX_end (x : D) : minimalPeriod X x ≤ spanX X Y x ∨
    Y (X^[spanX X Y x] x) ≠ X^[spanX X Y x] (Y x) :=
  Nat.find_spec (show ∃ n : ℕ, minimalPeriod X x ≤ n ∨ Y (X^[n] x) ≠ X^[n] (Y x) from
    ⟨_,Or.inl le_rfl⟩)

lemma spanX_le (x : D) : spanX X Y x ≤ minimalPeriod X x :=
  Nat.find_min' _ (Or.inl le_rfl)

lemma spanX_ok {x : D} {n : ℕ} (h : n < spanX X Y x) :
    Y (X^[n] x) = X^[n] (Y x) ∧ n < minimalPeriod X (Y x) := by
  have aux (k : ℕ) (hk : k < spanX X Y x) : Y (X^[k] x) = X^[k] (Y x) :=
    by_contra fun e => Nat.find_min _ hk (Or.inr e)
  refine ⟨aux n h, ?_⟩
  by_contra! l
  have z := aux _ (lt_of_le_of_lt l h)
  rw [iterate_minimalPeriod] at z
  have pp : IsPeriodicPt X (minimalPeriod X (Y x)) x := Y.injective z
  exact (not_lt_of_ge (pp.minimalPeriod_le (per_pos ..))) (lt_of_le_of_lt l (h.trans_le (spanX_le ..)))

lemma run_exists (s : K → D) (br : ∀ d, Y (X d) ≠ X (Y d) → ∃ i, s i = X d)
    {d : D} (h : ∃ i, Row X (s i) d) : ∃ i a, a < spanX X Y (s i) ∧ X^[a] (s i) = d := by
  have start (i : K) : 0 < spanX X Y (s i) := by
    by_contra! z
    have e : minimalPeriod X (s i) ≤ spanX X Y (s i) ∨
        Y (X^[spanX X Y (s i)] (s i)) ≠ X^[spanX X Y (s i)] (Y (s i)) := spanX_end X Y _
    rw [Nat.eq_zero_of_le_zero z] at e
    exact e.elim (not_le.mpr (per_pos ..)) (fun e => e rfl)
  obtain ⟨i,r⟩ := h
  refine orbitStep (Q := fun v => ∃ i a, a < spanX X Y (s i) ∧ X^[a] (s i) = v)
    ⟨i,0,start _,rfl⟩ ?_ r
  rintro _ ⟨j,a,ha,rfl⟩
  by_cases e : Y (X (X^[a] (s j))) = X (Y (X^[a] (s j)))
  · have ht := ha.trans_le (spanX_le ..)
    by_cases r : a+1 = minimalPeriod X (s j)
    · exact ⟨j,0,start _,by rw [← iterate_succ_apply' X, show a.succ = _ from r,iterate_minimalPeriod];rfl⟩
    refine ⟨j,a+1,?_, iterate_succ_apply' ..⟩
    by_contra! q
    have g : minimalPeriod X (s j) ≤ spanX X Y (s j) ∨
        Y (X^[spanX X Y (s j)] (s j)) ≠ X^[spanX X Y (s j)] (Y (s j)) := spanX_end X Y _
    rw [show spanX X Y (s j) = a+1 by omega] at g
    apply g.resolve_left (by omega)
    rw [iterate_succ_apply', e, (spanX_ok X Y ha).1, iterate_succ_apply']
  · obtain ⟨l,hl⟩ := br _ e
    exact ⟨l,0,start _,hl⟩
end Jump

/- Match coordinates on pairs of horizontal rows, including re-anchoring and crossing cuts. -/
section
variable {D E : Type} [Finite D] [Finite E]

def Coord (p q : I → ℕ) (X : Perm D) (Z : Perm E) (n : ℕ) (x : D) (y : E)
    (d : D) (e : E) : Prop :=
  ∃ a b : ℕ, Twin p q n a b ∧ a < minimalPeriod X x ∧ b < minimalPeriod Z y ∧
    X^[a] x = d ∧ Z^[b] y = e

namespace Coord
variable {p q : I → ℕ} {n m r : ℕ} {X : Perm D} {Z : Perm E}
  {x x' d d' : D} {y y' e e' : E}

lemma symm (h : Coord p q X Z n x y d e) : Coord q p Z X n y x e d := by
  obtain ⟨a,b,k,i,j,u,v⟩ := h
  exact ⟨b,a,k.symm,j,i,v,u⟩

lemma mono (h : Coord p q X Z n x y d e) (l : n ≤ m) : Coord p q X Z m x y d e := by
  obtain ⟨a,b,k,t⟩ := h
  exact ⟨a,b,k.mono l,t⟩

lemma refl (p q : I → ℕ) (X : Perm D) (Z : Perm E) (x : D) (y : E) :
    Coord p q X Z 0 x y x y :=
  ⟨0,0,Twin.zero,per_pos ..,per_pos ..,rfl,rfl⟩

lemma row (h : Coord p q X Z n x y d e) : Row X x d :=
  let ⟨a,_,_,_,_,u,_⟩ := h; ⟨a,u⟩

lemma eq (h : Coord p q X Z n x y d e) (k : Coord p q X Z m x y d' e')
    (g : Agrees p q r) (l : n + m ≤ r) : d = d' ↔ e = e' := by
  obtain ⟨a,b,t,i,j,rfl,rfl⟩ := h
  obtain ⟨c,u,s,o,f,rfl,rfl⟩ := k
  rw [iterate_eq_iterate_iff_of_lt_minimalPeriod i o, iterate_eq_iterate_iff_of_lt_minimalPeriod j f]
  exact t.eq s g l

lemma of_off (h : Row X x d) (u : Twin p q 1 (offset X x d) (offset Z y e))
    (w : Twin p q 1 (minimalPeriod X x) (minimalPeriod Z y)) (g : Agrees p q r) (l : 2 ≤ r) :
    Coord p q X Z 1 x y d e := by
  have k := off_iff.mp ((u.lt w g l).mp h.off.1)
  exact ⟨_,_,u,h.off.1,k.off.1,h.off.2,k.off.2⟩

lemma norm {a b : ℕ} (h : Twin p q n a b)
    (i : a < minimalPeriod X x + minimalPeriod X x)
    (j : b < minimalPeriod Z y + minimalPeriod Z y)
    (w : Twin p q 1 (minimalPeriod X x) (minimalPeriod Z y)) (g : Agrees p q r) (l : n+1 ≤ r) :
    Coord p q X Z (n+1) x y (X^[a] x) (Z^[b] y) := by
  have f := h.lt w g l
  by_cases k : a < minimalPeriod X x
  · exact ⟨_,_,h.mono (by omega), k, f.mp k,rfl,rfl⟩
  refine ⟨_,_,h.sub w (by omega) (by omega),by omega,by omega,?_,?_⟩
  · exact (iterate_add_minimalPeriod_eq (f := X) (x := x) (n := a - minimalPeriod X x)).symm.trans
      (by rw [Nat.sub_add_cancel (by omega : minimalPeriod X x ≤ a)])
  · exact (iterate_add_minimalPeriod_eq (f := Z) (x := y) (n := b - minimalPeriod Z y)).symm.trans
      (by rw [Nat.sub_add_cancel (by omega : minimalPeriod Z y ≤ b)])

lemma trans (h : Coord p q X Z n x y d e) (k : Coord p q X Z m d e d' e')
    (w : Twin p q 1 (minimalPeriod X x) (minimalPeriod Z y)) (g : Agrees p q r) (l : n+m+1 ≤ r) :
    Coord p q X Z (n+m+1) x y d' e' := by
  have z := h.row.per
  have z' := h.symm.row.per
  obtain ⟨a,b,t,i,j,rfl,rfl⟩ := h
  obtain ⟨c,u,s,o,f,rfl,rfl⟩ := k
  rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_comm c a, Nat.add_comm u b]
  exact norm (t.add s) (by omega) (by omega) w g l

lemma next (h : Coord p q X Z n x y d e) (one : Twin p q 1 1 1)
    (w : Twin p q 1 (minimalPeriod X x) (minimalPeriod Z y)) (g : Agrees p q r) (l : n+2 ≤ r) :
    Coord p q X Z (n+2) x y (X d) (Z e) := by
  obtain ⟨a,b,t,i,j,rfl,rfl⟩ := h
  rw [← iterate_succ_apply' X, ← iterate_succ_apply' Z]
  exact norm (t.add one) (by omega) (by omega) w g l

lemma prev (h : Coord p q X Z n x y d e) (one : Twin p q 1 1 1)
    (w : Twin p q 1 (minimalPeriod X x) (minimalPeriod Z y)) (g : Agrees p q r) (l : n+2 ≤ r) :
    Coord p q X Z (n+2) x y (X.symm d) (Z.symm e) := by
  obtain ⟨a,b,t,i,j,rfl,rfl⟩ := h
  have f := t.lt one g (by omega)
  by_cases z : a = 0
  · have z' : b = 0 := by omega
    subst a b
    have wx := per_pos X x
    have wy := per_pos Z y
    refine ⟨_,_,(w.sub one wx wy).mono (by omega),by omega,by omega,?_,?_⟩
    · apply X.injective
      rw [← iterate_succ_apply' X, show (minimalPeriod X x - 1).succ = minimalPeriod X x by omega,
        iterate_minimalPeriod, X.apply_symm_apply];rfl
    · apply Z.injective
      rw [← iterate_succ_apply' Z, show (minimalPeriod Z y - 1).succ = minimalPeriod Z y by omega,
        iterate_minimalPeriod, Z.apply_symm_apply];rfl
  refine ⟨_,_,(t.sub one (by omega) (by omega)).mono (by omega),by omega,by omega,?_,?_⟩
  · apply X.injective
    rw [← iterate_succ_apply' X, show (a-1).succ = a by omega, X.apply_symm_apply]
  · apply Z.injective
    rw [← iterate_succ_apply' Z, show (b-1).succ = b by omega, Z.apply_symm_apply]

lemma jump {K : Type} (Y : Perm D) (W : Perm E) (s : K → D) (t : K → E)
    (br : ∀ d, Y (X d) ≠ X (Y d) → ∃ i, s i = X d)
    (i0 : ∃ i, Row X x (s i)) (h : Coord p q X Z n x y d e)
    (off : ∀ i, Twin p q 1 (offset X (s i) x) (offset Z (t i) y))
    (wd : ∀ i, Twin p q 1 (minimalPeriod X (s i)) (minimalPeriod Z (t i)))
    (span : ∀ i, Twin p q 1 (spanX X Y (s i)) (spanX Z W (t i)))
    (g : Agrees p q r) (l : n+3 ≤ r) :
    ∃ i, Coord p q X Z (1+n+1) (Y (s i)) (W (t i)) (Y d) (W e) := by
  obtain ⟨j,rj⟩ := i0
  obtain ⟨i,a,ha,ea⟩ := run_exists X Y s br ⟨j,rj.symm.trans h.row⟩
  have ro : Row X (s i) x := (show Row X (s i) d from ⟨_,ea⟩).trans h.row.symm
  obtain ⟨a',b,t',ia,ib,da,db⟩ := (of_off ro (off i) (wd i) g (by omega)).trans h (wd i) g (by omega)
  have z := (iterate_eq_iterate_iff_of_lt_minimalPeriod ia (ha.trans_le (spanX_le ..))).mp (da.trans ea.symm)
  subst a'
  have f := (t'.lt (span i) g (by omega)).mp ha
  refine ⟨i,a,b,t',(spanX_ok X Y ha).2,(spanX_ok Z W f).2,?_,?_⟩
  · rw [← (spanX_ok X Y ha).1, ea]
  · rw [← (spanX_ok Z W f).1, db]
end Coord
end

namespace Board
variable {K D E : Type} [Finite D] [Finite E] [Fintype K] {B : Board K D} {C : Board K E}

abbrev Fields (K : Type) := Option (Fin 8 × K × K)

def code (B : Board K D) : Fields K → ℕ
  | none => 1
  | some (0,i,_) => minimalPeriod B.X (B.s i)
  | some (1,i,_) => B.ht i
  | some (2,i,j) => offset B.X (B.s i) (B.s j)
  | some (3,i,j) => offset B.X (B.top i) (B.back j)
  | some (4,i,j) => offset B.X (B.back i) (B.top j)
  | some (5,i,_) => spanX B.X B.Y (B.back i)
  | some (6,i,_) => spanX B.X B.Y.symm (B.s i)
  | some (7,i,_) => minimalPeriod B.X (B.back i)

def Match (B : Board K D) (C : Board K E) (n : ℕ) (d : D) (e : E) : Prop :=
  ∃ i a b x y, Twin B.code C.code n a b ∧ a ≤ B.ht i ∧ b ≤ C.ht i ∧
    Coord B.code C.code B.X C.X n (B.s i) (C.s i) x y ∧
    B.Y^[a] x = d ∧ C.Y^[b] y = e

variable {n m r : ℕ} {d d' : D} {e e' : E}

lemma one (B : Board K D) (C : Board K E) : Twin B.code C.code 1 1 1 :=
  Twin.par B.code C.code none

lemma ht_pair (B : Board K D) (C : Board K E) (i : K) : Twin B.code C.code 1 (B.ht i) (C.ht i) :=
  Twin.par B.code C.code (some (1,i,i))

lemma wpair (B : Board K D) (C : Board K E) (i : K) :
    Twin B.code C.code 1 (minimalPeriod B.X (B.s i)) (minimalPeriod C.X (C.s i)) :=
  Twin.par B.code C.code (some (0,i,i))

lemma Match.symm (h : B.Match C n d e) : C.Match B n e d := by
  obtain ⟨i,a,b,x,y,t,l,k,f,u,v⟩ := h
  exact ⟨i,b,a,y,x,t.symm,k,l,f.symm,v,u⟩

lemma Match.mono (h : B.Match C n d e) (l : n ≤ m) : B.Match C m d e := by
  obtain ⟨i,a,b,x,y,t,u,v,f,z⟩ := h
  exact ⟨i,a,b,x,y,t.mono l,u,v,f.mono l,z⟩

lemma Match.start (B : Board K D) (C : Board K E) (i : K) : B.Match C 0 (B.s i) (C.s i) :=
  ⟨i,0,0,_,_,Twin.zero,Nat.zero_le _,Nat.zero_le _,Coord.refl ..,rfl,rfl⟩

lemma Match.forward (h : B.Match C n d e) (k : B.Match C m d' e') (g : Agrees B.code C.code r)
    (l : n+m+3 ≤ r) (a : d = d') : e = e' := by
  obtain ⟨i,v,w,x,y,t,u,z,f,rfl,rfl⟩ := h
  obtain ⟨j,v',w',x',y',t',u',z',f',rfl,rfl⟩ := k
  obtain ⟨s,hs⟩ := f.row
  obtain ⟨s',hs'⟩ := f'.row
  rw [← hs,← hs'] at a
  obtain ⟨lv,hx⟩ := B.level_eq u u' a
  rw [hs,hs'] at hx
  rw [← hx] at f'
  have ij := f.row.trans f'.row.symm
  have cr := Coord.of_off ij (p := B.code) (q := C.code) (y := C.s i) (e := C.s j)
    (Twin.par B.code C.code (some (2,i,j))) (wpair B C i) g (by omega)
  have fy := (f.eq (cr.trans f' (wpair B C i) g (by omega)) g (by omega)).mp rfl
  rw [fy,(t.eq t' g (by omega)).mp lv]

lemma Match.eq (h : B.Match C n d e) (k : B.Match C m d' e') (g : Agrees B.code C.code r)
    (l : n+m+3 ≤ r) : d = d' ↔ e = e' :=
  ⟨h.forward k g l, h.symm.forward k.symm g.symm l⟩

lemma Match.x (h : B.Match C n d e) (g : Agrees B.code C.code r) (l : n+2 ≤ r) :
    B.Match C (n+2) (B.X d) (C.X e) := by
  obtain ⟨i,v,w,x,y,t,u,z,f,rfl,rfl⟩ := h
  refine ⟨i,v,w,_,_,t.mono (by omega),u,z,f.next (one B C) (wpair B C i) g l,?_,?_⟩
  · obtain ⟨k,rfl⟩ := f.row
    rw [← iterate_succ_apply' B.X, (B.level i _ u).1, (B.level i k u).1, iterate_succ_apply']
  · obtain ⟨k,rfl⟩ := f.symm.row
    rw [← iterate_succ_apply' C.X, (C.level i _ z).1, (C.level i k z).1, iterate_succ_apply']

lemma Match.xrev (h : B.Match C n d e) (g : Agrees B.code C.code r) (l : n+2 ≤ r) :
    B.Match C (n+2) (B.X.symm d) (C.X.symm e) := by
  obtain ⟨i,v,w,x,y,t,u,z,f,rfl,rfl⟩ := h
  have k := f.prev (one B C) (wpair B C i) g l
  refine ⟨i,v,w,_,_,t.mono (by omega),u,z,k,?_,?_⟩
  · obtain ⟨k,hk⟩ := k.row
    apply B.X.injective
    rw [B.X.apply_symm_apply, ← hk, (B.level i k u).1, ← iterate_succ_apply' B.X,
      ← (B.level i k.succ u).1, iterate_succ_apply', hk, B.X.apply_symm_apply]
  · obtain ⟨k,hk⟩ := k.symm.row
    apply C.X.injective
    rw [C.X.apply_symm_apply, ← hk, (C.level i k z).1, ← iterate_succ_apply' C.X,
      ← (C.level i k.succ z).1, iterate_succ_apply', hk, C.X.apply_symm_apply]

lemma coord_top (i : K) :
    Coord B.code C.code B.X C.X n (B.s i) (C.s i) d e →
    Coord B.code C.code B.X C.X n (B.top i) (C.top i) (B.Y^[B.ht i] d) (C.Y^[C.ht i] e) := by
  rintro ⟨a,b,t,u,v,rfl,rfl⟩
  refine ⟨a,b,t,by rwa [B.top_width],by rwa [C.top_width],?_,?_⟩
  · exact (B.level i a le_rfl).1.symm
  · exact (C.level i b le_rfl).1.symm

lemma Match.y (h : B.Match C n d e) (g : Agrees B.code C.code r) (l : n+4 ≤ r) :
    B.Match C (n+4) (B.Y d) (C.Y e) := by
  obtain ⟨i,a,b,x,y,t,u,v,f,rfl,rfl⟩ := h
  have e := t.eq (ht_pair B C i) g (by omega)
  by_cases z : a = B.ht i
  · rw [z, e.mp z]
    have br : ∀ d, B.Y (B.X d) ≠ B.X (B.Y d) → ∃ j, B.back j = B.X d := by
      intro d h
      obtain ⟨j,hj⟩ := (B.br d h).1
      exact ⟨j, by rw [back,hj,B.Y.symm_apply_apply]⟩
    obtain ⟨j,hj⟩ := Coord.jump B.Y C.Y B.back C.back br (B.above i) (coord_top i f)
      (fun j => Twin.par B.code C.code (some (4,j,i)))
      (fun j => Twin.par B.code C.code (some (7,j,j)))
      (fun j => Twin.par B.code C.code (some (5,j,j))) g (by omega)
    rw [back,back,B.Y.apply_symm_apply,C.Y.apply_symm_apply] at hj
    exact ⟨j,0,0,_,_,Twin.zero.mono (by omega),Nat.zero_le _,Nat.zero_le _,hj.mono (by omega),rfl,rfl⟩
  refine ⟨i,a+1,b+1,_,_,(t.add (one B C)).mono (by omega),by omega,by omega,
    f.mono (by omega),iterate_succ_apply' ..,iterate_succ_apply' ..⟩

lemma Match.yrev (h : B.Match C n d e) (g : Agrees B.code C.code r) (l : n+4 ≤ r) :
    B.Match C (n+4) (B.Y.symm d) (C.Y.symm e) := by
  obtain ⟨i,a,b,x,y,t,u,v,f,rfl,rfl⟩ := h
  have e := t.lt (one B C) g (by omega)
  by_cases z : a = 0
  · have br : ∀ d, B.Y.symm (B.X d) ≠ B.X (B.Y.symm d) → ∃ j, B.s j = B.X d := by
      intro d h
      have k : B.Y (B.X (B.Y.symm d)) ≠ B.X (B.Y (B.Y.symm d)) := by
        rw [B.Y.apply_symm_apply]
        intro q
        exact h (by rw [← q,B.Y.symm_apply_apply])
      simpa using (B.br _ k).2
    obtain ⟨j,hj⟩ := Coord.jump B.Y.symm C.Y.symm B.s C.s br ⟨i,Row.refl ..⟩ f
      (fun j => Twin.par B.code C.code (some (2,j,i)))
      (wpair B C) (fun j => Twin.par B.code C.code (some (6,j,j))) g (by omega)
    obtain ⟨k,hk⟩ := B.below j
    change Coord _ _ _ _ _ (B.back j) (C.back j) _ _ at hj
    have ww := wpair B C k
    rw [← B.top_width,← C.top_width] at ww
    have ck := Coord.of_off hk (p := B.code) (q := C.code) (y := C.top k) (e := C.back j)
      (Twin.par B.code C.code (some (3,k,j))) ww g (by omega)
    obtain ⟨p,q,hpq,hp,hq,ep,eq⟩ := ck.trans hj ww g (by omega)
    rw [B.top_width] at hp
    rw [C.top_width] at hq
    rw [z,show b = 0 by omega]
    exact ⟨k,_,_,_,_,(ht_pair B C k).mono (by omega),le_rfl,le_rfl,
      ⟨p,q,hpq.mono (by omega),hp,hq,rfl,rfl⟩,(B.level k p le_rfl).1.trans ep,
      (C.level k q le_rfl).1.trans eq⟩
  refine ⟨i,a-1,b-1,_,_,(t.sub (one B C) (by omega) (by omega)).mono (by omega),
    by omega,by omega,f.mono (by omega),?_,?_⟩
  · apply B.Y.injective; rw [B.Y.apply_symm_apply, ← iterate_succ_apply' B.Y, show (a-1).succ = a by omega]
  · apply C.Y.injective; rw [C.Y.apply_symm_apply, ← iterate_succ_apply' C.Y, show (b-1).succ = b by omega]
end Board

/- Darts on a closed cubic map. F goes around a face and J crosses an edge.
   The two Euclidean translations commute except at exceptional faces. -/
structure World (D : Type) where
  F : Perm D
  J : Perm D
  o : D
  flip : ∀ d, J (J d) = d
  tri : ∀ d, F (J (F (J (F (J d))))) = d

namespace World
variable {D E : Type} (W : World D)
def X : Perm D := ((W.F.symm.trans W.F.symm).trans W.F.symm).trans W.J
def Y : Perm D := ((W.F.trans W.J).trans W.F).trans W.F

lemma pair (d : D) : W.X (W.Y d) = W.F (W.J (W.F (W.F d))) := by
  have aux : W.J (W.F.symm (W.J (W.F d))) = W.F (W.J (W.F (W.F d))) := by
    apply W.J.injective
    rw [W.flip]
    apply W.F.injective
    rw [W.F.apply_symm_apply]
    apply W.J.injective
    rw [W.flip]
    have h := W.tri (W.J (W.F d))
    rw [W.flip] at h
    exact W.F.injective (by rw [h,W.flip])
  simp only [X,Y, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact aux

lemma pair' (d : D) (h : W.F^[6] d = d) : W.Y (W.X d) = W.F (W.J (W.F (W.F d))) := by
  have a : W.F.symm (W.F.symm (W.F.symm d)) = W.F (W.F (W.F d)) := by
    apply W.F.injective; apply W.F.injective; apply W.F.injective
    simp only [Equiv.apply_symm_apply]; exact h.symm
  simp only [Y,X,Equiv.trans_apply,a]
  apply W.F.injective
  let e := W.F (W.F d)
  have z : W.F (W.J (W.F (W.J (W.F e)))) = W.J e := by
    simpa only [W.flip] using W.tri (W.J e)
  change W.F (W.F (W.F (W.J (W.F (W.J (W.F e)))))) = W.F (W.F (W.J e))
  rw [z]

lemma j0 (d : D) : W.J d = W.X (W.F^[3] d) := by
  change W.J d = W.X (W.F (W.F (W.F d)))
  simp [X]

lemma j1 (d : D) (h : W.F^[6] d = d) : W.F (W.J d) = W.X (W.Y (W.F^[4] d)) := by
  rw [W.pair]
  have a : W.F (W.F (W.F^[4] d)) = d := h
  rw [a]

lemma j2 (d : D) (h : W.F^[6] d = d) : W.F^[2] (W.J d) = W.Y (W.F^[5] d) := by
  have a : W.F (W.F^[5] d) = d := h
  simp only [Y,Equiv.trans_apply,a]; rfl

lemma j3 (d : D) : W.F^[3] (W.J d) = W.X.symm d := by
  apply W.X.injective
  rw [W.X.apply_symm_apply, ← W.j0, W.flip]

lemma j4 (d : D) (h : W.F^[6] (W.J d) = W.J d) :
    W.F^[4] (W.J d) = W.Y.symm (W.X.symm (W.F d)) := by
  apply W.Y.injective; apply W.X.injective
  rw [W.Y.apply_symm_apply,W.X.apply_symm_apply,W.pair]
  have a : W.F (W.F (W.F^[4] (W.J d))) = W.J d := h
  rw [a,W.flip]

lemma j5 (d : D) (h : W.F^[6] (W.J d) = W.J d) :
    W.F^[5] (W.J d) = W.Y.symm (W.F^[2] d) := by
  apply W.Y.injective
  rw [W.Y.apply_symm_apply]
  have a : W.F (W.F^[5] (W.J d)) = W.J d := h
  simp only [Y,Equiv.trans_apply,a,W.flip];rfl

def Ready (W : World D) (P : ℕ) : Prop :=
  ∃ bad : Fin P → D, ∀ d, W.F^[6] d ≠ d → ∃ i, bad i = d

abbrev Keys (P : ℕ) := Fin 6 ⊕ (Fin P × Fin 8)

def flags {P : ℕ} (b : Fin P → D) : Keys P → D
  | .inl i => W.F^[i.val] W.o
  | .inr (i,0) => b i
  | .inr (i,1) => W.Y (W.X (b i))
  | .inr (i,2) => W.X (W.Y (b i))
  | .inr (i,3) => W.F^[6] (b i)
  | .inr (i,4) => W.F (W.J (b i))
  | .inr (i,5) => W.F^[2] (W.J (b i))
  | .inr (i,6) => W.F^[4] (b i)
  | .inr (i,7) => W.F^[5] (b i)

variable {P : ℕ}

def board (u : W.Ready P) : Board (Keys P) D where
  X := W.X
  Y := W.Y
  s := W.flags u.choose
  br := by
    intro d h
    have a : W.F^[6] d ≠ d := fun e => h ((W.pair' d e).trans (W.pair d).symm)
    obtain ⟨i,hi⟩ := u.choose_spec d a
    subst d
    exact ⟨⟨.inr (i,1),rfl⟩,⟨.inr (i,2),rfl⟩⟩

variable {W} {V : World E}
inductive Visit (W : World D) (V : World E) : ℕ → D → E → Prop
  | start : Visit W V 0 W.o V.o
  | wait {n d e} : Visit W V n d e → Visit W V (n+1) d e
  | face {n d e} : Visit W V n d e → Visit W V (n+1) (W.F d) (V.F e)
  | jump {n d e} : Visit W V n d e → Visit W V (n+1) (W.J d) (V.J e)

variable [Finite D] [Finite E] {u : W.Ready P} {v : V.Ready P} {n r : ℕ} {d : D} {e : E}

abbrev Mir (u : W.Ready P) (v : V.Ready P) := (W.board u).Match (V.board v)

lemma marked_step (h : Mir u v n d e) (g : Agrees (W.board u).code (V.board v).code r)
    (l : n+3 ≤ r) (f : D → D) (f' : E → E) (t : Fin 8)
    (sf : ∀ i, f (u.choose i) = (W.board u).s (.inr (i,t)))
    (sf' : ∀ i, f' (v.choose i) = (V.board v).s (.inr (i,t)))
    (fallback : W.F^[6] d = d → V.F^[6] e = e → Mir u v n (f d) (f' e)) :
    Mir u v n (f d) (f' e) := by
  have aux (i : Fin P) : u.choose i = d ↔ v.choose i = e :=
    (Board.Match.start (W.board u) (V.board v) (.inr (i,0))).eq h g (by omega)
  by_cases z : ∃ i, u.choose i = d
  · obtain ⟨i,hi⟩ := z
    rw [← hi,← (aux i).mp hi,sf,sf']
    exact (Board.Match.start ..).mono (by omega)
  exact fallback (by_contra fun b => z (u.choose_spec _ b)) (by_contra fun b =>
    let ⟨i,hi⟩ := v.choose_spec _ b; z ⟨i,(aux i).mpr hi⟩)

def OrbitMatch (u : W.Ready P) (v : V.Ready P) (n : ℕ) (d : D) (e : E) : Prop :=
  ∀ i : ℕ, i < 6 → Mir u v n (W.F^[i] d) (V.F^[i] e)

lemma advance (h : OrbitMatch u v n d e) (g : Agrees (W.board u).code (V.board v).code r)
    (l : n+12 ≤ r) : OrbitMatch u v (n+8) (W.F d) (V.F e) := by
  intro i hi
  rw [← iterate_succ_apply W.F, ← iterate_succ_apply V.F]
  by_cases z : i.succ < 6
  · exact (h _ z).mono (by omega)
  rw [show i.succ = 6 by omega]
  apply Board.Match.mono (n := n) _ (by omega)
  exact marked_step (d := d) (e := e) (h 0 (by omega)) g (by omega) W.F^[6] V.F^[6] 3
    (fun _ => rfl) (fun _ => rfl) (by intro a b; rw [a,b];exact h 0 (by omega))

lemma cross (h : OrbitMatch u v n d e) (g : Agrees (W.board u).code (V.board v).code r)
    (l : n+12 ≤ r) : OrbitMatch u v (n+8) (W.J d) (V.J e) := by
  have h0 : Mir u v (n+8) d e := (h 0 (by omega)).mono (by omega)
  have hj : Mir u v (n+8) (W.J d) (V.J e) := by
    rw [W.j0,V.j0]
    exact ((h 3 (by omega)).x g (by omega)).mono (by omega)
  intro i hi
  interval_cases i
  · exact hj
  · refine marked_step h0 g (by omega) (fun z => W.F (W.J z)) (fun z => V.F (V.J z)) 4
      (fun _ => rfl) (fun _ => rfl) ?_
    intro a b
    rw [W.j1 d a,V.j1 e b]
    exact (((h 4 (by omega)).y g (by omega)).x g (by omega)).mono (by omega)
  · refine marked_step h0 g (by omega) (fun z => W.F^[2] (W.J z)) (fun z => V.F^[2] (V.J z)) 5
      (fun _ => rfl) (fun _ => rfl) ?_
    intro a b
    rw [W.j2 d a,V.j2 e b]
    exact ((h 5 (by omega)).y g (by omega)).mono (by omega)
  · rw [W.j3,V.j3]
    exact ((h 0 (by omega)).xrev g (by omega)).mono (by omega)
  · refine marked_step hj g (by omega) W.F^[4] V.F^[4] 6 (fun _ => rfl) (fun _ => rfl) ?_
    intro a b
    rw [W.j4 d a,V.j4 e b]
    exact (((h 1 (by omega)).xrev g (by omega)).yrev g (by omega)).mono (by omega)
  · refine marked_step hj g (by omega) W.F^[5] V.F^[5] 7 (fun _ => rfl) (fun _ => rfl) ?_
    intro a b
    rw [W.j5 d a,V.j5 e b]
    exact ((h 2 (by omega)).yrev g (by omega)).mono (by omega)

lemma visit_match (h : Visit W V n d e) (g : Agrees (W.board u).code (V.board v).code r)
    (l : 8*n+4 ≤ r) : OrbitMatch u v (8*n) d e := by
  induction h with
  | start =>
    intro i hi
    exact Board.Match.start (W.board u) (V.board v) (.inl ⟨i,hi⟩)
  | wait _ ih => exact fun i hi => (ih (by omega) i hi).mono (by omega)
  | @face n _ _ _ ih => rw [Nat.mul_succ]; exact advance (ih (by omega)) g (by omega)
  | @jump n _ _ _ ih => rw [Nat.mul_succ]; exact cross (ih (by omega)) g (by omega)

def Local (W : World D) (V : World E) (n : ℕ) : Prop :=
  ∀ ⦃d e d' e'⦄, Visit W V n d e → Visit W V n d' e' → (d = d' ↔ e = e')

lemma local_code (g : Agrees (W.board u).code (V.board v).code (16*n+4)) : Local W V n := by
  intro d e d' e' h k
  exact (visit_match h g (by omega) 0 (by omega)).eq
    (visit_match k g (by omega) 0 (by omega)) g (by omega)

lemma poly_local (P : ℕ) (len : Polynomial ℕ) :
    ∃ p : Polynomial ℕ, ∀ (n k : ℕ) (D : Fin k → Type) [∀ i, Finite (D i)]
      (W : ∀ i, World (D i)), (∀ i, (W i).Ready P) →
      (∀ i j, Local (W i) (W j) (len.eval n) → i = j) → k ≤ p.eval n := by
  let a := Fintype.card (Board.Fields (Keys P))
  refine ⟨Polynomial.C (a+1) * ((2 * (16*len+4) + 1)^a)^a,?_⟩
  intro n k D _ W h f
  have g := profile_bound (n := 16*len.eval n+4) (fun i => ((W i).board (h i)).code)
    (fun i j e => f i j (local_code e))
  simpa [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, a] using g
end World

/- Orbit counts and oriented combinatorial maps with one distinguished face. -/
section
variable {D : Type} [Fintype D] {X : Perm D} {x y : D}

def rep (X : Perm D) (x : D) : D := Classical.choose (show ∃ y, Row X x y from ⟨x,Row.refl ..⟩)

lemma row_rep (X : Perm D) (x : D) : Row X x (rep X x) :=
  Classical.choose_spec (show ∃ y, Row X x y from ⟨x,Row.refl ..⟩)

lemma rep_eq : rep X x = rep X y ↔ Row X x y := by
  constructor
  · intro h
    have t := row_rep X x
    rw [h] at t
    exact t.trans (row_rep ..).symm
  · intro h
    have e : Row X x = Row X y := funext fun z => propext ⟨h.symm.trans, h.trans⟩
    unfold rep
    congr 1

@[simp] lemma rep_step (X : Perm D) (x : D) : rep X (X x) = rep X x :=
  rep_eq.mpr ((Row.refl ..).next.symm)

@[simp] lemma rep_rep (X : Perm D) (x : D) : rep X (rep X x) = rep X x :=
  rep_eq.mpr (row_rep ..).symm

def wheel (X : Perm D) (x : D) := univ.filter (Row X x)

@[simp] lemma mem_wheel : y ∈ wheel X x ↔ Row X x y := by simp [wheel]

lemma card_wheel (X : Perm D) (x : D) : (wheel X x).card = minimalPeriod X x := by
  have e : wheel X x = (range (minimalPeriod X x)).image (fun i => X^[i] x) := by
    ext d
    simp only [mem_wheel,mem_image,mem_range]
    exact ⟨Row.norm,fun ⟨i,_,h⟩ => ⟨i,h⟩⟩
  rw [e,card_image_of_injOn,card_range]
  intro a ha b hb h
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp ha) (mem_range.mp hb)).mp h

def Full (X : Perm D) (s : Finset D) : Prop := ∀ x, X x ∈ s ↔ x ∈ s

lemma Full.row {s : Finset D} (h : Full X s) (a : x ∈ s) (r : Row X x y) : y ∈ s :=
  orbitStep (Q := fun d => d ∈ s) a (fun d => (h d).mpr) r

lemma Full.same {s : Finset D} (h : Full X s) (r : Row X x y) : x ∈ s ↔ y ∈ s :=
  ⟨fun a => h.row a r, fun b => h.row b r.symm⟩

lemma Full.rev {s : Finset D} (h : Full X s) (x : D) : X.symm x ∈ s ↔ x ∈ s := by
  simpa using (h (X.symm x)).symm

lemma full_wheel (X : Perm D) (x : D) : Full X (wheel X x) := by
  intro d
  simp only [mem_wheel, ← rep_eq, rep_step]

lemma Full.fiber {s : Finset D} (h : Full X s) (k : y ∈ s.image (rep X)) :
    s.filter (fun d => rep X d = y) = wheel X y := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp k
  ext a
  simp only [mem_filter,mem_wheel,← rep_eq,rep_rep]
  exact ⟨fun z => z.2.symm,fun e => ⟨h.row hd (rep_eq.mp e),e.symm⟩⟩

lemma Full.card_inv {s : Finset D} (h : Full X s) :
    ((s.image (rep X)).card : ℚ) = ∑ d ∈ s, 1 / (minimalPeriod X d : ℚ) := by
  rw [← sum_fiberwise_of_maps_to (g := rep X) (t := s.image (rep X)) (fun i hi => mem_image_of_mem _ hi)]
  conv_lhs => rw [← mul_one ((s.image (rep X)).card : ℚ), ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun i hi => ?_
  rw [h.fiber hi]
  have e : ∀ d ∈ wheel X i, 1 / (minimalPeriod X d : ℚ) = 1 / (minimalPeriod X i : ℚ) :=
    fun d hd => by rw [(mem_wheel.mp hd).per]
  rw [sum_congr rfl e,sum_const,card_wheel,nsmul_eq_mul]
  have hp := per_pos X i
  field_simp

lemma Full.compl {s : Finset D} (h : Full X s) : Full X (univ \ s) := by
  intro d; simp [h d]

lemma Full.split {s : Finset D} (h : Full X s) :
    (s.image (rep X)).card + ((univ \ s).image (rep X)).card = (univ.image (rep X)).card := by
  have e : Disjoint (s.image (rep X)) ((univ \ s).image (rep X)) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb,e⟩ := mem_image.mp hz'
    exact (mem_sdiff.mp hb).2 (h.row ha (rep_eq.mp e.symm))
  rw [← card_union_of_disjoint e, ← image_union]
  rw [show s ∪ (univ \ s) = univ by ext d; simp]

lemma Full.per_count {s : Finset D} (h : Full X s) (n : ℕ) (hn : ∀ x ∈ s, minimalPeriod X x = n) :
    s.card = (s.image (rep X)).card * n := by
  rw [card_eq_sum_card_fiberwise (f := rep X) (t := s.image (rep X))
    (fun _ hi => mem_image_of_mem _ hi)]
  apply sum_const_nat
  intro d hd
  rw [h.fiber hd,card_wheel]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  rw [(row_rep ..).per,hn _ hi]

lemma Full.fives {s : Finset D} (h : Full X s) (hn : ∀ x ∈ s, minimalPeriod X x = 5 ∨ minimalPeriod X x = 6) :
    30 * (s.image (rep X)).card = 5*s.card + (s.filter fun d => minimalPeriod X d = 5).card := by
  suffices a : (30 : ℚ) * (s.image (rep X)).card =
      5*s.card + (s.filter fun d => minimalPeriod X d = 5).card by exact_mod_cast a
  rw [h.card_inv, mul_sum]
  have v : (5:ℚ)*s.card = ∑ _i ∈ s,(5:ℚ) := by simp [mul_comm]
  rw [v, ← sum_boole, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rcases hn i hi with e|e <;> norm_num [e]
end

structure Disc (D V : Type) [Fintype D] [Fintype V] {n : ℕ} (S : Fin n → ℕ) where
  F : Perm D
  J : Perm D
  a : D → V
  o : D
  deg : V → ℕ
  flip : ∀ d, J (J d) = d
  loopless : ∀ d, a (J d) ≠ a d
  edge : ∀ d, a (F d) = a (J d)
  around : ∀ d e, a d = a e → Row (J.trans F) d e
  connected : ∀ p : D → Prop, (∀ d, p d → p (F d)) → (∀ d, p d → p (J d)) → p o → ∀ d, p d
  dcard : ∀ x, (univ.filter (fun d => a d = x)).card = deg x
  deglim : ∀ x, deg x = 2 ∨ deg x = 3
  euler : (Fintype.card V : ℚ) - Fintype.card D / 2 +
    ∑ d, (1 / (minimalPeriod F d : ℚ)) = 2
  olen : minimalPeriod F o = n
  simple : Injective (fun i : Fin n => a (F^[i.val] o))
  cells : ∀ d, ¬ Row F o d → minimalPeriod F d = 5 ∨ minimalPeriod F d = 6
  rim : ∀ i : Fin n, deg (a (F^[i.val] o)) = S i
  off : ∀ x, (∀ i : Fin n, a (F^[i.val] o) ≠ x) → deg x = 3

namespace Disc
variable {D V : Type} [Fintype D] [Fintype V] {n : ℕ} {S : Fin n → ℕ} (P : Disc D V S)
abbrev R := P.J.trans P.F

def outer := wheel P.F P.o
def inside := univ \ P.outer
def base (i : Fin n) := P.F^[i.val] P.o
def pos (i : Fin n) := P.a (P.base i)
def seam (i : Fin n) := P.J (P.base i)

include P in
lemma np : 0 < n := lt_of_lt_of_eq (per_pos P.F P.o) P.olen

lemma turn (d : D) : P.a (P.R d) = P.a d := by
  change P.a (P.F (P.J d)) = _
  rw [P.edge,P.flip]

lemma around_iff {d e : D} : P.a d = P.a e ↔ Row P.R d e := by
  refine ⟨P.around d e, ?_⟩
  exact orbitStep (Q := fun x => P.a d = P.a x) rfl (fun x h => by rwa [P.turn])

lemma turn_deg (d : D) : minimalPeriod P.R d = P.deg (P.a d) := by
  rw [← P.dcard,← card_wheel]
  congr 1
  ext e
  simp [← P.around_iff, eq_comm]

lemma two (d : D) (h : P.deg (P.a d) = 2) : P.R (P.R d) = d :=
  show P.R^[2] d = d by rw [← h,← P.turn_deg,iterate_minimalPeriod]

lemma three (d : D) (h : P.deg (P.a d) = 3) : P.R (P.R (P.R d)) = d :=
  show P.R^[3] d = d by rw [← h,← P.turn_deg,iterate_minimalPeriod]

lemma turn_cases (d : D) : P.R (P.R d) = d ∨ P.R (P.R (P.R d)) = d :=
  (P.deglim _).imp (P.two _) (P.three _)

lemma turn_ne (d : D) : P.R d ≠ d := by
  intro h
  have e := (show IsPeriodicPt P.R 1 d from h).minimalPeriod_le (by decide)
  rw [P.turn_deg] at e
  rcases P.deglim (P.a d) with k|k <;> omega

lemma inv_ne (d : D) : P.J d ≠ d := fun h => P.loopless d (congrArg P.a h)

lemma frontier_full : Full P.F P.outer := full_wheel P.F P.o
lemma inside_full : Full P.F P.inside := P.frontier_full.compl

lemma is_inside (d : D) : d ∈ P.inside ↔ ¬ Row P.F P.o d := by simp [inside,outer]
lemma outer_card : P.outer.card = n := (card_wheel _ _).trans P.olen

lemma base_mem (i : Fin n) : P.base i ∈ P.outer := mem_wheel.mpr ⟨_,rfl⟩
lemma first_mem : P.o ∈ P.outer := mem_wheel.mpr (Row.refl ..)

lemma get_base {d : D} (h : d ∈ P.outer) : ∃ i, P.base i = d := by
  obtain ⟨k,l,e⟩ := (mem_wheel.mp h).norm
  exact ⟨⟨k,P.olen ▸ l⟩,e⟩

lemma base_inj : Injective P.base := fun _ _ e => P.simple (congrArg P.a e)
lemma pos_inj : Injective P.pos := P.simple
lemma seam_inj : Injective P.seam := fun _ _ e => P.base_inj (P.J.injective e)
lemma rim_deg (i : Fin n) : P.deg (P.pos i) = S i := P.rim i

lemma outer_inj {x y : D} (hx : x ∈ P.outer) (hy : y ∈ P.outer) (e : P.a x = P.a y) :
    x = y := by
  obtain ⟨i,rfl⟩ := P.get_base hx
  obtain ⟨j,rfl⟩ := P.get_base hy
  rw [P.simple (show P.pos i = P.pos j from e)]

lemma seam_mem (i : Fin n) : P.seam i ∈ P.inside := by
  apply (P.is_inside _).mpr
  intro h
  have z := P.outer_inj (mem_wheel.mpr h) ((P.frontier_full _).mpr (P.base_mem i)) (P.edge _).symm
  exact P.turn_ne (P.seam i) (by change P.F (P.J (P.J _)) = _; rw [P.flip];exact z.symm)

lemma inside_size (d : D) (h : d ∈ P.inside) :
    minimalPeriod P.F d = 5 ∨ minimalPeriod P.F d = 6 := P.cells _ ((P.is_inside _).mp h)

include P in
lemma vcount :
    3 * Fintype.card V = Fintype.card D + (univ.filter fun i => S i = 2).card := by
  have im : (univ.filter fun i => S i = 2).image P.pos = univ.filter fun x => P.deg x = 2 := by
    ext x
    simp only [mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,h,rfl⟩;exact (P.rim_deg _).trans h
    · intro h
      by_contra! g
      have z := P.off x (fun i e => g i (by rw [← P.rim i,e,h]) e)
      omega
  have a := congrArg Finset.card im
  rw [card_image_of_injective _ P.pos_inj] at a
  have d : Fintype.card D = ∑ x,P.deg x := by
    rw [← card_univ,card_eq_sum_card_fiberwise (f := P.a) (t := univ) (fun _ _ => mem_univ _)]
    exact sum_congr rfl (fun i _ => P.dcard i)
  have y : (univ.filter fun x => P.deg x = 2).card = ∑ x, if P.deg x = 2 then 1 else 0 := by simp
  rw [d,a,y,← sum_add_distrib]
  calc
    _ = ∑ _x : V,3 := by simp [mul_comm]
    _ = _ := sum_congr rfl fun i _ => by rcases P.deglim i with k|k <;>simp [k]

lemma faces_euler :
    2 * Fintype.card V + 2 * (univ.image (rep P.F)).card = 4 + Fintype.card D := by
  have h := P.euler
  rw [← Full.card_inv (X := P.F) (s := univ) (by intro d; simp)] at h
  have v : (2 : ℚ) * Fintype.card V + 2 * (univ.image (rep P.F)).card = 4 + Fintype.card D := by linarith
  exact_mod_cast v

def holes (U : Finset D) := U.filter fun d => minimalPeriod P.F d = 5

lemma pent_count (hs : ∀ i, S i = 2 ∨ S i = 3) :
    (P.holes P.inside).card + 5 * (univ.filter fun i => S i = 2).card =
      30 + 5 * (univ.filter fun i => S i = 3).card := by
  have w := P.inside_full.fives P.inside_size
  have f := P.frontier_full.split
  have c : (P.outer.image (rep P.F)).card = 1 := by
    have a : P.outer.image (rep P.F) = {rep P.F P.o} := by
      ext d; simp only [mem_image,mem_singleton]
      exact ⟨fun ⟨x,h,e⟩ => e.symm.trans (rep_eq.mpr (mem_wheel.mp h).symm),
        fun e => ⟨_,P.first_mem,e.symm⟩⟩
    rw [a,card_singleton]
  have u : P.inside.card + n = Fintype.card D := by
    have e := card_sdiff_add_card_eq_card (subset_univ P.outer)
    unfold inside; rw [P.outer_card, card_univ] at e; exact e
  have b : (univ.filter fun i => S i = 2).card + (univ.filter fun i => S i = 3).card = n := by
    have e := card_filter_add_card_filter_not (s := univ) (fun i => S i = 2)
    have eq : (univ.filter fun i => ¬S i = 2) = (univ.filter fun i => S i = 3) := by
      ext i;have := hs i;simp;omega
    rw [eq,card_univ,Fintype.card_fin] at e;exact e
  change (P.outer.image _).card + (P.inside.image _).card = _ at f
  unfold holes
  have := P.faces_euler
  have := P.vcount
  omega

/- Relative Euler estimate by integrating potentials around face boundaries. -/

def linked (C : Finset D) := ∀ f : V → ℚ, (∀ d ∈ C, f (P.a d) = f (P.a (P.J d))) →
    ∀ d ∈ C, f (P.a d) = f (P.a P.o)

def extQ {A : Type} (s : Finset A) (f : s → ℚ) (x : A) : ℚ :=
  if h : x ∈ s then f ⟨x,h⟩ else 0

lemma extQ_mem {A : Type} (s : Finset A) (f : s → ℚ) (x : A) (hx : x ∈ s) :
    extQ s f x = f ⟨x,hx⟩ := dif_pos hx

lemma edge_cycle (d : D) : minimalPeriod P.J d = 2 := by
  have le := (show IsPeriodicPt P.J 2 d from P.flip d).minimalPeriod_le (by decide)
  have ne : minimalPeriod P.J d ≠ 1 := by
    intro e
    have h := iterate_minimalPeriod (f := P.J) (x := d)
    rw [e] at h
    exact P.inv_ne _ h
  have := per_pos P.J d
  omega

lemma edge_same {d e : D} (h : rep P.J d = rep P.J e) : d = e ∨ P.J d = e := by
  obtain ⟨i,hi,v⟩ := (rep_eq.mp h).norm
  rw [P.edge_cycle] at hi
  interval_cases i
  · exact Or.inl v
  · exact Or.inr v

lemma rel_constant (C : Finset D) (f : D → ℚ) (g : V → ℚ)
    (hc : C ≠ univ) (hf : ∀ d, f (P.F d) = f d) (hz : ∀ d ∉ C, f d = 0)
    (h : ∀ d ∈ C, g (P.a d) + f d = g (P.a (P.J d)) + f (P.J d)) :
    ∀ d, f d = 0 := by
  let t := fun d => f d * (g (P.a (P.J d)) - g (P.a d))
  have st : ∑ d,t d = 0 := by
    have q := Equiv.sum_comp P.F (fun d => f d * g (P.a d))
    simp only [hf,P.edge] at q
    simp only [t,mul_sub,sum_sub_distrib,q,sub_self]
  have e (d : D) : f d * (f d - f (P.J d)) = t d := by
    unfold t
    by_cases k : d ∈ C
    · congr 1; linarith [h d k]
    · rw [hz _ k,zero_mul,zero_mul]
  have sq (d : D) : (f d - f (P.J d))^2 = t d + t (P.J d) := by
    rw [← e,← e,P.flip];ring
  have ss : ∑ d,(f d - f (P.J d))^2 = 0 := by
    simp only [sq,sum_add_distrib,Equiv.sum_comp P.J t,st,add_zero]
  have hj (d : D) : f (P.J d) = f d := by
    have a := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp ss d (mem_univ _)
    nlinarith
  have all := P.connected (fun d => f d = f P.o)
    (fun d h => (hf d).trans h) (fun d h => (hj d).trans h) rfl
  have k : ∃ d, d ∉ C := by by_contra! b;apply hc;ext i;simp [b i]
  obtain ⟨d,hd⟩ := k
  exact fun i => (all i).trans ((all d).symm.trans (hz d hd))

lemma relative (C : Finset D) (h : P.linked C) (hf : Full P.F C) (hc : C ≠ univ) :
    (C.image P.a).card + (C.image (rep P.F)).card ≤ (C.image (rep P.J)).card + 1 := by
  let A := C.image P.a
  let B := C.image (rep P.F)
  let E := C.image (rep P.J)
  let L := (↥A → ℚ) × (↥B → ℚ)
  let val (z : L) (d : D) := extQ A z.1 (P.a d) + extQ B z.2 (rep P.F d)
  let T : L →ₗ[ℚ] ((↥E → ℚ) × ℚ) :=
    { toFun := fun z => (fun d => val z d.val - val z (P.J d.val),extQ A z.1 (P.a P.o))
      map_add' := by
        intro x y; unfold L at x y
        have a {α : Type} (s : Finset α) (v w : s → ℚ) (i : α) :
            extQ s (v+w) i = extQ s v i + extQ s w i := by
          unfold extQ;split <;> simp
        apply Prod.ext
        · funext i;simp only [val, show (x+y).1 = x.1 + y.1 from rfl, show (x+y).2 = x.2+y.2 from rfl,Prod.fst_add, Pi.add_apply,a];ring
        · exact a ..
      map_smul' := by
        intro r x; unfold L at x
        have a {α : Type} (s : Finset α) (v : s → ℚ) (i : α) :
            extQ s (r • v) i = r * extQ s v i := by
          unfold extQ;split <;> simp
        apply Prod.ext
        · funext i;simp only [val, show (r • x).1 = r • x.1 from rfl, show (r • x).2 = r • x.2 from rfl, Prod.smul_fst, Pi.smul_apply,
            RingHom.id_apply,smul_eq_mul,a];ring
        · exact a .. }
  have inj : Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    have root : extQ A z.1 (P.a P.o) = 0 := congrArg Prod.snd hz
    have e (d : D) (hd : d ∈ C) : val z d = val z (P.J d) := by
      have k : val z (rep P.J d) - val z (P.J (rep P.J d)) = 0 :=
        congrFun (congrArg Prod.fst hz) ⟨_,mem_image_of_mem _ hd⟩
      rcases P.edge_same (rep_rep P.J d) with t|t
      · rw [t] at k;exact sub_eq_zero.mp k
      · have f := congrArg P.J t
        rw [P.flip] at f
        rw [t,f] at k;exact (sub_eq_zero.mp k).symm
    have face := P.rel_constant C (fun d => extQ B z.2 (rep P.F d)) (extQ A z.1) hc
      (fun d => by rw [rep_step]) (by
        intro d hd
        have ne : rep P.F d ∉ B := by
          intro h
          obtain ⟨a,ha,ea⟩ := mem_image.mp h
          exact hd (hf.row ha (rep_eq.mp ea))
        exact dif_neg ne) e
    have ver := h (extQ A z.1) (by
      intro d hd
      have k := e d hd
      unfold val at k
      rw [face d,face (P.J d),add_zero,add_zero] at k
      exact k)
    apply Prod.ext
    · funext x
      obtain ⟨i,hi,ei⟩ := mem_image.mp x.property
      have k := (ver i hi).trans root
      rw [ei,extQ_mem _ _ _ x.property] at k
      exact k
    · funext x
      obtain ⟨i,hi,ei⟩ := mem_image.mp x.property
      have k := face i
      rw [ei,extQ_mem _ _ _ x.property] at k
      exact k
  have a := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [L,Module.finrank_prod, Module.finrank_pi,Module.finrank_self, Fintype.card_coe] using a

def border (C : Finset D) := (univ \ C).filter fun d => P.J d ∈ C

def layer (C : Finset D) :=
  univ.filter fun d => rep P.F d ∈ (P.border C).image (rep P.F)

variable {C H : Finset D} {d e : D}

lemma bmem : d ∈ P.border C ↔ d ∉ C ∧ P.J d ∈ C := by simp [border]

lemma lmem : d ∈ P.layer C ↔ ∃ e ∈ P.border C, Row P.F e d := by
  simp only [layer,mem_filter,mem_univ,true_and,mem_image,rep_eq]

lemma layer_full (C : Finset D) : Full P.F (P.layer C) := by
  intro d;simp [layer]

lemma border_sub (C : Finset D) : P.border C ⊆ P.layer C :=
  fun d hd => P.lmem.mpr ⟨_,hd,Row.refl ..⟩

lemma layer_sub (h : Full P.F C) : P.layer C ⊆ univ \ C := by
  intro d hd
  obtain ⟨e,he,r⟩ := P.lmem.mp hd
  exact mem_sdiff.mpr ⟨mem_univ _,fun k => (P.bmem.mp he).1 (h.row k r.symm)⟩

lemma layer_image (C : Finset D) :
    (P.layer C).image (rep P.F) = (P.border C).image (rep P.F) := by
  apply Subset.antisymm _ (image_mono _ (P.border_sub _))
  intro x hx
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hd).2

lemma cut_edges (C : Finset D) :
    C.card + (P.border C).card = (C.image (rep P.J)).card * 2 := by
  have disj : Disjoint C (P.border C) :=
    disjoint_left.mpr fun _ hd he => (P.bmem.mp he).1 hd
  have hf : Full P.J (C ∪ P.border C) := by
    intro d; simp only [mem_union,P.bmem,P.flip];tauto
  have im : (C ∪ P.border C).image (rep P.J) = C.image (rep P.J) := by
    apply Subset.antisymm _ (image_mono _ subset_union_left)
    intro x hx
    obtain ⟨d,h,rfl⟩ := mem_image.mp hx
    rcases mem_union.mp h with a|b
    · exact mem_image_of_mem _ a
    · exact mem_image.mpr ⟨_,(P.bmem.mp b).2,rep_step ..⟩
  rw [← card_union_of_disjoint disj,hf.per_count 2 (fun i _ => P.edge_cycle i),im]

lemma linked_outer : P.linked P.outer := by
  intro f hf d hd
  have h (x : D) (hx : x ∈ P.outer) : f (P.a (P.F x)) = f (P.a x) := by rw [P.edge,hf x hx]
  obtain ⟨k,rfl⟩ := mem_wheel.mp hd
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',h _ (mem_wheel.mpr ⟨_,rfl⟩)]
    exact ih (mem_wheel.mpr ⟨_,rfl⟩)

lemma linked_more (hc : P.linked C) (h : Full P.F H) (l : H ⊆ P.layer C) : P.linked (C ∪ H) := by
  intro f hf d hd
  have u := hc f (fun i hi => hf i (mem_union_left _ hi))
  rcases mem_union.mp hd with ha|hb
  · exact u d ha
  obtain ⟨e,he,r⟩ := P.lmem.mp (l hb)
  have v := (P.bmem.mp he).2
  have w := h.row hb r.symm
  have b : f (P.a e) = f (P.a P.o) := (hf _ (mem_union_right _ w)).trans (u _ v)
  have k := orbitStep (X := P.F) (Q := fun x => x ∈ H ∧ f (P.a x) = f (P.a P.o))
    ⟨w,b⟩ (fun x hx => ⟨(h _).mpr hx.1, by rw [P.edge, ← hf _ (mem_union_right _ hx.1),hx.2]⟩) r
  exact k.2

def hidden (C : Finset D) := univ.filter fun d => P.a d ∉ C.image P.a

lemma count_hidden (ho : P.outer ⊆ C) :
    (P.hidden C).card + 3 * (C.image P.a).card = 3 * Fintype.card V := by
  let A := univ \ C.image P.a
  have h : (P.hidden C).card = A.card * 3 := by
    rw [card_eq_sum_card_fiberwise (f := P.a) (s := P.hidden C) (t := A) (fun i hi =>
      mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)]
    apply sum_const_nat
    intro v hv
    have k : v ∉ C.image P.a := (mem_sdiff.mp hv).2
    have e : (P.hidden C).filter (fun d => P.a d = v) = univ.filter (fun d => P.a d = v) := by
      ext d;simp only [hidden,mem_filter,mem_univ,true_and]
      exact ⟨And.right, fun hd => ⟨hd.symm ▸ k,hd⟩⟩
    rw [e,P.dcard]
    exact P.off v (fun i hi => k (mem_image.mpr ⟨_,ho (P.base_mem i),hi⟩))
  have l : A.card + (C.image P.a).card = Fintype.card V :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
  omega

def fromCut (C : Finset D) :=
  univ.filter fun d => d ∉ C ∧ P.J d ∉ C ∧ P.a d ∈ C.image P.a

lemma transition {X : Perm D} {p : D → Prop} (a : p d) (b : ¬p e) (r : Row X d e) :
    ∃ z, Row X d z ∧ p z ∧ ¬p (X z) := by
  by_contra! t
  exact b (orbitStep (Q := fun z => Row X d z ∧ p z) ⟨Row.refl ..,a⟩
    (fun z h => ⟨h.1.next,t z h.1 h.2⟩) r).2

def thick (C : Finset D) : Prop :=
  ∀ d ∈ P.border C, 3 ≤ ((wheel P.F d).filter fun x => P.J x ∉ C).card

lemma count_fromCut (hf : Full P.F C) (ht : P.thick C) :
    ((P.layer C).image (rep P.F)).card ≤ (P.fromCut C).card := by
  rw [P.layer_image]
  apply le_trans _ (card_image_le (s := P.fromCut C) (f := rep P.F))
  apply card_le_card
  intro x hx
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < _ from lt_of_lt_of_le (by decide : 0 < 3) (ht _ hd))
  obtain ⟨he,ne⟩ := mem_filter.mp he
  obtain ⟨z,rz,hz,nn⟩ := transition (p := fun i => P.J i ∈ C) (P.bmem.mp hd).2 ne (mem_wheel.mp he)
  refine mem_image.mpr ⟨P.F z,mem_filter.mpr ⟨mem_univ _,?_,nn,?_⟩,rep_eq.mpr rz.next.symm⟩
  · exact fun a => (P.bmem.mp hd).1 (hf.row a rz.next.symm)
  · rw [P.edge];exact mem_image_of_mem _ hz

lemma large_cut (ho : P.outer ⊆ C) (hf : Full P.F C) (hl : P.linked C) (hn : C ≠ univ)
    (hp : (P.holes P.inside).card ≤ 25) (ht : P.thick C) :
    2 * ((P.layer C).image (rep P.F)).card < (P.border C).card := by
  have counts : (P.hidden C).card + (P.border C).card + (P.fromCut C).card ≤ (univ \ C).card := by
    have l (d : D) (hd : d ∈ P.hidden C) : d ∉ C :=
      fun h => (mem_filter.mp hd).2 (mem_image_of_mem _ h)
    have v (d : D) (hd : d ∈ P.border C) : P.a d ∈ C.image P.a := by
      exact mem_image.mpr ⟨_,(hf _).mpr (P.bmem.mp hd).2,P.turn d⟩
    have z : Disjoint (P.hidden C) (P.border C) :=
      disjoint_left.mpr fun d a b => (mem_filter.mp a).2 (v d b)
    have z' : Disjoint (P.hidden C ∪ P.border C) (P.fromCut C) := by
      refine disjoint_left.mpr fun d a b => ?_
      rcases mem_union.mp a with k|k
      · exact (mem_filter.mp k).2 (mem_filter.mp b).2.2.2
      · exact (mem_filter.mp b).2.2.1 (P.bmem.mp k).2
    rw [← card_union_of_disjoint z,← card_union_of_disjoint z']
    apply card_le_card
    intro d hd
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp hd with k|k
    · exact (mem_union.mp k).elim (l d) fun e => (P.bmem.mp e).1
    · exact (mem_filter.mp k).2.1
  have sub : univ \ C ⊆ P.inside := fun d hd => mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp hd).2 (ho h)⟩
  have inv := hf.compl.fives (fun d hd => P.inside_size _ (sub hd))
  have hh := (card_le_card (filter_subset_filter (fun d => minimalPeriod P.F d = 5) sub)).trans hp
  have e := P.relative C hl hf hn
  have s := hf.split
  have c := P.count_fromCut hf ht
  have u : (univ \ C).card + C.card = Fintype.card D :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
  have f := P.cut_edges C
  have v := P.count_hidden ho
  have t := P.faces_euler
  omega

lemma touch_next (hf : Full P.F C) (hd : P.J d ∈ C) (he : P.J (P.F d) ∉ C) :
    P.J (P.F d) ∈ P.layer C := by
  let z := P.F (P.J (P.F d))
  have zn : z ∉ C := fun h => he ((hf _).mp h)
  have r : P.R (P.J d) = P.F d := by simp [R,P.flip]
  rcases P.turn_cases (P.J d) with h|h <;> rw [r] at h
  · exact False.elim (zn ((show z = P.J d from h).symm ▸ hd))
  have m : P.J z ∈ C := (hf _).mp ((show P.F (P.J z) = P.J d from h).symm ▸ hd)
  exact (P.layer_full _ _).mp (P.border_sub _ (P.bmem.mpr ⟨zn, m⟩))

lemma touch_prev (hf : Full P.F C) (hd : P.J d ∉ C) (he : P.J (P.F d) ∈ C) :
    P.J d ∈ P.layer C := by
  let z := P.F (P.J (P.F d))
  have zm : z ∈ C := (hf _).mpr he
  have r : P.R (P.J d) = P.F d := by simp [R,P.flip]
  rcases P.turn_cases (P.J d) with h|h <;> rw [r] at h
  · exact False.elim (hd ((show z = P.J d from h) ▸ zm))
  have k : P.F (P.J z) = P.J d := h
  have m : P.J z ∉ C := fun a => hd (k ▸ (hf _).mpr a)
  have b := P.border_sub C (P.bmem.mpr ⟨m,by rw [P.flip];exact zm⟩)
  rw [← k];exact (P.layer_full _ _).mpr b

lemma two_touch (hf : Full P.F C) (ht : P.thick C) (hd : d ∈ P.border C) :
    2 ≤ ((wheel P.F d).filter fun x => P.J x ∈ P.layer C).card := by
  let I := (wheel P.F d).filter fun x => P.J x ∉ C
  let B := (wheel P.F d).filter fun x => P.J x ∈ P.layer C
  have m : 3 ≤ I.card := ht d hd
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < I.card by omega)
  obtain ⟨r,ne⟩ := mem_filter.mp he
  obtain ⟨z,rz,hz,nz⟩ := transition (p := fun i => P.J i ∈ C) (P.bmem.mp hd).2 ne (mem_wheel.mp r)
  let x := P.F z
  have rx : Row P.F d x := rz.next
  have bx : x ∈ B := mem_filter.mpr ⟨mem_wheel.mpr rx,P.touch_next hf hz nz⟩
  by_contra! h
  change B.card < 2 at h
  have only (j : D) (hj : j ∈ B) : j = x := by
    by_contra q
    have sub : ({j,x} : Finset D) ⊆ B := by intro y hy; simp at hy;rcases hy with rfl|rfl <;> assumption
    have := card_le_card sub
    simp [q] at this;omega
  have l : P.J (P.F x) ∈ C := by
    by_contra q
    have all : P.J d ∉ C := (orbitStep (X := P.F) (Q := fun a => Row P.F d a ∧ P.J a ∉ C)
      ⟨rx,nz⟩ (by
        intro a ha
        refine ⟨ha.1.next, fun k => ?_⟩
        have e := only a (mem_filter.mpr ⟨mem_wheel.mpr ha.1, P.touch_prev hf ha.2 k⟩)
        exact q (e ▸ k)) rx.symm).2
    exact all (P.bmem.mp hd).2
  have s : I ⊆ {x} := by
    intro a ha
    obtain ⟨ha,na⟩ := mem_filter.mp ha
    apply mem_singleton.mpr
    have g := orbitStep (X := P.F) (Q := fun i => Row P.F d i ∧ (P.J i ∉ C → i = x))
      (x := d) ⟨Row.refl ..,fun q => False.elim (q (P.bmem.mp hd).2)⟩
      (by
        intro i hi
        refine ⟨hi.1.next,fun nn => ?_⟩
        by_cases y : P.J i ∈ C
        · exact only _ (mem_filter.mpr ⟨mem_wheel.mpr hi.1.next,P.touch_next hf y nn⟩)
        · exact False.elim (nn (by rwa [hi.2 y]))) (mem_wheel.mp ha)
    exact g.2 na
  have := card_le_card s
  rw [card_singleton] at this
  omega

lemma add_bound (h : H ⊆ univ \ C) :
    (P.border (C ∪ H)).card + (H.filter fun d => P.J d ∈ C).card ≤
      (P.border C).card + (H.filter fun d => P.J d ∉ C ∪ H).card := by
  let s := H.filter fun d => P.J d ∈ C
  let t := H.filter fun d => P.J d ∉ C ∪ H
  have a : s ⊆ P.border C := by
    intro d hd
    exact P.bmem.mpr ⟨(mem_sdiff.mp (h (mem_filter.mp hd).1)).2,(mem_filter.mp hd).2⟩
  have b : P.border (C ∪ H) ⊆ (P.border C \ s) ∪ t.image P.J := by
    intro d hd
    obtain ⟨k,l⟩ := P.bmem.mp hd
    rcases mem_union.mp l with e|e
    · exact mem_union_left _ (mem_sdiff.mpr ⟨P.bmem.mpr ⟨fun w => k (mem_union_left _ w),e⟩,
        fun w => k (mem_union_right _ (mem_filter.mp w).1)⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨P.J d,mem_filter.mpr ⟨e,by rwa [P.flip]⟩,P.flip d⟩)
  have q := (card_le_card b).trans (card_union_le _ _)
  have k := card_sdiff_add_card_eq_card a
  have t' : (t.image P.J).card ≤ t.card := card_image_le
  change _ + s.card ≤ _ + t.card
  omega

lemma peel_step (ho : P.outer ⊆ C) (hf : Full P.F C) (hl : P.linked C) (hn : C ≠ univ)
    (hp : (P.holes P.inside).card ≤ 25) :
    ∃ H : Finset D, Full P.F H ∧ H ⊆ P.layer C ∧
      (P.border (C ∪ H)).card < (P.border C).card := by
  have sub : P.layer C ⊆ P.inside := by
    intro d hd
    exact mem_sdiff.mpr ⟨mem_univ _,fun a => (mem_sdiff.mp (P.layer_sub hf hd)).2 (ho a)⟩
  by_cases t : P.thick C
  · let B := P.layer C
    refine ⟨B,P.layer_full _,Subset.rfl,?_⟩
    have l := P.large_cut ho hf hl hn hp t
    have a := P.add_bound (P.layer_sub hf)
    have b : (B.filter fun d => P.J d ∈ C) = P.border C := by
      ext d
      exact ⟨fun h => P.bmem.mpr ⟨(mem_sdiff.mp (P.layer_sub hf (mem_filter.mp h).1)).2,
        (mem_filter.mp h).2⟩,fun h => mem_filter.mpr ⟨P.border_sub _ h,(P.bmem.mp h).2⟩⟩
    have u : B.card ≤ (B.image (rep P.F)).card * 6 := by
      rw [card_eq_sum_card_fiberwise (f := rep P.F) (t := B.image (rep P.F))
        (fun _ hi => mem_image_of_mem _ hi)]
      apply le_trans _ (le_of_eq (sum_const_nat (s := B.image (rep P.F)) (f := fun _ => 6) (fun _ _ => rfl)))
      apply sum_le_sum
      intro d hd
      rw [(P.layer_full C).fiber hd,card_wheel]
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      rw [(row_rep ..).per]
      rcases P.inside_size _ (sub hx) with k|k <;> omega
    have v : (B.image (rep P.F)).card * 2 ≤ (B.filter fun d => P.J d ∈ B).card := by
      rw [card_eq_sum_card_fiberwise (s := B.filter fun d => P.J d ∈ B)
        (f := rep P.F) (t := B.image (rep P.F)) (fun _ hi => mem_image_of_mem _ (mem_filter.mp hi).1)]
      rw [← sum_const_nat (s := B.image (rep P.F)) (f := fun _ => 2) (fun _ _ => rfl)]
      apply sum_le_sum
      intro d hd
      have e : ((B.filter fun d => P.J d ∈ B).filter fun i => rep P.F i = d) =
          (wheel P.F d).filter fun i => P.J i ∈ B := by
        rw [← (P.layer_full C).fiber hd]
        exact filter_comm ..
      rw [e]
      rw [P.layer_image] at hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      have w : wheel P.F (rep P.F x) = wheel P.F x := by ext; simp [← rep_eq]
      rw [w]
      exact P.two_touch hf t hx
    have z : (B.filter fun d => P.J d ∈ C ∪ B).card =
        (P.border C).card + (B.filter fun d => P.J d ∈ B).card := by
      simp only [mem_union,filter_or]
      rw [card_union_of_disjoint,b]
      refine disjoint_left.mpr fun _ hc hb => ?_
      exact (mem_sdiff.mp (P.layer_sub hf (mem_filter.mp hb).2)).2 (mem_filter.mp hc).2
    have w := card_filter_add_card_filter_not (s := B) (fun d => P.J d ∈ C ∪ B)
    change (P.border (C ∪ B)).card + (B.filter fun d => P.J d ∈ C).card ≤
      (P.border C).card + (B.filter fun d => P.J d ∉ C ∪ B).card at a
    rw [b] at a
    change 2 * (B.image _).card < _ at l
    omega
  · unfold thick at t
    push Not at t
    obtain ⟨d,hd,h⟩ := t
    let H := wheel P.F d
    have l : H ⊆ P.layer C := fun _ he => P.lmem.mpr ⟨_,hd,mem_wheel.mp he⟩
    refine ⟨H,full_wheel _ _,l,?_⟩
    have q := P.add_bound (l.trans (P.layer_sub hf))
    have r : 5 ≤ H.card := by
      unfold H;rw [card_wheel]
      rcases P.inside_size _ (sub (P.border_sub _ hd)) with k|k <;> omega
    have k : (H.filter fun x => P.J x ∉ C ∪ H).card ≤ (H.filter fun x => P.J x ∉ C).card :=
      card_le_card (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, fun hc => (mem_filter.mp h).2 (mem_union_left _ hc)⟩)
    have z := card_filter_add_card_filter_not (s := H) (fun d => P.J d ∈ C)
    change (H.filter fun x => P.J x ∉ C).card < 3 at h
    omega

lemma reachable (hp : (P.holes P.inside).card ≤ 25)
    (A : ℕ → D → Prop)
    (ha : ∀ i j d, i ≤ j → A i d → A j d)
    (hs : ∀ i, A 0 (P.seam i))
    (hf : ∀ i d, d ∈ P.inside → A i d → A (i+1) (P.F d))
    (hj : ∀ i d, d ∈ P.inside → P.J d ∈ P.inside → A i d → A (i+1) (P.J d)) :
    ∀ d ∈ P.inside, A (6*n) d := by
  have aux : ∀ r : ℕ, ∀ C : Finset D, P.outer ⊆ C → Full P.F C → P.linked C →
      (P.border C).card ≤ r → ∀ i, (∀ d ∈ C, d ∈ P.inside → A i d) →
      ∀ d ∈ P.inside, A (i+6*r) d := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro C ho hc hl l i h
      by_cases u : C = univ
      · subst C; exact fun d hd => ha _ _ d (by omega) (h _ (mem_univ _) hd)
      obtain ⟨H,hw,hh,hp'⟩ := P.peel_step ho hc hl u hp
      have joined : Full P.F (C ∪ H) := by intro d;simp only [mem_union,hc d,hw d]
      have next : ∀ d ∈ C ∪ H, d ∈ P.inside → A (i+6) d := by
        intro d hd di
        rcases mem_union.mp hd with a|a
        · exact ha _ _ d (by omega) (h d a di)
        obtain ⟨e,he,r'⟩ := P.lmem.mp (hh a)
        have ei := P.inside_full.row di r'.symm
        have ae : A (i+1) e := by
          have j := (P.bmem.mp he).2
          by_cases k : P.J e ∈ P.inside
          · have v := hj i _ k (by rwa [P.flip]) (h _ j k)
            rwa [P.flip] at v
          have b : P.J e ∈ P.outer := by
            by_contra y;exact k (mem_sdiff.mpr ⟨mem_univ _,y⟩)
          obtain ⟨l,el⟩ := P.get_base b
          have t := hs l
          rw [seam,el,P.flip] at t
          exact ha _ _ _ (by omega) t
        have steps (k : ℕ) : A (i+1+k) (P.F^[k] e) := by
          induction k with
          | zero => exact ae
          | succ k ih =>
            rw [iterate_succ_apply']
            exact hf _ _ (P.inside_full.row ei ⟨k,rfl⟩) ih
        obtain ⟨k,hk,ek⟩ := r'.norm
        have v := P.inside_size _ ei
        rw [← ek]
        exact ha _ _ _ (by omega) (steps k)
      have f := ih _ (lt_of_lt_of_le hp' l) _ (ho.trans subset_union_left) joined
        (P.linked_more hl hw hh) le_rfl _ next
      exact fun d hd => ha _ _ d (by omega) (f _ hd)
  have b : (P.border P.outer).card ≤ n := by
    apply le_trans _ (le_of_eq P.outer_card)
    exact card_le_card_of_injOn P.J (fun i hi => (P.bmem.mp hi).2) P.J.injective.injOn
  simpa using aux n P.outer Subset.rfl P.frontier_full P.linked_outer b 0
    (fun d h k => False.elim ((mem_sdiff.mp k).2 h))

def nx (P : Disc D V S) (i : Fin n) : Fin n := ⟨(i.val + 1) % n,Nat.mod_lt _ P.np⟩

lemma advance (i : Fin n) : P.F (P.base i) = P.base (P.nx i) := by
  unfold base nx
  simp only
  have q : IsPeriodicPt P.F n P.o := by have q := isPeriodicPt_minimalPeriod P.F P.o;rw [P.olen] at q;exact q
  exact (iterate_succ_apply' ..).symm.trans (q.iterate_mod_apply _).symm

lemma nx_any {D' V' : Type} [Fintype D'] [Fintype V'] {T : Fin n → ℕ} (Q : Disc D' V' T)
    (i : Fin n) : P.nx i = Q.nx i := rfl

lemma predecessor (j : Fin n) : ∃ i, P.nx i = j := by
  obtain ⟨i,h⟩ := P.get_base ((P.frontier_full.rev _).mpr (P.base_mem j))
  exact ⟨i, P.base_inj (by rw [← P.advance,h,P.F.apply_symm_apply])⟩

lemma first_turn (i : Fin n) : P.R (P.seam i) = P.base (P.nx i) := by
  change P.F (P.J (P.J _)) = _
  rw [P.flip,P.advance]

lemma corner (i : Fin n) : P.deg (P.a (P.seam i)) = S (P.nx i) := by
  rw [← P.turn, P.first_turn]
  exact P.rim _

lemma rim_two (i : Fin n) (h : S (P.nx i) = 2) : P.F (P.seam (P.nx i)) = P.seam i := by
  have a := P.two _ ((P.corner i).trans h)
  rw [P.first_turn] at a
  exact a

lemma rim_three (i : Fin n) (h : S (P.nx i) = 3) :
    P.J (P.F (P.seam (P.nx i))) ∈ P.inside ∧
    P.F (P.J (P.F (P.seam (P.nx i)))) = P.seam i := by
  have a := P.three _ ((P.corner i).trans h)
  rw [P.first_turn] at a
  exact ⟨(P.inside_full _).mp (show P.R (P.R (P.base (P.nx i))) ∈ P.inside by
    rw [a];exact P.seam_mem _),a⟩

lemma deg_middle {x : D} (h : x ∈ P.inside) (k : P.J x ∈ P.inside) :
    P.deg (P.a x) = 3 := by
  rcases P.deglim (P.a x) with g|g
  swap; exact g
  exfalso
  obtain ⟨i,he⟩ : ∃ i, P.pos i = P.a x := by
    by_contra! a
    have := P.off (P.a x) a; omega
  have b : P.a (P.base i) = P.a x := he
  · obtain ⟨m,u,v⟩ := (P.around _ _ b).norm
    rw [P.turn_deg,b,g] at u
    interval_cases m
    · exact (mem_sdiff.mp h).2 (v ▸ P.base_mem i)
    · have hz : P.R (P.base i) = x := v
      have a := P.two (P.base i) (b ▸ g)
      rw [hz] at a
      exact (mem_sdiff.mp k).2 ((P.frontier_full _).mp (show P.R x ∈ P.outer by rw [a];exact P.base_mem _))
abbrev In (P : Disc D V S) := {d : D // d ∈ P.inside}
def ff : Perm P.In := P.F.subtypePerm P.inside_full

def rimD (i : Fin n) : P.In := ⟨P.seam i, P.seam_mem _⟩

lemma second_side (x : P.In) (h : P.J x.val ∉ P.inside) : ∃ i, P.rimD i = x := by
  have a : P.J x.val ∈ P.outer := by by_contra t; exact h (mem_sdiff.mpr ⟨mem_univ _,t⟩)
  obtain ⟨i,e⟩ := P.get_base a
  exact ⟨i,Subtype.ext (by change P.J (P.base i) = _;rw [e,P.flip])⟩

lemma middle (x : P.In) (a : ∀ i, P.rimD i ≠ x) : P.J x.val ∈ P.inside :=
  by_contra fun h => let ⟨i,e⟩ := P.second_side x h; a i e

lemma jrim (i : Fin n) : P.J (P.rimD i).val ∉ P.inside := by
  change P.J (P.J (P.base i)) ∉ P.inside
  rw [P.flip]
  exact fun h => (mem_sdiff.mp h).2 (P.base_mem i)

lemma ff_coe (x : P.In) : (P.ff x).val = P.F x.val := rfl
lemma ff_inv (x : P.In) : (P.ff.symm x).val = P.F.symm x.val := rfl

lemma middle_inv {x : D} (h : x ∈ P.inside) (k : P.J x ∈ P.inside) :
    P.F.symm (P.J (P.F.symm (P.J (P.F.symm (P.J x))))) = x := by
  have q := P.three _ (P.deg_middle k (by rwa [P.flip]))
  change P.F (P.J (P.F (P.J (P.F (P.J (P.J x)))))) = P.J x at q
  rw [P.flip] at q
  apply P.F.injective;rw [P.F.apply_symm_apply]
  apply P.J.injective;rw [P.flip]
  apply P.F.injective;rw [P.F.apply_symm_apply]
  apply P.J.injective;rw [P.flip]
  apply P.F.injective;rw [P.F.apply_symm_apply]
  exact q.symm

variable {D' V' : Type} [Fintype D'] [Fintype V'] {T : Fin n → ℕ} (Q : Disc D' V' T)
abbrev Doub := P.In ⊕ Q.In

def crossCut : P.Doub Q → P.Doub Q
  | .inl x => if h : P.J x.val ∈ P.inside then .inl ⟨_,h⟩ else .inr (Q.rimD (P.second_side x h).choose)
  | .inr y => if h : Q.J y.val ∈ Q.inside then .inr ⟨_,h⟩ else .inl (P.rimD (Q.second_side y h).choose)

lemma left_cut (i : Fin n) : P.crossCut Q (.inl (P.rimD i)) = .inr (Q.rimD i) := by
  rw [crossCut,dif_neg (P.jrim _)]
  have u := (P.second_side _ (P.jrim i)).choose_spec
  rw [P.seam_inj (congrArg Subtype.val u)]

lemma right_cut (i : Fin n) : P.crossCut Q (.inr (Q.rimD i)) = .inl (P.rimD i) := by
  rw [crossCut,dif_neg (Q.jrim _)]
  have u := (Q.second_side _ (Q.jrim i)).choose_spec
  rw [Q.seam_inj (congrArg Subtype.val u)]

lemma cross_twice (z : P.Doub Q) : P.crossCut Q (P.crossCut Q z) = z := by
  cases z with
  | inl x =>
    by_cases h : P.J x.val ∈ P.inside
    · rw [crossCut,dif_pos h,crossCut,dif_pos (show P.J (P.J x.val) ∈ P.inside by rw [P.flip];exact x.property)]
      exact congrArg Sum.inl (Subtype.ext (P.flip _))
    · obtain ⟨i,rfl⟩ := P.second_side _ h
      rw [P.left_cut,P.right_cut]
  | inr y =>
    by_cases h : Q.J y.val ∈ Q.inside
    · rw [crossCut,dif_pos h,crossCut,dif_pos (show Q.J (Q.J y.val) ∈ Q.inside by rw [Q.flip];exact y.property)]
      exact congrArg Sum.inr (Subtype.ext (Q.flip _))
    · obtain ⟨i,rfl⟩ := Q.second_side _ h
      rw [P.right_cut,P.left_cut]

def flipG : Perm (P.Doub Q) := ⟨P.crossCut Q,P.crossCut Q,P.cross_twice Q,P.cross_twice Q⟩
def faceG : Perm (P.Doub Q) := Equiv.sumCongr P.ff Q.ff.symm
abbrev rotG := (P.flipG Q).trans (P.faceG Q)
lemma rot_left (i : Fin n) :
    P.rotG Q (.inl (P.rimD i)) = .inr (Q.ff.symm (Q.rimD i)) := by
  rw [rotG,Equiv.trans_apply,show ⇑(P.flipG Q) = P.crossCut Q from rfl]
  rw [P.left_cut];rfl

lemma rot_right (i : Fin n) :
    P.rotG Q (.inr (Q.rimD i)) = .inl (P.ff (P.rimD i)) := by
  rw [rotG,Equiv.trans_apply,show ⇑(P.flipG Q) = P.crossCut Q from rfl]
  rw [P.right_cut];rfl

lemma rot_l (x : P.In) (h : P.J x.val ∈ P.inside) :
    P.rotG Q (.inl x) = .inl (P.ff ⟨_,h⟩) := by
  rw [rotG,Equiv.trans_apply,show ⇑(P.flipG Q) = P.crossCut Q from rfl]
  rw [crossCut,dif_pos h];rfl

lemma rot_r (x : Q.In) (h : Q.J x.val ∈ Q.inside) :
    P.rotG Q (.inr x) = .inr (Q.ff.symm ⟨_,h⟩) := by
  rw [rotG,Equiv.trans_apply,show ⇑(P.flipG Q) = P.crossCut Q from rfl]
  rw [crossCut,dif_pos h];rfl

lemma arc_l (i : Fin n) :
    (P.rotG Q)^[S (P.nx i) - 1] (.inr (Q.rimD (P.nx i))) = .inl (P.rimD i) := by
  have c := P.deglim (P.pos (P.nx i))
  rw [P.rim_deg] at c
  rcases c with h|h
  · rw [h]
    exact (P.rot_right Q _).trans (congrArg Sum.inl (Subtype.ext (P.rim_two i h)))
  · rw [h]
    change P.rotG Q (P.rotG Q _) = _
    rw [P.rot_right,P.rot_l _ _ (P.rim_three i h).1]
    exact congrArg Sum.inl (Subtype.ext (P.rim_three i h).2)

lemma arc_r (i : Fin n) :
    (P.rotG Q)^[T (Q.nx i) - 1] (.inl (P.rimD i)) = .inr (Q.rimD (Q.nx i)) := by
  have c := Q.deglim (Q.pos (Q.nx i))
  rw [Q.rim_deg] at c
  rcases c with h|h
  · rw [h]
    have v := congrArg Q.ff.symm (show Q.ff (Q.rimD (Q.nx i)) = Q.rimD i from Subtype.ext (Q.rim_two i h))
    rw [Q.ff.symm_apply_apply] at v
    exact (P.rot_left Q _).trans (congrArg Sum.inr v.symm)
  · rw [h]
    have a := Q.rim_three i h
    have v : Q.ff.symm (Q.rimD i) = ⟨_,a.1⟩ :=
      Q.ff.injective (by rw [Q.ff.apply_symm_apply]; exact Subtype.ext a.2.symm)
    have hh : Q.J (Q.J (Q.F (Q.seam (Q.nx i)))) ∈ Q.inside := by
      rw [Q.flip];exact (Q.inside_full _).mpr (Q.seam_mem _)
    change P.rotG Q (P.rotG Q _) = _
    rw [P.rot_left,v,P.rot_r _ _ hh]
    apply congrArg Sum.inr
    apply Q.ff.injective
    rw [Q.ff.apply_symm_apply]
    exact Subtype.ext (Q.flip _)

variable (comp : ∀ i, S i + T i = 5)
include comp

lemma seam_tri (i : Fin n) :
    (P.rotG Q)^[3] (.inl (P.rimD i)) = .inl (P.rimD i) ∧
    (P.rotG Q)^[3] (.inr (Q.rimD (P.nx i))) = .inr (Q.rimD (P.nx i)) := by
  have a := P.deglim (P.pos (P.nx i))
  have b := Q.deglim (Q.pos (Q.nx i))
  rw [P.rim_deg] at a
  rw [Q.rim_deg, Q.nx_any P] at b
  have k := comp (P.nx i)
  have e : 3 = S (P.nx i)-1 + (T (P.nx i)-1) := by omega
  have r := P.arc_r Q i
  rw [Q.nx_any P] at r
  constructor
  · rw [e,iterate_add_apply,r,P.arc_l]
  · rw [e,Nat.add_comm,iterate_add_apply,P.arc_l,r]

lemma rot_tri (x : P.Doub Q) : (P.rotG Q)^[3] x = x := by
  have left (y : P.In) (h : P.J y.val ∉ P.inside) : (P.rotG Q)^[3] (.inl y) = .inl y := by
    obtain ⟨i,rfl⟩ := P.second_side y h
    exact (P.seam_tri Q comp i).1
  have right (y : Q.In) (h : Q.J y.val ∉ Q.inside) : (P.rotG Q)^[3] (.inr y) = .inr y := by
    obtain ⟨i,rfl⟩ := Q.second_side y h
    obtain ⟨j,rfl⟩ := P.predecessor i
    exact (P.seam_tri Q comp j).2
  let r := P.rotG Q
  have back (x : P.Doub Q) (h : r^[3] (r x) = r x) : r^[3] x = x :=
    r.injective (by rw [← iterate_succ_apply' r,iterate_succ_apply];exact h)
  cases x with
  | inl u =>
    by_cases h : P.J u.val ∈ P.inside
    swap; exact left _ h
    let v := P.ff ⟨_,h⟩
    have e : r (.inl u) = .inl v := P.rot_l Q u h
    by_cases k : P.J v.val ∈ P.inside
    swap; exact back _ (by rw [e]; exact left v k)
    let w := P.ff ⟨_,k⟩
    have f : r (.inl v) = .inl w := P.rot_l Q v k
    by_cases l : P.J w.val ∈ P.inside
    swap; exact back _ (back _ (by rw [e,f];exact left w l))
    change r (r (r _)) = _
    rw [e,f,show r (.inl w) = _ from P.rot_l Q w l]
    exact congrArg Sum.inl (Subtype.ext (P.three _ (P.deg_middle u.property h)))
  | inr u =>
    by_cases h : Q.J u.val ∈ Q.inside
    swap; exact right _ h
    let v := Q.ff.symm ⟨_,h⟩
    have e : r (.inr u) = .inr v := P.rot_r Q u h
    by_cases k : Q.J v.val ∈ Q.inside
    swap; exact back _ (by rw [e];exact right v k)
    let w := Q.ff.symm ⟨_,k⟩
    have f : r (.inr v) = .inr w := P.rot_r Q v k
    by_cases l : Q.J w.val ∈ Q.inside
    swap; exact back _ (back _ (by rw [e,f];exact right w l))
    change r (r (r _)) = _
    rw [e,f,show r (.inr w) = _ from P.rot_r Q w l]
    exact congrArg Sum.inr (Subtype.ext (Q.middle_inv u.property h))
omit comp

def root (P : Disc D V S) : Fin n := ⟨0,P.np⟩

def glued (comp : ∀ i, S i + T i = 5) : World (P.Doub Q) where
  F := P.faceG Q
  J := P.flipG Q
  o := .inl (P.rimD P.root)
  flip := P.cross_twice Q
  tri := P.rot_tri Q comp

lemma halves (x : P.In) (k : ℕ) : (P.ff^[k] x).val = P.F^[k] x.val := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',ff_coe,ih,iterate_succ_apply']

lemma six_in (x : P.In) (h : minimalPeriod P.F x.val ≠ 5) : P.ff^[6] x = x := by
  have e := (P.inside_size _ x.property).resolve_left h
  apply Subtype.ext
  rw [P.halves,← e, iterate_minimalPeriod]

lemma faceG_l (x : P.In) (k : ℕ) : (P.faceG Q)^[k] (.inl x) = .inl (P.ff^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih,iterate_succ_apply']; rfl

lemma faceG_r (x : Q.In) (k : ℕ) : (P.faceG Q)^[k] (.inr x) = .inr (Q.ff.symm^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih,iterate_succ_apply']; rfl

lemma supply {α : Type} [Fintype α] (s : Finset α) (o : α) {k : ℕ} (h : s.card ≤ k) :
    ∃ f : Fin k → α, ∀ x ∈ s, ∃ i, f i = x := by
  let e := Fintype.equivFin s
  refine ⟨fun i => if w : i.val < Fintype.card s then (e.symm ⟨_,w⟩).val else o,?_⟩
  intro x hx
  let y : ↥s := ⟨x,hx⟩
  have u := (e y).isLt
  have z : Fintype.card s ≤ k := by rwa [Fintype.card_coe]
  refine ⟨⟨(e y).val,lt_of_lt_of_le u z⟩,?_⟩
  dsimp only
  rw [dif_pos u]
  exact congrArg Subtype.val (e.symm_apply_apply y)

lemma count_in :
    (univ.filter fun x : P.In => minimalPeriod P.F x.val = 5).card ≤ (P.holes P.inside).card := by
  apply card_le_card_of_injOn Subtype.val
  · exact fun x h => mem_filter.mpr ⟨x.property,(mem_filter.mp h).2⟩
  · exact Subtype.val_injective.injOn

lemma ready (comp : ∀ i, S i + T i = 5) (hs : ∀ i, S i = 2 ∨ S i = 3) :
    (P.glued Q comp).Ready 60 := by
  have ht (i : Fin n) : T i = 2 ∨ T i = 3 := by have := hs i;have := comp i;omega
  have a : (univ.filter fun i => T i = 3) = (univ.filter fun i => S i = 2) := by
    ext i;have := comp i;simp;omega
  have b : (univ.filter fun i => T i = 2) = (univ.filter fun i => S i = 3) := by
    ext i;have := comp i;simp;omega
  have w := Q.pent_count ht
  rw [a,b] at w
  let s := (univ.filter fun x : P.In => minimalPeriod P.F x.val = 5).image
    (Sum.inl : P.In → P.Doub Q)
  let t := (univ.filter fun x : Q.In => minimalPeriod Q.F x.val = 5).image
    (Sum.inr : Q.In → P.Doub Q)
  have u : s.card ≤ (P.holes P.inside).card := card_image_le.trans P.count_in
  have v : t.card ≤ (Q.holes Q.inside).card := card_image_le.trans Q.count_in
  have h : (s ∪ t).card ≤ 60 := (card_union_le _ _).trans (by have := P.pent_count hs;omega)
  obtain ⟨f,hf⟩ := supply _ (P.glued Q comp).o h
  refine ⟨f,?_⟩
  intro d hd;apply hf
  change (P.faceG Q)^[6] d ≠ d at hd
  cases d with
  | inl x =>
    apply mem_union_left
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    by_contra z
    exact hd (by rw [faceG_l,P.six_in x z])
  | inr x =>
    apply mem_union_right
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    by_contra z
    have e : Q.ff.symm^[6] x = x := Q.ff.injective.iterate 6 ((iter_back ..).trans (Q.six_in x z).symm)
    exact hd (by rw [faceG_r,e])
end Disc

namespace World.Visit
variable {D E : Type} {W : World D} {V : World E} {d : D} {e : E} {m : ℕ}

lemma mono (h : Visit W V m d e) {k : ℕ} (l : m ≤ k) : Visit W V k d e := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih.wait

lemma turns (h : Visit W V m d e) (k : ℕ) :
    Visit W V (m + 2*k) ((W.J.trans W.F)^[k] d) ((V.J.trans V.F)^[k] e) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [iterate_succ_apply',iterate_succ_apply',show m+2*(k+1) = m+2*k+1+1 by omega];exact ih.jump.face

lemma symm (h : Visit W V m d e) : Visit V W m e d := by
  induction h with
  | start => exact .start
  | wait _ ih => exact ih.wait
  | face _ ih => exact ih.face
  | jump _ ih => exact ih.jump
end World.Visit

namespace Disc
variable {D V E W D' V' : Type} [Fintype D] [Fintype V] [Fintype E] [Fintype W]
    [Fintype D'] [Fintype V'] {n : ℕ} {S T : Fin n → ℕ}
    {P : Disc D V S} {L : Disc E W S} {Q : Disc D' V' T}
    {comp : ∀ i, S i + T i = 5}

def Pair (P : Disc D V S) (L : Disc E W S) (Q : Disc D' V' T) (comp : ∀ i, S i + T i = 5)
    (m : ℕ) (d : D) (e : E) : Prop :=
  (∃ i, P.base i = d ∧ L.base i = e) ∨
  ∃ (x : P.In) (y : L.In), x.val = d ∧ y.val = e ∧
    World.Visit (P.glued Q comp) (L.glued Q comp) m (.inl x) (.inl y)

variable {m l : ℕ} {d d' : D} {e e' : E}

lemma Pair.mono (h : P.Pair L Q comp m d e) (hl : m ≤ l) : P.Pair L Q comp l d e := by
  rcases h with a|⟨x,y,b,c,w⟩
  · exact Or.inl a
  · exact Or.inr ⟨x,y,b,c,w.mono hl⟩

lemma Pair.symm (h : P.Pair L Q comp m d e) : L.Pair P Q comp m e d := by
  rcases h with ⟨i,a,b⟩|⟨x,y,b,c,w⟩
  · exact Or.inl ⟨i,b,a⟩
  · exact Or.inr ⟨y,x,c,b,w.symm⟩

lemma Pair.base (i : Fin n) : P.Pair L Q comp m (P.base i) (L.base i) := Or.inl ⟨i,rfl,rfl⟩

lemma Pair.eq (h : P.Pair L Q comp m d e) (k : P.Pair L Q comp m d' e')
    (g : World.Local (P.glued Q comp) (L.glued Q comp) m) : d = d' ↔ e = e' := by
  rcases h with ⟨i,rfl,rfl⟩|⟨x,y,rfl,rfl,w⟩ <;>
    rcases k with ⟨j,rfl,rfl⟩|⟨a,b,rfl,rfl,t⟩
  · exact P.base_inj.eq_iff.trans L.base_inj.eq_iff.symm
  · exact iff_of_false (fun v => (mem_sdiff.mp a.property).2 (v ▸ P.base_mem i))
      (fun v => (mem_sdiff.mp b.property).2 (v ▸ L.base_mem i))
  · exact iff_of_false (fun v => (mem_sdiff.mp x.property).2 (v.symm ▸ P.base_mem j))
      (fun v => (mem_sdiff.mp y.property).2 (v.symm ▸ L.base_mem j))
  · simpa only [Sum.inl.injEq,Subtype.ext_iff] using g w t

lemma Pair.face (h : P.Pair L Q comp m d e) : P.Pair L Q comp (m+1) (P.F d) (L.F e) := by
  rcases h with ⟨i,rfl,rfl⟩|⟨x,y,rfl,rfl,w⟩
  · rw [P.advance,L.advance,P.nx_any L]; exact Pair.base _
  · exact Or.inr ⟨P.ff x,L.ff y,rfl,rfl,w.face⟩

lemma seam_pair (P : Disc D V S) (L : Disc E W S) (Q : Disc D' V' T)
    (comp : ∀ i, S i + T i = 5) (i : Fin n) :
    P.Pair L Q comp (5*i.val) (P.seam i) (L.seam i) := by
  suffices t : World.Visit (P.glued Q comp) (L.glued Q comp) (5*i.val)
      (.inl (P.rimD i)) (.inl (L.rimD i)) from Or.inr ⟨_,_,rfl,rfl,t⟩
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => exact .start
    | succ i ih =>
      let j := i.castSucc
      let k := T (Q.nx j) - 1
      have w := (ih.turns k).jump
      change World.Visit _ _ _ (P.crossCut Q ((P.rotG Q)^[k] (.inl (P.rimD j))))
        (L.crossCut Q ((L.rotG Q)^[k] (.inl (L.rimD j)))) at w
      rw [P.arc_r,L.arc_r,P.right_cut,L.right_cut] at w
      have b := Q.deglim (Q.pos (Q.nx j))
      rw [Q.rim_deg] at b
      have z : k ≤ 2 := by unfold k;omega
      have e : Q.nx j = i.succ := Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)
      rw [e] at w
      exact w.mono (by simp;omega)

lemma Pair.jump (h : P.Pair L Q comp m d e) (b : 5*n ≤ m)
    (g : World.Local (P.glued Q comp) (L.glued Q comp) l) (u : m ≤ l) :
    P.Pair L Q comp (m+1) (P.J d) (L.J e) := by
  have seams (i : Fin n) : P.Pair L Q comp m (P.seam i) (L.seam i) :=
    (seam_pair P L Q comp i).mono (by omega)
  rcases h with ⟨i,rfl,rfl⟩|⟨x,y,rfl,rfl,w⟩
  · exact (seams i).mono (by omega)
  have a (i : Fin n) : P.seam i = x.val ↔ L.seam i = y.val :=
    ((seams i).mono u).eq (Or.inr ⟨x,y,rfl,rfl,w.mono u⟩) g
  by_cases v : ∃ i, P.seam i = x.val
  · obtain ⟨i,hx⟩ := v
    rw [← hx,← (a i).mp hx,seam,seam,P.flip,L.flip]
    exact Pair.base i
  have px := P.middle x (fun i h => v ⟨i,congrArg Subtype.val h⟩)
  have py := L.middle y (fun i h => v ⟨i,(a i).mpr (congrArg Subtype.val h)⟩)
  refine Or.inr ⟨⟨_,px⟩,⟨_,py⟩,rfl,rfl,?_⟩
  have q := w.jump
  change World.Visit _ _ _ (P.crossCut Q (.inl x)) (L.crossCut Q (.inl y)) at q
  rwa [crossCut,crossCut,dif_pos px,dif_pos py] at q

lemma pair_all (g : World.Local (P.glued Q comp) (L.glued Q comp) (11*n+1))
    (hp : (P.holes P.inside).card ≤ 25) (d : D) : ∃ e, P.Pair L Q comp (11*n) d e := by
  by_cases hi : d ∈ P.inside
  swap
  · obtain ⟨i,rfl⟩ := P.get_base (show d ∈ P.outer by
      by_contra h; exact hi (mem_sdiff.mpr ⟨mem_univ _,h⟩))
    exact ⟨_,Pair.base i⟩
  let A := fun t x => t ≤ 6*n → ∃ e, P.Pair L Q comp (5*n+t) x e
  have r := P.reachable hp A (by
      rintro i j x h k hj
      obtain ⟨e,he⟩ := k (by omega)
      exact ⟨_,he.mono (by omega)⟩)
    (fun i _ => ⟨_,(seam_pair P L Q comp i).mono (by omega)⟩)
    (by
      rintro i x _ k h
      obtain ⟨e,he⟩ := k (by omega)
      exact ⟨_,he.face⟩)
    (by
      rintro i x _ _ k h
      obtain ⟨e,he⟩ := k (by omega)
      exact ⟨_,he.jump (by omega) g (by omega)⟩)
    d hi le_rfl
  rwa [show 5*n+6*n = 11*n by omega] at r

lemma dart_iso (g : World.Local (P.glued Q comp) (L.glued Q comp) (11*n+1))
    (hp : (P.holes P.inside).card ≤ 25) :
    ∃ f : D ≃ E, (∀ d, f (P.F d) = L.F (f d)) ∧ (∀ d, f (P.J d) = L.J (f d)) ∧
      ∀ i, f (P.base i) = L.base i := by
  choose f h using pair_all g hp
  have uniq (d e) (k : P.Pair L Q comp (11*n+1) d e) : f d = e :=
    (((h d).mono (by omega)).eq k g).mp rfl
  have hf (d) : f (P.F d) = L.F (f d) := uniq _ _ (h d).face
  have hj (d) : f (P.J d) = L.J (f d) := uniq _ _ ((h d).jump (by omega) g (by omega))
  have hb (i) : f (P.base i) = L.base i := uniq _ _ (Pair.base i)
  have inj : Injective f := fun x y => (((h x).mono (by omega)).eq ((h y).mono (by omega)) g).mpr
  have surj : Surjective f := by
    apply L.connected (fun e => ∃ d, f d = e)
    · rintro _ ⟨d,rfl⟩;exact ⟨_,hf d⟩
    · rintro _ ⟨d,rfl⟩;exact ⟨_,hj d⟩
    · exact ⟨_,hb P.root⟩
  exact ⟨Equiv.ofBijective _ ⟨inj,surj⟩,hf,hj,hb⟩

lemma onto (P : Disc D V S) : Surjective P.a := by
  intro v
  have l := P.dcard v
  have s : 0 < (univ.filter fun d => P.a d = v).card := by rw [l];have := P.deglim v;omega
  obtain ⟨d,h⟩ := card_pos.mp s
  exact ⟨d,(mem_filter.mp h).2⟩

lemma vertices (f : D ≃ E) (hf : ∀ d, f (P.F d) = L.F (f d))
    (hj : ∀ d, f (P.J d) = L.J (f d)) :
    ∃ z : V ≃ W, ∀ d, z (P.a d) = L.a (f d) := by
  have z (d : D) (k : ℕ) : f (P.R^[k] d) = L.R^[k] (f d) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply',iterate_succ_apply',← ih];simp only [R,Equiv.trans_apply,hf,hj]
  have eq (d d') : P.a d = P.a d' ↔ L.a (f d) = L.a (f d') := by
    rw [P.around_iff,L.around_iff]
    exact ⟨fun ⟨k,h⟩ => ⟨k,(z d k).symm.trans (congrArg f h)⟩,
      fun ⟨k,h⟩ => ⟨k,f.injective ((z d k).trans h)⟩⟩
  choose w hw using P.onto
  let i v := L.a (f (w v))
  have hm (d) : i (P.a d) = L.a (f d) := (eq _ _).mp (hw _)
  have inj : Injective i := fun v v' e => (hw v).symm.trans (((eq _ _).mpr e).trans (hw v'))
  have sur : Surjective i := by
    intro v
    obtain ⟨d,rfl⟩ := L.onto v
    obtain ⟨e,rfl⟩ := f.surjective d
    exact ⟨_,hm _⟩
  exact ⟨Equiv.ofBijective i ⟨inj,sur⟩,hm⟩
end Disc

open OMA.S_fullerene_patch_real_boundary_polynomially_many

abbrev Dart (P : Patch) := {x : Fin P.m × Fin P.m // P.G.Adj x.1 x.2}

variable {n : ℕ} {S : Fin n → ℕ}

def Fits (P : Patch) (A : Disc (Dart P) (Fin P.m) S) :=
  (∀ u v, P.G.Adj u v ↔ ∃ d, A.a d = u ∧ A.a (A.J d) = v) ∧
  ∀ i, A.pos i = P.bdry i

lemma realize (hs : ∀ i, S i = 2 ∨ S i = 3) (P : Patch) (h : IsSolution S P) :
    ∃ A : Disc (Dart P) (Fin P.m) S, Fits P A := by
  obtain ⟨_,cg,_,r,eu,b,ob,si,ce,ri,ofr⟩ := h
  let a (d : Dart P) := d.val.1
  let J : Perm (Dart P) := ⟨fun d => ⟨d.val.swap,d.property.symm⟩,
    fun d => ⟨d.val.swap,d.property.symm⟩,fun _ => rfl,fun _ => rfl⟩
  let R (d : Dart P) : Dart P := ⟨(d.val.1,P.rot d.val.1 d.val.2),(r _ _ d.property).1⟩
  have rk (d : Dart P) (k : ℕ) : (R^[k] d).val = (d.val.1,(P.rot d.val.1)^[k] d.val.2) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      change ((R^[k] d).val.1,P.rot (R^[k] d).val.1 (R^[k] d).val.2) = _
      rw [ih]
  have ar (d e : Dart P) (z : a d = a e) : ∃ k, R^[k] d = e := by
    unfold a at z
    obtain ⟨k,t⟩ := (r _ _ d.property).2 e.val.2 (by rw [z];exact e.property)
    exact ⟨k,Subtype.ext (by rw [rk,t,z])⟩
  have sr : Surjective R := by
    intro d
    obtain ⟨k,t⟩ := ar (R d) d rfl
    exact ⟨R^[k] d,by rw [← iterate_succ_apply' R k d,iterate_succ_apply,t]⟩
  let F : Perm (Dart P) := J.trans (Equiv.ofBijective R ⟨Finite.injective_iff_surjective.mpr sr,sr⟩)
  have fe : Semiconj Subtype.val F P.faceMap := fun _ => rfl
  have per (d : Dart P) : minimalPeriod F d = minimalPeriod P.faceMap d.val := by
    have g : IsPeriodicPt P.faceMap (minimalPeriod F d) d.val :=
      ((fe.iterate_right _ d).symm.trans (congrArg Subtype.val (iterate_minimalPeriod ..)))
    have u := per_pos F d
    have t : IsPeriodicPt F (minimalPeriod P.faceMap d.val) d :=
      Subtype.ext ((fe.iterate_right _ d).trans (iterate_minimalPeriod ..))
    exact le_antisymm (t.minimalPeriod_le (minimalPeriod_pos_of_mem_periodicPts ⟨_,u,g⟩))
      (g.minimalPeriod_le u)
  let o : Dart P := ⟨P.d₀,b⟩
  have po (i : ℕ) : a (F^[i] o) = P.bdry i := congrArg Prod.fst (fe.iterate_right i o)
  have deg (v : Fin P.m) : (univ.filter fun d => a d = v).card = P.deg v := by
    let φ : {d : Dart P // a d = v} ≃ P.G.neighborSet v :=
      ⟨fun d => ⟨d.val.val.2, Eq.mp (congrArg (fun u => P.G.Adj u d.val.val.2) d.property) d.val.property⟩,
       fun w => ⟨⟨(v,w.val),w.property⟩,rfl⟩, fun d => Subtype.ext (Subtype.ext
          (Prod.ext d.property.symm rfl)),fun _ => rfl⟩
    rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card,Nat.card_congr φ]
    rfl
  have eul : (Fintype.card (Fin P.m) : ℚ) - Fintype.card (Dart P) / 2 +
      ∑ d, (1 / (minimalPeriod F d : ℚ)) = 2 := by
    rw [Fintype.card_fin,Fintype.card_subtype]
    rw [sum_subtype (p := fun x : Fin P.m × Fin P.m => P.G.Adj x.1 x.2)
      _ (fun _ => by simp)] at eu
    simpa only [per] using eu
  have walk (p : Dart P → Prop) (hf : ∀ d, p d → p (F d)) (hj : ∀ d, p d → p (J d))
      (ho : p o) (d : Dart P) : p d := by
    have near (x y) (h : a x = a y) (t : p x) : p y := by
      obtain ⟨k,rfl⟩ := ar x y h
      clear h
      induction k with
      | zero => exact t
      | succ k ih => rw [iterate_succ_apply'];exact hf _ (hj _ ih)
    let B v := ∀ e, a e = v → p e
    have step (u v) (w : P.G.Adj u v) (t : B u) : B v := by
      let e : Dart P := ⟨(u,v),w⟩
      exact fun x hx => near (J e) x hx.symm (hj _ (t e rfl))
    have along (u v) (w : P.G.Walk u v) : B u → B v := by
      induction w with
      | nil => exact id
      | cons hw _ ih => exact fun t => ih (step _ _ hw t)
    exact (cg.preconnected (a o) (a d)).elim fun w =>
      along _ _ w (fun x hx => near _ _ hx.symm ho) d rfl
  let A : Disc (Dart P) (Fin P.m) S := {
    F, J, a, o, deg := P.deg
    flip := fun _ => rfl
    loopless := fun d => d.property.symm.ne
    edge := fun _ => rfl
    around := ar
    connected := walk
    dcard := by intro v; convert deg v using 1; congr 1; ext; simp
    deglim := by
      intro x
      by_cases h : ∃ i : Fin n, P.bdry i = x
      · obtain ⟨i,rfl⟩ := h; rw [ri];exact hs i
      · exact Or.inr (ofr x (not_exists.mp h))
    euler := eul
    olen := (per o).trans ob
    simple := by intro i j e;apply si;exact (po _).symm.trans (e.trans (po _))
    cells := by
      intro d h
      rw [per];apply ce _ d.property
      exact fun ⟨k,t⟩ => h ⟨k,Subtype.ext ((fe.iterate_right k o).trans t)⟩
    rim := fun i => by rw [po,ri]
    off := fun x hx => ofr _ (fun i e => hx i ((po _).trans e)) }
  refine ⟨A,?_,fun i => po i⟩
  intro u v
  refine ⟨fun hv => ⟨⟨(u,v),hv⟩,rfl,rfl⟩,?_⟩
  rintro ⟨d,rfl,rfl⟩; exact d.property

lemma recover {P L : Patch} {A : Disc (Dart P) (Fin P.m) S} {B : Disc (Dart L) (Fin L.m) S}
    (ha : Fits P A) (hb : Fits L B) {T : Fin n → ℕ} {D V : Type} [Fintype D] [Fintype V]
    {Q : Disc D V T} {comp : ∀ i, S i + T i = 5}
    (g : World.Local (A.glued Q comp) (B.glued Q comp) (11*n+1))
    (hp : (A.holes A.inside).card ≤ 25) : Same n P L := by
  obtain ⟨f,hf,hj,ho⟩ := Disc.dart_iso g hp
  obtain ⟨z,hz⟩ := Disc.vertices f hf hj
  refine ⟨z,?_,?_⟩
  · intro u v
    rw [ha.1,hb.1]
    constructor
    · rintro ⟨d,rfl,rfl⟩; exact ⟨f d,(hz _).symm,by rw [hz,hj]⟩
    · rintro ⟨d,h,k⟩
      obtain ⟨x,rfl⟩ := f.surjective d
      exact ⟨x,z.injective ((hz _).trans h),z.injective (by rw [hz,hj];exact k)⟩
  · intro i;rw [← ha.2 i,← hb.2 i,Disc.pos,Disc.pos,hz,ho]

lemma answer :
    ∃ p : Polynomial ℕ, ∀ (n : ℕ) (S : Fin n → ℕ), (∀ i, S i = 2 ∨ S i = 3) → IsReal S →
      (6 : ℤ) - (Finset.univ.filter fun i => S i = 2).card +
          (Finset.univ.filter fun i => S i = 3).card ≤ 5 →
        ∀ (k : ℕ) (P : Fin k → Patch), (∀ j, IsSolution S (P j)) →
          (∀ j j', j ≠ j' → ¬ Same n (P j) (P j')) → k ≤ p.eval n := by
  obtain ⟨p,h⟩ := World.poly_local 60 (11*Polynomial.X+1)
  refine ⟨p,?_⟩
  rintro n S hs ⟨_,M,hm⟩ lim k P sol dist
  let T i := 5 - S i
  have ht (i) : T i = 2 ∨ T i = 3 := by unfold T;have := hs i;omega
  have comp (i) : S i + T i = 5 := by unfold T;have := hs i;omega
  obtain ⟨Q,hq⟩ := realize ht M hm
  choose A ha using fun i => realize hs (P i) (sol i)
  refine h n k (fun i => (A i).Doub Q) (fun i => (A i).glued Q comp)
    (fun i => (A i).ready Q comp hs) ?_
  intro i j g
  by_contra ne
  apply dist i j ne
  apply recover (ha i) (ha j) (Q := Q) (comp := comp)
  · simpa using g
  · have := (A i).pent_count hs
    omega

end
end PatchBound

theorem OMA.solution : type_of% @OMA.S_fullerene_patch_real_boundary_polynomially_many.main := by
  exact PatchBound.answer
