import OMAStatements.S_mo_185866

/-!
# A counterexample to residual finiteness of Out of a direct product

Source: https://mathoverflow.net/questions/185866
See also M. Ferov, arXiv:1504.02559, Question 8.1.
Credit: @Cameron-Lyons

We construct two groups of continuous alternating-group lamps and local
three-cycles. Their isolated sites are dense and rigid enough to recover
the spatial action of any automorphism. Every single side has enough
components of bounded multiplicity to detect outer automorphisms. On the
union of the two sides, however, the available sheets complement each
other. We can exchange either permanent sheet with arbitrarily many
extra sheets, up to corrections on finitely many short cycles. Two
extra shifts must coincide in each finite quotient. The exchanges
then force the two permanent shifts to coincide in that quotient,
although their difference has nonzero orbit crossing on one component.

For background on generation by local three-cycles and the orbit index
see Y. Cornulier, arXiv:2002.09342, Section 3. All facts about these
groups used in the argument are proved here.
-/

/-! ## 1. Local cycles, their normalizer and finite generation from a symbolic coding -/

open Set Filter Function Topology
noncomputable section
namespace Ferov
open scoped Classical
abbrev HA (X : Type) [TopologicalSpace X] := X ≃ₜ X
structure Track (X : Type) [TopologicalSpace X] where
  t : HA X
  col : X → ZMod 5
  cc : Continuous col
  step : ∀ x, col (t x) = col x + 1

namespace Track
variable {X : Type} [TopologicalSpace X] (D : Track X) {U V : Set X}

def cut (U : Set X) : Prop := IsClopen U ∧ ∀ x ∈ U, D.t x ∉ U

def thin (U : Set X) : Prop := IsClopen U ∧ ∃ a, ∀ x ∈ U, D.col x = a

def move (n : ℤ) (U : Set X) : Set X := (D.t ^ (-n)) ⁻¹' U

@[simp] lemma in_move {n : ℤ} {x : X} : x ∈ D.move n U ↔ (D.t ^ (-n)) x ∈ U := Iff.rfl

lemma mc (n : ℤ) (h : IsClopen U) : IsClopen (D.move n U) := h.preimage (Homeomorph.continuous _)

@[simp] lemma tz (m n : ℤ) (x : X) :
    (D.t ^ m) ((D.t ^ n) x) = (D.t ^ (m+n)) x := by
  rw [zpow_add, Homeomorph.mul_apply]

@[simp] lemma tadd (n : ℤ) (x : X) :
    (D.t ^ (n+1)) x = D.t ((D.t ^ n) x) := by
  rw [add_comm, zpow_add, zpow_one, Homeomorph.mul_apply]

lemma colz (n : ℤ) (x : X) :
    D.col ((D.t ^ n) x) = D.col x + (n : ZMod 5) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [D.tadd, D.step, ih]; push_cast; abel
  | pred n ih =>
    rw [show -(n : ℤ) = (-(n : ℤ) - 1) + 1 by omega, D.tadd, D.step] at ih
    apply add_right_cancel (b := (1 : ZMod 5))
    rw [ih]
    push_cast
    abel

lemma thin_cut (h : D.thin U) : D.cut U := by
  obtain ⟨hc, c, a⟩ := h
  refine ⟨hc,fun x hx ht => ?_⟩
  have z := a _ ht
  rw [D.step, a x hx] at z
  have : (1 : ZMod 5) = 0 := add_eq_left.mp z
  exact (by decide : (1 : ZMod 5) ≠ 0) this

lemma thin_move (n : ℤ) (h : D.thin U) : D.thin (D.move n U) := by
  obtain ⟨hc,c,a⟩ := h
  refine ⟨D.mc n hc, c + n, fun x hx => ?_⟩
  have b := a _ (D.in_move.mp hx)
  rw [D.colz, Int.cast_neg] at b
  rw [← b]
  abel

@[simp] lemma mvzero : D.move 0 U = U := by ext; simp

lemma mvmv (m n : ℤ) (U : Set X) : D.move m (D.move n U) = D.move (m+n) U := by
  ext x
  simp only [in_move, tz, neg_add_rev]

def sf (U : Set X) (x : X) : X :=
  if x ∈ U then D.t x else if D.t.symm x ∈ U then D.t.symm x else x

lemma sf_cont (h : IsClopen U) : Continuous (D.sf U) := by
  apply Continuous.if _ D.t.continuous
  · apply Continuous.if _ D.t.symm.continuous continuous_id
    intro x hx
    exact False.elim (by
      change x ∈ frontier (D.t.symm ⁻¹' U) at hx
      simp [(h.preimage D.t.symm.continuous).frontier_eq] at hx)
  · intro x hx
    exact False.elim (by
      change x ∈ frontier U at hx
      simp [h.frontier_eq] at hx)

lemma sf_invol (h : D.cut U) : Involutive (D.sf U) := by
  intro x
  by_cases a : x ∈ U
  · rw [sf, sf, if_pos a, if_neg (h.2 x a), D.t.symm_apply_apply, if_pos a]
  · by_cases b : D.t.symm x ∈ U
    · simp [sf, a, b]
    · simp [sf, a, b]

def sw (U : Set X) : HA X :=
  if h : D.cut U then
    ⟨(D.sf_invol h).toPerm, D.sf_cont h.1, D.sf_cont h.1⟩
  else 1

lemma sw_apply (h : D.cut U) (x : X) : D.sw U x = D.sf U x := by
  rw [sw, dif_pos h]; rfl

lemma sw_left (h : D.cut U) {x : X} (a : x ∈ U) : D.sw U x = D.t x := by
  rw [D.sw_apply h, sf, if_pos a]

lemma sw_right (h : D.cut U) {x : X} (a : x ∈ U) : D.sw U (D.t x) = x := by
  rw [D.sw_apply h, sf, if_neg (h.2 x a), D.t.symm_apply_apply, if_pos a]

lemma sw_off {x : X} (a : x ∉ U) (b : D.t.symm x ∉ U) : D.sw U x = x := by
  by_cases h : D.cut U
  · rw [D.sw_apply h, sf, if_neg a, if_neg b]
  · rw [sw, dif_neg h]; rfl

@[simp] lemma sw_mul (U : Set X) : D.sw U * D.sw U = 1 := by
  by_cases h : D.cut U
  · ext x
    rw [Homeomorph.mul_apply, D.sw_apply h, D.sw_apply h]
    exact D.sf_invol h x
  · simp [sw, h]

@[simp] lemma sw_inv (U : Set X) : (D.sw U)⁻¹ = D.sw U :=
  inv_eq_of_mul_eq_one_right (D.sw_mul U)

def tri (U : Set X) := D.sw U * D.sw (D.move 1 U)
def E : Subgroup (HA X) := Subgroup.closure {g | ∃ U, D.thin U ∧ g = D.tri U}
def F : Subgroup (HA X) := Subgroup.closure (insert D.t {g | ∃ U, D.thin U ∧ g = D.sw U})


lemma tri_mem (h : D.thin U) : D.tri U ∈ D.E :=
  Subgroup.subset_closure ⟨U,h,rfl⟩

lemma sw_mem (h : D.thin U) : D.sw U ∈ D.F :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨U,h,rfl⟩)

lemma t_mem : D.t ∈ D.F := Subgroup.subset_closure (Set.mem_insert _ _)

lemma E_le : D.E ≤ D.F := by
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨U,h,rfl⟩
  exact D.F.mul_mem (D.sw_mem h) (D.sw_mem (D.thin_move 1 h))

@[simp] lemma in_move1 {x : X} : x ∈ D.move 1 U ↔ D.t.symm x ∈ U := by
  rw [in_move, zpow_neg_one]; rfl

lemma move1_mem {x : X} : D.t x ∈ D.move 1 U ↔ x ∈ U := by simp

lemma tri_left (h : D.thin U) {x : X} (a : x ∈ U) : D.tri U x = D.t x := by
  have c := D.thin_cut h
  have b : D.t.symm x ∉ U := fun z => c.2 _ z (by simpa using a)
  have f : D.t.symm (D.t.symm x) ∉ U := by
    intro hc
    have he := h.2.choose_spec x a
    have hi := h.2.choose_spec _ hc
    have t1 := D.step (D.t.symm x)
    have t2 := D.step (D.t.symm (D.t.symm x))
    rw [D.t.apply_symm_apply] at t1 t2
    rw [t1,t2,hi] at he
    revert he
    generalize h.2.choose = w
    exact (by decide : ∀ w : ZMod 5, w+1+1=w → False) _
  rw [tri, Homeomorph.mul_apply, D.sw_off (U := D.move 1 U)
    (by simpa only [in_move1] using b) (by simpa only [in_move1] using f), D.sw_left c a]

lemma tri_mid (h : D.thin U) {x : X} (a : x ∈ U) : D.tri U (D.t x) = D.t (D.t x) := by
  have c := D.thin_cut h
  have b := c.2 _ a
  have f : D.t (D.t x) ∉ U := by
    intro hc
    have hi := h.2.choose_spec _ hc
    rw [D.step, D.step, h.2.choose_spec _ a] at hi
    exact (by decide : ∀ w : ZMod 5, w+1+1=w → False) _ hi
  rw [tri, Homeomorph.mul_apply, D.sw_left (D.thin_cut (D.thin_move 1 h)) (D.move1_mem.mpr a),
    D.sw_off f (by simpa using b)]

lemma tri_last (h : D.thin U) {x : X} (a : x ∈ U) : D.tri U (D.t (D.t x)) = x := by
  rw [tri, Homeomorph.mul_apply, D.sw_right (D.thin_cut (D.thin_move 1 h)) (D.move1_mem.mpr a),
    D.sw_right (D.thin_cut h) a]

lemma tri_off {x : X} (a : x ∉ U) (b : D.t.symm x ∉ U)
    (c : D.t.symm (D.t.symm x) ∉ U) : D.tri U x = x := by
  rw [tri, Homeomorph.mul_apply, D.sw_off (U := D.move 1 U)
    (by simpa only [in_move1] using b) (by simpa only [in_move1] using c), D.sw_off a b]

lemma tri_orbit (_h : D.thin U) (x : X) : D.tri U x ≠ x →
    ∃ y ∈ U, x=y ∨ x=D.t y ∨ x=D.t (D.t y) := by
  intro ne
  by_cases a : x ∈ U
  · exact ⟨x, a, .inl rfl⟩
  by_cases b : D.t.symm x ∈ U
  · exact ⟨_, b, .inr (.inl (D.t.apply_symm_apply _).symm)⟩
  by_cases c : D.t.symm (D.t.symm x) ∈ U
  · exact ⟨_, c, .inr (.inr (by simp))⟩
  exact (ne (D.tri_off a b c)).elim


lemma pair_mem (n : ℕ) (h : D.thin U) : D.sw (D.move n U) * D.sw U ∈ D.E := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := D.E.mul_mem (D.E.inv_mem (D.tri_mem (D.thin_move n h))) ih
    unfold tri at h1
    rw [D.mvmv, mul_inv_rev, sw_inv, sw_inv, mul_assoc, ← mul_assoc (D.sw (D.move n U)),
      sw_mul, one_mul, add_comm 1] at h1
    simpa only [Nat.cast_add, Nat.cast_one] using h1

lemma adjust (h : D.thin U) (j : D.thin V) :
    ∃ e ∈ D.E, ∀ y ∈ U, e y = D.sw V y ∧ e (D.t y) = D.sw V (D.t y) ∧
      e (D.t (D.t y)) = D.sw V (D.t (D.t y)) := by
  let c := h.2.choose
  let k := j.2.choose
  let n := (c+3-k).val
  have cn : (n : ZMod 5) = c+3-k := ZMod.natCast_zmod_val _
  refine ⟨_, D.E.inv_mem (D.pair_mem n j), ?_⟩
  rw [mul_inv_rev, sw_inv, sw_inv]
  have off (x : X) (hx : D.col x = c ∨ D.col x = c+1 ∨ D.col x = c+1+1) :
      D.sw (D.move n V) x = x := by
    have hcol : ∀ z ∈ D.move n V, D.col z = c+3 := by
      intro z hz
      have h1 : D.col ((D.t ^ (-(n : ℤ))) z) = k := j.2.choose_spec _ hz
      rw [D.colz, Int.cast_neg, Int.cast_natCast, cn] at h1
      linear_combination h1
    apply D.sw_off
    · intro hv
      exact (by decide : ∀ a x : ZMod 5, (x = a ∨ x = a+1 ∨ x = a+1+1) → x = a+3 → False)
        c _ hx (hcol x hv)
    · intro hv
      have ht := D.step (D.t.symm x)
      rw [D.t.apply_symm_apply, hcol _ hv] at ht
      exact (by decide : ∀ a x : ZMod 5, (x = a ∨ x = a+1 ∨ x = a+1+1) → x = a+3+1 → False)
        c _ hx ht
  intro y hy
  have yc : D.col y = c := h.2.choose_spec _ hy
  simp only [Homeomorph.mul_apply, off y (.inl yc),
    off (D.t y) (.inr (.inl (by rw [D.step, yc]))),
    off (D.t (D.t y)) (.inr (.inr (by rw [D.step,D.step,yc]))), and_self]

lemma conj_agree {e f g : HA X} (h : ∀ x, g x ≠ x → e x = f x) :
    e * g * e⁻¹ = f * g * f⁻¹ := by
  suffices hc : (f⁻¹ * e) * g = g * (f⁻¹ * e) by
    calc
    _ = f * (f⁻¹ * e * g) * e⁻¹ := by group
    _ = _ := by rw [hc]; group
  have a (x : X) (hx : g x ≠ x) : (f⁻¹ * e) x = x := by
    rw [Homeomorph.mul_apply, h x hx]
    exact f.symm_apply_apply _
  ext x
  rw [Homeomorph.mul_apply, Homeomorph.mul_apply g]
  by_cases hx : g x = x
  · rw [hx]
    by_contra h1
    have h2 := a _ (Ne.symm h1)
    have h3 := (f⁻¹ * e).injective h2
    rw [h3, hx] at h1
    contradiction
  · rw [a x hx, a (g x) (fun h1 => hx (g.injective h1))]

lemma act_gen (h : D.thin U) (j : D.thin V) :
    D.sw V * D.tri U * (D.sw V)⁻¹ ∈ D.E := by
  obtain ⟨e, he, heq⟩ := D.adjust h j
  have h1 : ∀ x, D.tri U x ≠ x → e x = D.sw V x := by
    intro x hn
    obtain ⟨y,hy,rfl|rfl|rfl⟩ := D.tri_orbit h x hn
    · exact (heq _ hy).1
    · exact (heq y hy).2.1
    · exact (heq y hy).2.2
  rw [← conj_agree h1]
  exact D.E.mul_mem (D.E.mul_mem he (D.tri_mem h)) (D.E.inv_mem he)


lemma conjClosure {P : Set (HA X)} {g : HA X}
    (h : ∀ x ∈ P, g * x * g⁻¹ ∈ Subgroup.closure P) :
    ∀ x ∈ Subgroup.closure P, g * x * g⁻¹ ∈ Subgroup.closure P := by
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => simp
  | mul x y _ _ a b =>
    convert (Subgroup.closure P).mul_mem a b using 1
    group
  | inv x _ a =>
    convert (Subgroup.closure P).inv_mem a using 1
    group

lemma sw_norm (j : D.thin V) : D.sw V ∈ Subgroup.normalizer (D.E : Set (HA X)) := by
  have f : ∀ x ∈ D.E, D.sw V * x * (D.sw V)⁻¹ ∈ D.E := by
    apply conjClosure
    rintro x ⟨U,h,rfl⟩
    exact D.act_gen h j
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨f x, fun h => ?_⟩
  have h1 := f _ h
  rw [← mul_assoc, ← mul_assoc, sw_mul, sw_inv, one_mul, mul_assoc, sw_mul, mul_one] at h1
  exact h1

lemma sw_conj (h : D.thin U) : D.t * D.sw U * D.t⁻¹ = D.sw (D.move 1 U) := by
  ext x
  rw [Homeomorph.mul_apply, Homeomorph.mul_apply, Homeomorph.inv_apply,
      D.sw_apply (D.thin_cut h), D.sw_apply (D.thin_cut (D.thin_move 1 h))]
  simp only [sf, in_move1]
  split_ifs <;> simp

lemma tri_conj (h : D.thin U) : D.t * D.tri U * D.t⁻¹ = D.tri (D.move 1 U) := by
  unfold tri
  rw [← D.sw_conj (D.thin_move 1 h), ← D.sw_conj h]
  group

lemma t_norm : D.t ∈ Subgroup.normalizer (D.E : Set (HA X)) := by
  have a : ∀ x ∈ D.E, D.t * x * D.t⁻¹ ∈ D.E := by
    apply conjClosure
    rintro x ⟨U,h,rfl⟩
    rw [D.tri_conj h]
    exact D.tri_mem (D.thin_move 1 h)
  have b : ∀ x ∈ D.E, D.t⁻¹ * x * (D.t⁻¹)⁻¹ ∈ D.E := by
    apply conjClosure
    rintro x ⟨U,h,rfl⟩
    have hw := D.tri_conj (D.thin_move (-1) h)
    rw [mvmv, add_neg_cancel, mvzero] at hw
    rw [← hw, inv_inv]
    rw [show D.t⁻¹ * (D.t * D.tri (D.move (-1) U) * D.t⁻¹) * D.t =
      D.tri (D.move (-1) U) by group]
    exact D.tri_mem (D.thin_move (-1) h)
  exact Subgroup.mem_normalizer_iff.mpr fun x =>
    ⟨a x, fun h => by simpa only [inv_inv, ← mul_assoc, inv_mul_cancel, one_mul,
                                   inv_mul_cancel_right] using b _ h⟩

lemma F_norm : D.F ≤ Subgroup.normalizer (D.E : Set (HA X)) := by
  apply (Subgroup.closure_le _).mpr
  rintro g (rfl | ⟨U,h,rfl⟩)
  · exact D.t_norm
  · exact D.sw_norm h

lemma sw_comm (h : D.thin U) (j : D.thin V) :
    D.sw V * D.sw U * (D.sw V)⁻¹ * (D.sw U)⁻¹ ∈ D.E := by
  obtain ⟨e, he, heq⟩ := D.adjust h j
  have h1 : ∀ x, D.sw U x ≠ x → e x = D.sw V x := by
    intro x hx
    by_cases hu : x ∈ U
    · exact (heq x hu).1
    have hb : D.t.symm x ∈ U := by
      by_contra hn
      exact hx (D.sw_off hu hn)
    simpa using (heq _ hb).2.1
  rw [← conj_agree h1, mul_assoc, mul_assoc]
  exact D.E.mul_mem he ((Subgroup.mem_normalizer_iff.mp (D.sw_norm h) _).mp (D.E.inv_mem he))


lemma thin_inter {c : ZMod 5} (hu : IsClopen U) (hv : IsClopen V)
    (h : ∀ x ∈ U, D.col x = c) : D.thin (U ∩ V) :=
  ⟨hu.inter hv, c, fun x hx => h x hx.1⟩

lemma tower5 (c : ZMod 5) (y : X) :
    ∃ x, D.col x = c ∧ ∃ i : Fin 5, y = (D.t ^ ((i.val : ℤ)-2)) x := by
  have a : ∀ u : ZMod 5, ∃ i : Fin 5, u = ((i.val : ℤ)-2 : ℤ) := by decide
  obtain ⟨i, hi⟩ := a (D.col y - c)
  let k : ℤ := i.val - 2
  refine ⟨(D.t ^ (-k)) y, ?_, i, ?_⟩
  · rw [D.colz, Int.cast_neg, ← show D.col y - c = (k : ZMod 5) from hi]
    abel
  · change y = (D.t ^ k) _
    simp

def pos (b : Bool) (a : Fin 3) (i : Fin 5) : Fin 5 :=
  if b && a.val ≤ i.val && i.val ≤ a.val+2 then
    if i.val = a.val+2 then ⟨a.val,by omega⟩ else i+1
  else i

def pt (x : X) (i : Fin 5) := (D.t ^ ((i.val : ℤ)-2)) x

lemma pt_color (x : X) (i : Fin 5) : D.col (D.pt x i) = D.col x + ((i.val : ℤ)-2 : ℤ) :=
  D.colz _ _

lemma pt_inj {x y : X} {i j : Fin 5} (hc : D.col x = D.col y)
    (a : D.pt x i = D.pt y j) : i = j ∧ x = y := by
  have b := congrArg D.col a
  rw [pt_color, pt_color, hc] at b
  obtain rfl : i = j := (by decide : ∀ i j : Fin 5, (((i.val : ℤ)-2 : ℤ) : ZMod 5) =
      (((j.val : ℤ)-2 : ℤ) : ZMod 5) → i = j) i j (add_left_cancel b)
  exact ⟨rfl, (D.t ^ ((i.val : ℤ)-2)).injective a⟩

def lvl (a : Fin 3) (j : Fin 3) : Fin 5 := ⟨a.val+j.val, by omega⟩

lemma pt0 (x : X) (a : Fin 3) : D.pt x (lvl a 0) = (D.t ^ ((a.val : ℤ)-2)) x := by
  simp [pt, lvl]

lemma pt1 (x : X) (a : Fin 3) : D.pt x (lvl a 1) = D.t (D.pt x (lvl a 0)) := by
  simp only [pt, lvl, Fin.val_one, Fin.val_zero, Nat.cast_add, Nat.cast_zero, Nat.cast_one]
  rw [show (a.val : ℤ)+1-2 = (a.val+0-2)+1 by omega, D.tadd]

lemma pt2 (x : X) (a : Fin 3) : D.pt x (lvl a 2) = D.t (D.t (D.pt x (lvl a 0))) := by
  rw [← D.pt1]
  simp only [pt, lvl, Fin.val_one, Nat.cast_add, Nat.cast_one]
  rw [show (a.val : ℤ)+((2:Fin 3).val:ℤ)-2 = (a.val+1-2)+1 by norm_num; omega, D.tadd]


lemma pt_tri {c : ZMod 5} (hu : IsClopen U) (hc : ∀ y ∈ U, D.col y = c)
    {x : X} (hx : D.col x = c) (a : Fin 3) (i : Fin 5) :
    D.tri (D.move ((a.val : ℤ)-2) U) (D.pt x i) =
    D.pt x (pos (decide (x ∈ U)) a i) := by
  have ht := D.thin_move ((a.val : ℤ)-2) (show D.thin U from ⟨hu,c,hc⟩)
  have hm : D.pt x (lvl a 0) ∈ D.move ((a.val : ℤ)-2) U ↔ x ∈ U := by
    rw [D.pt0, in_move, D.tz]; simp
  by_cases um : x ∈ U ∧ a.val ≤ i.val ∧ i.val ≤ a.val+2
  · have hb := hm.mpr um.1
    simp only [um.1, decide_true]
    have : i = lvl a 0 ∨ i = lvl a 1 ∨ i = lvl a 2 :=
      (by decide : ∀ i : Fin 5, ∀ a : Fin 3, a.val ≤ i.val → i.val ≤ a.val + 2 →
        i = lvl a 0 ∨ i = lvl a 1 ∨ i = lvl a 2) _ _ um.2.1 um.2.2
    rcases this with rfl|rfl|rfl
    · rw [D.tri_left ht hb, (by decide : ∀ a, pos true a (lvl a 0) = lvl a 1) a, D.pt1]
    · rw [D.pt1, D.tri_mid ht hb, (by decide : ∀ a, pos true a (lvl a 1) = lvl a 2) a, D.pt2]
    · rw [D.pt2, D.tri_last ht hb, (by decide : ∀ a, pos true a (lvl a 2) = lvl a 0) a]
  · have he : pos (decide (x ∈ U)) a i = i := by
      simp only [pos, Bool.and_eq_true, decide_eq_true_eq]
      rw [if_neg (by tauto)]
    rw [he]
    by_contra ne
    obtain ⟨y,hy,ey⟩ := D.tri_orbit ht _ ne
    let z := (D.t ^ (-((a.val : ℤ)-2))) y
    have hz : z ∈ U := hy
    have e : y = D.pt z (lvl a 0) := by simp [z, D.pt0]
    rw [e, ← D.pt2, ← D.pt1] at ey
    obtain ⟨j, hj⟩ : ∃ j, D.pt x i = D.pt z (lvl a j) :=
      ey.elim (fun h => ⟨0,h⟩) (fun h => h.elim (fun q => ⟨1,q⟩) (fun q => ⟨2,q⟩))
    obtain ⟨rfl,hxz⟩ := D.pt_inj (hx.trans (hc z hz).symm) hj
    apply um
    exact ⟨hxz.symm ▸ hz, by simp [lvl], by simp [lvl]; omega⟩

theorem trip_inter {c : ZMod 5} (hu : IsClopen U) (hv : IsClopen V)
    (au : ∀ x ∈ U, D.col x = c) (av : ∀ x ∈ V, D.col x = c) :
    D.tri (D.move (-1) (U ∩ V)) = D.tri V * D.tri (D.move (-2) U) *
      D.tri (D.move (-2) U) * D.tri V * D.tri V * D.tri (D.move (-2) U) := by
  ext y
  obtain ⟨x,hx,i,rfl⟩ := D.tower5 c y
  rw [show (D.t ^ ((i.val : ℤ)-2)) x = D.pt x i from rfl]
  have act0 := D.pt_tri hu au hx 0
  have act1 := D.pt_tri (hu.inter hv) (U := U ∩ V) (fun y hy => au y hy.1) hx 1
  have act2 := D.pt_tri hv av hx 2
  change ∀ i, D.tri (D.move (-2) U) (D.pt x i) = D.pt x (pos (decide (x ∈ U)) 0 i) at act0
  change ∀ i, D.tri (D.move (-1) (U ∩ V)) (D.pt x i) =
      D.pt x (pos (@decide (x ∈ U ∩ V) (Classical.propDecidable _)) 1 i) at act1
  change ∀ i, D.tri (D.move 0 V) (D.pt x i) = D.pt x (pos (decide (x ∈ V)) 2 i) at act2
  rw [D.mvzero] at act2
  have ea : @decide (x ∈ U ∩ V) (Classical.propDecidable _) = (decide (x ∈ U) && decide (x ∈ V)) := by simp
  simp only [Homeomorph.mul_apply, act0, act1, act2, ea]
  congr 1
  exact (by decide : ∀ a b i, pos (a && b) 1 i =
    pos b 2 (pos a 0 (pos a 0 (pos b 2 (pos b 2 (pos a 0 i)))))) _ _ _


lemma tri_union {c : ZMod 5} (hu : IsClopen U) (hv : IsClopen V)
    (au : ∀ x ∈ U, D.col x = c) (av : ∀ x ∈ V, D.col x = c) (dis : Disjoint U V) :
    D.tri (U ∪ V) = D.tri U * D.tri V := by
  ext y
  obtain ⟨x,hx,i,rfl⟩ := D.tower5 c y
  rw [show (D.t ^ ((i.val : ℤ)-2)) x = D.pt x i from rfl]
  have act (W : Set X) (hw : IsClopen W) (a : ∀ x ∈ W, D.col x = c) (j : Fin 5) :
      D.tri W (D.pt x j) = D.pt x (pos (decide (x ∈ W)) 2 j) := by
    have e := D.pt_tri hw a hx 2 j
    rw [show (((2 : Fin 3).val : ℤ) - 2) = 0 by decide, mvzero] at e
    exact e
  rw [act _ (hu.union hv) (fun z h => h.elim (au z) (av z)), Homeomorph.mul_apply,
      act _ hv av, act _ hu au]
  have e : @decide (x ∈ U ∪ V) (Classical.propDecidable _) =
      (decide (x ∈ U) || decide (x ∈ V)) := by simp
  rw [e]
  have he : ¬ (decide (x ∈ U) ∧ decide (x ∈ V)) := by
    simp only [decide_eq_true_eq]
    exact fun h => disjoint_left.mp dis h.1 h.2
  exact congrArg (D.pt x) ((by decide : ∀ a b i, ¬ (a = true ∧ b = true) →
    pos (a || b) 2 i = pos a 2 (pos b 2 i)) _ _ _ he)

lemma sw_union (h : D.cut (U ∪ V)) (hu : IsClopen U) (hv : IsClopen V) (dis : Disjoint U V) :
    D.sw (U ∪ V) = D.sw U * D.sw V := by
  have a : D.cut U := ⟨hu,fun x hx z => h.2 x (.inl hx) (.inl z)⟩
  have b : D.cut V := ⟨hv,fun x hx z => h.2 x (.inr hx) (.inr z)⟩
  ext x
  by_cases cx : x ∈ V
  · rw [Homeomorph.mul_apply, D.sw_left h (.inr cx), D.sw_left b cx, D.sw_off]
    · exact fun he => h.2 x (.inr cx) (.inl he)
    · simpa using (show x ∉ U from fun he => disjoint_left.mp dis he cx)
  by_cases bx : D.t.symm x ∈ V
  · rw [Homeomorph.mul_apply, D.sw_apply h, sf, if_neg (by simpa using h.2 _ (Or.inr bx)),
        if_pos (.inr bx), D.sw_apply b, sf, if_neg cx, if_pos bx, D.sw_off]
    · exact fun he => disjoint_left.mp dis he bx
    · exact fun he => h.2 _ (.inl he) (by simpa using (show D.t.symm x ∈ U ∪ V from .inr bx))
  rw [Homeomorph.mul_apply, D.sw_off cx bx, D.sw_apply a, D.sw_apply h]
  simp [sf,cx,bx]

lemma tri_empty : D.tri ∅ = 1 := by ext; exact D.tri_off (by simp) (by simp) (by simp)
lemma sw_empty : D.sw ∅ = 1 := by ext; exact D.sw_off (by simp) (by simp)


lemma patch_fin {ι : Type} {p : Set X → Prop} {s : Set ι} (hs : s.Finite) {A : ι → Set X}
    (hc : ∀ i ∈ s, IsClopen (A i)) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j))
    (e : p ∅) (u : ∀ P Q, P ⊆ ⋃ i ∈ s, A i → Q ⊆ ⋃ i ∈ s, A i →
       IsClopen P → IsClopen Q → Disjoint P Q → p P → p Q → p (P ∪ Q))
    (v : ∀ i ∈ s, p (A i)) : p (⋃ i ∈ s, A i) := by
  induction s,hs using Set.Finite.induction_on with
  | empty => simpa
  | @insert a s ha hs ih =>
    have b (i) (hi : i ∈ s) := mem_insert_of_mem a hi
    have sub : (⋃ i ∈ s, A i) ⊆ ⋃ i ∈ insert a s, A i :=
      iUnion₂_mono' fun i hi => ⟨i, b i hi, Set.Subset.rfl⟩
    have step := ih (fun i h => hc i (b i h))
      (fun i h j k => hd i (b i h) j (b j k))
      (fun P Q r t => u P Q (r.trans sub) (t.trans sub)) (fun i h => v i (b i h))
    rw [biUnion_insert]
    refine u _ _ (by rw [biUnion_insert]; exact subset_union_left) sub
      (hc _ (mem_insert _ _)) (hs.isClopen_biUnion (fun i h => hc i (b i h))) ?_
      (v _ (mem_insert _ _)) step
    rw [disjoint_left]
    intro x hx h
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp h
    exact disjoint_left.mp (hd a (mem_insert _ _) i (b i hi) (by rintro rfl; contradiction)) hx hxi

lemma cut_sw_mem (h : D.cut U) : D.sw U ∈ D.F := by
  let A (i : ZMod 5) := U ∩ D.col ⁻¹' {i}
  have cov : (⋃ i ∈ (univ : Set (ZMod 5)), A i) = U := by ext x; simp [A]
  have ht (i) : D.thin (A i) :=
    ⟨h.1.inter ((isClopen_discrete {i}).preimage D.cc), i, fun _ hx => hx.2⟩
  rw [← cov]
  apply patch_fin (A := A) (p := fun W => D.sw W ∈ D.F) (finite_univ)
  · exact fun i _ => (ht i).1
  · exact fun i _ j _ hij => disjoint_left.mpr fun _ hi hj => hij
      (Eq.trans (show D.col _ = i from hi.2).symm (show D.col _ = j from hj.2))
  · simp [sw_empty]
  · intro P Q a b cp cq d hp hq
    rw [cov] at a b
    have ht := union_subset a b
    rw [D.sw_union ⟨cp.union cq, fun x h1 h2 => h.2 x (ht h1) (ht h2)⟩ cp cq d]
    exact D.F.mul_mem hp hq
  · exact fun i _ => D.sw_mem (ht i)

structure Coding (A : Type) [TopologicalSpace A] where
  sym : X → A
  cs : Continuous sym
  same : ∀ x y, sym x = sym y → D.col x = D.col y
  sep : ∀ x y, (∀ i : ℤ, sym ((D.t ^ i) x) = sym ((D.t ^ i) y)) → x = y

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] (H : D.Coding A)

def win (n : ℕ) (x : X) : Set X :=
  {y | ∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ n → H.sym ((D.t ^ i) y) = H.sym ((D.t ^ i) x)}

lemma win_self (n : ℕ) (x : X) : x ∈ D.win H n x := fun _ _ _ => rfl
lemma win_col {n : ℕ} {x y : X} (h : y ∈ D.win H n x) : D.col y = D.col x :=
  H.same _ _ (by simpa using h 0 (by omega) (by omega))

lemma win_clopen (n : ℕ) (x : X) : IsClopen (D.win H n x) := by
  have e : D.win H n x = ⋂ i ∈ Finset.Icc (-(n:ℤ)) n,
      (H.sym ∘ (D.t ^ i)) ⁻¹' {H.sym ((D.t ^ i) x)} := by
    ext y
    simp [win]
  rw [e]
  exact isClopen_biInter_finset fun _ _ =>
    (isClopen_discrete _).preimage (H.cs.comp (Homeomorph.continuous _))

lemma win_thin (n : ℕ) (x : X) : D.thin (D.win H n x) :=
  ⟨D.win_clopen H n x, D.col x, fun _ => D.win_col H⟩


lemma win_eq {n : ℕ} {x y z : X} (a : z ∈ D.win H n x) (b : z ∈ D.win H n y) :
    D.win H n x = D.win H n y := by
  ext w
  exact ⟨fun h i u v => (h i u v).trans ((a i u v).symm.trans (b i u v)),
    fun h i u v => (h i u v).trans ((b i u v).symm.trans (a i u v))⟩

lemma win_finite [Finite A] (n : ℕ) : (range (D.win H n)).Finite := by
  let I := ↥(Finset.Icc (-(n : ℤ)) n)
  let R (p : I → A) : Set X := {y | ∀ i : I, H.sym ((D.t ^ i.val) y) = p i}
  apply (finite_range R).subset
  rintro _ ⟨x,rfl⟩
  refine ⟨fun i => H.sym ((D.t ^ i.val) x), ?_⟩
  ext y
  exact ⟨fun h i u v => h ⟨i,Finset.mem_Icc.mpr ⟨u,v⟩⟩,
    fun h i => h _ (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2⟩

lemma win_bound [CompactSpace X] (h : IsClopen U) :
    ∃ n : ℕ, ∀ x ∈ U, D.win H n x ⊆ U := by
  let B (n : ℕ) := {p : X × X | p.2 ∉ D.win H n p.1}
  have ho (n : ℕ) : IsOpen (B n) := by
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨x,y⟩ hxy
    refine ⟨D.win H n x ×ˢ (D.win H n x)ᶜ, ?_,
      (D.win_clopen H n x).2.prod (D.win_clopen H n x).compl.2, D.win_self H n x, hxy⟩
    rintro ⟨a,b⟩ ⟨ha,hb⟩ hz
    exact hb (show b ∈ D.win H n x by rw [D.win_eq H ha (D.win_self H n a)]; exact hz)
  have cov : U ×ˢ Uᶜ ⊆ ⋃ n, B n := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_contra! he
    have he' (n : ℕ) : y ∈ D.win H n x := by
      by_contra hn
      exact he (mem_iUnion.mpr ⟨n, hn⟩)
    exact hy ((H.sep y x fun i => he' i.natAbs i (by omega) (by omega)).symm ▸ hx)
  have incl : Monotone B := by
    intro i j hij p h1 h2
    exact h1 (fun k a b => h2 k (by omega) (by omega))
  obtain ⟨n, hn⟩ := (h.1.isCompact.prod h.compl.1.isCompact).elim_directed_cover
    B ho cov incl.directed_le
  exact ⟨n,fun x hx y hy => by
    by_contra hz
    exact hn (a := (x,y)) ⟨hx,hz⟩ hy⟩

lemma win_generate [CompactSpace X] [Finite A] {p : Set X → Prop} (h : IsClopen U)
    (e : p ∅) (u : ∀ P Q, P ⊆ U → Q ⊆ U → IsClopen P → IsClopen Q →
      Disjoint P Q → p P → p Q → p (P ∪ Q))
    (one : ∀ (n : ℕ) (x : X), D.win H (n+1) x ⊆ U → p (D.win H (n+1) x)) : p U := by
  obtain ⟨n,hn⟩ := D.win_bound H h
  let s := D.win H (n+1) '' U
  have fs : s.Finite := (D.win_finite H (n+1)).subset (image_subset_range _ _)
  have ss : ∀ W ∈ s, W ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩ y hy
    exact hn x hx (fun i l r => hy i (by omega) (by omega))
  have eU : (⋃ W ∈ s, id W) = U := by
    apply Subset.antisymm (iUnion₂_subset ss)
    exact fun x hx => mem_iUnion₂.mpr ⟨_, mem_image_of_mem _ hx, D.win_self H (n+1) x⟩
  rw [← eU]
  apply patch_fin (p := p) (A := id) fs
  · rintro _ ⟨x,hx,rfl⟩; exact D.win_clopen H _ x
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
    exact disjoint_left.mpr fun _ a b => ne (D.win_eq H a b)
  · exact e
  · rw [eU]; exact u
  · rintro _ ⟨x,hx,rfl⟩
    exact one n x (ss _ (mem_image_of_mem _ hx))


def cyc (U : Set X) := D.tri (D.move (-1) U)

lemma cyc_mem (hu : D.thin U) : D.cyc U ∈ D.E := D.tri_mem (D.thin_move _ hu)

lemma cyc_inter {S : Subgroup (HA X)} {c : ZMod 5} (hu : IsClopen U)
    (hv : IsClopen V) (au : ∀ x ∈ U, D.col x = c) (av : ∀ x ∈ V, D.col x = c)
    (a : D.cyc (D.move (-1) U) ∈ S) (b : D.cyc (D.move 1 V) ∈ S) : D.cyc (U ∩ V) ∈ S := by
  unfold cyc at *
  rw [D.mvmv, show (-1 : ℤ)+(-1) = -2 by rfl] at a
  rw [D.mvmv, neg_add_cancel, mvzero] at b
  rw [D.trip_inter hu hv au av]
  exact S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem b a) a) b) b) a

lemma win_move (n : ℕ) (x : X) (a : ℤ) (y : X) :
    y ∈ D.move a (D.win H n ((D.t ^ (-a)) x)) ↔
      ∀ i : ℤ, -(n : ℤ)-a ≤ i → i ≤ n-a →
        H.sym ((D.t ^ i) y) = H.sym ((D.t ^ i) x) := by
  constructor
  · intro h i l r
    have hh := D.in_move.mp h (i+a) (by omega) (by omega)
    simpa only [D.tz, add_neg_cancel_right] using hh
  · intro h
    rw [in_move]
    intro i l r
    rw [D.tz, D.tz]
    exact h _ (by omega) (by omega)

lemma cond_win {S : Subgroup (HA X)} (a : ∀ x, D.cyc (D.win H 1 x) ∈ S) (n : ℕ) (x : X) :
    D.cyc (D.win H (n+1) x) ∈ S := by
  induction n generalizing x with
  | zero => exact a x
  | succ n ih =>
    let B (k : ℤ) := D.move k (D.win H (n+1) ((D.t ^ (-k)) x))
    have b (k : ℤ) : IsClopen (B k) := D.mc _ (D.win_clopen H _ _)
    have col (k : ℤ) (y : X) (hy : y ∈ B k) : D.col y = D.col x := by
      have e := D.win_col H (D.in_move.mp hy)
      rw [D.colz, D.colz] at e
      exact add_right_cancel e
    have ew : D.win H (n.succ+1) x = B 1 ∩ B (-1) := by
      ext y
      rw [mem_inter_iff]
      unfold B
      rw [D.win_move, D.win_move]
      exact ⟨fun hx => ⟨fun i l r => hx i (by omega) (by omega),fun i l r => hx i (by omega) (by omega)⟩,
        fun ⟨l,r⟩ i u v => if hi : i ≤ 0 then l i (by omega) (by omega) else r i (by omega) (by omega)⟩
    rw [ew]
    apply D.cyc_inter (b 1) (b (-1)) (col 1) (col (-1))
    · unfold B; rw [mvmv, neg_add_cancel, mvzero]; apply ih
    · unfold B; rw [mvmv, add_neg_cancel, mvzero]; apply ih

lemma genE [CompactSpace X] [Finite A] {S : Subgroup (HA X)}
    (a : ∀ x, D.cyc (D.win H 1 x) ∈ S) : D.E ≤ S := by
  have w {W : Set X} (h : D.thin W) : D.cyc W ∈ S := by
    apply D.win_generate H (p := fun P => D.cyc P ∈ S) h.1
    · simp [cyc, move, tri_empty]
    · intro P Q p q hp hq dis bp bq
      have c1 (R : Set X) (r : R ⊆ W) : ∀ z ∈ D.move (-1) R, D.col z = h.2.choose - 1 := by
        intro z hz
        have hi := h.2.choose_spec _ (r (D.in_move.mp hz))
        rw [D.colz] at hi
        push_cast at hi
        rw [← hi]; abel
      unfold cyc at *
      rw [show D.move (-1) (P ∪ Q) = D.move (-1) P ∪ D.move (-1) Q from rfl]
      rw [D.tri_union (D.mc _ hp) (D.mc _ hq) (c1 _ p) (c1 _ q) (dis.preimage _)]
      exact S.mul_mem bp bq
    · exact fun n x _ => D.cond_win H a n x
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨W,hW,rfl⟩
  have hw := w (D.thin_move 1 hW)
  rwa [cyc, mvmv, neg_add_cancel, mvzero] at hw

lemma E_fg [CompactSpace X] [Finite A] (H : D.Coding A) : D.E.FG := by
  let S := D.cyc '' range (D.win H 1)
  have f : S.Finite := (D.win_finite H 1).image _
  rw [Subgroup.fg_iff]
  refine ⟨S, le_antisymm ((Subgroup.closure_le _).mpr ?_) (D.genE H ?_), f⟩
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact D.cyc_mem (D.win_thin H _ x)
  · intro x
    exact Subgroup.subset_closure ⟨_,⟨x,rfl⟩,rfl⟩


end Track
end Ferov
end

/-! ## 2. Finite-index detection, orbit crossings and the square of a finite cycle -/

open Set Filter Function Topology
noncomputable section
namespace Ferov
open scoped Classical
namespace Track
variable {X : Type} [TopologicalSpace X] (D : Track X) {U V : Set X}


/- Continuous orbit displacements. -/
def piece (f : HA X) : Prop :=
  ∃ k : X → ℤ, Continuous k ∧ ∀ x, f x = (D.t ^ k x) x

lemma piece_inv {f : HA X} (h : D.piece f) : D.piece f⁻¹ := by
  obtain ⟨k,c,e⟩ := h
  refine ⟨fun x => -k (f.symm x), (c.comp f.symm.continuous).neg, fun x => ?_⟩
  apply (D.t ^ k (f.symm x)).injective
  rw [D.tz, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
  exact (e _).symm.trans (f.apply_symm_apply x)

lemma piece_mul {f g : HA X} (h : D.piece f) (j : D.piece g) : D.piece (f*g) := by
  obtain ⟨k,c,e⟩ := h
  obtain ⟨l,d,p⟩ := j
  refine ⟨fun x => k (g x) + l x, (c.comp g.continuous).add d, fun x => ?_⟩
  rw [Homeomorph.mul_apply, e, ← D.tz, ← p]

lemma sw_piece (h : D.cut U) : D.piece (D.sw U) := by
  refine ⟨fun x => if x ∈ U then 1 else if D.t.symm x ∈ U then -1 else 0, ?_, fun x => ?_⟩
  · apply Continuous.if _ continuous_const
    · apply Continuous.if _ continuous_const continuous_const
      intro x hx
      change x ∈ frontier (D.t.symm ⁻¹' U) at hx
      simp [(h.1.preimage D.t.symm.continuous).frontier_eq] at hx
    · intro x hx
      change x ∈ frontier U at hx
      simp [h.1.frontier_eq] at hx
  · rw [D.sw_apply h, sf]
    split_ifs <;> simp_all [Homeomorph.inv_apply]

lemma F_piece {f : HA X} (h : f ∈ D.F) : D.piece f := by
  induction h using Subgroup.closure_induction with
  | mem f hf =>
    rcases hf with rfl | ⟨U,hu,rfl⟩
    · exact ⟨fun _ => 1, continuous_const, by simp⟩
    · exact D.sw_piece (D.thin_cut hu)
  | one => exact ⟨fun _ => 0, continuous_const, by simp⟩
  | mul _ _ _ _ a b => exact D.piece_mul a b
  | inv _ _ a => exact D.piece_inv a

def visit : Prop :=
  ∀ x : X, ∀ A : Set X, IsOpen A → A.Nonempty → ∃ n : ℕ, (D.t ^ n) x ∈ A
def free : Prop := ∀ x : X, Injective fun n : ℤ => (D.t ^ n) x

lemma cover_visit [CompactSpace X] (h : D.visit) (a : IsOpen U) (b : U.Nonempty) :
    ∃ n : ℕ, ∀ x, ∃ i : ℕ, i ≤ n ∧ (D.t ^ i) x ∈ U := by
  let B (n : ℕ) := ⋃ i ≤ n, (D.t ^ i) ⁻¹' U
  have i : Monotone B := fun _ _ le => iUnion₂_mono' fun j hj => ⟨j, hj.trans le, Subset.rfl⟩
  have o (n) : IsOpen (B n) := isOpen_iUnion fun j => isOpen_iUnion fun _ =>
    a.preimage (Homeomorph.continuous _)
  have c : univ ⊆ ⋃ n, B n := by
    intro x _
    obtain ⟨n, hn⟩ := h x _ a b
    exact mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨n, le_rfl, hn⟩⟩
  obtain ⟨n,hn⟩ := isCompact_univ.elim_directed_cover B o c i.directed_le
  refine ⟨n,fun x => ?_⟩
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hn (mem_univ x))
  exact ⟨i,hi,hi'⟩


/- A parallel pass of adjacent transpositions removes the right endpoints of
   all runs of the top displacement. -/
lemma pass {f : HA X} {k : X → ℤ} {l m : ℤ} (c : Continuous k)
    (e : ∀ x, f x = (D.t ^ k x) x) (b : ∀ x, l ≤ k x ∧ k x ≤ m) :
    ∃ (g : HA X) (j : X → ℤ), (g ∈ D.F → f ∈ D.F) ∧ Continuous j ∧
       (∀ x, g x = (D.t ^ j x) x) ∧ (∀ x, l ≤ j x ∧ j x ≤ m) ∧
       (∀ x, j x = m → k x = m ∧ k (D.t x) = m) := by
  let S := {x | k x = m}
  let A := S ∩ (D.t ⁻¹' S)ᶜ
  have hc : IsClopen S := (isClopen_discrete {m}).preimage c
  have ha : D.cut A := ⟨hc.inter (hc.preimage D.t.continuous).compl, fun _ h p => h.2 p.1⟩
  have gap (x) (h : x ∈ A) : k (D.t x) ≤ m-2 := by
    obtain ⟨u,v⟩ : k x = m ∧ k (D.t x) ≠ m := h
    have w := (b (D.t x)).2
    have n : k (D.t x) + 1 ≠ m := by
      intro he
      have eq : f (D.t x) = f x := by
        rw [e, e, u, ← he, zpow_add, zpow_one, Homeomorph.mul_apply]
      exact v ((congrArg k (f.injective eq)).trans u)
    omega
  let s := D.sw A
  let j := fun x => if x ∈ A then k (D.t x)+1 else
      if D.t.symm x ∈ A then k (D.t.symm x)-1 else k x
  refine ⟨f*s,j,?_,?_,?_,?_⟩
  · intro h
    simpa [s, mul_assoc] using D.F.mul_mem h (D.cut_sw_mem ha)
  · apply Continuous.if _ ((c.comp D.t.continuous).add continuous_const)
    · apply Continuous.if _ ((c.comp D.t.symm.continuous).sub continuous_const) c
      intro x hx
      change x ∈ frontier (D.t.symm ⁻¹' A) at hx
      simp [(ha.1.preimage D.t.symm.continuous).frontier_eq] at hx
    · intro x hx
      change x ∈ frontier A at hx
      simp [ha.1.frontier_eq] at hx
  · intro x
    dsimp only [s,j]
    rw [Homeomorph.mul_apply, D.sw_apply ha, sf, e]
    split_ifs
    · rw [zpow_add, zpow_one, Homeomorph.mul_apply]
    · rw [zpow_sub, zpow_one, Homeomorph.mul_apply, Homeomorph.inv_apply]
    · rfl
  · suffices ∀ x, (l ≤ j x ∧ j x ≤ m) ∧ (j x = m → k x = m ∧ k (D.t x) = m) from
      ⟨fun x => (this x).1, fun x => (this x).2⟩
    intro x
    dsimp only [j]
    split_ifs with h h'
    · have := gap x h
      have := (b (D.t x)).1
      omega
    · have u : k (D.t.symm x) = m := h'.1
      have := gap _ h'
      rw [D.t.apply_symm_apply] at this
      have := (b x).1
      omega
    · exact ⟨b x, fun p => ⟨p, by by_contra n; exact h ⟨p,n⟩⟩⟩


lemma passes {f : HA X} {k : X → ℤ} {l m : ℤ} (c : Continuous k)
    (e : ∀ x, f x = (D.t ^ k x) x) (b : ∀ x, l ≤ k x ∧ k x ≤ m) (n : ℕ) :
    ∃ (g : HA X) (j : X → ℤ), (g ∈ D.F → f ∈ D.F) ∧ Continuous j ∧
       (∀ x, g x = (D.t ^ j x) x) ∧ (∀ x, l ≤ j x ∧ j x ≤ m) ∧
       (∀ x, j x = m → ∀ i : ℕ, i ≤ n → k ((D.t ^ i) x) = m) := by
  induction n with
  | zero =>
    exact ⟨f,k,id,c,e,b,fun x hx i hi => by obtain rfl := Nat.eq_zero_of_le_zero hi; simpa⟩
  | succ n ih =>
    obtain ⟨g,j,h,d,r,s,p⟩ := ih
    obtain ⟨u,v,a,o,q,w,z⟩ := D.pass d r s
    refine ⟨u,v,h ∘ a,o,q,w,fun x hx i hi => ?_⟩
    cases i with
    | zero => exact p x (z x hx).1 _ (by omega)
    | succ i =>
      rw [pow_succ, Homeomorph.mul_apply]
      exact p (D.t x) (z x hx).2 _ (by omega)

lemma sort [CompactSpace X] (h : D.visit) {f : HA X} {k : X → ℤ} {l m : ℤ} (c : Continuous k)
    (e : ∀ x, f x = (D.t ^ k x) x) (b : ∀ x, l ≤ k x ∧ k x ≤ m)
    (n : ℕ) (w : m - l ≤ n) : f ∈ D.F := by
  induction n generalizing f k m with
  | zero =>
    have eq : f = D.t ^ m := by
      ext x
      rw [e, show k x = m from by have := b x; omega]
    exact eq.symm ▸ D.F.zpow_mem D.t_mem _
  | succ n ih =>
    by_cases hc : ∀ x, k x = m
    · have eq : f = D.t ^ m := by ext x; rw [e, hc]
      exact eq.symm ▸ D.F.zpow_mem D.t_mem _
    push Not at hc
    have ho : IsOpen {x | k x ≠ m} := (isOpen_discrete {m}ᶜ).preimage c
    obtain ⟨p,hp⟩ := D.cover_visit h ho hc
    obtain ⟨g,j,a,d,q,r,s⟩ := D.passes c e b p
    apply a
    refine ih (m := m-1) d q (fun x => ?_) (by omega)
    obtain ⟨i,hi,ni⟩ := hp x
    have nm : j x ≠ m := fun hj => ni (s x hj i hi)
    have := r x
    omega

lemma int_bound [CompactSpace X] {k : X → ℤ} (c : Continuous k) :
    ∃ m : ℤ, 0 ≤ m ∧ ∀ x, -m ≤ k x ∧ k x ≤ m := by
  obtain ⟨m,hm⟩ := (isCompact_range c).finite_of_discrete.bddAbove
  obtain ⟨l,hl⟩ := (isCompact_range c).finite_of_discrete.bddBelow
  refine ⟨max 0 (max m (-l)),by omega,fun x => ?_⟩
  have := hm (mem_range_self x)
  have := hl (mem_range_self x)
  omega

lemma piece_F [CompactSpace X] (h : D.visit) {f : HA X} (p : D.piece f) : f ∈ D.F := by
  obtain ⟨k,c,e⟩ := p
  obtain ⟨m,_,b⟩ := int_bound c
  exact D.sort h c e b (m- -m).toNat (by omega)


def N := Subgroup.normalizer (D.E : Set (HA X))
lemma nE {h : HA X} (a : h ∈ D.N) {f : HA X} (b : f ∈ D.E) :
    h * f * h⁻¹ ∈ D.E := (Subgroup.mem_normalizer_iff.mp a f).mp b

lemma disc_eval {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B]
    {k : A → X → B} {a : X → A} (c : ∀ i, Continuous (k i)) (d : Continuous a) :
    Continuous (fun x => k (a x) x) :=
  (show Continuous (fun p : A × X => k p.1 p.2) from
    continuous_prod_of_discrete_left.mpr c).comp (d.prodMk continuous_id)

lemma N_t {h : HA X} (a : h ∈ D.N) : D.piece (h * D.t * h⁻¹) := by
  let A (i : ZMod 5) := D.col ⁻¹' {i}
  have b (i) : D.thin (A i) :=
    ⟨(isClopen_discrete {i}).preimage D.cc, i, fun _ j => j⟩
  choose k c e using fun i => D.F_piece (D.E_le (D.nE a (D.tri_mem (b i))))
  refine ⟨fun x => k (D.col (h.symm x)) x,?_,fun x => ?_⟩
  · exact disc_eval c (D.cc.comp h.symm.continuous)
  · rw [← e]
    simp only [Homeomorph.mul_apply,Homeomorph.inv_apply]
    rw [D.tri_left (b _) (show h.symm x ∈ A (D.col (h.symm x)) from rfl)]

lemma cocycle {h : HA X} (a : h ∈ D.N) (n : ℤ) :
    ∃ k : X → ℤ, Continuous k ∧ ∀ x, h ((D.t ^ n) x) = (D.t ^ k x) (h x) := by
  have w : D.piece (h * D.t ^ n * h⁻¹) := by
    induction n using Int.induction_on with
    | zero =>
      simp only [zpow_zero, mul_one, mul_inv_cancel]
      exact ⟨fun _ => 0,continuous_const,by simp⟩
    | succ n ih =>
      convert D.piece_mul ih (D.N_t a) using 1
      group
    | pred n ih =>
      convert D.piece_mul ih (D.piece_inv (D.N_t a)) using 1
      group
  obtain ⟨k,c,e⟩ := w
  exact ⟨k ∘ h, c.comp h.continuous, fun x => by simpa using e (h x)⟩


end Track

/- The order and the crossing count of a permutation of a line. -/
namespace Line
abbrev P := Equiv.Perm ℤ
def slow (p : P) : Prop :=
  ∃ C : ℤ, 0 ≤ C ∧ ∀ n, -C ≤ p (n+1) - p n ∧ p (n+1) - p n ≤ C

lemma lip (p : P) {C : ℤ} (h : ∀ n, -C ≤ p (n+1) - p n ∧ p (n+1) - p n ≤ C)
    (i j : ℤ) (le : i ≤ j) : p i - C * (j-i) ≤ p j ∧ p j ≤ p i + C * (j-i) := by
  induction j, le using Int.leInduction with
  | base => simp
  | succ n _ ih =>
    rw [show n+1-i=n-i+1 by omega,mul_add,mul_one]
    have := h n
    omega

def ordered (p : P) (K : ℤ) : Prop := ∀ i j, i + K ≤ j → p i < p j

lemma orient (p : P) (a : slow p) (b : slow p.symm) :
    ∃ K : ℤ, 0 < K ∧ (ordered p K ∨ ordered (Equiv.neg ℤ * p) K) := by
  obtain ⟨C,c,h⟩ := a
  obtain ⟨B,b,j⟩ := b
  let K := B * (2*C) + 1
  have kp : 0 < K := by have := mul_nonneg b (show 0 ≤ 2*C by omega); unfold K; omega
  have far (u v : ℤ) (s : u + K ≤ v) :
      p u + 2*C < p v ∨ p v + 2*C < p u := by
    by_contra! t
    rcases le_total (p u) (p v) with l|l
    · have r := lip _ j _ _ l
      simp only [Equiv.symm_apply_apply] at r
      have := mul_le_mul_of_nonneg_left (show p v - p u ≤ 2*C by omega) b
      unfold K at s
      omega
    · have r := lip _ j _ _ l
      simp only [Equiv.symm_apply_apply] at r
      have := mul_le_mul_of_nonneg_left (show p u - p v ≤ 2*C by omega) b
      unfold K at s
      omega
  have diag (n : ℤ) : p n < p (n+K) ↔ p 0 < p K := by
    induction n using Int.inductionOn' (b := 0) with
    | zero => simp
    | succ i _ ih =>
      rw [show i+1+K=i+K+1 by omega]
      have := far i (i+K) le_rfl
      have := h i
      have := h (i+K)
      omega
    | pred i _ ih =>
      have u := h (i-1)
      have v := h (i-1+K)
      rw [sub_add_cancel] at u
      rw [show i-1+K+1=i+K by omega] at v
      have := far i (i+K) le_rfl
      omega
  have all (i j : ℤ) (s : i + K ≤ j) : p i < p j ↔ p 0 < p K := by
    induction j, s using Int.leInduction with
    | base => exact diag i
    | succ j l ih =>
      have := far i j l
      have := h j
      omega
  refine ⟨K,kp,?_⟩
  by_cases hp : p 0 < p K
  · exact Or.inl fun i j s => (all i j s).mpr hp
  · right
    intro i j s
    have := far i j s
    have := mt (all i j s).mp hp
    change -p i < -p j
    omega


def flag (n i : ℤ) : ℤ := if n ≤ i then 1 else 0
def diff (p : P) (n m i : ℤ) := flag n i - flag m (p i)
def flow (p : P) (n m : ℤ) := ∑ᶠ i, diff p n m i

lemma sum_fin {p : P} {K : ℤ} (a : ordered p K) (n m : ℤ) : HasFiniteSupport (diff p n m) := by
  refine (finite_Icc (min n (p.symm m - K)) (max n (p.symm m + K))).subset fun i hi => ?_
  change diff p n m i ≠ 0 at hi
  by_contra t
  apply hi
  rw [mem_Icc] at t
  rcases lt_or_ge i n with l|l
  · have u := a i (p.symm m) (by omega)
    rw [Equiv.apply_symm_apply] at u
    simp [diff, flag, not_le.mpr l, not_le.mpr u]
  · have u := a (p.symm m) i (by omega)
    rw [Equiv.apply_symm_apply] at u
    simp [diff, flag, l, u.le]

lemma flow_mul {p q : P} {n m l : ℤ}
    (u : HasFiniteSupport (diff p n m)) (v : HasFiniteSupport (diff q m l)) :
    flow (q*p) n l = flow p n m + flow q m l := by
  have hv : HasFiniteSupport (diff q m l ∘ p) := by
    rw [HasFiniteSupport,support_comp_eq_preimage]
    exact Set.Finite.preimage p.injective.injOn v
  have e : ∀ i, diff (q*p) n l i = diff p n m i + (diff q m l ∘ p) i := by
    intro i
    simp only [diff,Equiv.Perm.mul_apply,comp_apply]
    abel
  unfold flow
  simp_rw [e]
  rw [finsum_add_distrib u hv]
  exact congrArg _ (finsum_comp_equiv p (f := diff q m l))

lemma fin_one (n m) : HasFiniteSupport (diff 1 n m) :=
  sum_fin (K := 1) (fun i j h => show i < j by omega) n m

lemma flow_one (n m) : flow 1 n m = m - n := by
  have succ (i) : flow 1 n (i+1) = flow 1 n i + 1 := by
    have u := flow_mul (fin_one n i) (fin_one i (i+1))
    rw [mul_one] at u
    rw [u]
    congr 1
    unfold flow
    rw [finsum_eq_single _ i]
    · simp [diff,flag]
    · intro j ne
      simp only [diff,flag,Equiv.Perm.one_apply]
      split_ifs <;> omega
  induction m using Int.inductionOn' (b := n) with
  | zero => simp [flow,diff]
  | succ i _ ih => rw [succ,ih]; omega
  | pred i _ ih =>
    have := succ (i-1)
    rw [sub_add_cancel] at this
    omega

lemma flow_change {p : P} {K : ℤ} (a : ordered p K) (n m : ℤ) :
    flow p n m = flow p 0 0 + m - n := by
  have u := flow_mul (fin_one n 0) (sum_fin a 0 0)
  have v := flow_mul (sum_fin a n 0) (fin_one 0 m)
  rw [mul_one,flow_one] at u
  rw [one_mul,flow_one,u] at v
  omega


lemma sign (p : P) (a : slow p) (b : slow p.symm) :
    ∃ (r : P) (s K : ℤ), s * s = 1 ∧ (∀ n, r n = s * p n) ∧ ordered r K := by
  obtain ⟨K,_,l|l⟩ := orient p a b
  · exact ⟨p,1,K,by simp, fun _ => (one_mul _).symm,l⟩
  · exact ⟨Equiv.neg ℤ * p,-1,K,by simp, fun n => by simp,l⟩

lemma flow_local {p : P} {K : ℤ} (a : ordered p K) (n : ℤ) :
    flow p n (p n) =
      ∑ i ∈ Finset.Icc (-K) K, (flag 0 i - flag 0 (p (n+i) - p n)) := by
  unfold flow
  rw [← finsum_comp_equiv (Equiv.addLeft n) (f := diff p n (p n))]
  change ∑ᶠ i, diff p n (p n) (n+i) = _
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc (-K) K)]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [diff,flag]
    split_ifs <;> omega
  · intro i hi
    change diff p n (p n) (n+i) ≠ 0 at hi
    rw [Finset.mem_coe,Finset.mem_Icc]
    by_contra t
    apply hi
    simp only [diff,flag]
    have u : n+i+K ≤ n ∨ n+K ≤ n+i := by omega
    rcases u with u|u
    · have := a _ _ u
      have : i < 0 := by
        by_contra hn
        have := a n (n+i) (by omega)
        omega
      split_ifs <;> omega
    · have := a _ _ u
      have : 0 < i := by
        by_contra hn
        have := a (n+i) n (by omega)
        omega
      split_ifs <;> omega

end Line
namespace Track
variable {X : Type} [TopologicalSpace X] (D : Track X) {U V : Set X}

lemma along (h : HA X) (a : h ∈ D.N) (w : X) :
    ∃ p : ℤ → ℤ, ∀ n, h ((D.t ^ n) w) = (D.t ^ p n) (h w) := by
  choose k _ e using D.cocycle a
  exact ⟨fun n => k n w,fun n => e n w⟩

lemma onLine (f : D.free) {h : HA X} (a : h ∈ D.N) (w : X) :
    ∃ p : Line.P, ∀ n : ℤ, h ((D.t ^ n) w) = (D.t ^ p n) (h w) := by
  obtain ⟨p,u⟩ := D.along h a w
  obtain ⟨q,v⟩ := D.along h⁻¹ (D.N.inv_mem a) (h w)
  simp only [Homeomorph.inv_apply, Homeomorph.symm_apply_apply] at v
  refine ⟨⟨p,q,fun i => f w ?_,fun i => f (h w) ?_⟩,u⟩
  · dsimp only
    rw [← v,← u,h.symm_apply_apply]
  · dsimp only
    rw [← u,← v,h.apply_symm_apply]


lemma line_delta (f : D.free) {h : HA X} {w : X} {p : Line.P}
    (u : ∀ n : ℤ, h ((D.t ^ n) w) = (D.t ^ p n) (h w)) (i : ℤ) {k : X → ℤ}
    (e : ∀ x, h ((D.t ^ i) x) = (D.t ^ k x) (h x)) (n : ℤ) :
    p (n+i) - p n = k ((D.t ^ n) w) := by
  rw [sub_eq_iff_eq_add]
  apply f (h w)
  dsimp only
  rw [← u,← D.tz _ (p n),← u,← e,D.tz,add_comm n]

lemma line_slow [CompactSpace X] (f : D.free) {h : HA X} (a : h ∈ D.N) {w : X} {p : Line.P}
    (u : ∀ n : ℤ, h ((D.t ^ n) w) = (D.t ^ p n) (h w)) : Line.slow p := by
  obtain ⟨k,c,e⟩ := D.cocycle a 1
  obtain ⟨C,Cp,b⟩ := int_bound c
  exact ⟨C,Cp,fun n => by rw [D.line_delta f u 1 e]; exact b _⟩

lemma correction [CompactSpace X] (f : D.free) {h : HA X} (a : h ∈ D.N) (w : X) :
    ∃ (s : ℤ) (l : X → ℤ), s*s = 1 ∧ Continuous l ∧ ∀ n : ℤ,
      (D.t ^ l ((D.t ^ n) w)) (h ((D.t ^ n) w)) =
      (D.t ^ (s*n)) ((D.t ^ l w) (h w)) := by
  obtain ⟨p,u⟩ := D.onLine f a w
  have v (n : ℤ) : h⁻¹ ((D.t ^ p (p.symm n)) (h w)) = (D.t ^ p.symm n) w := by
    rw [← u,Homeomorph.inv_apply,h.symm_apply_apply]
  simp only [Equiv.apply_symm_apply] at v
  have d : Line.slow p.symm := by
    apply D.line_slow f (D.N.inv_mem a) (w := h w)
    simpa only [Homeomorph.inv_apply,h.symm_apply_apply] using v
  obtain ⟨r,s,K,sq,rp,o⟩ := Line.sign p (D.line_slow f a u) d
  choose k c e using D.cocycle a
  let b := fun x => ∑ i ∈ Finset.Icc (-K) K,
    (Line.flag 0 i - Line.flag 0 (s * k i x))
  have bc : Continuous b := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.sub ((show Continuous (Line.flag 0) from continuous_of_discreteTopology).comp
      (continuous_const.mul (c i)))
  have w1 (n : ℤ) : b ((D.t ^ n) w) = Line.flow r 0 0 + s * p n - n := by
    rw [← rp,← Line.flow_change o,Line.flow_local o]
    apply Finset.sum_congr rfl
    intro i _
    rw [rp,rp,← mul_sub,D.line_delta f u i (e i)]
  have z : p 0 = 0 := f (h w) (by simpa using (u 0).symm)
  have w0 : b w = Line.flow r 0 0 := by simpa [z] using w1 0
  refine ⟨s,fun x => -(s * b x),sq,(continuous_const.mul bc).neg,fun n => ?_⟩
  dsimp only
  rw [u, D.tz, D.tz, w1, w0]
  apply congrArg (fun i : ℤ => (D.t ^ i) (h w))
  linear_combination -p n * sq


lemma dense_orbit (v : D.visit) (x : X) : DenseRange fun n : ℤ => (D.t ^ n) x := by
  intro y
  rw [mem_closure_iff]
  intro U u hu
  obtain ⟨i,hi⟩ := v x U u ⟨y,hu⟩
  exact ⟨_,hi, (i : ℤ),by simp⟩

def signed (u : HA X) (s : ℤ) : Prop :=
  s*s = 1 ∧ ∀ x (n : ℤ), u ((D.t ^ n) x) = (D.t ^ (s*n)) (u x)

def rigid : Prop := ∀ u : HA X, (∀ x, u (D.t x) = D.t (u x)) → ∃ n : ℤ, u = D.t ^ n

lemma straight [CompactSpace X] [T2Space X] (v : D.visit) (f : D.free) {h : HA X} (a : h ∈ D.N)
    (w : X) : ∃ (s : ℤ) (u : HA X), D.signed u s ∧ u * h⁻¹ ∈ D.F := by
  obtain ⟨s,l,sq,c,e⟩ := D.correction f a w
  let g : X → X := fun x => (D.t ^ l x) (h x)
  have gc : Continuous g := disc_eval (k := fun (n : ℤ) x => (D.t ^ n) (h x))
    (fun i => (Homeomorph.continuous _).comp h.continuous) c
  have rel (x) (n : ℤ) : g ((D.t ^ n) x) = (D.t ^ (s*n)) (g x) := by
    apply congrFun ((D.dense_orbit v w).equalizer (gc.comp (D.t ^ n).continuous)
      ((D.t ^ (s*n)).continuous.comp gc) ?_) x
    ext i
    simp only [comp_apply,D.tz]
    change g ((D.t ^ (n+i)) w) = (D.t ^ (s*n)) (g ((D.t ^ i) w))
    dsimp only [g]
    rw [e,e]
    simp only [D.tz,mul_add,add_assoc]
  have gi : Injective g := by
    intro x y he
    have d : h x = (D.t ^ (-(l x) + l y)) (h y) := by
      rw [← D.tz]
      change _ = (D.t ^ (-l x)) (g y)
      rw [← he]
      simp [g]
    obtain ⟨k,_,r⟩ := D.cocycle (D.N.inv_mem a) (-(l x) + l y)
    have u := r (h y)
    rw [← d,Homeomorph.inv_apply,Homeomorph.inv_apply, h.symm_apply_apply, h.symm_apply_apply] at u
    rw [u,rel] at he
    have z : s * k (h y) = 0 := f (g y) (by simpa using he)
    have zz : k (h y) = 0 := by
      simpa only [← mul_assoc,sq,one_mul,mul_zero] using congrArg (s * ·) z
    simpa [zz] using u
  have gs : Surjective g := by
    intro y
    obtain ⟨x,rfl⟩ := h.surjective y
    refine ⟨(D.t ^ (s * -l x)) x, ?_⟩
    rw [rel,← mul_assoc,sq,one_mul]
    simp [g]
  let u : HA X := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨gi,gs⟩) gc
  refine ⟨s,u,⟨sq,rel⟩,D.piece_F v ⟨l ∘ h.symm,c.comp h.symm.continuous,fun x => ?_⟩⟩
  change (D.t ^ l (h.symm x)) (h (h.symm x)) = _
  rw [h.apply_symm_apply]
  rfl

lemma same_sign (r : D.rigid) {s : ℤ} {u v : HA X} (a : D.signed u s)
    (b : D.signed v s) : u * v⁻¹ ∈ D.F := by
  have c (x) : v.symm (D.t x) = (D.t ^ s) (v.symm x) := by
    apply v.injective
    rw [b.2,b.1,zpow_one,v.apply_symm_apply,v.apply_symm_apply]
  have d (x) : (u * v⁻¹) (D.t x) = D.t ((u * v⁻¹) x) := by
    simp only [Homeomorph.mul_apply,Homeomorph.inv_apply,c,a.2,a.1,zpow_one]
  obtain ⟨n,e⟩ := r _ d
  rw [e]
  exact D.F.zpow_mem D.t_mem n


end Track

lemma finite_labels {G A : Type} [Group G] [Finite A] (H : Subgroup G) (label : G → A)
    (h : ∀ x y, label x = label y → x⁻¹ * y ∈ H) : H.FiniteIndex := by
  have u (q : G ⧸ H) : ∃ x : G, (x : G ⧸ H) = q := QuotientGroup.mk_surjective q
  choose r e using u
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  refine Finite.of_injective (label ∘ r) (fun i j he => ?_)
  exact (e i).symm.trans ((QuotientGroup.eq.mpr (h _ _ he)).trans (e j))

namespace Track
variable {X : Type} [TopologicalSpace X] (D : Track X) {U V : Set X}

lemma F_index [CompactSpace X] [T2Space X] (w : X) (v : D.visit) (f : D.free) (r : D.rigid) :
    (D.F.subgroupOf D.N).FiniteIndex := by
  choose s u h g using fun x : D.N => D.straight v f (D.N.inv_mem x.property) w
  have sq (x : D.N) : s x = 1 ∨ s x = -1 := by
    have hp : (s x-1)*(s x+1) = 0 := by nlinarith [(h x).1]
    rcases mul_eq_zero.mp hp with e|e <;> omega
  apply finite_labels _ (fun x => decide (s x = 1))
  intro x y e
  have a : s x = s y := by
    have : s x = 1 ↔ s y = 1 := by simpa using e
    have := sq x
    have := sq y
    omega
  have z := D.same_sign r (h x) (by rw [a]; exact h y : D.signed (u y) (s x))
  have j := D.F.mul_mem (D.F.inv_mem (g x)) (D.F.mul_mem z (g y))
  rw [Subgroup.mem_subgroupOf]
  simpa [mul_assoc] using j


/- A translation of a free orbit has nonzero crossing number unless it is
   trivial, while every generator of E has crossing number zero. -/
lemma enumerateF [CompactSpace X] (w : X) (r : D.free) {g : HA X} (a : g ∈ D.F) :
    ∃ p : Line.P, (∀ n : ℤ, g ((D.t ^ n) w) = (D.t ^ p n) w) ∧
      HasFiniteSupport (Line.diff p 0 0) := by
  obtain ⟨k,c,e⟩ := D.F_piece a
  let j := fun n : ℤ => k ((D.t ^ n) w) + n
  have u (n : ℤ) : g ((D.t ^ n) w) = (D.t ^ j n) w := by rw [e,D.tz]
  have bij : Bijective j := by
    constructor
    · intro m n h
      apply r w
      apply g.injective
      dsimp only
      rw [u,u,h]
    · obtain ⟨l,_,v⟩ := D.F_piece (D.F.inv_mem a)
      intro n
      refine ⟨l ((D.t ^ n) w) + n,r w ?_⟩
      dsimp only
      rw [← u,← D.tz,← v,Homeomorph.inv_apply,g.apply_symm_apply]
  refine ⟨Equiv.ofBijective j bij,u,?_⟩
  obtain ⟨m,_,b⟩ := int_bound c
  apply (finite_Icc (-m) m).subset
  intro n hn
  change Line.flag 0 n - Line.flag 0 (j n) ≠ 0 at hn
  have := b ((D.t ^ n) w)
  by_contra ht
  apply hn
  rw [mem_Icc] at ht
  unfold j Line.flag
  split_ifs <;> omega

lemma index_exists [CompactSpace X] (w : X) (r : D.free) :
    ∃ I : HA X → ℤ, (∀ f ∈ D.F, ∀ g ∈ D.F, I (f*g) = I f + I g) ∧
      (∀ n : ℤ, I (D.t ^ n) = -n) := by
  choose p u v using fun f : HA X => fun a : f ∈ D.F => D.enumerateF w r a
  let I := fun f : HA X => if h : f ∈ D.F then Line.flow (p f h) 0 0 else 0
  have rt (f) (h : f ∈ D.F) : I f = Line.flow (p f h) 0 0 := dif_pos h
  refine ⟨I,fun f hf g hg => ?_,fun n => ?_⟩
  · have e : p (f*g) (D.F.mul_mem hf hg) = p f hf * p g hg := by
      ext i
      apply r w
      dsimp only
      rw [← u,Homeomorph.mul_apply,u g hg,u f hf,Equiv.Perm.mul_apply]
    rw [rt _ (D.F.mul_mem hf hg),rt f hf,rt g hg,e,Line.flow_mul (v g hg) (v f hf),add_comm]
  · have a := D.F.zpow_mem D.t_mem n
    have e (i) : p (D.t ^ n) a i = n + i := by
      apply r w
      dsimp only
      rw [← u,D.tz]
    rw [rt _ a, show -n = -n - 0 by omega,← Line.flow_one]
    apply finsum_congr
    intro i
    simp only [Line.diff,Equiv.Perm.one_apply,e,Line.flag]
    split_ifs <;> omega

lemma index_E {I : HA X → ℤ} (m : ∀ f ∈ D.F, ∀ g ∈ D.F, I (f*g) = I f + I g)
    (t : ∀ n : ℤ, I (D.t ^ n) = -n) : ∀ f ∈ D.E, I f = 0 := by
  have i : I 1 = 0 := by simpa using t 0
  have s (U) (h : D.thin U) : I (D.sw U) = 0 := by
    have v := m _ (D.sw_mem h) _ (D.sw_mem h)
    rw [sw_mul,i] at v
    omega
  have z : ∀ f ∈ D.E, I f = 0 := by
    intro f hf
    induction hf using Subgroup.closure_induction with
    | mem f hf =>
      obtain ⟨U,h,rfl⟩ := hf
      rw [tri,m _ (D.sw_mem h) _ (D.sw_mem (D.thin_move _ h)),s U h,s _ (D.thin_move _ h),add_zero]
    | one => exact i
    | mul f g a b p q => rw [m _ (D.E_le a) _ (D.E_le b),p,q,add_zero]
    | inv f a p =>
      have u := m _ (D.E_le a) _ (D.F.inv_mem (D.E_le a))
      rw [mul_inv_cancel,i,p,zero_add] at u
      exact u.symm
  exact z

theorem infinite_shift [CompactSpace X] (w : X) (r : D.free) {n : ℤ}
    (hn : D.t ^ n ∈ D.E) : n = 0 := by
  obtain ⟨I,m,t⟩ := D.index_exists w r
  have := D.index_E m t _ hn
  rw [t] at this
  exact neg_eq_zero.mp this


end Track

/- Membership in the closure of S for the finite-index topology. -/
def Near {G : Type} [Group G] (S : Subgroup G) (x : G) : Prop :=
  ∀ H : Subgroup G, H.FiniteIndex → S ≤ H → x ∈ H

namespace Near
variable {G B : Type} [Group G] [Group B] {S : Subgroup G} {x : G}

lemma restrict (h : Near S x) {H : Subgroup G} (f : H.FiniteIndex) (a : S ≤ H) (b : x ∈ H) :
    Near (S.subgroupOf H) (⟨x,b⟩ : H) := by
  intro K k le
  have i : (K.map H.subtype).FiniteIndex := by
    constructor
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero k.index_ne_zero f.index_ne_zero
  have w : S ≤ K.map H.subtype := by
    intro y hy
    exact ⟨⟨y,a hy⟩,le (show (⟨y,a hy⟩ : H) ∈ S.subgroupOf H from hy),rfl⟩
  obtain ⟨⟨z,hz⟩,e,rfl⟩ := h _ i w
  exact e

lemma push (h : Near S x) (f : G →* B) {L : Subgroup B} (a : ∀ g ∈ S, f g ∈ L) :
    Near L (f x) := by
  intro K k le
  have i := finite_labels (K.comap f) (fun y => (f y : B ⧸ K)) (by
    intro y z e
    rw [Subgroup.mem_comap,map_mul,map_inv]
    exact QuotientGroup.eq.mp e)
  exact h _ i (fun {g} hg => le (a g hg))

lemma vanish [Finite B] (h : Near S x) (f : G →* B) (a : ∀ g ∈ S, f g = 1) : f x = 1 :=
  h f.ker (by infer_instance) (fun {g} hg => a g hg)

lemma kill {A : Type} [AddGroup A] [Finite A] (h : Near S x)
    (f : G → A) (m : ∀ a b, f (a*b) = f a + f b) (a : ∀ g ∈ S, f g = 0) : f x = 0 := by
  let u : G →* Multiplicative A := MonoidHom.mk' (fun z => Multiplicative.ofAdd (f z)) m
  exact h.vanish u a

lemma integral (h : Near S x) (f : G → ℤ) (m : ∀ a b, f (a*b) = f a + f b)
    (a : ∀ g ∈ S, f g = 0) : f x = 0 := by
  let n := (f x).natAbs + 1
  have : NeZero n := ⟨Nat.succ_ne_zero _⟩
  have j := h.kill (fun g => (f g : ZMod n)) (by simp [m]) (by intro g hg; simp [a g hg])
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (f x) n).mp j
  by_contra e
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr e) (Int.natAbs_dvd_natAbs.mpr d)
  unfold n at this
  omega

lemma binary {A : Type} [CommGroup A] {K : Subgroup A} {y : A} (h : Near K y)
    (b : ∀ a : A, a * a ∈ K) : y ∈ K := by
  let q := QuotientGroup.mk' K
  have t (a : Additive (A ⧸ K)) : 2 • a = 0 := by
    change Additive.ofMul (a.toMul ^ 2) = Additive.ofMul (1 : A ⧸ K)
    obtain ⟨g,e⟩ := QuotientGroup.mk_surjective a.toMul
    rw [← e,sq,← QuotientGroup.mk_mul,(QuotientGroup.eq_one_iff _).mpr (b g)]
  let : Module (ZMod 2) (Additive (A ⧸ K)) := AddCommGroup.zmodModule t
  apply (QuotientGroup.eq_one_iff y (N := K)).mp
  change Additive.ofMul (q y) = 0
  rw [← Module.forall_dual_apply_eq_zero_iff (ZMod 2)]
  intro l
  apply h.kill (fun g => l (Additive.ofMul (q g)))
  · intro a c
    rw [map_mul]
    exact map_add l _ _
  · intro g hg
    have e : q g = 1 := (QuotientGroup.eq_one_iff _).mpr hg
    rw [e]
    exact map_zero l

end Near


namespace Track
variable {X : Type} [TopologicalSpace X] (D : Track X) {U V : Set X}

instance en : (D.E.subgroupOf D.F).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer D.F_norm
abbrev Q := D.F ⧸ D.E.subgroupOf D.F
def q : D.F →* D.Q := QuotientGroup.mk' _
lemma q_eq {g h : D.F} : D.q g = D.q h ↔ g.val * h.val⁻¹ ∈ D.E := by
  exact QuotientGroup.eq_iff_div_mem (N := D.E.subgroupOf D.F) (x := g) (y := h)
    |>.trans (by rw [div_eq_mul_inv]; rfl)
lemma q_one {g : D.F} : D.q g = 1 ↔ g.val ∈ D.E := QuotientGroup.eq_one_iff _

lemma q_comm {x y : HA X} (hx : x ∈ D.F) (hy : y ∈ D.F) :
    Commute (D.q ⟨x,hx⟩) (D.q ⟨y,hy⟩) := by
  induction hx,hy using Subgroup.closure_induction₂ with
  | mem x y hx hy =>
    have l (f g : D.F) (a : f.val * g.val * f.val⁻¹ * g.val⁻¹ ∈ D.E) :
        Commute (D.q f) (D.q g) := by
      rw [Commute,SemiconjBy,← map_mul,← map_mul,D.q_eq]
      simpa [mul_assoc] using a
    have t (U) (h : D.thin U) :
        Commute (D.q ⟨D.t,D.t_mem⟩) (D.q ⟨D.sw U,D.sw_mem h⟩) := by
      apply l
      change D.t * D.sw U * D.t⁻¹ * (D.sw U)⁻¹ ∈ D.E
      rw [D.sw_conj h,sw_inv]
      simpa using D.pair_mem 1 h
    rcases hx with rfl | ⟨U,h,rfl⟩ <;> rcases hy with rfl | ⟨V,j,rfl⟩
    · exact Commute.refl _
    · exact t _ j
    · exact (t _ h).symm
    · exact l _ _ (D.sw_comm j h)
  | one_left x hx =>
    change Commute (D.q 1) _
    rw [map_one]
    exact Commute.one_left _
  | one_right x hx =>
    change Commute _ (D.q 1)
    rw [map_one]
    exact Commute.one_right _
  | mul_left x y z hx hy _ a b =>
    rw [show (⟨x*y,_⟩ : D.F) = ⟨x,hx⟩ * ⟨y,hy⟩ from rfl,map_mul]
    exact a.mul_left b
  | mul_right y z x hy hz _ a b =>
    rw [show (⟨y*z,_⟩ : D.F) = ⟨y,hy⟩ * ⟨z,hz⟩ from rfl,map_mul]
    exact a.mul_right b
  | inv_left x _ hx _ a =>
    rw [show (⟨x⁻¹,_⟩ : D.F) = ⟨x,hx⟩⁻¹ from rfl,map_inv]
    exact a.inv_left
  | inv_right _ x _ hx a =>
    rw [show (⟨x⁻¹,_⟩ : D.F) = ⟨x,hx⟩⁻¹ from rfl,map_inv]
    exact a.inv_right


instance Q_comm : CommGroup D.Q where
  toGroup := (inferInstance : Group D.Q)
  mul_comm := by
    intro a b
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective b
    exact D.q_comm x.property y.property

def tau : D.F := ⟨D.t,D.t_mem⟩
lemma sq_z (a : D.Q) : a * a ∈ Subgroup.zpowers (D.q D.tau) := by
  obtain ⟨⟨f,h⟩,rfl⟩ := QuotientGroup.mk_surjective a
  change D.q ⟨f,h⟩ * D.q ⟨f,h⟩ ∈ _
  let L := Subgroup.zpowers (D.q D.tau)
  induction h using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | ⟨U,h,rfl⟩
    · exact L.mul_mem (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)
    · rw [← map_mul]
      have z : D.q (⟨D.sw U,D.sw_mem h⟩ * ⟨D.sw U,D.sw_mem h⟩) = 1 :=
        D.q_one.mpr (by change D.sw U * D.sw U ∈ D.E; simp)
      rw [z]
      exact L.one_mem
  | one =>
    change D.q 1 * D.q 1 ∈ _
    simp
  | mul x y hx hy a b =>
    rw [show (⟨x*y,_⟩ : D.F) = ⟨x,hx⟩ * ⟨y,hy⟩ from rfl,map_mul,mul_mul_mul_comm]
    exact L.mul_mem a b
  | inv x hx a =>
    rw [show (⟨x⁻¹,_⟩ : D.F) = ⟨x,hx⟩⁻¹ from rfl,map_inv,← mul_inv_rev]
    exact L.inv_mem a

lemma near_E [CompactSpace X] [T2Space X] (w : X) (v : D.visit) (f : D.free) (r : D.rigid)
    {h : HA X} (a : h ∈ D.N) (b : Near (D.E.subgroupOf D.N) (⟨h,a⟩ : D.N)) : h ∈ D.E := by
  have fin := D.F_index w v f r
  have le : D.E.subgroupOf D.N ≤ D.F.subgroupOf D.N :=
    fun _ hy => D.E_le (Subgroup.mem_subgroupOf.mp hy)
  have g : h ∈ D.F := b _ fin le
  let j : D.F.subgroupOf D.N →* D.F :=
    MonoidHom.mk' (fun z => ⟨z.val.val, z.property⟩) (by intros; rfl)
  have u : Near (D.E.subgroupOf D.F) (⟨h,g⟩ : D.F) :=
    (b.restrict fin le g).push j (fun _ hy => hy)
  have t : Near (Subgroup.zpowers (D.q D.tau)) (D.q ⟨h,g⟩) := by
    apply u.push
    intro x hx
    rw [D.q_one.mpr hx]
    exact Subgroup.one_mem _
  obtain ⟨n,e⟩ := Subgroup.mem_zpowers_iff.mp (t.binary D.sq_z)
  rw [← map_zpow] at e
  obtain ⟨I,m,l⟩ := D.index_exists w f
  have i : I 1 = 0 := by simpa using l 0
  have z := D.index_E m l
  have ih : I h = 0 := u.integral (fun x => I x.val) (fun x y => m _ x.property _ y.property)
    (fun x hx => z x.val hx)
  have y : D.t ^ n * h⁻¹ ∈ D.E := D.q_eq.mp e
  have j1 := z _ y
  rw [m _ (D.F.zpow_mem D.t_mem n) _ (D.F.inv_mem g),l] at j1
  have j2 := m h g _ (D.F.inv_mem g)
  rw [mul_inv_cancel,i] at j2
  have : n = 0 := by omega
  rw [this,zpow_zero,one_mul] at y
  exact D.E.inv_mem_iff.mp y


lemma finite_square [Finite X] [DiscreteTopology X] (v : D.visit) (g : HA X) : g * g ∈ D.E := by
  let P (p : Equiv.Perm X) := ∃ f : D.F, (∀ x, f.val x = p x) ∧ D.q f * D.q f = 1
  have one : P 1 := ⟨1,fun _ => rfl,by simp⟩
  have mul {p r} (a : P p) (b : P r) : P (p*r) := by
    obtain ⟨f,h,s⟩ := a
    obtain ⟨l,j,t⟩ := b
    refine ⟨f*l,fun x => ?_, by rw [map_mul,mul_mul_mul_comm,s,t,one_mul]⟩
    change f.val (l.val x) = p (r x)
    rw [h,j]
  have step (x) : P (Equiv.swap x (D.t x)) := by
    have a : D.thin {x} := ⟨isClopen_discrete _,D.col x,by simp⟩
    refine ⟨⟨_,D.sw_mem a⟩,fun y => ?_,?_⟩
    · rw [Equiv.swap_apply_def]
      split_ifs with h k
      · subst y; exact D.sw_left (D.thin_cut a) rfl
      · subst y; exact D.sw_right (D.thin_cut a) rfl
      · exact D.sw_off h (fun e => k (D.t.symm_apply_eq.mp e))
    · rw [← map_mul,D.q_one]
      change D.sw {x} * D.sw {x} ∈ D.E
      simp
  have path (x) (n : ℕ) : P (Equiv.swap x ((D.t ^ n) x)) := by
    induction n with
    | zero => rw [pow_zero,Homeomorph.one_apply,Equiv.swap_self]; exact one
    | succ n ih =>
      rw [pow_succ', Homeomorph.mul_apply]
      let y := (D.t ^ n) x
      by_cases b : x = y
      · exact (show P (Equiv.swap x (D.t y)) by rw [← b]; exact step x)
      by_cases c : x = D.t y
      · rw [← c,Equiv.swap_self]; exact one
      rw [Equiv.swap_comm x,← Equiv.swap_mul_swap_mul_swap b c]
      exact mul (mul (step _) ih) (step _)
  have every (p) : P p := by
    induction p using Equiv.Perm.swap_induction_on with
    | one => exact one
    | swap_mul p x y _ ih =>
      obtain ⟨n,h⟩ := v x {y} (isOpen_discrete _) (singleton_nonempty _)
      change (D.t ^ n) x = y at h
      rw [← h]
      exact mul (path x n) ih
  obtain ⟨u,e,h⟩ := every g.toEquiv
  have z : u.val = g := by ext x; exact e x
  rw [← z]
  exact D.q_one.mp ((map_mul D.q u u).trans h)


def sep : Prop := ∀ x y : X, x ≠ y → ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ y ∉ U

lemma coding_sep {A : Type} [TopologicalSpace A] [DiscreteTopology A] (H : D.Coding A) :
    sep (X := X) := by
  intro x y h
  obtain ⟨i,j⟩ := not_forall.mp (mt (H.sep x y) h)
  refine ⟨_,(isClopen_discrete {H.sym ((D.t ^ i) x)}).preimage
    (H.cs.comp (D.t ^ i).continuous),rfl,fun e => j (Eq.symm e)⟩

lemma band (x : X) : D.thin (D.col ⁻¹' {D.col x}) :=
  ⟨(isClopen_discrete _).preimage D.cc, _, fun _ b => b⟩

lemma E_step (x : X) : ∃ g ∈ D.E, g x = D.t x :=
  ⟨_,D.tri_mem (D.band x),D.tri_left (D.band x) rfl⟩

lemma central (s : sep (X := X)) (g : HA X) (h : ∀ a ∈ D.E, ∀ x, g (a x) = a (g x)) : g = 1 := by
  ext x
  change g x = x
  by_contra n
  obtain ⟨U,u,v,w⟩ := s x _ (Ne.symm n)
  have l := D.thin_inter (c := D.col x) (D.band x).1 u (fun _ h => h)
  have y : x ∈ D.col ⁻¹' {D.col x} ∩ U := ⟨rfl,v⟩
  have nt : D.tri (D.col ⁻¹' {D.col x} ∩ U) (g x) ≠ g x := by
    rw [← h _ (D.tri_mem l),D.tri_left l y]
    exact fun e => (D.thin_cut l).2 _ y ((g.injective e).symm ▸ y)
  have e : D.col (g x) = D.col x + 1 ∨ D.col (g x) = D.col x + 1 + 1 := by
    obtain ⟨z,⟨u,v⟩,a|a|a⟩ := D.tri_orbit l _ nt
    · exact (w (a.symm ▸ v)).elim
    · left; rw [a,D.step,show D.col z = D.col x from u]
    · right; rw [a,D.step,D.step,show D.col z = D.col x from u]
  obtain ⟨z,rfl⟩ : ∃ z, x = D.t (D.t z) := ⟨D.t.symm (D.t.symm x),by simp⟩
  have nt' : D.tri (D.col ⁻¹' {D.col z}) (g (D.t (D.t z))) ≠ g (D.t (D.t z)) := by
    rw [← h _ (D.tri_mem (D.band z)),D.tri_last (D.band z) rfl]
    intro a
    have p := congrArg D.col (g.injective a)
    rw [D.step,D.step] at p
    exact (by decide : ∀ i : ZMod 5, i ≠ i+1+1) _ p
  obtain ⟨a,ha,b⟩ := D.tri_orbit (D.band z) _ nt'
  change D.col a = D.col z at ha
  rw [D.step,D.step] at e
  have c : D.col (g (D.t (D.t z))) = D.col z ∨
      D.col (g (D.t (D.t z))) = D.col z + 1 ∨ D.col (g (D.t (D.t z))) = D.col z + 1 + 1 := by
    rcases b with b|b|b <;> simp [b,D.step,ha]
  exact (by decide : ∀ i j : ZMod 5, (i = j ∨ i = j+1 ∨ i = j+1+1) →
    (i = j+1+1+1 ∨ i = j+1+1+1+1) → False) _ _ c e


end Track
end Ferov
end

/-! ## 3. Phase-coded two-bit sequences, their rigid components and erasing the second bit -/

open Set Filter Function Topology
noncomputable section
namespace Ferov
open scoped Classical
namespace Tape


abbrev Ink := Bool × Bool
abbrev Dye := ℕ → Ink
abbrev V := ZMod 5 × (ℤ → Ink)
abbrev base : Ink := (false,false)

def shift (k : ℤ) : HA V where
  toFun w := (w.1+k,fun i => w.2 (i+k))
  invFun w := (w.1-k,fun i => w.2 (i-k))
  left_inv w := by simp
  right_inv w := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def master : Track V := ⟨shift 1,Prod.fst, continuous_fst,by intro x; simp [shift]⟩
@[simp] lemma sh (n : ℤ) (x : V) : (master.t ^ n) x = (x.1+n,fun i => x.2 (i+n)) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [master.tadd,ih]
    simp [master,shift,add_assoc,add_comm (1 : ℤ) (n : ℤ)]
  | pred n ih =>
    rw [sub_eq_neg_add,zpow_add,Homeomorph.mul_apply,ih,zpow_neg_one]
    change ((x.1+(-(n : ℤ) : ℤ)) - (1 : ℤ), fun i => x.2 (i-1 + -(n : ℤ))) = _
    push_cast
    congr 1
    · abel
    · ext i <;> rw [show i - 1 + -(n : ℤ) = i + ((-1:ℤ) + -n) by omega]


def b (n : ℕ) : ℤ := 5^n
lemma bp (n) : 0 < b n := by unfold b; positivity
lemma bs (n) : b (n+1) = b n * 5 := pow_succ _ _
lemma bd {i j : ℕ} (h : i ≤ j) : b i ∣ b j := pow_dvd_pow _ h

def lvl (i : ℕ) (z : ℤ) := b i ∣ z ∧ ¬b (i+1) ∣ z
lemma unit (i) : lvl i (b i) := by
  refine ⟨dvd_refl _,?_⟩
  intro h
  have := Int.le_of_dvd (bp i) h
  rw [bs] at this
  have := bp i
  omega

lemma unique {i j : ℕ} {x} (a : lvl i x) (c : lvl j x) : i = j := by
  rcases lt_trichotomy i j with l|l|l
  · exact (a.2 ((bd l).trans c.1)).elim
  · exact l
  · exact (c.2 ((bd l).trans a.1)).elim

lemma huge (n : ℕ) : (n : ℤ) < b (n+1) := by
  induction n with
  | zero => decide
  | succ i h => rw [bs (i+1)]; omega

lemma approx (n : ℕ) (z : ℤ) (h : ¬b n ∣ z) : ∃ i < n, lvl i z := by
  induction n with
  | zero => exact (h (by simp [b])).elim
  | succ n ih =>
    by_cases d : b n ∣ z
    · exact ⟨n,by omega,d,h⟩
    obtain ⟨i,l,m⟩ := ih d
    exact ⟨i,by omega,m⟩

lemma of_ne {z : ℤ} (h : z ≠ 0) : ∃ i, lvl i z := by
  have k : ¬b (z.natAbs + 1) ∣ z := by
    intro d
    have t := Nat.le_of_dvd (Int.natAbs_pos.mpr h) (Int.natAbs_dvd_natAbs.mpr d)
    have := huge z.natAbs
    omega
  obtain ⟨i,_,e⟩ := approx _ z k
  exact ⟨i,e⟩

lemma iff_dvd {n : ℕ} {x y : ℤ} (a : b n ∣ x-y) : b n ∣ x ↔ b n ∣ y :=
  ⟨fun h => by simpa using dvd_sub h a, fun h => by simpa using dvd_add a h⟩

lemma iff_lvl {i n : ℕ} (l : i < n) {x y : ℤ} (a : b n ∣ x-y) : lvl i x ↔ lvl i y :=
  and_congr (iff_dvd ((bd l.le).trans a)) (not_congr (iff_dvd ((bd l).trans a)))

def read (c : Dye) (z : ℤ) : Ink := if h : z ≠ 0 then c (of_ne h).choose else base
lemma read_lvl (c) {i z} (h : lvl i z) : read c z = c i := by
  have ne : z ≠ 0 := fun hz => h.2 (by rw [hz]; simp)
  rw [read,dif_pos ne,unique (of_ne ne).choose_spec h]

def seed (c : Dye) : V := (0,read c)


def tail (c : Dye) (n : ℕ) : Set Ink := {a | ∃ j, n ≤ j ∧ c j = a}
def rooted (c : Dye) := ∀ n, base ∈ tail c n
def active (c : Dye) (i : ℕ) := ∃ j, i < j ∧ (c j).1 ≠ (c i).1

structure Phase (c : Dye) (w : V) (n : ℕ) (k : ℤ) : Prop where
  col : w.1 = k
  low : ∀ i l, l < n → lvl l (i+k) → w.2 i = c l
  high : ∀ i, b n ∣ i+k → w.2 i ∈ tail c n

def ok (c : Dye) (w : V) : Prop := ∀ m, ∃ k, Phase c w (m+1) k

lemma valid {c : Dye} {w : V} (h : ok c w) {m : ℕ} (p : 0 < m) : ∃ k, Phase c w m k := by
  cases m with
  | zero => omega
  | succ n => exact h n

lemma seed_phase {c : Dye} (a : rooted c) (n : ℕ) : Phase c (seed c) n 0 := by
  refine ⟨by simp [seed],fun i l _ e => read_lvl _ (by simpa using e),?_⟩
  intro i h
  rw [add_zero] at h
  change read c i ∈ _
  by_cases r : i = 0
  · simpa [r,read] using a n
  obtain ⟨l,t⟩ := of_ne r
  rw [read_lvl _ t]
  exact ⟨l,le_of_not_gt (fun e => t.2 ((bd e).trans h)),rfl⟩

lemma seed_ok {c : Dye} (h : rooted c) : ok c (seed c) := fun _ => ⟨_,seed_phase h _⟩

lemma move {c : Dye} {w : V} (h : ok c w) (j : ℤ) : ok c ((master.t ^ j) w) := by
  rw [sh]
  intro m
  obtain ⟨k,e⟩ := h m
  refine ⟨j+k,by simp [e.col,add_comm],fun i l a b => e.low (i+j) l a ?_,
    fun i b => e.high (i+j) ?_⟩ <;> rwa [add_assoc]

lemma phase_cast {n : ℕ} {k j : ℤ} (e : b (n+1) ∣ k-j) :
    (k : ZMod 5) = (j : ZMod 5) := by
  rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (show (5 : ℤ) ∣ b (n+1) from bd (i := 1) (by omega)).trans e

lemma phase_mod {n : ℕ} {k j : ℤ} {c : Dye} {w : V} (p : Phase c w (n+1) k)
    (h : b (n+1) ∣ k-j) : Phase c w (n+1) j := by
  have u (i) : b (n+1) ∣ (i+k)-(i+j) := by simpa using h
  exact ⟨p.col.trans (phase_cast h),fun i l a t => p.low _ _ a ((iff_lvl a (u i)).mpr t),
    fun i a => p.high _ ((iff_dvd (u i)).mpr a)⟩


variable {P : Type} [TopologicalSpace P]
structure Stable (C : P → Dye) : Prop where
  co : ∀ n, Continuous fun p => C p n
  tails : ∀ n a, IsClosed {p | a ∈ tail (C p) n}
  root : ∀ p, rooted (C p)

lemma Stable.comp {C : P → Dye} (h : Stable C) {A : Type} [TopologicalSpace A]
    {f : A → P} (hf : Continuous f) : Stable (C ∘ f) :=
  ⟨fun n => (h.co n).comp hf,fun n a => (h.tails n a).preimage hf,fun _ => h.root _⟩

lemma stable_const (c : Dye) (h : rooted c) : Stable (fun _ : P => c) := by
  refine ⟨fun _ => continuous_const, fun n a => ?_,fun _ => h⟩
  by_cases e : a ∈ tail c n <;> simp [e]

lemma closed_all {A : Type} {f : A → P → Prop} (a : ∀ i, IsClosed {p | f i p}) :
    IsClosed {p | ∀ i, f i p} := by
  simpa only [Set.ofPred_forall] using isClosed_iInter a

lemma ok_closed_aux {C : P → Dye} (coo : ∀ n, Continuous fun p => C p n)
    (tails : ∀ n a, IsClosed {p | a ∈ tail (C p) n}) {f : P → V} (a : Continuous f) :
    IsClosed {p | ok (C p) (f p)} := by
  have aw (i : ℤ) : Continuous (fun p => (f p).2 i) := (continuous_apply i).comp a.snd
  have ca (n : ℕ) (k : ℤ) : IsClosed {p | Phase (C p) (f p) n k} := by
    have co : IsClosed {p | (f p).1 = (k : ZMod 5)} := isClosed_eq a.fst continuous_const
    have lo : IsClosed {p | ∀ i l, l < n → lvl l (i+k) → (f p).2 i = C p l} := by
      apply closed_all
      intro i
      apply closed_all
      intro l
      by_cases h : l < n ∧ lvl l (i+k)
      · simpa only [h.1,h.2,true_implies] using isClosed_eq (aw i) (coo l)
      · by_cases r : l < n
        · have u : ¬lvl l (i+k) := fun t => h ⟨r,t⟩
          simp [u]
        · simp [r]
    have hi : IsClosed {p | ∀ i, b n ∣ i+k → (f p).2 i ∈ tail (C p) n} := by
      apply closed_all
      intro i
      by_cases l : b n ∣ i+k
      · have e : {p | b n ∣ i+k → (f p).2 i ∈ tail (C p) n} =
            ⋃ y : Ink, {p | (f p).2 i = y} ∩ {p | y ∈ tail (C p) n} := by ext p; simp [l]
        rw [e]
        exact isClosed_iUnion_of_finite fun y => (isClosed_eq (aw i) continuous_const).inter (tails n y)
      · simp [l]
    convert co.inter (lo.inter hi) using 1
    ext p
    exact ⟨fun h => ⟨h.col,h.low,h.high⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  apply closed_all
  intro m
  have e : {p | ∃ k, Phase (C p) (f p) (m+1) k} =
      ⋃ k ∈ Ico 0 (b (m+1)), {p | Phase (C p) (f p) (m+1) k} := by
    ext p
    rw [mem_iUnion₂,Set.mem_ofPred_eq]
    refine ⟨?_,fun ⟨k,_,h⟩ => ⟨k,h⟩⟩
    rintro ⟨k,h⟩
    exact ⟨k % b (m+1),⟨Int.emod_nonneg _ (bp _).ne',Int.emod_lt_of_pos _ (bp _)⟩,
      phase_mod h (Int.modEq_iff_dvd.mp (Int.mod_modEq _ _))⟩
  rw [e]
  exact (finite_Ico _ _).isClosed_biUnion fun k _ => ca _ k


lemma ok_closed {C : P → Dye} (s : Stable C) {f : P → V} (a : Continuous f) :
    IsClosed {p | ok (C p) (f p)} := ok_closed_aux s.co s.tails a

end Tape
namespace Track
variable {X A : Type} [TopologicalSpace X] [CompactSpace X] (D : Track X)
  [TopologicalSpace A] [DiscreteTopology A] (H : D.Coding A)

lemma win_small {U : Set X} (o : IsOpen U) {x : X} (u : x ∈ U) :
    ∃ n, D.win H n x ⊆ U := by
  let B := fun n => (D.win H n x)ᶜ
  have incl : Monotone B := fun _ _ l _ h a => h (fun i b c => a i (by omega) (by omega))
  have co : Uᶜ ⊆ ⋃ n, B n := by
    intro y hy
    have h : y ≠ x := fun e => hy (e.symm ▸ u)
    obtain ⟨i,j⟩ := not_forall.mp (mt (H.sep y x) h)
    exact mem_iUnion.mpr ⟨i.natAbs,fun a => j (a i (by omega) (by omega))⟩
  obtain ⟨n,e⟩ := o.isClosed_compl.isCompact.elim_directed_cover B
    (fun n => (D.win_clopen H n x).compl.2) co incl.directed_le
  exact ⟨n,fun _ h => by by_contra j; exact e j h⟩
end Track
namespace Tape

abbrev Letter := ZMod 5 × Ink
def code : master.Coding Letter where
  sym w := (w.1,w.2 0)
  cs := continuous_fst.prodMk ((continuous_apply _).comp continuous_snd)
  same _ _ h := (Prod.mk.inj h).1
  sep x y h := by
    have u (i) := congrArg Prod.snd (h i)
    simp only [sh,zero_add] at u
    exact Prod.ext (by simpa using congrArg Prod.fst (h 0)) (funext u)

def W (r : ℕ) (i : ℤ) := -(r : ℤ) ≤ i ∧ i ≤ r
lemma wm {r : ℕ} {w y : V} : y ∈ master.win code r w ↔
    y.1 = w.1 ∧ ∀ i, W r i → y.2 i = w.2 i := by
  refine ⟨fun e => ⟨master.win_col code e,fun i hi => ?_⟩,?_⟩
  · simpa [code] using congrArg Prod.snd (e i hi.1 hi.2)
  · rintro ⟨c,h⟩ i a b
    simp [code,c,h i ⟨a,b⟩]

lemma small_dvd {x : ℤ} {n} (h : b n ∣ x) (a : -b n < x) (d : x < b n) : x = 0 := by
  by_contra ne
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (Int.natAbs_dvd_natAbs.mpr h)
  omega

lemma window {w c} (h : ok c w) (r : ℕ) :
    ∃ (k : ℤ) (n : ℕ), 0 < n ∧ w.1 = k ∧
      ∀ i, W r i → ∃ l < n, lvl l (i+k) ∧ w.2 i = c l := by
  let n := 2*r+1
  have big : (2:ℤ)*r < b n := by simpa [n] using huge (2*r)
  obtain ⟨k,p⟩ := h (2*r)
  by_cases e : ∃ i, W r i ∧ b n ∣ i+k
  · obtain ⟨i,hi,d⟩ := e
    obtain ⟨j,nj,eq⟩ := p.high i d
    let u := b j - i
    have a : b n ∣ k-u := by
      rw [show k-u=i+k-b j by dsimp [u];omega]
      exact dvd_sub d (bd nj)
    refine ⟨u,j+1,by omega,p.col.trans (phase_cast a),fun z hz => ?_⟩
    by_cases t : z = i
    · subst z
      refine ⟨j,by omega,?_,eq.symm⟩
      simpa [u] using unit j
    have notHigh : ¬b n ∣ z+k := by
      intro q
      have dd : b n ∣ z-i := by simpa using dvd_sub q d
      unfold W at hi hz
      exact t (sub_eq_zero.mp (small_dvd dd (by omega) (by omega)))
    obtain ⟨l,v,b⟩ := approx n _ notHigh
    exact ⟨l,by omega,(iff_lvl v (x := z+k) (y := z+u) (by simpa using a)).mp b,p.low z _ v b⟩
  · refine ⟨k,n,by unfold n; omega,p.col,fun z hz => ?_⟩
    obtain ⟨l,v,b⟩ := approx n (z+k) (fun q => e ⟨z,hz,q⟩)
    exact ⟨l,v,b,p.low z _ v b⟩


lemma match_win {w c} (h : ok c w) (r : ℕ) :
    ∃ n, ∀ {d : Dye}, (∀ i < n, c i = d i) → ∀ {u}, ok d u → ∀ L : ℕ,
      ∃ m : ℕ, L ≤ m ∧ (master.t ^ m) u ∈ master.win code r w := by
  obtain ⟨k,n,np,wc,e⟩ := window h r
  refine ⟨n,fun {d} a {u} g L => ?_⟩
  obtain ⟨j,p⟩ := valid g np
  let m := (k - j - L) % b n + L
  have mn : (L : ℤ) ≤ m := by have := Int.emod_nonneg (k-j-L) (bp n).ne'; dsimp [m]; omega
  have dm : b n ∣ k - (m+j) := by
    rw [show k - (m+j) = (k-j-L) - (k-j-L) % b n by dsimp [m]; ring]
    exact Int.modEq_iff_dvd.mp (Int.mod_modEq _ _)
  refine ⟨m.toNat,by omega,?_⟩
  rw [← zpow_natCast,show (m.toNat : ℤ) = m by omega,sh,wm]
  refine ⟨?_,fun i hi => ?_⟩
  · change u.1 + m = w.1
    rw [p.col,wc,add_comm,← Int.cast_add]
    cases n with
    | zero => omega
    | succ n => exact (phase_cast dm).symm
  · obtain ⟨l,ln,b,c⟩ := e i hi
    have hh := (iff_lvl ln (x := i+k) (y := i+m+j) (by rw [add_assoc];simpa using dm)).mp b
    exact (p.low _ _ ln hh).trans ((a l ln).symm.trans c.symm)

lemma hit {w c} (h : ok c w) {A : Set V} (o : IsOpen A) (a : w ∈ A) :
    ∃ n, ∀ {d : Dye}, (∀ i < n, c i = d i) → ∀ {u}, ok d u → ∀ L : ℕ,
      ∃ m : ℕ, L ≤ m ∧ (master.t ^ m) u ∈ A := by
  obtain ⟨r,b⟩ := master.win_small code o a
  obtain ⟨n,e⟩ := match_win h r
  refine ⟨n,fun {d} a {u} g L => ?_⟩
  obtain ⟨m,l,v⟩ := e a g L
  exact ⟨m,l,b v⟩

lemma stable_lower {P : Type} [TopologicalSpace P] {C : P → Dye} (s : Stable C)
    {A : Set V} (o : IsOpen A) : IsOpen {p | ∃ w ∈ A, ok (C p) w} := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨w,a,h⟩
  obtain ⟨n,e⟩ := hit h o a
  let U := ⋂ i ∈ Finset.range n, {q | C q i = C p i}
  have op : IsOpen U := isOpen_biInter_finset fun i _ =>
    (isOpen_discrete {C p i}).preimage (s.co i)
  refine ⟨U,fun q hq => ?_,op,by simp [U]⟩
  obtain ⟨m,_,v⟩ := e (d := C q) (fun i hi =>
    Eq.symm (mem_iInter₂.mp hq _ (Finset.mem_range.mpr hi))) (seed_ok (s.root q)) 0
  exact ⟨_,v,by simpa using move (seed_ok (s.root q)) (m:ℤ)⟩


/- Recover the phase modulo successive powers of 5 from the first bit,
   even if a finite initial part of the observed word is discarded. -/
lemma occurs (k L : ℤ) (i : ℕ) : ∃ z ≥ L, lvl i (z+k) ∧ lvl i (z+b i+k) := by
  let z := (b i-k-L) % b (i+1) + L
  have d : b (i+1) ∣ b i - (z+k) := by
    rw [show b i-(z+k) = (b i-k-L) - (b i-k-L) % b (i+1) by dsimp [z];ring]
    exact Int.modEq_iff_dvd.mp (Int.mod_modEq _ _)
  have v : lvl i (b i + b i) := by
    refine ⟨dvd_add (dvd_refl _) (dvd_refl _),fun e => ?_⟩
    have q := Int.le_of_dvd (add_pos (bp i) (bp i)) e
    rw [bs] at q
    have := bp i
    omega
  refine ⟨z,by have := Int.emod_nonneg (b i-k-L) (bp (i+1)).ne';unfold z;omega,
    (iff_lvl (Nat.lt_succ_self i) d).mp (unit i),?_⟩
  apply (iff_lvl (Nat.lt_succ_self i) _).mp v
  rwa [show b i+b i-(z+b i+k)=b i-(z+k) by ring]

variable {c d : Dye} {w u : V} {n : ℕ} {k j L : ℤ}

def same (w u : V) (L : ℤ) := ∀ z, L ≤ z → (w.2 z).1 = (u.2 z).1

lemma common (p : Phase c w n k) (q : Phase d u n j) (a : same w u L)
    (i : ℕ) (l : i < n) (e : b i ∣ k-j) : (c i).1 = (d i).1 := by
  obtain ⟨z,m,t,r⟩ := occurs k L i
  have o : lvl i (z+j) ∨ lvl i (z+b i+j) := by
    by_cases g : b (i+1) ∣ z+j
    · right
      rw [show z+b i+j=b i+(z+j) by ring]
      apply (iff_lvl (Nat.lt_succ_self i) (x := b i) _).mp (unit i)
      rw [show b i - (b i + (z+j)) = -(z+j) by ring,dvd_neg]
      exact g
    · exact Or.inl ⟨(iff_dvd (x := z+k) (y := z+j) (by simpa using e)).mp t.1,g⟩
  rcases o with g|g
  · rw [← p.low z i l t,← q.low z i l g]; exact a _ m
  · rw [← p.low _ i l r,← q.low _ i l g]; exact a _ (by have := bp i; omega)

lemma advance (p : Phase c w n k) (q : Phase d u n j) (a : same w u L)
    {i : ℕ} (e : b i ∣ k-j) (v : ∃ r < n, i < r ∧ (c r).1 ≠ (c i).1) :
    b (i+1) ∣ k-j := by
  obtain ⟨r,rn,ir,h⟩ := v
  by_contra ne
  obtain ⟨z,zl,hh,_⟩ := occurs k L r
  have z1 := (bd ir).trans hh.1
  have z2 : lvl i (z+j) := by
    refine ⟨(iff_dvd (x := z+k) (y := z+j) (by simpa using e)).mp ((bd ir.le).trans hh.1),?_⟩
    exact fun t => ne (by simpa using dvd_sub z1 t)
  apply h
  rw [common p q a i (by omega) e,← p.low _ _ rn hh,← q.low _ _ (by omega) z2]
  exact a z zl

lemma phase_eq (p : Phase c w n k) (q : Phase d u n j) (a : same w u L)
    {m : ℕ} (v : ∀ i < m, ∃ r < n, i < r ∧ (c r).1 ≠ (c i).1) :
    b m ∣ k-j := by
  induction m with
  | zero => simp [b]
  | succ i ih => exact advance p q a (ih (fun l h => v l (by omega))) (v _ (by omega))

lemma horizon {c : Dye} {m : ℕ} (a : ∀ i < m, active c i) :
    ∃ n > m, ∀ i < m, ∃ r < n, i < r ∧ (c r).1 ≠ (c i).1 := by
  induction m with
  | zero => exact ⟨1,by omega,by simp⟩
  | succ m ih =>
    obtain ⟨n,p,h⟩ := ih (fun i hi => a i (by omega))
    obtain ⟨r,v,u⟩ := a m (by omega)
    refine ⟨max n r + 1,by omega,fun i hi => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · obtain ⟨l,o,w⟩ := h i hi
      exact ⟨l,by omega,w⟩
    · exact ⟨r,by omega,v,u⟩


def full (c : Dye) := ∀ i, active c i
def stopped (c : Dye) (m : ℕ) := 0 < m ∧ (∀ i < m, active c i) ∧ ∀ i ≥ m, c i = base
def good (c : Dye) := full c ∨ ∃ m, stopped c m

lemma monotone_active (i j : ℕ) (l : i ≤ j) (h : active c j) : active c i := by
  obtain ⟨k,m,n⟩ := h
  by_cases e : (c j).1 = (c i).1
  · exact ⟨k,by omega,e ▸ n⟩
  · exact ⟨j,by by_contra q; exact e (by rw [show j=i by omega]),e⟩

lemma at_base (g : good c) (i : ℕ) (a : ¬active c i) : c i = base := by
  rcases g with h|⟨m,_,b,e⟩
  · exact (a (h _)).elim
  · exact e _ (le_of_not_gt (fun l => a (b i l)))

lemma compare_at (hw : ok c w) (hu : ok d u) (s : same w u L) {i} (a : active c i) :
    ∃ z ≥ L, w.2 z = c i ∧ u.2 z = d i := by
  obtain ⟨n,ni,v⟩ := horizon (m := i+1) (fun l t => monotone_active l i (by omega) a)
  obtain ⟨k,p⟩ := valid hw (show 0<n by omega)
  obtain ⟨j,q⟩ := valid hu (show 0<n by omega)
  have m := phase_eq p q s v
  obtain ⟨z,h,t,_⟩ := occurs k L i
  exact ⟨z,h,p.low _ _ (by omega) t,q.low _ _ (by omega)
    ((iff_lvl (Nat.lt_succ_self i) (x := z+k) (y := z+j) (by simpa using m)).mp t)⟩

lemma recover (a : good c) (g : good d) (hw : ok c w) (hu : ok d w) : c = d := by
  funext i
  by_cases b : active c i
  · obtain ⟨z,_,h,j⟩ := compare_at hw hu (L := 0) (fun _ _ => rfl) b
    exact h.symm.trans j
  by_cases t : active d i
  · obtain ⟨z,_,h,j⟩ := compare_at hu hw (L := 0) (fun _ _ => rfl) t
    exact j.symm.trans h
  exact (at_base a i b).trans (at_base g i t).symm

lemma shift_phase (p : Phase c w n k) (l : ℤ) : Phase c ((master.t ^ l) w) n (l+k) := by
  rw [sh]
  refine ⟨by simp [p.col,add_comm],fun i a v t => p.low (i+l) a v ?_,
    fun i b => p.high (i+l) ?_⟩ <;> rwa [add_assoc]

lemma period (a : ∀ i < n, active c i) (h : ok c w)
    (e : (master.t ^ k) w = (master.t ^ j) w) : b n ∣ k-j := by
  obtain ⟨m,ml,v⟩ := horizon a
  obtain ⟨z,p⟩ := valid h (show 0 < m by omega)
  have q := shift_phase p k
  rw [e] at q
  simpa using phase_eq q (shift_phase p j) (L := 0) (fun _ _ => rfl) v

lemma free_word (a : full c) (h : ok c w) : Injective fun z : ℤ => (master.t ^ z) w := by
  intro k j e
  have v := period (n := (k-j).natAbs+1) (fun i _ => a i) h e
  have := huge (k-j).natAbs
  exact sub_eq_zero.mp (small_dvd v (by omega) (by omega))


lemma stop_root (a : stopped c n) : rooted c :=
  fun m => ⟨max n m,le_max_right _ _,a.2.2 _ (le_max_left _ _)⟩

lemma stop_eq (a : stopped c n) (p : Phase c w n k) (q : Phase c u n k) : w = u := by
  apply Prod.ext (p.col.trans q.col.symm)
  funext i
  by_cases h : b n ∣ i+k
  · obtain ⟨l,f,e⟩ := p.high _ h
    obtain ⟨m,g,d⟩ := q.high _ h
    rw [← e, ← d, a.2.2 l f,a.2.2 m g]
  obtain ⟨l,f,e⟩ := approx _ _ h
  rw [p.low _ _ f e, q.low _ _ f e]

abbrev Leaf (c : Dye) := {w : V // ok c w}

lemma stop_bij (a : stopped c n) : ∃ f : Fin (5^n) → Leaf c, Bijective f := by
  let f : Fin (5^n) → Leaf c := fun i =>
    ⟨_,move (seed_ok (stop_root a)) (i.val : ℤ)⟩
  have hs (i : Fin (5^n)) : (i.val : ℤ) < b n := by
    unfold b
    exact_mod_cast i.isLt
  refine ⟨f,fun i j e => ?_,fun u => ?_⟩
  · have h : (master.t ^ (i.val : ℤ)) (seed c) = (master.t ^ (j.val : ℤ)) (seed c) :=
      congrArg (fun y : Leaf c => y.val) e
    have := hs i
    have := hs j
    have z := small_dvd (period a.2.1 (seed_ok (stop_root a)) h) (by omega) (by omega)
    exact Fin.ext (by omega)
  · obtain ⟨k,p⟩ := valid u.property a.1
    let m := k % b n
    have l : 0 ≤ m := Int.emod_nonneg k (bp _).ne'
    have h : m < b n := Int.emod_lt_of_pos k (bp _)
    have r : m.toNat < 5^n := by
      have : (m.toNat : ℤ) < (5:ℤ)^n := by rw [Int.toNat_of_nonneg l]; exact h
      exact_mod_cast this
    refine ⟨⟨m.toNat,r⟩,Subtype.ext ?_⟩
    change (master.t ^ (m.toNat : ℤ)) (seed c) = u.val
    rw [Int.toNat_of_nonneg l]
    have q := shift_phase (seed_phase (stop_root a) n) m
    rw [add_zero] at q
    apply stop_eq a q
    have d : b n ∣ k-m := Int.modEq_iff_dvd.mp (Int.mod_modEq _ _)
    have := a.1
    cases n with
    | zero => omega
    | succ n => exact phase_mod p d

lemma stop_size (a : stopped c n) : Nat.card (Leaf c) = 5^n := by
  obtain ⟨f,h⟩ := stop_bij a
  exact (Nat.card_congr (Equiv.ofBijective f h)).symm.trans (Nat.card_fin _)


instance leafCompact (c : Dye) : CompactSpace (Leaf c) := by
  have h : IsClosed {w : V | ok c w} := by
    apply ok_closed_aux (C := fun _ => c) (f := id) (fun _ => continuous_const) _ continuous_id
    intro n a
    by_cases b : a ∈ tail c n <;> simp [b]
  exact isCompact_iff_compactSpace.mp h.isCompact

end Tape
namespace Track
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
structure Chart (D : Track X) (R : Track Y) where
  f : X → Y
  co : Continuous f
  inj : Injective f
  act : ∀ x, f (D.t x) = R.t (f x)
  band : ∀ x, R.col (f x) = D.col x

namespace Chart
variable {D : Track X} {R : Track Y} {S : Track Z} (J : D.Chart R)
lemma back (x : X) : J.f (D.t.symm x) = R.t.symm (J.f x) := by
  apply R.t.injective
  rw [← J.act,D.t.apply_symm_apply,R.t.apply_symm_apply]

lemma run (n : ℤ) (x : X) : J.f ((D.t ^ n) x) = (R.t ^ n) (J.f x) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [D.tadd,R.tadd,J.act,ih]
  | pred n ih =>
    rw [sub_eq_neg_add,zpow_add,zpow_add,Homeomorph.mul_apply,Homeomorph.mul_apply,
        zpow_neg_one,zpow_neg_one,Homeomorph.inv_apply,Homeomorph.inv_apply,J.back,ih]

def pull {A : Type} [TopologicalSpace A] (H : R.Coding A) : D.Coding A where
  sym := H.sym ∘ J.f
  cs := H.cs.comp J.co
  same x y h := (J.band x).symm.trans ((H.same _ _ h).trans (J.band y))
  sep x y h := J.inj (H.sep _ _ (by intro i; rw [← J.run,← J.run]; exact h i))

def comp (K : R.Chart S) : D.Chart S :=
  ⟨K.f ∘ J.f,K.co.comp J.co,K.inj.comp J.inj,fun x => by simp [J.act,K.act],
    fun x => by simp [K.band,J.band]⟩

lemma win {A : Type} [TopologicalSpace A] (H : R.Coding A) (n : ℕ) (x y) :
    y ∈ D.win (J.pull H) n x ↔ J.f y ∈ R.win H n (J.f x) := by
  simp only [Track.win,pull,Set.mem_ofPred,comp_apply,J.run]
end Chart
end Track

namespace Tape
variable {c d : Dye}

def leaf (c : Dye) : Track (Leaf c) where
  t := master.t.subtype (fun w => by
    change ok c w ↔ ok c (master.t w)
    exact ⟨fun h => by simpa using move h 1,fun h => by simpa using move h (-1)⟩)
  col x := x.val.1
  cc := continuous_subtype_val.fst
  step x := master.step x.val

def inc (c) : (leaf c).Chart master :=
  ⟨Subtype.val,continuous_subtype_val,Subtype.val_injective,fun _ => rfl,fun _ => rfl⟩

@[simp] lemma run (x : Leaf c) (n : ℤ) :
    (((leaf c).t ^ n) x).val = (master.t ^ n) x.val := (inc c).run n x

lemma leaf_visit (c : Dye) : (leaf c).visit := by
  rintro x U o ⟨y,j⟩
  obtain ⟨A,v,rfl⟩ := isOpen_induced_iff.mp o
  obtain ⟨_,h⟩ := hit y.property v j
  obtain ⟨m,_,w⟩ := h (fun i _ => rfl) x.property 0
  exact ⟨m,by change (((leaf c).t ^ m) x).val ∈ A; simpa only [← zpow_natCast,run] using w⟩

lemma leaf_free (a : full c) : (leaf c).free := by
  intro w i j e
  apply free_word a w.property
  dsimp only at e ⊢
  rw [← run,← run,e]

lemma leaf_infinite (a : full c) (h : rooted c) : Infinite (Leaf c) :=
  Infinite.of_injective _ (leaf_free a ⟨_,seed_ok h⟩)


def closeEnd (w u : V) := w.1 = u.1 ∧ ∃ L : ℤ, ∀ z ≥ L, w.2 z = u.2 z
def splitTail (c : Dye) := ∀ n, (true,false) ∈ tail c n

lemma twin (a : splitTail c) : ∃ u, ok c u ∧ u ≠ seed c ∧ closeEnd (seed c) u := by
  let u : V := (0,fun z => if z = 0 then (true,false) else read c z)
  refine ⟨u,fun n => ⟨0,by simp [u],?_,?_⟩,?_,rfl,1,fun z l => ?_⟩
  · intro i j _ v
    rw [add_zero] at v
    have nz : i ≠ 0 := fun e => v.2 (by simp [e])
    simp [u,nz,read_lvl c v]
  · intro i h
    rw [add_zero] at h
    by_cases l : i = 0
    · simpa [u,l] using a (n+1)
    obtain ⟨r,t⟩ := of_ne l
    exact ⟨r,le_of_not_gt (fun e => t.2 ((bd e).trans h)),by simp [u,l,read_lvl c t]⟩
  · intro e
    have := congrArg (fun y : V => y.2 0) e
    simp [u,seed,read,base] at this
  · simp [seed,u,show z ≠ 0 by omega]

lemma pin {w u : V} (a : full c) (p : ok c w) (q : ok c u) (e : closeEnd w u)
    {i} (h : w.2 i ≠ u.2 i) : closeEnd w ((master.t ^ (-i)) (seed c)) := by
  obtain ⟨_,L,v⟩ := e
  have t (m : ℕ) :
      ∃ n k, m < n ∧ Phase c w n k ∧ b m ∣ i+k := by
    obtain ⟨n,l,r⟩ := horizon (m := m) (fun z _ => a z)
    obtain ⟨k,P⟩ := valid p (show 0 < n by omega)
    obtain ⟨j,Q⟩ := valid q (show 0 < n by omega)
    have d := phase_eq P Q (L := L) (fun z zl => congrArg Prod.fst (v z zl)) r
    refine ⟨n,k,l,P,?_⟩
    by_contra b
    obtain ⟨s,o,f⟩ := approx m (i+k) b
    have g := (iff_lvl o (x := i+k) (y := i+j) (by simpa using d)).mp f
    exact h ((P.low _ _ (by omega) f).trans (Q.low _ _ (by omega) g).symm)
  rw [sh]
  constructor
  · obtain ⟨_,k,_,P,d⟩ := t 1
    change w.1 = 0 + ((-i : ℤ) : ZMod 5)
    rw [zero_add,P.col]
    exact phase_cast (n := 0) (by simpa [add_comm] using d)
  · refine ⟨i+1,fun z hz => ?_⟩
    obtain ⟨l,o⟩ := of_ne (show z + -i ≠ 0 by omega)
    obtain ⟨n,k,j,P,d⟩ := t (l+1)
    have g : lvl l (z+k) := by
      apply (iff_lvl (Nat.lt_succ_self l) _).mpr o
      rwa [show z+k-(z+ -i) = i+k by ring]
    exact (P.low _ _ (by omega) g).trans (read_lvl c o).symm


lemma close_obs {w u : Leaf c} (e : closeEnd w.val u.val) {A : Type} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {f : Leaf c → A} (co : Continuous f) :
    ∃ N : ℤ, ∀ j ≥ N, f (((leaf c).t ^ j) w) = f (((leaf c).t ^ j) u) := by
  choose n s using fun a : A => (leaf c).win_bound ((inc c).pull code)
    ((isClopen_discrete {a}).preimage co)
  obtain ⟨m,b⟩ := (finite_range n).bddAbove
  obtain ⟨r,L,h⟩ := e
  refine ⟨L+m,fun j hj => ?_⟩
  let x := ((leaf c).t ^ j) u
  apply s (f x) x rfl
  rw [(inc c).win]
  change (((leaf c).t ^ j) w).val ∈ master.win _ _ (((leaf c).t ^ j) u).val
  rw [wm,run,run,sh,sh]
  exact ⟨congrArg (· + (j : ZMod 5)) r,fun i t =>
    h (i+j) (by have := b (mem_range_self (f x)); unfold W at t;omega)⟩

lemma comm_z {g : HA (Leaf c)} (e : ∀ x, g ((leaf c).t x) = (leaf c).t (g x))
    (n : ℤ) (x) : g (((leaf c).t ^ n) x) = ((leaf c).t ^ n) (g x) :=
  congrArg (fun l : HA (Leaf c) => l x)
    ((show Commute g (leaf c).t by apply Homeomorph.ext;exact e).zpow_right n).eq

lemma close_map {g : HA (Leaf c)} (e : ∀ x, g ((leaf c).t x) = (leaf c).t (g x))
    {w u : Leaf c} (h : closeEnd w.val u.val) : closeEnd (g w).val (g u).val := by
  obtain ⟨N,b⟩ := close_obs h (code.cs.comp ((inc c).co.comp g.continuous))
  have v (j : ℤ) (l : N ≤ j) : (g w).val.1 + j = (g u).val.1 + j ∧
      (g w).val.2 j = (g u).val.2 j := by
    simpa [Function.comp_apply,code,inc,comm_z e] using b j l
  exact ⟨add_right_cancel (v N le_rfl).1,N,fun j l => (v j l).2⟩

lemma leaf_rigid (a : full c) (r : rooted c) (b : splitTail c) : (leaf c).rigid := by
  intro g e
  let w : Leaf c := ⟨_,seed_ok r⟩
  obtain ⟨z,h,n,u⟩ := twin b
  let y : Leaf c := ⟨z,h⟩
  have v := close_map e (show closeEnd w.val y.val from u)
  have ne : ∃ i, (g w).val.2 i ≠ (g y).val.2 i := by
    by_contra! f
    exact n (congrArg Subtype.val (g.injective (Subtype.ext (Prod.ext v.1 (funext f)))).symm)
  obtain ⟨i,j⟩ := ne
  let t := (leaf c).t ^ (-i)
  have l : closeEnd (g w).val (t w).val := by
    unfold t
    rw [run]
    exact pin a (g w).property (g y).property v j
  refine ⟨-i,?_⟩
  change g = t
  apply Homeomorph.ext
  intro x
  by_contra m
  obtain ⟨U,op,hu,ht⟩ := (leaf c).coding_sep ((inc c).pull code) _ _ m
  let f : Leaf c → Bool := fun x => if x ∈ U then true else false
  have cf : Continuous f := by
    unfold f
    apply Continuous.if _ continuous_const continuous_const
    intro z hz
    change z ∈ frontier U at hz
    simp [op.frontier_eq] at hz
  obtain ⟨N,d⟩ := close_obs l cf
  let B := g ⁻¹' U ∩ t ⁻¹' Uᶜ
  have ob : IsOpen B := (op.2.preimage g.continuous).inter (op.compl.2.preimage t.continuous)
  obtain ⟨k,hh⟩ := leaf_visit c (((leaf c).t ^ N) w) B ob ⟨x,hu,ht⟩
  rw [← zpow_natCast,(leaf c).tz] at hh
  have h2 := d (k+N) (by omega)
  rw [← comm_z e,← comm_z (g := t) (fun x => by
    exact congrArg (fun m : HA (Leaf c) => m x) ((Commute.refl (leaf c).t).zpow_left (-i)).eq)] at h2
  have a1 : g (((leaf c).t ^ ((k:ℤ)+N)) w) ∈ U := hh.1
  have a2 : t (((leaf c).t ^ ((k:ℤ)+N)) w) ∉ U := hh.2
  simp [f,a1,a2] at h2


def erase (w : V) : V := (w.1,fun i => ((w.2 i).1,false))

lemma erase_cont : Continuous erase := by unfold erase; fun_prop

lemma erase_eq {w u : V} : erase w = erase u ↔ w.1 = u.1 ∧ ∀ i, (w.2 i).1 = (u.2 i).1 := by
  simp [erase,funext_iff]

lemma erase_step {w u : V} (h : erase w = erase u) :
    erase (master.t w) = erase (master.t u) := by
  obtain ⟨r,t⟩ := erase_eq.mp h
  rw [← zpow_one master.t,erase_eq,sh,sh]
  exact ⟨congrArg (· + ((1 : ℤ) : ZMod 5)) r, fun _ => t _⟩

lemma erase_cover {w : V} (h : ok c w) (root : rooted c) (r : rooted d) (e : ∀ i, (c i).1 = (d i).1) :
    ∃ u, ok d u ∧ erase w = erase u := by
  let A := range (fun y : Leaf d => erase y.val)
  have o : IsClosed A := (isCompact_range (erase_cont.comp
    (show Continuous (fun y : Leaf d => y.val) from continuous_subtype_val))).isClosed
  suffices erase w ∈ A by
    obtain ⟨u,p⟩ := this
    exact ⟨_,u.property,p.symm⟩
  by_contra j
  obtain ⟨n,f⟩ := hit h (o.isOpen_compl.preimage erase_cont) j
  obtain ⟨k,_,t⟩ := f (fun i _ => rfl) (seed_ok root) 0
  rw [← zpow_natCast] at t
  apply t
  refine ⟨⟨_,move (seed_ok r) (k:ℤ)⟩,?_⟩
  change erase ((master.t ^ (k:ℤ)) (seed d)) = _
  rw [erase_eq,sh,sh]
  refine ⟨rfl,fun i => ?_⟩
  change (read d (i+k)).1 = (read c (i+k)).1
  unfold read
  split_ifs
  · exact (e _).symm
  · rfl

def marked (c : Dye) := ∃ n, (∀ i < n, active c i) ∧ ∀ i ≥ n, (c i).2 = false

lemma erase_inj {w u : V} (r : marked c) (p : ok c w) (q : ok c u) (a : erase w = erase u) :
    w = u := by
  obtain ⟨n,t,s⟩ := r
  obtain ⟨e,y⟩ := erase_eq.mp a
  obtain ⟨m,l,big⟩ := horizon t
  obtain ⟨k,P⟩ := valid p (show 0 < m by omega)
  obtain ⟨j,Q⟩ := valid q (show 0 < m by omega)
  have d := phase_eq P Q (L := 0) (fun i _ => y i) big
  apply Prod.ext e
  funext i
  by_cases g : b n ∣ i+k
  · have h : ∀ {x z}, Phase c x m z → b n ∣ i+z → (x.2 i).2 = false := by
      intro x z v r
      by_cases a : b m ∣ i+z
      · obtain ⟨u,w,e⟩ := v.high i a
        rw [← e,s _ (by omega)]
      obtain ⟨u,o,b⟩ := approx _ _ a
      rw [v.low _ _ o b,s u (by by_contra e;exact b.2 ((bd (by omega)).trans r))]
    exact Prod.ext (y _) ((h P g).trans (h Q ((iff_dvd (x := i+k) (y := i+j)
      (by simpa using d)).mp g)).symm)
  obtain ⟨z,r,lvl⟩ := approx _ _ g
  have l2 := (iff_lvl r (x := i+k) (y := i+j) (by simpa using d)).mp lvl
  rw [P.low _ _ (by omega) lvl,Q.low _ _ (by omega) l2]


end Tape
end Ferov
end

/-! ## 4. Finite approximations and complementary families of sheets over Cantor space -/

open Set Filter Function Topology
noncomputable section
namespace Ferov
open scoped Classical
namespace Deck
open Tape


/- A six-letter block has first bits 0,1,0,1,x,1. The middle two positions
   carry a mark precisely in the first j blocks. -/
abbrev Cant := ℕ → Bool

def bit (a : Cant) (i : ℕ) : Bool :=
  if i%6 = 4 then a (i/6) else decide (i%6%2 = 1)
def ink (a : Cant) (j : ℕ∞) (i : ℕ) : Ink :=
  (bit a i,decide (((i/6 : ℕ) : ℕ∞) < j ∧ (i%6 = 2 ∨ i%6 = 3)))
def paint (a : Cant) (m j : ℕ∞) (i : ℕ) : Ink :=
  if ((i/6 : ℕ) : ℕ∞) < m then ink a j i else base

variable {a a' : Cant} {m m' j j' : ℕ∞}

lemma at0 (a : Cant) (k : ℕ) (h : (k : ℕ∞) < m) (j : ℕ∞) :
    paint a m j (6*k) = base := by
  simp [paint,ink,bit,base,h]
lemma at1 (a : Cant) (k : ℕ) (h : (k : ℕ∞) < m) (j : ℕ∞) :
    paint a m j (6*k+1) = (true,false) := by
  simp [paint,ink,bit,show (6*k+1)/6=k by omega,show (6*k+1)%6=1 by omega,h]
lemma at2 (a : Cant) (k : ℕ) (h : (k : ℕ∞) < m) (j : ℕ∞) :
    paint a m j (6*k+2) = (false,decide ((k : ℕ∞) < j)) := by
  simp [paint,ink,bit,show (6*k+2)/6=k by omega,show (6*k+2)%6=2 by omega,h]
lemma at3 (a : Cant) (k : ℕ) (h : (k : ℕ∞) < m) (j : ℕ∞) :
    paint a m j (6*k+3) = (true,decide ((k : ℕ∞) < j)) := by
  simp [paint,ink,bit,show (6*k+3)/6=k by omega,show (6*k+3)%6=3 by omega,h]
lemma at4 (a : Cant) (k : ℕ) (h : (k : ℕ∞) < m) (j : ℕ∞) :
    paint a m j (6*k+4) = (a k,false) := by
  simp [paint,ink,bit,show (6*k+4)/6=k by omega,show (6*k+4)%6=4 by omega,h]
lemma at5 (a : Cant) (k : ℕ) (h : (k : ℕ∞) < m) (j : ℕ∞) :
    paint a m j (6*k+5) = (true,false) := by
  simp [paint,ink,bit,show (6*k+5)/6=k by omega,show (6*k+5)%6=5 by omega,h]

lemma root (a : Cant) (m j : ℕ∞) : rooted (paint a m j) := by
  intro k
  refine ⟨6*k,by omega,?_⟩
  by_cases h : (k : ℕ∞) < m
  · exact at0 _ _ h _
  · simp [paint,h]
lemma splitting (a : Cant) (j : ℕ∞) : splitTail (paint a ⊤ j) :=
  fun k => ⟨6*k+1,by omega,at1 _ _ (ENat.natCast_lt_top k) _⟩

lemma active_at {i : ℕ} (h : ((i/6:ℕ) : ℕ∞) < m) : active (paint a m j) i := by
  by_cases b : (paint a m j i).1 = true
  · obtain ⟨r,l,y⟩ := root a m j (i+1)
    exact ⟨r,l,by simp [b,y,base]⟩
  · refine ⟨6*(i/6)+5,?_,by simpa [at5 a _ h j] using Ne.symm b⟩
    by_contra l
    have d : i = 6*(i/6)+5 := by omega
    apply b
    exact congrArg Prod.fst ((congrArg (paint a m j) d).trans (at5 a _ h j))

lemma paint_full (a : Cant) (j : ℕ∞) : full (paint a ⊤ j) :=
  fun _ => active_at (ENat.natCast_lt_top _)

lemma past (a : Cant) (j : ℕ∞) {k i : ℕ} (h : 6*k ≤ i) : paint a k j i = base := by
  have v : ¬((i/6 : ℕ) : ℕ∞) < k := not_lt.mpr (by exact_mod_cast (show k ≤ i/6 by omega))
  simp [paint,v]

lemma paint_stop (a : Cant) (j : ℕ∞) {k : ℕ} (h : 0 < k) : stopped (paint a k j) (6*k) := by
  refine ⟨by omega,fun i t => active_at ?_,fun i l => past a j l⟩
  exact_mod_cast (show i/6 < k by omega)

lemma paint_good (a : Cant) (j : ℕ∞) (h : 0 < m) : good (paint a m j) := by
  cases m with
  | top => exact Or.inl (paint_full _ _)
  | coe k => exact Or.inr ⟨_,paint_stop _ _ (by exact_mod_cast h)⟩


lemma plain {k i : ℕ} (a : Cant) (m : ℕ∞) (h : 6*k ≤ i) : (paint a m k i).2 = false := by
  have v : ¬((i/6 : ℕ) : ℕ∞) < k := not_lt.mpr (by exact_mod_cast (show k ≤ i/6 by omega))
  unfold paint
  split <;> simp [ink,v]

lemma paint_marked (a : Cant) {k : ℕ} (h : (k : ℕ∞) ≤ m) : marked (paint a m k) := by
  refine ⟨6*k,fun i t => active_at (lt_of_lt_of_le ?_ h),fun _ l => plain a m l⟩
  exact_mod_cast (show i/6 < k by omega)

lemma first (a : Cant) (m j j' : ℕ∞) (i) : (paint a m j i).1 = (paint a m j' i).1 := by
  unfold paint
  split <;> rfl

lemma enat_ext (h : ∀ k : ℕ, (k : ℕ∞) < m ↔ (k : ℕ∞) < m') : m = m' := by
  rcases lt_trichotomy m m' with l|l|l
  · lift m to ℕ using (ne_of_lt (lt_of_lt_of_le l le_top))
    exact (lt_irrefl _ ((h _).mpr l)).elim
  · exact l
  · lift m' to ℕ using (ne_of_lt (lt_of_lt_of_le l le_top))
    exact (lt_irrefl _ ((h _).mp l)).elim

lemma length_test (a : Cant) (m j : ℕ∞) (k : ℕ) :
    (k : ℕ∞) < m ↔ (paint a m j (6*k+1)).1 = true := by
  by_cases h : (k : ℕ∞) < m
  · simp [at1 _ _ h _,h]
  · simp [paint,base,show (6*k+1)/6=k by omega,h]

lemma mark_test (a : Cant) (k : ℕ) (h : j ≤ m) :
    (k : ℕ∞) < j ↔ (paint a m j (6*k+2)).2 = true := by
  by_cases z : (k : ℕ∞) < m
  · simp [at2 a _ z j]
  · simp [paint,base,show (6*k+2)/6=k by omega,z,show ¬(k : ℕ∞) < j from
      fun e => z (e.trans_le h)]

lemma paint_inj (h : j ≤ m) (h' : j' ≤ m') (e : paint a m j = paint a' m' j') :
    m = m' ∧ j = j' ∧ (m = ⊤ → a = a') := by
  refine ⟨enat_ext (fun i => ?_),enat_ext (fun i => ?_),fun t => ?_⟩
  · rw [length_test a m j i,e,← length_test]
  · rw [mark_test a i h,e,← mark_test a' i h']
  · have v : m = m' := enat_ext (fun i => by rw [length_test a m j i,e,← length_test])
    subst m'
    subst m
    funext i
    have s := congrArg (fun f : Dye => (f (6*i+4)).1) e
    simpa [at4 _ _ (ENat.natCast_lt_top _) _] using s


variable {P : Type} [TopologicalSpace P]

lemma isolated (k : ℕ) : IsClopen {(k : ℕ∞)} :=
  ⟨isClosed_singleton,ENat.isOpen_singleton (ENat.natCast_ne_top _)⟩

lemma upper (k : ℕ) : IsClopen (Ioi (k : ℕ∞)) := by
  have e : Ioi (k : ℕ∞) = Ici ((k+1 : ℕ) : ℕ∞) := by
    ext u
    rw [mem_Ioi,mem_Ici]
    by_cases h : u = ⊤
    · simp [h]
    lift u to ℕ using h
    rw [ENat.natCast_lt_natCast,ENat.natCast_le_natCast];omega
  exact ⟨e.symm ▸ isClosed_Ici,isOpen_Ioi⟩

lemma ev_equal {A : Type} [TopologicalSpace A] [DiscreteTopology A] {f : P → A}
    (h : Continuous f) (p : P) : ∀ᶠ q in 𝓝 p, f q = f p :=
  (h.continuousAt (x := p)).preimage_mem_nhds (isOpen_discrete _ |>.mem_nhds (mem_singleton _))

lemma ev_nat {f : P → ℕ∞} (h : Continuous f) {p : P} {k : ℕ} (e : f p = k) :
    ∀ᶠ q in 𝓝 p, f q = k :=
  ((isolated k).2.preimage h).mem_nhds e

lemma continuous_paint {x : P → Cant} {n s : P → ℕ∞} (a : Continuous x)
    (b : Continuous n) (d : Continuous s) (i : ℕ) :
    Continuous (fun p => paint (x p) (n p) (s p) i) := by
  have f : Continuous (fun p => bit (x p) i) := by
    unfold bit
    split
    · exact (continuous_apply _).comp a
    · exact continuous_const
  have g : Continuous (fun p => decide (((i/6 : ℕ) : ℕ∞) < s p ∧
      (i%6 = 2 ∨ i%6 = 3))) := by
    have u : IsClopen {p | ((i/6 : ℕ) : ℕ∞) < s p ∧ (i%6 = 2 ∨ i%6 = 3)} := by
      by_cases t : i%6 = 2 ∨ i%6 = 3
      · simp only [t,and_true]
        exact (upper (i/6)).preimage d
      · simp [t,isClopen_empty]
    have e (p : P) : decide (((i/6 : ℕ) : ℕ∞) < s p ∧ (i%6 = 2 ∨ i%6 = 3)) =
        if ((i/6 : ℕ) : ℕ∞) < s p ∧ (i%6 = 2 ∨ i%6 = 3) then true else false := by simp
    simp_rw [e]
    apply Continuous.if _ continuous_const continuous_const
    intro z hz
    rw [u.frontier_eq] at hz
    exact False.elim hz
  unfold paint ink
  apply Continuous.if _ (f.prodMk g) continuous_const
  intro z hz
  change z ∈ frontier (n ⁻¹' Ioi ((i/6:ℕ):ℕ∞)) at hz
  simp [((upper (i/6)).preimage b).frontier_eq] at hz

lemma everyColor (a : Cant) (n : ℕ) (v : Ink) : v ∈ tail (paint a ⊤ ⊤) n := by
  have h := ENat.natCast_lt_top n
  rcases v with ⟨_ | _,_ | _⟩
  · exact root _ _ _ n
  · exact ⟨6*n+2,by omega,by simp [at2 a n h ⊤]⟩
  · exact splitting a _ n
  · exact ⟨6*n+3,by omega,by simp [at3 a n h ⊤]⟩


lemma paint_stable {x : P → Cant} {n s : P → ℕ∞} (a : Continuous x)
    (b : Continuous n) (d : Continuous s) :
    Stable (fun p => paint (x p) (n p) (s p)) := by
  let C := fun p => paint (x p) (n p) (s p)
  have h (i) : Continuous (fun p => C p i) := continuous_paint a b d i
  refine ⟨h,fun r v => ?_,fun p => root _ _ _⟩
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro p hp
  change v ∉ tail (C p) r at hp
  have bd : ∃ N : ℕ, ∀ᶠ q in 𝓝 p, ∀ i ≥ N, C q i ≠ v := by
    by_cases t : n p = ⊤
    · by_cases u : s p = ⊤
      · exact (hp (by simpa [C,t,u] using everyColor (x p) r v)).elim
      obtain ⟨k,ek⟩ : ∃ k : ℕ, s p = k := by obtain ⟨i,e⟩ := ENat.ne_top_iff_exists.mp u;exact ⟨i,e.symm⟩
      have nv : v.2 = true := by
        rcases v with ⟨_ | _,_ | _⟩
        · exact (hp (root _ _ _ _)).elim
        · rfl
        · exact (hp (by simpa [C,t] using splitting (x p) (s p) r)).elim
        · rfl
      refine ⟨6*k,?_⟩
      filter_upwards [ev_nat d ek] with q eq i hi e
      rw [← e] at nv
      simp [C,eq,plain _ _ hi] at nv
    · obtain ⟨k,ek⟩ : ∃ k : ℕ, n p = k := by obtain ⟨i,e⟩ := ENat.ne_top_iff_exists.mp t;exact ⟨i,e.symm⟩
      have nv : v ≠ base := fun e => hp (e.symm ▸ root _ _ _ _)
      refine ⟨6*k,?_⟩
      filter_upwards [ev_nat b ek] with q eq i hi e
      apply nv
      rw [← e]
      simp only [C,eq,past _ _ hi]
  obtain ⟨N,f⟩ := bd
  have v1 : ∀ᶠ q in 𝓝 p, ∀ i ∈ Finset.range N, C q i = C p i :=
    (eventually_all_finset _).mpr fun i _ => ev_equal (h i) p
  filter_upwards [f,v1] with q f e
  rintro ⟨i,hi,hv⟩
  rcases lt_or_ge i N with l|l
  · exact hp ⟨i,hi,(e _ (Finset.mem_range.mpr l)).symm.trans hv⟩
  · exact f i l hv

/- Make a countable family of open tests clopen by passing to a Cantor copy. -/
lemma thin_parameters {I : Type} [Countable I] (U : I → Set Cant) (o : ∀ i, IsOpen (U i)) :
    ∃ a : Cant → Cant, Continuous a ∧ Injective a ∧ ∀ i, IsClopen (a ⁻¹' U i) := by
  have pol : PolishSpace Cant := by
    let := TopologicalSpace.metrizableSpaceMetric Cant
    infer_instance
  choose t h p c _ using fun i => (o i).isClopenable
  obtain ⟨s,l,k,r⟩ := PolishSpace.exists_polishSpace_forall_le t h p
  have un : ¬ (univ : Set Cant).Countable := by
    intro u
    have := Set.countable_univ_iff.mp u
    obtain ⟨z,hz⟩ := exists_surjective_nat Cant
    obtain ⟨i,hi⟩ := hz (fun n => !(z n n))
    exact Bool.not_ne_self _ (congrFun hi i).symm
  obtain ⟨a,_,f,g⟩ := @IsClosed.exists_nat_bool_injection_of_not_countable Cant s r univ
    (by exact @isClosed_univ Cant s) un
  have co : @Continuous Cant Cant Pi.topologicalSpace Pi.topologicalSpace a := by
    apply continuous_def.mpr
    intro V hv
    exact @Continuous.isOpen_preimage Cant Cant Pi.topologicalSpace s a f V (k V hv)
  refine ⟨a,co,g,fun i => ⟨?_,?_⟩⟩
  · have hci : IsClosed[s] (U i) := (c i).mono (l i)
    exact @IsClosed.preimage Cant Cant Pi.topologicalSpace s a f (U i) hci
  · exact @Continuous.isOpen_preimage Cant Cant Pi.topologicalSpace Pi.topologicalSpace a co (U i) (o i)


/- Addresses and the isolated approximations to them. -/
def enum (n : ℕ) : Cant := TopologicalSpace.denseSeq Cant (Nat.unpair n).1
def validKey (x : ℕ∞ × Cant) := ∀ n : ℕ, x.1 = n → x.2 = enum n
abbrev Key := {x : ℕ∞ × Cant // validKey x}
def num (p : Key) := p.val.1
def addr (p : Key) := p.val.2
lemma num_cont : Continuous num := continuous_subtype_val.fst
lemma addr_cont : Continuous addr := continuous_subtype_val.snd

instance keyCompact : CompactSpace Key := by
  suffices IsClosed {p | validKey p} from isCompact_iff_compactSpace.mp this.isCompact
  apply closed_all
  intro n
  have e : {p : ℕ∞ × Cant | p.1 = n → p.2 = enum n} =
      (Prod.fst ⁻¹' {(n:ℕ∞)})ᶜ ∪ (Prod.snd ⁻¹' {enum n}) := by ext; simp [imp_iff_not_or]
  rw [e]
  exact ((isolated n).2.preimage continuous_fst).isClosed_compl.union
    (isClosed_singleton.preimage continuous_snd)

def far (x : Cant) : Key := ⟨(⊤,x),fun n e => (ENat.natCast_ne_top n e.symm).elim⟩
def near (n : ℕ) : Key := ⟨(n,enum n),fun i e => by
  change (n:ℕ∞) = i at e
  rw [show i=n by exact_mod_cast e.symm]⟩

lemma key_eq {p q : Key} (e : num p = num q) (a : num p = ⊤ → addr p = addr q) : p = q := by
  apply Subtype.ext
  apply Prod.ext e
  by_cases t : num p = ⊤
  · exact a t
  obtain ⟨k,h⟩ : ∃ k : ℕ, num p = k := by obtain ⟨i,e⟩ := ENat.ne_top_iff_exists.mp t;exact ⟨i,e.symm⟩
  exact (p.property k h).trans (q.property k (e.symm.trans h)).symm

lemma far_cont : Continuous far := (continuous_const.prodMk continuous_id).subtype_mk _
lemma key_near (p : Key) {n : ℕ} (a : num p = n) : p = near n :=
  key_eq a (fun e => (ENat.natCast_ne_top n (a.symm.trans e)).elim)

lemma key_far (p : Key) (a : num p = ⊤) : p = far (addr p) := key_eq a (fun _ => rfl)

lemma key_isolated (n : ℕ) : IsClopen {near n} := by
  have e : {near n} = num ⁻¹' {(n : ℕ∞)} :=
    Set.ext fun p => ⟨fun h => by rw [show p = near n from h];rfl,fun h => key_near p h⟩
  rw [e]
  exact (isolated n).preimage num_cont

lemma dense_near : DenseRange near := by
  intro p
  by_cases h : num p = ⊤
  · rw [mem_closure_iff]
    intro U o j
    obtain ⟨S,s,e⟩ := isOpen_induced_iff.mp o
    have v : (⊤,addr p) ∈ S := by
      rw [← e] at j
      change (num p,addr p) ∈ S at j
      rwa [h] at j
    obtain ⟨A,B,t,ob,a,b,sub⟩ := isOpen_prod_iff.mp s (⊤ : ℕ∞) (addr p) v
    obtain ⟨L,l⟩ := eventually_atTop.1
      (ENat.tendsto_natCast_nhds_top.eventually (t.mem_nhds a))
    obtain ⟨y,hy,k,rfl⟩ := mem_closure_iff.mp (TopologicalSpace.denseRange_denseSeq Cant (addr p)) B ob b
    refine ⟨near (Nat.pair k L),?_,mem_range_self _⟩
    rw [← e]
    exact sub ⟨l _ (Nat.right_le_pair _ _),by simpa [near,enum] using hy⟩
  · obtain ⟨n,t⟩ : ∃ n : ℕ, num p = n := by obtain ⟨i,e⟩ := ENat.ne_top_iff_exists.mp h;exact ⟨i,e.symm⟩
    exact subset_closure ⟨n,(key_near _ t).symm⟩


/- On side s, indices 0 and 1 are permanent. Index i+2 belongs to that side
   exactly over addresses with ith bit s, once there is room for it. -/
def eligible (s : Bool) (p : Key) (j : ℕ∞) : Prop :=
  j ≤ num p + 2 ∧ ∀ i : ℕ, j = ((i+2 : ℕ) : ℕ∞) → addr p i = s
abbrev Label (s : Bool) := {z : Key × ℕ∞ // eligible s z.1 z.2}
variable {s : Bool}

def key (d : Label s) := d.val.1
def idx (d : Label s) := d.val.2
lemma key_cont : Continuous (key (s := s)) := continuous_subtype_val.fst
lemma idx_cont : Continuous (idx (s := s)) := continuous_subtype_val.snd

lemma label_eq {d e : Label s} (a : key d = key e) (b : idx d = idx e) : d = e :=
  Subtype.ext (Prod.ext a b)

lemma idx_le (d : Label s) : idx d ≤ num (key d)+2 := d.property.1
lemma sided (d : Label s) {i : ℕ} (e : idx d = ((i+2 : ℕ) : ℕ∞)) :
    addr (key d) i = s := d.property.2 _ e

instance labelCompact (s : Bool) : CompactSpace (Label s) := by
  have z : IsClosed {p : Key × ℕ∞ | p.2 ≤ num p.1 + 2} :=
    isClosed_le continuous_snd ((num_cont.comp continuous_fst).add continuous_const)
  have u : IsClosed {p : Key × ℕ∞ | ∀ i : ℕ, p.2 = ((i+2 : ℕ) : ℕ∞) → addr p.1 i = s} := by
    apply closed_all
    intro i
    simp_rw [imp_iff_not_or]
    have h : IsClosed {p : Key × ℕ∞ | p.2 ≠ ((i+2 : ℕ) : ℕ∞)} :=
      ((isolated (i+2)).2.preimage continuous_snd).isClosed_compl
    exact h.union (isClosed_eq ((continuous_apply i).comp (addr_cont.comp continuous_fst))
      continuous_const)
  exact isCompact_iff_compactSpace.mp (z.inter u).isCompact

lemma key_filter (s : Bool) (j : ℕ) : IsClopen {p : Key | eligible s p j} := by
  match j with
  | 0 =>
    have e : {p : Key | eligible s p 0} = univ := by
      apply Set.eq_univ_of_forall
      intro p
      exact ⟨by simp,fun i h => by have : 0 = i+2 := by exact_mod_cast h
                                   omega⟩
    simpa [Nat.cast_zero,e] using (isClopen_univ : IsClopen (univ : Set Key))
  | 1 =>
    have e : {p : Key | eligible s p 1} = univ := by
      apply Set.eq_univ_of_forall
      intro p
      refine ⟨le_trans (by decide : (1:ℕ∞) ≤ 2) (le_add_self),fun i h => ?_⟩
      have : 1 = i+2 := by exact_mod_cast h
      omega
    simp only [Nat.cast_one,e]
    exact isClopen_univ
  | i+2 =>
    have v : IsClopen (Ici ((i+2 : ℕ) : ℕ∞)) := by
      convert upper (i+1) using 1
      ext y
      rw [mem_Ici,mem_Ioi]
      by_cases e : y = ⊤
      · simp [e]
      lift y to ℕ using e
      rw [ENat.natCast_le_natCast,ENat.natCast_lt_natCast]
      omega
    have eq : {p : Key | eligible s p ((i+2 : ℕ) : ℕ∞)} =
        (fun p => num p + 2) ⁻¹' Ici ((i+2 : ℕ) : ℕ∞) ∩
        (fun p => addr p i) ⁻¹' {s} := by
      ext p
      refine ⟨fun h => ⟨h.1,h.2 _ rfl⟩,fun h => ⟨h.1,fun k he => ?_⟩⟩
      have u : i+2 = k+2 := by exact_mod_cast he
      obtain rfl : i = k := by omega
      exact h.2
    rw [eq]
    exact (v.preimage (num_cont.add continuous_const)).inter
      ((isClopen_discrete _).preimage ((continuous_apply _).comp addr_cont))

def dye (a : Cant → Cant) (d : Label s) : Dye :=
  paint (a (addr (key d))) (num (key d)+2) (idx d)
lemma dye_good (a : Cant → Cant) (d : Label s) : good (dye a d) :=
  paint_good _ _ (by exact lt_of_lt_of_le (by decide : (0:ℕ∞) < 2) le_add_self)
lemma dye_stable {a : Cant → Cant} (h : Continuous a) :
    Stable (dye (s := s) a) :=
  paint_stable (h.comp (addr_cont.comp key_cont)) ((num_cont.comp key_cont).add continuous_const)
    idx_cont

lemma dye_inj {a : Cant → Cant} (h : Injective a) : Injective (dye (s := s) a) := by
  intro d e u
  obtain ⟨f,g,k⟩ := paint_inj (a := a (addr (key d))) (a' := a (addr (key e)))
    (idx_le d) (idx_le e) u
  have v : num (key d) = num (key e) := le_antisymm
    ((ENat.add_le_add_iff_right (by decide : (2:ℕ∞) ≠ ⊤)).mp f.le)
    ((ENat.add_le_add_iff_right (by decide : (2:ℕ∞) ≠ ⊤)).mp f.ge)
  exact label_eq (key_eq v (fun t => h (k (by simp [t])))) g


/- Density, finite orbits of indices, and the two permanent labels. -/
def short (d : Label s) := num (key d) ≠ ⊤
def few (s : Bool) (x : Cant) := ∃ M : ℕ, ∀ i ≥ M, x i ≠ s
def small (s : Bool) (p : Key) := num p ≠ ⊤ ∨ few s (addr p)

lemma top_key (d : Label s) (u : idx d = ⊤) : num (key d) = ⊤ := by
  by_contra z
  obtain ⟨k,t⟩ := ENat.ne_top_iff_exists.mp z
  have h := idx_le d
  rw [u,← t] at h
  have v : (k:ℕ∞) + 2 < ⊤ := by simpa using ENat.natCast_lt_top (k+2)
  exact (not_le.mpr v) h

lemma short_isolated {d : Label s} (u : short d) : IsClopen {d} := by
  obtain ⟨n,h⟩ := ENat.ne_top_iff_exists.mp u
  obtain ⟨i,e⟩ := ENat.ne_top_iff_exists.mp (show idx d ≠ ⊤ from fun p => u (top_key d p))
  have y : {d} = key ⁻¹' {near n} ∩ idx ⁻¹' {(i:ℕ∞)} := by
    ext p
    refine ⟨fun f => ?_,fun f => label_eq (f.1.trans (key_near _ h.symm).symm) (f.2.trans e)⟩
    obtain rfl : p = d := f
    exact ⟨key_near _ h.symm,e.symm⟩
  rw [y]
  exact ((key_isolated n).preimage key_cont).inter ((isolated i).preimage idx_cont)

lemma dense_short (s : Bool) : Dense {d : Label s | short d} := by
  let S := {d : Label s | short d}
  have first (d : Label s) (v : idx d ≠ ⊤) : d ∈ closure S := by
    obtain ⟨j,e⟩ := ENat.ne_top_iff_exists.mp v
    rw [mem_closure_iff]
    intro U o a
    obtain ⟨B,b,rfl⟩ := isOpen_induced_iff.mp o
    let f := fun p : Key => (p,(j : ℕ∞))
    have t : key d ∈ f ⁻¹' B ∩ {p | eligible s p j} := by
      have i : f (key d) = d.val := Prod.ext rfl e
      exact ⟨by change f (key d) ∈ B;rwa [i], by rw [e]; exact d.property⟩
    have g := (b.preimage (show Continuous f from continuous_id.prodMk continuous_const)).inter
      (key_filter s j).2
    obtain ⟨_,⟨y,z⟩,n,rfl⟩ := mem_closure_iff.mp (dense_near (key d)) _ g t
    exact ⟨⟨f (near n),z⟩,y,ENat.natCast_ne_top n⟩
  intro d
  by_cases a : idx d = ⊤
  · let f (n : ℕ) : Cant := fun i => if i = n then s else addr (key d) i
    have co : Tendsto f atTop (𝓝 (addr (key d))) := by
      rw [tendsto_pi_nhds]
      intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop i] with n hn
      simp [f,hn.ne]
    have u : Tendsto (fun n : ℕ => ((n+2:ℕ) : ℕ∞)) atTop (𝓝 (idx d)) := by
      rw [a,ENat.tendsto_nhds_top_iff_natCast_lt]
      intro m
      filter_upwards [eventually_gt_atTop m] with n hn
      exact_mod_cast (show m < n+2 by omega)
    have good (n : ℕ) : eligible s (far (f n)) ((n+2:ℕ) : ℕ∞) := by
      refine ⟨by simp [num,far],fun i e => ?_⟩
      have : n+2 = i+2 := by exact_mod_cast e
      simp [addr,far,f,show i=n by omega]
    let l (n : ℕ) : Label s := ⟨(far (f n),((n+2:ℕ) : ℕ∞)), good n⟩
    have t : Tendsto l atTop (𝓝 d) := by
      apply tendsto_subtype_rng.mpr
      have k := far_cont.continuousAt.tendsto.comp co
      rw [← key_far (key d) (top_key d a)] at k
      exact k.prodMk_nhds u
    exact isClosed_closure.mem_of_tendsto t (Eventually.of_forall fun n =>
      first (l n) (ENat.natCast_ne_top (n+2)))
  exact first d a

lemma finite_sheets {p : Key} (h : small s p) : {d : Label s | key d = p}.Finite := by
  have q : ∃ N : ℕ, ∀ d : Label s, key d = p → idx d ≠ ⊤ → idx d ≤ (N : ℕ∞) := by
    rcases h with a|⟨M,a⟩
    · obtain ⟨k,e⟩ := ENat.ne_top_iff_exists.mp a
      refine ⟨k+2,fun d l _ => ?_⟩
      simpa [l,← e] using idx_le d
    refine ⟨M+2,fun d l r => ?_⟩
    obtain ⟨i,hi⟩ := ENat.ne_top_iff_exists.mp r
    rw [← hi,ENat.natCast_le_natCast]
    by_contra z
    have e : i = i-2+2 := by omega
    have x := sided d (i := i-2) (by rw [← hi,← e])
    rw [l] at x
    exact a _ (by omega) x
  obtain ⟨N,u⟩ := q
  apply Set.Finite.of_finite_image (f := idx)
  · apply ((finite_Iic N).image (fun n : ℕ => (n:ℕ∞))).insert ⊤ |>.subset
    rintro _ ⟨d,l,rfl⟩
    by_cases t : idx d = ⊤
    · exact Or.inl t
    obtain ⟨k,v⟩ := ENat.ne_top_iff_exists.mp t
    exact Or.inr ⟨k,ENat.natCast_le_natCast.mp (v.symm ▸ u d l t),v⟩
  · exact fun _ a _ b e => label_eq (Eq.trans a (Eq.symm b)) e


lemma approach {d : Label s} (h : num (key d) = ⊤) :
    ∃ f : ℕ → Label s, Tendsto f atTop (𝓝 d) ∧
      ∀ n, num (key (f n)) = ⊤ ∧ idx (f n) = idx d ∧ small s (key (f n)) := by
  let x (n : ℕ) : Cant := fun i =>
    if i < n ∨ idx d = ((i+2:ℕ):ℕ∞) then addr (key d) i else !s
  have a (n) : eligible s (far (x n)) (idx d) := by
    refine ⟨by simp [far,num],fun i u => ?_⟩
    change x n i = s
    unfold x
    rw [if_pos (Or.inr u),sided d u]
  let f := fun n => (⟨(far (x n),idx d),a n⟩ : Label s)
  refine ⟨f,?_,fun n => ⟨rfl,rfl,Or.inr ?_⟩⟩
  · have u : Tendsto x atTop (𝓝 (addr (key d))) := by
      rw [tendsto_pi_nhds]
      intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop i] with m hm
      simp [x,hm]
    apply tendsto_subtype_rng.mpr
    have k := far_cont.continuousAt.tendsto.comp u
    rw [← key_far _ h] at k
    exact k.prodMk_nhds tendsto_const_nhds
  · refine ⟨max n (idx d).toNat,fun i l => ?_⟩
    have m : idx d ≠ ((i+2:ℕ):ℕ∞) := by
      intro u
      rw [u,ENat.toNat_natCast] at l
      omega
    change x n i ≠ s
    unfold x
    rw [if_neg (not_or.mpr ⟨by omega,m⟩)]
    exact Bool.not_ne_self _

lemma limit_dye (a : Cant → Cant) {d : Label s} (h : ¬ short d) :
    dye a d = paint (a (addr (key d))) ⊤ (idx d) := by
  simp [dye,show num (key d) = ⊤ from not_ne_iff.mp h]

lemma finite_dye (a : Cant → Cant) {d : Label s} {n : ℕ} (h : num (key d) = n) :
    stopped (dye a d) (6*(n+2)) := by
  rw [dye,h]
  simpa using paint_stop (a (addr (key d))) (idx d) (k := n+2) (by omega)

lemma key_size (a : Cant → Cant) {d e : Label s} (hd : short d)
    (f : Leaf (dye a d) ≃ Leaf (dye a e)) : key d = key e := by
  obtain ⟨m,p⟩ := ENat.ne_top_iff_exists.mp hd
  have w := stop_size (finite_dye a (d := d) p.symm)
  have g := Nat.card_congr f
  rw [w] at g
  by_cases v : short e
  · obtain ⟨n,q⟩ := ENat.ne_top_iff_exists.mp v
    rw [stop_size (finite_dye a (d := e) q.symm)] at g
    have u : 6*(m+2) = 6*(n+2) := Nat.pow_right_injective (by decide : 1 < 5) g
    have : m = n := by omega
    subst n
    exact (key_near _ p.symm).trans (key_near _ q.symm).symm
  · have l : Infinite (Leaf (dye a e)) := by
      rw [limit_dye _ v]
      exact leaf_infinite (paint_full _ _) (root _ _ _)
    rw [Nat.card_eq_zero_of_infinite] at g
    exact (by have : 0 < 5 ^ (6*(m+2)) := by positivity
              omega)

lemma perm_key (a : Cant → Cant) {f : Label s → Label s} (co : Continuous f)
    (e : ∀ d, Nonempty (Leaf (dye a d) ≃ Leaf (dye a (f d)))) (d : Label s) :
    key d = key (f d) := by
  have eq := Continuous.ext_on (dense_short s) key_cont (key_cont.comp co)
    (fun x h => key_size a h (e x).some)
  exact congrFun eq d


end Deck
end Ferov
end

/-! ## 5. Restriction, gluing, a simultaneous choice of parameters and detection on one side -/

open Set Filter Function Topology
noncomputable section
namespace Ferov
open scoped Classical
namespace Track
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]


namespace Chart
variable {D : Track X} {R : Track Y} {S : Track Z} (J : D.Chart R)
  {g g' : HA X} {h h' : HA Y} {U : Set Y}

def agrees (g : HA X) (h : HA Y) := ∀ x, J.f (g x) = h (J.f x)
lemma one : J.agrees 1 1 := fun _ => rfl
lemma times (a : J.agrees g h) (b : J.agrees g' h') : J.agrees (g*g') (h*h') :=
  fun x => by rw [Homeomorph.mul_apply,Homeomorph.mul_apply,a,b]
lemma inv (a : J.agrees g h) : J.agrees g⁻¹ h⁻¹ := by
  intro x
  apply h.injective
  rw [Homeomorph.inv_apply,Homeomorph.inv_apply,← a,g.apply_symm_apply,h.apply_symm_apply]
lemma unique (a : J.agrees g h) (b : J.agrees g' h) : g = g' :=
  Homeomorph.ext fun x => J.inj ((a x).trans (b x).symm)
lemma through (K : R.Chart S) {j : HA Z} (a : J.agrees g h) (b : K.agrees h j) :
    (J.comp K).agrees g j := fun x => (congrArg K.f (a x)).trans (b _)

lemma preThin (a : R.thin U) : D.thin (J.f ⁻¹' U) := by
  obtain ⟨v,c,t⟩ := a
  exact ⟨v.preimage J.co,c,fun x p => (J.band _).symm.trans (t _ p)⟩

lemma preMove (U : Set Y) (n : ℤ) :
    D.move n (J.f ⁻¹' U) = J.f ⁻¹' R.move n U := by
  ext x
  simp only [mem_preimage,in_move,J.run]

lemma preSw (a : R.thin U) : J.agrees (D.sw (J.f ⁻¹' U)) (R.sw U) := by
  intro x
  rw [D.sw_apply (D.thin_cut (J.preThin a)),R.sw_apply (R.thin_cut a)]
  simp only [sf,mem_preimage,J.back]
  split_ifs <;> simp [J.act,J.back]

lemma preTri (a : R.thin U) : J.agrees (D.tri (J.f ⁻¹' U)) (R.tri U) := by
  rw [tri,tri,J.preMove]
  exact J.times (J.preSw a) (J.preSw (R.thin_move 1 a))

lemma crop (a : h ∈ R.E) : ∃ g ∈ D.E, J.agrees g h := by
  induction a using Subgroup.closure_induction with
  | mem _ e =>
    obtain ⟨U,t,rfl⟩ := e
    exact ⟨_,D.tri_mem (J.preThin t),J.preTri t⟩
  | one => exact ⟨1,D.E.one_mem,J.one⟩
  | mul x y _ _ p q =>
    obtain ⟨g,r,a⟩ := p
    obtain ⟨k,t,b⟩ := q
    exact ⟨_,D.E.mul_mem r t,J.times a b⟩
  | inv _ _ p =>
    obtain ⟨g,r,a⟩ := p
    exact ⟨_,D.E.inv_mem r,J.inv a⟩

lemma reflect (a : J.agrees g h) (b : h ∈ R.E) : g ∈ D.E := by
  obtain ⟨l,e,t⟩ := J.crop b
  exact (J.unique t a) ▸ e

def lifts : Subgroup (HA X) where
  carrier := {g | ∃ h ∈ R.E, J.agrees g h}
  one_mem' := ⟨_,R.E.one_mem,J.one⟩
  mul_mem' := by
    rintro _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
    exact ⟨_,R.E.mul_mem a c,J.times b d⟩
  inv_mem' := by
    rintro _ ⟨_,a,b⟩
    exact ⟨_,R.E.inv_mem a,J.inv b⟩

lemma lift [CompactSpace X] {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (H : R.Coding A) : D.E ≤ J.lifts := by
  apply D.genE (J.pull H)
  intro x
  refine ⟨_,R.cyc_mem (R.win_thin H 1 (J.f x)),?_⟩
  have e : D.win (J.pull H) 1 x = J.f ⁻¹' R.win H 1 (J.f x) := Set.ext (J.win H 1 x)
  rw [e,cyc,cyc,J.preMove]
  exact J.preTri (R.thin_move _ (R.win_thin H _ _))

lemma pull_norm (sur : D.E ≤ J.lifts) (a : J.agrees g h) (r : h ∈ R.N) :
    g ∈ D.N := by
  rw [N,Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro f
    obtain ⟨y,u,v⟩ := sur f
    exact J.reflect (J.times (J.times a v) (J.inv a)) (R.nE r u)
  · intro f
    obtain ⟨y,u,v⟩ := sur f
    have z := J.reflect (J.times (J.times (J.inv a) v) a)
      (show h⁻¹ * y * h ∈ R.E by simpa using R.nE (R.N.inv_mem r) u)
    simpa [mul_assoc] using z


def stabilizes (h : HA Y) : Prop := ∀ y, h y ∈ range J.f ↔ y ∈ range J.f
lemma stable (a : J.agrees g h) : J.stabilizes h := by
  intro y
  refine ⟨?_,?_⟩
  · rintro ⟨x,e⟩
    exact ⟨g⁻¹ x,by rw [J.inv a,e,Homeomorph.inv_apply,h.symm_apply_apply]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨g x,a x⟩

lemma down [CompactSpace X] [T2Space X] [T2Space Y] (a : J.stabilizes h) :
    ∃ g, J.agrees g h := by
  choose f e using fun x => (a _).mpr (mem_range_self x)
  have bij : Bijective f := by
    refine ⟨fun x y eq => J.inj (h.injective (by rw [← e,← e,eq])),fun y => ?_⟩
    have u : h.symm (J.f y) ∈ range J.f :=
      (a _).mp (by rw [h.apply_symm_apply]; exact mem_range_self _)
    obtain ⟨x,w⟩ := u
    exact ⟨x,J.inj (by rw [e,w,h.apply_symm_apply])⟩
  have co : Continuous f := by
    rw [(J.co.isClosedEmbedding J.inj).isEmbedding.continuous_iff]
    rw [show J.f ∘ f = h ∘ J.f from funext e]
    exact h.continuous.comp J.co
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij)
    (by exact co),e⟩

lemma clopen_img [CompactSpace X] [T2Space Y] (a : IsClopen (range J.f))
    {W : Set X} (w : IsClopen W) : IsClopen (J.f '' W) := by
  refine ⟨(w.1.isCompact.image J.co).isClosed,?_⟩
  have e : J.f '' W = range J.f ∩ (J.f '' Wᶜ)ᶜ := by
    ext y
    constructor
    · rintro ⟨x,h,rfl⟩
      exact ⟨mem_range_self _,fun ⟨_,u,g⟩ => u (J.inj g ▸ h)⟩
    · rintro ⟨⟨x,rfl⟩,h⟩
      exact ⟨x,by by_contra n; exact h ⟨_,n,rfl⟩,rfl⟩
  rw [e]
  exact a.2.inter (w.compl.1.isCompact.image J.co).isClosed.isOpen_compl

lemma lift_open [CompactSpace X] [T2Space Y] (a : IsClopen (range J.f)) : D.E ≤ J.lifts := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨U,t,rfl⟩
  have z : R.thin (J.f '' U) := by
    obtain ⟨u,k,b⟩ := t
    exact ⟨J.clopen_img a u,k,by rintro _ ⟨x,l,rfl⟩; rw [J.band,b x l]⟩
  exact ⟨_,R.tri_mem z,by simpa only [preimage_image_eq _ J.inj] using J.preTri z⟩
end Chart

variable (D : Track X) {U V : Set X}

def block (U : Set X) := IsClopen U ∧ ∀ x, D.t x ∈ U ↔ x ∈ U

lemma block.back (a : D.block U) (x) : D.t.symm x ∈ U ↔ x ∈ U := by
  simpa using (a.2 (D.t.symm x)).symm

lemma block.run (a : D.block U) (n : ℤ) (x : X) : (D.t ^ n) x ∈ U ↔ x ∈ U := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [D.tadd,a.2,ih]
  | pred n ih =>
    rw [sub_eq_neg_add,zpow_add,Homeomorph.mul_apply,zpow_neg_one,Homeomorph.inv_apply,
      block.back D a,ih]

lemma block.fixed (a : D.block U) {g : HA X} (h : g ∈ D.F) (x) : g x ∈ U ↔ x ∈ U := by
  obtain ⟨k,_,p⟩ := D.F_piece h
  rw [p,block.run D a]

lemma block.compl (a : D.block U) : D.block Uᶜ :=
  ⟨a.1.compl,fun x => not_congr (a.2 x)⟩
lemma block.union (a : D.block U) (b : D.block V) : D.block (U ∪ V) :=
  ⟨a.1.union b.1,fun x => or_congr (a.2 x) (b.2 x)⟩
lemma block.inter (a : D.block U) (b : D.block V) : D.block (U ∩ V) :=
  ⟨a.1.inter b.1,fun x => and_congr (a.2 x) (b.2 x)⟩


def part (U : Set X) (g f : HA X) := (∀ x ∈ U, f x = g x) ∧ (∀ x ∉ U, f x = x)
lemma part.mul {g f h j : HA X} (a : part U g f) (b : part U h j)
    (p : ∀ x ∈ U, h x ∈ U) : part U (g*h) (f*j) :=
  ⟨fun x hx => by rw [Homeomorph.mul_apply,Homeomorph.mul_apply,b.1 _ hx,a.1 _ (p x hx)],
    fun x hx => by rw [Homeomorph.mul_apply,b.2 _ hx,a.2 _ hx]⟩

lemma part.inv {g f : HA X} (a : part U g f) (p : ∀ x ∈ U, g⁻¹ x ∈ U) : part U g⁻¹ f⁻¹ := by
  constructor
  · intro x hx
    apply f.injective
    rw [a.1 _ (p x hx),Homeomorph.inv_apply,Homeomorph.inv_apply,g.apply_symm_apply,
        f.apply_symm_apply]
  · intro x hx
    apply f.injective
    rw [Homeomorph.inv_apply,f.apply_symm_apply,a.2 x hx]

lemma part.eq {g f h : HA X} (a : part U g f) (b : part U g h) : f = h := by
  apply Homeomorph.ext
  intro x
  by_cases l : x ∈ U
  · exact (a.1 _ l).trans (b.1 _ l).symm
  · exact (a.2 _ l).trans (b.2 _ l).symm

lemma part_sw (a : D.block U) (b : D.thin V) : part U (D.sw V) (D.sw (V ∩ U)) := by
  have c := D.thin_inter b.1 a.1 b.2.choose_spec
  constructor
  · intro x hx
    rw [D.sw_apply (D.thin_cut c),D.sw_apply (D.thin_cut b)]
    simp [sf,hx,block.back D a]
  · intro x hx
    exact D.sw_off (fun e => hx e.2) (fun e => hx ((block.back D a x).mp e.2))

lemma part_tri (a : D.block U) (b : D.thin V) : part U (D.tri V) (D.tri (V ∩ U)) := by
  have z : D.move 1 (V ∩ U) = D.move 1 V ∩ U := by ext; simp [block.back D a]
  rw [tri,tri,z]
  have v := D.thin_move 1 b
  exact (D.part_sw a b).mul (D.part_sw a v) fun x => (block.fixed D a (D.sw_mem v) x).mpr

lemma patch (a : D.block U) {g : HA X} (b : g ∈ D.E) : ∃ f ∈ D.E, part U g f := by
  induction b using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨V,t,rfl⟩ := h
    exact ⟨_,D.tri_mem (D.thin_inter t.1 a.1 t.2.choose_spec),D.part_tri a t⟩
  | one => exact ⟨1,D.E.one_mem,fun _ _ => rfl,fun _ _ => rfl⟩
  | mul x y _ h p q =>
    obtain ⟨_,r,k⟩ := p
    obtain ⟨_,s,t⟩ := q
    exact ⟨_,D.E.mul_mem r s,k.mul t fun z => (block.fixed D a (D.E_le h) z).mpr⟩
  | inv x h p =>
    obtain ⟨_,r,t⟩ := p
    exact ⟨_,D.E.inv_mem r,t.inv fun z => (block.fixed D a (D.F.inv_mem (D.E_le h)) z).mpr⟩

lemma patch_mem (a : D.block U) {g f : HA X} (b : g ∈ D.E) (c : part U g f) : f ∈ D.E := by
  obtain ⟨l,w,e⟩ := D.patch a b
  exact e.eq c ▸ w

lemma merge {g : HA X} (a : D.block U) (u : ∃ f ∈ D.E, ∀ x ∈ U, g x = f x)
    (v : ∃ f ∈ D.E, ∀ x ∈ V, g x = f x) :
    ∃ f ∈ D.E, ∀ x ∈ U ∪ V, g x = f x := by
  obtain ⟨f,p,h⟩ := u
  obtain ⟨j,q,k⟩ := v
  obtain ⟨l,e,t⟩ := D.patch a p
  obtain ⟨m,r,z⟩ := D.patch (block.compl D a) q
  refine ⟨_,D.E.mul_mem e r,fun x hx => ?_⟩
  rw [Homeomorph.mul_apply]
  by_cases d : x ∈ U
  · rw [z.2 x (by exact fun w => w d),t.1 x d,h x d]
  · rw [z.1 x d,t.2 (j x) (mt (block.fixed D a (D.E_le q) x).mp d),k x (hx.resolve_left d)]


lemma join_mem {g : HA X} (a : D.block U) (u : ∃ f ∈ D.E, ∀ x ∈ U, g x = f x)
    (v : ∃ f ∈ D.E, ∀ x ∈ Uᶜ, g x = f x) : g ∈ D.E := by
  obtain ⟨l,h,k⟩ := D.merge a u v
  rw [union_compl_self] at k
  rwa [show g = l from Homeomorph.ext fun x => k x (mem_univ _)]

lemma norm_of_both {g : HA X}
    (a : ∀ f ∈ D.E, g * f * g⁻¹ ∈ D.E)
    (b : ∀ f ∈ D.E, g⁻¹ * f * g ∈ D.E) : g ∈ D.N := by
  rw [N,Subgroup.mem_normalizer_iff]
  intro x
  exact ⟨a x,fun h => by simpa [mul_assoc] using b _ h⟩

lemma part_norm (a : D.block U) {g f : HA X} (b : g ∈ D.N) (c : part U g f)
    (p : ∀ x, g x ∈ U ↔ x ∈ U) : f ∈ D.N := by
  have i (x) : g⁻¹ x ∈ U ↔ x ∈ U := by simpa using (p (g⁻¹ x)).symm
  have w {l m : HA X} (r : l ∈ D.N) (t : part U l m) (s : ∀ x, l⁻¹ x ∈ U ↔ x ∈ U)
      (k : HA X) (h : k ∈ D.E) : m * k * m⁻¹ ∈ D.E := by
    have ti := t.inv (fun x => (s x).mpr)
    have hk := block.fixed D a (D.E_le h)
    apply D.join_mem a
    · refine ⟨_, D.nE r h, fun x hx => ?_⟩
      simp only [Homeomorph.mul_apply,ti.1 x hx,t.1 _ ((hk _).mpr ((s _).mpr hx))]
    · refine ⟨k,h,fun x hx => ?_⟩
      simp only [Homeomorph.mul_apply,ti.2 x hx,t.2 _ (mt (hk x).mp hx)]
  apply D.norm_of_both (w b c i)
  simpa only [inv_inv] using w (D.N.inv_mem b) (c.inv fun x => (i x).mpr) (by simpa)

def mask (a : D.block U) {g : HA X} (b : g ∈ D.F) : HA X where
  toFun x := if x ∈ U then g x else x
  invFun x := if x ∈ U then g⁻¹ x else x
  left_inv x := by by_cases h : x ∈ U <;> simp [h,block.fixed D a b]
  right_inv x := by
    dsimp only
    by_cases h : x ∈ U
    · rw [if_pos h,if_pos ((block.fixed D a (D.F.inv_mem b) x).mpr h)]
      exact g.apply_symm_apply x
    · simp [h]
  continuous_toFun := by
    apply Continuous.if _ g.continuous continuous_id
    intro x hx
    change x ∈ frontier U at hx
    simp [a.1.frontier_eq] at hx
  continuous_invFun := by
    apply Continuous.if _ g.symm.continuous continuous_id
    intro x hx
    change x ∈ frontier U at hx
    simp [a.1.frontier_eq] at hx

lemma masked (a : D.block U) {g : HA X} (b : g ∈ D.F) : part U g (D.mask a b) :=
  ⟨fun _ h => if_pos h,fun _ h => if_neg h⟩
lemma mask_norm (a : D.block U) {g : HA X} (b : g ∈ D.F) : D.mask a b ∈ D.N :=
  D.part_norm a (D.F_norm b) (D.masked a b) (block.fixed D a b)

lemma sym_norm {g : HA X} (s : ∀ x, g (D.t x) = D.t (g x))
    (c : ∀ x, D.col (g x) = D.col x) : g ∈ D.N := by
  have w {h : HA X} (s : ∀ x, h (D.t x) = D.t (h x)) (c : ∀ x, D.col (h x) = D.col x)
      (f) (a : f ∈ D.E) : h⁻¹ * f * h ∈ D.E := by
    let j : D.Chart D := ⟨h,h.continuous,h.injective,s,c⟩
    obtain ⟨k,l,r⟩ := j.crop a
    have e : h⁻¹ * f * h = k := by
      apply Homeomorph.ext
      intro x
      apply h.injective
      change h (h.symm (f (h x))) = h (k x)
      rw [h.apply_symm_apply]
      exact (r x).symm
    exact e.symm ▸ l
  apply D.norm_of_both _ (w s c)
  have a (x) : g.symm (D.t x) = D.t (g.symm x) := by
    apply g.injective
    rw [s,g.apply_symm_apply,g.apply_symm_apply]
  have b (x) : D.col (g.symm x) = D.col x := by simpa using (c (g.symm x)).symm
  simpa only [inv_inv] using w (h := g⁻¹) a b


end Track

open Tape

/- A compact space of labels carrying a continuous family of components. -/
structure Family (P : Type) [TopologicalSpace P] where
  C : P → Dye
  valid : Stable C
namespace Family
variable {P : Type} [TopologicalSpace P] (S : Family P)
abbrev Space := {u : P × V // ok (S.C u.1) u.2}
abbrev label (x : S.Space) := x.val.1
abbrev obs (x : S.Space) := x.val.2
lemma co : Continuous S.label := continuous_subtype_val.fst
lemma co_obs : Continuous S.obs := continuous_subtype_val.snd
lemma ok_obs (x) : ok (S.C (S.label x)) (S.obs x) := x.property
lemma ext {x y : S.Space} (a : S.label x = S.label y) (b : S.obs x = S.obs y) : x = y :=
  Subtype.ext (Prod.ext a b)
instance compact [CompactSpace P] : CompactSpace S.Space :=
  isCompact_iff_compactSpace.mp (ok_closed (S.valid.comp continuous_fst) continuous_snd).isCompact
def atLabel (p : P) (w : Leaf (S.C p)) : S.Space := ⟨(p,w.val),w.property⟩
def origin (p : P) : S.Space := S.atLabel p ⟨_,seed_ok (S.valid.root _)⟩
lemma onto : Surjective S.label := fun p => ⟨S.origin p,rfl⟩
lemma openness : IsOpenMap S.label := by
  intro U o
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨x,a,rfl⟩
  obtain ⟨B,b,f⟩ := isOpen_induced_iff.mp o
  rw [← f] at a
  obtain ⟨A,W,r,t,v,w,l⟩ := isOpen_prod_iff.mp b (S.label x) (S.obs x) a
  refine ⟨A ∩ {p | ∃ y ∈ W, ok (S.C p) y},?_,r.inter (stable_lower S.valid t),v,_,w,x.property⟩
  rintro k ⟨h,y,z,j⟩
  exact ⟨⟨(k,y),j⟩,by rw [← f]; exact l ⟨h,z⟩,rfl⟩

lemma dense {A : Set P} (h : Dense A) : Dense (S.label ⁻¹' A) := by
  intro x
  rw [mem_closure_iff]
  intro U o a
  obtain ⟨_,⟨z,e,rfl⟩,v⟩ := mem_closure_iff.mp (h (S.label x)) _ (S.openness U o)
    (mem_image_of_mem S.label a)
  exact ⟨z,e,v⟩

def go (i : ℤ) (x : S.Space) : S.Space :=
  ⟨(S.label x,(master.t ^ i) (S.obs x)), move x.property i⟩
lemma go_cont (i : ℤ) : Continuous (S.go i) :=
  (S.co.prodMk ((master.t ^ i).continuous.comp S.co_obs)).subtype_mk _

def D : Track S.Space where
  t := {
    toFun := S.go 1
    invFun := S.go (-1)
    left_inv x := S.ext rfl (show (master.t ^ (-1:ℤ)) ((master.t ^ (1:ℤ)) (S.obs x)) = _ by simp)
    right_inv x := S.ext rfl (show (master.t ^ (1:ℤ)) ((master.t ^ (-1:ℤ)) (S.obs x)) = _ by simp)
    continuous_toFun := S.go_cont _
    continuous_invFun := S.go_cont _ }
  col x := master.col (S.obs x)
  cc := master.cc.comp S.co_obs
  step x := by
    change master.col ((master.t ^ (1:ℤ)) (S.obs x)) = _
    rw [zpow_one]
    exact master.step _

def slot (p) : (leaf (S.C p)).Chart S.D where
  f := S.atLabel p
  co := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  inj := fun _ _ h => Subtype.ext (congrArg S.obs h)
  act w := S.ext rfl (show master.t w.val = (master.t ^ (1:ℤ)) w.val by simp)
  band _ := rfl

lemma range_slot (p) : range (S.slot p).f = S.label ⁻¹' {p} := by
  ext x
  refine ⟨fun ⟨_,e⟩ => e ▸ rfl,fun h => ?_⟩
  obtain rfl : p = S.label x := Eq.symm h
  exact ⟨⟨S.obs x,x.property⟩,rfl⟩

lemma at_ind {m : S.Space → Prop} {p : P} {x} (e : S.label x = p)
    (h : ∀ w, m ((S.slot p).f w)) : m x := by
  subst p
  exact h ⟨S.obs x,x.property⟩

lemma from_label {U : Set P} (u : IsClopen U) : S.D.block (S.label ⁻¹' U) :=
  ⟨u.preimage S.co,fun _ => Iff.rfl⟩

lemma label_run (x) (n : ℤ) : S.label ((S.D.t ^ n) x) = S.label x := by
  change S.label ((S.D.t ^ n) ((S.slot (S.label x)).f ⟨S.obs x,x.property⟩)) = _
  rw [← (S.slot _).run]
  rfl

lemma fixes {g : HA S.Space} (e : g ∈ S.D.F) (x) : S.label (g x) = S.label x := by
  obtain ⟨_,_,b⟩ := S.D.F_piece e
  rw [b,S.label_run]

def faithful := Injective S.obs
lemma faithful_of (a : Injective S.C) (b : ∀ p, good (S.C p)) : S.faithful := by
  intro x y h
  apply S.ext _ h
  exact a (recover (b _) (b _) (S.ok_obs x) (by rw [h]; exact S.ok_obs y))

def proj (a : S.faithful) : S.D.Chart master where
  f := S.obs
  co := S.co_obs
  inj := a
  act x := by change (master.t ^ (1:ℤ)) _ = _; rw [zpow_one]
  band _ := rfl


/- The permutation of components induced by a normalizer. -/
def imageLabel (h : HA S.Space) (p) := S.label (h (S.origin p))

lemma tracks [T2Space P] {h : HA S.Space} (a : h ∈ S.D.N) (x) :
    S.imageLabel h (S.label x) = S.label (h x) := by
  let t := fun z => S.label (h z)
  have eq (y) : t (S.D.t y) = t y := by
    obtain ⟨g,b,c⟩ := S.D.E_step y
    have e := S.fixes (S.D.E_le (S.D.nE a b)) (h y)
    rw [Homeomorph.mul_apply,Homeomorph.mul_apply,Homeomorph.inv_apply,h.symm_apply_apply,c] at e
    exact e
  have run (z : S.Space) (n : ℤ) : t ((S.D.t ^ n) z) = t z := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [S.D.tadd,eq,ih]
    | pred n ih =>
      rw [← eq,← S.D.tadd,sub_add_cancel,ih]
  let p := S.label x
  let y : Leaf (S.C p) := ⟨_,seed_ok (S.valid.root p)⟩
  have o := (leaf (S.C p)).dense_orbit (leaf_visit _) y
  have m : (fun _ : Leaf (S.C p) => t ((S.slot p).f y)) = t ∘ (S.slot p).f := by
    apply o.equalizer continuous_const ((S.co.comp h.continuous).comp (S.slot p).co)
    funext i
    simp only [comp_apply,(S.slot p).run]
    exact (run _ _).symm
  exact congrFun m ⟨S.obs x,x.property⟩

lemma image_co [CompactSpace P] [T2Space P] {h : HA S.Space} (a : h ∈ S.D.N) :
    Continuous (S.imageLabel h) := by
  rw [(Topology.IsQuotientMap.of_surjective_continuous S.onto S.co).continuous_iff]
  rw [show S.imageLabel h ∘ S.label = S.label ∘ h from funext (S.tracks a)]
  exact S.co.comp h.continuous

lemma img_mul [T2Space P] {h g : HA S.Space} (a : h ∈ S.D.N) (p) :
    S.imageLabel (h*g) p = S.imageLabel h (S.imageLabel g p) := (S.tracks a _).symm
lemma img_id (p) : S.imageLabel 1 p = p := rfl

lemma img_equiv [T2Space P] {h : HA S.Space} (a : h ∈ S.D.N) (p) :
    Nonempty (Leaf (S.C p) ≃ Leaf (S.C (S.imageLabel h p))) := by
  let k := S.imageLabel h p
  have u (x : Leaf (S.C p)) : h ((S.slot p).f x) ∈ range (S.slot k).f := by
    rw [S.range_slot]
    exact (S.tracks a _).symm
  choose f e using u
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y g
    exact (S.slot p).inj (h.injective (by rw [← e,← e,g]))
  · intro y
    have hx : h⁻¹ ((S.slot k).f y) ∈ range (S.slot p).f := by
      rw [S.range_slot]
      change S.label (h⁻¹ _) = p
      rw [← S.tracks (S.D.N.inv_mem a)]
      change S.imageLabel h⁻¹ (S.imageLabel h p) = p
      rw [← S.img_mul (S.D.N.inv_mem a),inv_mul_cancel,S.img_id]
    obtain ⟨x,v⟩ := hx
    exact ⟨x,(S.slot k).inj (by rw [e,v,Homeomorph.inv_apply,h.apply_symm_apply])⟩

lemma range_stable [T2Space P] {h : HA S.Space} (a : h ∈ S.D.N) {p}
    (v : S.imageLabel h p = p) : (S.slot p).stabilizes h := by
  intro y
  rw [S.range_slot]
  change S.label (h y) = p ↔ S.label y = p
  rw [← S.tracks a]
  refine ⟨fun t => ?_,fun e => by rw [e,v]⟩
  have i (k) : S.imageLabel h⁻¹ (S.imageLabel h k) = k := by
    rw [← S.img_mul (S.D.N.inv_mem a),inv_mul_cancel,S.img_id]
  exact (Function.LeftInverse.injective i) (t.trans v.symm)

def pin (p : P) : Subgroup S.D.N where
  carrier := {g | (S.slot p).stabilizes g.val}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := by
    intro g h p q x
    exact (p _).trans (q x)
  inv_mem' := by
    intro g p x
    exact (p (g.val.symm x)).symm.trans (by simp)

lemma pin_eq [T2Space P] {h : S.D.N} {p} :
    h ∈ S.pin p ↔ S.imageLabel h.val p = p := by
  refine ⟨fun e => ?_,S.range_stable h.property⟩
  have i := (e (S.origin p)).mpr
  rw [S.range_slot] at i
  exact i (by exact rfl)


lemma pin_index [T2Space P] {p} (f : (range (fun h : S.D.N => S.imageLabel h.val p)).Finite) :
    (S.pin p).FiniteIndex := by
  have : Finite (range (fun h : S.D.N => S.imageLabel h.val p)) := f
  apply finite_labels _ (rangeFactorization (fun h : S.D.N => S.imageLabel h.val p))
  intro g h e
  rw [S.pin_eq]
  have z : S.imageLabel h.val p = S.imageLabel g.val p := congrArg Subtype.val e.symm
  change S.imageLabel (g.val⁻¹ * h.val) p = p
  rw [S.img_mul (S.D.N.inv_mem g.property),z,← S.img_mul (S.D.N.inv_mem g.property),
    inv_mul_cancel,S.img_id]

lemma E_pin [T2Space P] (p) : S.D.E.subgroupOf S.D.N ≤ S.pin p := by
  intro x hx
  rw [S.pin_eq]
  exact S.fixes (g := x.val) (S.D.E_le hx) (S.origin p)

variable [CompactSpace P] [T2Space P]
lemma restrict_pin (u : S.faithful) (p) :
    ∃ r : S.pin p →* (leaf (S.C p)).N, ∀ g, (S.slot p).agrees (r g).val g.val.val := by
  let J := S.slot p
  choose r e using fun g : S.pin p => J.down (h := g.val.val) g.property
  let R (g : S.pin p) : (leaf (S.C p)).N :=
    ⟨r g,J.pull_norm (J.lift ((S.proj u).pull code)) (e g) g.val.property⟩
  have m (a b) : R (a*b) = R a * R b := Subtype.ext
    (J.unique (e (a*b)) (J.times (e a) (e b)))
  exact ⟨MonoidHom.mk' R m,e⟩

def passes (p : P) (h : HA S.Space) :=
  ∃ g ∈ (leaf (S.C p)).E, (S.slot p).agrees g h

lemma near_leaf (u : S.faithful) {h : S.D.N} (b : Near (S.D.E.subgroupOf S.D.N) h)
    {p} (f : (range (fun g : S.D.N => S.imageLabel g.val p)).Finite)
    (det : ∀ z : (leaf (S.C p)).N,
      Near ((leaf (S.C p)).E.subgroupOf (leaf (S.C p)).N) z → z.val ∈ (leaf (S.C p)).E) :
    S.passes p h.val := by
  have i := S.pin_index f
  have v := S.E_pin p
  have w := b _ i v
  obtain ⟨r,a⟩ := S.restrict_pin u p
  refine ⟨_,det (r ⟨h,w⟩) ?_,a _⟩
  apply (b.restrict i v w).push
  intro g hg
  exact (S.slot p).reflect (a g) hg

lemma finite_pass (h : HA S.Space) (p) (a : S.passes p h) :
    S.imageLabel h p = p := by
  obtain ⟨g,_,e⟩ := a
  have v := e ⟨_,seed_ok (S.valid.root _)⟩
  exact congrArg S.label v.symm

lemma all_stable {h : HA S.Space} (a : h ∈ S.D.N) {A : Set P} (d : Dense A)
    (b : ∀ p ∈ A, S.passes p h) : ∀ p, S.imageLabel h p = p := by
  have e : S.imageLabel h = id :=
    Continuous.ext_on d (S.image_co a) continuous_id (fun p j => S.finite_pass h p (b p j))
  exact congrFun e
end Family

namespace Track
variable {X : Type} [TopologicalSpace X] (D : Track X)

lemma near_finite [Finite X] (h : D.N) (n : Near (D.E.subgroupOf D.N) h) : h.val ∈ D.E := by
  have : Finite (HA X) := Finite.of_injective (fun g : HA X => (g : X → X))
    (fun _ _ e => Homeomorph.ext (congrFun e))
  exact n _ (by infer_instance) le_rfl
end Track


/- A finite list of simultaneous conjugacy equations on ambient generators. -/
namespace Tape
abbrev Pair := master.E × master.E
abbrev Table := Finset Pair
def rule (v : Pair) (z : master.E) (c : Dye) :=
  ∀ w, ok c w → z.val (v.1.val w) = v.2.val (z.val w)
def trial (t : Table) (z : master.E) (c : Dye) := ∀ v ∈ t, rule v z c
def holds (t : Table) (c : Dye) := ∃ z, trial t z c
end Tape

namespace Family
variable {P : Type} [TopologicalSpace P] (S : Family P)
def ready := ∀ p, full (S.C p) ∨ IsOpen {p}

lemma rule_closed (v : Pair) (z : master.E) :
    IsClosed {p | rule v z (S.C p)} := by
  rw [← isOpen_compl_iff]
  have o := (isClosed_eq (z.val.continuous.comp v.1.val.continuous)
    (v.2.val.continuous.comp z.val.continuous)).isOpen_compl
  convert stable_lower S.valid o using 1
  ext p
  simp only [rule,mem_compl_iff,mem_ofPred,comp_apply,not_forall,exists_prop]
  exact exists_congr fun _ => and_comm

variable [CompactSpace P] [T2Space P]
lemma eq_open (r : S.ready) {g h : HA V} (a : g ∈ master.F) (b : h ∈ master.F) :
    IsOpen {p | ∀ w, ok (S.C p) w → g w = h w} := by
  obtain ⟨f,c,e⟩ := master.F_piece a
  obtain ⟨l,u,w⟩ := master.F_piece b
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  rcases r p with fr|i
  · let B := {x | f (S.obs x) ≠ l (S.obs x)}
    have v : IsClosed B :=
      (isClosed_discrete {q : ℤ × ℤ | q.1 ≠ q.2}).preimage
        ((c.comp S.co_obs).prodMk (u.comp S.co_obs))
    refine ⟨(S.label '' B)ᶜ,?_,(S.co.isClosedMap _ v).isOpen_compl,?_⟩
    · intro y m x hx
      have hl : f x = l x := by
        by_contra t
        exact m ⟨⟨(y,x),hx⟩,t,rfl⟩
      rw [e,w,hl]
    · rintro ⟨x,j,rfl⟩
      apply j
      apply free_word fr (S.ok_obs x)
      exact (e _).symm.trans ((hp _ x.property).trans (w _))
  · exact ⟨{p},singleton_subset_iff.mpr hp,i,rfl⟩

lemma trial_clopen (r : S.ready) (t : Table) (z : master.E) :
    IsClopen {p | trial t z (S.C p)} := by
  have e : {p | trial t z (S.C p)} = ⋂ v ∈ t, {p | rule v z (S.C p)} := by
    ext p; simp [trial]
  rw [e]
  refine ⟨isClosed_iInter fun v => isClosed_iInter fun _ => S.rule_closed v z,
    isOpen_biInter_finset fun v _ => ?_⟩
  exact S.eq_open r (master.E_le (master.E.mul_mem z.property v.1.property))
    (master.E_le (master.E.mul_mem v.2.property z.property))

lemma holds_open (r : S.ready) (t : Table) : IsOpen {p | holds t (S.C p)} := by
  rw [show {p | holds t (S.C p)} = ⋃ z, {p | trial t z (S.C p)} by ext; simp [holds]]
  exact isOpen_iUnion fun z => (S.trial_clopen r t z).2

lemma E_lift (u : S.faithful) {g : HA S.Space} (v : g ∈ S.D.E) :
    ∃ z : master.E, (S.proj u).agrees g z.val := by
  obtain ⟨z,b,a⟩ := (S.proj u).lift code v
  exact ⟨⟨z,b⟩,a⟩


def commuteAt (p : P) (k : HA S.Space) : Subgroup (HA S.Space) where
  carrier := {f | f ∈ S.D.E ∧ ∀ x, S.label x = p → k (f x) = f (k x)}
  one_mem' := ⟨S.D.E.one_mem,fun _ _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨a,b⟩ ⟨h,j⟩
    refine ⟨S.D.E.mul_mem a h,fun x hx => ?_⟩
    rw [Homeomorph.mul_apply,Homeomorph.mul_apply,b (g x) ((S.fixes (S.D.E_le h) x).trans hx),j x hx]
  inv_mem' := by
    rintro g ⟨h,j⟩
    refine ⟨S.D.E.inv_mem h,fun x hx => ?_⟩
    apply g.injective
    rw [← j _ ((S.fixes (S.D.F.inv_mem (S.D.E_le h)) x).trans hx)]
    simp

lemma fix_of_comm (u : S.faithful) {p} {k : HA S.Space}
    (a : (S.slot p).stabilizes k) (b : S.D.E ≤ S.commuteAt p k) :
    ∀ x, S.label x = p → k x = x := by
  let J := S.slot p
  obtain ⟨f,w⟩ := J.down a
  have h : f = 1 := by
    apply (leaf _).central ((leaf _).coding_sep ((inc _).pull code))
    intro g m y
    obtain ⟨z,t,v⟩ := J.lift ((S.proj u).pull code) m
    apply J.inj
    rw [w,v,v,w]
    exact (b t).2 _ rfl
  intro x e
  obtain ⟨y,rfl⟩ := (show x ∈ range J.f by rw [show J = _ from rfl,S.range_slot]; exact e)
  rw [← w,h,Homeomorph.one_apply]

lemma rule_iff (u : S.faithful) {z : master.E} {v : Pair} {p : P}
    {h g f : HA S.Space} (a : (S.proj u).agrees g v.1.val)
    (b : (S.proj u).agrees (h * g * h⁻¹) v.2.val)
    (t : (S.proj u).agrees f z.val) :
    rule v z (S.C p) ↔ ∀ x, S.label x = p → (h⁻¹ * f) (g x) = g ((h⁻¹ * f) x) := by
  have step (x : S.Space) :
      z.val (v.1.val (S.obs x)) = v.2.val (z.val (S.obs x)) ↔
      (h⁻¹ * f) (g x) = g ((h⁻¹ * f) x) := by
    change z.val (v.1.val ((S.proj u).f x)) = v.2.val (z.val ((S.proj u).f x)) ↔ _
    rw [← a,← t,← t,← b,(S.proj u).inj.eq_iff]
    simp only [Homeomorph.mul_apply,Homeomorph.inv_apply,h.symm_apply_eq]
  refine ⟨fun l x e => (step x).mp (l _ (e ▸ S.ok_obs x)),fun h w hw => ?_⟩
  exact (step ⟨(p,w),hw⟩).mpr (h _ rfl)

lemma table_for (u : S.faithful) {h : HA S.Space} (a : h ∈ S.D.N)
    (j : ∀ p, S.imageLabel h p = p) :
    ∃ t : Table, ∀ p (z : master.E) (f : HA S.Space), (S.proj u).agrees f z.val →
      (trial t z (S.C p) ↔ ∀ x, S.label x = p → f x = h x) := by
  obtain ⟨G,e,l⟩ := (Subgroup.fg_iff _).mp (S.D.E_fg ((S.proj u).pull code))
  have hg (x : G) : x.val ∈ S.D.E := e ▸ Subgroup.subset_closure x.property
  choose c b using fun x => S.E_lift u (hg x)
  choose d r using fun x => S.E_lift u (S.D.nE a (hg x))
  let k : G → Pair := fun x => (c x,d x)
  have : Finite G := l
  have v := finite_range k
  refine ⟨v.toFinset,fun p z f t => ?_⟩
  have hf := (S.proj u).reflect t z.property
  have test : trial v.toFinset z (S.C p) ↔
      ∀ x : G, ∀ y, S.label y = p → (h⁻¹ * f) (x.val y) = x.val ((h⁻¹ * f) y) := by
    have eq (x : G) := S.rule_iff u (v := k x) (p := p) (b x) (r x) t
    simp only [trial,Finite.mem_toFinset,forall_mem_range,eq]
  rw [test]
  constructor
  · intro c
    have l : S.D.E ≤ S.commuteAt p (h⁻¹ * f) := by
      rw [← e]
      exact (Subgroup.closure_le _).mpr fun g gG => ⟨hg ⟨g,gG⟩,c ⟨g,gG⟩⟩
    have s : (S.slot p).stabilizes (h⁻¹ * f) := by
      have ah : (⟨h,a⟩ : S.D.N) ∈ S.pin p := S.pin_eq.mpr (j p)
      have af : (⟨f,S.D.F_norm (S.D.E_le hf)⟩ : S.D.N) ∈ S.pin p := S.E_pin p hf
      exact (S.pin p).mul_mem ((S.pin p).inv_mem ah) af
    intro x hx
    exact h.symm_apply_eq.mp (S.fix_of_comm u s l x hx)
  · intro g x y hy
    have hi := g _ ((S.fixes (S.D.E_le (hg x)) y).trans hy)
    simp [Homeomorph.mul_apply,hi,g _ hy]


theorem test_global (u : S.faithful) (r : S.ready) {h : HA S.Space} (a : h ∈ S.D.N)
    (j : ∀ p, S.imageLabel h p = p) :
    ∃ t : Table, (∀ p, S.passes p h → holds t (S.C p)) ∧
      ((∀ p, holds t (S.C p)) → h ∈ S.D.E) := by
  obtain ⟨t,b⟩ := S.table_for u a j
  let B := fun z => {p | trial t z (S.C p)}
  have cl (z) : IsClopen (B z) := S.trial_clopen r t z
  refine ⟨t,?_,fun q => ?_⟩
  · rintro p ⟨l,m,f⟩
    obtain ⟨v,e,k⟩ := (S.slot p).lift ((S.proj u).pull code) m
    obtain ⟨z,el⟩ := S.E_lift u e
    refine ⟨z,(b p z v el).mpr (fun x ex => ?_)⟩
    obtain ⟨y,rfl⟩ := (show x ∈ range (S.slot p).f by rw [S.range_slot];exact ex)
    exact (k y).symm.trans (f y)
  · have cov : univ ⊆ ⋃ z, B z := fun p _ => mem_iUnion.mpr (q p)
    obtain ⟨A,o⟩ := isCompact_univ.elim_finite_subcover B (fun z => (cl z).2) cov
    let U (i : Finset master.E) := S.label ⁻¹' (⋃ z ∈ i, B z)
    have f (i) : ∃ g ∈ S.D.E, ∀ x ∈ U i, h x = g x := by
      induction i using Finset.induction_on with
      | empty => exact ⟨1,S.D.E.one_mem,by simp [U]⟩
      | @insert z i _ ih =>
        obtain ⟨l,e,v⟩ := (S.proj u).crop z.property
        rw [show U (insert z i) = S.label ⁻¹' B z ∪ U i by ext; simp [U]]
        exact S.D.merge (S.from_label (cl z)) ⟨l,e,fun x hx =>
          ((b _ z l v).mp hx x rfl).symm⟩ ih
    obtain ⟨g,p,e⟩ := f A
    rwa [show h = g from Homeomorph.ext fun x => e x (o (mem_univ _))]
end Family

namespace Deck
open Tape
variable {s : Bool}

def baseTest (j : ℕ∞) : Family Cant :=
  ⟨fun x => paint x ⊤ j,paint_stable continuous_id continuous_const continuous_const⟩

def tuned (a : Cant → Cant) :=
  Continuous a ∧ Injective a ∧
  ∀ (j : ℕ∞) (t : Table), IsClopen {x | holds t (paint (a x) ⊤ j)}

lemma choose_tuning : ∃ a, tuned a := by
  have : Countable master.E := by
    have f := (Group.fg_iff_subgroup_fg _).mpr (master.E_fg code)
    obtain ⟨T,g,m,onto⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp f
    exact onto.countable
  let A := fun p : ℕ∞ × Table => {x | holds p.2 (paint x ⊤ p.1)}
  have o (p) : IsOpen (A p) :=
    (baseTest p.1).holds_open (fun x => .inl (paint_full _ _)) p.2
  obtain ⟨a,v,g,t⟩ := thin_parameters A o
  exact ⟨a,v,g,fun j k => t (j,k)⟩

variable {a : Cant → Cant}
def side (b : tuned a) (s : Bool) : Family (Label s) := ⟨dye a,dye_stable b.1⟩
lemma side_faith (b : tuned a) (s : Bool) : (side b s).faithful :=
  (side b s).faithful_of (dye_inj b.2.1) (dye_good _)
lemma side_ready (b : tuned a) (s : Bool) : (side b s).ready := by
  intro d
  by_cases h : short d
  · exact .inr (short_isolated h).2
  · left
    change full (dye a d)
    rw [limit_dye _ h]
    exact paint_full _ _


lemma side_local (b : tuned a) (d : Label s) (z : (leaf ((side b s).C d)).N)
    (u : Near ((leaf ((side b s).C d)).E.subgroupOf (leaf ((side b s).C d)).N) z) :
    z.val ∈ (leaf ((side b s).C d)).E := by
  by_cases h : short d
  · obtain ⟨n,t⟩ := ENat.ne_top_iff_exists.mp h
    obtain ⟨f,v⟩ := stop_bij (finite_dye a t.symm)
    have : Finite (Leaf ((side b s).C d)) := Finite.of_surjective _ v.surjective
    exact (leaf _).near_finite z u
  · have full_c : full ((side b s).C d) := by
      change full (dye a d); rw [limit_dye _ h]; exact paint_full _ _
    have t : splitTail ((side b s).C d) := by
      change splitTail (dye a d); rw [limit_dye _ h]; exact splitting _ _
    have r := (side b s).valid.root d
    exact (leaf _).near_E ⟨_,seed_ok r⟩ (leaf_visit _) (leaf_free full_c)
      (leaf_rigid full_c r t) z.property u

lemma side_perm (b : tuned a) (g : (side b s).D.N) (d : Label s) :
    key ((side b s).imageLabel g.val d) = key d :=
  (perm_key a ((side b s).image_co g.property) ((side b s).img_equiv g.property) d).symm

theorem side_detect (b : tuned a) (h : (side b s).D.N)
    (e : Near ((side b s).D.E.subgroupOf (side b s).D.N) h) : h.val ∈ (side b s).D.E := by
  let S := side b s
  have pass (d : Label s) (k : small s (key d)) : S.passes d h.val := by
    apply S.near_leaf (side_faith b s) e _ (side_local b d)
    apply (finite_sheets k).subset
    rintro _ ⟨g,rfl⟩
    exact side_perm b g d
  have all := S.all_stable h.property (dense_short s) (fun p r => pass p (Or.inl r))
  obtain ⟨t,i,j⟩ := S.test_global (side_faith b s) (side_ready b s) h.property all
  apply j
  intro d
  by_cases w : short d
  · exact i d (pass d (Or.inl w))
  change holds t (dye a d)
  rw [limit_dye _ w]
  obtain ⟨f,u,v⟩ := approach (not_ne_iff.mp w)
  have z : Tendsto (fun n => addr (key (f n))) atTop (𝓝 (addr (key d))) :=
    ((addr_cont.comp key_cont).continuousAt.tendsto.comp u)
  apply (b.2.2 (idx d) t).1.mem_of_tendsto z
  apply Eventually.of_forall
  intro n
  obtain ⟨x,y,k⟩ := v n
  have p : holds t (dye a (f n)) := i _ (pass _ k)
  rw [limit_dye a (not_ne_iff.mpr x),y] at p
  exact p
end Deck


end Ferov
end

/-! ## 6. Alternating-group lamps, reconstruction from isolated sites and the two factors -/

open Set Filter Function Topology
noncomputable section
namespace Ferov
open scoped Classical
namespace Track
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (D : Track X)


end Track

/- Finite lamps.  Only simplicity, perfectness and finiteness will be used. -/
def L := alternatingGroup (Fin 5)
instance : Group L := inferInstanceAs (Group (alternatingGroup (Fin 5)))
instance : Finite L := inferInstanceAs (Finite (alternatingGroup (Fin 5)))
instance : IsSimpleGroup L := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
instance : TopologicalSpace L := ⊥
instance : DiscreteTopology L := ⟨rfl⟩
instance : IsTopologicalGroup L := by
  constructor

lemma L_perfect : Subgroup.closure (commutatorSet L) = ⊤ := by
  rw [← commutator_eq_closure]
  exact commutator_alternatingGroup_eq_top (α := Fin 5) (by simp)

lemma L_center {x : L} (e : ∀ a, x * a = a * x) : x = 1 := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center L) inferInstance with v|v
  · exact Subgroup.mem_bot.mp (v ▸ (Subgroup.mem_center_iff.mpr fun a => (e a).symm))
  have b : Subgroup.closure (commutatorSet L) ≤ ⊥ := by
    apply (Subgroup.closure_le _).mpr
    intro z h
    obtain ⟨a,b,rfl⟩ := mem_commutatorSet_iff.mp h
    have k : a ∈ Subgroup.center L := v.symm ▸ Subgroup.mem_top _
    rw [SetLike.mem_coe,Subgroup.mem_bot,commutatorElement_eq_one_iff_commute]
    exact (Subgroup.mem_center_iff.mp k b).symm
  rw [L_perfect] at b
  exact Subgroup.mem_bot.mp (b (Subgroup.mem_top _))

lemma L_unique {x y : L} (h : ∀ a, x * a * x⁻¹ = y * a * y⁻¹) : x = y := by
  suffices y⁻¹ * x = 1 from (inv_mul_eq_one.mp this).symm
  apply L_center
  intro a
  have u := congrArg (fun z => y⁻¹ * z * x) (h a)
  simpa [mul_assoc] using u

namespace Track
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (D : Track X)

/- The semidirect product, writing lamp labels at the source of a move. -/
structure G where
  p : HA X
  mem : p ∈ D.E
  a : X → L
  cont : Continuous a

namespace G
variable {D : Track X}
lemma ext {g h : D.G} (p : ∀ x, g.p x = h.p x) (a : ∀ x, g.a x = h.a x) : g = h := by
  cases g
  cases h
  congr
  · exact Homeomorph.ext p
  · exact funext a

instance : One D.G := ⟨⟨1,D.E.one_mem,fun _ => 1,continuous_const⟩⟩
instance : Mul D.G := ⟨fun g h => ⟨g.p*h.p,D.E.mul_mem g.mem h.mem,
  fun x => g.a (h.p x) * h.a x, (g.cont.comp h.p.continuous).mul h.cont⟩⟩
instance : Inv D.G := ⟨fun g => ⟨g.p⁻¹,D.E.inv_mem g.mem,
  fun x => (g.a (g.p.symm x))⁻¹,(g.cont.comp g.p.symm.continuous).inv⟩⟩

@[simp] lemma one_p : (1 : D.G).p = 1 := rfl
@[simp] lemma one_a (x) : (1 : D.G).a x = 1 := rfl
@[simp] lemma mul_p (g h : D.G) : (g*h).p = g.p*h.p := rfl
@[simp] lemma mul_a (g h : D.G) (x) : (g*h).a x = g.a (h.p x) * h.a x := rfl
@[simp] lemma inv_p (g : D.G) : (g⁻¹).p = g.p⁻¹ := rfl
@[simp] lemma inv_a (g : D.G) (x) : (g⁻¹).a x = (g.a (g.p.symm x))⁻¹ := rfl

instance : Group D.G where
  mul_assoc g h j := by apply ext <;> intros <;> simp [mul_assoc]
  one_mul g := by apply ext <;> intros <;> simp
  mul_one g := by apply ext <;> intros <;> simp
  inv_mul_cancel g := by apply ext <;> intros <;> simp

end G

def rider : D.E →* D.G :=
  MonoidHom.mk' (fun f => ⟨f.val,f.property,fun _ => 1,continuous_const⟩) (by
    intro g h
    apply G.ext
    · exact fun _ => rfl
    · intro x
      change (1 : L) = 1 * 1
      simp)

def lamps (a : X → L) (h : Continuous a) : D.G := ⟨1,D.E.one_mem,a,h⟩

@[simp] lemma rider_p (f) : (D.rider f).p = f.val := rfl
@[simp] lemma rider_a (f) (x) : (D.rider f).a x = 1 := rfl
@[simp] lemma lamps_p (a : X → L) (h) : (D.lamps a h).p = 1 := rfl
@[simp] lemma lamps_a (a : X → L) (h) (x) : (D.lamps a h).a x = a x := rfl

lemma split (g : D.G) : D.rider ⟨g.p,g.mem⟩ * D.lamps g.a g.cont = g := by
  apply G.ext <;> intros <;> simp


variable {U V : Set X}
def tile (a : IsClopen U) : L →* D.G :=
  let c (k : L) : Continuous (fun x => if x ∈ U then k else (1:L)) := by
    apply Continuous.if _ continuous_const continuous_const
    intro x hx
    change x ∈ frontier U at hx
    simp [a.frontier_eq] at hx
  MonoidHom.mk' (fun k => D.lamps _ (c k)) (by
    intro k l
    apply G.ext
    · simp
    · intro x
      simp only [G.mul_a,lamps_p,lamps_a,Homeomorph.one_apply]
      split <;> simp)

@[simp] lemma tile_p (a : IsClopen U) (l) : (D.tile a l).p = 1 := rfl
lemma tile_a (a : IsClopen U) (l) (x) : (D.tile a l).a x = if x ∈ U then l else 1 := rfl

def tiles (M : Subgroup D.G) (U : Set X) := ∀ a : IsClopen U, ∀ k, D.tile a k ∈ M

lemma tile_conj (x : D.G) (a : IsClopen U) (b : IsClopen V)
    (e : ∀ y, y ∈ U ↔ x.p y ∈ V) (l m : L)
    (c : ∀ y ∈ U, x.a y * l * (x.a y)⁻¹ = m) :
    x * D.tile a l * x⁻¹ = D.tile b m := by
  rw [mul_inv_eq_iff_eq_mul]
  apply G.ext
  · simp
  · intro y
    simp only [G.mul_a,tile_p,Homeomorph.one_apply,tile_a]
    rw [← e]
    split_ifs with h
    · exact mul_inv_eq_iff_eq_mul.mp (c y h)
    · simp

open scoped commutatorElement
lemma tile_inter (a : IsClopen U) (b : IsClopen V) (l m) :
    ⁅D.tile a l,D.tile b m⁆ = D.tile (a.inter b) ⁅l,m⁆ := by
  apply G.ext
  · simp [commutatorElement_def]
  · intro x
    simp only [commutatorElement_def,G.mul_a,G.inv_a,G.inv_p,tile_p,Homeomorph.one_apply,
      Homeomorph.inv_apply,tile_a,mem_inter_iff]
    simp only [show ∀ y, (1 : HA X).symm y = y from fun y => rfl]
    by_cases u : x ∈ U <;> by_cases v : x ∈ V <;> simp [u,v]

variable {M : Subgroup D.G}
lemma tiles_inter (u : D.tiles M U) (v : D.tiles M V) (a : IsClopen U) (b : IsClopen V) :
    D.tiles M (U ∩ V) := by
  intro c l
  have sub : Subgroup.closure (commutatorSet L) ≤ M.comap (D.tile c) := by
    apply (Subgroup.closure_le _).mpr
    intro k p
    obtain ⟨i,j,rfl⟩ := mem_commutatorSet_iff.mp p
    rw [SetLike.mem_coe,Subgroup.mem_comap,← D.tile_inter a b,commutatorElement_def]
    exact M.mul_mem (M.mul_mem (M.mul_mem (u _ _) (v _ _)) (M.inv_mem (u _ _))) (M.inv_mem (v _ _))
  rw [L_perfect] at sub
  exact sub (Subgroup.mem_top l)

lemma tiles_disj (u : D.tiles M U) (v : D.tiles M V) (a : IsClopen U) (b : IsClopen V)
    (d : Disjoint U V) : D.tiles M (U ∪ V) := by
  intro c l
  have e : D.tile c l = D.tile a l * D.tile b l := by
    apply G.ext
    · simp
    · intro x
      by_cases h : x ∈ U
      · simp [tile_a,h,disjoint_left.mp d h]
      · simp [tile_a,h]
  exact e.symm ▸ M.mul_mem (u _ _) (v _ _)

lemma tile_move (r : ∀ k, D.rider k ∈ M) (a : D.thin U) (u : D.tiles M U) (n : ℤ) :
    D.tiles M (D.move n U) := by
  have step (V) (t : D.thin V) : D.tiles M V ↔ D.tiles M (D.move 1 V) := by
    let x := D.rider ⟨_,D.tri_mem t⟩
    have v : ∀ y, y ∈ V ↔ x.p y ∈ D.move 1 V := by
      intro y
      constructor
      · intro h
        change D.tri V y ∈ _
        rw [D.tri_left t h,D.move1_mem]
        exact h
      · intro h
        have b : D.t.symm (x.p y) ∈ V := D.in_move1.mp h
        have e : x.p (D.t.symm (x.p y)) = x.p y :=
          (D.tri_left t b).trans (D.t.apply_symm_apply _)
        rwa [x.p.injective e] at b
    have e := D.tile_conj x t.1 (D.mc 1 t.1) v
    have c (l) : x * D.tile t.1 l * x⁻¹ = D.tile (D.mc 1 t.1) l :=
      e l l (by intro y _;simp [x])
    have xm : x ∈ M := r _
    refine ⟨fun g _ l => ?_, fun g _ l => ?_⟩
    · rw [← c]; exact M.mul_mem (M.mul_mem xm (g _ _)) (M.inv_mem xm)
    · have h := M.mul_mem (M.mul_mem (M.inv_mem xm) (g (D.mc 1 t.1) l)) xm
      rw [← c] at h
      simpa [mul_assoc] using h
  induction n using Int.induction_on with
  | zero => simpa
  | succ n ih =>
    rw [add_comm,← D.mvmv]
    exact (step _ (D.thin_move _ a)).mp ih
  | pred n ih =>
    apply (step _ (D.thin_move _ a)).mpr
    rw [D.mvmv,show 1 + (-(n:ℤ) - 1) = -(n:ℤ) by omega]
    exact ih


variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] (H : D.Coding A)
def cell (a) := H.sym ⁻¹' {a}
lemma cell_c (a) : IsClopen (D.cell H a) := (isClopen_discrete _).preimage H.cs
lemma cell_t (x) : D.thin (D.cell H (H.sym x)) :=
  ⟨D.cell_c H _,D.col x,fun y h => H.same y x h⟩

lemma tiles_win (r : ∀ k, D.rider k ∈ M) (g : D.tiles M univ)
    (b : ∀ a, D.tiles M (D.cell H a)) (x) (n : ℕ) : D.tiles M (D.win H n x) := by
  let C := fun i : ℤ => D.cell H (H.sym ((D.t ^ i) x))
  let B := fun i => D.move (-i) (C i)
  have o (i) : IsClopen (B i) := D.mc _ (D.cell_c H _)
  have l (i) : D.tiles M (B i) := D.tile_move r (D.cell_t H _) (b _) _
  have w (s : Finset ℤ) : D.tiles M (⋂ i ∈ s, B i) := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert i s _ ih =>
      rw [show (⋂ j ∈ insert i s, B j) = B i ∩ ⋂ j ∈ s, B j by ext; simp]
      exact D.tiles_inter (l i) ih (o i) ⟨isClosed_iInter fun k => isClosed_iInter fun _ =>
        (o k).1,isOpen_biInter_finset fun k _ => (o k).2⟩
  convert w (Finset.Icc (-(n:ℤ)) n) using 1
  ext y
  simp [B,C,cell,win]

lemma tiles_all [CompactSpace X] [Finite A] (r : ∀ k, D.rider k ∈ M)
    (g : D.tiles M univ) (b : ∀ a, D.tiles M (D.cell H a)) (c : IsClopen U) : D.tiles M U := by
  apply D.win_generate H (p := D.tiles M) c
  · intro t x
    have e : D.tile t x = 1 := by apply G.ext <;> simp [tile_a]
    exact e.symm ▸ M.one_mem
  · exact fun _ _ _ _ p q d l j => D.tiles_disj l j p q d
  · exact fun _ _ _ => D.tiles_win H r g b _ _

lemma lamps_in (h : ∀ U, IsClopen U → D.tiles M U) {f : X → L} (c : Continuous f) :
    D.lamps f c ∈ M := by
  have z (s : Set L) (w : s.Finite) :
      ∃ g ∈ M, g.p = 1 ∧ ∀ x, g.a x = if f x ∈ s then f x else 1 := by
    induction s,w using Set.Finite.induction_on with
    | empty => exact ⟨1,M.one_mem,rfl,by simp⟩
    | @insert k s b _ ih =>
      obtain ⟨g,r,p,v⟩ := ih
      have o := (isClopen_discrete {k}).preimage c
      refine ⟨_,M.mul_mem (h _ o o k) r,by simp [p],fun x => ?_⟩
      by_cases y : f x = k
      · simp [tile_a,p,v,y,b]
      · simp [tile_a,p,v,y]
  obtain ⟨g,a,y,e⟩ := z univ finite_univ
  rw [show D.lamps f c = g by apply G.ext <;> simp [y,e]]
  exact a

theorem G_fg [CompactSpace X] [Finite A] (H : D.Coding A) : Group.FG D.G := by
  have fg := (Group.fg_iff_subgroup_fg _).mpr (D.E_fg H)
  obtain ⟨s,w,j⟩ := Group.fg_iff.mp fg
  let T := fun p : A × L => D.tile (D.cell_c H p.1) p.2
  let K := D.rider '' s ∪ range (D.tile isClopen_univ) ∪ range T
  have fk : K.Finite := ((j.image _).union (finite_range _)).union (finite_range _)
  let M := Subgroup.closure K
  have r (x) : D.rider x ∈ M := by
    have z : Subgroup.closure s ≤ M.comap D.rider :=
      (Subgroup.closure_le _).mpr fun x h => Subgroup.subset_closure (show D.rider x ∈ K from
        Or.inl (Or.inl (mem_image_of_mem _ h)))
    rw [w] at z
    exact z (Subgroup.mem_top _)
  have u : D.tiles M univ := fun _ x =>
    Subgroup.subset_closure (show D.tile isClopen_univ x ∈ K from Or.inl (Or.inr (mem_range_self x)))
  have v (a) : D.tiles M (D.cell H a) := fun _ x =>
    Subgroup.subset_closure (show T (a,x) ∈ K from Or.inr (mem_range_self (a,x)))
  refine Group.fg_iff.mpr ⟨K,top_unique ?_,fk⟩
  intro g _
  exact (D.split g) ▸ M.mul_mem (r _) (D.lamps_in (fun _ c => D.tiles_all H r u v c) g.cont)


/- Point subgroups above isolated points. -/
abbrev Site (X : Type) [TopologicalSpace X] := {x : X // IsClopen {x}}
def sites (X : Type) [TopologicalSpace X] := DenseRange (fun x : Site X => x.val)

def siteMap (g : HA X) (x : Site X) : Site X :=
  ⟨g x.val,by
    rw [show {g x.val} = g.symm ⁻¹' {x.val} by ext; simp [g.symm_apply_eq]]
    exact x.property.preimage g.symm.continuous⟩

def atom (x : Site X) : L →* D.G := D.tile x.property
@[simp] lemma atom_p (x l) : (D.atom x l).p = 1 := rfl
@[simp] lemma atom_self (x l) : (D.atom x l).a x.val = l := if_pos rfl
lemma atom_else (x l) {y} (h : y ≠ x.val) : (D.atom x l).a y = 1 := if_neg h
lemma atom_inj (x) : Injective (D.atom x) := fun a b h =>
  by simpa using congrArg (fun g : D.G => g.a x.val) h

lemma atom_conj (g : D.G) (x : Site X) (l : L) :
    g * D.atom x l * g⁻¹ = D.atom (siteMap g.p x) (g.a x.val * l * (g.a x.val)⁻¹) :=
  D.tile_conj g x.property (siteMap g.p x).property
    (fun _ => g.p.injective.eq_iff.symm) l _ (fun _ h => by rw [show _ = x.val from h])

lemma conj_fixed {g : D.G} {x : Site X} (e : g.p x.val = x.val) (l : L) :
    g * D.atom x l * g⁻¹ = D.atom x (g.a x.val * l * (g.a x.val)⁻¹) := by
  rw [D.atom_conj,show siteMap g.p x = x by exact Subtype.ext e]

lemma site_eq {x y : Site X} {l m} (h : D.atom x l = D.atom y m) (n : m ≠ 1) : x = y := by
  by_contra v
  have r : y.val ≠ x.val := fun a => v (Subtype.ext a.symm)
  have e := congrArg (fun g : D.G => g.a y.val) h
  simp [D.atom_else _ _ r,Ne.symm n] at e

lemma atom_fixes {g : D.G} (x : Site X) (h : ∀ l, g * D.atom x l * g⁻¹ = D.atom x l) :
    g.p x.val = x.val ∧ g.a x.val = 1 := by
  obtain ⟨l,b⟩ := exists_ne (1 : L)
  have k : g.p x.val = x.val := congrArg Subtype.val
    (D.site_eq ((D.atom_conj g x l).symm.trans (h l)) b)
  refine ⟨k,L_center (fun m => ?_)⟩
  exact mul_inv_eq_iff_eq_mul.mp (D.atom_inj x ((D.conj_fixed k m).symm.trans (h m)))

lemma site_C [T2Space X] (r : sites X) (g : D.G)
    (h : ∀ x l, g * D.atom x l * g⁻¹ = D.atom x l) : g = 1 := by
  have u (x) := D.atom_fixes x (h x)
  apply G.ext
  · exact congrFun (r.equalizer g.p.continuous continuous_id (funext fun x => (u x).1))
  · exact congrFun (r.equalizer g.cont continuous_const (funext fun x => (u x).2))

def driver : D.G →* HA X := MonoidHom.mk' G.p (fun _ _ => rfl)
abbrev K : Subgroup D.G := D.driver.ker
@[simp] lemma flat {g : D.G} : g ∈ D.K ↔ g.p = 1 := Iff.rfl

lemma atom_in (x l) : D.atom x l ∈ D.K := rfl
lemma K_normalizes {g : D.G} (h : g ∈ D.K) (x : Site X) (l) :
    g * D.atom x l * g⁻¹ ∈ (D.atom x).range :=
  ⟨_,(D.conj_fixed (x := x) (g := g) (by rw [D.flat] at h; rw [h];rfl) l).symm⟩

lemma comm_normal {B : Subgroup D.G} (n : B.Normal) {g} (a : g ∈ B) (h : D.G) :
    g * h * g⁻¹ * h⁻¹ ∈ B := by
  rw [mul_assoc,mul_assoc]
  exact B.mul_mem a (n.conj_mem _ (B.inv_mem a) _)


lemma atom_dichotomy {B : Subgroup D.G} (n : B.Normal) (x : Site X) :
    (∀ l, D.atom x l ∈ B) ∨ (∀ g ∈ B, ∀ l, g * D.atom x l * g⁻¹ = D.atom x l) := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (B.comap (D.atom x)) inferInstance with e|e
  swap
  · left; intro l; exact show l ∈ B.comap _ from e.symm ▸ Subgroup.mem_top _
  right
  have missing (k : D.G) (m : k ∈ B) (p : k.p x.val = x.val) :
      ∀ l, k * D.atom x l * k⁻¹ = D.atom x l := by
    intro l
    have v := D.comm_normal n m (D.atom x l)
    rw [D.conj_fixed p,← map_inv,← map_mul] at v
    have u : k.a x.val * l * (k.a x.val)⁻¹ * l⁻¹ ∈ B.comap (D.atom x) := v
    rw [e,Subgroup.mem_bot,mul_inv_eq_one] at u
    rw [D.conj_fixed p,u]
  intro g m
  apply missing g m
  by_contra v
  obtain ⟨l,a⟩ := exists_ne (1 : L)
  have j := D.comm_normal n m (D.atom x l)
  rw [D.atom_conj] at j
  have p := (D.atom_fixes x (missing _ j (by simp))).2
  have ne : x.val ≠ (siteMap g.p x).val := Ne.symm v
  simp [D.atom_else _ _ ne,show (1 : HA X).symm x.val = x.val from rfl,a] at p

lemma image_flat [T2Space X] (r : sites X) (φ : MulAut D.G) (x : Site X) (l) :
    φ (D.atom x l) ∈ D.K := by
  let B := D.K.comap φ.toMonoidHom
  rcases D.atom_dichotomy (B := B) inferInstance x with z|z
  · exact z l
  · exfalso
    obtain ⟨m,a⟩ := exists_ne (1:L)
    have e : φ (D.atom x m) = 1 := by
      apply D.site_C r
      intro y k
      apply mul_inv_eq_iff_eq_mul.mpr
      symm
      have t : φ.symm (D.atom y k) ∈ B := by
        change φ (φ.symm _) ∈ D.K
        rw [φ.apply_symm_apply]
        exact D.atom_in _ _
      simpa using congrArg φ (mul_inv_eq_iff_eq_mul.mp (z _ t m))
    exact a (D.atom_inj x (φ.injective (by rw [e,map_one,map_one])))

def lands (φ : MulAut D.G) (x y : Site X) := ∀ l, φ (D.atom x l) ∈ (D.atom y).range

lemma land_if [T2Space X] (r : sites X) (φ : MulAut D.G) (x y : Site X)
    (v : ∃ l, (φ (D.atom x l)).a y.val ≠ 1) : D.lands φ x y := by
  let f := φ.toMonoidHom.comp (D.atom x)
  let B := (D.atom y).range.comap f
  have n : B.Normal := by
    constructor
    intro l a b
    rw [Subgroup.mem_comap] at a ⊢
    obtain ⟨k,e⟩ := a
    rw [map_mul,map_mul,map_inv,← e]
    exact D.K_normalizes (D.image_flat r φ x b) y k
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal B n with e|e
  swap
  · exact fun l => show l ∈ B from e.symm ▸ Subgroup.mem_top _
  obtain ⟨l,t⟩ := v
  exfalso
  refine t (D.atom_fixes y (g := φ (D.atom x l)) ?_).2
  intro k
  let g := φ.symm (D.atom y k)
  have u : g ∈ D.K := D.image_flat r φ.symm y k
  obtain ⟨m,b⟩ := D.K_normalizes u x l
  have eq : f m = D.atom y k * f l * (D.atom y k)⁻¹ := by
    change φ (D.atom x m) = _ * φ _ * _
    rw [b,map_mul,map_mul,map_inv,show φ g = D.atom y k from φ.apply_symm_apply _]
  have j : m * l⁻¹ ∈ B := by
    rw [Subgroup.mem_comap,map_mul,map_inv,eq,mul_assoc,mul_assoc]
    exact (D.atom y).range.mul_mem ⟨k,rfl⟩ (by
      rw [← map_inv];exact D.K_normalizes (D.image_flat r φ x l) y _)
  rw [e,Subgroup.mem_bot,mul_inv_eq_one] at j
  rw [j] at eq
  exact mul_inv_eq_iff_eq_mul.mpr (mul_inv_eq_iff_eq_mul.mp eq.symm).symm


variable [T2Space X] (r : sites X)

lemma land_exists (r : sites X) (φ : MulAut D.G) (x : Site X) : ∃ y, D.lands φ x y := by
  obtain ⟨l,n⟩ := exists_ne (1:L)
  let g := φ (D.atom x l)
  have z : g.p = 1 := D.image_flat r φ x l
  have any : ∃ y : Site X, g.a y.val ≠ 1 := by
    by_contra! t
    have e : g = 1 := G.ext (by simp [z])
      (congrFun (r.equalizer g.cont continuous_const (funext t)))
    exact n (D.atom_inj _ (φ.injective (by simpa [g] using e)))
  obtain ⟨y,t⟩ := any
  exact ⟨y,D.land_if r φ x y ⟨l,t⟩⟩

def perm (r : sites X) (φ : MulAut D.G) (x : Site X) : Site X :=
  (D.land_exists r φ x).choose
lemma land (r : sites X) (φ : MulAut D.G) (x : Site X) :
    D.lands φ x (D.perm r φ x) := (D.land_exists r φ x).choose_spec

lemma atom_ne {x : Site X} {l} (n : l ≠ 1) {φ : MulAut D.G} {y k}
    (h : D.atom y k = φ (D.atom x l)) : k ≠ 1 := by
  intro a
  subst k
  exact n (D.atom_inj _ (φ.injective (by rw [← h];simp)))

lemma land_eq (r : sites X) {φ : MulAut D.G} {x y : Site X} (a : D.lands φ x y) :
    D.perm r φ x = y := by
  obtain ⟨l,n⟩ := exists_ne (1:L)
  obtain ⟨k,b⟩ := D.land r φ x l
  obtain ⟨j,c⟩ := a l
  exact D.site_eq (b.trans c.symm) (D.atom_ne n c)

lemma perm_mul (r : sites X) (φ ψ : MulAut D.G) (x) :
    D.perm r (φ*ψ) x = D.perm r φ (D.perm r ψ x) := by
  apply D.land_eq r
  intro l
  obtain ⟨k,a⟩ := D.land r ψ x l
  change φ (ψ _) ∈ _
  rw [← a]
  exact D.land r φ _ _

lemma perm_id (r : sites X) (x) : D.perm r 1 x = x :=
  D.land_eq r (fun l => ⟨l,rfl⟩)

lemma perm_symm (r : sites X) (φ : MulAut D.G) (x) :
    D.perm r φ.symm (D.perm r φ x) = x := by
  change D.perm r φ⁻¹ _ = _
  rw [← D.perm_mul,inv_mul_cancel,D.perm_id]

lemma preland (r : sites X) (φ : MulAut D.G) (x) : D.lands φ.symm (D.perm r φ x) x := by
  have u := D.land r φ.symm (D.perm r φ x)
  rwa [D.perm_symm] at u

lemma perm_inner (r : sites X) (g : D.G) (x) : D.perm r (MulAut.conj g) x = siteMap g.p x :=
  D.land_eq r (fun _ => ⟨_,(D.atom_conj g x _).symm⟩)

lemma perm_action (r : sites X) (φ : MulAut D.G) (g) (x) :
    D.perm r φ (siteMap g.p x) = siteMap (φ g).p (D.perm r φ x) := by
  have e : φ * MulAut.conj g = MulAut.conj (φ g) * φ := by
    ext1 k
    simp [MulAut.mul_apply]
  rw [← D.perm_inner r,← D.perm_mul,e,D.perm_mul,D.perm_inner r]

lemma charK (r : sites X) (φ : MulAut D.G) {g} (h : g ∈ D.K) : φ g ∈ D.K := by
  rw [flat] at h ⊢
  apply Homeomorph.ext
  apply congrFun
  apply r.equalizer (φ g).p.continuous continuous_id
  funext x
  have e := D.perm_action r φ g (D.perm r φ.symm x)
  have u : D.perm r φ (D.perm r φ.symm x) = x := D.perm_symm r φ.symm x
  rw [h,show siteMap 1 (D.perm r φ.symm x) = D.perm r φ.symm x from rfl,u] at e
  exact congrArg Subtype.val e.symm


lemma flat_at {g : D.G} (h : g ∈ D.K) (x : Site X) :
    g.a x.val = 1 ↔ ∀ l, g * D.atom x l * g⁻¹ = D.atom x l := by
  refine ⟨fun e l => ?_,fun e => (D.atom_fixes x e).2⟩
  have u : g.p x.val = x.val := by rw [D.flat.mp h];rfl
  rw [D.conj_fixed u,e]
  simp

lemma carry_zero (r : sites X) (φ : MulAut D.G) {g} (h : g ∈ D.K)
    {x : Site X} (e : g.a x.val = 1) : (φ g).a (D.perm r φ x).val = 1 := by
  rw [D.flat_at (D.charK r φ h)]
  intro l
  obtain ⟨k,s⟩ := D.preland r φ x l
  have j := congrArg φ ((D.flat_at h x).mp e k)
  simpa [map_mul,s] using j

def graph (φ : MulAut D.G) (x y : X) :=
  ∀ g ∈ D.K, g.a x = 1 ↔ (φ g).a y = 1

lemma graph_site (r : sites X) (φ : MulAut D.G) (x : Site X) :
    D.graph φ x.val (D.perm r φ x).val := by
  intro g h
  refine ⟨D.carry_zero r φ h,fun e => ?_⟩
  simpa [D.perm_symm] using D.carry_zero r φ.symm (D.charK r φ h) e

lemma graph_swap (r : sites X) {φ : MulAut D.G} {x y} (a : D.graph φ x y) :
    D.graph φ.symm y x := fun g h => by simpa using (a _ (D.charK r φ.symm h)).symm

lemma graph_closed (φ : MulAut D.G) : IsClosed {p : X × X | D.graph φ p.1 p.2} := by
  have e : {p : X × X | D.graph φ p.1 p.2} = ⋂ g : D.K, (fun p =>
      (g.val.a p.1,(φ g.val).a p.2)) ⁻¹' {t : L × L | t.1 = 1 ↔ t.2 = 1} := by
    ext p
    simp [graph,Subtype.forall]
  rw [e]
  exact isClosed_iInter fun g => (isClosed_discrete _).preimage
    ((g.val.cont.comp continuous_fst).prodMk ((φ g.val).cont.comp continuous_snd))

lemma graph_unique (s : sep (X := X)) {φ : MulAut D.G} {x z y}
    (a : D.graph φ x y) (b : D.graph φ z y) : x = z := by
  by_contra h
  obtain ⟨U,c,hx,hz⟩ := s x z h
  obtain ⟨l,n⟩ := exists_ne (1 : L)
  have v : D.tile c l ∈ D.K := rfl
  have p := (a _ v).trans (b _ v).symm
  simp [tile_a,hx,hz,n] at p

end Track

lemma graph_homeo {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (R : X → X → Prop) (cl : IsClosed {p : X × X | R p.1 p.2})
    (f : ∀ i, ∃ j, R i j) (b : ∀ j, ∃ i, R i j)
    (l : ∀ {x y z}, R x z → R y z → x = y)
    (r : ∀ {x y z}, R x y → R x z → y = z) :
    ∃ g : HA X, ∀ x, R x (g x) := by
  choose u e using f
  have bij : Bijective u := by
    refine ⟨fun x y h => l (e x) (h.symm ▸ e y),fun j => ?_⟩
    obtain ⟨x,a⟩ := b j
    exact ⟨x,r (e x) a⟩
  have c : Continuous u := by
    rw [continuous_iff_isClosed]
    intro U h
    have eq : u ⁻¹' U = Prod.fst '' ({p : X × X | R p.1 p.2} ∩ Prod.snd ⁻¹' U) := by
      ext x
      refine ⟨fun a => ⟨(x,u x),⟨e x,a⟩,rfl⟩,?_⟩
      rintro ⟨⟨x,y⟩,⟨p,q⟩,rfl⟩
      change u x ∈ U
      rw [r (e x) p]
      exact q
    rw [eq]
    exact continuous_fst.isClosedMap _ (cl.inter (h.preimage continuous_snd))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective u bij) c,e⟩


namespace Track
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] (D : Track X)

lemma graph_onto (r : sites X) (φ : MulAut D.G) (x : X) : ∃ y, D.graph φ x y := by
  have u : IsClosed (Prod.fst '' {p : X × X | D.graph φ p.1 p.2}) :=
    continuous_fst.isClosedMap _ (D.graph_closed φ)
  obtain ⟨⟨v,y⟩,p,t⟩ := u.closure_eq ▸ (show x ∈ closure
    (Prod.fst '' {p : X × X | D.graph φ p.1 p.2}) from
    closure_mono (s := range (fun z : Site X => z.val)) (by
      rintro _ ⟨z,rfl⟩
      exact ⟨(_, _), D.graph_site r φ z,rfl⟩) (r x))
  exact ⟨y, (show v=x from t) ▸ p⟩

lemma extend (r : sites X) (s : sep (X := X)) (φ : MulAut D.G) :
    ∃ g : HA X, ∀ x : Site X, g x.val = (D.perm r φ x).val := by
  have u : ∀ {x y z}, D.graph φ x y → D.graph φ x z → y = z :=
    fun p q => D.graph_unique s (D.graph_swap r p) (D.graph_swap r q)
  obtain ⟨g,e⟩ := graph_homeo _ (D.graph_closed φ) (D.graph_onto r φ) (by
    intro j
    obtain ⟨i,h⟩ := D.graph_onto r φ.symm j
    exact ⟨i,D.graph_swap r h⟩) (fun a b => D.graph_unique s a b) u
  exact ⟨g,fun x => u (e _) (D.graph_site r φ x)⟩

lemma represent (r : sites X) (s : sep (X := X)) :
    ∃ H : MulAut D.G →* D.N, (∀ φ (x : Site X), (H φ).val x.val = (D.perm r φ x).val) ∧
        ∀ g, (H (MulAut.conj g)).val = g.p := by
  choose f e using D.extend r s
  have m (φ ψ) : f (φ * ψ) = f φ * f ψ := by
    apply Homeomorph.ext
    apply congrFun
    apply r.equalizer (Homeomorph.continuous _) (Homeomorph.continuous _)
    funext x
    simp only [comp_apply,Homeomorph.mul_apply,e,D.perm_mul]
  let L : MulAut D.G →* HA X := MonoidHom.mk' f m
  have n (φ) (g : D.G) : L φ * g.p * (L φ)⁻¹ = (φ g).p := by
    rw [mul_inv_eq_iff_eq_mul]
    apply Homeomorph.ext
    apply congrFun
    apply r.equalizer (Homeomorph.continuous _) (Homeomorph.continuous _)
    funext x
    change f φ (g.p x.val) = (φ g).p (f φ x.val)
    rw [e,show g.p x.val = (siteMap g.p x).val from rfl,e,D.perm_action]
    rfl
  have t (φ) (g) (h : g ∈ D.E) : L φ * g * (L φ)⁻¹ ∈ D.E := by
    have b := n φ (D.rider ⟨g,h⟩)
    rw [rider_p] at b
    rw [b]
    exact G.mem _
  have q (φ) : L φ ∈ D.N := D.norm_of_both (t φ) (by simpa using t φ⁻¹)
  refine ⟨L.codRestrict _ q,e,fun g => ?_⟩
  apply Homeomorph.ext
  apply congrFun
  apply r.equalizer (Homeomorph.continuous _) (Homeomorph.continuous _)
  funext x
  exact (e _ _).trans (congrArg Subtype.val (D.perm_inner r g x))


end Track

abbrev Inn (G : Type) [Group G] := (MulAut.conj : G →* MulAut G).range
lemma inn_normal (G : Type) [Group G] : (Inn G).Normal := by
  constructor
  rintro _ ⟨g,rfl⟩ φ
  refine ⟨φ g,?_⟩
  ext1 h
  simp [MulAut.mul_apply]

namespace Track
variable {X : Type} [TopologicalSpace X] (D : Track X)

def anchor (x : Site X) : Subgroup (MulAut D.G) where
  carrier := {φ | ∀ l, φ (D.atom x l) = D.atom x l}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro φ ψ a b l
    rw [MulAut.mul_apply,b,a]
  inv_mem' := by
    intro φ a l
    change φ.symm _ = _
    rw [φ.symm_apply_eq,a]

lemma anchor_finite [T2Space X] (r : sites X) (x : Site X)
    (f : (range fun φ => D.perm r φ x).Finite) : (D.anchor x).FiniteIndex := by
  let A := range fun φ => D.perm r φ x
  have : Finite A := f
  choose k t using fun φ l => D.land r φ x l
  let m (φ) : A × (L → L) := (⟨_,mem_range_self (f := fun φ => D.perm r φ x) φ⟩,k φ)
  apply finite_labels _ m
  intro φ ψ e l
  have a : D.perm r φ x = D.perm r ψ x := congrArg (fun z => z.1.val) e
  have h : k φ = k ψ := congrArg Prod.snd e
  change φ.symm (ψ _) = _
  rw [φ.symm_apply_eq,← t,← t,a,h]

lemma approx_atom [T2Space X] (r : sites X) (x : Site X)
    (f : (range fun φ => D.perm r φ x).Finite)
    {φ : MulAut D.G} (a : Near (Inn D.G) φ) :
    ∃ g : D.G, ∀ l, φ (D.atom x l) = g * D.atom x l * g⁻¹ := by
  have i := D.anchor_finite r x f
  have n := inn_normal D.G
  have v := a (Inn D.G ⊔ D.anchor x) (Subgroup.finiteIndex_of_le le_sup_right) le_sup_left
  obtain ⟨_,⟨g,rfl⟩,ψ,t,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp v
  exact ⟨g,fun l => by rw [MulAut.mul_apply,t l]; rfl⟩

lemma agree_atoms [T2Space X] (r : sites X) {φ ψ : MulAut D.G}
    (h : ∀ x l, φ (D.atom x l) = ψ (D.atom x l)) : φ = ψ := by
  ext1 g
  have u : ∀ x l, ψ.symm (φ (D.atom x l)) = D.atom x l :=
    fun x l => by rw [h,ψ.symm_apply_apply]
  have w (x l) : ψ.symm (φ g) * D.atom x l * (ψ.symm (φ g))⁻¹ =
      g * D.atom x l * g⁻¹ := by
    have a := congrArg (fun z => ψ.symm (φ z)) (D.atom_conj g x l)
    simp only [map_mul,map_inv,u] at a
    rw [D.atom_conj g x l]
    simpa only [map_mul,map_inv] using a
  have e : g⁻¹ * ψ.symm (φ g) = 1 := by
    apply D.site_C r
    intro x l
    rw [mul_inv_rev,inv_inv,← mul_assoc,mul_assoc g⁻¹ _ (D.atom x l),
      mul_assoc g⁻¹ _ (ψ.symm (φ g))⁻¹,w]
    group
  exact ψ.symm_apply_eq.mp (inv_mul_eq_one.mp e).symm

def decoder : (L → L) → L := invFun (fun a k : L => a*k*a⁻¹)
lemma decode (y : L) : decoder (fun k => y*k*y⁻¹) = y :=
  Function.leftInverse_invFun (f := fun a k : L => a*k*a⁻¹)
    (fun _ _ h => L_unique (congrFun h)) y

lemma over_id [T2Space X] (r : sites X) (φ : MulAut D.G)
    (i : ∀ x, D.perm r φ x = x)
    (q : ∀ x, (range fun ψ => D.perm r ψ x).Finite)
    (a : Near (Inn D.G) φ) : φ ∈ Inn D.G := by
  let c := D.tile isClopen_univ
  let t := fun x k => (φ (c k)).a x
  have ct : Continuous t := continuous_pi fun k => (φ (c k)).cont
  let g := D.lamps (decoder ∘ t) (continuous_of_discreteTopology.comp ct)
  refine ⟨g,D.agree_atoms r (fun x l => ?_)⟩
  obtain ⟨b,e⟩ := D.approx_atom r x (q x) a
  have fx : b.p x.val = x.val := by
    have j : D.lands (MulAut.conj b) x x := by
      intro k
      change b * D.atom x k * b⁻¹ ∈ _
      rw [← e]
      simpa only [i] using D.land r φ x k
    exact congrArg Subtype.val ((D.perm_inner r b x).symm.trans (D.land_eq r j))
  have h (k) : t x.val k = b.a x.val * k * (b.a x.val)⁻¹ := by
    have h0 : (D.atom x k)⁻¹ * c k ∈ D.K := by rw [flat]; simp [c]
    have v : ((D.atom x k)⁻¹ * c k).a x.val = 1 := by
      simp [c, tile_a,show (1 : HA X).symm x.val = x.val from rfl]
    have u := D.carry_zero r φ h0 v
    rw [i,map_mul,map_inv,e,D.conj_fixed fx,G.mul_a,G.inv_a,D.atom_p,
      show (1 : HA X).symm = 1 from rfl,
      D.flat.mp (D.charK r φ (show c k ∈ D.K from rfl)),Homeomorph.one_apply,
      Homeomorph.one_apply,D.atom_self] at u
    exact (inv_mul_eq_one.mp u).symm
  change g * D.atom x l * g⁻¹ = _
  rw [D.conj_fixed (g := g) (x := x) rfl,e,D.conj_fixed fx]
  have d : g.a x.val = b.a x.val := by
    change decoder (t x.val) = _
    rw [funext h, decode]
  rw [d]


variable [T2Space X] [CompactSpace X]

def locallyFinite := ∀ x : Site X, (range (fun h : D.N => h.val x.val)).Finite

lemma perm_finite (r : sites X) (s : sep (X := X)) (a : D.locallyFinite)
    (x : Site X) : (range fun φ => D.perm r φ x).Finite := by
  obtain ⟨f,e,_⟩ := D.represent r s
  apply Set.Finite.of_finite_image (f := Subtype.val)
  · apply (a x).subset
    rintro _ ⟨_,⟨φ,rfl⟩,rfl⟩
    exact ⟨f φ,e _ _⟩
  · exact Subtype.val_injective.injOn

lemma G_rf (r : sites X) (s : sep (X := X)) (a : D.locallyFinite) (g : D.G)
    (n : Near ⊥ g) : g = 1 := by
  have t := n.push (MulAut.conj : D.G →* MulAut D.G) (L := ⊥) (by simp)
  apply D.site_C r
  intro x
  exact t _ (D.anchor_finite r x (D.perm_finite r s a x)) bot_le

lemma G_outer (r : sites X) (s : sep (X := X)) (a : D.locallyFinite)
    (w : ∀ g : D.N, Near (D.E.subgroupOf D.N) g → g.val ∈ D.E)
    (φ : MulAut D.G) (n : Near (Inn D.G) φ) : φ ∈ Inn D.G := by
  obtain ⟨H,e,t⟩ := D.represent r s
  have u : (H φ).val ∈ D.E := w _ (n.push H (by
    rintro _ ⟨g,rfl⟩
    rw [Subgroup.mem_subgroupOf,t]
    exact g.mem))
  let g := D.rider ⟨_,u⟩
  let f := MulAut.conj g
  have m : f ∈ Inn D.G := ⟨g,rfl⟩
  have l : H f = H φ := Subtype.ext (t g)
  have y : Near (Inn D.G) (f⁻¹ * φ) :=
    fun M i q => M.mul_mem (M.inv_mem (q m)) (n _ i q)
  have p (x) : D.perm r (f⁻¹ * φ) x = x := by
    apply Subtype.ext
    rw [← e,map_mul,map_inv,l,inv_mul_cancel]
    rfl
  simpa using (Inn D.G).mul_mem m (D.over_id r _ p (D.perm_finite r s a) y)
end Track


namespace Deck
open Tape Track
variable {s : Bool} {a : Cant → Cant} (b : tuned a)

lemma finite_slot {d : Label s} (h : short d) :
    (range ((side b s).slot d).f).Finite := by
  obtain ⟨n,e⟩ := ENat.ne_top_iff_exists.mp h
  obtain ⟨f,j⟩ := stop_bij (finite_dye a e.symm)
  have : Finite (Leaf ((side b s).C d)) := Finite.of_surjective _ j.surjective
  exact finite_range _

lemma space_site (x : (side b s).Space) (h : short ((side b s).label x)) : IsClopen {x} := by
  let S := side b s
  let d := S.label x
  have g : (S.label ⁻¹' {d}).Finite := by rw [← S.range_slot];exact finite_slot b h
  have c := (short_isolated h).preimage S.co
  have w : {x} = S.label ⁻¹' {d} ∩ (S.label ⁻¹' {d} \ {x})ᶜ := by
    ext y
    by_cases e : y = x
    · simp [e,d,S]
    · simp [e]
  exact ⟨isClosed_singleton,by rw [w]; exact c.2.inter (g.sdiff.isClosed.isOpen_compl)⟩

lemma side_sites (s : Bool) : sites (side b s).Space := by
  have d := (side b s).dense (dense_short s)
  exact d.mono (fun x h => ⟨⟨x,space_site b x h⟩,rfl⟩)

lemma side_lf (s : Bool) : (side b s).D.locallyFinite := by
  let S := side b s
  intro x
  let d := S.label x.val
  have l : short d := by
    obtain ⟨y,e,v⟩ := mem_closure_iff.mp (S.dense (dense_short s) x.val) _
      x.property.2 (mem_singleton _)
    obtain rfl : y = x.val := e
    exact v
  have fs := finite_sheets (s := s) (p := key d) (Or.inl l)
  have m : (⋃ e ∈ {p : Label s | key p = key d}, range (S.slot e).f).Finite := by
    apply fs.biUnion
    intro e h
    apply finite_slot b
    unfold short
    rw [show key e = key d from h]; exact l
  apply m.subset
  rintro _ ⟨g,rfl⟩
  apply mem_iUnion₂.mpr
  refine ⟨S.imageLabel g.val d,side_perm b g d,?_⟩
  rw [S.range_slot]
  exact (S.tracks g.property x.val).symm

lemma side_sep (s : Bool) : Track.sep (X := (side b s).Space) :=
  (side b s).D.coding_sep (((side b s).proj (side_faith b s)).pull code)
abbrev Factor (s : Bool) := (side b s).D.G
lemma factor_fg (s : Bool) : Group.FG (Factor b s) :=
  (side b s).D.G_fg (((side b s).proj (side_faith b s)).pull code)
lemma factor_rf (s : Bool) (g : Factor b s) (n : Near ⊥ g) : g = 1 :=
  (side b s).D.G_rf (side_sites b s) (side_sep b s) (side_lf b s) g n
lemma factor_outer (s : Bool) (φ : MulAut (Factor b s)) (n : Near (Inn _) φ) : φ ∈ Inn _ :=
  (side b s).D.G_outer (side_sites b s) (side_sep b s) (side_lf b s) (side_detect b) φ n
end Deck


end Ferov
end

/-! ## 7. The product, exchanges of sheets, finite corrections and the invisible outer class -/

open Set Filter Function Topology
noncomputable section
namespace Ferov
open scoped Classical
namespace Track
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (D : Track X)


/- The normalizer acts on the semidirect product by relabeling. -/
def actG (u : D.N) (g : D.G) : D.G :=
  ⟨_,D.nE u.property g.mem,g.a ∘ u.val.symm,g.cont.comp u.val.symm.continuous⟩

lemma act_act (u v : D.N) (g) : D.actG (u*v) g = D.actG u (D.actG v g) := by
  apply G.ext
  · simp [actG,mul_assoc]
  · exact fun _ => rfl

lemma act_id (g) : D.actG 1 g = g := by
  apply G.ext
  · simp [actG]
  · exact fun _ => rfl

def turn (u : D.N) : MulAut D.G where
  toFun := D.actG u
  invFun := D.actG u⁻¹
  left_inv g := by rw [← D.act_act,inv_mul_cancel,D.act_id]
  right_inv g := by rw [← D.act_act,mul_inv_cancel,D.act_id]
  map_mul' g h := by
    apply G.ext
    · intro x
      simp [actG,mul_assoc]
    · intro x
      simp [actG]

def action : D.N →* MulAut D.G := MonoidHom.mk' D.turn
  (fun g h => MulEquiv.ext (fun x => D.act_act g h x))

lemma action_inner {u : D.N} (m : u.val ∈ D.E) : D.action u ∈ Inn D.G := by
  refine ⟨D.rider ⟨_,m⟩,?_⟩
  ext1 g
  change D.rider ⟨_,m⟩ * g * (D.rider ⟨_,m⟩)⁻¹ = D.actG u g
  apply G.ext
  · intro x; simp [actG]
  · intro x; simp [actG]

lemma inner_action (r : sep (X := X)) {u : D.N} (m : D.action u ∈ Inn D.G) : u.val ∈ D.E := by
  obtain ⟨g,h⟩ := m
  suffices g.p = u.val from this ▸ g.mem
  apply Homeomorph.ext
  intro x
  have z : u.val.symm (g.p x) = x := by
    by_contra n
    obtain ⟨U,a,b,d⟩ := r _ _ n
    obtain ⟨l,j⟩ := exists_ne (1:L)
    have e : g * D.tile a l * g⁻¹ = D.actG u (D.tile a l) :=
      congrArg (fun z : MulAut D.G => z (D.tile a l)) h
    rw [mul_inv_eq_iff_eq_mul] at e
    have v := congrArg (fun y : D.G => y.a x) e
    simp [actG,tile_a,d,b] at v
    exact j v
  exact u.val.symm_apply_eq.mp z

end Track

lemma not_separated {Y : Type} [Group Y] {S : Subgroup Y} (x : Y)
    (a : ∀ M : Subgroup Y, M.Normal → M.FiniteIndex → S ≤ M → x ∈ M)
    (n : S.Normal) : Near S x := by
  intro H i b
  exact H.normalCore_le (a H.normalCore inferInstance inferInstance (Subgroup.normal_le_normalCore.mpr b))

lemma move_bad {A B : Type} [Group A] [Group B] (e : A ≃* B) {φ : MulAut A}
    (n : Near (Inn A) φ) (m : φ ∉ Inn A) : ∃ ψ : MulAut B, Near (Inn B) ψ ∧ ψ ∉ Inn B := by
  let f := MulAut.congr e
  have c (x) : f (MulAut.conj x) = MulAut.conj (e x) := by
    ext1 y
    change e (x * e.symm y * x⁻¹) = e x * y * (e x)⁻¹
    simp
  refine ⟨f φ,n.push f.toMonoidHom (by rintro _ ⟨x,rfl⟩; exact ⟨e x,(c x).symm⟩),?_⟩
  rintro ⟨y,h⟩
  exact m ⟨e.symm y,f.injective (by rw [c,e.apply_symm_apply,h])⟩


namespace Track
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {D : Track X} {R : Track Y} {T : Track Z}
namespace Chart
variable (J : D.Chart R)

def cutG (g : R.G) : D.G :=
  ⟨(J.crop g.mem).choose,(J.crop g.mem).choose_spec.1, g.a ∘ J.f,g.cont.comp J.co⟩

lemma cut_ag (g) : J.agrees (J.cutG g).p g.p := (J.crop g.mem).choose_spec.2

def view : R.G →* D.G := MonoidHom.mk' J.cutG (by
  intro g h
  apply G.ext
  · intro x
    apply J.inj
    rw [J.cut_ag,G.mul_p,G.mul_p,Homeomorph.mul_apply,Homeomorph.mul_apply,J.cut_ag,J.cut_ag]
  · intro x
    change (g*h).a (J.f x) = g.a (J.f ((J.cutG h).p x)) * h.a (J.f x)
    rw [J.cut_ag,G.mul_a])
lemma view_p (g) : J.agrees (J.view g).p g.p := J.cut_ag g
lemma view_a (g x) : (J.view g).a x = g.a (J.f x) := rfl
lemma block_range (h : IsClopen (range J.f)) : R.block (range J.f) := by
  refine ⟨h,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨x,e⟩
    exact ⟨D.t.symm x,by rw [J.back,e,R.t.symm_apply_apply]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,J.act x⟩

variable [CompactSpace X] [T2Space Y]
lemma extend_lamp (h : IsClopen (range J.f)) {l : X → L} (c : Continuous l) :
    ∃ f : Y → L, Continuous f ∧ (∀ x, f (J.f x) = l x) ∧ (∀ y ∉ range J.f, f y = 1) := by
  let f := fun y => if a : y ∈ range J.f then l a.choose else 1
  have a (x) : f (J.f x) = l x := by
    have v : J.f x ∈ range J.f := ⟨x,rfl⟩
    rw [show f (J.f x) = l v.choose from dif_pos v,J.inj v.choose_spec]
  have b (y) (n : y ∉ range J.f) : f y = 1 := dif_neg n
  refine ⟨f,?_,a,b⟩
  rw [continuous_def]
  intro U _
  have eq : f ⁻¹' U = J.f '' (l ⁻¹' U) ∪ (range J.f)ᶜ ∩ {y : Y | (1:L) ∈ U} := by
    ext y
    by_cases k : y ∈ range J.f
    · obtain ⟨x,rfl⟩ := k
      simp only [mem_preimage,a,mem_union,mem_inter_iff,mem_compl_iff,mem_range_self,not_true_eq_false,
        false_and,or_false]
      exact (J.inj.mem_set_image (s := l ⁻¹' U) (a := x)).symm
    · simp [b _ k,k,show y ∉ J.f '' (l ⁻¹' U) from fun ⟨z,_,t⟩ => k ⟨z,t⟩]
  rw [eq]
  apply (J.clopen_img h ((isClopen_discrete U).preimage c)).2.union
  apply h.compl.2.inter
  by_cases v : (1:L) ∈ U <;> simp [v]

lemma extend_G (h : IsClopen (range J.f)) (g : D.G) :
    ∃ u : R.G, J.view u = g ∧ ∀ y ∉ range J.f, u.p y = y ∧ u.a y = 1 := by
  obtain ⟨f,r,t⟩ := J.lift_open h g.mem
  obtain ⟨m,p,q⟩ := R.patch (J.block_range h) r
  obtain ⟨l,c,a,b⟩ := J.extend_lamp h g.cont
  let u : R.G := ⟨m,p,l,c⟩
  refine ⟨u,G.ext ?_ a,fun y n => ⟨q.2 y n,b y n⟩⟩
  intro x
  apply J.inj
  exact ((J.view_p u x).trans (q.1 _ (mem_range_self _))).trans (t x).symm
end Chart

lemma pair_iso [CompactSpace X] [CompactSpace Y] [T2Space Z]
    (I : D.Chart T) (J : R.Chart T) (a : IsClopen (range I.f)) (b : IsClopen (range J.f))
    (d : Disjoint (range I.f) (range J.f)) (c : ∀ z, z ∈ range I.f ∨ z ∈ range J.f) :
    Nonempty (T.G ≃* D.G × R.G) := by
  let F := I.view.prod J.view
  refine ⟨MulEquiv.ofBijective F ⟨fun g h e => ?_,?_⟩⟩
  · have u : I.view g = I.view h := congrArg Prod.fst e
    have v : J.view g = J.view h := congrArg Prod.snd e
    apply G.ext
    · intro z
      rcases c z with ⟨x,rfl⟩|⟨y,rfl⟩
      · rw [← I.view_p,← I.view_p,u]
      · rw [← J.view_p,← J.view_p,v]
    · intro z
      rcases c z with ⟨x,rfl⟩|⟨y,rfl⟩
      · rw [← I.view_a,← I.view_a,u]
      · rw [← J.view_a,← J.view_a,v]
  · rintro ⟨g,h⟩
    obtain ⟨u,eu,hu⟩ := I.extend_G a g
    obtain ⟨v,ev,hv⟩ := J.extend_G b h
    have s : I.view v = 1 := by
      have t (x) := hv (I.f x) (disjoint_left.mp d (mem_range_self x))
      exact G.ext (fun x => I.inj ((I.view_p _ _).trans (t x).1)) (fun x => (t x).2)
    have r : J.view u = 1 := by
      have t (y) := hu (J.f y) (disjoint_left.mp d.symm (mem_range_self y))
      exact G.ext (fun x => J.inj ((J.view_p _ _).trans (t x).1)) (fun x => (t x).2)
    exact ⟨u*v,by simp [F,eu,ev,s,r]⟩
end Track


namespace Deck
open Track Tape
abbrev Both := Σ s, Label s
def who (p : Both) := p.1
def whereAt (p : Both) := key p.2
def number (p : Both) := idx p.2
lemma who_cont : Continuous who := continuous_sigma_iff.mpr fun _ => continuous_const
lemma where_cont : Continuous whereAt := continuous_sigma_iff.mpr fun _ => key_cont
lemma number_cont : Continuous number := continuous_sigma_iff.mpr fun _ => idx_cont
lemma both_eq {p q} (w : who p = who q) (k : whereAt p = whereAt q) (n : number p = number q) :
    p = q := by
  obtain ⟨s,x⟩ := p
  obtain ⟨t,y⟩ := q
  obtain rfl : s=t := w
  exact congrArg (Sigma.mk _) (label_eq k n)

variable {a : Cant → Cant} (b : tuned a)
def joint : Family Both where
  C d := dye a d.2
  valid := paint_stable (b.1.comp (addr_cont.comp where_cont))
    ((num_cont.comp where_cont).add continuous_const) number_cont

abbrev Whole := (joint b).Space
abbrev TW := (joint b).D

def put (s : Bool) : (side b s).D.Chart (TW b) where
  f x := ⟨(⟨s,x.val.1⟩,x.val.2),x.property⟩
  co := ((continuous_sigmaMk.comp (side b s).co).prodMk (side b s).co_obs).subtype_mk _
  inj := by
    intro x y e
    have v : (⟨s,x.val.1⟩ : Both) = ⟨s,y.val.1⟩ := congrArg (joint b).label e
    exact (side b s).ext (eq_of_heq (Sigma.mk.inj v).2) (congrArg (joint b).obs e)
  act _ := rfl
  band _ := rfl

lemma put_range (s) : range (put b s).f = (who ∘ (joint b).label) ⁻¹' {s} := by
  ext x
  refine ⟨fun ⟨_,e⟩ => e ▸ rfl,fun h => ?_⟩
  obtain ⟨⟨⟨t,d⟩,w⟩,p⟩ := x
  obtain rfl : t = s := h
  exact ⟨⟨(d,w),p⟩,rfl⟩

lemma put_open (s) : IsClopen (range (put b s).f) := by
  rw [put_range]
  exact (isClopen_discrete _).preimage (who_cont.comp (joint b).co)

lemma whole_iso : Nonempty ((TW b).G ≃* Factor b true × Factor b false) := by
  apply pair_iso (put b true) (put b false) (put_open b _) (put_open b _)
  · rw [put_range,put_range]
    exact disjoint_left.mpr fun x h t => Bool.false_ne_true (Eq.trans (Eq.symm t) h)
  · intro z
    rw [put_range,put_range]
    simp only [mem_preimage,mem_singleton_iff,comp_apply]
    cases who ((joint b).label z) <;> simp

lemma whole_sep : Track.sep (X := Whole b) := by
  intro x y n
  let f := who ∘ (joint b).label
  have c := who_cont.comp (joint b).co
  by_cases e : f x = f y
  · have g : (joint b).obs x ≠ (joint b).obs y := by
      intro v
      have i : (joint b).C ((joint b).label x) = (joint b).C ((joint b).label y) :=
        recover (dye_good _ _) (dye_good _ _) ((joint b).ok_obs x) (by rw [v];exact y.property)
      apply n
      apply (joint b).ext _ v
      have k : ∀ (u v : Both), who u = who v → (joint b).C u = (joint b).C v → u = v := by
        rintro ⟨s,d⟩ ⟨t,l⟩ h p
        obtain rfl : s=t := h
        exact congrArg (Sigma.mk _) (dye_inj b.2.1 p)
      exact k _ _ e i
    obtain ⟨U,a,m,z⟩ := master.coding_sep code _ _ g
    exact ⟨_,a.preimage (joint b).co_obs,m,z⟩
  · exact ⟨_,(isClopen_discrete {f x}).preimage c,rfl,Ne.symm e⟩


end Deck
namespace Track
variable {X : Type} [TopologicalSpace X] (D : Track X) {U V : Set X}

def tick (a : D.block U) : D.N :=
  ⟨_,D.mask_norm a (D.F.mul_mem D.t_mem D.t_mem)⟩

lemma tick_at (a : D.block U) {x} (h : x ∈ U) : (D.tick a).val x = D.t (D.t x) :=
  (D.masked a (D.F.mul_mem D.t_mem D.t_mem)).1 x h
lemma tick_out (a : D.block U) {x} (h : x ∉ U) : (D.tick a).val x = x :=
  (D.masked a (D.F.mul_mem D.t_mem D.t_mem)).2 x h
lemma tick_change (a : D.block U) (b : D.block V) {h : D.N}
    (m : ∀ x, h.val (D.t x) = D.t (h.val x)) (e : ∀ x, h.val x ∈ V ↔ x ∈ U) :
    h * D.tick a * h⁻¹ = D.tick b := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  apply Homeomorph.ext
  intro x
  change h.val ((D.tick a).val x) = (D.tick b).val (h.val x)
  by_cases u : x ∈ U
  · rw [D.tick_at a u,D.tick_at b ((e x).mpr u),m,m]
  · rw [D.tick_out a u,D.tick_out b (mt (e x).mp u)]

lemma exchange [T2Space X] [CompactSpace X] (a : D.block U) (b : D.block V)
    (d : Disjoint U V) (q : X → X → Prop)
    (cl : IsClosed {p : X × X | q p.1 p.2}) (sym : ∀ {x y}, q x y → q y x)
    (co : ∀ {x y}, q x y → D.col y = D.col x)
    (tr : ∀ {x y}, q x y → q (D.t x) (D.t y))
    (p : ∀ x ∈ U, ∃! y, y ∈ V ∧ q x y)
    (r : ∀ x ∈ V, ∃! y, y ∈ U ∧ q x y) :
    ∃ h : D.N, (∀ x, h.val (D.t x) = D.t (h.val x)) ∧
      (∀ x, h.val x ∈ V ↔ x ∈ U) ∧ (∀ x ∉ U, x ∉ V → h.val x = x) := by
  let R (x y) := ((x ∈ U ∧ y ∈ V) ∨ (x ∈ V ∧ y ∈ U)) ∧ q x y ∨ x ∉ U ∪ V ∧ x = y
  have closed : IsClosed {p : X × X | R p.1 p.2} :=
    ((((a.1.1.preimage continuous_fst).inter (b.1.1.preimage continuous_snd)).union
      ((b.1.1.preimage continuous_fst).inter (a.1.1.preimage continuous_snd))).inter cl).union
      (((a.1.2.union b.1.2).isClosed_compl.preimage continuous_fst).inter
        (isClosed_eq continuous_fst continuous_snd))
  have swap : ∀ {x y}, R x y → R y x := by
    rintro x y (⟨u,v⟩|⟨l,rfl⟩)
    · exact .inl ⟨by tauto,sym v⟩
    · exact .inr ⟨l,rfl⟩
  have all (x) : ∃ y, R x y := by
    by_cases u : x ∈ U
    · obtain ⟨y,⟨i,j⟩,_⟩ := p x u
      exact ⟨y,.inl ⟨Or.inl ⟨u,i⟩,j⟩⟩
    by_cases v : x ∈ V
    · obtain ⟨y,⟨i,j⟩,_⟩ := r x v
      exact ⟨y,.inl ⟨Or.inr ⟨v,i⟩,j⟩⟩
    exact ⟨x,.inr ⟨fun z => z.elim u v,rfl⟩⟩
  have right {x y z} : R x y → R x z → y = z := by
    have f : x ∈ U → x ∉ V := fun k => disjoint_left.mp d k
    simp only [R,mem_union]
    intro hy hz
    by_cases u : x ∈ U
    · exact (p x u).unique (by tauto) (by tauto)
    by_cases v : x ∈ V
    · exact (r x v).unique (by tauto) (by tauto)
    exact (show x = y by tauto).symm.trans (by tauto)
  obtain ⟨h,e⟩ := graph_homeo R closed all (fun y => (all y).imp fun _ => swap)
    (fun u v => right (swap u) (swap v)) (fun u v => right u v)
  have s (x) : h (D.t x) = D.t (h x) := by
    apply right (e _)
    rcases e x with ⟨w,t⟩|⟨w,t⟩
    · exact .inl ⟨by simpa only [a.2,b.2],tr t⟩
    · exact .inr ⟨by simpa only [mem_union,a.2,b.2] using w,congrArg D.t t⟩
  have c (x) : D.col (h x) = D.col x := by
    rcases e x with ⟨_,t⟩|⟨_,t⟩
    · exact co t
    · exact congrArg D.col t.symm
  refine ⟨⟨h,D.sym_norm s c⟩,s,fun x => ?_,fun x u v => ?_⟩
  · change h x ∈ V ↔ _
    have f : x ∈ U → x ∉ V := fun k => disjoint_left.mp d k
    have g : h x ∈ U → h x ∉ V := fun k => disjoint_left.mp d k
    have z := e x
    simp only [R,mem_union] at z
    rcases z with ⟨w,_⟩|⟨w,t⟩
    · tauto
    · rw [← t]
      tauto
  · rcases e x with ⟨w,_⟩|⟨_,t⟩
    · tauto
    · exact t.symm
end Track


namespace Deck
open Track Tape
variable {a : Cant → Cant} (b : tuned a)

def mainTag (s : Bool) := {p : Both | who p = s ∧ number p = 0}
def later (n : ℕ) := {p : Both | (n : ℕ∞) ≤ num (whereAt p)}
def chosen (s : Bool) (n : ℕ) := mainTag s ∩ later n
def bonus (n : ℕ) := {p : Both | number p = ((n+2:ℕ):ℕ∞)}

lemma main_cl (s) : IsClopen (mainTag s) :=
  ((isClopen_discrete {s}).preimage who_cont).inter ((isolated 0).preimage number_cont)
lemma later_cl (n) : IsClopen (later n) := by
  cases n with
  | zero =>
    have e : later 0 = univ := by ext; simp [later]
    rw [e]; exact isClopen_univ
  | succ n =>
    have e : later (n+1) = (num ∘ whereAt) ⁻¹' Ioi (n:ℕ∞) := by
      ext p
      simp only [later,mem_ofPred,mem_preimage,mem_Ioi,comp_apply,Nat.cast_add,Nat.cast_one]
      rw [ENat.natCast_add_one_le_iff]
    rw [e]
    exact (upper n).preimage (num_cont.comp where_cont)

lemma chosen_cl (s n) : IsClopen (chosen s n) := (main_cl s).inter (later_cl n)
lemma bonus_cl (n) : IsClopen (bonus n) := (isolated (n+2)).preimage number_cont
lemma apart (s n) : Disjoint (mainTag s) (bonus n) := by
  apply disjoint_left.mpr
  intro p m j
  have e : (0:ℕ∞) = ((n+2:ℕ):ℕ∞) := m.2.symm.trans j
  have : 0 = n+2 := by exact_mod_cast e
  omega

lemma has_room {n : ℕ} {p : Key} :
    ((n+2:ℕ):ℕ∞) ≤ num p + 2 ↔ (n:ℕ∞) ≤ num p := by
  rw [Nat.cast_add,Nat.cast_ofNat, ENat.add_le_add_iff_right (by decide : (2:ℕ∞) ≠ ⊤)]

def headTag (s : Bool) (p : Key) : Both :=
  ⟨s,⟨(p,0),by
    refine ⟨by simp,fun i h => ?_⟩
    change (0:ℕ∞) = ((i+2:ℕ):ℕ∞) at h
    have : 0 = i+2 := by exact_mod_cast h
    omega⟩⟩

lemma bonus_who {n : ℕ} {d : Both} (h : d ∈ bonus n) :
    addr (whereAt d) n = who d := sided d.2 h
lemma bonus_room {n : ℕ} {d : Both} (h : d ∈ bonus n) :
    (n:ℕ∞) ≤ num (whereAt d) := has_room.mp
      (le_trans (show ((n+2:ℕ):ℕ∞) ≤ number d from le_of_eq (Eq.symm h)) (idx_le d.2))

lemma bonus_tag {n : ℕ} {p : Key} (a : (n:ℕ∞) ≤ num p) :
    ∃ d ∈ bonus n, whereAt d = p := by
  refine ⟨⟨addr p n,⟨(p,((n+2:ℕ):ℕ∞)),?_⟩⟩,rfl,rfl⟩
  refine ⟨has_room.mpr a,fun i e => ?_⟩
  change ((n+2:ℕ):ℕ∞) = ((i+2:ℕ):ℕ∞) at e
  have : n+2 = i+2 := by exact_mod_cast e
  rw [show i=n by omega]

lemma main_unique {s n} {p q : Both} (u : p ∈ chosen s n) (v : q ∈ chosen s n)
    (k : whereAt p = whereAt q) : p = q :=
  both_eq (u.1.1.trans v.1.1.symm) k (u.1.2.trans v.1.2.symm)
lemma bonus_unique {n} {p q : Both} (u : p ∈ bonus n) (v : q ∈ bonus n)
    (k : whereAt p = whereAt q) : p = q :=
  both_eq (by rw [← bonus_who u,← bonus_who v,k]) k (Eq.trans u (Eq.symm v))

def mate (x y : Whole b) :=
  whereAt ((joint b).label x) = whereAt ((joint b).label y) ∧
  erase ((joint b).obs x) = erase ((joint b).obs y)

lemma mate_closed : IsClosed {p : Whole b × Whole b | mate b p.1 p.2} := by
  have t := where_cont.comp (joint b).co
  have u := erase_cont.comp (joint b).co_obs
  exact (isClosed_eq (t.comp continuous_fst) (t.comp continuous_snd)).inter
    (isClosed_eq (u.comp continuous_fst) (u.comp continuous_snd))

lemma mate_step {x y} (h : mate b x y) : mate b ((TW b).t x) ((TW b).t y) := by
  refine ⟨h.1,?_⟩
  change erase ((master.t ^ (1:ℤ)) ((joint b).obs x)) =
    erase ((master.t ^ (1:ℤ)) ((joint b).obs y))
  rw [zpow_one]
  exact erase_step h.2

lemma get_mate {U : Set Both} {x : Whole b} {q : Both} (v : q ∈ U)
    (e : whereAt q = whereAt ((joint b).label x))
    (n : ∃ k : ℕ, number q = k)
    (u : ∀ {p q}, p ∈ U → q ∈ U → whereAt p = whereAt q → p = q) :
    ∃! y, y ∈ (joint b).label ⁻¹' U ∧ mate b x y := by
  let S := joint b
  have t (i) : (S.C (S.label x) i).1 = (S.C q i).1 := by
    change (paint (a (addr (whereAt (S.label x)))) (num (whereAt (S.label x))+2)
      (number (S.label x)) i).1 = (paint (a (addr (whereAt q))) (num (whereAt q)+2) (number q) i).1
    rw [e]
    exact first _ _ _ _ _
  obtain ⟨w,h,j⟩ := erase_cover (S.ok_obs x) (S.valid.root _) (S.valid.root q) t
  refine ⟨⟨(q,w),h⟩,⟨v,e.symm,j⟩,?_⟩
  rintro y ⟨d,c⟩
  have l : S.label y = q := u d v (c.1.symm.trans e.symm)
  apply S.ext l
  have m : marked (S.C q) := by
    obtain ⟨k,p⟩ := n
    change marked (paint _ _ (number q))
    rw [p]
    exact paint_marked _ (p ▸ idx_le q.2)
  exact erase_inj m (by rw [← l]; exact S.ok_obs y) h (c.2.symm.trans j)


def turn {U : Set Both} (h : IsClopen U) : (TW b).N :=
  (TW b).tick ((joint b).from_label h)
lemma turn_in {U : Set Both} (h : IsClopen U) {x} (e : (joint b).label x ∈ U) :
    (turn b h).val x = (TW b).t ((TW b).t x) := (TW b).tick_at _ e
lemma turn_off {U : Set Both} (h : IsClopen U) {x} (e : (joint b).label x ∉ U) :
    (turn b h).val x = x := (TW b).tick_out _ e
lemma replace (s : Bool) (n : ℕ) :
    ∃ k : (TW b).N, k * turn b (bonus_cl n) * k⁻¹ = turn b (chosen_cl s n) ∧
      ∀ {U : Set Both} (a : IsClopen U), Disjoint U (mainTag s) → Disjoint U (bonus n) →
        k * turn b a * k⁻¹ = turn b a := by
  let S := joint b
  have d := (apart s n).symm.mono_right (inter_subset_left (t := later n))
  have p (x) (u : S.label x ∈ bonus n) :
      ∃! y, y ∈ S.label ⁻¹' chosen s n ∧ mate b x y :=
    get_mate b (q := headTag s (whereAt (S.label x))) ⟨⟨rfl,rfl⟩,bonus_room (d := S.label x) u⟩
      rfl ⟨0,by simp [number,idx,headTag]⟩ main_unique
  have r (x) (u : S.label x ∈ chosen s n) :
      ∃! y, y ∈ S.label ⁻¹' bonus n ∧ mate b x y := by
    obtain ⟨q,h,j⟩ := bonus_tag (show (n:ℕ∞) ≤ num (whereAt (S.label x)) from u.2)
    exact get_mate b h j ⟨n+2,h⟩ bonus_unique
  obtain ⟨k,h,w,o⟩ := S.D.exchange (S.from_label (bonus_cl n)) (S.from_label (chosen_cl s n))
    (d.preimage S.label) (mate b) (mate_closed b) (fun v => ⟨v.1.symm,v.2.symm⟩)
    (fun v => (erase_eq.mp v.2).1.symm) (fun e => mate_step b e) p r
  refine ⟨k,S.D.tick_change _ _ h w,fun {U} a j l => ?_⟩
  apply S.D.tick_change _ _ h
  have m (x) (t : S.label x ∈ U) : k.val x = x :=
    o x (disjoint_left.mp l t) (fun e => disjoint_left.mp j t e.1)
  exact fun x => ⟨fun z => (k.val.injective (m _ z)) ▸ z,
    fun z => by rw [m _ z];exact z⟩

lemma short_both {d : Both} (h : num (whereAt d) ≠ ⊤) :
    IsClopen {d} ∧ Finite (Leaf ((joint b).C d)) ∧ ((leaf ((joint b).C d)).t *
      (leaf ((joint b).C d)).t ∈ (leaf ((joint b).C d)).E) := by
  obtain ⟨s,l⟩ := d
  have ch : IsClopen {(⟨s,l⟩ : Both)} := by
    have t := short_isolated (d := l) h
    refine ⟨isClosed_singleton,?_⟩
    simpa using isOpenMap_sigmaMk (i := s) _ t.2
  obtain ⟨k,e⟩ := ENat.ne_top_iff_exists.mp h
  obtain ⟨f,z⟩ := stop_bij (finite_dye a (d := l) e.symm)
  have u : Finite (Leaf ((joint b).C ⟨s,l⟩)) := Finite.of_surjective _ z.surjective
  have t : DiscreteTopology (Leaf ((joint b).C ⟨s,l⟩)) := by infer_instance
  exact ⟨ch,u,(leaf _).finite_square (leaf_visit _) _⟩

lemma small_tags (n : ℕ) : (later n)ᶜ.Finite := by
  let f := fun u : Bool × ℕ => {d : Both | who d = u.1 ∧ whereAt d = near u.2}
  have t (u) : (f u).Finite := by
    let S := {d : Label u.1 | key d = near u.2}
    have fs : S.Finite := finite_sheets (.inl (ENat.natCast_ne_top _))
    apply (fs.image (Sigma.mk u.1)).subset
    rintro ⟨s,d⟩ ⟨e,k⟩
    obtain rfl : s = u.1 := e
    exact ⟨_,k,rfl⟩
  apply ((finite_univ (α := Bool)).prod (finite_Iic n) |>.biUnion (fun i _ => t i)).subset
  intro p h
  have u : num (whereAt p) < (n:ℕ∞) := not_le.mp h
  obtain ⟨k,e,l⟩ := ENat.le_natCast_iff.mp u.le
  exact mem_iUnion₂.mpr ⟨(who p,k),⟨mem_univ _,l⟩,rfl,key_near _ e⟩


lemma short_turn {U : Set Both} (o : IsClopen U) (f : U.Finite)
    (t : ∀ d ∈ U, num (whereAt d) ≠ ⊤) : (turn b o).val ∈ (TW b).E := by
  let S := joint b
  let g := (turn b o).val
  have one (d) (e : d ∈ U) :
      ∃ u ∈ S.D.E, ∀ x ∈ S.label ⁻¹' {d}, g x = u x := by
    obtain ⟨ch,_,k⟩ := short_both b (t d e)
    have h : IsClopen (range (S.slot d).f) := by
      rw [S.range_slot]; exact ch.preimage S.co
    obtain ⟨u,m,p⟩ := (S.slot d).lift_open h k
    refine ⟨u,m,fun x hx => ?_⟩
    obtain ⟨y,rfl⟩ := (show x ∈ range (S.slot d).f by rw [S.range_slot]; exact hx)
    have v := p y
    rw [Homeomorph.mul_apply,(S.slot d).act,(S.slot d).act] at v
    exact (turn_in b o e).trans v
  have all (V : Set Both) (s : V ⊆ U) (l : V.Finite) :
      ∃ u ∈ S.D.E, ∀ x ∈ S.label ⁻¹' V, g x = u x := by
    induction V,l using Set.Finite.induction_on with
    | empty => exact ⟨1,S.D.E.one_mem,by simp⟩
    | @insert d V _ _ ih =>
      have e := s (mem_insert d V)
      rw [← singleton_union,preimage_union]
      exact S.D.merge (S.from_label (short_both b (t d e)).1) (one d e)
        (ih ((subset_insert _ _).trans s))
  exact S.D.join_mem (S.from_label o) (all U Subset.rfl f)
    ⟨1,S.D.E.one_mem,fun x hx => turn_off b o hx⟩

lemma truncate (s : Bool) (n : ℕ) {B : Type} [Group B] (F : (TW b).N →* B)
    (k : ∀ z : (TW b).N, z.val ∈ (TW b).E → F z = 1) :
    F (turn b (main_cl s)) = F (turn b (chosen_cl s n)) := by
  have o := (main_cl s).inter (later_cl n).compl
  have i : (turn b o).val ∈ (TW b).E := by
    apply short_turn b o ((small_tags n).subset inter_subset_right)
    rintro d ⟨_,t⟩ h
    exact t (show (n:ℕ∞) ≤ num (whereAt d) by rw [h];exact le_top)
  have eq : turn b (main_cl s) = turn b (chosen_cl s n) * turn b o := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    let S := joint b
    change (turn b (main_cl s)).val x =
      (turn b (chosen_cl s n)).val ((turn b o).val x)
    by_cases h : S.label x ∈ mainTag s
    · rw [turn_in b _ h]
      by_cases t : S.label x ∈ later n
      · rw [turn_off b o (fun l => l.2 t),turn_in b (chosen_cl s n) (x := x) ⟨h,t⟩]
      · rw [turn_in b o ⟨h,t⟩,turn_off b (chosen_cl s n) (x := (TW b).t ((TW b).t x)) (fun l => t l.2)]
    · rw [turn_off b _ h,turn_off b o (fun l => h l.1),turn_off b (chosen_cl s n) (x := x) (fun l => h l.1)]
  rw [eq,map_mul,k _ i,mul_one]

def difference : (TW b).N := turn b (main_cl true) * (turn b (main_cl false))⁻¹

lemma invisible {B : Type} [Group B] [Finite B] (F : (TW b).N →* B)
    (k : ∀ z : (TW b).N, z.val ∈ (TW b).E → F z = 1) : F (difference b) = 1 := by
  have n : ¬Injective (fun i => F (turn b (bonus_cl i))) := fun i => by
    have : Finite ℕ := Finite.of_injective _ i
    exact not_finite ℕ
  obtain ⟨i,j,e,d⟩ := not_injective_iff.mp n
  obtain ⟨g,c,t⟩ := replace b true i
  obtain ⟨h,r,u⟩ := replace b false j
  have p : Disjoint (bonus j) (bonus i) := by
    apply disjoint_left.mpr
    intro x a b
    have v : ((i+2:ℕ):ℕ∞) = ((j+2:ℕ):ℕ∞) := (Eq.symm b).trans a
    have : i+2 = j+2 := by exact_mod_cast v
    omega
  have p1 : F (turn b (main_cl true)) = F (turn b (bonus_cl j)) := by
    rw [truncate b true i F k,← c]
    conv => rhs; rw [← t (bonus_cl j) (apart true j).symm p]
    rw [map_mul,map_mul,map_mul,map_mul,e]
  have p2 : Disjoint (mainTag true) (mainTag false) :=
    disjoint_left.mpr fun _ l m => Bool.false_ne_true (m.1.symm.trans l.1)
  rw [difference,map_mul,map_inv,mul_inv_eq_one,truncate b false j F k,← r]
  conv => lhs; rw [← u (main_cl true) p2 (apart true j)]
  rw [map_mul,map_mul,map_mul,map_mul,p1]


lemma outside : (difference b).val ∉ (TW b).E := by
  let d := headTag true (far (fun _ => false))
  let S := joint b
  let J := S.slot d
  let R := leaf (S.C d)
  have k : full (S.C d) := by
    change full (paint _ (⊤ + (2:ℕ∞)) _)
    rw [top_add]
    exact paint_full _ _
  have y : d ∈ mainTag true := ⟨rfl,rfl⟩
  have z : d ∉ mainTag false := fun l => Bool.false_ne_true l.1.symm
  have e : J.agrees (R.t ^ (2 : ℤ)) (difference b).val := by
    intro x
    have o : (turn b (main_cl false)).val (J.f x) = J.f x := turn_off b _ z
    have i : (turn b (main_cl false)).val⁻¹ (J.f x) = J.f x := by
      rw [Homeomorph.inv_apply,Homeomorph.symm_apply_eq]
      exact o.symm
    change J.f ((R.t ^ (2:ℤ)) x) =
      (turn b (main_cl true)).val ((turn b (main_cl false)).val⁻¹ (J.f x))
    rw [i,turn_in b (main_cl true) (x := J.f x) y,show (2:ℤ) = 1+1 by decide,
      zpow_add,zpow_one, Homeomorph.mul_apply,J.act,J.act]
  intro h
  have v := R.infinite_shift ⟨_,seed_ok (S.valid.root d)⟩ (leaf_free k) (J.reflect e h)
  exact (by decide : (2:ℤ) ≠ 0) v

lemma bad_near : Near ((TW b).E.subgroupOf (TW b).N) (difference b) := by
  apply not_separated
  · intro H n i le
    apply (QuotientGroup.eq_one_iff _ (N := H)).mp
    exact invisible b (QuotientGroup.mk' H)
      (fun g h => (QuotientGroup.eq_one_iff _ (N := H)).mpr (le h))
  · exact Subgroup.normal_subgroupOf_of_le_normalizer le_rfl

theorem bad_product :
    ∃ φ : MulAut (Factor b true × Factor b false), Near (Inn _) φ ∧ φ ∉ Inn _ := by
  obtain ⟨e⟩ := whole_iso b
  apply move_bad e ((bad_near b).push (TW b).action (L := Inn _)
    (fun _ h => (TW b).action_inner h))
  exact fun h => outside b ((TW b).inner_action (whole_sep b) h)

end Deck
end Ferov
end

open OMA.S_mo_185866 Ferov

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185866.main) := by
  intro general
  obtain ⟨a,b⟩ := Deck.choose_tuning
  have resid (s : Bool) : ResiduallyFinite (Deck.Factor b s) := by
    intro g ne
    by_contra n
    apply ne
    apply Deck.factor_rf b s
    exact not_separated g (fun M r f _ => by
      by_contra h
      exact n ⟨M,r,f,h⟩) inferInstance
  have outer (s : Bool) : OutResiduallyFinite (Deck.Factor b s) := by
    intro φ ne
    by_contra n
    apply ne
    apply Deck.factor_outer b s
    exact not_separated φ (fun M r f l => by
      by_contra h
      exact n ⟨M,r,f,l,h⟩) (inn_normal _)
  obtain ⟨φ,h,k⟩ := Deck.bad_product b
  obtain ⟨M,_,i,l,u⟩ := general (Deck.Factor b true) (Deck.Factor b false)
    (Deck.factor_fg b true) (Deck.factor_fg b false)
    (resid true) (resid false) (outer true) (outer false) φ k
  exact u (h M i l)
