import OMAReductions.R_mo_359491_R1

-- Credit: @GusEllerm

namespace OMA.P_mo_359491_R1_H3

open Finset OMA.S_mo_359491

/- ### Part 1: Unrestricted wreath product `(ℤ → C) ⋊ ℤ` -/

private structure Wreath (C : Type) where
  fn : ℤ → C
  shift : ℤ

private lemma wreath_ext {C : Type} {x y : Wreath C}
    (h1 : ∀ z, x.fn z = y.fn z) (h2 : x.shift = y.shift) : x = y := by
  cases x; cases y
  congr
  funext z
  exact h1 z

private instance {C : Type} [Group C] : Group (Wreath C) where
  mul x y := ⟨fun z => x.fn z * y.fn (z - x.shift), x.shift + y.shift⟩
  one := ⟨fun _ => 1, 0⟩
  inv x := ⟨fun z => (x.fn (z + x.shift))⁻¹, -x.shift⟩
  mul_assoc x y z := by
    cases x with | mk fx sx =>
    cases y with | mk fy sy =>
    cases z with | mk fz sz =>
    apply wreath_ext
    · intro u
      change fx u * fy (u - sx) * fz (u - (sx + sy)) = fx u * (fy (u - sx) * fz ((u - sx) - sy))
      rw [mul_assoc, sub_add_eq_sub_sub]
    · exact add_assoc sx sy sz
  one_mul x := by
    cases x with | mk fx sx =>
    apply wreath_ext
    · intro u
      change 1 * fx (u - 0) = fx u
      simp
    · exact zero_add sx
  mul_one x := by
    cases x with | mk fx sx =>
    apply wreath_ext
    · intro u
      change fx u * 1 = fx u
      simp
    · exact add_zero sx
  inv_mul_cancel x := by
    cases x with | mk f k =>
    apply wreath_ext
    · intro u
      change (f (u + k))⁻¹ * f (u - -k) = 1
      rw [sub_neg_eq_add, inv_mul_cancel]
    · exact neg_add_cancel k

private lemma wreath_mul_fn {C : Type} [Group C] (x y : Wreath C) (z : ℤ) :
    (x * y).fn z = x.fn z * y.fn (z - x.shift) := rfl

private lemma wreath_mul_shift {C : Type} [Group C] (x y : Wreath C) :
    (x * y).shift = x.shift + y.shift := rfl

private lemma wreath_one_fn {C : Type} [Group C] (z : ℤ) :
    (1 : Wreath C).fn z = 1 := rfl

private lemma wreath_one_shift {C : Type} [Group C] :
    (1 : Wreath C).shift = 0 := rfl

private lemma wreath_inv_fn {C : Type} [Group C] (x : Wreath C) (z : ℤ) :
    x⁻¹.fn z = (x.fn (z + x.shift))⁻¹ := rfl

private lemma wreath_inv_shift {C : Type} [Group C] (x : Wreath C) :
    x⁻¹.shift = -x.shift := rfl

private def shiftElem {C : Type} [Group C] (k : ℤ) : Wreath C := ⟨fun _ => 1, k⟩

private lemma shiftElem_mul {C : Type} [Group C] (k m : ℤ) :
    (shiftElem k : Wreath C) * shiftElem m = shiftElem (k + m) := by
  apply wreath_ext
  · intro z; simp [shiftElem, wreath_mul_fn]
  · rfl

private lemma shiftElem_zpow {C : Type} [Group C] (k : ℤ) :
    (shiftElem (1 : ℤ) : Wreath C) ^ k = shiftElem k := by
  induction k using Int.induction_on with
  | zero =>
    apply wreath_ext <;> simp [shiftElem, wreath_one_fn, wreath_one_shift]
  | succ n ih =>
    rw [zpow_add, zpow_one, ih, shiftElem_mul]
  | pred n ih =>
    rw [zpow_sub, zpow_one, ih]
    apply wreath_ext
    · intro z; simp [shiftElem, wreath_mul_fn, wreath_inv_fn]
    · simp [shiftElem, wreath_mul_shift, wreath_inv_shift, sub_eq_add_neg]

private lemma conj_base {C : Type} [Group C] (f : ℤ → C) (k : ℤ) :
    shiftElem k * (⟨f, 0⟩ : Wreath C) * (shiftElem k)⁻¹ = ⟨fun z => f (z - k), 0⟩ := by
  apply wreath_ext
  · intro z
    simp [shiftElem, wreath_mul_fn, wreath_inv_fn]
  · simp [shiftElem, wreath_mul_shift, wreath_inv_shift]

/- ### Part 2: Sparse base generator on powers of `2` and binary uniqueness -/

private noncomputable def sparseFn {C : Type} [Group C] (e : ℕ → C) (z : ℤ) : C := by
  classical
  exact if h : ∃ i : ℕ, z = (2 : ℤ) ^ i then e (Classical.choose h) else 1

private lemma two_pow_int_inj {i j : ℕ} (h : (2 : ℤ) ^ i = (2 : ℤ) ^ j) : i = j := by
  have hnat : (2 : ℕ) ^ i = (2 : ℕ) ^ j := by exact_mod_cast h
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hnat

private lemma sparseFn_pow2 {C : Type} [Group C] (e : ℕ → C) (i : ℕ) :
    sparseFn e ((2 : ℤ) ^ i) = e i := by
  classical
  unfold sparseFn
  have hex : ∃ j : ℕ, (2 : ℤ) ^ i = (2 : ℤ) ^ j := ⟨i, rfl⟩
  rw [dif_pos hex]
  congr 1
  exact two_pow_int_inj (Classical.choose_spec hex).symm

private lemma sparseFn_eq_one_of_ne {C : Type} [Group C] (e : ℕ → C) {z : ℤ}
    (h : ∀ i : ℕ, z ≠ (2 : ℤ) ^ i) : sparseFn e z = 1 := by
  classical
  unfold sparseFn
  have hnot : ¬ ∃ i : ℕ, z = (2 : ℤ) ^ i := by
    rintro ⟨i, hi⟩
    exact h i hi
  rw [dif_neg hnot]

/-- Uniqueness of sums of two powers of `2`. -/
private lemma two_pow_add_eq {a b c d : ℕ} (h : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) (hbd : b ≠ d) :
    a = d ∧ b = c := by
  suffices ∀ s a b c d : ℕ, a + b + c + d = s → 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d → b ≠ d →
      a = d ∧ b = c from this _ a b c d rfl h hbd
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b c d hs heq hbd
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb
        have hc0 : c = 0 := by
          by_contra hc; have : 2 ≤ 2 ^ c := Nat.le_self_pow hc 2
          have : 1 ≤ 2 ^ d := Nat.one_le_two_pow; omega
        have hd0 : d = 0 := by
          by_contra hd; have : 2 ≤ 2 ^ d := Nat.le_self_pow hd 2
          have : 1 ≤ 2 ^ c := Nat.one_le_two_pow; omega
        exact absurd hd0.symm hbd
      · have h2b : 2 ∣ 2 ^ b := dvd_pow_self 2 hb
        by_cases hc : c = 0
        · subst hc
          have heq' : 2 ^ b = 2 ^ d := by omega
          exact absurd (Nat.pow_right_injective (by decide : 2 ≤ 2) heq') hbd
        · by_cases hd : d = 0
          · subst hd
            have heq' : 2 ^ b = 2 ^ c := by omega
            exact ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ 2) heq'⟩
          · have h2c : 2 ∣ 2 ^ c := dvd_pow_self 2 hc
            have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 hd
            omega
    · by_cases hb : b = 0
      · subst hb
        have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 ha
        by_cases hc : c = 0
        · subst hc
          have heq' : 2 ^ a = 2 ^ d := by omega
          exact ⟨Nat.pow_right_injective (by decide : 2 ≤ 2) heq', rfl⟩
        · by_cases hd : d = 0
          · exact absurd hd.symm hbd
          · have h2c : 2 ∣ 2 ^ c := dvd_pow_self 2 hc
            have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 hd
            omega
      · by_cases hc : c = 0
        · subst hc
          have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 ha
          have h2b : 2 ∣ 2 ^ b := dvd_pow_self 2 hb
          by_cases hd : d = 0
          · subst hd
            have h4a : 2 ≤ 2 ^ a := Nat.le_self_pow ha 2
            have h4b : 2 ≤ 2 ^ b := Nat.le_self_pow hb 2
            omega
          · have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 hd
            omega
        · by_cases hd : d = 0
          · subst hd
            have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 ha
            have h2b : 2 ∣ 2 ^ b := dvd_pow_self 2 hb
            have h2c : 2 ∣ 2 ^ c := dvd_pow_self 2 hc
            omega
          · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
            obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
            obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
            obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
            have heq' : 2 ^ a' + 2 ^ b' = 2 ^ c' + 2 ^ d' := by
              simp only [pow_succ] at heq
              omega
            have ⟨h1, h2⟩ := ih (a' + b' + c' + d') (by omega) a' b' c' d' rfl heq' (by omega)
            exact ⟨by omega, by omega⟩

/- ### Part 3: Lifting a group law from `C` to `Wreath C` via commutators -/

private def commBlock {n : ℕ} (p : Fin n × Bool) : List (Fin (2 * n) × Bool) :=
  let x : Fin (2 * n) := ⟨2 * p.1.val, by omega⟩
  let y : Fin (2 * n) := ⟨2 * p.1.val + 1, by omega⟩
  if p.2 then [(x, true), (y, true), (x, false), (y, false)]
  else [(y, true), (x, true), (y, false), (x, false)]

private lemma commBlock_ne_nil {n : ℕ} (p : Fin n × Bool) : commBlock p ≠ [] := by
  unfold commBlock
  split_ifs <;> simp

private lemma commBlock_isReduced {n : ℕ} (p : Fin n × Bool) :
    FreeGroup.IsReduced (commBlock p) := by
  unfold commBlock FreeGroup.IsReduced
  split_ifs
  · simp [List.isChain_cons_cons, Fin.ext_iff]
  · simp [List.isChain_cons_cons, Fin.ext_iff]

private lemma commBlock_join_ok {n : ℕ} {p q : Fin n × Bool}
    (hpq : p.1 = q.1 → p.2 = q.2)
    {a b : Fin (2 * n) × Bool}
    (ha : a ∈ (commBlock p).getLast?) (hb : b ∈ (commBlock q).head?) :
    a.1 = b.1 → a.2 = b.2 := by
  unfold commBlock at ha hb
  rcases p with ⟨i, bi⟩
  rcases q with ⟨j, bj⟩
  cases bi <;> cases bj <;> simp only [Bool.false_eq_true, ite_true, ite_false] at ha hb
  · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst ha; subst hb
    intro h1
    have hval := congrArg Fin.val h1
    dsimp only at hval
    omega
  · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst ha; subst hb
    intro h1
    have hval := congrArg Fin.val h1
    dsimp only at hval
    have hij : i = j := Fin.ext (by omega)
    have := hpq hij
    simp at this
  · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst ha; subst hb
    intro h1
    have hval := congrArg Fin.val h1
    dsimp only at hval
    have hij : i = j := Fin.ext (by omega)
    have := hpq hij
    simp at this
  · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst ha; subst hb
    intro h1
    have hval := congrArg Fin.val h1
    dsimp only at hval
    omega

private lemma isReduced_flatMap_commBlock {n : ℕ} {L : List (Fin n × Bool)}
    (hL : FreeGroup.IsReduced L) : FreeGroup.IsReduced (L.flatMap commBlock) := by
  have hflat : L.flatMap commBlock = (L.map commBlock).flatten := by
    clear hL
    induction L with
    | nil => rfl
    | cons p tl ih => simp [ih]
  rw [hflat, FreeGroup.IsReduced]
  rw [List.isChain_flatten (by
    intro hnil
    obtain ⟨p, _, hp⟩ := List.mem_map.mp hnil
    exact commBlock_ne_nil p hp)]
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hl
    exact commBlock_isReduced p
  · rw [List.isChain_map]
    exact hL.imp fun {p q} hpq => by
      intro a ha b hb
      exact commBlock_join_ok hpq ha hb

private lemma mk_commBlock {n : ℕ} (p : Fin n × Bool) :
    let φ : FreeGroup (Fin n) →* FreeGroup (Fin (2 * n)) :=
      FreeGroup.lift fun i =>
        let x := FreeGroup.of (⟨2 * i.val, by omega⟩ : Fin (2 * n))
        let y := FreeGroup.of (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n))
        x * y * x⁻¹ * y⁻¹
    FreeGroup.mk (commBlock p) = φ (FreeGroup.mk [p]) := by
  intro φ
  rcases p with ⟨i, b⟩
  cases b
  · simp only [commBlock, Bool.false_eq_true, ite_false]
    have h1 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
    rw [h1, map_inv]
    let x : Fin (2 * n) := ⟨2 * i.val, by omega⟩
    let y : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩
    have hof : φ (FreeGroup.of i) =
        FreeGroup.of x * FreeGroup.of y * (FreeGroup.of x)⁻¹ * (FreeGroup.of y)⁻¹ := by
      simp [φ, x, y]
    rw [hof]
    change FreeGroup.mk ([(y, true)] ++ [(x, true)] ++ [(y, false)] ++ [(x, false)]) = _
    simp only [← FreeGroup.mul_mk]
    change FreeGroup.of y * FreeGroup.of x * (FreeGroup.of y)⁻¹ * (FreeGroup.of x)⁻¹ = _
    group
  · simp only [commBlock, ite_true]
    have h1 : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
    rw [h1]
    let x : Fin (2 * n) := ⟨2 * i.val, by omega⟩
    let y : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩
    have hof : φ (FreeGroup.of i) =
        FreeGroup.of x * FreeGroup.of y * (FreeGroup.of x)⁻¹ * (FreeGroup.of y)⁻¹ := by
      simp [φ, x, y]
    rw [hof]
    change FreeGroup.mk ([(x, true)] ++ [(y, true)] ++ [(x, false)] ++ [(y, false)]) = _
    simp only [← FreeGroup.mul_mk]
    rfl

private lemma satisfiesLaw_wreath {C : Type} [Group C] (hLaw : SatisfiesLaw C) :
    SatisfiesLaw (Wreath C) := by
  obtain ⟨n, w, hw, hC⟩ := hLaw
  let φ : FreeGroup (Fin n) →* FreeGroup (Fin (2 * n)) :=
    FreeGroup.lift fun i =>
      let x := FreeGroup.of (⟨2 * i.val, by omega⟩ : Fin (2 * n))
      let y := FreeGroup.of (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n))
      x * y * x⁻¹ * y⁻¹
  refine ⟨2 * n, φ w, ?_, ?_⟩
  · -- Prove φ w ≠ 1 via reduced word representation.
    let L : List (Fin n × Bool) := w.toWord
    have hL_ne : L ≠ [] := by
      intro hnil
      apply hw
      exact FreeGroup.toWord_injective (by simpa [L] using hnil)
    have hL_red : FreeGroup.IsReduced L := FreeGroup.isReduced_toWord
    have hM_red : FreeGroup.IsReduced (L.flatMap commBlock) := isReduced_flatMap_commBlock hL_red
    have hM_ne : L.flatMap commBlock ≠ [] := by
      cases hL : L with
      | nil => exact absurd hL hL_ne
      | cons p tl =>
        simp only [List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
        intro hnil
        exact absurd hnil (commBlock_ne_nil p)
    have hmk_eq : ∀ M : List (Fin n × Bool), FreeGroup.mk (M.flatMap commBlock) = φ (FreeGroup.mk M) := by
      intro M
      induction M with
      | nil => simp; rfl
      | cons p tl ih =>
        rw [List.flatMap_cons, ← FreeGroup.mul_mk, ih, mk_commBlock p, ← map_mul, FreeGroup.mul_mk]
        rfl
    have hφw : φ w = FreeGroup.mk (L.flatMap commBlock) := by
      have h1 := hmk_eq L
      rw [FreeGroup.mk_toWord] at h1
      exact h1.symm
    rw [hφw]
    intro h1
    have hred1 : FreeGroup.toWord (FreeGroup.mk (L.flatMap commBlock)) = [] := by
      rw [h1]; exact FreeGroup.toWord_one
    rw [FreeGroup.toWord_mk] at hred1
    have hred_self : FreeGroup.reduce (L.flatMap commBlock) = L.flatMap commBlock :=
      hM_red.reduce_eq
    exact hM_ne (hred_self.symm.trans hred1)
  · intro f
    have hcomp : (FreeGroup.lift f).comp φ =
        FreeGroup.lift fun i =>
          f ⟨2 * i.val, by omega⟩ * f ⟨2 * i.val + 1, by omega⟩ *
            (f ⟨2 * i.val, by omega⟩)⁻¹ * (f ⟨2 * i.val + 1, by omega⟩)⁻¹ := by
      ext i
      simp [φ]
    have hval := congrArg (fun ψ : FreeGroup (Fin n) →* Wreath C => ψ w) hcomp
    change FreeGroup.lift f (φ w) = _ at hval
    rw [hval]
    let g : Fin n → Wreath C := fun i =>
      f ⟨2 * i.val, by omega⟩ * f ⟨2 * i.val + 1, by omega⟩ *
        (f ⟨2 * i.val, by omega⟩)⁻¹ * (f ⟨2 * i.val + 1, by omega⟩)⁻¹
    have hg_shift : ∀ i : Fin n, (g i).shift = 0 := by
      intro i
      simp only [g, wreath_mul_shift, wreath_inv_shift]
      omega
    let K : Subgroup (Wreath C) :=
      { carrier := {x | x.shift = 0}
        mul_mem' := fun {x y} hx hy => by
          change x.shift + y.shift = 0
          change x.shift = 0 at hx
          change y.shift = 0 at hy
          omega
        one_mem' := rfl
        inv_mem' := fun {x} hx => by
          change -x.shift = 0
          change x.shift = 0 at hx
          omega }
    let gK : Fin n → ↥K := fun i => ⟨g i, hg_shift i⟩
    have hlift_eq : FreeGroup.lift g w = (FreeGroup.lift gK w).1 := by
      have h : K.subtype.comp (FreeGroup.lift gK) = FreeGroup.lift g := by
        ext i; rfl
      exact (congrArg (fun ψ : FreeGroup (Fin n) →* Wreath C => ψ w) h).symm
    rw [hlift_eq]
    apply wreath_ext
    · intro z
      let evalZ : ↥K →* C :=
        { toFun := fun x => x.1.fn z
          map_one' := rfl
          map_mul' := fun x y => by
            change x.1.fn z * y.1.fn (z - x.1.shift) = x.1.fn z * y.1.fn z
            rw [x.2, sub_zero] }
      have h2 : evalZ.comp (FreeGroup.lift gK) = FreeGroup.lift (fun i => (g i).fn z) := by
        ext i; rfl
      have h3 := congrArg (fun ψ : FreeGroup (Fin n) →* C => ψ w) h2
      change ((FreeGroup.lift gK w).1).fn z = 1
      simpa [evalZ, hC (fun i => (g i).fn z)] using h3
    · exact (FreeGroup.lift gK w).2

private lemma satisfiesLaw_subgroup {G : Type} [Group G] (H : Subgroup G) (h : SatisfiesLaw G) :
    SatisfiesLaw ↥H := by
  obtain ⟨n, w, hw, hlaw⟩ := h
  refine ⟨n, w, hw, fun f => ?_⟩
  apply Subtype.ext
  have hcomp : H.subtype.comp (FreeGroup.lift f) = FreeGroup.lift (fun i => (f i : G)) := by
    ext i; simp
  have hval := congrArg (fun φ : FreeGroup (Fin n) →* G => φ w) hcomp
  simpa [hlaw (fun i => (f i : G))] using hval

/- ### Part 4: Amenability (Følner) closure lemmas -/

private lemma folner_of_injective {A B : Type} [Group A] [Group B] (φ : A →* B)
    (hφ : Function.Injective φ) (hFol : Folner B) : Folner A := by
  classical
  let H : Subgroup B := φ.range
  have hFolH : Folner ↥H := by
    intro S ε hε
    let ε' : ℝ := ε / ((S.card : ℝ) + 1)
    have hε' : 0 < ε' := by positivity
    let S' : Finset B := S.image Subtype.val
    obtain ⟨F, hFne, hFbound⟩ := hFol S' ε' hε'
    let q : B → B ⧸ H := fun x => QuotientGroup.mk (s := H) x⁻¹
    have hq_left : ∀ s ∈ H, ∀ x : B, q (s * x) = q x := by
      intro s hs x
      dsimp only [q]
      rw [mul_inv_rev, QuotientGroup.eq]
      simpa [mul_assoc] using H.inv_mem hs
    let Cset : Finset (B ⧸ H) := F.image q
    have hCne : Cset.Nonempty := hFne.image q
    let slice : (B ⧸ H) → Finset B := fun c => F.filter (fun x => q x = c)
    have hF_card_sum : (F.card : ℝ) = ∑ c ∈ Cset, ((slice c).card : ℝ) := by
      have hnat : F.card = ∑ c ∈ Cset, (slice c).card := by
        have hbi : F = Cset.biUnion slice := by
          ext x
          simp only [mem_biUnion, mem_image, mem_filter, Cset, slice]
          constructor
          · intro hx; exact ⟨q x, ⟨x, hx, rfl⟩, hx, rfl⟩
          · rintro ⟨_, _, hx, _⟩; exact hx
        conv_lhs => rw [hbi]
        rw [Finset.card_biUnion]
        intro c1 _ c2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hne ((mem_filter.mp hx1).2.symm.trans (mem_filter.mp hx2).2)
      exact_mod_cast hnat
    have hdiff_sum : ∀ s ∈ S',
        (((F.image (s * ·)) \ F).card : ℝ) =
          ∑ c ∈ Cset, ((((slice c).image (s * ·)) \ slice c).card : ℝ) := by
      intro s hs
      obtain ⟨s0, _, rfl⟩ := mem_image.mp hs
      have hnat : ((F.image (s0.1 * ·)) \ F).card =
          ∑ c ∈ Cset, (((slice c).image (s0.1 * ·)) \ slice c).card := by
        have hbi : (F.image (s0.1 * ·)) \ F =
            Cset.biUnion (fun c => ((slice c).image (s0.1 * ·)) \ slice c) := by
          ext y
          simp only [mem_sdiff, mem_image, mem_biUnion, mem_filter, Cset, slice]
          constructor
          · rintro ⟨⟨x, hxF, rfl⟩, hnotF⟩
            refine ⟨q x, ⟨x, hxF, rfl⟩, ⟨x, ⟨hxF, rfl⟩, rfl⟩, ?_⟩
            rintro ⟨hyF, _⟩
            exact hnotF hyF
          · rintro ⟨c, _, ⟨x, ⟨hxF, hqx⟩, rfl⟩, hnot⟩
            refine ⟨⟨x, hxF, rfl⟩, fun hyF => hnot ⟨hyF, ?_⟩⟩
            rw [hq_left s0.1 s0.2 x, hqx]
        conv_lhs => rw [hbi]
        rw [Finset.card_biUnion]
        intro c1 _ c2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨x1, hx1, rfl⟩ := mem_image.mp (mem_sdiff.mp hy1).1
        obtain ⟨x2, hx2, heq⟩ := mem_image.mp (mem_sdiff.mp hy2).1
        have h1 : q (s0.1 * x1) = c1 := by rw [hq_left s0.1 s0.2, (mem_filter.mp hx1).2]
        have h2 : q (s0.1 * x2) = c2 := by rw [hq_left s0.1 s0.2, (mem_filter.mp hx2).2]
        exact hne (h1.symm.trans ((congrArg q heq.symm).trans h2))
      exact_mod_cast hnat
    have hsum_le :
        ∑ c ∈ Cset, (∑ s ∈ S', ((((slice c).image (s * ·)) \ slice c).card : ℝ)) ≤
          ∑ c ∈ Cset, ε * ((slice c).card : ℝ) := by
      rw [Finset.sum_comm, ← Finset.mul_sum, ← hF_card_sum]
      have h1 : ∑ s ∈ S', ∑ c ∈ Cset, ((((slice c).image (s * ·)) \ slice c).card : ℝ) =
          ∑ s ∈ S', (((F.image (s * ·)) \ F).card : ℝ) :=
        Finset.sum_congr rfl fun s hs => (hdiff_sum s hs).symm
      rw [h1]
      have h2 : ∑ s ∈ S', (((F.image (s * ·)) \ F).card : ℝ) ≤
          ∑ _s ∈ S', ε' * (F.card : ℝ) :=
        Finset.sum_le_sum fun s hs => hFbound s hs
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      have hS'_le : (S'.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_image_le
      have h4 : (S'.card : ℝ) * ε' ≤ ε := by
        dsimp only [ε']
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      have h3 : (S'.card : ℝ) * (ε' * (F.card : ℝ)) ≤ ε * (F.card : ℝ) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
      linarith
    have hex_c : ∃ c ∈ Cset,
        (∑ s ∈ S', ((((slice c).image (s * ·)) \ slice c).card : ℝ)) ≤ ε * ((slice c).card : ℝ) := by
      by_contra! hall
      have hlt := Finset.sum_lt_sum_of_nonempty hCne hall
      linarith
    obtain ⟨c, hcC, hc_le⟩ := hex_c
    obtain ⟨g, hgF, hqg⟩ := mem_image.mp hcC
    have hslice_mem : ∀ x ∈ slice c, x * g⁻¹ ∈ H := by
      intro x hx
      have hqx : q x = q g := (mem_filter.mp hx).2.trans hqg.symm
      dsimp only [q] at hqx
      rw [QuotientGroup.eq] at hqx
      simpa [mul_assoc] using hqx
    let FH : Finset ↥H := (slice c).attach.image (fun x => ⟨x.1 * g⁻¹, hslice_mem x.1 x.2⟩)
    have hFH_card : FH.card = (slice c).card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro x1 x2 heq
        exact Subtype.ext (mul_right_cancel (congrArg Subtype.val heq))
    have hFH_ne : FH.Nonempty :=
      ⟨⟨g * g⁻¹, hslice_mem g (mem_filter.mpr ⟨hgF, hqg⟩)⟩,
        mem_image.mpr ⟨⟨g, mem_filter.mpr ⟨hgF, hqg⟩⟩, mem_attach _ _, rfl⟩⟩
    refine ⟨FH, hFH_ne, fun s hs => ?_⟩
    have hs' : s.1 ∈ S' := mem_image.mpr ⟨s, hs, rfl⟩
    have hterm_le : ((((slice c).image (s.1 * ·)) \ slice c).card : ℝ) ≤ ε * ((slice c).card : ℝ) := by
      have hle_sum : ((((slice c).image (s.1 * ·)) \ slice c).card : ℝ) ≤
          ∑ t ∈ S', ((((slice c).image (t * ·)) \ slice c).card : ℝ) :=
        Finset.single_le_sum (f := fun t => ((((slice c).image (t * ·)) \ slice c).card : ℝ))
          (fun t _ => Nat.cast_nonneg _) hs'
      linarith
    have hcard_eq : ((FH.image (s * ·)) \ FH).card = (((slice c).image (s.1 * ·)) \ slice c).card := by
      refine Finset.card_bij (fun y _ => y.1 * g) ?_ ?_ ?_
      · intro y hy
        rw [mem_sdiff] at hy ⊢
        obtain ⟨u, huFH, rfl⟩ := mem_image.mp hy.1
        obtain ⟨x, _, rfl⟩ := mem_image.mp huFH
        refine ⟨mem_image.mpr ⟨x.1, x.2, by simp only [Subgroup.coe_mul]; group⟩, ?_⟩
        intro hmem
        apply hy.2
        refine mem_image.mpr ⟨⟨(s * ⟨x.1 * g⁻¹, hslice_mem x.1 x.2⟩).1 * g, hmem⟩,
          mem_attach _ _, ?_⟩
        apply Subtype.ext
        simp [mul_assoc]
      · intro y1 _ y2 _ heq
        exact Subtype.ext (mul_right_cancel heq)
      · intro z hz
        rw [mem_sdiff] at hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz.1
        have hzH : s.1 * x * g⁻¹ ∈ H := by
          simpa [mul_assoc] using H.mul_mem s.2 (hslice_mem x hx)
        refine ⟨⟨s.1 * x * g⁻¹, hzH⟩, ?_, by group⟩
        rw [mem_sdiff]
        refine ⟨?_, ?_⟩
        · refine mem_image.mpr ⟨⟨x * g⁻¹, hslice_mem x hx⟩,
            mem_image.mpr ⟨⟨x, hx⟩, mem_attach _ _, rfl⟩, ?_⟩
          apply Subtype.ext
          simp [mul_assoc]
        · intro hmem
          obtain ⟨x', _, hx'eq⟩ := mem_image.mp hmem
          have heq : x'.1 = s.1 * x := mul_right_cancel (congrArg Subtype.val hx'eq)
          exact hz.2 (heq ▸ x'.2)
    convert hterm_le using 1
    · congr 1
      convert hcard_eq
    · rw [hFH_card]
  -- Transfer Folner along the isomorphism e : A ≃* ↥H.
  let e : A ≃* ↥H := MulEquiv.ofBijective φ.rangeRestrict
    ⟨fun x y h => hφ (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  intro S ε hε
  obtain ⟨F, hFne, hFbound⟩ := hFolH (S.image e) ε hε
  refine ⟨F.image e.symm, hFne.image e.symm, fun s hs => ?_⟩
  have h1 := hFbound (e s) (mem_image.mpr ⟨s, hs, rfl⟩)
  have hcardF : (F.image e.symm).card = F.card :=
    Finset.card_image_of_injective F e.symm.injective
  have hcardD : (((F.image e.symm).image (s * ·)) \ (F.image e.symm)).card =
      ((F.image (e s * ·)) \ F).card := by
    have himg : ((F.image e.symm).image (s * ·)) \ (F.image e.symm) =
        ((F.image (e s * ·)) \ F).image e.symm := by
      ext a
      simp only [mem_sdiff, mem_image]
      constructor
      · rintro ⟨⟨b, ⟨y, hyF, rfl⟩, rfl⟩, hnot⟩
        refine ⟨e s * y, ⟨⟨y, hyF, rfl⟩, fun hmem => hnot ⟨e s * y, hmem, by simp⟩⟩, by simp⟩
      · rintro ⟨z, ⟨⟨y, hyF, rfl⟩, hnotF⟩, rfl⟩
        refine ⟨⟨e.symm y, ⟨y, hyF, rfl⟩, by simp⟩, ?_⟩
        rintro ⟨w, hwF, hw⟩
        exact hnotF ((e.symm.injective hw) ▸ hwF)
    rw [himg, Finset.card_image_of_injective _ e.symm.injective]
  convert h1 using 1
  · congr 1
    convert hcardD
  · rw [hcardF]

private lemma folner_prod {A B : Type} [Group A] [Group B] (hA : Folner A) (hB : Folner B) :
    Folner (A × B) := by
  classical
  intro S ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨FA, hFAne, hFA⟩ := hA (S.image Prod.fst) (ε / 2) hε2
  obtain ⟨FB, hFBne, hFB⟩ := hB (S.image Prod.snd) (ε / 2) hε2
  refine ⟨FA ×ˢ FB, hFAne.product hFBne, fun s hs => ?_⟩
  have h1 : (((FA ×ˢ FB).image (s * ·)) \ (FA ×ˢ FB)).card ≤
      (((FA.image (s.1 * ·)) \ FA).card * FB.card + FA.card * ((FB.image (s.2 * ·)) \ FB).card) := by
    have hsub : ((FA ×ˢ FB).image (s * ·)) \ (FA ×ˢ FB) ⊆
        (((FA.image (s.1 * ·)) \ FA) ×ˢ (FB.image (s.2 * ·))) ∪
          (FA ×ˢ ((FB.image (s.2 * ·)) \ FB)) := by
      intro p hp
      rw [mem_sdiff] at hp
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp.1
      rw [mem_product] at hq
      rw [mem_union, mem_product, mem_product]
      by_cases h1 : s.1 * q.1 ∈ FA
      · right
        refine ⟨h1, mem_sdiff.mpr ⟨mem_image.mpr ⟨q.2, hq.2, rfl⟩, ?_⟩⟩
        intro h2
        exact hp.2 (mem_product.mpr ⟨h1, h2⟩)
      · left
        exact ⟨mem_sdiff.mpr ⟨mem_image.mpr ⟨q.1, hq.1, rfl⟩, h1⟩,
          mem_image.mpr ⟨q.2, hq.2, rfl⟩⟩
    calc
      (((FA ×ˢ FB).image (s * ·)) \ (FA ×ˢ FB)).card
          ≤ ((((FA.image (s.1 * ·)) \ FA) ×ˢ (FB.image (s.2 * ·))) ∪
              (FA ×ˢ ((FB.image (s.2 * ·)) \ FB))).card := Finset.card_le_card hsub
      _ ≤ (((FA.image (s.1 * ·)) \ FA) ×ˢ (FB.image (s.2 * ·))).card +
            (FA ×ˢ ((FB.image (s.2 * ·)) \ FB)).card := Finset.card_union_le _ _
      _ = ((FA.image (s.1 * ·)) \ FA).card * (FB.image (s.2 * ·)).card +
            FA.card * ((FB.image (s.2 * ·)) \ FB).card := by simp [Finset.card_product]
      _ = ((FA.image (s.1 * ·)) \ FA).card * FB.card +
            FA.card * ((FB.image (s.2 * ·)) \ FB).card := by
          rw [Finset.card_image_of_injective FB (mul_right_injective s.2)]
  have hA_le : (((FA.image (s.1 * ·)) \ FA).card : ℝ) ≤ (ε / 2) * (FA.card : ℝ) := by
    convert hFA s.1 (mem_image.mpr ⟨s, hs, rfl⟩)
  have hB_le : (((FB.image (s.2 * ·)) \ FB).card : ℝ) ≤ (ε / 2) * (FB.card : ℝ) := by
    convert hFB s.2 (mem_image.mpr ⟨s, hs, rfl⟩)
  have hcast : ((((FA ×ˢ FB).image (s * ·)) \ (FA ×ˢ FB)).card : ℝ) ≤
      (((FA.image (s.1 * ·)) \ FA).card : ℝ) * (FB.card : ℝ) +
        (FA.card : ℝ) * (((FB.image (s.2 * ·)) \ FB).card : ℝ) := by
    exact_mod_cast h1
  have hprod_card : ((FA ×ˢ FB).card : ℝ) = (FA.card : ℝ) * (FB.card : ℝ) := by
    exact_mod_cast Finset.card_product FA FB
  have hgoal : ((((FA ×ˢ FB).image (s * ·)) \ (FA ×ˢ FB)).card : ℝ) ≤
      ε * ((FA ×ˢ FB).card : ℝ) := by
    rw [hprod_card]
    have hmulA : (((FA.image (s.1 * ·)) \ FA).card : ℝ) * (FB.card : ℝ) ≤
        ((ε / 2) * (FA.card : ℝ)) * (FB.card : ℝ) :=
      mul_le_mul_of_nonneg_right hA_le (Nat.cast_nonneg _)
    have hmulB : (FA.card : ℝ) * (((FB.image (s.2 * ·)) \ FB).card : ℝ) ≤
        (FA.card : ℝ) * ((ε / 2) * (FB.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg _)
    linarith
  convert hgoal

private lemma folner_pi_fin {C : Type} [Group C] (hC : Folner C) :
    ∀ n : ℕ, Folner (Fin n → C)
  | 0 => by
    classical
    intro S ε hε
    refine ⟨Finset.univ, Finset.univ_nonempty, fun s _ => ?_⟩
    have hs1 : s = 1 := by funext i; exact i.elim0
    subst hs1
    have h0 : ((Finset.univ.image ((1 : Fin 0 → C) * ·)) \
        (Finset.univ : Finset (Fin 0 → C))).card = 0 := by
      simp
    have hgoal : ((((Finset.univ.image ((1 : Fin 0 → C) * ·)) \
        (Finset.univ : Finset (Fin 0 → C))).card : ℝ)) ≤
        ε * ((Finset.univ : Finset (Fin 0 → C)).card : ℝ) := by
      rw [h0]
      simp only [Nat.cast_zero]
      positivity
    convert hgoal
  | n + 1 => by
    have hprod : Folner (C × (Fin n → C)) := folner_prod hC (folner_pi_fin hC n)
    let φ : (Fin (n + 1) → C) →* C × (Fin n → C) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hφ : Function.Injective φ := by
      intro f g h
      funext i
      refine Fin.cases ?_ ?_ i
      · exact congrArg Prod.fst h
      · intro j; exact congrFun (congrArg Prod.snd h) j
    exact folner_of_injective φ hφ hprod

/-- Every commutative group satisfies the Følner condition (via uniform Følner boxes). -/
private lemma folner_commGroup {Q : Type} [CommGroup Q] : Folner Q := by
  classical
  intro S ε hε
  let L : ℕ := Nat.ceil (1 / ε) + 1
  have hLpos : 0 < L := Nat.succ_pos _
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let g : Fin S.card → Q := fun i => (eS i).1
  let B : Finset Q := (Finset.univ : Finset (Fin S.card → Fin L)).image
    (fun e => ∏ j : Fin S.card, g j ^ (e j).val)
  have hBne : B.Nonempty :=
    ⟨∏ j : Fin S.card, g j ^ (0 : ℕ), mem_image.mpr ⟨fun _ => ⟨0, hLpos⟩, mem_univ _, rfl⟩⟩
  refine ⟨B, hBne, fun x hxS => ?_⟩
  let i : Fin S.card := eS.symm ⟨x, hxS⟩
  have hgi : g i = x := by simp [g, i]
  let bdB : Finset Q := (B.image (x * ·)) \ B
  have hshift_mem : ∀ y ∈ bdB, ∀ m : Fin L, x ^ (-((m.val : ℤ) + 1)) * y ∈ B := by
    intro y hy m
    have hy_img : y ∈ B.image (x * ·) := (mem_sdiff.mp hy).1
    have hy_not : y ∉ B := (mem_sdiff.mp hy).2
    obtain ⟨b, hbB, rfl⟩ := mem_image.mp hy_img
    obtain ⟨e, _, rfl⟩ := mem_image.mp hbB
    have hei : (e i).val = L - 1 := by
      by_contra hne
      have hlt : (e i).val + 1 < L := by have := (e i).isLt; omega
      let e' : Fin S.card → Fin L := Function.update e i ⟨(e i).val + 1, hlt⟩
      have hprod : ∏ j : Fin S.card, g j ^ (e' j).val = x * ∏ j : Fin S.card, g j ^ (e j).val := by
        rw [← Finset.mul_prod_erase univ (fun j => g j ^ (e' j).val) (mem_univ i),
          ← Finset.mul_prod_erase univ (fun j => g j ^ (e j).val) (mem_univ i)]
        have hrest : ∏ j ∈ univ.erase i, g j ^ (e' j).val =
            ∏ j ∈ univ.erase i, g j ^ (e j).val :=
          Finset.prod_congr rfl fun j hj => by simp [e', (mem_erase.mp hj).1]
        rw [hrest, hgi]
        have hi_eq : (e' i).val = (e i).val + 1 := by simp [e']
        rw [hi_eq, pow_succ', mul_assoc]
      exact hy_not (mem_image.mpr ⟨e', mem_univ _, hprod⟩)
    let e'' : Fin S.card → Fin L := Function.update e i ⟨(L - 1) - m.val, by omega⟩
    refine mem_image.mpr ⟨e'', mem_univ _, ?_⟩
    rw [← Finset.mul_prod_erase univ (fun j => g j ^ (e'' j).val) (mem_univ i),
      ← Finset.mul_prod_erase univ (fun j => g j ^ (e j).val) (mem_univ i)]
    have hrest : ∏ j ∈ univ.erase i, g j ^ (e'' j).val =
        ∏ j ∈ univ.erase i, g j ^ (e j).val :=
      Finset.prod_congr rfl fun j hj => by simp [e'', (mem_erase.mp hj).1]
    rw [hrest, hgi]
    have hi_eq : (e'' i).val = (L - 1) - m.val := by simp [e'']
    rw [hi_eq]
    have hpow_eq : x ^ ((L - 1) - m.val) = x ^ (-((m.val : ℤ) + 1)) * (x * x ^ (e i).val) := by
      have hm_le : m.val ≤ L - 1 := by have := m.isLt; omega
      rw [hei]
      calc
        x ^ ((L - 1) - m.val) = x ^ (((L - 1 - m.val : ℕ) : ℤ)) := (zpow_natCast _ _).symm
        _ = x ^ (-((m.val : ℤ) + 1) + (1 + ((L - 1 : ℕ) : ℤ))) := by congr 1; omega
        _ = x ^ (-((m.val : ℤ) + 1)) * (x * x ^ (L - 1)) := by
          rw [zpow_add, zpow_add, zpow_one, zpow_natCast]
    rw [hpow_eq, mul_assoc, mul_assoc]
  have hcard_le : (bdB ×ˢ (Finset.univ : Finset (Fin L))).card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun ym => x ^ (-((ym.2.val : ℤ) + 1)) * ym.1) ?_ ?_
    · intro ym hym
      rw [mem_coe, mem_product] at hym
      exact mem_coe.mpr (hshift_mem ym.1 hym.1 ym.2)
    · intro ym1 hym1 ym2 hym2 heq
      rw [mem_coe, mem_product] at hym1 hym2
      rcases lt_trichotomy ym1.2.val ym2.2.val with hlt | hmeq | hgt
      · exfalso
        let m' : Fin L := ⟨ym2.2.val - ym1.2.val - 1, by have := ym2.2.isLt; omega⟩
        have hy1 : ym1.1 = x ^ (-((m'.val : ℤ) + 1)) * ym2.1 := by
          have hmul := congrArg (fun z => x ^ ((ym1.2.val : ℤ) + 1) * z) heq
          simp only [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul] at hmul
          rw [hmul]; congr 2; dsimp only [m']; omega
        exact (mem_sdiff.mp hym1.1).2 (hy1 ▸ hshift_mem ym2.1 hym2.1 m')
      · have hm_eq : ym1.2 = ym2.2 := Fin.ext hmeq
        dsimp only at heq
        rw [hm_eq] at heq
        exact Prod.ext (mul_left_cancel heq) hm_eq
      · exfalso
        let m' : Fin L := ⟨ym1.2.val - ym2.2.val - 1, by have := ym1.2.isLt; omega⟩
        have hy2 : ym2.1 = x ^ (-((m'.val : ℤ) + 1)) * ym1.1 := by
          have hmul := congrArg (fun z => x ^ ((ym2.2.val : ℤ) + 1) * z) heq.symm
          simp only [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul] at hmul
          rw [hmul]; congr 2; dsimp only [m']; omega
        exact (mem_sdiff.mp hym2.1).2 (hy2 ▸ hshift_mem ym1.1 hym1.1 m')
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard_le
  have h1_div_L : 1 / (L : ℝ) ≤ ε := by
    have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
    have hL_ge : 1 / ε ≤ (L : ℝ) := by dsimp only [L]; push_cast; linarith
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hε).mp hL_ge
    linarith
  have hreal : (bdB.card : ℝ) * (L : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hcard_le
  have hgoal : (bdB.card : ℝ) ≤ ε * (B.card : ℝ) := by
    have h1 : (bdB.card : ℝ) ≤ (B.card : ℝ) / (L : ℝ) :=
      (le_div_iff₀ (by positivity)).mpr hreal
    have h2 : (B.card : ℝ) / (L : ℝ) ≤ ε * (B.card : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1_div_L (Nat.cast_nonneg B.card)
      simpa [div_eq_inv_mul] using this
    linarith
  convert hgoal

/-- Subgroups (or injective images) preserve uniform amenability, via right-coset slicing
at threshold `k' = 1 - (1 - k) / (n + 1)`. -/
private lemma uniformlyAmenable_of_injective {A B : Type} [Group A] [Group B] (φ : A →* B)
    (hφ : Function.Injective φ) (hUA : UniformlyAmenable B) : UniformlyAmenable A := by
  classical
  obtain ⟨a, ha⟩ := hUA
  let kf : ℝ → ℕ → ℝ := fun k n => 1 - (1 - k) / ((n : ℝ) + 1)
  refine ⟨fun k n => a (kf k n) n + 1, fun S k hk0 hk1 => ?_⟩
  by_cases hSne : S.Nonempty
  · let k' : ℝ := kf k S.card
    have hk'0 : 0 < k' := by
      dsimp only [k', kf]
      have h1 : (1 - k) / ((S.card : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      linarith
    have hk'1 : k' < 1 := by
      dsimp only [k', kf]
      have hpos : 0 < (1 - k) / ((S.card : ℝ) + 1) := div_pos (by linarith) (by positivity)
      linarith
    let S' : Finset B := S.image φ
    have hS'_card : S'.card = S.card := Finset.card_image_of_injective S hφ
    obtain ⟨U, hUcard, hUinv⟩ := ha S' k' hk'0 hk'1
    rw [hS'_card] at hUcard
    have hUne : U.Nonempty := by
      obtain ⟨s0, hs0⟩ := hSne
      have hgt := hUinv (φ s0) (mem_image.mpr ⟨s0, hs0, rfl⟩)
      by_contra h0
      have hUe : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
      subst hUe
      simp at hgt
    let H : Subgroup B := φ.range
    let q : B → B ⧸ H := fun x => QuotientGroup.mk (s := H) x⁻¹
    have hq_left : ∀ s ∈ H, ∀ x : B, q (s * x) = q x := by
      intro s hs x
      dsimp only [q]
      rw [mul_inv_rev, QuotientGroup.eq]
      simpa [mul_assoc] using H.inv_mem hs
    let Cset : Finset (B ⧸ H) := U.image q
    have hCne : Cset.Nonempty := hUne.image q
    let slice : (B ⧸ H) → Finset B := fun c => U.filter (fun x => q x = c)
    have hU_card_sum : (U.card : ℝ) = ∑ c ∈ Cset, ((slice c).card : ℝ) := by
      have hnat : U.card = ∑ c ∈ Cset, (slice c).card := by
        have hbi : U = Cset.biUnion slice := by
          ext x
          simp only [mem_biUnion, mem_image, mem_filter, Cset, slice]
          constructor
          · intro hx; exact ⟨q x, ⟨x, hx, rfl⟩, hx, rfl⟩
          · rintro ⟨_, _, hx, _⟩; exact hx
        conv_lhs => rw [hbi]
        rw [Finset.card_biUnion]
        intro c1 _ c2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hne ((mem_filter.mp hx1).2.symm.trans (mem_filter.mp hx2).2)
      exact_mod_cast hnat
    have hdiff_sum : ∀ s ∈ S',
        (((U.image (s * ·)) \ U).card : ℝ) =
          ∑ c ∈ Cset, ((((slice c).image (s * ·)) \ slice c).card : ℝ) := by
      intro s hs
      obtain ⟨s0, _, rfl⟩ := mem_image.mp hs
      have hsH : φ s0 ∈ H := ⟨s0, rfl⟩
      have hnat : ((U.image (φ s0 * ·)) \ U).card =
          ∑ c ∈ Cset, (((slice c).image (φ s0 * ·)) \ slice c).card := by
        have hbi : (U.image (φ s0 * ·)) \ U =
            Cset.biUnion (fun c => ((slice c).image (φ s0 * ·)) \ slice c) := by
          ext y
          simp only [mem_sdiff, mem_image, mem_biUnion, mem_filter, Cset, slice]
          constructor
          · rintro ⟨⟨x, hxU, rfl⟩, hnotU⟩
            refine ⟨q x, ⟨x, hxU, rfl⟩, ⟨x, ⟨hxU, rfl⟩, rfl⟩, ?_⟩
            rintro ⟨hyU, _⟩
            exact hnotU hyU
          · rintro ⟨c, _, ⟨x, ⟨hxU, hqx⟩, rfl⟩, hnot⟩
            refine ⟨⟨x, hxU, rfl⟩, fun hyU => hnot ⟨hyU, ?_⟩⟩
            rw [hq_left (φ s0) hsH x, hqx]
        conv_lhs => rw [hbi]
        rw [Finset.card_biUnion]
        intro c1 _ c2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨x1, hx1, rfl⟩ := mem_image.mp (mem_sdiff.mp hy1).1
        obtain ⟨x2, hx2, heq⟩ := mem_image.mp (mem_sdiff.mp hy2).1
        have h1 : q (φ s0 * x1) = c1 := by rw [hq_left (φ s0) hsH, (mem_filter.mp hx1).2]
        have h2 : q (φ s0 * x2) = c2 := by rw [hq_left (φ s0) hsH, (mem_filter.mp hx2).2]
        exact hne (h1.symm.trans ((congrArg q heq.symm).trans h2))
      exact_mod_cast hnat
    have hdiff_lt : ∀ s ∈ S',
        (((U.image (s * ·)) \ U).card : ℝ) < (1 - k') * (U.card : ℝ) := by
      intro s hs
      have hpart : (U ∩ U.image (s * ·)).card + ((U.image (s * ·)) \ U).card =
          (U.image (s * ·)).card := by
        rw [Finset.inter_comm]
        exact Finset.card_inter_add_card_sdiff _ _
      rw [Finset.card_image_of_injective U (mul_right_injective s)] at hpart
      have hpartR : ((U ∩ U.image (s * ·)).card : ℝ) + (((U.image (s * ·)) \ U).card : ℝ) =
          (U.card : ℝ) := by exact_mod_cast hpart
      have hgt : k' * (U.card : ℝ) < ((U ∩ U.image (s * ·)).card : ℝ) := by
        convert hUinv s hs
      linarith
    have hsum_lt :
        ∑ c ∈ Cset, (∑ s ∈ S', ((((slice c).image (s * ·)) \ slice c).card : ℝ)) <
          ∑ c ∈ Cset, (1 - k) * ((slice c).card : ℝ) := by
      rw [Finset.sum_comm, ← Finset.mul_sum, ← hU_card_sum]
      have h1 : ∑ s ∈ S', ∑ c ∈ Cset, ((((slice c).image (s * ·)) \ slice c).card : ℝ) =
          ∑ s ∈ S', (((U.image (s * ·)) \ U).card : ℝ) :=
        Finset.sum_congr rfl fun s hs => (hdiff_sum s hs).symm
      rw [h1]
      have hS'ne : S'.Nonempty := hSne.image φ
      have h2 := Finset.sum_lt_sum_of_nonempty hS'ne hdiff_lt
      rw [Finset.sum_const, nsmul_eq_mul, hS'_card] at h2
      have h3 : (S.card : ℝ) * ((1 - k') * (U.card : ℝ)) ≤ (1 - k) * (U.card : ℝ) := by
        have h4 : (S.card : ℝ) * (1 - k') ≤ 1 - k := by
          dsimp only [k', kf]
          have hsub : 1 - (1 - (1 - k) / ((S.card : ℝ) + 1)) = (1 - k) / ((S.card : ℝ) + 1) := by ring
          rw [hsub, mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
      linarith
    have hex_c : ∃ c ∈ Cset,
        (∑ s ∈ S', ((((slice c).image (s * ·)) \ slice c).card : ℝ)) <
          (1 - k) * ((slice c).card : ℝ) := by
      by_contra! hall
      have hge := Finset.sum_le_sum hall
      linarith
    obtain ⟨c, hcC, hc_lt⟩ := hex_c
    obtain ⟨g, hgU, hqg⟩ := mem_image.mp hcC
    have hslice_mem : ∀ x ∈ slice c, x * g⁻¹ ∈ H := by
      intro x hx
      have hqx : q x = q g := (mem_filter.mp hx).2.trans hqg.symm
      dsimp only [q] at hqx
      rw [QuotientGroup.eq] at hqx
      simpa [mul_assoc] using hqx
    let e : A ≃* ↥H := MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun x y h => hφ (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
    let UA : Finset A := (slice c).attach.image (fun x => e.symm ⟨x.1 * g⁻¹, hslice_mem x.1 x.2⟩)
    have hUA_card : UA.card = (slice c).card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro x1 x2 heq
        have hval : x1.1 * g⁻¹ = x2.1 * g⁻¹ :=
          congrArg Subtype.val (e.symm.injective heq)
        exact Subtype.ext (mul_right_cancel hval)
    have hslice_le_U : (slice c).card ≤ U.card := Finset.card_filter_le _ _
    refine ⟨UA, by dsimp only; dsimp only [k'] at hUcard; rw [hUA_card]; omega, fun s hs => ?_⟩
    have hs' : φ s ∈ S' := mem_image.mpr ⟨s, hs, rfl⟩
    have hterm_lt : ((((slice c).image (φ s * ·)) \ slice c).card : ℝ) <
        (1 - k) * ((slice c).card : ℝ) := by
      have hle_sum : ((((slice c).image (φ s * ·)) \ slice c).card : ℝ) ≤
          ∑ t ∈ S', ((((slice c).image (t * ·)) \ slice c).card : ℝ) :=
        Finset.single_le_sum (f := fun t => ((((slice c).image (t * ·)) \ slice c).card : ℝ))
          (fun t _ => Nat.cast_nonneg _) hs'
      linarith
    have hcard_diff : ((UA.image (s * ·)) \ UA).card =
        (((slice c).image (φ s * ·)) \ slice c).card := by
      refine Finset.card_bij (fun y _ => φ y * g) ?_ ?_ ?_
      · intro y hy
        rw [mem_sdiff] at hy ⊢
        obtain ⟨u, huUA, rfl⟩ := mem_image.mp hy.1
        obtain ⟨x, _, rfl⟩ := mem_image.mp huUA
        have hφu : φ (e.symm ⟨x.1 * g⁻¹, hslice_mem x.1 x.2⟩) = x.1 * g⁻¹ :=
          congrArg Subtype.val (e.apply_symm_apply ⟨x.1 * g⁻¹, hslice_mem x.1 x.2⟩)
        refine ⟨mem_image.mpr ⟨x.1, x.2, by rw [map_mul, hφu]; group⟩, ?_⟩
        intro hmem
        apply hy.2
        have hmem_val : φ (s * e.symm ⟨x.1 * g⁻¹, hslice_mem x.1 x.2⟩) * g ∈ slice c := hmem
        refine mem_image.mpr ⟨⟨φ (s * e.symm ⟨x.1 * g⁻¹, hslice_mem x.1 x.2⟩) * g, hmem_val⟩,
          mem_attach _ _, ?_⟩
        apply e.injective
        apply Subtype.ext
        have h1 : φ (e.symm ⟨φ (s * e.symm ⟨x.1 * g⁻¹, hslice_mem x.1 x.2⟩) * g * g⁻¹,
            hslice_mem _ hmem_val⟩) = φ (s * e.symm ⟨x.1 * g⁻¹, hslice_mem x.1 x.2⟩) * g * g⁻¹ :=
          congrArg Subtype.val
            (e.apply_symm_apply ⟨φ (s * e.symm ⟨x.1 * g⁻¹, hslice_mem x.1 x.2⟩) * g * g⁻¹,
              hslice_mem _ hmem_val⟩)
        change φ (e.symm ⟨φ (s * e.symm ⟨x.1 * g⁻¹, hslice_mem x.1 x.2⟩) * g * g⁻¹,
            hslice_mem _ hmem_val⟩) = φ (s * e.symm ⟨x.1 * g⁻¹, hslice_mem x.1 x.2⟩)
        rw [h1]
        group
      · intro y1 _ y2 _ heq
        exact hφ (mul_right_cancel heq)
      · intro z hz
        rw [mem_sdiff] at hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz.1
        have hzH : φ s * x * g⁻¹ ∈ H := by
          simpa [mul_assoc] using H.mul_mem ⟨s, rfl⟩ (hslice_mem x hx)
        let y : A := e.symm ⟨φ s * x * g⁻¹, hzH⟩
        have hφy : φ y = φ s * x * g⁻¹ :=
          congrArg Subtype.val (e.apply_symm_apply ⟨φ s * x * g⁻¹, hzH⟩)
        refine ⟨y, ?_, by rw [hφy]; group⟩
        rw [mem_sdiff]
        refine ⟨?_, ?_⟩
        · refine mem_image.mpr ⟨e.symm ⟨x * g⁻¹, hslice_mem x hx⟩,
            mem_image.mpr ⟨⟨x, hx⟩, mem_attach _ _, rfl⟩, ?_⟩
          apply hφ
          rw [map_mul, hφy]
          have hφx : φ (e.symm ⟨x * g⁻¹, hslice_mem x hx⟩) = x * g⁻¹ :=
            congrArg Subtype.val (e.apply_symm_apply ⟨x * g⁻¹, hslice_mem x hx⟩)
          rw [hφx]
          group
        · intro hmem
          obtain ⟨x', _, hx'eq⟩ := mem_image.mp hmem
          have hval : x'.1 * g⁻¹ = φ s * x * g⁻¹ :=
            congrArg Subtype.val (e.symm.injective hx'eq)
          exact hz.2 ((mul_right_cancel hval) ▸ x'.2)
    have hpart : (UA ∩ UA.image (s * ·)).card + ((UA.image (s * ·)) \ UA).card = UA.card := by
      have h1 := Finset.card_inter_add_card_sdiff (UA.image (s * ·)) UA
      rw [Finset.inter_comm, Finset.card_image_of_injective UA (mul_right_injective s)] at h1
      exact h1
    have hpartR : ((UA ∩ UA.image (s * ·)).card : ℝ) + (((UA.image (s * ·)) \ UA).card : ℝ) =
        (UA.card : ℝ) := by exact_mod_cast hpart
    have hgoal : k * (UA.card : ℝ) < ((UA ∩ UA.image (s * ·)).card : ℝ) := by
      rw [hcard_diff, hUA_card] at hpartR
      rw [hUA_card]
      linarith
    convert hgoal
  · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    subst hSe
    exact ⟨∅, Nat.succ_pos _, by simp⟩

/- ### Part 5: Main sparse wreath construction `G = ⟨a, t⟩ ≤ Wreath C` -/

theorem main : OMA.R_mo_359491_R1.H3 := by
  classical
  intro C _ hC_ctbl hFolC hnotUA_comm hLawC
  have : Nonempty C := ⟨1⟩
  obtain ⟨e, he_surj⟩ := exists_surjective_nat C
  let a : Wreath C := ⟨sparseFn e, 0⟩
  let t : Wreath C := shiftElem 1
  let G : Subgroup (Wreath C) := Subgroup.closure ({a, t} : Set (Wreath C))
  have haG : a ∈ G := Subgroup.subset_closure (by simp)
  have htG : t ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨↥G, inferInstance, ?_, ?_, ?_, ?_⟩
  · -- 1. Group.FG ↥G
    refine ⟨⟨{⟨a, haG⟩, ⟨t, htG⟩}, ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ htop
    clear htop
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    | one =>
      exact Subgroup.one_mem _
    | mul y z hy hz ihy ihz =>
      exact Subgroup.mul_mem _ ihy ihz
    | inv y hy ihy =>
      exact Subgroup.inv_mem _ ihy
  · -- 2. Folner ↥G
    -- Step 2a: Every element of G has the form p * t ^ r where p ∈ H_M for some M : ℕ.
    let conjG (k : ℤ) : Wreath C := t ^ k * a * (t ^ k)⁻¹
    have hconjG_mem : ∀ k : ℤ, conjG k ∈ G := fun k =>
      G.mul_mem (G.mul_mem (G.zpow_mem htG k) haG) (G.inv_mem (G.zpow_mem htG k))
    have hconjG_eq : ∀ k : ℤ, conjG k = ⟨fun z => sparseFn e (z - k), 0⟩ := by
      intro k
      dsimp only [conjG, t, a]
      rw [shiftElem_zpow]
      exact conj_base (sparseFn e) k
    let HM (M : ℕ) : Subgroup (Wreath C) :=
      Subgroup.closure {x : Wreath C | ∃ k : ℤ, k.natAbs ≤ M ∧ x = conjG k}
    have hHM_shift : ∀ (M : ℕ) (x : Wreath C), x ∈ HM M → x.shift = 0 := by
      intro M x hx
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
        obtain ⟨k, _, rfl⟩ := hy
        rw [hconjG_eq k]
      | one => rfl
      | mul y z _ _ ihy ihz => simp [wreath_mul_shift, ihy, ihz]
      | inv y _ ihy => simp [wreath_inv_shift, ihy]
    have hHM_mono : ∀ {M₁ M₂ : ℕ}, M₁ ≤ M₂ → HM M₁ ≤ HM M₂ := by
      intro M₁ M₂ hle
      refine Subgroup.closure_mono ?_
      rintro y ⟨k, hk, rfl⟩
      exact ⟨k, le_trans hk hle, rfl⟩
    have hHM_sub_G : ∀ M : ℕ, HM M ≤ G := by
      intro M
      rw [Subgroup.closure_le]
      rintro y ⟨k, _, rfl⟩
      exact hconjG_mem k
    have hG_decomp : ∀ x ∈ G, ∃ (M : ℕ) (p : Wreath C), p ∈ HM M ∧ x = p * t ^ x.shift := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with rfl | rfl
        · refine ⟨0, a, Subgroup.subset_closure ⟨0, le_rfl, ?_⟩, ?_⟩
          · simp [conjG]
          · simp [a]
        · refine ⟨0, 1, Subgroup.one_mem _, ?_⟩
          simp [t, shiftElem]
      | one =>
        exact ⟨0, 1, Subgroup.one_mem _, by simp [wreath_one_shift]⟩
      | mul y z _ _ ihy ihz =>
        obtain ⟨My, py, hpy, hy_eq⟩ := ihy
        obtain ⟨Mz, pz, hpz, hz_eq⟩ := ihz
        let M : ℕ := max My (Mz + y.shift.natAbs)
        have hpy' : py ∈ HM M := hHM_mono (le_max_left _ _) hpy
        have hconj_pz : t ^ y.shift * pz * (t ^ y.shift)⁻¹ ∈ HM M := by
          have hshift_conj : ∀ w ∈ HM Mz, t ^ y.shift * w * (t ^ y.shift)⁻¹ ∈ HM M := by
            intro w hw
            induction hw using Subgroup.closure_induction with
            | mem u hu =>
              obtain ⟨k, hk, rfl⟩ := hu
              refine Subgroup.subset_closure ⟨y.shift + k, ?_, ?_⟩
              · have h1 : (y.shift + k).natAbs ≤ y.shift.natAbs + k.natAbs := Int.natAbs_add_le _ _
                omega
              · simp only [conjG]
                group
            | one =>
              simp
            | mul u v _ _ ihu ihv =>
              have heq : t ^ y.shift * (u * v) * (t ^ y.shift)⁻¹ =
                  (t ^ y.shift * u * (t ^ y.shift)⁻¹) * (t ^ y.shift * v * (t ^ y.shift)⁻¹) := by
                group
              rw [heq]
              exact Subgroup.mul_mem _ ihu ihv
            | inv u _ ihu =>
              have heq : t ^ y.shift * u⁻¹ * (t ^ y.shift)⁻¹ =
                  (t ^ y.shift * u * (t ^ y.shift)⁻¹)⁻¹ := by group
              rw [heq]
              exact Subgroup.inv_mem _ ihu
          exact hshift_conj pz hpz
        refine ⟨M, py * (t ^ y.shift * pz * (t ^ y.shift)⁻¹), Subgroup.mul_mem _ hpy' hconj_pz, ?_⟩
        conv_lhs => rw [hy_eq, hz_eq]
        rw [wreath_mul_shift, zpow_add]
        group
      | inv y _ ihy =>
        obtain ⟨My, py, hpy, hy_eq⟩ := ihy
        let M : ℕ := My + y.shift.natAbs
        have hconj_py : (t ^ y.shift)⁻¹ * py⁻¹ * t ^ y.shift ∈ HM M := by
          have hshift_conj : ∀ w ∈ HM My, (t ^ y.shift)⁻¹ * w * t ^ y.shift ∈ HM M := by
            intro w hw
            induction hw using Subgroup.closure_induction with
            | mem u hu =>
              obtain ⟨k, hk, rfl⟩ := hu
              refine Subgroup.subset_closure ⟨k - y.shift, ?_, ?_⟩
              · have h1 : (k - y.shift).natAbs ≤ k.natAbs + y.shift.natAbs :=
                  Int.natAbs_sub_le k y.shift
                omega
              · simp only [conjG]
                group
            | one =>
              simp
            | mul u v _ _ ihu ihv =>
              have heq : (t ^ y.shift)⁻¹ * (u * v) * t ^ y.shift =
                  ((t ^ y.shift)⁻¹ * u * t ^ y.shift) * ((t ^ y.shift)⁻¹ * v * t ^ y.shift) := by
                group
              rw [heq]
              exact Subgroup.mul_mem _ ihu ihv
            | inv u _ ihu =>
              have heq : (t ^ y.shift)⁻¹ * u⁻¹ * t ^ y.shift =
                  ((t ^ y.shift)⁻¹ * u * t ^ y.shift)⁻¹ := by group
              rw [heq]
              exact Subgroup.inv_mem _ ihu
          exact hshift_conj py⁻¹ (Subgroup.inv_mem _ hpy)
        refine ⟨M, (t ^ y.shift)⁻¹ * py⁻¹ * t ^ y.shift, hconj_py, ?_⟩
        conv_lhs => rw [hy_eq]
        rw [wreath_inv_shift, zpow_neg, mul_inv_rev]
        group
    -- Step 2b: Each HM M is Følner (commutes outside Z₀ = Icc (-M) (5*M)).
    have hFol_HM : ∀ M : ℕ, Folner ↥(HM M) := by
      intro M
      let Z0 : Finset ℤ := Finset.Icc (-(M : ℤ)) (5 * (M : ℤ))
      let Out := {z : ℤ // z ∉ Z0}
      -- On Out, any two generators conjG k1, conjG k2 (|k1|, |k2| ≤ M) commute pointwise!
      have hcomm_out : ∀ (k1 k2 : ℤ), k1.natAbs ≤ M → k2.natAbs ≤ M → ∀ z : Out,
          (conjG k1).fn z.1 * (conjG k2).fn z.1 = (conjG k2).fn z.1 * (conjG k1).fn z.1 := by
        intro k1 k2 hk1 hk2 z
        rw [hconjG_eq k1, hconjG_eq k2]
        dsimp only
        by_cases h1 : ∀ i : ℕ, z.1 - k1 ≠ (2 : ℤ) ^ i
        · rw [sparseFn_eq_one_of_ne e h1, one_mul, mul_one]
        · by_cases h2 : ∀ j : ℕ, z.1 - k2 ≠ (2 : ℤ) ^ j
          · rw [sparseFn_eq_one_of_ne e h2, one_mul, mul_one]
          · push Not at h1 h2
            obtain ⟨i, hi⟩ := h1
            obtain ⟨j, hj⟩ := h2
            by_cases hk : k1 = k2
            · rw [hk]
            · exfalso
              have hij : i ≠ j := by
                intro h
                subst h
                omega
              have hdiff_le : ((2 : ℤ) ^ i - (2 : ℤ) ^ j).natAbs ≤ 2 * M := by
                have h1 : (2 : ℤ) ^ i - (2 : ℤ) ^ j = k2 - k1 := by omega
                rw [h1]
                have := Int.natAbs_sub_le k2 k1
                omega
              have h2i_le : (2 : ℕ) ^ i ≤ 4 * M := by
                rcases lt_or_gt_of_ne hij with hlt | hgt
                · have hpow_le : (2 : ℕ) ^ i ≤ (2 : ℕ) ^ j :=
                    Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt.le
                  have hstep : (2 : ℕ) ^ i ≤ (2 : ℕ) ^ j - (2 : ℕ) ^ i := by
                    have hle : (2 : ℕ) ^ (i + 1) ≤ (2 : ℕ) ^ j :=
                      Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt
                    rw [pow_succ] at hle
                    omega
                  have hpow_leZ : (2 : ℤ) ^ i ≤ (2 : ℤ) ^ j := by exact_mod_cast hpow_le
                  have hnat : ((2 : ℤ) ^ i - (2 : ℤ) ^ j).natAbs = (2 : ℕ) ^ j - (2 : ℕ) ^ i := by
                    zify [hpow_le]
                    rw [abs_of_nonpos (sub_nonpos.mpr hpow_leZ)]
                    omega
                  omega
                · have hpow_le : (2 : ℕ) ^ j ≤ (2 : ℕ) ^ i :=
                    Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt.le
                  have hstep : (2 : ℕ) ^ i ≤ 2 * ((2 : ℕ) ^ i - (2 : ℕ) ^ j) := by
                    have hle : (2 : ℕ) ^ (j + 1) ≤ (2 : ℕ) ^ i :=
                      Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt
                    rw [pow_succ] at hle
                    omega
                  have hpow_leZ : (2 : ℤ) ^ j ≤ (2 : ℤ) ^ i := by exact_mod_cast hpow_le
                  have hnat : ((2 : ℤ) ^ i - (2 : ℤ) ^ j).natAbs = (2 : ℕ) ^ i - (2 : ℕ) ^ j := by
                    zify [hpow_le]
                    rw [abs_of_nonneg (sub_nonneg.mpr hpow_leZ)]
                  omega
              have hz_in : z.1 ∈ Z0 := by
                rw [Finset.mem_Icc]
                have hk1_lo : -(M : ℤ) ≤ k1 := by omega
                have hk1_hi : k1 ≤ (M : ℤ) := by omega
                have h2i_pos : (1 : ℤ) ≤ (2 : ℤ) ^ i := by exact_mod_cast Nat.one_le_two_pow
                have h2i_hi : (2 : ℤ) ^ i ≤ 4 * (M : ℤ) := by exact_mod_cast h2i_le
                omega
              exact z.2 hz_in
      -- Define hom φOut : ↥(HM M) →* (Out → C) and show its range is commutative.
      let φOut : ↥(HM M) →* (Out → C) :=
        { toFun := fun x z => x.1.fn z.1
          map_one' := rfl
          map_mul' := fun x y => by
            funext z
            change x.1.fn z.1 * y.1.fn (z.1 - x.1.shift) = x.1.fn z.1 * y.1.fn z.1
            rw [hHM_shift M x.1 x.2, sub_zero] }
      have hOut_comm : ∀ x y : ↥(HM M), φOut x * φOut y = φOut y * φOut x := by
        have hstep1 : ∀ (x : ↥(HM M)) (k2 : ℤ) (hk2 : k2.natAbs ≤ M),
            φOut x * φOut ⟨conjG k2, Subgroup.subset_closure ⟨k2, hk2, rfl⟩⟩ =
              φOut ⟨conjG k2, Subgroup.subset_closure ⟨k2, hk2, rfl⟩⟩ * φOut x := by
          intro x k2 hk2
          rcases x with ⟨x, hx⟩
          induction hx using Subgroup.closure_induction with
          | mem u hu =>
            obtain ⟨k1, hk1, rfl⟩ := hu
            funext z
            exact hcomm_out k1 k2 hk1 hk2 z
          | one =>
            change φOut 1 * _ = _ * φOut 1
            simp
          | mul u v hu hv ihu ihv =>
            change φOut (⟨u, hu⟩ * ⟨v, hv⟩) * _ = _ * φOut (⟨u, hu⟩ * ⟨v, hv⟩)
            rw [map_mul, mul_assoc, ihv, ← mul_assoc, ihu, mul_assoc]
          | inv u hu ihu =>
            change φOut (⟨u, hu⟩⁻¹) * _ = _ * φOut (⟨u, hu⟩⁻¹)
            rw [map_inv]
            have h1 := congrArg (fun w => (φOut ⟨u, hu⟩)⁻¹ * w * (φOut ⟨u, hu⟩)⁻¹) ihu.symm
            simpa [mul_assoc] using h1
        intro x y
        rcases y with ⟨y, hy⟩
        induction hy using Subgroup.closure_induction with
        | mem u hu =>
          obtain ⟨k2, hk2, rfl⟩ := hu
          exact hstep1 x k2 hk2
        | one =>
          change φOut x * φOut 1 = φOut 1 * φOut x
          simp
        | mul u v hu hv ihu ihv =>
          change φOut x * φOut (⟨u, hu⟩ * ⟨v, hv⟩) = φOut (⟨u, hu⟩ * ⟨v, hv⟩) * φOut x
          rw [map_mul, ← mul_assoc, ihu, mul_assoc, ihv, ← mul_assoc]
        | inv u hu ihu =>
          change φOut x * φOut (⟨u, hu⟩⁻¹) = φOut (⟨u, hu⟩⁻¹) * φOut x
          rw [map_inv]
          have h1 := congrArg (fun w => (φOut ⟨u, hu⟩)⁻¹ * w * (φOut ⟨u, hu⟩)⁻¹) ihu.symm
          simpa [mul_assoc] using h1
      let A : Subgroup (Out → C) := φOut.range
      let _ : CommGroup ↥A :=
        { (inferInstance : Group ↥A) with
          mul_comm := fun a b => by
            obtain ⟨x, hx⟩ := a.2
            obtain ⟨y, hy⟩ := b.2
            apply Subtype.ext
            change a.1 * b.1 = b.1 * a.1
            rw [← hx, ← hy]
            exact hOut_comm x y }
      let eZ : Fin Z0.card ≃ Z0 := (Fintype.equivFinOfCardEq (Fintype.card_coe Z0)).symm
      let φIn : ↥(HM M) →* (Fin Z0.card → C) :=
        { toFun := fun x i => x.1.fn (eZ i).1
          map_one' := rfl
          map_mul' := fun x y => by
            funext i
            change x.1.fn (eZ i).1 * y.1.fn ((eZ i).1 - x.1.shift) =
              x.1.fn (eZ i).1 * y.1.fn (eZ i).1
            rw [hHM_shift M x.1 x.2, sub_zero] }
      let φ : ↥(HM M) →* (Fin Z0.card → C) × ↥A := φIn.prod φOut.rangeRestrict
      have hφ_inj : Function.Injective φ := by
        intro x y hxy
        apply Subtype.ext
        apply wreath_ext
        · intro z
          by_cases hz : z ∈ Z0
          · have h1 := congrFun (congrArg Prod.fst hxy) (eZ.symm ⟨z, hz⟩)
            simpa [φ, φIn] using h1
          · have h2 := congrFun (congrArg (fun p => p.2.1) hxy) ⟨z, hz⟩
            exact h2
        · rw [hHM_shift M x.1 x.2, hHM_shift M y.1 y.2]
      exact folner_of_injective φ hφ_inj (folner_prod (folner_pi_fin hFolC Z0.card) folner_commGroup)
    -- Step 2c: N = {x ∈ G | x.shift = 0} is Følner (every finite S ⊆ N lies in some HM M).
    let N : Subgroup ↥G :=
      { carrier := {x : ↥G | x.1.shift = 0}
        mul_mem' := fun {x y} hx hy => by
          change x.1.shift + y.1.shift = 0
          change x.1.shift = 0 at hx
          change y.1.shift = 0 at hy
          omega
        one_mem' := rfl
        inv_mem' := fun {x} hx => by
          change -x.1.shift = 0
          change x.1.shift = 0 at hx
          omega }
    have hFol_N : Folner ↥N := by
      intro S ε hε
      have hmem : ∀ x ∈ S, ∃ M : ℕ, x.1.1 ∈ HM M := by
        intro x _
        obtain ⟨M, p, hp, hxeq⟩ := hG_decomp x.1.1 x.1.2
        have hs0 : x.1.1.shift = 0 := x.2
        rw [hs0, zpow_zero, mul_one] at hxeq
        exact ⟨M, hxeq ▸ hp⟩
      choose Mf hMf using hmem
      let M : ℕ := S.attach.sup (fun x => Mf x.1 x.2)
      have hS_in_HM : ∀ x ∈ S, x.1.1 ∈ HM M := fun x hx =>
        hHM_mono (Finset.le_sup (f := fun y : S => Mf y.1 y.2) (mem_attach S ⟨x, hx⟩)) (hMf x hx)
      let S_M : Finset ↥(HM M) := S.attach.image (fun x => ⟨x.1.1.1, hS_in_HM x.1 x.2⟩)
      obtain ⟨FM, hFMne, hFM⟩ := hFol_HM M S_M ε hε
      let incl : ↥(HM M) →* ↥N :=
        { toFun := fun x => ⟨⟨x.1, hHM_sub_G M x.2⟩, hHM_shift M x.1 x.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hincl_inj : Function.Injective incl := fun x y h =>
        Subtype.ext (congrArg (fun z : ↥N => z.1.1) h)
      refine ⟨FM.image incl, hFMne.image incl, fun s hs => ?_⟩
      let sM : ↥(HM M) := ⟨s.1.1, hS_in_HM s hs⟩
      have hsM_mem : sM ∈ S_M := mem_image.mpr ⟨⟨s, hs⟩, mem_attach _ _, rfl⟩
      have h1 := hFM sM hsM_mem
      have hcardF : (FM.image incl).card = FM.card := Finset.card_image_of_injective FM hincl_inj
      have hcardD : (((FM.image incl).image (s * ·)) \ (FM.image incl)).card =
          ((FM.image (sM * ·)) \ FM).card := by
        have himg : ((FM.image incl).image (s * ·)) \ (FM.image incl) =
            ((FM.image (sM * ·)) \ FM).image incl := by
          ext y
          simp only [mem_sdiff, mem_image]
          constructor
          · rintro ⟨⟨u, ⟨v, hvFM, rfl⟩, rfl⟩, hnot⟩
            have hinc : incl (sM * v) = s * incl v := by
              rw [map_mul]; rfl
            refine ⟨sM * v, ⟨⟨v, hvFM, rfl⟩, fun hmem => hnot ⟨sM * v, hmem, hinc⟩⟩, hinc⟩
          · rintro ⟨z, ⟨⟨v, hvFM, rfl⟩, hnotFM⟩, rfl⟩
            have hinc : incl (sM * v) = s * incl v := by rw [map_mul]; rfl
            refine ⟨⟨incl v, ⟨v, hvFM, rfl⟩, hinc.symm⟩, ?_⟩
            rintro ⟨w, hwFM, hw⟩
            exact hnotFM (hincl_inj hw ▸ hwFM)
        rw [himg, Finset.card_image_of_injective _ hincl_inj]
      convert h1 using 1
      · congr 1; convert hcardD
      · rw [hcardF]
    -- Step 2d: Lift Folner from N to G along the exact sequence 1 → N → G → ℤ with section k ↦ t^k.
    intro S ε hε
    let K : ℕ := S.sup (fun g => g.1.shift.natAbs)
    let L : ℕ := Nat.ceil (2 * (K : ℝ) / ε) + 1
    have hLpos : 0 < L := Nat.succ_pos _
    let B : Finset ℤ := Finset.Ico (0 : ℤ) (L : ℤ)
    have hBcard : B.card = L := by simp [B]
    have hBne : B.Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast hLpos⟩⟩
    let tG : ↥G := ⟨t, htG⟩
    have htG_shift : ∀ k : ℤ, (tG ^ k).1.shift = k := by
      intro k
      change (t ^ k).shift = k
      dsimp only [t]
      rw [shiftElem_zpow]
      rfl
    have hcoc_mem : ∀ (g : ↥G) (k : ℤ), tG ^ (-(g.1.shift + k)) * (g * tG ^ k) ∈ N := by
      intro g k
      change (tG ^ (-(g.1.shift + k)) * (g * tG ^ k)).1.shift = 0
      simp only [Subgroup.coe_mul, wreath_mul_shift, htG_shift]
      omega
    let coc : ↥G → ℤ → ↥N := fun g k => ⟨tG ^ (-(g.1.shift + k)) * (g * tG ^ k), hcoc_mem g k⟩
    let D : Finset ↥N := (S ×ˢ B).image (fun gk => coc gk.1 gk.2)
    obtain ⟨V, hVne, hVbound⟩ := hFol_N D (ε / 2) (half_pos hε)
    let lift : ℤ × ↥N → ↥G := fun kv => tG ^ kv.1 * kv.2.1
    have hlift_inj : Function.Injective lift := by
      intro p q hpq
      have hsh : p.1 = q.1 := by
        have h1 := congrArg (fun x : ↥G => x.1.shift) hpq
        have hp2 : p.2.1.1.shift = 0 := p.2.2
        have hq2 : q.2.1.1.shift = 0 := q.2.2
        simp only [lift, Subgroup.coe_mul, wreath_mul_shift, htG_shift] at h1
        rw [hp2, hq2, add_zero, add_zero] at h1
        exact h1
      have hv : p.2 = q.2 := by
        apply Subtype.ext
        dsimp only [lift] at hpq
        rw [hsh] at hpq
        exact mul_left_cancel hpq
      exact Prod.ext hsh hv
    let U : Finset ↥G := (B ×ˢ V).image lift
    have hUcard : U.card = L * V.card := by
      rw [Finset.card_image_of_injective _ hlift_inj, Finset.card_product, hBcard]
    refine ⟨U, (hBne.product hVne).image lift, fun g hgS => ?_⟩
    have hK_ge : g.1.shift.natAbs ≤ K := Finset.le_sup (f := fun x : ↥G => x.1.shift.natAbs) hgS
    -- Bound |(g • U) \ U| by splitting k ∈ B into (g.shift + k ∉ B) and (g.shift + k ∈ B).
    let Bbad : Finset ℤ := B.filter (fun k => g.1.shift + k ∉ B)
    have hBbad_le : Bbad.card ≤ K := by
      let r : ℤ := g.1.shift
      by_cases hr : 0 ≤ r
      · have hsub : Bbad ⊆ Finset.Ico ((L : ℤ) - r) (L : ℤ) := by
          intro k hk
          rw [mem_filter, Finset.mem_Ico, Finset.mem_Ico] at hk
          rw [Finset.mem_Ico]
          omega
        calc
          Bbad.card ≤ (Finset.Ico ((L : ℤ) - r) (L : ℤ)).card := Finset.card_le_card hsub
          _ = r.toNat := by simp [Int.card_Ico]
          _ ≤ K := by omega
      · have hsub : Bbad ⊆ Finset.Ico (0 : ℤ) (-r) := by
          intro k hk
          rw [mem_filter, Finset.mem_Ico, Finset.mem_Ico] at hk
          rw [Finset.mem_Ico]
          omega
        calc
          Bbad.card ≤ (Finset.Ico (0 : ℤ) (-r)).card := Finset.card_le_card hsub
          _ = (-r).toNat := by simp [Int.card_Ico]
          _ ≤ K := by omega
    have hdiff_sub : (U.image (g * ·)) \ U ⊆
        ((Bbad ×ˢ V).image (fun kv => g * lift kv)) ∪
          (B.biUnion (fun k => (((V.image (coc g k * ·)) \ V).image
            (fun w => lift (g.1.shift + k, w))))) := by
      intro y hy
      rw [mem_sdiff] at hy
      obtain ⟨u, huU, rfl⟩ := mem_image.mp hy.1
      obtain ⟨⟨k, v⟩, hkv, rfl⟩ := mem_image.mp huU
      rw [mem_product] at hkv
      rw [mem_union]
      by_cases hshift_in : g.1.shift + k ∈ B
      · right
        rw [mem_biUnion]
        refine ⟨k, hkv.1, mem_image.mpr ⟨coc g k * v, ?_, ?_⟩⟩
        · rw [mem_sdiff]
          refine ⟨mem_image.mpr ⟨v, hkv.2, rfl⟩, ?_⟩
          intro hcvV
          apply hy.2
          have hprod : g * lift (k, v) = lift (g.1.shift + k, coc g k * v) := by
            dsimp only [lift, coc]
            simp only [Subgroup.coe_mul]
            rw [zpow_neg]
            group
          rw [hprod]
          exact mem_image.mpr ⟨(g.1.shift + k, coc g k * v), mem_product.mpr ⟨hshift_in, hcvV⟩, rfl⟩
        · dsimp only [lift, coc]
          simp only [Subgroup.coe_mul]
          rw [zpow_neg]
          group
      · left
        exact mem_image.mpr ⟨(k, v), mem_product.mpr ⟨mem_filter.mpr ⟨hkv.1, hshift_in⟩, hkv.2⟩, rfl⟩
    have hcard_le : ((U.image (g * ·)) \ U).card ≤
        Bbad.card * V.card + ∑ k ∈ B, ((V.image (coc g k * ·)) \ V).card := by
      calc
        ((U.image (g * ·)) \ U).card
            ≤ (((Bbad ×ˢ V).image (fun kv => g * lift kv)) ∪
                (B.biUnion (fun k => (((V.image (coc g k * ·)) \ V).image
                  (fun w => lift (g.1.shift + k, w)))))).card := Finset.card_le_card hdiff_sub
        _ ≤ ((Bbad ×ˢ V).image (fun kv => g * lift kv)).card +
              (B.biUnion (fun k => (((V.image (coc g k * ·)) \ V).image
                (fun w => lift (g.1.shift + k, w))))).card := Finset.card_union_le _ _
        _ ≤ (Bbad ×ˢ V).card +
              ∑ k ∈ B, (((V.image (coc g k * ·)) \ V).image
                (fun w => lift (g.1.shift + k, w))).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_biUnion_le
        _ ≤ Bbad.card * V.card + ∑ k ∈ B, ((V.image (coc g k * ·)) \ V).card := by
            rw [Finset.card_product]
            exact Nat.add_le_add_left (Finset.sum_le_sum fun k _ => Finset.card_image_le) _
    have hsum_V : ∑ k ∈ B, (((V.image (coc g k * ·)) \ V).card : ℝ) ≤
        (L : ℝ) * ((ε / 2) * (V.card : ℝ)) := by
      have h1 : ∀ k ∈ B, (((V.image (coc g k * ·)) \ V).card : ℝ) ≤ (ε / 2) * (V.card : ℝ) := by
        intro k hk
        have hcocD : coc g k ∈ D := mem_image.mpr ⟨(g, k), mem_product.mpr ⟨hgS, hk⟩, rfl⟩
        convert hVbound (coc g k) hcocD
      have h2 := Finset.sum_le_sum h1
      simpa [Finset.sum_const, hBcard, nsmul_eq_mul] using h2
    have hK_div_L : (K : ℝ) ≤ (ε / 2) * (L : ℝ) := by
      have hceil : 2 * (K : ℝ) / ε ≤ (Nat.ceil (2 * (K : ℝ) / ε) : ℝ) := Nat.le_ceil _
      have hL_ge : 2 * (K : ℝ) / ε ≤ (L : ℝ) := by dsimp only [L]; push_cast; linarith
      have hmul := (div_le_iff₀ hε).mp hL_ge
      linarith
    have hcast : (((U.image (g * ·)) \ U).card : ℝ) ≤
        (Bbad.card : ℝ) * (V.card : ℝ) + ∑ k ∈ B, (((V.image (coc g k * ·)) \ V).card : ℝ) := by
      exact_mod_cast hcard_le
    have hBbad_R : (Bbad.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hBbad_le
    have hUcard_R : (U.card : ℝ) = (L : ℝ) * (V.card : ℝ) := by exact_mod_cast hUcard
    have hgoal : (((U.image (g * ·)) \ U).card : ℝ) ≤ ε * (U.card : ℝ) := by
      rw [hUcard_R]
      have h1 : (Bbad.card : ℝ) * (V.card : ℝ) ≤ ((ε / 2) * (L : ℝ)) * (V.card : ℝ) :=
        mul_le_mul_of_nonneg_right (le_trans hBbad_R hK_div_L) (Nat.cast_nonneg _)
      linarith
    convert hgoal
  · -- 3. ¬ UniformlyAmenable ↥G (embed commutator C at coordinate 0)
    intro hUAG
    have hcomm_in_G : ∀ c ∈ commutator C, (⟨fun z => if z = 0 then c else 1, 0⟩ : Wreath C) ∈ G := by
      intro c hc
      induction hc using Subgroup.closure_induction with
      | mem u hu =>
        obtain ⟨x, _, y, _, rfl⟩ := hu
        rw [commutatorElement_def]
        by_cases hxy : x = y
        · subst hxy
          have h1 : (⟨fun z : ℤ => if z = 0 then x * x * x⁻¹ * x⁻¹ else 1, 0⟩ : Wreath C) = 1 := by
            apply wreath_ext
            · intro z; simp [wreath_one_fn]
            · rfl
          rw [h1]
          exact G.one_mem
        · obtain ⟨i, hi⟩ := he_surj x
          obtain ⟨j, hj⟩ := he_surj y
          have hij : i ≠ j := fun h => hxy (hi ▸ hj ▸ h ▸ rfl)
          let ai : Wreath C := t ^ (-((2 : ℤ) ^ i)) * a * (t ^ (-((2 : ℤ) ^ i)))⁻¹
          let aj : Wreath C := t ^ (-((2 : ℤ) ^ j)) * a * (t ^ (-((2 : ℤ) ^ j)))⁻¹
          have haiG : ai ∈ G :=
            G.mul_mem (G.mul_mem (G.zpow_mem htG _) haG) (G.inv_mem (G.zpow_mem htG _))
          have hajG : aj ∈ G :=
            G.mul_mem (G.mul_mem (G.zpow_mem htG _) haG) (G.inv_mem (G.zpow_mem htG _))
          have hai_eq : ai = ⟨fun z => sparseFn e (z + (2 : ℤ) ^ i), 0⟩ := by
            dsimp only [ai, t, a]
            rw [shiftElem_zpow, conj_base]
            apply wreath_ext
            · intro z; simp [sub_neg_eq_add]
            · rfl
          have haj_eq : aj = ⟨fun z => sparseFn e (z + (2 : ℤ) ^ j), 0⟩ := by
            dsimp only [aj, t, a]
            rw [shiftElem_zpow, conj_base]
            apply wreath_ext
            · intro z; simp [sub_neg_eq_add]
            · rfl
          have hcomm_eq : ai * aj * ai⁻¹ * aj⁻¹ =
              (⟨fun z => if z = 0 then x * y * x⁻¹ * y⁻¹ else 1, 0⟩ : Wreath C) := by
            rw [hai_eq, haj_eq]
            apply wreath_ext
            · intro z
              simp only [wreath_mul_fn, wreath_mul_shift, wreath_inv_fn, wreath_inv_shift,
                add_zero, neg_zero, sub_zero]
              by_cases hz : z = 0
              · subst hz
                simp only [zero_add, ite_true, sparseFn_pow2, hi, hj]
              · rw [if_neg hz]
                by_cases h1 : ∀ k : ℕ, z + (2 : ℤ) ^ i ≠ (2 : ℤ) ^ k
                · rw [sparseFn_eq_one_of_ne e h1]; group
                · by_cases h2 : ∀ l : ℕ, z + (2 : ℤ) ^ j ≠ (2 : ℤ) ^ l
                  · rw [sparseFn_eq_one_of_ne e h2]; group
                  · exfalso
                    push Not at h1 h2
                    obtain ⟨k, hk⟩ := h1
                    obtain ⟨l, hl⟩ := h2
                    have heqZ : (2 : ℤ) ^ k + (2 : ℤ) ^ j = (2 : ℤ) ^ l + (2 : ℤ) ^ i := by omega
                    have heqN : 2 ^ k + 2 ^ j = 2 ^ l + 2 ^ i := by exact_mod_cast heqZ
                    have ⟨hki, _⟩ := two_pow_add_eq heqN (Ne.symm hij)
                    subst hki
                    omega
            · simp [wreath_mul_shift, wreath_inv_shift]
          rw [← hcomm_eq]
          exact G.mul_mem (G.mul_mem (G.mul_mem haiG hajG) (G.inv_mem haiG)) (G.inv_mem hajG)
      | one =>
        have h1 : (⟨fun z : ℤ => if z = 0 then (1 : C) else 1, 0⟩ : Wreath C) = 1 := by
          apply wreath_ext
          · intro z; simp [wreath_one_fn]
          · rfl
        rw [h1]
        exact G.one_mem
      | mul x y _ _ ihx ihy =>
        have hm : (⟨fun z : ℤ => if z = 0 then x * y else 1, 0⟩ : Wreath C) =
            ⟨fun z : ℤ => if z = 0 then x else 1, 0⟩ * ⟨fun z : ℤ => if z = 0 then y else 1, 0⟩ := by
          apply wreath_ext
          · intro z; simp only [wreath_mul_fn, sub_zero]; split_ifs <;> simp
          · simp [wreath_mul_shift]
        rw [hm]
        exact G.mul_mem ihx ihy
      | inv x _ ihx =>
        have hi : (⟨fun z : ℤ => if z = 0 then x⁻¹ else 1, 0⟩ : Wreath C) =
            (⟨fun z : ℤ => if z = 0 then x else 1, 0⟩ : Wreath C)⁻¹ := by
          apply wreath_ext
          · intro z; simp only [wreath_inv_fn, add_zero]; split_ifs <;> simp
          · simp [wreath_inv_shift]
        rw [hi]
        exact G.inv_mem ihx
    let ι : ↥(commutator C) →* ↥G :=
      { toFun := fun c => ⟨⟨fun z => if z = 0 then c.1 else 1, 0⟩, hcomm_in_G c.1 c.2⟩
        map_one' := by
          apply Subtype.ext; apply wreath_ext
          · intro z; simp [wreath_one_fn]
          · rfl
        map_mul' := fun x y => by
          apply Subtype.ext; apply wreath_ext
          · intro z; simp only [Subgroup.coe_mul, wreath_mul_fn, sub_zero]; split_ifs <;> simp
          · simp [wreath_mul_shift] }
    have hι_inj : Function.Injective ι := by
      intro x y h
      apply Subtype.ext
      have h0 := congrArg (fun g : ↥G => g.1.fn 0) h
      dsimp only [ι] at h0
      simpa using h0
    exact hnotUA_comm (uniformlyAmenable_of_injective ι hι_inj hUAG)
  · -- 4. SatisfiesLaw ↥G
    exact satisfiesLaw_subgroup G (satisfiesLaw_wreath hLawC)

end OMA.P_mo_359491_R1_H3

theorem OMA.solution : OMA.R_mo_359491_R1.H3 := OMA.P_mo_359491_R1_H3.main

