import OMAStatements.S_mo_376229

namespace OMA.S_mo_376229

section
variable {l : ℕ} (S : EllSystem l)

theorem finite_lift (n : ℕ) : ∀ x : S.M n, ∃ X : ∀ m, S.M m, X n = x ∧
    ∀ m < n, S.π m (X (m + 1)) = X m := by
  induction n with
  | zero => exact fun x => ⟨Function.update 0 0 x, by simp, fun m hm => absurd hm (by omega)⟩
  | succ n ih =>
    intro x
    obtain ⟨X, h1, h2⟩ := ih (S.π n x)
    refine ⟨Function.update X (n + 1) x, by simp, fun m hm => ?_⟩
    rw [Function.update_of_ne (by omega : m ≠ n + 1)]
    rcases Nat.lt_or_ge m n with h | h
    · rw [Function.update_of_ne (by omega : m + 1 ≠ n + 1)]; exact h2 m h
    · obtain rfl : m = n := by omega
      rw [Function.update_self, h1]

theorem lim_surj (n : ℕ) (x : S.M n) : ∃ X : S.lim, X.1 n = x := by
  classical
  obtain ⟨X, h1, h2⟩ := finite_lift S n x
  let Y : ∀ m, S.M m := fun m => Nat.rec (X 0)
    (fun m ih => if m + 1 ≤ n then X (m + 1) else Function.surjInv (S.surj m) ih) m
  have hs : ∀ m, Y (m + 1) = if m + 1 ≤ n then X (m + 1) else
    Function.surjInv (S.surj m) (Y m) := fun m => rfl
  have hY : ∀ m ≤ n, Y m = X m := by
    intro m hm
    cases m with
    | zero => rfl
    | succ m => rw [hs, if_pos hm]
  refine ⟨⟨Y, fun m => ?_⟩, by rw [← h1]; exact hY n le_rfl⟩
  by_cases h : m + 1 ≤ n
  · rw [hs, if_pos h, h2 m (by omega), hY m (by omega)]
  · rw [hs, if_neg h]; exact Function.surjInv_eq (S.surj m) _

theorem lower {x y : S.lim} {n m : ℕ} (hmn : m ≤ n) (h : x.1 n = y.1 n) : x.1 m = y.1 m := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n hn ih => exact ih (by rw [← x.2 n, ← y.2 n, h])

theorem smul_val (a : ℕ) (x : S.lim) (n : ℕ) : (a • x).1 n = a • x.1 n := rfl

theorem up_ker (x : S.lim) (n : ℕ) (h : x.1 n = 0) (N : ℕ) (hN : n ≤ N) :
    ∃ y, x.1 N = l ^ n • y := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨0, by rw [h, smul_zero]⟩
  | succ N hN ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨z, rfl⟩ := S.surj N y
    have : S.π N (x.1 (N + 1) - l ^ n • z) = 0 := by
      rw [map_sub, map_nsmul, x.2 N, hy, sub_self]
    obtain ⟨w, hw⟩ := S.ker N _ this
    refine ⟨z + l ^ (N - n) • w, ?_⟩
    rw [smul_add, smul_smul, ← pow_add, Nat.add_sub_cancel' hN, ← hw]; abel

theorem torsion_free (x : S.lim) (h : l • x = 0) : x = 0 := by
  apply Subtype.ext
  funext m
  have : l • x.1 (m + 1) = 0 := congrFun (congrArg Subtype.val h) (m + 1)
  obtain ⟨y, hy⟩ := S.flat m _ this
  rw [← x.2 m, hy, map_nsmul, S.killed]; rfl

theorem torsion_free_pow (n : ℕ) (x : S.lim) (h : l ^ n • x = 0) : x = 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih => exact ih (torsion_free S _ (by rw [smul_smul, ← pow_succ']; exact h))

/-- An element of the limit killed by l^n at level m + n is zero at level m. -/
theorem flat_pow (n m : ℕ) : ∀ x : S.lim, l ^ n • x.1 (m + n) = 0 → x.1 m = 0 := by
  induction n with
  | zero => intro x h; simpa using h
  | succ n ih =>
    intro x h
    have h1 : l • (l ^ n • x.1 (m + n + 1)) = 0 := by rw [smul_smul, ← pow_succ']; exact h
    obtain ⟨y, hy⟩ := S.flat (m + n) _ h1
    refine ih x ?_
    rw [← x.2 (m + n), ← map_nsmul, hy, map_nsmul, S.killed]

theorem lim_ker (n : ℕ) (x : S.lim) : x.1 n = 0 ↔ ∃ y : S.lim, x = l ^ n • y := by
  constructor
  · intro h
    have h1 : ∀ m, ∃ Z : S.lim, x.1 (m + n) = l ^ n • Z.1 (m + n) := by
      intro m
      obtain ⟨y, hy⟩ := up_ker S x n h (m + n) (by omega)
      obtain ⟨Z, rfl⟩ := lim_surj S _ y
      exact ⟨Z, hy⟩
    choose Z hZ using h1
    refine ⟨⟨fun m => (Z m).1 m, fun m => ?_⟩, ?_⟩
    · rw [(Z (m + 1)).2 m, ← sub_eq_zero]
      refine flat_pow S n m (Z (m + 1) - Z m) ?_
      have h2 : x.1 (m + n) = (l ^ n • Z (m + 1)).1 (m + n) :=
        lower S (n := m + 1 + n) (by omega) (hZ (m + 1))
      change l ^ n • ((Z (m + 1)).1 (m + n) - (Z m).1 (m + n)) = 0
      rw [smul_sub, ← hZ m, h2, smul_val, sub_self]
    · apply Subtype.ext
      funext m
      exact lower S (y := l ^ n • Z m) (n := m + n) (by omega) (hZ m)
  · rintro ⟨y, rfl⟩
    exact S.killed n _

theorem mem_pow (n : ℕ) (x : S.lim) :
    x ∈ (Ideal.span {(l : ℤ)} ^ n • ⊤ : Submodule ℤ S.lim) ↔ x.1 n = 0 := by
  rw [lim_ker, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, -, rfl⟩
    exact ⟨y, by rw [← Nat.cast_pow, natCast_zsmul]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, trivial, by rw [← Nat.cast_pow, natCast_zsmul]⟩

/-- The limit of a Cauchy sequence. -/
theorem cauchy (f : ℕ → S.lim) (hf : ∀ n, (f (n + 1)).1 n = (f n).1 n) :
    ∃ L : S.lim, ∀ n, L.1 n = (f n).1 n :=
  ⟨⟨fun n => (f n).1 n, fun n => by rw [(f (n + 1)).2 n, hf n]⟩, fun _ => rfl⟩

theorem complete : IsAdicComplete (Ideal.span {(l : ℤ)}) S.lim := by
  have hH : IsHausdorff (Ideal.span {(l : ℤ)}) S.lim := by
    refine ⟨fun x hx => ?_⟩
    apply Subtype.ext
    funext n
    have := hx n
    rw [SModEq.zero, mem_pow] at this
    exact this
  have hP : IsPrecomplete (Ideal.span {(l : ℤ)}) S.lim := by
    refine ⟨fun f hf => ?_⟩
    have h1 : ∀ n, (f (n + 1)).1 n = (f n).1 n := by
      intro n
      have := hf (Nat.le_succ n)
      rw [SModEq.sub_mem, mem_pow] at this
      exact (sub_eq_zero.1 this).symm
    obtain ⟨L, hL⟩ := cauchy S f h1
    refine ⟨L, fun n => ?_⟩
    rw [SModEq.sub_mem, mem_pow]
    exact sub_eq_zero.2 (hL n).symm
  exact { toIsHausdorff := hH, toIsPrecomplete := hP }
end

section
variable {l : ℕ} (C : EllComplex l)

/-- The differential on limits. -/
def D (i : ℤ) : (C.K i).lim →+ (C.K (i + 1)).lim where
  toFun x := ⟨fun n => C.d i n (x.1 n), fun n => by rw [C.comm, x.2 n]⟩
  map_zero' := Subtype.ext (funext fun n => map_zero _)
  map_add' x y := Subtype.ext (funext fun n => map_add _ _ _)

theorem D_val (i : ℤ) (x : (C.K i).lim) (n : ℕ) : (D C i x).1 n = C.d i n (x.1 n) := rfl

theorem D_sq (i : ℤ) (x : (C.K i).lim) : D C (i + 1) (D C i x) = 0 :=
  Subtype.ext (funext fun n => C.sq i n _)

theorem limExact_iff : C.LimExact ↔ ∀ i x, D C (i + 1) x = 0 → ∃ y, D C i y = x := by
  constructor
  · intro h i x hx
    obtain ⟨y, hy, e⟩ := h i x.1 x.2 fun n => congrFun (congrArg Subtype.val hx) n
    exact ⟨⟨y, hy⟩, Subtype.ext (funext e)⟩
  · intro h i x hx e
    obtain ⟨y, hy⟩ := h i ⟨x, hx⟩ (Subtype.ext (funext e))
    exact ⟨y.1, y.2, fun n => congrFun (congrArg Subtype.val hy) n⟩

theorem to_level (h : C.LimExact) (n : ℕ) : C.ExactAtLevel n := by
  rw [limExact_iff] at h
  intro i x hx
  obtain ⟨X, rfl⟩ := lim_surj _ n x
  obtain ⟨Y, hY⟩ := (lim_ker _ n (D C (i + 1) X)).1 hx
  have h1 : D C (i + 1 + 1) Y = 0 := by
    refine torsion_free_pow _ n _ ?_
    rw [← map_nsmul, ← hY, D_sq]
  obtain ⟨W, hW⟩ := h (i + 1) Y h1
  obtain ⟨V, hV⟩ := h i (X - l ^ n • W) (by rw [map_sub, map_nsmul, hW, hY, sub_self])
  refine ⟨V.1 n, ?_⟩
  rw [← D_val, hV]
  change X.1 n - l ^ n • W.1 n = X.1 n
  rw [(C.K (i + 1)).killed, sub_zero]

theorem from_one (h : C.ExactAtLevel 1) : C.LimExact := by
  rw [limExact_iff]
  intro i x hx
  have step : ∀ x : {x // D C (i + 1) x = 0}, ∃ (y : (C.K i).lim) (x' : {x // D C (i + 1) x = 0}),
      x.1 = D C i y + l • x'.1 := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := h i (x.1 1) (congrFun (congrArg Subtype.val hx) 1)
    obtain ⟨Y, rfl⟩ := lim_surj _ 1 y
    obtain ⟨x', hx'⟩ := (lim_ker _ 1 (x - D C i Y)).1 (by
      change x.1 1 - C.d i 1 (Y.1 1) = 0
      rw [hy, sub_self])
    rw [pow_one] at hx'
    refine ⟨Y, ⟨x', torsion_free _ _ ?_⟩, ?_⟩
    · rw [← map_nsmul, ← hx', map_sub, hx, D_sq, sub_zero]
    · change x = _ + l • x'
      rw [← hx']; abel
  choose y x' hxy using step
  let X : ℕ → {x // D C (i + 1) x = 0} := fun n => Nat.rec ⟨x, hx⟩ (fun _ z => x' z) n
  have hX : ∀ n, X (n + 1) = x' (X n) := fun n => rfl
  let P : ℕ → (C.K i).lim := fun n => ∑ j ∈ Finset.range n, l ^ j • y (X j)
  have hP : ∀ n, x = D C i (P n) + l ^ n • (X n).1 := by
    intro n
    induction n with
    | zero =>
      change x = D C i (∑ j ∈ Finset.range 0, l ^ j • y (X j)) + l ^ 0 • x
      simp
    | succ n ih =>
      have e : P (n + 1) = P n + l ^ n • y (X n) := Finset.sum_range_succ _ _
      rw [e, map_add, map_nsmul, hX, pow_succ, mul_smul, add_assoc, ← smul_add, ← hxy]
      exact ih
  obtain ⟨L, hL⟩ := cauchy _ P (fun n => by
    have e : P (n + 1) = P n + l ^ n • y (X n) := Finset.sum_range_succ _ _
    rw [e]
    change (P n).1 n + l ^ n • (y (X n)).1 n = _
    rw [(C.K i).killed, add_zero])
  refine ⟨L, Subtype.ext (funext fun n => ?_)⟩
  rw [D_val, hL, ← D_val]
  conv_rhs => rw [hP n]
  change _ = (D C i (P n)).1 n + l ^ n • (X n).1.1 n
  rw [(C.K (i + 1)).killed, add_zero]
end

section
variable (l : ℕ)

theorem zmod_ker (n : ℕ) (x : ZMod (l ^ (n + 1)))
    (h : ZMod.castHom (pow_dvd_pow l n.le_succ) (ZMod (l ^ n)) x = 0) : ∃ y, x = l ^ n • y := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨b, rfl⟩ := h
  exact ⟨b, by push_cast; rw [nsmul_eq_mul]; push_cast; rfl⟩

variable [NeZero l]

theorem zmod_flat (n : ℕ) (x : ZMod (l ^ (n + 1))) (h : l • x = 0) : ∃ y, x = l ^ n • y := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  have h1 : ((l * a : ℤ) : ZMod (l ^ (n + 1))) = 0 := by
    push_cast; rw [← nsmul_eq_mul]; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  have h2 : ((l ^ n : ℕ) : ℤ) ∣ a := by
    push_cast at h1 ⊢
    rw [pow_succ'] at h1
    exact Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast NeZero.ne l) h1
  obtain ⟨b, rfl⟩ := h2
  exact ⟨b, by push_cast; rw [nsmul_eq_mul]; push_cast; rfl⟩

/-- The tower of squares of Z/l^n. -/
def sys : EllSystem l where
  M n := ZMod (l ^ n) × ZMod (l ^ n)
  π n := (ZMod.castHom (pow_dvd_pow l n.le_succ) (ZMod (l ^ n))).toAddMonoidHom.prodMap
    (ZMod.castHom (pow_dvd_pow l n.le_succ) (ZMod (l ^ n))).toAddMonoidHom
  surj n := by
    have := ZMod.castHom_surjective (pow_dvd_pow l n.le_succ)
    rintro ⟨a, b⟩
    obtain ⟨a', ha⟩ := this a
    obtain ⟨b', hb⟩ := this b
    exact ⟨(a', b'), Prod.ext ha hb⟩
  ker n x h := by
    obtain ⟨a, ha⟩ := zmod_ker l n x.1 (congrArg Prod.fst h)
    obtain ⟨b, hb⟩ := zmod_ker l n x.2 (congrArg Prod.snd h)
    exact ⟨(a, b), Prod.ext ha hb⟩
  killed n x := by
    have h : ∀ a : ZMod (l ^ n), l ^ n • a = 0 := fun a => by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    exact Prod.ext (h x.1) (h x.2)
  flat n x h := by
    obtain ⟨a, ha⟩ := zmod_flat l n x.1 (congrArg Prod.fst h)
    obtain ⟨b, hb⟩ := zmod_flat l n x.2 (congrArg Prod.snd h)
    exact ⟨(a, b), Prod.ext ha hb⟩

/-- The complex with differential (a, b) to (l b, 0). -/
def cpx : EllComplex l where
  K _ := sys l
  d _ n := (AddMonoidHom.inl (ZMod (l ^ n)) (ZMod (l ^ n))).comp
    ((nsmulAddMonoidHom l).comp (AddMonoidHom.snd (ZMod (l ^ n)) (ZMod (l ^ n))))
  comm _ n x := Prod.ext (map_nsmul (ZMod.castHom (pow_dvd_pow l n.le_succ) (ZMod (l ^ n))) l x.2)
    (map_zero (ZMod.castHom (pow_dvd_pow l n.le_succ) (ZMod (l ^ n))))
  sq _ n x := Prod.ext (smul_zero l) rfl

theorem cpx_rational : (cpx l).LimExactRational := by
  intro i x hx h
  have h0 : ∀ n, (x n).2 = 0 := by
    intro n
    have h1 : l • (x (n + 1)).2 = 0 := congrArg Prod.fst (h (n + 1))
    obtain ⟨y, hy⟩ := zmod_flat l n _ h1
    have h2 : ZMod.castHom (pow_dvd_pow l n.le_succ) (ZMod (l ^ n)) (x (n + 1)).2 = (x n).2 :=
      congrArg Prod.snd (hx n)
    rw [← h2, hy, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  refine ⟨1, fun n => (0, (x n).1), fun n => ?_, fun n => ?_⟩
  · exact Prod.ext (map_zero (ZMod.castHom (pow_dvd_pow l n.le_succ) (ZMod (l ^ n))))
      (congrArg Prod.fst (hx n))
  · rw [pow_one]
    refine Prod.ext rfl ?_
    change (0 : ZMod (l ^ n)) = l • (x n).2
    rw [h0, smul_zero]

theorem cpx_not (hl : l.Prime) : ¬ (cpx l).ExactAtLevel 1 := by
  intro h
  have hz : ∀ b : ZMod (l ^ 1), l • b = 0 := by
    intro b
    have : ((l ^ 1 : ℕ) : ZMod (l ^ 1)) = 0 := ZMod.natCast_self _
    rw [Nat.cast_pow] at this
    replace this := (pow_one (l : ZMod (l ^ 1))).symm.trans this
    rw [nsmul_eq_mul, this, zero_mul]
  obtain ⟨y, hy⟩ := h 0 ((1, 0) : ZMod (l ^ 1) × ZMod (l ^ 1))
    (Prod.ext (smul_zero l) rfl)
  have h1 : l • y.2 = (1 : ZMod (l ^ 1)) := congrArg Prod.fst hy
  have h2 : (0 : ZMod (l ^ 1)) = 1 := (hz y.2).symm.trans h1
  have : Fact (1 < l ^ 1) := ⟨by rw [pow_one]; exact hl.one_lt⟩
  exact zero_ne_one h2
end
end OMA.S_mo_376229

open OMA.S_mo_376229 in
theorem OMA.solution : type_of% @OMA.S_mo_376229.main := by
  intro l hl
  have : NeZero l := ⟨hl.ne_zero⟩
  refine ⟨fun S => ⟨torsion_free S, complete S, fun n => ⟨lim_surj S n, lim_ker S n⟩⟩,
    fun C => ⟨⟨fun h => to_level C h 1, from_one C⟩, ⟨to_level C, fun h => from_one C (h 1)⟩⟩,
    cpx l, cpx_rational l, cpx_not l hl⟩
