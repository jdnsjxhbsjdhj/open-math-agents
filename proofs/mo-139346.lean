import OMAStatements.S_mo_139346
open OMA.S_mo_139346 Finset
namespace OMA_Helpers
noncomputable section

variable {R : RootPairing} (i j : Fin R.r) (f g : WeightRing R.r)

lemma ex {r} (x y : Fin r → ℤ) : expWt (x+y) = expWt x * expWt y := by
  simp [expWt, AddMonoidAlgebra.single_mul_single]

lemma re (x : Fin R.r → ℤ) : reflOp R i (expWt x) = expWt (reflWt R i x) := by
  simp [reflOp, expWt, reflAddHom]

lemma db (x : Fin R.r → ℤ) : demazureOp R i (expWt x) = demazureBasis R i x := by
  simp [expWt, demazureOp]

lemma ps (u v : Fin R.r → ℤ) : R.pair i (u-v) = R.pair i u - R.pair i v := by
  rw [sub_eq_add_neg, R.h_pair_add, ← neg_one_smul ℤ v, R.h_pair_smul]
  ring

abbrev q (i : Fin R.r) := expWt (-R.α i)

lemma shift (x : Fin R.r → ℤ) : q i * expWt x = expWt (x - R.α i) := by
  unfold q
  rw [← ex]
  congr 1
  abel

lemma ne {r} (x : Fin r → ℤ) (h : x ≠ 0) : 1 - expWt x ≠ 0 := by
  intro e
  have t := congrArg (fun z : WeightRing r => z.coeff x) (sub_eq_zero.mp e)
  simp [expWt, AddMonoidAlgebra.one_def, h] at t

lemma nq : 1 - q i ≠ 0 := ne _ (neg_ne_zero.mpr (R.h_α_ne i))

lemma basis (x : Fin R.r → ℤ) :
    (1-q i) * demazureBasis R i x = expWt x - q i * expWt (reflWt R i x) := by
  rw [shift]
  unfold demazureBasis reflWt
  simp only
  split_ifs with h k
  · rw [mul_sum]
    have t := sum_range_sub' (fun n : ℕ => expWt (x - (n : ℤ) • R.α i))
      ((R.pair i x).toNat + 1)
    simp only [Nat.cast_zero, zero_smul, sub_zero, Nat.cast_add, Nat.cast_one,
      Int.toNat_of_nonneg h, add_smul, one_smul, ← sub_sub] at t
    simpa only [sub_mul, one_mul, shift] using t
  · simp [k]
  · rw [mul_neg, mul_sum]
    have t := sum_range_sub (fun n : ℕ => expWt (x + (n : ℤ) • R.α i))
      (-R.pair i x - 1).toNat
    simp only [Nat.cast_zero, zero_smul, add_zero, Nat.cast_add, Nat.cast_one,
      Int.toNat_of_nonneg (show 0 ≤ -R.pair i x - 1 by omega), add_smul, one_smul,
      sub_smul, neg_smul, ← add_assoc, ← add_sub_assoc, ← sub_eq_add_neg] at t
    rw [neg_eq_iff_eq_neg, neg_sub]
    simpa only [sub_mul, one_mul, shift, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
      ← add_assoc, add_sub_cancel_right] using t

lemma key : (1-q i) * demazureOp R i f = f - q i * reflOp R i f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, mul_add, hf, hg, mul_add]; abel
  | single x c =>
    rw [show AddMonoidAlgebra.single x c = c • expWt x by simp [expWt],
      map_zsmul, map_zsmul, db, re, mul_smul_comm, basis, smul_sub, mul_smul_comm]

lemma twice : reflOp R i (reflOp R i f) = f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single x c =>
    rw [show AddMonoidAlgebra.single x c = c • expWt x by simp [expWt],
      map_zsmul, map_zsmul, re, re]
    simp only [reflWt, ps, R.h_pair_smul, R.h_pair_self]
    rw [show R.pair i x - R.pair i x * 2 = -R.pair i x by ring, neg_smul]
    abel_nf

lemma inv : reflOp R i (demazureOp R i f) = demazureOp R i f := by
  have t := congrArg (reflOp R i) (key i f)
  simp only [map_mul, map_sub, map_one, twice] at t
  have u : q i * reflOp R i (q i) = 1 := by
    unfold q
    rw [re, ← ex]
    have h : R.pair i (-R.α i) = -2 := by
      rw [← neg_one_smul ℤ (R.α i), R.h_pair_smul, R.h_pair_self]
      decide
    rw [reflWt, h, neg_smul, two_smul, show -R.α i + (-R.α i - -(R.α i + R.α i)) = 0 by abel]
    rfl
  apply mul_left_cancel₀ (nq i)
  rw [key]
  linear_combination -q i * t + (f - reflOp R i (demazureOp R i f)) * u

lemma idem : demazureOp R i (demazureOp R i f) = demazureOp R i f := by
  apply mul_left_cancel₀ (nq i)
  rw [key, inv, sub_mul, one_mul]

lemma proj (h : reflOp R i f = f) : demazureOp R i (f*g) = f * demazureOp R i g := by
  apply mul_left_cancel₀ (nq i)
  rw [key, map_mul, h, mul_left_comm (1-q i) f, key]
  ring

lemma cross (n : ℤ) (h : R.pair i (R.α j) = n) :
    reflOp R i (q j) = expWt (-R.α j + n • R.α i) := by
  unfold q
  rw [re, reflWt, show R.pair i (-R.α j) = -n by
    rw [← neg_one_smul ℤ (R.α j), R.h_pair_smul, h, neg_one_mul], neg_smul, sub_neg_eq_add]

lemma commR (h : R.pair j (R.α i) = 0) (k : R.pair i (R.α j) = 0) :
    reflOp R i (reflOp R j f) = reflOp R j (reflOp R i f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single x c =>
    rw [show AddMonoidAlgebra.single x c = c • expWt x by simp [expWt]]
    simp only [map_zsmul, re, reflWt, ps, R.h_pair_smul, h, k, mul_zero, sub_zero]
    rw [sub_right_comm]

lemma braidR (h : R.pair j (R.α i) = -1) (k : R.pair i (R.α j) = -1) :
    reflOp R i (reflOp R j (reflOp R i f)) = reflOp R j (reflOp R i (reflOp R j f)) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single x c =>
    rw [show AddMonoidAlgebra.single x c = c • expWt x by simp [expWt]]
    simp only [map_zsmul, re, reflWt, ps, R.h_pair_smul, R.h_pair_self, h, k]
    congr 2
    module

lemma commD (h : R.pair j (R.α i) = 0) (k : R.pair i (R.α j) = 0) :
    demazureOp R i (demazureOp R j f) = demazureOp R j (demazureOp R i f) := by
  have t := congrArg (reflOp R i) (key j f)
  have u := congrArg (reflOp R j) (key i f)
  have x : reflOp R i (q j) = q j := by rw [cross i j 0 k, zero_smul, add_zero]
  have y : reflOp R j (q i) = q i := by rw [cross j i 0 h, zero_smul, add_zero]
  simp only [map_mul, map_sub, map_one, x, y, commR i j f h k] at t u
  apply mul_left_cancel₀ (nq i)
  apply mul_left_cancel₀ (nq j)
  rw [key, mul_left_comm (1-q j) (1-q i), key, mul_sub, key,
    mul_left_comm (1-q j) (q i), t, mul_sub (1-q i), key,
    mul_left_comm (1-q i) (q j), u]
  ring

lemma cq (k : R.pair i (R.α j) = -1) : reflOp R i (q j) = q i * q j := by
  rw [cross i j _ k, neg_one_smul, add_comm, ex]

lemma weyl (h : R.pair j (R.α i) = -1) (k : R.pair i (R.α j) = -1) :
    (1-q i)*(1-q j)*(1-q i*q j)*demazureOp R i (demazureOp R j (demazureOp R i f)) =
      weylSumA2 R i j f := by
  have t := congrArg (reflOp R j) (key i f)
  simp only [map_mul, map_sub, map_one, cq j i h, mul_comm (q j) (q i)] at t
  have u := congrArg (reflOp R i) t
  have z : reflOp R i (q i*q j) = q j := by rw [← cq i j k, twice]
  rw [map_mul, map_sub, map_one, z, map_sub, map_mul, z] at u
  have v := congrArg (reflOp R i) (key j (demazureOp R i f))
  simp only [map_mul, map_sub, map_one, cq i j k, inv] at v
  change _ = f - q i * reflOp R i f - q j * reflOp R j f +
    (q i * q i * q j) * reflOp R i (reflOp R j f) +
    (q i * q j * q j) * reflOp R j (reflOp R i f) -
    (q i * q i * q j * q j) * reflOp R i (reflOp R j (reflOp R i f))
  linear_combination (1-q j)*(1-q i*q j)*key i (demazureOp R j (demazureOp R i f)) +
    (1-q i*q j)*key j (demazureOp R i f) - q i*(1-q j)*v +
    key i f - q j*t + q i*q i*q j*u

lemma braid (h : R.pair j (R.α i) = -1) (k : R.pair i (R.α j) = -1) :
    demazureOp R i (demazureOp R j (demazureOp R i f)) =
    demazureOp R j (demazureOp R i (demazureOp R j f)) := by
  have s : 1 - q i * q j ≠ 0 := by
    rw [← cq i j k, ← map_one (reflOp R i), ← map_sub]
    intro e
    have := congrArg (reflOp R i) e
    rw [twice, map_zero] at this
    exact nq j this
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (nq i) (nq j)) s)
  rw [weyl i j f h k, mul_comm (1-q i) (1-q j), mul_comm (q i) (q j), weyl j i f k h]
  unfold weylSumA2
  rw [braidR i j f h k]
  ring

section
variable {B : Type} (C : KashiwaraCrystal R B) (i : Fin R.r)

lemma plus (g : B → Option B) (m n : ℕ) (x : B) :
    iterOpt g (m+n) x = (iterOpt g m x).bind (iterOpt g n) := by
  induction m generalizing x with
  | zero => simp [iterOpt]
  | succ m ih =>
    simp only [Nat.succ_add, iterOpt]
    cases g x <;> simp [ih]

lemma up (x : B) : iterOpt (C.e i) (C.eps i x) x = some (stringHead C i x) := by
  unfold stringHead
  induction hn : C.eps i x generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterOpt]
    cases t : C.e i x with
    | none => have := (C.h_eps_zero i x).mp t; omega
    | some y =>
      have := C.h_eps_f i y x ((C.h_ef i x y).mp t)
      simp only [Option.bind_some]
      rw [ih y (by omega)]
      rfl

lemma head (x : B) :
    C.eps i (stringHead C i x) = 0 ∧
    iterOpt (C.f i) (C.eps i x) (stringHead C i x) = some x := by
  induction hn : C.eps i x generalizing x with
  | zero =>
    simp [stringHead, hn, iterOpt]
  | succ n ih =>
    cases h : C.e i x with
    | none => have := (C.h_eps_zero i x).mp h; omega
    | some y =>
      have t := (C.h_ef i x y).mp h
      have u := C.h_eps_f i y x t
      have v : C.eps i y = n := by omega
      have w : stringHead C i x = stringHead C i y := by
        unfold stringHead
        rw [hn, iterOpt, h, Option.bind_some, ← v, up]
        rfl
      rw [w, plus]
      exact ⟨(ih y v).1, by simp [(ih y v).2, iterOpt, t]⟩

lemma headF {x y : B} (h : C.f i x = some y) :
    stringHead C i y = stringHead C i x := by
  unfold stringHead
  rw [C.h_eps_f i x y h, iterOpt, (C.h_ef i y x).mpr h, Option.bind_some, up]
  rfl

lemma path {x y : B} {n : ℕ} (h : iterOpt (C.f i) n x = some y) :
    stringHead C i y = stringHead C i x ∧ C.eps i y = C.eps i x + n ∧
    C.phi i x = C.phi i y + n ∧ C.wt y = C.wt x - (n : ℤ) • R.α i := by
  induction n generalizing x with
  | zero => simp [iterOpt] at h; subst y; simp
  | succ n ih =>
    rw [iterOpt] at h
    cases t : C.f i x with
    | none => simp [t] at h
    | some z =>
      rw [t] at h
      obtain ⟨a,b,c,d⟩ := ih (x := z) h
      rw [a, headF C i t, b, C.h_eps_f i x z t, C.h_phi_f i x z t, c, d, C.h_wt_f i x z t]
      push_cast
      rw [add_smul, one_smul]
      exact ⟨rfl, by omega, by omega, by abel⟩

lemma existsPath (x : B) (n : ℕ) (h : n ≤ C.phi i x) :
    ∃ y, iterOpt (C.f i) n x = some y := by
  induction n generalizing x with
  | zero => exact ⟨x,rfl⟩
  | succ n ih =>
    rw [iterOpt]
    cases t : C.f i x with
    | none => have := (C.h_phi_zero i x).mp t; omega
    | some z =>
      have := C.h_phi_f i x z t
      exact ih z (by omega)

variable [Fintype B] {S : Finset B}

lemma memD {x : B} : x ∈ demazureSub C i S ↔
    ∃ y ∈ S, ∃ n, iterOpt (C.f i) n y = some x := by simp [demazureSub]

lemma subD (S : Finset B) : S ⊆ demazureSub C i S :=
  fun x hx => (memD C i).mpr ⟨x,hx,0,rfl⟩

lemma idD (S : Finset B) : demazureSub C i (demazureSub C i S) = demazureSub C i S := by
  refine Subset.antisymm ?_ (subD C i _)
  intro x hx
  obtain ⟨y,hy,n,hn⟩ := (memD C i).mp hx
  obtain ⟨z,hz,m,hm⟩ := (memD C i).mp hy
  exact (memD C i).mpr ⟨z,hz,m+n,by rw [plus, hm]; exact hn⟩

variable [DecidableEq B]

lemma memI {x b : B} : x ∈ iString C i b ↔ stringHead C i x = stringHead C i b := by
  simp [iString]

omit [Fintype B] [DecidableEq B] in
lemma fixedH {x : B} (h : C.eps i x = 0) : stringHead C i x = x := by
  simp [stringHead,h,iterOpt]

lemma headMem (h : HasStringProp C i S) {x : B} (hx : x ∈ S) : stringHead C i x ∈ S := by
  have t : x ∈ S ∩ iString C i x := mem_inter.mpr ⟨hx,(memI C i).mpr rfl⟩
  have u : stringHead C i x ∈ iString C i x :=
    (memI C i).mpr (fixedH C i (head C i x).1)
  rcases h x with e|e|e
  · simp [e] at t
  · rw [e, mem_singleton] at t
    exact t ▸ hx
  · exact (mem_inter.mp (show stringHead C i x ∈ S ∩ iString C i x by rw [e]; exact u)).1

lemma sat (h : HasStringProp C i S) (x : B) :
    x ∈ demazureSub C i S ↔ stringHead C i x ∈ S := by
  rw [memD]
  constructor
  · rintro ⟨y,hy,n,hn⟩
    rw [(path C i hn).1]
    exact headMem C i h hy
  · exact fun hx => ⟨_,hx,_,(head C i x).2⟩

lemma strChar (b : B) : crystalChar C (iString C i b) =
    demazureOp R i (expWt (C.wt (stringHead C i b))) := by
  let z := stringHead C i b
  have hz : C.eps i z = 0 := (head C i b).1
  have p : R.pair i (C.wt z) = C.phi i z := by rw [← C.h_pair, hz]; simp
  rw [db]
  change _ = demazureBasis R i (C.wt z)
  simp only [crystalChar, demazureBasis, p, Nat.cast_nonneg, if_true, Int.toNat_natCast]
  have aux (x) (hx : x ∈ iString C i b) :
      iterOpt (C.f i) (C.eps i x) z = some x := by
    have t := (head C i x).2
    rw [(memI C i).mp hx] at t
    exact t
  refine sum_bij (fun x _ => C.eps i x) ?_ ?_ ?_ ?_
  · intro x hx
    have := (path C i (aux x hx)).2.2.1
    rw [mem_range]
    omega
  · intro x hx y hy e
    have t := aux x hx
    rw [e, aux y hy] at t
    exact (Option.some.inj t).symm
  · intro n hn
    rw [mem_range] at hn
    obtain ⟨x,hx⟩ := existsPath C i z n (by omega)
    obtain ⟨a,c,_⟩ := path C i hx
    rw [fixedH C i hz] at a
    exact ⟨x,(memI C i).mpr a, by omega⟩
  · intro x hx
    rw [(path C i (aux x hx)).2.2.2]

lemma fibers (S : Finset B) :
    crystalChar C S = ∑ b ∈ univ.image (stringHead C i), crystalChar C (S ∩ iString C i b) := by
  have t := sum_fiberwise_of_maps_to (s := S) (t := univ.image (stringHead C i))
    (g := stringHead C i) (fun x _ => mem_image_of_mem _ (mem_univ x))
    (fun x => expWt (C.wt x))
  refine t.symm.trans (sum_congr rfl ?_)
  intro b hb
  obtain ⟨x,_,rfl⟩ := mem_image.mp hb
  have e : S.filter (fun y => stringHead C i y = stringHead C i x) =
      S ∩ iString C i (stringHead C i x) := by
    ext y
    rw [mem_inter, mem_filter, memI, fixedH C i (head C i x).1]
  rw [e]
  rfl

lemma whole (h : HasStringProp C i S) (b : B) :
    demazureSub C i S ∩ iString C i b = ∅ ∨
    demazureSub C i S ∩ iString C i b = iString C i b := by
  by_cases t : stringHead C i b ∈ S
  · right
    exact inter_eq_right.mpr fun x hx => (sat C i h x).mpr (by rw [(memI C i).mp hx]; exact t)
  · left
    ext x
    simp only [mem_inter, sat C i h, memI, notMem_empty, iff_false]
    rintro ⟨u,v⟩
    exact t (v ▸ u)

lemma step (h : HasStringProp C i S) :
    crystalChar C (demazureSub C i S) = demazureOp R i (crystalChar C S) := by
  rw [fibers C i, fibers C i S, map_sum]
  refine sum_congr rfl ?_
  intro b _
  by_cases t : stringHead C i b ∈ S
  · have e : demazureSub C i S ∩ iString C i b = iString C i b :=
      inter_eq_right.mpr fun x hx => (sat C i h x).mpr (by rw [(memI C i).mp hx]; exact t)
    rw [e]
    rcases h b with u|u|u
    · have v := mem_inter.mpr ⟨t, (memI C i (b := b)).mpr (fixedH C i (head C i b).1)⟩
      simp [u] at v
    · rw [u, strChar]
      simp [crystalChar]
    · rw [u, strChar, idem]
  · have e (T : Finset B) (ht : T ⊆ demazureSub C i S) :
        T ∩ iString C i b = ∅ := by
      ext x
      simp only [mem_inter, memI, notMem_empty, iff_false]
      rintro ⟨u,v⟩
      exact t (v ▸ (sat C i h x).mp (ht u))
    rw [e _ (Subset.refl _), e S (subD C i S)]
    simp [crystalChar]

lemma chain (w : List (Fin R.r)) (S : Finset B) (h : StringChain C w S) :
    S ⊆ iterDemazureSub C w S ∧
    crystalChar C (iterDemazureSub C w S) = iterDemazureOp R w (crystalChar C S) := by
  induction w generalizing S with
  | nil => exact ⟨Subset.refl _,rfl⟩
  | cons i w ih =>
    rw [StringChain] at h
    obtain ⟨t,u⟩ := ih _ h.2
    rw [iterDemazureSub, iterDemazureOp, ← step C i h.1]
    exact ⟨(subD C i S).trans t,u⟩

lemma criterion (d : ∀ x ∈ S, C.eps i x ≠ 0 → ∀ y, stringHead C i y = stringHead C i x → y ∈ S) :
    HasStringProp C i S := by
  intro b
  by_cases t : ∃ x ∈ S ∩ iString C i b, C.eps i x ≠ 0
  · obtain ⟨x,hx,u⟩ := t
    obtain ⟨v,w⟩ := mem_inter.mp hx
    exact Or.inr (Or.inr (inter_eq_right.mpr fun y hy =>
      d x v u y (((memI C i).mp hy).trans ((memI C i).mp w).symm)))
  by_cases e : S ∩ iString C i b = ∅
  · exact Or.inl e
  right
  left
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr e
  have aux (y) (hy : y ∈ S ∩ iString C i b) : y = stringHead C i b :=
    (fixedH C i (by by_contra v; exact t ⟨y,hy,v⟩)).symm.trans ((memI C i).mp (mem_inter.mp hy).2)
  ext y
  rw [mem_singleton]
  exact ⟨aux y, fun h => (h.symm ▸ (aux x hx ▸ hx : stringHead C i b ∈ S ∩ iString C i b))⟩

lemma highest (x : B) (h : ∀ j, C.e j x = none) : HasStringProp C i {x} := by
  have t := (C.h_eps_zero i x).mp (h i)
  apply criterion
  · simp [t]
end

section
variable {a b : ℕ}

lemma dirs (i : Fin a2RootPairing.r) : i = a2i0 ∨ i = a2i1 := by
  revert i
  decide

lemma coords (t : SL3Tab a b) (i : Fin a2RootPairing.r) :
    (stringHead (sl3Crystal a b) i t).val =
      if i.val = 0 then (0,t.val.2.1,t.val.2.2)
      else (t.val.1+t.val.2.1,0,min t.val.1 t.val.2.2) := by
  obtain ⟨p,h⟩ := head (sl3Crystal a b) i t
  have w := (path (sl3Crystal a b) i h).2.2.2
  generalize stringHead (sl3Crystal a b) i t = u at p w ⊢
  have w₀ := congrFun w a2i0
  have w₁ := congrFun w a2i1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at w₀ w₁
  rcases dirs i with rfl|rfl <;>
    simp [sl3Crystal, a2i0, a2i1, a2RootPairing, Prod.ext_iff] at p w₀ w₁ ⊢ <;> omega

inductive Stage | top | row | col | rc | cr | full
open Stage

def region : Stage → ℕ × ℕ × ℕ → Prop
  | top, t => t = (0,0,0)
  | row, t => t.2.1 = 0 ∧ t.2.2 = 0
  | col, t => t.1 = 0 ∧ t.2.1 = 0
  | rc, t => min t.1 t.2.2 = 0
  | cr, t => t.2.1 = 0
  | full, _ => True

def advance (i : Fin a2RootPairing.r) : Stage → Stage
  | top => if i.val = 0 then row else col
  | row => if i.val = 0 then row else rc
  | col => if i.val = 0 then cr else col
  | rc => if i.val = 0 then full else rc
  | cr => if i.val = 0 then cr else full
  | full => full

def rep (S : Finset (SL3Tab a b)) (s : Stage) := ∀ t, t ∈ S ↔ region s t.val

variable {S : Finset (SL3Tab a b)} {s : Stage}

lemma prop (hs : rep S s) (i : Fin a2RootPairing.r) :
    HasStringProp (sl3Crystal a b) i S := by
  apply criterion
  intro x hx hn y hy
  rw [hs] at hx ⊢
  have e := congrArg Subtype.val hy
  rw [coords, coords] at e
  rcases dirs i with rfl|rfl <;> cases s <;>
    simp [region, a2i0, a2i1, sl3Crystal, Prod.ext_iff] at hx hn e ⊢ <;> omega

lemma move (hs : rep S s) (i : Fin a2RootPairing.r) :
    rep (demazureSub (sl3Crystal a b) i S) (advance i s) := by
  intro t
  rw [sat _ _ (prop hs i), hs, coords]
  rcases dirs i with rfl|rfl <;> cases s <;>
    simp [region, advance, a2i0, a2i1, Prod.ext_iff]
  omega

lemma word (hs : rep S s) (w : List (Fin a2RootPairing.r)) :
    StringChain (sl3Crystal a b) w S ∧
    rep (iterDemazureSub (sl3Crystal a b) w S) (w.foldl (fun u i => advance i u) s) := by
  induction w generalizing S s with
  | nil => exact ⟨trivial,hs⟩
  | cons i w ih =>
    obtain ⟨p,h⟩ := ih (move hs i)
    exact ⟨⟨prop hs i,p⟩,h⟩

lemma start (a b : ℕ) : rep {sl3High a b} top := by
  intro t
  rw [mem_singleton, Subtype.ext_iff]
  rfl

lemma finish (h : rep S full) : S = univ := by
  ext t
  simp [h t, region]

lemma formula (a b : ℕ) (w : List (Fin a2RootPairing.r)) :
    crystalChar (sl3Crystal a b) (iterDemazureSub (sl3Crystal a b) w {sl3High a b}) =
    iterDemazureOp a2RootPairing w (expWt ![(a : ℤ), (b : ℤ)]) := by
  rw [(chain _ _ _ (word (start a b) w).1).2]
  have e : (sl3Crystal a b).wt (sl3High a b) = ![(a : ℤ), (b : ℤ)] := by
    simp [sl3High, sl3Crystal]
    rfl
  simp [crystalChar, e]
end

abbrev z : Fin sl2RootPairing.r := ⟨0, by decide⟩

lemma sl2bad : ¬ HasStringProp sl2Crystal2 z ({1} : Finset (Fin 3)) := by
  intro h
  have t := headMem sl2Crystal2 z h (mem_singleton_self _)
  revert t
  decide

lemma sl2fail : crystalChar sl2Crystal2 (demazureSub sl2Crystal2 z {1}) ≠
    demazureOp sl2RootPairing z (crystalChar sl2Crystal2 {1}) := by
  have e : demazureSub sl2Crystal2 z {1} = {1,2} := by
    ext x
    rw [memD]
    simp only [mem_singleton, exists_eq_left, mem_insert]
    fin_cases x
    · constructor
      · rintro ⟨n,hn⟩
        have t := (path sl2Crystal2 z hn).2.1
        change 0 = 1+n at t
        omega
      · intro t; exact False.elim ((by decide : ¬ ((0 : Fin 3) = 1 ∨ (0 : Fin 3) = 2)) t)
    · exact iff_of_true ⟨0,rfl⟩ (Or.inl rfl)
    · exact iff_of_true ⟨1,rfl⟩ (Or.inr rfl)
  have d : demazureOp sl2RootPairing z (expWt (sl2Crystal2.wt 1)) =
      expWt (sl2Crystal2.wt 1) := by
    rw [db, demazureBasis]
    simp [show sl2RootPairing.pair z (sl2Crystal2.wt 1) = 0 by rfl]
  rw [e]
  simp only [crystalChar, sum_insert (show (1 : Fin 3) ∉ ({2} : Finset _) by decide),
    sum_singleton, d]
  simp [expWt]
end
end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_139346.main := by
  refine ⟨fun R i f g => ⟨key i f, inv i f, idem i f, proj i f g⟩, ?_, ?_,
    ⟨sl2bad,sl2fail⟩, ?_⟩
  · intro R i j f
    refine ⟨commD i j f, fun h k => ⟨?_, braid i j f h k⟩⟩
    rw [sub_eq_add_neg (-R.α i) (R.α j), ex]
    exact weyl i j f h k
  · intro R B inst dec C
    exact ⟨fun i S => ⟨subD C i S,idD C i S⟩,
      fun i S h => ⟨whole C i h,step C i h⟩, fun x h i => highest C i x h, chain C⟩
  · intro a b
    have e : iterDemazureSub (sl3Crystal a b) [a2i0,a2i1,a2i0] {sl3High a b} = univ :=
      finish (word (start a b) [a2i0,a2i1,a2i0]).2
    refine ⟨fun w i => prop (word (start a b) w).2 i,
      fun w => ⟨(word (start a b) w).1,formula a b w⟩, e,
      finish (word (start a b) [a2i1,a2i0,a2i1]).2, ?_⟩
    rw [← e, formula, sub_eq_add_neg (-a2RootPairing.α a2i0) (a2RootPairing.α a2i1), ex]
    exact weyl a2i0 a2i1 _ rfl rfl
