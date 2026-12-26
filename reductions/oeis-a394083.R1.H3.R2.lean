import OMAReductions.R_oeis_a394083_R1

namespace OMA.R_oeis_a394083_R1_H3_R2

open OMA.S_oeis_a394083 Equiv.Perm

private theorem parity {α : Type} [Fintype α] [DecidableEq α] (p : Equiv.Perm α)
    (h : ∀ a, p a ≠ a) :
    sign p = (-1 : ℤˣ) ^ (Fintype.card α +
      Nat.card (Quotient (SameCycle.setoid p))) := by
  classical
  let Q := Quotient (SameCycle.setoid p)
  have hs (a : α) : a ∈ p.support := mem_support.mpr (h a)
  let f : Q → ↥p.cycleFactorsFinset := fun q =>
    ⟨p.cycleOf q.out, cycleOf_mem_cycleFactorsFinset_iff.mpr (hs _)⟩
  have hi : Function.Injective f := by
    intro x y he
    have hc := (sameCycle_iff_cycleOf_eq_of_mem_support (hs x.out) (hs y.out)).mpr
      (congrArg Subtype.val he)
    exact x.out_eq.symm.trans ((Quotient.sound hc).trans y.out_eq)
  have hu : Function.Surjective f := by
    rintro ⟨c,hc⟩
    obtain ⟨a,ha⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    let q : Q := Quotient.mk _ a
    refine ⟨q, Subtype.ext ?_⟩
    have he : p.SameCycle q.out a := Quotient.exact q.out_eq
    exact he.cycleOf_eq.trans (cycle_is_cycleOf ha hc).symm
  have he := Nat.card_congr (Equiv.ofBijective f ⟨hi,hu⟩)
  rw [@Nat.card_eq_fintype_card (↥p.cycleFactorsFinset) _, Fintype.card_coe] at he
  have hf : p.support = Finset.univ := Finset.eq_univ_of_forall hs
  rw [sign_of_cycleType, sum_cycleType, hf, Finset.card_univ, he]
  simp [cycleType]

-- The parent reduction by @romechenko makes its counting lemmas private.
-- Reuse its dart coordinates and its injection of three slots per face here.

private theorem next_eq {n i : ℕ} (hi : i < n) :
    (i + 1) % n = if i + 1 < n then i + 1 else 0 := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · have h : i + 1 = n := by omega
    rw [h, Nat.mod_self]

private theorem dart_equiv {n : ℕ} (hn : 8 ≤ n) :
    ∃ equiv : (Fin n × Fin (n - 3)) ≃ Dart n, ∀ p, (equiv p).val.1 = p.1 := by
  let dartAt (i : Fin n) (k : Fin (n - 3)) : Dart n := by
    let j := if i.val + k.val + 2 < n then i.val + k.val + 2 else i.val + k.val + 2 - n
    have hk := k.isLt
    have hi := i.isLt
    have hj : j < n := by dsimp [j]; split <;> omega
    refine ⟨(i, ⟨j, hj⟩), ?_, ?_, ?_⟩
    · intro h
      have h' := congrArg Fin.val h
      change i.val = j at h'
      dsimp [j] at h'
      split at h' <;> omega
    · change (i.val + 1) % n ≠ j
      rw [next_eq hi]
      dsimp [j]
      split <;> split <;> omega
    · change (j + 1) % n ≠ i.val
      rw [next_eq hj]
      dsimp [j]
      split <;> split <;> omega

  let dartIndex (d : Dart n) : Fin n × Fin (n - 3) := by
    rcases d with ⟨⟨i, j⟩, hne, hij, hji⟩
    simp only at hne hij hji
    have hi := i.isLt
    have hj := j.isLt
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rw [next_eq hi] at hij
    rw [next_eq hj] at hji
    let gap := if i.val ≤ j.val then j.val - i.val else n + j.val - i.val
    have hgap : 2 ≤ gap ∧ gap ≤ n - 2 := by
      dsimp [gap]
      split at hij <;> split at hji <;> split <;> omega
    exact (i, ⟨gap - 2, by omega⟩)

  have dartAt_index (d : Dart n) :
      dartAt (dartIndex d).1 (dartIndex d).2 = d := by
    rcases d with ⟨⟨i, j⟩, hne, hij, hji⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      simp only at hne hij hji
      have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rw [next_eq hi] at hij
      rw [next_eq hj] at hji
      simp only [dartAt, dartIndex]
      split at hij <;> split at hji <;> split <;> split <;> omega

  have dartAt_injective (i : Fin n) :
      Function.Injective (dartAt i) := by
    intro k l h
    have hk := k.isLt
    have hl := l.isLt
    have hi := i.isLt
    have hs := congrArg (fun d : Dart n => d.val.2.val) h
    apply Fin.ext
    simp only [dartAt] at hs
    split at hs <;> split at hs <;> omega

  let equiv : (Fin n × Fin (n - 3)) ≃ Dart n :=
    Equiv.ofBijective (fun p => dartAt p.1 p.2) ⟨by
      rintro ⟨i, k⟩ ⟨j, l⟩ h
      have htail : i = j := congrArg (fun d : Dart n => d.val.1) h
      subst j
      exact Prod.ext rfl (dartAt_injective i h),
      fun d => ⟨dartIndex d, dartAt_index d⟩⟩
  exact ⟨equiv, fun _ => rfl⟩

private theorem dart_card {n : ℕ} (hn : 8 ≤ n) : Nat.card (Dart n) = n * (n - 3) := by
  obtain ⟨equiv, _⟩ := dart_equiv hn
  rw [← Nat.card_congr equiv, Nat.card_prod, Nat.card_fin, Nat.card_fin]

private theorem rotation_no_fixed {n : ℕ} (hn : 8 ≤ n) {r : Equiv.Perm (Dart n)}
    (hr : IsRotation r) (d : Dart n) : r d ≠ d := by
  intro h
  obtain ⟨equiv, htail⟩ := dart_equiv hn
  let k₀ : Fin (n - 3) := ⟨0, by omega⟩
  let k₁ : Fin (n - 3) := ⟨1, by omega⟩
  have h₀ : r.SameCycle d (equiv (d.val.1, k₀)) := hr.2 _ _ (htail (d.val.1, k₀)).symm
  have h₁ : r.SameCycle d (equiv (d.val.1, k₁)) := hr.2 _ _ (htail (d.val.1, k₁)).symm
  have impossible := equiv.injective ((h₀.eq_of_left h).symm.trans (h₁.eq_of_left h))
  exact Nat.zero_ne_one (congrArg (fun p => p.2.val) impossible)


private theorem vertex_count {n : ℕ} (hn : 8 ≤ n) {r : Equiv.Perm (Dart n)}
    (hr : IsRotation r) : Nat.card (Quotient (SameCycle.setoid r)) = n := by
  classical
  let Q := Quotient (SameCycle.setoid r)
  let f : Q → Fin n := fun q => q.out.val.1
  have hi : Function.Injective f := by
    intro x y he
    exact x.out_eq.symm.trans ((Quotient.sound (hr.2 x.out y.out he)).trans y.out_eq)
  have hu : Function.Surjective f := by
    intro i
    obtain ⟨e,he⟩ := dart_equiv hn
    let a := e (i, ⟨0, by omega⟩)
    let q : Q := Quotient.mk _ a
    have hc : r.SameCycle a q.out := (show r.SameCycle q.out a from Quotient.exact q.out_eq).symm
    obtain ⟨k,hk⟩ := hc.exists_nat_pow_eq
    refine ⟨q, ?_⟩
    change q.out.val.1 = i
    rw [← hk]
    clear hk
    induction k with
    | zero => exact he _
    | succ k ih => rw [pow_succ', mul_apply, hr.1, ih]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hu⟩)).trans (Nat.card_fin n)

private theorem euler_even {n : ℕ} (hn : 8 ≤ n) {r : Equiv.Perm (Dart n)}
    (hr : IsRotation r) :
    faces r % 2 = (n + n * (n - 3) / 2) % 2 := by
  classical
  have ht (d : Dart n) : (reversal n) d ≠ d := fun h =>
    d.property.1 (congrArg (fun e : Dart n => e.val.1) h).symm
  have hf (d : Dart n) : (r * reversal n) d ≠ d := fun h =>
    d.property.1 ((congrArg (fun e : Dart n => e.val.1) h).symm.trans (hr.1 _))
  have hz : IsEmpty (Function.fixedPoints (reversal n)) := ⟨fun x => ht x.val x.property⟩
  have hv := sign_of_pow_two_eq_one (σ := reversal n) (by rw [pow_two]; rfl)
  have hzero : Fintype.card (Function.fixedPoints (reversal n)) = 0 := Fintype.card_eq_zero
  rw [hzero, Nat.sub_zero, ← Nat.card_eq_fintype_card, dart_card hn] at hv
  have h := parity (r * reversal n) hf
  rw [map_mul, hv, parity r (rotation_no_fixed hn hr), vertex_count hn hr, ← pow_add,
    add_assoc, pow_add, pow_add _ (Fintype.card (Dart n)), mul_right_inj] at h
  change (-1 : ℤˣ) ^ (n + n * (n - 3) / 2) = (-1 : ℤˣ) ^ faces r at h
  have hm (k : ℕ) : (-1 : ℤˣ) ^ k = (-1 : ℤˣ) ^ (k % 2) := by
    conv => lhs; rw [← Nat.mod_add_div k 2, pow_add, pow_mul]
    simp
  rw [hm, hm (faces r)] at h
  by_contra he
  have aux (a b : ℕ) (ha : a < 2) (hb : b < 2) (hne : a ≠ b)
      (hp : (-1 : ℤˣ) ^ b = (-1 : ℤˣ) ^ a) : False := by
    interval_cases a <;> interval_cases b <;> first | exact hne rfl | exact absurd hp (by decide)
  exact aux _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) he h

private theorem estimate {n : ℕ} (hn : 8 ≤ n) {r : Equiv.Perm (Dart n)} (hr : IsRotation r)
    (s : Finset (Dart n)) (tag : Dart n → ℕ)
    (hs : s.card ≤ 3 * (s.image tag).card + 5)
    (hc : ∀ d ∈ s, (r * reversal n) d ∈ s ∧ tag ((r * reversal n) d) = tag d)
    (hex : ∀ d, d ∉ s → ((r * reversal n) ^ (3 : ℕ)) d = d) :
    3 * faces r ≤ n * (n - 3) ∧ n * (n - 3) < 3 * faces r + 6 := by
  let ψ := r * reversal n
  let Q := Quotient (Equiv.Perm.SameCycle.setoid ψ)
  have htail (d : Dart n) : (ψ d).val.1 = d.val.2 := hr.1 (reverseDart d)
  have h₁ (d : Dart n) : ψ d ≠ d := by
    intro h
    exact d.property.1 ((congrArg (fun e : Dart n => e.val.1) h).symm.trans (htail d))
  have h₂ (d : Dart n) : ψ (ψ d) ≠ d := by
    intro h
    have hrev : ψ d = reverseDart d := by
      apply Subtype.ext
      exact Prod.ext (htail d)
        ((htail (ψ d)).symm.trans (congrArg (fun e : Dart n => e.val.1) h))
    exact rotation_no_fixed hn hr (reverseDart d) hrev
  classical
  let slot : Q × Fin 3 → Dart n := fun p => (ψ ^ p.2.val) p.1.out
  have hslot (p : Q × Fin 3) : (Quotient.mk _ (slot p) : Q) = p.1 := by
    refine (Quotient.sound ?_).trans p.1.out_eq
    change ψ.SameCycle ((ψ ^ p.2.val) p.1.out) p.1.out
    rw [Equiv.Perm.sameCycle_pow_left]
  have hslot_inj : Function.Injective slot := by
    rintro ⟨q, i⟩ ⟨q', j⟩ h
    have hq : q = q' := (hslot (q, i)).symm.trans
      ((congrArg (fun e => (Quotient.mk _ e : Q)) h).trans (hslot (q', j)))
    subst q'
    suffices i = j by subst j; rfl
    change (ψ ^ i.val) q.out = (ψ ^ j.val) q.out at h
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (h₁ _ h).elim
      | exact (h₁ _ h.symm).elim
      | exact (h₂ _ h).elim
      | exact (h₂ _ h.symm).elim
  let A := Finset.univ.image slot
  have ha : A.card = 3 * faces r := by
    unfold A
    rw [Finset.card_image_of_injective _ hslot_inj, Finset.card_univ,
      ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fin, mul_comm]
    rfl
  have hd : Fintype.card (Dart n) = n * (n - 3) := by
    rw [← Nat.card_eq_fintype_card, dart_card hn]
  refine ⟨by rw [← ha, ← hd]; exact Finset.card_le_univ _, ?_⟩
  have hbad (d : Dart n) (hd' : d ∉ A) : (ψ ^ (3 : ℕ)) d ≠ d := by
    intro ht
    let q : Q := Quotient.mk _ d
    have hc : ψ.SameCycle d q.out := (show ψ.SameCycle q.out d from Quotient.exact q.out_eq).symm
    obtain ⟨m,hm⟩ := hc.exists_nat_pow_eq
    have hq : (ψ ^ (3 : ℕ)) q.out = q.out := by
      rw [← hm, ← mul_apply, ← pow_add, Nat.add_comm, pow_add, mul_apply, ht]
    obtain ⟨k,hk⟩ := hc.symm.exists_nat_pow_eq
    have hfix (j : ℕ) : ((ψ ^ (3 : ℕ)) ^ j) q.out = q.out := by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ', mul_apply, ih, hq]
    apply hd'
    refine Finset.mem_image.mpr ⟨(q, ⟨k % 3, by omega⟩), Finset.mem_univ _, ?_⟩
    change (ψ ^ (k % 3)) q.out = d
    rw [← Nat.mod_add_div k 3, pow_add, pow_mul, mul_apply, hfix] at hk
    exact hk
  -- Every distinct tag supplies three slots in the intersection. Tags may
  -- be reused on disjoint faces, so there is no need to test orbit equality.
  let T := ↥(s.image tag)
  have pick (i : T) : ∃ d ∈ s, tag d = i.val := Finset.mem_image.mp i.property
  choose seed hseed htag using pick
  let q : T → Q := fun i => Quotient.mk _ (seed i)
  have reach (i : T) (x : Dart n) (h : ψ.SameCycle (seed i) x) :
      x ∈ s ∧ tag x = i.val := by
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    rw [← hk]
    clear hk
    induction k with
    | zero => exact ⟨hseed i, htag i⟩
    | succ k ih =>
      rw [pow_succ', mul_apply]
      exact ⟨(hc _ ih.1).1, (hc _ ih.1).2.trans ih.2⟩
  let f : T × Fin 3 → Dart n := fun p => slot (q p.1,p.2)
  have hf (p : T × Fin 3) : f p ∈ s ∧ tag (f p) = p.1.val :=
    reach _ _ (Quotient.exact (hslot (q p.1,p.2)).symm)
  have hi : Function.Injective f := by
    intro x y he
    refine Prod.ext (Subtype.ext ?_) (congrArg (fun z : Q × Fin 3 => z.2)
      (hslot_inj (a₁ := (q x.1,x.2)) (a₂ := (q y.1,y.2)) he))
    exact (hf x).2.symm.trans ((congrArg tag he).trans (hf y).2)
  have hsub : Finset.univ.image f ⊆ A ∩ s := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr
      ⟨(q p.1,p.2),Finset.mem_univ _,rfl⟩, (hf p).1⟩
  have hu : A ∪ s = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    exact Finset.mem_union.mpr (or_iff_not_imp_left.mpr fun h =>
      Classical.byContradiction fun he => hbad x h (hex _ he))
  have hb := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_coe, mul_comm] at hb
  have hc := Finset.card_union_add_card_inter A s
  rw [hu, Finset.card_univ, hd] at hc
  omega

/-- Odd orders. Outside a tagged invariant set, test the third iterate locally. -/
def H1 : Prop :=
  ∀ n : ℕ, 11 ≤ n → n % 2 = 1 → n % 12 ≠ 9 →
    ∃ (r : Equiv.Perm (Dart n)) (s : Finset (Dart n)) (tag : Dart n → ℕ),
      IsRotation r ∧ s.card ≤ 3 * (s.image tag).card + 5 ∧
      (∀ d ∈ s, (r * reversal n) d ∈ s ∧ tag ((r * reversal n) d) = tag d) ∧
      ∀ d, d ∉ s → ((r * reversal n) ^ (3 : ℕ)) d = d

/-- Even orders, where antipodal edges have order two under cyclic translation. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n → n % 2 = 0 → n % 12 ≠ 0 →
    ∃ (r : Equiv.Perm (Dart n)) (s : Finset (Dart n)) (tag : Dart n → ℕ),
      IsRotation r ∧ s.card ≤ 3 * (s.image tag).card + 5 ∧
      (∀ d ∈ s, (r * reversal n) d ∈ s ∧ tag ((r * reversal n) d) = tag d) ∧
      ∀ d, d ∉ s → ((r * reversal n) ^ (3 : ℕ)) d = d

theorem main : H1 → H2 → OMA.R_oeis_a394083_R1.H3 := by
  intro odd even n hn h0 h9
  obtain ⟨r,s,tag,hr,hs,hc,hex⟩ :=
    if h : n % 2 = 0 then even n hn h h0 else odd n hn (by omega) h9
  obtain ⟨hu,hl⟩ := estimate (by omega) hr s tag hs hc hex
  have hp := euler_even (by omega) hr
  have hm : 8 * n ≤ n * (n - 3) := by
    rw [mul_comm 8]
    exact Nat.mul_le_mul_left n (by omega)
  refine ⟨r, (2 + n * (n - 3) / 2 - n - faces r) / 2, hr, ?_, hl⟩
  omega

end OMA.R_oeis_a394083_R1_H3_R2
