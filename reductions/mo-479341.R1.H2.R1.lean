import OMAReductions.R_mo_479341_R1

-- Credit: @kumagi
-- Source: https://mathoverflow.net/questions/479341
-- Source: https://www.math.uni-hamburg.de/en/forschung/bereiche/ad/komplex-alg-geo/personen/kraemer-thomas/lecture-notes/reptheory.pdf (III, Corollary 5.8)

/-!
Separate the even and odd sites of a noncrossing matching. The two
restrictions of a product of matchings have the same cycle type, which
identifies the half-cycle monomial with an ordinary power sum on S_n.
The Gram argument was suggested in the parent reduction. This file
proves the combinatorics and the sum of squares. The remaining
hypotheses are classical facts about S_n, independent of matchings.

For a partition l with r rows, extract the coefficient at l_i + r - i
in the product of the Vandermonde and the power sum of type w. A term
of the alternant indexed by σ leaves l_i + σ(i) - i occurrences of color i.
The power sum chooses one color per cycle, exactly an assignment a fixed
by w. Thus the signed count below is the Frobenius character formula.
H1 is power-sum expansion in Schur functions. H2 follows classically
by giving the real Specht module an invariant inner product.
-/

namespace OMA.R_mo_479341_R1_H2_R1

open OMA.S_mo_479341 Equiv Finset

/-- Inverse Frobenius expansion in power-sum coordinates. The signed counts
are obtained by expanding the Jacobi-Trudi determinant. -/
def H1 : Prop :=
  ∀ n : ℕ,
  let χ (l : List ℕ) (w : Perm (Fin n)) : ℚ :=
    ∑ σ : Perm (Fin l.length), ((Perm.sign σ : ℤ) : ℚ) *
      ((univ.filter (fun a : Fin n → Fin l.length =>
        (∀ i, a (w i) = a i) ∧
        ∀ j, (univ.filter (fun i => a i = j)).card + j.val = l.get j + (σ j).val)).card : ℚ)
  ∃ L : Finset (List ℕ),
    (∀ l ∈ L, l.sum = n ∧ l.Pairwise (· ≥ ·) ∧ ∀ k ∈ l, 0 < k) ∧
    ∀ w : Perm (Fin n),
      (∏ i ∈ Icc 1 n, (MvPolynomial.X i : Sym) ^ cycles w i) =
      ∑ l ∈ L, MvPolynomial.C (χ l w) * schur l

/-- Orthogonal realization of the signed tabloid character. -/
def H2 : Prop :=
  ∀ n : ℕ,
  let χ (l : List ℕ) (w : Perm (Fin n)) : ℚ :=
    ∑ σ : Perm (Fin l.length), ((Perm.sign σ : ℤ) : ℚ) *
      ((univ.filter (fun a : Fin n → Fin l.length =>
        (∀ i, a (w i) = a i) ∧
        ∀ j, (univ.filter (fun i => a i = j)).card + j.val = l.get j + (σ j).val)).card : ℚ)
  ∀ l : List ℕ, l.sum = n → l.Pairwise (· ≥ ·) → (∀ k ∈ l, 0 < k) →
    ∃ d : ℕ, ∃ ρ : Perm (Fin n) →* Matrix (Fin d) (Fin d) ℝ,
      (∀ w, ρ w⁻¹ = (ρ w).transpose) ∧
      ∀ w, (χ l w : ℝ) = (ρ w).trace

theorem even_pairs {α : Type} [LinearOrder α] (s : Finset α) (f : α → α)
    (stable : ∀ x ∈ s, f x ∈ s) (inv : ∀ x, f (f x) = x) (free : ∀ x, f x ≠ x) :
    Even s.card := by
  have e : (s.filter (fun x => x < f x)).card = (s.filter (fun x => ¬ x < f x)).card := by
    refine card_bij' (fun x _ => f x) (fun x _ => f x) ?_ ?_
      (fun x _ => inv x) (fun x _ => inv x)
    · intro x h
      obtain ⟨hx, lt⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨stable x hx, by rw [inv]; exact lt.not_gt⟩
    · intro x h
      obtain ⟨hx, lt⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨stable x hx, by rw [inv]; exact lt_of_le_of_ne (le_of_not_gt lt) (free x)⟩
  have sum := card_filter_add_card_filter_not (s := s) (fun x => x < f x)
  rw [← e] at sum
  exact ⟨_, sum.symm⟩

theorem parity {n : ℕ} (u : Matching n) (x : Fin (2*n)) :
    (u.val x).val % 2 ≠ x.val % 2 := by
  have inv := fun a => (u.property.1 a).1
  have free := fun a => (u.property.1 a).2
  have key (a b : Fin (2*n)) (lt : a < b) (eq : u.val a = b) :
      a.val % 2 ≠ b.val % 2 := by
    have back : u.val b = a := by rw [← eq, inv]
    have st : ∀ y ∈ Ioo a b, u.val y ∈ Ioo a b := by
      intro y hy
      obtain ⟨ay, yb⟩ := mem_Ioo.mp hy
      rcases lt_trichotomy (u.val y) a with h|h|h
      · exact (u.property.2 _ _ _ _ h ay yb ⟨inv _, eq⟩).elim
      · exact (yb.ne (u.val.injective (h.trans back.symm))).elim
      rcases lt_trichotomy (u.val y) b with z|z|z
      · exact mem_Ioo.mpr ⟨h,z⟩
      · exact (ay.ne (u.val.injective (eq.trans z.symm))).elim
      · exact (u.property.2 _ _ _ _ ay yb z ⟨eq,rfl⟩).elim
    obtain ⟨r, hr⟩ := even_pairs _ u.val st inv free
    rw [Fin.card_Ioo] at hr
    omega
  rcases lt_or_gt_of_ne (free x) with h|h
  · exact key _ _ h (inv x)
  · exact (key _ _ h rfl).symm

theorem sites (n r : ℕ) (hr : r < 2) :
    Nonempty (Fin n ≃ {x : Fin (2*n) // x.val % 2 = r}) := by
  exact ⟨⟨fun i => ⟨⟨2*i.val+r, by omega⟩, by dsimp; omega⟩,
    fun x => ⟨x.val.val / 2, by omega⟩,
    fun i => by apply Fin.ext; dsimp; omega,
    fun x => by apply Subtype.ext; apply Fin.ext; dsimp; have := x.property; omega⟩⟩

theorem encode {n : ℕ}
    (E : Fin n ≃ {x : Fin (2*n) // x.val % 2 = 0})
    (O : Fin n ≃ {x : Fin (2*n) // x.val % 2 = 1})
    (u : Matching n) :
    ∃ f : Perm (Fin n), (∀ i, u.val (E i) = (O (f i)).val) ∧
      (∀ i, u.val (O i) = (E (f⁻¹ i)).val) := by
  let g (i : Fin n) := O.symm ⟨u.val (E i), by
    have := parity u (E i); have := (E i).property; omega⟩
  let h (i : Fin n) := E.symm ⟨u.val (O i), by
    have := parity u (O i); have := (O i).property; omega⟩
  have ge (i) : u.val (E i) = (O (g i)).val := by simp [g]
  have he (i) : u.val (O i) = (E (h i)).val := by simp [h]
  have left (i) : h (g i) = i := by
    apply E.injective
    apply Subtype.ext
    rw [← he, ← ge, (u.property.1 _).1]
  have right (i) : g (h i) = i := by
    apply O.injective
    apply Subtype.ext
    rw [← ge, ← he, (u.property.1 _).1]
  exact ⟨⟨g,h,left,right⟩, ge, he⟩

theorem fixed_count {d : ℕ} (w : Perm (Fin d)) :
    (univ.filter (fun i => w i = i)).card + w.cycleType.sum = d := by
  rw [Perm.sum_cycleType]
  have hs : w.support = univ.filter (fun i => ¬ w i = i) := by ext; simp
  rw [hs, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

theorem doubled {n : ℕ} (w : Perm (Fin (2*n))) (p : Perm (Fin n))
    (eq : w.cycleType = p.cycleType + p.cycleType) (i : ℕ) :
    cycles w i / 2 = cycles p i := by
  unfold cycles
  split
  · have f := fixed_count w
    have g := fixed_count p
    rw [eq, Multiset.sum_add] at f
    omega
  · rw [eq, Multiset.count_add]
    omega

/-- A single map to S_n works simultaneously for all pairs of matchings. -/
theorem relative (n : ℕ) :
    ∃ f : Matching n → Perm (Fin n), ∀ u v : Matching n, ∀ i : ℕ,
      cycles (u.val * v.val) i / 2 = cycles ((f u)⁻¹ * f v) i := by
  obtain ⟨E⟩ := sites n 0 (by decide)
  obtain ⟨O⟩ := sites n 1 (by decide)
  choose f ef of' using encode E O
  refine ⟨f, ?_⟩
  intro u v i
  let p := (f u)⁻¹ * f v
  let q := f u * (f v)⁻¹
  have even_out (x : Fin (2*n)) (hx : x.val % 2 = 1) :
      (p.extendDomain E) x = x :=
    Perm.extendDomain_apply_not_subtype _ _ (by omega)
  have odd_out (x : Fin (2*n)) (hx : x.val % 2 = 0) :
      (q.extendDomain O) x = x :=
    Perm.extendDomain_apply_not_subtype _ _ (by omega)
  have dis : (p.extendDomain E).Disjoint (q.extendDomain O) := by
    intro x
    by_cases even : x.val % 2 = 0
    · exact Or.inr (odd_out x even)
    · exact Or.inl (even_out x (by omega))
  have prod : u.val * v.val = p.extendDomain E * q.extendDomain O := by
    ext x : 1
    by_cases even : x.val % 2 = 0
    · obtain ⟨j, hj⟩ := E.surjective ⟨x, even⟩
      have e : (E j).val = x := congrArg Subtype.val hj
      rw [← e, Perm.mul_apply, Perm.mul_apply, odd_out _ (E j).property,
        Perm.extendDomain_apply_image, ef v, of' u]
      rfl
    · obtain ⟨j, hj⟩ := O.surjective ⟨x, by omega⟩
      have e : (O j).val = x := congrArg Subtype.val hj
      rw [← e, Perm.mul_apply, Perm.mul_apply, Perm.extendDomain_apply_image,
        even_out _ (O (q j)).property, of' v, ef u]
      rfl
  have types : q.cycleType = p.cycleType := by
    have e : q = f u * p⁻¹ * (f u)⁻¹ := by unfold p q; group
    rw [e, Perm.cycleType_conj, Perm.cycleType_inv]
  apply doubled
  rw [prod, dis.cycleType_mul, Perm.cycleType_extendDomain, Perm.cycleType_extendDomain, types]

/-- For any finite family, pulling an orthogonal character back along
relative permutations gives a sum of real squares. -/
theorem gram {α : Type} [Fintype α] {n d : ℕ} (f : α → Perm (Fin n))
    (χ : Perm (Fin n) → ℚ) (ρ : Perm (Fin n) →* Matrix (Fin d) (Fin d) ℝ)
    (orth : ∀ w, ρ w⁻¹ = (ρ w).transpose)
    (tr : ∀ w, (χ w : ℝ) = (ρ w).trace) :
    0 ≤ ∑ u, ∑ v, χ ((f u)⁻¹ * f v) := by
  let M := ∑ u, ρ (f u)
  have eq : ((∑ u, ∑ v, χ ((f u)⁻¹ * f v) : ℚ) : ℝ) = (M.transpose * M).trace := by
    unfold M
    simp only [Rat.cast_sum, tr, map_mul, orth, Matrix.transpose_sum,
      Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
    exact sum_comm
  have pos : 0 ≤ (M.transpose * M).trace := by
    unfold Matrix.trace
    refine sum_nonneg fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact sum_nonneg fun j _ => mul_self_nonneg _
  rw [← eq] at pos
  exact_mod_cast pos

theorem positive_sum (L : Finset (List ℕ)) (c : List ℕ → ℚ)
    (valid : ∀ l ∈ L, 0 ≤ c l ∧ l.Pairwise (· ≥ ·) ∧ ∀ k ∈ l, 0 < k) :
    SchurPositive (∑ l ∈ L, MvPolynomial.C (c l) * schur l) := by
  induction L using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | @insert l L h ih =>
    obtain ⟨ts,ok,eq⟩ := ih (fun t ht => valid t (mem_insert_of_mem ht))
    refine ⟨(c l, l) :: ts, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact valid l (mem_insert_self _ _)
      · exact ok t ht
    · rw [sum_insert h, eq, List.map_cons, List.sum_cons]

theorem main : H1 → H2 → OMA.R_mo_479341_R1.H2 := by
  intro h₁ h₂ n
  let χ (l : List ℕ) (w : Perm (Fin n)) : ℚ :=
    ∑ σ : Perm (Fin l.length), ((Perm.sign σ : ℤ) : ℚ) *
      ((univ.filter (fun a : Fin n → Fin l.length =>
        (∀ i, a (w i) = a i) ∧
        ∀ j, (univ.filter (fun i => a i = j)).card + j.val = l.get j + (σ j).val)).card : ℚ)
  obtain ⟨L, shapes, expand⟩ := h₁ n
  obtain ⟨f, half⟩ := relative n
  let c (l : List ℕ) := ∑ u, ∑ v, χ l ((f u)⁻¹ * f v)
  have ok : ∀ l ∈ L, 0 ≤ c l ∧ l.Pairwise (· ≥ ·) ∧ ∀ k ∈ l, 0 < k := by
    intro l hl
    obtain ⟨size,sorted,pos⟩ := shapes l hl
    obtain ⟨d,ρ,orth,tr⟩ := h₂ n l size sorted pos
    exact ⟨gram f (χ l) ρ orth tr, sorted, pos⟩
  have entry (u v : Matching n) : meander n u v =
      ∑ l ∈ L, MvPolynomial.C (χ l ((f u)⁻¹ * f v)) * schur l := by
    unfold meander
    simp only [half]
    exact expand _
  suffices (∑ u : Matching n, ∑ v : Matching n, meander n u v) =
      ∑ l ∈ L, MvPolynomial.C (c l) * schur l by
    rw [this]
    exact positive_sum L c ok
  simp only [entry, c, map_sum, sum_mul]
  simp_rw [show ∀ u, (∑ v, ∑ l ∈ L, MvPolynomial.C (χ l ((f u)⁻¹ * f v)) * schur l) =
    ∑ l ∈ L, ∑ v, MvPolynomial.C (χ l ((f u)⁻¹ * f v)) * schur l from fun _ => sum_comm]
  exact sum_comm

end OMA.R_mo_479341_R1_H2_R1
