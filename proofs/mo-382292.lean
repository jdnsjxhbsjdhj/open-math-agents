import OMAStatements.S_mo_382292

/-!
# Three-point transversals for finite families of planar convex sets

Source: https://mathoverflow.net/questions/382292
Credit: @wzwzwz9394 (proof)
Credit: @romechenko (Lean statement)
The finite-pair and direction-splitting viewpoint is informed by the earlier
public notes on https://lefttosolve.com/p/mo-382292.

The theorem `pierceAt` works for every k ≥ 55. The final declaration specializes
it to k = 100, the value in the formal statement.

* Replace each set by the convex hull of the endpoints it contains among finitely
  many witness pairs. Each subfamily of size at most 55 is still hit by one pair.
* A class of pairs has cost at most m if m members suffice to rule out the entire
  class. In the absence of a three-point transversal, planar Helly gives a useful
  low-cost alternative for two regions at a point.
* Choose levels with low cost on each side. Sweep through the pair directions to
  find five gaps, each of cost above 11. Pairs parallel to the initial level line
  can be reserved for the last gap.
* For each block of directions, minimize a linear objective on the free points,
  whose lower quadrant meets every member. Separation and the cut alternative
  control the costs at these corners. This yields ten lines with opposite normals.
* Normalize by opposite widths. A determinant identity and a five-cycle inequality
  give a good corner. A cut there puts one of the five gap costs at most 11,
  a contradiction.
-/

namespace OMA.TwoPierce

/-! ### Definitions -/

/-- points and covectors are pairs of reals -/
abbrev Pt := ℝ × ℝ

/-- value of the linear functional `n` at `z` -/
def ev (n z : Pt) : ℝ := n.1 * z.1 + n.2 * z.2

/-- determinant of two covectors -/
def cr (n m : Pt) : ℝ := n.1 * m.2 - n.2 * m.1

/-- polygons spanned by finite sets -/
def hull {ι : Type} (V : ι → Finset Pt) (i : ι) : Set Pt := convexHull ℝ (V i : Set Pt)

/-- at most `m` members kill all pairs of `PP` having the property `Q` -/
def Cost {ι : Type} (K : ι → Set Pt) (PP : Set (Pt × Pt)) (m : ℕ) (Q : Pt × Pt → Prop) : Prop :=
  ∃ J : Finset ι, J.card ≤ m ∧ ∀ P ∈ PP, Q P → ∃ i ∈ J, P.1 ∉ K i ∧ P.2 ∉ K i

/-- at least one end in `S` -/
def Ends (S : Set Pt) (P : Pt × Pt) : Prop := P.1 ∈ S ∨ P.2 ∈ S

/-- both ends strictly below level `c` -/
def Below (n : Pt) (c : ℝ) (P : Pt × Pt) : Prop := ev n P.1 < c ∧ ev n P.2 < c

/-- both ends at level at least `c` -/
def Above (n : Pt) (c : ℝ) (P : Pt × Pt) : Prop := c ≤ ev n P.1 ∧ c ≤ ev n P.2

/-- the functionals `n` and `m` order the two ends of the pair in opposite ways -/
def Gap (n m : Pt) (P : Pt × Pt) : Prop :=
  (ev n P.1 ≤ ev n P.2 ∧ ev m P.2 ≤ ev m P.1) ∨ (ev n P.2 ≤ ev n P.1 ∧ ev m P.1 ≤ ev m P.2)

/-- conclusion of the three point lemma -/
def Cuts {ι : Type} (K : ι → Set Pt) (PP : Set (Pt × Pt)) : Prop :=
  ∀ (x : Pt) (S T : Set Pt), (∀ i, x ∉ K i → Disjoint (K i) S ∨ Disjoint (K i) T) →
    Cost K PP 3 (Ends S) ∨ Cost K PP 3 (Ends T)

/-- every member has a point which is not above `x` for both functionals -/
def Free {ι : Type} (K : ι → Set Pt) (u v x : Pt) : Prop :=
  ∀ i, ∃ z ∈ K i, ev u z ≤ ev u x ∧ ev v z ≤ ev v x

/-- ten covectors in cyclic order (five directions and their opposites) -/
def Dirs (n : ℕ → Pt) : Prop :=
  (∀ j, n (j + 5) = -n j) ∧ ∀ i j, i < j → j < i + 5 → 0 < cr (n i) (n j)

/-- `m = p u + q v` and `m' = p' u + q' v`, positive coefficients, `m` nearer to `u` -/
def Comb (u v m m' : Pt) (p q p' q' : ℝ) : Prop :=
  0 < p ∧ 0 < q ∧ 0 < p' ∧ 0 < q' ∧ p' * q < p * q' ∧ cr u v ≠ 0 ∧
    m = p • u + q • v ∧ m' = p' • u + q' • v

/-! ### Modules -/

/-- M2: three point lemma (Helly) -/
def M2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (K : ι → Set Pt) (PP : Set (Pt × Pt)), (∀ i, Convex ℝ (K i)) →
    (¬ ∃ a b c : Pt, ∀ i, a ∈ K i ∨ b ∈ K i ∨ c ∈ K i) → Cuts K PP

/-- M3: on one side of every line the pairs are cheap -/
def M3 : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (V : ι → Finset Pt) (PP : Set (Pt × Pt)), (∀ i, (V i).Nonempty) →
    Cuts (hull V) PP → ∀ (n : Pt) (c : ℝ), n ≠ 0 →
      Cost (hull V) PP 4 (fun P => ev n P.1 ≤ c ∧ ev n P.2 ≤ c) ∨ Cost (hull V) PP 4 (Above n c)

/-- M4: a good level in every direction -/
def M4 : Prop :=
  ∀ (ι : Type) (K : ι → Set Pt) (PP : Finset (Pt × Pt)),
    (∀ (n : Pt) (c : ℝ), n ≠ 0 →
      Cost K PP 4 (fun P => ev n P.1 ≤ c ∧ ev n P.2 ≤ c) ∨ Cost K PP 4 (Above n c)) →
    ¬ Cost K PP 4 (fun _ => True) →
    ∃ L : Pt → ℝ, ∀ n, n ≠ 0 →
      Cost K PP 4 (Below n (L n)) ∧ Cost K PP 4 (Above n (L n)) ∧ 0 < L n + L (-n)

/-- M6: geometry of the cut -/
def M6 : Prop :=
  ∀ (K : Set Pt), Convex ℝ K → ∀ (u v x a b z : Pt) (A B : ℝ), cr u v ≠ 0 → 0 < A → 0 < B →
    a ∈ K → b ∈ K → z ∈ K →
    ev u a ≤ ev u x → A * ev u x + B * ev v x ≤ A * ev u a + B * ev v a →
    ev v b ≤ ev v x → A * ev u x + B * ev v x ≤ A * ev u b + B * ev v b →
    ev u z ≤ ev u x → ev v z ≤ ev v x → x ∈ K

/-- M7: existence of an extremal free point -/
def M7 : Prop :=
  ∀ (ι : Type) [Fintype ι] (K : ι → Set Pt), (∀ i, IsCompact (K i)) → (∀ i, (K i).Nonempty) →
    ∀ (u v : Pt) (A B a b : ℝ), cr u v ≠ 0 → 0 < A → 0 < B →
    ∃ x, Free K u v x ∧ a ≤ ev u x ∧ b ≤ ev v x ∧
      ∀ y, Free K u v y → a ≤ ev u y → b ≤ ev v y →
        A * ev u x + B * ev v x ≤ A * ev u y + B * ev v y

/-- M8: a member touching an extremal free point -/
def M8 : Prop :=
  ∀ (ι : Type) [Fintype ι] (K : ι → Set Pt), (∀ i, IsCompact (K i)) → (∀ i, Convex ℝ (K i)) →
    ∀ (u v x : Pt) (p q a : ℝ), cr u v ≠ 0 → 0 < p → 0 < q → Free K u v x → a < ev u x →
    (∀ y, Free K u v y → a ≤ ev u y → ev v x ≤ ev v y →
      p * ev u y + q * ev v y = p * ev u x + q * ev v x → ev u x ≤ ev u y) →
    ∃ i, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
      ∀ z ∈ K i, α * ev u x + β * (p * ev u x + q * ev v x) ≤ α * ev u z + β * (p * ev u z + q * ev v z)

/-- M9: a touching member makes the pairs behind `x` cheap -/
def M9 : Prop :=
  ∀ (ι : Type) (K : ι → Set Pt) (PP : Set (Pt × Pt)), (∀ i, Convex ℝ (K i)) → Cuts K PP →
    ∀ (u v x : Pt) (p q b α β : ℝ) (i : ι), cr u v ≠ 0 → 0 < p → 0 < q → Free K u v x →
    b ≤ ev v x → Cost K PP 4 (Above v b) → ¬ Cost K PP 11 (Gap (p • u + q • v) v) →
    0 ≤ α → 0 ≤ β → 0 < α + β →
    (∀ z ∈ K i, α * ev u x + β * (p * ev u x + q * ev v x) ≤ α * ev u z + β * (p * ev u z + q * ev v z)) →
    Cost K PP 4 (Below u (ev u x))

/-- M10: corners lie beyond the intermediate lines -/
def M10 : Prop :=
  ∀ (ι : Type) (K : ι → Set Pt) (PP : Set (Pt × Pt)), (∀ i, Convex ℝ (K i)) → Cuts K PP →
    ∀ (u v m m' X : Pt) (p q p' q' c : ℝ), Comb u v m m' p q p' q' → Free K u v X →
    Cost K PP 4 (Above u (ev u X)) → Cost K PP 4 (Above v (ev v X)) → Cost K PP 4 (Below m c) →
    ¬ Cost K PP 11 (Gap u m) → ¬ Cost K PP 11 (Gap m' v) → c ≤ ev m X

/-- M11: the algebraic pentagon lemma -/
def M11 : Prop :=
  ∀ (E H : ℕ → ℝ) (a : ℕ → ℝ), (∀ i, E (i + 5) = E i) → (∀ i, H (i + 5) = H i) →
    (∀ i, a (i + 10) = a i) → (∀ i, 0 < E i) → (∀ i, 0 < H i) →
    (∀ i, E i * E (i + 2) = H (i + 1) * H (i + 2) + H (i + 4) * E (i + 1)) →
    (∀ i, a (i + 1) ≤ E i) → (∀ i, a i ≤ E i) →
    (∀ i, a (i + 1) + a (i + 6) = E i + E (i + 1) - H (i + 1)) →
    ∃ i, 0 < a i ∧ 0 < a (i + 1) ∧ H i * H (i + 1) ≤ a i * a (i + 1)

/-- M12: some corner of the decagon is good -/
def M12 : Prop :=
  M11 → ∀ (n : ℕ → Pt) (c : ℕ → ℝ), Dirs n → (∀ j, c (j + 10) = c j) → (∀ j, 0 < c j + c (j + 5)) →
    (∀ j (X : Pt), ev (n j) X = c j → ev (n (j + 3)) X = c (j + 3) →
      c (j + 1) ≤ ev (n (j + 1)) X ∧ c (j + 2) ≤ ev (n (j + 2)) X) →
    ∃ j, ∃ Y Z : Pt, ev (n (j + 1)) Y = c (j + 1) ∧ ev (n j) Y = -c (j + 5) ∧
      ev (n (j + 2)) Z = c (j + 2) ∧ ev (n (j + 3)) Z = -c (j + 8) ∧
      c (j + 3) < ev (n (j + 3)) Y ∧ c j < ev (n j) Z ∧
      (c j + c (j + 5)) * (c (j + 3) + c (j + 8)) ≤
        (ev (n (j + 3)) Y - c (j + 3)) * (ev (n j) Z - c j)

/-- M13: a good corner gives a contradiction -/
def M13 : Prop :=
  ∀ (ι : Type) (K : ι → Set Pt) (PP : Set (Pt × Pt)), (∀ i, Convex ℝ (K i)) → Cuts K PP →
    ∀ (u v m m' X Y Z : Pt) (p q p' q' c₁ c₂ c₃ c₄ : ℝ), Comb u v m m' p q p' q' → Free K u v X →
    c₁ ≤ ev m X → c₂ ≤ ev m' X → 0 < ev u X + c₃ → 0 < ev v X + c₄ →
    ev m Y = c₁ → ev u Y = -c₃ → ev m' Z = c₂ → ev v Z = -c₄ → ev v X < ev v Y → ev u X < ev u Z →
    (ev u X + c₃) * (ev v X + c₄) ≤ (ev v Y - ev v X) * (ev u Z - ev u X) →
    Cost K PP 4 (Below m c₁) → Cost K PP 4 (Below m' c₂) → Cost K PP 4 (Below (-u) c₃) →
    Cost K PP 4 (Below (-v) c₄) → ¬ Cost K PP 11 (Gap u m) → ¬ Cost K PP 11 (Gap m' v) → False

/-! ### Small tools -/

lemma ev_add (n z w : Pt) : ev n (z + w) = ev n z + ev n w := by
  simp only [ev, Prod.fst_add, Prod.snd_add]; ring

lemma ev_smul (n z : Pt) (r : ℝ) : ev n (r • z) = r * ev n z := by
  simp only [ev, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma add_ev (n m z : Pt) : ev (n + m) z = ev n z + ev m z := by
  simp only [ev, Prod.fst_add, Prod.snd_add]; ring

lemma smul_ev (n z : Pt) (r : ℝ) : ev (r • n) z = r * ev n z := by
  simp only [ev, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma neg_ev (n z : Pt) : ev (-n) z = -ev n z := by
  simp only [ev, Prod.fst_neg, Prod.snd_neg]; ring

lemma comb_ev (u v z : Pt) (p q : ℝ) : ev (p • u + q • v) z = p * ev u z + q * ev v z := by
  rw [add_ev, smul_ev, smul_ev]

lemma Cost.mono {ι : Type} {K : ι → Set Pt} {PP : Set (Pt × Pt)} {m m' : ℕ} {Q Q' : Pt × Pt → Prop}
    (h : Cost K PP m Q) (hm : m ≤ m') (hQ : ∀ P ∈ PP, Q' P → Q P) : Cost K PP m' Q' := by
  obtain ⟨J, hJ, h⟩ := h
  exact ⟨J, hJ.trans hm, fun P hP hP' => h P hP (hQ P hP hP')⟩

lemma Cost.union {ι : Type} {K : ι → Set Pt} {PP : Set (Pt × Pt)} {m m' : ℕ} {Q Q' : Pt × Pt → Prop}
    (h : Cost K PP m Q) (h' : Cost K PP m' Q') : Cost K PP (m + m') (fun P => Q P ∨ Q' P) := by
  classical
  obtain ⟨J, hJ, h⟩ := h
  obtain ⟨J', hJ', h'⟩ := h'
  refine ⟨J ∪ J', (Finset.card_union_le _ _).trans (Nat.add_le_add hJ hJ'), ?_⟩
  rintro P hP (hQ | hQ)
  · obtain ⟨i, hi, hh⟩ := h P hP hQ
    exact ⟨i, Finset.mem_union_left _ hi, hh⟩
  · obtain ⟨i, hi, hh⟩ := h' P hP hQ
    exact ⟨i, Finset.mem_union_right _ hi, hh⟩

lemma Cost.miss {ι : Type} (K : ι → Set Pt) (PP : Set (Pt × Pt)) (i : ι) :
    Cost K PP 1 (fun P => P.1 ∉ K i ∧ P.2 ∉ K i) :=
  ⟨{i}, by simp, fun _ _ h => ⟨i, by simp, h⟩⟩

lemma Gap.symm {n m : Pt} {P : Pt × Pt} (h : Gap n m P) : Gap m n P := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

lemma Free.mono {ι : Type} {K : ι → Set Pt} {u v x y : Pt} (h : Free K u v x)
    (hu : ev u x ≤ ev u y) (hv : ev v x ≤ ev v y) : Free K u v y := fun i => by
  obtain ⟨z, hz, h1, h2⟩ := h i
  exact ⟨z, hz, h1.trans hu, h2.trans hv⟩

lemma Free.symm {ι : Type} {K : ι → Set Pt} {u v x : Pt} (h : Free K u v x) : Free K v u x := fun i => by
  obtain ⟨z, hz, h1, h2⟩ := h i
  exact ⟨z, hz, h2, h1⟩

lemma Comb.swap {u v m m' : Pt} {p q p' q' : ℝ} (h : Comb u v m m' p q p' q') :
    Comb v u m' m q' p' q p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h4, h3, h2, h1, by linarith, ?_, by rw [h8, add_comm], by rw [h7, add_comm]⟩
  intro h; apply h6; unfold cr at *; linarith

lemma cr_solve (u v : Pt) (h : cr u v ≠ 0) (s t : ℝ) : ∃ x, ev u x = s ∧ ev v x = t := by
  refine ⟨((s * v.2 - t * u.2) / cr u v, (t * u.1 - s * v.1) / cr u v), ?_, ?_⟩
  · unfold ev; field_simp; unfold cr; ring
  · unfold ev; field_simp; unfold cr; ring

lemma cr_comb {u m v : Pt} (h : cr u v ≠ 0) :
    m = (cr m v / cr u v) • u + (cr u m / cr u v) • v := by
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp; unfold cr; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp; unfold cr; ring

lemma Dirs.comb {n : ℕ → Pt} (h : Dirs n) (j : ℕ) :
    Comb (n j) (n (j + 3)) (n (j + 1)) (n (j + 2))
      (cr (n (j + 1)) (n (j + 3)) / cr (n j) (n (j + 3))) (cr (n j) (n (j + 1)) / cr (n j) (n (j + 3)))
      (cr (n (j + 2)) (n (j + 3)) / cr (n j) (n (j + 3))) (cr (n j) (n (j + 2)) / cr (n j) (n (j + 3))) := by
  have h03 := h.2 j (j + 3) (by omega) (by omega)
  have h01 := h.2 j (j + 1) (by omega) (by omega)
  have h02 := h.2 j (j + 2) (by omega) (by omega)
  have h12 := h.2 (j + 1) (j + 2) (by omega) (by omega)
  have h13 := h.2 (j + 1) (j + 3) (by omega) (by omega)
  have h23 := h.2 (j + 2) (j + 3) (by omega) (by omega)
  refine ⟨by positivity, by positivity, by positivity, by positivity, ?_, h03.ne', cr_comb h03.ne', cr_comb h03.ne'⟩
  rw [div_mul_div_comm, div_mul_div_comm, div_lt_div_iff_of_pos_right (by positivity)]
  have key : cr (n (j + 1)) (n (j + 3)) * cr (n j) (n (j + 2)) - cr (n (j + 2)) (n (j + 3)) * cr (n j) (n (j + 1))
      = cr (n (j + 1)) (n (j + 2)) * cr (n j) (n (j + 3)) := by unfold cr; ring
  nlinarith [mul_pos h12 h03]

lemma Dirs.ne_zero {n : ℕ → Pt} (h : Dirs n) (j : ℕ) : n j ≠ 0 := by
  intro h0
  have := h.2 j (j + 1) (by omega) (by omega)
  rw [h0] at this
  simp [cr] at this

/-! ### Assembly -/

/-- the corner points -/
lemma corner (h6 : M7) (h7 : M8) (h8 : M9) {ι : Type} [Fintype ι] (K : ι → Set Pt) (PP : Set (Pt × Pt))
    (hc : ∀ i, IsCompact (K i)) (hv : ∀ i, Convex ℝ (K i)) (hn : ∀ i, (K i).Nonempty) (hcut : Cuts K PP)
    {u v m m' : Pt} {p q p' q' a b : ℝ} (hC : Comb u v m m' p q p' q')
    (ha : Cost K PP 4 (Below u a)) (hb : Cost K PP 4 (Below v b))
    (ha' : Cost K PP 4 (Above u a)) (hb' : Cost K PP 4 (Above v b))
    (g1 : ¬ Cost K PP 11 (Gap u m)) (g2 : ¬ Cost K PP 11 (Gap m' v)) :
    ∃ x, Free K u v x ∧ a ≤ ev u x ∧ b ≤ ev v x ∧
      Cost K PP 4 (Below u (ev u x)) ∧ Cost K PP 4 (Below v (ev v x)) := by
  have hS := hC.swap
  obtain ⟨hp, hq, hp', hq', hpq, hcr, hm, hm'⟩ := hC
  obtain ⟨x, hx, hxa, hxb, hmin⟩ := h6 ι K hc hn u v (p + p') (q + q') a b hcr (by positivity) (by positivity)
  refine ⟨x, hx, hxa, hxb, ?_, ?_⟩
  · rcases hxa.eq_or_lt with h | h
    · rw [← h]; exact ha
    · obtain ⟨i, α, β, h1, h2, h3, h4⟩ := h7 ι K hc hv u v x p' q' a hcr hp' hq' hx h (by
        intro y hy hya hyv hyl
        by_contra hlt
        push Not at hlt
        have := hmin y hy hya (hxb.trans hyv)
        have e1 : q' * (ev v y - ev v x) = p' * (ev u x - ev u y) := by linarith
        have e2 : 0 ≤ p * (ev u y - ev u x) + q * (ev v y - ev v x) := by linarith
        have e3 : 0 ≤ q' * (p * (ev u y - ev u x) + q * (ev v y - ev v x)) := by positivity
        have e4 : q' * (p * (ev u y - ev u x) + q * (ev v y - ev v x)) = (p * q' - p' * q) * (ev u y - ev u x) := by
          linear_combination q * e1
        nlinarith [mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hlt)])
      exact h8 ι K PP hv hcut u v x p' q' b α β i hcr hp' hq' hx hxb hb' (by rwa [← hm']) h1 h2 h3 h4
  · obtain ⟨hp, hq, hp', hq', hpq, hcr, hm', hm⟩ := hS
    rcases hxb.eq_or_lt with h | h
    · rw [← h]; exact hb
    · obtain ⟨i, α, β, h1, h2, h3, h4⟩ := h7 ι K hc hv v u x q p b hcr hp' hq' hx.symm h (by
        intro y hy hya hyv hyl
        by_contra hlt
        push Not at hlt
        have := hmin y hy.symm (hxa.trans hyv) hya
        have e1 : p * (ev u y - ev u x) = q * (ev v x - ev v y) := by linarith
        have e2 : 0 ≤ p' * (ev u y - ev u x) + q' * (ev v y - ev v x) := by linarith
        have e3 : 0 ≤ p * (p' * (ev u y - ev u x) + q' * (ev v y - ev v x)) := by positivity
        have e4 : p * (p' * (ev u y - ev u x) + q' * (ev v y - ev v x)) = (p * q' - p' * q) * (ev v y - ev v x) := by
          linear_combination p' * e1
        nlinarith [mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hlt)])
      exact h8 ι K PP hv hcut v u x _ _ a α β i hcr hp' hq' hx.symm hxa ha' (by
        rw [← hm]; exact fun h => g1 (h.mono le_rfl fun P _ hP => hP.symm)) h1 h2 h3 h4

theorem m2 : M2 := by
  classical
  intro ι inst K PP hc hn x S T hd
  have aux (U : Set Pt) (h : ¬ Cost K PP 3 (Ends U)) :
      ∃ z, ∀ i, x ∉ K i → Disjoint (K i) U → z ∈ K i := by
    let s := Finset.univ.filter (fun i ↦ x ∉ K i ∧ Disjoint (K i) U)
    have hel : (⋂ i ∈ s, K i).Nonempty := by
      apply Convex.helly_theorem' (fun i _ ↦ hc i)
      intro J hs hj
      have hj' : J.card ≤ 3 := by simpa [Pt, Module.finrank_prod] using hj
      by_contra hno
      apply h
      refine ⟨J,hj',fun p _ hp ↦ ?_⟩
      have avoid (z : Pt) (hz : z ∈ U) (i) (hi : i ∈ J) : z ∉ K i :=
        fun hzi ↦ Set.disjoint_left.mp (Finset.mem_filter.mp (hs hi)).2.2 hzi hz
      have miss (z : Pt) : ∃ i ∈ J, z ∉ K i := by
        by_contra! ht
        exact hno ⟨z, Set.mem_iInter₂.mpr ht⟩
      rcases hp with ha | hb
      · obtain ⟨i, hi, he⟩ := miss p.2
        exact ⟨i, hi, avoid p.1 ha i hi, he⟩
      · obtain ⟨i, hi, he⟩ := miss p.1
        exact ⟨i, hi, he, avoid p.2 hb i hi⟩
    obtain ⟨z,hz⟩ := hel
    exact ⟨z, fun i hi hu ↦ Set.mem_iInter₂.mp hz i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hu⟩)⟩
  by_contra! h
  obtain ⟨a,ha⟩ := aux S h.1
  obtain ⟨b,hb⟩ := aux T h.2
  apply hn
  refine ⟨x,a,b,fun i ↦ ?_⟩
  by_cases hx : x ∈ K i
  · exact Or.inl hx
  exact Or.inr ((hd i hx).imp (ha i hx) (hb i hx))

lemma cr_inj {u v : Pt} (h : cr u v ≠ 0) {x y : Pt} (h1 : ev u x = ev u y) (h2 : ev v x = ev v y) : x = y := by
  have e1 : cr u v * (x.1 - y.1) = 0 := by
    unfold ev at h1 h2; unfold cr; linear_combination v.2 * h1 - u.2 * h2
  have e2 : cr u v * (x.2 - y.2) = 0 := by
    unfold ev at h1 h2; unfold cr; linear_combination u.1 * h2 - v.1 * h1
  rcases mul_eq_zero.mp e1 with h' | h'
  · exact absurd h' h
  rcases mul_eq_zero.mp e2 with h'' | h''
  · exact absurd h'' h
  exact Prod.ext (by linarith) (by linarith)

lemma seg_mem {K : Set Pt} (hK : Convex ℝ K) {a b : Pt} (ha : a ∈ K) (hb : b ∈ K) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : 0 < s + t) :
    ∃ c ∈ K, ∀ n, (s + t) * ev n c = s * ev n a + t * ev n b := by
  refine ⟨(s / (s + t)) • a + (t / (s + t)) • b, hK ha hb (by positivity) (by positivity) (by field_simp), ?_⟩
  intro n
  rw [ev_add, ev_smul, ev_smul]
  field_simp

theorem m6 : M6 := by
  intro K hK u v x a b z A B hcr hA hB ha hb hz a1 a2 b1 b2 z1 z2
  -- coordinates relative to x
  set a₁ := ev u a - ev u x with ha₁
  set a₂ := ev v a - ev v x with ha₂
  set b₁ := ev u b - ev u x with hb₁
  set b₂ := ev v b - ev v x with hb₂
  set z₁ := ev u z - ev u x with hz₁
  set z₂ := ev v z - ev v x with hz₂
  have h1 : a₁ ≤ 0 := by linarith
  have h2 : 0 ≤ A * a₁ + B * a₂ := by rw [ha₁, ha₂]; linarith
  have h3 : b₂ ≤ 0 := by linarith
  have h4 : 0 ≤ A * b₁ + B * b₂ := by rw [hb₁, hb₂]; linarith
  have h5 : z₁ ≤ 0 := by linarith
  have h6 : z₂ ≤ 0 := by linarith
  have a2pos : 0 ≤ a₂ := by
    by_contra h; push Not at h; nlinarith [mul_neg_of_pos_of_neg hB h, mul_nonpos_of_nonneg_of_nonpos hA.le h1]
  have b1pos : 0 ≤ b₁ := by
    by_contra h; push Not at h; nlinarith [mul_neg_of_pos_of_neg hA h, mul_nonpos_of_nonneg_of_nonpos hB.le h3]
  rcases a2pos.eq_or_lt with h | a2pos
  · have : a₁ = 0 := by
      rw [← h] at h2
      have : 0 ≤ a₁ := by by_contra h'; push Not at h'; nlinarith [mul_neg_of_pos_of_neg hA h']
      linarith
    have : a = x := cr_inj hcr (by linarith) (by linarith)
    rwa [← this]
  rcases b1pos.eq_or_lt with h | b1pos
  · have : b₂ = 0 := by
      rw [← h] at h4
      have : 0 ≤ b₂ := by by_contra h'; push Not at h'; nlinarith [mul_neg_of_pos_of_neg hB h']
      linarith
    have : b = x := cr_inj hcr (by linarith) (by linarith)
    rwa [← this]
  have key : 0 ≤ b₁ * a₂ - a₁ * b₂ := by
    have e1 : 0 ≤ b₁ * (A * a₁ + B * a₂) := by positivity
    have e2 : 0 ≤ (-a₁) * (A * b₁ + B * b₂) := mul_nonneg (by linarith) h4
    have e3 : 0 ≤ B * (b₁ * a₂ - a₁ * b₂) := by nlinarith
    exact (mul_nonneg_iff_of_pos_left hB).mp e3
  have key2 : b₁ * z₂ - z₁ * b₂ ≤ 0 := by nlinarith [mul_nonneg_of_nonpos_of_nonpos h5 h3, mul_nonpos_of_nonneg_of_nonpos b1pos.le h6]
  obtain ⟨c, hc, ec⟩ := seg_mem hK ha hb b1pos.le (neg_nonneg.mpr h1) (by linarith)
  obtain ⟨c', hc', ec'⟩ := seg_mem hK hz hb b1pos.le (neg_nonneg.mpr h5) (by linarith)
  have eu : ev u c = ev u x := by
    have := ec u
    have h0 : (b₁ + -a₁) * (ev u c - ev u x) = 0 := by linear_combination this - b₁ * ha₁ + a₁ * hb₁
    rcases mul_eq_zero.mp h0 with h | h <;> linarith
  have eu' : ev u c' = ev u x := by
    have := ec' u
    have h0 : (b₁ + -z₁) * (ev u c' - ev u x) = 0 := by linear_combination this - b₁ * hz₁ + z₁ * hb₁
    rcases mul_eq_zero.mp h0 with h | h <;> linarith
  have ev1 : 0 ≤ ev v c - ev v x := by
    have := ec v
    have h0 : (b₁ + -a₁) * (ev v c - ev v x) = b₁ * a₂ - a₁ * b₂ := by linear_combination this - b₁ * ha₂ + a₁ * hb₂
    rw [← h0] at key
    exact (mul_nonneg_iff_of_pos_left (by linarith)).mp key
  have ev2 : 0 ≤ ev v x - ev v c' := by
    have := ec' v
    have h0 : (b₁ + -z₁) * (ev v x - ev v c') = -(b₁ * z₂ - z₁ * b₂) := by
      linear_combination -this + b₁ * hz₂ - z₁ * hb₂
    have : 0 ≤ (b₁ + -z₁) * (ev v x - ev v c') := by linarith
    exact (mul_nonneg_iff_of_pos_left (by linarith)).mp this
  rcases (add_nonneg ev2 ev1).eq_or_lt with h | h
  · have : c = x := cr_inj hcr eu (by linarith)
    rwa [← this]
  · obtain ⟨d, hd, ed⟩ := seg_mem hK hc hc' ev2 ev1 h
    have e1 : ev u d = ev u x := by
      have := ed u
      rw [eu, eu'] at this
      have h0 : (ev v x - ev v c' + (ev v c - ev v x)) * (ev u d - ev u x) = 0 := by linear_combination this
      rcases mul_eq_zero.mp h0 with h' | h' <;> linarith
    have e2 : ev v d = ev v x := by
      have := ed v
      have h0 : (ev v x - ev v c' + (ev v c - ev v x)) * (ev v d - ev v x) = 0 := by linear_combination this
      rcases mul_eq_zero.mp h0 with h' | h' <;> linarith
    have : d = x := cr_inj hcr e1 e2
    rwa [← this]

lemma ev_continuous (n : Pt) : Continuous (ev n) := by
  unfold ev; fun_prop

lemma exists_pos_le {ι : Type} [Fintype ι] (η : ι → ℝ) (h : ∀ i, 0 < η i) (c : ℝ) (hc : 0 < c) :
    ∃ ε, 0 < ε ∧ ε ≤ c ∧ ∀ i, ε ≤ η i := by
  by_cases hι : Nonempty ι
  · obtain ⟨i, hi⟩ := Finite.exists_min η
    exact ⟨min (η i) c, lt_min (h i) hc, min_le_right _ _, fun j => (min_le_left _ _).trans (hi j)⟩
  · exact ⟨c, hc, le_rfl, fun i => (hι ⟨i⟩).elim⟩

/-- a member avoiding the open cone behind an extremal point -/
lemma touching {ι : Type} [Fintype ι] (K : ι → Set Pt) (hK : ∀ i, Convex ℝ (K i)) (u v x : Pt) (p q a : ℝ)
    (hcr : cr u v ≠ 0) (hp : 0 < p) (hq : 0 < q) (hx : Free K u v x) (ha : a < ev u x)
    (hmin : ∀ y, Free K u v y → a ≤ ev u y → ev v x ≤ ev v y →
      p * ev u y + q * ev v y = p * ev u x + q * ev v x → ev u x ≤ ev u y) :
    ∃ i, ∀ y ∈ K i, ev u y < ev u x → p * ev u x + q * ev v x ≤ p * ev u y + q * ev v y := by
  by_contra hcon
  push Not at hcon
  choose y hyK hy1 hy2 using hcon
  choose z hzK hz1 hz2 using hx
  obtain ⟨ε, hε, hεa, hεη⟩ := exists_pos_le (fun i => ev u x - ev u (y i)) (fun i => sub_pos.mpr (hy1 i))
    (ev u x - a) (sub_pos.mpr ha)
  obtain ⟨w, w1, w2⟩ := cr_solve u v hcr (ev u x - ε) (ev v x + ε * p / q)
  have h1 := hmin w (fun i => ?_) (by rw [w1]; linarith) (by rw [w2]; have : 0 < ε * p / q := by positivity
                                                             linarith) (by rw [w1, w2]; field_simp; ring)
  · rw [w1] at h1; linarith
  · have hη : 0 < ev u x - ev u (y i) := sub_pos.mpr (hy1 i)
    have hle := hεη i
    obtain ⟨c, hc, ec⟩ := seg_mem (hK i) (hzK i) (hyK i) (s := ev u x - ev u (y i) - ε) (t := ε)
      (by linarith) hε.le (by linarith)
    refine ⟨c, hc, ?_, ?_⟩
    · rw [w1]
      have h2 := ec u
      have h3 : (ev u x - ev u (y i) - ε + ε) * (ev u x - ε - ev u c) =
          (ev u x - ev u (y i) - ε) * (ev u x - ev u (z i)) := by linear_combination -h2
      have h4 : 0 ≤ (ev u x - ev u (y i) - ε + ε) * (ev u x - ε - ev u c) := by
        rw [h3]; exact mul_nonneg (by linarith) (by linarith [hz1 i])
      have := (mul_nonneg_iff_of_pos_left (by linarith)).mp h4
      linarith
    · rw [w2]
      have h2 := ec v
      have h5 : q * (ev v (y i) - ev v x) ≤ p * (ev u x - ev u (y i)) := by linarith [hy2 i]
      have h3 : q * ((ev u x - ev u (y i) - ε + ε) * (ev v x + ε * p / q - ev v c)) =
          q * ((ev u x - ev u (y i) - ε) * (ev v x - ev v (z i))) +
            ε * (p * (ev u x - ev u (y i)) - q * (ev v (y i) - ev v x)) := by
        have : q * (ε * p / q) = ε * p := by field_simp
        linear_combination -q * h2 + (ev u x - ev u (y i)) * this
      have h4 : 0 ≤ q * ((ev u x - ev u (y i) - ε + ε) * (ev v x + ε * p / q - ev v c)) := by
        rw [h3]
        have e1 : 0 ≤ (ev u x - ev u (y i) - ε) * (ev v x - ev v (z i)) :=
          mul_nonneg (by linarith) (by linarith [hz2 i])
        have e2 : 0 ≤ ε * (p * (ev u x - ev u (y i)) - q * (ev v (y i) - ev v x)) :=
          mul_nonneg hε.le (by linarith)
        positivity
      have h6 := (mul_nonneg_iff_of_pos_left hq).mp h4
      have := (mul_nonneg_iff_of_pos_left (by linarith)).mp h6
      linarith

/-- separation from an open quadrant -/
lemma support (S : Set Pt) (hS : Convex ℝ S) (hne : S.Nonempty) (s t x : Pt) (hst : cr s t ≠ 0)
    (h : ∀ y ∈ S, ev s y < ev s x → ev t x ≤ ev t y) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
      ∀ z ∈ S, α * ev s x + β * ev t x ≤ α * ev s z + β * ev t z := by
  let U : Set Pt := {y | ev s y < ev s x ∧ ev t y < ev t x}
  have hUo : IsOpen U :=
    (isOpen_lt (ev_continuous s) continuous_const).inter (isOpen_lt (ev_continuous t) continuous_const)
  have hUc : Convex ℝ U := by
    intro y hy z hz a b ha hb hab
    obtain ⟨y1, y2⟩ := hy
    obtain ⟨z1, z2⟩ := hz
    constructor
    · show ev s (a • y + b • z) < _
      rw [ev_add, ev_smul, ev_smul]
      rcases ha.eq_or_lt with h0 | h0
      · have : b = 1 := by linarith
        rw [← h0, this]; linarith
      · have e : a * ev s x + b * ev s x = ev s x := by rw [← add_mul, hab, one_mul]
        linarith [mul_lt_mul_of_pos_left y1 h0, mul_le_mul_of_nonneg_left z1.le hb]
    · show ev t (a • y + b • z) < _
      rw [ev_add, ev_smul, ev_smul]
      rcases ha.eq_or_lt with h0 | h0
      · have : b = 1 := by linarith
        rw [← h0, this]; linarith
      · have e : a * ev t x + b * ev t x = ev t x := by rw [← add_mul, hab, one_mul]
        linarith [mul_lt_mul_of_pos_left y2 h0, mul_le_mul_of_nonneg_left z2.le hb]
  have hd : Disjoint U S := by
    rw [Set.disjoint_left]
    rintro y ⟨y1, y2⟩ hy
    exact absurd (h y hy y1) (not_le.mpr y2)
  obtain ⟨f, κ, h1, h2⟩ := geometric_hahn_banach_open hUc hUo hS hd
  obtain ⟨w₁, a1, a2⟩ := cr_solve s t hst 1 0
  obtain ⟨w₂, b1, b2⟩ := cr_solve s t hst 0 1
  have hf : ∀ z, f z = f w₁ * ev s z + f w₂ * ev t z := by
    intro z
    have : z = (ev s z) • w₁ + (ev t z) • w₂ := by
      apply cr_inj hst
      · rw [ev_add, ev_smul, ev_smul, a1, b1]; ring
      · rw [ev_add, ev_smul, ev_smul, a2, b2]; ring
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  set α := f w₁ with hα
  set β := f w₂ with hβ
  have key : ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ → α * ev s x + β * ev t x - (r₁ * α + r₂ * β) < κ := by
    intro r₁ r₂ hr₁ hr₂
    obtain ⟨y, y1, y2⟩ := cr_solve s t hst (ev s x - r₁) (ev t x - r₂)
    have := h1 y ⟨by rw [y1]; linarith, by rw [y2]; linarith⟩
    rw [hf, y1, y2] at this
    linarith
  have hα0 : 0 ≤ α := by
    by_contra hneg
    push Not at hneg
    have := key ((|κ - (α * ev s x + β * ev t x) + β| + 1) / (-α)) 1
      (div_pos (by positivity) (by linarith)) one_pos
    rw [div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc, show α * (-α)⁻¹ = -1 by
      rw [inv_neg, mul_neg, mul_inv_cancel₀ hneg.ne]] at this
    linarith [le_abs_self (κ - (α * ev s x + β * ev t x) + β)]
  have hβ0 : 0 ≤ β := by
    by_contra hneg
    push Not at hneg
    have := key 1 ((|κ - (α * ev s x + β * ev t x) + α| + 1) / (-β)) one_pos
      (div_pos (by positivity) (by linarith))
    rw [div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc, show β * (-β)⁻¹ = -1 by
      rw [inv_neg, mul_neg, mul_inv_cancel₀ hneg.ne]] at this
    linarith [le_abs_self (κ - (α * ev s x + β * ev t x) + α)]
  have hx : α * ev s x + β * ev t x ≤ κ := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < (α * ev s x + β * ev t x - κ) / (α + β + 1) := div_pos (by linarith) (by linarith)
    have := key _ _ hpos hpos
    have e : (α * ev s x + β * ev t x - κ) / (α + β + 1) * (α + β + 1) = α * ev s x + β * ev t x - κ := by
      field_simp
    nlinarith
  refine ⟨α, β, hα0, hβ0, ?_, fun z hz => ?_⟩
  · rcases (add_nonneg hα0 hβ0).eq_or_lt with h0 | h0
    · exfalso
      have e1 : α = 0 := by linarith
      have e2 : β = 0 := by linarith
      obtain ⟨z, hz⟩ := hne
      have h3 := h2 z hz
      have h4 := key 1 1 one_pos one_pos
      rw [hf, e1, e2] at h3
      rw [e1, e2] at h4
      linarith
    · exact h0
  · have := h2 z hz
    rw [hf] at this
    linarith

theorem m8 : M8 := by
  intro ι _ K _ hK u v x p q a hcr hp hq hx ha hmin
  obtain ⟨i, hi⟩ := touching K hK u v x p q a hcr hp hq hx ha hmin
  have hcr' : cr u (p • u + q • v) ≠ 0 := by
    have : cr u (p • u + q • v) = q * cr u v := by
      simp only [cr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [this]; exact mul_ne_zero hq.ne' hcr
  obtain ⟨z, hz, -⟩ := hx i
  obtain ⟨α, β, h1, h2, h3, h4⟩ := support (K i) (hK i) ⟨z, hz⟩ u (p • u + q • v) x hcr' (by
    intro y hy hlt
    rw [comb_ev, comb_ev]; exact hi y hy hlt)
  refine ⟨i, α, β, h1, h2, h3, fun z hz => ?_⟩
  have := h4 z hz
  rwa [comb_ev, comb_ev] at this

lemma ev_linear (u : Pt) : IsLinearMap ℝ (ev u) :=
  ⟨ev_add u, fun r x ↦ ev_smul u x r⟩

lemma slice_mem {K : Set Pt} (hK : Convex ℝ K) {y z : Pt} (hy : y ∈ K) (hz : z ∈ K)
    (u : Pt) (c : ℝ) (hl : ev u y ≤ c) (hr : c ≤ ev u z) : ∃ x ∈ K, ev u x = c := by
  rcases hl.eq_or_lt with e | e
  · exact ⟨y,hy,e⟩
  have hs : 0 < ev u z - c + (c - ev u y) := by linarith
  obtain ⟨x,hx,h⟩ := seg_mem hK hy hz (sub_nonneg.mpr hr) (sub_nonneg.mpr hl) hs
  refine ⟨x,hx,mul_left_cancel₀ hs.ne' ?_⟩
  linear_combination h u

/-- A support at the rightmost point in a slice of a finite hull. -/
lemma slice_support (V : Finset Pt) (u w x : Pt) (c : ℝ) (hx : ev u x = c)
    (hm : ∀ z ∈ convexHull ℝ (V : Set Pt), ev u z = c → ev w z ≤ ev w x) :
    ∃ b : ℝ, ∀ z ∈ convexHull ℝ (V : Set Pt),
      ev (w + b • u) z ≤ ev (w + b • u) x := by
  classical
  let f := fun z ↦ (ev w z - ev w x) / (c - ev u z)
  let L := V.filter fun z ↦ ev u z < c
  let R := V.filter fun z ↦ c < ev u z
  have cross (y) (hy : y ∈ L) (z) (hz : z ∈ R) : f y ≤ f z := by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hy
    obtain ⟨h3,h4⟩ := Finset.mem_filter.mp hz
    have hs : 0 < ev u z - c + (c - ev u y) := by linarith
    obtain ⟨q,hq,he⟩ := seg_mem (convex_convexHull ℝ (V : Set Pt))
      (subset_convexHull ℝ _ h1) (subset_convexHull ℝ _ h3)
      (sub_nonneg.mpr h4.le) (sub_nonneg.mpr h2.le) hs
    have hq' : ev u q = c := by
      apply mul_left_cancel₀ hs.ne'
      linear_combination he u
    have eq : f z = (ev w x - ev w z) / (ev u z - c) := by
      unfold f; rw [← neg_sub (ev w z) (ev w x), ← neg_sub c (ev u z), neg_div_neg_eq]
    rw [eq]
    apply (div_le_div_iff₀ (sub_pos.mpr h2) (sub_pos.mpr h4)).mpr
    linarith only [he w, mul_le_mul_of_nonneg_left (hm q hq hq') hs.le]
  have sep : ∃ b, (∀ y ∈ L, f y ≤ b) ∧ (∀ z ∈ R, b ≤ f z) := by
    by_cases h : L.Nonempty
    · obtain ⟨y,hy,hmax⟩ := Finset.exists_max_image _ f h
      exact ⟨f y,hmax,cross y hy⟩
    by_cases h' : R.Nonempty
    · obtain ⟨z,_,hmin⟩ := Finset.exists_min_image _ f h'
      exact ⟨f z,fun y hy ↦ (h ⟨y,hy⟩).elim,hmin⟩
    exact ⟨0,fun y hy ↦ (h ⟨y,hy⟩).elim,fun z hz ↦ (h' ⟨z,hz⟩).elim⟩
  obtain ⟨b,hb,hb'⟩ := sep
  refine ⟨b,?_⟩
  apply convexHull_min _ (convex_halfSpace_le (ev_linear (w + b • u)) _)
  intro z hz
  change ev (w + b • u) z ≤ ev (w + b • u) x
  rw [add_ev,smul_ev,add_ev,smul_ev,hx]
  rcases lt_trichotomy (ev u z) c with h | h | h
  · have := (div_le_iff₀ (sub_pos.mpr h)).mp (hb z (Finset.mem_filter.mpr ⟨hz,h⟩))
    linarith
  · rw [h]
    exact add_le_add_left (hm z (subset_convexHull ℝ _ hz) h) _
  · have := (le_div_iff_of_neg (sub_neg.mpr h)).mp (hb' z (Finset.mem_filter.mpr ⟨hz,h⟩))
    linarith

lemma miss_one {ι : Type} {K : ι → Set Pt} (PP : Set (Pt × Pt))
    (R : Pt → Prop) (i : ι) (hn : ¬ ∃ z ∈ K i, R z) :
    Cost K PP 4 (fun P ↦ R P.1 ∧ R P.2) := by
  apply (Cost.miss K PP i).mono (by decide)
  exact fun P _ h ↦ ⟨fun h1 ↦ hn ⟨_,h1,h.1⟩, fun h2 ↦ hn ⟨_,h2,h.2⟩⟩

set_option maxHeartbeats 800000 in
theorem m3 : M3 := by
  classical
  intro ι inst hi V PP _ hc u c hne
  let K := hull V
  have cv (i) : Convex ℝ (K i) := convex_convexHull ℝ _
  by_contra! h
  have hs (i) : (K i ∩ {y | ev u y = c}).Nonempty := by
    have hl : ∃ z ∈ K i, ev u z ≤ c := by
      by_contra he
      exact h.1 (miss_one (K := K) PP (fun z ↦ ev u z ≤ c) i he)
    have hr : ∃ z ∈ K i, c ≤ ev u z := by
      by_contra he
      exact h.2 (miss_one (K := K) PP (fun z ↦ c ≤ ev u z) i he)
    obtain ⟨y,hy,hl⟩ := hl
    obtain ⟨z,hz,hr⟩ := hr
    exact slice_mem (cv i) hy hz u c hl hr
  let w : Pt := (-u.2,u.1)
  have hw : cr u w ≠ 0 := by
    intro he
    simp only [cr,w] at he
    apply hne
    exact Prod.ext (show u.1 = 0 by nlinarith [sq_nonneg u.2])
      (show u.2 = 0 by nlinarith [sq_nonneg u.1])
  have ex (i) : ∃ y ∈ K i, ev u y = c ∧ ∀ z ∈ K i, ev u z = c → ev w z ≤ ev w y := by
    have hk : IsCompact (K i) := (V i).finite_toSet.isCompact_convexHull ℝ
    obtain ⟨y,⟨hy,hy'⟩,hm⟩ := (hk.inter_right
      (isClosed_eq (ev_continuous u) continuous_const)).exists_isMaxOn (hs i)
        (ev_continuous w).continuousOn
    exact ⟨y,hy,hy',fun z hz hz' ↦ hm ⟨hz,hz'⟩⟩
  choose y hy hu hm using ex
  obtain ⟨a,ha⟩ := Finite.exists_min (fun i ↦ ev w (y i))
  let x := y a
  have hx : ev u x = c := hu a
  obtain ⟨b,hb⟩ := slice_support (V a) u w x c hx (hm a)
  let f := w + b • u
  let S := {z | c ≤ ev u z ∧ ev f z ≤ ev f x}
  let T := {z | ev u z ≤ c ∧ ev f z ≤ ev f x}
  have hd (i) (hn : x ∉ K i) : Disjoint (K i) S ∨ Disjoint (K i) T := by
    simp only [Set.disjoint_left]
    by_contra! he
    obtain ⟨⟨z,hz,hzu,hzf⟩,r,hr,hru,hrf⟩ := he
    obtain ⟨q,⟨hq,hqf⟩,hqu⟩ := slice_mem
      ((cv i).inter (convex_halfSpace_le (ev_linear f) (ev f x)))
      ⟨hr,hrf⟩ ⟨hz,hzf⟩ u c hru hzu
    have hwq : ev w q ≤ ev w x := by
      change ev (w + b • u) q ≤ ev (w + b • u) x at hqf
      simpa only [add_ev,smul_ev,hqu,hx,add_le_add_iff_right] using hqf
    obtain ⟨r',⟨hr',hr'u⟩,hr'w⟩ := slice_mem
      ((cv i).inter (convex_hyperplane (ev_linear u) c))
      ⟨hq,hqu⟩ ⟨hy i,hu i⟩ w (ev w x) hwq (ha i)
    have eq := cr_inj hw ((show ev u r' = c from hr'u).trans hx.symm) hr'w
    exact hn (eq ▸ hr')
  rcases hc x S T hd with hs' | ht'
  · apply h.2
    refine ((Cost.miss K PP a).union hs').mono le_rfl ?_
    rintro P _ ⟨h1,h2⟩
    by_cases ha1 : P.1 ∈ K a
    · exact Or.inr (Or.inl ⟨h1,hb _ ha1⟩)
    by_cases ha2 : P.2 ∈ K a
    · exact Or.inr (Or.inr ⟨h2,hb _ ha2⟩)
    exact Or.inl ⟨ha1,ha2⟩
  · apply h.1
    refine ((Cost.miss K PP a).union ht').mono le_rfl ?_
    rintro P _ ⟨h1,h2⟩
    by_cases ha1 : P.1 ∈ K a
    · exact Or.inr (Or.inl ⟨h1,hb _ ha1⟩)
    by_cases ha2 : P.2 ∈ K a
    · exact Or.inr (Or.inr ⟨h2,hb _ ha2⟩)
    exact Or.inl ⟨ha1,ha2⟩

/-- First level at which the restricted family is no longer cheap. -/
lemma firstHard {ι : Type} {K : ι → Set Pt} {PP : Finset (Pt × Pt)}
    {Q : Pt × Pt → Prop} {m : ℕ} (f : Pt × Pt → ℝ) (h : ¬ Cost K PP m Q) :
    ∃ t, ¬ Cost K PP m (fun P ↦ Q P ∧ f P ≤ t) ∧
      Cost K PP m (fun P ↦ Q P ∧ f P < t) := by
  classical
  have witness (R : Pt × Pt → Prop) (hr : ¬ Cost K PP m R) :
      ∃ p ∈ PP, R p ∧ ∀ q ∈ PP, R q → f q ≤ f p := by
    have hn : (PP.filter R).Nonempty := by
      by_contra e
      apply hr
      refine ⟨∅, by simp, fun p hp hR ↦ (e ⟨p, Finset.mem_filter.mpr ⟨hp,hR⟩⟩).elim⟩
    obtain ⟨p,hp,hd⟩ := Finset.exists_max_image _ f hn
    exact ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2,
      fun q hq hR ↦ hd q (Finset.mem_filter.mpr ⟨hq,hR⟩)⟩
  let R (p : Pt × Pt) := ¬ Cost K PP m (fun q ↦ Q q ∧ f q ≤ f p)
  have hn : (PP.filter R).Nonempty := by
    obtain ⟨p,hp,_,hd⟩ := witness _ h
    exact ⟨p,Finset.mem_filter.mpr ⟨hp, fun hc ↦ h (hc.mono le_rfl
      fun q hq hQ ↦ ⟨hQ, hd q hq hQ⟩)⟩⟩
  obtain ⟨p,hm,hmin⟩ := Finset.exists_min_image _ f hn
  refine ⟨f p,(Finset.mem_filter.mp hm).2,?_⟩
  by_contra he
  obtain ⟨q,hq,hq',hd⟩ := witness _ he
  apply hq'.2.not_ge
  apply hmin q
  refine Finset.mem_filter.mpr ⟨hq,fun hc ↦ he (hc.mono le_rfl ?_)⟩
  exact fun r hr hR ↦ ⟨hR.1,hd r hr hR⟩

theorem m4 : M4 := by
  classical
  intro ι K PP h hn
  have level (n : Pt) : ∃ t, ¬ Cost K PP 4 (fun P ↦ ev n P.1 ≤ t ∧ ev n P.2 ≤ t) ∧
      Cost K PP 4 (Below n t) := by
    obtain ⟨t,ha,hb⟩ := firstHard (fun P ↦ max (ev n P.1) (ev n P.2)) hn
    refine ⟨t, fun hc ↦ ha (hc.mono le_rfl fun _ _ h' ↦ max_le_iff.mp h'.2),
      hb.mono le_rfl fun P _ h' ↦ ⟨trivial, max_lt h'.1 h'.2⟩⟩
  choose L hL using level
  refine ⟨L, fun n hne ↦ ?_⟩
  have ha := (h n (L n) hne).resolve_left (hL n).1
  refine ⟨(hL n).2,ha,?_⟩
  by_contra! hle
  apply (hL (-n)).1
  refine ha.mono le_rfl ?_
  rintro P _ ⟨h1,h2⟩
  rw [neg_ev] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Sweep through covectors of the form (1,t). -/
noncomputable def slope (P : Pt × Pt) := (P.2.1 - P.1.1) / (P.1.2 - P.2.2)

def remains (t : ℝ) (P : Pt × Pt) : Prop := P.1.2 ≠ P.2.2 ∧ t ≤ slope P

lemma slope_diff {P : Pt × Pt} (h : P.1.2 ≠ P.2.2) (t : ℝ) :
    ev (1,t) P.1 - ev (1,t) P.2 = (t - slope P) * (P.1.2 - P.2.2) := by
  have h0 := sub_ne_zero.mpr h
  simp only [slope,ev,sub_mul,div_mul_cancel₀ _ h0]
  ring

lemma slope_gap (P : Pt × Pt) (s t : ℝ) (h : remains s P) (ht : slope P ≤ t) :
    Gap (1,s) (1,t) P := by
  have a := sub_nonpos.mpr h.2
  have b := sub_nonneg.mpr ht
  rcases le_total 0 (P.1.2 - P.2.2) with hp | hp
  · exact Or.inl ⟨sub_nonpos.mp ((slope_diff h.1 s).trans_le
      (mul_nonpos_of_nonpos_of_nonneg a hp)), sub_nonneg.mp
      ((mul_nonneg b hp).trans_eq (slope_diff h.1 t).symm)⟩
  · exact Or.inr ⟨sub_nonneg.mp ((mul_nonneg_of_nonpos_of_nonpos a hp).trans_eq
      (slope_diff h.1 s).symm),sub_nonpos.mp ((slope_diff h.1 t).trans_le
      (mul_nonpos_of_nonneg_of_nonpos b hp))⟩

lemma slope_end (P : Pt × Pt) (s t : ℝ) (h : remains s P) (ht : t ≤ slope P) :
    Gap (1,s) (-(1,t)) P := by
  unfold Gap
  rw [neg_ev, neg_ev, neg_le_neg_iff, neg_le_neg_iff]
  have aux (r : ℝ) (hr : r ≤ slope P) := sub_nonpos.mpr hr
  rcases le_total 0 (P.1.2 - P.2.2) with hp | hp
  · left
    exact ⟨sub_nonpos.mp ((slope_diff h.1 s).trans_le
      (mul_nonpos_of_nonpos_of_nonneg (aux s h.2) hp)),sub_nonpos.mp
      ((slope_diff h.1 t).trans_le (mul_nonpos_of_nonpos_of_nonneg (aux t ht) hp))⟩
  · right
    exact ⟨sub_nonneg.mp ((mul_nonneg_of_nonpos_of_nonpos (aux s h.2) hp).trans_eq
      (slope_diff h.1 s).symm), sub_nonneg.mp
      ((mul_nonneg_of_nonpos_of_nonpos (aux t ht) hp).trans_eq (slope_diff h.1 t).symm)⟩

def five (a b c d e : ℝ) : ℕ → Pt
  | 0 => (1,a)
  | 1 => (1,b)
  | 2 => (1,c)
  | 3 => (1,d)
  | 4 => (1,e)
  | i+5 => -five a b c d e i

lemma cr_neg_neg (u v : Pt) : cr (-u) (-v) = cr u v := by simp [cr]

lemma five_dirs {a b c d e : ℝ} (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) :
    Dirs (five a b c d e) := by
  refine ⟨fun i ↦ by rw [five], ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j hij hj
    by_cases hi : i < 5
    · interval_cases i <;> interval_cases j <;> simp [five,cr] <;> linarith
    obtain ⟨k,rfl⟩ : ∃ k, i = k + 5 := ⟨i-5, by omega⟩
    obtain ⟨l,rfl⟩ : ∃ l, j = l + 5 := ⟨j-5, by omega⟩
    rw [five, five, cr_neg_neg]
    exact ih k (by omega) l (by omega) (by omega)

/-- Minimize over simultaneous choices of witnesses from the compact sets. -/
theorem m7 : M7 := by
  classical
  intro ι inst K hc hn u v A B a b hcr hA hB
  by_cases hi : Nonempty ι
  · let S : Set (ι → Pt) := {z | ∀ i, z i ∈ K i}
    have hS : IsCompact S := isCompact_pi_infinite hc
    choose z hz using hn
    let L (n : Pt) (c : ℝ) (w : ι → Pt) := max c
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ev n (w i)))
    have hcont (n : Pt) (c : ℝ) : Continuous (L n c) := by
      apply continuous_const.max
      have h := Continuous.finset_sup' (f := fun i (w : ι → Pt) ↦ ev n (w i))
        Finset.univ_nonempty (fun i _ ↦ (ev_continuous n).comp (continuous_apply i))
      convert h using 1
      ext w
      rw [Finset.sup'_apply]
    have hle (n : Pt) (c : ℝ) (w : ι → Pt) (i : ι) : ev n (w i) ≤ L n c w :=
      le_trans (Finset.le_sup' (fun i ↦ ev n (w i)) (Finset.mem_univ i)) (le_max_right _ _)
    obtain ⟨w, hw, hwmin⟩ := hS.exists_isMinOn ⟨z,hz⟩
      (f := fun w ↦ A * L u a w + B * L v b w)
      ((continuous_const.mul (hcont u a)).add (continuous_const.mul (hcont v b))).continuousOn
    obtain ⟨x, hx, hy⟩ := cr_solve u v hcr (L u a w) (L v b w)
    refine ⟨x,fun i ↦ ⟨w i,hw i, hx ▸ hle u a w i, hy ▸ hle v b w i⟩,
      hx ▸ le_max_left _ _, hy ▸ le_max_left _ _, ?_⟩
    intro y hfree ha hb
    choose f hf fu fv using hfree
    rw [hx, hy]
    exact (hwmin (show f ∈ S from hf)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (max_le ha (Finset.sup'_le _ _ fun i _ ↦ fu i)) hA.le)
        (mul_le_mul_of_nonneg_left (max_le hb (Finset.sup'_le _ _ fun i _ ↦ fv i)) hB.le))
  · obtain ⟨x,hx,hy⟩ := cr_solve u v hcr a b
    refine ⟨x, fun i ↦ (hi ⟨i⟩).elim, hx.ge, hy.ge, ?_⟩
    intro y _ ha hb
    rw [hx,hy]
    exact add_le_add (mul_le_mul_of_nonneg_left ha hA.le) (mul_le_mul_of_nonneg_left hb hB.le)

/-- The two regions behind a cut through a free point. -/
lemma cut_regions {ι : Type} {K : ι → Set Pt} {PP : Set (Pt × Pt)}
    (hc : ∀ i, Convex ℝ (K i)) (ht : Cuts K PP) {u v X : Pt} (hn : cr u v ≠ 0)
    (hx : Free K u v X) (g : Pt → ℝ) {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hg : ∀ z, g z = A * ev u z + B * ev v z) :
    Cost K PP 3 (Ends {z | ev u z ≤ ev u X ∧ g X ≤ g z}) ∨
      Cost K PP 3 (Ends {z | ev v z ≤ ev v X ∧ g X ≤ g z}) := by
  apply ht X
  intro i hi
  simp only [Set.disjoint_left,Set.mem_ofPred_eq]
  by_contra! h
  obtain ⟨⟨a,h1,h2,h3⟩,b,h4,h5,h6⟩ := h
  obtain ⟨z,hz,h7,h8⟩ := hx i
  rw [hg,hg] at h3 h6
  exact hi (m6 _ (hc i) u v X a b z A B hn ha hb h1 h4 hz h2 h3 h5 h6 h7 h8)

/-- Orient an escaping pair so its first point has the smaller u and larger v. -/
lemma gap_pair {ι : Type} {K : ι → Set Pt} {PP : Set (Pt × Pt)}
    {u v : Pt} {S : Set Pt} {k l : ℕ} (A B : Pt → Prop)
    (hg : ¬ Cost K PP 11 (Gap u v))
    (ha : Cost K PP k (fun P ↦ A P.1 ∧ A P.2))
    (hb : Cost K PP l (fun P ↦ B P.1 ∧ B P.2)) (hs : Cost K PP 3 (Ends S))
    (hkl : k + l + 3 ≤ 11) :
    ∃ y z, ev u y ≤ ev u z ∧ ev v z ≤ ev v y ∧ ¬ (A y ∧ A z) ∧ ¬ (B y ∧ B z) ∧ y ∉ S := by
  classical
  by_contra he
  apply hg
  refine ((ha.union hb).union hs).mono hkl ?_
  intro P _ hP
  by_cases h : (A P.1 ∧ A P.2) ∨ (B P.1 ∧ B P.2)
  · exact Or.inl h
  obtain ⟨h1,h2⟩ := not_or.mp h
  right
  rcases hP with ⟨le1,le2⟩ | ⟨le1,le2⟩
  · exact Or.inl (Classical.byContradiction fun hy ↦ he ⟨P.1,P.2,le1,le2,h1,h2,hy⟩)
  · exact Or.inr (Classical.byContradiction fun hy ↦ he ⟨P.2,P.1,le1,le2,
      fun h' ↦ h1 h'.symm,fun h' ↦ h2 h'.symm,hy⟩)

lemma gap_rev {ι : Type} {K : ι → Set Pt} {PP : Set (Pt × Pt)} {u v : Pt}
    (hg : ¬ Cost K PP 11 (Gap u v)) : ¬ Cost K PP 11 (Gap v u) :=
  fun h ↦ hg (h.mono le_rfl fun _ _ hp ↦ hp.symm)

lemma other_coord {u v y z : Pt} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h1 : ev v y ≤ ev v z) (h2 : ev (p • u + q • v) z ≤ ev (p • u + q • v) y) :
    ev u z ≤ ev u y := by
  rw [comb_ev,comb_ev] at h2
  apply le_of_mul_le_mul_left _ hp
  linarith only [h2,mul_le_mul_of_nonneg_left h1 hq.le]

theorem m9 : M9 := by
  classical
  intro ι K PP hc ht u v x p q b α β i hn hp hq hx hb hb' hg hα hβ hpos hi
  rcases hβ.eq_or_lt with he | he
  · subst β
    have key (z : Pt) (hz : ev u z < ev u x) : z ∉ K i := by
      intro hzi
      have ha : 0 < α := by linarith
      linarith only [hi z hzi,mul_lt_mul_of_pos_left hz ha]
    exact (Cost.miss K PP i).mono (by decide) fun _ _ h ↦ ⟨key _ h.1,key _ h.2⟩
  let g (z : Pt) := α * ev u z + β * (p * ev u z + q * ev v z)
  rcases cut_regions hc ht hn hx g
      (show 0 < α + β * p by positivity) (show 0 < β * q by positivity)
      (fun z ↦ by unfold g; ring) with h | h
  · refine ((Cost.miss K PP i).union h).mono le_rfl ?_
    intro P _ hP
    by_cases a : P.1 ∈ K i
    · exact Or.inr (Or.inl ⟨hP.1.le,hi _ a⟩)
    by_cases b' : P.2 ∈ K i
    · exact Or.inr (Or.inr ⟨hP.2.le,hi _ b'⟩)
    exact Or.inl ⟨a,b'⟩
  · exfalso
    obtain ⟨y,z,h1,h2,h3,h4,h5⟩ := gap_pair (fun w ↦ w ∉ K i) (fun w ↦ b ≤ ev v w)
      (gap_rev hg) (Cost.miss K PP i) hb' h (by decide)
    have h6 := other_coord hp hq h1 h2
    have hv : ev v y ≤ ev v x := by
      by_contra! hv
      exact h4 ⟨hb.trans hv.le,hb.trans (hv.le.trans h1)⟩
    apply h5
    refine ⟨hv,?_⟩
    by_cases hy : y ∈ K i
    · exact hi _ hy
    have hz : z ∈ K i := Classical.byContradiction fun hh ↦ h3 ⟨hy,hh⟩
    rw [comb_ev,comb_ev] at h2
    exact (hi _ hz).trans (add_le_add (mul_le_mul_of_nonneg_left h6 hα)
      (mul_le_mul_of_nonneg_left h2 hβ))

theorem m10 : M10 := by
  intro ι K PP hc ht u v m m' X p q p' q' c hC hx hu hv hm hg hg'
  obtain ⟨hp,hq,hp',hq',hdet,hn,rfl,rfl⟩ := hC
  by_contra! hlt
  rw [comb_ev] at hlt
  obtain ⟨x,hxu,hxv⟩ := cr_solve u v hn (ev u X) ((c - p * ev u X) / q)
  have hv' : ev v X ≤ ev v x := by rw [hxv,le_div_iff₀ hq]; linarith
  have hxc : ev (p • u + q • v) x = c := by
    rw [comb_ev,hxu,hxv]; field_simp; ring
  rcases cut_regions hc ht hn (hx.mono hxu.ge hv') (ev (p • u + q • v))
      hp hq (fun z ↦ comb_ev _ _ _ _ _) with h | h
  · obtain ⟨y,z,h1,h2,h3,h4,h5⟩ := gap_pair (fun w ↦ ev u X ≤ ev u w)
      (fun w ↦ ev (p • u + q • v) w < c) hg hu hm h (by decide)
    apply h5
    rw [Set.mem_ofPred_eq,hxu,hxc]
    constructor
    · by_contra! he; exact h3 ⟨he.le,he.le.trans h1⟩
    · by_contra! he; exact h4 ⟨he,h2.trans_lt he⟩
  · obtain ⟨y,z,h1,h2,h3,h4,h5⟩ := gap_pair (fun w ↦ ev v X ≤ ev v w)
      (fun w ↦ ev (p • u + q • v) w < c) (gap_rev hg') hv hm h (by decide)
    have h6 : ev (p • u + q • v) z ≤ ev (p • u + q • v) y := by
      rw [comb_ev,comb_ev] at h2 ⊢
      apply le_of_mul_le_mul_left _ hp'
      linarith only [mul_le_mul_of_nonneg_left h2 hp.le,
        mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hdet.le)]
    apply h5
    rw [Set.mem_ofPred_eq,hxc]
    constructor
    · by_contra! he; exact h3 ⟨hv'.trans he.le,hv'.trans (he.le.trans h1)⟩
    · by_contra! he; exact h4 ⟨he,h6.trans_lt he⟩

/-- On the cycle of length five with step two, some non-increase is followed
by a non-decrease. -/
lemma cycle_turn (w : ℕ → ℝ) (hw : ∀ i, w (i + 5) = w i) :
    ∃ i, w (i+1) ≤ w i ∧ w (i+2) ≤ w (i+3) := by
  by_contra! h
  have dec (i) (hi : w (i+1) ≤ w i) : False := by
    have h2 := h i hi
    have h4 := h (i+2) h2.le
    have h6 := h (i+4) h4.le
    have h8 := h (i+6) h6.le
    have hh (j : ℕ) : w (i+(j+5)) = w (i+j) := by rw [← Nat.add_assoc,hw]
    change w (i+5) < w (i+4) at h4
    change w (i+7) < w (i+6) at h6
    change w (i+9) < w (i+8) at h8
    rw [hw] at h4
    rw [hh 2,hh 1] at h6
    rw [hh 4,hh 3] at h8
    exact (lt_irrefl _ (h4.trans (h8.trans (h2.trans (h6.trans_le hi)))))
  have inc (i : ℕ) : w i < w (i+1) := lt_of_not_ge (dec i)
  have hl : w 0 < w (0+5) :=
    (inc 0).trans ((inc 1).trans ((inc 2).trans ((inc 3).trans (inc 4))))
  rw [hw] at hl
  exact (lt_irrefl _ hl)

/-- A bound on opposite terms from their sum and their common upper bound. -/
lemma pent_pair {x y d e h : ℝ} (hx : x ≤ d) (hy : y ≤ d) (he : h < e)
    (hs : x + y = d + e - h) : 0 < x ∧ 0 < y ∧ d * (e - h) ≤ x * y := by
  refine ⟨by linarith,by linarith,?_⟩
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
    congrArg (fun z : ℝ ↦ d * z) hs]

lemma pent_bound {e u v h a b : ℝ} (he : 0 < e) (hu : 0 < u)
    (_hh : 0 < h) (ha : 0 < a) (hb : 0 < b)
    (hd : e * u = a * b + v) (hle : u * h ≤ v) :
    h < e ∧ h * (a * b) ≤ v * (e - h) := by
  constructor
  · apply lt_of_mul_lt_mul_left _ hu.le
    linarith only [hd,hle,mul_pos ha hb]
  · linarith only [mul_le_mul_of_nonneg_right hle he.le,congrArg (fun z : ℝ ↦ h * z) hd]

theorem m11 : M11 := by
  intro E H a ep hp ap e h D hL hR hs
  let w (i : ℕ) := E (i+2) * H i
  have wp (i) : w (i+5) = w i := by
    unfold w; rw [show i+5+2 = i+2+5 by omega,ep,hp]
  obtain ⟨i,hl,hr⟩ := cycle_turn w wp
  change E (i+3) * H (i+1) ≤ E (i+2) * H i at hl
  change E (i+4) * H (i+2) ≤ E (i+5) * H (i+3) at hr
  rw [ep] at hr
  have d1 : E (i+1) * E (i+3) = H (i+2) * H (i+3) + E (i+2) * H i := by
    have hd := D (i+1)
    rw [show i+1+4 = i+5 by omega,hp,mul_comm (H i)] at hd
    exact hd
  have d2 : E (i+1) * E (i+4) = H i * H (i+1) + E i * H (i+3) := by
    have hd := D (i+4)
    rw [show i+4+2 = i+1+5 by omega,ep,hp,hp,
      show i+4+4 = i+3+5 by omega,hp,ep,mul_comm (H (i+3)),mul_comm (E (i+4))] at hd
    exact hd
  obtain ⟨h1,b1⟩ := pent_bound (e _) (e _) (h _) (h _) (h _) d1 hl
  obtain ⟨h2,b2⟩ := pent_bound (e _) (e _) (h _) (h _) (h _) d2 hr
  have hl' : a (i+6) ≤ E i := by simpa only [ep] using hL (i+5)
  have hr' : a (i+7) ≤ E (i+2) := by simpa only [ep] using hR (i+2+5)
  obtain ⟨a1,a6,p1⟩ := pent_pair (hL i) hl' h1 (hs i)
  obtain ⟨a2,a7,p2⟩ := pent_pair (hR (i+2)) hr' h2 (by rw [add_comm (E (i+2))]; exact hs (i+1))
  have goal : (H (i+1) * H (i+2)) * (H (i+1) * H (i+2)) ≤
      (a (i+1) * a (i+2)) * (a (i+6) * a (i+7)) := by
    have both := mul_le_mul b1 b2 (mul_pos (h _) (mul_pos (h _) (h _))).le
      ((mul_pos (h _) (mul_pos (h _) (h _))).le.trans b1)
    have both' := mul_le_mul p1 p2 (mul_pos (e _) (sub_pos.mpr h2)).le
      (mul_pos a1 a6).le
    apply le_of_mul_le_mul_left _ (mul_pos (h i) (h (i+3)))
    linarith only [both, mul_le_mul_of_nonneg_left both' (mul_pos (h i) (h (i+3))).le]
  by_cases hgood : H (i+1) * H (i+2) ≤ a (i+1) * a (i+2)
  · exact ⟨i+1,a1,a2,hgood⟩
  refine ⟨i+1+5,a6,a7,?_⟩
  rw [hp,show i+1+5+1 = i+2+5 by omega,hp]
  by_contra! bad
  exact goal.not_gt (mul_lt_mul_of_pos_right (lt_of_not_ge hgood) (mul_pos a6 a7)
    |>.trans (mul_lt_mul_of_pos_left bad (mul_pos (h _) (h _))))

/-- In this section the normals are scaled so each pair of opposite lines
has unit width in its own coordinate. -/
noncomputable def diagD (n : ℕ → Pt) (j : ℕ) := cr (n j) (n (j+3))
noncomputable def sideD (n : ℕ → Pt) (j : ℕ) := cr (n (j+2)) (n (j+3))
noncomputable def slackD (n : ℕ → Pt) (c : ℕ → ℝ) (j : ℕ) :=
  cr (n j) (n (j+2)) * (1 - c (j+3)) + cr (n j) (n (j+3)) * c (j+2)
    - cr (n (j+2)) (n (j+3)) * c j

lemma det_neg (u v : Pt) : cr u (-v) = cr v u := by
  simp only [cr,Prod.fst_neg,Prod.snd_neg]; ring

lemma det_neg2 (u v : Pt) : cr (-u) (-v) = cr u v := by simp [cr]

lemma det_ev (u v m X : Pt) :
    cr u v * ev m X = cr m v * ev u X + cr u m * ev v X := by
  unfold cr ev; ring

lemma det_four (u v x y : Pt) :
    cr u x * cr v y = cr u v * cr x y + cr u y * cr v x := by
  unfold cr; ring

lemma diag_five {n : ℕ → Pt} (h : Dirs n) (j : ℕ) : diagD n (j+5) = diagD n j := by
  unfold diagD
  rw [show j+5+3 = j+3+5 by omega,h.1 j,h.1 (j+3),det_neg2]

lemma side_five {n : ℕ → Pt} (h : Dirs n) (j : ℕ) : sideD n (j+5) = sideD n j := by
  unfold sideD
  rw [show j+5+3 = j+3+5 by omega,show j+5+2 = j+2+5 by omega,h.1 (j+2),h.1 (j+3),det_neg2]

lemma diag_next {n : ℕ → Pt} (h : Dirs n) (j : ℕ) :
    diagD n (j+3) = cr (n (j+1)) (n (j+3)) := by
  unfold diagD
  rw [show j+3+3 = j+1+5 by omega,h.1 (j+1),det_neg]

lemma side_next {n : ℕ → Pt} (h : Dirs n) (j : ℕ) :
    sideD n (j+3) = cr (n j) (n (j+1)) := by
  unfold sideD
  rw [show j+3+3 = j+1+5 by omega,show j+3+2 = j+5 by omega,h.1 j,h.1 (j+1),det_neg2]

lemma decagon_id {n : ℕ → Pt} (h : Dirs n) (j : ℕ) :
    diagD n j * diagD n (j+6) =
    sideD n (j+3) * sideD n (j+6) + sideD n (j+12) * diagD n (j+3) := by
  rw [show j+6 = j+1+5 by omega,diag_five h,side_five h,
    show j+12 = j+2+5+5 by omega,side_five h,side_five h,side_next h,diag_next h]
  unfold sideD diagD
  rw [show j+2+3 = j+5 by omega,h.1 j,det_neg]
  exact det_four (n j) (n (j+1)) (n (j+3)) (n (j+4))

lemma slack_five {n : ℕ → Pt} {c : ℕ → ℝ} (h : Dirs n) (hc : ∀ j, c (j+5) = 1 - c j)
    (j : ℕ) : slackD n c j + slackD n c (j+5) =
      cr (n j) (n (j+2)) + diagD n j - sideD n j := by
  unfold slackD diagD sideD
  rw [show j+5+3 = j+3+5 by omega,show j+5+2 = j+2+5 by omega,h.1 j,h.1 (j+2),h.1 (j+3),
    hc j,hc (j+2),hc (j+3),det_neg2,det_neg2,det_neg2]
  ring

lemma slack_next {n : ℕ → Pt} {c : ℕ → ℝ} (h : Dirs n) (hc : ∀ j, c (j+5) = 1 - c j)
    (j : ℕ) : slackD n c (j+3) =
      cr (n j) (n (j+3)) * c (j+1) + cr (n (j+1)) (n (j+3)) * (1 - c j)
        - cr (n j) (n (j+1)) * c (j+3) := by
  unfold slackD
  rw [show j+3+2 = j+5 by omega,show j+3+3 = j+1+5 by omega,h.1 j,h.1 (j+1),hc j,hc (j+1),
    det_neg2,det_neg,det_neg]
  ring

lemma slack_ten {n : ℕ → Pt} {c : ℕ → ℝ} (h : Dirs n) (hc : ∀ j, c (j+5) = 1 - c j)
    (j : ℕ) : slackD n c (j+10) = slackD n c j := by
  have p := slack_five h hc (j+5)
  rw [show j+5+2 = j+2+5 by omega,h.1 j,h.1 (j+2),det_neg2,diag_five h,side_five h] at p
  change slackD n c (j+5+5) = _
  linarith only [p,slack_five h hc j]

def beyond (n : ℕ → Pt) (c : ℕ → ℝ) : Prop :=
  ∀ j (X : Pt), ev (n j) X = c j → ev (n (j + 3)) X = c (j + 3) →
    c (j + 1) ≤ ev (n (j + 1)) X ∧ c (j + 2) ≤ ev (n (j + 2)) X

lemma slack_bounds {n : ℕ → Pt} {c : ℕ → ℝ} (h : Dirs n) (hc : ∀ j, c (j+5) = 1 - c j)
    (hb : beyond n c) (j : ℕ) : slackD n c j ≤ cr (n j) (n (j+2)) ∧
        slackD n c (j+3) ≤ cr (n (j+1)) (n (j+3)) := by
  have hp := h.2 j (j+3) (by omega) (by omega)
  obtain ⟨X,hx,hy⟩ := cr_solve _ _ hp.ne' (c j) (c (j+3))
  obtain ⟨h1,h2⟩ := hb j X hx hy
  have p (m) := det_ev (n j) (n (j+3)) m X
  simp only [hx,hy] at p
  constructor
  · unfold slackD
    linarith only [mul_le_mul_of_nonneg_left h2 hp.le,p (n (j+2))]
  · rw [slack_next h hc]
    linarith only [mul_le_mul_of_nonneg_left h1 hp.le,p (n (j+1))]

lemma decagon_choice (h11 : M11) {n : ℕ → Pt} {c : ℕ → ℝ} (h : Dirs n)
    (hc : ∀ j, c (j+5) = 1 - c j) (hb : beyond n c) :
    ∃ j, 0 < slackD n c j ∧ 0 < slackD n c (j+3) ∧
      sideD n j * sideD n (j+3) ≤ slackD n c j * slackD n c (j+3) := by
  let E (i : ℕ) := diagD n (3*i)
  let H (i : ℕ) := sideD n (3*i)
  let a (i : ℕ) := slackD n c (3*i)
  have ep (i) : E (i+5) = E i := by
    unfold E; rw [show 3*(i+5) = 3*i+5+5+5 by omega,diag_five h,diag_five h,diag_five h]
  have hp (i) : H (i+5) = H i := by
    unfold H; rw [show 3*(i+5) = 3*i+5+5+5 by omega,side_five h,side_five h,side_five h]
  have ap (i) : a (i+10) = a i := by
    unfold a; rw [show 3*(i+10) = 3*i+10+10+10 by omega,
      slack_ten h hc,slack_ten h hc,slack_ten h hc]
  have he (i) : 0 < E i := h.2 (3*i) (3*i+3) (by omega) (by omega)
  have hh (i) : 0 < H i := h.2 (3*i+2) (3*i+3) (by omega) (by omega)
  have D (i) : E i * E (i+2) = H (i+1) * H (i+2) + H (i+4) * E (i+1) := by
    unfold E H
    rw [show 3*(i+2) = 3*i+6 by omega,show 3*(i+1) = 3*i+3 by omega,
      show 3*(i+4) = 3*i+12 by omega]
    exact decagon_id h _
  have L (i) : a (i+1) ≤ E i := by
    unfold a E
    rw [show 3*(i+1) = 3*i+3 by omega]
    have b := (slack_bounds h hc hb (3*i+3)).1
    rw [show 3*i+3+2 = 3*i+5 by omega,h.1 (3*i),det_neg] at b
    exact b
  have R (i) : a i ≤ E i := by
    have b := (slack_bounds h hc hb (3*i+7)).2
    rw [show 3*i+7+3 = 3*i+10 by omega,slack_ten h hc,
      show 3*i+7+1 = 3*i+3+5 by omega,show 3*i+10 = 3*i+5+5 by omega,
      h.1 (3*i+3),h.1 (3*i+5),det_neg2,h.1 (3*i),det_neg] at b
    exact b
  have S (i) : a (i+1) + a (i+6) = E i + E (i+1) - H (i+1) := by
    unfold a E H
    rw [show 3*(i+1) = 3*i+3 by omega,show 3*(i+6) = 3*i+3+5+10 by omega,
      slack_ten h hc,slack_five h hc,show 3*i+3+2 = 3*i+5 by omega,h.1 (3*i),det_neg]
    rfl
  obtain ⟨i,hi,hi',hle⟩ := h11 E H a ep hp ap he hh D L R S
  refine ⟨3*i,hi,?_⟩
  unfold a at hi'
  unfold a H at hle
  rw [show 3*(i+1) = 3*i+3 by omega] at hi' hle
  exact ⟨hi',hle⟩

/-- Recover the lengths from determinant-weighted slacks. -/
lemma decagon_unit (h11 : M11) {n : ℕ → Pt} {c : ℕ → ℝ} (h : Dirs n)
    (hc : ∀ j, c (j+5) = 1 - c j) (hb : beyond n c) :
    ∃ j, ∃ Y Z : Pt, ev (n (j+1)) Y = c (j+1) ∧ ev (n j) Y = -c (j+5) ∧
      ev (n (j+2)) Z = c (j+2) ∧ ev (n (j+3)) Z = -c (j+8) ∧
      c (j+3) < ev (n (j+3)) Y ∧ c j < ev (n j) Z ∧
      1 ≤ (ev (n (j+3)) Y - c (j+3)) * (ev (n j) Z - c j) := by
  obtain ⟨j,h1,h2,h3⟩ := decagon_choice h11 h hc hb
  have hp := h.2 j (j+1) (by omega) (by omega)
  have hq := h.2 (j+2) (j+3) (by omega) (by omega)
  obtain ⟨Y,hy,hy'⟩ := cr_solve _ _ hp.ne' (-c (j+5)) (c (j+1))
  obtain ⟨Z,hz,hz'⟩ := cr_solve _ _ hq.ne' (c (j+2)) (-c (j+8))
  refine ⟨j,Y,Z,hy',hy,hz,hz',?_⟩
  have sy : slackD n c (j+3) = cr (n j) (n (j+1)) * (ev (n (j+3)) Y - c (j+3)) := by
    have hh := det_ev (n j) (n (j+3)) (n (j+1)) Y
    rw [hy,hy',hc] at hh
    rw [slack_next h hc]
    linarith only [hh]
  have sz : slackD n c j = cr (n (j+2)) (n (j+3)) * (ev (n j) Z - c j) := by
    have hh := det_ev (n j) (n (j+3)) (n (j+2)) Z
    rw [hz,hz',show j+8 = j+3+5 by omega,hc] at hh
    unfold slackD
    linarith only [hh]
  rw [sy] at h2
  rw [sz] at h1
  rw [side_next h,sy,sz] at h3
  unfold sideD at h3
  refine ⟨sub_pos.mp ((mul_pos_iff_of_pos_left hp).mp h2),
    sub_pos.mp ((mul_pos_iff_of_pos_left hq).mp h1),?_⟩
  apply le_of_mul_le_mul_left _ (mul_pos hq hp)
  linarith only [h3]

lemma cr_scale (u v : Pt) (a b : ℝ) :
    cr (a • u) (b • v) = a * b * cr u v := by
  simp only [cr,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring

/- Normalize by the sum of opposite levels, then remove the normalization. -/
set_option maxHeartbeats 800000 in
theorem m12 : M12 := by
  intro h11 n c h hc hw hb
  let w (j : ℕ) := c j + c (j+5)
  have hwp (j) : w (j+5) = w j := by
    unfold w; rw [show j+5+5 = j+10 by omega,hc,add_comm]
  have hw0 (j) : 0 < w j := hw j
  let N (j : ℕ) := (w j)⁻¹ • n j
  let d (j : ℕ) := c j / w j
  have hn : Dirs N := by
    constructor
    · intro j
      unfold N; rw [hwp,h.1,smul_neg]
    · intro i j hij hj
      unfold N; rw [cr_scale]
      exact mul_pos (mul_pos (inv_pos.mpr (hw0 i)) (inv_pos.mpr (hw0 j))) (h.2 i j hij hj)
  have hd (j) : d (j+5) = 1 - d j := by
    unfold d; rw [hwp]
    have hp := hw0 j
    field_simp
    unfold w; ring
  have he (j) (X) : ev (N j) X = ev (n j) X / w j := by
    unfold N; rw [smul_ev,div_eq_inv_mul]
  have hbe : beyond N d := by
    intro j X hu hv
    rw [he,show d j = c j / w j from rfl,div_left_inj' (hw0 j).ne'] at hu
    rw [he,show d (j+3) = c (j+3) / w (j+3) from rfl,div_left_inj' (hw0 (j+3)).ne'] at hv
    obtain ⟨hm,hm'⟩ := hb j X hu hv
    rw [he,he]
    exact ⟨div_le_div_of_nonneg_right hm (hw0 _).le,div_le_div_of_nonneg_right hm' (hw0 _).le⟩
  obtain ⟨j,Y,Z,h1,h2,h3,h4,h5,h6,h7⟩ := decagon_unit h11 hn hd hbe
  simp only [he,d] at h1 h2 h3 h4 h5 h6 h7
  rw [hwp,← neg_div] at h2
  rw [show j+8 = j+3+5 by omega,hwp,← neg_div] at h4
  refine ⟨j,Y,Z,(div_left_inj' (hw0 _).ne').mp h1, (div_left_inj' (hw0 _).ne').mp h2,
    (div_left_inj' (hw0 _).ne').mp h3, (div_left_inj' (hw0 _).ne').mp h4,
    (div_lt_div_iff_of_pos_right (hw0 _)).mp h5,
    (div_lt_div_iff_of_pos_right (hw0 _)).mp h6,?_⟩
  rw [← sub_div,← sub_div,div_mul_div_comm,le_div_iff₀ (mul_pos (hw0 _) (hw0 _)),
    one_mul,mul_comm (w (j+3))] at h7
  exact h7

lemma corner_side {ι : Type} {K : ι → Set Pt} {PP : Set (Pt × Pt)}
    {u v X Y : Pt} {p q c d A B : ℝ} (g : Pt → ℝ)
    (_hp : 0 < p) (hq : 0 < q) (_ha : 0 < A) (hb : 0 < B)
    (hg : ∀ z, g z = A * ev u z + B * ev v z)
    (hc : c ≤ ev (p • u + q • v) X) (hyc : ev (p • u + q • v) Y = c)
    (hyu : ev u Y = -d) (hxu : 0 < ev u X + d) (hxy : g X ≤ g Y)
    (h1 : Cost K PP 4 (Below (p • u + q • v) c)) (h2 : Cost K PP 4 (Below (-u) d))
    (h3 : ¬ Cost K PP 11 (Gap u (p • u + q • v)))
    (h4 : Cost K PP 3 (Ends {z | ev u z ≤ ev u X ∧ g X ≤ g z})) : False := by
  obtain ⟨y,z,hu,hm,hnm,hnu,hy⟩ := gap_pair (fun w ↦ ev (p • u + q • v) w < c)
    (fun w ↦ ev (-u) w < d) h3 h1 h2 h4 (by decide)
  have muy : ev u y ≤ ev u Y := by
    rw [hyu]
    by_contra! h
    apply hnu
    rw [neg_ev,neg_ev]
    constructor <;> linarith only [hu,h]
  have mmy : ev (p • u + q • v) Y ≤ ev (p • u + q • v) y := by
    rw [hyc]
    by_contra! h
    exact hnm ⟨h,hm.trans_lt h⟩
  have hpos : ev u Y < ev u X := by linarith only [hyu,hxu]
  apply hy
  refine ⟨muy.trans hpos.le, hxy.trans ?_⟩
  have hmx := hyc.trans_le hc
  rw [comb_ev,comb_ev] at hmx mmy
  rw [hg,hg] at hxy ⊢
  have hle : A * q ≤ B * p := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hpos)
    linarith only [mul_le_mul_of_nonneg_left hmx hb.le,
      mul_le_mul_of_nonneg_left hxy hq.le]
  apply le_of_mul_le_mul_left _ hq
  linarith only [mul_le_mul_of_nonneg_left mmy hb.le,
    mul_le_mul_of_nonneg_left muy (sub_nonneg.mpr hle)]

theorem m13 : M13 := by
  intro ι K PP hc ht u v m m' X Y Z p q p' q' c₁ c₂ c₃ c₄ hC hx
    h1 h2 h3 h4 hy hy' hz hz' hv hu hprod hc1 hc2 hc3 hc4 hg hg'
  obtain ⟨hp,hq,hp',hq',_,hn,rfl,rfl⟩ := hC
  let A := ev v Y - ev v X
  let B := ev u X + c₃
  let g (z : Pt) := A * ev u z + B * ev v z
  have ha : 0 < A := sub_pos.mpr hv
  have hb : 0 < B := h3
  rcases cut_regions hc ht hn hx g ha hb (fun _ ↦ rfl) with h | h
  · have hxy : g X ≤ g Y := by
      unfold g A B
      rw [hy']
      exact le_of_eq (by ring)
    exact corner_side g hp hq ha hb (fun _ ↦ rfl) h1 hy hy' h3 hxy hc1 hc3 hg h
  · have hxz : g X ≤ g Z := by
      unfold g A B
      rw [hz']
      linarith only [hprod]
    rw [add_comm (p' • u)] at h2 hz hc2 hg'
    exact corner_side g hq' hp' hb ha (fun z ↦ add_comm _ _) h2 hz hz' h4 hxz hc2 hc4
      (gap_rev hg') h

def Core55 : Prop :=
  ∀ (ι : Type) [Fintype ι] (V : ι → Finset Pt) (PP : Finset (Pt × Pt)),
    (∀ J : Finset ι, J.card ≤ 55 → ∃ P ∈ PP, ∀ i ∈ J, P.1 ∈ hull V i ∨ P.2 ∈ hull V i) →
    ∃ a b c : Pt, ∀ i, a ∈ hull V i ∨ b ∈ hull V i ∨ c ∈ hull V i

def Sweep55 : Prop :=
  ∀ (ι : Type) (K : ι → Set Pt) (PP : Finset (Pt × Pt)),
    (∀ n : Pt, n ≠ 0 → Cost K PP 8 (fun P => ev n P.1 = ev n P.2)) →
    ¬ Cost K PP 55 (fun _ => True) →
    ∃ n : ℕ → Pt, Dirs n ∧ ∀ j, ¬ Cost K PP 11 (Gap (n j) (n (j + 1)))

lemma sweep_step {ι : Type} {K : ι → Set Pt} {PP : Finset (Pt × Pt)}
    (hc : ∀ n : Pt, n ≠ 0 → Cost K PP 8 (fun P ↦ ev n P.1 = ev n P.2))
    (hn : ¬ Cost K PP 55 (fun _ ↦ True)) {s : ℝ} {k : ℕ} (hk : k + 11 + 8 ≤ 55)
    (ha : Cost K PP k (fun P ↦ P.1.2 ≠ P.2.2 ∧ slope P < s)) :
    ∃ t, s < t ∧ ¬ Cost K PP 11 (Gap (1,s) (1,t)) ∧
      Cost K PP (k + 11) (fun P ↦ P.1.2 ≠ P.2.2 ∧ slope P < t) := by
  classical
  have h : ¬ Cost K PP 11 (remains s) := by
    intro hr
    apply hn
    refine ((ha.union hr).union (hc (0,1) (by simp))).mono hk ?_
    intro P _ _
    by_cases he : P.1.2 = P.2.2
    · exact Or.inr (by simpa [ev] using he)
    left
    exact (lt_or_ge (slope P) s).imp (fun h ↦ ⟨he,h⟩) (fun h ↦ ⟨he,h⟩)
  obtain ⟨t,ht,ht'⟩ := firstHard slope h
  refine ⟨t, ?_, fun hg ↦ ht (hg.mono le_rfl fun P _ hp ↦
    slope_gap P s t hp.1 hp.2), ?_⟩
  · by_contra! he
    apply ht
    refine (hc (1,s) (by simp)).mono (by decide) ?_
    rintro P _ ⟨hp,hle⟩
    apply sub_eq_zero.mp
    rw [slope_diff hp.1, (hp.2.antisymm (hle.trans he)), sub_self, zero_mul]
  · apply (ha.union ht').mono le_rfl
    intro P _ hp
    rcases lt_or_ge (slope P) s with hl | hl
    · exact Or.inl ⟨hp.1,hl⟩
    exact Or.inr ⟨⟨hp.1,hl⟩,hp.2⟩

/-- Pairs of equal second coordinate are reserved for the last gap. They cost at
most eight, and the fourth threshold needs at most 33 + 11 + 8 = 52 exclusions.
The final partition uses only 44 + 11 = 55. -/
theorem sweep55 : Sweep55 := by
  classical
  intro ι K PP hc hn
  have hPP : PP.Nonempty := by
    by_contra he
    exact hn ⟨∅,by simp, fun p hp _ ↦ (he ⟨p,hp⟩).elim⟩
  obtain ⟨P,_,hl⟩ := Finset.exists_min_image PP slope hPP
  let a := slope P
  have ha : Cost K PP 0 (fun Q ↦ Q.1.2 ≠ Q.2.2 ∧ slope Q < a) :=
    ⟨∅, by simp, fun Q hQ h ↦ (h.2.not_ge (hl Q hQ)).elim⟩
  obtain ⟨b,ab,h1,hb⟩ := sweep_step hc hn (k := 0) (by decide) ha
  obtain ⟨c,bc,h2,hc'⟩ := sweep_step hc hn (k := 11) (by decide) hb
  obtain ⟨d,cd,h3,hd⟩ := sweep_step hc hn (k := 22) (by decide) hc'
  obtain ⟨e,de,h4,he⟩ := sweep_step hc hn (k := 33) (by decide) hd
  have h5 : ¬ Cost K PP 11 (Gap (1,e) (-(1,a))) := by
    intro h
    apply hn
    refine (he.union h).mono (by decide) ?_
    intro Q hQ _
    by_cases hq : Q.1.2 = Q.2.2
    · right
      unfold Gap
      simp only [Prod.fst_neg, Prod.snd_neg, ev, hq]
      rcases le_total Q.1.1 Q.2.1 with hq1 | hq1
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    rcases lt_or_ge (slope Q) e with hlt | hge
    · exact Or.inl ⟨hq,hlt⟩
    exact Or.inr (slope_end Q e a ⟨hq,hge⟩ (hl Q hQ))
  have dirs := five_dirs ab bc cd de
  refine ⟨_, dirs, ?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < 5
    · interval_cases j
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
    obtain ⟨k,rfl⟩ : ∃ k, j = k+5 := ⟨j-5,by omega⟩
    rw [show k+5+1 = k+1+5 by omega, dirs.1 k, dirs.1 (k+1)]
    intro h
    refine ih k (by omega) (h.mono le_rfl ?_)
    intro Q _ hQ
    unfold Gap
    simp only [neg_ev, neg_le_neg_iff]
    exact Or.symm hQ

theorem core55 (h2 : M2) (h3 : M3) (h4 : M4) (h5 : Sweep55) (h7 : M7) (h8 : M8) (h9 : M9) (h10 : M10)
    (h11 : M11) (h12 : M12) (h13 : M13) : Core55 := by
  intro ι _ V PP hPP
  by_contra hno
  have hne : ∀ i, (V i).Nonempty := by
    intro i
    obtain ⟨P, -, h⟩ := hPP {i} (by simp)
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rcases h i (by simp) with h | h <;> simp [hull, h0] at h
  have hι : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    exact hno ⟨0, 0, 0, fun i => hι.elim i⟩
  have hcv : ∀ i, Convex ℝ (hull V i) := fun i => convex_convexHull ℝ _
  have hcp : ∀ i, IsCompact (hull V i) := fun i => (V i).finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hKn : ∀ i, (hull V i).Nonempty := fun i => convexHull_nonempty_iff.mpr (by exact_mod_cast hne i)
  have hcost : ¬ Cost (hull V) (PP : Set (Pt × Pt)) 55 (fun _ => True) := by
    rintro ⟨J, hJ, h⟩
    obtain ⟨P, hP, h'⟩ := hPP J hJ
    obtain ⟨i, hi, h1, h2⟩ := h P hP trivial
    exact (h' i hi).elim h1 h2
  have hcut := h2 ι (hull V) PP hcv hno
  obtain ⟨L, hL⟩ := h4 ι (hull V) PP (h3 ι V PP hne hcut)
    (fun h => hcost (h.mono (by norm_num) (fun _ _ h => h)))
  obtain ⟨n, hn, hgap⟩ := h5 ι (hull V) PP (by
    intro n hn0
    obtain ⟨ha, hb, -⟩ := hL n hn0
    refine (ha.union hb).mono le_rfl ?_
    intro P _ hP
    rcases lt_or_ge (ev n P.1) (L n) with h | h
    · exact Or.inl ⟨h, hP ▸ h⟩
    · exact Or.inr ⟨h, hP ▸ h⟩) hcost
  have hper : Function.Periodic n 10 := by
    intro j
    rw [show j + 10 = j + 5 + 5 by ring, hn.1, hn.1, neg_neg]
  -- corner points
  have hcor : ∀ j, ∃ x, Free (hull V) (n j) (n (j + 3)) x ∧ L (n j) ≤ ev (n j) x ∧
      L (n (j + 3)) ≤ ev (n (j + 3)) x ∧ Cost (hull V) PP 4 (Below (n j) (ev (n j) x)) ∧
      Cost (hull V) PP 4 (Below (n (j + 3)) (ev (n (j + 3)) x)) := fun j =>
    corner h7 h8 h9 (hull V) PP hcp hcv hKn hcut (hn.comb j)
      (hL _ (hn.ne_zero j)).1 (hL _ (hn.ne_zero (j + 3))).1
      (hL _ (hn.ne_zero j)).2.1 (hL _ (hn.ne_zero (j + 3))).2.1 (hgap j) (hgap (j + 2))
  choose x0 hx0 using hcor
  obtain ⟨x, hxdef⟩ : ∃ x : ℕ → Pt, ∀ j, x j = x0 (j % 10) := ⟨_, fun _ => rfl⟩
  have hxper : ∀ j, x (j + 10) = x j := fun j => by rw [hxdef, hxdef, Nat.add_mod_right]
  have hx : ∀ j, Free (hull V) (n j) (n (j + 3)) (x j) ∧ L (n j) ≤ ev (n j) (x j) ∧
      L (n (j + 3)) ≤ ev (n (j + 3)) (x j) ∧ Cost (hull V) PP 4 (Below (n j) (ev (n j) (x j))) ∧
      Cost (hull V) PP 4 (Below (n (j + 3)) (ev (n (j + 3)) (x j))) := by
    intro j
    have := hx0 (j % 10)
    have e1 : n (j % 10) = n j := hper.map_mod_nat j
    have e2 : n (j % 10 + 3) = n (j + 3) := by
      rw [← hper.map_mod_nat (j % 10 + 3), ← hper.map_mod_nat (j + 3)]
      congr 1; omega
    rw [e1, e2, ← hxdef] at this
    exact this
  clear hx0 hxdef
  -- the ten lines
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ j, c j = max (ev (n j) (x j)) (ev (n j) (x (j + 7))) := ⟨_, fun _ => rfl⟩
  have hA : ∀ j, Cost (hull V) PP 4 (Below (n j) (c j)) := by
    intro j
    rw [hc]
    rcases le_total (ev (n j) (x j)) (ev (n j) (x (j + 7))) with h | h
    · rw [max_eq_right h]
      have := (hx (j + 7)).2.2.2.2
      rwa [show j + 7 + 3 = j + 10 by ring, hper j] at this
    · rw [max_eq_left h]
      exact (hx j).2.2.2.1
  have hLc : ∀ j, L (n j) ≤ c j := fun j => by
    rw [hc]; exact (hx j).2.1.trans (le_max_left _ _)
  have hB : ∀ j, Cost (hull V) PP 4 (Above (n j) (c j)) := fun j =>
    (hL _ (hn.ne_zero j)).2.1.mono le_rfl (fun P _ hP => ⟨(hLc j).trans hP.1, (hLc j).trans hP.2⟩)
  have hw : ∀ j, 0 < c j + c (j + 5) := by
    intro j
    have h1 := (hL _ (hn.ne_zero j)).2.2
    have h2 := hLc (j + 5)
    rw [hn.1] at h2
    linarith [hLc j]
  have hcper : ∀ j, c (j + 10) = c j := by
    intro j
    rw [hc, hc, hper j, hxper j, show j + 10 + 7 = j + 7 + 10 by ring, hxper]
  have hfree : ∀ j (X : Pt), ev (n j) X = c j → ev (n (j + 3)) X = c (j + 3) →
      Free (hull V) (n j) (n (j + 3)) X := by
    intro j X h1 h2
    refine (hx j).1.mono ?_ ?_
    · rw [h1, hc]; exact le_max_left _ _
    · rw [h2, hc, show j + 3 + 7 = j + 10 by ring, hxper]; exact le_max_right _ _
  have hiv : ∀ j (X : Pt), ev (n j) X = c j → ev (n (j + 3)) X = c (j + 3) →
      c (j + 1) ≤ ev (n (j + 1)) X ∧ c (j + 2) ≤ ev (n (j + 2)) X := by
    intro j X h1 h2
    have hf := hfree j X h1 h2
    have g1 := hgap j
    have g2 := hgap (j + 2)
    constructor
    · exact h10 ι (hull V) PP hcv hcut _ _ _ _ X _ _ _ _ _ (hn.comb j) hf (by rw [h1]; exact hB j)
        (by rw [h2]; exact hB (j + 3)) (hA (j + 1)) g1 g2
    · exact h10 ι (hull V) PP hcv hcut _ _ _ _ X _ _ _ _ _ (hn.comb j).swap hf.symm
        (by rw [h2]; exact hB (j + 3)) (by rw [h1]; exact hB j) (hA (j + 2))
        (fun h => g2 (h.mono le_rfl fun P _ hP => hP.symm)) (fun h => g1 (h.mono le_rfl fun P _ hP => hP.symm))
  -- the good corner
  obtain ⟨j, Y, Z, y1, y2, z1, z2, y3, z3, hprod⟩ := h12 h11 n c hn hcper hw hiv
  obtain ⟨X, X1, X2⟩ := cr_solve (n j) (n (j + 3)) (hn.2 j (j + 3) (by omega) (by omega)).ne' (c j) (c (j + 3))
  obtain ⟨i1, i2⟩ := hiv j X X1 X2
  have w1 := hw j
  have w2 := hw (j + 3)
  rw [show j + 3 + 5 = j + 8 by ring] at w2
  refine h13 ι (hull V) PP hcv hcut (n j) (n (j + 3)) (n (j + 1)) (n (j + 2)) X Y Z _ _ _ _
    (c (j + 1)) (c (j + 2)) (c (j + 5)) (c (j + 8)) (hn.comb j) (hfree j X X1 X2) i1 i2 (by rw [X1]; exact w1)
    (by rw [X2]; exact w2) y1 y2 z1 z2 (by rw [X2]; exact y3) (by rw [X1]; exact z3) (by rw [X1, X2]; exact hprod)
    (hA _) (hA _) ?_ ?_ (hgap j) (hgap (j + 2))
  · rw [← hn.1]; exact hA _
  · rw [← hn.1]; exact hA _

/-- Two points for each k-member subfamily suffice to guarantee three points
for the whole family whenever 55 ≤ k. -/
theorem pierceAt (k : ℕ) (hk : 55 ≤ k) :
    ∀ F : Finset (Set (EuclideanSpace ℝ (Fin 2))), k ≤ F.card →
      (∀ A ∈ F, Convex ℝ A) →
      (∀ G : Finset (Set (EuclideanSpace ℝ (Fin 2))), G ⊆ F → G.card = k →
        ∃ p : Fin 2 → EuclideanSpace ℝ (Fin 2), ∀ A ∈ G, ∃ i : Fin 2, p i ∈ A) →
      ∃ p : Fin 3 → EuclideanSpace ℝ (Fin 2), ∀ A ∈ F, ∃ i : Fin 3, p i ∈ A := by
  classical
  have core := core55 m2 m3 m4 sweep55 m7 m8 m9 m10 m11 m12 m13
  intro F hF hc hh
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] Pt :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.trans (LinearEquiv.finTwoArrow ℝ ℝ)
  let K : F → Set Pt := fun i ↦ e.symm ⁻¹' i.val
  have hK (i : F) : Convex ℝ (K i) :=
    (hc i.val i.property).linear_preimage e.symm.toLinearMap
  have aux (J : Finset F) : ∃ P : Pt × Pt, J.card ≤ 55 →
      ∀ i ∈ J, P.1 ∈ K i ∨ P.2 ∈ K i := by
    by_cases hj : J.card ≤ 55
    · have hsub : J.image Subtype.val ⊆ F := by
        intro A hA
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
        exact i.property
      obtain ⟨G, hs, hg, hn⟩ := Finset.exists_subsuperset_card_eq hsub
        ((Finset.card_image_le.trans hj).trans hk) hF
      obtain ⟨p, hp⟩ := hh G hg hn
      refine ⟨(e (p 0), e (p 1)), fun _ i hi ↦ ?_⟩
      obtain ⟨a, ha⟩ := hp i.val (hs (Finset.mem_image_of_mem _ hi))
      fin_cases a
      · left; change e.symm (e (p 0)) ∈ i.val; rwa [e.symm_apply_apply]
      · right; change e.symm (e (p 1)) ∈ i.val; rwa [e.symm_apply_apply]
    exact ⟨0, fun h ↦ (hj h).elim⟩
  choose P hP using aux
  let PP := Finset.univ.image P
  let V (i : F) := (PP.image Prod.fst ∪ PP.image Prod.snd).filter (· ∈ K i)
  have hv (i : F) : hull V i ⊆ K i :=
    convexHull_min (fun _ h ↦ (Finset.mem_filter.mp h).2) (hK i)
  have good (J : Finset F) (hJ : J.card ≤ 55) :
      ∃ p ∈ PP, ∀ i ∈ J, p.1 ∈ hull V i ∨ p.2 ∈ hull V i := by
    have h : P J ∈ PP := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine ⟨P J, h, fun i hi ↦ ?_⟩
    rcases hP J hJ i hi with hp | hp
    · exact Or.inl (subset_convexHull ℝ _ (Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ h), hp⟩))
    · exact Or.inr (subset_convexHull ℝ _ (Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), hp⟩))
  obtain ⟨a,b,c,habc⟩ := core F V PP good
  refine ⟨![e.symm a, e.symm b, e.symm c], fun A hA ↦ ?_⟩
  let i : F := ⟨A,hA⟩
  rcases habc i with ha | hb | hc'
  · exact ⟨0, hv i ha⟩
  · exact ⟨1, hv i hb⟩
  · exact ⟨2, hv i hc'⟩

end OMA.TwoPierce

theorem OMA.solution : type_of% @OMA.S_mo_382292.main :=
  OMA.TwoPierce.pierceAt 100 (by decide)
