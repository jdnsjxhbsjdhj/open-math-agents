import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_336798_R1_H3_R1_H3_R1_H1

open OMA.R_mo_336798_R1_H3_R1_H3_R1

private lemma ncard_eq_filter_card {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    {x : α | P x}.ncard = (Finset.univ.filter P).card := by
  rw [Set.ncard_eq_toFinset_card']
  exact congrArg Finset.card (by ext x; simp)

private lemma line_char {n m : ℕ} {I : Fin n → Fin m → Prop} {G : SimpleGraph (Fin n)}
    (hadj : ∀ x y : Fin n, G.Adj x y ↔ x ≠ y ∧ ∃ l : Fin m, I x l ∧ I y l)
    (htri : ∀ (p : Fin n) (l : Fin m), ¬ I p l →
      ∃! p' : Fin n, I p' l ∧ ∃ l' : Fin m, I p l' ∧ I p' l')
    {l : Fin m} {a b : Fin n} (hab : a ≠ b) (ha : I a l) (hb : I b l) (p : Fin n) :
    I p l ↔ p = a ∨ p = b ∨ (G.Adj p a ∧ G.Adj p b) := by
  constructor
  · intro hp
    by_cases hpa : p = a
    · exact Or.inl hpa
    · by_cases hpb : p = b
      · exact Or.inr (Or.inl hpb)
      · exact Or.inr (Or.inr ⟨(hadj p a).mpr ⟨hpa, l, hp, ha⟩, (hadj p b).mpr ⟨hpb, l, hp, hb⟩⟩)
  · rintro (rfl | rfl | ⟨hpa, hpb⟩)
    · exact ha
    · exact hb
    · rcases (hadj p a).mp hpa with ⟨_, l₁, hp₁, ha₁⟩
      rcases (hadj p b).mp hpb with ⟨_, l₂, hp₂, hb₂⟩
      by_contra hpl
      rcases htri p l hpl with ⟨p', _, huniq'⟩
      have ha' : a = p' := huniq' a ⟨ha, l₁, hp₁, ha₁⟩
      have hb' : b = p' := huniq' b ⟨hb, l₂, hp₂, hb₂⟩
      exact hab (ha'.trans hb'.symm)

private lemma line_exists_two {n m q : ℕ} {I : Fin n → Fin m → Prop}
    (hq : 2 ≤ q) (hline : ∀ l : Fin m, {p : Fin n | I p l}.ncard = q + 1)
    (l : Fin m) : ∃ a b : Fin n, a ≠ b ∧ I a l ∧ I b l := by
  classical
  have hcard : 1 < (Finset.univ.filter (fun p : Fin n => I p l)).card := by
    rw [← ncard_eq_filter_card, hline l]
    omega
  rcases Finset.one_lt_card.mp hcard with ⟨a, ha, b, hb, hab⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact ⟨a, b, hab, ha, hb⟩

private lemma aut_trivial {n m q : ℕ} {I : Fin n → Fin m → Prop} {G : SimpleGraph (Fin n)}
    (hadj : ∀ x y : Fin n, G.Adj x y ↔ x ≠ y ∧ ∃ l : Fin m, I x l ∧ I y l)
    (hq : 2 ≤ q)
    (hline : ∀ l : Fin m, {p : Fin n | I p l}.ncard = q + 1)
    (huniq : ∀ p₁ p₂ : Fin n, p₁ ≠ p₂ → ∀ l₁ l₂ : Fin m,
      I p₁ l₁ → I p₂ l₁ → I p₁ l₂ → I p₂ l₂ → l₁ = l₂)
    (htri : ∀ (p : Fin n) (l : Fin m), ¬ I p l →
      ∃! p' : Fin n, I p' l ∧ ∃ l' : Fin m, I p l' ∧ I p' l')
    (hasym : ∀ (f : Fin n ≃ Fin n) (g : Fin m ≃ Fin m),
      (∀ p l, I (f p) (g l) ↔ I p l) → ∀ p, f p = p)
    (f : G ≃g G) (v : Fin n) : f v = v := by
  classical
  have hex : ∀ l : Fin m, ∃ l' : Fin m, ∀ p : Fin n, I (f p) l' ↔ I p l := by
    intro l
    rcases line_exists_two hq hline l with ⟨a, b, hab, ha, hb⟩
    have hadjab : G.Adj a b := (hadj a b).mpr ⟨hab, l, ha, hb⟩
    have hfadj : G.Adj (f a) (f b) := f.map_rel_iff.mpr hadjab
    rcases (hadj (f a) (f b)).mp hfadj with ⟨hfab, l', hfa, hfb⟩
    refine ⟨l', fun p => ?_⟩
    rw [line_char hadj htri hfab hfa hfb (f p), line_char hadj htri hab ha hb p]
    simp only [f.injective.eq_iff, f.map_rel_iff]
  choose ψ hψ using hex
  have hinj : Function.Injective ψ := by
    intro l₁ l₂ hEq
    rcases line_exists_two hq hline l₁ with ⟨a, b, hab, ha₁, hb₁⟩
    have ha₂ : I a l₂ := (hψ l₂ a).mp (hEq ▸ (hψ l₁ a).mpr ha₁)
    have hb₂ : I b l₂ := (hψ l₂ b).mp (hEq ▸ (hψ l₁ b).mpr hb₁)
    exact huniq a b hab l₁ l₂ ha₁ hb₁ ha₂ hb₂
  let g : Fin m ≃ Fin m := Equiv.ofBijective ψ (Finite.injective_iff_bijective.mp hinj)
  have hpres : ∀ p l, I (f.toEquiv p) (g l) ↔ I p l := fun p l => hψ l p
  exact hasym f.toEquiv g hpres v

private lemma deg_eq {n m q : ℕ} {I : Fin n → Fin m → Prop} {G : SimpleGraph (Fin n)}
    (hadj : ∀ x y : Fin n, G.Adj x y ↔ x ≠ y ∧ ∃ l : Fin m, I x l ∧ I y l)
    (hline : ∀ l : Fin m, {p : Fin n | I p l}.ncard = q + 1)
    (hpt : ∀ p : Fin n, {l : Fin m | I p l}.ncard = q ^ 2 + 1)
    (huniq : ∀ p₁ p₂ : Fin n, p₁ ≠ p₂ → ∀ l₁ l₂ : Fin m,
      I p₁ l₁ → I p₂ l₁ → I p₁ l₂ → I p₂ l₂ → l₁ = l₂)
    (x : Fin n) :
    {v : Fin n | G.Adj v x}.ncard = q * (q ^ 2 + 1) := by
  classical
  rw [ncard_eq_filter_card]
  let Lx : Finset (Fin m) := Finset.univ.filter (fun l : Fin m => I x l)
  let Sl : Fin m → Finset (Fin n) := fun l => Finset.univ.filter (fun v : Fin n => v ≠ x ∧ I v l)
  have hset : Finset.univ.filter (fun v : Fin n => G.Adj v x) = Lx.biUnion Sl := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Lx, Sl, hadj]
    constructor
    · rintro ⟨hne, l, hv, hx⟩
      exact ⟨l, hx, hne, hv⟩
    · rintro ⟨l, hx, hne, hv⟩
      exact ⟨hne, l, hv, hx⟩
  rw [hset, Finset.card_biUnion]
  · have hSl : ∀ l ∈ Lx, (Sl l).card = q := by
      intro l hl
      simp only [Lx, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have herase : Sl l = (Finset.univ.filter (fun v : Fin n => I v l)).erase x := by
        ext v
        simp only [Sl, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [herase, Finset.card_erase_of_mem]
      · rw [← ncard_eq_filter_card, hline l]
        omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hl
    rw [Finset.sum_congr rfl hSl, Finset.sum_const, smul_eq_mul]
    have hLx : Lx.card = q ^ 2 + 1 := by
      rw [← ncard_eq_filter_card, hpt x]
    rw [hLx, mul_comm]
  · intro l₁ hl₁ l₂ hl₂ hne
    simp only [Lx, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
    change Disjoint (Sl l₁) (Sl l₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Sl, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact hne (huniq v x hv₁.1 l₁ l₂ hv₁.2 hl₁ hv₂.2 hl₂)

private lemma adj_common_eq {n m q : ℕ} {I : Fin n → Fin m → Prop} {G : SimpleGraph (Fin n)}
    (hadj : ∀ x y : Fin n, G.Adj x y ↔ x ≠ y ∧ ∃ l : Fin m, I x l ∧ I y l)
    (hline : ∀ l : Fin m, {p : Fin n | I p l}.ncard = q + 1)
    (htri : ∀ (p : Fin n) (l : Fin m), ¬ I p l →
      ∃! p' : Fin n, I p' l ∧ ∃ l' : Fin m, I p l' ∧ I p' l')
    {x y : Fin n} (hxy : x ≠ y) (hadjxy : G.Adj x y) :
    {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q - 1 := by
  classical
  rcases (hadj x y).mp hadjxy with ⟨_, l₀, hx, hy⟩
  rw [ncard_eq_filter_card]
  have hset : Finset.univ.filter (fun v : Fin n => G.Adj v x ∧ G.Adj v y) =
      ((Finset.univ.filter (fun v : Fin n => I v l₀)).erase x).erase y := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hvx, hvy⟩
      have hvl : I v l₀ := (line_char hadj htri hxy hx hy v).mpr (Or.inr (Or.inr ⟨hvx, hvy⟩))
      exact ⟨((hadj v y).mp hvy).1, ((hadj v x).mp hvx).1, hvl⟩
    · rintro ⟨hvy_ne, hvx_ne, hvl⟩
      exact ⟨(hadj v x).mpr ⟨hvx_ne, l₀, hvl, hx⟩, (hadj v y).mpr ⟨hvy_ne, l₀, hvl, hy⟩⟩
  rw [hset, Finset.card_erase_of_mem, Finset.card_erase_of_mem]
  · rw [← ncard_eq_filter_card, hline l₀]
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx
  · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hxy.symm, hy⟩

private lemma nonadj_common_eq {n m q : ℕ} {I : Fin n → Fin m → Prop} {G : SimpleGraph (Fin n)}
    (hadj : ∀ x y : Fin n, G.Adj x y ↔ x ≠ y ∧ ∃ l : Fin m, I x l ∧ I y l)
    (hpt : ∀ p : Fin n, {l : Fin m | I p l}.ncard = q ^ 2 + 1)
    (huniq : ∀ p₁ p₂ : Fin n, p₁ ≠ p₂ → ∀ l₁ l₂ : Fin m,
      I p₁ l₁ → I p₂ l₁ → I p₁ l₂ → I p₂ l₂ → l₁ = l₂)
    (htri : ∀ (p : Fin n) (l : Fin m), ¬ I p l →
      ∃! p' : Fin n, I p' l ∧ ∃ l' : Fin m, I p l' ∧ I p' l')
    {x y : Fin n} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q ^ 2 + 1 := by
  classical
  rw [ncard_eq_filter_card]
  let Lx : Finset (Fin m) := Finset.univ.filter (fun l : Fin m => I x l)
  let C : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => G.Adj v x ∧ G.Adj v y)
  have hyl : ∀ l ∈ Lx, ¬ I y l := by
    intro l hl hyl
    simp only [Lx, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact hnadj ((hadj x y).mpr ⟨hxy, l, hl, hyl⟩)
  have hbij : Lx.card = C.card := by
    refine Finset.card_bij
      (fun l (hl : l ∈ Lx) => (htri y l (hyl l hl)).choose) ?_ ?_ ?_
    · intro l hl
      have hspec := (htri y l (hyl l hl)).choose_spec.1
      set v := (htri y l (hyl l hl)).choose
      have hvl : I v l := hspec.1
      rcases hspec.2 with ⟨l', hyl', hvl'⟩
      have hvy_ne : v ≠ y := fun h => hyl l hl (h ▸ hvl)
      have hvy : G.Adj v y := (hadj v y).mpr ⟨hvy_ne, l', hvl', hyl'⟩
      have hvx_ne : v ≠ x := fun h => hnadj (h ▸ hvy)
      simp only [Lx, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hvx : G.Adj v x := (hadj v x).mpr ⟨hvx_ne, l, hvl, hl⟩
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hvx, hvy⟩
    · intro l₁ hl₁ l₂ hl₂ hEq
      have hv₁ := (htri y l₁ (hyl l₁ hl₁)).choose_spec.1
      have hv₂ := (htri y l₂ (hyl l₂ hl₂)).choose_spec.1
      set v := (htri y l₁ (hyl l₁ hl₁)).choose
      have hvl₁ : I v l₁ := hv₁.1
      have hvl₂ : I v l₂ := hEq ▸ hv₂.1
      rcases hv₁.2 with ⟨l', hyl', hvl'⟩
      have hvy_ne : v ≠ y := fun h => hyl l₁ hl₁ (h ▸ hvl₁)
      have hvy : G.Adj v y := (hadj v y).mpr ⟨hvy_ne, l', hvl', hyl'⟩
      have hvx_ne : v ≠ x := fun h => hnadj (h ▸ hvy)
      simp only [Lx, Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
      exact huniq v x hvx_ne l₁ l₂ hvl₁ hl₁ hvl₂ hl₂
    · intro v hv
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases (hadj v x).mp hv.1 with ⟨_, l, hvl, hxl⟩
      rcases (hadj v y).mp hv.2 with ⟨_, l', hvl', hyl'⟩
      have hl : l ∈ Lx := by
        simp only [Lx, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hxl
      refine ⟨l, hl, ?_⟩
      exact ((htri y l (hyl l hl)).choose_spec.2 v ⟨hvl, l', hyl', hvl'⟩).symm
  rw [← hbij, ← ncard_eq_filter_card, hpt x]

end OMA.P_mo_336798_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_336798_R1_H3_R1_H3_R1.H1 := by
  intro n m q I G hadj ⟨hq, hn, hline, hpt, huniq, htri⟩ hasym
  refine ⟨hn, OMA.P_mo_336798_R1_H3_R1_H3_R1_H1.aut_trivial hadj hq hline huniq htri hasym, ?_⟩
  refine ⟨q * (q ^ 2 + 1), q - 1, q ^ 2 + 1, (q : ℤ) - 1, -((q : ℤ) ^ 2 + 1), ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · positivity
  · have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq
    nlinarith
  · have hq1 : 1 ≤ q := by omega
    push_cast [Nat.cast_sub hq1]
    ring
  · push_cast
    ring
  · push_cast
    ring
  · exact OMA.P_mo_336798_R1_H3_R1_H3_R1_H1.deg_eq hadj hline hpt huniq
  · intro x y hxy
    exact ⟨OMA.P_mo_336798_R1_H3_R1_H3_R1_H1.adj_common_eq hadj hline htri hxy,
      OMA.P_mo_336798_R1_H3_R1_H3_R1_H1.nonadj_common_eq hadj hpt huniq htri hxy⟩
