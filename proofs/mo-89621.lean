import OMAStatements.S_mo_89621
import Mathlib

universe u

namespace OMA.P_mo_89621

open OMA.S_mo_89621

lemma orbit_card_eq_conj_sum {G : Type u} [Group G] [Fintype G] [DecidableEq G] :
    commPairsCard G = Fintype.card G * conjCard G := by
  classical
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (ConjAct G) G
  have hfix : ∀ g : ConjAct G, Fintype.card (MulAction.fixedBy G g) = centCard (ConjAct.ofConjAct g) := fun g => by
    rw [Fintype.card_subtype]
    congr 1; ext h
    simp only [MulAction.mem_fixedBy, ConjAct.smul_def, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun he => calc ConjAct.ofConjAct g * h
        = (ConjAct.ofConjAct g * h * (ConjAct.ofConjAct g)⁻¹) * ConjAct.ofConjAct g := by group
        _ = h * ConjAct.ofConjAct g := by rw [he],
      fun he => calc ConjAct.ofConjAct g * h * (ConjAct.ofConjAct g)⁻¹
        = h * ConjAct.ofConjAct g * (ConjAct.ofConjAct g)⁻¹ := by rw [he]
        _ = h := by group⟩
  have hsum : ∑ g : ConjAct G, Fintype.card (MulAction.fixedBy G g) = commPairsCard G := by
    simp_rw [hfix]
    have he : ∑ g : ConjAct G, centCard (ConjAct.ofConjAct g) = ∑ g : G, centCard g :=
      Fintype.sum_equiv ConjAct.ofConjAct.toEquiv _ _ (fun _ => rfl)
    rw [he]; simp_rw [centCard, commPairsCard]
    rw [show (Finset.univ.filter fun p : G × G => p.1 * p.2 = p.2 * p.1) =
        (Finset.univ.sigma fun g : G => Finset.univ.filter fun h : G => g * h = h * g).map
          ⟨fun p => (p.1, p.2), fun p q he => by cases p; cases q; simp_all⟩ by
      ext ⟨g, h⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hx => ⟨⟨g, h⟩, hx, rfl⟩, fun ⟨⟨a, b⟩, hab, heq⟩ => by cases heq; exact hab⟩]
    rw [Finset.card_map, Finset.card_sigma]
  have horb : Fintype.card (MulAction.orbitRel.Quotient (ConjAct G) G) = conjCard G := by
    unfold conjCard
    rw [← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    refine Equiv.ofBijective
      (Quotient.lift (fun h : G => ConjClasses.mk h) fun a b hab => by
        obtain ⟨g, hg⟩ := hab
        have hcg : ConjAct.ofConjAct g * b * (ConjAct.ofConjAct g)⁻¹ = a := by
          simpa [ConjAct.smul_def] using hg
        exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨ConjAct.ofConjAct g, hcg⟩).symm)
      ⟨?_, ?_⟩
    · intro x y hxy
      induction x using Quotient.inductionOn with
      | _ a =>
        induction y using Quotient.inductionOn with
        | _ b =>
          change ConjClasses.mk a = ConjClasses.mk b at hxy
          obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hxy)
          exact Quotient.sound ⟨ConjAct.toConjAct c⁻¹, by
            change ConjAct.toConjAct c⁻¹ • b = a
            simp only [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv]
            rw [← hc]; group⟩
    · intro q
      obtain ⟨a, rfl⟩ := ConjClasses.exists_rep q
      exact ⟨Quotient.mk _ a, rfl⟩
  rw [← hsum, hburn, horb, mul_comm, show Fintype.card (ConjAct G) = Fintype.card G from
    Fintype.card_congr ConjAct.ofConjAct.toEquiv]

lemma card_conj_class_mul_cent {G : Type u} [Group G] [Fintype G] [DecidableEq G] (g : G) :
    (Finset.univ.filter fun x : G => IsConj g x).card * centCard g = Fintype.card G := by
  classical
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) g
  have ho : (MulAction.orbit (ConjAct G) g).toFinset = Finset.univ.filter fun x : G => IsConj g x := by
    ext x
    simp only [Set.mem_toFinset, MulAction.mem_orbit_iff, ConjAct.smul_def,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, hc⟩; exact isConj_iff.mpr ⟨ConjAct.ofConjAct c, hc⟩
    · intro hx; obtain ⟨c, hc⟩ := isConj_iff.mp hx; exact ⟨ConjAct.toConjAct c, by simpa using hc⟩
  have hs : Fintype.card (MulAction.stabilizer (ConjAct G) g) = centCard g := by
    have he : Fintype.card (MulAction.stabilizer (ConjAct G) g) =
        (Finset.univ.filter fun c : ConjAct G => ConjAct.ofConjAct c * g * (ConjAct.ofConjAct c)⁻¹ = g).card := by
      rw [Fintype.card_subtype]
      congr 1
    rw [he, centCard]
    apply Finset.card_bij (fun (c : ConjAct G) _ => ConjAct.ofConjAct c)
    · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      calc g * ConjAct.ofConjAct c
          = (ConjAct.ofConjAct c * g * (ConjAct.ofConjAct c)⁻¹) * ConjAct.ofConjAct c := by rw [hc]
          _ = ConjAct.ofConjAct c * g := by group
    · intro c1 _ c2 _ h12; exact ConjAct.ofConjAct.injective h12
    · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact ⟨ConjAct.toConjAct c, by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        ConjAct.ofConjAct_toConjAct]; rw [← hc, mul_inv_cancel_right], rfl⟩
  rw [← Set.toFinset_card, ho, hs, show Fintype.card (ConjAct G) = Fintype.card G from
    Fintype.card_congr ConjAct.ofConjAct.toEquiv] at h
  exact h

lemma conjCard_of_reps {G : Type u} [Group G] [Fintype G] [DecidableEq G] {k : ℕ}
    (reps : Fin k → G)
    (hdist : ∀ i j : Fin k, i ≠ j → ¬IsConj (reps i) (reps j))
    (hsum : (∑ i : Fin k, (Finset.univ.filter fun x : G => IsConj (reps i) x).card) = Fintype.card G) :
    conjCard G = k := by
  classical
  let cls (i : Fin k) : Finset G := Finset.univ.filter fun x : G => IsConj (reps i) x
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k))) cls := by
    intro i _ j _ hij
    change Disjoint (cls i) (cls j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    exact hdist i j hij (hxi.trans hxj.symm)
  have hunion : (Finset.univ.biUnion cls) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion hdisj]
    exact hsum
  unfold conjCard
  have hbij : Function.Bijective (fun i : Fin k => ConjClasses.mk (reps i)) := by
    constructor
    · intro i j hij
      by_contra hne
      exact hdist i j hne (ConjClasses.mk_eq_mk_iff_isConj.mp hij)
    · intro q
      obtain ⟨x, rfl⟩ := ConjClasses.exists_rep q
      have hx : x ∈ Finset.univ.biUnion cls := by rw [hunion]; exact Finset.mem_univ x
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨i, ConjClasses.mk_eq_mk_iff_isConj.mpr hi⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

abbrev mat2 {p : ℕ} (a b c d : ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of ![![a, b], ![c, d]]

lemma det_mat2 {p : ℕ} (a b c d : ZMod p) : (mat2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]; rfl

lemma sl2_zmod_card (p : ℕ) [Fact p.Prime] :
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) = p * (p * p - 1) := by
  let S := Finset.univ.filter fun t : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
    t.1.1 * t.2.2 - t.1.2 * t.2.1 = 1
  have heq : Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) = S.card := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    refine
      { toFun := fun g => ⟨((g.1 0 0, g.1 0 1), (g.1 1 0, g.1 1 1)), by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          have := g.2; rwa [Matrix.det_fin_two] at this⟩
        invFun := fun ⟨((a, b), (c, d)), h⟩ => ⟨mat2 a b c d, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
          rw [det_mat2]; exact h⟩
        left_inv := fun g => Subtype.ext <| Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
        right_inv := fun ⟨((a, b), (c, d)), _⟩ => rfl }
  rw [heq]
  have hrow : ∀ r : ZMod p × ZMod p, r ≠ (0, 0) →
      (Finset.univ.filter fun s : ZMod p × ZMod p => r.1 * s.2 - r.2 * s.1 = 1).card = p := by
    rintro ⟨a, b⟩ hne
    by_cases ha : a ≠ 0
    · trans (Finset.univ : Finset (ZMod p)).card
      · apply Finset.card_bij (fun (s : ZMod p × ZMod p) _ => s.1)
        · intro _ _; exact Finset.mem_univ _
        · intro s1 hs1 s2 hs2 h1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
          apply Prod.ext h1; rw [h1] at hs1
          exact mul_left_cancel₀ ha (by linear_combination hs1 - hs2)
        · intro c _
          refine ⟨(c, a⁻¹ * (1 + b * c)), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]; ring
      · rw [Finset.card_univ, ZMod.card]
    · push Not at ha; subst ha
      have hb : b ≠ 0 := fun h => hne (Prod.ext rfl h)
      trans (Finset.univ : Finset (ZMod p)).card
      · apply Finset.card_bij (fun (s : ZMod p × ZMod p) _ => s.2)
        · intro _ _; exact Finset.mem_univ _
        · intro s1 hs1 s2 hs2 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_mul, zero_sub] at hs1 hs2
          exact Prod.ext (mul_left_cancel₀ hb (by linear_combination -hs1 + hs2)) h2
        · intro d _
          refine ⟨(-b⁻¹, d), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_mul, zero_sub, mul_neg, neg_neg]
          exact mul_inv_cancel₀ hb
      · rw [Finset.card_univ, ZMod.card]
  have hS : S.card = ∑ r : ZMod p × ZMod p,
      (Finset.univ.filter fun s : ZMod p × ZMod p => r.1 * s.2 - r.2 * s.1 = 1).card := by
    rw [show S = (Finset.univ.sigma fun r : ZMod p × ZMod p =>
        Finset.univ.filter fun s : ZMod p × ZMod p => r.1 * s.2 - r.2 * s.1 = 1).map
        ⟨fun ⟨r, s⟩ => (r, s), fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩ by
      ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hx => ⟨⟨(a, b), (c, d)⟩, hx, rfl⟩,
        fun ⟨⟨r, s⟩, hrs, heq⟩ => by cases heq; exact hrs⟩]
    rw [Finset.card_map, Finset.card_sigma]
  rw [hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ ((0, 0) : ZMod p × ZMod p))]
  have h0 : (Finset.univ.filter fun s : ZMod p × ZMod p => (0 : ZMod p) * s.2 - 0 * s.1 = 1).card = 0 := by simp
  rw [h0, zero_add, Finset.sum_congr rfl fun r hr => hrow r (Finset.mem_erase.mp hr).1,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_prod, ZMod.card, smul_eq_mul, mul_comm]

lemma sl2_conj_trace {p : ℕ} [Fact p.Prime]
    {g h : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)} (hc : IsConj g h) :
    g.1.trace = h.1.trace := by
  obtain ⟨u, hu⟩ := isConj_iff.mp hc
  have hm : h.1 = u.1 * g.1 * u⁻¹.1 := by simpa using congrArg Subtype.val hu.symm
  rw [hm, Matrix.trace_mul_cycle, show u⁻¹.1 * u.1 = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) from
    congrArg Subtype.val (inv_mul_cancel u), one_mul]

def mkSL2 {p : ℕ} [Fact p.Prime] (a b c d : ZMod p) (h : a * d - b * c = 1) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
  ⟨mat2 a b c d, by rw [det_mat2]; exact h⟩

lemma sl2_unip_not_conj {p : ℕ} [Fact p.Prime] (ε a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hε : ε ^ 2 = 1) (hns : ¬∃ t : ZMod p, t ^ 2 * a = b) :
    ¬IsConj (mkSL2 ε a 0 ε (by linear_combination hε))
      (mkSL2 ε b 0 ε (by linear_combination hε)) := by
  set g1 := mkSL2 ε a 0 ε (by linear_combination hε)
  set g2 := mkSL2 ε b 0 ε (by linear_combination hε)
  intro hc
  obtain ⟨u, hu⟩ := isConj_iff.mp hc
  have hmul : u.1 * g1.1 = g2.1 * u.1 :=
    congrArg Subtype.val (by simpa [mul_assoc] using congrArg (fun x => x * u) hu : u * g1 = g2 * u)
  have h00 := congrFun (congrFun hmul 0) 0
  have h01 := congrFun (congrFun hmul 0) 1
  simp only [g1, g2, mkSL2, mat2, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] at h00 h01
  have hc0 : u.1 1 0 = 0 := (mul_eq_zero.mp (by linear_combination -h00 : b * u.1 1 0 = 0)).resolve_left hb
  have hdet : u.1 0 0 * u.1 1 1 = 1 := by
    have := u.2; rw [Matrix.det_fin_two, hc0, mul_zero, sub_zero] at this; exact this
  have hrel : u.1 0 0 * a = b * u.1 1 1 := by linear_combination h01
  exact hns ⟨u.1 0 0, by linear_combination (congrArg (· * u.1 0 0) hrel) + b * hdet⟩

lemma zmod_one_ne_neg_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (1 : ZMod p) ≠ -1 := by
  intro h
  have h20 : ((2 : ℕ) : ZMod p) = 0 := by linear_combination h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
  · exact Nat.not_prime_one (h1 ▸ Fact.out)
  · exact hp h2

lemma cent_unip_card {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (ε a : ZMod p) (hε : ε ^ 2 = 1) (ha : a ≠ 0) :
    centCard (mkSL2 ε a 0 ε (by linear_combination hε)) = 2 * p := by
  set g := mkSL2 ε a 0 ε (by linear_combination hε)
  unfold centCard
  rw [show 2 * p = (Finset.univ : Finset (Bool × ZMod p)).card by simp [ZMod.card]]
  apply Finset.card_bij (fun h _ => (h.1 0 0 == 1, h.1 0 1))
  · intro _ _; exact Finset.mem_univ _
  · intro h1 hh1 h2 hh2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh1 hh2
    have hcond : ∀ h : Matrix.SpecialLinearGroup (Fin 2) (ZMod p), g * h = h * g →
        h.1 1 0 = 0 ∧ h.1 0 0 = h.1 1 1 ∧ h.1 0 0 ^ 2 = 1 := fun h hh => by
      have hm : g.1 * h.1 = h.1 * g.1 := congrArg Subtype.val hh
      have h00 := congrFun (congrFun hm 0) 0
      have h01 := congrFun (congrFun hm 0) 1
      simp only [g, mkSL2, mat2, Matrix.mul_apply, Matrix.of_apply,
        Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.tail_cons] at h00 h01
      have hc0 : h.1 1 0 = 0 := (mul_eq_zero.mp (by linear_combination h00 : a * h.1 1 0 = 0)).resolve_left ha
      have hde : h.1 0 0 = h.1 1 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h01 : a * (h.1 0 0 - h.1 1 1) = 0)).resolve_left ha)
      have hd := h.2; rw [Matrix.det_fin_two, hc0, mul_zero, sub_zero, ← hde, ← sq] at hd
      exact ⟨hc0, hde, hd⟩
    obtain ⟨c1, d1, s1⟩ := hcond h1 hh1
    obtain ⟨c2, d2, s2⟩ := hcond h2 hh2
    simp only [Prod.mk.injEq, beq_iff_eq] at heq
    have hb1 : h1.1 0 0 = 1 ∨ h1.1 0 0 = -1 := sq_eq_one_iff.mp s1
    have hb2 : h2.1 0 0 = 1 ∨ h2.1 0 0 = -1 := sq_eq_one_iff.mp s2
    have hm1_ne : (1 : ZMod p) ≠ -1 := zmod_one_ne_neg_one hp
    have ha0 : h1.1 0 0 = h2.1 0 0 := by
      rcases hb1 with h | h <;> rcases hb2 with h' | h' <;> simp_all
    apply Subtype.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp_all
  · rintro ⟨b, v⟩ _
    let u : ZMod p := if b then 1 else -1
    have hu2 : u ^ 2 = 1 := by cases b <;> simp [u]
    refine ⟨mkSL2 u v 0 u (by linear_combination hu2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Subtype.ext
      change g.1 * (mkSL2 u v 0 u (by linear_combination hu2)).1 =
        (mkSL2 u v 0 u (by linear_combination hu2)).1 * g.1
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        (simp [g, mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
    · have hm1_ne : (1 : ZMod p) ≠ -1 := zmod_one_ne_neg_one hp
      cases b <;> simp [mkSL2, mat2, u, hm1_ne.symm]

lemma cent_mat_card {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    centCard (mkSL2 0 (-1) 1 t (by ring)) =
      (Finset.univ.filter fun uv : ZMod p × ZMod p => uv.1 ^ 2 + t * uv.1 * uv.2 + uv.2 ^ 2 = 1).card := by
  set g := mkSL2 0 (-1) 1 t (by ring)
  unfold centCard
  apply Finset.card_bij (fun h _ => (h.1 0 0, h.1 1 0))
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    have hm : g.1 * h.1 = h.1 * g.1 := congrArg Subtype.val hh
    have h00 := congrFun (congrFun hm 0) 0
    have h01 := congrFun (congrFun hm 0) 1
    simp only [g, mkSL2, mat2, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons] at h00 h01
    have h01_eq : h.1 0 1 = -h.1 1 0 := by linear_combination -h00
    have h11_eq : h.1 1 1 = h.1 0 0 + t * h.1 1 0 := by linear_combination -h01 - t * h01_eq
    have hd := h.2; rw [Matrix.det_fin_two, h01_eq, h11_eq] at hd
    linear_combination hd
  · intro h1 hh1 h2 hh2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh1 hh2
    simp only [Prod.mk.injEq] at heq
    have hrec : ∀ h : Matrix.SpecialLinearGroup (Fin 2) (ZMod p), g * h = h * g →
        h.1 0 1 = -h.1 1 0 ∧ h.1 1 1 = h.1 0 0 + t * h.1 1 0 := fun h hh => by
      have hm : g.1 * h.1 = h.1 * g.1 := congrArg Subtype.val hh
      have h00 := congrFun (congrFun hm 0) 0
      have h01 := congrFun (congrFun hm 0) 1
      simp only [g, mkSL2, mat2, Matrix.mul_apply, Matrix.of_apply,
        Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.tail_cons] at h00 h01
      have ha : h.1 0 1 = -h.1 1 0 := by linear_combination -h00
      exact ⟨ha, by linear_combination -h01 - t * ha⟩
    obtain ⟨a1, b1⟩ := hrec h1 hh1; obtain ⟨a2, b2⟩ := hrec h2 hh2
    apply Subtype.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp_all
  · rintro ⟨u, v⟩ huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
    refine ⟨mkSL2 u (-v) v (u + t * v) (by linear_combination huv), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply Subtype.ext
    change g.1 * (mkSL2 u (-v) v (u + t * v) (by linear_combination huv)).1 =
      (mkSL2 u (-v) v (u + t * v) (by linear_combination huv)).1 * g.1
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      (simp [g, mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

lemma cent_center_card {p : ℕ} [Fact p.Prime] (ε : ZMod p) (hε : ε ^ 2 = 1) :
    centCard (mkSL2 ε 0 0 ε (by linear_combination hε)) =
      Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) := by
  set z := mkSL2 ε 0 0 ε (by linear_combination hε)
  unfold centCard
  have hall : (Finset.univ.filter fun h : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) => z * h = h * z) = Finset.univ :=
    Finset.filter_true_of_mem fun h _ => by
      apply Subtype.ext
      change z.1 * h.1 = h.1 * z.1
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        (simp [z, mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two]; ring)
  rw [hall, Finset.card_univ]

lemma sl2_center_isConj_iff {p : ℕ} [Fact p.Prime] (ε : ZMod p) (hε : ε ^ 2 = 1)
    (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :
    IsConj (mkSL2 ε 0 0 ε (by linear_combination hε)) g ↔
    g = mkSL2 ε 0 0 ε (by linear_combination hε) := by
  set z := mkSL2 ε 0 0 ε (by linear_combination hε)
  have hcomm : ∀ u : Matrix.SpecialLinearGroup (Fin 2) (ZMod p), u * z = z * u := fun u => by
    apply Subtype.ext
    change u.1 * z.1 = z.1 * u.1
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      (simp [z, mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two]; ring)
  constructor
  · intro hc; obtain ⟨u, hu⟩ := isConj_iff.mp hc
    have : z = g := by simpa [hcomm u] using hu
    exact this.symm
  · rintro rfl; exact IsConj.refl _

lemma class_card_of_cent {G : Type u} [Group G] [Fintype G] [DecidableEq G] (g : G) (c : ℕ)
    (hc : centCard g = c) (hpos : 0 < c) :
    (Finset.univ.filter fun x : G => IsConj g x).card = Fintype.card G / c := by
  have h := card_conj_class_mul_cent g
  rw [hc] at h
  exact Nat.eq_div_of_mul_eq_left (ne_of_gt hpos) h

local instance factPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance factPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

lemma sl2_3_conj :
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 ∧
      conjCard (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 7 ∧ 7 = 1 + 6 := by
  have hcard : Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
    rw [sl2_zmod_card 3]
  refine ⟨hcard, ?_, rfl⟩
  let I3 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) := mkSL2 1 0 0 1 (by decide)
  let nI3 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) := mkSL2 (-1) 0 0 (-1) (by decide)
  let J3 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) := mkSL2 0 (-1) 1 0 (by decide)
  let u1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) := mkSL2 1 1 0 1 (by decide)
  let u2 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) := mkSL2 1 2 0 1 (by decide)
  let v1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) := mkSL2 (-1) 1 0 (-1) (by decide)
  let v2 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) := mkSL2 (-1) 2 0 (-1) (by decide)
  let reps : Fin 7 → Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) := ![I3, nI3, J3, u1, u2, v1, v2]
  have hns3 : ¬∃ t : ZMod 3, t ^ 2 * (1 : ZMod 3) = 2 := by decide
  have hns3' : ¬∃ t : ZMod 3, t ^ 2 * (2 : ZMod 3) = 1 := by decide
  have hc_tr : ∀ i : Fin 7, (reps i).1.trace = ![2, 1, 0, 2, 2, 1, 1] i := fun i => by
    fin_cases i <;> decide
  have hcent_I : (Finset.univ.filter fun x => IsConj I3 x).card = 1 := by
    rw [class_card_of_cent I3 24 (by rw [← hcard]; exact cent_center_card (p := 3) 1 (by decide)) (by omega), hcard]
  have hcent_nI : (Finset.univ.filter fun x => IsConj nI3 x).card = 1 := by
    rw [class_card_of_cent nI3 24 (by rw [← hcard]; exact cent_center_card (p := 3) (-1) (by decide)) (by omega), hcard]
  have hcent_J : (Finset.univ.filter fun x => IsConj J3 x).card = 6 := by
    have hc : centCard J3 = 4 := by
      have h := cent_mat_card (p := 3) 0
      have hcnt : (Finset.univ.filter fun uv : ZMod 3 × ZMod 3 => uv.1 ^ 2 + uv.2 ^ 2 = 1).card = 4 := by decide
      simpa [J3, hcnt] using h
    rw [class_card_of_cent J3 4 hc (by omega), hcard]
  have hcent_u1 : (Finset.univ.filter fun x => IsConj u1 x).card = 4 := by
    rw [class_card_of_cent u1 6 (cent_unip_card (p := 3) (by decide) 1 1 (by decide) (by decide)) (by omega), hcard]
  have hcent_u2 : (Finset.univ.filter fun x => IsConj u2 x).card = 4 := by
    rw [class_card_of_cent u2 6 (cent_unip_card (p := 3) (by decide) 1 2 (by decide) (by decide)) (by omega), hcard]
  have hcent_v1 : (Finset.univ.filter fun x => IsConj v1 x).card = 4 := by
    rw [class_card_of_cent v1 6 (cent_unip_card (p := 3) (by decide) (-1) 1 (by decide) (by decide)) (by omega), hcard]
  have hcent_v2 : (Finset.univ.filter fun x => IsConj v2 x).card = 4 := by
    rw [class_card_of_cent v2 6 (cent_unip_card (p := 3) (by decide) (-1) 2 (by decide) (by decide)) (by omega), hcard]
  have hcases : ∀ i j : Fin 7, i ≠ j → (![2, 1, 0, 2, 2, 1, 1] : Fin 7 → ZMod 3) i =
      (![2, 1, 0, 2, 2, 1, 1] : Fin 7 → ZMod 3) j →
      (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨ (i = 3 ∧ j = 0) ∨ (i = 4 ∧ j = 0) ∨
      (i = 1 ∧ j = 5) ∨ (i = 1 ∧ j = 6) ∨ (i = 5 ∧ j = 1) ∨ (i = 6 ∧ j = 1) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨ (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) := by decide
  have hne_I : ∀ x : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3), x.1 0 1 ≠ 0 → ¬IsConj I3 x := by
    intro x hx hc; have := congrArg (fun g => g.1 0 1) ((sl2_center_isConj_iff (p := 3) 1 (by decide) x).mp hc)
    exact hx (by simpa [I3, mkSL2, mat2] using this)
  have hne_nI : ∀ x : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3), x.1 0 1 ≠ 0 → ¬IsConj nI3 x := by
    intro x hx hc; have := congrArg (fun g => g.1 0 1) ((sl2_center_isConj_iff (p := 3) (-1) (by decide) x).mp hc)
    exact hx (by simpa [nI3, mkSL2, mat2] using this)
  apply conjCard_of_reps reps
  · intro i j hij hc
    have htr : (![2, 1, 0, 2, 2, 1, 1] : Fin 7 → ZMod 3) i = (![2, 1, 0, 2, 2, 1, 1] : Fin 7 → ZMod 3) j := by
      rw [← hc_tr i, ← hc_tr j]; exact sl2_conj_trace hc
    rcases hcases i j hij htr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne_I u1 (by decide) hc
    · exact hne_I u2 (by decide) hc
    · exact hne_I u1 (by decide) hc.symm
    · exact hne_I u2 (by decide) hc.symm
    · exact hne_nI v1 (by decide) hc
    · exact hne_nI v2 (by decide) hc
    · exact hne_nI v1 (by decide) hc.symm
    · exact hne_nI v2 (by decide) hc.symm
    · exact sl2_unip_not_conj (p := 3) 1 1 2 (by decide) (by decide) (by decide) hns3 hc
    · exact sl2_unip_not_conj (p := 3) 1 2 1 (by decide) (by decide) (by decide) hns3' hc
    · exact sl2_unip_not_conj (p := 3) (-1) 1 2 (by decide) (by decide) (by decide) hns3 hc
    · exact sl2_unip_not_conj (p := 3) (-1) 2 1 (by decide) (by decide) (by decide) hns3' hc
  · rw [Fin.sum_univ_seven, hcard]
    have h0 : reps 0 = I3 := rfl
    have h1 : reps 1 = nI3 := rfl
    have h2 : reps 2 = J3 := rfl
    have h3 : reps 3 = u1 := rfl
    have h4 : reps 4 = u2 := rfl
    have h5 : reps 5 = v1 := rfl
    have h6 : reps 6 = v2 := rfl
    simp only [h0, h1, h2, h3, h4, h5, h6, hcent_I, hcent_nI, hcent_J, hcent_u1, hcent_u2, hcent_v1, hcent_v2]

lemma sl2_5_conj :
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) = 120 ∧
      conjCard (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) = 9 ∧ 9 = 1 + 8 := by
  have hcard : Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) = 120 := by
    rw [sl2_zmod_card 5]
  refine ⟨hcard, ?_, rfl⟩
  let I5 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) := mkSL2 1 0 0 1 (by decide)
  let nI5 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) := mkSL2 (-1) 0 0 (-1) (by decide)
  let J5 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) := mkSL2 0 (-1) 1 0 (by decide)
  let w3 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) := mkSL2 0 (-1) 1 (-1) (by decide)
  let w6 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) := mkSL2 0 (-1) 1 1 (by decide)
  let u1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) := mkSL2 1 1 0 1 (by decide)
  let u2 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) := mkSL2 1 2 0 1 (by decide)
  let v1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) := mkSL2 (-1) 1 0 (-1) (by decide)
  let v2 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) := mkSL2 (-1) 2 0 (-1) (by decide)
  let reps : Fin 9 → Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) := ![I5, nI5, J5, w3, w6, u1, u2, v1, v2]
  have hns5 : ¬∃ t : ZMod 5, t ^ 2 * (1 : ZMod 5) = 2 := by decide
  have hns5' : ¬∃ t : ZMod 5, t ^ 2 * (2 : ZMod 5) = 1 := by decide
  have hc_tr : ∀ i : Fin 9, (reps i).1.trace = ![2, 3, 0, 4, 1, 2, 2, 3, 3] i := fun i => by
    fin_cases i <;> decide
  have hcent_I : (Finset.univ.filter fun x => IsConj I5 x).card = 1 := by
    rw [class_card_of_cent I5 120 (by rw [← hcard]; exact cent_center_card (p := 5) 1 (by decide)) (by omega), hcard]
  have hcent_nI : (Finset.univ.filter fun x => IsConj nI5 x).card = 1 := by
    rw [class_card_of_cent nI5 120 (by rw [← hcard]; exact cent_center_card (p := 5) (-1) (by decide)) (by omega), hcard]
  have hcent_J : (Finset.univ.filter fun x => IsConj J5 x).card = 30 := by
    have hc : centCard J5 = 4 := by
      have h := cent_mat_card (p := 5) 0
      have hcnt : (Finset.univ.filter fun uv : ZMod 5 × ZMod 5 => uv.1 ^ 2 + uv.2 ^ 2 = 1).card = 4 := by decide
      simpa [J5, hcnt] using h
    rw [class_card_of_cent J5 4 hc (by omega), hcard]
  have hcent_w3 : (Finset.univ.filter fun x => IsConj w3 x).card = 20 := by
    have hc : centCard w3 = 6 := by
      have h := cent_mat_card (p := 5) (-1)
      have hcnt : (Finset.univ.filter fun uv : ZMod 5 × ZMod 5 => uv.1 ^ 2 + -(uv.1 * uv.2) + uv.2 ^ 2 = 1).card = 6 := by decide
      simpa [w3, hcnt] using h
    rw [class_card_of_cent w3 6 hc (by omega), hcard]
  have hcent_w6 : (Finset.univ.filter fun x => IsConj w6 x).card = 20 := by
    have hc : centCard w6 = 6 := by
      have h := cent_mat_card (p := 5) 1
      have hcnt : (Finset.univ.filter fun uv : ZMod 5 × ZMod 5 => uv.1 ^ 2 + uv.1 * uv.2 + uv.2 ^ 2 = 1).card = 6 := by decide
      simpa [w6, hcnt] using h
    rw [class_card_of_cent w6 6 hc (by omega), hcard]
  have hcent_u1 : (Finset.univ.filter fun x => IsConj u1 x).card = 12 := by
    rw [class_card_of_cent u1 10 (cent_unip_card (p := 5) (by decide) 1 1 (by decide) (by decide)) (by omega), hcard]
  have hcent_u2 : (Finset.univ.filter fun x => IsConj u2 x).card = 12 := by
    rw [class_card_of_cent u2 10 (cent_unip_card (p := 5) (by decide) 1 2 (by decide) (by decide)) (by omega), hcard]
  have hcent_v1 : (Finset.univ.filter fun x => IsConj v1 x).card = 12 := by
    rw [class_card_of_cent v1 10 (cent_unip_card (p := 5) (by decide) (-1) 1 (by decide) (by decide)) (by omega), hcard]
  have hcent_v2 : (Finset.univ.filter fun x => IsConj v2 x).card = 12 := by
    rw [class_card_of_cent v2 10 (cent_unip_card (p := 5) (by decide) (-1) 2 (by decide) (by decide)) (by omega), hcard]
  have hcases : ∀ i j : Fin 9, i ≠ j → (![2, 3, 0, 4, 1, 2, 2, 3, 3] : Fin 9 → ZMod 5) i =
      (![2, 3, 0, 4, 1, 2, 2, 3, 3] : Fin 9 → ZMod 5) j →
      (i = 0 ∧ j = 5) ∨ (i = 0 ∧ j = 6) ∨ (i = 5 ∧ j = 0) ∨ (i = 6 ∧ j = 0) ∨
      (i = 1 ∧ j = 7) ∨ (i = 1 ∧ j = 8) ∨ (i = 7 ∧ j = 1) ∨ (i = 8 ∧ j = 1) ∨
      (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) ∨ (i = 7 ∧ j = 8) ∨ (i = 8 ∧ j = 7) := by decide
  have hne_I : ∀ x : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5), x.1 0 1 ≠ 0 → ¬IsConj I5 x := by
    intro x hx hc; have := congrArg (fun g => g.1 0 1) ((sl2_center_isConj_iff (p := 5) 1 (by decide) x).mp hc)
    exact hx (by simpa [I5, mkSL2, mat2] using this)
  have hne_nI : ∀ x : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5), x.1 0 1 ≠ 0 → ¬IsConj nI5 x := by
    intro x hx hc; have := congrArg (fun g => g.1 0 1) ((sl2_center_isConj_iff (p := 5) (-1) (by decide) x).mp hc)
    exact hx (by simpa [nI5, mkSL2, mat2] using this)
  apply conjCard_of_reps reps
  · intro i j hij hc
    have htr : (![2, 3, 0, 4, 1, 2, 2, 3, 3] : Fin 9 → ZMod 5) i = (![2, 3, 0, 4, 1, 2, 2, 3, 3] : Fin 9 → ZMod 5) j := by
      rw [← hc_tr i, ← hc_tr j]; exact sl2_conj_trace hc
    rcases hcases i j hij htr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne_I u1 (by decide) hc
    · exact hne_I u2 (by decide) hc
    · exact hne_I u1 (by decide) hc.symm
    · exact hne_I u2 (by decide) hc.symm
    · exact hne_nI v1 (by decide) hc
    · exact hne_nI v2 (by decide) hc
    · exact hne_nI v1 (by decide) hc.symm
    · exact hne_nI v2 (by decide) hc.symm
    · exact sl2_unip_not_conj (p := 5) 1 1 2 (by decide) (by decide) (by decide) hns5 hc
    · exact sl2_unip_not_conj (p := 5) 1 2 1 (by decide) (by decide) (by decide) hns5' hc
    · exact sl2_unip_not_conj (p := 5) (-1) 1 2 (by decide) (by decide) (by decide) hns5 hc
    · exact sl2_unip_not_conj (p := 5) (-1) 2 1 (by decide) (by decide) (by decide) hns5' hc
  · rw [Fin.sum_univ_succ, Fin.sum_univ_eight, hcard]
    have h0 : reps 0 = I5 := rfl
    have h1 : reps (Fin.succ 0) = nI5 := rfl
    have h2 : reps (Fin.succ 1) = J5 := rfl
    have h3 : reps (Fin.succ 2) = w3 := rfl
    have h4 : reps (Fin.succ 3) = w6 := rfl
    have h5 : reps (Fin.succ 4) = u1 := rfl
    have h6 : reps (Fin.succ 5) = u2 := rfl
    have h7 : reps (Fin.succ 6) = v1 := rfl
    have h8 : reps (Fin.succ 7) = v2 := rfl
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8,
      hcent_I, hcent_nI, hcent_J, hcent_w3, hcent_w6, hcent_u1, hcent_u2, hcent_v1, hcent_v2]
    norm_num

end OMA.P_mo_89621

open OMA.P_mo_89621 OMA.S_mo_89621 in
theorem OMA.solution : type_of% @OMA.S_mo_89621.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _ _
    have hburn := @orbit_card_eq_conj_sum G _ _ _
    refine ⟨hburn, ?_⟩
    have hGne : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
    rw [← Finset.sum_div]
    have hsum : (∑ g : G, centCard g) = commPairsCard G := by
      simp_rw [centCard, commPairsCard]
      rw [show (Finset.univ.filter fun p : G × G => p.1 * p.2 = p.2 * p.1) =
          (Finset.univ.sigma fun g : G => Finset.univ.filter fun h : G => g * h = h * g).map
            ⟨fun ⟨g, h⟩ => (g, h), fun ⟨_, _⟩ ⟨_, _⟩ he => by cases he; rfl⟩ by
        ext ⟨g, h⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
          Function.Embedding.coeFn_mk]
        exact ⟨fun hx => ⟨⟨g, h⟩, hx, rfl⟩, fun ⟨⟨a, b⟩, hab, heq⟩ => by cases heq; exact hab⟩]
      rw [Finset.card_map, Finset.card_sigma]
    rw [show (∑ g : G, (centCard g : ℚ)) = ((∑ g : G, centCard g : ℕ) : ℚ) by push_cast; rfl,
      hsum, hburn]
    push_cast; field_simp [hGne]
  · intro G _ _ _
    unfold conjCard
    rw [← Nat.card_eq_fintype_card]
    symm
    apply Nat.card_congr
    refine Equiv.ofBijective (fun g : G => ConjClasses.mk g) ⟨?_, ?_⟩
    · intro a b h
      obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
      rw [mul_comm c a, mul_assoc, mul_inv_cancel, mul_one] at hc
      exact hc
    · intro q; obtain ⟨g, rfl⟩ := ConjClasses.exists_rep q; exact ⟨g, rfl⟩
  · -- Q_8 = QuaternionGroup 2
    have hcard : Fintype.card (QuaternionGroup 2) = 8 := by decide
    refine ⟨hcard, ?_, rfl⟩
    let reps : Fin 5 → QuaternionGroup 2 := ![.a 0, .a 2, .a 1, .xa 0, .xa 1]
    have hq8 : ∀ i j : Fin 5, i ≠ j → ∀ g : QuaternionGroup 2,
        g * reps i * g⁻¹ ≠ reps j := by decide
    apply conjCard_of_reps reps
    · intro i j hij hc
      obtain ⟨g, hg⟩ := isConj_iff.mp hc
      exact hq8 i j hij g hg
    · rw [hcard]; decide
  · exact sl2_3_conj
  · exact sl2_5_conj
