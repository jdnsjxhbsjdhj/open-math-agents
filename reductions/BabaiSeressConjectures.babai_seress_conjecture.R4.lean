import FormalConjectures.Wikipedia.DiameterSimpleFiniteGroups

-- Reduction BabaiSeressConjectures.babai_seress_conjecture.R4 of Babai–Seress Conjecture (Conjecture 1.7)
-- Credit: @jangsa

/-
# The Babai–Seress conjecture at two generating-set sizes

Both inputs remain open. H1 asks small generating sets to reach just
over the square root of the group order. We retain a generating subset
of exactly that size. Only these sets need to satisfy H2.

In H2 the summand at x is the reciprocal of the number of elements
in all right cosets reachable from Hx in k steps. Each coset has |H|
elements. Thus the sum is the average, over starting cosets, of the
reciprocal of the fraction of cosets reached. The individual fractions
may be very small. The subgroup H must be abelian and each of its
elements must have a small power equal to the identity or conjugate
to the element or its inverse.

Two estimates behind the reduction apply in any finite group.

* In the coset space, a ball of radius k floor(log₂ |G|) has total
  reciprocal-volume weight at least one half. Packing disjoint balls
  turns the average estimate into a radius bound.
* If every Hx has a representative of length at most R and the power
  condition holds with bound B, the diameter is at most
  R + B (2R + 1) floor(log₂ |H|). Every representative of Hg induces
  the same conjugation on H as g, so a digit in a power costs little.
  When adjoining a cyclic factor we charge only the increase in the
  logarithm of the subgroup order.

Exponents a and b in H1 and H2 give exponent a + 3b + 15 in the target.
-/

namespace OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R4

open BabaiSeressConjectures
open scoped ENat

/-- Small generating sets need only reach more than √|G| distinct elements. -/
def H1 : Prop :=
  ∃ a : ℕ, ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    (∃ x y : G, x * y ≠ y * x) →
    ∀ T : Set G, Subgroup.closure T = ⊤ → T.ncard ≤ Nat.log 2 (Fintype.card G) →
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ Real.log (Fintype.card G) ^ a ∧
      Nat.sqrt (Fintype.card G) < {x : G | (cayleyGraph T).edist 1 x ≤ r}.ncard

/-- At a single cardinality, ask for an abelian subgroup with
shortcuts for powers and a harmonic volume estimate on its right cosets.
The base d can depend on the individual element of H. -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    (∃ x y : G, x * y ≠ y * x) →
    ∀ A : Set G, Subgroup.closure A = ⊤ → A.ncard = Nat.sqrt (Fintype.card G) + 1 →
    ∃ (H : Subgroup G) (B k : ℕ),
      (B : ℝ) ≤ Real.log (Fintype.card G) ^ b ∧ (k : ℝ) ≤ Real.log (Fintype.card G) ^ b ∧
      (∀ u ∈ H, ∀ v ∈ H, u * v = v * u) ∧
      (∀ x ∈ H, ∃ d : ℕ, 2 ≤ d ∧ d ≤ B ∧
        (x ^ d = 1 ∨ ∃ g : G, x ^ d = g⁻¹ * x * g ∨ x ^ d = g⁻¹ * x⁻¹ * g)) ∧
      (∑ x : G, (1 : ℝ) /
        {y : G | ∃ h ∈ H, (cayleyGraph A).edist (h * x) y ≤ k}.ncard) ≤
        Real.log (Fintype.card G) ^ b

section

variable {G : Type} [Group G] {S : Set G} {H K : Subgroup G}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91/reductions/BabaiSeressConjectures.babai_seress_conjecture.R3.lean (via LTS Wiki)
-- Adapted from shift. The logarithm comparison and final supremum argument also use R3.
/-- Left translation preserves every bound on undirected Cayley distance. -/
lemma translate {x y : G} {d : ℕ} (a : G)
    (h : (cayleyGraph S).edist x y ≤ d) :
    (cayleyGraph S).edist (a * x) (a * y) ≤ d := by
  let f : (cayleyGraph S) →g (cayleyGraph S) :=
    { toFun := fun z => a * z
      map_rel' := by
        intro b c hbc
        simp only [cayleyGraph, SimpleGraph.fromRel_adj] at hbc ⊢
        simpa [mul_assoc] using hbc }
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_of_lt (lt_of_le_of_lt h (ENat.natCast_lt_top _)))
  have hw' := (w.map f).edist_le
  rw [SimpleGraph.Walk.length_map, hw] at hw'
  exact hw'.trans h

lemma mul_short {x y : G} {d e : ℕ}
    (hx : (cayleyGraph S).edist 1 x ≤ d) (hy : (cayleyGraph S).edist 1 y ≤ e) :
    (cayleyGraph S).edist 1 (x * y) ≤ ↑(d + e) := by
  have h := translate x hy
  rw [mul_one] at h
  rw [Nat.cast_add]
  exact (cayleyGraph S).edist_triangle.trans (add_le_add hx h)

lemma inv_short {x : G} {d : ℕ} (hx : (cayleyGraph S).edist 1 x ≤ d) :
    (cayleyGraph S).edist 1 x⁻¹ ≤ d := by
  have h := translate x⁻¹ hx
  rwa [inv_mul_cancel, mul_one, SimpleGraph.edist_comm] at h

lemma pow_short {x : G} {d : ℕ} (hx : (cayleyGraph S).edist 1 x ≤ d) (n : ℕ) :
    (cayleyGraph S).edist 1 (x ^ n) ≤ ↑(n * d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_short ih hx

lemma generator_short {x : G} (hx : x ∈ S) :
    (cayleyGraph S).edist 1 x ≤ ↑(1 : ℕ) := by
  rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
  by_cases h : (1 : G) = x
  · exact .inr h
  · exact .inl (by
      rw [cayleyGraph, SimpleGraph.fromRel_adj]
      exact ⟨h, .inl (by simpa using hx)⟩)

/-- A predicate that holds at the identity and survives every step holds everywhere. -/
lemma propagate (hS : Subgroup.closure S = ⊤) (P : G → Prop)
    (h : P 1) (hs : ∀ x y, P x → (cayleyGraph S).edist x y ≤ 1 → P y) :
    ∀ x, P x := by
  intro x
  have hx : x ∈ Subgroup.closure S := hS.symm ▸ Subgroup.mem_top x
  refine Subgroup.closure_induction_right (p := fun u _ => P u) h ?_ ?_ hx
  · intro a _ b hb ha
    apply hs a _ ha
    simpa only [mul_one, Nat.cast_one] using translate a (generator_short hb)
  · intro a _ b hb ha
    apply hs a _ ha
    simpa only [mul_one, Nat.cast_one] using translate a (inv_short (generator_short hb))

/-- One generator in A can be simulated by r steps in S. -/
lemma simulate {A : Set G} {r d : ℕ}
    (hA : ∀ x ∈ A, (cayleyGraph S).edist 1 x ≤ r)
    {x y : G} (h : (cayleyGraph A).edist x y ≤ d) :
    (cayleyGraph S).edist x y ≤ ↑(d * r) := by
  have adj {a b : G} (hab : (cayleyGraph A).Adj a b) :
      (cayleyGraph S).edist a b ≤ r := by
    rw [cayleyGraph, SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with hab | hba
    · simpa using translate a (hA _ hab)
    · rw [SimpleGraph.edist_comm]
      simpa using translate b (hA _ hba)
  have walk {a b : G} (w : (cayleyGraph A).Walk a b) :
      (cayleyGraph S).edist a b ≤ ↑(w.length * r) := by
    induction w with
    | nil => simp
    | cons hab w ih =>
      rw [SimpleGraph.Walk.length_cons, Nat.succ_mul, Nat.add_comm, Nat.cast_add]
      exact (cayleyGraph S).edist_triangle.trans (add_le_add (adj hab) ih)
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_of_lt (lt_of_le_of_lt h (ENat.natCast_lt_top _)))
  have hwd : w.length ≤ d := by exact_mod_cast hw.le.trans h
  exact (walk w).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hwd))

end

section

variable {G : Type} [Group G] {S : Set G} {H K : Subgroup G}

/-- A short representative of Hg induces the same conjugation as g on H. -/
lemma conjugate_short {R d : ℕ}
    (ab : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x)
    (cover : ∀ x : G, ∃ h ∈ H, (cayleyGraph S).edist h x ≤ R)
    {z : G} (hz : z ∈ H) (hd : (cayleyGraph S).edist 1 z ≤ d) (g : G) :
    (cayleyGraph S).edist 1 (g⁻¹ * z * g) ≤ ↑(d + 2 * R) := by
  obtain ⟨h, hh, hg⟩ := cover g
  have hs := translate h⁻¹ hg
  rw [inv_mul_cancel] at hs
  have he : (h⁻¹ * g)⁻¹ * z * (h⁻¹ * g) = g⁻¹ * z * g := by
    rw [mul_inv_rev, inv_inv, mul_assoc g⁻¹ h, ab h hh z hz]
    group
  have hlen := mul_short (mul_short (inv_short hs) hd) hs
  rwa [he, show R + d + R = d + 2 * R by omega] at hlen

/-- Evaluate a power in radix b. Conjugating the current word costs two
short representatives, independent of the size of the exponent so far. -/
lemma radix_short {R B b : ℕ} {x : G}
    (ab : ∀ u ∈ H, ∀ v ∈ H, u * v = v * u)
    (cover : ∀ u : G, ∃ h ∈ H, (cayleyGraph S).edist h u ≤ R)
    (hx : x ∈ H) (hs : (cayleyGraph S).edist 1 x ≤ ↑(2 * R + 1))
    (hb : 2 ≤ b) (hB : b ≤ B)
    (hp : x ^ b = 1 ∨ ∃ g : G, x ^ b = g⁻¹ * x * g ∨ x ^ b = g⁻¹ * x⁻¹ * g)
    {k n : ℕ} (hn : n < 2 ^ k) :
    (cayleyGraph S).edist 1 (x ^ n) ≤ ↑(k * (B * (2 * R + 1))) := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this]
  | succ k ih =>
    rw [pow_succ] at hn
    have q := ih ((Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
      (lt_of_lt_of_le hn (Nat.mul_le_mul_left _ hb)))
    have step : (cayleyGraph S).edist 1 ((x ^ (n / b)) ^ b) ≤
        ↑(k * (B * (2 * R + 1)) + 2 * R) := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      rcases hp with e | ⟨g, e | e⟩
      · simp [e]
      · rw [e, show (g⁻¹ * x * g) ^ (n / b) = g⁻¹ * x ^ (n / b) * g by
          simpa only [inv_inv] using (conj_pow (a := g⁻¹) (b := x) (i := n / b))]
        exact conjugate_short ab cover (H.pow_mem hx _) q g
      · rw [e, show (g⁻¹ * x⁻¹ * g) ^ (n / b) = g⁻¹ * (x ^ (n / b))⁻¹ * g by
          simpa only [inv_inv, inv_pow] using (conj_pow (a := g⁻¹) (b := x⁻¹) (i := n / b))]
        exact conjugate_short ab cover (H.inv_mem (H.pow_mem hx _)) (inv_short q) g
    have hm := Nat.mod_lt n (by omega : 0 < b)
    have hd := Nat.mul_le_mul_right (2 * R + 1) (show n % b + 1 ≤ B by omega)
    rw [Nat.add_mul, Nat.one_mul] at hd
    have res := mul_short step (pow_short hs (n % b))
    rw [← pow_mul', ← pow_add, Nat.div_add_mod] at res
    rw [Nat.succ_mul]
    exact res.trans (Nat.cast_le.mpr (by omega))

/-- If all short elements of H belonged to K, every vertex could be
reached from K at radius R, forcing the whole of H into K. -/
lemma short_outside {R : ℕ} (hS : Subgroup.closure S = ⊤)
    (cover : ∀ u : G, ∃ h ∈ H, (cayleyGraph S).edist h u ≤ R)
    (lt : K < H) :
    ∃ x ∈ H, x ∉ K ∧ (cayleyGraph S).edist 1 x ≤ ↑(2 * R + 1) := by
  by_contra! fail
  have back {k x : G} (hk : k ∈ K) (hx : x ∈ H)
      (hd : (cayleyGraph S).edist k x ≤ ↑(2 * R + 1)) : x ∈ K := by
    by_contra hn
    have h := translate k⁻¹ hd
    rw [inv_mul_cancel] at h
    apply (fail (k⁻¹ * x) (H.mul_mem (H.inv_mem (lt.le hk)) hx) ?_).not_ge h
    intro hmem
    exact hn (by simpa using K.mul_mem hk hmem)
  have reach : ∀ u : G, ∃ k ∈ K, (cayleyGraph S).edist k u ≤ R := by
    apply propagate hS
    · exact ⟨1, K.one_mem, by simp⟩
    rintro u v ⟨k, hk, hku⟩ huv
    obtain ⟨x, hx, hxv⟩ := cover v
    refine ⟨x, back hk hx ?_, hxv⟩
    rw [SimpleGraph.edist_comm] at hxv
    rw [show 2 * R + 1 = R + 1 + R by omega, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    exact SimpleGraph.edist_triangle.trans (add_le_add
      (SimpleGraph.edist_triangle.trans (add_le_add hku huv)) hxv)
  obtain ⟨x, hx, hn⟩ := SetLike.exists_of_lt lt
  obtain ⟨k, hk, hd⟩ := reach x
  exact hn (back hk hx (hd.trans (Nat.cast_le.mpr (by omega))))

end

section

variable {G : Type} [Group G] {H K J : Subgroup G} {x : G}

/-- Let k be the difference of the integer base-two logarithms of the
orders of J and K. Among the first 2^(k + 1) powers of x, two lie in
one right coset of K. There is no normality assumption. -/
lemma short_period [Finite G] (h : K ≤ J) (hx : x ∈ J) :
    ∃ d : ℕ, 0 < d ∧ d < 2 ^ (Nat.log 2 (Nat.card J) - Nat.log 2 (Nat.card K) + 1) ∧
      x ^ d ∈ K := by
  let k := Nat.log 2 (Nat.card J) - Nat.log 2 (Nat.card K)
  by_contra! bad
  have eqexp {a b : K} {i j : Fin (2 ^ (k + 1))}
      (he : (a : G) * x ^ (i : ℕ) = (b : G) * x ^ (j : ℕ)) : (j : ℕ) ≤ i := by
    by_contra! lt
    refine bad ((j : ℕ) - i) (by omega) (lt_of_le_of_lt (Nat.sub_le _ _) j.isLt) ?_
    have e : (b : G)⁻¹ * a = x ^ ((j : ℕ) - i) := by
      apply mul_right_cancel (b := x ^ (i : ℕ))
      rw [mul_assoc, he, inv_mul_cancel_left, ← pow_add, Nat.sub_add_cancel lt.le]
    rw [← e]
    exact K.mul_mem (K.inv_mem b.property) a.property
  let f : K × Fin (2 ^ (k + 1)) → J := fun p =>
    ⟨p.1.val * x ^ p.2.val, J.mul_mem (h p.1.property) (J.pow_mem hx _)⟩
  have inj : Function.Injective f := by
    rintro ⟨a, i⟩ ⟨b, j⟩ e
    have he : (a : G) * x ^ (i : ℕ) = (b : G) * x ^ (j : ℕ) := congrArg Subtype.val e
    have hij : i = j := Fin.ext (le_antisymm (eqexp he.symm) (eqexp he))
    subst j
    exact Prod.ext (Subtype.ext (mul_right_cancel he)) rfl
  have bound := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod, Nat.card_fin] at bound
  have le : Nat.log 2 (Nat.card K) ≤ Nat.log 2 (Nat.card J) :=
    Nat.log_mono_right (Subgroup.card_le_of_le h)
  apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.card J)).not_ge
  rw [show (Nat.log 2 (Nat.card J)).succ = Nat.log 2 (Nat.card K) + (k + 1) by
        unfold k; omega, pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 Nat.card_pos.ne')).trans bound

/-- Reduction modulo any positive period, using the nearer endpoint. -/
lemma signed_power {d k n : ℕ} (pos : 0 < d) (small : d < 2 ^ (k + 1))
    (hd : x ^ d ∈ K) :
    ∃ z ∈ K, ∃ i : ℕ, i < 2 ^ k ∧ (z * x ^ i = x ^ n ∨ z * (x ^ i)⁻¹ = x ^ n) := by
  have hm := Nat.mod_lt n pos
  have hq : x ^ (d * (n / d)) ∈ K := by rw [pow_mul]; exact K.pow_mem hd _
  rw [pow_succ] at small
  by_cases hi : n % d < 2 ^ k
  · exact ⟨_, hq, n % d, hi, Or.inl (by rw [← pow_add, Nat.div_add_mod])⟩
  refine ⟨_, K.mul_mem hq hd, d - n % d, by omega, Or.inr ?_⟩
  rw [mul_inv_eq_iff_eq_mul, ← pow_add, ← pow_add]
  congr 1
  have hdiv := Nat.div_add_mod n d
  omega

/-- A normal form for adjoining a single element that centralizes K. -/
lemma normal_form [Finite G] (hx : x ∈ H) (hK : K ≤ H)
    (ab : ∀ u ∈ H, ∀ v ∈ H, u * v = v * u) {y : G}
    (hy : y ∈ Subgroup.closure (insert x (K : Set G))) :
    ∃ z ∈ K, ∃ n : ℕ, z * x ^ n = y := by
  have h : ∃ z ∈ K, ∃ w ∈ Subgroup.zpowers x, z * w = y := by
    refine Subgroup.closure_induction
      (p := fun t _ => ∃ z ∈ K, ∃ w ∈ Subgroup.zpowers x, z * w = t) ?_ ?_ ?_ ?_ hy
    · rintro t (rfl | ht)
      · exact ⟨1, K.one_mem, _, Subgroup.mem_zpowers _, one_mul _⟩
      · exact ⟨t, ht, 1, (Subgroup.zpowers _).one_mem, mul_one _⟩
    · exact ⟨1, K.one_mem, 1, (Subgroup.zpowers _).one_mem, one_mul _⟩
    · rintro _ _ _ _ ⟨a, ha, u, hu, rfl⟩ ⟨b, hb, v, hv, rfl⟩
      refine ⟨_, K.mul_mem ha hb, _, (Subgroup.zpowers _).mul_mem hu hv, ?_⟩
      have eq := ab b (hK hb) u (Subgroup.zpowers_le.mpr hx hu)
      rw [mul_assoc a, ← mul_assoc b, eq, mul_assoc, mul_assoc]
    · rintro _ _ ⟨a, ha, u, hu, rfl⟩
      exact ⟨_, K.inv_mem ha, _, (Subgroup.zpowers _).inv_mem hu, by
        rw [ab a (hK ha) u (Subgroup.zpowers_le.mpr hx hu), mul_inv_rev]⟩
  obtain ⟨z, hz, w, hw, he⟩ := h
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hw)
  exact ⟨z, hz, n, he⟩

end

section

variable {G : Type} [Group G] [Finite G] {S : Set G} {H : Subgroup G}

/-- Lift a radius bound for the right cosets Hx. Each strict enlargement
K < J inside H costs at most the *difference* of the two logarithms
times B(2R + 1), so the cost telescopes even in high rank. -/
lemma lift_radius {R B : ℕ} (hS : Subgroup.closure S = ⊤)
    (ab : ∀ u ∈ H, ∀ v ∈ H, u * v = v * u)
    (power : ∀ x ∈ H, ∃ b : ℕ, 2 ≤ b ∧ b ≤ B ∧
      (x ^ b = 1 ∨ ∃ g : G, x ^ b = g⁻¹ * x * g ∨ x ^ b = g⁻¹ * x⁻¹ * g))
    (cover : ∀ u : G, ∃ h ∈ H, (cayleyGraph S).edist h u ≤ R) :
    (cayleyGraph S).diam ≤ Nat.log 2 (Nat.card H) * (B * (2 * R + 1)) + R := by
  let c := B * (2 * R + 1)
  let U : Set (Subgroup G) := {K | K ≤ H ∧ ∀ z ∈ K,
    (cayleyGraph S).edist 1 z ≤ ↑(Nat.log 2 (Nat.card K) * c)}
  have bot : (⊥ : Subgroup G) ∈ U := by
    refine ⟨bot_le, fun z hz => ?_⟩
    rw [Subgroup.mem_bot.mp hz]
    simp
  obtain ⟨K, ⟨le, short⟩, maximal⟩ := (Set.toFinite U).exists_maximal ⟨⊥, bot⟩
  have eq : K = H := by
    by_contra hne
    obtain ⟨x, hx, outside, hs⟩ := short_outside hS cover (lt_of_le_of_ne le hne)
    obtain ⟨b, hb, hB, hp⟩ := power x hx
    let J := Subgroup.closure (insert x (K : Set G))
    have xJ : x ∈ J := Subgroup.subset_closure (Set.mem_insert _ _)
    have KJ : K ≤ J := fun z hz => Subgroup.subset_closure (Set.mem_insert_of_mem _ hz)
    have JH : J ≤ H := (Subgroup.closure_le H).mpr (Set.insert_subset hx le)
    let k := Nat.log 2 (Nat.card J) - Nat.log 2 (Nat.card K)
    have hk : Nat.log 2 (Nat.card K) + k = Nat.log 2 (Nat.card J) :=
      Nat.add_sub_of_le (Nat.log_mono_right (Subgroup.card_le_of_le KJ))
    obtain ⟨d, pos, small, hd⟩ := short_period KJ xJ
    apply outside
    suffices hJ : J ∈ U from maximal hJ KJ xJ
    refine ⟨JH, ?_⟩
    intro y hy
    obtain ⟨z, hz, n, rfl⟩ := normal_form hx le ab hy
    obtain ⟨w, hw, i, hi, e⟩ := signed_power (n := n) pos small hd
    have hi' := radix_short ab cover hx hs hb hB hp hi
    have hz' := short _ (K.mul_mem hz hw)
    rw [← hk, Nat.add_mul]
    rcases e with e | e
    · rw [← e, ← mul_assoc]
      exact mul_short hz' hi'
    · rw [← e, ← mul_assoc]
      exact mul_short hz' (inv_short hi')
  subst K
  have hd : (cayleyGraph S).ediam ≤ ↑(Nat.log 2 (Nat.card H) * c + R) := by
    apply SimpleGraph.ediam_le_iff.mpr
    intro x y
    obtain ⟨h, hh, hxy⟩ := cover (x⁻¹ * y)
    have he : (cayleyGraph S).edist 1 (x⁻¹ * y) ≤ ↑(Nat.log 2 (Nat.card H) * c + R) := by
      rw [Nat.cast_add]
      exact SimpleGraph.edist_triangle.trans (add_le_add (short h hh) hxy)
    simpa using translate x he
  simpa only [SimpleGraph.diam, ENat.toNat_natCast, c] using
    ENat.toNat_le_toNat hd (ENat.natCast_ne_top _)

end

/-- Each enlarged ball carries mass at least one half for any weights
dominating the reciprocal sizes of the small balls. Somewhere among
the first log₂ |V| + 1 increments of r the volume at most doubles. -/
lemma ball_mass {V : Type} [Fintype V] {r : ℕ} {w : V → ℝ} {T : V → ℕ → Finset V}
    (self : ∀ x n, x ∈ T x n)
    (mono : ∀ x {n m}, n ≤ m → T x n ⊆ T x m)
    (tri : ∀ x y z n m, y ∈ T x n → z ∈ T y m → z ∈ T x (n + m))
    (pos : ∀ y, 0 ≤ w y) (weight : ∀ y, 1 ≤ (T y r).card * w y)
    (x : V) :
    1 ≤ 2 * ∑ y ∈ T x (Nat.log 2 (Fintype.card V) * r), w y := by
  let L := Nat.log 2 (Fintype.card V)
  have doubling : ∃ j ≤ L, (T x (j * r + r)).card ≤ 2 * (T x (j * r)).card := by
    by_contra! grow
    have lower (j : ℕ) (hj : j ≤ L + 1) : 2 ^ j ≤ (T x (j * r)).card := by
      induction j with
      | zero => exact Finset.card_pos.mpr ⟨x, self x _⟩
      | succ j ih =>
        rw [Nat.succ_mul, pow_succ']
        exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans (grow j (by omega)).le
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Fintype.card V)).not_ge
      ((lower (L + 1) le_rfl).trans (Finset.card_le_univ _))
  obtain ⟨j, hj, hd⟩ := doubling
  let A := T x (j * r)
  have hA : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, self x _⟩)
  have hy (y : V) (h : y ∈ A) : (1 : ℝ) ≤ 2 * A.card * w y := by
    have hle : (T y r).card ≤ 2 * A.card := (Finset.card_le_card
      (fun z hz => tri x y z (j * r) r h hz)).trans hd
    exact (weight y).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (pos y))
  have hs := Finset.sum_le_sum hy
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hs
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (mono x (Nat.mul_le_mul_right r hj)) (fun y _ _ => pos y)
  apply le_trans _ (mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 2))
  apply le_of_mul_le_mul_left _ hA
  rw [mul_one, ← mul_assoc, mul_comm (A.card : ℝ)]
  exact hs

section

variable {G : Type} [Group G] [Fintype G] {S : Set G} {H : Subgroup G}

/-- Packing disjoint balls along successive frontiers. The family may
come from a pseudometric, and individual ball volumes can vary. -/
lemma pack {R : ℕ} {w : G → ℝ} {T : G → ℕ → Finset G} {q : ℝ}
    (hS : Subgroup.closure S = ⊤)
    (self : ∀ x n, x ∈ T x n)
    (edge : ∀ x y, (cayleyGraph S).edist x y ≤ 1 → y ∈ T x 1)
    (mono : ∀ x {n m}, n ≤ m → T x n ⊆ T x m)
    (sym : ∀ x y n, y ∈ T x n → x ∈ T y n)
    (tri : ∀ x y z n m, y ∈ T x n → z ∈ T y m → z ∈ T x (n + m))
    (pos : ∀ x, 0 ≤ w x) (total : ∑ x, w x ≤ q)
    (mass : ∀ x, 1 ≤ 2 * ∑ y ∈ T x R, w y) :
    ∀ u, u ∈ T 1 (⌊2 * q⌋₊ * (2 * R + 1)) := by
  classical
  have front (n : ℕ) {u : G} (hu : u ∉ T 1 n) : ∃ v ∉ T 1 n, v ∈ T 1 (n + 1) := by
    by_contra! no
    apply hu
    refine propagate hS (fun x => x ∈ T 1 n) (self 1 n) ?_ u
    intro a b ha e
    by_contra hb
    exact no b hb (tri 1 a b n 1 ha (edge a b e))
  let d := 2 * R + 1
  have count (j : ℕ) {u : G} (far : u ∉ T 1 (j * d)) :
      (j : ℝ) + 1 ≤ 2 * ∑ y ∈ T 1 (j * d + R), w y := by
    induction j with
    | zero => simpa using mass 1
    | succ j ih =>
      rw [Nat.succ_mul] at far ⊢
      have old := ih (fun h => far (mono 1 (Nat.le_add_right _ _) h))
      let n := j * d + R
      have hf : u ∉ T 1 (n + R) :=
        fun h => far (mono 1 (by unfold n d; omega) h)
      obtain ⟨v, hv, hv'⟩ := front _ hf
      have dis : Disjoint (T 1 n) (T v R) := Finset.disjoint_left.mpr (by
        intro z hz hz'
        exact hv (tri 1 z v n R hz (sym v z R hz')))
      have sub : T 1 n ∪ T v R ⊆ T 1 (j * d + d + R) := by
        intro z hz
        rcases Finset.mem_union.mp hz with h | h
        · exact mono 1 (by unfold n; omega) h
        · have e : n + R + 1 = j * d + d := by unfold n d; omega
          rw [e] at hv'
          exact tri 1 v z _ _ hv' h
      have hs := Finset.sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => pos y)
      rw [Finset.sum_union dis] at hs
      rw [Nat.cast_succ]
      apply le_trans _ (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2))
      rw [mul_add]
      exact add_le_add old (mass v)
  intro u
  by_contra hu
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (T 1 (⌊2 * q⌋₊ * d + R))) (fun y _ _ => pos y)
  exact (Nat.lt_floor_add_one (2 * q)).not_ge
    ((count _ hu).trans (mul_le_mul_of_nonneg_left (hs.trans total) (by norm_num)))

end

section

variable {G : Type} [Group G] [Fintype G] {S : Set G} {H : Subgroup G}

/-- A mean reciprocal volume estimate suffices on the right cosets Hx.
The small balls may even be computed using other generators of cost r. -/
lemma mean_cover {r k : ℕ} {q : ℝ} {A : Set G} (hS : Subgroup.closure S = ⊤)
    (cost : ∀ x ∈ A, (cayleyGraph S).edist 1 x ≤ r)
    (mean : (∑ x : G, (1 : ℝ) /
      {y : G | ∃ h ∈ H, (cayleyGraph A).edist (h * x) y ≤ k}.ncard) ≤ q) :
    ∀ u : G, ∃ h ∈ H, (cayleyGraph S).edist h u ≤
      ↑(⌊2 * q⌋₊ * (2 * (Nat.log 2 (Fintype.card G) * (k * r)) + 1)) := by
  classical
  let T (x : G) (n : ℕ) := ({y : G | ∃ h ∈ H,
    (cayleyGraph S).edist (h * x) y ≤ n} : Set G).toFinset
  have mem (x y : G) (n : ℕ) : y ∈ T x n ↔
      ∃ h ∈ H, (cayleyGraph S).edist (h * x) y ≤ n := by
    simp only [T, Set.mem_toFinset, Set.mem_ofPred_eq]
  have self (x : G) (n : ℕ) : x ∈ T x n :=
    (mem _ _ _).mpr ⟨1, H.one_mem, by simp⟩
  have edge (x y : G) (h : (cayleyGraph S).edist x y ≤ 1) : y ∈ T x 1 :=
    (mem _ _ _).mpr ⟨1, H.one_mem, by simpa using h⟩
  have mono (x : G) {n m : ℕ} (le : n ≤ m) : T x n ⊆ T x m := by
    intro y hy
    obtain ⟨a, ha, h⟩ := (mem _ _ _).mp hy
    exact (mem _ _ _).mpr ⟨a, ha, h.trans (Nat.cast_le.mpr le)⟩
  have sym (x y : G) (n : ℕ) (hy : y ∈ T x n) : x ∈ T y n := by
    obtain ⟨a, ha, h⟩ := (mem _ _ _).mp hy
    refine (mem _ _ _).mpr ⟨a⁻¹, H.inv_mem ha, ?_⟩
    rw [SimpleGraph.edist_comm]
    simpa using translate a⁻¹ h
  have tri (x y z : G) (n m : ℕ) (hy : y ∈ T x n) (hz : z ∈ T y m) :
      z ∈ T x (n + m) := by
    obtain ⟨a, ha, h⟩ := (mem _ _ _).mp hy
    obtain ⟨b, hb, e⟩ := (mem _ _ _).mp hz
    refine (mem _ _ _).mpr ⟨b * a, H.mul_mem hb ha, ?_⟩
    rw [mul_assoc, Nat.cast_add]
    exact SimpleGraph.edist_triangle.trans (add_le_add (translate b h) e)
  let U (x : G) := {y : G | ∃ h ∈ H, (cayleyGraph A).edist (h * x) y ≤ k}
  let w (x : G) : ℝ := 1 / (U x).ncard
  have pos (x : G) : 0 ≤ w x := by unfold w; positivity
  have weight (x : G) : 1 ≤ (T x (k * r)).card * w x := by
    have p : 0 < ((U x).ncard : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite (U x))).mpr
      ⟨x, 1, H.one_mem, by simp⟩)
    have sub : U x ⊆ ↑(T x (k * r)) := by
      rintro y ⟨h, hh, e⟩
      exact (mem _ _ _).mpr ⟨h, hh, simulate cost e⟩
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_coe_finset] at le
    unfold w
    rw [mul_one_div, le_div_iff₀ p, one_mul]
    exact Nat.cast_le.mpr le
  have mass := ball_mass self mono tri pos weight
  intro u
  obtain ⟨h, hh, e⟩ := (mem _ _ _).mp (pack hS self edge mono sym tri pos mean mass u)
  exact ⟨h, hh, by simpa only [mul_one] using e⟩

end

section

variable {G : Type} [Group G] [Fintype G] {S : Set G}

/-- A generating set has a generating subset of logarithmic size.
The same period estimate used for lifting makes the logarithm of the
subgroup order increase at every strict enlargement. -/
lemma thin (hS : Subgroup.closure S = ⊤) :
    ∃ T ⊆ S, Subgroup.closure T = ⊤ ∧ T.ncard ≤ Nat.log 2 (Fintype.card G) := by
  classical
  let U := {T : Set G | T ⊆ S ∧ T.ncard ≤ Nat.log 2 (Nat.card (Subgroup.closure T))}
  have empty : (∅ : Set G) ∈ U := ⟨Set.empty_subset _, by simp⟩
  obtain ⟨T, ⟨sub, card⟩, maximal⟩ := (Set.toFinite U).exists_maximal ⟨∅, empty⟩
  refine ⟨T, sub, ?_, card.trans (Nat.log_mono_right ?_)⟩
  · by_contra ne
    have miss : ¬S ⊆ (Subgroup.closure T : Set G) := by
      intro s
      exact ne (top_unique (hS ▸ (Subgroup.closure_le _).mpr s))
    obtain ⟨x, hx, h⟩ := Set.not_subset.mp miss
    have out : x ∉ T := fun m => h (Subgroup.subset_closure m)
    have inside : x ∈ Subgroup.closure (insert x T) := Subgroup.subset_closure (Set.mem_insert _ _)
    have strict : Nat.log 2 (Nat.card (Subgroup.closure T)) <
        Nat.log 2 (Nat.card (Subgroup.closure (insert x T))) := by
      by_contra! le
      obtain ⟨d, p, b, hd⟩ := short_period (Subgroup.closure_mono (Set.subset_insert x T)) inside
      rw [Nat.sub_eq_zero_of_le le] at b
      have e : d = 1 := by norm_num at b; omega
      rw [e, pow_one] at hd
      exact h hd
    have big : insert x T ∈ U := by
      refine ⟨Set.insert_subset hx sub, ?_⟩
      rw [Set.ncard_insert_of_notMem out]
      exact lt_of_le_of_lt card strict
    exact out (maximal big (Set.subset_insert x T) (Set.mem_insert _ _))
  · rw [← Nat.card_eq_fintype_card]
    exact Subgroup.card_le_card_group _

lemma log_le_threshold {N : ℕ} (hp : 0 < N) : Nat.log 2 N ≤ Nat.sqrt N + 1 := by
  by_cases hs : N < 4
  · have h : Nat.log 2 N ≤ 1 := (Nat.log_mono_right (show N ≤ 3 by omega)).trans (by decide)
    omega
  have two : 2 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  by_cases h : Nat.log 2 N ≤ 3
  · omega
  have sq (k : ℕ) (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      nlinarith
  have le := Nat.le_sqrt.mpr ((sq (Nat.log 2 N) (by omega)).trans
    (Nat.pow_log_le_self _ hp.ne'))
  omega

/-- Stop at the single cardinality just above the square root,
retaining a generating set and the cost bound in S. -/
lemma at_threshold {T : Set G} {r : ℕ} (sub : T ⊆ S) (gen : Subgroup.closure T = ⊤)
    (card : T.ncard ≤ Nat.log 2 (Fintype.card G)) (pos : 0 < r)
    (large : Nat.sqrt (Fintype.card G) < {x : G | (cayleyGraph T).edist 1 x ≤ r}.ncard) :
    ∃ A : Set G, Subgroup.closure A = ⊤ ∧ A.ncard = Nat.sqrt (Fintype.card G) + 1 ∧
      ∀ x ∈ A, (cayleyGraph S).edist 1 x ≤ r := by
  let D := {x : G | (cayleyGraph T).edist 1 x ≤ r}
  have seed : T ⊆ D := fun x hx => (generator_short hx).trans (Nat.cast_le.mpr pos)
  obtain ⟨A, tA, ad, size⟩ := Set.exists_subsuperset_card_eq seed
    (card.trans (log_le_threshold Fintype.card_pos)) large
  refine ⟨A, top_unique (gen ▸ Subgroup.closure_mono tA), size, ?_⟩
  intro x hx
  have h : (cayleyGraph T).edist 1 x ≤ r := ad hx
  simpa only [Nat.mul_one] using simulate (fun _ ht => generator_short (sub ht)) h

end

lemma four_le {G : Type} [Group G] [Fintype G] (nonab : ∃ x y : G, x * y ≠ y * x) :
    4 ≤ Fintype.card G := by
  classical
  obtain ⟨x, y, bad⟩ := nonab
  have hx : x ≠ 1 := by rintro rfl; simp at bad
  have hy : y ≠ 1 := by rintro rfl; simp at bad
  have hxy : x ≠ y := by rintro rfl; simp at bad
  have hp : x * y ≠ 1 := by
    intro e
    apply bad
    have f := congrArg (fun z => x⁻¹ * z * x) e
    simp only [inv_mul_cancel_left, inv_mul_cancel, mul_one] at f
    exact e.trans f.symm
  have h := Finset.card_le_univ ({x * y, x, y, 1} : Finset G)
  simpa [hx, hy, hp, hxy] using h

lemma log_bounds {N : ℕ} (hN : 4 ≤ N) :
    1.38 ≤ Real.log N ∧ (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by
  constructor
  · have h : (2 : ℝ) ^ 2 ≤ N := by exact_mod_cast hN
    have hh := Real.log_le_log (by norm_num) h
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith [Real.log_two_gt_d9]
  · have hd : (2 : ℝ) ^ Nat.log 2 N ≤ N := by
      exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    have h := Real.log_le_log (by positivity) hd
    rw [Real.log_pow] at h
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]

/-- A single exponent suffices, including at the smallest group orders. -/
lemma scale {N a b r k B t : ℕ} (hN : 4 ≤ N) (ht : t ≤ Nat.log 2 N)
    (hr : (r : ℝ) ≤ Real.log N ^ a) (hk : (k : ℝ) ≤ Real.log N ^ b)
    (hB : (B : ℝ) ≤ Real.log N ^ b) :
    let R := ⌊2 * Real.log N ^ b⌋₊ * (2 * (Nat.log 2 N * (k * r)) + 1)
    ((t * (B * (2 * R + 1)) + R : ℕ) : ℝ) ≤ Real.log N ^ (a + 3 * b + 15) := by
  intro R
  let L := Real.log N
  let d := a + b + 1 + b
  obtain ⟨hl, hu⟩ := log_bounds hN
  change 1.38 ≤ L at hl
  change (Nat.log 2 N : ℝ) ≤ 2 * L at hu
  change (r : ℝ) ≤ L ^ a at hr
  change (k : ℝ) ≤ L ^ b at hk
  change (B : ℝ) ≤ L ^ b at hB
  have hp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have hR : (R : ℝ) ≤ 10 * L ^ d := by
    have hfloor : (⌊2 * L ^ b⌋₊ : ℝ) ≤ 2 * L ^ b := Nat.floor_le (by positivity)
    have one : 1 ≤ L ^ (a + b + 1) := one_le_pow₀ h1
    change ((⌊2 * L ^ b⌋₊ * (2 * (Nat.log 2 N * (k * r)) + 1) : ℕ) : ℝ) ≤ _
    push_cast
    calc
      _ ≤ (2 * L ^ b) * (2 * (2 * L * (L ^ b * L ^ a)) + L ^ (a + b + 1)) := by gcongr
      _ = 10 * L ^ d := by unfold d; simp only [pow_add, pow_one]; ring
  have ht' : (t : ℝ) ≤ 2 * L := (Nat.cast_le.mpr ht).trans hu
  have one : 1 ≤ L ^ d := one_le_pow₀ h1
  have hlarge : L ^ d ≤ L ^ (d + b + 1) := pow_le_pow_right₀ h1 (by omega)
  have hc : 52 ≤ L ^ 13 := by
    calc
      _ ≤ (1.38 : ℝ) ^ 13 := by norm_num
      _ ≤ L ^ 13 := by gcongr
  change _ ≤ L ^ (a + 3 * b + 15)
  push_cast
  calc
    _ ≤ (2 * L) * (L ^ b * (2 * (10 * L ^ d) + L ^ d)) + 10 * L ^ d := by gcongr
    _ = 42 * L ^ (d + b + 1) + 10 * L ^ d := by rw [pow_succ, pow_add]; ring
    _ ≤ 52 * L ^ (d + b + 1) := by linarith
    _ ≤ L ^ 13 * L ^ (d + b + 1) := by gcongr
    _ = L ^ (a + 3 * b + 15) := by rw [← pow_add]; congr 1; unfold d; omega

theorem main : H1 → H2 → type_of% @BabaiSeressConjectures.babai_seress_conjecture := by
  rintro ⟨a, small⟩ ⟨b, large⟩
  refine ⟨a + 3 * b + 15, ?_⟩
  intro G _ _ _ nonab
  have hN := four_le nonab
  let D := Real.log (Fintype.card G) ^ (a + 3 * b + 15)
  have target (S : Set G) (hS : Subgroup.closure S = ⊤) :
      ((cayleyGraph S).diam : ℝ) ≤ D := by
    obtain ⟨T, sub, gen, card⟩ := thin hS
    obtain ⟨r, pos, hr, grow⟩ := small G nonab T gen card
    obtain ⟨A, hA, size, cost⟩ := at_threshold sub gen card pos grow
    obtain ⟨H, B, k, hB, hk, ab, power, mean⟩ := large G nonab A hA size
    have bound := lift_radius hS ab power (mean_cover hS cost mean)
    have le : Nat.card H ≤ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card]
      exact H.card_le_card_group
    exact (Nat.cast_le.mpr bound).trans (scale hN (Nat.log_mono_right le) hr hk hB)
  have hd : 0 ≤ D := pow_nonneg (by linarith [(log_bounds hN).1]) _
  suffices groupDiam G ≤ ⌊D⌋₊ from (Nat.cast_le.mpr this).trans (Nat.floor_le hd)
  unfold groupDiam
  apply csSup_le
  · exact ⟨_, Set.univ, Subgroup.closure_univ, rfl⟩
  rintro n ⟨S, hS, rfl⟩
  exact Nat.le_floor (target S hS)

end OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R4
