import OMAStatements.S_mo_425206
import Mathlib

open OMA.S_mo_425206

namespace Aux425206
open MvPowerSeries
section low
variable {R : Type} [CommRing R] {T : Type}

/-- no terms of degree < k -/
def Lo (k : ℕ) (f : MvPowerSeries T R) : Prop := ∀ e : T →₀ ℕ, e.degree < k → coeff e f = 0

theorem Lo.mono {k l : ℕ} (h : k ≤ l) {f : MvPowerSeries T R} (hf : Lo l f) : Lo k f := fun e he => hf e (by omega)
theorem Lo.add {k : ℕ} {f g : MvPowerSeries T R} (hf : Lo k f) (hg : Lo k g) : Lo k (f + g) := fun e he => by rw [map_add, hf e he, hg e he, add_zero]
theorem Lo.neg {k : ℕ} {f : MvPowerSeries T R} (hf : Lo k f) : Lo k (-f) := fun e he => by rw [map_neg, hf e he, neg_zero]
theorem Lo.sub {k : ℕ} {f g : MvPowerSeries T R} (hf : Lo k f) (hg : Lo k g) : Lo k (f - g) := fun e he => by rw [map_sub, hf e he, hg e he, sub_zero]
theorem Lo.zero {k : ℕ} : Lo k (0 : MvPowerSeries T R) := fun e _ => by rw [map_zero]
theorem Lo.z {f : MvPowerSeries T R} : Lo 0 f := fun e he => by omega
theorem Lo.mul {k l : ℕ} {f g : MvPowerSeries T R} (hf : Lo k f) (hg : Lo l g) : Lo (k + l) (f * g) := by
  classical
  intro e he
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have : p.1.degree + p.2.degree = e.degree := by rw [← hp, map_add]
  rcases lt_or_ge p.1.degree k with h | h
  · rw [hf _ h, zero_mul]
  · rw [hg _ (by omega), mul_zero]
theorem Lo.one {f : MvPowerSeries T R} : Lo 1 f ↔ constantCoeff f = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  constructor
  · intro h; exact h 0 (by simp)
  · intro h e he
    have : e = 0 := by rw [← Finsupp.degree_eq_zero_iff]; omega
    rw [this, h]

variable {S : Type} [Finite S]

theorem hs {a : S → MvPowerSeries T R} (ha : ∀ i, constantCoeff (a i) = 0) : HasSubst a := hasSubst_of_constantCoeff_zero ha

theorem pdiff {k : ℕ} {a a' : S → MvPowerSeries T R} (ha : ∀ i, constantCoeff (a i) = 0) (ha' : ∀ i, constantCoeff (a' i) = 0)
    (h : ∀ i, Lo (k + 1) (a i - a' i)) (d : S →₀ ℕ) :
    Lo d.degree (d.prod fun s e => a s ^ e) ∧ Lo d.degree (d.prod fun s e => a' s ^ e) ∧
      Lo (k + d.degree) ((d.prod fun s e => a s ^ e) - d.prod fun s e => a' s ^ e) := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => simp only [Finsupp.prod_zero_index, sub_self]; exact ⟨by simpa using Lo.z, by simpa using Lo.z, Lo.zero⟩
  | add d d' h1 h2 =>
    obtain ⟨p1, p2, p3⟩ := h1
    obtain ⟨q1, q2, q3⟩ := h2
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), map_add]
    refine ⟨p1.mul q1, p2.mul q2, ?_⟩
    have := ((p3.mul q1).mono (by omega : k + (d.degree + d'.degree) ≤ _)).add ((p2.mul q3).mono (by omega : k + (d.degree + d'.degree) ≤ _))
    convert this using 1
    ring
  | single i m =>
    simp only [Finsupp.degree_single, Finsupp.prod_single_index, pow_zero]
    have b1 := Lo.one.2 (ha i)
    have b2 := Lo.one.2 (ha' i)
    induction m with
    | zero => simp only [pow_zero, sub_self]; exact ⟨Lo.z, Lo.z, Lo.zero⟩
    | succ m ih =>
      obtain ⟨p1, p2, p3⟩ := ih
      refine ⟨by rw [pow_succ]; exact p1.mul b1, by rw [pow_succ]; exact p2.mul b2, ?_⟩
      have := ((p3.mul b1).mono (by omega : k + (m + 1) ≤ _)).add ((p2.mul (h i)).mono (by omega : k + (m + 1) ≤ _))
      convert this using 1
      ring

theorem taylor0 {k : ℕ} {a a' : S → MvPowerSeries T R} (ha : ∀ i, constantCoeff (a i) = 0) (ha' : ∀ i, constantCoeff (a' i) = 0)
    (h : ∀ i, Lo (k + 1) (a i - a' i)) (f : MvPowerSeries S R) (hf : Lo 2 f) : Lo (k + 2) (subst a f - subst a' f) := by
  intro e he
  rw [map_sub, coeff_subst (hs ha), coeff_subst (hs ha'), ← finsum_sub_distrib (coeff_subst_finite (hs ha) f e) (coeff_subst_finite (hs ha') f e)]
  refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
  rw [← smul_sub, ← map_sub]
  rcases lt_or_ge d.degree 2 with h2 | h2
  · rw [hf d h2, zero_smul]
  · rw [(pdiff ha ha' h d).2.2 e (by omega), smul_zero]

variable [Fintype S]
theorem deg1 (e : S →₀ ℕ) (he : e.degree = 1) : ∃ i, e = Finsupp.single i 1 := by
  classical
  have h0 : e ≠ 0 := by rintro rfl; simp at he
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 h0
  have hle : Finsupp.single i 1 ≤ e := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
  obtain ⟨d, rfl⟩ := exists_add_of_le hle
  rw [map_add, Finsupp.degree_single] at he
  have : d = 0 := by rw [← Finsupp.degree_eq_zero_iff]; omega
  exact ⟨i, by rw [this, add_zero]⟩

theorem taylor {k : ℕ} {a a' : S → MvPowerSeries T R} (ha : ∀ i, constantCoeff (a i) = 0) (ha' : ∀ i, constantCoeff (a' i) = 0)
    (h : ∀ i, Lo (k + 1) (a i - a' i)) (f : MvPowerSeries S R) (hf : constantCoeff f = 0) :
    Lo (k + 2) (subst a f - subst a' f - ∑ i, coeff (Finsupp.single i 1) f • (a i - a' i)) := by
  classical
  let l : MvPowerSeries S R := ∑ i, coeff (Finsupp.single i 1) f • X i
  have hl : ∀ b : S → MvPowerSeries T R, (∀ i, constantCoeff (b i) = 0) → subst b l = ∑ i, coeff (Finsupp.single i 1) f • b i := by
    intro b hb
    rw [← coe_substAlgHom (hs hb), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, coe_substAlgHom, subst_X (hs hb)]
  have h2 : Lo 2 (f - l) := by
    intro e he
    rcases Nat.lt_or_ge e.degree 1 with h1 | h1
    · have : Lo 1 (f - l) := Lo.one.2 (by simp [l, hf])
      exact this e h1
    · obtain ⟨i, rfl⟩ := deg1 e (by omega)
      simp only [l, map_sub, map_sum, map_smul, coeff_index_single_X, smul_eq_mul]
      simp
  have := taylor0 ha ha' h _ h2
  rw [subst_sub (hs ha), subst_sub (hs ha'), hl a ha, hl a' ha'] at this
  convert this using 1
  simp only [smul_sub, Finset.sum_sub_distrib]
  abel

/-- linear coefficients of a composite -/
theorem lin_subst {a : S → MvPowerSeries T R} (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries S R) (hf : constantCoeff f = 0) (t : T) :
    coeff (Finsupp.single t 1) (subst a f) = ∑ i, coeff (Finsupp.single i 1) f * coeff (Finsupp.single t 1) (a i) := by
  have := taylor (k := 0) (a' := fun _ => 0) ha (fun _ => map_zero _) (fun i => by rw [sub_zero]; exact Lo.one.2 (ha i)) f hf (Finsupp.single t 1) (by simp)
  have h0 : subst (fun _ : S => (0 : MvPowerSeries T R)) f = 0 := subst_zero_of_constantCoeff_zero hf
  rw [h0, sub_zero, map_sub, sub_eq_zero] at this
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_zero, map_smul, smul_eq_mul]

theorem cs {a : S → MvPowerSeries T R} (ha : ∀ i, constantCoeff (a i) = 0) {f : MvPowerSeries S R} (hf : constantCoeff f = 0) :
    constantCoeff (subst a f) = 0 := constantCoeff_subst_eq_zero (hs ha) ha hf

/-- two fixed points of e with the same c-coordinate coincide -/
theorem fixU {e : S → MvPowerSeries S R} (he : ∀ i, constantCoeff (e i) = 0) (b c : S → R)
    (hl : ∀ i j, coeff (Finsupp.single j 1) (e i) = b i * c j) {y y' : S → MvPowerSeries T R} (hy : ∀ i, constantCoeff (y i) = 0)
    (hy' : ∀ i, constantCoeff (y' i) = 0) (f1 : ∀ i, subst y (e i) = y i) (f2 : ∀ i, subst y' (e i) = y' i)
    (hc : ∑ i, c i • y i = ∑ i, c i • y' i) : y = y' := by
  have key : ∀ k, ∀ i, Lo (k + 1) (y i - y' i) := by
    intro k
    induction k with
    | zero => intro i; exact (Lo.one.2 (hy i)).sub (Lo.one.2 (hy' i))
    | succ k ih =>
      intro i
      have := taylor hy hy' ih (e i) (he i)
      have h0 : ∑ j, coeff (Finsupp.single j 1) (e i) • (y j - y' j) = 0 := by
        simp only [hl, mul_smul, ← Finset.smul_sum, smul_sub, Finset.sum_sub_distrib]
        rw [hc, sub_self]
      rwa [h0, sub_zero, f1, f2] at this
  funext i
  rw [← sub_eq_zero]
  ext e
  rw [map_zero]
  exact key e.degree i e (by omega)
end low
end Aux425206

namespace Aux425206
open MvPowerSeries
section comp
variable {R : Type} [CommRing R] {n : ℕ} {T U : Type}

theorem elim0 {A B : Type} {a : A → MvPowerSeries T R} {b : B → MvPowerSeries T R} (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) :
    ∀ i, constantCoeff (Sum.elim a b i) = 0 := by rintro (i | i) <;> simp [ha, hb]

theorem ss {S S' : Type} [Finite S] [Finite S'] {a : S → MvPowerSeries S' R} {b : S' → MvPowerSeries U R} (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (f : MvPowerSeries S R) : subst b (subst a f) = subst (fun s => subst b (a s)) f := subst_comp_subst_apply (hs ha) (hs hb) f

variable (F : FGL n R)

/-- naturality of the sum -/
theorem sumN [Finite T] {a b : Fin n → MvPowerSeries T R} {c : T → MvPowerSeries U R} (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hc : ∀ i, constantCoeff (c i) = 0) (i : Fin n) : subst c (sumOf F.F a b i) = sumOf F.F (fun j => subst c (a j)) (fun j => subst c (b j)) i := by
  unfold sumOf
  rw [ss (elim0 ha hb) hc]
  congr 1
  funext s; rcases s with s | s <;> rfl

theorem sum0 {a b : Fin n → MvPowerSeries T R} (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) (i : Fin n) :
    constantCoeff (sumOf F.F a b i) = 0 := cs (elim0 ha hb) (F.const i)

theorem Xc {S : Type} (s : S) : constantCoeff (X s : MvPowerSeries S R) = 0 := constantCoeff_X s

theorem sum_z {a : Fin n → MvPowerSeries T R} (ha : ∀ i, constantCoeff (a i) = 0) : sumOf F.F a (fun _ => 0) = a := by
  funext i
  have h := congrArg (subst a) (congrFun F.add_zero i)
  rw [sumN F Xc (fun _ => map_zero _) ha, subst_X (hs ha)] at h
  simp only [subst_X (hs ha), subst_zero_of_constantCoeff_zero, map_zero] at h
  have h0 : subst a (0 : MvPowerSeries (Fin n) R) = 0 := by rw [← coe_substAlgHom (hs ha), map_zero]
  rw [h0] at h
  exact h

theorem sum_c {a b : Fin n → MvPowerSeries T R} (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) :
    sumOf F.F a b = sumOf F.F b a := by
  funext i
  have h := congrArg (subst (Sum.elim a b)) (congrFun F.comm i)
  rw [sumN F (fun _ => Xc _) (fun _ => Xc _) (elim0 ha hb)] at h
  simp only [subst_X (hs (elim0 ha hb)), Sum.elim_inl, Sum.elim_inr] at h
  exact h.symm

theorem z_sum {a : Fin n → MvPowerSeries T R} (ha : ∀ i, constantCoeff (a i) = 0) : sumOf F.F (fun _ => 0) a = a := by
  rw [sum_c F (fun _ => map_zero _) ha, sum_z F ha]

theorem sum_a {a b c : Fin n → MvPowerSeries T R} (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hc : ∀ i, constantCoeff (c i) = 0) : sumOf F.F (sumOf F.F a b) c = sumOf F.F a (sumOf F.F b c) := by
  funext i
  have he := elim0 ha (elim0 hb hc)
  have h := congrArg (subst (Sum.elim a (Sum.elim b c))) (congrFun F.assoc i)
  rw [sumN F (sum0 F (fun _ => Xc _) (fun _ => Xc _)) (fun _ => Xc _) he, sumN F (fun _ => Xc _) (sum0 F (fun _ => Xc _) (fun _ => Xc _)) he] at h
  simp only [sumN F (fun _ => Xc _) (fun _ => Xc _) he, subst_X (hs he), Sum.elim_inl, Sum.elim_inr] at h
  exact h

/-- endomorphisms on points -/
theorem endo_pt {e : Fin n → MvPowerSeries (Fin n) R} (h : F.IsEndo e) {a b : Fin n → MvPowerSeries T R} (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) (i : Fin n) :
    subst (sumOf F.F a b) (e i) = sumOf F.F (fun j => subst a (e j)) (fun j => subst b (e j)) i := by
  have hh := congrArg (subst (Sum.elim a b)) (h.2 i)
  have he := elim0 ha hb
  rw [ss F.const he, sumN F (fun j => cs (fun _ => Xc _) (h.1 j)) (fun j => cs (fun _ => Xc _) (h.1 j)) he] at hh
  simp only [ss (fun _ => Xc _) he, subst_X (hs he), Sum.elim_inl, Sum.elim_inr] at hh
  exact hh
end comp

section split
variable {R : Type} [CommRing R] {n : ℕ} (F : FGL n R)

theorem ps (f : PowerSeries R) {T : Type} (a : MvPowerSeries T R) : f.subst a = subst (fun _ : Unit => a) (f : MvPowerSeries Unit R) := rfl

theorem v2 {T : Type} {a b : MvPowerSeries T R} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) : ∀ i, constantCoeff (![a, b] i) = 0 := by
  intro i; fin_cases i <;> simp [ha, hb]

/-- a section of the coordinate p of a formal group law -/
structure Sec where
  i : Fin n → MvPowerSeries Unit R
  p : MvPowerSeries (Fin n) R
  hi : ∀ j, constantCoeff (i j) = 0
  hp : constantCoeff p = 0
  pi : subst i p = X ()
  /-- i p is an endomorphism -/
  e : ∀ {T : Type} (a b : Fin n → MvPowerSeries T R), (∀ j, constantCoeff (a j) = 0) → (∀ j, constantCoeff (b j) = 0) → ∀ j,
    subst (fun _ => subst (sumOf F.F a b) p) (i j) = sumOf F.F (fun j => subst (fun _ => subst a p) (i j)) (fun j => subst (fun _ => subst b p) (i j)) j

variable {F} (s : Sec F)
/-- the point i(u) -/
noncomputable def Sec.pt {T : Type} (u : MvPowerSeries T R) : Fin n → MvPowerSeries T R := fun j => subst (fun _ => u) (s.i j)
theorem Sec.pt0 {T : Type} {u : MvPowerSeries T R} (hu : constantCoeff u = 0) (j : Fin n) : constantCoeff (s.pt u j) = 0 := cs (fun _ => hu) (s.hi j)
theorem Sec.ppt {T : Type} {u : MvPowerSeries T R} (hu : constantCoeff u = 0) : subst (s.pt u) s.p = u := by
  have := congrArg (subst (fun _ : Unit => u)) s.pi
  rw [ss s.hi (fun _ => hu), subst_X (hs fun _ => hu)] at this
  exact this

noncomputable def Sec.G0 : MvPowerSeries (Fin 2) R := subst (sumOf F.F (s.pt (X 0)) (s.pt (X 1))) s.p

theorem Sec.pn {T U : Type} [Finite T] {u : MvPowerSeries T R} (hu : constantCoeff u = 0) {c : T → MvPowerSeries U R} (hc : ∀ j, constantCoeff (c j) = 0) (j) :
    subst c (s.pt u j) = s.pt (subst c u) j := by
  unfold Sec.pt; rw [ss (fun _ => hu) hc]

theorem Sec.G {T : Type} {u v : MvPowerSeries T R} (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) :
    subst ![u, v] s.G0 = subst (sumOf F.F (s.pt u) (s.pt v)) s.p := by
  unfold Sec.G0
  have h2 := v2 hu hv
  rw [ss (sum0 F (s.pt0 (Xc _)) (s.pt0 (Xc _))) h2]
  congr 1
  funext j
  rw [sumN F (s.pt0 (Xc _)) (s.pt0 (Xc _)) h2]
  simp only [s.pn (Xc _) h2, subst_X (hs h2)]
  rfl

theorem Sec.Gc : constantCoeff s.G0 = 0 := cs (sum0 F (s.pt0 (Xc _)) (s.pt0 (Xc _))) s.hp

/-- i is a homomorphism -/
theorem Sec.iG {T : Type} {u v : MvPowerSeries T R} (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) :
    s.pt (subst ![u, v] s.G0) = sumOf F.F (s.pt u) (s.pt v) := by
  rw [s.G hu hv]
  funext j
  have := s.e _ _ (s.pt0 hu) (s.pt0 hv) j
  rw [s.ppt hu, s.ppt hv] at this
  exact this

theorem Sec.Gz {T : Type} {u : MvPowerSeries T R} (hu : constantCoeff u = 0) : subst ![u, 0] s.G0 = u := by
  rw [s.G hu (map_zero _)]
  have : s.pt (0 : MvPowerSeries T R) = fun _ => 0 := by
    funext j; exact subst_zero_of_constantCoeff_zero (s.hi j)
  rw [this, sum_z F (s.pt0 hu), s.ppt hu]

theorem Sec.Gcomm {T : Type} {u v : MvPowerSeries T R} (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) :
    subst ![u, v] s.G0 = subst ![v, u] s.G0 := by
  rw [s.G hu hv, s.G hv hu, sum_c F (s.pt0 hu) (s.pt0 hv)]

theorem Sec.Gassoc {T : Type} {u v w : MvPowerSeries T R} (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) (hw : constantCoeff w = 0) :
    subst ![subst ![u, v] s.G0, w] s.G0 = subst ![u, subst ![v, w] s.G0] s.G0 := by
  rw [s.G (cs (v2 hu hv) s.Gc) hw, s.G hu (cs (v2 hv hw) s.Gc), s.iG hu hv, s.iG hv hw, sum_a F (s.pt0 hu) (s.pt0 hv) (s.pt0 hw)]

theorem Sec.lin0 : coeff (Finsupp.single 0 1) s.G0 = 1 := by
  have h := congrArg (coeff (Finsupp.single () 1)) (s.Gz (T := Unit) (Xc ()))
  rw [lin_subst (v2 (Xc _) (map_zero _)) _ s.Gc, Fin.sum_univ_two] at h
  simpa [coeff_index_single_X] using h

theorem Sec.lin1 : coeff (Finsupp.single 1 1) s.G0 = 1 := by
  have h := congrArg (coeff (Finsupp.single () 1)) ((s.Gcomm (T := Unit) (map_zero _) (Xc ())).trans (s.Gz (T := Unit) (Xc ())))
  rw [lin_subst (v2 (map_zero _) (Xc _)) _ s.Gc, Fin.sum_univ_two] at h
  simpa [coeff_index_single_X] using h

noncomputable def Sec.FG : FormalGroup R where
  toPowerSeries := s.G0
  zero_constantCoeff := s.Gc
  lin_coeff_X := s.lin0
  lin_coeff_Y := s.lin1
  assoc := s.Gassoc (Xc _) (Xc _) (Xc _)

theorem Sec.isComm : s.FG.IsComm where
  comm := by
    have h := s.Gcomm (Xc (R := R) (1 : Fin 2)) (Xc 0)
    have h2 : (![X 0, X 1] : Fin 2 → MvPowerSeries (Fin 2) R) = X := by funext i; fin_cases i <;> rfl
    rw [h2, subst_self] at h
    exact h.symm

theorem Sec.summand : IsSummand F s.FG s.i s.p := by
  refine ⟨s.hi, s.hp, ?_, ?_, s.pi⟩
  · intro j
    have := congrFun (s.iG (Xc (R := R) (0 : Fin 2)) (Xc 1)) j
    have h2 : (![X 0, X 1] : Fin 2 → MvPowerSeries (Fin 2) R) = X := by funext i; fin_cases i <;> rfl
    rw [h2, subst_self] at this
    exact this
  · have hl : ∀ k, constantCoeff ((fun k => (X (Sum.inl k) : MvPowerSeries (Fin n ⊕ Fin n) R)) k) = 0 := fun _ => Xc _
    have hr : ∀ k, constantCoeff ((fun k => (X (Sum.inr k) : MvPowerSeries (Fin n ⊕ Fin n) R)) k) = 0 := fun _ => Xc _
    refine Eq.trans ?_ (s.G (cs hl s.hp) (cs hr s.hp)).symm
    have h1 : sumOf F.F (fun k => (X (Sum.inl k) : MvPowerSeries (Fin n ⊕ Fin n) R)) (fun k => X (Sum.inr k)) = F.F := by
      funext j
      unfold sumOf
      have : Sum.elim (fun k => (X (Sum.inl k) : MvPowerSeries (Fin n ⊕ Fin n) R)) (fun k => X (Sum.inr k)) = X := by
        funext t; rcases t with t | t <;> rfl
      rw [this, subst_self]; rfl
    have h3 := s.e _ _ hl hr
    rw [h1] at h3
    have h4 : (sumOf F.F (s.pt (subst (fun k => (X (Sum.inl k) : MvPowerSeries (Fin n ⊕ Fin n) R)) s.p)) (s.pt (subst (fun k => X (Sum.inr k)) s.p)))
        = s.pt (subst F.F s.p) := funext fun j => (h3 j).symm
    rw [h4, s.ppt (cs F.const s.hp)]

/-- an idempotent endomorphism with rank one linear part gives a section -/
theorem mkSec {e : Fin n → MvPowerSeries (Fin n) R} (he : F.IsEndo e) (hid : ∀ i, subst e (e i) = e i) (b c : Fin n → R)
    (hl : ∀ i j, coeff (Finsupp.single j 1) (e i) = b i * c j) (hbc : ∑ i, c i * b i = 1) :
    ∃ s : Sec F, ∀ j, subst (fun _ => s.p) (s.i j) = e j := by
  -- first section
  let l : Fin n → MvPowerSeries Unit R := fun j => b j • X ()
  have l0 : ∀ j, constantCoeff (l j) = 0 := fun j => by simp [l]
  let i0 : Fin n → MvPowerSeries Unit R := fun j => subst l (e j)
  have i00 : ∀ j, constantCoeff (i0 j) = 0 := fun j => cs l0 (he.1 j)
  have i0e : ∀ j, subst i0 (e j) = i0 j := fun j => by
    have := congrArg (subst l) (hid j)
    rwa [ss he.1 l0] at this
  let w : PowerSeries R := (∑ j, c j • i0 j : MvPowerSeries Unit R)
  have w0 : PowerSeries.constantCoeff w = 0 := by
    change constantCoeff (∑ j, c j • i0 j : MvPowerSeries Unit R) = 0
    simp [i00]
  have w1 : PowerSeries.coeff 1 w = 1 := by
    change coeff (Finsupp.single () 1) (∑ j, c j • i0 j : MvPowerSeries Unit R) = 1
    have : ∀ j, coeff (Finsupp.single () 1) (i0 j) = b j := fun j => by
      rw [lin_subst l0 _ (he.1 j)]
      simp only [hl, l, map_smul, coeff_index_single_X, smul_eq_mul, if_true, mul_one, mul_assoc, ← Finset.mul_sum]
      rw [hbc, mul_one]
    simp only [map_sum, map_smul, this, smul_eq_mul, hbc]
  have : Invertible (PowerSeries.coeff 1 w) := by rw [w1]; exact invertibleOne
  let v : MvPowerSeries Unit R := w.substInv
  have v0 : constantCoeff v = 0 := PowerSeries.constantCoeff_substInv w
  have wv : subst (fun _ : Unit => v) (w : MvPowerSeries Unit R) = X () := PowerSeries.subst_substInv_right w w0
  let i1 : Fin n → MvPowerSeries Unit R := fun j => subst (fun _ => v) (i0 j)
  have i10 : ∀ j, constantCoeff (i1 j) = 0 := fun j => cs (fun _ => v0) (i00 j)
  have i1e : ∀ j, subst i1 (e j) = i1 j := fun j => by
    have := congrArg (subst (fun _ : Unit => v)) (i0e j)
    rwa [ss i00 (fun _ => v0)] at this
  have sm : ∀ {S T : Type} [Finite S] (a : S → MvPowerSeries T R) (_ : ∀ j, constantCoeff (a j) = 0) (f : Fin n → MvPowerSeries S R),
      subst a (∑ j, c j • f j) = ∑ j, c j • subst a (f j) := by
    intro S T _ a ha f
    rw [← coe_substAlgHom (hs ha), map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have ci1 : ∑ j, c j • i1 j = X () := by
    rw [← wv]; exact (sm _ (fun _ => v0) i0).symm
  let p : MvPowerSeries (Fin n) R := ∑ j, c j • e j
  have p0 : constantCoeff p = 0 := by simp [p, he.1]
  have pi : subst i1 p = X () := by
    rw [sm _ i10]; simp only [i1e]; exact ci1
  have ip : ∀ j, subst (fun _ => p) (i1 j) = e j := by
    have := fixU (y := fun j => subst (fun _ => p) (i1 j)) (y' := e) he.1 b c hl (fun j => cs (fun _ => p0) (i10 j)) he.1
      (fun j => by
        have := congrArg (subst (fun _ : Unit => p)) (i1e j)
        rwa [ss i10 (fun _ => p0)] at this) hid (by
        rw [← sm _ (fun _ => p0) i1, ci1, subst_X (hs fun _ => p0)])
    exact fun j => congrFun this j
  have ipa : ∀ {T : Type} (a : Fin n → MvPowerSeries T R), (∀ j, constantCoeff (a j) = 0) → ∀ j, subst (fun _ => subst a p) (i1 j) = subst a (e j) := by
    intro T a ha j
    rw [← ip j, ss (fun _ => p0) ha]
  refine ⟨⟨i1, p, i10, p0, pi, ?_⟩, ip⟩
  intro T a b ha hb j
  rw [ipa _ (sum0 F ha hb), endo_pt F he ha hb]
  simp only [ipa a ha, ipa b hb]
end split
end Aux425206

namespace Aux425206
open MvPowerSeries
section conv
variable {R : Type} [CommRing R] {n : ℕ} (F : FGL n R)

theorem iu {G : FormalGroup R} {i : Fin n → PowerSeries R} {p : MvPowerSeries (Fin n) R} (h : IsSummand F G i p) {T : Type} {u v : MvPowerSeries T R}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) (j : Fin n) : subst (fun _ : Unit => subst ![u, v] G.toPowerSeries) (i j : MvPowerSeries Unit R) =
      sumOf F.F (fun k => subst (fun _ : Unit => u) (i k : MvPowerSeries Unit R)) (fun k => subst (fun _ : Unit => v) (i k : MvPowerSeries Unit R)) j := by
  have hi' : ∀ j, constantCoeff (i j : MvPowerSeries Unit R) = 0 := h.1
  have h1 : subst (fun _ : Unit => G.toPowerSeries) (i j : MvPowerSeries Unit R) =
    sumOf F.F (fun k => subst (fun _ : Unit => (X 0 : MvPowerSeries (Fin 2) R)) (i k : MvPowerSeries Unit R))
      (fun k => subst (fun _ : Unit => (X 1 : MvPowerSeries (Fin 2) R)) (i k : MvPowerSeries Unit R)) j := h.2.2.1 j
  have hh := v2 hu hv
  have k := congrArg (subst ![u, v]) h1
  rw [ss (fun _ => G.zero_constantCoeff) hh, sumN F (fun k => cs (fun _ => Xc _) (hi' k)) (fun k => cs (fun _ => Xc _) (hi' k)) hh] at k
  simp only [ss (fun _ => Xc _) hh, subst_X (hs hh)] at k
  exact k

theorem conv {G : FormalGroup R} {i : Fin n → PowerSeries R} {p : MvPowerSeries (Fin n) R} (h : IsSummand F G i p) :
    F.IsEndo (fun j => (i j).subst p) ∧ (∀ j, subst (fun k => (i k).subst p) ((i j).subst p) = (i j).subst p) ∧
    ∃ b c : Fin n → R, (∀ j k, lin (fun j => (i j).subst p) j k = b j * c k) ∧ ∑ j, c j * b j = 1 := by
  have hiu := @iu R _ n F G i p h
  obtain ⟨hi, hp, h1, h2, h3⟩ := h
  have hi' : ∀ j, constantCoeff (i j : MvPowerSeries Unit R) = 0 := hi
  have e0 : ∀ j, constantCoeff ((i j).subst p) = 0 := fun j => cs (fun _ => hp) (hi' j)
  have h3' : subst i p = (X () : MvPowerSeries Unit R) := h3
  refine ⟨⟨e0, fun j => ?_⟩, fun j => ?_, fun j => coeff (Finsupp.single () 1) (i j : MvPowerSeries Unit R), fun k => coeff (Finsupp.single k 1) p, fun j k => ?_, ?_⟩
  · have hl : ∀ k, constantCoeff ((fun k => (X (Sum.inl k) : MvPowerSeries (Fin n ⊕ Fin n) R)) k) = 0 := fun _ => Xc _
    have hr : ∀ k, constantCoeff ((fun k => (X (Sum.inr k) : MvPowerSeries (Fin n ⊕ Fin n) R)) k) = 0 := fun _ => Xc _
    have k := hiu (cs hl hp) (cs hr hp) j
    rw [← h2] at k
    change subst F.F (subst (fun _ : Unit => p) (i j : MvPowerSeries Unit R)) = _
    rw [ss (fun _ => hp) F.const, k]
    congr 1
    · funext k; exact (ss (fun _ => hp) hl _).symm
    · funext k; exact (ss (fun _ => hp) hr _).symm
  · simp only [ps] at e0 ⊢
    rw [ss (fun _ => hp) e0]
    have : subst (fun k => subst (fun _ : Unit => p) (i k : MvPowerSeries Unit R)) p = p := by
      have := congrArg (subst (fun _ : Unit => p)) h3'
      rwa [ss hi' (fun _ => hp), subst_X (hs fun _ => hp)] at this
    rw [this]
  · unfold lin
    change coeff _ (subst (fun _ : Unit => p) (i j : MvPowerSeries Unit R)) = _
    rw [lin_subst (fun _ => hp) _ (hi' j)]
    simp
  · have := congrArg (coeff (Finsupp.single () 1)) h3'
    rw [lin_subst hi' _ hp, coeff_index_single_X] at this
    simpa using this
end conv

section witt
variable (R : Type) [CommRing R]

noncomputable def WF : Fin 2 → MvPowerSeries (Fin 2 ⊕ Fin 2) R :=
  ![X (Sum.inl 0) + X (Sum.inr 0), X (Sum.inl 1) + X (Sum.inr 1) + X (Sum.inl 0) * X (Sum.inr 0)]

theorem Ws {T : Type} {a b : Fin 2 → MvPowerSeries T R} (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) :
    sumOf (WF R) a b = ![a 0 + b 0, a 1 + b 1 + a 0 * b 0] := by
  have h := hs (elim0 ha hb)
  funext i
  fin_cases i
  · simp [sumOf, WF, subst_add h, subst_X h]
  · simp [sumOf, WF, subst_add h, subst_mul h, subst_X h]

theorem W0 {T : Type} {a b : Fin 2 → MvPowerSeries T R} (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) :
    ∀ i, constantCoeff ((![a 0 + b 0, a 1 + b 1 + a 0 * b 0] : Fin 2 → MvPowerSeries T R) i) = 0 := by
  intro i; fin_cases i <;> simp [ha, hb]

theorem Wa {T : Type} {a b c : Fin 2 → MvPowerSeries T R} (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hc : ∀ i, constantCoeff (c i) = 0) : sumOf (WF R) (sumOf (WF R) a b) c = sumOf (WF R) a (sumOf (WF R) b c) := by
  rw [Ws R ha hb, Ws R hb hc, Ws R (W0 R ha hb) hc, Ws R ha (W0 R hb hc)]
  funext i; fin_cases i
  · simp [add_assoc]
  · simp; ring

noncomputable def W : FGL 2 R where
  F := WF R
  const i := by fin_cases i <;> simp [WF]
  add_zero := by
    rw [Ws R (fun _ => Xc _) (fun _ => map_zero _)]; funext i; fin_cases i <;> simp
  zero_add := by
    rw [Ws R (fun _ => map_zero _) (fun _ => Xc _)]; funext i; fin_cases i <;> simp
  comm := by
    rw [Ws R (fun _ => Xc _) (fun _ => Xc _)]
    funext i; fin_cases i
    · simp [WF, add_comm]
    · simp [WF]; ring
  assoc := Wa R (fun _ => Xc _) (fun _ => Xc _) (fun _ => Xc _)

variable {R}
/-- substituting a nonzero series into a series over a domain is injective -/
theorem inj0 [IsDomain R] {f q : PowerSeries R} (hf : PowerSeries.constantCoeff f = 0) (hf0 : f ≠ 0) (h : q.subst f = 0) : q = 0 := by
  by_contra hq
  have hfs : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf
  obtain ⟨m, g, hg, rfl⟩ : ∃ (m : ℕ) (g : PowerSeries R), PowerSeries.constantCoeff g ≠ 0 ∧ q = PowerSeries.X ^ m * g := by
    refine ⟨q.order.toNat, PowerSeries.divXPowOrder q, ?_, (PowerSeries.X_pow_order_mul_divXPowOrder).symm⟩
    rw [PowerSeries.constantCoeff_divXPowOrder]
    exact PowerSeries.coeff_order hq
  rw [PowerSeries.subst_mul hfs, PowerSeries.subst_pow hfs, PowerSeries.subst_X hfs] at h
  have h1 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hf0)
  have h2 : g = (g - PowerSeries.C (PowerSeries.constantCoeff g)) + PowerSeries.C (PowerSeries.constantCoeff g) := by ring
  have h3 : PowerSeries.constantCoeff ((g - PowerSeries.C (PowerSeries.constantCoeff g)).subst f) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero hf _ (by simp)
  rw [h2, PowerSeries.subst_add hfs, PowerSeries.subst_C] at h1
  have h4 := congrArg PowerSeries.constantCoeff h1
  rw [map_add, h3, zero_add, map_zero] at h4
  exact hg ((PowerSeries.constantCoeff_C _).symm.trans h4)

theorem noSummand [IsDomain R] [CharP R 2] (G : FormalGroup R) (i : Fin 2 → PowerSeries R) (p : MvPowerSeries (Fin 2) R) : ¬ IsSummand (W R) G i p := by
  intro h
  have hiu := @iu R _ 2 (W R) G i p h
  obtain ⟨hi, hp, h1, h2, h3⟩ := h
  have two : ∀ {T : Type} (x : MvPowerSeries T R), x + x = 0 := by
    intro T x
    have h : (2 : R) = 0 := CharP.cast_eq_zero R 2
    ext e
    rw [map_add, ← two_mul, h, zero_mul, map_zero]
  have hi' : ∀ j, constantCoeff (i j : MvPowerSeries Unit R) = 0 := hi
  let x : MvPowerSeries Unit R := X ()
  have hx : ∀ j, constantCoeff (![x, x] j) = 0 := v2 (Xc _) (Xc _)
  let g : MvPowerSeries Unit R := subst ![x, x] G.toPowerSeries
  have g0 : constantCoeff g = 0 := cs hx G.zero_constantCoeff
  have dbl : ∀ {T : Type} (a : Fin 2 → MvPowerSeries T R), (∀ j, constantCoeff (a j) = 0) → sumOf (W R).F a a = ![0, a 0 ^ 2] := by
    intro T a ha
    refine (Ws R ha ha).trans ?_
    rw [two, two, zero_add, pow_two]
  -- i commutes with doubling
  have ig : ∀ {T : Type} (u : MvPowerSeries T R), constantCoeff u = 0 → ∀ j, subst (fun _ : Unit => subst (fun _ : Unit => u) g) (i j : MvPowerSeries Unit R) =
      (![0, (subst (fun _ : Unit => u) (i 0 : MvPowerSeries Unit R)) ^ 2] : Fin 2 → MvPowerSeries T R) j := by
    intro T u hu j
    have k := hiu hu hu j
    have hg : subst (fun _ : Unit => u) g = subst ![u, u] G.toPowerSeries := by
      simp only [g]
      rw [ss hx (fun _ => hu)]
      congr 1
      funext t
      fin_cases t <;> exact subst_X (hs fun _ => hu) _
    rw [hg, k]
    exact congrFun (dbl (fun k => subst (fun _ : Unit => u) (i k : MvPowerSeries Unit R)) (fun k => cs (fun _ => hu) (hi' k))) j
  have xs : ∀ f : MvPowerSeries Unit R, subst (fun _ : Unit => x) f = f := fun f => by
    have : (fun _ : Unit => x) = X := by funext t; rfl
    rw [this, subst_self]; rfl
  have ig1 := ig x (Xc _)
  rw [xs, xs] at ig1
  -- doubling twice is zero
  have gg : subst (fun _ : Unit => g) g = 0 := by
    have k := ig g g0
    have k0 : subst (fun _ : Unit => g) (i 0 : MvPowerSeries Unit R) = 0 := ig1 0
    rw [k0] at k
    have g1 : constantCoeff (subst (fun _ : Unit => g) g) = 0 := cs (fun _ => g0) g0
    have k3 := congrArg (subst (fun _ : Unit => subst (fun _ : Unit => g) g)) (show subst i p = (X () : MvPowerSeries Unit R) from h3)
    rw [ss hi' (fun _ => g1), subst_X (hs fun _ => g1)] at k3
    rw [← k3]
    have : (fun j => subst (fun _ : Unit => subst (fun _ : Unit => g) g) (i j : MvPowerSeries Unit R)) = fun _ => 0 := by
      funext j; rw [k j]; fin_cases j <;> simp
    rw [this]
    exact subst_zero_of_constantCoeff_zero hp
  have gz : g = 0 := by
    by_contra hg
    exact hg (inj0 (R := R) (f := g) (q := g) g0 hg gg)
  have i0z : (i 0 : MvPowerSeries Unit R) = 0 := by
    have k : subst (fun _ : Unit => g) (i 1 : MvPowerSeries Unit R) = (i 0 : MvPowerSeries Unit R) ^ 2 := ig1 1
    rw [gz] at k
    have k0 : subst (fun _ : Unit => (0 : MvPowerSeries Unit R)) (i 1 : MvPowerSeries Unit R) = 0 := subst_zero_of_constantCoeff_zero (hi' 1)
    rw [k0] at k
    exact pow_eq_zero_iff (two_ne_zero) |>.1 k.symm
  -- the projection kills the second coordinate
  have pz : ∀ a : Fin 2 → MvPowerSeries Unit R, (∀ j, constantCoeff (a j) = 0) → subst ![0, a 0 ^ 2] p = 0 := by
    intro a ha
    have k := congrArg (subst (Sum.elim a a)) h2
    have he := elim0 ha ha
    have hv := v2 (cs (a := fun k => (X (Sum.inl k) : MvPowerSeries (Fin 2 ⊕ Fin 2) R)) (fun _ => Xc _) hp)
      (cs (a := fun k => (X (Sum.inr k) : MvPowerSeries (Fin 2 ⊕ Fin 2) R)) (fun _ => Xc _) hp)
    rw [ss (W R).const he, ss hv he] at k
    have pa0 : constantCoeff (subst a p) = 0 := cs ha hp
    have e1 : (fun s => subst (Sum.elim a a) ((W R).F s)) = ![0, a 0 ^ 2] := dbl a ha
    have e2 : (fun s => subst (Sum.elim a a) ((![subst (fun k => (X (Sum.inl k) : MvPowerSeries (Fin 2 ⊕ Fin 2) R)) p, subst (fun k => X (Sum.inr k)) p] : Fin 2 → _) s))
        = ![subst a p, subst a p] := by
      funext s
      fin_cases s
      · exact (ss (fun _ => Xc _) he p).trans (by simp only [subst_X (hs he), Sum.elim_inl]; rfl)
      · exact (ss (fun _ => Xc _) he p).trans (by simp only [subst_X (hs he), Sum.elim_inr]; rfl)
    rw [e1, e2] at k
    rw [k]
    have hg : subst (fun _ : Unit => subst a p) g = subst ![subst a p, subst a p] G.toPowerSeries := by
      simp only [g]
      rw [ss hx (fun _ => pa0)]
      congr 1
      funext t
      fin_cases t <;> exact subst_X (hs fun _ => pa0) _
    rw [← hg, gz, ← coe_substAlgHom (hs fun _ => pa0), map_zero]
  let q : MvPowerSeries Unit R := subst ![0, x] p
  have zx : ∀ j, constantCoeff (![0, x] j) = 0 := v2 (map_zero _) (Xc _)
  have qs : ∀ u : MvPowerSeries Unit R, constantCoeff u = 0 → subst (fun _ : Unit => u) q = subst ![0, u] p := by
    intro u hu
    simp only [q]
    rw [ss zx (fun _ => hu)]
    congr 1
    funext t
    fin_cases t
    · change subst (fun _ : Unit => u) (0 : MvPowerSeries Unit R) = 0
      rw [← coe_substAlgHom (hs fun _ => hu), map_zero]
    · exact subst_X (hs fun _ => hu) _
  have x2 : constantCoeff (x ^ 2) = 0 := by rw [map_pow, show constantCoeff x = 0 from Xc _]; simp
  have qz : q = 0 := by
    have k := qs (x ^ 2) x2
    rw [show subst ![0, x ^ 2] p = 0 from pz ![x, 0] (v2 (Xc _) (map_zero _))] at k
    exact inj0 (R := R) (f := x ^ 2) (q := q) x2 (pow_ne_zero 2 PowerSeries.X_ne_zero) k
  have k := qs (i 1) (hi' 1)
  rw [qz, ← coe_substAlgHom (hs fun _ => hi' 1), map_zero] at k
  have h3' : subst i p = (X () : MvPowerSeries Unit R) := h3
  have ii : i = ![0, i 1] := by
    funext t; fin_cases t
    · exact i0z
    · rfl
  rw [ii] at h3'
  exact PowerSeries.X_ne_zero (R := R) (h3'.symm.trans k.symm)
end witt
end Aux425206

theorem OMA.solution : type_of% @OMA.S_mo_425206.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ n F e b c he hid hl hbc
    obtain ⟨s, h⟩ := Aux425206.mkSec he hid b c hl hbc
    exact ⟨s.FG, s.i, s.p, s.isComm, s.summand, h⟩
  · intro R _ n F G i p h
    obtain ⟨h1, h2, b, c, h3, h4⟩ := Aux425206.conv F h
    exact ⟨_, b, c, fun _ => rfl, h1, h2, h3, h4⟩
  · intro R _ _ _
    exact ⟨Aux425206.W R, rfl, Aux425206.noSummand⟩
