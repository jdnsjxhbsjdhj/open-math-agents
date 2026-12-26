-- Credit: @GusEllerm
import OMAReductions.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R2
import Mathlib

-- Credit: @longvvy

/-!
Effective compiler for `wp-for-which-number-fields-does-hilbert-s-tenth-problem-hold.R1.H2.R2.H2`.

We combine a finite system of polynomial equations `f₁ = 0, …, fₘ = 0` over `𝓞 K` into a single
equation by folding `f :: fs ↦ f² - π * (comb fs)²`, where `π ∈ 𝓞 K` is a uniformizer at some
height-one prime ideal so that `a² = π * b² → b = 0`. Every polynomial operation is written
directly on `List (List ℕ × (Fin d → ℤ))` using the structure constants of the fixed integral
basis and proved primitive recursive (hence `Computable`).
-/

namespace Hilbert10Compile

open scoped BigOperators NumberField
open OMA.S_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold

private theorem exists_nonsquare (K : Type) [Field K] [NumberField K] :
    ∃ c : 𝓞 K, ∀ a b : 𝓞 K, a ^ 2 = c * b ^ 2 → b = 0 := by
  obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 K)
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
    ⟨P, hP.isPrime, NeZero.ne P⟩
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer' K
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at hπ
  refine ⟨π, fun a b h => ?_⟩
  by_contra hb
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have ha : a ≠ 0 := by
    rintro rfl
    simp at h
    exact hb (by simpa [hπ0] using h.symm)
  have e := congrArg v.intValuation h
  rw [map_pow, map_mul, map_pow, hπ] at e
  have hbv := v.intValuation_ne_zero b hb
  have hav := v.intValuation_ne_zero a ha
  have e2 := congrArg WithZero.log e
  rw [WithZero.log_pow, WithZero.log_mul (by simp) (pow_ne_zero _ hbv), WithZero.log_pow,
    WithZero.log_exp] at e2
  rw [nsmul_eq_mul, nsmul_eq_mul] at e2
  omega

private theorem encode_int_eq (z : ℤ) : Encodable.encode z =
    (if z ≥ 0 then 2 * z.toNat else 2 * (-z - 1).toNat + 1) := by
  rcases z with n | n
  · have : Encodable.encode (Int.ofNat n) = 2 * n := rfl
    rw [this]; simp
  · have : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl
    rw [this]
    have h : ¬ (Int.negSucc n ≥ 0) := by omega
    rw [if_neg h]
    omega

private theorem primrec_int_split : Primrec (fun z : ℤ => (z.toNat, (-z).toNat)) := by
  have h : Primrec (fun n : ℕ => if n % 2 = 0 then (n / 2, 0) else (0, n / 2 + 1)) := by
    refine Primrec.ite ?_ ?_ ?_
    · exact Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)
    · exact (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).pair (Primrec.const 0)
    · exact (Primrec.const 0).pair
        (Primrec.succ.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))
  have := h.comp (Primrec.encode (α := ℤ))
  refine this.of_eq fun z => ?_
  rw [encode_int_eq]
  by_cases hz : z ≥ 0
  · rw [if_pos hz]
    have : (2 * z.toNat) % 2 = 0 := by omega
    rw [if_pos this]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  · rw [if_neg hz]
    have : ¬ ((2 * (-z - 1).toNat + 1) % 2 = 0) := by omega
    rw [if_neg this]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

private theorem primrec_int_sub : Primrec (fun a : ℕ × ℕ => (a.1 : ℤ) - (a.2 : ℤ)) := by
  rw [← Primrec.encode_iff]
  have h : Primrec (fun a : ℕ × ℕ =>
      if a.2 ≤ a.1 then 2 * (a.1 - a.2) else 2 * (a.2 - a.1 - 1) + 1) := by
    refine Primrec.ite ?_ ?_ ?_
    · exact Primrec.nat_le.comp Primrec.snd Primrec.fst
    · exact Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.fst Primrec.snd)
    · exact Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)))
  refine h.of_eq fun a => ?_
  rw [encode_int_eq]
  by_cases hq : a.2 ≤ a.1
  · rw [if_pos hq, if_pos (by omega)]; omega
  · rw [if_neg hq, if_neg (by omega)]; omega

section IntPrim
variable {α : Type*} [Primcodable α]

private theorem primrec_int_add {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a + g a) := by
  have sf := primrec_int_split.comp hf
  have sg := primrec_int_split.comp hg
  have := primrec_int_sub.comp
    ((Primrec.nat_add.comp (Primrec.fst.comp sf) (Primrec.fst.comp sg)).pair
      (Primrec.nat_add.comp (Primrec.snd.comp sf) (Primrec.snd.comp sg)))
  refine this.of_eq fun a => ?_
  have h1 := Int.toNat_sub_toNat_neg (f a)
  have h2 := Int.toNat_sub_toNat_neg (g a)
  push_cast
  omega

private theorem primrec_int_mul {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a * g a) := by
  have sf := primrec_int_split.comp hf
  have sg := primrec_int_split.comp hg
  have := primrec_int_sub.comp
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp sf) (Primrec.fst.comp sg))
        (Primrec.nat_mul.comp (Primrec.snd.comp sf) (Primrec.snd.comp sg))).pair
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp sf) (Primrec.snd.comp sg))
        (Primrec.nat_mul.comp (Primrec.snd.comp sf) (Primrec.fst.comp sg))))
  refine this.of_eq fun a => ?_
  have h1 := Int.toNat_sub_toNat_neg (f a)
  have h2 := Int.toNat_sub_toNat_neg (g a)
  push_cast
  linear_combination ((g a).toNat - (-g a).toNat : ℤ) * h1 + (f a) * h2

private theorem primrec_int_sum {m : ℕ} {f : Fin m → α → ℤ} (hf : ∀ i, Primrec (f i)) :
    Primrec (fun a => ∑ i, f i a) := by
  induction m with
  | zero => simpa using Primrec.const (0 : ℤ)
  | succ m ih =>
    have := primrec_int_add (hf 0) (ih (f := fun i => f i.succ) (fun i => hf i.succ))
    refine this.of_eq fun a => ?_
    simp [Fin.sum_univ_succ]

private theorem primrec_finFun {σ : Type*} [Primcodable σ] {n : ℕ}
    {f : α → Fin n → σ} (h : ∀ i, Primrec (fun a => f a i)) : Primrec f :=
  Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr h).swap

end IntPrim

/-! ## Polynomial arithmetic on explicit lists -/
section Poly

private abbrev PolyL (d : ℕ) := List (List ℕ × (Fin d → ℤ))

variable {d : ℕ}

private def addExp (N : ℕ) (a b : List ℕ) : List ℕ :=
  (List.range N).map (fun p => a.getD p 0 + b.getD p 0)

private def mulC (s : Fin d → Fin d → Fin d → ℤ) (a b : Fin d → ℤ) : Fin d → ℤ :=
  fun k => ∑ i, ∑ j, s i j k * a i * b j

private def pmul (s : Fin d → Fin d → Fin d → ℤ) (N : ℕ) (f g : PolyL d) : PolyL d :=
  f.flatMap (fun a => g.map (fun b => (addExp N a.1 b.1, mulC s a.2 b.2)))

private def comb (s : Fin d → Fin d → Fin d → ℤ) (c : Fin d → ℤ) (N : ℕ)
    (fs : List (PolyL d)) : PolyL d :=
  fs.foldr (fun f acc => pmul s N f f ++ pmul s N [([], c)] (pmul s N acc acc)) []

private def f0 (N r : ℕ) (one : Fin d → ℤ) (L : List (List ℕ × (Fin 1 → ℤ))) : PolyL d :=
  L.map (fun m => ((List.range N).map (fun p => if p % (r + 1) = 0 then m.1.getD (p / (r + 1)) 0 else 0),
    fun k => m.2 0 * one k))

private def placeP (N r i : ℕ) (Pl : PolyL d) : PolyL d :=
  Pl.map (fun e =>
    ((List.range N).map (fun p => if p / (r + 1) = i then e.1.getD (p % (r + 1)) 0 else 0), e.2))

private def validB (input : ℕ × List (List ℕ × (Fin 1 → ℤ))) : Bool :=
  input.2.foldr (fun m acc => decide (m.1.length = input.1) && acc) true

private def phi (s : Fin d → Fin d → Fin d → ℤ) (one negpi : Fin d → ℤ) (r : ℕ) (Pl : PolyL d)
    (input : ℕ × List (List ℕ × (Fin 1 → ℤ))) : ℕ × PolyL d :=
  if validB input then
    (input.1 * (r + 1), comb s negpi (input.1 * (r + 1))
      (f0 (input.1 * (r + 1)) r one input.2 ::
        (List.range input.1).map (fun i => placeP (input.1 * (r + 1)) r i Pl)))
  else (0, [([], one)])

private theorem primrec_addExp :
    Primrec (fun q : ℕ × (List ℕ × List ℕ) => addExp q.1 q.2.1 q.2.2) := by
  unfold addExp
  refine Primrec.list_map (Primrec.list_range.comp Primrec.fst) ?_
  refine Primrec.nat_add.comp ?_ ?_
  · exact (Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  · exact (Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd

private theorem primrec_mulC (s : Fin d → Fin d → Fin d → ℤ) :
    Primrec (fun p : (Fin d → ℤ) × (Fin d → ℤ) => mulC s p.1 p.2) := by
  apply primrec_finFun
  intro k
  unfold mulC
  apply primrec_int_sum
  intro i
  apply primrec_int_sum
  intro j
  refine primrec_int_mul (primrec_int_mul (Primrec.const _) ?_) ?_
  · exact Primrec.fin_app.comp Primrec.fst (Primrec.const i)
  · exact Primrec.fin_app.comp Primrec.snd (Primrec.const j)

private theorem primrec_pmul (s : Fin d → Fin d → Fin d → ℤ) :
    Primrec (fun q : ℕ × (PolyL d × PolyL d) => pmul s q.1 q.2.1 q.2.2) := by
  unfold pmul
  have hg : Primrec (fun x :
      ((ℕ × (PolyL d × PolyL d)) × (List ℕ × (Fin d → ℤ))) × (List ℕ × (Fin d → ℤ)) =>
      ((addExp x.1.1.1 x.1.2.1 x.2.1, mulC s x.1.2.2 x.2.2) : List ℕ × (Fin d → ℤ))) := by
    refine Primrec.pair ?_ ?_
    · exact primrec_addExp.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd)))
    · have h1 : Primrec (fun x :
          ((ℕ × (PolyL d × PolyL d)) × (List ℕ × (Fin d → ℤ))) × (List ℕ × (Fin d → ℤ)) =>
          x.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
      have h2 : Primrec (fun x :
          ((ℕ × (PolyL d × PolyL d)) × (List ℕ × (Fin d → ℤ))) × (List ℕ × (Fin d → ℤ)) =>
          x.2.2) := Primrec.snd.comp Primrec.snd
      have h3 := (primrec_mulC s).comp (h1.pair h2)
      exact h3
  have hmap : Primrec (fun y : (ℕ × (PolyL d × PolyL d)) × (List ℕ × (Fin d → ℤ)) =>
      (y.1.2.2).map (fun b => (addExp y.1.1 y.2.1 b.1, mulC s y.2.2 b.2))) :=
    Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) hg
  exact Primrec.list_flatMap (Primrec.fst.comp Primrec.snd) hmap

private theorem primrec_comb (s : Fin d → Fin d → Fin d → ℤ) (c : Fin d → ℤ) :
    Primrec (fun q : ℕ × List (PolyL d) => comb s c q.1 q.2) := by
  unfold comb
  have hh : Primrec (fun p : (ℕ × List (PolyL d)) × (PolyL d × PolyL d) =>
      pmul s p.1.1 p.2.1 p.2.1 ++ pmul s p.1.1 [([], c)] (pmul s p.1.1 p.2.2 p.2.2)) := by
    have hN : Primrec (fun p : (ℕ × List (PolyL d)) × (PolyL d × PolyL d) => p.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hf : Primrec (fun p : (ℕ × List (PolyL d)) × (PolyL d × PolyL d) => p.2.1) :=
      Primrec.fst.comp Primrec.snd
    have ha : Primrec (fun p : (ℕ × List (PolyL d)) × (PolyL d × PolyL d) => p.2.2) :=
      Primrec.snd.comp Primrec.snd
    have A : Primrec (fun p : (ℕ × List (PolyL d)) × (PolyL d × PolyL d) =>
        pmul s p.1.1 p.2.1 p.2.1) :=
      (primrec_pmul s).comp (hN.pair (hf.pair hf))
    have B1 : Primrec (fun p : (ℕ × List (PolyL d)) × (PolyL d × PolyL d) =>
        pmul s p.1.1 p.2.2 p.2.2) :=
      (primrec_pmul s).comp (hN.pair (ha.pair ha))
    have B : Primrec (fun p : (ℕ × List (PolyL d)) × (PolyL d × PolyL d) =>
        pmul s p.1.1 [([], c)] (pmul s p.1.1 p.2.2 p.2.2)) :=
      (primrec_pmul s).comp (hN.pair ((Primrec.const [([], c)]).pair B1))
    exact Primrec.list_append.comp A B
  exact Primrec.list_foldr (f := fun q : ℕ × List (PolyL d) => q.2) Primrec.snd (Primrec.const [])
    (h := fun q p => pmul s q.1 p.1 p.1 ++ pmul s q.1 [([], c)] (pmul s q.1 p.2 p.2)) hh

private theorem primrec_f0 (r : ℕ) (one : Fin d → ℤ) :
    Primrec (fun q : ℕ × List (List ℕ × (Fin 1 → ℤ)) => (f0 q.1 r one q.2 : PolyL d)) := by
  unfold f0
  have h1 : Primrec (fun x : (ℕ × List (List ℕ × (Fin 1 → ℤ))) × (List ℕ × (Fin 1 → ℤ)) =>
      (List.range x.1.1).map (fun p => if p % (r + 1) = 0 then x.2.1.getD (p / (r + 1)) 0 else 0)) := by
    refine Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) ?_
    refine Primrec.ite ?_ ?_ (Primrec.const 0)
    · exact Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const (r + 1)))
        (Primrec.const 0)
    · exact (Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.nat_div.comp Primrec.snd (Primrec.const (r + 1)))
  have h2 : Primrec (fun x : (ℕ × List (List ℕ × (Fin 1 → ℤ))) × (List ℕ × (Fin 1 → ℤ)) =>
      (fun k => x.2.2 0 * one k : Fin d → ℤ)) := by
    apply primrec_finFun
    intro k
    exact primrec_int_mul (Primrec.fin_app.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
      (Primrec.const _)
  exact Primrec.list_map Primrec.snd (h1.pair h2)

private theorem primrec_placeP (r : ℕ) (Pl : PolyL d) :
    Primrec (fun q : ℕ × ℕ => (placeP q.1 r q.2 Pl : PolyL d)) := by
  unfold placeP
  have h1 : Primrec (fun x : (ℕ × ℕ) × (List ℕ × (Fin d → ℤ)) =>
      (List.range x.1.1).map (fun p => if p / (r + 1) = x.1.2 then x.2.1.getD (p % (r + 1)) 0 else 0)) := by
    refine Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) ?_
    refine Primrec.ite ?_ ?_ (Primrec.const 0)
    · exact Primrec.eq.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const (r + 1)))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    · exact (Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.nat_mod.comp Primrec.snd (Primrec.const (r + 1)))
  exact Primrec.list_map (Primrec.const Pl) (h1.pair (Primrec.snd.comp Primrec.snd))

private theorem primrec_validB : Primrec validB := by
  unfold validB
  have hh : Primrec (fun p : (ℕ × List (List ℕ × (Fin 1 → ℤ))) × ((List ℕ × (Fin 1 → ℤ)) × Bool) =>
      decide (p.2.1.1.length = p.1.1) && p.2.2) := by
    refine Primrec.and.comp ?_ (Primrec.snd.comp Primrec.snd)
    exact PrimrecPred.decide (Primrec.eq.comp (Primrec.list_length.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))) (Primrec.fst.comp Primrec.fst))
  exact Primrec.list_foldr (f := fun q : ℕ × List (List ℕ × (Fin 1 → ℤ)) => q.2) Primrec.snd
    (Primrec.const true) (h := fun q p => decide (p.1.1.length = q.1) && p.2) hh

private theorem primrec_phi (s : Fin d → Fin d → Fin d → ℤ) (one negpi : Fin d → ℤ)
    (r : ℕ) (Pl : PolyL d) : Primrec (phi s one negpi r Pl) := by
  have hN : Primrec (fun input : ℕ × List (List ℕ × (Fin 1 → ℤ)) => input.1 * (r + 1)) :=
    Primrec.nat_mul.comp Primrec.fst (Primrec.const (r + 1))
  have hyes : Primrec (fun input : ℕ × List (List ℕ × (Fin 1 → ℤ)) =>
      ((input.1 * (r + 1), comb s negpi (input.1 * (r + 1))
        (f0 (input.1 * (r + 1)) r one input.2 ::
          (List.range input.1).map (fun i => placeP (input.1 * (r + 1)) r i Pl))) : ℕ × PolyL d)) := by
    refine hN.pair ((primrec_comb s negpi).comp (hN.pair ?_))
    refine Primrec.list_cons.comp ((primrec_f0 r one).comp (hN.pair Primrec.snd)) ?_
    refine Primrec.list_map (Primrec.list_range.comp Primrec.fst) ?_
    exact (primrec_placeP r Pl).comp ((hN.comp Primrec.fst).pair Primrec.snd)
  have hno : Primrec (fun _ : ℕ × List (List ℕ × (Fin 1 → ℤ)) => ((0, [([], one)]) : ℕ × PolyL d)) :=
    Primrec.const _
  have := Primrec.cond primrec_validB hyes hno
  refine this.of_eq fun input => ?_
  unfold phi
  cases validB input <;> simp

end Poly

/-! ## Semantics and block structure -/
section Sem

variable {d : ℕ} {R : Type*} [CommRing R]

private def ev (val : (Fin d → ℤ) → R) (N : ℕ) (z : Fin N → R) (L : PolyL d) : R :=
  (L.map (fun m => val m.2 * ∏ i : Fin N, z i ^ m.1.getD i.val 0)).sum

private theorem ev_nil (val : (Fin d → ℤ) → R) (N : ℕ) (z : Fin N → R) :
    ev val N z ([] : PolyL d) = 0 := by
  simp [ev]

private theorem ev_cons (val : (Fin d → ℤ) → R) (N : ℕ) (z : Fin N → R)
    (m : List ℕ × (Fin d → ℤ)) (L : PolyL d) :
    ev val N z (m :: L) = val m.2 * ∏ i : Fin N, z i ^ m.1.getD i.val 0 + ev val N z L := by
  simp [ev]

private theorem ev_append (val : (Fin d → ℤ) → R) (N : ℕ) (z : Fin N → R) (f g : PolyL d) :
    ev val N z (f ++ g) = ev val N z f + ev val N z g := by
  simp [ev, List.map_append, List.sum_append]

private theorem getD_range_map (N : ℕ) (g : ℕ → ℕ) (p : ℕ) (hp : p < N) :
    ((List.range N).map g).getD p 0 = g p := by
  simp [List.getD_eq_getElem?_getD, hp]

private theorem getD_addExp (N : ℕ) (a b : List ℕ) (i : Fin N) :
    (addExp N a b).getD i.val 0 = a.getD i.val 0 + b.getD i.val 0 := by
  unfold addExp
  rw [getD_range_map N _ i.val i.isLt]

private theorem ev_row (s : Fin d → Fin d → Fin d → ℤ) (val : (Fin d → ℤ) → R)
    (hmul : ∀ a b, val (mulC s a b) = val a * val b) (N : ℕ) (z : Fin N → R)
    (a : List ℕ × (Fin d → ℤ)) (g : PolyL d) :
    ev val N z (g.map (fun b => (addExp N a.1 b.1, mulC s a.2 b.2))) =
      (val a.2 * ∏ i : Fin N, z i ^ a.1.getD i.val 0) * ev val N z g := by
  induction g with
  | nil => simp [ev]
  | cons b g ih =>
    rw [List.map_cons, ev_cons, ih, ev_cons, hmul]
    simp only [getD_addExp, pow_add, Finset.prod_mul_distrib]
    ring

private theorem ev_pmul (s : Fin d → Fin d → Fin d → ℤ) (val : (Fin d → ℤ) → R)
    (hmul : ∀ a b, val (mulC s a b) = val a * val b) (N : ℕ) (z : Fin N → R) (f g : PolyL d) :
    ev val N z (pmul s N f g) = ev val N z f * ev val N z g := by
  induction f with
  | nil => simp [pmul, ev]
  | cons a f ih =>
    have h1 : pmul s N (a :: f) g =
        g.map (fun b => (addExp N a.1 b.1, mulC s a.2 b.2)) ++ pmul s N f g := by
      simp [pmul, List.flatMap_cons]
    rw [h1, ev_append, ev_row s val hmul, ih, ev_cons]
    ring

private theorem ev_const (val : (Fin d → ℤ) → R) (N : ℕ) (z : Fin N → R) (c : Fin d → ℤ) :
    ev val N z [(([] : List ℕ), c)] = val c := by
  simp [ev]

private theorem ev_comb_cons (s : Fin d → Fin d → Fin d → ℤ) (val : (Fin d → ℤ) → R)
    (hmul : ∀ a b, val (mulC s a b) = val a * val b) (c : Fin d → ℤ) (N : ℕ) (z : Fin N → R)
    (f : PolyL d) (fs : List (PolyL d)) :
    ev val N z (comb s c N (f :: fs)) = ev val N z f * ev val N z f +
      val c * (ev val N z (comb s c N fs) * ev val N z (comb s c N fs)) := by
  show ev val N z (pmul s N f f ++ pmul s N [([], c)] (pmul s N (comb s c N fs) (comb s c N fs))) = _
  rw [ev_append, ev_pmul s val hmul, ev_pmul s val hmul, ev_pmul s val hmul, ev_const]

private theorem ev_comb_eq_zero_iff [IsDomain R] (s : Fin d → Fin d → Fin d → ℤ)
    (val : (Fin d → ℤ) → R) (hmul : ∀ a b, val (mulC s a b) = val a * val b)
    (c : Fin d → ℤ) (π : R) (hc : val c = -π)
    (hπ : ∀ a b : R, a ^ 2 = π * b ^ 2 → b = 0) (N : ℕ) (z : Fin N → R) (fs : List (PolyL d)) :
    ev val N z (comb s c N fs) = 0 ↔ ∀ f ∈ fs, ev val N z f = 0 := by
  induction fs with
  | nil => simp [comb, ev_nil]
  | cons f fs ih =>
    rw [ev_comb_cons s val hmul, hc, List.forall_mem_cons, ← ih]
    constructor
    · intro h
      have h1 : (ev val N z f) ^ 2 = π * (ev val N z (comb s c N fs)) ^ 2 := by
        linear_combination h
      have hB := hπ _ _ h1
      refine ⟨?_, hB⟩
      rw [hB] at h
      simpa using h
    · rintro ⟨hA, hB⟩
      rw [hA, hB]; ring

private theorem len_pmul (s : Fin d → Fin d → Fin d → ℤ) (N : ℕ) (f g : PolyL d) :
    ∀ m ∈ pmul s N f g, m.1.length = N := by
  intro m hm
  simp only [pmul, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨_, _, _, _, rfl⟩ := hm
  simp [addExp]

private theorem len_comb (s : Fin d → Fin d → Fin d → ℤ) (c : Fin d → ℤ) (N : ℕ)
    (fs : List (PolyL d)) : ∀ m ∈ comb s c N fs, m.1.length = N := by
  induction fs with
  | nil => simp [comb]
  | cons f fs _ =>
    intro m hm
    have : comb s c N (f :: fs) =
        pmul s N f f ++ pmul s N [([], c)] (pmul s N (comb s c N fs) (comb s c N fs)) := rfl
    rw [this, List.mem_append] at hm
    rcases hm with hm | hm
    · exact len_pmul s N f f m hm
    · exact len_pmul s N _ _ m hm

private theorem validB_iff (n : ℕ) (L : List (List ℕ × (Fin 1 → ℤ))) :
    validB (n, L) = true ↔ ∀ m ∈ L, m.1.length = n := by
  induction L with
  | nil => simp [validB]
  | cons m L ih =>
    unfold validB at ih ⊢
    simp only [List.foldr_cons, Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons,
      forall_eq_or_imp]

private theorem prod_map_exp (N : ℕ) (z : Fin N → R) (g : ℕ → ℕ) :
    ∏ p : Fin N, z p ^ ((List.range N).map g).getD p.val 0 = ∏ p : Fin N, z p ^ g p.val := by
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [getD_range_map N g p.val p.isLt]

private theorem prod_block {n r : ℕ} (z : Fin (n * (r + 1)) → R) (e : ℕ → ℕ) :
    ∏ p : Fin (n * (r + 1)), z p ^ e p.val =
      ∏ a : Fin n, ∏ k : Fin (r + 1), z (finProdFinEquiv (a, k)) ^ e (k.val + (r + 1) * a.val) := by
  rw [← Equiv.prod_comp (finProdFinEquiv : Fin n × Fin (r + 1) ≃ Fin (n * (r + 1))),
    Fintype.prod_prod_type]
  simp [finProdFinEquiv]

private theorem divmod_block (r a k : ℕ) (hk : k < r + 1) :
    (k + (r + 1) * a) / (r + 1) = a ∧ (k + (r + 1) * a) % (r + 1) = k := by
  constructor
  · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hk]; simp
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]

private theorem ev_f0 (val : (Fin d → ℤ) → R) (one : Fin d → ℤ)
    (hscale : ∀ c : ℤ, val (fun k => c * one k) = (c : R)) {n r : ℕ}
    (z : Fin (n * (r + 1)) → R) (L : List (List ℕ × (Fin 1 → ℤ))) :
    ev val (n * (r + 1)) z (f0 (n * (r + 1)) r one L) =
      (L.map (fun m => (m.2 0 : R) *
        ∏ a : Fin n, z (finProdFinEquiv (a, 0)) ^ m.1.getD a.val 0)).sum := by
  unfold ev f0
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp only [Function.comp_apply]
  rw [hscale, prod_map_exp, prod_block z (fun p => if p % (r + 1) = 0 then m.1.getD (p / (r + 1)) 0 else 0)]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.prod_eq_single (0 : Fin (r + 1))]
  · simp
  · intro k _ hk
    have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
    have := divmod_block r a.val k.val k.isLt
    simp [this.2, hk0]
  · simp

private theorem ev_placeP (val : (Fin d → ℤ) → R) {n r : ℕ} (z : Fin (n * (r + 1)) → R)
    (Pl : PolyL d) (i : ℕ) (hi : i < n) :
    ev val (n * (r + 1)) z (placeP (n * (r + 1)) r i Pl) =
      (Pl.map (fun e => val e.2 *
        ∏ k : Fin (r + 1), z (finProdFinEquiv (⟨i, hi⟩, k)) ^ e.1.getD k.val 0)).sum := by
  unfold ev placeP
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply]
  rw [prod_map_exp, prod_block z (fun p => if p / (r + 1) = i then e.1.getD (p % (r + 1)) 0 else 0)]
  congr 1
  rw [Finset.prod_eq_single (⟨i, hi⟩ : Fin n)]
  · refine Finset.prod_congr rfl fun k _ => ?_
    have := divmod_block r i k.val k.isLt
    simp [this.1, this.2]
  · intro a _ ha
    refine Finset.prod_eq_one fun k _ => ?_
    have := divmod_block r a.val k.val k.isLt
    have hai : a.val ≠ i := fun h => ha (Fin.ext h)
    simp [this.1, hai]
  · simp

private def finSuccOptionEquiv (r : ℕ) : Fin (r + 1) ≃ Option (Fin r) where
  toFun := Fin.cases none some
  invFun o := o.elim 0 Fin.succ
  left_inv k := by
    refine Fin.cases ?_ ?_ k <;> simp
  right_inv o := by
    cases o <;> simp

private theorem basis_equivFun_symm_repr {K : Type} [Field K] [NumberField K] {degree : ℕ}
    (basis : Module.Basis (Fin degree) ℤ (𝓞 K)) (x : 𝓞 K) :
    basis.equivFun.symm (basis.repr x) = x := by
  rw [Module.Basis.equivFun_symm_apply]
  exact basis.sum_repr x

private theorem eval_poly_list {K : Type} [Field K] [NumberField K] {degree r : ℕ}
    (basis : Module.Basis (Fin degree) ℤ (𝓞 K))
    (P : MvPolynomial (Option (Fin r)) (𝓞 K)) (w : Fin (r + 1) → 𝓞 K) :
    let Pl : PolyL degree :=
      P.support.toList.map (fun e =>
        ((List.range (r + 1)).map (fun k =>
          if h : k < r + 1 then e (finSuccOptionEquiv r ⟨k, h⟩) else 0),
          basis.repr (P.coeff e)))
    (Pl.map (fun e => basis.equivFun.symm e.2 * ∏ k : Fin (r + 1), w k ^ e.1.getD k.val 0)).sum =
      MvPolynomial.eval (fun j : Option (Fin r) => Option.elim j (w 0) (fun t => w t.succ)) P := by
  intro Pl
  rw [MvPolynomial.eval_eq']
  dsimp only [Pl]
  rw [List.map_map]
  have hsum : ∀ (s : Finset (Option (Fin r) →₀ ℕ)) (f : (Option (Fin r) →₀ ℕ) → 𝓞 K),
      (s.toList.map f).sum = ∑ e ∈ s, f e := fun s f => by
    rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]
  rw [hsum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Function.comp_apply, basis_equivFun_symm_repr]
  congr 1
  rw [← Equiv.prod_comp (finSuccOptionEquiv r)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [getD_range_map (r + 1) _ k.val k.isLt, dif_pos k.isLt]
  congr 1
  refine Fin.cases ?_ ?_ k <;> simp [finSuccOptionEquiv]

private theorem basis_equivFun_symm_mul {K : Type} [Field K] [NumberField K] {degree : ℕ}
    (basis : Module.Basis (Fin degree) ℤ (𝓞 K)) (a b : Fin degree → ℤ) :
    let s : Fin degree → Fin degree → Fin degree → ℤ :=
      fun i j k => basis.repr (basis i * basis j) k
    basis.equivFun.symm (mulC s a b) = basis.equivFun.symm a * basis.equivFun.symm b := by
  intro s
  have hrep : ∀ v : Fin degree → ℤ, basis.equivFun.symm v = ∑ i, v i • basis i := by
    intro v
    rw [Module.Basis.equivFun_symm_apply]
  rw [hrep (mulC s a b), hrep a, hrep b]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  have hmul_b : ∀ i j, basis i * basis j = ∑ k, s i j k • basis k := by
    intro i j
    exact (basis.sum_repr (basis i * basis j)).symm
  simp_rw [hmul_b, Finset.smul_sum, smul_smul]
  have hcomm : ∑ i : Fin degree, ∑ j : Fin degree, ∑ k : Fin degree,
      (a i * b j * s i j k) • basis k =
      ∑ k : Fin degree, (∑ i : Fin degree, ∑ j : Fin degree, s i j k * a i * b j) • basis k := by
    calc ∑ i, ∑ j, ∑ k, (a i * b j * s i j k) • basis k
        = ∑ i, ∑ k, ∑ j, (a i * b j * s i j k) • basis k := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, (a i * b j * s i j k) • basis k := Finset.sum_comm
      _ = ∑ k, (∑ i, ∑ j, s i j k * a i * b j) • basis k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          congr 1; ring
  exact hcomm.symm

end Sem

end Hilbert10Compile

open scoped BigOperators NumberField
open OMA.S_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold

theorem OMA.solution :
    OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R2.H2 := by
  intro K _ _ degree basis r P
  obtain ⟨π, hπ⟩ := Hilbert10Compile.exists_nonsquare K
  let s : Fin degree → Fin degree → Fin degree → ℤ :=
    fun i j k => basis.repr (basis i * basis j) k
  let one : Fin degree → ℤ := basis.repr 1
  let negpi : Fin degree → ℤ := basis.repr (-π)
  let Pl : Hilbert10Compile.PolyL degree :=
    P.support.toList.map (fun e =>
      ((List.range (r + 1)).map (fun k =>
        if h : k < r + 1 then e (Hilbert10Compile.finSuccOptionEquiv r ⟨k, h⟩) else 0),
        basis.repr (P.coeff e)))
  let val : (Fin degree → ℤ) → 𝓞 K := fun v => basis.equivFun.symm v
  have hval_one : val one = 1 := Hilbert10Compile.basis_equivFun_symm_repr basis 1
  have hval_negpi : val negpi = -π := Hilbert10Compile.basis_equivFun_symm_repr basis (-π)
  have hmul : ∀ a b, val (Hilbert10Compile.mulC s a b) = val a * val b :=
    fun a b => Hilbert10Compile.basis_equivFun_symm_mul basis a b
  have hscale : ∀ c : ℤ, val (fun k => c * one k) = (c : 𝓞 K) := by
    intro c
    have : (fun k => c * one k) = c • one := rfl
    rw [show val (fun k => c * one k) = basis.equivFun.symm (c • one) from rfl,
      map_smul, show basis.equivFun.symm one = 1 from hval_one, zsmul_one]
  refine ⟨Hilbert10Compile.phi s one negpi r Pl,
    (Hilbert10Compile.primrec_phi s one negpi r Pl).to_comp, ?_⟩
  intro input
  unfold HasIntegralSolution
  by_cases hv : Hilbert10Compile.validB input = true
  · have hlen : ∀ m ∈ input.2, m.1.length = input.1 :=
      (Hilbert10Compile.validB_iff input.1 input.2).mp hv
    have hphi : Hilbert10Compile.phi s one negpi r Pl input =
        (input.1 * (r + 1), Hilbert10Compile.comb s negpi (input.1 * (r + 1))
          (Hilbert10Compile.f0 (input.1 * (r + 1)) r one input.2 ::
            (List.range input.1).map (fun i =>
              Hilbert10Compile.placeP (input.1 * (r + 1)) r i Pl))) := by
      simp [Hilbert10Compile.phi, hv]
    rw [hphi]
    have hlen_out : ∀ m ∈ Hilbert10Compile.comb s negpi (input.1 * (r + 1))
        (Hilbert10Compile.f0 (input.1 * (r + 1)) r one input.2 ::
          (List.range input.1).map (fun i =>
            Hilbert10Compile.placeP (input.1 * (r + 1)) r i Pl)),
        m.1.length = input.1 * (r + 1) :=
      Hilbert10Compile.len_comb s negpi _ _
    constructor
    · rintro ⟨_, x, hx, hsum⟩
      refine ⟨hlen_out, ?_⟩
      choose y hy using hx
      let z : Fin (input.1 * (r + 1)) → 𝓞 K := fun p =>
        let ik := finProdFinEquiv.symm p
        Fin.cases (x ik.1) (y ik.1) ik.2
      have hz_apply : ∀ (a : Fin input.1) (k : Fin (r + 1)),
          z (finProdFinEquiv (a, k)) = Fin.cases (x a) (y a) k := by
        intro a k
        dsimp only [z]
        rw [Equiv.symm_apply_apply]
      refine ⟨z, ?_⟩
      change Hilbert10Compile.ev val (input.1 * (r + 1)) z _ = 0
      rw [Hilbert10Compile.ev_comb_eq_zero_iff s val hmul negpi π hval_negpi hπ]
      intro f hf
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hf
      rcases hf with rfl | ⟨i, hi, rfl⟩
      · rw [Hilbert10Compile.ev_f0 val one hscale]
        convert hsum using 2
        refine List.map_congr_left fun m _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [hz_apply]
        rfl
      · rw [Hilbert10Compile.ev_placeP val z Pl i hi]
        have heval := Hilbert10Compile.eval_poly_list basis P
          (fun k => z (finProdFinEquiv (⟨i, hi⟩, k)))
        change (Pl.map _).sum = 0
        rw [heval]
        simpa [hz_apply] using hy ⟨i, hi⟩
    · rintro ⟨_, z, hz⟩
      refine ⟨hlen, fun i => z (finProdFinEquiv (i, 0)), ?_, ?_⟩
      · intro i
        change Hilbert10Compile.ev val (input.1 * (r + 1)) z _ = 0 at hz
        rw [Hilbert10Compile.ev_comb_eq_zero_iff s val hmul negpi π hval_negpi hπ] at hz
        have hPi := hz (Hilbert10Compile.placeP (input.1 * (r + 1)) r i.val Pl) (by
          simp only [List.mem_cons, List.mem_map, List.mem_range]
          exact Or.inr ⟨i.val, i.isLt, rfl⟩)
        rw [Hilbert10Compile.ev_placeP val z Pl i.val i.isLt] at hPi
        have heval := Hilbert10Compile.eval_poly_list basis P
          (fun k => z (finProdFinEquiv (i, k)))
        refine ⟨fun t => z (finProdFinEquiv (i, t.succ)), ?_⟩
        rw [← heval]
        exact hPi
      · change Hilbert10Compile.ev val (input.1 * (r + 1)) z _ = 0 at hz
        rw [Hilbert10Compile.ev_comb_eq_zero_iff s val hmul negpi π hval_negpi hπ] at hz
        have h0 := hz (Hilbert10Compile.f0 (input.1 * (r + 1)) r one input.2) (by simp)
        rw [Hilbert10Compile.ev_f0 val one hscale] at h0
        exact h0
  · have hnv : ¬ (∀ m ∈ input.2, m.1.length = input.1) := by
      intro h
      exact hv ((Hilbert10Compile.validB_iff input.1 input.2).mpr h)
    have hphi : Hilbert10Compile.phi s one negpi r Pl input = (0, [([], one)]) := by
      simp [Hilbert10Compile.phi, hv]
    rw [hphi]
    constructor
    · rintro ⟨hlen, _⟩
      exact absurd hlen hnv
    · rintro ⟨_, x, hx⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hx
      exact absurd (hx.symm.trans hval_one |>.symm) one_ne_zero
