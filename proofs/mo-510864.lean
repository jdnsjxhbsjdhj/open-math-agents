import OMAStatements.S_mo_510864
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_510864

def enc : Fml → ℕ
  | .mem i j => Nat.pair 0 (Nat.pair i j)
  | .eq i j => Nat.pair 1 (Nat.pair i j)
  | .pred i => Nat.pair 2 i
  | .neg p => Nat.pair 3 (enc p)
  | .and p q => Nat.pair 4 (Nat.pair (enc p) (enc q))
  | .all i p => Nat.pair 5 (Nat.pair i (enc p))

theorem enc_inj : ∀ p q : Fml, enc p = enc q → p = q := by
  intro p
  induction p with
  | mem i j => intro q h; cases q <;> simp_all [enc, Nat.pair_eq_pair]
  | eq i j => intro q h; cases q <;> simp_all [enc, Nat.pair_eq_pair]
  | pred i => intro q h; cases q <;> simp_all [enc, Nat.pair_eq_pair]
  | neg p ih =>
    intro q h
    cases q <;> simp only [enc, Nat.pair_eq_pair] at h <;> try omega
    rw [ih _ h.2]
  | and p q ihp ihq =>
    intro q h
    cases q <;> simp only [enc, Nat.pair_eq_pair] at h <;> try omega
    rw [ihp _ h.2.1, ihq _ h.2.2]
  | all i p ih =>
    intro q h
    cases q <;> simp only [enc, Nat.pair_eq_pair] at h <;> try omega
    rw [ih _ h.2.2, h.2.1]

theorem fml_countable : Countable Fml :=
  Function.Injective.countable (f := enc) (fun p q h => enc_inj p q h)

theorem def_countable (r : ℕ → Bool) (D : Set ZFSet.{0}) (hD : D.Countable) :
    {x | IsDef r D x}.Countable := by
  haveI := fml_countable
  haveI := hD.to_subtype
  have : {x | IsDef r D x} ⊆ ⋃ (z : Fml × List D),
      {x | ∀ y, y ∈ x ↔ (y ∈ D ∧ z.1.sat r D (env (y :: z.2.map Subtype.val)))} := by
    rintro x ⟨p, l, hl, h⟩
    refine Set.mem_iUnion.2 ⟨(p, l.pmap Subtype.mk hl), ?_⟩
    have e : (l.pmap Subtype.mk hl).map Subtype.val = l := by
      simp [List.map_pmap]
    simp only [Set.mem_setOf_eq, e]
    exact h
  refine Set.Countable.mono this (Set.countable_iUnion fun z => Set.Subsingleton.countable ?_)
  intro x hx y hy
  ext w
  rw [hx w, hy w]

theorem mem_lev (r : ℕ → Bool) (a : Ordinal.{0}) (x : ZFSet.{0}) :
    x ∈ Lev r a ↔ ∃ b, ∃ _ : b < a, IsDef r (Lev r b) x := by
  conv_lhs => rw [Lev]
  rfl

theorem lev_countable (r : ℕ → Bool) (a : Ordinal.{0}) :
    (Set.Iio a).Countable → (Lev r a).Countable := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro ha
    have : Lev r a = ⋃ b ∈ Set.Iio a, {x | IsDef r (Lev r b) x} := by
      ext x
      rw [mem_lev]
      simp
    rw [this]
    exact ha.biUnion fun b hb =>
      def_countable r _ (ih b hb (ha.mono (Set.Iio_subset_Iio (le_of_lt hb))))

theorem lev_mono (r : ℕ → Bool) {a b : Ordinal.{0}} (h : a ≤ b) : Lev r a ⊆ Lev r b := by
  intro x hx
  rw [mem_lev] at hx ⊢
  obtain ⟨c, hc, hx⟩ := hx
  exact ⟨c, hc.trans_le h, hx⟩

theorem lev_trans (r : ℕ → Bool) {a : Ordinal.{0}} {x y : ZFSet.{0}} (hy : y ∈ Lev r a)
    (hx : x ∈ y) : x ∈ Lev r a := by
  rw [mem_lev] at hy
  obtain ⟨c, hc, p, l, hl, h⟩ := hy
  exact lev_mono r hc.le ((h x).1 hx).1

theorem exists_code (b : Ordinal.{0}) (hb : (Set.Iio b).Countable) :
    ∃ s : ℕ → Bool, ∀ a ≤ b, Codes s a := by
  classical
  obtain ⟨j, hj⟩ := Set.countable_iff_exists_injOn.1 (lev_countable (fun _ => false) b hb)
  refine ⟨fun n => decide (∃ x ∈ Lev (fun _ => false) b, ∃ y ∈ Lev (fun _ => false) b,
    n = Nat.pair (j x) (j y) ∧ x ∈ y), fun a ha => ⟨j, hj.mono (lev_mono _ ha), ?_, ?_⟩⟩
  · intro x hx y hy
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨x', hx', y', hy', e, h⟩
      rw [Nat.pair_eq_pair] at e
      rwa [hj (lev_mono _ ha hx) hx' e.1, hj (lev_mono _ ha hy) hy' e.2]
    · intro h
      exact ⟨x, lev_mono _ ha hx, y, lev_mono _ ha hy, rfl, h⟩
  · intro y hy m h
    rw [decide_eq_true_iff] at h
    obtain ⟨x', hx', y', hy', e, h⟩ := h
    rw [Nat.pair_eq_pair] at e
    rw [← hj (lev_mono _ ha hy) hy' e.2] at h
    exact ⟨x', lev_trans _ hy h, e.1⟩

theorem tle_of (s r : ℕ → Bool) (f : ℕ → ℕ) (hf : Primrec f) (h : ∀ n, s n = r (f n)) :
    TLe s r := by
  refine RecursiveIn.iff_nat.2 ?_
  refine Nat.RecursiveIn.of_eq (Nat.RecursiveIn.comp
    (Nat.RecursiveIn.oracle _ (Set.mem_singleton _))
    (Nat.Primrec.recursiveIn (Primrec.nat_iff.1 hf))) ?_
  intro n
  simp [h]

theorem partI (A : Set Fml) (c : ℕ → Bool) (b : Ordinal.{0}) (hb : (Set.Iio b).Countable)
    (h : ∀ r, TLe c r → ∃ a ≤ b, IsHeight A r a) : WinsI (SA A) := by
  obtain ⟨s, hs⟩ := exists_code b hb
  refine ⟨fun l => if l.length % 2 = 0 then c (l.length / 2) else s (l.length / 2), ?_⟩
  intro r hr
  simp only [first, List.length_map, List.length_range] at hr
  obtain ⟨a, ha, hA⟩ := h r (tle_of c r (fun n => 2 * (2 * n))
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
    (fun n => by rw [hr]; simp))
  refine ⟨a, hA, s, tle_of s r (fun n => 2 * (2 * n + 1))
    (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)))
    (fun n => ?_), hs a ha⟩
  rw [hr, if_neg (by omega)]
  congr 1
  omega

theorem partII (A : Set Fml) (c : ℕ → Bool)
    (h : ∀ r, TLe c r → ¬ ∃ a, IsHeight A r a) : WinsII (SA A) := by
  refine ⟨fun l => c (l.length - 1), ?_⟩
  intro r hr
  simp only [first, List.length_map, List.length_range] at hr
  rintro ⟨a, hA, -⟩
  exact h r (tle_of c r (fun n => 2 * n + 1)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
    (fun n => by rw [hr]; simp)) ⟨a, hA⟩

end OMA_Helpers

open OMA.S_mo_510864 in
theorem OMA.solution : type_of% @OMA.S_mo_510864.main := by
  intro A
  refine ⟨fun ⟨c, b, hb, h⟩ => OMA_Helpers.partI A c b hb h,
    fun ⟨c, h⟩ => OMA_Helpers.partII A c h, fun hn => ⟨fun c b hb => ?_, fun c => ?_⟩⟩
  · by_contra hc
    push Not at hc
    refine hn (Or.inl (OMA_Helpers.partI A c b hb fun r hr => ?_))
    obtain ⟨a, h1, h2⟩ := hc r hr
    exact ⟨a, h2, h1⟩
  · by_contra hc
    exact hn (Or.inr (OMA_Helpers.partII A c fun r hr h => hc ⟨r, hr, h⟩))
