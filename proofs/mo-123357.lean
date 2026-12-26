import OMAStatements.S_mo_123357
import Mathlib

open OreLocalization

namespace OMA_Helpers

variable {A : Type} [Ring A] {S : Submonoid A} [OreSet S]

lemma key (d : A →+ A) (e : A →+* A)
    (hL : ∀ a b, d (a * b) = d a * b + e a * d b)
    (he : ∀ s ∈ S, e s = s) (hd : ∀ s ∈ S, d s = 0) (v : A) (s : S) (h : v * (s : A) ∈ S) :
    ∃ w : S, (w : A) * d v = 0 ∧ (w : A) * e v = w * v := by
  have h1 : d v * (s : A) = 0 * s := by
    have := hL v s
    rw [hd _ h, hd _ s.2] at this
    simpa using this.symm
  have h2 : e v * (s : A) = v * s := by
    have := he _ h
    rwa [map_mul, he _ s.2] at this
  obtain ⟨w1, hw1⟩ := OreLocalization.ore_right_cancel _ _ _ h1
  obtain ⟨w2, hw2⟩ := OreLocalization.ore_right_cancel (S := S) ((w1 : A) * e v) (w1 * v) s
    (by rw [mul_assoc, h2, mul_assoc])
  refine ⟨w2 * w1, ?_, ?_⟩
  · rw [Submonoid.coe_mul, mul_assoc, hw1]; simp
  · rw [Submonoid.coe_mul, mul_assoc, hw2, mul_assoc]

lemma expS (a : A) (s w : S) : a /ₒ s = ((w : A) * a) /ₒ (w * s) :=
  OreLocalization.expand a s w (w * s).2

lemma common (x y : OreLocalization S A) : ∃ (a b : A) (s : S), x = a /ₒ s ∧ y = b /ₒ s := by
  induction x using OreLocalization.ind with | _ a s =>
  induction y using OreLocalization.ind with | _ b t =>
  have h := OreLocalization.ore_eq (s : A) t
  have hm : oreNum (s : A) t * (t : A) ∈ S := by
    rw [← h]; exact (oreDenom (s : A) t * s).2
  refine ⟨oreDenom (s : A) t * a, oreNum (s : A) t * b, oreDenom (s : A) t * s, expS _ _ _, ?_⟩
  rw [OreLocalization.expand b t _ hm]
  congr 1
  exact Subtype.ext h.symm

lemma divZero (a : A) (s : S) : a /ₒ s = 0 ↔ ∃ u : S, (u : A) * a = 0 := by
  constructor
  · intro h
    rw [← OreLocalization.zero_oreDiv s, eq_comm, OreLocalization.oreDiv_eq_iff] at h
    obtain ⟨u, v, h1, -⟩ := h
    exact ⟨u, by simpa [Submonoid.smul_def] using h1⟩
  · rintro ⟨u, hu⟩
    rw [expS a s u, hu, OreLocalization.zero_oreDiv]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_123357.main := by
  intro A _ S _ d e hdd hL he hd
  have hdS : ∀ (w : S) (a : A), d (w * a) = w * d a := by
    intro w a; rw [hL, hd _ w.2, he _ w.2, zero_mul, zero_add]
  have heS : ∀ (w : S) (a : A), e (w * a) = w * e a := by
    intro w a; rw [map_mul, he _ w.2]
  let D0 : OreLocalization S A → OreLocalization S A :=
    OreLocalization.liftExpand (fun a s => d a /ₒ s) (by
      intro a t s ht
      obtain ⟨w, h1, h2⟩ := key d e hL he hd t s ht
      have h3 : (w : A) * d (t * a) = w * t * d a := by
        rw [hL, mul_add, ← mul_assoc, h1, ← mul_assoc, h2, zero_mul, zero_add]
      have ht' : (w : A) * t * s ∈ S := by rw [mul_assoc]; exact (w * ⟨t * s, ht⟩).2
      change d a /ₒ s = d (t * a) /ₒ _
      rw [expS (d (t * a)) _ w, h3, OreLocalization.expand (d a) s _ ht']
      congr 1
      exact Subtype.ext (mul_assoc _ _ _))
  let E0 : OreLocalization S A → OreLocalization S A :=
    OreLocalization.liftExpand (fun a s => e a /ₒ s) (by
      intro a t s ht
      obtain ⟨w, h1, h2⟩ := key d e hL he hd t s ht
      have h3 : (w : A) * e (t * a) = w * t * e a := by
        rw [map_mul, ← mul_assoc, h2]
      have ht' : (w : A) * t * s ∈ S := by rw [mul_assoc]; exact (w * ⟨t * s, ht⟩).2
      change e a /ₒ s = e (t * a) /ₒ _
      rw [expS (e (t * a)) _ w, h3, OreLocalization.expand (e a) s _ ht']
      congr 1
      exact Subtype.ext (mul_assoc _ _ _))
  have hD : ∀ (a : A) (s : S), D0 (a /ₒ s) = d a /ₒ s := fun a s => rfl
  have hE : ∀ (a : A) (s : S), E0 (a /ₒ s) = e a /ₒ s := fun a s => rfl
  have hDadd : ∀ x y, D0 (x + y) = D0 x + D0 y := by
    intro x y
    obtain ⟨a, b, s, rfl, rfl⟩ := common x y
    rw [OreLocalization.add_oreDiv, hD, hD, hD, map_add, OreLocalization.add_oreDiv]
  have hEadd : ∀ x y, E0 (x + y) = E0 x + E0 y := by
    intro x y
    obtain ⟨a, b, s, rfl, rfl⟩ := common x y
    rw [OreLocalization.add_oreDiv, hE, hE, hE, map_add, OreLocalization.add_oreDiv]
  have hEmul : ∀ x y, E0 (x * y) = E0 x * E0 y := by
    intro x y
    induction x using OreLocalization.ind with | _ a s =>
    induction y using OreLocalization.ind with | _ b t =>
    have h := OreLocalization.ore_eq a t
    have h' := congrArg e h
    rw [heS, map_mul, he _ t.2] at h'
    rw [OreLocalization.oreDiv_mul_char a b s t _ _ h, hE, hE, hE,
      OreLocalization.oreDiv_mul_char (e a) (e b) s t _ _ h', map_mul]
  have hE1 : E0 1 = 1 := by
    rw [OreLocalization.one_def, hE, map_one]
  refine ⟨AddMonoidHom.mk' D0 hDadd,
    RingHom.mk' ⟨⟨E0, hE1⟩, hEmul⟩ hEadd, hD, hE, ?_, ?_, ?_, ?_⟩
  · intro x
    change D0 (D0 x) = 0
    induction x using OreLocalization.ind with | _ a s =>
    rw [hD, hD, hdd, OreLocalization.zero_oreDiv]
  · intro x y
    change D0 (x * y) = D0 x * y + E0 x * D0 y
    induction x using OreLocalization.ind with | _ a s =>
    induction y using OreLocalization.ind with | _ b t =>
    have h := OreLocalization.ore_eq a t
    have h' := congrArg e h
    rw [heS, map_mul, he _ t.2] at h'
    have h2 := congrArg d h
    rw [hdS, hL, hd _ t.2, mul_zero, add_zero] at h2
    rw [OreLocalization.oreDiv_mul_char a b s t _ _ h, hD, hD, hD, hE,
      OreLocalization.oreDiv_mul_char (e a) (d b) s t _ _ h',
      OreLocalization.oreDiv_mul_char (d a) b s t _ _ h2, hL, OreLocalization.add_oreDiv]
  · intro x
    change D0 x = 0 ↔ _
    constructor
    · intro hx
      induction x using OreLocalization.ind with | _ a s =>
      rw [hD, divZero] at hx
      obtain ⟨u, hu⟩ := hx
      exact ⟨u * a, u * s, by rw [hdS, hu], expS _ _ _⟩
    · rintro ⟨z, s, hz, rfl⟩
      rw [hD, hz, OreLocalization.zero_oreDiv]
  · intro z s hz
    change (∃ w, D0 w = _) ↔ _
    constructor
    · rintro ⟨x, hx⟩
      induction x using OreLocalization.ind with | _ c t =>
      rw [hD, OreLocalization.oreDiv_eq_iff] at hx
      obtain ⟨u, v, h1, h2⟩ := hx
      have hv : v * (t : A) ∈ S := by rw [← h2]; exact (u * s).2
      obtain ⟨w, h3, h4⟩ := key d e hL he hd v t hv
      refine ⟨w * u, w * (v * c), (w * u * s).2, ?_⟩
      simp only [smul_eq_mul] at h1
      rw [hdS, hL, mul_add, ← mul_assoc (w : A) (d v), h3, ← mul_assoc (w : A) (e v), h4,
        zero_mul, zero_add, mul_assoc, mul_assoc]
      exact congrArg _ h1
    · rintro ⟨t, c, ht, h⟩
      refine ⟨c /ₒ ⟨t * s, ht⟩, ?_⟩
      rw [hD, ← h, OreLocalization.expand z s t ht, smul_eq_mul]
