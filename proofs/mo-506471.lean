import OMAStatements.S_mo_506471
import Mathlib

open OMA.S_mo_506471

private lemma p_mul_deltaBinom {p i : ℕ} (hp : Nat.Prime p) (hi : i ∈ Finset.Ico 1 p) :
    (p : ℤ) * deltaBinom p i = (Nat.choose p i : ℤ) := by
  have h1 : 0 < i := (Finset.mem_Ico.mp hi).1
  have h2 : i < p := (Finset.mem_Ico.mp hi).2
  have hdvd : p ∣ Nat.choose p i := hp.dvd_choose_self h1.ne' h2
  unfold deltaBinom
  exact_mod_cast Nat.mul_div_cancel' hdvd

private lemma binomial_split {R : Type*} [CommRing R] {p : ℕ} (hp : Nat.Prime p) (x y : R) :
    (x + y) ^ p = x ^ p + y ^ p +
      (p : R) * ∑ i ∈ Finset.Ico 1 p, (deltaBinom p i : R) * x ^ i * y ^ (p - i) := by
  have hp_pos : 0 < p := hp.pos
  rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, mul_one]
  have hsplit :
      ∑ i ∈ Finset.range p, x ^ i * y ^ (p - i) * (Nat.choose p i : R) =
      y ^ p + ∑ i ∈ Finset.Ico 1 p, x ^ i * y ^ (p - i) * (Nat.choose p i : R) := by
    have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp_pos
    rw [← Finset.add_sum_erase _ _ h0]
    have herase : (Finset.range p).erase 0 = Finset.Ico 1 p := by
      ext i; simp [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
    rw [herase]
    simp
  rw [hsplit, Finset.mul_sum]
  have hterm :
      ∑ i ∈ Finset.Ico 1 p, x ^ i * y ^ (p - i) * (Nat.choose p i : R) =
      ∑ i ∈ Finset.Ico 1 p, (p : R) * ((deltaBinom p i : R) * x ^ i * y ^ (p - i)) := by
    apply Finset.sum_congr rfl; intro i hi
    have hch : (p : R) * (deltaBinom p i : R) = (Nat.choose p i : R) := by
      have hz := p_mul_deltaBinom hp hi
      have hc := congrArg (Int.cast (R := R)) hz
      simpa only [Int.cast_mul, Int.cast_natCast] using hc
    rw [← hch]; ring
  rw [hterm]; ring

private lemma htf_delta.{u} (R : Type u) [CommRing R] (p : ℕ) (hp : Nat.Prime p)
    (htf : ∀ r : R, (p : R) * r = 0 → r = 0)
    (φ : R →+* R) (hdiv : ∀ x : R, ∃ z : R, φ x - x ^ p = (p : R) * z) :
    ∃! δ : R → R, (∀ x : R, φ x = x ^ p + (p : R) * δ x) ∧ IsDeltaRing R p δ := by
  let δ : R → R := fun x => Classical.choose (hdiv x)
  have hφ : ∀ x : R, φ x = x ^ p + (p : R) * δ x := fun x =>
    eq_add_of_sub_eq' (Classical.choose_spec (hdiv x))
  have hδ_zero : δ 0 = 0 := by
    apply htf
    have := hφ 0
    rw [map_zero, zero_pow hp.ne_zero, zero_add] at this
    exact this.symm
  have hδ_one : δ 1 = 0 := by
    apply htf
    have := hφ 1
    rw [map_one, one_pow] at this
    linear_combination -this
  have hδ_mul : ∀ x y : R, δ (x * y) = x ^ p * δ y + y ^ p * δ x + (p : R) * δ x * δ y := by
    intro x y
    apply sub_eq_zero.mp; apply htf
    have h1 := hφ (x * y)
    rw [map_mul, hφ x, hφ y, mul_pow] at h1
    linear_combination -h1
  have hδ_add : ∀ x y : R,
      δ (x + y) = δ x + δ y -
        ∑ i ∈ Finset.Ico 1 p, (deltaBinom p i : R) * x ^ i * y ^ (p - i) := by
    intro x y
    apply sub_eq_zero.mp; apply htf
    have h1 := hφ (x + y)
    rw [map_add, hφ x, hφ y, binomial_split hp x y] at h1
    linear_combination -h1
  refine ⟨δ, ⟨hφ, ⟨hδ_zero, hδ_one, hδ_mul, hδ_add⟩⟩, ?_⟩
  rintro δ' ⟨hφ', _⟩
  funext x
  apply sub_eq_zero.mp; apply htf
  rw [mul_sub, add_left_cancel ((hφ' x).symm.trans (hφ x)), sub_self]

theorem OMA.solution : type_of% @OMA.S_mo_506471.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ p hp δ hδ
    let φ : R →+* R :=
      { toFun := fun x => x ^ p + (p : R) * δ x
        map_one' := by rw [one_pow, hδ.map_one, mul_zero, add_zero]
        map_mul' := fun x y => by rw [hδ.map_mul, mul_pow]; ring
        map_zero' := by rw [zero_pow hp.ne_zero, hδ.map_zero, mul_zero, add_zero]
        map_add' := fun x y => by rw [hδ.map_add, binomial_split hp x y]; ring }
    refine ⟨φ, fun _ => rfl, fun x => ?_⟩
    change x ^ p + (p : R) * δ x - x ^ p ∈ Ideal.span {(p : R)}
    rw [add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mpr ⟨δ x, rfl⟩
  · intro R _ p hp htf φ hdiv
    exact htf_delta R p hp htf φ hdiv
  · intro p hp
    have htf : ∀ r : ℤ, (p : ℤ) * r = 0 → r = 0 := fun r hr =>
      (mul_eq_zero.mp hr).resolve_left (by exact_mod_cast hp.ne_zero)
    have hdiv : ∀ n : ℤ, ∃ z : ℤ, n - n ^ p = (p : ℤ) * z := by
      intro n
      have hmod : ((n - n ^ p : ℤ) : ZMod p) = 0 := by
        haveI : Fact p.Prime := ⟨hp⟩
        push_cast
        rw [ZMod.pow_card, sub_self]
      have hdvd : (p : ℤ) ∣ n - n ^ p := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
      exact hdvd
    exact htf_delta ℤ p hp htf (RingHom.id ℤ) hdiv
  · intro R _ d
    constructor
    · intro hreg
      let f : R →ₗ[R] Ideal.span ({d} : Set R) :=
        { toFun := fun r => ⟨d * r, Ideal.mem_span_singleton.mpr ⟨r, rfl⟩⟩
          map_add' := fun a b => Subtype.ext (mul_add d a b)
          map_smul' := fun c a => Subtype.ext (by
            change d * (c * a) = c * (d * a); ring) }
      have hbij : Function.Bijective f := by
        constructor
        · intro a b hab
          have h := congrArg Subtype.val hab
          change d * a = d * b at h
          exact sub_eq_zero.mp (hreg (a - b) (by rw [mul_sub, h, sub_self]))
        · rintro ⟨x, hx⟩
          obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
          exact ⟨r, rfl⟩
      exact ⟨LinearEquiv.ofBijective f hbij, fun _ => rfl⟩
    · rintro ⟨e, he⟩ r hr
      apply e.injective
      apply Subtype.ext
      rw [he r, hr, map_zero]; rfl
