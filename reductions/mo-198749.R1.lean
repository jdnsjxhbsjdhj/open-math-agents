import OMAStatements.S_mo_198749
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Jordan prime-cycle reduction for alternating quotients of (2,3,7;10)

Reduces the existence of a generating (2,3,7;10) pair in some `alternatingGroup (Fin n)` (`n ≥ 5`)
to two independent statements:
- `H1`: Jordan's prime `p`-cycle theorem (every primitive subgroup of `Equiv.Perm (Fin n)`
  containing a `p`-cycle with `p` prime and `p + 3 ≤ n` contains `alternatingGroup (Fin n)`).
- `H2`: Existence of a primitive `(2,3,7;10)` permutation pair `a, b : Equiv.Perm (Fin n)`
  whose generated subgroup contains a prime `p`-cycle with `p + 3 ≤ n`.

The reduction also proves that every `(2,3,7)` pair in `Equiv.Perm (Fin n)` automatically lies in
`alternatingGroup (Fin n)`, and lifts the subgroup inclusion to equality in `alternatingGroup (Fin n)`.
-/

namespace OMA.R_mo_198749_R1

def H1 : Prop :=
  ∀ (n p : ℕ), 5 ≤ n → Nat.Prime p → p + 3 ≤ n →
    ∀ (G : Subgroup (Equiv.Perm (Fin n))),
      MulAction.IsPreprimitive G (Fin n) →
      (∃ g ∈ G, g.IsCycle ∧ g.support.card = p) →
      alternatingGroup (Fin n) ≤ G

def H2 : Prop :=
  ∃ (n p : ℕ), 5 ≤ n ∧ Nat.Prime p ∧ p + 3 ≤ n ∧
    ∃ a b : Equiv.Perm (Fin n),
      a ^ 2 = 1 ∧ b ^ 3 = 1 ∧ (a * b) ^ 7 = 1 ∧
      (a⁻¹ * b⁻¹ * a * b) ^ 10 = 1 ∧
      MulAction.IsPreprimitive (Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin n)))) (Fin n) ∧
      ∃ g ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin n))),
        g.IsCycle ∧ g.support.card = p

private lemma units_int_eq_one_of_odd_pow {u : ℤˣ} {k : ℕ} (hk : Odd k) (hu : u ^ k = 1) :
    u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rfl
  · rw [hk.neg_one_pow] at hu
    exact absurd hu (by decide)

private lemma mem_alternating_of_two_three_seven {n : ℕ} {a b : Equiv.Perm (Fin n)}
    (hb3 : b ^ 3 = 1) (hab7 : (a * b) ^ 7 = 1) :
    a ∈ alternatingGroup (Fin n) ∧ b ∈ alternatingGroup (Fin n) := by
  have hsb : Equiv.Perm.sign b = 1 := by
    apply units_int_eq_one_of_odd_pow (by decide : Odd 3)
    rw [← map_pow, hb3, map_one]
  have hsa : Equiv.Perm.sign a = 1 := by
    apply units_int_eq_one_of_odd_pow (by decide : Odd 7)
    have h7 : Equiv.Perm.sign ((a * b) ^ 7) = 1 := by rw [hab7, map_one]
    rw [map_pow, map_mul, hsb, mul_one] at h7
    exact h7
  exact ⟨Equiv.Perm.mem_alternatingGroup.mpr hsa, Equiv.Perm.mem_alternatingGroup.mpr hsb⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_198749.main := by
  intro hJordan hWit
  rcases hWit with ⟨n, p, hn, hp, hpn, a, b, ha2, hb3, hab7, hcomm, hprim, g, hg, hgc, hgp⟩
  have ⟨ha_alt, hb_alt⟩ := mem_alternating_of_two_three_seven hb3 hab7
  have h_le : alternatingGroup (Fin n) ≤ Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin n))) :=
    hJordan n p hn hp hpn _ hprim ⟨g, hg, hgc, hgp⟩
  let a' : alternatingGroup (Fin n) := ⟨a, ha_alt⟩
  let b' : alternatingGroup (Fin n) := ⟨b, hb_alt⟩
  refine ⟨n, hn, a', b', ?_, ?_, ?_, ?_, ?_⟩
  · exact Subtype.ext (by simpa [a'] using ha2)
  · exact Subtype.ext (by simpa [b'] using hb3)
  · exact Subtype.ext (by simpa [a', b'] using hab7)
  · exact Subtype.ext (by simpa [a', b'] using hcomm)
  · rw [eq_top_iff]
    intro x _
    have hxG : (x : Equiv.Perm (Fin n)) ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin n))) :=
      h_le x.property
    have hmap :
        (Subgroup.closure ({a', b'} : Set (alternatingGroup (Fin n)))).map
          (alternatingGroup (Fin n)).subtype =
        Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin n))) := by
      rw [MonoidHom.map_closure]
      congr 1
      ext z
      simp [a', b', eq_comm]
    rw [← hmap] at hxG
    rcases hxG with ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    rwa [← this]

end OMA.R_mo_198749_R1
