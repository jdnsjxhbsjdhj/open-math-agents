import OMAStatements.S_mo_125321

open OMA.S_mo_125321

namespace OMA.P125321

open WittVector
open scoped Isocrystal

theorem part1 (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (a : (K(p, k))ˣ) :
    ∃ m : ℤ, Nonempty (StandardOneDimIsocrystal p k m ≃ᶠⁱ[p, k] Twisted p k a) :=
  isocrystal_classification p k (Twisted p k a) (Module.finrank_self K(p, k))

theorem part2 (p : ℕ) [Fact p.Prime] (x : K(p, ZMod p)) : φ(p, ZMod p) x = x := by
  have h : frobeniusEquiv p (ZMod p) = RingEquiv.refl _ :=
    RingEquiv.ext fun y => frobenius_zmodp p y
  show IsFractionRing.ringEquivOfRingEquiv (frobeniusEquiv p (ZMod p)) x = x
  rw [h, IsFractionRing.ringEquivOfRingEquiv_refl]
  rfl

def tk {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] {a : (K(p, k))ˣ} (x : Twisted p k a) :
    K(p, k) := x

def ofK {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] (a : (K(p, k))ˣ) (x : K(p, k)) :
    Twisted p k a := x

theorem part3 (p : ℕ) [Fact p.Prime] (a b : (K(p, ZMod p))ˣ) :
    Nonempty (Twisted p (ZMod p) a ≃ᶠⁱ[p, ZMod p] Twisted p (ZMod p) b) ↔ a = b := by
  constructor
  · rintro ⟨e⟩
    let u : Twisted p (ZMod p) a := ofK a 1
    have hu : u ≠ 0 := by
      change (1 : K(p, ZMod p)) ≠ 0
      exact one_ne_zero
    have hc0 : e.toLinearEquiv u ≠ 0 := (LinearEquiv.map_ne_zero_iff e.toLinearEquiv).2 hu
    have hc0' : tk (e.toLinearEquiv u) ≠ 0 := hc0
    have key : (b : K(p, ZMod p)) * φ(p, ZMod p) (tk (e.toLinearEquiv u)) =
        tk (e.toLinearEquiv (ofK a ((a : K(p, ZMod p)) * φ(p, ZMod p) (tk u)))) :=
      e.frob_equivariant u
    have hb : φ(p, ZMod p) (tk (e.toLinearEquiv u)) = tk (e.toLinearEquiv u) := part2 p _
    have ha : φ(p, ZMod p) (tk u) = tk u := part2 p _
    have h1 : (b : K(p, ZMod p)) * φ(p, ZMod p) (tk (e.toLinearEquiv u)) =
        (b : K(p, ZMod p)) * tk (e.toLinearEquiv u) := by rw [hb]
    have h3 : tk (e.toLinearEquiv (ofK a ((a : K(p, ZMod p)) * φ(p, ZMod p) (tk u)))) =
        tk (e.toLinearEquiv (ofK a ((a : K(p, ZMod p)) * tk u))) := by rw [ha]
    have h2 : e.toLinearEquiv ((a : K(p, ZMod p)) • u) =
        (a : K(p, ZMod p)) • e.toLinearEquiv u := e.toLinearEquiv.map_smul _ _
    have h2' : tk (e.toLinearEquiv (ofK a ((a : K(p, ZMod p)) * tk u))) =
        (a : K(p, ZMod p)) * tk (e.toLinearEquiv u) := congrArg tk h2
    have key' : (b : K(p, ZMod p)) * tk (e.toLinearEquiv u) =
        (a : K(p, ZMod p)) * tk (e.toLinearEquiv u) :=
      h1.symm.trans (key.trans (h3.trans h2'))
    exact Units.ext (mul_right_cancel₀ hc0' key').symm
  · rintro rfl
    exact ⟨{ toLinearEquiv := LinearEquiv.refl _ _, frob_equivariant := fun _ => rfl }⟩

end OMA.P125321

open OMA.P125321 in
theorem OMA.solution : type_of% @OMA.S_mo_125321.main :=
  fun p _ => ⟨part1 p, part2 p, part3 p⟩
