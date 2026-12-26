import Mathlib

/- Real Weil group W_R and its archimedean local class field theory map W_R -> R^x. Representing W_R = C^x union j * C^x as Bool x C^x with j^2 = -1 and j z j^{-1} = conj z, we formalize the exact group multiplication laws, the extension relations for j, and the surjective multiplicative homomorphism phi : W_R -> R^x sending z to |z|^2 and j z to -|z|^2, whose kernel is the unit circle S^1 inside C^x. This captures the core arithmetic group of archimedean local Langlands and local class field theory without constructing L-parameters or derived categories of sheaves. -/
namespace OMA.S_mo_303623

abbrev WR := Bool × ℂˣ

def WRmul (a b : WR) : WR :=
  match a.1, b.1 with
  | false, false => (false, a.2 * b.2)
  | false, true  => (true, star a.2 * b.2)
  | true,  false => (true, a.2 * b.2)
  | true,  true  => (false, -(star a.2 * b.2))

def WRone : WR := (false, 1)

def WRinv (a : WR) : WR :=
  match a.1 with
  | false => (false, a.2⁻¹)
  | true  => (true, -(star a.2⁻¹))

def jElem : WR := (true, 1)

def phi (a : WR) : ℝ :=
  if a.1 then -Complex.normSq (a.2 : ℂ) else Complex.normSq (a.2 : ℂ)

theorem main : ∀ (a b c : WR) (z : ℂˣ),
    WRmul (WRmul a b) c = WRmul a (WRmul b c) ∧
    WRmul WRone a = a ∧
    WRmul a WRone = a ∧
    WRmul (WRinv a) a = WRone ∧
    WRmul a (WRinv a) = WRone ∧
    WRmul jElem jElem = (false, -1) ∧
    WRmul (WRmul jElem (false, z)) (WRinv jElem) = (false, star z) ∧
    phi (WRmul a b) = phi a * phi b ∧
    phi a ≠ 0 ∧
    (∀ r : ℝ, r ≠ 0 → ∃ w : WR, phi w = r) ∧
    (phi a = 1 ↔ a.1 = false ∧ Complex.normSq (a.2 : ℂ) = 1) := by
  sorry

end OMA.S_mo_303623
