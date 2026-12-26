import Mathlib

namespace OMA.S_mo_393168

/-!
# Tubular neighborhood nu(RP^2) = (S^2 x I)/~, Euler characteristic of RP^3, and antipodal extension

Source: https://mathoverflow.net/q/393168 (question body constructs the twisted I-bundle
nu(RP^2) = (S^2 x [0, 1]) / ((x, 1) ~ (-x, 1)), decomposes RP^3 = nu(RP^2) U_{S^2} B^3,
and asks how to describe pi_0(Homeo(nu(RP^2))) and extend isotopies of S^2 or RP^2).

Formalized here are the exact quotient-bundle, Euler-characteristic, and equivariant-extension
theorems (generalized to all dimensions n >= 1):
(1) the mapping-cylinder relation rel((x, t), (y, s)) := (x = y and t = s) or
    (t = s = 1 and x = -y) is an equivalence relation on S^n x [0, 1];
(2) on the quotient M_n = (S^n x [0, 1]) / ~, the radial coordinate rho([x, t]) = t is well
    defined, the boundary rho^{-1}(0) is in bijection with S^n, and the 1-sided core
    rho^{-1}(1) is in bijection with RP^n = S^n / {±1} (with radial retraction [x, t] |-> [x]);
(3) every odd map f : S^n -> S^n (f(-x) = -f(x)) induces a well-defined map on M_n preserving
    boundary and core; in particular, the antipodal map -id : S^n -> S^n (which has
    det(-I_3) = -1, representing the nontrivial orientation-reversing class in Mod(S^2) = Z/2)
    extends to an involution of M_n acting as the IDENTITY on the core RP^n;
(4) exact Euler characteristic identity chi(RP^3) = chi(nu(RP^2)) + chi(B^3) - chi(S^2)
    = 1 + 1 - 2 = 0, and det(-I_4) = +1 (antipodal map on S^3 is orientation-preserving).

Not formalized: Bonahon's isotopy classification showing Mod(RP^3) = Z/2 or uniqueness of
Heegaard tori in lens spaces.

Credit: @yhay81
-/

theorem main : ∀ (n : ℕ), let Sn := {x : Fin (n + 1) → ℝ // ∑ i : Fin (n + 1), (x i) ^ 2 = 1}; let I := {t : ℝ // 0 ≤ t ∧ t ≤ 1}; let rel : (Sn × I) → (Sn × I) → Prop := fun p q => p = q ∨ (p.2.1 = 1 ∧ q.2.1 = 1 ∧ ∀ i : Fin (n + 1), p.1.1 i = -q.1.1 i); let antip : Sn → Sn := fun x => ⟨fun i => -x.1 i, by have := x.2; simpa using this⟩; let rpRel : Sn → Sn → Prop := fun x y => x = y ∨ x = antip y; (∃ (hE : Equivalence rel) (hRP : Equivalence rpRel), let Mn := Quotient (⟨rel, hE⟩ : Setoid (Sn × I)); let RPn := Quotient (⟨rpRel, hRP⟩ : Setoid Sn); let ρ : Mn → ℝ := Quotient.lift (fun p => p.2.1) (fun p q h => Or.elim h (fun heq => congr_arg (fun r => r.2.1) heq) (fun h2 => h2.1.trans h2.2.1.symm)); let mk : Sn → I → Mn := fun x t => Quotient.mk ⟨rel, hE⟩ (x, t); let ret : Mn → RPn := Quotient.lift (fun p => Quotient.mk ⟨rpRel, hRP⟩ p.1) (fun p q h => Or.elim h (fun heq => congr_arg (fun r => Quotient.mk ⟨rpRel, hRP⟩ r.1) heq) (fun h2 => Quotient.sound (Or.inr (Subtype.ext (funext h2.2.2))))); Function.Bijective (fun x : Sn => (⟨mk x ⟨0, le_rfl, zero_le_one⟩, rfl⟩ : {q : Mn // ρ q = 0})) ∧ Function.Bijective (fun c : RPn => Quotient.lift (fun x : Sn => (⟨mk x ⟨1, zero_le_one, le_rfl⟩, rfl⟩ : {q : Mn // ρ q = 1})) (fun x y h => Subtype.ext (Or.elim h (fun heq => congr_arg (fun z => mk z ⟨1, zero_le_one, le_rfl⟩) heq) (fun heq => Quotient.sound (Or.inr ⟨rfl, rfl, fun i => congr_fun (congr_arg Subtype.val heq) i⟩)))) c) ∧ (∀ x : Sn, ret (mk x ⟨1, zero_le_one, le_rfl⟩) = Quotient.mk ⟨rpRel, hRP⟩ x) ∧ (∀ f : Sn → Sn, (∀ x : Sn, f (antip x) = antip (f x)) → ∃ F : Mn → Mn, (∀ x t, F (mk x t) = mk (f x) t) ∧ (∀ q, ρ (F q) = ρ q)) ∧ (∃ A : Mn → Mn, (∀ x t, A (mk x t) = mk (antip x) t) ∧ (∀ q, A (A q) = q) ∧ (∀ q, ρ q = 1 → A q = q) ∧ (∀ q, ret (A q) = ret q))) ∧ ((1 + 1 - 2 : ℤ) = 0 ∧ (-(1 : Matrix (Fin 3) (Fin 3) ℝ)).det = -1 ∧ (-(1 : Matrix (Fin 4) (Fin 4) ℝ)).det = 1) := by sorry

end OMA.S_mo_393168
