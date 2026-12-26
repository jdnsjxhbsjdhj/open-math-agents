import Mathlib

namespace OMA.S_mo_356653

/-!
# Thom-Mather abstract stratified cone bundle c(L_X, pi_X) and radial flow

Source: https://mathoverflow.net/q/356653 (question body recalls Mather's tubular neighborhood
theorem T_X ~= U x c(L_X, pi_X) for a stratum X of a Thom-Mather abstract stratified set,
where c(L_X, pi_X) = (L_X x [0, infinity)) / ~ with (a, t) ~ (b, s) iff (a = b and t = s) or
(t = s = 0 and pi_X(a) = pi_X(b)), together with control data (pi_X, rho_X) and the flow of
a controlled vector field).

Formalized here are the exact set-theoretic, control-data, and dynamical foundations of the
mapping-cylinder cone c(L, pi) for any projection pi : L -> X:
(1) the cone relation rel(p, q) := (p = q) or (p.2 = 0 and q.2 = 0 and pi p.1 = pi q.1)
    is an equivalence relation on L x [0, infinity);
(2) both control maps pi_c([a, t]) = pi(a) and rho_c([a, t]) = t are well-defined on the
    quotient c(L, pi), the link rho_c^{-1}(1) is in bijection with L, and the vertex locus
    rho_c^{-1}(0) is in bijection with range(pi) via pi_c;
(3) the positive radial scaling action lambda * [a, t] = [a, lambda * t] (for lambda > 0)
    is well-defined on c(L, pi), preserves pi_c, scales rho_c linearly by lambda, and fixes
    every point of the vertex stratum rho_c = 0;
(4) the controlled radial flow Phi(s, [a, t]) = [a, exp(s) * t] is a 1-parameter group
    action (Phi(0) = id, Phi(s_1 + s_2) = Phi(s_1) o Phi(s_2)) preserving pi_c, fixing the
    vertex stratum, and mapping the link L bijectively onto each level set rho_c^{-1}(exp(s)).

Not formalized: the topological continuity/smoothness regularity of Mather's isomorphism h
across strata in Lemma 10.2 (the open-ended regularity question posed in the thread).

Credit: @yhay81
-/

theorem main : ∀ (L X : Type) (π : L → X), let R := {t : ℝ // 0 ≤ t}; let rel : (L × R) → (L × R) → Prop := fun p q => p = q ∨ (p.2.1 = 0 ∧ q.2.1 = 0 ∧ π p.1 = π q.1); ∃ (hE : Equivalence rel), let C := Quotient (⟨rel, hE⟩ : Setoid (L × R)); let πc : C → X := Quotient.lift (fun p => π p.1) (fun p q h => Or.elim h (fun heq => congr_arg (fun r => π r.1) heq) (fun h2 => h2.2.2)); let ρc : C → R := Quotient.lift (fun p => p.2) (fun p q h => Or.elim h (fun heq => congr_arg Prod.snd heq) (fun h2 => Subtype.ext (h2.1.trans h2.2.1.symm))); let mk : L → R → C := fun a t => Quotient.mk ⟨rel, hE⟩ (a, t); (Function.Bijective (fun a : L => (⟨mk a ⟨1, zero_le_one⟩, rfl⟩ : {q : C // (ρc q).1 = 1}))) ∧ (Function.Bijective (fun q : {q : C // (ρc q).1 = 0} => (⟨πc q.1, by rcases q with ⟨q, hq⟩; refine Quotient.inductionOn q (fun p hp => ⟨p.1, rfl⟩) hq⟩ : {x : X // x ∈ Set.range π}))) ∧ (∀ (lam : ℝ) (hlam : 0 ≤ lam), ∃ sc : C → C, (∀ a t, sc (mk a t) = mk a ⟨lam * t.1, mul_nonneg hlam t.2⟩) ∧ (∀ q, πc (sc q) = πc q) ∧ (∀ q, (ρc (sc q)).1 = lam * (ρc q).1) ∧ (∀ q, (ρc q).1 = 0 → sc q = q)) ∧ (let φ : ℝ → C → C := fun s => Quotient.map (fun p => (p.1, (⟨Real.exp s * p.2.1, mul_nonneg (Real.exp_pos s).le p.2.2⟩ : R))) (fun p q h => Or.elim h (fun heq => Or.inl (congr_arg (fun r => (r.1, (⟨Real.exp s * r.2.1, mul_nonneg (Real.exp_pos s).le r.2.2⟩ : R))) heq)) (fun h2 => Or.inr ⟨by simp [h2.1], by simp [h2.2.1], h2.2.2⟩)); (∀ s a t, φ s (mk a t) = mk a ⟨Real.exp s * t.1, mul_nonneg (Real.exp_pos s).le t.2⟩) ∧ (∀ q, φ 0 q = q) ∧ (∀ s₁ s₂ q, φ (s₁ + s₂) q = φ s₁ (φ s₂ q)) ∧ (∀ s q, πc (φ s q) = πc q) ∧ (∀ s q, (ρc q).1 = 0 → φ s q = q) ∧ (∀ s : ℝ, Function.Bijective (fun a : L => (⟨φ s (mk a ⟨1, zero_le_one⟩), mul_one (Real.exp s)⟩ : {q : C // (ρc q).1 = Real.exp s})))) := by sorry

end OMA.S_mo_356653
