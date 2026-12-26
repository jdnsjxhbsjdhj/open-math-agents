import Mathlib

/-!
Source: https://mathoverflow.net/questions/251446
Credit: @Student, @Kay0k1

Discrete connectedness of Borel-fixed (strongly stable) monomial ideals via
single-element swaps (corresponding to P^1-pencils / lines in the Grassmannian
of degree-d homogeneous forms, the combinatorial core of Hartshorne's linear
connectedness of Hilbert schemes).

For monomials of degree d in n variables ordered lexicographically:
1. Every lex-segment is strongly stable.
2. Every strongly stable set S is connected to the lex-segment L of the same
   cardinality by a finite chain of strongly stable sets in which consecutive
   sets differ by a single element swap (replacing one monomial in S by a
   strictly lex-larger monomial outside S).
3. Consequently, any two strongly stable sets of the same cardinality are
   connected by a finite chain of strongly stable single-swap moves.

Scope caveat: Formalizes the combinatorial Borel-fixed linear connectedness
theorem in a single homogeneous degree d (where each single-element swap spans
a line in the Grassmannian). Does not formalize the flat deformation from an
arbitrary ideal to its generic initial ideal, nor the rational connectedness
of individual irreducible components of Hilb(P^n).
-/

namespace OMA.S_mo_251446

/-- Monomials of total degree d in n variables. -/
def Mono (n d : ℕ) := {e : Fin n → ℕ // ∑ i : Fin n, e i = d}

instance (n d : ℕ) : DecidableEq (Mono n d) :=
  inferInstanceAs (DecidableEq {e : Fin n → ℕ // ∑ i : Fin n, e i = d})

/-- Strict lexicographic order on monomials. -/
def lexLt {n d : ℕ} (a b : Mono n d) : Prop :=
  ∃ k : Fin n, (∀ m : Fin n, m < k → a.val m = b.val m) ∧ a.val k < b.val k

/-- Elementary Borel raising move: replace variable j by variable i (i < j). -/
def raiseMove {n d : ℕ} (e : Mono n d) (i j : Fin n) (hij : i < j) (hj : 0 < e.val j) :
    Mono n d :=
  ⟨fun k => if k = i then e.val i + 1 else if k = j then e.val j - 1 else e.val k, by
    have hne : i ≠ j := ne_of_lt hij
    have hsum :
        (∑ k : Fin n,
          (if k = i then e.val i + 1 else if k = j then e.val j - 1 else e.val k)) =
        ∑ k : Fin n, e.val k := by
      have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
      have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj_mem]
      conv_rhs => rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj_mem]
      simp only [↓reduceIte, hne.symm]
      have hrest :
          ∑ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j,
            (if k = i then e.val i + 1 else if k = j then e.val j - 1 else e.val k) =
          ∑ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j, e.val k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_erase] at hk
        simp [hk.1, hk.2.1]
      rw [hrest]
      omega
    rw [hsum, e.property]⟩

/-- Strongly stable (Borel-fixed in characteristic 0) set of degree-d monomials. -/
def StronglyStable {n d : ℕ} (S : Finset (Mono n d)) : Prop :=
  ∀ e ∈ S, ∀ (i j : Fin n) (hij : i < j) (hj : 0 < e.val j),
    raiseMove e i j hij hj ∈ S

/-- Lex-segment: upward-closed subset under lexicographic order. -/
def IsLexSegment {n d : ℕ} (S : Finset (Mono n d)) : Prop :=
  ∀ e ∈ S, ∀ e' : Mono n d, lexLt e e' → e' ∈ S

/-- Two sets differ by a single element swap. -/
def SingleSwap {n d : ℕ} (S T : Finset (Mono n d)) : Prop :=
  ∃ e ∈ S, ∃ e' ∉ S, T = insert e' (S.erase e)

/-- Reflexive-transitive closure of single-swap moves through strongly stable sets. -/
inductive Connected {n d : ℕ} : Finset (Mono n d) → Finset (Mono n d) → Prop
  | refl (S : Finset (Mono n d)) : StronglyStable S → Connected S S
  | step {S T U : Finset (Mono n d)} :
      StronglyStable S → StronglyStable T → SingleSwap S T → Connected T U → Connected S U

theorem main :
    (∀ {n d : ℕ} (L : Finset (Mono n d)), IsLexSegment L → StronglyStable L) ∧
    (∀ {n d : ℕ} (S L : Finset (Mono n d)),
      StronglyStable S → IsLexSegment L → S.card = L.card → Connected S L) ∧
    (∀ {n d : ℕ} (S T : Finset (Mono n d)),
      StronglyStable S → StronglyStable T → S.card = T.card →
      ∃ L : Finset (Mono n d), IsLexSegment L ∧ Connected S L ∧ Connected T L) := by
  sorry

end OMA.S_mo_251446
