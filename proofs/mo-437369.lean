import OMAStatements.S_mo_437369
import Mathlib

namespace OMA_Helpers

noncomputable def ext {M : Type} [Monoid M] (φ : Nat.Primes → M) (n : ℕ) : M :=
  if h : n.Prime then φ ⟨n, h⟩ else 1

lemma ext_comm {M : Type} [Monoid M] (φ : Nat.Primes → M)
    (h : ∀ p q, φ p * φ q = φ q * φ p) (a b : ℕ) : Commute (ext φ a) (ext φ b) := by
  unfold ext
  split_ifs
  · exact h _ _
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

noncomputable def lift {M : Type} [Monoid M] (φ : Nat.Primes → M)
    (h : ∀ p q, φ p * φ q = φ q * φ p) : ℕ+ →* M where
  toFun n := (((n : ℕ).primeFactorsList).map (ext φ)).prod
  map_one' := by simp
  map_mul' a b := by
    rw [← List.prod_append, ← List.map_append]
    refine List.Perm.prod_eq' ?_ ?_
    · rw [PNat.mul_coe]
      exact (Nat.perm_primeFactorsList_mul a.ne_zero b.ne_zero).map _
    · rw [List.pairwise_map]
      exact List.pairwise_of_forall (fun x y => ext_comm φ h x y)

lemma lift_prime {M : Type} [Monoid M] (φ : Nat.Primes → M)
    (h : ∀ p q, φ p * φ q = φ q * φ p) (p : Nat.Primes) :
    lift φ h ⟨p.1, p.2.pos⟩ = φ p := by
  change ((Nat.primeFactorsList p.1).map (ext φ)).prod = φ p
  rw [Nat.primeFactorsList_prime p.2, List.map_singleton, List.prod_singleton]
  exact dif_pos p.2

lemma hom_ext {M : Type} [Monoid M] (F G : ℕ+ →* M)
    (h : ∀ p : Nat.Primes, F ⟨p.1, p.2.pos⟩ = G ⟨p.1, p.2.pos⟩) : F = G := by
  have key : ∀ n : ℕ, ∀ hn : 0 < n, F ⟨n, hn⟩ = G ⟨n, hn⟩ := by
    intro n
    induction n using induction_on_primes with
    | zero => intro hn; exact absurd hn (lt_irrefl _)
    | one => intro hn; exact (map_one F).trans (map_one G).symm
    | prime_mul p a hp ih =>
      intro hn
      have ha : 0 < a := Nat.pos_of_mul_pos_left hn
      exact (F.map_mul ⟨p, hp.pos⟩ ⟨a, ha⟩).trans
        ((congrArg₂ (· * ·) (h ⟨p, hp⟩) (ih ha)).trans (G.map_mul ⟨p, hp.pos⟩ ⟨a, ha⟩).symm)
  exact MonoidHom.ext fun n => key n.1 n.2

lemma hom_comm {M : Type} [Monoid M] (F : ℕ+ →* M) (a b : ℕ+) : F a * F b = F b * F a := by
  rw [← map_mul, ← map_mul, mul_comm]

noncomputable def equiv (M : Type) [Monoid M] :
    {φ : Nat.Primes → M // ∀ p q, φ p * φ q = φ q * φ p} ≃ (ℕ+ →* M) where
  toFun φ := lift φ.1 φ.2
  invFun F := ⟨fun p => F ⟨p.1, p.2.pos⟩, fun _ _ => hom_comm F _ _⟩
  left_inv φ := Subtype.ext (funext fun p => lift_prime φ.1 φ.2 p)
  right_inv F := hom_ext _ _ fun p => lift_prime _ _ p

lemma frob {R : Type} [CommRing R] (p : ℕ) (f : R →+* R)
    (hf : ∀ x : R, ∃ y : R, f x = x ^ p + (p : R) * y) (k : ℕ) (x : R) :
    ∃ y : R, (f ^ k) x = x ^ (p ^ k) + (p : R) * y := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨y, hy⟩ := hf (x ^ p ^ k)
    refine ⟨y + f w, ?_⟩
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, hw, map_add, map_mul, hy, map_natCast,
      pow_succ, pow_mul]
    ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_437369.main := by
  refine ⟨fun R _ => ⟨OMA_Helpers.equiv (R →+* R),
    fun φ p => OMA_Helpers.lift_prime φ.1 φ.2 p, ?_⟩, fun Φ n => Subsingleton.elim _ _⟩
  intro φ hφ p k x
  have hp : OMA_Helpers.equiv (R →+* R) φ ⟨p.1, p.2.pos⟩ = φ.1 p :=
    OMA_Helpers.lift_prime φ.1 φ.2 p
  have hk := (map_pow (OMA_Helpers.equiv (R →+* R) φ) ⟨p.1, p.2.pos⟩ k).trans
    (congrArg (· ^ k) hp)
  obtain ⟨y, hy⟩ := OMA_Helpers.frob p.1 (φ.1 p) (hφ p) k x
  exact ⟨y, (congrArg (fun g : R →+* R => g x) hk).trans hy⟩
