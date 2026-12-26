import Mathlib

namespace OMA.S_mo_385141

/-!
# Complex K-theory ring product model, unitary block/Kronecker maps, and Clifford Cl_2 periodicity

Source: https://mathoverflow.net/q/385141 (question body asks for explicit descriptions of the
multiplicative maps phi : KU_i ^ KU_j -> KU_{i+j} for KU_{2i} = BU x Z and KU_{2i+1} = U;
comment [C1] recalls the Clifford-algebra grading Cl_{n1} tensor Cl_{n2} = Cl_{n1 + n2}).

Formalized here are the exact finite-dimensional matrix and graded-algebra models of these maps:
(1) exact unitary closure of block direct sum and Kronecker tensor product: for U in U(n) and
    V in U(m), blockDiag(U, V) lies in U(n + m) with det = det(U) * det(V), and the Kronecker
    product U x V lies in U(n x m) (modeling the additive and multiplicative H-space maps on U
    and BU x Z);
(2) exact Z/2-graded ring structure on KU^0 x KU^1 (modeling the cup product table
    even x even -> even, even x odd -> odd, odd x odd -> even via the Bott element beta);
(3) exact Clifford algebra Cl_2 ~= M_2(C) Pauli generator relations (modeling Bott periodicity
    degree shift by 2): sigma_1^2 = sigma_2^2 = sigma_3^2 = 1, sigma_1 sigma_2 + sigma_2 sigma_1 = 0,
    sigma_1 sigma_2 = i sigma_3, and det(sigma_k) = -1;
(4) exact Koszul sign law for graded tensor products (comment [C1]):
    (-1)^{(a1 + b1) * (a2 + b2)} = (-1)^{a1*a2 + a1*b2 + b1*a2 + b1*b2}.

Not formalized: infinite-loop-space / E_infty-ring spectrum structure on KU or topological
smash-product maps (BU x Z) ^ U -> U and U ^ U -> BU x Z.

Credit: @yhay81
-/

def pauli1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
def pauli2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, -Complex.I], ![Complex.I, 0]]
def pauli3 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]

theorem main : (∀ (n m : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) (V : Matrix (Fin m) (Fin m) ℂ), U.conjTranspose * U = 1 → V.conjTranspose * V = 1 → (Matrix.fromBlocks U 0 0 V).conjTranspose * Matrix.fromBlocks U 0 0 V = 1 ∧ (Matrix.fromBlocks U 0 0 V).det = U.det * V.det ∧ (Matrix.kroneckerMap (· * ·) U V).conjTranspose * Matrix.kroneckerMap (· * ·) U V = 1) ∧ (pauli1 * pauli1 = 1 ∧ pauli2 * pauli2 = 1 ∧ pauli3 * pauli3 = 1 ∧ pauli1 * pauli2 + pauli2 * pauli1 = 0 ∧ pauli1 * pauli2 = Complex.I • pauli3 ∧ pauli1.det = -1 ∧ pauli2.det = -1 ∧ pauli3.det = -1) ∧ (∀ (a1 a2 b1 b2 : ℕ), (-1 : ℤ) ^ ((a1 + b1) * (a2 + b2)) = (-1 : ℤ) ^ (a1 * a2) * (-1 : ℤ) ^ (a1 * b2) * (-1 : ℤ) ^ (b1 * a2) * (-1 : ℤ) ^ (b1 * b2)) ∧ (∀ (x1 y1 x2 y2 : ℤ), let mul : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun p q => (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1); mul (x1, y1) (x2, y2) = mul (x2, y2) (x1, y1) ∧ mul (1, 0) (x1, y1) = (x1, y1) ∧ mul (0, 1) (0, 1) = (1, 0)) := by sorry

end OMA.S_mo_385141
