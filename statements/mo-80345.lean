import Mathlib

/-!
# A local seeded query for an infinite field of external DLA clusters

Source: https://mathoverflow.net/questions/80345
Credit: @asieke. The growth rule is a lattice version of diffusion-limited
aggregation (T. A. Witten and L. M. Sander, PRL 47, 1400–1403, 1981).
The question asks for infinitely many clusters accessible by position
and seed. We use finite clusters with independent growth, square launch
perimeters and a finite flight budget, relaunching unsuccessful walkers.
The particles stick at the first vacant nearest neighbor of the aggregate.
There is no reflecting wall. This is a procedural terrain model, with
no claim about the harmonic measure from infinity or about visual realism.

A seed supplies local integer streams, e.g. via coordinate hashing.
The first entry ranks nuclei with deterministic residue tie breaking.
Subsequent entries choose the landings. The count recurrence can be
tabulated by remaining flight length, current position and target,
without enumerating flights. A uniform integer below the ticket total
has exactly the landing distribution of a uniform perimeter launch
and independent uniform cardinal steps conditioned on success. The
count identity below includes multiplicities of unused step suffixes.
For deterministic seeds the query simply takes the integer modulo
that total. No statistical property of an arbitrary hash is assumed.

For every seed, even one with ties everywhere, the nuclei extend
arbitrarily far, the clusters are connected, have the specified size,
and are pairwise disjoint with no lattice edges between them. All
queries agree with the same infinite union. Each reads only the first
R+1 values of streams within max distance 3R+1 of the query.
-/

namespace OMA.S_mo_80345

abbrev Site := ℤ × ℤ
abbrev Dir := Bool × Bool
abbrev Seed := Site → ℕ → ℕ

abbrev near (r : ℕ) (x y : Site) : Prop :=
  |x.1 - y.1| ≤ (r:ℤ) ∧ |x.2 - y.2| ≤ (r:ℤ)

abbrev adjacent (x y : Site) : Prop := |x.1-y.1| + |x.2-y.2| = 1

def line (x : ℤ) (r : ℕ) := (List.range (2*r+1)).map (fun i : ℕ => x - (r:ℤ) + (i:ℤ))

def square (c : Site) (r : ℕ) := (line c.1 r) ×ˢ (line c.2 r)

def launch (c : Site) (R : ℕ) :=
  (square c (R+1)).toFinset.filter (fun z => ¬ near R c z)

def step (z : Site) (d : Dir) : Site :=
  if d.1 then (z.1 + if d.2 then 1 else -1, z.2)
  else (z.1, z.2 + if d.2 then 1 else -1)

abbrev touches (A : Finset Site) (p : Site) : Prop :=
  p ∉ A ∧ ∃ q ∈ A, adjacent q p

def flight (A : Finset Site) : (m : ℕ) → Site → (Fin m → Dir) → Option Site
  | 0, p, _ => if touches A p then some p else none
  | m+1, p, w => if touches A p then some p else
      flight A m (step p (w 0)) (fun i => w i.succ)

def ways (A : Finset Site) (q : Site) : ℕ → Site → ℕ
  | 0, p => if touches A p ∧ p = q then 1 else 0
  | m+1, p => if touches A p then (if p = q then 4^(m+1) else 0)
      else ∑ d : Dir, ways A q m (step p d)

def weight (c : Site) (R L : ℕ) (A : Finset Site) (q : Site) :=
  ∑ p ∈ launch c R, ways A q L p

def tickets (w : Site → ℕ) (l : List Site) := (l.map w).sum

def pick (w : Site → ℕ) : List Site → ℕ → Site
  | [], _ => (0,0)
  | q::l, k => if k < w q then q else pick w l (k - w q)

def deposit (c : Site) (R L : ℕ) (A : Finset Site) (k : ℕ) : Site :=
  let w := weight c R L A
  pick w (square c R) (k % tickets w (square c R))

def cluster (σ : Seed) (R L : ℕ) (c : Site) : ℕ → Finset Site
  | 0 => {c}
  | n+1 =>
    let A := cluster σ R L c n
    insert (deposit c R L A (σ c (n+1))) A

def color (R : ℕ) (x : ℤ) := (x % (2*(R:ℤ)+2)).toNat

def rank (σ : Seed) (R : ℕ) (x : Site) :=
  Nat.pair (σ x 0 % 65536) (Nat.pair (color R x.1) (color R x.2))

abbrev selected (σ : Seed) (R : ℕ) (c : Site) :=
  ∀ z ∈ (square c (2*R+1)).toFinset, z = c ∨ rank σ R c < rank σ R z

def query (σ : Seed) (R L : ℕ) (x : Site) : Bool :=
  decide (∃ c ∈ (square x R).toFinset, selected σ R c ∧ x ∈ cluster σ R L c R)

def connected (c : Site) (A : Finset Site) : Prop :=
  c ∈ A ∧ ∀ x ∈ A, Relation.ReflTransGen (fun p q => q ∈ A ∧ adjacent p q) c x

theorem main :
    ∀ (R L : ℕ), R+1 ≤ L →
      (∀ (c : Site) (A : Finset Site), c ∈ A →
        (∀ z ∈ A, ∀ y, adjacent z y → near R c y) →
        let N := tickets (weight c R L A) (square c R)
        0 < N ∧ ∀ q : Site,
          (∑ k ∈ Finset.range N, if deposit c R L A k = q then 1 else 0) =
            ∑ p ∈ launch c R, ∑ w : Fin L → Dir, if flight A L p w = some q then 1 else 0) ∧
      ∀ σ : Seed,
        (∀ M : ℤ, ∃ c : Site, M < c.1 ∧ selected σ R c) ∧
        (∀ c n, n ≤ R → (cluster σ R L c n).card = n+1 ∧
          connected c (cluster σ R L c n) ∧ ∀ z ∈ cluster σ R L c n, near n c z) ∧
        (∀ c d, selected σ R c → selected σ R d → c ≠ d →
          ∀ x ∈ cluster σ R L c R, ∀ y ∈ cluster σ R L d R,
            x ≠ y ∧ ¬adjacent x y) ∧
        (∀ x, query σ R L x = true ↔ ∃ c, selected σ R c ∧ x ∈ cluster σ R L c R) ∧
        (∀ (τ : Seed) (x : Site), (∀ y, near (3*R+1) x y → ∀ i ≤ R, σ y i = τ y i) →
          query σ R L x = query τ R L x) := by
  sorry

end OMA.S_mo_80345
