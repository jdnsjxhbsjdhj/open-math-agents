import OMAStatements.S_mo_312643

/-!
# GL_n(O) is the full stabilizer of the standard lattice

Source: https://mathoverflow.net/questions/312643
Credit: @Kay0k1

Model case G = GL_n of the post. For the subgroup sense of parahoric, the content is that
G(R) inside G(K) is the full stabilizer of a (hyperspecial) vertex of the building, which for
GL_n is the homothety class of the standard lattice R^n. Proved for any subring O of a field
K (in particular a Henselian discrete valuation ring in its fraction field) and any
invertible matrix g with inverse h: g maps O^n bijectively onto itself (v has entries in O
if and only if g v does) if and only if all entries of g and of h lie in O; and in that case
det g and det h lie in O with det g * det h = 1, so det g is a unit of O. Scope and caveat
(partial fit): GL_n only and the lattice stabilizer description only. Bruhat-Tits buildings,
connectedness of the stabilizer group scheme, general reductive G and the group scheme sense
of parahoric are not formalized.
-/

open OMA.S_mo_312643

theorem OMA.solution : type_of% @OMA.S_mo_312643.main := by
  intro K _ O n g h hgh hhg
  have mem : ∀ (m : Matrix (Fin n) (Fin n) K), (∀ i j, m i j ∈ O) →
      ∀ v : Fin n → K, (∀ i, v i ∈ O) → ∀ i, (m.mulVec v) i ∈ O := by
    intro m hm v hv i
    simp only [Matrix.mulVec, dotProduct]
    exact Subring.sum_mem _ (fun j _ => O.mul_mem (hm i j) (hv j))
  have detmem : ∀ m : Matrix (Fin n) (Fin n) K, (∀ i j, m i j ∈ O) → m.det ∈ O := by
    intro m hm
    rw [Matrix.det_apply]
    exact Subring.sum_mem _ (fun σ _ => by
      have hp : (∏ i, m (σ i) i) ∈ O := Subring.prod_mem _ (fun i _ => hm _ _)
      rw [Units.smul_def]
      exact zsmul_mem hp _)
  have col : ∀ (m : Matrix (Fin n) (Fin n) K) (j : Fin n),
      m.mulVec (Pi.single j 1) = fun i => m i j := by
    intro m j
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have ej : ∀ j : Fin n, ∀ i, (Pi.single j (1 : K) : Fin n → K) i ∈ O := by
    intro j i
    rw [Pi.single_apply]
    split_ifs
    exacts [O.one_mem, O.zero_mem]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro H
    constructor
    · intro i j
      have h1 := (H (Pi.single j 1)).mp (ej j) i
      rwa [col] at h1
    · intro i j
      have h1 : g.mulVec (fun i => h i j) = Pi.single j 1 := by
        rw [← col h j, Matrix.mulVec_mulVec, hgh, Matrix.one_mulVec]
      exact (H (fun i => h i j)).mpr (by rw [h1]; exact ej j) i
  · rintro ⟨hgO, hhO⟩ v
    constructor
    · exact mem g hgO v
    · intro hv
      have h1 : v = h.mulVec (g.mulVec v) := by
        rw [Matrix.mulVec_mulVec, hhg, Matrix.one_mulVec]
      rw [h1]
      exact mem h hhO _ hv
  · intro hgO hhO
    exact ⟨detmem g hgO, detmem h hhO, by rw [← Matrix.det_mul, hgh, Matrix.det_one]⟩
