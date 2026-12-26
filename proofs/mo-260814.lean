import OMAStatements.S_mo_260814

open OMA.S_mo_260814

theorem OMA.solution : type_of% @OMA.S_mo_260814.main := by
  intro p hp k field char perfect alg nz
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  constructor
  · have : NeZero ((5:ℕ) : k) := ⟨by simpa using (NeZero.ne (5 : k))⟩
    obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k 5
    refine ⟨ζ,hζ,?_⟩
    rintro x ⟨nx,eq⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nx
    change x i ≠ 0 at hi
    refine ⟨⟨i,mul_ne_zero (NeZero.ne _) (pow_ne_zero _ hi)⟩,?_⟩
    intro a ha lt
    have cop : a.Coprime 5 := by
      have h : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
      rcases h with rfl | rfl | rfl | rfl <;> decide
    have h := hζ.pow_of_coprime a cop
    constructor
    · refine Eq.trans (Finset.sum_congr rfl ?_) eq
      intro j _
      rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, h.pow_eq_one, one_pow, one_mul]
    · rintro ⟨c,hc⟩
      have z (j : Fin 5) (ne : j ≠ i) : x j = 0 := by
        by_contra hn
        have heq := (mul_right_cancel₀ hn (hc j)).trans (mul_right_cancel₀ hi (hc i)).symm
        exact ne (Fin.ext (h.pow_inj j.isLt i.isLt heq))
      rw [Finset.sum_eq_single i (fun j _ ne => by rw [z j ne, zero_pow (by decide)])
        (fun hn => False.elim (hn (Finset.mem_univ _)))] at eq
      exact pow_ne_zero _ hi eq
  · intro U V gu mu gv mv vzero pull tr C gc mc δ E ge red β trace crys e1 e2
    have dR (u : U) : u = 0 := by
      have h := trace u
      rw [Subsingleton.elim (pull u) 0, map_zero] at h
      exact (smul_eq_zero.mp h.symm).resolve_left (NeZero.ne _)
    have pfree (x : C) (h : (p : WittVector p k) • x = 0) : x = 0 := by
      obtain ⟨u,rfl⟩ := (crys x).mp h
      rw [dR u, map_zero]
    constructor
    · intro r hr x hx
      obtain ⟨n,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr
        (WittVector.irreducible p)
      rw [mul_smul, u.isUnit.smul_eq_zero] at hx
      clear hr
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        rw [pow_succ', mul_smul] at hx
        exact ih (pfree _ hx)
    · let id5 := AddMonoidHom.id (ZMod 5)
      refine ⟨β id5, ?_, (e2 _).mpr ⟨id5,rfl⟩⟩
      intro zero
      obtain ⟨f,hf⟩ := (e1 id5).mp zero
      have fz : f = 0 := by
        ext z
        have hz : (5:ℕ) • z = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        have h := congrArg f hz
        rw [map_nsmul, map_zero, nsmul_eq_mul] at h
        exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (by decide))
      rw [fz, map_zero] at hf
      exact zero_ne_one (congrArg (fun g : ZMod 5 →+ ZMod 5 => g 1) hf)
