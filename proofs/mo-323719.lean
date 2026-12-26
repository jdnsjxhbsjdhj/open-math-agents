import OMAStatements.S_mo_323719
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_323719

namespace OMA.P_mo_323719

def atVertex {n : ℕ} (i : Fin (n+1)) : Fin 1 →o Fin (n+1) :=
  ⟨fun _ => i, fun _ _ _ => le_rfl⟩

def mix {V W : Type} (f g : V → W) {n : ℕ} (x : Fin (n+1) → V)
    (t : Fin (n+1) →o Fin 2) (i : Fin (n+1)) : W :=
  if t i = 0 then f (x i) else g (x i)

lemma mix_zero {V W : Type} (f g : V → W) {n : ℕ} (x : Fin (n+1) → V) :
    mix f g x (constZero n) = f ∘ x := by
  funext i
  exact if_pos rfl

lemma mix_one {V W : Type} (f g : V → W) {n : ℕ} (x : Fin (n+1) → V) :
    mix f g x (constOne n) = g ∘ x := by
  funext i
  exact if_neg (show (1 : Fin 2) ≠ 0 by decide)

lemma image_mix {V W : Type} [DecidableEq V] [DecidableEq W] (f g : V → W)
    {n : ℕ} (x : Fin (n+1) → V) (t : Fin (n+1) →o Fin 2) :
    Finset.univ.image (mix f g x t) ⊆
      (Finset.univ.image x).image f ∪ (Finset.univ.image x).image g := by
  intro w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
  have hi : x i ∈ Finset.univ.image x := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  unfold mix
  split_ifs
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hi, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hi, rfl⟩)

lemma image_nonempty {W : Type} [DecidableEq W] {n : ℕ} (x : Fin (n+1) → W) :
    (Finset.univ.image x).Nonempty :=
  ⟨x 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

lemma bridge {V W : Type} [DecidableEq V] [DecidableEq W]
    {K : SimplicialComplex V} {L : SimplicialComplex W} (f g : SimplicialMap K L) :
    AreContiguous f g ↔ ElemSimplicialHomotopy (symSSetMap f) (symSSetMap g) := by
  constructor
  · intro h
    refine ⟨⟨fun n p => ⟨mix f.toFun g.toFun p.1.val p.2,
      L.down_closed (h _ p.1.property) (image_mix ..) (image_nonempty _)⟩,
      fun _ _ => Subtype.ext rfl⟩, ?_, ?_⟩
    · intro n x; exact Subtype.ext (mix_zero f.toFun g.toFun x.val)
    · intro n x; exact Subtype.ext (mix_one f.toFun g.toFun x.val)
  · rintro ⟨H, h0, h1⟩ s hs
    obtain ⟨n, hn⟩ : ∃ n, s.card = n+1 :=
      ⟨s.card-1, by have := Finset.card_pos.mpr (K.nonempty_of_mem hs); omega⟩
    let e := (Finset.equivFinOfCardEq hn).symm
    let x (i : Fin (n+n+1+1)) : V := (e ⟨i.val % (n+1), Nat.mod_lt _ (by omega)⟩).val
    let t : Fin (n+n+1+1) →o Fin 2 :=
      ⟨fun i => if i.val < n+1 then 0 else 1, by
        intro i j hij
        change i.val ≤ j.val at hij
        dsimp only
        split_ifs <;> first | decide | omega⟩
    have hx : Finset.univ.image x ⊆ s := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact (e _).property
    let z : (symSSet K).obj (n+n+1) := ⟨x, K.down_closed hs hx (image_nonempty _)⟩
    let y := H.app _ (z, t)
    have hy (i : Fin (n+n+1+1)) : y.val i = mix f.toFun g.toFun x t i := by
      have h := H.naturality (atVertex i) (z, t)
      by_cases hi : t i = 0
      · have he : (t.comp (atVertex i)) = constZero 0 := OrderHom.ext _ _ (funext fun _ => hi)
        change H.app 0 ((symSSet K).map (atVertex i) z, t.comp (atVertex i)) = _ at h
        rw [he, h0] at h
        have hh := congrArg (fun q => q.val 0) h
        change f.toFun (x i) = y.val i at hh
        simpa [mix, hi] using hh.symm
      · have hi' : t i = 1 := by have hz := (t i).isLt; apply Fin.ext; omega
        have he : (t.comp (atVertex i)) = constOne 0 := OrderHom.ext _ _ (funext fun _ => hi')
        change H.app 0 ((symSSet K).map (atVertex i) z, t.comp (atVertex i)) = _ at h
        rw [he, h1] at h
        have hh := congrArg (fun q => q.val 0) h
        change g.toFun (x i) = y.val i at hh
        simpa [mix, hi] using hh.symm
    refine L.down_closed y.property ?_ ?_
    · intro w hw
      rcases Finset.mem_union.mp hw with hw | hw <;>
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      · let j := e.symm ⟨v, hv⟩
        let i : Fin (n+n+1+1) := ⟨j.val, by have := j.isLt; omega⟩
        have hj : j.val < n+1 := j.isLt
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
        rw [hy]
        have ht : t i = 0 := by change (if j.val < n+1 then 0 else 1) = (0 : Fin 2); rw [if_pos hj]
        simp [mix, ht, x, i, Nat.mod_eq_of_lt hj, j]
      · let j := e.symm ⟨v, hv⟩
        let i : Fin (n+n+1+1) := ⟨j.val+(n+1), by have := j.isLt; omega⟩
        have hj : j.val < n+1 := j.isLt
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
        rw [hy]
        have ht : t i ≠ 0 := by
          change (if j.val+(n+1) < n+1 then 0 else 1) ≠ (0 : Fin 2)
          rw [if_neg (by omega)]
          decide
        simp [mix, ht, x, i, Nat.add_mod_right, Nat.mod_eq_of_lt hj, j]
    · obtain ⟨v, hv⟩ := K.nonempty_of_mem hs
      exact ⟨f.toFun v, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)⟩

def ordMix {V W : Type} [LinearOrder V] [LinearOrder W] (f g : V → W)
    (hf : Monotone f) (hg : Monotone g) (hle : ∀ v, f v ≤ g v) {n : ℕ}
    (x : Fin (n+1) →o V) (t : Fin (n+1) →o Fin 2) : Fin (n+1) →o W :=
  ⟨mix f g x t, by
    intro i j hij
    have h := t.monotone hij
    have hx := x.monotone hij
    unfold mix
    split_ifs with hi hj hj
    · exact hf hx
    · exact (hf hx).trans (hle _)
    · exact (hi (le_antisymm (hj ▸ h) (Fin.zero_le _))).elim
    · exact hg hx⟩

lemma ordBridge {V W : Type} [LinearOrder V] [LinearOrder W]
    {K : SimplicialComplex V} {L : SimplicialComplex W} (f g : SimplicialMap K L)
    (hf : Monotone f.toFun) (hg : Monotone g.toFun) (hle : ∀ v, f.toFun v ≤ g.toFun v)
    (hm : ∀ n (x : (ordSSet K).obj n) t,
      L.simplices (Finset.univ.image (mix f.toFun g.toFun x.val t))) :
    ElemSimplicialHomotopy (ordSSetMap f hf) (ordSSetMap g hg) := by
  refine ⟨⟨fun n p => ⟨ordMix _ _ hf hg hle p.1.val p.2, hm n p.1 p.2⟩,
    fun _ _ => Subtype.ext (OrderHom.ext _ _ rfl)⟩, ?_, ?_⟩
  · intro n x; exact Subtype.ext (OrderHom.ext _ _ (mix_zero f.toFun g.toFun x.val))
  · intro n x; exact Subtype.ext (OrderHom.ext _ _ (mix_one f.toFun g.toFun x.val))

def full (V : Type) : SimplicialComplex V :=
  ⟨Finset.Nonempty, id, fun _ _ h => h⟩

def excludePair {V : Type} [DecidableEq V] (a b : V) : SimplicialComplex V :=
  ⟨fun s => s.Nonempty ∧ ¬(a ∈ s ∧ b ∈ s), And.left,
    fun h sub ne => ⟨ne, fun ⟨ha,hb⟩ => h.2 ⟨sub ha,sub hb⟩⟩⟩

def low (x : Fin 2) : Fin 4 := ⟨x.val, by have := x.isLt; omega⟩
def high (x : Fin 2) : Fin 4 := ⟨x.val+2, by have := x.isLt; omega⟩

lemma orderedExample :
    ∃ (K : SimplicialComplex (Fin 2)) (L : SimplicialComplex (Fin 4))
      (f g : SimplicialMap K L) (hf : Monotone f.toFun) (hg : Monotone g.toFun),
      (∀ v, f.toFun v ≤ g.toFun v) ∧
      ElemSimplicialHomotopy (ordSSetMap f hf) (ordSSetMap g hg) ∧ ¬AreContiguous f g := by
  let L : SimplicialComplex (Fin 4) := excludePair 1 2
  let f : SimplicialMap (full (Fin 2)) L := ⟨low, fun h => ⟨h.image _, fun h => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h.2
    fin_cases i <;> contradiction⟩⟩
  let g : SimplicialMap (full (Fin 2)) L := ⟨high, fun h => ⟨h.image _, fun h => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h.1
    fin_cases i <;> contradiction⟩⟩
  have hf : Monotone f.toFun := fun _ _ h => h
  have hg : Monotone g.toFun := fun _ _ h => Nat.add_le_add_right h 2
  have hle : ∀ v, f.toFun v ≤ g.toFun v := fun _ => Nat.le_add_right ..
  refine ⟨full _, L, f, g, hf, hg, hle, ordBridge f g hf hg hle ?_, ?_⟩
  · intro n x t
    refine ⟨image_nonempty _, ?_⟩
    rintro ⟨h1,h2⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
    change mix low high x.val t i = 1 at hi
    change mix low high x.val t j = 2 at hj
    have hvals : t i = 0 ∧ t j ≠ 0 ∧ (x.val i).val = 1 ∧ (x.val j).val = 0 := by
      unfold mix at hi hj
      split_ifs at hi hj <;>
        have hi' := congrArg Fin.val hi <;> have hj' := congrArg Fin.val hj <;>
        simp [low, high] at hi' hj' <;> omega
    rcases hvals with ⟨hti, htj, hxi, hxj⟩
    rcases le_total i j with h | h
    · have hh := x.val.monotone h
      change (x.val i).val ≤ (x.val j).val at hh
      omega
    · exact htj (le_antisymm (hti ▸ t.monotone h) (Fin.zero_le _))
  · intro h
    have hh := h Finset.univ ⟨0, Finset.mem_univ _⟩
    exact hh.2 ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩),
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)⟩

lemma reflH {X Y : SSet} (f : SSetHom X Y) : ElemSimplicialHomotopy f f :=
  ⟨⟨fun n p => f.app n p.1, fun a p => f.naturality a p.1⟩, fun _ _ => rfl, fun _ _ => rfl⟩

def vertex {Y : SSet} (v : Y.obj 0) : SSetHom (deltaSimplex 0) Y :=
  ⟨fun _ t => Y.map t v, fun θ t => Y.map_comp θ t v⟩

lemma hom_ext {X Y : SSet} (f g : SSetHom X Y) (h : f.app = g.app) : f = g := by
  cases f
  cases g
  cases h
  rfl

lemma hom_vertex {Y : SSet} (f : SSetHom (deltaSimplex 0) Y) :
    vertex (f.app 0 OrderHom.id) = f := by
  apply hom_ext
  funext n t
  exact (f.naturality t OrderHom.id).symm

lemma edgeH {Y : SSet} {v w : Y.obj 0} :
    ElemSimplicialHomotopy (vertex v) (vertex w) ↔
      ∃ e : Y.obj 1, Y.map (constZero 0) e = v ∧ Y.map (constOne 0) e = w := by
  constructor
  · rintro ⟨H, h0, h1⟩
    let t : Fin 2 →o Fin 1 := OrderHom.const _ 0
    let p : (ssetProd (deltaSimplex 0) (deltaSimplex 1)).obj 1 := (t, OrderHom.id)
    have he (a : Fin 1 →o Fin 2) : t.comp a = OrderHom.id :=
      OrderHom.ext _ _ (funext fun _ => Subsingleton.elim _ _)
    refine ⟨H.app 1 p, ?_, ?_⟩
    · rw [← H.naturality (constZero 0) p]
      change H.app 0 (t.comp (constZero 0), constZero 0) = v
      rw [he]
      exact (h0 0 OrderHom.id).trans (Y.map_id _)
    · rw [← H.naturality (constOne 0) p]
      change H.app 0 (t.comp (constOne 0), constOne 0) = w
      rw [he]
      exact (h1 0 OrderHom.id).trans (Y.map_id _)
  · rintro ⟨e,h0,h1⟩
    refine ⟨⟨fun _ p => Y.map p.2 e, fun θ p => Y.map_comp θ p.2 e⟩, ?_, ?_⟩
    · intro n t
      change Fin (n+1) →o Fin 1 at t
      change Y.map ((constZero 0).comp t) e = Y.map t v
      rw [Y.map_comp, h0]
    · intro n t
      change Fin (n+1) →o Fin 1 at t
      change Y.map ((constOne 0).comp t) e = Y.map t w
      rw [Y.map_comp, h1]

def hornVertex (i : Fin 3) : horn21.obj 0 :=
  ⟨atVertex i, fun ⟨⟨_,h₀⟩,⟨_,h₂⟩⟩ => by change i = 0 at h₀; change i = 2 at h₂; omega⟩

lemma generalExamples :
    (∃ f g : SSetHom (deltaSimplex 0) (deltaSimplex 1),
      ElemSimplicialHomotopy f g ∧ ¬ElemSimplicialHomotopy g f) ∧
    (∃ f g h : SSetHom (deltaSimplex 0) horn21,
      ElemSimplicialHomotopy f g ∧ ElemSimplicialHomotopy g h ∧ ¬ElemSimplicialHomotopy f h) := by
  constructor
  · refine ⟨vertex (constZero 0), vertex (constOne 0), edgeH.mpr ⟨OrderHom.id,rfl,rfl⟩, ?_⟩
    intro h
    obtain ⟨e,h0,h1⟩ := edgeH.mp h
    change Fin 2 →o Fin 2 at e
    change e.comp (constZero 0) = constOne 0 at h0
    change e.comp (constOne 0) = constZero 0 at h1
    have hz := DFunLike.congr_fun h0 0
    have ho := DFunLike.congr_fun h1 0
    have hh := e.monotone (show (0 : Fin 2) ≤ 1 by decide)
    change e 0 = 1 at hz
    change e 1 = 0 at ho
    omega
  · refine ⟨vertex (hornVertex 0), vertex (hornVertex 1), vertex (hornVertex 2), ?_, ?_, ?_⟩
    · exact edgeH.mpr ⟨⟨face2_2, fun ⟨_,⟨j,hj⟩⟩ => by fin_cases j <;> contradiction⟩, rfl,rfl⟩
    · exact edgeH.mpr ⟨⟨face2_0, fun ⟨⟨i,hi⟩,_⟩ => by fin_cases i <;> contradiction⟩, rfl,rfl⟩
    · intro h
      obtain ⟨e,h0,h1⟩ := edgeH.mp h
      exact e.property ⟨⟨0, congrArg (fun x => x.val 0) h0⟩, ⟨1, congrArg (fun x => x.val 0) h1⟩⟩

def pointMap (i : Fin 3) : SimplicialMap (full (Fin 1)) (excludePair (0 : Fin 3) 2) :=
  ⟨fun _ => i, fun h => ⟨h.image _, fun ⟨ha,hb⟩ => by
    obtain ⟨_,_,ea⟩ := Finset.mem_image.mp ha
    obtain ⟨_,_,eb⟩ := Finset.mem_image.mp hb
    change i = 0 at ea
    change i = 2 at eb
    omega⟩⟩

lemma pointExample :
    ∃ (K : SimplicialComplex (Fin 1)) (L : SimplicialComplex (Fin 3)) (f g h : SimplicialMap K L),
      ElemSimplicialHomotopy (symSSetMap f) (symSSetMap g) ∧
      ElemSimplicialHomotopy (symSSetMap g) (symSSetMap h) ∧
      ¬ ElemSimplicialHomotopy (symSSetMap f) (symSSetMap h) := by
  refine ⟨full _, excludePair 0 2, pointMap 0, pointMap 1, pointMap 2,
    (bridge ..).mp ?_, (bridge ..).mp ?_, fun h => ?_⟩
  · intro s hs
    refine ⟨(hs.image _).mono (Finset.subset_union_left), fun ⟨_,hb⟩ => ?_⟩
    rcases Finset.mem_union.mp hb with hb | hb <;>
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hb <;> simp [pointMap] at hi
  · intro s hs
    refine ⟨(hs.image _).mono (Finset.subset_union_left), fun ⟨ha,_⟩ => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha <;>
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha <;> simp [pointMap] at hi
  · have hh := (bridge ..).mpr h Finset.univ ⟨0, Finset.mem_univ _⟩
    exact hh.2 ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩),
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)⟩

def diagonal (i : Fin 3) : Fin 1 →o Fin 3 := atVertex i

lemma edgeFace {Y : SSet} (s : Y.obj 2) (a : Fin 2 →o Fin 3) (i : Fin 2) :
    Y.map (atVertex i) (Y.map a s) = Y.map (diagonal (a i)) s :=
  (Y.map_comp (atVertex i) a s).symm

lemma kanSym {Y : SSet} (hk : SatisfiesKan2 Y) (v w : Y.obj 0)
    (e : Y.obj 1) (hv : Y.map (constZero 0) e = v) (hw : Y.map (constOne 0) e = w) :
    ElemSimplicialHomotopy (vertex w) (vertex v) := by
  let d : Fin 2 →o Fin 1 := OrderHom.const _ 0
  have hd (i : Fin 2) : Y.map (atVertex i) (Y.map d v) = v := by
    rw [← Y.map_comp]
    have he : d.comp (atVertex i) = OrderHom.id :=
      OrderHom.ext _ _ (funext fun _ => Subsingleton.elim _ _)
    rw [he, Y.map_id]
  obtain ⟨s,hs1,hs2⟩ := hk.1 (Y.map d v) e ((hd 0).trans hv.symm)
  refine edgeH.mpr ⟨Y.map face2_0 s, ?_, ?_⟩
  · calc
      _ = Y.map (diagonal 1) s := edgeFace s face2_0 0
      _ = Y.map (constOne 0) (Y.map face2_2 s) := (edgeFace s face2_2 1).symm
      _ = w := by rw [hs2, hw]
  · calc
      _ = Y.map (diagonal 2) s := edgeFace s face2_0 1
      _ = Y.map (constOne 0) (Y.map face2_1 s) := (edgeFace s face2_1 1).symm
      _ = v := by rw [hs1]; exact hd 1

lemma kanTrans {Y : SSet} (hk : SatisfiesKan2 Y) (v w u : Y.obj 0)
    (h : ElemSimplicialHomotopy (vertex v) (vertex w))
    (h' : ElemSimplicialHomotopy (vertex w) (vertex u)) :
    ElemSimplicialHomotopy (vertex v) (vertex u) := by
  obtain ⟨e,hv,hw⟩ := edgeH.mp h
  obtain ⟨f,hw',hu⟩ := edgeH.mp h'
  obtain ⟨s,hs0,hs2⟩ := hk.2 f e (hw'.trans hw.symm)
  refine edgeH.mpr ⟨Y.map face2_1 s, ?_, ?_⟩
  · calc
      _ = Y.map (diagonal 0) s := edgeFace s face2_1 0
      _ = Y.map (constZero 0) (Y.map face2_2 s) := (edgeFace s face2_2 0).symm
      _ = v := by rw [hs2,hv]
  · calc
      _ = Y.map (diagonal 2) s := edgeFace s face2_1 1
      _ = Y.map (constOne 0) (Y.map face2_0 s) := (edgeFace s face2_0 1).symm
      _ = u := by rw [hs0,hu]

end OMA.P_mo_323719

open OMA.P_mo_323719

theorem OMA.solution : type_of% @OMA.S_mo_323719.main := by
  refine ⟨fun _ _ _ _ _ _ f g => bridge f g, ⟨?_, orderedExample⟩, ⟨fun _ _ f => reflH f, generalExamples⟩,
    ⟨?_, pointExample⟩, ?_⟩
  · intro V W _ _ K L f g hf hg hle hc
    exact ordBridge f g hf hg hle fun _ x t =>
      L.down_closed (hc _ x.property) (image_mix ..) (image_nonempty _)
  · intro V W _ _ K L f g h
    apply (bridge g f).mp
    intro s hs
    rw [Finset.union_comm]
    exact (bridge f g).mpr h s hs
  · intro Y hk
    refine ⟨reflH, ?_, ?_⟩
    · intro f g
      rw [← hom_vertex f, ← hom_vertex g]
      intro h
      obtain ⟨e,hv,hw⟩ := edgeH.mp h
      exact kanSym hk _ _ e hv hw
    · intro f g h
      rw [← hom_vertex f, ← hom_vertex g, ← hom_vertex h]
      exact kanTrans hk _ _ _
