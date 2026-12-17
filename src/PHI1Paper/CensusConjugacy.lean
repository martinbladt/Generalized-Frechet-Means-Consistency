module
public import PHI1Paper.CensusDescent

@[expose] public section
namespace PHI1Paper.Census
open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Paper TreeEquivariantExistence
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
attribute [local instance 3500] PHI1Paper.SupportedClosure.leafGroup

variable {G : Type} [Group G] {M : Model G}


variable {D : Data} {A B C : Subgroup G}

def carries (g : G) (A B : Subgroup G) := ∀ x : G, x∈A ↔ g*x*g⁻¹∈B
def Conjugate (A B : Subgroup G) := ∃ g, carries g A B

theorem carries_inverse {g : G} (h : carries g A B) : carries g⁻¹ B A := by
  intro x
  rw [h]
  simp only [inv_inv,←mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right]

theorem carries_comp {g j : G} (h : carries g A B) (k : carries j B C) :
    carries (j*g) A C := by
  intro x
  rw [h,k,mul_inv_rev]
  simp only [mul_assoc]

theorem carries_unique {g : G} (h : carries g A B) (k : carries g A C) : B=C :=
  Subgroup.ext (fun x => (carries_inverse h x).trans (carries_inverse k x).symm)

def conjug (M : Model G) (i j : ℕ) := M.diff (M.diff i (M.diff 0 j)) i

theorem conjug_rule {i j : ℕ} (a : i<M.size) (b : j<M.size) :
    M.elt (conjug M i j)=M.elt i * M.elt j * (M.elt i)⁻¹ := by
  have v := M.bound 0 j M.pos b
  rw [conjug,M.rule _ _ (M.bound _ _ a v) a,M.rule _ _ a v,M.rule _ _ M.pos b,
    M.zero,one_mul,inv_inv]

structure Orbits where
  count : ℕ
  rep : ℕ → ℕ
  tag : ℕ → ℕ
  witness : ℕ → ℕ
  orbit : ℕ → ℕ → ℕ

variable {O : Orbits}

def orbitTest (M : Model G) (D : Data) (O : Orbits) :=
  check O.count (fun r =>
    decide (O.rep r < D.count) && (O.tag (O.rep r)==r) &&
    check M.size (fun g =>
      let k := O.orbit r g
      decide (k<D.count) && (O.tag k==r) &&
      (encode ((D.items (O.rep r)).map (conjug M g)) == D.masks k))) &&
  check D.count (fun i =>
    decide (O.tag i<O.count) && decide (O.witness i<M.size) &&
      (O.orbit (O.tag i) (O.witness i) == i))

structure Checked (M : Model G) (D : Data) (O : Orbits) : Prop where
  rep : ∀ i, i<O.count → O.rep i<D.count ∧ O.tag (O.rep i)=i
  maps : ∀ i, i<O.count → ∀ g, g<M.size →
    O.orbit i g < D.count ∧ O.tag (O.orbit i g)=i ∧
    encode ((D.items (O.rep i)).map (conjug M g))=D.masks (O.orbit i g)
  covers : ∀ j, j<D.count →
    O.tag j<O.count ∧ O.witness j<M.size ∧ O.orbit (O.tag j) (O.witness j)=j

theorem orbits_ok (h : orbitTest M D O=true) : Checked M D O := by
  unfold orbitTest at h
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro i a
    have e := checked p a
    simpa only [Bool.and_eq_true_iff,decide_eq_true_iff,beq_iff_eq] using
      (Bool.and_eq_true_iff.mp e).1
  · intro i a g b
    have e := checked p a
    have e' := checked (Bool.and_eq_true_iff.mp e).2 b
    simpa only [Bool.and_eq_true_iff,decide_eq_true_iff,beq_iff_eq,and_assoc] using e'
  intro j b
  have e := checked q b
  simpa only [Bool.and_eq_true_iff,decide_eq_true_iff,beq_iff_eq,and_assoc] using e

theorem Catalog.member (t : Catalog M D) (i : Fin D.count) (x : G) :
    x∈t.group i ↔ ∃ j∈D.items i, M.elt j=x := by
  change owns M (D.masks i) x ↔ _
  rw [owns,←t.enc _ i.isLt]
  simp only [mem_code]

theorem Checked.transports (u : Checked M D O) (t : Catalog M D)
    (r : Fin O.count) (g : Fin M.size) :
    carries (M.elt g) (t.group ⟨O.rep r,(u.rep _ r.isLt).1⟩)
      (t.group ⟨O.orbit r g,(u.maps _ r.isLt _ g.isLt).1⟩) := by
  intro x
  rw [t.member]
  change (∃ j∈D.items (O.rep r), M.elt j=x) ↔
    owns M (D.masks (O.orbit r g)) (M.elt g * x * (M.elt g)⁻¹)
  rw [owns,←(u.maps _ r.isLt _ g.isLt).2.2]
  simp only [mem_code,List.mem_map]
  have p {i} (h : i∈D.items (O.rep r)) : i<M.size := by
    have a := (u.rep _ r.isLt).1
    apply (t.row _ a).valid
    rw [←t.enc _ a]
    exact mem_code.mpr h
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨_,⟨i,h,rfl⟩,conjug_rule g.isLt (p h)⟩
  rintro ⟨j,⟨i,h,rfl⟩,e⟩
  rw [conjug_rule g.isLt (p h)] at e
  exact ⟨i,h,mul_left_cancel (mul_right_cancel e)⟩

def Checked.chosen (u : Checked M D O) (t : Catalog M D) (r : Fin O.count) :=
  t.group ⟨O.rep r,(u.rep _ r.isLt).1⟩

theorem Checked.reaches (u : Checked M D O) (t : Catalog M D) (i : Fin D.count) :
    ∃ r, Conjugate (u.chosen t r) (t.group i) := by
  obtain ⟨a,b,c⟩ := u.covers _ i.isLt
  let r : Fin O.count := ⟨_,a⟩
  let g : Fin M.size := ⟨_,b⟩
  have e := u.transports t r g
  have v : (⟨O.orbit r g,(u.maps _ r.isLt _ g.isLt).1⟩ : Fin D.count)=i := Fin.ext c
  rw [v] at e
  exact ⟨r,_,e⟩

theorem Checked.separates (u : Checked M D O) (t : Catalog M D)
    {r s : Fin O.count} (h : Conjugate (u.chosen t r) (u.chosen t s)) : r=s := by
  obtain ⟨g,f⟩ := h
  obtain ⟨i,a,rfl⟩ := M.onto g
  have e := t.inj (carries_unique (u.transports t r ⟨i,a⟩) f)
  have p : O.orbit r i = O.rep s := congrArg Fin.val e
  exact Fin.ext ((u.maps _ r.isLt _ a).2.1.symm.trans
    ((congrArg O.tag p).trans (u.rep _ s.isLt).2))

theorem Checked.classes (u : Checked M D O) (t : Catalog M D)
    (sur : Function.Surjective t.group) :
    ∀ H, ∃! r, Conjugate (u.chosen t r) H := by
  intro H
  obtain ⟨i,rfl⟩ := sur H
  obtain ⟨r,h⟩ := u.reaches t i
  refine ⟨r,h,?_⟩
  rintro s ⟨g,v⟩
  obtain ⟨j,k⟩ := h
  exact u.separates t ⟨_,carries_comp v (carries_inverse k)⟩

end PHI1Paper.Census
