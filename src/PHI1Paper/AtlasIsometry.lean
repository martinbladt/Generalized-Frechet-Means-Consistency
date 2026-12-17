module
public import PHI1Paper.AtlasManifold
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1.Hausdorff
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H
open PHI1ACFree PHI1Paper.Specialize
set_option maxHeartbeats 1300000
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {X : Type} {d : DistanceData C X} {a b x y z w : X}




namespace CoordinateAtlas
open Energy CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4900000
set_option maxRecDepth 8200
variable {n : ℕ} {p q : X} {r s t u h l k δ σ τ ε : C}
local notation "E" => Tangent n

variable {J : Set (Frame X n)} {O : Set X → Prop}
  {f g : Frame X n} {γ η : C → X}

variable {S : X → X}

/-- Re-express the same local tensor in the chart transported by S. -/
def push (S : X → X) (f : Frame X n) : Frame X n :=
  ⟨S ∘ f.put,f.get ∘ S,f.radius,f.speed⟩

def enlarge (S : X → X) (J : Set (Frame X n)) : Set (Frame X n) :=
  {f | f∈J ∨ ∃ g∈J, push S g=f}

/-- Local differential condition in the original coordinates. It
does not compare distances, paths, lengths or integrals. -/
structure IsometricDerivative (S : X → X) (J : Set (Frame X n)) (O : Set X → Prop) : Prop where
  twice : ∀ x, S (S x)=x
  continuous : ∀ U, O U → O (S ⁻¹' U)
  tangent : ∀ f∈J, ∀ g∈J, Transition (push S f) g

theorem inclusion (J : Set (Frame X n)) (S : X → X) : J ⊆ enlarge S J :=
  fun _ e => .inl e

theorem IsometricDerivative.patch (a : IsometricDerivative S J O)
    (k : PatchData O f) : PatchData O (push S f) := by
  refine ⟨k.size,?_,fun V o => k.continuous _ (a.continuous V o),?_⟩
  · intro x i
    change f.get (S (S (f.put x)))=x
    rw [a.twice,k.inverse x i]
  intro x h ε e
  obtain ⟨U,o,u,j⟩ := k.interior x h ε e
  refine ⟨S ⁻¹' U,a.continuous _ o,?_,?_⟩
  · change S (S (f.put x))∈U
    rw [a.twice];exact u
  intro y hy
  obtain ⟨z,i,d,t⟩ := j (S y) hy
  exact ⟨z,i,d,(congrArg S t).trans (a.twice y)⟩

theorem IsometricDerivative.other (a : IsometricDerivative S J O)
    (h : f∈J) (k : g∈J) : Transition f (push S g) := by
  intro x y px py e
  have u : S (f.put x)=g.put y := (congrArg S e).trans (a.twice (g.put y))
  exact a.tangent f h g k x y px py u

theorem IsometricDerivative.both (a : IsometricDerivative S J O)
    (t : Transition f g) : Transition (push S f) (push S g) := by
  intro x y px py e
  have u : f.put x=g.put y := (a.twice _).symm.trans ((congrArg S e).trans (a.twice (g.put y)))
  obtain ⟨L,l,d⟩ := t x y px py u
  refine ⟨L,l,?_⟩
  intro ε p
  obtain ⟨δ,q,k⟩ := d ε p
  refine ⟨δ,q,?_⟩
  intro z h i
  change norm (g.get (S (S (f.put z)))-y-L (z-x))≤ε*norm (z-x)
  rw [a.twice]
  exact k z h i

theorem IsometricDerivative.extended (a : IsometricDerivative S J O)
    (m : MetricCharts J O) : MetricCharts (enlarge S J) O := by
  refine ⟨m.separated,?_,?_,?_,?_⟩
  · intro p
    obtain ⟨f,j,e⟩ := m.covers p
    exact ⟨f,.inl j,e⟩
  · rintro f (j|⟨g,k,rfl⟩)
    · exact m.patch f j
    exact a.patch (m.patch g k)
  · rintro f (j|⟨g,k,rfl⟩)
    · exact m.tensor f j
    obtain ⟨G,D,H,h⟩ := m.tensor _ k
    exact ⟨G,D,H,⟨h.centre,h.add,h.hom,h.symm,h.square,h.positive,h.nonnegative,h.opposite,
      h.first,h.second,h.d_cont,h.h_cont⟩⟩
  rintro f (j|⟨f,j,rfl⟩) g (k|⟨g,k,rfl⟩)
  · exact m.overlaps _ j _ k
  · exact a.other j k
  · exact a.tangent _ j _ k
  exact a.both (m.overlaps _ j _ k)

include em in
theorem IsometricDerivative.transports (a : IsometricDerivative S J O) (m : MetricCharts J O) :
    Carries (Paths J) (Paths (enlarge S J)) n S := by
  intro p
  obtain ⟨f,j,e⟩ := m.covers p
  obtain ⟨G,D,H,b⟩ := m.tensor _ j
  obtain ⟨K,k⟩ := b.regular em (m.patch _ j).size
  have i : push S f ∈ enlarge S J := .inr ⟨f,j,rfl⟩
  have g := coordinates em ((a.extended m).system em) i
  exact ⟨_,_,_,_,_,_,_,e,k,b.metric em,coordinates em (m.system em) j,g.straight⟩

theorem IsometricDerivative.preserves (a : IsometricDerivative S J O) (m : MetricCharts J O)
    (spec : HasDescriptions X) (con : Connected O) (x y : X) :
    (distance em m spec con).dist (S x) (S y)=(distance em m spec con).dist x y := by
  have v := a.extended m
  have r := (m.surface em).routes em (m.operations em spec) con
  have t := (v.surface em).routes em (v.operations em spec) con
  have k (u w : X) : (distance em m spec con).dist (S u) (S w)≤
      (distance em m spec con).dist u w := by
    have e := congrFun (congrFun (enlargement em m v (inclusion J S) spec con) (S u)) (S w)
    exact e.trans_le (Carries.distance em r ((m.surface em).separated em r)
      t ((v.surface em).separated em t) (a.transports em m) u w)
  have l := k (S x) (S y)
  rw [a.twice,a.twice] at l
  exact BracketedReal.le_antisymm (k x y) l

def Minus (J : Set (Frame X n)) (S : X → X) (p : X) :=
  ∃ f∈J, f.put 0=p ∧
    ∀ ε : C, 0<ε → ∃ δ : C, 0<δ ∧ ∀ x, norm x≤f.radius → norm x≤δ →
      norm (f.get (S (f.put x))+x)≤ε*norm x

def Symmetries (J : Set (Frame X n)) (O : Set X → Prop) :=
  ∀ p, ∃ S : X → X, S p=p ∧ IsometricDerivative S J O ∧ Minus J S p

include em in
theorem Minus.derivative (k : Minus J S p) (m : MetricCharts J O) :
    Energy.MinusIdentity (Paths J) n S p := by
  obtain ⟨f,j,e,t⟩ := k
  obtain ⟨G,D,H,h⟩ := m.tensor f j
  have i := (m.patch f j).size
  obtain ⟨K,u⟩ := h.regular em i
  refine ⟨_,_,_,_,_,_,_,e,u,h.metric em,coordinates em (m.system em) j,?_⟩
  intro ε pε
  obtain ⟨δ,pδ,w⟩ := t ε pε
  obtain ⟨b,pb,v,a,_⟩ := smaller em i pδ pδ
  exact ⟨b,pb,fun x d => w x (d.trans v) (d.trans a)⟩

theorem Symmetries.isolated (s : Symmetries J O) (m : MetricCharts J O) (spec : HasDescriptions X)
    (con : Connected O) : IsolatedSymmetries (distance em m spec con) := by
  intro p
  obtain ⟨S,k,i,h⟩ := s p
  have r := (m.surface em).routes em (m.operations em spec) con
  obtain ⟨ρ,pρ,w⟩ := isolated_point em r ((m.surface em).separated em r) (Minus.derivative em h m)
  exact ⟨⟨S,S,i.twice,i.twice⟩,ρ,i.preserves em m spec con,i.twice,k,pρ,w⟩

theorem Symmetries.exchanges (s : Symmetries J O) (m : MetricCharts J O)
    (spec : HasDescriptions X) (con : Connected O) :
    let d := distance em m spec con
    BallCompact d ∧ ∀ p y, y≠p → Nonempty (CutMetricSwap d p y) := by
  have r := (m.surface em).routes em (m.operations em spec) con
  have b := (m.surface em).separated em r
  have l := path_intrinsic em r b
  have a := from_curves em r b (m.surface em).metric
  have i := s.isolated em m spec con
  have k := proper_of_symmetry em l a i
  exact ⟨k,exchange em l a k i⟩

theorem Symmetries.centre (s : Symmetries J O) (m : MetricCharts J O)
    (spec : HasDescriptions X) (con : Connected O) (p : X) (c : C) :
    CenterConclusion (distance em m spec con) p n c :=
  Mass.center em p ((s.exchanges em m spec con).2 p) n c

end CoordinateAtlas
end PhiMeans.ChoiceFree.PHI1.Hausdorff
