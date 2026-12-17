module
public import PHI1Paper.TangentScale

@[expose] public section
namespace PhiMeans.ChoiceFree.PHI1.Hausdorff
open PHI1ACFree.CompactAnalysis
open Set BracketedReal ExtendedCutIntegral
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H
universe u
variable {X : Type u}

open PHI1ACFree CutEuclidean
variable (em : ∀ P : Prop, P ∨ ¬P)

include em in
theorem close_le {a b k : C} (hk : 0<k)
    (h : ∀ r : Q, 0<r → a ≤ b+k*ofBase r) : a≤b := by
  rcases em (a≤b) with e|e
  · exact e
  have l : b<a := lt_of_le_of_ne (CutScalars.le_of_not_reverse_le e) (fun t => e t.ge)
  obtain ⟨δ,hδ,f⟩ := divide_pos em hk (sub_pos.mpr l)
  obtain ⟨r,hr,g⟩ := CutScalars.positive_lower_of_pos em hδ
  have u : ofBase r < δ := lt_of_le_of_ne (ofBase_le_of_lower g)
    (fun t => by rw [←t] at g; exact lt_irrefl r g)
  have z := CutScalars.product_positive em _ _ hk (sub_pos.mpr u)
  rw [mul_sub,f] at z
  exact (not_le_of_gt (sub_pos.mp z) (sub_le_iff_le_add'.mpr (h r hr))).elim

def Near (d : DistanceData C X) (A : Set X) (x : X) : Prop :=
  ∀ r : Q, 0<r → ∃ y ∈ A, d.dist x y ≤ ofBase r

include em in
theorem near_measurable [MeasurableSpace X] (d : DistanceData C X)
    (borel : CutBorelMeasurable d) (A : Set X) (cl : ∀ x, Near d A x → x∈A) :
    MeasurableSet A := by
  have op : IsCutOpenIn d univ Aᶜ := by
    intro x _ hx
    rcases em (∃ r : Q, 0<r ∧ ∀ y, d.dist x y ≤ ofBase r → y∉A) with ⟨r,hr,h⟩|h
    · exact ⟨r,hr,fun y _ l => h y l⟩
    apply False.elim
    apply hx
    apply cl
    intro r hr
    rcases em (∃ y ∈ A, d.dist x y ≤ ofBase r) with g|g
    · exact g
    exact (h ⟨r,hr,fun y l hy => g ⟨y,hy,l⟩⟩).elim
  have eq : Aᶜᶜ=A := Set.ext fun x =>
    ⟨fun h => (em (x∈A)).elim id (fun n => (h n).elim),fun h n => n h⟩
  exact eq ▸ (borel _ op).compl

variable {n : ℕ} {d : DistanceData C X}
def site (d : DistanceData C X) (p q : X) (f : Tangent n → X) (R : C) (i : ℕ) :
    Set (Tangent n) := {x | let y := stretch i • x
      norm y ≤ R ∧ d.dist p (f y)=norm y ∧ d.dist q (f y)=norm y}

def LipBall (d : DistanceData C X) (f : Tangent n → X) (R L : C) : Prop :=
  ∀ x, norm x≤R → ∀ y, norm y≤R → d.dist (f x) (f y) ≤ L*(euclid n).dist x y

theorem rad_eq (x : Tangent n) : (euclid n).dist x 0=norm x := by
  change norm (x-0) = _
  rw [sub_zero]

theorem norm_le (x y : Tangent n) : norm x ≤ norm y+(euclid n).dist x y := by
  rw [←rad_eq,←rad_eq y,_root_.add_comm]
  exact (euclid n).triangle _ _ _

include em in
theorem site_measurable [MeasurableSpace (Tangent n)] (borel : CutBorelMeasurable (euclid n))
    {f : Tangent n → X} {R L : C} (hL : 0<L) (lip : LipBall d f R L) (p q : X) (i : ℕ) :
    MeasurableSet (site d p q f R i) := by
  apply near_measurable em _ borel
  intro x near
  have moved (r : Q) (hr : 0<r) :
      ∃ y, (norm y≤R ∧ d.dist p (f y)=norm y ∧ d.dist q (f y)=norm y) ∧
        (euclid n).dist (stretch i • x) y ≤ stretch i * ofBase r := by
    obtain ⟨y,h,g⟩ := near r hr
    refine ⟨stretch i • y,h,?_⟩
    rw [scaled_dist (stretch_pos i).le]
    exact mul_le_mul_of_nonneg_left g (stretch_pos i).le
  let v := stretch i • x
  have lv : norm v≤R := by
    apply close_le em (stretch_pos i)
    intro r hr
    obtain ⟨y,g,h⟩ := moved r hr
    exact (norm_le v y).trans (BracketedReal.add_le_add g.1 h)
  have each (z : X) (pick : z=p ∨ z=q) : d.dist z (f v)=norm v := by
    have u := CutScalars.product_positive em _ _ hL (stretch_pos i)
    have b (r : Q) (hr : 0<r) : ∃ y, d.dist z (f y)=norm y ∧
        (euclid n).dist v y ≤ stretch i * ofBase r ∧
        d.dist (f v) (f y) ≤ (L*stretch i)*ofBase r := by
      obtain ⟨y,⟨a,g,t⟩,h⟩ := moved r hr
      refine ⟨y,?_,h,?_⟩
      · rcases pick with rfl|rfl
        · exact g
        · exact t
      rw [mul_assoc]
      exact (lip _ lv _ a).trans (mul_le_mul_of_nonneg_left h hL.le)
    apply BracketedReal.le_antisymm
    · apply close_le em (add_pos (stretch_pos i) u)
      intro r hr
      obtain ⟨y,e,g,h⟩ := b r hr
      rw [add_mul,←_root_.add_assoc]
      apply (d.triangle _ (f y) _).trans
      rw [e,d.symmetric (f y) (f v)]
      refine BracketedReal.add_le_add ((norm_le y v).trans ?_) h
      rw [(euclid n).symmetric y v]
      exact BracketedReal.add_le_add le_rfl g
    · apply close_le em (add_pos u (stretch_pos i))
      intro r hr
      obtain ⟨y,e,g,h⟩ := b r hr
      rw [add_mul,←_root_.add_assoc]
      apply (norm_le v y).trans
      rw [←e]
      exact BracketedReal.add_le_add ((d.triangle _ (f v) _).trans
        (BracketedReal.add_le_add le_rfl h)) g
  exact ⟨lv,each p (.inl rfl),each q (.inr rfl)⟩

end PhiMeans.ChoiceFree.PHI1.Hausdorff
