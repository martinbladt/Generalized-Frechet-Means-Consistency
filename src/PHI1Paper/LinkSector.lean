module
public import PHI1Paper.LinkArc

@[expose] public section
namespace PHI1Paper.LinkParity
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram SharpGramFactor FiniteOrthogonalCongruence
open MaskAlgebra ClusterHeights BranchRestriction
set_option autoImplicit false
local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local notation "C" => CutReal
variable (em : ∀ P : Prop, P ∨ ¬P)

variable {v : V → R3} {t s : C} {f : V → Bool} {T : V → V → Bool}

theorem negTimes (x y : C) : -x*y= -(x*y) := by ring
theorem timesNeg (x y : C) : x * -y= -(x*y) := by ring

theorem sign_opp {a b : Bool} {x : C} (p : 0 < signed b x) (h : a≠b) :
    signed a x ≤ 0 := by
  cases a <;> cases b
  · exact (h rfl).elim
  · exact neg_nonpos.mpr (show 0<x from p).le
  · exact (neg_pos.mp (show 0 < -x from p)).le
  · exact (h rfl).elim

include em in
theorem split_pos {x y : C} (h : 0<x+y) : 0<x ∨ 0<y := by
  rcases em (0<x) with p|p
  · exact .inl p
  rcases em (0<y) with q|q
  · exact .inr q
  have le (z : C) (hz : ¬0<z) : z ≤ 0 := by
    rcases cut_le_total_of_em em z 0 with g|g
    · exact g
    rcases em (z=0) with e|e
    · exact e.le
    · exact (hz (lt_of_le_of_ne g (Ne.symm e))).elim
  exact (not_lt_of_ge (add_nonpos (le x p) (le y q)) h).elim

include em in
theorem from_product {x y : C} (h : 0<x*y) (p : 0<y) : 0<x := by
  rcases cut_le_total_of_em em x 0 with g|g
  · have he := mul_nonneg (neg_nonneg.mpr g) p.le
    rw [negTimes] at he
    exact (not_lt_of_ge (neg_nonneg.mp he) h).elim
  · exact lt_of_le_of_ne g (fun e => by rw [← e,zero_mul] at h; exact lt_irrefl _ h)

theorem flag_rule : ∀ a c d x y : Bool, (c≠a → x=c) → (a≠d → y=a) →
    (((!x) ^^ y) ^^ ((!c) && d))=true →
    (c=a ∧ a=d ∧ x=y) ∨ (c=a ∧ a≠d ∧ x=true) ∨ (c≠a ∧ a=d ∧ y=true) := by decide

def sector (f : V → Bool) (T : V → V → Bool) (a c d : V) :=
  (T a c ^^ T a d) ^^ ((!f c) && f d)

include em in
theorem sector_hit (D : Drawing v) (h : Generic v t s) (g : Tags v t s f T)
    {a c d : V} (hac : a≠c) (_had : a≠d) (hw : 0<U t s (v c) (v d))
    (hs : sector f T a c d=true) : ∃ z, Hit (pole t s) (v a) (v c) (v d) z := by
  have p := CutScalars.product_positive em _ _ hw (g.sign a)
  have e : U t s (v c) (v d) * signed (f a) (F t (v a)) =
      U t s (v a) (v d) * signed (f a) (F t (v c)) +
      U t s (v c) (v a) * signed (f a) (F t (v d)) := by
    cases f a
    · change _ * -_ = _ * -_ + _ * -_
      rw [timesNeg,timesNeg,timesNeg,bracket_identity]; ring
    · exact bracket_identity _ _ _ _ _
  rw [e] at p
  have alt := split_pos em p
  rw [sector,tournament em D h g a c hac] at hs
  have aux := flag_rule _ _ _ _ _ (g.diff c a) (g.diff a d) hs
  have both : 0<U t s (v c) (v a) ∧ 0<U t s (v a) (v d) := by
    rcases aux with ⟨ca,ad,xy⟩|⟨ca,ad,hx⟩|⟨ca,ad,hy⟩
    · have u := g.same c a ca
      have w := g.same a d ad
      rw [xy] at u
      rcases alt with ha|ha
      · rw [← ca] at ha
        have k := from_product em ha (g.sign c)
        exact ⟨u.mp (w.mpr k),k⟩
      · rw [ad] at ha
        have k := from_product em ha (g.sign d)
        exact ⟨k,w.mp (u.mpr k)⟩
    · have k := (g.same c a ca).mp hx
      refine ⟨k,?_⟩
      rcases alt with ha|ha
      · rw [← ca] at ha; exact from_product em ha (g.sign c)
      · have z := mul_nonneg k.le (neg_nonneg.mpr (sign_opp (g.sign d) ad))
        rw [timesNeg] at z
        exact (not_lt_of_ge (neg_nonneg.mp z) ha).elim
    · have k := (g.same a d ad).mp hy
      refine ⟨?_,k⟩
      rcases alt with ha|ha
      · have z := mul_nonneg k.le (neg_nonneg.mpr (sign_opp (g.sign c) ca.symm))
        rw [timesNeg] at z
        exact (not_lt_of_ge (neg_nonneg.mp z) ha).elim
      · rw [ad] at ha; exact from_product em ha (g.sign d)
  exact project_hit _ _ _ hw both.1 both.2

def incident (T : V → V → Bool) (b : Bool) (a c d : V) := (T a c ^^ T a d) ^^ b

include em in
theorem correction (D : Drawing v) (h : Generic v t s) (g : Tags v t s f T)
    (c d : V) : ∃ b : Bool, Edge c d → ∀ a, a≠c → a≠d → incident T b a c d=true →
        ∃ z, Hit (pole t s) (v a) (v c) (v d) z := by
  by_cases he : Edge c d
  · rcases dichotomy em (edge_sep em D h he) with p|p
    · exact ⟨(!f c) && f d,fun _ a x y => sector_hit em D h g x y p⟩
    · rw [← Uflip] at p
      refine ⟨(!f d) && f c,fun _ a x y hi => ?_⟩
      rw [incident,Bool.xor_comm (T a c)] at hi
      obtain ⟨z,hz⟩ := sector_hit em D h g y x p hi
      exact ⟨z,hit_flip hz⟩
  · exact ⟨false,fun g => (he g).elim⟩

end PHI1Paper.LinkParity
