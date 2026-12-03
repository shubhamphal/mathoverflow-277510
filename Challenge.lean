module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace Mathoverflow277510

noncomputable section

def HasCATZeroComparison (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y) ∧
    ∀ z : X, dist z (γ (1 / 2)) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4

def HasCATNegOneComparison (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y) ∧
    ∀ z : X, 2 * Real.cosh (dist x y / 2) * Real.cosh (dist z (γ (1 / 2))) ≤
      Real.cosh (dist z x) + Real.cosh (dist z y)

def IsUnitGeodesic {X : Type*} [MetricSpace X] (x y : X) (γ : ℝ → X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y

def IsUniquelyGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, (∃ γ : ℝ → X, IsUnitGeodesic x y γ) ∧
    ∀ γ₁ γ₂ : ℝ → X, IsUnitGeodesic x y γ₁ → IsUnitGeodesic x y γ₂ →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₁ t = γ₂ t

def IsGeodesicallyConvex {X : Type*} [MetricSpace X] (K : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ∀ γ : ℝ → X, IsUnitGeodesic x y γ → ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ K

def HasCompactConvexExhaustion (X : Type*) [MetricSpace X] : Prop :=
  ∃ K : ℕ → Set X,
    (∀ j : ℕ, IsCompact (K j) ∧ IsGeodesicallyConvex (K j) ∧ K j ⊆ interior (K (j + 1))) ∧
    (⋃ j : ℕ, K j) = Set.univ

def IsProbWeights {m : ℕ} (w : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, 0 ≤ w i) ∧ (∑ i : Fin m, w i) = 1

def frechetEnergy {X : Type*} [MetricSpace X] {m : ℕ} (p : Fin m → X) (w : Fin m → ℝ)
    (x : X) : ℝ :=
  (1 / 2) * ∑ i : Fin m, w i * dist x (p i) ^ 2

def IsFiniteBarycenter {X : Type*} [MetricSpace X] {m : ℕ} (p : Fin m → X) (w : Fin m → ℝ)
    (x : X) : Prop :=
  IsMinOn (frechetEnergy p w) Set.univ x

def measureFrechetEnergy {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (x : X) : ℝ :=
  (1 / 2) * ∫ y : X, dist x y ^ 2 ∂μ

def IsMeasureBarycenter {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (x : X) : Prop :=
  IsMinOn (measureFrechetEnergy μ) Set.univ x

abbrev Link (k : ℕ) : Type := EuclideanSpace ℝ (Fin k)

structure AdmissibleLink (k : ℕ) where
  /-- Underlying open subset of `ℝ^k`. -/
  carrier : Set (Link k)
  /-- Nonemptiness of the link domain. -/
  nonempty : carrier.Nonempty
  /-- Openness (ensuring `X_Ω` is a manifold without boundary). -/
  isOpen : IsOpen carrier
  /-- Euclidean convexity of the link domain. -/
  convex : Convex ℝ carrier
  /-- Strict diameter bound `< π` (ensuring global unique geodesicity without hitting `r = 0`). -/
  diam_lt_pi : ∀ u ∈ carrier, ∀ v ∈ carrier, dist u v < Real.pi

def HasBoundedDiam {k : ℕ} (Ω : Set (Link k)) (D : ℝ) : Prop :=
  ∀ u ∈ Ω, ∀ v ∈ Ω, dist u v ≤ D

def circumradius {k : ℕ} (Ω : Set (Link k)) : ℝ :=
  sInf {R : ℝ | 0 ≤ R ∧ ∃ c : Link k, ∀ v ∈ Ω, dist v c ≤ R}

def jungCriticalDiam (m : ℕ) : ℝ :=
  Real.pi * Real.sqrt ((m : ℝ) / (2 * ((m : ℝ) - 1)))

def directionalCosineSum {k m : ℕ} (u : Fin m → Link k) (w r : Fin m → ℝ) (v : Link k) : ℝ :=
  ∑ i : Fin m, w i * r i * Real.cos (dist v (u i))

def ConeDomain {k : ℕ} (Ω : Set (Link k)) : Set (ℝ × Link k) :=
  Set.Ioi (0 : ℝ) ×ˢ Ω

structure HypCone {k : ℕ} (Ω : AdmissibleLink k) where
  /-- Radial coordinate `r > 0`. -/
  rad : ℝ
  /-- Link coordinate `v ∈ Ω`. -/
  dir : Link k
  /-- Strict positivity of the radial coordinate. -/
  rad_pos : 0 < rad
  /-- Membership of the link coordinate in `Ω`. -/
  dir_mem : dir ∈ Ω.carrier

def HypCone.toProd {k : ℕ} {Ω : AdmissibleLink k} (z : HypCone Ω) : ℝ × Link k :=
  (z.rad, z.dir)

def hypConeDistFormula {k : ℕ} (z₁ z₂ : ℝ × Link k) : ℝ :=
  Real.arcosh (Real.cosh z₁.1 * Real.cosh z₂.1 -
    Real.sinh z₁.1 * Real.sinh z₂.1 * Real.cos (dist z₁.2 z₂.2))

structure EucCone {k : ℕ} (Ω : AdmissibleLink k) where
  /-- Radial coordinate `r > 0`. -/
  rad : ℝ
  /-- Link coordinate `v ∈ Ω`. -/
  dir : Link k
  /-- Strict positivity of the radial coordinate. -/
  rad_pos : 0 < rad
  /-- Membership of the link coordinate in `Ω`. -/
  dir_mem : dir ∈ Ω.carrier

def EucCone.toProd {k : ℕ} {Ω : AdmissibleLink k} (z : EucCone Ω) : ℝ × Link k :=
  (z.rad, z.dir)

def eucConeDistFormula {k : ℕ} (z₁ z₂ : ℝ × Link k) : ℝ :=
  Real.sqrt (z₁.1 ^ 2 + z₂.1 ^ 2 - 2 * z₁.1 * z₂.1 * Real.cos (dist z₁.2 z₂.2))

def warpedMetric {k : ℕ} (z u w : ℝ × Link k) : ℝ :=
  u.1 * w.1 + Real.sinh z.1 ^ 2 * inner ℝ u.2 w.2

def warpedSpeed {k : ℕ} (z u : ℝ × Link k) : ℝ :=
  Real.sqrt (warpedMetric z u u)

def warpedCurveLength {k : ℕ} (γ : ℝ → ℝ × Link k) : ℝ :=
  ∫ t in (0 : ℝ)..1, warpedSpeed (γ t) (deriv γ t)

def IsAdmissibleCurve {k : ℕ} (Ω : Set (Link k)) (z₁ z₂ : ℝ × Link k)
    (γ : ℝ → ℝ × Link k) : Prop :=
  ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ ConeDomain Ω) ∧
    γ 0 = z₁ ∧ γ 1 = z₂

def warpedChristoffel {k : ℕ} (z u w : ℝ × Link k) : ℝ × Link k :=
  (-Real.sinh z.1 * Real.cosh z.1 * inner ℝ u.2 w.2,
    (Real.cosh z.1 / Real.sinh z.1) • (u.1 • w.2 + w.1 • u.2))

def warpedCovDeriv {k : ℕ} (X Y : (ℝ × Link k) → (ℝ × Link k)) (z : ℝ × Link k) :
    ℝ × Link k :=
  fderiv ℝ Y z (X z) + warpedChristoffel z (X z) (Y z)

def lieBracketVec {k : ℕ} (X Y : (ℝ × Link k) → (ℝ × Link k)) (z : ℝ × Link k) :
    ℝ × Link k :=
  fderiv ℝ Y z (X z) - fderiv ℝ X z (Y z)

def warpedRiemann {k : ℕ} (X Y Z : (ℝ × Link k) → (ℝ × Link k)) (z : ℝ × Link k) :
    ℝ × Link k :=
  warpedCovDeriv X (warpedCovDeriv Y Z) z - warpedCovDeriv Y (warpedCovDeriv X Z) z -
    warpedCovDeriv (lieBracketVec X Y) Z z

def warpedSecCurv {k : ℕ} (z u w : ℝ × Link k) : ℝ :=
  warpedMetric z (warpedRiemann (fun _ => u) (fun _ => w) (fun _ => w) z) u /
    (warpedMetric z u u * warpedMetric z w w - warpedMetric z u w ^ 2)

def IsLeviCivitaGeodesic {k : ℕ} (Ω : Set (Link k)) (γ : ℝ → ℝ × Link k) : Prop :=
  ContDiffOn ℝ 2 γ (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ ConeDomain Ω) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv γ) t + warpedChristoffel (γ t) (deriv γ t) (deriv γ t) = 0

def coordFrechetEnergy {k m : ℕ} (q : Fin m → ℝ × Link k) (w : Fin m → ℝ)
    (z : ℝ × Link k) : ℝ :=
  (1 / 2) * ∑ i : Fin m, w i * hypConeDistFormula z (q i) ^ 2

def IsNegGradFlow {k : ℕ} (Ω : Set (Link k)) (F : (ℝ × Link k) → ℝ) (z₀ : ℝ × Link k)
    (T : ℝ) (c : ℝ → ℝ × Link k) : Prop :=
  0 < T ∧ c 0 = z₀ ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, c t ∈ ConeDomain Ω) ∧ ContinuousOn c (Set.Ico 0 T) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ c t ∧
      ∀ u : ℝ × Link k, warpedMetric (c t) (deriv c t) u = -fderiv ℝ F (c t) u

structure Hyperboloid (n : ℕ) where
  /-- Timelike coordinate `y₀ > 0`. -/
  time : ℝ
  /-- Spatial coordinate `y' ∈ ℝ^n`. -/
  space : Link n
  /-- Upper-sheet positivity `y₀ > 0`. -/
  time_pos : 0 < time
  /-- Hyperboloid constraint `y₀² - ‖y'‖² = 1`. -/
  on_shell : time ^ 2 - ‖space‖ ^ 2 = 1

theorem cat0_barycenter_theory {X : Type*} [MetricSpace X] (hX : HasCATZeroComparison X) :
    IsUniquelyGeodesic X ∧
    (HasCATNegOneComparison X → HasCATZeroComparison X) ∧
    (∀ {m : ℕ} (p : Fin m → X) {w : Fin m → ℝ}, IsProbWeights w →
      ∀ b : X, IsFiniteBarycenter p w b →
        (∀ z : X, frechetEnergy p w b + (1 / 2) * dist z b ^ 2 ≤ frechetEnergy p w z) ∧
        ∀ b' : X, IsFiniteBarycenter p w b' → b' = b) ∧
    (∀ {K : Set X}, IsComplete K → IsGeodesicallyConvex K →
      ∀ {m : ℕ} (p : Fin m → X) {w : Fin m → ℝ}, IsProbWeights w →
        (∀ i : Fin m, 0 < w i → p i ∈ K) →
        ∃! b : X, b ∈ K ∧ IsFiniteBarycenter p w b) ∧
    (∀ [MeasurableSpace X] [OpensMeasurableSpace X] (μ : MeasureTheory.Measure X)
        [MeasureTheory.IsProbabilityMeasure μ] {K : Set X},
      K.Nonempty → IsComplete K → IsGeodesicallyConvex K → μ Kᶜ = 0 →
      (∃ x₀ : X, MeasureTheory.Integrable (fun y => dist x₀ y ^ 2) μ) →
      ∃! b : X, b ∈ K ∧ IsMeasureBarycenter μ b) ∧
    (HasCompactConvexExhaustion X →
      ∀ [MeasurableSpace X] [OpensMeasurableSpace X] (μ : MeasureTheory.Measure X)
        [MeasureTheory.IsProbabilityMeasure μ] {S : Set X},
      IsCompact S → μ Sᶜ = 0 → ∃! b : X, IsMeasureBarycenter μ b) ∧
    (∀ {m : ℕ}, m ≤ 2 → ∀ (p : Fin m → X) {w : Fin m → ℝ}, IsProbWeights w →
      ∃! b : X, IsFiniteBarycenter p w b) ∧
    (HasCATZeroComparison (UniformSpace.Completion X) ∧
      IsGeodesicallyConvex (Set.range ((↑) : X → UniformSpace.Completion X)) ∧
      ∀ {m : ℕ} (p : Fin m → X) {w : Fin m → ℝ}, IsProbWeights w →
        ∃! bhat : UniformSpace.Completion X,
          IsFiniteBarycenter (fun i => (p i : UniformSpace.Completion X)) w bhat ∧
          ((∃ b : X, IsFiniteBarycenter p w b) ↔
            bhat ∈ Set.range ((↑) : X → UniformSpace.Completion X))) := by
  sorry

theorem eucCone_metric_axioms {k : ℕ} (Ω : AdmissibleLink k) :
    (∀ z : EucCone Ω, eucConeDistFormula z.toProd z.toProd = 0) ∧
    (∀ z₁ z₂ : EucCone Ω,
      eucConeDistFormula z₁.toProd z₂.toProd = eucConeDistFormula z₂.toProd z₁.toProd) ∧
    (∀ z₁ z₂ z₃ : EucCone Ω, eucConeDistFormula z₁.toProd z₃.toProd ≤
      eucConeDistFormula z₁.toProd z₂.toProd + eucConeDistFormula z₂.toProd z₃.toProd) ∧
    (∀ {z₁ z₂ : EucCone Ω}, eucConeDistFormula z₁.toProd z₂.toProd = 0 → z₁ = z₂) := by
  sorry

instance eucConeMetricSpace {k : ℕ} (Ω : AdmissibleLink k) : MetricSpace (EucCone Ω) where
  dist z₁ z₂ := eucConeDistFormula z₁.toProd z₂.toProd
  dist_self := (eucCone_metric_axioms Ω).1
  dist_comm := (eucCone_metric_axioms Ω).2.1
  dist_triangle := (eucCone_metric_axioms Ω).2.2.1
  eq_of_dist_eq_zero := (eucCone_metric_axioms Ω).2.2.2

theorem mathoverflow_277510_cat0_disproof.{u} :
    ¬ (∀ (X : Type u) [MetricSpace X] [LocallyCompactSpace X],
      (∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y) ∧
        ∀ z : X, dist z (γ (1 / 2)) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) →
        ∀ (n : ℕ) (p : Fin n → X) (w : Fin n → ℝ),
          (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
            ∃ x : X, IsMinOn (fun y : X => ∑ i, w i * dist y (p i) ^ 2) Set.univ x) := by
  sorry

theorem hypCone_metric_axioms {k : ℕ} (Ω : AdmissibleLink k) :
    (∀ z : HypCone Ω, hypConeDistFormula z.toProd z.toProd = 0) ∧
    (∀ z₁ z₂ : HypCone Ω,
      hypConeDistFormula z₁.toProd z₂.toProd = hypConeDistFormula z₂.toProd z₁.toProd) ∧
    (∀ z₁ z₂ z₃ : HypCone Ω, hypConeDistFormula z₁.toProd z₃.toProd ≤
      hypConeDistFormula z₁.toProd z₂.toProd + hypConeDistFormula z₂.toProd z₃.toProd) ∧
    (∀ {z₁ z₂ : HypCone Ω}, hypConeDistFormula z₁.toProd z₂.toProd = 0 → z₁ = z₂) := by
  sorry

instance hypConeMetricSpace {k : ℕ} (Ω : AdmissibleLink k) : MetricSpace (HypCone Ω) where
  dist z₁ z₂ := hypConeDistFormula z₁.toProd z₂.toProd
  dist_self := (hypCone_metric_axioms Ω).1
  dist_comm := (hypCone_metric_axioms Ω).2.1
  dist_triangle := (hypCone_metric_axioms Ω).2.2.1
  eq_of_dist_eq_zero := (hypCone_metric_axioms Ω).2.2.2

theorem hyperboloid_metric_axioms (n : ℕ) :
    (∀ x : Hyperboloid n, Real.arcosh (x.time * x.time - inner ℝ x.space x.space) = 0) ∧
    (∀ x y : Hyperboloid n, Real.arcosh (x.time * y.time - inner ℝ x.space y.space) =
      Real.arcosh (y.time * x.time - inner ℝ y.space x.space)) ∧
    (∀ x y z : Hyperboloid n, Real.arcosh (x.time * z.time - inner ℝ x.space z.space) ≤
      Real.arcosh (x.time * y.time - inner ℝ x.space y.space) +
      Real.arcosh (y.time * z.time - inner ℝ y.space z.space)) ∧
    (∀ {x y : Hyperboloid n},
      Real.arcosh (x.time * y.time - inner ℝ x.space y.space) = 0 → x = y) := by
  sorry

instance hyperboloidMetricSpace (n : ℕ) : MetricSpace (Hyperboloid n) where
  dist x y := Real.arcosh (x.time * y.time - inner ℝ x.space y.space)
  dist_self := (hyperboloid_metric_axioms n).1
  dist_comm := (hyperboloid_metric_axioms n).2.1
  dist_triangle := (hyperboloid_metric_axioms n).2.2.1
  eq_of_dist_eq_zero := (hyperboloid_metric_axioms n).2.2.2

theorem warped_cone_riemannian_and_cat_structure {k : ℕ} (Ω : AdmissibleLink k) :
    IsOpen (ConeDomain Ω.carrier) ∧
    (∃ e : HypCone Ω ≃ₜ ConeDomain Ω.carrier, ∀ z : HypCone Ω, (e z).1 = z.toProd) ∧
    LocallyCompactSpace (HypCone Ω) ∧
    ContractibleSpace (HypCone Ω) ∧
    SimplyConnectedSpace (HypCone Ω) ∧
    ¬ CompleteSpace (HypCone Ω) ∧
    HasCATNegOneComparison (HypCone Ω) ∧
    HasCATZeroComparison (HypCone Ω) ∧
    IsUniquelyGeodesic (HypCone Ω) ∧
    (∀ z₁ z₂ : HypCone Ω,
      dist z₁ z₂ =
        sInf {L : ℝ | ∃ γ : ℝ → ℝ × Link k,
          IsAdmissibleCurve Ω.carrier z₁.toProd z₂.toProd γ ∧ L = warpedCurveLength γ} ∧
      ∃ γ : ℝ → ℝ × Link k, IsLeviCivitaGeodesic Ω.carrier γ ∧
        IsAdmissibleCurve Ω.carrier z₁.toProd z₂.toProd γ ∧
        warpedCurveLength γ = dist z₁ z₂ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, warpedSpeed (γ t) (deriv γ t) = dist z₁ z₂) ∧
        ∀ η : ℝ → ℝ × Link k,
          IsLeviCivitaGeodesic Ω.carrier η → η 0 = z₁.toProd → η 1 = z₂.toProd →
            ∀ t ∈ Set.Icc (0 : ℝ) 1, η t = γ t) ∧
    (∀ z ∈ ConeDomain Ω.carrier, (∀ u : ℝ × Link k, u ≠ 0 → 0 < warpedMetric z u u) ∧
      (∀ X Y : (ℝ × Link k) → (ℝ × Link k),
        warpedCovDeriv X Y z - warpedCovDeriv Y X z = lieBracketVec X Y z) ∧
      (∀ X Y Z : (ℝ × Link k) → (ℝ × Link k), DifferentiableAt ℝ Y z → DifferentiableAt ℝ Z z →
        fderiv ℝ (fun p => warpedMetric p (Y p) (Z p)) z (X z) =
          warpedMetric z (warpedCovDeriv X Y z) (Z z) +
            warpedMetric z (Y z) (warpedCovDeriv X Z z)) ∧
      (∀ u w : ℝ × Link k, 0 < warpedMetric z u u * warpedMetric z w w - warpedMetric z u w ^ 2 →
        -(Real.cosh z.1 / Real.sinh z.1) ^ 2 ≤ warpedSecCurv z u w ∧
        warpedSecCurv z u w ≤ -1 ∧
        warpedSecCurv z u w < 0 ∧
        (k = 1 → warpedSecCurv z u w = -1)) ∧
      (1 ≤ k → ∃ u w : ℝ × Link k,
        0 < warpedMetric z u u * warpedMetric z w w - warpedMetric z u w ^ 2 ∧
        warpedSecCurv z u w = -1) ∧
      (2 ≤ k → ∃ u w : ℝ × Link k,
        0 < warpedMetric z u u * warpedMetric z w w - warpedMetric z u w ^ 2 ∧
        warpedSecCurv z u w = -(Real.cosh z.1 / Real.sinh z.1) ^ 2)) := by
  sorry

theorem riemannian_barycenter_and_exhaustion_disproof {k m : ℕ} (hk : 2 ≤ k) (hm : 3 ≤ m)
    (hmk : m ≤ k + 1) {D s r₀ : ℝ} (hs_gt : jungCriticalDiam m < s) (hs_lt : s < D)
    (hD_lt : D < Real.pi) (hr₀ : 0 < r₀) :
    let _ := hk
    let R : ℝ := s * Real.sqrt (((m : ℝ) - 1) / (2 * (m : ℝ)))
    let c₀ : ℝ := -((Real.cos (s / 2)) ^ (m - 1) * Real.cos R)
    0 < c₀ ∧ Real.pi / 2 < R ∧
    ∃ (Ω : AdmissibleLink k) (p : Fin m → HypCone Ω),
      let w : Fin m → ℝ := fun _ => 1 / (m : ℝ)
      HasBoundedDiam Ω.carrier D ∧
      (∀ ε : ℝ, 0 < ε → ∃ x ∈ Ω.carrier, ∃ y ∈ Ω.carrier, D - ε < dist x y) ∧
      IsProbWeights w ∧
      (∀ i : Fin m, (p i).rad = r₀) ∧
      (∀ i j : Fin m, i ≠ j → dist (p i).dir (p j).dir = s) ∧
      (∀ z : HypCone Ω,
        (1 / 2) * r₀ ^ 2 + c₀ * r₀ * z.rad + (1 / 2) * z.rad ^ 2 ≤ frechetEnergy p w z) ∧
      sInf (Set.range (frechetEnergy p w)) = (1 / 2) * r₀ ^ 2 ∧
      (¬ ∃ x : HypCone Ω, IsFiniteBarycenter p w x) ∧
      (let ms : MeasurableSpace (HypCone Ω) := borel (HypCone Ω)
       ∃ μ : @MeasureTheory.Measure (HypCone Ω) ms,
         @MeasureTheory.IsProbabilityMeasure (HypCone Ω) ms μ ∧
         (∃ S : Set (HypCone Ω), IsCompact S ∧ μ Sᶜ = 0) ∧
         ¬ ∃ x : HypCone Ω, @IsMeasureBarycenter (HypCone Ω) _ ms μ x) ∧
      (¬ ∃ K : Set (HypCone Ω), IsCompact K ∧ IsGeodesicallyConvex K ∧ ∀ i : Fin m, p i ∈ K) ∧
      ¬ HasCompactConvexExhaustion (HypCone Ω) ∧
      (∀ z ∈ ConeDomain Ω.carrier, fderiv ℝ (coordFrechetEnergy (fun i => (p i).toProd) w) z ≠ 0) ∧
      (∀ z₀ ∈ ConeDomain Ω.carrier, ∀ (T : ℝ) (c : ℝ → ℝ × Link k),
        IsNegGradFlow Ω.carrier (coordFrechetEnergy (fun i => (p i).toProd) w) z₀ T c →
        T ≤ Real.log (1 + z₀.1 / (c₀ * r₀))) := by
  sorry

theorem euclidean_cone_and_cosine_criterion {k : ℕ} (Ω : AdmissibleLink k) :
    HasCATZeroComparison (EucCone Ω) ∧
    IsUniquelyGeodesic (EucCone Ω) ∧
    LocallyCompactSpace (EucCone Ω) ∧
    ContractibleSpace (EucCone Ω) ∧
    SimplyConnectedSpace (EucCone Ω) ∧
    ¬ CompleteSpace (EucCone Ω) ∧
    ∀ {m : ℕ}, 1 ≤ m →
      ∀ (u : Fin m → Link k) (r w : Fin m → ℝ)
        (hu : ∀ i : Fin m, u i ∈ Ω.carrier) (hr : ∀ i : Fin m, 0 < r i),
        (∀ i : Fin m, 0 < w i) →
        (∑ i : Fin m, w i) = 1 →
        let pH : Fin m → HypCone Ω := fun i => ⟨r i, u i, hr i, hu i⟩
        let pE : Fin m → EucCone Ω := fun i => ⟨r i, u i, hr i, hu i⟩
        ((∃ x : HypCone Ω, IsFiniteBarycenter pH w x) ↔
          ∃ v ∈ convexHull ℝ (Set.range u), 0 < directionalCosineSum u w r v) ∧
        ((∃ x : EucCone Ω, IsFiniteBarycenter pE w x) ↔
          ∃ v ∈ convexHull ℝ (Set.range u), 0 < directionalCosineSum u w r v) ∧
        ((∃ x : HypCone Ω, IsFiniteBarycenter pH w x) ↔
          ∃ x : EucCone Ω, IsFiniteBarycenter pE w x) ∧
        (∀ x : EucCone Ω, IsFiniteBarycenter pE w x → x.dir ∈ convexHull ℝ (Set.range u) ∧
          x.rad = directionalCosineSum u w r x.dir ∧
          ∀ v ∈ Ω.carrier, directionalCosineSum u w r v ≤ x.rad) := by
  sorry

theorem circumradius_barycenter_exhaustion_iff {k : ℕ} (Ω : AdmissibleLink k) :
    (HasCompactConvexExhaustion (HypCone Ω) ↔ circumradius Ω.carrier ≤ Real.pi / 2) ∧
    (HasCompactConvexExhaustion (EucCone Ω) ↔ circumradius Ω.carrier ≤ Real.pi / 2) ∧
    ((∀ (m : ℕ) (p : Fin m → HypCone Ω) (w : Fin m → ℝ), IsProbWeights w →
        ∃! x : HypCone Ω, IsFiniteBarycenter p w x) ↔
      circumradius Ω.carrier ≤ Real.pi / 2) ∧
    ((∀ (m : ℕ) (p : Fin m → EucCone Ω) (w : Fin m → ℝ), IsProbWeights w →
        ∃! x : EucCone Ω, IsFiniteBarycenter p w x) ↔
      circumradius Ω.carrier ≤ Real.pi / 2) ∧
    ((∀ S : Set (HypCone Ω), IsCompact S →
        ∃ K : Set (HypCone Ω), IsCompact K ∧ IsGeodesicallyConvex K ∧ S ⊆ K) ↔
      circumradius Ω.carrier ≤ Real.pi / 2) ∧
    (Real.pi / 2 < circumradius Ω.carrier →
      ∀ (r₀ : ℝ) (hr₀ : 0 < r₀),
        ∃ (m : ℕ) (u : Fin m → Link k) (w : Fin m → ℝ) (c₀ : ℝ),
          1 ≤ m ∧ m ≤ k + 1 ∧ 0 < c₀ ∧ IsProbWeights w ∧
          ∃ hu : ∀ i : Fin m, u i ∈ Ω.carrier,
            (∀ v ∈ Ω.carrier, ∑ i : Fin m, w i * Real.cos (dist v (u i)) ≤ -c₀) ∧
            (¬ ∃ x : HypCone Ω, IsFiniteBarycenter (fun i => ⟨r₀, u i, hr₀, hu i⟩) w x) ∧
            (¬ ∃ x : EucCone Ω, IsFiniteBarycenter (fun i => ⟨r₀, u i, hr₀, hu i⟩) w x)) := by
  sorry

theorem jung_critical_diameter_and_support_staircase :
    jungCriticalDiam 2 = Real.pi ∧
    jungCriticalDiam 3 = Real.pi * (Real.sqrt 3 / 2) ∧
    (∀ m₁ m₂ : ℕ, 2 ≤ m₁ → m₁ < m₂ → jungCriticalDiam m₂ < jungCriticalDiam m₁) ∧
    Filter.Tendsto jungCriticalDiam Filter.atTop (nhds (Real.pi / Real.sqrt 2)) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ (Ω : AdmissibleLink k) {D : ℝ},
      HasBoundedDiam Ω.carrier D → D ≤ jungCriticalDiam (k + 1) →
      circumradius Ω.carrier ≤ Real.pi / 2 ∧
      HasCompactConvexExhaustion (HypCone Ω) ∧
      HasCompactConvexExhaustion (EucCone Ω) ∧
      (∀ (m : ℕ) (p : Fin m → HypCone Ω) (w : Fin m → ℝ), IsProbWeights w →
        ∃! x : HypCone Ω, IsFiniteBarycenter p w x) ∧
      (∀ (m : ℕ) (p : Fin m → EucCone Ω) (w : Fin m → ℝ), IsProbWeights w →
        ∃! x : EucCone Ω, IsFiniteBarycenter p w x)) ∧
    (∀ (Ω : AdmissibleLink 1), circumradius Ω.carrier ≤ Real.pi / 2 ∧
      HasCompactConvexExhaustion (HypCone Ω) ∧
      (∀ (m : ℕ) (p : Fin m → HypCone Ω) (w : Fin m → ℝ), IsProbWeights w →
        ∃! x : HypCone Ω, IsFiniteBarycenter p w x)) ∧
    (∀ (k m : ℕ), 3 ≤ m → m ≤ k + 1 → ∀ (D : ℝ),
      jungCriticalDiam m < D → D ≤ jungCriticalDiam (m - 1) → D < Real.pi →
      (∀ (Ω : AdmissibleLink k), HasBoundedDiam Ω.carrier D →
        ∀ (ℓ : ℕ), ℓ ≤ m - 1 →
          (∀ (p : Fin ℓ → HypCone Ω) (w : Fin ℓ → ℝ), IsProbWeights w →
            ∃! x : HypCone Ω, IsFiniteBarycenter p w x) ∧
          (∀ (p : Fin ℓ → EucCone Ω) (w : Fin ℓ → ℝ), IsProbWeights w →
            ∃! x : EucCone Ω, IsFiniteBarycenter p w x)) ∧
      (∃ (Ω : AdmissibleLink k) (u : Fin m → Link k), HasBoundedDiam Ω.carrier D ∧
        (∀ ε : ℝ, 0 < ε → ∃ x ∈ Ω.carrier, ∃ y ∈ Ω.carrier, D - ε < dist x y) ∧
        ∃ hu : ∀ i : Fin m, u i ∈ Ω.carrier,
          (¬ ∃ x : HypCone Ω,
            IsFiniteBarycenter (fun i => ⟨1, u i, zero_lt_one, hu i⟩) (fun _ => 1 / (m : ℝ)) x) ∧
          (¬ ∃ x : EucCone Ω,
            IsFiniteBarycenter (fun i => ⟨1, u i, zero_lt_one, hu i⟩)
              (fun _ => 1 / (m : ℝ)) x))) := by
  sorry

theorem hyperbolic_convex_open_barycenter (n : ℕ) :
    HasCATNegOneComparison (Hyperboloid n) ∧
    HasCATZeroComparison (Hyperboloid n) ∧
    IsUniquelyGeodesic (Hyperboloid n) ∧
    LocallyCompactSpace (Hyperboloid n) ∧
    ContractibleSpace (Hyperboloid n) ∧
    SimplyConnectedSpace (Hyperboloid n) ∧
    (let B : Set (Hyperboloid n) := {y | y.time < 2}
     B.Nonempty ∧ IsOpen B ∧ IsGeodesicallyConvex B ∧ (1 ≤ n → ¬ IsComplete B)) ∧
    ∀ U : Set (Hyperboloid n), U.Nonempty → IsOpen U → IsGeodesicallyConvex U →
      HasCATNegOneComparison U ∧
      HasCATZeroComparison U ∧
      IsUniquelyGeodesic U ∧
      HasCompactConvexExhaustion U ∧
      (∀ (m : ℕ) (p : Fin m → U) (w : Fin m → ℝ), IsProbWeights w →
        ∃! x : U, IsFiniteBarycenter p w x) ∧
      (let ms : MeasurableSpace U := borel U
       ∀ μ : @MeasureTheory.Measure U ms, @MeasureTheory.IsProbabilityMeasure U ms μ →
        (∃ S : Set U, IsCompact S ∧ μ Sᶜ = 0) →
        ∃! x : U, @IsMeasureBarycenter U _ ms μ x) := by
  sorry

end

end Mathoverflow277510

end
