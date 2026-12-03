module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Barycenters and Compact Convex Exhaustions on Incomplete Uniquely Geodesic Spaces

We resolve MathOverflow question 277510 (seub, July 2017) on the existence of Frechet--Karcher
barycenters and compact geodesically convex exhaustions on possibly incomplete, simply connected,
uniquely geodesic Riemannian manifolds without boundary of strictly negative sectional curvature,
as well as on locally compact uniquely geodesic `CAT(0)` metric spaces.

Main results:
1. (`warped_cone_riemannian_and_cat_structure`, `riemannian_barycenter_and_exhaustion_disproof`)
   For every manifold dimension `n = k + 1 ≥ 3`, the incomplete, smoothly contractible (hence
   simply connected), open warped-product manifold `X_Ω = (0, ∞) × Ω` over an open regular
   `k`-simplex `Ω ⊂ ℝ^k` of diameter `D ∈ (π √(n / (2 (n - 1))), π)` with real-analytic metric
   `g = dr² + sinh²(r) |dv|²` has strictly negative sectional curvature `-coth²(r) ≤ K ≤ -1 < 0`
   on every tangent 2-plane, exact intrinsic `C¹` arc-length metric
   `arcosh(cosh r₁ cosh r₂ - sinh r₁ sinh r₂ cos |v₁ - v₂|)`, unique constant-speed minimizing
   geodesics and unique `C²` Levi-Civita geodesics, and satisfies both global `CAT(-1)` and global
   `CAT(0)` comparison; yet an explicit uniform finitely supported probability measure (of size
   `n`, and of size `3` in every dimension `n ≥ 3` when `D ∈ ((√3 / 2) π, π)`) admits no
   barycenter, no Riemannian critical point, and no enclosing compact geodesically convex subset,
   `X_Ω` admits no compact geodesically convex exhaustion, and every negative Riemannian
   gradient-flow trajectory escapes toward `r → 0⁺` in strictly finite time
   `T ≤ log (1 + r(0) / (c₀ r₀))`.
2. (`euclidean_cone_and_cosine_criterion`, `mathoverflow_277510_cat0_disproof`) The punctured
   Euclidean cone `C₀*(Ω)` over the same link is a locally compact, contractible, incomplete,
   uniquely geodesic `CAT(0)` metric space refuting finite-barycenter existence across every
   universe level, and for every finitely supported measure `∑ᵢ wᵢ δ_{(rᵢ, uᵢ)}` (`wᵢ > 0`,
   `∑ᵢ wᵢ = 1`) existence of a barycenter in `X_Ω` and in `C₀*(Ω)` are both equivalent to the
   curvature-independent condition `∃ v ∈ convexHull ℝ (range u), 0 < ∑ᵢ wᵢ rᵢ cos |v - uᵢ|`.
3. (`circumradius_barycenter_exhaustion_iff`) For every `n = k + 1 ≥ 2` and every admissible open
   convex link `Ω ⊂ ℝ^k` of strict diameter `< π`, finite-barycenter existence, compact convex
   enclosure of finite subsets, and compact geodesically convex exhaustion (on both `X_Ω` and
   `C₀*(Ω)`) are all equivalent to the sharp Euclidean circumradius inequality
   `circumradius Ω ≤ π / 2`, with counterexamples supported on at most `n` points whenever
   `circumradius Ω > π / 2`.
4. (`jung_critical_diameter_and_support_staircase`) Jung's bound yields the exact critical link
   diameter `D_*(n) = π √(n / (2 (n - 1)))` across all dimensions `n ≥ 2` (so every `n = 2` cone
   admits compact convex exhaustion and unique barycenters), universal `1`- and `2`-point
   barycenter existence in all `CAT(0)` spaces, and an infinite support-size staircase: for every
   `m ≥ 3`, `n ≥ m`, and `D ∈ (D_*(m), D_*(m - 1)]`, every measure supported on at most `m - 1`
   points has a unique barycenter whereas an explicit uniform `m`-point measure has none.
5. (`cat0_barycenter_theory`, `hyperbolic_convex_open_barycenter`) General `CAT(0)` variance
   inequality, uniqueness, global existence inside complete geodesically convex subsets (for both
   finite and Borel probability measures), and metric-completion criterion, together with the
   constant-curvature `H^n` (`K = -1`) counterpart showing that every nonempty open geodesically
   convex subset of `H^n` admits a compact geodesically convex exhaustion and unique barycenters.
-/

@[expose] public section

namespace Mathoverflow277510

noncomputable section

/-- Global `CAT(0)` comparison for a metric space: every pair of points is joined by a
constant-speed geodesic on `[0, 1]` whose midpoint satisfies the Bruhat--Tits squared-distance
comparison inequality against every third point. -/
def HasCATZeroComparison (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y) ∧
    ∀ z : X, dist z (γ (1 / 2)) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4

/-- Global `CAT(-1)` comparison for a metric space: every pair of points is joined by a
constant-speed geodesic on `[0, 1]` whose midpoint satisfies the hyperbolic cosine comparison
inequality against every third point. -/
def HasCATNegOneComparison (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y) ∧
    ∀ z : X, 2 * Real.cosh (dist x y / 2) * Real.cosh (dist z (γ (1 / 2))) ≤
      Real.cosh (dist z x) + Real.cosh (dist z y)

/-- Constant-speed minimizing geodesic segment on `[0, 1]` from `x` to `y`. -/
def IsUnitGeodesic {X : Type*} [MetricSpace X] (x y : X) (γ : ℝ → X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y

/-- A metric space is uniquely geodesic if every pair of points is joined by a constant-speed
minimizing geodesic on `[0, 1]` that is unique on `[0, 1]`. -/
def IsUniquelyGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, (∃ γ : ℝ → X, IsUnitGeodesic x y γ) ∧
    ∀ γ₁ γ₂ : ℝ → X, IsUnitGeodesic x y γ₁ → IsUnitGeodesic x y γ₂ →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₁ t = γ₂ t

/-- Geodesic convexity of a subset `K` of a metric space: every constant-speed minimizing
geodesic between two points of `K` stays inside `K` on `[0, 1]`. -/
def IsGeodesicallyConvex {X : Type*} [MetricSpace X] (K : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ∀ γ : ℝ → X, IsUnitGeodesic x y γ → ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ K

/-- Exhaustion of a metric space by compact geodesically convex subsets
`K₀ ⊆ int(K₁) ⊆ K₁ ⊆ int(K₂) ⊆ ⋯` with `⋃ⱼ Kⱼ = X`. -/
def HasCompactConvexExhaustion (X : Type*) [MetricSpace X] : Prop :=
  ∃ K : ℕ → Set X,
    (∀ j : ℕ, IsCompact (K j) ∧ IsGeodesicallyConvex (K j) ∧ K j ⊆ interior (K (j + 1))) ∧
    (⋃ j : ℕ, K j) = Set.univ

/-- Probability simplex condition on finite weights `w : Fin m → ℝ`. -/
def IsProbWeights {m : ℕ} (w : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, 0 ≤ w i) ∧ (∑ i : Fin m, w i) = 1

/-- Frechet energy `f(x) = (1 / 2) ∑ᵢ wᵢ d(x, pᵢ)²` of a finitely supported measure. -/
def frechetEnergy {X : Type*} [MetricSpace X] {m : ℕ} (p : Fin m → X) (w : Fin m → ℝ)
    (x : X) : ℝ :=
  (1 / 2) * ∑ i : Fin m, w i * dist x (p i) ^ 2

/-- A global minimizer of `frechetEnergy p w` on `X`. -/
def IsFiniteBarycenter {X : Type*} [MetricSpace X] {m : ℕ} (p : Fin m → X) (w : Fin m → ℝ)
    (x : X) : Prop :=
  IsMinOn (frechetEnergy p w) Set.univ x

/-- Frechet energy `f(x) = (1 / 2) ∫ d(x, y)² dμ(y)` of a Borel probability measure `μ`. -/
def measureFrechetEnergy {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (x : X) : ℝ :=
  (1 / 2) * ∫ y : X, dist x y ^ 2 ∂μ

/-- A global minimizer of `measureFrechetEnergy μ` on `X`. -/
def IsMeasureBarycenter {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (x : X) : Prop :=
  IsMinOn (measureFrechetEnergy μ) Set.univ x

/-- Standard `k`-dimensional Euclidean link space `ℝ^k`. -/
abbrev Link (k : ℕ) : Type := EuclideanSpace ℝ (Fin k)

/-- An admissible flat link `Ω ⊂ ℝ^k`: a nonempty open convex domain of strict diameter `< π`. -/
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

/-- Upper diameter bound `∀ u ∈ Ω, ∀ v ∈ Ω, dist u v ≤ D`. -/
def HasBoundedDiam {k : ℕ} (Ω : Set (Link k)) (D : ℝ) : Prop :=
  ∀ u ∈ Ω, ∀ v ∈ Ω, dist u v ≤ D

/-- Euclidean circumradius (Chebyshev radius) `inf {R ≥ 0 | ∃ c, Ω ⊆ closedBall c R}`. -/
def circumradius {k : ℕ} (Ω : Set (Link k)) : ℝ :=
  sInf {R : ℝ | 0 ≤ R ∧ ∃ c : Link k, ∀ v ∈ Ω, dist v c ≤ R}

/-- Exact Jung critical link diameter `D_*(m) = π √(m / (2 (m - 1)))` for `m ≥ 2`. -/
def jungCriticalDiam (m : ℕ) : ℝ :=
  Real.pi * Real.sqrt ((m : ℝ) / (2 * ((m : ℝ) - 1)))

/-- Weighted directional cosine functional `G(v) = ∑ᵢ wᵢ rᵢ cos(dist v uᵢ)` on the link. -/
def directionalCosineSum {k m : ℕ} (u : Fin m → Link k) (w r : Fin m → ℝ) (v : Link k) : ℝ :=
  ∑ i : Fin m, w i * r i * Real.cos (dist v (u i))

/-- Open warped-product coordinate domain `(0, ∞) × Ω ⊂ ℝ × ℝ^k`. -/
def ConeDomain {k : ℕ} (Ω : Set (Link k)) : Set (ℝ × Link k) :=
  Set.Ioi (0 : ℝ) ×ˢ Ω

/-- Point of the smooth strictly negatively curved hyperbolic warped cone `X_Ω = (0, ∞) × Ω`
over an admissible link `Ω ⊂ ℝ^k` (of manifold dimension `n = k + 1`). -/
structure HypCone {k : ℕ} (Ω : AdmissibleLink k) where
  /-- Radial coordinate `r > 0`. -/
  rad : ℝ
  /-- Link coordinate `v ∈ Ω`. -/
  dir : Link k
  /-- Strict positivity of the radial coordinate. -/
  rad_pos : 0 < rad
  /-- Membership of the link coordinate in `Ω`. -/
  dir_mem : dir ∈ Ω.carrier

/-- Underlying coordinate pair `(r, v) ∈ (0, ∞) × Ω` of a point of `HypCone Ω`. -/
def HypCone.toProd {k : ℕ} {Ω : AdmissibleLink k} (z : HypCone Ω) : ℝ × Link k :=
  (z.rad, z.dir)

/-- Closed-form hyperbolic warped-cone distance
`arcosh(cosh r₁ cosh r₂ - sinh r₁ sinh r₂ cos |v₁ - v₂|)`. -/
def hypConeDistFormula {k : ℕ} (z₁ z₂ : ℝ × Link k) : ℝ :=
  Real.arcosh (Real.cosh z₁.1 * Real.cosh z₂.1 -
    Real.sinh z₁.1 * Real.sinh z₂.1 * Real.cos (dist z₁.2 z₂.2))

/-- Point of the punctured Euclidean `CAT(0)` cone `C₀*(Ω) = (0, ∞) × Ω`. -/
structure EucCone {k : ℕ} (Ω : AdmissibleLink k) where
  /-- Radial coordinate `r > 0`. -/
  rad : ℝ
  /-- Link coordinate `v ∈ Ω`. -/
  dir : Link k
  /-- Strict positivity of the radial coordinate. -/
  rad_pos : 0 < rad
  /-- Membership of the link coordinate in `Ω`. -/
  dir_mem : dir ∈ Ω.carrier

/-- Underlying coordinate pair `(r, v) ∈ (0, ∞) × Ω` of a point of `EucCone Ω`. -/
def EucCone.toProd {k : ℕ} {Ω : AdmissibleLink k} (z : EucCone Ω) : ℝ × Link k :=
  (z.rad, z.dir)

/-- Closed-form Euclidean cone distance `√(r₁² + r₂² - 2 r₁ r₂ cos |v₁ - v₂|)`. -/
def eucConeDistFormula {k : ℕ} (z₁ z₂ : ℝ × Link k) : ℝ :=
  Real.sqrt (z₁.1 ^ 2 + z₂.1 ^ 2 - 2 * z₁.1 * z₂.1 * Real.cos (dist z₁.2 z₂.2))

/-- Real-analytic warped-product Riemannian metric tensor `g_z(u, w) = u_r w_r + sinh²(r) ⟨u', w'⟩`
on `ConeDomain Ω = (0, ∞) × Ω ⊂ ℝ × ℝ^k`. -/
def warpedMetric {k : ℕ} (z u w : ℝ × Link k) : ℝ :=
  u.1 * w.1 + Real.sinh z.1 ^ 2 * inner ℝ u.2 w.2

/-- Instantaneous Riemannian speed `‖u‖_{g_z} = √(g_z(u, u))`. -/
def warpedSpeed {k : ℕ} (z u : ℝ × Link k) : ℝ :=
  Real.sqrt (warpedMetric z u u)

/-- Riemannian arc length `∫₀¹ ‖γ'(t)‖_{g_{γ(t)}} dt` of a curve `γ : [0, 1] → (0, ∞) × Ω`. -/
def warpedCurveLength {k : ℕ} (γ : ℝ → ℝ × Link k) : ℝ :=
  ∫ t in (0 : ℝ)..1, warpedSpeed (γ t) (deriv γ t)

/-- Admissible `C¹` curve in `ConeDomain Ω` joining `z₁` to `z₂` on `[0, 1]`. -/
def IsAdmissibleCurve {k : ℕ} (Ω : Set (Link k)) (z₁ z₂ : ℝ × Link k)
    (γ : ℝ → ℝ × Link k) : Prop :=
  ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ ConeDomain Ω) ∧
    γ 0 = z₁ ∧ γ 1 = z₂

/-- Christoffel bilinear form `Γ_z(u, w)` of the warped-product metric `dr² + sinh²(r) |dv|²`. -/
def warpedChristoffel {k : ℕ} (z u w : ℝ × Link k) : ℝ × Link k :=
  (-Real.sinh z.1 * Real.cosh z.1 * inner ℝ u.2 w.2,
    (Real.cosh z.1 / Real.sinh z.1) • (u.1 • w.2 + w.1 • u.2))

/-- Levi-Civita covariant derivative `(∇_X Y)(z) = DY(z)(X(z)) + Γ_z(X(z), Y(z))` on
`ConeDomain Ω`. -/
def warpedCovDeriv {k : ℕ} (X Y : (ℝ × Link k) → (ℝ × Link k)) (z : ℝ × Link k) :
    ℝ × Link k :=
  fderiv ℝ Y z (X z) + warpedChristoffel z (X z) (Y z)

/-- Lie bracket `[X, Y](z) = DY(z)(X(z)) - DX(z)(Y(z))` of vector fields on `ℝ × ℝ^k`. -/
def lieBracketVec {k : ℕ} (X Y : (ℝ × Link k) → (ℝ × Link k)) (z : ℝ × Link k) :
    ℝ × Link k :=
  fderiv ℝ Y z (X z) - fderiv ℝ X z (Y z)

/-- Riemann curvature endomorphism `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X, Y]} Z`. -/
def warpedRiemann {k : ℕ} (X Y Z : (ℝ × Link k) → (ℝ × Link k)) (z : ℝ × Link k) :
    ℝ × Link k :=
  warpedCovDeriv X (warpedCovDeriv Y Z) z - warpedCovDeriv Y (warpedCovDeriv X Z) z -
    warpedCovDeriv (lieBracketVec X Y) Z z

/-- Sectional curvature `K_z(u, w) = g_z(R(u, w) w, u) / (g_z(u, u) g_z(w, w) - g_z(u, w)²)` of
the tangent 2-plane spanned by `u` and `w` at `z ∈ ConeDomain Ω` (following the standard
`R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X, Y]} Z` convention in which `K = -1` on `H^n`). -/
def warpedSecCurv {k : ℕ} (z u w : ℝ × Link k) : ℝ :=
  warpedMetric z (warpedRiemann (fun _ => u) (fun _ => w) (fun _ => w) z) u /
    (warpedMetric z u u * warpedMetric z w w - warpedMetric z u w ^ 2)

/-- A `C²` Levi-Civita geodesic `γ : [0, 1] → ConeDomain Ω` solving `γ'' + Γ_γ(γ', γ') = 0`. -/
def IsLeviCivitaGeodesic {k : ℕ} (Ω : Set (Link k)) (γ : ℝ → ℝ × Link k) : Prop :=
  ContDiffOn ℝ 2 γ (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ ConeDomain Ω) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv γ) t + warpedChristoffel (γ t) (deriv γ t) (deriv γ t) = 0

/-- Coordinate Frechet energy `F(z) = (1 / 2) ∑ᵢ wᵢ d_g(z, qᵢ)²` on `ConeDomain Ω`. -/
def coordFrechetEnergy {k m : ℕ} (q : Fin m → ℝ × Link k) (w : Fin m → ℝ)
    (z : ℝ × Link k) : ℝ :=
  (1 / 2) * ∑ i : Fin m, w i * hypConeDistFormula z (q i) ^ 2

/-- Trajectory `c : [0, T) → ConeDomain Ω` of the negative Riemannian gradient flow
`c'(t) = -grad_g F(c(t))`, expressed intrinsically via `g_{c(t)}(c'(t), u) = -dF_{c(t)}(u)`. -/
def IsNegGradFlow {k : ℕ} (Ω : Set (Link k)) (F : (ℝ × Link k) → ℝ) (z₀ : ℝ × Link k)
    (T : ℝ) (c : ℝ → ℝ × Link k) : Prop :=
  0 < T ∧ c 0 = z₀ ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, c t ∈ ConeDomain Ω) ∧ ContinuousOn c (Set.Ico 0 T) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ c t ∧
      ∀ u : ℝ × Link k, warpedMetric (c t) (deriv c t) u = -fderiv ℝ F (c t) u

/-- Upper-sheet Minkowski hyperboloid model of constant-curvature `(-1)` hyperbolic `n`-space
`H^n = {(y₀, y') ∈ ℝ × ℝ^n | y₀ > 0, y₀² - ‖y'‖² = 1}`. -/
structure Hyperboloid (n : ℕ) where
  /-- Timelike coordinate `y₀ > 0`. -/
  time : ℝ
  /-- Spatial coordinate `y' ∈ ℝ^n`. -/
  space : Link n
  /-- Upper-sheet positivity `y₀ > 0`. -/
  time_pos : 0 < time
  /-- Hyperboloid constraint `y₀² - ‖y'‖² = 1`. -/
  on_shell : time ^ 2 - ‖space‖ ^ 2 = 1

/-! ### Section 1: General `CAT(-1)` and `CAT(0)` Barycenter Theory -/

private lemma aux0 {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx; rw [hasDerivAt_iff_tendsto_slope]
  have hcont : ContinuousAt (fun y : ℝ => 1 / (Real.sqrt y + Real.sqrt x)) x :=
    continuousAt_const.div (Real.continuous_sqrt.continuousAt.add continuousAt_const)
      (by linarith only [hsx])
  have hlim : Filter.Tendsto (fun y : ℝ => 1 / (Real.sqrt y + Real.sqrt x))
      (nhdsWithin x {x}ᶜ) (nhds (1 / (2 * Real.sqrt x))) := by
    have h2 : Real.sqrt x + Real.sqrt x = 2 * Real.sqrt x := by ring
    exact h2 ▸ hcont.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx), self_mem_nhdsWithin] with y hy hne
  have hyx : y ≠ x := hne
  have hsum : Real.sqrt y + Real.sqrt x ≠ 0 := by linarith only [Real.sqrt_pos.mpr hy, hsx]
  have hdiff : (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) = y - x := by
    nlinarith only [Real.sq_sqrt (le_of_lt hy), Real.sq_sqrt hx.le]
  simp only [slope_def_field]
  rw [div_eq_div_iff hsum (sub_ne_zero.mpr hyx), one_mul, ← hdiff, mul_comm]

private lemma aux1 {x : ℝ} (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x := by
  have hexp : HasDerivAt Real.exp (Real.exp (Real.log x)) (Real.log x) :=
    Real.hasDerivAt_exp (Real.log x)
  rw [Real.exp_log hx] at hexp
  exact hexp.of_local_left_inverse (Real.continuousAt_log hx.ne') hx.ne'
    (by filter_upwards [Ioi_mem_nhds hx] with y hy; exact Real.exp_log hy)

private lemma arcosh_one : Real.arcosh 1 = 0 := by simp [Real.arcosh]

private lemma aux2 {x : ℝ} (hx : 1 < x) : 0 < Real.arcosh x :=
  Real.log_pos (by
    have hs : 0 < Real.sqrt (x ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith only [hx])
    linarith only [hx, hs])

private lemma aux3 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Real.cosh a = Real.cosh b) : a = b := by
  rw [← Real.arcosh_cosh ha, h, Real.arcosh_cosh hb]

private lemma aux4 {a : ℝ} (h : Real.cosh a = 1) : a = 0 :=
  abs_eq_zero.mp (aux3 (abs_nonneg a) le_rfl (by rw [Real.cosh_abs, h, Real.cosh_zero]))

private lemma aux5 {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : Continuous f) (h1 : ∀ a : α, 1 ≤ f a) : Continuous (fun a => Real.arcosh (f a)) :=
  Continuous.log (hf.add (((hf.pow 2).sub continuous_const).sqrt)) fun a =>
    (add_pos_of_pos_of_nonneg (lt_of_lt_of_le zero_lt_one (h1 a)) (Real.sqrt_nonneg _)).ne'

private lemma aux6 {x : ℝ} (hx : 1 < x) :
    HasDerivAt Real.arcosh (Real.sqrt (x ^ 2 - 1))⁻¹ x := by
  have hsq : 0 < x ^ 2 - 1 := by nlinarith only [hx]
  have hs : 0 < Real.sqrt (x ^ 2 - 1) := Real.sqrt_pos.mpr hsq
  have hsum : 0 < x + Real.sqrt (x ^ 2 - 1) := by linarith only [hx, hs]
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 - 1) (2 * x) x :=
    (((hasDerivAt_id x).pow 2).sub_const 1).congr_deriv (by simp [id])
  have h2 := (hasDerivAt_id x).add ((aux0 hsq).comp x h1)
  exact ((aux1 hsum).comp x h2).congr_deriv (by
    field_simp [hsum.ne', hs.ne']; ring)

private lemma lc_ode_alg {k : ℕ} {z : ℝ × Link k} {w : Link k} {y0 y0p a s l : ℝ}
    (hc : Real.cosh z.1 = y0) (hsh : Real.sinh z.1 = s) (hw : ‖w‖ = l)
    (hs : s ≠ 0) (hl : l ≠ 0) :
    ((y0 * a ^ 2 / s ^ 3,
      (-2 * (y0 / s) * (y0p / s) * (a / s ^ 2) / l) • w) : ℝ × Link k) +
      warpedChristoffel z (y0p / s, (a / s ^ 2 / l) • w)
        (y0p / s, (a / s ^ 2 / l) • w) = 0 := by
  unfold warpedChristoffel; rw [hc, hsh]; refine Prod.ext ?_ ?_
  · dsimp only [Prod.fst_add, Prod.fst_zero]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hw]
    field_simp [hs, hl]; ring
  · dsimp only [Prod.snd_add, Prod.snd_zero]
    rw [smul_smul, ← add_smul, smul_smul, ← add_smul]
    convert zero_smul ℝ w; field_simp [hs, hl]; ring

private lemma lc_speed_alg {k : ℕ} {z : ℝ × Link k} {w : Link k} {a s b l d : ℝ}
    (hsh : Real.sinh z.1 = s) (hw : ‖w‖ = l) (hs : s ≠ 0) (hl : l ≠ 0) (hd : 0 ≤ d)
    (hsq : (a / s) ^ 2 + b ^ 2 / s ^ 2 = d ^ 2) :
    warpedSpeed z (a / s, (b / s ^ 2 / l) • w) = d := by
  unfold warpedSpeed warpedMetric; rw [hsh, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hw]
  have hv : a / s * (a / s) + s ^ 2 * (b / s ^ 2 / l * (b / s ^ 2 / l * l ^ 2)) = d ^ 2 := by
    rw [← hsq]; field_simp [hs, hl]
  rw [hv, Real.sqrt_sq hd]

private lemma pderiv_eq {k : ℕ} {f : ℝ → ℝ × Link k} {v : ℝ × Link k} {t : ℝ}
    (h : HasDerivAt f v t) : deriv f t = v := h.deriv

private lemma aux7 {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {S : Set E}
    (hne : S.Nonempty) (hconv : Convex ℝ S) : ContractibleSpace S := by
  obtain ⟨p₀, hp₀⟩ := hne
  exact ⟨⟨{
    toFun := ⟨fun _ => PUnit.unit, continuous_const⟩
    invFun := ⟨fun _ => ⟨p₀, hp₀⟩, continuous_const⟩
    left_inv := ⟨{
      toFun := fun tx => ⟨(1 - (tx.1 : ℝ)) • p₀ + (tx.1 : ℝ) • tx.2.1,
        hconv hp₀ tx.2.2 (sub_nonneg.mpr tx.1.2.2) tx.1.2.1 (by ring)⟩
      continuous_toFun := Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            continuous_const).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp continuous_snd))) _
      map_zero_left := fun x => by ext1; simp
      map_one_left := fun x => by ext1; simp }⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩

private lemma aux8 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {df : E} {dg : F} {x : ℝ}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) :
    HasDerivAt (fun t => (f t, g t)) (df, dg) x :=
  (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt.congr_deriv (by simp)

private lemma p_hasDprodr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {df : E} {dg : F}
    {s : Set ℝ} {x : ℝ} (hf : HasDerivWithinAt f df s x) (hg : HasDerivWithinAt g dg s x) :
    HasDerivWithinAt (fun t => (f t, g t)) (df, dg) s x :=
  (hf.hasFDerivWithinAt.prodMk hg.hasFDerivWithinAt).hasDerivWithinAt.congr_deriv (by simp)

private lemma aux9 {X E : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {s : Set X} {f g : X → E}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => inner ℝ (f x) (g x)) s := by
  have heq : (fun x => inner ℝ (f x) (g x)) =
      fun x => ((‖f x + g x‖ ^ 2 - ‖f x‖ ^ 2 - ‖g x‖ ^ 2) / 2) := by
    ext x; rw [@norm_add_sq_real E]; ring
  rw [heq]; exact ((((hf.add hg).norm.pow 2).sub (hf.norm.pow 2)).sub (hg.norm.pow 2)).div_const 2

private lemma aux10 {k m : ℕ} (hm : 1 ≤ m) (u : Fin m → Link k) :
    let Δ : Set (Fin m → ℝ) := {α | (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1}
    let P : Set (Link k) := (fun α : Fin m → ℝ => ∑ i, α i • u i) '' Δ
    Δ.Nonempty ∧ IsCompact Δ ∧ Convex ℝ Δ ∧ P = convexHull ℝ (Set.range u) ∧
      P.Nonempty ∧ IsCompact P ∧ Convex ℝ P ∧ (∀ i : Fin m, u i ∈ P) := by
  intro Δ P
  let i₀ : Fin m := ⟨0, lt_of_lt_of_le Nat.zero_lt_one hm⟩
  have hsingle : ∀ i : Fin m, Pi.single i (1 : ℝ) ∈ Δ := fun i =>
    ⟨fun j => by by_cases h : j = i <;> simp [h], by simp⟩
  have hΔc : IsCompact Δ := Metric.isCompact_iff_isClosed_bounded.mpr ⟨by
    have h : Δ = (⋂ i : Fin m, {α | 0 ≤ α i}) ∩ {α | ∑ i : Fin m, α i = 1} := by ext α; simp [Δ]
    exact h ▸ (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const),
    isBounded_iff_forall_norm_le.mpr ⟨1, fun α hα => (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      fun i => by
        rw [Real.norm_of_nonneg (hα.1 i), ← hα.2]
        exact Finset.single_le_sum (fun j _ => hα.1 j) (Finset.mem_univ i)⟩⟩
  have hΔv : Convex ℝ Δ := fun α hα β hβ a b ha hb hab =>
    ⟨fun i => add_nonneg (mul_nonneg ha (hα.1 i)) (mul_nonneg hb (hβ.1 i)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hα.2, hβ.2, mul_one, hab]⟩
  have hΦc : Continuous (fun α : Fin m → ℝ => ∑ i, α i • u i) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have hPv : Convex ℝ P := by
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ a b ha hb hab
    exact ⟨a • α + b • β, hΔv hα hβ ha hb hab, by
      simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]⟩
  have huP : ∀ i : Fin m, u i ∈ P := fun i => ⟨Pi.single i 1, hsingle i, by simp [Pi.single_apply]⟩
  have hPeq : P = convexHull ℝ (Set.range u) := Set.Subset.antisymm
    (by rintro _ ⟨α, hα, rfl⟩
        exact (convex_convexHull ℝ (Set.range u)).sum_mem (fun i _ => hα.1 i) hα.2
          fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
    (convexHull_min (by rintro _ ⟨i, rfl⟩; exact huP i) hPv)
  exact ⟨⟨_, hsingle i₀⟩, hΔc, hΔv, hPeq, ⟨u i₀, huP i₀⟩, hΔc.image hΦc, hPv, huP⟩

private lemma aux11 {a b L m : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L) (hm : 0 ≤ m) (hab_le : |a - b| ≤ L) (hL_le : L ≤ a + b)
    (hcosh : 2 * Real.cosh (L / 2) * Real.cosh m ≤ Real.cosh a + Real.cosh b) :
    m ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 - L ^ 2 / 4 := by
  have hsinc : ∀ {x y : ℝ}, 0 < x → x ≤ y → Real.sinh x / (2 * x) ≤ Real.sinh y / (2 * y) := by
    intro x y hx hxy; rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    have hnum : ∀ w : ℝ, 0 ≤ w → 0 ≤ w * Real.cosh w - Real.sinh w := fun w hw => by
      have hd : ∀ z ∈ Set.uIcc 0 w,
          HasDerivAt (fun t => t * Real.cosh t - Real.sinh t) (z * Real.sinh z) z := fun z _ =>
        (((hasDerivAt_id z).mul (Real.hasDerivAt_cosh z)).sub
          (Real.hasDerivAt_sinh z)).congr_deriv (by simp [id])
      have hci : ContinuousOn (fun z : ℝ => z * Real.sinh z) (Set.uIcc 0 w) := by fun_prop
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci.intervalIntegrable
      have hnn : (0 : ℝ) ≤ ∫ z in (0 : ℝ)..w, z * Real.sinh z :=
        intervalIntegral.integral_nonneg hw fun z hz =>
          mul_nonneg hz.1 (Real.sinh_nonneg_iff.mpr hz.1)
      simp only [zero_mul, Real.sinh_zero, sub_self, sub_zero] at hi; linarith only [hi, hnn]
    have hd : ∀ w ∈ Set.uIcc x y, HasDerivAt (fun t => Real.sinh t / (2 * t))
        ((w * Real.cosh w - Real.sinh w) / (2 * w ^ 2)) w := fun w hw => by
      rw [Set.uIcc_of_le hlt.le] at hw; have hwp : 0 < w := lt_of_lt_of_le hx hw.1
      exact ((Real.hasDerivAt_sinh w).div ((hasDerivAt_id w).const_mul 2)
        (by positivity)).congr_deriv (by simp only [id]; field_simp [hwp.ne'])
    have hci : ContinuousOn (fun w : ℝ => (w * Real.cosh w - Real.sinh w) / (2 * w ^ 2))
        (Set.uIcc x y) := ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => by
      rw [Set.uIcc_of_le hlt.le] at hw; have := lt_of_lt_of_le hx hw.1; positivity
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci.intervalIntegrable
    have hnn : (0 : ℝ) ≤ ∫ w in x..y, (w * Real.cosh w - Real.sinh w) / (2 * w ^ 2) :=
      intervalIntegral.integral_nonneg hlt.le fun w hw =>
        div_nonneg (hnum w (le_trans hx.le hw.1)) (by positivity)
    linarith only [hi, hnn]
  let ψ : ℝ → ℝ := fun u => Real.cosh (Real.sqrt u)
  have hψ_d : ∀ u : ℝ, 0 < u →
      HasDerivAt ψ (Real.sinh (Real.sqrt u) / (2 * Real.sqrt u)) u := fun u hu =>
    ((Real.hasDerivAt_cosh (Real.sqrt u)).comp u (aux0 hu)).congr_deriv (by ring)
  have hψ_sym : ∀ {S d₁ d₂ : ℝ}, 0 ≤ d₁ → d₁ ≤ d₂ → d₂ ≤ S →
      ψ (S + d₁) + ψ (S - d₁) ≤ ψ (S + d₂) + ψ (S - d₂) := by
    intro S d₁ d₂ hd₁ hd₁₂ hd₂S; rcases eq_or_lt_of_le hd₁₂ with rfl | hlt
    · exact le_rfl
    have hcont : ContinuousOn (fun t => ψ (S + t) + ψ (S - t)) (Set.Icc d₁ d₂) := by
      dsimp only [ψ]; fun_prop
    have hder : ∀ t ∈ Set.Ioo d₁ d₂, ∃ fp : ℝ,
        HasDerivAt (fun x => ψ (S + x) + ψ (S - x)) fp t ∧ 0 ≤ fp := fun t ht => by
      have hp1 : 0 < S + t := by linarith only [hd₁, ht.1, ht.2, hd₂S]
      have hp2 : 0 < S - t := by linarith only [ht.2, hd₂S]
      have hd1 := (hψ_d (S + t) hp1).comp t ((hasDerivAt_id t).const_add S)
      have hd2 := (hψ_d (S - t) hp2).comp t ((hasDerivAt_const t S).sub (hasDerivAt_id t))
      refine ⟨_, hd1.add hd2, ?_⟩
      have hle := hsinc (Real.sqrt_pos.mpr hp2)
        (Real.sqrt_le_sqrt (show S - t ≤ S + t by linarith only [hd₁, ht.1]))
      linarith only [hle]
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun t => ψ (S + t) + ψ (S - t))
      (fun t => deriv (fun x => ψ (S + x) + ψ (S - x)) t) hlt hcont
      (fun t ht => by obtain ⟨fp, hfp, _⟩ := hder t ht; rwa [hfp.deriv])
    obtain ⟨fp, hfp, hnn⟩ := hder ξ hξ
    rw [hfp.deriv] at hmvt; rw [hmvt, le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hnn
    linarith only [hnn]
  let S : ℝ := (a ^ 2 + b ^ 2) / 2
  let M : ℝ := S - L ^ 2 / 4
  have hM_nn : 0 ≤ M := by
    have : L ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ hL hL_le 2
    dsimp only [M, S]; nlinarith only [this, sq_nonneg (a - b)]
  let d₁ : ℝ := |a ^ 2 - b ^ 2| / 2
  let d₂ : ℝ := L * Real.sqrt M
  have hd₁₂ : d₁ ≤ d₂ := by
    have hab2 : (a - b) ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab_le 2
    have hsum2 : L ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ hL hL_le 2
    have hsq : d₁ ^ 2 ≤ d₂ ^ 2 := by
      dsimp only [d₁, d₂]; rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt hM_nn]
      have : L ^ 2 * M - (a ^ 2 - b ^ 2) ^ 2 / 4 =
          ((a + b) ^ 2 - L ^ 2) * (L ^ 2 - (a - b) ^ 2) / 4 := by dsimp only [M, S]; ring
      nlinarith only [this, hab2, hsum2]
    nlinarith only [hsq, show 0 ≤ d₁ by positivity, show 0 ≤ d₂ by positivity]
  have hd₂S : d₂ ≤ S := by
    have : S - d₂ = (Real.sqrt M - L / 2) ^ 2 := by
      dsimp only [d₂]; rw [sub_sq, Real.sq_sqrt hM_nn]; dsimp only [M]; ring
    nlinarith only [this, sq_nonneg (Real.sqrt M - L / 2)]
  have hsum_le := hψ_sym (by positivity) hd₁₂ hd₂S
  have hlhs : ψ (S + d₁) + ψ (S - d₁) = Real.cosh a + Real.cosh b := by
    dsimp only [ψ, S, d₁]; rcases le_total b a with h | h
    · have hab : 0 ≤ a ^ 2 - b ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hb h 2)
      rw [abs_of_nonneg hab, show (a ^ 2 + b ^ 2) / 2 + (a ^ 2 - b ^ 2) / 2 = a ^ 2 by ring,
        show (a ^ 2 + b ^ 2) / 2 - (a ^ 2 - b ^ 2) / 2 = b ^ 2 by ring,
        Real.sqrt_sq ha, Real.sqrt_sq hb]
    · have hab : a ^ 2 - b ^ 2 ≤ 0 := sub_nonpos.mpr (pow_le_pow_left₀ ha h 2)
      rw [abs_of_nonpos hab, show (a ^ 2 + b ^ 2) / 2 + -(a ^ 2 - b ^ 2) / 2 = b ^ 2 by ring,
        show (a ^ 2 + b ^ 2) / 2 - -(a ^ 2 - b ^ 2) / 2 = a ^ 2 by ring,
        Real.sqrt_sq hb, Real.sqrt_sq ha, add_comm]
  have hrhs : ψ (S + d₂) + ψ (S - d₂) = 2 * Real.cosh (L / 2) * Real.cosh (Real.sqrt M) := by
    dsimp only [ψ, d₂]
    have hp : S + L * Real.sqrt M = (Real.sqrt M + L / 2) ^ 2 := by
      rw [add_sq, Real.sq_sqrt hM_nn]; dsimp only [M]; ring
    have hq : S - L * Real.sqrt M = (Real.sqrt M - L / 2) ^ 2 := by
      rw [sub_sq, Real.sq_sqrt hM_nn]; dsimp only [M]; ring
    rw [hp, hq, Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs, Real.cosh_abs,
      Real.cosh_add, Real.cosh_sub]; ring
  have hcm : Real.cosh m ≤ Real.cosh (Real.sqrt M) :=
    le_of_mul_le_mul_left (by linarith only [hcosh, hsum_le, hlhs, hrhs])
      (mul_pos zero_lt_two (Real.cosh_pos (L / 2)))
  have hm_le : m ≤ Real.sqrt M := by
    have := Real.cosh_le_cosh.mp hcm
    rwa [abs_of_nonneg hm, abs_of_nonneg (Real.sqrt_nonneg M)] at this
  exact (pow_le_pow_left₀ hm hm_le 2).trans_eq (Real.sq_sqrt hM_nn)

private lemma aux12 {X : Type*} [MetricSpace X]
    (hX : HasCATNegOneComparison X) : HasCATZeroComparison X := by
  intro x y; obtain ⟨γ, h0, h1, hsp, hmid⟩ := hX x y; refine ⟨γ, h0, h1, hsp, fun z => ?_⟩
  have hab : |dist z x - dist z y| ≤ dist x y := by
    rw [dist_comm z x, dist_comm z y]; exact abs_dist_sub_le x y z
  have hsum : dist x y ≤ dist z x + dist z y := by
    simpa only [dist_comm z x] using dist_triangle x z y
  exact aux11 dist_nonneg dist_nonneg dist_nonneg dist_nonneg
    hab hsum (hmid z)

private lemma aux13 {X : Type*} [MetricSpace X] {x y : X} {γ : ℝ → X}
    (hγ : IsUnitGeodesic x y γ) : ContinuousOn γ (Set.Icc 0 1) := by
  refine Metric.continuousOn_iff.mpr (fun s hs ε hε => ?_)
  refine ⟨ε / (dist x y + 1), div_pos hε (add_pos_of_nonneg_of_pos dist_nonneg zero_lt_one), ?_⟩
  intro t ht hst; rw [Real.dist_eq] at hst; rw [hγ.2.2 t ht s hs]
  have h1 : |t - s| * dist x y ≤ |t - s| * (dist x y + 1) :=
    mul_le_mul_of_nonneg_left (by linarith only []) (abs_nonneg _)
  have h2 : |t - s| * (dist x y + 1) < ε :=
    (lt_div_iff₀ (add_pos_of_nonneg_of_pos dist_nonneg zero_lt_one)).mp hst
  exact lt_of_le_of_lt h1 h2

private lemma aux14 {X : Type*} [MetricSpace X] {x y : X} {γ : ℝ → X}
    (hγ : IsUnitGeodesic x y γ) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IsUnitGeodesic (γ a) (γ b) (fun u => γ ((1 - u) * a + u * b)) := by
  have hmem : ∀ u ∈ Set.Icc (0 : ℝ) 1, (1 - u) * a + u * b ∈ Set.Icc (0 : ℝ) 1 := by
    intro u hu
    refine ⟨by nlinarith only [ha.1, hb.1, hu.1, hu.2],
      by nlinarith only [ha.2, hb.2, hu.1, hu.2]⟩
  refine ⟨by simp, by simp, fun s hs t ht => ?_⟩
  rw [hγ.2.2 _ (hmem s hs) _ (hmem t ht), hγ.2.2 a ha b hb]
  have hid : (1 - s) * a + s * b - ((1 - t) * a + t * b) = (s - t) * (b - a) := by ring
  rw [hid, abs_mul, abs_sub_comm b a, mul_assoc]

private lemma aux15 {X : Type*} [MetricSpace X]
    (hX : HasCATZeroComparison X) : IsUniquelyGeodesic X ∧
      ∀ (x y z : X) (γ : ℝ → X), IsUnitGeodesic x y γ → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dist z (γ t) ^ 2 ≤
          (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  have hmid_any : ∀ (a b z : X) (σ : ℝ → X), IsUnitGeodesic a b σ →
      dist z (σ (1 / 2)) ^ 2 ≤ (dist z a ^ 2 + dist z b ^ 2) / 2 - dist a b ^ 2 / 4 := by
    intro a b z σ hσ; obtain ⟨γ, h0, h1, hsp, hmid⟩ := hX a b
    have heq : σ (1 / 2) = γ (1 / 2) := by
      have hm_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hda : dist (σ (1 / 2)) a = (1 / 2) * dist a b := by
        conv_lhs => rw [← hσ.1]
        rw [hσ.2.2 _ hm_mem _ h0_mem]; norm_num
      have hdb : dist (σ (1 / 2)) b = (1 / 2) * dist a b := by
        conv_lhs => rw [← hσ.2.1]
        rw [hσ.2.2 _ hm_mem _ h1_mem]; norm_num
      have hle := hmid (σ (1 / 2)); rw [hda, hdb] at hle
      have h0sq : dist (σ (1 / 2)) (γ (1 / 2)) ^ 2 ≤ 0 := by linarith only [hle]
      exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0sq (sq_nonneg _)))
    rw [heq]; exact hmid z
  have hdyad : ∀ (n : ℕ) (x y z : X) (γ : ℝ → X), IsUnitGeodesic x y γ →
      ∀ k : ℕ, k ≤ 2 ^ n →
        let t : ℝ := (k : ℝ) / (2 : ℝ) ^ n
        dist z (γ t) ^ 2 ≤
          (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro x y z γ hγ k hk
      interval_cases k
      · simp [hγ.1]
      · simp [hγ.2.1]
    | succ n ih =>
      intro x y z γ hγ k hk
      by_cases he : Even k
      · obtain ⟨m, rfl⟩ := he
        have hm : m ≤ 2 ^ n := by rw [pow_succ] at hk; omega
        have hstep := ih x y z γ hγ m hm
        have hteq : ((m + m : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (m : ℝ) / (2 : ℝ) ^ n := by
          push_cast; rw [pow_succ]; field_simp; ring
        simpa only [hteq] using hstep
      · have hodd : Odd k := Nat.not_even_iff_odd.mp he
        obtain ⟨m, rfl⟩ := hodd; have hm1 : m + 1 ≤ 2 ^ n := by rw [pow_succ] at hk; omega
        have hm : m ≤ 2 ^ n := Nat.le_of_succ_le hm1
        let t0 : ℝ := (m : ℝ) / (2 : ℝ) ^ n
        let t1 : ℝ := ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hm)⟩
        have ht1 : t1 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hm1)⟩
        have hsub := aux14 hγ ht0 ht1; have hmid := hmid_any (γ t0) (γ t1) z _ hsub
        have harg : (1 - (1 / 2 : ℝ)) * t0 + (1 / 2 : ℝ) * t1 =
            ((2 * m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
          simp only [t0, t1]; push_cast; rw [pow_succ]; field_simp; ring
        have hd01 : dist (γ t0) (γ t1) = (t1 - t0) * dist x y := by
          have hle01 : t0 ≤ t1 := by
            simp only [t0, t1]
            exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) (by positivity)
          rw [hγ.2.2 t0 ht0 t1 ht1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle01)]
        have hi0 := ih x y z γ hγ m hm; have hi1 := ih x y z γ hγ (m + 1) hm1
        change dist z (γ t0) ^ 2 ≤ _ at hi0
        change dist z (γ t1) ^ 2 ≤ _ at hi1; rw [harg, hd01] at hmid
        set t : ℝ := ((2 * m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
        have hmid_t : t = (t0 + t1) / 2 := by
          simp only [t, t0, t1]; push_cast; rw [pow_succ]; field_simp; ring
        have halg : (((1 - t0) * dist z x ^ 2 + t0 * dist z y ^ 2 -
              t0 * (1 - t0) * dist x y ^ 2) +
            ((1 - t1) * dist z x ^ 2 + t1 * dist z y ^ 2 - t1 * (1 - t1) * dist x y ^ 2)) / 2 -
            ((t1 - t0) * dist x y) ^ 2 / 4 =
            (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
          rw [hmid_t]; ring
        linarith only [hmid, hi0, hi1, halg]
  have hseg : ∀ (x y z : X) (γ : ℝ → X), IsUnitGeodesic x y γ → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist z (γ t) ^ 2 ≤
        (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
    intro x y z γ hγ t ht
    let k : ℕ → ℕ := fun n => Nat.floor (t * (2 : ℝ) ^ n)
    let s : ℕ → ℝ := fun n => (k n : ℝ) / (2 : ℝ) ^ n
    have hk_le : ∀ n : ℕ, k n ≤ 2 ^ n := fun n =>
      Nat.floor_le_of_le (by
        calc t * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_right ht.2 (by positivity)
          _ = ((2 ^ n : ℕ) : ℝ) := by simp)
    have hs_mem : ∀ n : ℕ, s n ∈ Set.Icc (0 : ℝ) 1 := fun n =>
      ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hk_le n)⟩
    have hs_lim : Filter.Tendsto s Filter.atTop (nhds t) := by
      refine Metric.tendsto_atTop.mpr (fun ε hε => ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε); refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]; have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hlo : (k n : ℝ) ≤ t * (2 : ℝ) ^ n := Nat.floor_le (mul_nonneg ht.1 h2n.le)
      have hhi : t * (2 : ℝ) ^ n < (k n : ℝ) + 1 := Nat.lt_floor_add_one _
      have hd1 : s n ≤ t := (div_le_iff₀ h2n).mpr hlo
      have hd2 : t - s n < 1 / (2 : ℝ) ^ n := by
        simp only [s]; rw [lt_div_iff₀ h2n, sub_mul, div_mul_cancel₀ _ h2n.ne']; linarith only [hhi]
      have hn_lt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      have hinv : 1 / (2 : ℝ) ^ n < ε := by
        have hgt : 1 / ε < (2 : ℝ) ^ n :=
          lt_of_lt_of_le hN (le_trans (by exact_mod_cast hn) hn_lt.le)
        exact (one_div_lt h2n hε).mpr hgt
      rw [abs_of_nonpos (by linarith only [hd1]), neg_sub]; exact lt_trans hd2 hinv
    have hγ_lim : Filter.Tendsto (fun n => dist z (γ (s n)) ^ 2) Filter.atTop
        (nhds (dist z (γ t) ^ 2)) := by
      have hc := (aux13 hγ).continuousWithinAt ht
      have hsw : Filter.Tendsto s Filter.atTop (nhdsWithin t (Set.Icc 0 1)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_lim
          (Filter.Eventually.of_forall hs_mem)
      exact ((continuous_const.dist continuous_id).pow 2).continuousAt.tendsto.comp
        (hc.tendsto.comp hsw)
    have hrhs_lim : Filter.Tendsto
        (fun n => (1 - s n) * dist z x ^ 2 + s n * dist z y ^ 2 -
          s n * (1 - s n) * dist x y ^ 2) Filter.atTop
        (nhds ((1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2)) := by
      have hc : Continuous (fun u : ℝ =>
          (1 - u) * dist z x ^ 2 + u * dist z y ^ 2 - u * (1 - u) * dist x y ^ 2) := by
        fun_prop
      exact hc.continuousAt.tendsto.comp hs_lim
    exact le_of_tendsto_of_tendsto hγ_lim hrhs_lim
      (Filter.Eventually.of_forall (fun n => hdyad n x y z γ hγ (k n) (hk_le n)))
  refine ⟨fun x y => ⟨?_, ?_⟩, hseg⟩
  · obtain ⟨γ, h0, h1, hsp, _⟩ := hX x y
    exact ⟨γ, h0, h1, hsp⟩
  · intro γ₁ γ₂ h1 h2 t ht
    have hle := hseg x y (γ₂ t) γ₁ h1 t ht
    have h0m : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hdx : dist (γ₂ t) x = t * dist x y := by
      conv_lhs => rw [← h2.1]
      rw [h2.2.2 t ht 0 h0m, sub_zero, abs_of_nonneg ht.1]
    have hdy : dist (γ₂ t) y = (1 - t) * dist x y := by
      conv_lhs => rw [← h2.2.1]
      rw [h2.2.2 t ht 1 h1m, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    rw [hdx, hdy] at hle; have h0sq : dist (γ₂ t) (γ₁ t) ^ 2 ≤ 0 := by linarith only [hle]
    exact (dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0sq (sq_nonneg _)))).symm

private lemma aux16 {X : Type*} [MetricSpace X] (hX : HasCATZeroComparison X)
    {x₁ y₁ x₂ y₂ : X} {γ₁ γ₂ : ℝ → X}
    (hγ₁ : IsUnitGeodesic x₁ y₁ γ₁) (hγ₂ : IsUnitGeodesic x₂ y₂ γ₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (γ₁ t) (γ₂ t) ≤ (1 - t) * dist x₁ x₂ + t * dist y₁ y₂ := by
  have hseg := (aux15 hX).2
  have h0m : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcommon : ∀ (o a b : X) (σ₁ σ₂ : ℝ → X), IsUnitGeodesic o a σ₁ → IsUnitGeodesic o b σ₂ →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, dist (σ₁ s) (σ₂ s) ≤ s * dist a b := by
    intro o a b σ₁ σ₂ h1 h2 s hs; have hq1 := hseg o b (σ₁ s) σ₂ h2 s hs
    have hq2 := hseg o a b σ₁ h1 s hs
    have hdo : dist (σ₁ s) o = s * dist o a := by
      conv_lhs => rw [← h1.1]
      rw [h1.2.2 s hs 0 h0m, sub_zero, abs_of_nonneg hs.1]
    rw [hdo, dist_comm (σ₁ s) b] at hq1
    have hmul : s * dist b (σ₁ s) ^ 2 ≤
        s * ((1 - s) * dist b o ^ 2 + s * dist b a ^ 2 - s * (1 - s) * dist o a ^ 2) :=
      mul_le_mul_of_nonneg_left hq2 hs.1
    rw [dist_comm b o, dist_comm b a] at hmul
    have hsq : dist (σ₁ s) (σ₂ s) ^ 2 ≤ (s * dist a b) ^ 2 := by linarith only [hq1, hmul]
    rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (mul_nonneg hs.1 dist_nonneg)]
    exact Real.sqrt_le_sqrt hsq
  obtain ⟨σ, hσ0, hσ1, hσsp, _⟩ := hX x₁ y₂; have hσ : IsUnitGeodesic x₁ y₂ σ := ⟨hσ0, hσ1, hσsp⟩
  have hd1 : dist (γ₁ t) (σ t) ≤ t * dist y₁ y₂ := hcommon x₁ y₁ y₂ γ₁ σ hγ₁ hσ t ht
  have hrev : ∀ {a b : X} {η : ℝ → X}, IsUnitGeodesic a b η →
      IsUnitGeodesic b a (fun u => η (1 - u)) := by
    intro a b η hη; refine ⟨by simpa using hη.2.1, by simpa using hη.1, fun u hu v hv => ?_⟩
    have hu' : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [hu.2], by linarith only [hu.1]⟩
    have hv' : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [hv.2], by linarith only [hv.1]⟩
    rw [hη.2.2 _ hu' _ hv', dist_comm b a]; have : (1 - u) - (1 - v) = -(u - v) := by ring
    rw [this, abs_neg]
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have hd2 : dist (σ t) (γ₂ t) ≤ (1 - t) * dist x₁ x₂ := by
    have := hcommon y₂ x₁ x₂ _ _ (hrev hσ) (hrev hγ₂) (1 - t) ht'
    simpa only [sub_sub_cancel] using this
  linarith only [dist_triangle (γ₁ t) (σ t) (γ₂ t), hd1, hd2]

private lemma aux17 {X : Type*} [MetricSpace X] (hX : HasCATZeroComparison X)
    {m : ℕ} (p : Fin m → X) {w : Fin m → ℝ} (hw : IsProbWeights w)
    {x y : X} {γ : ℝ → X} (hγ : IsUnitGeodesic x y γ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    frechetEnergy p w (γ t) ≤
      (1 - t) * frechetEnergy p w x + t * frechetEnergy p w y -
        (1 / 2) * t * (1 - t) * dist x y ^ 2 := by
  have hseg := (aux15 hX).2
  have hsum : ∑ i : Fin m, w i * dist (γ t) (p i) ^ 2 ≤
      ∑ i : Fin m, w i * ((1 - t) * dist x (p i) ^ 2 + t * dist y (p i) ^ 2 -
        t * (1 - t) * dist x y ^ 2) := by
    refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hw.1 i))
    simpa only [dist_comm (p i)] using hseg x y (p i) γ hγ t ht
  have hrhs : ∑ i : Fin m, w i * ((1 - t) * dist x (p i) ^ 2 + t * dist y (p i) ^ 2 -
        t * (1 - t) * dist x y ^ 2) =
      (1 - t) * (∑ i : Fin m, w i * dist x (p i) ^ 2) + t * (∑ i : Fin m, w i * dist y (p i) ^ 2) -
        t * (1 - t) * dist x y ^ 2 := by
    have h1 : ∀ i : Fin m, w i * ((1 - t) * dist x (p i) ^ 2 + t * dist y (p i) ^ 2 -
        t * (1 - t) * dist x y ^ 2) =
        (1 - t) * (w i * dist x (p i) ^ 2) + t * (w i * dist y (p i) ^ 2) -
          w i * (t * (1 - t) * dist x y ^ 2) := fun _ => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hw.2, one_mul]
  unfold frechetEnergy; linarith only [hsum, hrhs]

private lemma aux18 {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    {x₀ : X} (hint : MeasureTheory.Integrable (fun y => dist x₀ y ^ 2) μ) (x : X) :
    MeasureTheory.Integrable (fun y => dist x y ^ 2) μ := by
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun y => dist x y ^ 2) μ :=
    ((continuous_const.dist continuous_id).pow 2).aestronglyMeasurable
  have hdom : MeasureTheory.Integrable
      (fun y => 2 * dist x x₀ ^ 2 + 2 * dist x₀ y ^ 2) μ :=
    (MeasureTheory.integrable_const _).add (hint.const_mul 2)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall (fun y => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri : dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
  have hsq : dist x y ^ 2 ≤ (dist x x₀ + dist x₀ y) ^ 2 := pow_le_pow_left₀ dist_nonneg htri 2
  nlinarith only [hsq, sq_nonneg (dist x x₀ - dist x₀ y)]

private lemma p_contmeas {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ]
    {x₀ : X} (hint : MeasureTheory.Integrable (fun y => dist x₀ y ^ 2) μ) :
    Continuous (measureFrechetEnergy μ) := by
  rw [Metric.continuous_iff]; intro x ε hε
  have hx_int : MeasureTheory.Integrable (fun y => dist x y ^ 2) μ :=
    aux18 μ hint x
  have hd_int : MeasureTheory.Integrable (fun y => dist x y) μ := by
    have hdom : MeasureTheory.Integrable (fun y => 1 + dist x y ^ 2) μ :=
      (MeasureTheory.integrable_const 1).add hx_int
    refine hdom.mono' (continuous_const.dist continuous_id).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => ?_))
    rw [Real.norm_of_nonneg dist_nonneg]; nlinarith only [sq_nonneg (dist x y - 1)]
  let M : ℝ := 1 + 2 * ∫ y, dist x y ∂μ
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∫ y, dist x y ∂μ := MeasureTheory.integral_nonneg (fun _ => dist_nonneg)
    dsimp only [M]; linarith only [hnn]
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM_pos), fun z hz => ?_⟩
  have hz1 : dist z x ≤ 1 := (lt_of_lt_of_le hz (min_le_left _ _)).le
  have hz2 : dist z x < ε / M := lt_of_lt_of_le hz (min_le_right _ _)
  have hz_int : MeasureTheory.Integrable (fun y => dist z y ^ 2) μ :=
    aux18 μ hint z
  rw [Real.dist_eq]; unfold measureFrechetEnergy
  rw [← mul_sub, ← MeasureTheory.integral_sub hz_int hx_int, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hpt : ∀ y : X, ‖dist z y ^ 2 - dist x y ^ 2‖ ≤ dist z x * (1 + 2 * dist x y) := by
    intro y; rw [Real.norm_eq_abs]
    have hfac : dist z y ^ 2 - dist x y ^ 2 =
        (dist z y - dist x y) * (dist z y + dist x y) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    have h1 : |dist z y - dist x y| ≤ dist z x := by
      simpa only [dist_comm y z, dist_comm y x] using abs_dist_sub_le z x y
    have h2 : dist z y + dist x y ≤ 1 + 2 * dist x y := by linarith only [dist_triangle z x y, hz1]
    exact mul_le_mul h1 h2 (add_nonneg dist_nonneg dist_nonneg) dist_nonneg
  have hmaj : MeasureTheory.Integrable (fun y => dist z x * (1 + 2 * dist x y)) μ :=
    ((MeasureTheory.integrable_const 1).add (hd_int.const_mul 2)).const_mul (dist z x)
  have hbd : |∫ y, (dist z y ^ 2 - dist x y ^ 2) ∂μ| ≤ ∫ y, dist z x * (1 + 2 * dist x y) ∂μ := by
    simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_of_norm_le hmaj
      (Filter.Eventually.of_forall hpt)
  have hval : ∫ y, dist z x * (1 + 2 * dist x y) ∂μ = dist z x * M := by
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add (MeasureTheory.integrable_const 1) (hd_int.const_mul 2),
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
      MeasureTheory.integral_const_mul]
  have hprod : dist z x * M < ε := (lt_div_iff₀ hM_pos).mp hz2
  rw [hval] at hbd; linarith only [hbd, hprod, hε]

private lemma aux19 {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (hX : HasCATZeroComparison X)
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ]
    {x₀ : X} (hint : MeasureTheory.Integrable (fun y => dist x₀ y ^ 2) μ)
    {x y : X} {γ : ℝ → X} (hγ : IsUnitGeodesic x y γ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    measureFrechetEnergy μ (γ t) ≤
      (1 - t) * measureFrechetEnergy μ x + t * measureFrechetEnergy μ y -
        (1 / 2) * t * (1 - t) * dist x y ^ 2 := by
  have hseg := (aux15 hX).2; have hix := aux18 μ hint x
  have hiy := aux18 μ hint y
  have hit := aux18 μ hint (γ t)
  have hirhs : MeasureTheory.Integrable
      (fun q => (1 - t) * dist x q ^ 2 + t * dist y q ^ 2 - t * (1 - t) * dist x y ^ 2) μ :=
    ((hix.const_mul (1 - t)).add (hiy.const_mul t)).sub (MeasureTheory.integrable_const _)
  have hle : ∫ q, dist (γ t) q ^ 2 ∂μ ≤
      ∫ q, ((1 - t) * dist x q ^ 2 + t * dist y q ^ 2 - t * (1 - t) * dist x y ^ 2) ∂μ :=
    MeasureTheory.integral_mono_ae hit hirhs (Filter.Eventually.of_forall (fun q => by
      simpa only [dist_comm q] using hseg x y q γ hγ t ht))
  have heval : ∫ q, ((1 - t) * dist x q ^ 2 + t * dist y q ^ 2 -
        t * (1 - t) * dist x y ^ 2) ∂μ =
      (1 - t) * (∫ q, dist x q ^ 2 ∂μ) + t * (∫ q, dist y q ^ 2 ∂μ) -
        t * (1 - t) * dist x y ^ 2 := by
    calc ∫ q, ((1 - t) * dist x q ^ 2 + t * dist y q ^ 2 - t * (1 - t) * dist x y ^ 2) ∂μ
        = (∫ q, ((1 - t) * dist x q ^ 2 + t * dist y q ^ 2) ∂μ) -
            ∫ _q, (t * (1 - t) * dist x y ^ 2) ∂μ :=
          MeasureTheory.integral_sub ((hix.const_mul (1 - t)).add (hiy.const_mul t))
            (MeasureTheory.integrable_const _)
      _ = (1 - t) * (∫ q, dist x q ^ 2 ∂μ) + t * (∫ q, dist y q ^ 2 ∂μ) -
            t * (1 - t) * dist x y ^ 2 := by
          rw [MeasureTheory.integral_add (hix.const_mul (1 - t)) (hiy.const_mul t),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  unfold measureFrechetEnergy; linarith only [hle, heval]

private lemma aux20 {X : Type*} [MetricSpace X]
    (hX : HasCATZeroComparison X) {K : Set X} (hKne : K.Nonempty) (hKc : IsComplete K)
    (hKconv : IsGeodesicallyConvex K) {f : X → ℝ} (hfc : ContinuousOn f K)
    (hfb : ∃ B : ℝ, ∀ x ∈ K, B ≤ f x) (hstr : ∀ x ∈ K, ∀ y ∈ K, ∀ γ : ℝ → X, IsUnitGeodesic x y γ →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        f (γ t) ≤ (1 - t) * f x + t * f y - (1 / 2) * t * (1 - t) * dist x y ^ 2) :
    ∃ b ∈ K, ∀ z ∈ K, f b + (1 / 2) * dist z b ^ 2 ≤ f z := by
  obtain ⟨B, hB⟩ := hfb
  have hbdd : BddBelow (f '' K) := ⟨B, by rintro _ ⟨x, hx, rfl⟩; exact hB x hx⟩
  let I : ℝ := sInf (f '' K)
  have hI_le : ∀ x ∈ K, I ≤ f x := fun x hx => csInf_le hbdd ⟨x, hx, rfl⟩
  have hseq : ∀ n : ℕ, ∃ x ∈ K, f x ≤ I + 1 / ((n : ℝ) + 1) := by
    intro n; have hlt : I < I + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right I (by positivity)
    obtain ⟨_, ⟨x, hx, rfl⟩, hfx⟩ := exists_lt_of_csInf_lt (hKne.image f) hlt; exact ⟨x, hx, hfx.le⟩
  choose x hxK hfx using hseq
  have hcauchy : CauchySeq x := by
    refine Metric.cauchySeq_iff.mpr (fun ε hε => ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / ε ^ 2); refine ⟨N, fun j hj k hk => ?_⟩
    obtain ⟨γ, h0, h1, hsp, _⟩ := hX (x j) (x k)
    have hγ : IsUnitGeodesic (x j) (x k) γ := ⟨h0, h1, hsp⟩
    have hhm : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hmK : γ (1 / 2) ∈ K := hKconv (hxK j) (hxK k) γ hγ (1 / 2) hhm
    have hIm : I ≤ f (γ (1 / 2)) := hI_le _ hmK
    have hmid := hstr (x j) (hxK j) (x k) (hxK k) γ hγ (1 / 2) hhm
    have hsq : dist (x j) (x k) ^ 2 ≤ 4 * (1 / ((j : ℝ) + 1) + 1 / ((k : ℝ) + 1)) := by
      linarith only [hIm, hmid, hfx j, hfx k]
    have hj_le : 1 / ((j : ℝ) + 1) < ε ^ 2 / 8 := by
      have hgt : 8 / ε ^ 2 < (j : ℝ) + 1 :=
        lt_of_lt_of_le hN (by have : (N : ℝ) ≤ j := Nat.cast_le.mpr hj; linarith only [this])
      rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hgt
      linarith only [this]
    have hk_le : 1 / ((k : ℝ) + 1) < ε ^ 2 / 8 := by
      have hgt : 8 / ε ^ 2 < (k : ℝ) + 1 :=
        lt_of_lt_of_le hN (by have : (N : ℝ) ≤ k := Nat.cast_le.mpr hk; linarith only [this])
      rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hgt
      linarith only [this]
    have hlt_sq : dist (x j) (x k) ^ 2 < ε ^ 2 := by linarith only [hsq, hj_le, hk_le]
    rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq hε.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
  obtain ⟨b, hbK, hlim⟩ := cauchySeq_tendsto_of_isComplete hKc hxK hcauchy
  have hfb_eq : f b = I := by
    have hsw : Filter.Tendsto x Filter.atTop (nhdsWithin b K) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hlim
        (Filter.Eventually.of_forall hxK)
    have hflim : Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f b)) :=
      (hfc.continuousWithinAt hbK).tendsto.comp hsw
    have hIlim : Filter.Tendsto (fun n : ℕ => I + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds I) := by
      have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa only [add_zero] using (tendsto_const_nhds (x := I)).add h0
    exact le_antisymm (le_of_tendsto_of_tendsto hflim hIlim (Filter.Eventually.of_forall hfx))
      (hI_le b hbK)
  refine ⟨b, hbK, fun z hzK => ?_⟩
  have hvar : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (1 / 2) * (1 - t) * dist b z ^ 2 ≤ f z - f b := by
    intro t ht; obtain ⟨γ, h0, h1, hsp, _⟩ := hX b z
    have hγ : IsUnitGeodesic b z γ := ⟨h0, h1, hsp⟩
    have htm : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hge : f b ≤ f (γ t) := hfb_eq ▸ hI_le _ (hKconv hbK hzK γ hγ t htm)
    have hle := hstr b hbK z hzK γ hγ t htm
    have hmul : t * ((1 / 2) * (1 - t) * dist b z ^ 2) ≤ t * (f z - f b) := by
      linarith only [hge, hle]
    exact le_of_mul_le_mul_left hmul ht.1
  have hlhs : Filter.Tendsto (fun t : ℝ => (1 / 2) * (1 - t) * dist b z ^ 2)
      (nhdsWithin 0 (Set.Ioo 0 1)) (nhds ((1 / 2) * dist b z ^ 2)) := by
    have hc : Continuous (fun t : ℝ => (1 / 2) * (1 - t) * dist b z ^ 2) := by fun_prop
    simpa only [sub_zero, mul_one] using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hneBot : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
  have hres := le_of_tendsto hlhs (Filter.eventually_of_mem self_mem_nhdsWithin hvar)
  rw [dist_comm z b]; linarith only [hres]

private lemma aux21 {X : Type*} [MetricSpace X]
    (hX : HasCATZeroComparison X) {m : ℕ} {p : Fin m → X} {w : Fin m → ℝ}
    (hw : IsProbWeights w) {b : X} (hb : IsFiniteBarycenter p w b) (z : X) :
    frechetEnergy p w b + (1 / 2) * dist z b ^ 2 ≤ frechetEnergy p w z := by
  have hvar : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (1 / 2) * (1 - t) * dist b z ^ 2 ≤ frechetEnergy p w z - frechetEnergy p w b := by
    intro t ht; obtain ⟨γ, h0, h1, hsp, _⟩ := hX b z
    have hγ : IsUnitGeodesic b z γ := ⟨h0, h1, hsp⟩
    have hge : frechetEnergy p w b ≤ frechetEnergy p w (γ t) := hb (Set.mem_univ _)
    have hle := aux17 hX p hw hγ ⟨ht.1.le, ht.2.le⟩
    have hmul : t * ((1 / 2) * (1 - t) * dist b z ^ 2) ≤
        t * (frechetEnergy p w z - frechetEnergy p w b) := by linarith only [hge, hle]
    exact le_of_mul_le_mul_left hmul ht.1
  have hneBot : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
  have hlhs : Filter.Tendsto (fun t : ℝ => (1 / 2) * (1 - t) * dist b z ^ 2)
      (nhdsWithin 0 (Set.Ioo 0 1)) (nhds ((1 / 2) * dist b z ^ 2)) := by
    have hc : Continuous (fun t : ℝ => (1 / 2) * (1 - t) * dist b z ^ 2) := by fun_prop
    simpa only [sub_zero, mul_one] using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hres := le_of_tendsto hlhs (Filter.eventually_of_mem self_mem_nhdsWithin hvar)
  rw [dist_comm z b]; linarith only [hres]

private lemma aux22 {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (hX : HasCATZeroComparison X)
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ]
    {x₀ : X} (hint : MeasureTheory.Integrable (fun y => dist x₀ y ^ 2) μ)
    {b : X} (hb : IsMeasureBarycenter μ b) (z : X) :
    measureFrechetEnergy μ b + (1 / 2) * dist z b ^ 2 ≤ measureFrechetEnergy μ z := by
  have hvar : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (1 / 2) * (1 - t) * dist b z ^ 2 ≤ measureFrechetEnergy μ z - measureFrechetEnergy μ b := by
    intro t ht; obtain ⟨γ, h0, h1, hsp, _⟩ := hX b z
    have hγ : IsUnitGeodesic b z γ := ⟨h0, h1, hsp⟩
    have hge : measureFrechetEnergy μ b ≤ measureFrechetEnergy μ (γ t) := hb (Set.mem_univ _)
    have hle := aux19 hX μ hint hγ ⟨ht.1.le, ht.2.le⟩
    have hmul : t * ((1 / 2) * (1 - t) * dist b z ^ 2) ≤
        t * (measureFrechetEnergy μ z - measureFrechetEnergy μ b) := by
      linarith only [hge, hle]
    exact le_of_mul_le_mul_left hmul ht.1
  have hneBot : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
  have hlhs : Filter.Tendsto (fun t : ℝ => (1 / 2) * (1 - t) * dist b z ^ 2)
      (nhdsWithin 0 (Set.Ioo 0 1)) (nhds ((1 / 2) * dist b z ^ 2)) := by
    have hc : Continuous (fun t : ℝ => (1 / 2) * (1 - t) * dist b z ^ 2) := by fun_prop
    simpa only [sub_zero, mul_one] using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hres := le_of_tendsto hlhs (Filter.eventually_of_mem self_mem_nhdsWithin hvar)
  rw [dist_comm z b]; linarith only [hres]

private lemma aux23 {X : Type*} [MetricSpace X] (hX : HasCATZeroComparison X)
    {K : Set X} (hKne : K.Nonempty) (hKc : IsComplete K) (hKconv : IsGeodesicallyConvex K) (z : X) :
    ∃ q ∈ K, ∀ y ∈ K, dist z q ^ 2 + dist q y ^ 2 ≤ dist z y ^ 2 := by
  have hseg := (aux15 hX).2
  obtain ⟨q, hqK, hq⟩ := aux20 hX hKne hKc hKconv
    (f := fun y => (1 / 2) * dist z y ^ 2)
    (by fun_prop)
    ⟨0, fun _ _ => by positivity⟩
    (fun x _ y _ γ hγ t ht => by
      have := hseg x y z γ hγ t ht; linarith only [this])
  refine ⟨q, hqK, fun y hyK => ?_⟩
  have := hq y hyK; rw [dist_comm y q] at this; linarith only [this]

private lemma aux24 {X : Type*} [MetricSpace X]
    (hX : HasCATZeroComparison X) {K : Set X} (hKc : IsComplete K)
    (hKconv : IsGeodesicallyConvex K) {m : ℕ} (p : Fin m → X) {w : Fin m → ℝ}
    (hw : IsProbWeights w) (hsupp : ∀ i : Fin m, 0 < w i → p i ∈ K) :
    ∃! b : X, b ∈ K ∧ IsFiniteBarycenter p w b := by
  have hKne : K.Nonempty := by
    have hpos : ∃ i : Fin m, 0 < w i := by
      by_contra hall
      have h0 : ∀ i : Fin m, w i = 0 := fun i =>
        le_antisymm (not_lt.mp (fun hi => hall ⟨i, hi⟩)) (hw.1 i)
      have : (∑ i : Fin m, w i) = 0 := Finset.sum_eq_zero (fun i _ => h0 i)
      linarith only [this, hw.2]
    obtain ⟨i, hi⟩ := hpos; exact ⟨p i, hsupp i hi⟩
  have hfc : Continuous (frechetEnergy p w) := by unfold frechetEnergy; fun_prop
  obtain ⟨b, hbK, hb_min⟩ := aux20 hX hKne hKc hKconv hfc.continuousOn
    ⟨0, fun x _ => mul_nonneg (by norm_num)
      (Finset.sum_nonneg (fun i _ => mul_nonneg (hw.1 i) (sq_nonneg _)))⟩
    (fun x _ y _ γ hγ t ht => aux17 hX p hw hγ ht)
  have hb_glob : IsFiniteBarycenter p w b := by
    intro z _; obtain ⟨q, hqK, hpyth⟩ := aux23 hX hKne hKc hKconv z
    have hfq : frechetEnergy p w q ≤ frechetEnergy p w z := by
      unfold frechetEnergy
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => ?_)) (by norm_num)
      rcases eq_or_lt_of_le (hw.1 i) with h0 | hpos
      · simp [← h0]
      · refine mul_le_mul_of_nonneg_left ?_ hpos.le
        have := hpyth (p i) (hsupp i hpos); linarith only [this, sq_nonneg (dist z q)]
    have hbq : frechetEnergy p w b ≤ frechetEnergy p w q := by
      linarith only [hb_min q hqK, sq_nonneg (dist q b)]
    exact le_trans hbq hfq
  refine ⟨b, ⟨hbK, hb_glob⟩, fun b' ⟨_, hb'⟩ => ?_⟩
  have h1 := aux21 hX hw hb_glob b'
  have h2 : frechetEnergy p w b' ≤ frechetEnergy p w b := hb' (Set.mem_univ _)
  have h0sq : dist b' b ^ 2 ≤ 0 := by linarith only [h1, h2]
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0sq (sq_nonneg _)))

private lemma aux25 {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (hX : HasCATZeroComparison X)
    {K : Set X} (hKne : K.Nonempty) (hKc : IsComplete K) (hKconv : IsGeodesicallyConvex K)
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ] (hsupp : μ Kᶜ = 0) {x₀ : X}
    (hint : MeasureTheory.Integrable (fun y => dist x₀ y ^ 2) μ) :
    ∃! b : X, b ∈ K ∧ IsMeasureBarycenter μ b := by
  have hfc := p_contmeas μ hint
  obtain ⟨b, hbK, hb_min⟩ := aux20 hX hKne hKc hKconv hfc.continuousOn
    ⟨0, fun x _ => mul_nonneg (by norm_num) (MeasureTheory.integral_nonneg (fun _ => sq_nonneg _))⟩
    (fun x _ y _ γ hγ t ht => aux19 hX μ hint hγ ht)
  have hb_glob : IsMeasureBarycenter μ b := by
    intro z _; obtain ⟨q, hqK, hpyth⟩ := aux23 hX hKne hKc hKconv z
    have hae : ∀ᵐ y ∂μ, dist q y ^ 2 ≤ dist z y ^ 2 := by
      rw [MeasureTheory.ae_iff]; refine MeasureTheory.measure_mono_null (fun y hy => ?_) hsupp
      intro hyK; exact hy (by linarith only [hpyth y hyK, sq_nonneg (dist z q)])
    have hfq : measureFrechetEnergy μ q ≤ measureFrechetEnergy μ z :=
      mul_le_mul_of_nonneg_left
        (MeasureTheory.integral_mono_ae (aux18 μ hint q)
          (aux18 μ hint z) hae) (by norm_num)
    have hbq : measureFrechetEnergy μ b ≤ measureFrechetEnergy μ q := by
      linarith only [hb_min q hqK, sq_nonneg (dist q b)]
    exact le_trans hbq hfq
  refine ⟨b, ⟨hbK, hb_glob⟩, fun b' ⟨_, hb'⟩ => ?_⟩
  have h1 := aux22 hX μ hint hb_glob b'
  have h2 : measureFrechetEnergy μ b' ≤ measureFrechetEnergy μ b := hb' (Set.mem_univ _)
  have h0sq : dist b' b ^ 2 ≤ 0 := by linarith only [h1, h2]
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0sq (sq_nonneg _)))

private lemma aux26 {X : Type*} [MetricSpace X]
    (hX : HasCATZeroComparison X) {m : ℕ} (hm : m ≤ 2) (p : Fin m → X)
    {w : Fin m → ℝ} (hw : IsProbWeights w) : ∃! b : X, IsFiniteBarycenter p w b := by
  have huniq : ∀ b₁ b₂ : X, IsFiniteBarycenter p w b₁ → IsFiniteBarycenter p w b₂ → b₁ = b₂ := by
    intro b₁ b₂ h1 h2; have hv := aux21 hX hw h1 b₂
    have hle : frechetEnergy p w b₂ ≤ frechetEnergy p w b₁ := h2 (Set.mem_univ _)
    have h0sq : dist b₂ b₁ ^ 2 ≤ 0 := by linarith only [hv, hle]
    exact (dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0sq (sq_nonneg _)))).symm
  interval_cases m
  · exfalso
    have hsum := hw.2; simp at hsum
  · refine ⟨p 0, ?_, fun b' hb' => huniq b' (p 0) hb' ?_⟩ <;>
    · intro z _
      unfold frechetEnergy
      change (1 / 2) * ∑ i, w i * dist (p 0) (p i) ^ 2 ≤ (1 / 2) * ∑ i, w i * dist z (p i) ^ 2
      simp only [Fin.sum_univ_one, dist_self]
      have hnn : 0 ≤ w 0 * dist z (p 0) ^ 2 := mul_nonneg (hw.1 0) (sq_nonneg _)
      linarith only [hnn]
  · obtain ⟨γ, h0, h1, hsp, _⟩ := hX (p 0) (p 1)
    have hw0 : 0 ≤ w 0 := hw.1 0; have hw1 : 0 ≤ w 1 := hw.1 1
    have hsum : w 0 + w 1 = 1 := by simpa only [Fin.sum_univ_two] using hw.2
    have ht : w 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hw1, by linarith only [hw0, hsum]⟩
    have h0m : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hd0 : dist (γ (w 1)) (p 0) = w 1 * dist (p 0) (p 1) := by
      conv_lhs => rw [← h0]
      rw [hsp (w 1) ht 0 h0m, sub_zero, abs_of_nonneg hw1]
    have hd1 : dist (γ (w 1)) (p 1) = w 0 * dist (p 0) (p 1) := by
      conv_lhs => rw [← h1]
      rw [hsp (w 1) ht 1 h1m, show w 1 - 1 = -w 0 by linarith only [hsum],
        abs_neg, abs_of_nonneg hw0]
    have hmin : IsFiniteBarycenter p w (γ (w 1)) := by
      intro z _
      change (1 / 2) * ∑ i, w i * dist (γ (w 1)) (p i) ^ 2 ≤ (1 / 2) * ∑ i, w i * dist z (p i) ^ 2
      simp only [Fin.sum_univ_two, hd0, hd1]
      have htri : dist (p 0) (p 1) ≤ dist z (p 0) + dist z (p 1) := by
        simpa only [dist_comm z (p 0)] using dist_triangle (p 0) z (p 1)
      have htri2 : dist (p 0) (p 1) ^ 2 ≤ (dist z (p 0) + dist z (p 1)) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg htri 2
      have hdiff : (w 0 + w 1) * (w 0 * dist z (p 0) ^ 2 + w 1 * dist z (p 1) ^ 2) -
          w 0 * w 1 * dist (p 0) (p 1) ^ 2 =
          (w 0 * dist z (p 0) - w 1 * dist z (p 1)) ^ 2 +
            w 0 * w 1 * ((dist z (p 0) + dist z (p 1)) ^ 2 - dist (p 0) (p 1) ^ 2) := by ring
      have hsub2 : w 0 * (w 1 * dist (p 0) (p 1)) ^ 2 + w 1 * (w 0 * dist (p 0) (p 1)) ^ 2 =
          w 0 * w 1 * dist (p 0) (p 1) ^ 2 := by
        linear_combination w 0 * w 1 * dist (p 0) (p 1) ^ 2 * hsum
      have hnn : 0 ≤ w 0 * w 1 * ((dist z (p 0) + dist z (p 1)) ^ 2 - dist (p 0) (p 1) ^ 2) :=
        mul_nonneg (mul_nonneg hw0 hw1) (sub_nonneg.mpr htri2)
      rw [hsum, one_mul, ← hsub2] at hdiff
      linarith only [hdiff, hnn, sq_nonneg (w 0 * dist z (p 0) - w 1 * dist z (p 1))]
    exact ⟨γ (w 1), hmin, fun b' hb' => huniq b' (γ (w 1)) hb' hmin⟩

private lemma aux27 {X : Type*} [MetricSpace X] (hX : HasCATZeroComparison X) :
    HasCATZeroComparison (UniformSpace.Completion X) ∧
      IsGeodesicallyConvex (Set.range ((↑) : X → UniformSpace.Completion X)) := by
  let ι : X → UniformSpace.Completion X := (↑)
  have hdist : ∀ a b : X, dist (ι a) (ι b) = dist a b := UniformSpace.Completion.dist_eq
  have hdense : DenseRange ι := UniformSpace.Completion.denseRange_coe
  have hcat : HasCATZeroComparison (UniformSpace.Completion X) := by
    intro xhat yhat
    have hax : ∀ n : ℕ, ∃ a : X, dist (ι a) xhat < 1 / ((n : ℝ) + 1) := fun n => by
      obtain ⟨_, ⟨a, rfl⟩, ha⟩ :=
        Metric.mem_closure_iff.mp (hdense xhat) (1 / ((n : ℝ) + 1)) (by positivity)
      rw [dist_comm] at ha; exact ⟨a, ha⟩
    have hay : ∀ n : ℕ, ∃ b : X, dist (ι b) yhat < 1 / ((n : ℝ) + 1) := fun n => by
      obtain ⟨_, ⟨b, rfl⟩, hb⟩ :=
        Metric.mem_closure_iff.mp (hdense yhat) (1 / ((n : ℝ) + 1)) (by positivity)
      rw [dist_comm] at hb; exact ⟨b, hb⟩
    choose a ha using hax
    choose b hb using hay
    have halim : Filter.Tendsto (fun n => ι (a n)) Filter.atTop (nhds xhat) := by
      refine Metric.tendsto_atTop.mpr (fun ε hε => ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε); refine ⟨N, fun n hn => lt_trans (ha n) ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 / ε < (n : ℝ) + 1 :=
        lt_of_lt_of_le hN (by have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith only [this])
      linarith only [(div_lt_iff₀ hε).mp h1]
    have hblim : Filter.Tendsto (fun n => ι (b n)) Filter.atTop (nhds yhat) := by
      refine Metric.tendsto_atTop.mpr (fun ε hε => ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε); refine ⟨N, fun n hn => lt_trans (hb n) ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 / ε < (n : ℝ) + 1 :=
        lt_of_lt_of_le hN (by have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith only [this])
      linarith only [(div_lt_iff₀ hε).mp h1]
    choose γ hγ0 hγ1 hγsp hγmid using fun n => hX (a n) (b n)
    have hγu : ∀ n : ℕ, IsUnitGeodesic (a n) (b n) (γ n) := fun n => ⟨hγ0 n, hγ1 n, hγsp n⟩
    have hcau : ∀ t ∈ Set.Icc (0 : ℝ) 1, CauchySeq (fun n => ι (γ n t)) := by
      intro t ht; refine Metric.cauchySeq_iff.mpr (fun ε hε => ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε); refine ⟨N, fun j hj k hk => ?_⟩
      rw [hdist]; have hcv := aux16 hX (hγu j) (hγu k) ht
      have hda : dist (a j) (a k) < ε := by
        rw [← hdist]
        have hj' : dist (ι (a j)) xhat < ε / 2 := by
          refine lt_trans (ha j) ?_
          rw [div_lt_div_iff₀ (by positivity) two_pos]
          have h1 : 2 / ε < (j : ℝ) + 1 :=
            lt_of_lt_of_le hN (by have : (N : ℝ) ≤ j := Nat.cast_le.mpr hj; linarith only [this])
          linarith only [(div_lt_iff₀ hε).mp h1]
        have hk' : dist (ι (a k)) xhat < ε / 2 := by
          refine lt_trans (ha k) ?_
          rw [div_lt_div_iff₀ (by positivity) two_pos]
          have h1 : 2 / ε < (k : ℝ) + 1 :=
            lt_of_lt_of_le hN (by have : (N : ℝ) ≤ k := Nat.cast_le.mpr hk; linarith only [this])
          linarith only [(div_lt_iff₀ hε).mp h1]
        have htri : dist (ι (a j)) (ι (a k)) ≤ dist (ι (a j)) xhat + dist xhat (ι (a k)) :=
          dist_triangle _ xhat _
        rw [dist_comm xhat] at htri; linarith only [htri, hj', hk']
      have hdb : dist (b j) (b k) < ε := by
        rw [← hdist]
        have hj' : dist (ι (b j)) yhat < ε / 2 := by
          refine lt_trans (hb j) ?_
          rw [div_lt_div_iff₀ (by positivity) two_pos]
          have h1 : 2 / ε < (j : ℝ) + 1 :=
            lt_of_lt_of_le hN (by have : (N : ℝ) ≤ j := Nat.cast_le.mpr hj; linarith only [this])
          linarith only [(div_lt_iff₀ hε).mp h1]
        have hk' : dist (ι (b k)) yhat < ε / 2 := by
          refine lt_trans (hb k) ?_
          rw [div_lt_div_iff₀ (by positivity) two_pos]
          have h1 : 2 / ε < (k : ℝ) + 1 :=
            lt_of_lt_of_le hN (by have : (N : ℝ) ≤ k := Nat.cast_le.mpr hk; linarith only [this])
          linarith only [(div_lt_iff₀ hε).mp h1]
        have htri : dist (ι (b j)) (ι (b k)) ≤ dist (ι (b j)) yhat + dist yhat (ι (b k)) :=
          dist_triangle _ yhat _
        rw [dist_comm yhat] at htri; linarith only [htri, hj', hk']
      by_cases ht0 : t = 0
      · subst ht0; linarith only [hcv, hda]
      · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        nlinarith only [hcv, hda, hdb, ht.2, htp]
    have hex_lim : ∀ t : ℝ, ∃ q : UniformSpace.Completion X,
        t ∈ Set.Icc (0 : ℝ) 1 → Filter.Tendsto (fun n => ι (γ n t)) Filter.atTop (nhds q) := by
      intro t
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete (hcau t ht)
        exact ⟨q, fun _ => hq⟩
      · exact ⟨xhat, fun h => (ht h).elim⟩
    choose ghat hghat using hex_lim
    have h0m : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hhm : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    refine ⟨ghat, ?_, ?_, ?_, ?_⟩
    · have hl := hghat 0 h0m
      simp_rw [hγ0] at hl
      exact tendsto_nhds_unique hl halim
    · have hl := hghat 1 h1m
      simp_rw [hγ1] at hl
      exact tendsto_nhds_unique hl hblim
    · intro s hs t ht
      have h1 : Filter.Tendsto (fun n => dist (ι (γ n s)) (ι (γ n t))) Filter.atTop
          (nhds (dist (ghat s) (ghat t))) :=
        (hghat s hs).dist (hghat t ht)
      have h2 : Filter.Tendsto (fun n => |s - t| * dist (ι (a n)) (ι (b n))) Filter.atTop
          (nhds (|s - t| * dist xhat yhat)) :=
        (halim.dist hblim).const_mul |s - t|
      have heq : ∀ n : ℕ, dist (ι (γ n s)) (ι (γ n t)) =
          |s - t| * dist (ι (a n)) (ι (b n)) := fun n => by
        rw [hdist, hdist, hγsp n s hs t ht]
      exact tendsto_nhds_unique h1 (by simpa only [heq] using h2)
    · intro zhat
      have haz : ∀ n : ℕ, ∃ c : X, dist (ι c) zhat < 1 / ((n : ℝ) + 1) := fun n => by
        obtain ⟨_, ⟨c, rfl⟩, hc⟩ := Metric.mem_closure_iff.mp (hdense zhat)
          (1 / ((n : ℝ) + 1)) (by positivity)
        rw [dist_comm] at hc; exact ⟨c, hc⟩
      choose c hc using haz
      have hclim : Filter.Tendsto (fun n => ι (c n)) Filter.atTop (nhds zhat) := by
        refine Metric.tendsto_atTop.mpr (fun ε hε => ?_)
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε); refine ⟨N, fun n hn => lt_trans (hc n) ?_⟩
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 / ε < (n : ℝ) + 1 :=
          lt_of_lt_of_le hN (by have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith only [this])
        linarith only [(div_lt_iff₀ hε).mp h1]
      have hlhs : Filter.Tendsto (fun n => dist (ι (c n)) (ι (γ n (1 / 2))) ^ 2) Filter.atTop
          (nhds (dist zhat (ghat (1 / 2)) ^ 2)) :=
        (hclim.dist (hghat (1 / 2) hhm)).pow 2
      have hrhs : Filter.Tendsto
          (fun n => (dist (ι (c n)) (ι (a n)) ^ 2 + dist (ι (c n)) (ι (b n)) ^ 2) / 2 -
            dist (ι (a n)) (ι (b n)) ^ 2 / 4) Filter.atTop
          (nhds ((dist zhat xhat ^ 2 + dist zhat yhat ^ 2) / 2 - dist xhat yhat ^ 2 / 4)) :=
        ((((hclim.dist halim).pow 2).add ((hclim.dist hblim).pow 2)).div_const 2).sub
          (((halim.dist hblim).pow 2).div_const 4)
      refine le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall (fun n => ?_))
      simp only [hdist]; exact hγmid n (c n)
  refine ⟨hcat, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ghat hghat t ht; obtain ⟨γ, h0, h1, hsp, _⟩ := hX x y
  have hlift : IsUnitGeodesic (ι x) (ι y) (fun s => ι (γ s)) :=
    ⟨congr_arg ι h0, congr_arg ι h1, fun s hs u hu => by dsimp only; rw [hdist, hdist,
      hsp s hs u hu]⟩
  have heq := ((aux15 hcat).1 (ι x) (ι y)).2 ghat _ hghat hlift t ht
  rw [heq]; exact ⟨γ t, rfl⟩

/-- General `CAT(0)` and `CAT(-1)` barycenter theorem: `CAT(-1)` implies `CAT(0)`; every `CAT(0)`
space is uniquely geodesic and satisfies Sturm's quadratic variance inequality (hence global
uniqueness of finite and Borel barycenters); every measure supported on a nonempty complete (in
particular compact) geodesically convex set — hence every compactly supported measure on a space
with `HasCompactConvexExhaustion`, as well as every measure on at most `2` points — admits a
unique global barycenter; and in general a finite measure on `X` admits a barycenter in `X` if
and only if its unique barycenter in the Hadamard completion `UniformSpace.Completion X` lies in
the image of `X`. -/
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
  refine ⟨(aux15 hX).1, fun h => aux12 h,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m p w hw b hb
    have hvar := aux21 hX hw hb; refine ⟨hvar, fun b' hb' => ?_⟩
    have h1 := hvar b'; have h2 : frechetEnergy p w b' ≤ frechetEnergy p w b := hb' (Set.mem_univ _)
    have h0sq : dist b' b ^ 2 ≤ 0 := by linarith only [h1, h2]
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0sq (sq_nonneg _)))
  · intro K hKc hKconv m p w hw hsupp
    exact aux24 hX hKc hKconv p hw hsupp
  · intro _ _ μ _ K hKne hKc hKconv hsupp ⟨x₀, hint⟩
    exact aux25 hX hKne hKc hKconv μ hsupp hint
  · intro ⟨K, hK, hcov⟩ _ _ μ _ S hSc hsupp
    have hmono : Monotone K :=
      monotone_nat_of_le_succ (fun j => (hK j).2.2.trans interior_subset)
    have hSne : S.Nonempty := by
      by_contra hSe
      rw [Set.not_nonempty_iff_eq_empty.mp hSe, Set.compl_empty] at hsupp
      have h1 : μ Set.univ = 1 := MeasureTheory.measure_univ; rw [hsupp] at h1; exact zero_ne_one h1
    have hsub_ex : ∃ j : ℕ, S ⊆ K j := by
      have hcov' : S ⊆ ⋃ j : ℕ, interior (K (j + 1)) := by
        intro y _; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ y)
        exact Set.mem_iUnion.mpr ⟨j, (hK j).2.2 hj⟩
      obtain ⟨F, hF⟩ := hSc.elim_finite_subcover (fun j : ℕ => interior (K (j + 1)))
        (fun _ => isOpen_interior) hcov'
      refine ⟨F.sup (fun j => j + 1), fun y hy => ?_⟩
      obtain ⟨j, hjF, hyj⟩ := Set.mem_iUnion₂.mp (hF hy)
      exact hmono (Finset.le_sup (f := fun i => i + 1) hjF) (interior_subset hyj)
    obtain ⟨j, hj⟩ := hsub_ex; have hKj_ne : (K j).Nonempty := hSne.mono hj
    have hKj_supp : μ (K j)ᶜ = 0 :=
      MeasureTheory.measure_mono_null (Set.compl_subset_compl.mpr hj) hsupp
    obtain ⟨x₀, hx₀⟩ := hKj_ne; obtain ⟨R, hR⟩ := (hK j).1.isBounded.subset_closedBall x₀
    have hR0 : 0 ≤ max R 0 := le_max_right R 0
    have hint : MeasureTheory.Integrable (fun y => dist x₀ y ^ 2) μ := by
      refine (MeasureTheory.integrable_const (max R 0 ^ 2)).mono'
        ((continuous_const.dist continuous_id).pow 2).aestronglyMeasurable ?_
      have hae : ∀ᵐ y ∂μ, y ∈ K j := by rwa [MeasureTheory.ae_iff]
      filter_upwards [hae] with y hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hd : dist y x₀ ≤ max R 0 := le_trans (Metric.mem_closedBall.mp (hR hy)) (le_max_left R 0)
      rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hd 2
    obtain ⟨b, ⟨_, hb⟩, huniq⟩ := aux25 hX
      ⟨x₀, hx₀⟩ (hK j).1.isComplete (hK j).2.1 μ hKj_supp hint
    refine ⟨b, hb, fun b' hb' => ?_⟩
    have h1 := aux22 hX μ hint hb b'
    have h2 : measureFrechetEnergy μ b' ≤ measureFrechetEnergy μ b := hb' (Set.mem_univ _)
    have h0sq : dist b' b ^ 2 ≤ 0 := by linarith only [h1, h2]
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0sq (sq_nonneg _)))
  · intro m hm p w hw
    exact aux26 hX hm p hw
  · obtain ⟨hcat, hconv⟩ := aux27 hX
    refine ⟨hcat, hconv, fun {m} p {w} hw => ?_⟩
    let phat : Fin m → UniformSpace.Completion X := fun i => (p i : UniformSpace.Completion X)
    obtain ⟨bhat, ⟨_, hbhat⟩, huniq⟩ := aux24 hcat
      (K := Set.univ) isComplete_univ (fun _ _ _ _ _ _ _ _ => Set.mem_univ _) phat hw
      (fun _ _ => Set.mem_univ _)
    have hfe : ∀ x : X, frechetEnergy phat w (x : UniformSpace.Completion X) =
        frechetEnergy p w x := fun x => by
      unfold frechetEnergy; simp only [phat, UniformSpace.Completion.dist_eq]
    have hiff : (∃ b : X, IsFiniteBarycenter p w b) ↔
        bhat ∈ Set.range ((↑) : X → UniformSpace.Completion X) := by
      constructor
      · rintro ⟨b, hb⟩
        have hb_hat : IsFiniteBarycenter phat w (b : UniformSpace.Completion X) := by
          intro zhat _; have hdense := UniformSpace.Completion.denseRange_coe (α := X)
          have hfc : Continuous (frechetEnergy phat w) := by unfold frechetEnergy; fun_prop
          have hcl : ∀ ε : ℝ, 0 < ε →
              frechetEnergy phat w (b : UniformSpace.Completion X) ≤
                frechetEnergy phat w zhat + ε := by
            intro ε hε; obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.mp hfc.continuousAt ε hε
            obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp (hdense zhat) δ hδ
            rw [dist_comm] at hz; have hlt := hδc hz; rw [Real.dist_eq] at hlt
            have hle : frechetEnergy p w b ≤ frechetEnergy p w z := hb (Set.mem_univ _)
            rw [← hfe b, ← hfe z] at hle; linarith only [hle, (abs_lt.mp hlt).2]
          change frechetEnergy phat w (b : UniformSpace.Completion X) ≤ frechetEnergy phat w zhat
          by_contra hgt
          have hd : 0 < frechetEnergy phat w (b : UniformSpace.Completion X) -
              frechetEnergy phat w zhat := sub_pos.mpr (not_le.mp hgt)
          have := hcl _ (half_pos hd); linarith only [this, hd]
        have heq : (b : UniformSpace.Completion X) = bhat := huniq _ ⟨Set.mem_univ _, hb_hat⟩
        exact ⟨b, heq⟩
      · rintro ⟨b, rfl⟩
        refine ⟨b, fun z _ => ?_⟩
        change frechetEnergy p w b ≤ frechetEnergy p w z
        rw [← hfe b, ← hfe z]; exact hbhat (Set.mem_univ _)
    exact ⟨bhat, ⟨hbhat, hiff⟩, fun c ⟨hc, _⟩ => huniq c ⟨Set.mem_univ _, hc⟩⟩

/-! ### Section 2: Sturm--Wronskian Cosine Comparison, Link Convexity, Jung, Helly, and Duality -/

private lemma aux28 {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) Real.pi) :
    ρ * Real.cos ρ ≤ Real.sin ρ := by
  rcases eq_or_lt_of_le hρ.1 with rfl | hpos
  · simp
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) ρ,
      HasDerivAt (fun x => Real.sin x - x * Real.cos x) (t * Real.sin t) t := by
    intro t _; have h1 := Real.hasDerivAt_sin t
    have h2 := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    exact (h1.sub h2).congr_deriv (by simp [id])
  have hci : ContinuousOn (fun t : ℝ => t * Real.sin t) (Set.uIcc 0 ρ) := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (by rwa [Set.uIcc_of_le hpos.le] at ht)) hci.intervalIntegrable
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..ρ, t * Real.sin t :=
    intervalIntegral.integral_nonneg hpos.le (fun t ht =>
      mul_nonneg ht.1 (Real.sin_nonneg_of_mem_Icc ⟨ht.1, le_trans ht.2 hρ.2⟩))
  simp only [Real.sin_zero, zero_mul, sub_zero] at hint; linarith only [hint, hnn]

private lemma aux29 {k : ℕ} {x y u : Link k}
    (hL_pos : 0 < dist x y) (hL_lt : dist x y < Real.pi)
    (hxu : dist x u ≤ Real.pi) (hyu : dist y u ≤ Real.pi)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    (Real.sin ((1 - lam) * dist x y) * Real.cos (dist x u) +
        Real.sin (lam * dist x y) * Real.cos (dist y u)) / Real.sin (dist x y) ≤
      Real.cos (dist ((1 - lam) • x + lam • y) u) := by
  set L : ℝ := dist x y
  have hsinL : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hL_pos hL_lt
  rcases eq_or_lt_of_le hlam.1 with rfl | hlam0
  · simp [mul_div_cancel_left₀ _ hsinL.ne']
  rcases eq_or_lt_of_le hlam.2 with rfl | hlam1
  · simp [mul_div_cancel_left₀ _ hsinL.ne']
  let e : Link k := L⁻¹ • (y - x)
  have he_norm : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL_pos]
    rw [← dist_eq_norm, dist_comm]; exact inv_mul_cancel₀ hL_pos.ne'
  let p : ℝ := inner ℝ (x - u) e
  let q2 : ℝ := ‖x - u‖ ^ 2 - p ^ 2
  have hq2_nn : 0 ≤ q2 := by
    have hcs := abs_real_inner_le_norm (x - u) e; rw [he_norm, mul_one] at hcs
    have hsq : p ^ 2 ≤ ‖x - u‖ ^ 2 := by
      rw [← sq_abs p]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    dsimp only [q2]; linarith only [hsq]
  have hdist_sq : ∀ t : ℝ, dist (x + t • e) u ^ 2 = (t + p) ^ 2 + q2 := by
    intro t; rw [dist_eq_norm]; have hsplit : x + t • e - u = (x - u) + t • e := by abel
    rw [hsplit, @norm_add_sq_real (Link k), norm_smul, he_norm, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_smul_right]
    dsimp only [p, q2]; ring
  have hxL : x + L • e = y := by
    simp only [e, smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul, add_sub_cancel]
  have hconv_eq : (1 - lam) • x + lam • y = x + (lam * L) • e := by
    simp only [e, smul_smul, mul_assoc, mul_inv_cancel₀ hL_pos.ne', mul_one, smul_sub, sub_smul,
      one_smul]
    abel
  have hpert : ∀ ε : ℝ, 0 < ε →
      let ρε : ℝ → ℝ := fun t => Real.sqrt ((t + p) ^ 2 + (q2 + ε ^ 2))
      let g : ℝ → ℝ := fun t => Real.cos (ρε t)
      (∀ t ∈ Set.Icc (0 : ℝ) L, Real.sin (ρε t) - ρε t * Real.cos (ρε t) ≥ 0) →
      (Real.sin (L - lam * L) * g 0 + Real.sin (lam * L) * g L) / Real.sin L ≤ g (lam * L) := by
    intro ε hε ρε g hpos_u
    have hρ_pos : ∀ t : ℝ, 0 < ρε t := fun t =>
      Real.sqrt_pos.mpr (by nlinarith only [sq_nonneg (t + p), hq2_nn, sq_pos_of_pos hε])
    have hρ_sq : ∀ t : ℝ, ρε t ^ 2 = (t + p) ^ 2 + (q2 + ε ^ 2) := fun t =>
      Real.sq_sqrt (by nlinarith only [sq_nonneg (t + p), hq2_nn, sq_nonneg ε])
    have hρ_d : ∀ t : ℝ, HasDerivAt ρε ((t + p) / ρε t) t := by
      intro t
      have hq_d : HasDerivAt (fun s => (s + p) ^ 2 + (q2 + ε ^ 2)) (2 * (t + p)) t := by
        have h1 := ((hasDerivAt_id t).add_const p).pow 2; have h2 := h1.add_const (q2 + ε ^ 2)
        exact h2.congr_deriv (by simp [id])
      have hc := (aux0
        (by nlinarith only [sq_nonneg (t + p), hq2_nn, sq_pos_of_pos hε])).comp t hq_d
      refine hc.congr_deriv ?_
      change (1 / (2 * ρε t)) * (2 * (t + p)) = (t + p) / ρε t
      have h0 := (hρ_pos t).ne'; field_simp [h0]
    have hg_d : ∀ t : ℝ, HasDerivAt g (-Real.sin (ρε t) * ((t + p) / ρε t)) t := fun t => by
      exact (Real.hasDerivAt_cos (ρε t)).comp t (hρ_d t)
    let gp : ℝ → ℝ := fun t => -Real.sin (ρε t) * ((t + p) / ρε t)
    let gpp : ℝ → ℝ := fun t =>
      -g t - ((q2 + ε ^ 2) / ρε t ^ 3) * (Real.sin (ρε t) - ρε t * Real.cos (ρε t))
    have hgp_d : ∀ t : ℝ, HasDerivAt gp (gpp t) t := by
      intro t
      have h1 : HasDerivAt (fun s => -Real.sin (ρε s)) (-Real.cos (ρε t) * ((t + p) / ρε t)) t := by
        have := ((Real.hasDerivAt_sin (ρε t)).comp t (hρ_d t)).neg; exact this.congr_deriv (by ring)
      have h2 : HasDerivAt (fun s => (s + p) / ρε s)
          ((ρε t - (t + p) * ((t + p) / ρε t)) / ρε t ^ 2) t := by
        have := ((hasDerivAt_id t).add_const p).div (hρ_d t) (hρ_pos t).ne'
        exact this.congr_deriv (by simp [id])
      have hm := h1.mul h2; refine hm.congr_deriv ?_
      dsimp only [gpp, g]; have h0 : ρε t ≠ 0 := (hρ_pos t).ne'; have hsq := hρ_sq t; field_simp
      linear_combination (Real.sin (ρε t) - ρε t * Real.cos (ρε t)) * (-hsq)
    let bfn : ℝ → ℝ := fun t => (Real.sin (L - t) * g 0 + Real.sin t * g L) / Real.sin L
    let h : ℝ → ℝ := fun t => g t - bfn t
    let hp : ℝ → ℝ := fun t => gp t - (-Real.cos (L - t) * g 0 + Real.cos t * g L) / Real.sin L
    let hpp : ℝ → ℝ := fun t => gpp t + bfn t
    have hh_d : ∀ t : ℝ, HasDerivAt h (hp t) t := by
      intro t
      have hb1 : HasDerivAt (fun s => Real.sin (L - s) * g 0) (-Real.cos (L - t) * g 0) t := by
        have := ((Real.hasDerivAt_sin (L - t)).comp t
          ((hasDerivAt_const t L).sub (hasDerivAt_id t))).mul_const (g 0)
        exact this.congr_deriv (by ring)
      have hb2 : HasDerivAt (fun s => Real.sin s * g L) (Real.cos t * g L) t :=
        (Real.hasDerivAt_sin t).mul_const (g L)
      exact (hg_d t).sub ((hb1.add hb2).div_const (Real.sin L))
    have hhp_d : ∀ t : ℝ, HasDerivAt hp (hpp t) t := by
      intro t
      have hb1 : HasDerivAt (fun s => -Real.cos (L - s) * g 0) (-Real.sin (L - t) * g 0) t := by
        have := (((Real.hasDerivAt_cos (L - t)).comp t
          ((hasDerivAt_const t L).sub (hasDerivAt_id t))).neg).mul_const (g 0)
        exact this.congr_deriv (by ring)
      have hb2 : HasDerivAt (fun s => Real.cos s * g L) (-Real.sin t * g L) t := by
        have := (Real.hasDerivAt_cos t).mul_const (g L); exact this.congr_deriv (by ring)
      have hsub := (hgp_d t).sub ((hb1.add hb2).div_const (Real.sin L))
      exact hsub.congr_deriv (by dsimp only [hpp, bfn]; ring)
    have hsum_le : ∀ t ∈ Set.Icc (0 : ℝ) L, hpp t + h t ≤ 0 := by
      intro t ht
      have heq : hpp t + h t =
          -((q2 + ε ^ 2) / ρε t ^ 3) * (Real.sin (ρε t) - ρε t * Real.cos (ρε t)) := by
        simp only [hpp, h, gpp]; ring
      rw [heq]
      have hfac : 0 ≤ (q2 + ε ^ 2) / ρε t ^ 3 :=
        div_nonneg (by positivity) (pow_nonneg (hρ_pos t).le 3)
      have hu := hpos_u t ht; nlinarith only [hfac, hu]
    have hh0 : h 0 = 0 := by simp [h, bfn, mul_div_cancel_left₀ _ hsinL.ne']
    have hhL : h L = 0 := by simp [h, bfn, mul_div_cancel_left₀ _ hsinL.ne']
    set t₀ : ℝ := lam * L
    have ht₀_pos : 0 < t₀ := mul_pos hlam0 hL_pos
    have ht₀_lt : t₀ < L := by
      calc lam * L < 1 * L := mul_lt_mul_of_pos_right hlam1 hL_pos
        _ = L := one_mul L
    have hρ_cont : Continuous ρε := by simp only [ρε]; fun_prop
    have hc_all : Continuous (fun s => (hpp s + h s)) := by
      simp only [hpp, h, gpp, bfn, g]
      refine Continuous.add (Continuous.add (Continuous.sub (Continuous.neg ?_) ?_) ?_) ?_
      · fun_prop
      · refine Continuous.mul (Continuous.div continuous_const (hρ_cont.pow 3)
          (fun s => (pow_pos (hρ_pos s) 3).ne')) (by fun_prop)
      · fun_prop
      · fun_prop
    let W₁ : ℝ → ℝ := fun s => hp s * Real.sin s - h s * Real.cos s
    have hW₁_d : ∀ s : ℝ, HasDerivAt W₁ ((hpp s + h s) * Real.sin s) s := by
      intro s
      have := ((hhp_d s).mul (Real.hasDerivAt_sin s)).sub ((hh_d s).mul (Real.hasDerivAt_cos s))
      exact this.congr_deriv (by ring)
    have hi₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t₀)
      (fun s _ => hW₁_d s) ((hc_all.mul Real.continuous_sin).continuousOn.intervalIntegrable)
    have hle₁ : ∫ s in (0 : ℝ)..t₀, (hpp s + h s) * Real.sin s ≤ 0 := by
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..t₀, -(hpp s + h s) * Real.sin s :=
        intervalIntegral.integral_nonneg ht₀_pos.le fun s hs => by
          have hsin_nn : 0 ≤ Real.sin s :=
            Real.sin_nonneg_of_mem_Icc ⟨hs.1, le_trans hs.2 (le_trans ht₀_lt.le hL_lt.le)⟩
          have hnp := hsum_le s ⟨hs.1, le_trans hs.2 ht₀_lt.le⟩; nlinarith only [hsin_nn, hnp]
      have : (∫ s in (0 : ℝ)..t₀, (hpp s + h s) * Real.sin s) =
          -(∫ s in (0 : ℝ)..t₀, -(hpp s + h s) * Real.sin s) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr (fun s _ => by ring)
      linarith only [hnn, this]
    have hw1 : hp t₀ * Real.sin t₀ - h t₀ * Real.cos t₀ ≤ 0 := by
      have hW₁0 : W₁ 0 = 0 := by simp [W₁, hh0]
      linarith only [hi₁, hle₁, hW₁0]
    let W₂ : ℝ → ℝ := fun s => hp s * Real.sin (L - s) + h s * Real.cos (L - s)
    have hW₂_d : ∀ s : ℝ, HasDerivAt W₂ ((hpp s + h s) * Real.sin (L - s)) s := by
      intro s
      have hs1 : HasDerivAt (fun r => Real.sin (L - r)) (-Real.cos (L - s)) s := by
        have := (Real.hasDerivAt_sin (L - s)).comp s ((hasDerivAt_const s L).sub (hasDerivAt_id s))
        exact this.congr_deriv (by ring)
      have hs2 : HasDerivAt (fun r => Real.cos (L - r)) (Real.sin (L - s)) s := by
        have := (Real.hasDerivAt_cos (L - s)).comp s ((hasDerivAt_const s L).sub (hasDerivAt_id s))
        exact this.congr_deriv (by ring)
      have := ((hhp_d s).mul hs1).add ((hh_d s).mul hs2); exact this.congr_deriv (by ring)
    have hi₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₀) (b := L)
      (fun s _ => hW₂_d s)
      ((hc_all.mul (Real.continuous_sin.comp (continuous_const.sub continuous_id))
        ).continuousOn.intervalIntegrable)
    have hle₂ : ∫ s in t₀..L, (hpp s + h s) * Real.sin (L - s) ≤ 0 := by
      have hnn : 0 ≤ ∫ s in t₀..L, -(hpp s + h s) * Real.sin (L - s) :=
        intervalIntegral.integral_nonneg ht₀_lt.le (fun s hs => by
        have hsin_nn : 0 ≤ Real.sin (L - s) :=
          Real.sin_nonneg_of_mem_Icc ⟨by linarith only [hs.2],
            by linarith only [hs.1, ht₀_pos, hL_lt.le]⟩
        have hnp := hsum_le s ⟨le_trans ht₀_pos.le hs.1, hs.2⟩; nlinarith only [hsin_nn, hnp])
      have : (∫ s in t₀..L, (hpp s + h s) * Real.sin (L - s)) =
          -(∫ s in t₀..L, -(hpp s + h s) * Real.sin (L - s)) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr (fun s _ => by ring)
      linarith only [hnn, this]
    have hw2 : 0 ≤ hp t₀ * Real.sin (L - t₀) + h t₀ * Real.cos (L - t₀) := by
      have hW₂L : W₂ L = 0 := by simp [W₂, hhL]
      linarith only [hi₂, hle₂, hW₂L]
    have hs1_pos : 0 < Real.sin t₀ := Real.sin_pos_of_pos_of_lt_pi ht₀_pos (lt_trans ht₀_lt hL_lt)
    have hs2_pos : 0 < Real.sin (L - t₀) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith only [ht₀_lt]) (by linarith only [ht₀_pos, hL_lt])
    have hcomb : -h t₀ * Real.sin L ≤ 0 := by
      have hadd : Real.sin L =
          Real.sin t₀ * Real.cos (L - t₀) + Real.cos t₀ * Real.sin (L - t₀) := by
        have : L = t₀ + (L - t₀) := by ring
        conv_lhs => rw [this, Real.sin_add]
      rw [hadd]; nlinarith only [hw1, hw2, hs1_pos, hs2_pos]
    have hht : 0 ≤ h t₀ := by nlinarith only [hcomb, hsinL]
    dsimp only [h, bfn] at hht; linarith only [hht]
  have hu_ext : ∀ ρ ∈ Set.Icc (0 : ℝ) (5 * Real.pi / 4), 0 ≤ Real.sin ρ - ρ * Real.cos ρ := by
    intro ρ hρ
    by_cases hle : ρ ≤ Real.pi
    · linarith only [aux28 ⟨hρ.1, hle⟩]
    · have hgt : Real.pi < ρ := not_le.mp hle
      let θ : ℝ := ρ - Real.pi; have hθ0 : 0 < θ := by dsimp only [θ]; linarith only [hgt]
      have hθ1 : θ ≤ Real.pi / 4 := by dsimp only [θ]; linarith only [hρ.2]
      have hrew : ρ = θ + Real.pi := by dsimp only [θ]; ring
      rw [hrew, Real.sin_add_pi, Real.cos_add_pi]
      have htan : Real.sin θ ≤ Real.cos θ := by
        have hsub : Real.sin (Real.pi / 4 - θ) = (Real.sqrt 2 / 2) * (Real.cos θ - Real.sin θ) := by
          rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
        have hnn : 0 ≤ Real.sin (Real.pi / 4 - θ) :=
          Real.sin_nonneg_of_mem_Icc ⟨by linarith only [hθ1],
            by linarith only [hθ0, Real.pi_pos]⟩
        have hs2 : 0 < Real.sqrt 2 / 2 := by positivity
        nlinarith only [hsub, hnn, hs2]
      have hc_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith only [hθ0, Real.pi_pos],
          by linarith only [hθ1, Real.pi_pos]⟩
      have hpi1 : 1 ≤ θ + Real.pi := by linarith only [hθ0, Real.two_le_pi]
      nlinarith only [htan, hc_pos, hpi1]
  have hρ_bound : ∀ ε : ℝ, 0 < ε → ε ≤ Real.pi / 4 → ∀ t ∈ Set.Icc (0 : ℝ) L,
      Real.sqrt ((t + p) ^ 2 + (q2 + ε ^ 2)) ≤ 5 * Real.pi / 4 := by
    intro ε hε hε_le t ht
    have hsq_le : (t + p) ^ 2 + q2 ≤ Real.pi ^ 2 := by
      rw [← hdist_sq t]
      let μ : ℝ := t / L; have hμ0 : 0 ≤ μ := div_nonneg ht.1 hL_pos.le
      have hμ1 : μ ≤ 1 := (div_le_one hL_pos).mpr ht.2
      have hpt : x + t • e = (1 - μ) • x + μ • y := by
        dsimp only [e, μ]; rw [smul_smul, show t * L⁻¹ = t / L by ring]; module
      have hle_pi : dist (x + t • e) u ≤ Real.pi := by
        rw [hpt, dist_eq_norm]
        have hsp : (1 - μ) • x + μ • y - u = (1 - μ) • (x - u) + μ • (y - u) := by module
        rw [hsp]
        calc ‖(1 - μ) • (x - u) + μ • (y - u)‖
            ≤ ‖(1 - μ) • (x - u)‖ + ‖μ • (y - u)‖ := norm_add_le _ _
          _ = (1 - μ) * dist x u + μ * dist y u := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hμ1),
                Real.norm_of_nonneg hμ0, dist_eq_norm, dist_eq_norm]
          _ ≤ (1 - μ) * Real.pi + μ * Real.pi :=
              add_le_add (mul_le_mul_of_nonneg_left hxu (sub_nonneg.mpr hμ1))
                (mul_le_mul_of_nonneg_left hyu hμ0)
          _ = Real.pi := by ring
      exact pow_le_pow_left₀ dist_nonneg hle_pi 2
    have htot : (t + p) ^ 2 + (q2 + ε ^ 2) ≤ (5 * Real.pi / 4) ^ 2 := by
      nlinarith only [hsq_le, hε, hε_le, Real.pi_pos]
    rw [← Real.sqrt_sq (by linarith only [Real.pi_pos] : 0 ≤ 5 * Real.pi / 4)]
    exact Real.sqrt_le_sqrt htot
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (Real.sin (L - lam * L) * Real.cos (Real.sqrt ((0 + p) ^ 2 + (q2 + ε ^ 2))) +
        Real.sin (lam * L) * Real.cos (Real.sqrt ((L + p) ^ 2 + (q2 + ε ^ 2)))) /
        Real.sin L ≤
      Real.cos (Real.sqrt ((lam * L + p) ^ 2 + (q2 + ε ^ 2))) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < Real.pi / 4)] with ε ⟨hε0, hε1⟩
    exact hpert ε hε0 (fun t ht => hu_ext _ ⟨Real.sqrt_nonneg _, hρ_bound ε hε0 hε1.le t ht⟩)
  have h0eq : Real.sqrt ((0 + p) ^ 2 + q2) = dist x u := by
    rw [← hdist_sq 0, zero_smul, add_zero, Real.sqrt_sq dist_nonneg]
  have hLeq : Real.sqrt ((L + p) ^ 2 + q2) = dist y u := by
    rw [← hdist_sq L, hxL, Real.sqrt_sq dist_nonneg]
  have hteq : Real.sqrt ((lam * L + p) ^ 2 + q2) = dist ((1 - lam) • x + lam • y) u := by
    rw [← hdist_sq (lam * L), ← hconv_eq, Real.sqrt_sq dist_nonneg]
  have hsub_lam : L - lam * L = (1 - lam) * L := by ring
  have hlhs : Filter.Tendsto (fun ε : ℝ =>
      (Real.sin (L - lam * L) * Real.cos (Real.sqrt ((0 + p) ^ 2 + (q2 + ε ^ 2))) +
        Real.sin (lam * L) * Real.cos (Real.sqrt ((L + p) ^ 2 + (q2 + ε ^ 2)))) /
        Real.sin L) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((Real.sin ((1 - lam) * L) * Real.cos (dist x u) +
        Real.sin (lam * L) * Real.cos (dist y u)) / Real.sin L)) := by
    have hc : Continuous (fun ε : ℝ =>
      (Real.sin (L - lam * L) * Real.cos (Real.sqrt ((0 + p) ^ 2 + (q2 + ε ^ 2))) +
        Real.sin (lam * L) * Real.cos (Real.sqrt ((L + p) ^ 2 + (q2 + ε ^ 2)))) /
        Real.sin L) := by fun_prop
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, h0eq, hLeq,
      hsub_lam] using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hrhs : Filter.Tendsto (fun ε : ℝ => Real.cos (Real.sqrt ((lam * L + p) ^ 2 + (q2 + ε ^ 2))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.cos (dist ((1 - lam) • x + lam • y) u))) := by
    have hc : Continuous
        (fun ε : ℝ => Real.cos (Real.sqrt ((lam * L + p) ^ 2 + (q2 + ε ^ 2)))) := by fun_prop
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, hteq] using
      hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hlhs hrhs hev

private lemma aux30 {k : ℕ} {P : Set (Link k)}
    (hPne : P.Nonempty) (hPc : IsCompact P) (hPconv : Convex ℝ P) (v : Link k) :
    ∃ q ∈ P, ∀ u ∈ P, dist v q ^ 2 + dist q u ^ 2 ≤ dist v u ^ 2 := by
  obtain ⟨q, hqP, hmin⟩ := hPc.exists_isMinOn hPne
    ((continuous_const.dist continuous_id).pow 2).continuousOn
  refine ⟨q, hqP, fun u huP => ?_⟩
  have hvar : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ 2 * inner ℝ (v - q) (q - u) + t * ‖q - u‖ ^ 2 := by
    intro t ht
    have hmem : (1 - t) • q + t • u ∈ P := hPconv hqP huP (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have hle : dist v q ^ 2 ≤ dist v ((1 - t) • q + t • u) ^ 2 := hmin hmem
    rw [dist_eq_norm, dist_eq_norm] at hle
    have hsp : v - ((1 - t) • q + t • u) = (v - q) + t • (q - u) := by module
    rw [hsp, @norm_add_sq_real (Link k), norm_smul, Real.norm_of_nonneg ht.1.le, mul_pow,
      real_inner_smul_right] at hle
    have hmul : t * 0 ≤ t * (2 * inner ℝ (v - q) (q - u) + t * ‖q - u‖ ^ 2) := by
      linarith only [hle]
    exact le_of_mul_le_mul_left hmul ht.1
  have hneBot : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
  have hlim : Filter.Tendsto (fun t : ℝ => 2 * inner ℝ (v - q) (q - u) + t * ‖q - u‖ ^ 2)
      (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (2 * inner ℝ (v - q) (q - u))) := by
    have hc : Continuous (fun t : ℝ => 2 * inner ℝ (v - q) (q - u) + t * ‖q - u‖ ^ 2) := by fun_prop
    simpa only [zero_mul, add_zero] using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hip : 0 ≤ 2 * inner ℝ (v - q) (q - u) :=
    ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin hvar)
  simp only [dist_eq_norm]; have hsp : v - u = (v - q) + (q - u) := by abel
  rw [hsp, @norm_add_sq_real (Link k)]; linarith only [hip]

private lemma aux31 {k : ℕ} {Ω : Set (Link k)}
    (hΩne : Ω.Nonempty) (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω) :
    ∃ P : ℕ → Set (Link k),
      (∀ j : ℕ, (P j).Nonempty ∧ IsCompact (P j) ∧ Convex ℝ (P j) ∧
        P j ⊆ Ω ∧ P j ⊆ interior (P (j + 1))) ∧
      (⋃ j : ℕ, P j) = Ω := by
  obtain ⟨v₀, hv₀⟩ := hΩne; obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp hΩo v₀ hv₀
  let ρ : ℕ → ℝ := fun j => (δ₀ / 2) / ((j : ℝ) + 1)
  have hρ_pos : ∀ j : ℕ, 0 < ρ j := fun j => div_pos (half_pos hδ₀) (by positivity)
  have hρ_lt : ∀ j : ℕ, ρ (j + 1) < ρ j := fun j =>
    div_lt_div_of_pos_left (half_pos hδ₀) (by positivity) (by push_cast; linarith only [])
  let Q : ℕ → Set (Link k) := fun j => {v : Link k | v ∈ closure Ω ∧ ∀ w ∉ Ω, ρ j ≤ dist v w}
  have hQ_sub : ∀ j : ℕ, Q j ⊆ Ω := fun j v ⟨_, hv⟩ => by
    by_contra hvΩ
    have := hv v hvΩ; rw [dist_self] at this; linarith only [this, hρ_pos j]
  have hQ_ne : ∀ j : ℕ, (Q j).Nonempty := fun j => ⟨v₀, subset_closure hv₀, fun w hw => by
    by_contra hlt
    have h1 : ρ j ≤ δ₀ / 2 :=
      div_le_self (half_pos hδ₀).le (by linarith only [Nat.cast_nonneg (α := ℝ) j])
    have hw_in : dist w v₀ < δ₀ := by rw [dist_comm]; linarith only [not_le.mp hlt, h1, hδ₀]
    exact hw (hball₀ (Metric.mem_ball.mpr hw_in))⟩
  have hQ_closed : ∀ j : ℕ, IsClosed (Q j) := fun j =>
    have h : Q j = closure Ω ∩ ⋂ w ∈ Ωᶜ, {v : Link k | ρ j ≤ dist v w} := by ext v; simp [Q]
    h ▸ isClosed_closure.inter (isClosed_biInter
      fun w _ => isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hQ_compact : ∀ j : ℕ, IsCompact (Q j) := fun j =>
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hQ_closed j, hΩb.subset (hQ_sub j)⟩
  have hQ_conv : ∀ j : ℕ, Convex ℝ (Q j) := by
    intro j x hx y hy a b ha hb hab; refine ⟨hΩc.closure hx.1 hy.1 ha hb hab, fun w hw => ?_⟩
    by_contra hlt
    have hlt' : dist (a • x + b • y) w < ρ j := not_le.mp hlt
    let u : Link k := w - (a • x + b • y)
    have hu : ‖u‖ < ρ j := by rw [← dist_eq_norm, dist_comm]; exact hlt'
    have hxu : x + u ∈ Ω := by
      by_contra h1
      have := hx.2 (x + u) h1
      rw [dist_eq_norm, show x - (x + u) = -u by abel, norm_neg] at this; linarith only [this, hu]
    have hyu : y + u ∈ Ω := by
      by_contra h2
      have := hy.2 (y + u) h2
      rw [dist_eq_norm, show y - (y + u) = -u by abel, norm_neg] at this; linarith only [this, hu]
    have hcomb : a • (x + u) + b • (y + u) = w := by
      simp only [smul_add, ← add_assoc]
      have : a • x + b • y + (a • u + b • u) = a • x + b • y + (a + b) • u := by rw [add_smul]
      have h2 : a • x + a • u + b • y + b • u = a • x + b • y + (a + b) • u := by
        rw [add_smul]; abel
      rw [h2, hab, one_smul]; simp only [u, add_sub_cancel]
    exact hw (hcomb ▸ hΩc hxu hyu ha hb hab)
  have hQ_int : ∀ j : ℕ, Q j ⊆ interior (Q (j + 1)) := by
    intro j v hv; refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ?_)
    refine ⟨ρ j - ρ (j + 1), sub_pos.mpr (hρ_lt j), fun z hz => ?_⟩
    have hzv : dist z v < ρ j - ρ (j + 1) := Metric.mem_ball.mp hz
    have hwin : ∀ w ∉ Ω, ρ (j + 1) ≤ dist z w := by
      intro w hw; have hvw : ρ j ≤ dist v w := hv.2 w hw
      have htri : dist v w ≤ dist v z + dist z w := dist_triangle v z w
      rw [dist_comm v z] at htri; linarith only [hvw, htri, hzv]
    have hzΩ : z ∈ Ω := by
      by_contra hz'
      have := hwin z hz'; rw [dist_self] at this; linarith only [this, hρ_pos (j + 1)]
    exact ⟨subset_closure hzΩ, hwin⟩
  refine ⟨Q, fun j => ⟨hQ_ne j, hQ_compact j, hQ_conv j, hQ_sub j, hQ_int j⟩, ?_⟩
  ext v; simp only [Set.mem_iUnion]; constructor
  · rintro ⟨j, hj⟩; exact hQ_sub j hj
  · intro hv
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩo v hv
    obtain ⟨j, hj⟩ := exists_nat_gt ((δ₀ / 2) / δ); refine ⟨j, subset_closure hv, fun w hw => ?_⟩
    have hρ_le : ρ j ≤ δ := by
      dsimp only [ρ]; rw [div_le_iff₀ (by positivity)]
      have h1 : δ₀ / 2 < δ * (j : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hj
      linarith only [h1, hδ]
    by_contra hlt
    have hw_in : dist w v < δ := by rw [dist_comm]; linarith only [not_le.mp hlt, hρ_le]
    exact hw (hball (Metric.mem_ball.mpr hw_in))

private lemma aux32 {k : ℕ} {Ω : Set (Link k)} {D : ℝ}
    (hΩne : Ω.Nonempty) (hD : 0 ≤ D) (hdiam : HasBoundedDiam Ω D) :
    0 ≤ circumradius Ω ∧ circumradius Ω ≤ D ∧ ∃ c : Link k, ∀ v ∈ Ω, dist v c ≤ circumradius Ω := by
  obtain ⟨v₀, hv₀⟩ := hΩne
  let S : Set ℝ := {R : ℝ | 0 ≤ R ∧ ∃ c : Link k, ∀ v ∈ Ω, dist v c ≤ R}
  have hD_mem : D ∈ S := ⟨hD, v₀, fun v hv => hdiam v hv v₀ hv₀⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hR => hR.1⟩
  have h0_le : 0 ≤ circumradius Ω := le_csInf ⟨D, hD_mem⟩ (fun _ hR => hR.1)
  have hle_D : circumradius Ω ≤ D := csInf_le hS_bdd hD_mem
  have hseq : ∀ n : ℕ, ∃ c : Link k, ∀ v ∈ Ω, dist v c ≤ circumradius Ω + 1 / ((n : ℝ) + 1) := by
    intro n; have hlt : circumradius Ω < circumradius Ω + 1 / ((n : ℝ) + 1) := by
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith only [this]
    obtain ⟨R, ⟨_, c, hc⟩, hRlt⟩ := exists_lt_of_csInf_lt ⟨D, hD_mem⟩ hlt
    exact ⟨c, fun v hv => le_trans (hc v hv) hRlt.le⟩
  choose c hc using hseq
  have hc_mem : ∀ n : ℕ, c n ∈ Metric.closedBall v₀ (D + 1) := by
    intro n; rw [Metric.mem_closedBall, dist_comm]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_self zero_le_one (by linarith only [Nat.cast_nonneg (α := ℝ) n])
    linarith only [hc n v₀ hv₀, hle_D, h1]
  obtain ⟨c₀, _, φ, hφ, hlim⟩ := (isCompact_closedBall v₀ (D + 1)).tendsto_subseq hc_mem
  refine ⟨h0_le, hle_D, c₀, fun v hv => ?_⟩
  have hlhs : Filter.Tendsto (fun n : ℕ => dist v (c (φ n))) Filter.atTop (nhds (dist v c₀)) :=
    continuous_const.dist continuous_id |>.continuousAt.tendsto.comp hlim
  have hrhs : Filter.Tendsto (fun n : ℕ => circumradius Ω + 1 / (((φ n : ℕ) : ℝ) + 1))
      Filter.atTop (nhds (circumradius Ω)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => 1 / (((φ n : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    simpa only [add_zero] using (tendsto_const_nhds (x := circumradius Ω)).add h0
  exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun n => hc (φ n) v hv)

private lemma aux33 {k m : ℕ} (hm : 1 ≤ m) (u : Fin m → Link k) {D : ℝ}
    (hD : 0 ≤ D) (hdiam : ∀ i j : Fin m, dist (u i) (u j) ≤ D) : ∃ c : Link k,
      (∀ i : Fin m, dist (u i) c ≤ Real.sqrt (((m : ℝ) - 1) / (2 * (m : ℝ))) * D) ∧
      (∀ i : Fin m, dist (u i) c ≤ Real.sqrt ((k : ℝ) / (2 * ((k : ℝ) + 1))) * D) := by
  let hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hm⟩, Finset.mem_univ _⟩
  let Δ : Set (Fin m → ℝ) := {α | (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1}
  let Φ : (Fin m → ℝ) → Link k := fun α => ∑ i : Fin m, α i • u i
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  let P : Set (Link k) := Φ '' Δ
  obtain ⟨_, hΔ_compact, hΔ_conv, _, hP_ne, hP_compact, _, _⟩ := aux10 hm u
  let f : Link k → ℝ := fun c => Finset.univ.sup' hne (fun i => dist (u i) c)
  have hf_cont : Continuous f :=
    Continuous.finset_sup'_apply _ fun i _ => continuous_const.dist continuous_id
  obtain ⟨c, hcP, hcmin⟩ := hP_compact.exists_isMinOn hP_ne hf_cont.continuousOn
  let R : ℝ := f c
  have hle_R : ∀ i : Fin m, dist (u i) c ≤ R := fun i =>
    Finset.le_sup' (f := fun j => dist (u j) c) (Finset.mem_univ i)
  have hR_nn : 0 ≤ R := le_trans dist_nonneg (hle_R ⟨0, lt_of_lt_of_le Nat.zero_lt_one hm⟩)
  by_cases hR0 : R = 0
  · refine ⟨c, fun i => le_trans (hR0 ▸ hle_R i) (by positivity),
      fun i => le_trans (hR0 ▸ hle_R i) (by positivity)⟩
  have hR_pos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
  let A : Finset (Fin m) := Finset.univ.filter (fun i => dist (u i) c = R)
  let ΔA : Set (Fin m → ℝ) := {α ∈ Δ | ∀ i, i ∉ A → α i = 0}
  have hA_ne : A.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun j => dist (u j) c)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩
  have hu_mem_KA : ∀ i ∈ A, u i ∈ Φ '' ΔA := by
    intro i hi; refine ⟨Pi.single i 1, ⟨⟨fun j => ?_, by simp⟩, fun j hj => ?_⟩, ?_⟩
    · by_cases h : j = i <;> simp [Pi.single, h]
    · exact Pi.single_eq_of_ne (fun h : j = i => hj (h.symm ▸ hi)) 1
    · simp [Φ]
  have hc_mem_KA : c ∈ Φ '' ΔA := by
    by_contra hnot
    have hΔA_closed : IsClosed ΔA := by
      have h : ΔA = Δ ∩ ⋂ i : Fin m, ⋂ (_ : i ∉ A), {α | α i = 0} := by ext α; simp [ΔA]
      exact h ▸ hΔ_compact.isClosed.inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const)
    have hKA_compact : IsCompact (Φ '' ΔA) :=
      (hΔ_compact.of_isClosed_subset hΔA_closed fun _ h => h.1).image hΦ_cont
    have hKA_conv : Convex ℝ (Φ '' ΔA) := by
      rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ a b ha hb hab
      refine ⟨a • α + b • β, ⟨hΔ_conv hα.1 hβ.1 ha hb hab, fun i hi => ?_⟩, ?_⟩
      · simp [hα.2 i hi, hβ.2 i hi]
      · simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
          Finset.sum_add_distrib, ← Finset.smul_sum]
    have hKA_ne : (Φ '' ΔA).Nonempty := by obtain ⟨i, hi⟩ := hA_ne; exact ⟨u i, hu_mem_KA i hi⟩
    obtain ⟨q, hqKA, hproj⟩ := aux30 hKA_ne hKA_compact hKA_conv c
    have hqc_pos : 0 < ‖q - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hnot (h ▸ hqKA))
    have hip : ∀ i ∈ A, ‖q - c‖ ^ 2 ≤ inner ℝ (u i - c) (q - c) := by
      intro i hi; have hp := hproj (u i) (hu_mem_KA i hi)
      simp only [dist_eq_norm] at hp; have hsp : c - u i = (c - q) + (q - u i) := by abel
      have h1 : ‖c - u i‖ ^ 2 = ‖c - q‖ ^ 2 + 2 * inner ℝ (c - q) (q - u i) + ‖q - u i‖ ^ 2 := by
        rw [hsp, @norm_add_sq_real (Link k)]
      have h2 : 0 ≤ inner ℝ (c - q) (q - u i) := by linarith only [hp, h1]
      have h3 : inner ℝ (u i - c) (q - c) = ‖q - c‖ ^ 2 + inner ℝ (c - q) (q - u i) := by
        have : u i - c = (q - c) - (q - u i) := by abel
        rw [this, inner_sub_left, real_inner_self_eq_norm_sq,
          show c - q = -(q - c) by abel, inner_neg_left, real_inner_comm (q - c) (q - u i)]
        ring
      linarith only [h2, h3]
    have hgap : ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i, i ∉ A → dist (u i) c + t * ‖q - c‖ < R := by
      by_cases hAc : (Aᶜ : Finset (Fin m)).Nonempty
      · let δ : ℝ := (Aᶜ).inf' hAc (fun i => R - dist (u i) c)
        have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hAc).mpr fun i hi => by
          have hni : i ∉ A := Finset.mem_compl.mp hi
          have hne : dist (u i) c ≠ R := fun h => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          exact sub_pos.mpr (lt_of_le_of_ne (hle_R i) hne)
        let t : ℝ := min (1 / 2) (δ / (2 * ‖q - c‖))
        have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
        have ht_lt : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        refine ⟨t, ⟨ht_pos, ht_lt⟩, fun i hi => ?_⟩
        have hδ_le : δ ≤ R - dist (u i) c :=
          Finset.inf'_le (f := fun j => R - dist (u j) c) (Finset.mem_compl.mpr hi)
        have ht_mul : t * ‖q - c‖ ≤ δ / 2 := by
          have hle : t ≤ δ / (2 * ‖q - c‖) := min_le_right _ _
          have := mul_le_mul_of_nonneg_right hle hqc_pos.le
          have hsimp : δ / (2 * ‖q - c‖) * ‖q - c‖ = δ / 2 := by field_simp [hqc_pos.ne']
          linarith only [this, hsimp]
        linarith only [hδ_le, ht_mul, hδ_pos]
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun i hi =>
          (hAc ⟨i, Finset.mem_compl.mpr hi⟩).elim⟩
    obtain ⟨t, ⟨ht0, ht1⟩, hsmall⟩ := hgap
    let ct : Link k := (1 - t) • c + t • q
    have hctP : ct ∈ P := by
      rcases hcP with ⟨α, hα, rfl⟩; rcases hqKA with ⟨β, hβ, rfl⟩
      refine ⟨(1 - t) • α + t • β, hΔ_conv hα hβ.1 (sub_nonneg.mpr ht1.le) ht0.le (by ring), ?_⟩
      simp only [Φ, ct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum]
    have hall_lt : ∀ i : Fin m, dist (u i) ct < R := by
      intro i
      by_cases hi : i ∈ A
      · have hiR : dist (u i) c = R := (Finset.mem_filter.mp hi).2
        have hsq : dist (u i) ct ^ 2 < R ^ 2 := by
          rw [dist_eq_norm]
          have hsp : u i - ct = (u i - c) - t • (q - c) := by dsimp only [ct]; module
          rw [hsp, @norm_sub_sq_real (Link k), norm_smul, Real.norm_of_nonneg ht0.le, mul_pow,
            real_inner_smul_right, ← dist_eq_norm, hiR]
          have hqsq : 0 < ‖q - c‖ ^ 2 := sq_pos_of_pos hqc_pos
          have hipi : ‖q - c‖ ^ 2 ≤ inner ℝ (u i - c) (q - c) := hip i hi
          have hmul1 : 0 < t * (1 - t) * ‖q - c‖ ^ 2 := mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) hqsq
          nlinarith only [hipi, ht0, hmul1]
        nlinarith only [hsq, dist_nonneg (x := u i) (y := ct), hR_pos]
      · have htri : dist (u i) ct ≤ dist (u i) c + t * ‖q - c‖ := by
          calc dist (u i) ct ≤ dist (u i) c + dist c ct := dist_triangle _ _ _
            _ = dist (u i) c + t * ‖q - c‖ := by
                congr 1; rw [dist_eq_norm]
                have : c - ct = -(t • (q - c)) := by dsimp only [ct]; module
                rw [this, norm_neg, norm_smul, Real.norm_of_nonneg ht0.le]
        exact lt_of_le_of_lt htri (hsmall i hi)
    have hflt : f ct < R := (Finset.sup'_lt_iff hne).mpr fun i _ => hall_lt i
    exact not_le_of_gt hflt (hcmin hctP)
  let supp : (Fin m → ℝ) → Finset (Fin m) := fun α => Finset.univ.filter (fun i => 0 < α i)
  have hex_min : ∃ α ∈ ΔA, Φ α = c ∧ (supp α).card ≤ k + 1 := by
    have hne_set : ∃ n : ℕ, ∃ α ∈ ΔA, Φ α = c ∧ (supp α).card = n := by
      rcases hc_mem_KA with ⟨α, hα, hΦα⟩; exact ⟨(supp α).card, α, hα, hΦα, rfl⟩
    classical
    let n₀ : ℕ := Nat.find hne_set; obtain ⟨α, hα, hΦα, hcard⟩ := Nat.find_spec hne_set
    refine ⟨α, hα, hΦα, ?_⟩
    by_contra hgt
    have hlt_n : k + 1 < (supp α).card := not_le.mp hgt
    let S := supp α
    let T : (S → ℝ) →ₗ[ℝ] ℝ × Link k :=
      { toFun := fun β => (∑ x : S, β x, ∑ x : S, β x • u x.1)
        map_add' := fun β₁ β₂ => by
          ext1
          · simp [Finset.sum_add_distrib]
          · simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r β => by
          ext1
          · simp [Finset.mul_sum]
          · simp [mul_smul, Finset.smul_sum] }
    have hnot_inj : ¬ Function.Injective T := by
      intro hinj; have hle_fr := LinearMap.finrank_le_finrank_of_injective hinj
      have hfr1 : Module.finrank ℝ (S → ℝ) = S.card := by rw [Module.finrank_pi, Fintype.card_coe]
      have hS_eq : S.card = (supp α).card := rfl
      have hfr2 : Module.finrank ℝ (ℝ × Link k) = 1 + k := by
        rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
      omega
    obtain ⟨β, hβ0, hβ_ne⟩ : ∃ β : S → ℝ, T β = 0 ∧ β ≠ 0 := by
      rw [injective_iff_map_eq_zero] at hnot_inj
      push Not at hnot_inj; exact hnot_inj
    have hsumβ : ∑ x : S, β x = 0 := congr_arg Prod.fst hβ0
    have hvecβ : ∑ x : S, β x • u x.1 = 0 := congr_arg Prod.snd hβ0
    have hex_pos : ∃ x : S, 0 < β x := by
      by_contra hnopos
      have hall_le : ∀ x : S, β x ≤ 0 := fun x => not_lt.mp fun h => hnopos ⟨x, h⟩
      obtain ⟨x₀, hx₀⟩ : ∃ x : S, β x ≠ 0 := Function.ne_iff.mp hβ_ne
      have hlt0 : ∑ x : S, β x < ∑ _x : S, (0 : ℝ) :=
        Finset.sum_lt_sum (fun x _ => hall_le x)
          ⟨x₀, Finset.mem_univ x₀, lt_of_le_of_ne (hall_le x₀) hx₀⟩
      rw [Finset.sum_const_zero] at hlt0; linarith only [hsumβ, hlt0]
    let Bpos : Finset S := Finset.univ.filter (fun x : S => 0 < β x)
    have hBpos_ne : Bpos.Nonempty := by
      obtain ⟨x, hx⟩ := hex_pos; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    obtain ⟨x₀, hx₀B, hτ_eq⟩ := Finset.exists_mem_eq_inf' hBpos_ne (fun x : S => α x.1 / β x)
    let τ : ℝ := α x₀.1 / β x₀; have hβx₀ : 0 < β x₀ := (Finset.mem_filter.mp hx₀B).2
    have hαx₀ : 0 < α x₀.1 := (Finset.mem_filter.mp x₀.2).2
    have hτ_pos : 0 < τ := div_pos hαx₀ hβx₀
    have hτ_le : ∀ x : S, 0 < β x → τ ≤ α x.1 / β x := fun x hx => by
      have := Finset.inf'_le (s := Bpos) (fun y : S => α y.1 / β y)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
      dsimp only [τ]; linarith only [this, hτ_eq]
    let α' : Fin m → ℝ := fun i => if hi : i ∈ S then α i - τ * β ⟨i, hi⟩ else 0
    have hα'_nn : ∀ i : Fin m, 0 ≤ α' i := by
      intro i; dsimp only [α']
      split_ifs with hi
      · by_cases hb : 0 < β ⟨i, hi⟩
        · have hle := (le_div_iff₀ hb).mp (hτ_le ⟨i, hi⟩ hb)
          linarith only [hle]
        · have hle : β ⟨i, hi⟩ ≤ 0 := not_lt.mp hb
          have hai : 0 ≤ α i := hα.1.1 i; nlinarith only [hai, hτ_pos, hle]
      · exact le_rfl
    have hα_zero : ∀ i : Fin m, i ∉ S → α i = 0 := fun i hi =>
      le_antisymm (not_lt.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)) (hα.1.1 i)
    have hα'_sum : ∑ i : Fin m, α' i = 1 := by
      have h1 : ∑ i : Fin m, α' i = ∑ i ∈ S, α' i :=
        (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => dif_neg hi).symm
      have h2 : ∑ i ∈ S, α' i = ∑ x : S, (α x.1 - τ * β x) := by
        rw [← Finset.sum_coe_sort S]; exact Finset.sum_congr rfl fun x _ => dif_pos x.2
      have h3 : ∑ x : S, α x.1 = 1 := by
        rw [Finset.sum_coe_sort S,
          Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hα_zero i hi, hα.1.2]
      rw [h1, h2, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumβ, mul_zero, sub_zero, h3]
    have hα'_out : ∀ i : Fin m, i ∉ A → α' i = 0 := by
      intro i hi
      have hni : i ∉ S := fun hs => by
        have hpos : 0 < α i := (Finset.mem_filter.mp hs).2; exact hpos.ne' (hα.2 i hi)
      exact dif_neg hni
    have hΦα' : Φ α' = c := by
      have h1 : Φ α' = ∑ i ∈ S, α' i • u i :=
        (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [α', hi]).symm
      have h2 : ∑ i ∈ S, α' i • u i = ∑ x : S, (α x.1 - τ * β x) • u x.1 := by
        rw [← Finset.sum_coe_sort S]
        exact Finset.sum_congr rfl fun x _ => by simp only [α', dif_pos x.2]
      have h3 : ∑ x : S, α x.1 • u x.1 = c := by
        rw [Finset.sum_coe_sort S (fun i => α i • u i),
          Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [hα_zero i hi]]
        exact hΦα
      simp only [h1, h2, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
        hvecβ, smul_zero, sub_zero, h3]
    have hsupp_sub : supp α' ⊆ S.erase x₀.1 := by
      intro i hi; have hpos : 0 < α' i := (Finset.mem_filter.mp hi).2
      have hiS : i ∈ S := by by_contra hni; simp [α', hni] at hpos
      refine Finset.mem_erase.mpr ⟨?_, hiS⟩
      intro heq
      subst heq
      have hzero : α' x₀.1 = 0 := by
        simp only [α', dif_pos x₀.2, τ, div_mul_cancel₀ _ hβx₀.ne', sub_self]
      linarith only [hpos, hzero]
    have hlt_card : (supp α').card < n₀ := by
      calc (supp α').card ≤ (S.erase x₀.1).card := Finset.card_le_card hsupp_sub
        _ < S.card := Finset.card_erase_lt_of_mem x₀.2
        _ = n₀ := hcard
    exact Nat.find_min hne_set hlt_card ⟨α', ⟨⟨hα'_nn, hα'_sum⟩, hα'_out⟩, hΦα', rfl⟩
  obtain ⟨α, hα, hΦα, hcard_le⟩ := hex_min
  let S := supp α; have hα_nn : ∀ i : Fin m, 0 ≤ α i := hα.1.1
  have hα_sum : ∑ i : Fin m, α i = 1 := hα.1.2
  have hα_R : ∀ i : Fin m, α i * ‖u i - c‖ ^ 2 = α i * R ^ 2 := by
    intro i
    by_cases hi : i ∈ A
    · rw [← dist_eq_norm, (Finset.mem_filter.mp hi).2]
    · simp [hα.2 i hi]
  have hexpand : 2 * R ^ 2 = ∑ i : Fin m, ∑ j : Fin m, α i * α j * ‖u i - u j‖ ^ 2 := by
    have hzero_vec : ∑ i : Fin m, α i • (u i - c) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hα_sum, one_smul]
      exact sub_eq_zero.mpr hΦα
    have hterm : ∀ i j : Fin m, ‖u i - u j‖ ^ 2 =
        ‖u i - c‖ ^ 2 + ‖u j - c‖ ^ 2 - 2 * inner ℝ (u i - c) (u j - c) := by
      intro i j; have : u i - u j = (u i - c) - (u j - c) := by abel
      rw [this, @norm_sub_sq_real (Link k)]; ring
    have hsum1 : ∑ i : Fin m, ∑ j : Fin m, α i * α j * ‖u i - c‖ ^ 2 = R ^ 2 := by
      calc ∑ i : Fin m, ∑ j : Fin m, α i * α j * ‖u i - c‖ ^ 2
          = ∑ i : Fin m, (α i * ‖u i - c‖ ^ 2) * ∑ j : Fin m, α j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin m, α i * R ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => by rw [hα_sum, mul_one, hα_R i]
        _ = R ^ 2 := by rw [← Finset.sum_mul, hα_sum, one_mul]
    have hsum2 : ∑ i : Fin m, ∑ j : Fin m, α i * α j * ‖u j - c‖ ^ 2 = R ^ 2 := by
      rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring).trans hsum1
    have hsum3 : ∑ i : Fin m, ∑ j : Fin m, α i * α j * inner ℝ (u i - c) (u j - c) = 0 := by
      have h : inner ℝ (∑ i : Fin m, α i • (u i - c)) (∑ j : Fin m, α j • (u j - c)) = 0 := by
        rw [hzero_vec, inner_zero_left]
      rw [sum_inner] at h; simp only [inner_sum, real_inner_smul_left, real_inner_smul_right] at h
      convert h using 2 with i _
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsplit : ∑ i : Fin m, ∑ j : Fin m, α i * α j * ‖u i - u j‖ ^ 2 =
        (∑ i : Fin m, ∑ j : Fin m, α i * α j * ‖u i - c‖ ^ 2) +
        (∑ i : Fin m, ∑ j : Fin m, α i * α j * ‖u j - c‖ ^ 2) -
        2 * (∑ i : Fin m, ∑ j : Fin m, α i * α j * inner ℝ (u i - c) (u j - c)) := by
      simp only [hterm, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    linarith only [hsplit, hsum1, hsum2, hsum3]
  have hupper : 2 * R ^ 2 ≤ D ^ 2 * (1 - ∑ i : Fin m, α i ^ 2) := by
    rw [hexpand]
    have hle : ∑ i : Fin m, ∑ j : Fin m, α i * α j * ‖u i - u j‖ ^ 2 ≤
        ∑ i : Fin m, ∑ j : Fin m, α i * α j * (if i = j then 0 else D ^ 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hα_nn i) (hα_nn j))
      split_ifs with hij
      · subst hij; simp
      · rw [← dist_eq_norm]; exact pow_le_pow_left₀ dist_nonneg (hdiam i j) 2
    have hrhs : ∑ i : Fin m, ∑ j : Fin m, α i * α j * (if i = j then (0 : ℝ) else D ^ 2) =
        D ^ 2 * (1 - ∑ i : Fin m, α i ^ 2) := by
      have h1 : ∀ i j : Fin m, α i * α j * (if i = j then (0 : ℝ) else D ^ 2) =
          D ^ 2 * (α i * α j) - if i = j then D ^ 2 * α i ^ 2 else 0 := by
        intro i j; split_ifs with hij
        · subst hij; ring
        · ring
      simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      have h2 : (∑ i : Fin m, α i * ∑ j : Fin m, α j) = 1 := by simp [hα_sum]
      rw [h2]; ring
    linarith only [hle, hrhs]
  have hS_pos : 1 ≤ S.card := by
    by_contra h0
    have hempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hall0 : ∀ i : Fin m, α i = 0 := fun i =>
      le_antisymm (not_lt.mp fun h => by
        have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
        simp [hempty] at this) (hα_nn i)
    have : ∑ i : Fin m, α i = 0 := Finset.sum_eq_zero fun i _ => hall0 i
    linarith only [this, hα_sum]
  have hcs : 1 ≤ (S.card : ℝ) * ∑ i : Fin m, α i ^ 2 := by
    have hα_zero : ∀ i : Fin m, i ∉ S → α i = 0 := fun i hi =>
      le_antisymm (not_lt.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)) (hα_nn i)
    have hs1 : ∑ i ∈ S, (1 : ℝ) * α i = 1 := by
      simp only [one_mul]
      rw [Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hα_zero i hi, hα_sum]
    have hs2 : ∑ i ∈ S, α i ^ 2 = ∑ i : Fin m, α i ^ 2 :=
      Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [hα_zero i hi]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) α; rw [hs1, hs2] at hsq
    simpa only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using hsq
  have hfrom_bound : ∀ N : ℕ, S.card ≤ N → R ≤ Real.sqrt (((N : ℝ) - 1) / (2 * (N : ℝ))) * D := by
    intro N hSN
    have hSp : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hS_pos)
    have hNp : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hSp (Nat.cast_le.mpr hSN)
    have h1 : 1 - ∑ i : Fin m, α i ^ 2 ≤ ((N : ℝ) - 1) / (N : ℝ) := by
      have hge : 1 / (N : ℝ) ≤ ∑ i : Fin m, α i ^ 2 := by
        calc 1 / (N : ℝ) ≤ 1 / (S.card : ℝ) :=
              one_div_le_one_div_of_le hSp (Nat.cast_le.mpr hSN)
          _ ≤ ∑ i : Fin m, α i ^ 2 := (div_le_iff₀' hSp).mpr hcs
      have hrew : ((N : ℝ) - 1) / (N : ℝ) = 1 - 1 / (N : ℝ) := by field_simp [hNp.ne']
      linarith only [hge, hrew]
    have hRsq : R ^ 2 ≤ (((N : ℝ) - 1) / (2 * (N : ℝ))) * D ^ 2 := by
      have hmul : D ^ 2 * (1 - ∑ i : Fin m, α i ^ 2) ≤ D ^ 2 * (((N : ℝ) - 1) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg D)
      have hrew : D ^ 2 * (((N : ℝ) - 1) / (N : ℝ)) =
          2 * ((((N : ℝ) - 1) / (2 * (N : ℝ))) * D ^ 2) := by ring
      linarith only [hupper, hmul, hrew]
    have hq_nn : 0 ≤ ((N : ℝ) - 1) / (2 * (N : ℝ)) :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast le_trans hS_pos hSN)) (by positivity)
    have hsq_eq : (Real.sqrt (((N : ℝ) - 1) / (2 * (N : ℝ))) * D) ^ 2 =
        (((N : ℝ) - 1) / (2 * (N : ℝ))) * D ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq_nn]
    rw [← Real.sqrt_sq hR_nn, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hD)]
    exact Real.sqrt_le_sqrt (hsq_eq ▸ hRsq)
  have hS_le_m : S.card ≤ m := le_trans (Finset.card_le_univ S) (by simp)
  exact ⟨c, fun i => le_trans (hle_R i) (hfrom_bound m hS_le_m),
    fun i => le_trans (hle_R i)
      (by simpa [add_sub_cancel_right] using hfrom_bound (k + 1) hcard_le)⟩

private lemma aux34 {k : ℕ} {Ω : Set (Link k)} {D : ℝ}
    (hΩne : Ω.Nonempty) (hD : 0 ≤ D) (hdiam : HasBoundedDiam Ω D) :
    circumradius Ω ≤ Real.sqrt ((k : ℝ) / (2 * ((k : ℝ) + 1))) * D := by
  let Rk : ℝ := Real.sqrt ((k : ℝ) / (2 * ((k : ℝ) + 1))) * D; have hRk_nn : 0 ≤ Rk := by positivity
  obtain ⟨v₀, hv₀⟩ := hΩne
  have hfin : ∀ F : Finset (Link k), (↑F : Set (Link k)) ⊆ Ω →
      (Metric.closedBall v₀ Rk ∩ ⋂ v ∈ F, Metric.closedBall v Rk).Nonempty := by
    intro F hF
    let G : Finset (Link k) := insert v₀ F
    have hG_sub : (↑G : Set (Link k)) ⊆ Ω := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxF
      · exact hv₀
      · exact hF hxF
    have hG_pos : 1 ≤ G.card := Finset.one_le_card.mpr ⟨v₀, Finset.mem_insert_self v₀ F⟩
    let e := G.equivFin.symm
    obtain ⟨c, _, hc⟩ := aux33 hG_pos (fun i => (e i).1) hD
      (fun i j => hdiam _ (hG_sub (e i).2) _ (hG_sub (e j).2))
    have hcG : ∀ v ∈ G, c ∈ Metric.closedBall v Rk := by
      intro v hv; rw [Metric.mem_closedBall, dist_comm]; have h := hc (G.equivFin ⟨v, hv⟩)
      simpa only [e, Equiv.symm_apply_apply] using h
    refine ⟨c, hcG v₀ (Finset.mem_insert_self v₀ F), Set.mem_iInter₂.mpr fun v hv =>
      hcG v (Finset.mem_insert_of_mem hv)⟩
  have hne : (Metric.closedBall v₀ Rk ∩ ⋂ (v : Ω), Metric.closedBall v.1 Rk).Nonempty := by
    refine (isCompact_closedBall v₀ Rk).inter_iInter_nonempty
      (fun v : Ω => Metric.closedBall v.1 Rk) (fun _ => Metric.isClosed_closedBall) ?_
    intro F
    obtain ⟨c, hc0, hcF⟩ := hfin (F.image Subtype.val) (fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2)
    refine ⟨c, hc0, Set.mem_iInter₂.mpr fun y hy => ?_⟩
    exact (Set.mem_iInter₂.mp hcF) y.1 (Finset.mem_image_of_mem Subtype.val hy)
  obtain ⟨c, _, hc⟩ := hne; refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨hRk_nn, c, fun v hv => ?_⟩
  rw [dist_comm]; exact Metric.mem_closedBall.mp (Set.mem_iInter.mp hc ⟨v, hv⟩)

private lemma aux35 {k : ℕ} {Ω : Set (Link k)} {D : ℝ}
    (hΩo : IsOpen Ω) (hD : 0 < D) (hdiam : HasBoundedDiam Ω D)
    {x y : Link k} (hx : x ∈ Ω) (hy : y ∈ Ω) : dist x y < D := by
  by_cases hxy : x = y
  · subst hxy; rwa [dist_self]
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩo y hy
  let ε : ℝ := δ / (2 * ‖y - x‖); have hε : 0 < ε := by positivity
  let y' : Link k := y + ε • (y - x)
  have hy' : y' ∈ Ω := by
    refine hball (Metric.mem_ball.mpr ?_)
    rw [dist_eq_norm, show y' - y = ε • (y - x) by dsimp only [y']; abel,
      norm_smul, Real.norm_of_nonneg hε.le]
    have : ε * ‖y - x‖ = δ / 2 := by dsimp only [ε]; field_simp [hpos.ne']
    linarith only [this, hδ]
  have hle : dist x y' ≤ D := hdiam x hx y' hy'
  have heq : dist x y' = (1 + ε) * dist x y := by
    rw [dist_eq_norm, dist_eq_norm,
      show x - y' = (1 + ε) • (x - y) by dsimp only [y']; module,
      norm_smul, Real.norm_of_nonneg (by positivity)]
  have hlt : dist x y < (1 + ε) * dist x y := by
    rw [dist_comm, dist_eq_norm]; nlinarith only [hpos, hε]
  linarith only [hlt, heq, hle]

private lemma aux36 {k : ℕ} {Ω : Set (Link k)}
    (hΩne : Ω.Nonempty) (hgt : Real.pi / 2 < circumradius Ω) :
    ∃ (m : ℕ) (u : Fin m → Link k) (Rstar : ℝ),
      1 ≤ m ∧ m ≤ k + 1 ∧ (∀ i : Fin m, u i ∈ Ω) ∧ Real.pi / 2 < Rstar ∧
      ∀ v : Link k, ∃ i : Fin m, Rstar ≤ dist v (u i) := by
  let Rstar : ℝ := (Real.pi / 2 + circumradius Ω) / 2
  have hR_gt : Real.pi / 2 < Rstar := by dsimp only [Rstar]; linarith only [hgt]
  have hR_lt : Rstar < circumradius Ω := by dsimp only [Rstar]; linarith only [hgt]
  have hR_pos : 0 < Rstar := lt_trans (half_pos Real.pi_pos) hR_gt; obtain ⟨v₀, hv₀⟩ := hΩne
  have hempty : (Metric.closedBall v₀ Rstar ∩ ⋂ (v : Ω), Metric.closedBall v.1 Rstar) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun c ⟨_, hc⟩ => ?_
    have hmem : Rstar ∈ {R : ℝ | 0 ≤ R ∧ ∃ c : Link k, ∀ v ∈ Ω, dist v c ≤ R} :=
      ⟨hR_pos.le, c, fun v hv => by
        rw [dist_comm]; exact Metric.mem_closedBall.mp (Set.mem_iInter.mp hc ⟨v, hv⟩)⟩
    exact not_le_of_gt hR_lt (csInf_le ⟨0, fun _ h => h.1⟩ hmem)
  have hex_fin : ∃ n : ℕ, ∃ F : Finset (Link k), (↑F : Set (Link k)) ⊆ Ω ∧ F.card = n ∧
      (∀ c : Link k, ∃ v ∈ F, Rstar < dist c v) := by
    by_contra hno
    have hne := (isCompact_closedBall v₀ Rstar).inter_iInter_nonempty
      (fun v : Ω => Metric.closedBall v.1 Rstar) (fun _ => Metric.isClosed_closedBall)
      (fun F => by
        let G : Finset (Link k) := insert v₀ (F.image Subtype.val)
        have hG : (↑G : Set (Link k)) ⊆ Ω := fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hv₀
          · rcases Finset.mem_image.mp hx' with ⟨y, _, rfl⟩; exact y.2
        have hex_c : ∃ c : Link k, ∀ v ∈ G, dist c v ≤ Rstar := by
          by_contra hnc
          exact hno ⟨G.card, G, hG, rfl, fun c => by
            by_contra hall
            exact hnc ⟨c, fun v hv => not_lt.mp fun hlt => hall ⟨v, hv, hlt⟩⟩⟩
        obtain ⟨c, hc⟩ := hex_c
        refine ⟨c, Metric.mem_closedBall.mpr (hc v₀ (Finset.mem_insert_self _ _)),
          Set.mem_iInter₂.mpr fun y hy => Metric.mem_closedBall.mpr
            (hc y.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hy)))⟩)
    exact hne.ne_empty hempty
  classical
  let m : ℕ := Nat.find hex_fin; obtain ⟨F, hF_sub, hF_card, hF_empty⟩ := Nat.find_spec hex_fin
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hFe : F = ∅ := Finset.card_eq_zero.mp (by omega); obtain ⟨v, hv, _⟩ := hF_empty v₀
    simp [hFe] at hv
  let e : Fin m ≃ F := (finCongr hF_card.symm).trans F.equivFin.symm
  let u : Fin m → Link k := fun i => (e i).1
  have hm_le : m ≤ k + 1 := by
    by_contra hgt
    have hlt_m : k + 1 < m := not_le.mp hgt
    have hsub : ∀ i : Fin m, ∃ x : Link k, ∀ j : Fin m, j ≠ i → dist x (u j) ≤ Rstar := by
      intro i
      let Fi : Finset (Link k) := F.erase (u i)
      have hFi_card : Fi.card < m := by
        change Fi.card < Nat.find hex_fin; rw [← hF_card]; exact Finset.card_erase_lt_of_mem (e i).2
      have hFi_sub : (↑Fi : Set (Link k)) ⊆ Ω := fun z hz => hF_sub (Finset.erase_subset _ _ hz)
      by_contra hnx
      refine Nat.find_min hex_fin hFi_card ⟨Fi, hFi_sub, rfl, fun c => ?_⟩
      by_contra hall
      refine hnx ⟨c, fun j hji => not_lt.mp fun hlt => hall ⟨u j, ?_, hlt⟩⟩
      refine Finset.mem_erase.mpr ⟨fun heq => hji (e.injective (Subtype.ext heq)), (e j).2⟩
    choose x hx using hsub
    let T : (Fin m → ℝ) →ₗ[ℝ] ℝ × Link k :=
      { toFun := fun β => (∑ i : Fin m, β i, ∑ i : Fin m, β i • x i)
        map_add' := fun β₁ β₂ => by
          ext1
          · simp [Finset.sum_add_distrib]
          · simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r β => by
          ext1
          · simp [Finset.mul_sum]
          · simp [mul_smul, Finset.smul_sum] }
    have hnot_inj : ¬ Function.Injective T := by
      intro hinj; have hle_fr := LinearMap.finrank_le_finrank_of_injective hinj
      have hfr1 : Module.finrank ℝ (Fin m → ℝ) = m := by rw [Module.finrank_pi, Fintype.card_fin]
      have hfr2 : Module.finrank ℝ (ℝ × Link k) = 1 + k := by
        rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
      omega
    obtain ⟨β, hβ0, hβ_ne⟩ : ∃ β : Fin m → ℝ, T β = 0 ∧ β ≠ 0 := by
      rw [injective_iff_map_eq_zero] at hnot_inj
      push Not at hnot_inj; exact hnot_inj
    have hsumβ : ∑ i : Fin m, β i = 0 := congr_arg Prod.fst hβ0
    have hvecβ : ∑ i : Fin m, β i • x i = 0 := congr_arg Prod.snd hβ0
    let Sp : Finset (Fin m) := Finset.univ.filter (fun i => 0 < β i)
    let Sn : Finset (Fin m) := Finset.univ.filter (fun i => β i < 0)
    let Λ : ℝ := ∑ i ∈ Sp, β i
    have hΛ_pos : 0 < Λ := by
      have hex : ∃ i : Fin m, 0 < β i := by
        by_contra hno
        have hle : ∀ i : Fin m, β i ≤ 0 := fun i => not_lt.mp fun h => hno ⟨i, h⟩
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hβ_ne
        have : ∑ i : Fin m, β i < ∑ _i : Fin m, (0 : ℝ) := Finset.sum_lt_sum (fun i _ => hle i)
          ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hle i₀) hi₀⟩
        rw [Finset.sum_const_zero] at this; linarith only [this, hsumβ]
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.sum_pos (fun i hi => (Finset.mem_filter.mp hi).2)
        ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    have hΛ_neg : ∑ i ∈ Sn, (-β i) = Λ := by
      have hsp : ∑ i : Fin m, β i = (∑ i ∈ Sp, β i) + (∑ i ∈ Sn, β i) := by
        have hdisj : Disjoint Sp Sn := Finset.disjoint_filter.mpr fun _ h1 h2 => by
          linarith only [h1, h2]
        rw [← Finset.sum_union hdisj]
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
        simp only [Finset.mem_union, Sp, Sn, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_lt] at hi
        exact le_antisymm hi.1 hi.2
      rw [Finset.sum_neg_distrib]; dsimp only [Λ]; linarith only [hsumβ, hsp]
    let xstar : Link k := ∑ i ∈ Sp, (β i / Λ) • x i
    have hxstar_eq : xstar = ∑ i ∈ Sn, ((-β i) / Λ) • x i := by
      have hsp : ∑ i : Fin m, β i • x i = (∑ i ∈ Sp, β i • x i) + (∑ i ∈ Sn, β i • x i) := by
        have hdisj : Disjoint Sp Sn := Finset.disjoint_filter.mpr fun _ h1 h2 => by
          linarith only [h1, h2]
        rw [← Finset.sum_union hdisj]
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
        simp only [Finset.mem_union, Sp, Sn, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_lt] at hi
        simp [le_antisymm hi.1 hi.2]
      have heq_vec : ∑ i ∈ Sp, β i • x i = ∑ i ∈ Sn, (-β i) • x i := by
        rw [hvecβ] at hsp
        have hneg : ∑ i ∈ Sn, (-β i) • x i = -(∑ i ∈ Sn, β i • x i) := by
          simp [neg_smul, Finset.sum_neg_distrib]
        rw [hneg]; exact eq_neg_of_add_eq_zero_left hsp.symm
      dsimp only [xstar]; simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, heq_vec]
    have hball_conv : ∀ (S : Finset (Fin m)) (γ : Fin m → ℝ) (j : Fin m),
        (∀ i ∈ S, 0 ≤ γ i) → (∑ i ∈ S, γ i) = 1 → (∀ i ∈ S, i ≠ j) →
        dist (∑ i ∈ S, γ i • x i) (u j) ≤ Rstar := by
      intro S γ j hγ_nn hγ_sum hne; rw [dist_eq_norm]
      have hrew : (∑ i ∈ S, γ i • x i) - u j = ∑ i ∈ S, γ i • (x i - u j) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hγ_sum, one_smul]
      rw [hrew]
      calc ‖∑ i ∈ S, γ i • (x i - u j)‖
          ≤ ∑ i ∈ S, ‖γ i • (x i - u j)‖ := norm_sum_le S _
        _ = ∑ i ∈ S, γ i * dist (x i) (u j) :=
            Finset.sum_congr rfl fun i hi => by
              rw [norm_smul, Real.norm_of_nonneg (hγ_nn i hi), dist_eq_norm]
        _ ≤ ∑ i ∈ S, γ i * Rstar :=
            Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_left (hx i j (hne i hi).symm) (hγ_nn i hi)
        _ = Rstar := by rw [← Finset.sum_mul, hγ_sum, one_mul]
    have hall : ∀ j : Fin m, dist xstar (u j) ≤ Rstar := by
      intro j
      by_cases hj : j ∈ Sp
      · have hnj : ∀ i ∈ Sn, i ≠ j := fun i hi heq => by
          subst heq; linarith only [(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hi).2]
        rw [hxstar_eq]
        exact hball_conv Sn (fun i => (-β i) / Λ) j
          (fun i hi => div_nonneg (neg_nonneg.mpr (Finset.mem_filter.mp hi).2.le) hΛ_pos.le)
          (by rw [← Finset.sum_div, hΛ_neg, div_self hΛ_pos.ne']) hnj
      · exact hball_conv Sp (fun i => β i / Λ) j
          (fun i hi => div_nonneg (Finset.mem_filter.mp hi).2.le hΛ_pos.le)
          (by rw [← Finset.sum_div, div_self hΛ_pos.ne']) (fun i hi heq => hj (heq ▸ hi))
    obtain ⟨v, hvF, hgt_v⟩ := hF_empty xstar
    let j : Fin m := e.symm ⟨v, hvF⟩; have huj : u j = v := by simp [u, j]
    linarith only [hall j, huj ▸ hgt_v]
  refine ⟨m, u, Rstar, hm_pos, hm_le, fun i => hF_sub (e i).2, hR_gt, fun v => ?_⟩
  obtain ⟨y, hyF, hlt⟩ := hF_empty v; refine ⟨e.symm ⟨y, hyF⟩, ?_⟩
  have : u (e.symm ⟨y, hyF⟩) = y := by simp [u]
  rw [this]; exact hlt.le

private lemma aux37 {k : ℕ} {r₁ r₂ t : ℝ} {v₁ v₂ : Link k}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hL : dist v₁ v₂ < Real.pi) :
    ∃ rt ≥ (0 : ℝ), ∃ lam ∈ Set.Icc (0 : ℝ) 1,
      ∀ u : Link k, dist v₁ u ≤ Real.pi → dist v₂ u ≤ Real.pi →
        (1 - t) * r₁ * Real.cos (dist v₁ u) + t * r₂ * Real.cos (dist v₂ u) ≤
          rt * Real.cos (dist ((1 - lam) • v₁ + lam • v₂) u) := by
  by_cases h1 : (1 - t) * r₁ = 0
  · refine ⟨t * r₂, mul_nonneg ht.1 hr₂, 1, ⟨zero_le_one, le_rfl⟩, fun u _ _ => ?_⟩
    simp [h1]
  by_cases h2 : t * r₂ = 0
  · refine ⟨(1 - t) * r₁, mul_nonneg (sub_nonneg.mpr ht.2) hr₁, 0, ⟨le_rfl, zero_le_one⟩,
      fun u _ _ => ?_⟩
    simp [h2]
  have ha_pos : 0 < (1 - t) * r₁ :=
    lt_of_le_of_ne (mul_nonneg (sub_nonneg.mpr ht.2) hr₁) (Ne.symm h1)
  have hb_pos : 0 < t * r₂ := lt_of_le_of_ne (mul_nonneg ht.1 hr₂) (Ne.symm h2)
  by_cases hv : v₁ = v₂
  · subst hv
    refine ⟨(1 - t) * r₁ + t * r₂, by positivity, 0, ⟨le_rfl, zero_le_one⟩, fun u _ _ => ?_⟩
    simp only [sub_zero, one_smul, zero_smul, add_zero]; linarith only []
  let L : ℝ := dist v₁ v₂; have hL_pos : 0 < L := dist_pos.mpr hv
  have hsinL : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hL_pos hL
  let a : ℝ := (1 - t) * r₁
  let b : ℝ := t * r₂
  let X₁ : ℝ := a + b * Real.cos L
  let X₂ : ℝ := b * Real.sin L; have hX₂_pos : 0 < X₂ := mul_pos hb_pos hsinL
  let rt : ℝ := Real.sqrt (X₁ ^ 2 + X₂ ^ 2)
  have hrt_pos : 0 < rt := Real.sqrt_pos.mpr (by nlinarith only [sq_pos_of_pos hX₂_pos])
  have hrt_sq : rt ^ 2 = X₁ ^ 2 + X₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hrat_abs : |X₁ / rt| < 1 := by
    rw [abs_div, abs_of_pos hrt_pos, div_lt_one hrt_pos]
    have : |X₁| ^ 2 < rt ^ 2 := by rw [sq_abs, hrt_sq]; nlinarith only [sq_pos_of_pos hX₂_pos]
    nlinarith only [this, abs_nonneg X₁, hrt_pos]
  let st : ℝ := Real.arccos (X₁ / rt)
  have hst_pos : 0 < st := Real.arccos_pos.mpr (abs_lt.mp hrat_abs).2
  have hst_pi : st < Real.pi := by
    dsimp only [st]; rw [← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos (by norm_num) (abs_lt.mp hrat_abs).1 (abs_lt.mp hrat_abs).2.le
  have hcos_st : rt * Real.cos st = X₁ := by
    dsimp only [st]; rw [Real.cos_arccos (le_of_lt (abs_lt.mp hrat_abs).1)
      (le_of_lt (abs_lt.mp hrat_abs).2), mul_div_cancel₀ _ hrt_pos.ne']
  have hsin_st : rt * Real.sin st = X₂ := by
    dsimp only [st]; rw [Real.sin_arccos]
    have h1 : 1 - (X₁ / rt) ^ 2 = (X₂ / rt) ^ 2 := by
      field_simp [hrt_pos.ne']; linarith only [hrt_sq]
    rw [h1, Real.sqrt_sq (div_nonneg hX₂_pos.le hrt_pos.le), mul_div_cancel₀ _ hrt_pos.ne']
  have hsin_sub : rt * Real.sin (L - st) = a * Real.sin L := by
    rw [Real.sin_sub]
    calc rt * (Real.sin L * Real.cos st - Real.cos L * Real.sin st)
        = Real.sin L * (rt * Real.cos st) - Real.cos L * (rt * Real.sin st) := by ring
      _ = Real.sin L * X₁ - Real.cos L * X₂ := by rw [hcos_st, hsin_st]
      _ = a * Real.sin L := by dsimp only [X₁, X₂]; ring
  have hst_lt_L : st < L := by
    have hpos_sub : 0 < Real.sin (L - st) := by
      have : 0 < rt * Real.sin (L - st) := by rw [hsin_sub]; exact mul_pos ha_pos hsinL
      exact pos_of_mul_pos_right this hrt_pos.le
    by_contra hge
    have hle0 : L - st ≤ 0 := by linarith only [not_lt.mp hge]
    have hgt_neg : -Real.pi < L - st := by linarith only [hL_pos, hst_pi]
    have hnp : Real.sin (L - st) ≤ 0 := by
      have := Real.sin_nonneg_of_mem_Icc (x := -(L - st))
        ⟨by linarith only [hle0], by linarith only [hgt_neg]⟩
      rw [Real.sin_neg] at this; linarith only [this]
    linarith only [hpos_sub, hnp]
  let lam : ℝ := st / L
  have hlam : lam ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hst_pos.le hL_pos.le, (div_le_one hL_pos).mpr hst_lt_L.le⟩
  refine ⟨rt, hrt_pos.le, lam, hlam, fun u hu1 hu2 => ?_⟩
  have hstep := aux29 hL_pos hL hu1 hu2 hlam
  have h1eq : (1 - lam) * L = L - st := by dsimp only [lam]; field_simp [hL_pos.ne']
  have h2eq : lam * L = st := div_mul_cancel₀ st hL_pos.ne'
  rw [show dist v₁ v₂ = L from rfl, h1eq, h2eq] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep hrt_pos.le
  have hlhs : rt * ((Real.sin (L - st) * Real.cos (dist v₁ u) +
      Real.sin st * Real.cos (dist v₂ u)) / Real.sin L) =
      a * Real.cos (dist v₁ u) + b * Real.cos (dist v₂ u) := by
    have hnum : rt * (Real.sin (L - st) * Real.cos (dist v₁ u) +
        Real.sin st * Real.cos (dist v₂ u)) =
        ((rt * Real.sin (L - st)) * Real.cos (dist v₁ u) +
          (rt * Real.sin st) * Real.cos (dist v₂ u)) := by ring
    rw [← mul_div_assoc, hnum, hsin_sub, hsin_st]; dsimp only [X₂]; field_simp [hsinL.ne']
  linarith only [hmul, hlhs]

private lemma aux38 {k m : ℕ} (hm : 1 ≤ m)
    (u : Fin m → Link k) (hdiam : ∀ i j : Fin m, dist (u i) (u j) < Real.pi)
    {Rstar : ℝ} (hR : Real.pi / 2 < Rstar)
    (hcov : ∀ v : Link k, ∃ i : Fin m, Rstar ≤ dist v (u i)) :
    ∃ (w : Fin m → ℝ) (c₀ : ℝ), IsProbWeights w ∧ 0 < c₀ ∧
      ∀ v : Link k, (∀ i : Fin m, dist v (u i) ≤ Real.pi) →
        ∑ i : Fin m, w i * Real.cos (dist v (u i)) ≤ -c₀ := by
  have hR_pos : 0 < Rstar := lt_trans (half_pos Real.pi_pos) hR
  let β : ℝ := (1 + Real.pi / (2 * Rstar)) / 2
  have hratio_lt : Real.pi / (2 * Rstar) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith only [hR])
  have hratio_pos : 0 < Real.pi / (2 * Rstar) := by positivity
  have hβ_pos : 0 < β := by dsimp only [β]; linarith only [hratio_pos]
  have hβ_lt : β < 1 := by dsimp only [β]; linarith only [hratio_lt]
  have hβR_gt : Real.pi / 2 < β * Rstar := by
    have : β * Rstar = (Rstar + Real.pi / 2) / 2 := by dsimp only [β]; field_simp [hR_pos.ne']
    linarith only [this, hR]
  let Δ : Set (Fin m → ℝ) := {α | (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1}
  let Φ : (Fin m → ℝ) → Link k := fun α => ∑ i : Fin m, α i • u i
  let P : Set (Link k) := Φ '' Δ
  obtain ⟨_, _, _, _, hP_ne, hP_compact, hP_conv, hu_mem⟩ := aux10 hm u
  have hP_diam : ∀ v₁ ∈ P, ∀ v₂ ∈ P, dist v₁ v₂ < Real.pi := by
    have hconv_pt : ∀ v ∈ P, ∀ w : Link k, (∀ i, dist (u i) w < Real.pi) → dist v w < Real.pi := by
      rintro _ ⟨α, hα, rfl⟩ w hw; rw [dist_eq_norm]
      have hrew : Φ α - w = ∑ i : Fin m, α i • (u i - w) := by
        simp only [Φ, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hα.2, one_smul]
      rw [hrew]
      calc ‖∑ i : Fin m, α i • (u i - w)‖
          ≤ ∑ i : Fin m, ‖α i • (u i - w)‖ := norm_sum_le _ _
        _ = ∑ i : Fin m, α i * dist (u i) w :=
            Finset.sum_congr rfl fun i _ => by
              rw [norm_smul, Real.norm_of_nonneg (hα.1 i), dist_eq_norm]
        _ < ∑ i : Fin m, α i * Real.pi := by
            obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, 0 < α i₀ := by
              by_contra hno
              have : ∑ i : Fin m, α i = 0 := Finset.sum_eq_zero fun i _ =>
                le_antisymm (not_lt.mp fun h => hno ⟨i, h⟩) (hα.1 i)
              linarith only [this, hα.2]
            exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hw i).le (hα.1 i))
              ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hw i₀) hi₀⟩
        _ = Real.pi := by rw [← Finset.sum_mul, hα.2, one_mul]
    intro v₁ hv₁ v₂ hv₂
    exact hconv_pt v₁ hv₁ v₂ fun i => by
      rw [dist_comm]; exact hconv_pt v₂ hv₂ (u i) fun j => hdiam j i
  have hpos_coord : ∀ v ∈ P, ∃ i : Fin m, 0 < -Real.cos (β * dist v (u i)) := by
    intro v hv; obtain ⟨i, hi⟩ := hcov v; refine ⟨i, neg_pos.mpr ?_⟩
    have hlt_pi : β * dist v (u i) < Real.pi := by
      have hd := hP_diam v hv (u i) (hu_mem i); nlinarith only [hβ_pos, hβ_lt, hd, Real.pi_pos]
    have hgt_half : Real.pi / 2 < β * dist v (u i) :=
      lt_of_lt_of_le hβR_gt (mul_le_mul_of_nonneg_left hi hβ_pos.le)
    exact Real.cos_neg_of_pi_div_two_lt_of_lt hgt_half (by linarith only [hlt_pi, Real.pi_pos])
  let δfn : Link k → ℝ := fun v =>
    Finset.univ.sup' ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hm⟩, Finset.mem_univ _⟩
      (fun i => -Real.cos (β * dist v (u i)))
  have hδ_cont : Continuous δfn := Continuous.finset_sup'_apply _ fun i _ => by fun_prop
  obtain ⟨v_min, hv_min, hδ_min⟩ := hP_compact.exists_isMinOn hP_ne hδ_cont.continuousOn
  let η : ℝ := δfn v_min
  have hη_pos : 0 < η := by
    obtain ⟨i, hi⟩ := hpos_coord v_min hv_min
    exact lt_of_lt_of_le hi
      (Finset.le_sup' (f := fun j => -Real.cos (β * dist v_min (u j))) (Finset.mem_univ i))
  have hη_le : ∀ v ∈ P, ∃ i : Fin m, η ≤ -Real.cos (β * dist v (u i)) := by
    intro v hv
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
      ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hm⟩, Finset.mem_univ _⟩
      (fun j => -Real.cos (β * dist v (u j)))
    refine ⟨i, ?_⟩
    have hle : δfn v_min ≤ δfn v := hδ_min hv
    dsimp only [η, δfn] at hle ⊢; linarith only [hle, hi]
  let C : Set (Link m) :=
    {y | ∃ r ≥ (0 : ℝ), ∃ v ∈ P, ∀ i : Fin m, -r * Real.cos (β * dist v (u i)) ≤ y.ofLp i}
  have h0C : (0 : Link m) ∈ C := by
    obtain ⟨v₀, hv₀⟩ := hP_ne; exact ⟨0, le_rfl, v₀, hv₀, fun i => by simp⟩
  have hC_conv : Convex ℝ C := by
    rintro y₁ ⟨r₁, hr₁, v₁, hv₁, hy₁⟩ y₂ ⟨r₂, hr₂, v₂, hv₂, hy₂⟩ a b ha hb hab
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith only [hab, hb0]
      subst hb0; subst ha1; simpa using ⟨r₁, hr₁, v₁, hv₁, hy₁⟩
    have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have ha_eq : a = 1 - b := by linarith only [hab]
    subst ha_eq; have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb_pos.le, by linarith only [ha]⟩
    have hβ_dist : ∀ x y : Link k, dist (β • x) (β • y) = β * dist x y := fun x y => by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hβ_pos.le, dist_eq_norm]
    have hLβ : dist (β • v₁) (β • v₂) < Real.pi := by
      rw [hβ_dist]; nlinarith only [hP_diam v₁ hv₁ v₂ hv₂, hβ_pos, hβ_lt, Real.pi_pos]
    obtain ⟨rt, hrt, lam, hlam, hstep⟩ := aux37 hr₁ hr₂ hb_mem hLβ
    refine ⟨rt, hrt, (1 - lam) • v₁ + lam • v₂,
      hP_conv hv₁ hv₂ (sub_nonneg.mpr hlam.2) hlam.1 (by ring), fun i => ?_⟩
    have h1i : dist (β • v₁) (β • u i) ≤ Real.pi := by
      rw [hβ_dist]; nlinarith only [hP_diam v₁ hv₁ (u i) (hu_mem i), hβ_pos, hβ_lt, Real.pi_pos]
    have h2i : dist (β • v₂) (β • u i) ≤ Real.pi := by
      rw [hβ_dist]; nlinarith only [hP_diam v₂ hv₂ (u i) (hu_mem i), hβ_pos, hβ_lt, Real.pi_pos]
    have hci := hstep (β • u i) h1i h2i
    have hcomb : (1 - lam) • (β • v₁) + lam • (β • v₂) = β • ((1 - lam) • v₁ + lam • v₂) := by
      simp only [smul_add, smul_comm _ β]
    rw [hβ_dist, hβ_dist, hcomb, hβ_dist] at hci
    have hcoord : ((1 - b) • y₁ + b • y₂).ofLp i = (1 - b) * y₁.ofLp i + b * y₂.ofLp i := rfl
    rw [hcoord]; have hl1 := mul_le_mul_of_nonneg_left (hy₁ i) ha
    have hl2 := mul_le_mul_of_nonneg_left (hy₂ i) hb; nlinarith only [hci, hl1, hl2]
  have hC_r_bound : ∀ y : Link m, ∀ r ≥ (0 : ℝ), ∀ v ∈ P,
      (∀ i : Fin m, -r * Real.cos (β * dist v (u i)) ≤ y.ofLp i) → r ≤ ‖y‖ / η := by
    intro y r hr v hv hy; obtain ⟨i, hi⟩ := hη_le v hv
    have h1 : r * η ≤ y.ofLp i := by
      calc r * η ≤ r * (-Real.cos (β * dist v (u i))) := mul_le_mul_of_nonneg_left hi hr
        _ = -r * Real.cos (β * dist v (u i)) := by ring
        _ ≤ y.ofLp i := hy i
    have h2 : y.ofLp i ≤ ‖y‖ := le_trans (le_abs_self _) (by
      rw [← Real.norm_eq_abs]
      exact (Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖y.ofLp j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i))).trans_eq (EuclideanSpace.norm_eq y).symm)
    exact (le_div_iff₀ hη_pos).mpr (le_trans h1 h2)
  have hC_closed : IsClosed C := by
    rw [← closure_eq_iff_isClosed]; refine Set.Subset.antisymm (fun y hy => ?_) subset_closure
    have hseq : ∀ n : ℕ, ∃ yn ∈ C, dist yn y < 1 / ((n : ℝ) + 1) :=
      fun n => by
        obtain ⟨yn, hyn, hd⟩ := Metric.mem_closure_iff.mp hy (1 / ((n : ℝ) + 1)) (by positivity)
        exact ⟨yn, hyn, by rwa [dist_comm]⟩
    choose yn hynC hyn_d using hseq
    choose rn hrn vn hvn hyn_le using hynC
    have hrn_bdd : ∀ n : ℕ, rn n ∈ Set.Icc (0 : ℝ) ((‖y‖ + 1) / η) := fun n => by
      refine ⟨hrn n, le_trans (hC_r_bound (yn n) (rn n) (hrn n) (vn n) (hvn n) (hyn_le n)) ?_⟩
      refine div_le_div_of_nonneg_right ?_ hη_pos.le
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
        div_le_self zero_le_one (by linarith only [Nat.cast_nonneg (α := ℝ) n])
      have htri : ‖yn n‖ ≤ ‖y‖ + dist (yn n) y := by
        simpa [dist_eq_norm] using norm_le_norm_add_norm_sub' (yn n) y
      linarith only [htri, hyn_d n, h1]
    obtain ⟨r₀, hr₀, φ₁, hφ₁, hr_lim⟩ := isCompact_Icc.tendsto_subseq hrn_bdd
    obtain ⟨v₀, hv₀, φ₂, hφ₂, hv_lim⟩ := hP_compact.tendsto_subseq (fun n => hvn (φ₁ n))
    let ψ : ℕ → ℕ := φ₁ ∘ φ₂
    have hy_lim : Filter.Tendsto (fun n => yn (ψ n)) Filter.atTop (nhds y) := by
      refine Metric.tendsto_atTop.mpr fun ε hε => ?_
      have hψ := (hφ₁.comp hφ₂).tendsto_atTop
      obtain ⟨N, hN⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ |>
        Metric.tendsto_atTop.mp) ε hε
      refine ⟨N, fun n hn => lt_of_lt_of_le (hyn_d (ψ n)) ?_⟩
      have : dist (1 / (((ψ n : ℕ) : ℝ) + 1)) 0 < ε := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this; exact this.le
    refine ⟨r₀, hr₀.1, v₀, hv₀, fun i => ?_⟩
    have hl : Filter.Tendsto
        (fun n => -rn (ψ n) * Real.cos (β * dist (vn (ψ n)) (u i))) Filter.atTop
        (nhds (-r₀ * Real.cos (β * dist v₀ (u i)))) := by
      have hr' : Filter.Tendsto (fun n => rn (ψ n)) Filter.atTop (nhds r₀) :=
        hr_lim.comp hφ₂.tendsto_atTop
      exact hr'.neg.mul (Real.continuous_cos.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (hv_lim.dist tendsto_const_nhds)))
    have hr' : Filter.Tendsto (fun n => (yn (ψ n)).ofLp i) Filter.atTop (nhds (y.ofLp i)) :=
      (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hy_lim
    exact le_of_tendsto_of_tendsto hl hr' (Filter.Eventually.of_forall fun n => hyn_le (ψ n) i)
  let z₀ : Link m := WithLp.toLp 2 (fun _ : Fin m => (-1 : ℝ))
  have hz₀_not : z₀ ∉ C := by
    rintro ⟨r, hr, v, hv, hle⟩; obtain ⟨i, hi⟩ := hη_le v hv
    have h1 : 0 ≤ r * η := mul_nonneg hr hη_pos.le
    have h2 : r * η ≤ -1 := by
      calc r * η ≤ r * (-Real.cos (β * dist v (u i))) := mul_le_mul_of_nonneg_left hi hr
        _ = -r * Real.cos (β * dist v (u i)) := by ring
        _ ≤ z₀.ofLp i := hle i
        _ = -1 := rfl
    linarith only [h1, h2]
  let B : ℝ := 2 * dist (0 : Link m) z₀ + 1
  let CB : Set (Link m) := C ∩ Metric.closedBall z₀ B
  have h0CB : (0 : Link m) ∈ CB :=
    ⟨h0C, Metric.mem_closedBall.mpr (by
      have hd0 : 0 ≤ dist (0 : Link m) z₀ := dist_nonneg; dsimp only [B]; linarith only [hd0])⟩
  have hCB_compact : IsCompact CB :=
    (isCompact_closedBall z₀ B).of_isClosed_subset
      (hC_closed.inter Metric.isClosed_closedBall) Set.inter_subset_right
  have hCB_conv : Convex ℝ CB := hC_conv.inter (convex_closedBall z₀ B)
  obtain ⟨q, hqCB, hproj⟩ := aux30 ⟨0, h0CB⟩ hCB_compact hCB_conv z₀
  let a : Link m := q - z₀; have ha_ne : a ≠ 0 := sub_ne_zero.mpr fun h => hz₀_not (h ▸ hqCB.1)
  have hq_lt_B : dist q z₀ < B := by
    have hp := hproj 0 h0CB; have h0d : dist z₀ 0 = dist (0 : Link m) z₀ := dist_comm _ _
    rw [h0d] at hp
    have hle : dist z₀ q ≤ dist (0 : Link m) z₀ := by
      nlinarith only [hp, dist_nonneg (x := z₀) (y := q), dist_nonneg (x := (0 : Link m)) (y := z₀)]
    rw [dist_comm]; dsimp only [B]; linarith only [hle, dist_nonneg (x := (0 : Link m)) (y := z₀)]
  have hip_C : ∀ y ∈ C, 0 ≤ inner ℝ a (y - q) := by
    intro y hyC
    by_cases hyq : y = q
    · subst hyq; simp
    have hpos : 0 < ‖y - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyq)
    let t : ℝ := min (1 / 2) ((B - dist q z₀) / (2 * ‖y - q‖))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.mpr hq_lt_B) (by positivity))
    have ht_lt : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let yt : Link m := (1 - t) • q + t • y
    have hyt_CB : yt ∈ CB := by
      refine ⟨hC_conv hqCB.1 hyC (sub_nonneg.mpr ht_lt.le) ht_pos.le (by ring),
        Metric.mem_closedBall.mpr ?_⟩
      have htri : dist yt z₀ ≤ dist q z₀ + t * ‖y - q‖ := by
        calc dist yt z₀ ≤ dist yt q + dist q z₀ := dist_triangle _ _ _
          _ = dist q z₀ + t * ‖y - q‖ := by
              rw [add_comm]; congr 1; rw [dist_eq_norm]
              have : yt - q = t • (y - q) := by dsimp only [yt]; module
              rw [this, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have htm : t * ‖y - q‖ ≤ (B - dist q z₀) / 2 := by
        have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) ((B - dist q z₀) / (2 * ‖y - q‖)))
          hpos.le
        have hs : (B - dist q z₀) / (2 * ‖y - q‖) * ‖y - q‖ = (B - dist q z₀) / 2 := by
          field_simp [hpos.ne']
        linarith only [this, hs]
      linarith only [htri, htm, hq_lt_B]
    have hp := hproj yt hyt_CB; simp only [dist_eq_norm] at hp
    have hsp : z₀ - yt = (z₀ - q) - t • (y - q) := by dsimp only [yt]; module
    have hza : z₀ - q = -a := by dsimp only [a]; abel
    have hrhs : ‖z₀ - yt‖ ^ 2 = ‖z₀ - q‖ ^ 2 - 2 * (t * inner ℝ (-a) (y - q)) +
        t ^ 2 * ‖y - q‖ ^ 2 := by
      rw [hsp, @norm_sub_sq_real (Link m), norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow,
        real_inner_smul_right]
      rw [hza]
    have hqyt : ‖q - yt‖ ^ 2 = t ^ 2 * ‖y - q‖ ^ 2 := by
      have : q - yt = -(t • (y - q)) := by dsimp only [yt]; module
      rw [this, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
    rw [hrhs, hqyt, inner_neg_left, hza, norm_neg] at hp
    have hnn : 0 ≤ 2 * (t * inner ℝ a (y - q)) := by linarith only [hp]
    nlinarith only [hnn, ht_pos]
  have ha_nn : ∀ i : Fin m, 0 ≤ a.ofLp i := by
    intro i
    let ei : Link m := EuclideanSpace.single i 1
    have hqei : q + ei ∈ C := by
      rcases hqCB.1 with ⟨r, hr, v, hv, hqle⟩; refine ⟨r, hr, v, hv, fun j => ?_⟩
      have hadd : (q + ei).ofLp j = q.ofLp j + ei.ofLp j := rfl; rw [hadd]
      have hei_nn : 0 ≤ ei.ofLp j := by
        simp only [ei, PiLp.single_apply]
        split_ifs <;> norm_num
      linarith only [hqle j, hei_nn]
    have h := hip_C (q + ei) hqei; rw [add_sub_cancel_left] at h
    simpa [ei, EuclideanSpace.inner_single_right] using h
  have hasum_pos : 0 < ∑ i : Fin m, a.ofLp i := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, a.ofLp i₀ ≠ 0 := by
      by_contra hall
      refine ha_ne ?_
      ext i; exact not_not.mp fun h => hall ⟨i, h⟩
    exact Finset.sum_pos' (fun i _ => ha_nn i)
      ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (ha_nn i₀) hi₀.symm⟩
  let w : Fin m → ℝ := fun i => a.ofLp i / ∑ j : Fin m, a.ofLp j
  have hw : IsProbWeights w :=
    ⟨fun i => div_nonneg (ha_nn i) hasum_pos.le,
      by dsimp only [w]; rw [← Finset.sum_div, div_self hasum_pos.ne']⟩
  have hβ_le : ∀ v ∈ P, ∑ i : Fin m, w i * Real.cos (β * dist v (u i)) ≤ 0 := by
    intro v hv
    have hall_M : ∀ M : ℝ, 0 < M →
        inner ℝ a q / M ≤ ∑ i : Fin m, a.ofLp i * (-Real.cos (β * dist v (u i))) := by
      intro M hM
      let yM : Link m := WithLp.toLp 2 (fun i => -M * Real.cos (β * dist v (u i)))
      have hyM : yM ∈ C := ⟨M, hM.le, v, hv, fun i => le_rfl⟩; have h := hip_C yM hyM
      rw [inner_sub_right] at h
      have hip_eq : inner ℝ a yM = M * ∑ i : Fin m, a.ofLp i * (-Real.cos (β * dist v (u i))) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change -M * Real.cos (β * dist v (u i)) * a.ofLp i =
          M * (a.ofLp i * -Real.cos (β * dist v (u i)))
        ring
      rw [hip_eq] at h; rw [div_le_iff₀ hM, mul_comm]; linarith only [h]
    have hnn : 0 ≤ ∑ i : Fin m, a.ofLp i * (-Real.cos (β * dist v (u i))) := by
      by_contra hlt
      let S : ℝ := ∑ i : Fin m, a.ofLp i * (-Real.cos (β * dist v (u i)))
      have hS_neg : S < 0 := not_le.mp hlt
      let M : ℝ := max 1 ((|inner ℝ a q| + 1) / (-S))
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h1 := (div_le_iff₀ hM_pos).mp (hall_M M hM_pos)
      have h2 : (|inner ℝ a q| + 1) ≤ M * (-S) :=
        (div_le_iff₀ (neg_pos.mpr hS_neg)).mp (le_max_right _ _)
      have h3 : -|inner ℝ a q| ≤ inner ℝ a q := neg_abs_le _; linarith only [h1, h2, h3]
    have hrew : ∑ i : Fin m, w i * Real.cos (β * dist v (u i)) =
        -(∑ i : Fin m, a.ofLp i * (-Real.cos (β * dist v (u i)))) / ∑ j : Fin m, a.ofLp j := by
      dsimp only [w]
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib, neg_neg]
    rw [hrew]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnn) hasum_pos.le
  have hstrict_P : ∀ v ∈ P, ∑ i : Fin m, w i * Real.cos (dist v (u i)) < 0 := by
    intro v hv
    have hle_each : ∀ i : Fin m,
        w i * Real.cos (dist v (u i)) ≤ w i * Real.cos (β * dist v (u i)) := by
      intro i; refine mul_le_mul_of_nonneg_left ?_ (hw.1 i)
      have hd : dist v (u i) < Real.pi := hP_diam v hv (u i) (hu_mem i)
      exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hβ_pos.le dist_nonneg) hd.le
        (by nlinarith only [hβ_lt, dist_nonneg (x := v) (y := u i)])
    have hex_pos : ∃ i : Fin m, 0 < w i ∧ 0 < dist v (u i) := by
      by_contra hno
      have hall0 : ∀ i : Fin m, w i * Real.cos (β * dist v (u i)) = w i := by
        intro i
        by_cases hwi : w i = 0
        · simp [hwi]
        have hw_pos : 0 < w i := lt_of_le_of_ne (hw.1 i) (Ne.symm hwi)
        have hd0 : dist v (u i) = 0 :=
          le_antisymm (not_lt.mp fun hd => hno ⟨i, hw_pos, hd⟩) dist_nonneg
        simp [hd0]
      have h1 : ∑ i : Fin m, w i * Real.cos (β * dist v (u i)) = 1 := by
        rw [Finset.sum_congr rfl fun i _ => hall0 i, hw.2]
      linarith only [h1, hβ_le v hv]
    obtain ⟨i₀, hwi₀, hdi₀⟩ := hex_pos
    have hlt_i₀ : w i₀ * Real.cos (dist v (u i₀)) < w i₀ * Real.cos (β * dist v (u i₀)) := by
      refine mul_lt_mul_of_pos_left ?_ hwi₀
      have hd : dist v (u i₀) < Real.pi := hP_diam v hv (u i₀) (hu_mem i₀)
      exact Real.strictAntiOn_cos ⟨mul_nonneg hβ_pos.le hdi₀.le, by nlinarith only [hβ_pos, hβ_lt,
        hd, hdi₀]⟩
        ⟨hdi₀.le, hd.le⟩ (by nlinarith only [hβ_lt, hdi₀])
    exact lt_of_lt_of_le
      (Finset.sum_lt_sum (fun i _ => hle_each i) ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩)
      (hβ_le v hv)
  let g : Link k → ℝ := fun v => ∑ i : Fin m, w i * Real.cos (dist v (u i))
  have hg_cont : Continuous g := by fun_prop
  obtain ⟨vmax, hvmax, hgmax⟩ := hP_compact.exists_isMaxOn hP_ne hg_cont.continuousOn
  let c₀ : ℝ := -g vmax; have hc₀_pos : 0 < c₀ := neg_pos.mpr (hstrict_P vmax hvmax)
  refine ⟨w, c₀, hw, hc₀_pos, fun v hdv => ?_⟩
  obtain ⟨q, hqP, hqp⟩ := aux30 hP_ne hP_compact hP_conv v
  have hle_gq : g v ≤ g q := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw.1 i)
    have hq_le_v : dist q (u i) ≤ dist v (u i) := by
      have hp := hqp (u i) (hu_mem i)
      nlinarith only [hp, sq_nonneg (dist v q), dist_nonneg (x := q) (y := u i),
        dist_nonneg (x := v) (y := u i)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi dist_nonneg (hdv i) hq_le_v
  have hle : g q ≤ g vmax := hgmax hqP
  exact le_trans hle_gq (by dsimp only [c₀]; linarith only [hle])

private lemma aux39 : jungCriticalDiam 2 = Real.pi ∧
    jungCriticalDiam 3 = Real.pi * (Real.sqrt 3 / 2) ∧
    (∀ m : ℕ, 3 ≤ m → Real.pi / Real.sqrt 2 < jungCriticalDiam m ∧ jungCriticalDiam m < Real.pi) ∧
    (∀ m₁ m₂ : ℕ, 2 ≤ m₁ → m₁ < m₂ → jungCriticalDiam m₂ < jungCriticalDiam m₁) ∧
    Filter.Tendsto jungCriticalDiam Filter.atTop (nhds (Real.pi / Real.sqrt 2)) := by
  have h2 : jungCriticalDiam 2 = Real.pi := by
    unfold jungCriticalDiam; have : ((2 : ℕ) : ℝ) / (2 * (((2 : ℕ) : ℝ) - 1)) = 1 := by norm_num
    rw [this, Real.sqrt_one, mul_one]
  have h3 : jungCriticalDiam 3 = Real.pi * (Real.sqrt 3 / 2) := by
    unfold jungCriticalDiam
    congr 1
    have : ((3 : ℕ) : ℝ) / (2 * (((3 : ℕ) : ℝ) - 1)) = 3 / 4 := by norm_num
    rw [this, Real.sqrt_div (by norm_num), show Real.sqrt (4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hanti : ∀ m₁ m₂ : ℕ, 2 ≤ m₁ → m₁ < m₂ → jungCriticalDiam m₂ < jungCriticalDiam m₁ := by
    intro m₁ m₂ hm₁ hlt; unfold jungCriticalDiam
    refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ?_ ?_) Real.pi_pos
    · have hm₂ : (2 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast le_trans hm₁ hlt.le
      exact div_nonneg (by linarith only [hm₂]) (by linarith only [hm₂])
    · have h1 : (2 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁
      have h2 : (m₁ : ℝ) < (m₂ : ℝ) := by exact_mod_cast hlt
      rw [div_lt_div_iff₀ (by linarith only [h1, h2]) (by linarith only [h1])]
      nlinarith only [h1, h2]
  have hrange : ∀ m : ℕ, 3 ≤ m → Real.pi / Real.sqrt 2 < jungCriticalDiam m ∧
      jungCriticalDiam m < Real.pi := by
    intro m hm; refine ⟨?_, h2 ▸ hanti 2 m (by norm_num) (by omega)⟩; unfold jungCriticalDiam
    have hrew : Real.pi / Real.sqrt 2 = Real.pi * Real.sqrt (1 / 2) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
    rw [hrew]; refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by norm_num) ?_) Real.pi_pos
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [div_lt_div_iff₀ (by norm_num) (by linarith only [hm3])]; linarith only [hm3]
  have hlim : Filter.Tendsto jungCriticalDiam Filter.atTop (nhds (Real.pi / Real.sqrt 2)) := by
    have hrew : Real.pi / Real.sqrt 2 = Real.pi * Real.sqrt (1 / 2) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
    rw [hrew]
    have hrat : Filter.Tendsto (fun m : ℕ => (m : ℝ) / (2 * ((m : ℝ) - 1)))
        Filter.atTop (nhds (1 / 2)) := by
      have hev : ∀ᶠ m : ℕ in Filter.atTop,
          (m : ℝ) / (2 * ((m : ℝ) - 1)) = 1 / 2 + (1 / 2) * (1 / (((m - 2 : ℕ) : ℝ) + 1)) := by
        filter_upwards [Filter.eventually_ge_atTop 2] with m hm
        have hsub : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := Nat.cast_sub hm
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        rw [hsub]
        field_simp [show (m : ℝ) - 1 ≠ 0 by linarith only [hm2],
          show (m : ℝ) - 2 + 1 ≠ 0 by linarith only [hm2]]
        ring
      have h0 : Filter.Tendsto (fun m : ℕ => 1 / (((m - 2 : ℕ) : ℝ) + 1))
          Filter.atTop (nhds 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_sub_atTop_nat 2)
      have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / 2 + (1 / 2) * (1 / (((m - 2 : ℕ) : ℝ) + 1)))
          Filter.atTop (nhds (1 / 2)) := by
        simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul h0)
      exact h1.congr' (hev.mono fun _ h => h.symm)
    exact tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hrat)
  exact ⟨h2, h3, hrange, hanti, hlim⟩

private lemma aux40 {k m : ℕ} (hm : 3 ≤ m) (hmk : m - 1 ≤ k)
    {D s : ℝ} (hs_gt : jungCriticalDiam m < s) (hs_lt : s < D) (hD_lt : D < Real.pi) :
    ∃ (Ω : AdmissibleLink k) (u : Fin m → Link k), HasBoundedDiam Ω.carrier D ∧
      (∀ ε : ℝ, 0 < ε → ∃ x ∈ Ω.carrier, ∃ y ∈ Ω.carrier, D - ε < dist x y) ∧
      (0 : Link k) ∈ Ω.carrier ∧
      (∀ i : Fin m, u i ∈ Ω.carrier) ∧
      (∀ i j : Fin m, i ≠ j → dist (u i) (u j) = s) ∧
      (∀ i : Fin m, dist 0 (u i) = s * Real.sqrt (((m : ℝ) - 1) / (2 * (m : ℝ)))) ∧
      Real.pi / 2 < s * Real.sqrt (((m : ℝ) - 1) / (2 * (m : ℝ))) ∧
      Real.pi / 2 < circumradius Ω.carrier ∧
      (Real.cos (s / 2)) ^ (m - 1) * Real.cos (s * Real.sqrt (((m : ℝ) - 1) / (2 * (m : ℝ)))) < 0 ∧
      ∀ v ∈ Ω.carrier,
        (1 / (m : ℝ)) * ∑ i : Fin m, Real.cos (dist v (u i)) ≤
          (Real.cos (s / 2)) ^ (m - 1) *
            Real.cos (s * Real.sqrt (((m : ℝ) - 1) / (2 * (m : ℝ)))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith only [this]
  have hs_pos : 0 < s := by
    have := (aux39.2.2.1 m hm).1
    exact lt_trans (by positivity) (lt_trans this hs_gt)
  have hD_pos : 0 < D := lt_trans hs_pos hs_lt; have hs_pi : s < Real.pi := lt_trans hs_lt hD_lt
  let helm : ℕ → ℕ → ℝ := fun idx l =>
    if l < m - 1 then
      let d : ℕ := l + 1
      if idx < d then 1 / Real.sqrt ((d : ℝ) * ((d : ℝ) + 1))
      else if idx = d then -(d : ℝ) / Real.sqrt ((d : ℝ) * ((d : ℝ) + 1))
      else 0
    else 0
  let e : Fin m → Link k := fun i => WithLp.toLp 2 (fun a : Fin k => helm i.1 a.1)
  have htel : ∀ r N : ℕ, 1 ≤ r → r ≤ N →
      ∑ l ∈ Finset.Ico r N, (1 : ℝ) / (((l + 1 : ℕ) : ℝ) * (((l + 1 : ℕ) : ℝ) + 1)) =
        1 / ((r : ℝ) + 1) - 1 / ((N : ℝ) + 1) := by
    intro r N hr hrN
    have hstep : ∀ l : ℕ,
        (1 : ℝ) / (((l + 1 : ℕ) : ℝ) * (((l + 1 : ℕ) : ℝ) + 1)) =
          1 / ((l : ℝ) + 1) - 1 / (((l + 1 : ℕ) : ℝ) + 1) := by
      intro l
      push_cast
      have h1 : (l : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (l : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp [h1, h2]; ring
    induction N with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hrN with rfl | hlt
      · simp
      · rw [Finset.sum_Ico_succ_top (by omega : r ≤ n), ih (by omega), hstep n]; push_cast; ring
  have he_inner : ∀ i j : Fin m,
      inner ℝ (e i) (e j) = (if i = j then (1 : ℝ) else 0) - 1 / (m : ℝ) := by
    have hord : ∀ i j : Fin m, i.1 ≤ j.1 →
        inner ℝ (e i) (e j) = (if i = j then (1 : ℝ) else 0) - 1 / (m : ℝ) := by
      intro i j hij
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp only [star_trivial]
      have hsum_eq : (∑ a : Fin k, (e j).ofLp a * (e i).ofLp a) =
          ∑ l ∈ Finset.range (m - 1), helm i.1 l * helm j.1 l := by
        have h1 : (∑ a : Fin k, (e j).ofLp a * (e i).ofLp a) =
            ∑ l ∈ Finset.range k, helm i.1 l * helm j.1 l := by
          rw [← Fin.sum_univ_eq_sum_range (fun l => helm i.1 l * helm j.1 l)]
          exact Finset.sum_congr rfl fun a _ => mul_comm _ _
        rw [h1]; refine (Finset.sum_subset (Finset.range_mono hmk) fun l _ hnl => ?_).symm
        have hge : ¬ l < m - 1 := fun h => hnl (Finset.mem_range.mpr h); simp [helm, hge]
      rw [hsum_eq]
      have hm_eq : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]; ring
      rcases eq_or_lt_of_le hij with heq_v | hlt_v
      · have hij_eq : i = j := Fin.ext heq_v
        subst hij_eq; simp only [↓reduceIte]
        by_cases hi0 : i.1 = 0
        · have hterms : ∀ l ∈ Finset.range (m - 1),
              helm i.1 l * helm i.1 l = 1 / (((l + 1 : ℕ) : ℝ) * (((l + 1 : ℕ) : ℝ) + 1)) := by
            intro l hl; have hlt : l < m - 1 := Finset.mem_range.mp hl
            simp only [helm, hlt, ↓reduceIte, hi0, Nat.zero_lt_succ, one_div]
            rw [← mul_inv,
              Real.mul_self_sqrt (by positivity)]
          rw [Finset.sum_congr rfl hterms]
          have hsp : Finset.range (m - 1) = insert 0 (Finset.Ico 1 (m - 1)) := by
            ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hsp, Finset.sum_insert (by simp), htel 1 (m - 1) le_rfl (by omega), hm_eq]
          push_cast; ring
        · have hi_ge : 1 ≤ i.1 := by omega
          have hi_le : i.1 ≤ m - 1 := by omega
          have hsp1 : ∑ l ∈ Finset.range (m - 1), helm i.1 l * helm i.1 l =
              (∑ l ∈ Finset.range (i.1 - 1), helm i.1 l * helm i.1 l) +
              helm i.1 (i.1 - 1) * helm i.1 (i.1 - 1) +
              (∑ l ∈ Finset.Ico i.1 (m - 1), helm i.1 l * helm i.1 l) := by
            have hr : ∑ l ∈ Finset.range i.1, helm i.1 l * helm i.1 l =
                (∑ l ∈ Finset.range (i.1 - 1), helm i.1 l * helm i.1 l) +
                helm i.1 (i.1 - 1) * helm i.1 (i.1 - 1) := by
              have he : i.1 = (i.1 - 1) + 1 := by omega
              simpa only [← he] using Finset.sum_range_succ (fun l =>
                helm i.1 l * helm i.1 l) (i.1 - 1)
            rw [← Finset.sum_range_add_sum_Ico _ hi_le, hr]
          have hz1 : ∑ l ∈ Finset.range (i.1 - 1), helm i.1 l * helm i.1 l = 0 :=
            Finset.sum_eq_zero fun l hl => by
              have hl' : l < i.1 - 1 := Finset.mem_range.mp hl; have hlt : l < m - 1 := by omega
              have h1 : ¬ i.1 < l + 1 := by omega
              have h2 : i.1 ≠ l + 1 := by omega
              simp only [helm, hlt, ↓reduceIte, h1, h2, mul_zero]
          have hmid : helm i.1 (i.1 - 1) * helm i.1 (i.1 - 1) =
              ((i.1 : ℝ) - 1 + 1) / ((i.1 : ℝ) + 1) := by
            have hlt : i.1 - 1 < m - 1 := by omega
            have hd : i.1 - 1 + 1 = i.1 := by omega
            have h1 : ¬ i.1 < i.1 := lt_irrefl _; simp only [helm, hlt, ↓reduceIte, hd, h1]
            have hpos : (0 : ℝ) < (i.1 : ℝ) * ((i.1 : ℝ) + 1) := by positivity
            rw [div_mul_div_comm, Real.mul_self_sqrt hpos.le]
            have hi_ne : (i.1 : ℝ) ≠ 0 := by positivity
            field_simp [hi_ne, (show (i.1 : ℝ) + 1 ≠ 0 by positivity)]; ring
          have htail : ∑ l ∈ Finset.Ico i.1 (m - 1), helm i.1 l * helm i.1 l =
              1 / ((i.1 : ℝ) + 1) - 1 / (m : ℝ) := by
            have hcon : ∀ l ∈ Finset.Ico i.1 (m - 1), helm i.1 l * helm i.1 l =
                1 / (((l + 1 : ℕ) : ℝ) * (((l + 1 : ℕ) : ℝ) + 1)) := by
              intro l hl; have hmem := Finset.mem_Ico.mp hl; have h1 : i.1 < l + 1 := by omega
              simp only [helm, hmem.2, ↓reduceIte, h1, div_mul_div_comm, one_mul,
                Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) *
                  (((l + 1 : ℕ) : ℝ) + 1))]
            rw [Finset.sum_congr rfl hcon, htel i.1 (m - 1) hi_ge hi_le, hm_eq]
          rw [hsp1, hz1, zero_add, hmid, htail]; have hden : (i.1 : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hden]; ring
      · have hij_ne : i ≠ j := fun h => hlt_v.ne (congr_arg Fin.val h)
        simp only [hij_ne, ↓reduceIte, zero_sub]; have hj_ge : 1 ≤ j.1 := by omega
        have hj_le : j.1 ≤ m - 1 := by omega
        have hsp1 : ∑ l ∈ Finset.range (m - 1), helm i.1 l * helm j.1 l =
            (∑ l ∈ Finset.range (j.1 - 1), helm i.1 l * helm j.1 l) +
            helm i.1 (j.1 - 1) * helm j.1 (j.1 - 1) +
            (∑ l ∈ Finset.Ico j.1 (m - 1), helm i.1 l * helm j.1 l) := by
          have hr : ∑ l ∈ Finset.range j.1, helm i.1 l * helm j.1 l =
              (∑ l ∈ Finset.range (j.1 - 1), helm i.1 l * helm j.1 l) +
              helm i.1 (j.1 - 1) * helm j.1 (j.1 - 1) := by
            have he : j.1 = (j.1 - 1) + 1 := by omega
            simpa only [← he] using Finset.sum_range_succ (fun l =>
              helm i.1 l * helm j.1 l) (j.1 - 1)
          rw [← Finset.sum_range_add_sum_Ico _ hj_le, hr]
        have hz1 : ∑ l ∈ Finset.range (j.1 - 1), helm i.1 l * helm j.1 l = 0 :=
          Finset.sum_eq_zero fun l hl => by
            have hl' : l < j.1 - 1 := Finset.mem_range.mp hl; have hlt : l < m - 1 := by omega
            have h1 : ¬ j.1 < l + 1 := by omega
            have h2 : j.1 ≠ l + 1 := by omega
            simp only [helm, hlt, ↓reduceIte, h1, h2, mul_zero]
        have hmid : helm i.1 (j.1 - 1) * helm j.1 (j.1 - 1) = -1 / ((j.1 : ℝ) + 1) := by
          have hlt : j.1 - 1 < m - 1 := by omega
          have hd : j.1 - 1 + 1 = j.1 := by omega
          have h1 : ¬ j.1 < j.1 := lt_irrefl _; simp only [helm, hlt, ↓reduceIte, hd, hlt_v, h1]
          have hpos : (0 : ℝ) < (j.1 : ℝ) * ((j.1 : ℝ) + 1) := by positivity
          rw [div_mul_div_comm, Real.mul_self_sqrt hpos.le]
          have hj_ne : (j.1 : ℝ) ≠ 0 := by positivity
          field_simp [hj_ne, (show (j.1 : ℝ) + 1 ≠ 0 by positivity)]
        have htail : ∑ l ∈ Finset.Ico j.1 (m - 1), helm i.1 l * helm j.1 l =
            1 / ((j.1 : ℝ) + 1) - 1 / (m : ℝ) := by
          have hcon : ∀ l ∈ Finset.Ico j.1 (m - 1), helm i.1 l * helm j.1 l =
              1 / (((l + 1 : ℕ) : ℝ) * (((l + 1 : ℕ) : ℝ) + 1)) := by
            intro l hl; have hmem := Finset.mem_Ico.mp hl; have h1 : i.1 < l + 1 := by omega
            have h2 : j.1 < l + 1 := by omega
            simp only [helm, hmem.2, ↓reduceIte, h1, h2, div_mul_div_comm, one_mul,
              Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) *
                (((l + 1 : ℕ) : ℝ) + 1))]
          rw [Finset.sum_congr rfl hcon, htel j.1 (m - 1) hj_ge hj_le, hm_eq]
        rw [hsp1, hz1, zero_add, hmid, htail]; ring
    intro i j; rcases le_total i.1 j.1 with h | h
    · exact hord i j h
    · rw [real_inner_comm, hord j i h]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
  have he_sum : ∑ i : Fin m, e i = 0 := by
    have hsq : ‖∑ i : Fin m, e i‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]; simp only [inner_sum, he_inner]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [Finset.sum_sub_distrib, hm_pos.ne']
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have he_comb_sq : ∀ γ : Fin m → ℝ, ∑ i : Fin m, γ i = 0 →
      ‖∑ i : Fin m, γ i • e i‖ ^ 2 = ∑ i : Fin m, γ i ^ 2 := by
    intro γ hγ; rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, he_inner]
    have h1 : ∀ i : Fin m, ∑ j : Fin m, γ j * (γ i * ((if i = j then (1 : ℝ) else 0) -
        1 / (m : ℝ))) = γ i ^ 2 - (γ i / (m : ℝ)) * ∑ j : Fin m, γ j := by
      intro i
      have : ∀ j : Fin m, γ j * (γ i * ((if i = j then (1 : ℝ) else 0) - 1 / (m : ℝ))) =
          (if j = i then γ i ^ 2 else 0) - (γ i / (m : ℝ)) * γ j := by
        intro j
        by_cases h : j = i
        · subst h; simp; ring
        · have h' : i ≠ j := Ne.symm h; simp [h, h']; ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum]
    simp only [h1, hγ, mul_zero, sub_zero]
  let projH : Link k → Link k := fun v => ∑ i : Fin m, inner ℝ v (e i) • e i
  have hprojH_orth : ∀ v : Link k, ∀ i : Fin m, inner ℝ (v - projH v) (e i) = 0 := by
    intro v i; rw [inner_sub_left]
    have h1 : inner ℝ (projH v) (e i) =
        inner ℝ v (e i) - (1 / (m : ℝ)) * inner ℝ v (∑ j : Fin m, e j) := by
      simp only [projH, sum_inner, real_inner_smul_left, he_inner, inner_sum]
      have : ∀ j : Fin m, inner ℝ v (e j) * ((if j = i then (1 : ℝ) else 0) - 1 / (m : ℝ)) =
          (if j = i then inner ℝ v (e i) else 0) - (1 / (m : ℝ)) * inner ℝ v (e j) := by
        intro j
        by_cases h : j = i
        · subst h; simp; ring
        · simp [h]; ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum]
    rw [h1, he_sum, inner_zero_right, mul_zero, sub_zero, sub_self]
  have hprojH_pyth : ∀ x : Link k, ‖x‖ ^ 2 = ‖projH x‖ ^ 2 + ‖x - projH x‖ ^ 2 := by
    intro x
    have horth : inner ℝ (projH x) (x - projH x) = 0 := by
      simp only [projH, sum_inner, real_inner_smul_left]; refine Finset.sum_eq_zero fun i _ => ?_
      have ho : inner ℝ (e i) (x - projH x) = 0 := by rw [real_inner_comm]; exact hprojH_orth x i
      dsimp only [projH] at ho; rw [ho, mul_zero]
    have hsp : x = projH x + (x - projH x) := by abel
    conv_lhs => rw [hsp]
    rw [@norm_add_sq_real (Link k), horth, mul_zero, add_zero]
  have hprojH_sub : ∀ x y : Link k, projH (x - y) = projH x - projH y := fun x y => by
    simp only [projH, inner_sub_left, sub_smul, Finset.sum_sub_distrib]
  have hprojH_eq_self : ∀ v : Link k, m - 1 = k → v - projH v = 0 := by
    intro v heq
    ext a; simp only [PiLp.zero_apply]; have ha : a.1 < m - 1 := by omega
    let d : ℕ := a.1 + 1
    let wv : Link k := v - projH v
    have hw_orth : ∀ i : Fin m, inner ℝ wv (e i) = 0 := hprojH_orth v
    have hrec : ∀ l : ℕ, (hl : l < m - 1) → wv.ofLp ⟨l, by omega⟩ = 0 := by
      intro l hl
      have hrev : ∀ t : ℕ, ∀ j : ℕ, (hj : j < m - 1) → m - 2 - j = t →
          wv.ofLp ⟨j, by omega⟩ = 0 := by
        intro t
        induction t using Nat.strong_induction_on with
        | h t ih =>
          intro j hj hjt
          let idx : Fin m := ⟨j + 1, by omega⟩
          have h0 := hw_orth idx; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h0
          simp only [star_trivial] at h0; rw [Finset.sum_eq_single (⟨j, by omega⟩ : Fin k)] at h0
          · have hcoef : helm (j + 1) j ≠ 0 := by
              simp only [helm, hj, ↓reduceIte, lt_irrefl]
              exact div_ne_zero (neg_ne_zero.mpr (by positivity))
                (Real.sqrt_ne_zero'.mpr (by positivity))
            exact (mul_eq_zero.mp h0).resolve_left hcoef
          · intro b _ hb
            have hne : b.1 ≠ j := fun h => hb (Fin.ext h)
            by_cases hgt : j < b.1
            · by_cases hbl : b.1 < m - 1
              · have hwb : wv.ofLp b = 0 := ih (m - 2 - b.1) (by omega) b.1 hbl rfl
                simp [hwb]
              · change helm (j + 1) b.1 * wv.ofLp b = 0; simp [helm, hbl]
            · have hbl : b.1 < m - 1 := by omega
              have h1 : ¬ j + 1 < b.1 + 1 := by omega
              have h2 : j + 1 ≠ b.1 + 1 := by omega
              change helm (j + 1) b.1 * wv.ofLp b = 0
              simp only [helm, hbl, ↓reduceIte, h1, h2, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
      exact hrev (m - 2 - l) l hl rfl
    exact hrec a.1 ha
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let u : Fin m → Link k := fun i => (s / Real.sqrt 2) • e i
  have hu_dist : ∀ i j : Fin m, i ≠ j → dist (u i) (u j) = s := by
    intro i j hij; rw [dist_eq_norm]
    have hsq : ‖u i - u j‖ ^ 2 = s ^ 2 := by
      simp only [u, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [@norm_sub_sq_real (Link k), ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        he_inner, he_inner, he_inner]
      simp only [↓reduceIte, hij]; ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hs_pos.le]
  let R : ℝ := s * Real.sqrt (((m : ℝ) - 1) / (2 * (m : ℝ)))
  have hu_rad : ∀ i : Fin m, dist 0 (u i) = R := by
    intro i; rw [dist_zero_left]
    have hsq : ‖u i‖ ^ 2 = R ^ 2 := by
      dsimp only [u, R]
      rw [norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (div_nonneg hm1_pos.le (by positivity)),
        ← real_inner_self_eq_norm_sq, he_inner, if_pos rfl]
      field_simp [hm_pos.ne']
    have hR_nn : 0 ≤ R := mul_nonneg hs_pos.le (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hR_nn]
  have hR_gt : Real.pi / 2 < R := by
    have hprod : Real.sqrt ((m : ℝ) / (2 * ((m : ℝ) - 1))) *
        Real.sqrt (((m : ℝ) - 1) / (2 * (m : ℝ))) = 1 / 2 := by
      rw [← Real.sqrt_mul (div_nonneg hm_pos.le (by positivity))]
      have : (m : ℝ) / (2 * ((m : ℝ) - 1)) * (((m : ℝ) - 1) / (2 * (m : ℝ))) = (1 / 2) ^ 2 := by
        field_simp [hm_pos.ne', hm1_pos.ne']
      rw [this, Real.sqrt_sq (by norm_num)]
    have hm2p : (0 : ℝ) < 2 * (m : ℝ) := mul_pos zero_lt_two hm_pos
    have hmul := mul_lt_mul_of_pos_right hs_gt (Real.sqrt_pos.mpr (div_pos hm1_pos hm2p))
    have hmp : jungCriticalDiam m * Real.sqrt (((m : ℝ) - 1) / (2 * (m : ℝ))) = Real.pi / 2 := by
      unfold jungCriticalDiam; rw [mul_assoc, hprod]; ring
    rw [hmp] at hmul; exact hmul
  have hR_lt_pi : R < Real.pi := by
    have hm2p : (0 : ℝ) < 2 * (m : ℝ) := mul_pos zero_lt_two hm_pos
    have hlt1 : Real.sqrt (((m : ℝ) - 1) / (2 * (m : ℝ))) < 1 := by
      have hlt' : ((m : ℝ) - 1) / (2 * (m : ℝ)) < 1 :=
        (div_lt_one hm2p).mpr (by linarith only [hm_pos])
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (div_nonneg hm1_pos.le hm2p.le) hlt'
    dsimp only [R]; nlinarith only [hlt1, hs_pos, hs_pi,
      Real.sqrt_nonneg (((m : ℝ) - 1) / (2 * (m : ℝ)))]
  let D' : ℝ := if m - 1 = k then D else (s + D) / 2
  have hs_lt_D' : s < D' := by dsimp only [D']; split_ifs <;> linarith only [hs_lt]
  have hD'_le_D : D' ≤ D := by dsimp only [D']; split_ifs <;> linarith only [hs_lt]
  have hD'_pos : 0 < D' := lt_trans hs_pos hs_lt_D'
  let η : ℝ := if m - 1 = k then 1 else Real.sqrt (D ^ 2 - D' ^ 2) / 2
  have hη_pos : 0 < η := by
    dsimp only [η]
    split_ifs with heq
    · exact zero_lt_one
    · have hlt : D' < D := by dsimp only [D']; rw [if_neg heq]; linarith only [hs_lt]
      exact half_pos (Real.sqrt_pos.mpr (by nlinarith only [hlt, hD'_pos, hD_pos]))
  let αcoord : Link k → Fin m → ℝ := fun v i => 1 / (m : ℝ) + (Real.sqrt 2 / D') * inner ℝ v (e i)
  let dom : Set (Link k) := {v | (∀ i : Fin m, 0 < αcoord v i) ∧ ‖v - projH v‖ < η}
  have h0_mem : (0 : Link k) ∈ dom := by
    refine ⟨fun i => by simp [αcoord, hm_pos], ?_⟩
    simpa [projH] using hη_pos
  have hdom_open : IsOpen dom := by
    have h1 : IsOpen {v : Link k | ∀ i : Fin m, 0 < αcoord v i} := by
      have heq : {v : Link k | ∀ i : Fin m, 0 < αcoord v i} = ⋂ i : Fin m, {v | 0 < αcoord v i} :=
        by
        ext v; simp
      exact heq ▸ isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
        (continuous_const.add (continuous_const.mul
          ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Link k)).continuous.comp
            (continuous_id.prodMk continuous_const))))
    have hproj_cont : Continuous projH :=
      continuous_finsetSum _ fun i _ => ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E :=
        Link k)).continuous.comp (continuous_id.prodMk continuous_const)).smul continuous_const
    have h2 : IsOpen {v : Link k | ‖v - projH v‖ < η} :=
      isOpen_lt (continuous_id.sub hproj_cont).norm continuous_const
    exact h1.inter h2
  have hdom_conv : Convex ℝ dom := by
    intro x hx y hy a b ha hb hab; refine ⟨fun i => ?_, ?_⟩
    · have haff : αcoord (a • x + b • y) i = a * αcoord x i + b * αcoord y i := by
        simp only [αcoord, inner_add_left, real_inner_smul_left]
        have : 1 / (m : ℝ) = (a + b) * (1 / (m : ℝ)) := by rw [hab, one_mul]
        conv_lhs => rw [this]
        ring
      rw [haff]; rcases eq_or_lt_of_le ha with rfl | hap
      · have hb1 : b = 1 := by linarith only [hab]
        subst hb1; simpa using hy.1 i
      · exact add_pos_of_pos_of_nonneg (mul_pos hap (hx.1 i)) (mul_nonneg hb (hy.1 i).le)
    · have hlin : (a • x + b • y) - projH (a • x + b • y) =
          a • (x - projH x) + b • (y - projH y) := by
        simp only [projH, inner_add_left, real_inner_smul_left, add_smul, mul_smul,
          Finset.sum_add_distrib, ← Finset.smul_sum, smul_sub]
        abel
      rw [hlin]
      calc ‖a • (x - projH x) + b • (y - projH y)‖
          ≤ a * ‖x - projH x‖ + b * ‖y - projH y‖ := by
            refine le_trans (norm_add_le _ _) ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ < a * η + b * η := by
            rcases eq_or_lt_of_le ha with rfl | hap
            · have hb1 : b = 1 := by linarith only [hab]
              subst hb1; simpa using hy.2
            · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 hap)
                (mul_le_mul_of_nonneg_left hy.2.le hb)
        _ = η := by rw [← add_mul, hab, one_mul]
  have hα_sum : ∀ v : Link k, ∑ i : Fin m, αcoord v i = 1 := by
    intro v
    simp only [αcoord, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum, he_sum,
      inner_zero_right, mul_zero, add_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hm_pos.ne'
  have hdom_diam : HasBoundedDiam dom D := by
    intro x hx y hy; rw [dist_eq_norm]; have hpy := hprojH_pyth (x - y)
    have hH_sq : ‖projH (x - y)‖ ^ 2 ≤ D' ^ 2 := by
      have hrew : projH (x - y) =
          (D' / Real.sqrt 2) • ∑ i : Fin m, (αcoord x i - αcoord y i) • e i := by
        simp only [projH, αcoord, inner_sub_left, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; field_simp [hD'_pos.ne', hsqrt2_pos.ne']; ring
      have hγ0 : ∑ i : Fin m, (αcoord x i - αcoord y i) = 0 := by
        rw [Finset.sum_sub_distrib, hα_sum x, hα_sum y, sub_self]
      rw [hrew, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), he_comb_sq _ hγ0]
      have hsq_le : ∀ α : Fin m → ℝ, (∀ i, 0 ≤ α i) → ∑ i, α i = 1 → ∑ i, α i ^ 2 ≤ 1 := by
        intro α hnn h1
        calc ∑ i : Fin m, α i ^ 2 ≤ ∑ i : Fin m, α i * 1 :=
              Finset.sum_le_sum fun i _ => by
                have hle1 : α i ≤ 1 := h1 ▸ Finset.single_le_sum (fun j _ => hnn j)
                  (Finset.mem_univ i)
                nlinarith only [hnn i, hle1]
          _ = 1 := by simp [h1]
      have hsx := hsq_le (αcoord x) (fun i => (hx.1 i).le) (hα_sum x)
      have hsy := hsq_le (αcoord y) (fun i => (hy.1 i).le) (hα_sum y)
      have hcross : 0 ≤ ∑ i : Fin m, αcoord x i * αcoord y i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hx.1 i).le (hy.1 i).le
      have hexp : ∑ i : Fin m, (αcoord x i - αcoord y i) ^ 2 =
          (∑ i : Fin m, αcoord x i ^ 2) + (∑ i : Fin m, αcoord y i ^ 2) -
          2 * (∑ i : Fin m, αcoord x i * αcoord y i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hle2 : ∑ i : Fin m, (αcoord x i - αcoord y i) ^ 2 ≤ 2 := by
        linarith only [hexp, hsx, hsy, hcross]
      nlinarith only [hle2, sq_nonneg D']
    have htot : ‖x - y‖ ^ 2 ≤ D ^ 2 := by
      by_cases heq : m - 1 = k
      · rw [hpy, hprojH_eq_self (x - y) heq, norm_zero]
        have hD'eq : D' = D := if_pos heq; rw [hD'eq] at hH_sq; linarith only [hH_sq]
      · have hperp : ‖(x - y) - projH (x - y)‖ ≤ 2 * η := by
          have : (x - y) - projH (x - y) = (x - projH x) - (y - projH y) := by rw [hprojH_sub]; abel
          rw [this]; linarith only [norm_sub_le (x - projH x) (y - projH y), hx.2, hy.2]
        have hperp_sq : ‖(x - y) - projH (x - y)‖ ^ 2 ≤ D ^ 2 - D' ^ 2 := by
          have hlt : D' < D := by dsimp only [D']; rw [if_neg heq]; linarith only [hs_lt]
          have h2η : (2 * η) ^ 2 = D ^ 2 - D' ^ 2 := by
            dsimp only [η]; rw [if_neg heq]
            have : (2 * (Real.sqrt (D ^ 2 - D' ^ 2) / 2)) ^ 2 =
                Real.sqrt (D ^ 2 - D' ^ 2) ^ 2 := by ring
            rw [this, Real.sq_sqrt (by nlinarith only [hlt, hD'_pos, hD_pos])]
          nlinarith only [hperp, h2η, norm_nonneg ((x - y) - projH (x - y)), hη_pos]
        linarith only [hpy, hH_sq, hperp_sq]
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hD_pos.le]; exact Real.sqrt_le_sqrt htot
  have hdom_tight : ∀ ε : ℝ, 0 < ε → ∃ x ∈ dom, ∃ y ∈ dom, D - ε < dist x y := by
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / (2 * D))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_lt : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let i₀ : Fin m := ⟨0, by omega⟩
    let i₁ : Fin m := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by intro h; exact absurd (congr_arg Fin.val h) (by norm_num)
    let fperp : Link k :=
      if hlt : m - 1 < k then
        ((1 - δ) * η) • EuclideanSpace.single ⟨k - 1, by omega⟩ (1 : ℝ)
      else 0
    have hfperp_orth : ∀ i : Fin m, inner ℝ fperp (e i) = 0 := by
      intro i; dsimp only [fperp]
      split_ifs with hlt
      · rw [real_inner_smul_left]
        have hcoord : (e i).ofLp ⟨k - 1, by omega⟩ = 0 := by
          change helm i.1 (k - 1) = 0; have hnl : ¬ k - 1 < m - 1 := by omega
          simp [helm, hnl]
        simp [EuclideanSpace.inner_single_left, hcoord]
      · simp
    have hfperp_proj : projH fperp = 0 := by simp [projH, hfperp_orth]
    have hfperp_norm : ‖fperp‖ < η := by
      dsimp only [fperp]
      split_ifs with hlt
      · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hδ_lt.le) hη_pos.le),
          PiLp.norm_single, norm_one, mul_one]
        nlinarith only [hδ_pos, hη_pos]
      · simpa using hη_pos
    let x : Link k := ((1 - δ) * (D' / Real.sqrt 2)) • e i₀ + fperp
    let y : Link k := ((1 - δ) * (D' / Real.sqrt 2)) • e i₁ - fperp
    have hmem_mk : ∀ idx : Fin m, ∀ sgn : ℝ, |sgn| = 1 →
        ((1 - δ) * (D' / Real.sqrt 2)) • e idx + sgn • fperp ∈ dom := by
      intro idx sgn hsgn; refine ⟨fun j => ?_, ?_⟩
      · simp only [αcoord, inner_add_left, real_inner_smul_left, hfperp_orth, mul_zero, add_zero,
          he_inner]
        have hmul : (Real.sqrt 2 / D') * ((1 - δ) * (D' / Real.sqrt 2) *
            ((if idx = j then (1 : ℝ) else 0) - 1 / (m : ℝ))) =
            (1 - δ) * ((if idx = j then (1 : ℝ) else 0) - 1 / (m : ℝ)) := by
          field_simp [hD'_pos.ne', hsqrt2_pos.ne']
        rw [hmul]
        split_ifs
        · have : 1 / (m : ℝ) + (1 - δ) * (1 - 1 / (m : ℝ)) =
              1 - δ + δ / (m : ℝ) := by field_simp [hm_pos.ne']; ring
          rw [this]; have : 0 < δ / (m : ℝ) := div_pos hδ_pos hm_pos; linarith only [hδ_lt, this]
        · have : 1 / (m : ℝ) + (1 - δ) * (0 - 1 / (m : ℝ)) = δ / (m : ℝ) := by ring
          rw [this]; exact div_pos hδ_pos hm_pos
      · have he_self : projH (e idx) = e idx := by
          have h1 : ∀ j : Fin m, inner ℝ (e idx) (e j) =
              (if idx = j then (1 : ℝ) else 0) - 1 / (m : ℝ) := fun j => he_inner idx j
          simp only [projH, h1, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, he_sum,
            smul_zero, sub_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
        have hlin : projH (((1 - δ) * (D' / Real.sqrt 2)) • e idx + sgn • fperp) =
            ((1 - δ) * (D' / Real.sqrt 2)) • e idx := by
          simp only [projH, inner_add_left, real_inner_smul_left, hfperp_orth, mul_zero,
            add_zero, mul_smul, ← Finset.smul_sum]
          have hs : ∑ x, inner ℝ (e idx) (e x) • e x = e idx := he_self; rw [hs]
        rw [hlin, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hsgn, one_mul]
        exact hfperp_norm
    have hx_mem : x ∈ dom := by simpa [x] using hmem_mk i₀ 1 (by norm_num)
    have hy_mem : y ∈ dom := by simpa [y, sub_eq_add_neg] using hmem_mk i₁ (-1) (by norm_num)
    have hdist_xy : dist x y = (1 - δ) * D := by
      rw [dist_eq_norm]
      have hdiff : x - y = ((1 - δ) * (D' / Real.sqrt 2)) • (e i₀ - e i₁) + (2 : ℝ) • fperp := by
        dsimp only [x, y]; module
      have horth : inner ℝ (((1 - δ) * (D' / Real.sqrt 2)) • (e i₀ - e i₁)) ((2 : ℝ) • fperp) =
          0 := by
        rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, real_inner_comm,
          hfperp_orth, real_inner_comm, hfperp_orth]; ring
      have hsq : ‖x - y‖ ^ 2 = ((1 - δ) * D) ^ 2 := by
        rw [hdiff, @norm_add_sq_real (Link k), horth, mul_zero, add_zero, norm_smul, norm_smul,
          Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hδ_lt.le) (by positivity)),
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have he01 : ‖e i₀ - e i₁‖ ^ 2 = 2 := by
          rw [@norm_sub_sq_real (Link k), ← real_inner_self_eq_norm_sq,
            ← real_inner_self_eq_norm_sq, he_inner, he_inner, he_inner]
          simp only [↓reduceIte, hi₀₁]; ring
        have h1 : ((1 - δ) * (D' / Real.sqrt 2) * ‖e i₀ - e i₁‖) ^ 2 = (1 - δ) ^ 2 * D' ^ 2 := by
          rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num), he01]; ring
        rw [h1]
        by_cases heq : m - 1 = k
        · have hlt : ¬ m - 1 < k := by omega
          have hfp0 : fperp = 0 := dif_neg hlt; have hD'eq : D' = D := if_pos heq
          rw [hfp0, norm_zero, hD'eq]; ring
        · have hlt : m - 1 < k := by omega
          have hltD : D' < D := by dsimp only [D']; rw [if_neg heq]; linarith only [hs_lt]
          have hfp_sq : (2 * ‖fperp‖) ^ 2 = (1 - δ) ^ 2 * (D ^ 2 - D' ^ 2) := by
            dsimp only [fperp]; rw [dif_pos hlt, norm_smul,
              Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hδ_lt.le) hη_pos.le),
              PiLp.norm_single, norm_one, mul_one]
            dsimp only [η]; rw [if_neg heq]
            have : (2 * ((1 - δ) * (Real.sqrt (D ^ 2 - D' ^ 2) / 2))) ^ 2 =
                (1 - δ) ^ 2 * Real.sqrt (D ^ 2 - D' ^ 2) ^ 2 := by ring
            rw [this, Real.sq_sqrt (by nlinarith only [hltD, hD'_pos, hD_pos])]
          rw [hfp_sq]; ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq,
        Real.sqrt_sq (mul_nonneg (sub_nonneg.mpr hδ_lt.le) hD_pos.le)]
    refine ⟨x, hx_mem, y, hy_mem, ?_⟩
    rw [hdist_xy]
    have hδD : δ * D ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (ε / (2 * D))) hD_pos.le
      have hs : ε / (2 * D) * D = ε / 2 := by field_simp [hD_pos.ne']
      linarith only [this, hs]
    linarith only [hδD, hε]
  have hu_mem : ∀ i : Fin m, u i ∈ dom := by
    intro i; refine ⟨fun j => ?_, ?_⟩
    · simp only [αcoord, u, real_inner_smul_left, he_inner]
      have hmul : (Real.sqrt 2 / D') * (s / Real.sqrt 2 *
          ((if i = j then (1 : ℝ) else 0) - 1 / (m : ℝ))) =
          (s / D') * ((if i = j then (1 : ℝ) else 0) - 1 / (m : ℝ)) := by
        field_simp [hD'_pos.ne', hsqrt2_pos.ne']
      rw [hmul]; have hrat : s / D' < 1 := (div_lt_one hD'_pos).mpr hs_lt_D'
      have hrat_pos : 0 < s / D' := div_pos hs_pos hD'_pos
      split_ifs
      · have : 1 / (m : ℝ) + s / D' * (1 - 1 / (m : ℝ)) =
            (1 - s / D') / (m : ℝ) + s / D' := by field_simp [hm_pos.ne']; ring
        rw [this]; positivity
      · have : 1 / (m : ℝ) + s / D' * (0 - 1 / (m : ℝ)) = (1 - s / D') / (m : ℝ) := by ring
        rw [this]; exact div_pos (sub_pos.mpr hrat) hm_pos
    · have hu_proj : projH (u i) = u i := by
        simp only [projH, u, real_inner_smul_left, he_inner, mul_smul, ← Finset.smul_sum]
        congr 1
        simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, he_sum, smul_zero,
          sub_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hu_proj, sub_self, norm_zero]; exact hη_pos
  let Ω : AdmissibleLink k :=
    { carrier := dom, nonempty := ⟨0, h0_mem⟩, isOpen := hdom_open, convex := hdom_conv
      diam_lt_pi := fun x hx y hy => lt_of_le_of_lt (hdom_diam x hx y hy) hD_lt }
  have hcr_ge : R ≤ circumradius Ω.carrier := by
    obtain ⟨_, _, c, hc⟩ := aux32 Ω.nonempty hD_pos.le hdom_diam
    have hsum_sq : (m : ℝ) * R ^ 2 ≤ ∑ i : Fin m, dist (u i) c ^ 2 := by
      have hexp : ∑ i : Fin m, ‖u i - c‖ ^ 2 = (∑ i : Fin m, ‖u i‖ ^ 2) + (m : ℝ) * ‖c‖ ^ 2 := by
        have hterm : ∀ i : Fin m, ‖u i - c‖ ^ 2 = ‖u i‖ ^ 2 - 2 * inner ℝ (u i) c + ‖c‖ ^ 2 :=
          fun i => by rw [@norm_sub_sq_real (Link k)]
        have hu_sum : ∑ i : Fin m, u i = 0 := by simp [u, ← Finset.smul_sum, he_sum]
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← sum_inner, hu_sum, inner_zero_left, mul_zero, sub_zero, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
      have hrad_sum : ∑ i : Fin m, ‖u i‖ ^ 2 = (m : ℝ) * R ^ 2 := by
        have : ∀ i : Fin m, ‖u i‖ ^ 2 = R ^ 2 := fun i => by
          rw [← dist_zero_left, hu_rad i]
        simp [this]
      simp only [dist_eq_norm]; rw [hexp, hrad_sum]; nlinarith only [hm_pos, sq_nonneg ‖c‖]
    have hle_sum : ∑ i : Fin m, dist (u i) c ^ 2 ≤ (m : ℝ) * circumradius Ω.carrier ^ 2 := by
      calc ∑ i : Fin m, dist (u i) c ^ 2
          ≤ ∑ _i : Fin m, circumradius Ω.carrier ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hc (u i) (hu_mem i)) 2
        _ = (m : ℝ) * circumradius Ω.carrier ^ 2 := by simp
    have hsq : R ^ 2 ≤ circumradius Ω.carrier ^ 2 :=
      le_of_mul_le_mul_left (le_trans hsum_sq hle_sum) hm_pos
    have hcr_nn : 0 ≤ circumradius Ω.carrier :=
      (aux32 Ω.nonempty hD_pos.le hdom_diam).1
    have hR_pos : 0 < R := lt_trans (half_pos Real.pi_pos) hR_gt
    nlinarith only [hsq, hcr_nn, hR_pos]
  have hcos_half_pos : 0 < Real.cos (s / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hs_pos, Real.pi_pos], by linarith only [hs_pi]⟩
  have hcosR_neg : Real.cos R < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hR_gt (by linarith only [hR_lt_pi, Real.pi_pos])
  have hconst_neg : (Real.cos (s / 2)) ^ (m - 1) * Real.cos R < 0 :=
    mul_neg_of_pos_of_neg (pow_pos hcos_half_pos _) hcosR_neg
  let Δ : Set (Fin m → ℝ) := {α | (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1}
  let Φ : (Fin m → ℝ) → Link k := fun α => ∑ i : Fin m, α i • u i
  let P : Set (Link k) := Φ '' Δ
  obtain ⟨_, _, _, _, hP_ne, hP_compact, hP_conv, hu_P⟩ :=
    aux10 (by omega : 1 ≤ m) u
  have hP_diam : ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ s := by
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩; rw [dist_eq_norm]
    have hrew : Φ α - Φ β = (s / Real.sqrt 2) • ∑ i : Fin m, (α i - β i) • e i := by
      dsimp only [Φ, u]; rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← sub_smul, smul_comm]
    have hγ0 : ∑ i : Fin m, (α i - β i) = 0 := by rw [Finset.sum_sub_distrib, hα.2, hβ.2, sub_self]
    have hsq : ‖Φ α - Φ β‖ ^ 2 ≤ s ^ 2 := by
      rw [hrew, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt (by norm_num), he_comb_sq _ hγ0]
      have hs1 : ∑ i : Fin m, α i ^ 2 ≤ 1 := by
        calc ∑ i, α i ^ 2 ≤ ∑ i, α i * 1 := Finset.sum_le_sum fun i _ => by
              have hle : α i ≤ 1 := hα.2 ▸ Finset.single_le_sum (fun j _ => hα.1 j)
                (Finset.mem_univ i)
              nlinarith only [hα.1 i, hle]
          _ = 1 := by simp [hα.2]
      have hs2 : ∑ i : Fin m, β i ^ 2 ≤ 1 := by
        calc ∑ i, β i ^ 2 ≤ ∑ i, β i * 1 := Finset.sum_le_sum fun i _ => by
              have hle : β i ≤ 1 := hβ.2 ▸ Finset.single_le_sum (fun j _ => hβ.1 j)
                (Finset.mem_univ i)
              nlinarith only [hβ.1 i, hle]
          _ = 1 := by simp [hβ.2]
      have hcr : 0 ≤ ∑ i : Fin m, α i * β i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hα.1 i) (hβ.1 i)
      have hexp : ∑ i : Fin m, (α i - β i) ^ 2 =
          (∑ i, α i ^ 2) + (∑ i, β i ^ 2) - 2 * ∑ i, α i * β i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hle2 : ∑ i : Fin m, (α i - β i) ^ 2 ≤ 2 := by linarith only [hexp, hs1, hs2, hcr]
      nlinarith only [hle2, sq_nonneg s]
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hs_pos.le]; exact Real.sqrt_le_sqrt hsq
  let Savg : Link k → ℝ := fun v => (1 / (m : ℝ)) * ∑ i : Fin m, Real.cos (dist v (u i))
  have hSavg_step : ∀ x ∈ P, ∀ y ∈ P, ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ M : ℝ,
      M ≤ 0 → M ≤ Savg x → M ≤ Savg y →
      M / Real.cos (s / 2) ≤ Savg ((1 - lam) • x + lam • y) := by
    intro x hx y hy lam hlam M hM_np hMx hMy
    by_cases hxy : x = y
    · subst hxy
      have hcomb : (1 - lam) • x + lam • x = x := by rw [← add_smul]; simp
      rw [hcomb]; have hc_le : Real.cos (s / 2) ≤ 1 := Real.cos_le_one _
      have : M / Real.cos (s / 2) ≤ M := by
        rw [div_le_iff₀ hcos_half_pos]; nlinarith only [hM_np, hc_le]
      exact le_trans this hMx
    let L : ℝ := dist x y; have hL_pos : 0 < L := dist_pos.mpr hxy
    have hL_le_s : L ≤ s := hP_diam x hx y hy
    have hL_pi : L < Real.pi := lt_of_le_of_lt hL_le_s hs_pi
    have hsinL : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hL_pos hL_pi
    have ha_nn : 0 ≤ Real.sin ((1 - lam) * L) / Real.sin L :=
      div_nonneg (Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg (sub_nonneg.mpr hlam.2) hL_pos.le,
        by nlinarith only [hlam.1, hL_pi, hL_pos]⟩) hsinL.le
    have hb_nn : 0 ≤ Real.sin (lam * L) / Real.sin L :=
      div_nonneg (Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg hlam.1 hL_pos.le,
        by nlinarith only [hlam.2, hL_pi, hL_pos]⟩) hsinL.le
    have hsum_cos : (Real.sin ((1 - lam) * L) / Real.sin L) * Savg x +
        (Real.sin (lam * L) / Real.sin L) * Savg y ≤ Savg ((1 - lam) • x + lam • y) := by
      have hpt : ∀ i : Fin m, (Real.sin ((1 - lam) * L) / Real.sin L) * Real.cos (dist x (u i)) +
          (Real.sin (lam * L) / Real.sin L) * Real.cos (dist y (u i)) ≤
          Real.cos (dist ((1 - lam) • x + lam • y) (u i)) := by
        intro i
        have hc := aux29 hL_pos hL_pi
          (le_trans (hP_diam x hx (u i) (hu_P i)) hs_pi.le)
          (le_trans (hP_diam y hy (u i) (hu_P i)) hs_pi.le) hlam
        have hrew : (Real.sin ((1 - lam) * L) * Real.cos (dist x (u i)) +
            Real.sin (lam * L) * Real.cos (dist y (u i))) / Real.sin L =
            (Real.sin ((1 - lam) * L) / Real.sin L) * Real.cos (dist x (u i)) +
            (Real.sin (lam * L) / Real.sin L) * Real.cos (dist y (u i)) := by ring
        exact hrew ▸ hc
      have hfs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hfs; dsimp only [Savg]
      have hmul := mul_le_mul_of_nonneg_left hfs (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
      linarith only [hmul]
    have hab_le : Real.sin ((1 - lam) * L) / Real.sin L + Real.sin (lam * L) / Real.sin L ≤
        1 / Real.cos (s / 2) := by
      have hnum : Real.sin ((1 - lam) * L) + Real.sin (lam * L) =
          2 * Real.sin (L / 2) * Real.cos ((1 / 2 - lam) * L) := by
        have h1 : (1 - lam) * L = L / 2 + (1 / 2 - lam) * L := by ring
        have h2 : lam * L = L / 2 - (1 / 2 - lam) * L := by ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
      have hden : Real.sin L = 2 * Real.sin (L / 2) * Real.cos (L / 2) := by
        have : L = 2 * (L / 2) := by ring
        conv_lhs => rw [this, Real.sin_two_mul]
      have hsin_half : 0 < Real.sin (L / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (half_pos hL_pos) (by linarith only [hL_pi, Real.pi_pos])
      have hcos_L : Real.cos (s / 2) ≤ Real.cos (L / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (half_pos hL_pos).le
          (by linarith only [hs_pi, Real.pi_pos]) (by linarith only [hL_le_s])
      calc Real.sin ((1 - lam) * L) / Real.sin L + Real.sin (lam * L) / Real.sin L
          = Real.cos ((1 / 2 - lam) * L) / Real.cos (L / 2) := by
              rw [← add_div, hnum, hden]
              field_simp [hsin_half.ne', (lt_of_lt_of_le hcos_half_pos hcos_L).ne']
        _ ≤ 1 / Real.cos (L / 2) :=
              div_le_div_of_nonneg_right (Real.cos_le_one _)
                (lt_of_lt_of_le hcos_half_pos hcos_L).le
        _ ≤ 1 / Real.cos (s / 2) := one_div_le_one_div_of_le hcos_half_pos hcos_L
    calc M / Real.cos (s / 2)
        = (1 / Real.cos (s / 2)) * M := by ring
      _ ≤ (Real.sin ((1 - lam) * L) / Real.sin L + Real.sin (lam * L) / Real.sin L) * M :=
          mul_le_mul_of_nonpos_right hab_le hM_np
      _ ≤ (Real.sin ((1 - lam) * L) / Real.sin L) * Savg x +
          (Real.sin (lam * L) / Real.sin L) * Savg y := by
          rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hMx ha_nn)
            (mul_le_mul_of_nonneg_left hMy hb_nn)
      _ ≤ Savg ((1 - lam) • x + lam • y) := hsum_cos
  have hSavg_P : ∀ q ∈ P, Savg q ≤ (Real.cos (s / 2)) ^ (m - 1) * Real.cos R := by
    rintro _ ⟨α, hα, rfl⟩; have hfin_ne : NeZero m := ⟨by omega⟩
    let qrot : ℕ → Link k := fun r =>
      let rf : Fin m := ⟨r % m, Nat.mod_lt r (by omega)⟩
      ∑ i : Fin m, α (i - rf) • u i
    have hqrot_P : ∀ r : ℕ, qrot r ∈ P := fun r => by
      let rf : Fin m := ⟨r % m, Nat.mod_lt r (by omega)⟩
      exact ⟨fun i => α (i - rf), ⟨fun i => hα.1 _,
        (Equiv.subRight rf).sum_comp α |>.trans hα.2⟩, rfl⟩
    have hqrot_Savg : ∀ r : ℕ, Savg (qrot r) = Savg (Φ α) := fun r => by
      let rf : Fin m := ⟨r % m, Nat.mod_lt r (by omega)⟩
      have hdist_eq : ∀ i : Fin m, dist (qrot r) (u (i + rf)) = dist (Φ α) (u i) := fun i => by
        rw [dist_eq_norm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (qrot r - u (i + rf))),
          ← Real.sqrt_sq (norm_nonneg (Φ α - u i))]
        congr 1
        have hvec : ∀ (β : Fin m → ℝ) (idx : Fin m),
            (∑ j : Fin m, β j • u j) - u idx =
              (s / Real.sqrt 2) • ∑ j : Fin m, (β j - if j = idx then 1 else 0) • e j := by
          intro β idx
          have h1 : u idx = ∑ j : Fin m, (if j = idx then (1 : ℝ) else 0) • u j := by simp
          conv_lhs => rw [h1]
          rw [← Finset.sum_sub_distrib, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [u]; rw [← sub_smul, smul_comm]
        rw [hvec (fun j => α (j - rf)) (i + rf), hvec α i, norm_smul, norm_smul, mul_pow, mul_pow,
          he_comb_sq _ (by
            rw [Finset.sum_sub_distrib]
            have hs : (∑ x, α (x - rf)) = ∑ x, α x := Equiv.sum_comp (Equiv.subRight rf) α
            rw [hs, hα.2]; simp),
          he_comb_sq _ (by simp [Finset.sum_sub_distrib, hα.2])]
        congr 1
        exact (Equiv.sum_comp (Equiv.addRight rf)
          (fun j => (α (j - rf) - if j = i + rf then (1 : ℝ) else 0) ^ 2)).symm.trans
          (Finset.sum_congr rfl fun j _ => by simp)
      dsimp only [Savg]; congr 1
      exact (Equiv.sum_comp (Equiv.addRight rf)
        (fun j => Real.cos (dist (qrot r) (u j)))).symm.trans
        (Finset.sum_congr rfl fun i _ => congr_arg Real.cos (hdist_eq i))
    let bav : ℕ → Link k := fun j => (1 / ((j : ℝ) + 1)) • ∑ r ∈ Finset.range (j + 1), qrot r
    have hbav_rec : ∀ j : ℕ, bav (j + 1) = (1 - 1 / (((j + 1 : ℕ) : ℝ) + 1)) • bav j +
        (1 / (((j + 1 : ℕ) : ℝ) + 1)) • qrot (j + 1) := fun j => by
      dsimp only [bav]; rw [Finset.sum_range_succ, smul_add, smul_smul]; congr 2
      push_cast; field_simp [(show (j : ℝ) + 1 ≠ 0 by positivity),
        (show (j : ℝ) + 1 + 1 ≠ 0 by positivity)]; ring
    have hbav_P : ∀ j : ℕ, bav j ∈ P := fun j => by
      induction j with
      | zero => simpa [bav] using hqrot_P 0
      | succ j ih =>
        rw [hbav_rec j]
        have hl1 : 1 / (((j + 1 : ℕ) : ℝ) + 1) ≤ 1 :=
          div_le_self zero_le_one (by linarith only [Nat.cast_nonneg (α := ℝ) (j + 1)])
        exact hP_conv ih (hqrot_P (j + 1)) (sub_nonneg.mpr hl1) (by positivity) (by ring)
    have hbav_end : bav (m - 1) = 0 := by
      dsimp only [bav]
      rw [show m - 1 + 1 = m by omega, show (∑ r ∈ Finset.range m, qrot r) = 0 from ?_, smul_zero]
      simp only [qrot]; rw [Finset.sum_comm]
      have hinner : ∀ i : Fin m,
          ∑ r ∈ Finset.range m, α (i - ⟨r % m, Nat.mod_lt r (by omega)⟩) = 1 := fun i => by
        let fn : ℕ → ℝ := fun r => α (i - ⟨r % m, Nat.mod_lt r (by omega)⟩)
        exact (Fin.sum_univ_eq_sum_range fn m).symm.trans (by
          have hc : (∑ r : Fin m, fn r.1) = ∑ r : Fin m, α (i - r) :=
            Finset.sum_congr rfl fun r _ => by dsimp only [fn]; simp [Nat.mod_eq_of_lt r.2]
          let subL : Fin m ≃ Fin m := ⟨fun r => i - r, fun j => i - j,
            fun r => by simp, fun j => by simp⟩
          exact hc.trans ((subL.sum_comp α).trans hα.2))
      simp only [← Finset.sum_smul, hinner, one_smul, u, ← Finset.smul_sum, he_sum, smul_zero]
    have hS0 : Savg 0 = Real.cos R := by
      simp only [Savg, hu_rad, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne']
    let M₀ : ℝ := min 0 (Savg (Φ α)); have hM₀_np : M₀ ≤ 0 := min_le_left _ _
    have hind : ∀ j : ℕ, M₀ / (Real.cos (s / 2)) ^ j ≤ Savg (bav j) := by
      intro j
      induction j with
      | zero =>
        have hb0 : bav 0 = qrot 0 := by simp [bav]
        rw [pow_zero, div_one, hb0, hqrot_Savg 0]; exact min_le_right _ _
      | succ j ih =>
        rw [hbav_rec j, pow_succ, ← div_div]
        have hlam : 1 / (((j + 1 : ℕ) : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, div_le_self zero_le_one (by norm_cast; omega)⟩
        have hMj_np : M₀ / (Real.cos (s / 2)) ^ j ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hM₀_np (pow_nonneg hcos_half_pos.le j)
        have hMj_le_M₀ : M₀ / (Real.cos (s / 2)) ^ j ≤ Savg (qrot (j + 1)) := by
          rw [hqrot_Savg (j + 1)]; refine le_trans ?_ (min_le_right 0 (Savg (Φ α)))
          rw [div_le_iff₀ (pow_pos hcos_half_pos j)]
          have hpow1 : (Real.cos (s / 2)) ^ j ≤ 1 :=
            pow_le_one₀ hcos_half_pos.le (Real.cos_le_one _)
          nlinarith only [hM₀_np, hpow1]
        exact hSavg_step (bav j) (hbav_P j) (qrot (j + 1)) (hqrot_P (j + 1)) _ hlam
          (M₀ / (Real.cos (s / 2)) ^ j) hMj_np ih hMj_le_M₀
    have hend := hind (m - 1)
    rw [hbav_end, hS0, div_le_iff₀ (pow_pos hcos_half_pos (m - 1)), mul_comm (Real.cos R)] at hend
    have hM₀_neg : M₀ < 0 := lt_of_le_of_lt hend hconst_neg
    have hM₀_eq : M₀ = Savg (Φ α) := min_eq_right_of_lt (by
      by_contra hge; exact hM₀_neg.not_ge (le_min le_rfl (not_lt.mp hge)))
    exact hM₀_eq ▸ hend
  refine ⟨Ω, u, hdom_diam, hdom_tight, h0_mem, hu_mem, hu_dist, hu_rad, hR_gt,
    lt_of_lt_of_le hR_gt hcr_ge, hconst_neg, fun v hv => ?_⟩
  obtain ⟨q, hqP, hqp⟩ := aux30 hP_ne hP_compact hP_conv v
  refine le_trans ?_ (hSavg_P q hqP)
  dsimp only [Savg]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  have hle_d : dist q (u i) ≤ dist v (u i) := by
    have hp := hqp (u i) (hu_P i)
    nlinarith only [hp, sq_nonneg (dist v q), dist_nonneg (x := q) (y := u i),
      dist_nonneg (x := v) (y := u i)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi dist_nonneg (Ω.diam_lt_pi v hv (u i) (hu_mem i)).le hle_d

/-! ### Section 3: Punctured Euclidean `CAT(0)` Cones and Universe-Polymorphic Disproof -/

private lemma euc_rad_nn {k : ℕ} (z₁ z₂ : ℝ × Link k)
    (hr₁ : 0 ≤ z₁.1) (hr₂ : 0 ≤ z₂.1) :
    (z₁.1 - z₂.1) ^ 2 ≤ z₁.1 ^ 2 + z₂.1 ^ 2 - 2 * z₁.1 * z₂.1 * Real.cos (dist z₁.2 z₂.2) := by
  have hc : Real.cos (dist z₁.2 z₂.2) ≤ 1 := Real.cos_le_one _
  have hmul : 0 ≤ 2 * z₁.1 * z₂.1 * (1 - Real.cos (dist z₁.2 z₂.2)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hc)
  linarith only [hmul]

private lemma aux41 {k : ℕ} {Ω : AdmissibleLink k} (z₁ z₂ : EucCone Ω) :
    ∃ γ : ℝ → EucCone Ω, γ 0 = z₁ ∧ γ 1 = z₂ ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        eucConeDistFormula (γ s).toProd (γ t).toProd =
          |s - t| * eucConeDistFormula z₁.toProd z₂.toProd) ∧
      (∀ z : EucCone Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        eucConeDistFormula z.toProd (γ t).toProd ^ 2 ≤
          (1 - t) * eucConeDistFormula z.toProd z₁.toProd ^ 2 +
          t * eucConeDistFormula z.toProd z₂.toProd ^ 2 -
          t * (1 - t) * eucConeDistFormula z₁.toProd z₂.toProd ^ 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ lam ∈ Set.Icc (0 : ℝ) 1,
        (γ t).dir = (1 - lam) • z₁.dir + lam • z₂.dir ∧
        (γ t).rad ≤ (1 - t) * z₁.rad + t * z₂.rad ∧
        ∀ u : Link k, dist z₁.dir u ≤ Real.pi → dist z₂.dir u ≤ Real.pi →
          (1 - t) * z₁.rad * Real.cos (dist z₁.dir u) + t * z₂.rad * Real.cos (dist z₂.dir u) ≤
            (γ t).rad * Real.cos (dist (γ t).dir u)) := by
  have hsq_eq : ∀ a b : EucCone Ω, eucConeDistFormula a.toProd b.toProd ^ 2 =
      a.rad ^ 2 + b.rad ^ 2 - 2 * a.rad * b.rad * Real.cos (dist a.dir b.dir) := fun a b =>
    Real.sq_sqrt (le_trans (sq_nonneg _)
      (euc_rad_nn a.toProd b.toProd a.rad_pos.le b.rad_pos.le))
  by_cases hv : z₁.dir = z₂.dir
  · let γ : ℝ → EucCone Ω := fun t =>
      if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        { rad := (1 - t) * z₁.rad + t * z₂.rad, dir := z₁.dir
          rad_pos := by
            rcases eq_or_lt_of_le ht.1 with rfl | htp
            · simpa using z₁.rad_pos
            · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) z₁.rad_pos.le)
                (mul_pos htp z₂.rad_pos)
          dir_mem := z₁.dir_mem }
      else z₁
    have hγ0 : γ 0 = z₁ := by
      have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      simp only [γ, dif_pos h0]; cases z₁; simp
    have hγ1 : γ 1 = z₂ := by
      have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      simp only [γ, dif_pos h1]; cases z₁; cases z₂; simp_all
    have hd12 : eucConeDistFormula z₁.toProd z₂.toProd = |z₁.rad - z₂.rad| := by
      unfold eucConeDistFormula EucCone.toProd; simp only [hv, dist_self, Real.cos_zero]
      rw [show z₁.rad ^ 2 + z₂.rad ^ 2 - 2 * z₁.rad * z₂.rad * 1 = (z₁.rad - z₂.rad) ^ 2 by ring,
        Real.sqrt_sq_eq_abs]
    refine ⟨γ, hγ0, hγ1, fun s hs t ht => ?_, fun z t ht => ?_, fun t ht => ?_⟩
    · rw [hd12]
      unfold eucConeDistFormula EucCone.toProd
      simp only [γ, dif_pos hs, dif_pos ht, dist_self, Real.cos_zero]
      have : ((1 - s) * z₁.rad + s * z₂.rad) ^ 2 + ((1 - t) * z₁.rad + t * z₂.rad) ^ 2 -
          2 * ((1 - s) * z₁.rad + s * z₂.rad) * ((1 - t) * z₁.rad + t * z₂.rad) * 1 =
          ((s - t) * (z₂.rad - z₁.rad)) ^ 2 := by ring
      rw [this, Real.sqrt_sq_eq_abs, abs_mul, abs_sub_comm z₂.rad z₁.rad]
    · rw [hsq_eq, hsq_eq, hsq_eq, hsq_eq]
      simp only [γ, dif_pos ht, ← hv]
      linarith only [show z.rad ^ 2 + ((1 - t) * z₁.rad + t * z₂.rad) ^ 2 -
          2 * z.rad * ((1 - t) * z₁.rad + t * z₂.rad) * Real.cos (dist z.dir z₁.dir) =
          (1 - t) * (z.rad ^ 2 + z₁.rad ^ 2 - 2 * z.rad * z₁.rad * Real.cos (dist z.dir z₁.dir)) +
          t * (z.rad ^ 2 + z₂.rad ^ 2 - 2 * z.rad * z₂.rad * Real.cos (dist z.dir z₁.dir)) -
          t * (1 - t) * (z₁.rad ^ 2 + z₂.rad ^ 2 - 2 * z₁.rad * z₂.rad * Real.cos (dist z₁.dir
            z₁.dir))
          by rw [dist_self, Real.cos_zero]; ring]
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ, ht.1, ht.2], by simp [γ, ht.1, ht.2],
        fun u _ _ => by simp only [γ, dif_pos ht, ← hv]; linarith only []⟩
  let L : ℝ := dist z₁.dir z₂.dir; have hL_pos : 0 < L := dist_pos.mpr hv
  have hL_pi : L < Real.pi := Ω.diam_lt_pi z₁.dir z₁.dir_mem z₂.dir z₂.dir_mem
  have hsinL : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hL_pos hL_pi
  let X₁ : ℝ → ℝ := fun t => (1 - t) * z₁.rad + t * z₂.rad * Real.cos L
  let X₂ : ℝ → ℝ := fun t => t * z₂.rad * Real.sin L
  let rfn : ℝ → ℝ := fun t => Real.sqrt (X₁ t ^ 2 + X₂ t ^ 2)
  have hr_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < rfn t := by
    intro t ht; refine Real.sqrt_pos.mpr ?_; rcases eq_or_lt_of_le ht.1 with rfl | htp
    · have h0 : X₁ 0 = z₁.rad := by simp [X₁]
      nlinarith only [sq_pos_of_pos z₁.rad_pos, h0, sq_nonneg (X₂ 0)]
    · have h2 : 0 < X₂ t := mul_pos (mul_pos htp z₂.rad_pos) hsinL
      nlinarith only [sq_pos_of_pos h2, sq_nonneg (X₁ t)]
  have hr_sq : ∀ t : ℝ, rfn t ^ 2 = X₁ t ^ 2 + X₂ t ^ 2 := fun t => Real.sq_sqrt (by positivity)
  have hrat_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, X₁ t / rfn t ∈ Set.Icc (-1 : ℝ) 1 := by
    intro t ht; have hp := hr_pos t ht; refine abs_le.mp ?_
    rw [abs_div, abs_of_pos hp, div_le_one hp]
    have : |X₁ t| ^ 2 ≤ rfn t ^ 2 := by rw [sq_abs, hr_sq]; nlinarith only [sq_nonneg (X₂ t)]
    nlinarith only [this, abs_nonneg (X₁ t), hp]
  let sfn : ℝ → ℝ := fun t => Real.arccos (X₁ t / rfn t)
  have hcos_s : ∀ t ∈ Set.Icc (0 : ℝ) 1, rfn t * Real.cos (sfn t) = X₁ t := fun t ht => by
    rw [Real.cos_arccos (hrat_mem t ht).1 (hrat_mem t ht).2, mul_div_cancel₀ _ (hr_pos t ht).ne']
  have hsin_s : ∀ t ∈ Set.Icc (0 : ℝ) 1, rfn t * Real.sin (sfn t) = X₂ t := by
    intro t ht; have hp := hr_pos t ht
    have hX₂_nn : 0 ≤ X₂ t := mul_nonneg (mul_nonneg ht.1 z₂.rad_pos.le) hsinL.le
    dsimp only [sfn]; rw [Real.sin_arccos]
    have : 1 - (X₁ t / rfn t) ^ 2 = (X₂ t / rfn t) ^ 2 := by
      field_simp [hp.ne']; linarith only [hr_sq t]
    rw [this, Real.sqrt_sq (div_nonneg hX₂_nn hp.le), mul_div_cancel₀ _ hp.ne']
  have hsin_sub : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      rfn t * Real.sin (L - sfn t) = (1 - t) * z₁.rad * Real.sin L := by
    intro t ht; rw [Real.sin_sub]
    calc rfn t * (Real.sin L * Real.cos (sfn t) - Real.cos L * Real.sin (sfn t))
        = Real.sin L * (rfn t * Real.cos (sfn t)) - Real.cos L * (rfn t * Real.sin (sfn t)) := by
            ring
      _ = Real.sin L * X₁ t - Real.cos L * X₂ t := by rw [hcos_s t ht, hsin_s t ht]
      _ = (1 - t) * z₁.rad * Real.sin L := by dsimp only [X₁, X₂]; ring
  have hs_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, sfn t ∈ Set.Icc (0 : ℝ) L := by
    intro t ht; refine ⟨Real.arccos_nonneg _, ?_⟩; rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · have hr1 : rfn 1 = z₂.rad := by
        dsimp only [rfn, X₁, X₂]
        have : ((1 - 1) * z₁.rad + 1 * z₂.rad * Real.cos L) ^ 2 +
            (1 * z₂.rad * Real.sin L) ^ 2 = z₂.rad ^ 2 := by
          linear_combination z₂.rad ^ 2 * Real.cos_sq_add_sin_sq L
        rw [this, Real.sqrt_sq z₂.rad_pos.le]
      dsimp only [sfn]; rw [hr1]
      have : X₁ 1 / z₂.rad = Real.cos L := by dsimp only [X₁]; field_simp [z₂.rad_pos.ne']; ring
      rw [this, Real.arccos_cos hL_pos.le hL_pi.le]
    · have hpos : 0 < Real.sin (L - sfn t) := by
        have : 0 < rfn t * Real.sin (L - sfn t) := by
          rw [hsin_sub t ht]; exact mul_pos (mul_pos (sub_pos.mpr ht1) z₁.rad_pos) hsinL
        exact pos_of_mul_pos_right this (hr_pos t ht).le
      by_contra hgt
      have hle0 : L - sfn t ≤ 0 := by linarith only [not_le.mp hgt]
      have hs_le_pi : sfn t ≤ Real.pi := Real.arccos_le_pi _
      have hnp : Real.sin (L - sfn t) ≤ 0 := by
        have := Real.sin_nonneg_of_mem_Icc (x := -(L - sfn t))
          ⟨by linarith only [hle0], by linarith only [hL_pos, hs_le_pi]⟩
        rw [Real.sin_neg] at this; linarith only [this]
      linarith only [hpos, hnp]
  let vfn : ℝ → Link k := fun t => (1 - sfn t / L) • z₁.dir + (sfn t / L) • z₂.dir
  let γ : ℝ → EucCone Ω := fun t =>
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      { rad := rfn t, dir := vfn t, rad_pos := hr_pos t ht
        dir_mem := Ω.convex z₁.dir_mem z₂.dir_mem
          (sub_nonneg.mpr ((div_le_one hL_pos).mpr (hs_mem t ht).2))
          (div_nonneg (hs_mem t ht).1 hL_pos.le) (by ring) }
    else z₁
  have hγ0 : γ 0 = z₁ := by
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hr0 : rfn 0 = z₁.rad := by dsimp only [rfn, X₁, X₂]; simp [Real.sqrt_sq z₁.rad_pos.le]
    have hs0 : sfn 0 = 0 := by
      dsimp only [sfn]; rw [hr0]; have : X₁ 0 / z₁.rad = 1 := by simp [X₁, z₁.rad_pos.ne']
      rw [this, Real.arccos_one]
    simp only [γ, dif_pos h0]; cases z₁; simp [vfn, hr0, hs0]
  have hγ1 : γ 1 = z₂ := by
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hr1 : rfn 1 = z₂.rad := by
      dsimp only [rfn, X₁, X₂]
      have : ((1 - 1) * z₁.rad + 1 * z₂.rad * Real.cos L) ^ 2 +
          (1 * z₂.rad * Real.sin L) ^ 2 = z₂.rad ^ 2 := by
        linear_combination z₂.rad ^ 2 * Real.cos_sq_add_sin_sq L
      rw [this, Real.sqrt_sq z₂.rad_pos.le]
    have hs1 : sfn 1 = L := by
      dsimp only [sfn]; rw [hr1]
      have : X₁ 1 / z₂.rad = Real.cos L := by dsimp only [X₁]; field_simp [z₂.rad_pos.ne']; ring
      rw [this, Real.arccos_cos hL_pos.le hL_pi.le]
    simp only [γ, dif_pos h1, vfn, hr1, hs1, div_self hL_pos.ne', sub_self, zero_smul, one_smul,
      zero_add]
  have hcos_gen : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : Link k,
      dist z₁.dir u ≤ Real.pi → dist z₂.dir u ≤ Real.pi →
      (1 - t) * z₁.rad * Real.cos (dist z₁.dir u) + t * z₂.rad * Real.cos (dist z₂.dir u) ≤
        rfn t * Real.cos (dist (vfn t) u) := fun t ht u hu1 hu2 => by
    have hlam : sfn t / L ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (hs_mem t ht).1 hL_pos.le, (div_le_one hL_pos).mpr (hs_mem t ht).2⟩
    have hcg := aux29 hL_pos hL_pi hu1 hu2 hlam
    rw [show dist z₁.dir z₂.dir = L from rfl,
      show (1 - sfn t / L) * L = L - sfn t by field_simp [hL_pos.ne'],
      div_mul_cancel₀ _ hL_pos.ne'] at hcg
    have hm := mul_le_mul_of_nonneg_left hcg (hr_pos t ht).le
    have hl : rfn t * ((Real.sin (L - sfn t) * Real.cos (dist z₁.dir u) +
        Real.sin (sfn t) * Real.cos (dist z₂.dir u)) / Real.sin L) =
        (1 - t) * z₁.rad * Real.cos (dist z₁.dir u) + t * z₂.rad * Real.cos (dist z₂.dir u) := by
      rw [← mul_div_assoc, show rfn t * (Real.sin (L - sfn t) * Real.cos (dist z₁.dir u) +
          Real.sin (sfn t) * Real.cos (dist z₂.dir u)) =
        (rfn t * Real.sin (L - sfn t)) * Real.cos (dist z₁.dir u) +
        (rfn t * Real.sin (sfn t)) * Real.cos (dist z₂.dir u) by ring, hsin_sub t ht, hsin_s t ht]
      dsimp only [X₂]; field_simp [hsinL.ne']
    linarith only [hm, hl]
  refine ⟨γ, hγ0, hγ1, fun s hs t ht => ?_, fun z t ht => ?_, fun t ht => ?_⟩
  · have hvd : dist (vfn s) (vfn t) = |sfn s - sfn t| := by
      rw [dist_eq_norm]
      have : vfn s - vfn t = ((sfn s - sfn t) / L) • (z₂.dir - z₁.dir) := by
        dsimp only [vfn]; module
      rw [this, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hL_pos, ← dist_eq_norm,
        dist_comm z₂.dir, div_mul_cancel₀ _ hL_pos.ne']
    have hcos_diff : rfn s * rfn t * Real.cos (dist (vfn s) (vfn t)) =
        X₁ s * X₁ t + X₂ s * X₂ t := by
      rw [hvd, Real.cos_abs, Real.cos_sub]
      calc rfn s * rfn t * (Real.cos (sfn s) * Real.cos (sfn t) +
            Real.sin (sfn s) * Real.sin (sfn t))
          = (rfn s * Real.cos (sfn s)) * (rfn t * Real.cos (sfn t)) +
            (rfn s * Real.sin (sfn s)) * (rfn t * Real.sin (sfn t)) := by ring
        _ = X₁ s * X₁ t + X₂ s * X₂ t := by rw [hcos_s s hs, hcos_s t ht, hsin_s s hs, hsin_s t ht]
    have hrad_eq : rfn s ^ 2 + rfn t ^ 2 - 2 * rfn s * rfn t * Real.cos (dist (vfn s) (vfn t)) =
        (s - t) ^ 2 * (z₁.rad ^ 2 + z₂.rad ^ 2 - 2 * z₁.rad * z₂.rad * Real.cos L) := by
      have : 2 * rfn s * rfn t * Real.cos (dist (vfn s) (vfn t)) =
          2 * (rfn s * rfn t * Real.cos (dist (vfn s) (vfn t))) := by ring
      rw [hr_sq s, hr_sq t, this, hcos_diff]; dsimp only [X₁, X₂]
      linear_combination (s - t) ^ 2 * z₂.rad ^ 2 * Real.cos_sq_add_sin_sq L
    unfold eucConeDistFormula EucCone.toProd
    simp only [γ, dif_pos hs, dif_pos ht, hrad_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    rfl
  · have hcc := hcos_gen t ht z.dir (Ω.diam_lt_pi z₁.dir z₁.dir_mem z.dir z.dir_mem).le
      (Ω.diam_lt_pi z₂.dir z₂.dir_mem z.dir z.dir_mem).le
    rw [dist_comm z₁.dir, dist_comm z₂.dir, dist_comm (vfn t)] at hcc
    have hr_id : rfn t ^ 2 = (1 - t) * z₁.rad ^ 2 + t * z₂.rad ^ 2 -
        t * (1 - t) * (z₁.rad ^ 2 + z₂.rad ^ 2 - 2 * z₁.rad * z₂.rad * Real.cos L) := by
      rw [hr_sq t]; dsimp only [X₁, X₂]
      linear_combination t ^ 2 * z₂.rad ^ 2 * Real.cos_sq_add_sin_sq L
    rw [hsq_eq, hsq_eq, hsq_eq, hsq_eq]; simp only [γ, dif_pos ht]
    nlinarith only [hcc, hr_id, z.rad_pos]
  · refine ⟨sfn t / L, ⟨div_nonneg (hs_mem t ht).1 hL_pos.le,
        (div_le_one hL_pos).mpr (hs_mem t ht).2⟩, by simp [γ, ht.1, ht.2, vfn], ?_,
      fun u hu1 hu2 => by simpa only [γ, dif_pos ht] using hcos_gen t ht u hu1 hu2⟩
    simp only [γ, dif_pos ht]
    have hsq : rfn t ^ 2 ≤ ((1 - t) * z₁.rad + t * z₂.rad) ^ 2 := by
      have hid : ((1 - t) * z₁.rad + t * z₂.rad) ^ 2 - rfn t ^ 2 =
          2 * (1 - t) * t * z₁.rad * z₂.rad * (1 - Real.cos L) := by
        rw [hr_sq t]; dsimp only [X₁, X₂]
        linear_combination -(t ^ 2 * z₂.rad ^ 2 * Real.cos_sq_add_sin_sq L)
      have hnn : 0 ≤ 2 * (1 - t) * t * z₁.rad * z₂.rad * (1 - Real.cos L) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2)) ht.1)
          z₁.rad_pos.le |> fun h => mul_nonneg h z₂.rad_pos.le)
          (sub_nonneg.mpr (Real.cos_le_one L))
      linarith only [hid, hnn]
    have hrhs_nn : 0 ≤ (1 - t) * z₁.rad + t * z₂.rad :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) z₁.rad_pos.le) (mul_nonneg ht.1 z₂.rad_pos.le)
    nlinarith only [hsq, hr_pos t ht, hrhs_nn]

private lemma aux42 {k : ℕ} {Ω : AdmissibleLink k} (z : EucCone Ω) :
    eucConeDistFormula z.toProd z.toProd = 0 := by
  unfold eucConeDistFormula EucCone.toProd; simp only [dist_self, Real.cos_zero]
  rw [show z.rad ^ 2 + z.rad ^ 2 - 2 * z.rad * z.rad * 1 = 0 by ring, Real.sqrt_zero]

private lemma aux43 {k : ℕ} {Ω : AdmissibleLink k} (z₁ z₂ : EucCone Ω) :
    eucConeDistFormula z₁.toProd z₂.toProd = eucConeDistFormula z₂.toProd z₁.toProd := by
  unfold eucConeDistFormula EucCone.toProd; rw [dist_comm]; congr 1; ring

private lemma aux44 {k : ℕ} {Ω : AdmissibleLink k} {z₁ z₂ : EucCone Ω}
    (h : eucConeDistFormula z₁.toProd z₂.toProd = 0) : z₁ = z₂ := by
  have hnn := le_trans (sq_nonneg _)
    (euc_rad_nn z₁.toProd z₂.toProd z₁.rad_pos.le z₂.rad_pos.le)
  have h0 : z₁.rad ^ 2 + z₂.rad ^ 2 - 2 * z₁.rad * z₂.rad * Real.cos (dist z₁.dir z₂.dir) = 0 :=
    (Real.sqrt_eq_zero hnn).mp h
  have hrad_sq : (z₁.rad - z₂.rad) ^ 2 ≤ 0 := by
    have := euc_rad_nn z₁.toProd z₂.toProd z₁.rad_pos.le z₂.rad_pos.le
    unfold EucCone.toProd at this; linarith only [this, h0]
  have hrad : z₁.rad = z₂.rad := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hrad_sq (sq_nonneg _)))
  have hcos1 : Real.cos (dist z₁.dir z₂.dir) = 1 := by
    rw [hrad] at h0; have hp : 0 < z₂.rad ^ 2 := sq_pos_of_pos z₂.rad_pos; nlinarith only [h0, hp]
  have hdir_d : dist z₁.dir z₂.dir = 0 := by
    have hpi := (Ω.diam_lt_pi z₁.dir z₁.dir_mem z₂.dir z₂.dir_mem).le
    rw [← Real.arccos_cos dist_nonneg hpi, hcos1, Real.arccos_one]
  have hdir : z₁.dir = z₂.dir := dist_eq_zero.mp hdir_d
  cases z₁; cases z₂; simp_all

private lemma aux45 {k : ℕ} {Ω : AdmissibleLink k} (z₁ z₂ z₃ : EucCone Ω) :
    eucConeDistFormula z₁.toProd z₃.toProd ≤
      eucConeDistFormula z₁.toProd z₂.toProd + eucConeDistFormula z₂.toProd z₃.toProd := by
  let a : ℝ := eucConeDistFormula z₂.toProd z₁.toProd
  let b : ℝ := eucConeDistFormula z₂.toProd z₃.toProd
  let c : ℝ := eucConeDistFormula z₁.toProd z₃.toProd; have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _; have hc : 0 ≤ c := Real.sqrt_nonneg _
  rw [aux43 z₁ z₂]
  change c ≤ a + b
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := le_antisymm (by linarith only [hab, hb]) ha
    have hb0 : b = 0 := le_antisymm (by linarith only [hab, ha]) hb
    have h1 : z₂ = z₁ := aux44 ha0
    have h2 : z₂ = z₃ := aux44 hb0
    subst h1; subst h2; simp [c, aux42]; linarith only [ha, hb]
  have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
  obtain ⟨γ, _, _, _, hcat, _⟩ := aux41 z₁ z₃
  let t : ℝ := a / (a + b)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg ha hab_pos.le, (div_le_one hab_pos).mpr
    (by linarith only [hb])⟩
  have hineq := hcat z₂ t ht
  have h0_le : 0 ≤ eucConeDistFormula z₂.toProd (γ t).toProd ^ 2 := sq_nonneg _
  have h1t : 1 - t = b / (a + b) := by dsimp only [t]; field_simp [hab_pos.ne']; ring
  change eucConeDistFormula z₂.toProd (γ t).toProd ^ 2 ≤
    (1 - t) * a ^ 2 + t * b ^ 2 - t * (1 - t) * c ^ 2 at hineq
  have hsub : 0 ≤ a * b * ((a + b) ^ 2 - c ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left (le_trans h0_le hineq) (sq_nonneg (a + b))
    have hsimp : (a + b) ^ 2 * ((1 - t) * a ^ 2 + t * b ^ 2 - t * (1 - t) * c ^ 2) =
        a * b * ((a + b) ^ 2 - c ^ 2) := by
      rw [h1t]; dsimp only [t]; field_simp [hab_pos.ne']
    linarith only [hmul, hsimp]
  by_cases ha0 : a = 0
  · have h1 : z₂ = z₁ := aux44 ha0
    subst h1; change eucConeDistFormula z₂.toProd z₃.toProd ≤ a + b; linarith only [ha]
  by_cases hb0 : b = 0
  · have h2 : z₂ = z₃ := aux44 hb0
    subst h2; change eucConeDistFormula z₁.toProd z₂.toProd ≤ a + b
    rw [aux43 z₁ z₂]; linarith only [hb]
  have hab_mul : 0 < a * b :=
    mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) (lt_of_le_of_ne hb (Ne.symm hb0))
  have hcsq : c ^ 2 ≤ (a + b) ^ 2 := by nlinarith only [hsub, hab_mul]
  nlinarith only [hcsq, hc, hab_pos]

/-- Metric-space axioms (identity, symmetry, triangle inequality, and separation) for the closed-
form punctured Euclidean cone distance `eucConeDistFormula` on `EucCone Ω`. -/
theorem eucCone_metric_axioms {k : ℕ} (Ω : AdmissibleLink k) :
    (∀ z : EucCone Ω, eucConeDistFormula z.toProd z.toProd = 0) ∧
    (∀ z₁ z₂ : EucCone Ω,
      eucConeDistFormula z₁.toProd z₂.toProd = eucConeDistFormula z₂.toProd z₁.toProd) ∧
    (∀ z₁ z₂ z₃ : EucCone Ω, eucConeDistFormula z₁.toProd z₃.toProd ≤
      eucConeDistFormula z₁.toProd z₂.toProd + eucConeDistFormula z₂.toProd z₃.toProd) ∧
    (∀ {z₁ z₂ : EucCone Ω}, eucConeDistFormula z₁.toProd z₂.toProd = 0 → z₁ = z₂) :=
  ⟨aux42, aux43, aux45, aux44⟩

/-- Intrinsic punctured Euclidean cone metric space instance on `EucCone Ω`. -/
instance eucConeMetricSpace {k : ℕ} (Ω : AdmissibleLink k) : MetricSpace (EucCone Ω) where
  dist z₁ z₂ := eucConeDistFormula z₁.toProd z₂.toProd
  dist_self := (eucCone_metric_axioms Ω).1
  dist_comm := (eucCone_metric_axioms Ω).2.1
  dist_triangle := (eucCone_metric_axioms Ω).2.2.1
  eq_of_dist_eq_zero := (eucCone_metric_axioms Ω).2.2.2

private lemma aux46 {k : ℕ} (Ω : AdmissibleLink k) :
    ContractibleSpace (ConeDomain Ω.carrier) :=
  aux7 (Set.nonempty_Ioi.prod Ω.nonempty) ((convex_Ioi (0 : ℝ)).prod Ω.convex)

private def aux47 {k : ℕ} (Ω : AdmissibleLink k) :
    EucCone Ω ≃ₜ ConeDomain Ω.carrier where
  toFun z := ⟨z.toProd, Set.mem_prod.mpr ⟨z.rad_pos, z.dir_mem⟩⟩
  invFun p := ⟨p.1.1, p.1.2, (Set.mem_prod.mp p.2).1, (Set.mem_prod.mp p.2).2⟩
  left_inv z := by cases z; rfl
  right_inv p := by rcases p with ⟨⟨r, v⟩, h⟩; rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine Metric.continuous_iff.mpr fun z ε hε => ⟨ε, hε, fun w hw => ?_⟩
      rw [Real.dist_eq]
      have hsq : (w.rad - z.rad) ^ 2 ≤ dist w z ^ 2 := by
        have h := euc_rad_nn w.toProd z.toProd w.rad_pos.le z.rad_pos.le
        have h2 : dist w z ^ 2 = _ := Real.sq_sqrt (le_trans (sq_nonneg _) h); exact h2.symm ▸ h
      have hle : |w.rad - z.rad| ≤ dist w z := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq dist_nonneg]; exact Real.sqrt_le_sqrt hsq
      exact lt_of_le_of_lt hle hw
    · refine continuous_iff_continuousAt.mpr fun z => Metric.continuousAt_iff.mpr fun ε hε => ?_
      have hcos_tend : Filter.Tendsto (fun w : EucCone Ω => Real.cos (dist w.dir z.dir))
          (nhds z) (nhds 1) := by
        have hrad_cont : Continuous (fun w : EucCone Ω => w.rad) :=
          Metric.continuous_iff.mpr fun a δ hδ => ⟨δ, hδ, fun b hb => by
            rw [Real.dist_eq]
            have h := euc_rad_nn b.toProd a.toProd b.rad_pos.le a.rad_pos.le
            have hsq : (b.rad - a.rad) ^ 2 ≤ dist b a ^ 2 :=
              (Real.sq_sqrt (le_trans (sq_nonneg _) h)).symm ▸ h
            have habs : |b.rad - a.rad| ≤ dist b a := by
              rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq dist_nonneg]; exact Real.sqrt_le_sqrt hsq
            exact lt_of_le_of_lt habs hb⟩
        have hform : ∀ w : EucCone Ω, Real.cos (dist w.dir z.dir) =
            (w.rad ^ 2 + z.rad ^ 2 - dist w z ^ 2) / (2 * w.rad * z.rad) := fun w => by
          have h := euc_rad_nn w.toProd z.toProd w.rad_pos.le z.rad_pos.le
          have hd : dist w z ^ 2 =
              w.rad ^ 2 + z.rad ^ 2 - 2 * w.rad * z.rad * Real.cos (dist w.dir z.dir) :=
            Real.sq_sqrt (le_trans (sq_nonneg _) h)
          have hne : 2 * w.rad * z.rad ≠ 0 := by have := w.rad_pos; have := z.rad_pos; positivity
          rw [eq_div_iff hne]; linarith only [hd]
        have ht : Filter.Tendsto
            (fun w : EucCone Ω => (w.rad ^ 2 + z.rad ^ 2 - dist w z ^ 2) / (2 * w.rad * z.rad))
            (nhds z) (nhds ((z.rad ^ 2 + z.rad ^ 2 - dist z z ^ 2) / (2 * z.rad * z.rad))) :=
          (((hrad_cont.pow 2).add continuous_const).sub
            ((continuous_id.dist continuous_const).pow 2)).continuousAt.tendsto.div
            (((continuous_const.mul hrad_cont).mul continuous_const).continuousAt.tendsto)
            (by have := z.rad_pos; positivity)
        have hval : (z.rad ^ 2 + z.rad ^ 2 - dist z z ^ 2) / (2 * z.rad * z.rad) = 1 := by
          rw [dist_self]; have := z.rad_pos.ne'; field_simp [this]; ring
        rw [hval] at ht; exact ht.congr fun w => (hform w).symm
      have hd_tend : Filter.Tendsto (fun w : EucCone Ω => dist w.dir z.dir) (nhds z) (nhds 0) := by
        have ht := (Real.continuous_arccos.continuousAt.tendsto.comp hcos_tend)
        rw [Real.arccos_one] at ht
        exact ht.congr fun w =>
          Real.arccos_cos dist_nonneg (Ω.diam_lt_pi w.dir w.dir_mem z.dir z.dir_mem).le
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hd_tend (Metric.ball_mem_nhds 0 hε))
      exact ⟨δ, hδ, fun w hw => by
        have := Metric.mem_ball.mp (hsub hw)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at this⟩
  continuous_invFun := by
    refine continuous_iff_continuousAt.mpr fun p => Metric.continuousAt_iff.mpr fun ε hε => ?_
    let g : ConeDomain Ω.carrier → ℝ := fun q => eucConeDistFormula q.1 p.1
    have hg_cont : Continuous g := by
      unfold g eucConeDistFormula
      have hc1 : Continuous (fun q : ConeDomain Ω.carrier => q.1.1) :=
        continuous_fst.comp continuous_subtype_val
      have hc2 : Continuous (fun q : ConeDomain Ω.carrier => q.1.2) :=
        continuous_snd.comp continuous_subtype_val
      fun_prop
    have hgp : g p = 0 := by
      unfold g eucConeDistFormula; simp only [dist_self, Real.cos_zero]
      rw [show p.1.1 ^ 2 + p.1.1 ^ 2 - 2 * p.1.1 * p.1.1 * 1 = 0 by ring, Real.sqrt_zero]
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := p)) ε hε
    refine ⟨δ, hδ, fun {q} hq => ?_⟩
    have hlt : dist (g q) (g p) < ε := h hq
    rw [hgp, Real.dist_eq, sub_zero,
      abs_of_nonneg (by unfold g eucConeDistFormula; positivity)] at hlt
    exact hlt

private lemma aux48 {k : ℕ} (Ω : AdmissibleLink k) :
    HasCATZeroComparison (EucCone Ω) ∧ IsUniquelyGeodesic (EucCone Ω) ∧
    LocallyCompactSpace (EucCone Ω) ∧ ContractibleSpace (EucCone Ω) ∧
    SimplyConnectedSpace (EucCone Ω) ∧ ¬ CompleteSpace (EucCone Ω) := by
  have hcat : HasCATZeroComparison (EucCone Ω) := by
    intro x y; obtain ⟨γ, h0, h1, hiso, hseg, _⟩ := aux41 x y
    refine ⟨γ, h0, h1, hiso, fun z => ?_⟩
    have h := hseg z (1 / 2) ⟨by norm_num, by norm_num⟩
    change dist z (γ (1 / 2)) ^ 2 ≤
      (1 - 1 / 2) * dist z x ^ 2 + (1 / 2) * dist z y ^ 2 - (1 / 2) * (1 - 1 / 2) * dist x y ^ 2
      at h
    linarith only [h]
  have hug : IsUniquelyGeodesic (EucCone Ω) := (aux15 hcat).1
  have hopen : IsOpen (ConeDomain Ω.carrier) := isOpen_Ioi.prod Ω.isOpen
  have hlc : LocallyCompactSpace (EucCone Ω) :=
    (hopen.isOpenEmbedding_subtypeVal.comp (aux47 Ω).isOpenEmbedding)
      |>.locallyCompactSpace
  have hcontr_dom : ContractibleSpace (ConeDomain Ω.carrier) := aux46 Ω
  have hcontr : ContractibleSpace (EucCone Ω) :=
    @Homeomorph.contractibleSpace _ _ _ _ hcontr_dom (aux47 Ω)
  have hsc : SimplyConnectedSpace (EucCone Ω) := @SimplyConnectedSpace.ofContractible _ _ hcontr
  have hnot_comp : ¬ CompleteSpace (EucCone Ω) := by
    intro hcomp; obtain ⟨v₀, hv₀⟩ := Ω.nonempty
    let seq : ℕ → EucCone Ω := fun n => ⟨1 / ((n : ℝ) + 1), v₀, by positivity, hv₀⟩
    have hdist_seq : ∀ n m : ℕ,
        dist (seq n) (seq m) = |1 / ((n : ℝ) + 1) - 1 / ((m : ℝ) + 1)| := fun n m => by
      change eucConeDistFormula (seq n).toProd (seq m).toProd = _
      unfold eucConeDistFormula EucCone.toProd; simp only [seq, dist_self, Real.cos_zero]
      rw [show (1 / ((n : ℝ) + 1)) ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2 -
          2 * (1 / ((n : ℝ) + 1)) * (1 / ((m : ℝ) + 1)) * 1 =
          (1 / ((n : ℝ) + 1) - 1 / ((m : ℝ) + 1)) ^ 2 by ring, Real.sqrt_sq_eq_abs]
    have hcauchy : CauchySeq seq := by
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 :=
        ℝ)) (ε / 2)
        (half_pos hε)
      refine ⟨N, fun n hn m hm => ?_⟩
      have h1 : |1 / ((n : ℝ) + 1)| < ε / 2 := by simpa only [Real.dist_eq, sub_zero] using hN n hn
      have h2 : |1 / ((m : ℝ) + 1)| < ε / 2 := by simpa only [Real.dist_eq, sub_zero] using hN m hm
      have hp1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hp2 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      rw [abs_of_pos hp1] at h1; rw [abs_of_pos hp2] at h2; rw [hdist_seq, abs_lt]
      exact ⟨by linarith only [h1, h2, hp1, hp2], by linarith only [h1, h2, hp1, hp2]⟩
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hrad_lim : Filter.Tendsto (fun n : ℕ => (seq n).rad) Filter.atTop (nhds z.rad) :=
      ((continuous_fst.comp continuous_subtype_val).comp
        (aux47 Ω).continuous).continuousAt.tendsto.comp hz
    have h0 : z.rad = 0 :=
      tendsto_nhds_unique hrad_lim (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact z.rad_pos.ne' h0
  exact ⟨hcat, hug, hlc, hcontr, hsc, hnot_comp⟩

private lemma aux49 {k m : ℕ} (Ω : AdmissibleLink k) (hm : 1 ≤ m)
    (p : Fin m → EucCone Ω) (w : Fin m → ℝ) (hw_pos : ∀ i : Fin m, 0 < w i)
    (hw_sum : ∑ i : Fin m, w i = 1) : (∀ z : EucCone Ω,
      frechetEnergy p w z =
        (1 / 2) * (∑ i : Fin m, w i * (p i).rad ^ 2) + (1 / 2) * z.rad ^ 2 -
          z.rad * directionalCosineSum (fun i => (p i).dir) w (fun i => (p i).rad) z.dir) ∧
    ((∃ x : EucCone Ω, IsFiniteBarycenter p w x) ↔
      ∃ v ∈ convexHull ℝ (Set.range fun i => (p i).dir),
        0 < directionalCosineSum (fun i => (p i).dir) w (fun i => (p i).rad) v) ∧
    (∀ x : EucCone Ω, IsFiniteBarycenter p w x →
      x.dir ∈ convexHull ℝ (Set.range fun i => (p i).dir) ∧
      x.rad = directionalCosineSum (fun i => (p i).dir) w (fun i => (p i).rad) x.dir ∧
      ∀ v ∈ Ω.carrier,
        directionalCosineSum (fun i => (p i).dir) w (fun i => (p i).rad) v ≤ x.rad) := by
  let u : Fin m → Link k := fun i => (p i).dir
  let r : Fin m → Link k → ℝ := fun i _ => (p i).rad
  let G : Link k → ℝ := directionalCosineSum u w (fun i => (p i).rad)
  let C₀ : ℝ := (1 / 2) * ∑ i : Fin m, w i * (p i).rad ^ 2
  have henergy : ∀ z : EucCone Ω,
      frechetEnergy p w z = C₀ + (1 / 2) * z.rad ^ 2 - z.rad * G z.dir := by
    intro z; unfold frechetEnergy
    have hsq : ∀ i : Fin m, dist z (p i) ^ 2 =
        z.rad ^ 2 + (p i).rad ^ 2 - 2 * z.rad * (p i).rad * Real.cos (dist z.dir (p i).dir) :=
      fun i => Real.sq_sqrt (le_trans (sq_nonneg _)
        (euc_rad_nn z.toProd (p i).toProd z.rad_pos.le (p i).rad_pos.le))
    simp only [hsq, C₀, G, directionalCosineSum, u]
    have hexp : ∑ i : Fin m, w i *
        (z.rad ^ 2 + (p i).rad ^ 2 - 2 * z.rad * (p i).rad * Real.cos (dist z.dir (p i).dir)) =
        (∑ i, w i) * z.rad ^ 2 + (∑ i, w i * (p i).rad ^ 2) -
        2 * z.rad * (∑ i, w i * (p i).rad * Real.cos (dist z.dir (p i).dir)) := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, hw_sum]; ring
  let P : Set (Link k) := convexHull ℝ (Set.range u)
  have hrange_ne : (Set.range u).Nonempty :=
    ⟨u ⟨0, lt_of_lt_of_le Nat.zero_lt_one hm⟩, Set.mem_range_self _⟩
  have hP_ne : P.Nonempty := hrange_ne.mono (subset_convexHull ℝ _)
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  have hP_sub : P ⊆ Ω.carrier := convexHull_min (by rintro _ ⟨i, rfl⟩; exact (p i).dir_mem) Ω.convex
  have hP_compact : IsCompact P := by
    obtain ⟨_, _, _, heq, _, hc, _, _⟩ := aux10 hm u
    change IsCompact (convexHull ℝ (Set.range u)); rwa [← heq]
  have hu_P : ∀ i : Fin m, u i ∈ P := fun i => subset_convexHull ℝ _ (Set.mem_range_self i)
  have hG_proj : ∀ v ∈ Ω.carrier, ∃ q ∈ P, G v ≤ G q ∧ (v ∉ P → G v < G q) := by
    intro v hv; obtain ⟨q, hqP, hqp⟩ := aux30 hP_ne hP_compact hP_conv v
    have hle_i : ∀ i : Fin m, Real.cos (dist v (u i)) ≤ Real.cos (dist q (u i)) := fun i => by
      have hp := hqp (u i) (hu_P i)
      have hd : dist q (u i) ≤ dist v (u i) := by
        nlinarith only [hp, sq_nonneg (dist v q), dist_nonneg (x := q) (y := u i),
          dist_nonneg (x := v) (y := u i)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi dist_nonneg
        (Ω.diam_lt_pi v hv (u i) (p i).dir_mem).le hd
    refine ⟨q, hqP, Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hle_i i) (mul_pos (hw_pos i) (p i).rad_pos).le, fun hvP => ?_⟩
    have hvq_pos : 0 < dist v q := dist_pos.mpr fun heq => hvP (heq ▸ hqP)
    let i₀ : Fin m := ⟨0, lt_of_lt_of_le Nat.zero_lt_one hm⟩
    have hd_lt : dist q (u i₀) < dist v (u i₀) := by
      have hp := hqp (u i₀) (hu_P i₀)
      nlinarith only [hp, sq_pos_of_pos hvq_pos, dist_nonneg (x := q) (y := u i₀),
        dist_nonneg (x := v) (y := u i₀)]
    have hcos_lt : Real.cos (dist v (u i₀)) < Real.cos (dist q (u i₀)) :=
      Real.strictAntiOn_cos ⟨dist_nonneg, (Ω.diam_lt_pi q (hP_sub hqP) _ (p i₀).dir_mem).le⟩
        ⟨dist_nonneg, (Ω.diam_lt_pi v hv _ (p i₀).dir_mem).le⟩ hd_lt
    exact Finset.sum_lt_sum
      (fun i _ => mul_le_mul_of_nonneg_left (hle_i i) (mul_pos (hw_pos i) (p i).rad_pos).le)
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hcos_lt (mul_pos (hw_pos i₀) (p i₀).rad_pos)⟩
  have hchar : ∀ x : EucCone Ω, IsFiniteBarycenter p w x →
      x.dir ∈ P ∧ x.rad = G x.dir ∧ ∀ v ∈ Ω.carrier, G v ≤ x.rad := by
    intro x hx
    have hGx_pos : 0 < G x.dir := by
      by_contra hle
      have hnp : G x.dir ≤ 0 := not_lt.mp hle
      let y : EucCone Ω := ⟨x.rad / 2, x.dir, half_pos x.rad_pos, x.dir_mem⟩
      have hmin : frechetEnergy p w x ≤ frechetEnergy p w y := hx (Set.mem_univ y)
      rw [henergy x, henergy y] at hmin; dsimp only [y] at hmin
      nlinarith only [hmin, sq_pos_of_pos x.rad_pos, x.rad_pos, hnp]
    have hrad_eq : x.rad = G x.dir := by
      let y : EucCone Ω := ⟨G x.dir, x.dir, hGx_pos, x.dir_mem⟩
      have hmin : frechetEnergy p w x ≤ frechetEnergy p w y := hx (Set.mem_univ y)
      rw [henergy x, henergy y] at hmin; dsimp only [y] at hmin
      have hsq : (x.rad - G x.dir) ^ 2 ≤ 0 := by linarith only [hmin]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    have hsup : ∀ v ∈ Ω.carrier, G v ≤ x.rad := by
      intro v hv
      by_cases hGv : G v ≤ 0
      · linarith only [hGv, x.rad_pos]
      have hGv_pos : 0 < G v := not_le.mp hGv
      let y : EucCone Ω := ⟨G v, v, hGv_pos, hv⟩
      have hmin : frechetEnergy p w x ≤ frechetEnergy p w y := hx (Set.mem_univ y)
      rw [henergy x, henergy y, hrad_eq] at hmin; dsimp only [y] at hmin
      have hsq : G v ^ 2 ≤ G x.dir ^ 2 := by nlinarith only [hmin]
      rw [hrad_eq]; nlinarith only [hsq, hGv_pos, hGx_pos]
    have hmem : x.dir ∈ P := by
      by_contra hnot
      obtain ⟨q, hqP, _, hlt⟩ := hG_proj x.dir x.dir_mem; have h1 := hlt hnot
      have h2 := hsup q (hP_sub hqP); linarith only [h1, h2, hrad_eq]
    exact ⟨hmem, hrad_eq, hsup⟩
  refine ⟨henergy, ⟨fun ⟨x, hx⟩ => ?_, fun ⟨v₀, hv₀P, hGv₀⟩ => ?_⟩, hchar⟩
  · obtain ⟨hmem, hrad, _⟩ := hchar x hx
    exact ⟨x.dir, hmem, by linarith only [hrad, x.rad_pos]⟩
  · have hG_cont : Continuous G := by
      unfold G directionalCosineSum; fun_prop
    obtain ⟨vstar, hvstarP, hGmax⟩ := hP_compact.exists_isMaxOn hP_ne hG_cont.continuousOn
    have hM_pos : 0 < G vstar := lt_of_lt_of_le hGv₀ (hGmax hv₀P)
    let xstar : EucCone Ω := ⟨G vstar, vstar, hM_pos, hP_sub hvstarP⟩; refine ⟨xstar, fun z _ => ?_⟩
    change frechetEnergy p w xstar ≤ frechetEnergy p w z
    rw [henergy xstar, henergy z]; dsimp only [xstar]
    obtain ⟨q, hqP, hle_q, _⟩ := hG_proj z.dir z.dir_mem
    have hGv_le : G z.dir ≤ G vstar := le_trans hle_q (hGmax hqP)
    have h1 : z.rad * G z.dir ≤ z.rad * G vstar := mul_le_mul_of_nonneg_left hGv_le z.rad_pos.le
    have h2 : 0 ≤ (z.rad - G vstar) ^ 2 := sq_nonneg _; nlinarith only [h1, h2]

private lemma aux50 {k : ℕ} (Ω : AdmissibleLink k)
    (hle : circumradius Ω.carrier ≤ Real.pi / 2) : ∃ (cstar : Link k) (P : ℕ → Set (Link k)),
      (∀ v ∈ Ω.carrier, 0 < Real.cos (dist v cstar) ∧ dist v cstar < Real.pi / 2) ∧
      (∀ j : ℕ, (P j).Nonempty ∧ IsCompact (P j) ∧ Convex ℝ (P j) ∧
        P j ⊆ Ω.carrier ∧ P j ⊆ interior (P (j + 1))) ∧
      (∀ a b : ℕ, a ≤ b → P a ⊆ P b) ∧ (⋃ j : ℕ, P j) = Ω.carrier := by
  have hdp : HasBoundedDiam Ω.carrier Real.pi := fun x hx y hy => (Ω.diam_lt_pi x hx y hy).le
  obtain ⟨_, _, cstar, hcstar⟩ := aux32 Ω.nonempty Real.pi_pos.le hdp
  have hlt : ∀ v ∈ Ω.carrier, dist v cstar < Real.pi / 2 := fun v hv => by
    by_cases hvc : v = cstar
    · subst hvc; rw [dist_self]; exact half_pos Real.pi_pos
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen v hv
    have hp : 0 < ‖v - cstar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvc)
    let ε : ℝ := δ / (2 * ‖v - cstar‖); have hε : 0 < ε := by positivity
    let v' : Link k := v + ε • (v - cstar)
    have hv' : v' ∈ Ω.carrier := hball (Metric.mem_ball.mpr (by
      rw [dist_eq_norm, show v' - v = ε • (v - cstar) by dsimp only [v']; abel,
        norm_smul, Real.norm_of_nonneg hε.le]
      have hs : ε * ‖v - cstar‖ = δ / 2 := by dsimp only [ε]; field_simp [hp.ne']
      linarith only [hs, hδ]))
    have hle' : dist v' cstar ≤ Real.pi / 2 := le_trans (hcstar v' hv') hle
    have heq : ‖v' - cstar‖ = (1 + ε) * ‖v - cstar‖ := by
      rw [show v' - cstar = (1 + ε) • (v - cstar) by dsimp only [v']; module,
        norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [dist_eq_norm] at hle' ⊢; nlinarith only [hle', heq, hp, hε]
  obtain ⟨v₀, hv₀⟩ := Ω.nonempty
  have hbdd : Bornology.IsBounded Ω.carrier := isBounded_iff_forall_norm_le.mpr
    ⟨Real.pi + ‖v₀‖, fun v hv => by
      have h1 := hdp v hv v₀ hv₀; have h2 := norm_le_norm_add_norm_sub' v v₀
      rw [← dist_eq_norm] at h2; linarith only [h1, h2]⟩
  obtain ⟨P, hP, hunion⟩ := aux31 Ω.nonempty Ω.isOpen Ω.convex hbdd
  have hmono : ∀ a b : ℕ, a ≤ b → P a ⊆ P b := fun a b hab => by
    induction hab with
    | refl => exact Set.Subset.rfl
    | @step b _ ih => exact ih.trans ((hP b).2.2.2.2.trans interior_subset)
  exact ⟨cstar, P, fun v hv => ⟨Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [dist_nonneg (x := v) (y := cstar), Real.pi_pos], hlt v hv⟩, hlt v hv⟩,
    hP, hmono, hunion⟩

private lemma aux51 {k : ℕ} (Ω : AdmissibleLink k)
    (hle : circumradius Ω.carrier ≤ Real.pi / 2) : HasCompactConvexExhaustion (EucCone Ω) := by
  obtain ⟨cstar, P, hcstar, hP, hP_mono, hP_union⟩ := aux50 Ω hle
  let e := aux47 Ω
  let Sdom : ℕ → Set (ℝ × Link k) := fun j =>
    {p | p.2 ∈ P j ∧ 1 / ((j : ℝ) + 2) ≤ p.1 * Real.cos (dist p.2 cstar) ∧ p.1 ≤ (j : ℝ) + 2}
  have hS_sub : ∀ j : ℕ, Sdom j ⊆ ConeDomain Ω.carrier := fun j p ⟨hpP, hlo, _⟩ => by
    have hpΩ := (hP j).2.2.2.1 hpP
    exact ⟨pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hlo) (hcstar p.2 hpΩ).1.le, hpΩ⟩
  have hS_compact : ∀ j : ℕ, IsCompact (Sdom j) := fun j =>
    (isCompact_Icc.prod (hP j).2.1).of_isClosed_subset
      (((hP j).2.1.isClosed.preimage continuous_snd).inter
        ((isClosed_le continuous_const (continuous_fst.mul (Real.continuous_cos.comp
          (continuous_snd.dist continuous_const)))).inter
          (isClosed_le continuous_fst continuous_const)))
      (fun p hp => ⟨⟨(hS_sub j hp).1.le, hp.2.2⟩, hp.1⟩)
  let K : ℕ → Set (EucCone Ω) := fun j => {z | z.toProd ∈ Sdom j}
  have hK_compact : ∀ j : ℕ, IsCompact (K j) := fun j => by
    have himg : K j = (fun p : Sdom j => e.symm ⟨p.1, hS_sub j p.2⟩) '' Set.univ := by
      ext z; simp only [K, Set.mem_image, Set.mem_univ, true_and]
      exact ⟨fun h => ⟨⟨z.toProd, h⟩, e.symm_apply_apply z⟩, fun ⟨p, hp⟩ => by rw [← hp]; exact p.2⟩
    rw [himg]; exact (isCompact_iff_isCompact_univ.mp (hS_compact j)).image
      (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hK_conv : ∀ j : ℕ, IsGeodesicallyConvex (K j) := fun j z₁ hz₁ z₂ hz₂ γ hγ t ht => by
    obtain ⟨γ₀, h0, h1, hiso, _, hcap⟩ := aux41 z₁ z₂
    rw [((aux48 Ω).2.1 z₁ z₂).2 γ γ₀ hγ ⟨h0, h1, hiso⟩ t ht]
    obtain ⟨lam, hlam, hv_eq, hr_le, hcos_ge⟩ := hcap t ht
    have h1z : z₁.rad ≤ (j : ℝ) + 2 := hz₁.2.2; have h2z : z₂.rad ≤ (j : ℝ) + 2 := hz₂.2.2
    have h1c : 1 / ((j : ℝ) + 2) ≤ z₁.rad * Real.cos (dist z₁.dir cstar) := hz₁.2.1
    have h2c : 1 / ((j : ℝ) + 2) ≤ z₂.rad * Real.cos (dist z₂.dir cstar) := hz₂.2.1
    refine ⟨show (γ₀ t).dir ∈ P j from
        hv_eq ▸ (hP j).2.2.1 hz₁.1 hz₂.1 (sub_nonneg.mpr hlam.2) hlam.1 (by ring), ?_,
      le_trans hr_le (by nlinarith only [h1z, h2z, ht.1, ht.2])⟩
    have hc := hcos_ge cstar (le_trans (hcstar z₁.dir z₁.dir_mem).2.le (by linarith [Real.pi_pos]))
      (le_trans (hcstar z₂.dir z₂.dir_mem).2.le (by linarith [Real.pi_pos]))
    change 1 / ((j : ℝ) + 2) ≤ (γ₀ t).rad * Real.cos (dist (γ₀ t).dir cstar)
    nlinarith only [hc, h1c, h2c, ht.1, ht.2]
  have hK_int : ∀ j : ℕ, K j ⊆ interior (K (j + 1)) := fun j z hz => by
    have hrc : Continuous (fun w : EucCone Ω => w.rad) :=
      (continuous_fst.comp continuous_subtype_val).comp e.continuous
    have hdc : Continuous (fun w : EucCone Ω => w.dir) :=
      (continuous_snd.comp continuous_subtype_val).comp e.continuous
    refine mem_interior.mpr ⟨{w | w.dir ∈ interior (P (j + 1)) ∧
        1 / (((j + 1 : ℕ) : ℝ) + 2) < w.rad * Real.cos (dist w.dir cstar) ∧
        w.rad < ((j + 1 : ℕ) : ℝ) + 2},
      fun w hw => ⟨interior_subset hw.1, hw.2.1.le, hw.2.2.le⟩,
      (isOpen_interior.preimage hdc).inter ((isOpen_lt continuous_const
        (hrc.mul (Real.continuous_cos.comp (hdc.dist continuous_const)))).inter
        (isOpen_lt hrc continuous_const)),
      (hP j).2.2.2.2 hz.1,
      lt_of_lt_of_le (one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith only []))
        hz.2.1,
      lt_of_le_of_lt hz.2.2 (by push_cast; linarith only [])⟩
  refine ⟨K, fun j => ⟨hK_compact j, hK_conv j, hK_int j⟩, ?_⟩
  ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨j₁, hj₁⟩ := Set.mem_iUnion.mp (hP_union.symm ▸ z.dir_mem)
  have hp : 0 < z.rad * Real.cos (dist z.dir cstar) := mul_pos z.rad_pos (hcstar z.dir z.dir_mem).1
  obtain ⟨j₂, hj₂⟩ := exists_nat_gt (1 / (z.rad * Real.cos (dist z.dir cstar)))
  obtain ⟨j₃, hj₃⟩ := exists_nat_gt z.rad
  let j : ℕ := max j₁ (max j₂ j₃); refine ⟨j, hP_mono j₁ j (le_max_left _ _) hj₁, ?_, ?_⟩
  · have h2 : (j₂ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _))
    exact ((one_div_lt hp (by positivity)).mp (lt_trans hj₂ (by linarith only [h2]))).le
  · have h3 : (j₃ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _))
    change z.rad ≤ (j : ℝ) + 2; linarith only [hj₃, h3]

/-- Universe-polymorphic disproof of finite-barycenter existence on locally compact uniquely
geodesic `CAT(0)` metric spaces, using the uniform `3`-point measure `(1/3, 1/3, 1/3)` on a
`3`-dimensional punctured Euclidean cone `C₀*(Ω)` over an open equilateral triangle of diameter
`D ∈ ((√3 / 2) π, π)`. -/
theorem mathoverflow_277510_cat0_disproof.{u} :
    ¬ (∀ (X : Type u) [MetricSpace X] [LocallyCompactSpace X],
      (∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y) ∧
        ∀ z : X, dist z (γ (1 / 2)) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) →
        ∀ (n : ℕ) (p : Fin n → X) (w : Fin n → ℝ),
          (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
            ∃ x : X, IsMinOn (fun y : X => ∑ i, w i * dist y (p i) ^ 2) Set.univ x) := by
  intro hall
  have hj3_lt : jungCriticalDiam 3 < Real.pi := (aux39.2.2.1 3 le_rfl).2
  let s : ℝ := (2 * jungCriticalDiam 3 + Real.pi) / 3
  let D : ℝ := (jungCriticalDiam 3 + 2 * Real.pi) / 3
  obtain ⟨Ω, u, _, _, _, hu_mem, _, _, _, _, hneg, hcos_le⟩ :=
    aux40 (k := 2) (m := 3) le_rfl le_rfl (D := D) (s := s)
      (by dsimp only [s]; linarith only [hj3_lt])
      (by dsimp only [s, D]; linarith only [hj3_lt])
      (by dsimp only [D]; linarith only [hj3_lt])
  obtain ⟨hcat, _, hlc, _, _, _⟩ := aux48 Ω
  let X : Type u := ULift.{u} (EucCone Ω)
  let mX : MetricSpace X := MetricSpace.induced ULift.down ULift.down_injective inferInstance
  have hlcX : @LocallyCompactSpace X mX.toUniformSpace.toTopologicalSpace := by
    have heq_top : mX.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (ULift.{u} (EucCone Ω))) := rfl
    rw [heq_top]; exact Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace
  have hcatX : ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        @dist X mX.toDist (γ s) (γ t) = |s - t| * @dist X mX.toDist x y) ∧
      ∀ z : X, @dist X mX.toDist z (γ (1 / 2)) ^ 2 ≤
        (@dist X mX.toDist z x ^ 2 + @dist X mX.toDist z y ^ 2) / 2 -
          @dist X mX.toDist x y ^ 2 / 4 := by
    intro x y; obtain ⟨γ, h0, h1, hiso, hmid⟩ := hcat x.down y.down
    exact ⟨fun t => ULift.up (γ t), congr_arg ULift.up h0, congr_arg ULift.up h1,
      hiso, fun z => hmid z.down⟩
  let p₀ : Fin 3 → EucCone Ω := fun i => ⟨1, u i, zero_lt_one, hu_mem i⟩
  let w : Fin 3 → ℝ := fun _ => 1 / 3
  have hw_pos : ∀ i : Fin 3, 0 < w i := fun _ => by norm_num [w]
  have hw_sum : ∑ i : Fin 3, w i = 1 := by norm_num [w]
  obtain ⟨x, hx⟩ := @hall X mX hlcX hcatX 3 (fun i => ULift.up (p₀ i)) w
    (fun i => (hw_pos i).le) hw_sum
  have hbar : IsFiniteBarycenter p₀ w x.down := by
    intro y _
    have hle : ∑ i : Fin 3, w i * dist x.down (p₀ i) ^ 2 ≤
        ∑ i : Fin 3, w i * dist y (p₀ i) ^ 2 := hx (Set.mem_univ (ULift.up y))
    change (1 / 2) * ∑ i, w i * dist x.down (p₀ i) ^ 2 ≤ (1 / 2) * ∑ i, w i * dist y (p₀ i) ^ 2
    linarith only [hle]
  obtain ⟨v, hvP, hGv_pos⟩ :=
    (aux49 Ω (by norm_num) p₀ w hw_pos hw_sum).2.1.mp ⟨x.down, hbar⟩
  have hvΩ : v ∈ Ω.carrier := convexHull_min (by rintro _ ⟨i, rfl⟩; exact hu_mem i) Ω.convex hvP
  have hGv_eq : directionalCosineSum (fun i => (p₀ i).dir) w (fun i => (p₀ i).rad) v =
      (1 / ((3 : ℕ) : ℝ)) * ∑ i : Fin 3, Real.cos (dist v (u i)) := by
    unfold directionalCosineSum; simp only [p₀, w, mul_one, ← Finset.mul_sum]; norm_num
  have hle_neg := hcos_le v hvΩ; rw [← hGv_eq] at hle_neg; linarith only [hGv_pos, hle_neg, hneg]

/-! ### Section 4: Smooth Negatively Curved Hyperbolic Warped Cones `X_Ω` -/

private lemma aux52 {r₁ r₂ θ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    Real.cosh (r₁ - r₂) ≤
      Real.cosh r₁ * Real.cosh r₂ - Real.sinh r₁ * Real.sinh r₂ * Real.cos θ := by
  rw [Real.cosh_sub]; have h1 : 0 ≤ Real.sinh r₁ := Real.sinh_nonneg_iff.mpr hr₁
  have h2 : 0 ≤ Real.sinh r₂ := Real.sinh_nonneg_iff.mpr hr₂
  have hc : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hmul : 0 ≤ Real.sinh r₁ * Real.sinh r₂ * (1 - Real.cos θ) :=
    mul_nonneg (mul_nonneg h1 h2) (sub_nonneg.mpr hc)
  linarith only [hmul]

private lemma aux53 {k : ℕ} {z₁ z₂ : ℝ × Link k}
    (hr₁ : 0 ≤ z₁.1) (hr₂ : 0 ≤ z₂.1) : Real.cosh (hypConeDistFormula z₁ z₂) =
      Real.cosh z₁.1 * Real.cosh z₂.1 -
        Real.sinh z₁.1 * Real.sinh z₂.1 * Real.cos (dist z₁.2 z₂.2) :=
  Real.cosh_arcosh (le_trans (Real.one_le_cosh _) (aux52 hr₁ hr₂))

private lemma aux54 {k : ℕ} {Ω : AdmissibleLink k} (z₁ z₂ : HypCone Ω) :
    ∃ γ : ℝ → HypCone Ω, γ 0 = z₁ ∧ γ 1 = z₂ ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        hypConeDistFormula (γ s).toProd (γ t).toProd =
          |s - t| * hypConeDistFormula z₁.toProd z₂.toProd) ∧
      (∀ z : HypCone Ω,
        2 * Real.cosh (hypConeDistFormula z₁.toProd z₂.toProd / 2) *
          Real.cosh (hypConeDistFormula z.toProd (γ (1 / 2)).toProd) ≤
          Real.cosh (hypConeDistFormula z.toProd z₁.toProd) +
            Real.cosh (hypConeDistFormula z.toProd z₂.toProd)) ∧
      (∀ z : HypCone Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < hypConeDistFormula z₁.toProd z₂.toProd →
        Real.sinh (hypConeDistFormula z₁.toProd z₂.toProd) *
          Real.cosh (hypConeDistFormula z.toProd (γ t).toProd) ≤
          Real.sinh ((1 - t) * hypConeDistFormula z₁.toProd z₂.toProd) *
            Real.cosh (hypConeDistFormula z.toProd z₁.toProd) +
          Real.sinh (t * hypConeDistFormula z₁.toProd z₂.toProd) *
            Real.cosh (hypConeDistFormula z.toProd z₂.toProd)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ lam ∈ Set.Icc (0 : ℝ) 1,
        (γ t).dir = (1 - lam) • z₁.dir + lam • z₂.dir ∧
        (γ t).rad ≤ max z₁.rad z₂.rad ∧
        ∀ (u : Link k) (ε : ℝ), dist z₁.dir u ≤ Real.pi → dist z₂.dir u ≤ Real.pi →
          0 ≤ Real.cos (dist z₁.dir u) →
          ε * Real.cosh z₁.rad ≤ Real.sinh z₁.rad * Real.cos (dist z₁.dir u) →
          ε * Real.cosh z₂.rad ≤ Real.sinh z₂.rad * Real.cos (dist z₂.dir u) →
          ε * Real.cosh (γ t).rad ≤ Real.sinh (γ t).rad * Real.cos (dist (γ t).dir u)) := by
  let d : ℝ := hypConeDistFormula z₁.toProd z₂.toProd
  have hd_nn : 0 ≤ d := Real.arcosh_nonneg (le_trans (Real.one_le_cosh _)
    (aux52 z₁.rad_pos.le z₂.rad_pos.le))
  have hcosh_d : Real.cosh d = Real.cosh z₁.rad * Real.cosh z₂.rad -
      Real.sinh z₁.rad * Real.sinh z₂.rad * Real.cos (dist z₁.dir z₂.dir) :=
    aux53 z₁.rad_pos.le z₂.rad_pos.le
  by_cases hv : z₁.dir = z₂.dir
  · let rfn : ℝ → ℝ := fun t => (1 - t) * z₁.rad + t * z₂.rad
    have hr_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < rfn t := fun t ht => by
      rcases eq_or_lt_of_le ht.1 with rfl | htp
      · simpa [rfn] using z₁.rad_pos
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) z₁.rad_pos.le)
          (mul_pos htp z₂.rad_pos)
    let γ : ℝ → HypCone Ω := fun t =>
      if ht : t ∈ Set.Icc (0 : ℝ) 1 then ⟨rfn t, z₁.dir, hr_pos t ht, z₁.dir_mem⟩ else z₁
    have hd_eq : d = |z₁.rad - z₂.rad| := by
      have hc : Real.cosh d = Real.cosh |z₁.rad - z₂.rad| := by
        rw [hcosh_d, hv, dist_self, Real.cos_zero, mul_one, ← Real.cosh_sub, Real.cosh_abs]
      exact aux3 hd_nn (abs_nonneg _) hc
    have hγ0 : γ 0 = z₁ := by
      simp only [γ, Set.mem_Icc, le_refl, zero_le_one, and_self, ↓reduceDIte]
      cases z₁; simp [rfn]
    have hγ1 : γ 1 = z₂ := by
      simp only [γ, Set.mem_Icc, zero_le_one, le_refl, and_self, ↓reduceDIte]
      cases z₁; cases z₂; simp_all [rfn]
    have hsinh_id : ∀ t : ℝ,
        Real.sinh d * Real.cosh (rfn t) =
          Real.sinh ((1 - t) * d) * Real.cosh z₁.rad + Real.sinh (t * d) * Real.cosh z₂.rad ∧
        Real.sinh d * Real.sinh (rfn t) =
          Real.sinh ((1 - t) * d) * Real.sinh z₁.rad + Real.sinh (t * d) * Real.sinh z₂.rad := by
      intro t
      have hlin : ∀ δ : ℝ, δ = z₂.rad - z₁.rad →
          Real.sinh δ * Real.cosh (z₁.rad + t * δ) =
            Real.sinh ((1 - t) * δ) * Real.cosh z₁.rad + Real.sinh (t * δ) * Real.cosh z₂.rad ∧
          Real.sinh δ * Real.sinh (z₁.rad + t * δ) =
            Real.sinh ((1 - t) * δ) * Real.sinh z₁.rad + Real.sinh (t * δ) * Real.sinh z₂.rad := by
        intro δ hδ; have hr2 : z₂.rad = z₁.rad + δ := by linarith only [hδ]
        have h1d : (1 - t) * δ = δ - t * δ := by ring
        rw [hr2, h1d, Real.sinh_sub, Real.cosh_add, Real.cosh_add, Real.sinh_add, Real.sinh_add]
        constructor
        · ring
        · ring
      have hrt : rfn t = z₁.rad + t * (z₂.rad - z₁.rad) := by dsimp only [rfn]; ring
      obtain ⟨h1, h2⟩ := hlin (z₂.rad - z₁.rad) rfl; rw [hd_eq, abs_sub_comm, hrt]
      rcases le_total 0 (z₂.rad - z₁.rad) with hnn | hnp
      · simp only [abs_of_nonneg hnn, h1, h2, and_self]
      · simp only [abs_of_nonpos hnp, mul_neg, Real.sinh_neg]
        exact ⟨by linarith only [h1], by linarith only [h2]⟩
    have hseg : ∀ z : HypCone Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < d →
        Real.sinh d * Real.cosh (hypConeDistFormula z.toProd (γ t).toProd) ≤
          Real.sinh ((1 - t) * d) * Real.cosh (hypConeDistFormula z.toProd z₁.toProd) +
          Real.sinh (t * d) * Real.cosh (hypConeDistFormula z.toProd z₂.toProd) := by
      intro z t ht _
      have hγr : 0 ≤ (γ t).rad := by simp only [γ, dif_pos ht]; exact (hr_pos t ht).le
      rw [aux53 z.rad_pos.le hγr,
        aux53 z.rad_pos.le z₁.rad_pos.le,
        aux53 z.rad_pos.le z₂.rad_pos.le]
      simp only [HypCone.toProd, γ, dif_pos ht, ← hv]; obtain ⟨hc, hs⟩ := hsinh_id t
      have heq : Real.sinh d * (Real.cosh z.rad * Real.cosh (rfn t) -
          Real.sinh z.rad * Real.sinh (rfn t) * Real.cos (dist z.dir z₁.dir)) =
          Real.sinh ((1 - t) * d) * (Real.cosh z.rad * Real.cosh z₁.rad -
            Real.sinh z.rad * Real.sinh z₁.rad * Real.cos (dist z.dir z₁.dir)) +
          Real.sinh (t * d) * (Real.cosh z.rad * Real.cosh z₂.rad -
            Real.sinh z.rad * Real.sinh z₂.rad * Real.cos (dist z.dir z₁.dir)) := by
        linear_combination Real.cosh z.rad * hc -
          Real.sinh z.rad * Real.cos (dist z.dir z₁.dir) * hs
      exact heq.le
    refine ⟨γ, hγ0, hγ1, fun s hs t ht => ?_, fun z => ?_, hseg, fun t ht => ?_⟩
    · have hhc : Real.cosh (hypConeDistFormula (γ s).toProd (γ t).toProd) =
          Real.cosh (|s - t| * d) := by
        have hγs : 0 ≤ (γ s).toProd.1 := by simp only [γ, dif_pos hs]; exact (hr_pos s hs).le
        have hγt : 0 ≤ (γ t).toProd.1 := by simp only [γ, dif_pos ht]; exact (hr_pos t ht).le
        rw [aux53 hγs hγt]
        simp only [HypCone.toProd, γ, dif_pos hs, dif_pos ht, dist_self, Real.cos_zero, mul_one,
          ← Real.cosh_sub, hd_eq]
        have : rfn s - rfn t = -(s - t) * (z₁.rad - z₂.rad) := by dsimp only [rfn]; ring
        rw [this, ← Real.cosh_abs, abs_mul, abs_neg]
      exact aux3
        (Real.arcosh_nonneg (le_trans (Real.one_le_cosh _) (aux52
          (γ s).rad_pos.le (γ t).rad_pos.le)))
        (mul_nonneg (abs_nonneg _) hd_nn) hhc
    · by_cases hd0 : d = 0
      · have hr_eq : z₁.rad = z₂.rad := sub_eq_zero.mp (abs_eq_zero.mp (hd_eq ▸ hd0))
        have hz_eq : z₁ = z₂ := by cases z₁; cases z₂; simp_all
        subst hz_eq
        have hmid : γ (1 / 2) = z₁ := by
          have h12 : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
          simp only [γ, Set.mem_Icc, h12.1, h12.2, and_self, ↓reduceDIte]
          cases z₁; dsimp only [rfn]; congr 1; ring
        change 2 * Real.cosh (d / 2) * Real.cosh (hypConeDistFormula z.toProd (γ (1 / 2)).toProd) ≤
          _
        rw [hd0, hmid, zero_div, Real.cosh_zero]; linarith only []
      · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
        have hs := hseg z (1 / 2) ⟨by norm_num, by norm_num⟩ hd_pos
        have hsh : Real.sinh d = 2 * Real.sinh (d / 2) * Real.cosh (d / 2) := by
          conv_lhs => rw [show d = 2 * (d / 2) by ring, Real.sinh_two_mul]
        have h12 : (1 - (1 / 2 : ℝ)) * d = d / 2 := by ring
        have h22 : (1 / 2 : ℝ) * d = d / 2 := by ring
        rw [hsh, h12, h22] at hs
        have hsp : 0 < Real.sinh (d / 2) := Real.sinh_pos_iff.mpr (half_pos hd_pos)
        nlinarith only [hs, hsp]
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ, ht.1, ht.2], ?_,
        fun u ε _ _ hc_nn h1 h2 => ?_⟩
      · simp only [γ, dif_pos ht, rfn]
        rcases le_total z₁.rad z₂.rad with h | h
        · rw [max_eq_right h]; nlinarith only [h, ht.1, ht.2]
        · rw [max_eq_left h]; nlinarith only [h, ht.1, ht.2]
      · simp only [γ, dif_pos ht]; rw [← hv] at h2
        have htm : ∀ a b : ℝ, a ≤ b →
            Real.sinh a * Real.cosh b ≤ Real.sinh b * Real.cosh a := fun a b hab => by
          have hs := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hab)
          rw [Real.sinh_sub] at hs; linarith only [hs]
        rcases le_total z₁.rad z₂.rad with h | h
        · have hm := mul_le_mul_of_nonneg_right
            (htm z₁.rad (rfn t) (by dsimp only [rfn]; nlinarith only [h, ht.1, ht.2])) hc_nn
          have h1' := mul_le_mul_of_nonneg_right h1 (Real.cosh_pos (rfn t)).le
          nlinarith only [hm, h1', Real.cosh_pos z₁.rad]
        · have hm := mul_le_mul_of_nonneg_right
            (htm z₂.rad (rfn t) (by dsimp only [rfn]; nlinarith only [h, ht.1, ht.2])) hc_nn
          have h2' := mul_le_mul_of_nonneg_right h2 (Real.cosh_pos (rfn t)).le
          nlinarith only [hm, h2', Real.cosh_pos z₂.rad]
  let L : ℝ := dist z₁.dir z₂.dir; have hL_pos : 0 < L := dist_pos.mpr hv
  have hL_pi : L < Real.pi := Ω.diam_lt_pi z₁.dir z₁.dir_mem z₂.dir z₂.dir_mem
  have hsinL : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hL_pos hL_pi
  have hd_pos : 0 < d := by
    have hgt1 : 1 < Real.cosh d := by
      rw [hcosh_d]
      have hcos_lt : Real.cos L < 1 := by
        have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hL_pos.le, hL_pi.le⟩ hL_pos
        rwa [Real.cos_zero] at this
      have h1 : 0 < Real.sinh z₁.rad * Real.sinh z₂.rad * (1 - Real.cos L) :=
        mul_pos (mul_pos (Real.sinh_pos_iff.mpr z₁.rad_pos) (Real.sinh_pos_iff.mpr z₂.rad_pos))
          (sub_pos.mpr hcos_lt)
      have h2 : 1 ≤ Real.cosh (z₁.rad - z₂.rad) := Real.one_le_cosh _
      rw [Real.cosh_sub] at h2; linarith only [h1, h2]
    by_contra hle
    have hd0 : d = 0 := le_antisymm (not_lt.mp hle) hd_nn
    rw [hd0, Real.cosh_zero] at hgt1; exact lt_irrefl 1 hgt1
  have hsinhd : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hd_pos
  let α : ℝ → ℝ := fun t => Real.sinh ((1 - t) * d) / Real.sinh d
  let β : ℝ → ℝ := fun t => Real.sinh (t * d) / Real.sinh d
  let Y₀ : ℝ → ℝ := fun t => α t * Real.cosh z₁.rad + β t * Real.cosh z₂.rad
  let Y₁ : ℝ → ℝ := fun t => α t * Real.sinh z₁.rad + β t * Real.sinh z₂.rad * Real.cos L
  let Y₂ : ℝ → ℝ := fun t => β t * Real.sinh z₂.rad * Real.sin L
  have hmink : ∀ s t : ℝ, Y₀ s * Y₀ t - Y₁ s * Y₁ t - Y₂ s * Y₂ t = Real.cosh ((s - t) * d) := by
    intro s t
    have hαβ : α s * α t + β s * β t + (α s * β t + β s * α t) * Real.cosh d =
        Real.cosh ((s - t) * d) := by
      have h1 : (1 - s) * d = d - s * d := by ring
      have h2 : (1 - t) * d = d - t * d := by ring
      have h3 : (s - t) * d = s * d - t * d := by ring
      dsimp only [α, β]; rw [h1, h2, h3, Real.sinh_sub, Real.sinh_sub, Real.cosh_sub]
      field_simp [hsinhd.ne']; simp only [mul_comm d]
      linear_combination -Real.sinh (s * d) * Real.sinh (t * d) * Real.cosh_sq_sub_sinh_sq d
    dsimp only [Y₀, Y₁, Y₂]; rw [← hαβ, hcosh_d]
    linear_combination α s * α t * Real.cosh_sq_sub_sinh_sq z₁.rad +
      β s * β t * Real.cosh_sq_sub_sinh_sq z₂.rad -
      β s * β t * Real.sinh z₂.rad ^ 2 * Real.cos_sq_add_sin_sq L
  have hshell : ∀ t : ℝ, Y₀ t ^ 2 - Y₁ t ^ 2 - Y₂ t ^ 2 = 1 := fun t => by
    have := hmink t t; simp only [sub_self, zero_mul, Real.cosh_zero] at this; linarith only [this]
  have hnorm_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Y₁ t ^ 2 + Y₂ t ^ 2 := by
    intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | htp
    · have h1 : Y₁ 0 = Real.sinh z₁.rad := by simp [Y₁, α, β, hsinhd.ne']
      rw [h1]; nlinarith only [sq_pos_of_pos (Real.sinh_pos_iff.mpr z₁.rad_pos), sq_nonneg (Y₂ 0)]
    · have h2 : 0 < Y₂ t := mul_pos (mul_pos (div_pos (Real.sinh_pos_iff.mpr (mul_pos htp hd_pos))
        hsinhd) (Real.sinh_pos_iff.mpr z₂.rad_pos)) hsinL
      nlinarith only [sq_pos_of_pos h2, sq_nonneg (Y₁ t)]
  have hY₀_gt1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 < Y₀ t := by
    intro t ht
    have hnn : 0 ≤ Y₀ t := add_nonneg
      (mul_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (sub_nonneg.mpr ht.2)
        hd_pos.le)) hsinhd.le) (Real.cosh_pos _).le)
      (mul_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg ht.1 hd_pos.le)) hsinhd.le)
        (Real.cosh_pos _).le)
    have hsq : 1 < Y₀ t ^ 2 := by linarith only [hshell t, hnorm_pos t ht]
    nlinarith only [hnn, hsq]
  let rfn : ℝ → ℝ := fun t => Real.arcosh (Y₀ t)
  have hr_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < rfn t := fun t ht =>
    aux2 (hY₀_gt1 t ht)
  have hcosh_r : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.cosh (rfn t) = Y₀ t := fun t ht =>
    Real.cosh_arcosh (hY₀_gt1 t ht).le
  have hsinh_r : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.sinh (rfn t) = Real.sqrt (Y₁ t ^ 2 + Y₂ t ^ 2) := by
    intro t ht; have hsp : 0 < Real.sinh (rfn t) := Real.sinh_pos_iff.mpr (hr_pos t ht)
    have hsq : Real.sinh (rfn t) ^ 2 = Y₁ t ^ 2 + Y₂ t ^ 2 := by
      have := Real.cosh_sq_sub_sinh_sq (rfn t)
      rw [hcosh_r t ht] at this; linarith only [this, hshell t]
    rw [← Real.sqrt_sq hsp.le, hsq]
  have hrat_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, Y₁ t / Real.sinh (rfn t) ∈ Set.Icc (-1 : ℝ) 1 := by
    intro t ht; have hsp : 0 < Real.sinh (rfn t) := Real.sinh_pos_iff.mpr (hr_pos t ht)
    refine abs_le.mp ?_
    rw [abs_div, abs_of_pos hsp, div_le_one hsp]
    have : |Y₁ t| ^ 2 ≤ Real.sinh (rfn t) ^ 2 := by
      rw [sq_abs, hsinh_r t ht, Real.sq_sqrt (hnorm_pos t ht).le]; nlinarith only [sq_nonneg (Y₂ t)]
    nlinarith only [this, abs_nonneg (Y₁ t), hsp]
  let sfn : ℝ → ℝ := fun t => Real.arccos (Y₁ t / Real.sinh (rfn t))
  have hcos_s : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.sinh (rfn t) * Real.cos (sfn t) = Y₁ t :=
    fun t ht => by
      rw [Real.cos_arccos (hrat_mem t ht).1 (hrat_mem t ht).2,
        mul_div_cancel₀ _ (Real.sinh_pos_iff.mpr (hr_pos t ht)).ne']
  have hsin_s : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.sinh (rfn t) * Real.sin (sfn t) = Y₂ t := by
    intro t ht; have hsp : 0 < Real.sinh (rfn t) := Real.sinh_pos_iff.mpr (hr_pos t ht)
    have hY₂_nn : 0 ≤ Y₂ t := mul_nonneg (mul_nonneg
      (div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg ht.1 hd_pos.le)) hsinhd.le)
      (Real.sinh_pos_iff.mpr z₂.rad_pos).le) hsinL.le
    dsimp only [sfn]; rw [Real.sin_arccos]
    have hsq : Real.sinh (rfn t) ^ 2 = Y₁ t ^ 2 + Y₂ t ^ 2 := by
      rw [hsinh_r t ht, Real.sq_sqrt (hnorm_pos t ht).le]
    have : 1 - (Y₁ t / Real.sinh (rfn t)) ^ 2 = (Y₂ t / Real.sinh (rfn t)) ^ 2 := by
      field_simp [hsp.ne']; linarith only [hsq]
    rw [this, Real.sqrt_sq (div_nonneg hY₂_nn hsp.le), mul_div_cancel₀ _ hsp.ne']
  have hsin_sub : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.sinh (rfn t) * Real.sin (L - sfn t) = α t * Real.sinh z₁.rad * Real.sin L := by
    intro t ht; rw [Real.sin_sub]
    calc Real.sinh (rfn t) * (Real.sin L * Real.cos (sfn t) - Real.cos L * Real.sin (sfn t))
        = Real.sin L * (Real.sinh (rfn t) * Real.cos (sfn t)) -
          Real.cos L * (Real.sinh (rfn t) * Real.sin (sfn t)) := by ring
      _ = Real.sin L * Y₁ t - Real.cos L * Y₂ t := by rw [hcos_s t ht, hsin_s t ht]
      _ = α t * Real.sinh z₁.rad * Real.sin L := by dsimp only [Y₁, Y₂]; ring
  have hs_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, sfn t ∈ Set.Icc (0 : ℝ) L := by
    intro t ht; refine ⟨Real.arccos_nonneg _, ?_⟩; rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · have hr1 : rfn 1 = z₂.rad := by
        dsimp only [rfn, Y₀, α, β]; simp [hsinhd.ne', Real.arcosh_cosh z₂.rad_pos.le]
      dsimp only [sfn]; rw [hr1]
      have : Y₁ 1 / Real.sinh z₂.rad = Real.cos L := by
        simp [Y₁, α, β, hsinhd.ne', (Real.sinh_pos_iff.mpr z₂.rad_pos).ne']
      rw [this, Real.arccos_cos hL_pos.le hL_pi.le]
    · have hpos : 0 < Real.sin (L - sfn t) :=
        pos_of_mul_pos_right (by
          rw [hsin_sub t ht]
          exact mul_pos (mul_pos (div_pos (Real.sinh_pos_iff.mpr (mul_pos (sub_pos.mpr ht1)
            hd_pos)) hsinhd) (Real.sinh_pos_iff.mpr z₁.rad_pos)) hsinL)
          (Real.sinh_pos_iff.mpr (hr_pos t ht)).le
      by_contra hgt
      have hnp : Real.sin (L - sfn t) ≤ 0 := by
        have := Real.sin_nonneg_of_mem_Icc (x := -(L - sfn t))
          ⟨by linarith only [not_le.mp hgt],
            by linarith only [hL_pos, Real.arccos_le_pi (Y₁ t / Real.sinh (rfn t))]⟩
        rw [Real.sin_neg] at this; linarith only [this]
      linarith only [hpos, hnp]
  let vfn : ℝ → Link k := fun t => (1 - sfn t / L) • z₁.dir + (sfn t / L) • z₂.dir
  let γ : ℝ → HypCone Ω := fun t =>
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      { rad := rfn t, dir := vfn t, rad_pos := hr_pos t ht
        dir_mem := Ω.convex z₁.dir_mem z₂.dir_mem
          (sub_nonneg.mpr ((div_le_one hL_pos).mpr (hs_mem t ht).2))
          (div_nonneg (hs_mem t ht).1 hL_pos.le) (by ring) }
    else z₁
  have hγ0 : γ 0 = z₁ := by
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hr0 : rfn 0 = z₁.rad := by simp [rfn, Y₀, α, β, hsinhd.ne', Real.arcosh_cosh z₁.rad_pos.le]
    have hs0 : sfn 0 = 0 := by
      dsimp only [sfn]; rw [hr0]
      simp [Y₁, α, β, hsinhd.ne', (Real.sinh_pos_iff.mpr z₁.rad_pos).ne']
    simp only [γ, dif_pos h0]; cases z₁; simp [vfn, hr0, hs0]
  have hγ1 : γ 1 = z₂ := by
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hr1 : rfn 1 = z₂.rad := by simp [rfn, Y₀, α, β, hsinhd.ne', Real.arcosh_cosh z₂.rad_pos.le]
    have hs1 : sfn 1 = L := by
      dsimp only [sfn]; rw [hr1]
      simp [Y₁, α, β, hsinhd.ne', (Real.sinh_pos_iff.mpr z₂.rad_pos).ne',
        Real.arccos_cos hL_pos.le hL_pi.le]
    simp only [γ, dif_pos h1, vfn, hr1, hs1, div_self hL_pos.ne', sub_self, zero_smul, one_smul,
      zero_add]
  have hseg : ∀ z : HypCone Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < d →
      Real.sinh d * Real.cosh (hypConeDistFormula z.toProd (γ t).toProd) ≤
        Real.sinh ((1 - t) * d) * Real.cosh (hypConeDistFormula z.toProd z₁.toProd) +
        Real.sinh (t * d) * Real.cosh (hypConeDistFormula z.toProd z₂.toProd) := by
    intro z t ht _
    have hlam : sfn t / L ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (hs_mem t ht).1 hL_pos.le, (div_le_one hL_pos).mpr (hs_mem t ht).2⟩
    have hcg := aux29 hL_pos hL_pi
      (Ω.diam_lt_pi z₁.dir z₁.dir_mem z.dir z.dir_mem).le
      (Ω.diam_lt_pi z₂.dir z₂.dir_mem z.dir z.dir_mem).le hlam
    have h1e : (1 - sfn t / L) * L = L - sfn t := by field_simp [hL_pos.ne']
    have h2e : (sfn t / L) * L = sfn t := div_mul_cancel₀ _ hL_pos.ne'
    rw [show dist z₁.dir z₂.dir = L from rfl, h1e, h2e] at hcg
    have hsp : 0 < Real.sinh (rfn t) := Real.sinh_pos_iff.mpr (hr_pos t ht)
    have hmul := mul_le_mul_of_nonneg_left hcg hsp.le
    have hlhs : Real.sinh (rfn t) * ((Real.sin (L - sfn t) * Real.cos (dist z₁.dir z.dir) +
        Real.sin (sfn t) * Real.cos (dist z₂.dir z.dir)) / Real.sin L) =
        α t * Real.sinh z₁.rad * Real.cos (dist z.dir z₁.dir) +
        β t * Real.sinh z₂.rad * Real.cos (dist z.dir z₂.dir) := by
      have : Real.sinh (rfn t) * (Real.sin (L - sfn t) * Real.cos (dist z₁.dir z.dir) +
          Real.sin (sfn t) * Real.cos (dist z₂.dir z.dir)) =
          (Real.sinh (rfn t) * Real.sin (L - sfn t)) * Real.cos (dist z₁.dir z.dir) +
          (Real.sinh (rfn t) * Real.sin (sfn t)) * Real.cos (dist z₂.dir z.dir) := by ring
      rw [← mul_div_assoc, this, hsin_sub t ht, hsin_s t ht, dist_comm z₁.dir, dist_comm z₂.dir]
      dsimp only [Y₂]; field_simp [hsinL.ne']
    have hcos_comb : α t * Real.sinh z₁.rad * Real.cos (dist z.dir z₁.dir) +
        β t * Real.sinh z₂.rad * Real.cos (dist z.dir z₂.dir) ≤
        Real.sinh (rfn t) * Real.cos (dist z.dir (vfn t)) := by
      rw [dist_comm z.dir (vfn t)]; linarith only [hmul, hlhs]
    have hγt : 0 ≤ (γ t).toProd.1 := by simp only [γ, dif_pos ht]; exact (hr_pos t ht).le
    rw [aux53 z.rad_pos.le hγt,
      aux53 z.rad_pos.le z₁.rad_pos.le,
      aux53 z.rad_pos.le z₂.rad_pos.le]
    simp only [HypCone.toProd, γ, dif_pos ht]; rw [hcosh_r t ht]
    have hsz : 0 < Real.sinh z.rad := Real.sinh_pos_iff.mpr z.rad_pos
    have hstep : Real.cosh z.rad * Y₀ t -
        Real.sinh z.rad * (Real.sinh (rfn t) * Real.cos (dist z.dir (vfn t))) ≤
        α t * (Real.cosh z.rad * Real.cosh z₁.rad -
          Real.sinh z.rad * Real.sinh z₁.rad * Real.cos (dist z.dir z₁.dir)) +
        β t * (Real.cosh z.rad * Real.cosh z₂.rad -
          Real.sinh z.rad * Real.sinh z₂.rad * Real.cos (dist z.dir z₂.dir)) := by
      dsimp only [Y₀]; nlinarith only [hcos_comb, hsz]
    have hm2 := mul_le_mul_of_nonneg_left hstep hsinhd.le; dsimp only [α, β] at hm2
    have hsimp : Real.sinh d * (Real.sinh ((1 - t) * d) / Real.sinh d *
          (Real.cosh z.rad * Real.cosh z₁.rad -
            Real.sinh z.rad * Real.sinh z₁.rad * Real.cos (dist z.dir z₁.dir)) +
        Real.sinh (t * d) / Real.sinh d *
          (Real.cosh z.rad * Real.cosh z₂.rad -
            Real.sinh z.rad * Real.sinh z₂.rad * Real.cos (dist z.dir z₂.dir))) =
        Real.sinh ((1 - t) * d) * (Real.cosh z.rad * Real.cosh z₁.rad -
          Real.sinh z.rad * Real.sinh z₁.rad * Real.cos (dist z.dir z₁.dir)) +
        Real.sinh (t * d) * (Real.cosh z.rad * Real.cosh z₂.rad -
          Real.sinh z.rad * Real.sinh z₂.rad * Real.cos (dist z.dir z₂.dir)) := by
      field_simp [hsinhd.ne']
    linarith only [hm2, hsimp]
  refine ⟨γ, hγ0, hγ1, fun s hs t ht => ?_, fun z => ?_, hseg, fun t ht => ?_⟩
  · have hvd : dist (vfn s) (vfn t) = |sfn s - sfn t| := by
      rw [dist_eq_norm]
      have : vfn s - vfn t = ((sfn s - sfn t) / L) • (z₂.dir - z₁.dir) := by
        dsimp only [vfn]; module
      rw [this, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hL_pos, ← dist_eq_norm,
        dist_comm z₂.dir, div_mul_cancel₀ _ hL_pos.ne']
    have hhc : Real.cosh (hypConeDistFormula (γ s).toProd (γ t).toProd) =
        Real.cosh (|s - t| * d) := by
      rw [aux53 (by simp only [γ, HypCone.toProd, Set.mem_Icc, hs.1, hs.2,
        and_self, ↓reduceDIte]; exact (hr_pos s hs).le)
        (by simp only [γ, HypCone.toProd, Set.mem_Icc, ht.1, ht.2, and_self,
          ↓reduceDIte]; exact (hr_pos t ht).le)]
      simp only [HypCone.toProd, γ, dif_pos hs, dif_pos ht]
      rw [hcosh_r s hs, hcosh_r t ht, hvd, Real.cos_abs, Real.cos_sub]
      have : Real.sinh (rfn s) * Real.sinh (rfn t) *
          (Real.cos (sfn s) * Real.cos (sfn t) + Real.sin (sfn s) * Real.sin (sfn t)) =
          (Real.sinh (rfn s) * Real.cos (sfn s)) * (Real.sinh (rfn t) * Real.cos (sfn t)) +
          (Real.sinh (rfn s) * Real.sin (sfn s)) * (Real.sinh (rfn t) * Real.sin (sfn t)) := by ring
      rw [this, hcos_s s hs, hcos_s t ht, hsin_s s hs, hsin_s t ht]; have hm := hmink s t
      rw [show Y₀ s * Y₀ t - (Y₁ s * Y₁ t + Y₂ s * Y₂ t) =
          Y₀ s * Y₀ t - Y₁ s * Y₁ t - Y₂ s * Y₂ t by ring, hm, ← Real.cosh_abs,
        abs_mul, abs_of_pos hd_pos]
    exact aux3
      (Real.arcosh_nonneg (le_trans (Real.one_le_cosh _) (aux52
        (γ s).rad_pos.le (γ t).rad_pos.le)))
      (mul_nonneg (abs_nonneg _) hd_pos.le) hhc
  · have hs := hseg z (1 / 2) ⟨by norm_num, by norm_num⟩ hd_pos
    have hsh : Real.sinh d = 2 * Real.sinh (d / 2) * Real.cosh (d / 2) := by
      conv_lhs => rw [show d = 2 * (d / 2) by ring, Real.sinh_two_mul]
    have h12 : (1 - (1 / 2 : ℝ)) * d = d / 2 := by ring
    have h22 : (1 / 2 : ℝ) * d = d / 2 := by ring
    rw [hsh, h12, h22] at hs
    have hsp : 0 < Real.sinh (d / 2) := Real.sinh_pos_iff.mpr (half_pos hd_pos)
    nlinarith only [hs, hsp]
  · have hα_nn : 0 ≤ α t := div_nonneg
      (Real.sinh_nonneg_iff.mpr (mul_nonneg (sub_nonneg.mpr ht.2) hd_pos.le)) hsinhd.le
    have hβ_nn : 0 ≤ β t := div_nonneg
      (Real.sinh_nonneg_iff.mpr (mul_nonneg ht.1 hd_pos.le)) hsinhd.le
    refine ⟨sfn t / L, ⟨div_nonneg (hs_mem t ht).1 hL_pos.le,
      (div_le_one hL_pos).mpr (hs_mem t ht).2⟩, by simp [γ, ht.1, ht.2, vfn], ?_,
      fun u ε hu1 hu2 _ h1 h2 => ?_⟩
    · simp only [γ, dif_pos ht]
      have hab1 : α t + β t ≤ 1 := by
        dsimp only [α, β]; rw [← add_div, div_le_one hsinhd]
        have ha : Real.sinh ((1 - t) * d) + Real.sinh (t * d) =
            2 * Real.sinh (d / 2) * Real.cosh ((1 / 2 - t) * d) := by
          rw [show (1 - t) * d = d / 2 + (1 / 2 - t) * d by ring,
            show t * d = d / 2 - (1 / 2 - t) * d by ring, Real.sinh_add, Real.sinh_sub]; ring
        have hb : Real.sinh d = 2 * Real.sinh (d / 2) * Real.cosh (d / 2) := by
          conv_lhs => rw [show d = 2 * (d / 2) by ring, Real.sinh_two_mul]
        have hc : Real.cosh ((1 / 2 - t) * d) ≤ Real.cosh (d / 2) := Real.cosh_le_cosh.mpr (by
          rw [abs_mul, abs_of_pos hd_pos, abs_of_pos (half_pos hd_pos)]
          have : |1 / 2 - t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
          nlinarith only [this, hd_pos])
        nlinarith only [ha, hb, hc, Real.sinh_pos_iff.mpr (half_pos hd_pos)]
      let M : ℝ := max z₁.rad z₂.rad; have hM : 0 < M := lt_of_lt_of_le z₁.rad_pos (le_max_left _ _)
      have hc1 : Real.cosh z₁.rad ≤ Real.cosh M := Real.cosh_le_cosh.mpr
        (by rw [abs_of_pos z₁.rad_pos, abs_of_pos hM]; exact le_max_left _ _)
      have hc2 : Real.cosh z₂.rad ≤ Real.cosh M := Real.cosh_le_cosh.mpr
        (by rw [abs_of_pos z₂.rad_pos, abs_of_pos hM]; exact le_max_right _ _)
      have hcle : Real.cosh (rfn t) ≤ Real.cosh M := by
        rw [hcosh_r t ht]; dsimp only [Y₀]
        nlinarith only [hc1, hc2, hα_nn, hβ_nn, hab1, Real.cosh_pos M]
      have := Real.cosh_le_cosh.mp hcle
      rwa [abs_of_pos (hr_pos t ht), abs_of_pos hM] at this
    · simp only [γ, dif_pos ht]; rw [hcosh_r t ht]
      have hlam : sfn t / L ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (hs_mem t ht).1 hL_pos.le, (div_le_one hL_pos).mpr (hs_mem t ht).2⟩
      have hcg := aux29 hL_pos hL_pi hu1 hu2 hlam
      rw [show dist z₁.dir z₂.dir = L from rfl,
        show (1 - sfn t / L) * L = L - sfn t by field_simp [hL_pos.ne'],
        div_mul_cancel₀ _ hL_pos.ne'] at hcg
      have hm := mul_le_mul_of_nonneg_left hcg (Real.sinh_pos_iff.mpr (hr_pos t ht)).le
      have hl : Real.sinh (rfn t) * ((Real.sin (L - sfn t) * Real.cos (dist z₁.dir u) +
          Real.sin (sfn t) * Real.cos (dist z₂.dir u)) / Real.sin L) =
          α t * (Real.sinh z₁.rad * Real.cos (dist z₁.dir u)) +
          β t * (Real.sinh z₂.rad * Real.cos (dist z₂.dir u)) := by
        rw [← mul_div_assoc, show Real.sinh (rfn t) *
            (Real.sin (L - sfn t) * Real.cos (dist z₁.dir u) +
              Real.sin (sfn t) * Real.cos (dist z₂.dir u)) =
            (Real.sinh (rfn t) * Real.sin (L - sfn t)) * Real.cos (dist z₁.dir u) +
            (Real.sinh (rfn t) * Real.sin (sfn t)) * Real.cos (dist z₂.dir u) by ring,
          hsin_sub t ht, hsin_s t ht]; dsimp only [Y₂]; field_simp [hsinL.ne']
      dsimp only [Y₀]; nlinarith only [hm, hl, h1, h2, hα_nn, hβ_nn]

private lemma aux55 {k : ℕ} {Ω : AdmissibleLink k} (z : HypCone Ω) :
    hypConeDistFormula z.toProd z.toProd = 0 := by
  unfold hypConeDistFormula HypCone.toProd; simp only [dist_self, Real.cos_zero, mul_one]
  rw [show Real.cosh z.rad * Real.cosh z.rad - Real.sinh z.rad * Real.sinh z.rad = 1 by
    linear_combination Real.cosh_sq_sub_sinh_sq z.rad, arcosh_one]

private lemma aux56 {k : ℕ} {Ω : AdmissibleLink k} (z₁ z₂ : HypCone Ω) :
    hypConeDistFormula z₁.toProd z₂.toProd = hypConeDistFormula z₂.toProd z₁.toProd := by
  unfold hypConeDistFormula HypCone.toProd; rw [dist_comm]; congr 1; ring

private lemma aux57 {k : ℕ} {Ω : AdmissibleLink k} {z₁ z₂ : HypCone Ω}
    (h : hypConeDistFormula z₁.toProd z₂.toProd = 0) : z₁ = z₂ := by
  have hc : Real.cosh (hypConeDistFormula z₁.toProd z₂.toProd) = 1 := by rw [h, Real.cosh_zero]
  rw [aux53 z₁.rad_pos.le z₂.rad_pos.le] at hc
  have hsub : Real.cosh (z₁.rad - z₂.rad) ≤ 1 := by
    have := aux52 (θ := dist z₁.dir z₂.dir) z₁.rad_pos.le z₂.rad_pos.le
    unfold HypCone.toProd at hc; linarith only [this, hc]
  have hrad : z₁.rad = z₂.rad := sub_eq_zero.mp (aux4
    (le_antisymm hsub (Real.one_le_cosh _)))
  have hcos1 : Real.cos (dist z₁.dir z₂.dir) = 1 := by
    unfold HypCone.toProd at hc; rw [hrad] at hc; have hcs := Real.cosh_sq_sub_sinh_sq z₂.rad
    have hsp : 0 < Real.sinh z₂.rad ^ 2 := sq_pos_of_pos (Real.sinh_pos_iff.mpr z₂.rad_pos)
    nlinarith only [hc, hcs, hsp]
  have hdir : z₁.dir = z₂.dir := dist_eq_zero.mp (by
    rw [← Real.arccos_cos dist_nonneg (Ω.diam_lt_pi z₁.dir z₁.dir_mem z₂.dir z₂.dir_mem).le,
      hcos1, Real.arccos_one])
  cases z₁; cases z₂; simp_all

private lemma aux58 {k : ℕ} {Ω : AdmissibleLink k} (z₁ z₂ z₃ : HypCone Ω) :
    hypConeDistFormula z₁.toProd z₃.toProd ≤
      hypConeDistFormula z₁.toProd z₂.toProd + hypConeDistFormula z₂.toProd z₃.toProd := by
  let a : ℝ := hypConeDistFormula z₂.toProd z₁.toProd
  let b : ℝ := hypConeDistFormula z₂.toProd z₃.toProd
  let c : ℝ := hypConeDistFormula z₁.toProd z₃.toProd
  have ha : 0 ≤ a := Real.arcosh_nonneg (le_trans (Real.one_le_cosh _)
    (aux52 z₂.rad_pos.le z₁.rad_pos.le))
  have hb : 0 ≤ b := Real.arcosh_nonneg (le_trans (Real.one_le_cosh _)
    (aux52 z₂.rad_pos.le z₃.rad_pos.le))
  have hc : 0 ≤ c := Real.arcosh_nonneg (le_trans (Real.one_le_cosh _)
    (aux52 z₁.rad_pos.le z₃.rad_pos.le))
  rw [aux56 z₁ z₂]
  change c ≤ a + b
  by_cases hc0 : c = 0
  · linarith only [hc0, ha, hb]
  have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  by_cases ha0 : a = 0
  · have h1 : z₂ = z₁ := aux57 ha0
    subst h1; change b ≤ a + b; linarith only [ha]
  by_cases hb0 : b = 0
  · have h2 : z₂ = z₃ := aux57 hb0
    subst h2; change hypConeDistFormula z₁.toProd z₂.toProd ≤ a + b
    rw [aux56 z₁ z₂]; linarith only [hb]
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  by_contra hgt
  have hab_lt : a + b < c := not_le.mp hgt
  obtain ⟨γ, _, _, _, _, hseg, _⟩ := aux54 z₁ z₃
  let t : ℝ := a / (a + b); have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha hab_pos.le, (div_le_one hab_pos).mpr (by linarith only [hb])⟩
  have hineq := hseg z₂ t ht hc_pos
  have h1_le : 1 ≤ Real.cosh (hypConeDistFormula z₂.toProd (γ t).toProd) := Real.one_le_cosh _
  have hle1 : Real.sinh c ≤
      Real.sinh ((1 - t) * c) * Real.cosh a + Real.sinh (t * c) * Real.cosh b := by
    have := mul_le_mul_of_nonneg_left h1_le (Real.sinh_pos_iff.mpr hc_pos).le
    linarith only [this, hineq]
  have hadd_id : Real.sinh c = Real.sinh ((1 - t) * c) * Real.cosh (t * c) +
      Real.sinh (t * c) * Real.cosh ((1 - t) * c) := by
    conv_lhs => rw [show c = (1 - t) * c + t * c by ring, Real.sinh_add]
    ring
  have ha_lt : a < t * c := by
    have : a = t * (a + b) := by dsimp only [t]; field_simp [hab_pos.ne']
    conv_lhs => rw [this]
    exact mul_lt_mul_of_pos_left hab_lt (div_pos ha_pos hab_pos)
  have hb_lt : b < (1 - t) * c := by
    have h1t : 1 - t = b / (a + b) := by dsimp only [t]; field_simp [hab_pos.ne']; ring
    have : b = (1 - t) * (a + b) := by rw [h1t]; field_simp [hab_pos.ne']
    conv_lhs => rw [this]
    exact mul_lt_mul_of_pos_left hab_lt (h1t ▸ div_pos hb_pos hab_pos)
  have hca : Real.cosh a < Real.cosh (t * c) :=
    (Real.cosh_lt_cosh).mpr (by rwa [abs_of_pos ha_pos, abs_of_pos (lt_trans ha_pos ha_lt)])
  have hcb : Real.cosh b < Real.cosh ((1 - t) * c) :=
    (Real.cosh_lt_cosh).mpr (by rwa [abs_of_pos hb_pos, abs_of_pos (lt_trans hb_pos hb_lt)])
  have hs1 : 0 < Real.sinh ((1 - t) * c) := Real.sinh_pos_iff.mpr (lt_trans hb_pos hb_lt)
  have hs2 : 0 < Real.sinh (t * c) := Real.sinh_pos_iff.mpr (lt_trans ha_pos ha_lt)
  nlinarith only [hle1, hadd_id, hca, hcb, hs1, hs2]

/-- Metric-space axioms (identity, symmetry, triangle inequality, and separation) for the closed-
form hyperbolic warped-cone distance `hypConeDistFormula` on `HypCone Ω`. -/
theorem hypCone_metric_axioms {k : ℕ} (Ω : AdmissibleLink k) :
    (∀ z : HypCone Ω, hypConeDistFormula z.toProd z.toProd = 0) ∧
    (∀ z₁ z₂ : HypCone Ω,
      hypConeDistFormula z₁.toProd z₂.toProd = hypConeDistFormula z₂.toProd z₁.toProd) ∧
    (∀ z₁ z₂ z₃ : HypCone Ω, hypConeDistFormula z₁.toProd z₃.toProd ≤
      hypConeDistFormula z₁.toProd z₂.toProd + hypConeDistFormula z₂.toProd z₃.toProd) ∧
    (∀ {z₁ z₂ : HypCone Ω}, hypConeDistFormula z₁.toProd z₂.toProd = 0 → z₁ = z₂) :=
  ⟨aux55, aux56, aux58, aux57⟩

/-- Intrinsic hyperbolic warped-cone metric space instance on `HypCone Ω`. -/
instance hypConeMetricSpace {k : ℕ} (Ω : AdmissibleLink k) : MetricSpace (HypCone Ω) where
  dist z₁ z₂ := hypConeDistFormula z₁.toProd z₂.toProd
  dist_self := (hypCone_metric_axioms Ω).1
  dist_comm := (hypCone_metric_axioms Ω).2.1
  dist_triangle := (hypCone_metric_axioms Ω).2.2.1
  eq_of_dist_eq_zero := (hypCone_metric_axioms Ω).2.2.2

private def aux59 {k : ℕ} (Ω : AdmissibleLink k) :
    HypCone Ω ≃ₜ ConeDomain Ω.carrier where
  toFun z := ⟨z.toProd, Set.mem_prod.mpr ⟨z.rad_pos, z.dir_mem⟩⟩
  invFun p := ⟨p.1.1, p.1.2, (Set.mem_prod.mp p.2).1, (Set.mem_prod.mp p.2).2⟩
  left_inv z := by cases z; rfl
  right_inv p := by rcases p with ⟨⟨r, v⟩, _⟩; rfl
  continuous_toFun := by
    have hrad_le : ∀ w z : HypCone Ω, |w.rad - z.rad| ≤ dist w z := fun w z => by
      have hc : Real.cosh |w.rad - z.rad| ≤ Real.cosh (dist w z) := by
        rw [Real.cosh_abs]
        exact (aux53 (z₁ := w.toProd) (z₂ := z.toProd)
          w.rad_pos.le z.rad_pos.le).symm ▸ aux52 w.rad_pos.le z.rad_pos.le
      have hle := Real.cosh_le_cosh.mp hc; rwa [abs_abs, abs_of_nonneg dist_nonneg] at hle
    have hrad_c : Continuous (fun z : HypCone Ω => z.rad) :=
      Metric.continuous_iff.mpr fun z ε hε => ⟨ε, hε, fun w hw => by
        rw [Real.dist_eq]; exact lt_of_le_of_lt (hrad_le w z) hw⟩
    refine Continuous.subtype_mk (Continuous.prodMk hrad_c ?_) _
    refine continuous_iff_continuousAt.mpr fun z => Metric.continuousAt_iff.mpr fun ε hε => ?_
    have hcos_tend : Filter.Tendsto (fun w : HypCone Ω => Real.cos (dist w.dir z.dir))
        (nhds z) (nhds 1) := by
      have hform : ∀ w : HypCone Ω, Real.cos (dist w.dir z.dir) =
          (Real.cosh w.rad * Real.cosh z.rad - Real.cosh (dist w z)) /
            (Real.sinh w.rad * Real.sinh z.rad) := fun w => by
        have hc := aux53 (z₁ := w.toProd) (z₂ := z.toProd)
          w.rad_pos.le z.rad_pos.le
        have hc' : Real.cosh (dist w z) = Real.cosh w.rad * Real.cosh z.rad -
            Real.sinh w.rad * Real.sinh z.rad * Real.cos (dist w.dir z.dir) := hc
        have hne : Real.sinh w.rad * Real.sinh z.rad ≠ 0 :=
          (mul_pos (Real.sinh_pos_iff.mpr w.rad_pos) (Real.sinh_pos_iff.mpr z.rad_pos)).ne'
        rw [eq_div_iff hne]; linarith only [hc']
      have hsz : Real.sinh z.rad ≠ 0 := (Real.sinh_pos_iff.mpr z.rad_pos).ne'
      have ht : Filter.Tendsto
          (fun w : HypCone Ω => (Real.cosh w.rad * Real.cosh z.rad - Real.cosh (dist w z)) /
            (Real.sinh w.rad * Real.sinh z.rad))
          (nhds z) (nhds ((Real.cosh z.rad * Real.cosh z.rad - Real.cosh (dist z z)) /
            (Real.sinh z.rad * Real.sinh z.rad))) :=
        (((Real.continuous_cosh.comp hrad_c).mul continuous_const).sub
          (Real.continuous_cosh.comp (continuous_id.dist
            continuous_const))).continuousAt.tendsto.div
          (((Real.continuous_sinh.comp hrad_c).mul continuous_const).continuousAt.tendsto)
          (mul_ne_zero hsz hsz)
      have hval : (Real.cosh z.rad * Real.cosh z.rad - Real.cosh (dist z z)) /
          (Real.sinh z.rad * Real.sinh z.rad) = 1 := by
        rw [dist_self, Real.cosh_zero]; rw [div_eq_one_iff_eq (mul_ne_zero hsz hsz)]
        linear_combination Real.cosh_sq_sub_sinh_sq z.rad
      rw [hval] at ht; exact ht.congr fun w => (hform w).symm
    have hd_tend : Filter.Tendsto (fun w : HypCone Ω => dist w.dir z.dir) (nhds z) (nhds 0) := by
      have ht := Real.continuous_arccos.continuousAt.tendsto.comp hcos_tend
      rw [Real.arccos_one] at ht
      exact ht.congr fun w =>
        Real.arccos_cos dist_nonneg (Ω.diam_lt_pi w.dir w.dir_mem z.dir z.dir_mem).le
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hd_tend (Metric.ball_mem_nhds 0 hε))
    exact ⟨δ, hδ, fun w hw => by
      have := Metric.mem_ball.mp (hsub hw)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at this⟩
  continuous_invFun := by
    refine continuous_iff_continuousAt.mpr fun p => Metric.continuousAt_iff.mpr fun ε hε => ?_
    let g : ConeDomain Ω.carrier → ℝ := fun q => hypConeDistFormula q.1 p.1
    have hg_cont : Continuous g := by
      unfold g hypConeDistFormula
      have hc1 : Continuous (fun q : ConeDomain Ω.carrier => q.1.1) :=
        continuous_fst.comp continuous_subtype_val
      have hc2 : Continuous (fun q : ConeDomain Ω.carrier => q.1.2) :=
        continuous_snd.comp continuous_subtype_val
      exact aux5 (by fun_prop) fun q =>
        le_trans (Real.one_le_cosh _) (aux52 q.2.1.le p.2.1.le)
    have hgp : g p = 0 := by
      unfold g hypConeDistFormula; simp only [dist_self, Real.cos_zero, mul_one]
      rw [show Real.cosh p.1.1 * Real.cosh p.1.1 - Real.sinh p.1.1 * Real.sinh p.1.1 = 1 by
        linear_combination Real.cosh_sq_sub_sinh_sq p.1.1, arcosh_one]
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt ε hε
    refine ⟨δ, hδ, fun {q} hq => ?_⟩
    have hlt := h hq
    have hnn : 0 ≤ g q := Real.arcosh_nonneg (le_trans (Real.one_le_cosh _)
      (aux52 (Set.mem_prod.mp q.2).1.le (Set.mem_prod.mp p.2).1.le))
    rwa [hgp, Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt

private lemma aux60 {k : ℕ} (Ω : AdmissibleLink k) :
    HasCATNegOneComparison (HypCone Ω) ∧ HasCATZeroComparison (HypCone Ω) ∧
    IsUniquelyGeodesic (HypCone Ω) ∧ LocallyCompactSpace (HypCone Ω) ∧
    ContractibleSpace (HypCone Ω) ∧ SimplyConnectedSpace (HypCone Ω) ∧
    ¬ CompleteSpace (HypCone Ω) := by
  have hcat1 : HasCATNegOneComparison (HypCone Ω) := fun x y => by
    obtain ⟨γ, h0, h1, hiso, hmid, _, _⟩ := aux54 x y
    exact ⟨γ, h0, h1, hiso, hmid⟩
  have hcat0 : HasCATZeroComparison (HypCone Ω) := aux12 hcat1
  have hug : IsUniquelyGeodesic (HypCone Ω) := (aux15 hcat0).1
  have hopen : IsOpen (ConeDomain Ω.carrier) := isOpen_Ioi.prod Ω.isOpen
  have hlc : LocallyCompactSpace (HypCone Ω) :=
    (hopen.isOpenEmbedding_subtypeVal.comp (aux59 Ω).isOpenEmbedding)
      |>.locallyCompactSpace
  have hcontr_dom : ContractibleSpace (ConeDomain Ω.carrier) := aux46 Ω
  have hcontr : ContractibleSpace (HypCone Ω) :=
    @Homeomorph.contractibleSpace _ _ _ _ hcontr_dom (aux59 Ω)
  have hsc : SimplyConnectedSpace (HypCone Ω) := @SimplyConnectedSpace.ofContractible _ _ hcontr
  have hnot_comp : ¬ CompleteSpace (HypCone Ω) := by
    intro hcomp; obtain ⟨v₀, hv₀⟩ := Ω.nonempty
    let seq : ℕ → HypCone Ω := fun n => ⟨1 / ((n : ℝ) + 1), v₀, by positivity, hv₀⟩
    have hdist_seq : ∀ n m : ℕ,
        dist (seq n) (seq m) = |1 / ((n : ℝ) + 1) - 1 / ((m : ℝ) + 1)| := fun n m => by
      have hc : Real.cosh (dist (seq n) (seq m)) =
          Real.cosh |1 / ((n : ℝ) + 1) - 1 / ((m : ℝ) + 1)| := by
        exact (aux53 (z₁ := (seq n).toProd) (z₂ := (seq m).toProd)
          (seq n).rad_pos.le (seq m).rad_pos.le).trans (by
          simp only [HypCone.toProd, seq, dist_self, Real.cos_zero, mul_one, ← Real.cosh_sub,
            Real.cosh_abs])
      exact aux3 dist_nonneg (abs_nonneg _) hc
    have hcauchy : CauchySeq seq := by
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 :=
        ℝ)) (ε / 2)
        (half_pos hε)
      refine ⟨N, fun n hn m hm => ?_⟩
      have h1 : |1 / ((n : ℝ) + 1)| < ε / 2 := by simpa only [Real.dist_eq, sub_zero] using hN n hn
      have h2 : |1 / ((m : ℝ) + 1)| < ε / 2 := by simpa only [Real.dist_eq, sub_zero] using hN m hm
      have hp1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hp2 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      rw [abs_of_pos hp1] at h1; rw [abs_of_pos hp2] at h2; rw [hdist_seq, abs_lt]
      exact ⟨by linarith only [h1, h2, hp1, hp2], by linarith only [h1, h2, hp1, hp2]⟩
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hrad_lim : Filter.Tendsto (fun n : ℕ => (seq n).rad) Filter.atTop (nhds z.rad) :=
      ((continuous_fst.comp continuous_subtype_val).comp
        (aux59 Ω).continuous).continuousAt.tendsto.comp hz
    exact z.rad_pos.ne' (tendsto_nhds_unique hrad_lim (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 :=
      ℝ)))
  exact ⟨hcat1, hcat0, hug, hlc, hcontr, hsc, hnot_comp⟩

private lemma aux61 {n : ℕ} (x y : Hyperboloid n) :
    1 ≤ x.time * y.time - inner ℝ x.space y.space := by
  have hx1 : 1 ≤ x.time := by
    have : 1 ≤ x.time ^ 2 := by nlinarith only [x.on_shell, sq_nonneg ‖x.space‖]
    nlinarith only [this, x.time_pos]
  have hy1 : 1 ≤ y.time := by
    have : 1 ≤ y.time ^ 2 := by nlinarith only [y.on_shell, sq_nonneg ‖y.space‖]
    nlinarith only [this, y.time_pos]
  have hcs : inner ℝ x.space y.space ^ 2 ≤ (x.time ^ 2 - 1) * (y.time ^ 2 - 1) := by
    have h1 : inner ℝ x.space y.space ^ 2 ≤ (‖x.space‖ * ‖y.space‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    nlinarith only [h1, x.on_shell, y.on_shell]
  have hle : (x.time ^ 2 - 1) * (y.time ^ 2 - 1) ≤ (x.time * y.time - 1) ^ 2 := by
    nlinarith only [sq_nonneg (x.time - y.time)]
  by_cases hi : inner ℝ x.space y.space ≤ 0
  · nlinarith only [hx1, hy1, hi]
  · have hnn : 0 ≤ x.time * y.time - 1 := by nlinarith only [hx1, hy1]
    have hle' := (abs_le_of_sq_le_sq' (le_trans hcs hle) hnn).2; linarith only [hle']

private lemma aux62 {n : ℕ} {x y : Hyperboloid n}
    (h : Real.arcosh (x.time * y.time - inner ℝ x.space y.space) = 0) : x = y := by
  have hc : x.time * y.time - inner ℝ x.space y.space = 1 := by
    have := congr_arg Real.cosh h
    rwa [Real.cosh_arcosh (aux61 x y), Real.cosh_zero] at this
  have hcs : inner ℝ x.space y.space ≤ ‖x.space‖ * ‖y.space‖ :=
    le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
  have ht_eq : x.time = y.time := by
    have h1 : inner ℝ x.space y.space ^ 2 ≤ (x.time ^ 2 - 1) * (y.time ^ 2 - 1) := by
      have : inner ℝ x.space y.space ^ 2 ≤ (‖x.space‖ * ‖y.space‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      nlinarith only [this, x.on_shell, y.on_shell]
    have h2 : (x.time - y.time) ^ 2 ≤ 0 := by nlinarith only [h1, hc]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _)))
  have hs_eq : x.space = y.space := by
    have : ‖x.space - y.space‖ ^ 2 = 0 := by
      rw [@norm_sub_sq_real (Link n)]; nlinarith only [x.on_shell, y.on_shell, hc, ht_eq]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp this))
  cases x; cases y; simp_all

private lemma aux63 {n : ℕ} (x y : Hyperboloid n) :
    let hd := fun a b : Hyperboloid n => Real.arcosh (a.time * b.time - inner ℝ a.space b.space)
    ∃ γ : ℝ → Hyperboloid n, γ 0 = x ∧ γ 1 = y ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, hd (γ s) (γ t) = |s - t| * hd x y) ∧
      (∀ z : Hyperboloid n,
        2 * Real.cosh (hd x y / 2) * Real.cosh (hd z (γ (1 / 2))) ≤
          Real.cosh (hd z x) + Real.cosh (hd z y)) ∧
      (∀ z : Hyperboloid n, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < hd x y →
        Real.sinh (hd x y) * Real.cosh (hd z (γ t)) =
          Real.sinh ((1 - t) * hd x y) * Real.cosh (hd z x) +
          Real.sinh (t * hd x y) * Real.cosh (hd z y)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ lam ∈ Set.Icc (0 : ℝ) 1,
        (γ t).time⁻¹ • (γ t).space =
          (1 - lam) • (x.time⁻¹ • x.space) + lam • (y.time⁻¹ • y.space)) := by
  intro hd
  let d : ℝ := hd x y; have hd_nn : 0 ≤ d := Real.arcosh_nonneg (aux61 x y)
  have hcd : Real.cosh d = x.time * y.time - inner ℝ x.space y.space :=
    Real.cosh_arcosh (aux61 x y)
  by_cases hd0 : d = 0
  · have hxy : x = y := aux62 hd0
    subst hxy
    refine ⟨fun _ => x, rfl, rfl, fun s _ t _ => ?_, fun z => ?_,
      fun _ _ _ hp => absurd hd0 hp.ne', fun _ _ => ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩
    · change d = |s - t| * d; rw [hd0, mul_zero]
    · change 2 * Real.cosh (d / 2) * Real.cosh (hd z x) ≤ Real.cosh (hd z x) + Real.cosh (hd z x)
      rw [hd0, zero_div, Real.cosh_zero]; linarith only []
  have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
  have hsd : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hd_pos
  let α : ℝ → ℝ := fun t => Real.sinh ((1 - t) * d) / Real.sinh d
  let β : ℝ → ℝ := fun t => Real.sinh (t * d) / Real.sinh d
  have hαβ : ∀ s t : ℝ,
      α s * α t + β s * β t + (α s * β t + β s * α t) * Real.cosh d = Real.cosh ((s - t) * d) := by
    intro s t; dsimp only [α, β]
    have hn : Real.sinh ((1 - s) * d) * Real.sinh ((1 - t) * d) +
        Real.sinh (s * d) * Real.sinh (t * d) +
        (Real.sinh ((1 - s) * d) * Real.sinh (t * d) +
          Real.sinh (s * d) * Real.sinh ((1 - t) * d)) * Real.cosh d =
        Real.cosh ((s - t) * d) * Real.sinh d ^ 2 := by
      rw [show (1 - s) * d = d - s * d by ring, show (1 - t) * d = d - t * d by ring,
        show (s - t) * d = s * d - t * d by ring, Real.sinh_sub, Real.sinh_sub, Real.cosh_sub]
      linear_combination -Real.sinh (s * d) * Real.sinh (t * d) * Real.cosh_sq_sub_sinh_sq d
    field_simp [hsd.ne']; simp only [mul_comm d] at hn ⊢; linarith only [hn]
  let γ : ℝ → Hyperboloid n := fun t =>
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      { time := α t * x.time + β t * y.time, space := α t • x.space + β t • y.space
        time_pos := by
          have ha : 0 ≤ α t := div_nonneg (Real.sinh_nonneg_iff.mpr
            (mul_nonneg (sub_nonneg.mpr ht.2) hd_pos.le)) hsd.le
          have hb : 0 ≤ β t := div_nonneg (Real.sinh_nonneg_iff.mpr
            (mul_nonneg ht.1 hd_pos.le)) hsd.le
          rcases eq_or_lt_of_le ht.1 with rfl | htp
          · simp [α, β, hsd.ne', x.time_pos]
          · have hbp : 0 < β t := div_pos (Real.sinh_pos_iff.mpr (mul_pos htp hd_pos)) hsd
            exact add_pos_of_nonneg_of_pos (mul_nonneg ha x.time_pos.le) (mul_pos hbp y.time_pos)
        on_shell := by
          rw [@norm_add_sq_real (Link n), norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
          have h0 := hαβ t t; simp only [sub_self, zero_mul, Real.cosh_zero] at h0; rw [hcd] at h0
          linear_combination α t ^ 2 * x.on_shell + β t ^ 2 * y.on_shell + h0 }
    else x
  have hγ0 : γ 0 = x := by
    simp only [γ, Set.mem_Icc, le_refl, zero_le_one, and_self, ↓reduceDIte]
    cases x; simp [α, β, hsd.ne']
  have hγ1 : γ 1 = y := by
    simp only [γ, Set.mem_Icc, zero_le_one, le_refl, and_self, ↓reduceDIte]
    cases y; simp [α, β, hsd.ne']
  have hlin : ∀ z : Hyperboloid n, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < d →
      Real.sinh d * Real.cosh (hd z (γ t)) =
        Real.sinh ((1 - t) * d) * Real.cosh (hd z x) + Real.sinh (t * d) * Real.cosh (hd z y) := by
    intro z t ht _
    dsimp only [hd]
    rw [Real.cosh_arcosh (aux61 z (γ t)),
      Real.cosh_arcosh (aux61 z x),
      Real.cosh_arcosh (aux61 z y)]
    simp only [γ, dif_pos ht, inner_add_right, real_inner_smul_right, α, β]
    field_simp [hsd.ne']; ring
  refine ⟨γ, hγ0, hγ1, fun s hs t ht => ?_, fun z => ?_, hlin, fun t ht => ?_⟩
  · refine aux3 (Real.arcosh_nonneg (aux61 _ _))
      (mul_nonneg (abs_nonneg _) hd_pos.le) ?_
    rw [Real.cosh_arcosh (aux61 _ _)]
    simp only [γ, dif_pos hs, dif_pos ht, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm x.space y.space]
    have h0 := hαβ s t; rw [hcd] at h0
    have hrew : Real.cosh ((s - t) * d) = Real.cosh (|s - t| * d) := by
      rw [← Real.cosh_abs, abs_mul, abs_of_pos hd_pos]
    rw [← hrew]
    linear_combination α s * α t * x.on_shell + β s * β t * y.on_shell + h0
  · have h := hlin z (1 / 2) ⟨by norm_num, by norm_num⟩ hd_pos
    have h2 : Real.sinh d = 2 * Real.sinh (d / 2) * Real.cosh (d / 2) := by
      conv_lhs => rw [show d = 2 * (d / 2) by ring, Real.sinh_two_mul]
    rw [h2, show (1 - (1 / 2 : ℝ)) * d = d / 2 by ring, show (1 / 2 : ℝ) * d = d / 2 by ring] at h
    have hsp := Real.sinh_pos_iff.mpr (half_pos hd_pos)
    exact le_of_eq (mul_left_cancel₀ hsp.ne' (by linarith only [h]))
  · have ha : 0 ≤ α t * x.time := mul_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr
      (mul_nonneg (sub_nonneg.mpr ht.2) hd_pos.le)) hsd.le) x.time_pos.le
    have hb : 0 ≤ β t * y.time := mul_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr
      (mul_nonneg ht.1 hd_pos.le)) hsd.le) y.time_pos.le
    let den : ℝ := α t * x.time + β t * y.time
    have hden : 0 < den := by have hp := (γ t).time_pos; simpa only [γ, dif_pos ht] using hp
    refine ⟨β t * y.time / den, ⟨div_nonneg hb hden.le, (div_le_one hden).mpr (by
      dsimp only [den]; linarith only [ha])⟩, ?_⟩
    have h1l : 1 - β t * y.time / den = α t * x.time / den := by
      rw [eq_div_iff hden.ne']; field_simp [hden.ne']; dsimp only [den]; ring
    simp only [γ, dif_pos ht, h1l, smul_add, smul_smul]
    change (den⁻¹ * α t) • x.space + (den⁻¹ * β t) • y.space = _
    congr 2 <;> [field_simp [hden.ne', x.time_pos.ne']; field_simp [hden.ne', y.time_pos.ne']]

private lemma aux64 {n : ℕ} (x : Hyperboloid n) :
    Real.arcosh (x.time * x.time - inner ℝ x.space x.space) = 0 := by
  rw [real_inner_self_eq_norm_sq, ← sq, x.on_shell, arcosh_one]

private lemma aux65 {n : ℕ} (x y : Hyperboloid n) :
    Real.arcosh (x.time * y.time - inner ℝ x.space y.space) =
      Real.arcosh (y.time * x.time - inner ℝ y.space x.space) := by
  rw [mul_comm, real_inner_comm]

private lemma aux66 {n : ℕ} (x y z : Hyperboloid n) :
    Real.arcosh (x.time * z.time - inner ℝ x.space z.space) ≤
      Real.arcosh (x.time * y.time - inner ℝ x.space y.space) +
      Real.arcosh (y.time * z.time - inner ℝ y.space z.space) := by
  let hd := fun a b : Hyperboloid n => Real.arcosh (a.time * b.time - inner ℝ a.space b.space)
  let a := hd y x; let b := hd y z; let c := hd x z
  have ha : 0 ≤ a := Real.arcosh_nonneg (aux61 y x)
  have hb : 0 ≤ b := Real.arcosh_nonneg (aux61 y z)
  have hc : 0 ≤ c := Real.arcosh_nonneg (aux61 x z)
  rw [aux65 x y]; change c ≤ a + b
  by_cases hc0 : c = 0
  · linarith only [hc0, ha, hb]
  by_cases ha0 : a = 0
  · have h1 := aux62 ha0; subst h1; linarith only [ha]
  by_cases hb0 : b = 0
  · have h2 := aux62 hb0; subst h2
    have heq : c = a := aux65 x y; linarith only [heq, hb]
  have hap := lt_of_le_of_ne ha (Ne.symm ha0); have hbp := lt_of_le_of_ne hb (Ne.symm hb0)
  have hcp := lt_of_le_of_ne hc (Ne.symm hc0)
  by_contra hgt; have hlt : a + b < c := not_le.mp hgt
  obtain ⟨γ, _, _, _, _, hlin, _⟩ := aux63 x z
  let t : ℝ := a / (a + b); have hab : 0 < a + b := add_pos hap hbp
  have heq := hlin y t ⟨div_nonneg ha hab.le, (div_le_one hab).mpr (by linarith only [hb])⟩ hcp
  have hle1 : Real.sinh c ≤ Real.sinh ((1 - t) * c) * Real.cosh a +
      Real.sinh (t * c) * Real.cosh b := by
    have := mul_le_mul_of_nonneg_left (Real.one_le_cosh (hd y (γ t))) (Real.sinh_pos_iff.mpr hcp).le
    linarith only [this, heq]
  have hadd : Real.sinh c = Real.sinh ((1 - t) * c) * Real.cosh (t * c) +
      Real.sinh (t * c) * Real.cosh ((1 - t) * c) := by
    have hc : c = (1 - t) * c + t * c := by ring
    conv_lhs => rw [hc]
    rw [Real.sinh_add]; ring
  have halt : a < t * c := by
    conv_lhs => rw [show a = t * (a + b) by dsimp only [t]; field_simp [hab.ne']]
    exact mul_lt_mul_of_pos_left hlt (div_pos hap hab)
  have hblt : b < (1 - t) * c := by
    have h1t : 1 - t = b / (a + b) := by dsimp only [t]; field_simp [hab.ne']; ring
    conv_lhs => rw [show b = (1 - t) * (a + b) by rw [h1t]; field_simp [hab.ne']]
    exact mul_lt_mul_of_pos_left hlt (h1t ▸ div_pos hbp hab)
  have hca : Real.cosh a < Real.cosh (t * c) :=
    Real.cosh_lt_cosh.mpr (by rwa [abs_of_pos hap, abs_of_pos (lt_trans hap halt)])
  have hcb : Real.cosh b < Real.cosh ((1 - t) * c) :=
    Real.cosh_lt_cosh.mpr (by rwa [abs_of_pos hbp, abs_of_pos (lt_trans hbp hblt)])
  nlinarith only [hle1, hadd, hca, hcb, Real.sinh_pos_iff.mpr (lt_trans hbp hblt),
    Real.sinh_pos_iff.mpr (lt_trans hap halt)]

/-- Metric-space axioms for the upper-sheet Minkowski hyperboloid `Hyperboloid n`. -/
theorem hyperboloid_metric_axioms (n : ℕ) :
    (∀ x : Hyperboloid n, Real.arcosh (x.time * x.time - inner ℝ x.space x.space) = 0) ∧
    (∀ x y : Hyperboloid n, Real.arcosh (x.time * y.time - inner ℝ x.space y.space) =
      Real.arcosh (y.time * x.time - inner ℝ y.space x.space)) ∧
    (∀ x y z : Hyperboloid n, Real.arcosh (x.time * z.time - inner ℝ x.space z.space) ≤
      Real.arcosh (x.time * y.time - inner ℝ x.space y.space) +
      Real.arcosh (y.time * z.time - inner ℝ y.space z.space)) ∧
    (∀ {x y : Hyperboloid n},
      Real.arcosh (x.time * y.time - inner ℝ x.space y.space) = 0 → x = y) :=
  ⟨aux64, aux65, aux66,
    aux62⟩

/-- Intrinsic constant-curvature `(-1)` hyperbolic metric on `Hyperboloid n`. -/
instance hyperboloidMetricSpace (n : ℕ) : MetricSpace (Hyperboloid n) where
  dist x y := Real.arcosh (x.time * y.time - inner ℝ x.space y.space)
  dist_self := (hyperboloid_metric_axioms n).1
  dist_comm := (hyperboloid_metric_axioms n).2.1
  dist_triangle := (hyperboloid_metric_axioms n).2.2.1
  eq_of_dist_eq_zero := (hyperboloid_metric_axioms n).2.2.2

private lemma aux67 {r₀ θ : ℝ} (hr₀ : 0 < r₀)
    (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    let h : ℝ → ℝ := fun r =>
      (1 / 2) * Real.arcosh (Real.cosh r * Real.cosh r₀ -
        Real.sinh r * Real.sinh r₀ * Real.cos θ) ^ 2
    (∀ r : ℝ, 0 ≤ r → (1 / 2) * r₀ ^ 2 - r₀ * r * Real.cos θ + (1 / 2) * r ^ 2 ≤ h r) ∧
    (HasDerivWithinAt h (-r₀ * Real.cos θ) (Set.Ici 0) 0) ∧
    (∀ r : ℝ, 0 < r → ∃ d' : ℝ, HasDerivAt h d' r ∧ -r₀ * Real.cos θ + r ≤ d') := by
  intro h
  have harg_ge1 : ∀ r : ℝ, 0 ≤ r →
      1 ≤ Real.cosh r * Real.cosh r₀ - Real.sinh r * Real.sinh r₀ * Real.cos θ :=
    fun r hr => le_trans (Real.one_le_cosh _) (aux52 hr hr₀.le)
  have h1conv : ∀ r₁ r₂ t : ℝ, 0 ≤ r₁ → 0 ≤ r₂ → t ∈ Set.Icc (0 : ℝ) 1 →
      h ((1 - t) * r₁ + t * r₂) ≤
        (1 - t) * h r₁ + t * h r₂ - (1 / 2) * t * (1 - t) * (r₂ - r₁) ^ 2 := by
    have hcat0 : HasCATZeroComparison (Hyperboloid 2) :=
      aux12 fun x y => by
        obtain ⟨γ, h0, h1, hiso, hmid, _, _⟩ := aux63 x y
        exact ⟨γ, h0, h1, hiso, hmid⟩
    let ray : ℝ → Hyperboloid 2 := fun r =>
      { time := Real.cosh r, space := WithLp.toLp 2 ![Real.sinh r, 0], time_pos := Real.cosh_pos r
        on_shell := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Fin.sum_univ_two]; simp [Real.cosh_sq_sub_sinh_sq r] }
    let Q : Hyperboloid 2 :=
      { time := Real.cosh r₀
        space := WithLp.toLp 2 ![Real.sinh r₀ * Real.cos θ, Real.sinh r₀ * Real.sin θ]
        time_pos := Real.cosh_pos r₀
        on_shell := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
              Real.norm_eq_abs, sq_abs]
          linear_combination Real.cosh_sq_sub_sinh_sq r₀ -
            Real.sinh r₀ ^ 2 * Real.cos_sq_add_sin_sq θ }
    have hray_d : ∀ a b : ℝ, dist (ray a) (ray b) = |a - b| := fun a b => by
      change Real.arcosh (Real.cosh a * Real.cosh b - inner ℝ (ray a).space (ray b).space) = _
      have hi : inner ℝ (ray a).space (ray b).space = Real.sinh a * Real.sinh b := by
        simp [ray, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
      rw [hi, ← Real.cosh_sub, ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg _)]
    have hQ_d : ∀ r : ℝ, (1 / 2) * dist Q (ray r) ^ 2 = h r := fun r => by
      have hi : inner ℝ Q.space (ray r).space = Real.sinh r * Real.sinh r₀ * Real.cos θ := by
        simp only [Q, ray, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]; ring
      change (1 / 2) * Real.arcosh (Q.time * (ray r).time - inner ℝ Q.space (ray r).space) ^ 2 = h r
      dsimp only [h, Q, ray]; rw [hi]; congr 3; ring
    intro r₁ r₂ t _ _ ht
    have hgeo : IsUnitGeodesic (ray r₁) (ray r₂) (fun s => ray ((1 - s) * r₁ + s * r₂)) :=
      ⟨by simp [ray], by simp [ray], fun s _ u _ => by
        rw [hray_d, hray_d, show (1 - s) * r₁ + s * r₂ - ((1 - u) * r₁ + u * r₂) =
          -(s - u) * (r₁ - r₂) by ring, abs_mul, abs_neg]⟩
    have hseg := (aux15 hcat0).2 _ _ Q _ hgeo t ht
    rw [hray_d, show |r₁ - r₂| ^ 2 = (r₂ - r₁) ^ 2 by rw [sq_abs]; ring] at hseg
    have h1 := hQ_d ((1 - t) * r₁ + t * r₂); have h2 := hQ_d r₁; have h3 := hQ_d r₂
    have hmul : (1 / 2) * (t * (1 - t) * (r₂ - r₁) ^ 2) =
        (1 / 2) * t * (1 - t) * (r₂ - r₁) ^ 2 := by ring
    have hs2 : (1 / 2) * dist Q (ray ((1 - t) * r₁ + t * r₂)) ^ 2 ≤
        (1 - t) * ((1 / 2) * dist Q (ray r₁) ^ 2) + t * ((1 / 2) * dist Q (ray r₂) ^ 2) -
          (1 / 2) * (t * (1 - t) * (r₂ - r₁) ^ 2) := by linarith only [hseg]
    rw [h1, h2, h3, hmul] at hs2; exact hs2
  let A : ℝ → ℝ := fun r => Real.cosh r * Real.cosh r₀ - Real.sinh r * Real.sinh r₀ * Real.cos θ
  have hA_deriv : ∀ r : ℝ,
      HasDerivAt A (Real.sinh r * Real.cosh r₀ - Real.cosh r * Real.sinh r₀ * Real.cos θ) r :=
    fun r => ((Real.hasDerivAt_cosh r).mul_const _).sub
      (((Real.hasDerivAt_sinh r).mul_const _).mul_const _)
  have hA0 : 1 < A 0 := by
    dsimp only [A]; rw [Real.cosh_zero, Real.sinh_zero]; simp only [one_mul, zero_mul, sub_zero]
    by_contra hle
    exact hr₀.ne' (aux4 (le_antisymm (not_lt.mp hle) (Real.one_le_cosh r₀)))
  have hderiv_of_gt1 : ∀ r : ℝ, 1 < A r →
      HasDerivAt h (Real.arcosh (A r) *
        (Real.sinh r * Real.cosh r₀ - Real.cosh r * Real.sinh r₀ * Real.cos θ) /
        Real.sqrt (A r ^ 2 - 1)) r := by
    intro r hgt
    have harc : HasDerivAt (fun x => Real.arcosh (A x))
        ((Real.sinh r * Real.cosh r₀ - Real.cosh r * Real.sinh r₀ * Real.cos θ) /
          Real.sqrt (A r ^ 2 - 1)) r := by
      exact ((aux6 hgt).comp r (hA_deriv r)).congr_deriv (by ring)
    have hpow := (harc.pow 2).const_mul (1 / 2 : ℝ); exact (hpow).congr_deriv (by ring)
  have hd0 : HasDerivAt h (-r₀ * Real.cos θ) 0 := by
    have hd := hderiv_of_gt1 0 hA0
    convert hd using 1
    have hA0_eq : A 0 = Real.cosh r₀ := by simp [A]
    rw [hA0_eq, Real.arcosh_cosh hr₀.le, Real.sinh_zero, Real.cosh_zero]
    have hsq : Real.sqrt (Real.cosh r₀ ^ 2 - 1) = Real.sinh r₀ := by
      have : Real.cosh r₀ ^ 2 - 1 = Real.sinh r₀ ^ 2 := by
        linear_combination Real.cosh_sq_sub_sinh_sq r₀
      rw [this, Real.sqrt_sq (Real.sinh_pos_iff.mpr hr₀).le]
    rw [hsq]; have hne : Real.sinh r₀ ≠ 0 := (Real.sinh_pos_iff.mpr hr₀).ne'; field_simp [hne]; ring
  have hh0 : h 0 = (1 / 2) * r₀ ^ 2 := by dsimp only [h]; simp [Real.arcosh_cosh hr₀.le]
  have hquad : ∀ r : ℝ, 0 ≤ r → (1 / 2) * r₀ ^ 2 - r₀ * r * Real.cos θ + (1 / 2) * r ^ 2 ≤ h r := by
    intro r hr; rcases eq_or_lt_of_le hr with rfl | hrp
    · rw [hh0]; ring_nf; exact le_rfl
    have hsl : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (h (t * r) - h 0) / (t * r) ≤ (h r - h 0 - (1 / 2) * (1 - t) * r ^ 2) / r := by
      intro t ht; have hc := h1conv 0 r t le_rfl hrp.le ⟨ht.1.le, ht.2.le⟩
      simp only [mul_zero, zero_add, sub_zero] at hc; have htr : 0 < t * r := mul_pos ht.1 hrp
      rw [div_le_div_iff₀ htr hrp]; nlinarith only [hc, ht.1, hrp]
    have hneBot : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
    have hlhs : Filter.Tendsto (fun t : ℝ => (h (t * r) - h 0) / (t * r))
        (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (-r₀ * Real.cos θ)) := by
      have htr : Filter.Tendsto (fun t : ℝ => t * r) (nhdsWithin 0 (Set.Ioo 0 1))
          (nhdsWithin 0 ({0}ᶜ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous (fun t : ℝ => t * r) := continuous_id.mul continuous_const
          simpa only [zero_mul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact mul_ne_zero ht.1.ne' hrp.ne'
      exact ((hasDerivAt_iff_tendsto_slope.mp hd0).comp htr).congr fun t => by
        simp [slope_def_field, Function.comp]
    have hrhs : Filter.Tendsto (fun t : ℝ => (h r - h 0 - (1 / 2) * (1 - t) * r ^ 2) / r)
        (nhdsWithin 0 (Set.Ioo 0 1)) (nhds ((h r - h 0 - (1 / 2) * r ^ 2) / r)) := by
      have hc : Continuous (fun t : ℝ => (h r - h 0 - (1 / 2) * (1 - t) * r ^ 2) / r) := by fun_prop
      simpa only [sub_zero, mul_one] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hle := le_of_tendsto_of_tendsto hlhs hrhs (Filter.eventually_of_mem self_mem_nhdsWithin
      hsl)
    rw [le_div_iff₀ hrp, hh0] at hle; linarith only [hle]
  have hderiv_pos : ∀ r : ℝ, 0 < r → ∃ d' : ℝ, HasDerivAt h d' r ∧ -r₀ * Real.cos θ + r ≤ d' := by
    intro r hr
    have hex : ∃ d' : ℝ, HasDerivAt h d' r := by
      by_cases hθ0 : θ = 0
      · have heq : ∀ᶠ x in nhds r, h x = (1 / 2) * (x - r₀) ^ 2 := by
          filter_upwards [Ioi_mem_nhds hr] with x hx
          dsimp only [h]
          rw [hθ0, Real.cos_zero, mul_one, ← Real.cosh_sub, ← Real.cosh_abs,
            Real.arcosh_cosh (abs_nonneg _), sq_abs]
        refine ⟨r - r₀, ?_⟩
        have hd : HasDerivAt (fun x => (1 / 2) * (x - r₀) ^ 2) (r - r₀) r := by
          exact ((((hasDerivAt_id r).sub_const r₀).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
            (by simp [id])
        exact hd.congr_of_eventuallyEq heq
      · have hgt : 1 < A r := by
          dsimp only [A]
          have hc_lt : Real.cos θ < 1 := by
            have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hθ
              (lt_of_le_of_ne hθ.1 (Ne.symm hθ0))
            rwa [Real.cos_zero] at this
          have h1 : 0 < Real.sinh r * Real.sinh r₀ * (1 - Real.cos θ) :=
            mul_pos (mul_pos (Real.sinh_pos_iff.mpr hr) (Real.sinh_pos_iff.mpr hr₀))
              (sub_pos.mpr hc_lt)
          have h2 := Real.one_le_cosh (r - r₀); rw [Real.cosh_sub] at h2; linarith only [h1, h2]
        exact ⟨_, hderiv_of_gt1 r hgt⟩
    obtain ⟨d', hd'⟩ := hex; refine ⟨d', hd', ?_⟩
    have hsl : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (h r - h 0 + (1 / 2) * (1 - t) * r ^ 2) / r ≤ (h ((1 - t) * r) - h r) / (-t * r) := by
      intro t ht; have hc := h1conv r 0 t hr.le le_rfl ⟨ht.1.le, ht.2.le⟩
      simp only [mul_zero, add_zero, zero_sub, neg_sq] at hc
      have htr : 0 < t * r := mul_pos ht.1 hr
      have hrew : (h ((1 - t) * r) - h r) / (-t * r) = (h r - h ((1 - t) * r)) / (t * r) := by
        field_simp [htr.ne']; ring
      rw [hrew, div_le_div_iff₀ hr htr]; nlinarith only [hc, ht.1, hr]
    have hneBot : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
    have hlhs : Filter.Tendsto (fun t : ℝ => (h r - h 0 + (1 / 2) * (1 - t) * r ^ 2) / r)
        (nhdsWithin 0 (Set.Ioo 0 1)) (nhds ((h r - h 0 + (1 / 2) * r ^ 2) / r)) := by
      have hc : Continuous (fun t : ℝ => (h r - h 0 + (1 / 2) * (1 - t) * r ^ 2) / r) := by fun_prop
      simpa only [sub_zero, mul_one] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hrhs : Filter.Tendsto (fun t : ℝ => (h ((1 - t) * r) - h r) / (-t * r))
        (nhdsWithin 0 (Set.Ioo 0 1)) (nhds d') := by
      have hmap : Filter.Tendsto (fun t : ℝ => (1 - t) * r) (nhdsWithin 0 (Set.Ioo 0 1))
          (nhdsWithin r ({r}ᶜ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous (fun t : ℝ => (1 - t) * r) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          intro (heq : (1 - t) * r = r); have : t * r = 0 := by linarith only [heq]
          exact (mul_pos ht.1 hr).ne' this
      have hcomp := (hasDerivAt_iff_tendsto_slope.mp hd').comp hmap; refine hcomp.congr fun t => ?_
      simp only [Function.comp_apply, slope_def_field]
      congr 1; ring
    have hle := le_of_tendsto_of_tendsto hlhs hrhs
      (Filter.eventually_of_mem self_mem_nhdsWithin hsl)
    have hq := hquad r hr.le; rw [div_le_iff₀ hr, hh0] at hle
    have hmul : (-r₀ * Real.cos θ + r) * r ≤ d' * r := by linarith only [hle, hq]
    exact le_of_mul_le_mul_right hmul hr
  exact ⟨hquad, hd0.hasDerivWithinAt, hderiv_pos⟩

private lemma aux68 {k m : ℕ} (Ω : AdmissibleLink k) (hm : 1 ≤ m)
    (p : Fin m → HypCone Ω) (w : Fin m → ℝ) (hw_pos : ∀ i : Fin m, 0 < w i)
    (hw_sum : ∑ i : Fin m, w i = 1) : (∀ z : HypCone Ω,
      (1 / 2) * (∑ i : Fin m, w i * (p i).rad ^ 2) + (1 / 2) * z.rad ^ 2 -
        z.rad * directionalCosineSum (fun i => (p i).dir) w (fun i => (p i).rad) z.dir ≤
      frechetEnergy p w z) ∧
    ((∃ x : HypCone Ω, IsFiniteBarycenter p w x) ↔
      ∃ v ∈ convexHull ℝ (Set.range fun i => (p i).dir),
        0 < directionalCosineSum (fun i => (p i).dir) w (fun i => (p i).rad) v) := by
  let u : Fin m → Link k := fun i => (p i).dir
  let G : Link k → ℝ := directionalCosineSum u w (fun i => (p i).rad)
  let F₀ : ℝ := (1 / 2) * ∑ i : Fin m, w i * (p i).rad ^ 2
  have hlower : ∀ z : HypCone Ω, F₀ + (1 / 2) * z.rad ^ 2 - z.rad * G z.dir ≤
      frechetEnergy p w z := by
    intro z
    have hpt : ∀ i : Fin m,
        w i * ((1 / 2) * (p i).rad ^ 2 - (p i).rad * z.rad * Real.cos (dist z.dir (u i)) +
          (1 / 2) * z.rad ^ 2) ≤
        w i * ((1 / 2) * dist z (p i) ^ 2) := fun i =>
      mul_le_mul_of_nonneg_left
        ((aux67 (p i).rad_pos
          ⟨dist_nonneg, (Ω.diam_lt_pi z.dir z.dir_mem (u i) (p i).dir_mem).le⟩).1
          z.rad z.rad_pos.le) (hw_pos i).le
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    have hlhs : ∑ i : Fin m, w i * ((1 / 2) * (p i).rad ^ 2 -
        (p i).rad * z.rad * Real.cos (dist z.dir (u i)) + (1 / 2) * z.rad ^ 2) =
        F₀ + (1 / 2) * z.rad ^ 2 - z.rad * G z.dir := by
      dsimp only [F₀, G, directionalCosineSum]
      have : ∑ i : Fin m, w i * ((1 / 2) * (p i).rad ^ 2 -
          (p i).rad * z.rad * Real.cos (dist z.dir (u i)) + (1 / 2) * z.rad ^ 2) =
          (1 / 2) * (∑ i, w i * (p i).rad ^ 2) + (1 / 2) * (∑ i, w i) * z.rad ^ 2 -
          z.rad * ∑ i, w i * (p i).rad * Real.cos (dist z.dir (u i)) := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hw_sum]; ring
    have hrhs : ∑ i : Fin m, w i * ((1 / 2) * dist z (p i) ^ 2) = frechetEnergy p w z := by
      unfold frechetEnergy; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    linarith only [hsum, hlhs, hrhs]
  have hray_lim : ∀ v ∈ Ω.carrier,
      Filter.Tendsto (fun r : ℝ => (1 / 2) * ∑ i : Fin m, w i *
        hypConeDistFormula (r, v) (p i).toProd ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds F₀) ∧
      HasDerivWithinAt (fun r : ℝ => (1 / 2) * ∑ i : Fin m, w i *
        hypConeDistFormula (r, v) (p i).toProd ^ 2) (-G v) (Set.Ici 0) 0 := by
    intro v hv
    have hhd : HasDerivWithinAt (fun r : ℝ => ∑ i : Fin m, w i * ((1 / 2) *
        Real.arcosh (Real.cosh r * Real.cosh (p i).rad -
          Real.sinh r * Real.sinh (p i).rad * Real.cos (dist v (u i))) ^ 2))
        (∑ i : Fin m, w i * (-(p i).rad * Real.cos (dist v (u i)))) (Set.Ici 0) 0 :=
      HasDerivWithinAt.fun_sum fun i _ =>
        ((aux67 (p i).rad_pos
          ⟨dist_nonneg, (Ω.diam_lt_pi v hv (u i) (p i).dir_mem).le⟩).2.1).const_mul (w i)
    have hfun : (fun r : ℝ => ∑ i : Fin m, w i * ((1 / 2) *
        Real.arcosh (Real.cosh r * Real.cosh (p i).rad -
          Real.sinh r * Real.sinh (p i).rad * Real.cos (dist v (u i))) ^ 2)) =
        (fun r : ℝ => (1 / 2) * ∑ i : Fin m, w i * hypConeDistFormula (r, v) (p i).toProd ^ 2) := by
      ext r; unfold hypConeDistFormula HypCone.toProd; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hval : (∑ i : Fin m, w i * (-(p i).rad * Real.cos (dist v (u i)))) = -G v := by
      dsimp only [G, directionalCosineSum]; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hfun, hval] at hhd
    have h0 : (1 / 2) * (∑ i : Fin m, w i * hypConeDistFormula (0, v) (p i).toProd ^ 2) = F₀ := by
      unfold hypConeDistFormula HypCone.toProd; simp [F₀, Real.arcosh_cosh (p _).rad_pos.le]
    refine ⟨?_, hhd⟩
    have hc := hhd.continuousWithinAt.mono Set.Ioi_subset_Ici_self
    rwa [ContinuousWithinAt, h0] at hc
  let P : Set (Link k) := convexHull ℝ (Set.range u)
  have hP_ne : P.Nonempty :=
    ⟨u ⟨0, lt_of_lt_of_le Nat.zero_lt_one hm⟩, subset_convexHull ℝ _ (Set.mem_range_self _)⟩
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  have hP_sub : P ⊆ Ω.carrier := convexHull_min (by rintro _ ⟨i, rfl⟩; exact (p i).dir_mem) Ω.convex
  have hP_compact : IsCompact P := by
    obtain ⟨_, _, _, heq, _, hc, _, _⟩ := aux10 hm u
    change IsCompact (convexHull ℝ (Set.range u)); rwa [← heq]
  have hu_P : ∀ i : Fin m, u i ∈ P := fun i => subset_convexHull ℝ _ (Set.mem_range_self i)
  have hproj_F : ∀ v ∈ Ω.carrier, ∃ q ∈ P,
      (∀ i : Fin m, dist q (u i) ≤ dist v (u i)) ∧ G v ≤ G q := by
    intro v hv; obtain ⟨q, hqP, hqp⟩ := aux30 hP_ne hP_compact hP_conv v
    have hd : ∀ i : Fin m, dist q (u i) ≤ dist v (u i) := fun i => by
      have hp := hqp (u i) (hu_P i)
      nlinarith only [hp, sq_nonneg (dist v q), dist_nonneg (x := q) (y := u i),
        dist_nonneg (x := v) (y := u i)]
    refine ⟨q, hqP, hd, Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi dist_nonneg
        (Ω.diam_lt_pi v hv (u i) (p i).dir_mem).le (hd i))
        (mul_pos (hw_pos i) (p i).rad_pos).le⟩
  refine ⟨hlower, ⟨fun ⟨x, hx⟩ => ?_, fun ⟨v₀, hv₀P, hGv₀⟩ => ?_⟩⟩
  · by_contra hno
    have hall_np : ∀ v ∈ P, G v ≤ 0 := fun v hv => not_lt.mp fun h => hno ⟨v, hv, h⟩
    obtain ⟨q, hqP, _, hle_q⟩ := hproj_F x.dir x.dir_mem
    have hGx_np : G x.dir ≤ 0 := le_trans hle_q (hall_np q hqP)
    have hgt : F₀ < frechetEnergy p w x := by
      have hl := hlower x; nlinarith only [hl, sq_pos_of_pos x.rad_pos, x.rad_pos, hGx_np]
    have hlim := (hray_lim x.dir x.dir_mem).1
    have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (1 / 2) * (∑ i : Fin m, w i * hypConeDistFormula (r, x.dir) (p i).toProd ^ 2) <
          frechetEnergy p w x := hlim.eventually (gt_mem_nhds hgt)
    have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsGT_neBot 0
    obtain ⟨r, hlt, hr0⟩ := (hev.and self_mem_nhdsWithin).exists
    have hy : frechetEnergy p w x ≤ frechetEnergy p w (HypCone.mk r x.dir hr0 x.dir_mem) :=
      hx (Set.mem_univ _)
    exact not_le_of_gt hlt hy
  · let φ : ℝ → ℝ := fun r =>
      (1 / 2) * ∑ i : Fin m, w i * hypConeDistFormula (r, v₀) (p i).toProd ^ 2
    have hφ0 : φ 0 = F₀ := by
      dsimp only [φ]; unfold hypConeDistFormula HypCone.toProd
      simp [F₀, Real.arcosh_cosh (p _).rad_pos.le]
    have hhd := (hray_lim v₀ (hP_sub hv₀P)).2
    have hsl : Filter.Tendsto (fun r : ℝ => (φ r - F₀) / r)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-G v₀)) := by
      exact ((hasDerivWithinAt_iff_tendsto_slope.mp hhd).mono_left
        (nhdsWithin_mono 0 fun x (hx : 0 < x) => ⟨hx.le, hx.ne'⟩)).congr fun r => by
        rw [slope_def_field, sub_zero, ← hφ0]
    have hev := (hsl.eventually (Iio_mem_nhds (neg_lt_zero.mpr hGv₀))).and self_mem_nhdsWithin
    obtain ⟨r₁, hlt_sl, hr₁_pos⟩ := @Filter.Eventually.exists _ _ _ (nhdsGT_neBot 0) hev
    have hdip : φ r₁ < F₀ := by have := (div_lt_iff₀ hr₁_pos).mp hlt_sl; linarith only [this]
    let ε : ℝ := F₀ - φ r₁; have hε_pos : 0 < ε := sub_pos.mpr hdip
    let Mmax : ℝ := 1 + ∑ i : Fin m, w i * (p i).rad
    have hM_pos : 0 < Mmax := by
      have hnn : 0 ≤ ∑ i : Fin m, w i * (p i).rad :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hw_pos i).le (p i).rad_pos.le
      dsimp only [Mmax]; linarith only [hnn]
    have hG_le : ∀ v : Link k, G v ≤ Mmax := fun v => by
      have h1 : G v ≤ ∑ i : Fin m, w i * (p i).rad :=
        Finset.sum_le_sum fun i _ => by
          have hc := Real.cos_le_one (dist v (u i)); have hp := mul_pos (hw_pos i) (p i).rad_pos
          nlinarith only [hc, hp]
      dsimp only [Mmax]; linarith only [h1]
    let rmin : ℝ := min r₁ (ε / (2 * Mmax))
    let rmax : ℝ := max r₁ (2 * Mmax); have hrmin_pos : 0 < rmin := lt_min hr₁_pos (by positivity)
    have hrmin_le : rmin ≤ rmax := le_trans (min_le_left _ _) (le_max_left _ _)
    obtain ⟨e, he⟩ : ∃ e : HypCone Ω ≃ₜ ConeDomain Ω.carrier, ∀ z, (e z).1 = z.toProd :=
      ⟨aux59 Ω, fun _ => rfl⟩
    let T : Set (ℝ × Link k) := Set.Icc rmin rmax ×ˢ P
    have hT_sub : T ⊆ ConeDomain Ω.carrier := fun q hq =>
      ⟨lt_of_lt_of_le hrmin_pos hq.1.1, hP_sub hq.2⟩
    have hT_compact : IsCompact T := isCompact_Icc.prod hP_compact
    let K : Set (HypCone Ω) := (fun q : T => e.symm ⟨q.1, hT_sub q.2⟩) '' Set.univ
    have hK_compact : IsCompact K :=
      (isCompact_iff_isCompact_univ.mp hT_compact).image
        (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
    let z₁ : HypCone Ω := ⟨r₁, v₀, hr₁_pos, hP_sub hv₀P⟩
    have hz₁_K : z₁ ∈ K := ⟨⟨(r₁, v₀), ⟨min_le_left _ _, le_max_left _ _⟩, hv₀P⟩,
      Set.mem_univ _, e.injective (Subtype.ext (by simp [he, z₁, HypCone.toProd]))⟩
    have hf_cont : Continuous (frechetEnergy p w) := by
      unfold frechetEnergy
      exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
        continuous_const.mul ((continuous_id.dist continuous_const).pow 2))
    obtain ⟨xstar, _, hxmin⟩ := hK_compact.exists_isMinOn ⟨z₁, hz₁_K⟩ hf_cont.continuousOn
    have hx_le : frechetEnergy p w xstar ≤ F₀ - ε := by
      have h0 : frechetEnergy p w xstar ≤ frechetEnergy p w z₁ := hxmin hz₁_K
      have h1 : frechetEnergy p w z₁ = φ r₁ := rfl; dsimp only [ε]; linarith only [h0, h1]
    refine ⟨xstar, fun z _ => show frechetEnergy p w xstar ≤ frechetEnergy p w z from ?_⟩
    obtain ⟨q, hqP, hdq, _⟩ := hproj_F z.dir z.dir_mem
    let zq : HypCone Ω := ⟨z.rad, q, z.rad_pos, hP_sub hqP⟩
    have hzq_le : frechetEnergy p w zq ≤ frechetEnergy p w z := by
      unfold frechetEnergy
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ?_ 2) (hw_pos i).le)
        (by norm_num)
      have hcos : Real.cos (dist z.dir (u i)) ≤ Real.cos (dist q (u i)) :=
        Real.cos_le_cos_of_nonneg_of_le_pi dist_nonneg
          (Ω.diam_lt_pi z.dir z.dir_mem (u i) (p i).dir_mem).le (hdq i)
      have hc : Real.cosh (dist zq (p i)) ≤ Real.cosh (dist z (p i)) := by
        change Real.cosh (hypConeDistFormula zq.toProd (p i).toProd) ≤
          Real.cosh (hypConeDistFormula z.toProd (p i).toProd)
        rw [aux53 zq.rad_pos.le (p i).rad_pos.le,
          aux53 z.rad_pos.le (p i).rad_pos.le]
        dsimp only [HypCone.toProd, zq]
        have hs := mul_pos (Real.sinh_pos_iff.mpr z.rad_pos) (Real.sinh_pos_iff.mpr (p i).rad_pos)
        nlinarith only [hcos, hs]
      exact (Real.cosh_le_cosh.mp hc).trans (by rw [abs_of_nonneg dist_nonneg]) |>
        le_trans (le_abs_self _)
    by_cases hlo : z.rad < rmin
    · have hlt : z.rad * Mmax < ε / 2 := by
        have h1 : z.rad < ε / (2 * Mmax) := lt_of_lt_of_le hlo (min_le_right _ _)
        have := (lt_div_iff₀ (by positivity : 0 < 2 * Mmax)).mp h1; linarith only [this]
      have hl : F₀ + (1 / 2) * z.rad ^ 2 - z.rad * G q ≤ frechetEnergy p w zq := hlower zq
      have hGM : z.rad * G q ≤ z.rad * Mmax := mul_le_mul_of_nonneg_left (hG_le q) z.rad_pos.le
      have hsq : 0 ≤ z.rad ^ 2 := sq_nonneg z.rad
      linarith only [hx_le, hl, hGM, hlt, hsq, hε_pos, hzq_le]
    by_cases hhi : rmax < z.rad
    · have hgt : 2 * Mmax < z.rad := lt_of_le_of_lt (le_max_right _ _) hhi
      have hl : F₀ + (1 / 2) * z.rad ^ 2 - z.rad * G q ≤ frechetEnergy p w zq := hlower zq
      have hGM : z.rad * G q ≤ z.rad * Mmax := mul_le_mul_of_nonneg_left (hG_le q) z.rad_pos.le
      have hnn : 0 ≤ (1 / 2) * z.rad ^ 2 - z.rad * Mmax := by nlinarith only [hgt, hM_pos]
      linarith only [hx_le, hl, hGM, hnn, hε_pos, hzq_le]
    have hzq_K : zq ∈ K := ⟨⟨(z.rad, q), ⟨not_lt.mp hlo, not_lt.mp hhi⟩, hqP⟩,
      Set.mem_univ _, e.injective (Subtype.ext (by simp [he, zq, HypCone.toProd]))⟩
    exact le_trans (hxmin hzq_K) hzq_le

private lemma aux69 {k : ℕ} (Ω : AdmissibleLink k)
    (hle : circumradius Ω.carrier ≤ Real.pi / 2) : HasCompactConvexExhaustion (HypCone Ω) := by
  obtain ⟨cstar, P, hcstar, hP, hP_mono, hP_union⟩ := aux50 Ω hle
  let e := aux59 Ω
  let εs : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 2)
  let Sdom : ℕ → Set (ℝ × Link k) := fun j =>
    {p | 0 ≤ p.1 ∧ p.2 ∈ P j ∧
      εs j * Real.cosh p.1 ≤ Real.sinh p.1 * Real.cos (dist p.2 cstar) ∧ p.1 ≤ (j : ℝ) + 2}
  have hS_sub : ∀ j : ℕ, Sdom j ⊆ ConeDomain Ω.carrier := fun j p ⟨_, hpP, hlo, _⟩ => by
    have hpΩ := (hP j).2.2.2.1 hpP
    have hsp : 0 < Real.sinh p.1 := pos_of_mul_pos_left
      (lt_of_lt_of_le (mul_pos (by dsimp only [εs]; positivity) (Real.cosh_pos p.1)) hlo)
      (hcstar p.2 hpΩ).1.le
    exact ⟨Real.sinh_pos_iff.mp hsp, hpΩ⟩
  have hS_compact : ∀ j : ℕ, IsCompact (Sdom j) := fun j =>
    (isCompact_Icc.prod (hP j).2.1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_fst).inter
        (((hP j).2.1.isClosed.preimage continuous_snd).inter
          ((isClosed_le (continuous_const.mul (Real.continuous_cosh.comp continuous_fst))
            ((Real.continuous_sinh.comp continuous_fst).mul (Real.continuous_cos.comp
              (continuous_snd.dist continuous_const)))).inter
            (isClosed_le continuous_fst continuous_const))))
      (fun p hp => ⟨⟨hp.1, hp.2.2.2⟩, hp.2.1⟩)
  let K : ℕ → Set (HypCone Ω) := fun j => {z | z.toProd ∈ Sdom j}
  have hK_compact : ∀ j : ℕ, IsCompact (K j) := fun j => by
    have himg : K j = (fun p : Sdom j => e.symm ⟨p.1, hS_sub j p.2⟩) '' Set.univ := by
      ext z; simp only [K, Set.mem_image, Set.mem_univ, true_and]
      exact ⟨fun h => ⟨⟨z.toProd, h⟩, e.symm_apply_apply z⟩, fun ⟨p, hp⟩ => by rw [← hp]; exact p.2⟩
    rw [himg]; exact (isCompact_iff_isCompact_univ.mp (hS_compact j)).image
      (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hK_conv : ∀ j : ℕ, IsGeodesicallyConvex (K j) := fun j z₁ hz₁ z₂ hz₂ γ hγ t ht => by
    obtain ⟨γ₀, h0, h1, hiso, _, _, hcap⟩ := aux54 z₁ z₂
    rw [((aux60 Ω).2.2.1 z₁ z₂).2 γ γ₀ hγ ⟨h0, h1, hiso⟩ t ht]
    obtain ⟨lam, hlam, hv_eq, hr_le, hhalf⟩ := hcap t ht
    refine ⟨(γ₀ t).rad_pos.le,
      show (γ₀ t).dir ∈ P j from
        hv_eq ▸ (hP j).2.2.1 hz₁.2.1 hz₂.2.1 (sub_nonneg.mpr hlam.2) hlam.1 (by ring),
      hhalf cstar (εs j) (le_trans (hcstar z₁.dir z₁.dir_mem).2.le (by linarith [Real.pi_pos]))
        (le_trans (hcstar z₂.dir z₂.dir_mem).2.le (by linarith [Real.pi_pos]))
        (hcstar z₁.dir z₁.dir_mem).1.le hz₁.2.2.1 hz₂.2.2.1,
      le_trans hr_le (max_le hz₁.2.2.2 hz₂.2.2.2)⟩
  have hK_int : ∀ j : ℕ, K j ⊆ interior (K (j + 1)) := fun j z hz => by
    have hrc : Continuous (fun w : HypCone Ω => w.rad) :=
      (continuous_fst.comp continuous_subtype_val).comp e.continuous
    have hdc : Continuous (fun w : HypCone Ω => w.dir) :=
      (continuous_snd.comp continuous_subtype_val).comp e.continuous
    refine mem_interior.mpr ⟨{w | w.dir ∈ interior (P (j + 1)) ∧
        εs (j + 1) * Real.cosh w.rad < Real.sinh w.rad * Real.cos (dist w.dir cstar) ∧
        w.rad < ((j + 1 : ℕ) : ℝ) + 2},
      fun w hw => ⟨w.rad_pos.le, interior_subset hw.1, hw.2.1.le, hw.2.2.le⟩,
      (isOpen_interior.preimage hdc).inter
        ((isOpen_lt (continuous_const.mul (Real.continuous_cosh.comp hrc))
          ((Real.continuous_sinh.comp hrc).mul
            (Real.continuous_cos.comp (hdc.dist continuous_const)))).inter
          (isOpen_lt hrc continuous_const)),
      (hP j).2.2.2.2 hz.2.1,
      lt_of_lt_of_le (mul_lt_mul_of_pos_right
        (one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith only []))
        (Real.cosh_pos z.rad)) hz.2.2.1,
      lt_of_le_of_lt hz.2.2.2 (by push_cast; linarith only [])⟩
  refine ⟨K, fun j => ⟨hK_compact j, hK_conv j, hK_int j⟩, ?_⟩
  ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨j₁, hj₁⟩ := Set.mem_iUnion.mp (hP_union.symm ▸ z.dir_mem)
  let val : ℝ := Real.sinh z.rad * Real.cos (dist z.dir cstar) / Real.cosh z.rad
  have hvp : 0 < val := div_pos (mul_pos (Real.sinh_pos_iff.mpr z.rad_pos)
    (hcstar z.dir z.dir_mem).1) (Real.cosh_pos z.rad)
  obtain ⟨j₂, hj₂⟩ := exists_nat_gt (1 / val); obtain ⟨j₃, hj₃⟩ := exists_nat_gt z.rad
  let j : ℕ := max j₁ (max j₂ j₃)
  refine ⟨j, z.rad_pos.le, hP_mono j₁ j (le_max_left _ _) hj₁, ?_, ?_⟩
  · have h2 : (j₂ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _))
    exact ((lt_div_iff₀ (Real.cosh_pos z.rad)).mp
      ((one_div_lt hvp (by positivity)).mp (lt_trans hj₂ (by linarith only [h2])))).le
  · have h3 : (j₃ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _))
    change z.rad ≤ (j : ℝ) + 2; linarith only [hj₃, h3]

private lemma aux70 {k : ℕ} {z : ℝ × Link k} (hr : 0 < z.1) :
    (∀ X Y : (ℝ × Link k) → (ℝ × Link k),
      warpedCovDeriv X Y z - warpedCovDeriv Y X z = lieBracketVec X Y z) ∧
    (∀ X Y Z : (ℝ × Link k) → (ℝ × Link k), DifferentiableAt ℝ Y z → DifferentiableAt ℝ Z z →
      fderiv ℝ (fun p => warpedMetric p (Y p) (Z p)) z (X z) =
        warpedMetric z (warpedCovDeriv X Y z) (Z z) + warpedMetric z (Y z) (warpedCovDeriv X Z z)) ∧
    (∀ u w : ℝ × Link k,
      let Ag := warpedMetric z u u * warpedMetric z w w - warpedMetric z u w ^ 2
      0 < Ag →
      warpedSecCurv z u w =
        -1 - Real.sinh z.1 ^ 2 * (‖u.2‖ ^ 2 * ‖w.2‖ ^ 2 - inner ℝ u.2 w.2 ^ 2) / Ag ∧
      -(Real.cosh z.1 / Real.sinh z.1) ^ 2 ≤ warpedSecCurv z u w ∧
      warpedSecCurv z u w ≤ -1 ∧
      (k = 1 → warpedSecCurv z u w = -1)) ∧
    (∀ e₁ : Link k, ‖e₁‖ = 1 → warpedSecCurv z (1, 0) (0, e₁) = -1) ∧
    (∀ e₁ e₂ : Link k, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      warpedSecCurv z (0, e₁) (0, e₂) = -(Real.cosh z.1 / Real.sinh z.1) ^ 2) := by
  have hsh : 0 < Real.sinh z.1 := Real.sinh_pos_iff.mpr hr
  have hsh_ne : Real.sinh z.1 ≠ 0 := hsh.ne'
  have hcs : Real.cosh z.1 ^ 2 - Real.sinh z.1 ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq z.1
  have htor : ∀ X Y : (ℝ × Link k) → (ℝ × Link k),
      warpedCovDeriv X Y z - warpedCovDeriv Y X z = lieBracketVec X Y z := by
    intro X Y
    have hsym : warpedChristoffel z (X z) (Y z) = warpedChristoffel z (Y z) (X z) := by
      unfold warpedChristoffel; rw [real_inner_comm, add_comm]
    unfold warpedCovDeriv lieBracketVec; rw [hsym]; abel
  have hmet : ∀ X Y Z : (ℝ × Link k) → (ℝ × Link k),
      DifferentiableAt ℝ Y z → DifferentiableAt ℝ Z z →
      fderiv ℝ (fun p => warpedMetric p (Y p) (Z p)) z (X z) =
        warpedMetric z (warpedCovDeriv X Y z) (Z z) +
          warpedMetric z (Y z) (warpedCovDeriv X Z z) := by
    intro X Y Z hY hZ
    have hY1 : HasFDerivAt (fun p => (Y p).1) ((ContinuousLinearMap.fst ℝ ℝ (Link k)).comp
        (fderiv ℝ Y z)) z :=
          (ContinuousLinearMap.fst ℝ ℝ (Link k)).hasFDerivAt.comp z hY.hasFDerivAt
    have hZ1 : HasFDerivAt (fun p => (Z p).1) ((ContinuousLinearMap.fst ℝ ℝ (Link k)).comp
        (fderiv ℝ Z z)) z :=
          (ContinuousLinearMap.fst ℝ ℝ (Link k)).hasFDerivAt.comp z hZ.hasFDerivAt
    have hY2 : HasFDerivAt (fun p => (Y p).2) ((ContinuousLinearMap.snd ℝ ℝ (Link k)).comp
        (fderiv ℝ Y z)) z :=
          (ContinuousLinearMap.snd ℝ ℝ (Link k)).hasFDerivAt.comp z hY.hasFDerivAt
    have hZ2 : HasFDerivAt (fun p => (Z p).2) ((ContinuousLinearMap.snd ℝ ℝ (Link k)).comp
        (fderiv ℝ Z z)) z :=
          (ContinuousLinearMap.snd ℝ ℝ (Link k)).hasFDerivAt.comp z hZ.hasFDerivAt
    have hsh2 : HasFDerivAt (fun p : ℝ × Link k => Real.sinh p.1 ^ 2)
        ((2 * Real.sinh z.1 * Real.cosh z.1) • ContinuousLinearMap.fst ℝ ℝ (Link k)) z := by
      have h1 := ((Real.hasDerivAt_sinh z.1).pow 2).comp_hasFDerivAt z
        (ContinuousLinearMap.fst ℝ ℝ (Link k)).hasFDerivAt
      exact h1.congr_fderiv (ContinuousLinearMap.ext fun _ => by simp)
    have hinn := (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Link k)).hasFDerivAt
      ((Y z).2, (Z z).2) |>.comp z (hY2.prodMk hZ2)
    have htot : HasFDerivAt (fun p => warpedMetric p (Y p) (Z p)) _ z :=
      (hY1.mul hZ1).add (hsh2.mul hinn)
    rw [htot.fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.prod_apply, IsBoundedBilinearMap.deriv_apply,
      smul_eq_mul, warpedCovDeriv, warpedChristoffel, warpedMetric,
      Prod.fst_add, Prod.snd_add, inner_add_right, real_inner_smul_right,
      inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (Y z).2 (X z).2]; field_simp [hsh_ne]; ring
  have hchr_fd : ∀ a b c : ℝ × Link k,
      fderiv ℝ (fun p : ℝ × Link k => warpedChristoffel p a b) z c =
        (-(Real.cosh z.1 ^ 2 + Real.sinh z.1 ^ 2) * inner ℝ a.2 b.2 * c.1,
          (-c.1 / Real.sinh z.1 ^ 2) • (a.1 • b.2 + b.1 • a.2)) := by
    intro a b c
    have hf1 : HasDerivAt (fun r : ℝ => -Real.sinh r * Real.cosh r * inner ℝ a.2 b.2)
        (-(Real.cosh z.1 ^ 2 + Real.sinh z.1 ^ 2) * inner ℝ a.2 b.2) z.1 := by
      have hsc_d := (((Real.hasDerivAt_sinh z.1).mul (Real.hasDerivAt_cosh z.1)).neg).mul_const
        (inner ℝ a.2 b.2)
      have heq : (fun r : ℝ => -(Real.sinh r * Real.cosh r) * inner ℝ a.2 b.2) =
          (fun r : ℝ => -Real.sinh r * Real.cosh r * inner ℝ a.2 b.2) := by ext r; ring
      exact heq ▸ hsc_d.congr_deriv (by ring)
    have hf2 : HasDerivAt (fun r : ℝ => Real.cosh r / Real.sinh r)
        (-1 / Real.sinh z.1 ^ 2) z.1 := by
      refine ((Real.hasDerivAt_cosh z.1).div (Real.hasDerivAt_sinh z.1) hsh_ne).congr_deriv ?_
      field_simp [hsh_ne]; linear_combination -hcs
    have h1 := hf1.comp_hasFDerivAt z (ContinuousLinearMap.fst ℝ ℝ (Link k)).hasFDerivAt
    have h2 := (hf2.comp_hasFDerivAt z
      (ContinuousLinearMap.fst ℝ ℝ (Link k)).hasFDerivAt).smul_const (a.1 • b.2 + b.1 • a.2)
    have hprod : HasFDerivAt (fun p : ℝ × Link k => warpedChristoffel p a b) _ z := h1.prodMk h2
    rw [hprod.fderiv]
    ext1
    · simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.coe_fst', smul_eq_mul]
    · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
      congr 1; ring
  have hriem_g : ∀ u w : ℝ × Link k,
      warpedMetric z (warpedRiemann (fun _ => u) (fun _ => w) (fun _ => w) z) u =
        -(warpedMetric z u u * warpedMetric z w w - warpedMetric z u w ^ 2) -
          Real.sinh z.1 ^ 2 * (‖u.2‖ ^ 2 * ‖w.2‖ ^ 2 - inner ℝ u.2 w.2 ^ 2) := by
    intro u w
    have hcd : ∀ a b : ℝ × Link k,
        warpedCovDeriv (fun _ => a) (fun _ => b) = fun p => warpedChristoffel p a b := by
      intro a b; funext p; simp [warpedCovDeriv]
    have hlb : lieBracketVec (fun _ : ℝ × Link k => u) (fun _ => w) = fun _ => 0 := by
      funext p; simp [lieBracketVec]
    have hlb0 : warpedCovDeriv (fun _ : ℝ × Link k => (0 : ℝ × Link k)) (fun _ => w) z = 0 := by
      simp [warpedCovDeriv, warpedChristoffel]
    unfold warpedRiemann; rw [hcd w w, hcd u w, hlb, hlb0, sub_zero]
    unfold warpedCovDeriv; rw [hchr_fd w w u, hchr_fd u w w]
    simp only [warpedMetric, warpedChristoffel, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add, inner_sub_left, inner_add_left, real_inner_smul_left,
      inner_add_right, real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq, real_inner_comm u.2 w.2]; field_simp [hsh_ne]
    rw [show Real.cosh z.1 ^ 2 = 1 + Real.sinh z.1 ^ 2 by linarith only [hcs]]; ring
  have harea_id : ∀ u w : ℝ × Link k,
      warpedMetric z u u * warpedMetric z w w - warpedMetric z u w ^ 2 =
        Real.sinh z.1 ^ 2 * ‖u.1 • w.2 - w.1 • u.2‖ ^ 2 +
          Real.sinh z.1 ^ 4 * (‖u.2‖ ^ 2 * ‖w.2‖ ^ 2 - inner ℝ u.2 w.2 ^ 2) := by
    intro u w
    rw [@norm_sub_sq_real (Link k), norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u.2 w.2]
    simp only [warpedMetric, real_inner_self_eq_norm_sq]; ring
  have hsec : ∀ u w : ℝ × Link k,
      let Ag := warpedMetric z u u * warpedMetric z w w - warpedMetric z u w ^ 2
      0 < Ag →
      warpedSecCurv z u w =
        -1 - Real.sinh z.1 ^ 2 * (‖u.2‖ ^ 2 * ‖w.2‖ ^ 2 - inner ℝ u.2 w.2 ^ 2) / Ag ∧
      -(Real.cosh z.1 / Real.sinh z.1) ^ 2 ≤ warpedSecCurv z u w ∧
      warpedSecCurv z u w ≤ -1 ∧
      (k = 1 → warpedSecCurv z u w = -1) := by
    intro u w Ag hAg
    have hform : warpedSecCurv z u w =
        -1 - Real.sinh z.1 ^ 2 * (‖u.2‖ ^ 2 * ‖w.2‖ ^ 2 - inner ℝ u.2 w.2 ^ 2) / Ag := by
      unfold warpedSecCurv; rw [hriem_g u w]
      change (-Ag - Real.sinh z.1 ^ 2 * (‖u.2‖ ^ 2 * ‖w.2‖ ^ 2 - inner ℝ u.2 w.2 ^ 2)) / Ag = _
      field_simp [hAg.ne']
    have hcs_uv : 0 ≤ ‖u.2‖ ^ 2 * ‖w.2‖ ^ 2 - inner ℝ u.2 w.2 ^ 2 := by
      have := abs_real_inner_le_norm u.2 w.2
      have hsq : inner ℝ u.2 w.2 ^ 2 ≤ (‖u.2‖ * ‖w.2‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      linarith only [hsq, show (‖u.2‖ * ‖w.2‖) ^ 2 = ‖u.2‖ ^ 2 * ‖w.2‖ ^ 2 by ring]
    have hle : warpedSecCurv z u w ≤ -1 := by
      rw [hform]
      have : 0 ≤ Real.sinh z.1 ^ 2 * (‖u.2‖ ^ 2 * ‖w.2‖ ^ 2 - inner ℝ u.2 w.2 ^ 2) / Ag :=
        div_nonneg (mul_nonneg (sq_nonneg _) hcs_uv) hAg.le
      linarith only [this]
    have hge : -(Real.cosh z.1 / Real.sinh z.1) ^ 2 ≤ warpedSecCurv z u w := by
      rw [hform]
      have hdiff : -1 - Real.sinh z.1 ^ 2 * (‖u.2‖ ^ 2 * ‖w.2‖ ^ 2 - inner ℝ u.2 w.2 ^ 2) / Ag +
          (Real.cosh z.1 / Real.sinh z.1) ^ 2 = ‖u.1 • w.2 - w.1 • u.2‖ ^ 2 / Ag := by
        have ha : Ag = Real.sinh z.1 ^ 2 * ‖u.1 • w.2 - w.1 • u.2‖ ^ 2 +
            Real.sinh z.1 ^ 4 * (‖u.2‖ ^ 2 * ‖w.2‖ ^ 2 - inner ℝ u.2 w.2 ^ 2) := harea_id u w
        field_simp [hAg.ne', hsh_ne]
        linear_combination Ag * hcs + ha
      have hnn : 0 ≤ ‖u.1 • w.2 - w.1 • u.2‖ ^ 2 / Ag := div_nonneg (sq_nonneg _) hAg.le
      linarith only [hdiff, hnn]
    have hk1 : k = 1 → warpedSecCurv z u w = -1 := by
      intro hk; subst hk; rw [hform]
      have hzero : ‖u.2‖ ^ 2 * ‖w.2‖ ^ 2 - inner ℝ u.2 w.2 ^ 2 = 0 := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, Fin.sum_univ_one,
          Fin.sum_univ_one]
        simp only [Real.norm_eq_abs, sq_abs, star_trivial]; ring
      simp [hzero]
    exact ⟨hform, hge, hle, hk1⟩
  have hrad_pl : ∀ e₁ : Link k, ‖e₁‖ = 1 → warpedSecCurv z (1, 0) (0, e₁) = -1 := by
    intro e₁ he₁
    have hAg : 0 < warpedMetric z (1, 0) (1, 0) * warpedMetric z (0, e₁) (0, e₁) -
        warpedMetric z (1, 0) (0, e₁) ^ 2 := by
      simp [warpedMetric, he₁, sq_pos_of_pos hsh]
    rw [(hsec (1, 0) (0, e₁) hAg).1]; simp
  have hhor_pl : ∀ e₁ e₂ : Link k, ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 →
      warpedSecCurv z (0, e₁) (0, e₂) = -(Real.cosh z.1 / Real.sinh z.1) ^ 2 := by
    intro e₁ e₂ he₁ he₂ h12
    have hAg_eq : warpedMetric z (0, e₁) (0, e₁) * warpedMetric z (0, e₂) (0, e₂) -
        warpedMetric z (0, e₁) (0, e₂) ^ 2 = Real.sinh z.1 ^ 4 := by
      simp only [warpedMetric, real_inner_self_eq_norm_sq, he₁, he₂, h12]; ring
    have hAg : 0 < warpedMetric z (0, e₁) (0, e₁) * warpedMetric z (0, e₂) (0, e₂) -
        warpedMetric z (0, e₁) (0, e₂) ^ 2 := by rw [hAg_eq]; positivity
    rw [(hsec (0, e₁) (0, e₂) hAg).1, hAg_eq]; simp only [he₁, he₂, h12]
    field_simp [hsh_ne]; linear_combination hcs
  exact ⟨htor, hmet, hsec, hrad_pl, hhor_pl⟩

private lemma aux71 {k : ℕ} {Ω : AdmissibleLink k}
    (z₁ z₂ : HypCone Ω) {γ : ℝ → ℝ × Link k}
    (hγ : IsAdmissibleCurve Ω.carrier z₁.toProd z₂.toProd γ) :
    dist z₁ z₂ ≤ warpedCurveLength γ := by
  have hIcc : Set.Icc (0 : ℝ) 1 ≠ ∅ := Set.nonempty_Icc.mpr zero_le_one |>.ne_empty
  have hθ_cont : ContinuousOn (fun t : ℝ => dist (γ t).2 z₁.dir) (Set.Icc 0 1) :=
    continuous_dist.comp_continuousOn
      ((continuous_snd.comp_continuousOn hγ.1.continuousOn).prodMk continuousOn_const)
  obtain ⟨tm, htm, hθ_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    hθ_cont
  have htm_lt : dist (γ tm).2 z₁.dir < Real.pi :=
    Ω.diam_lt_pi (γ tm).2 (hγ.2.1 tm htm).2 z₁.dir z₁.dir_mem
  let ε₀ : ℝ := (Real.pi - dist (γ tm).2 z₁.dir) / 2
  have hε₀_pos : 0 < ε₀ := half_pos (sub_pos.mpr htm_lt)
  let Fε : ℝ → ℝ → ℝ := fun ε t =>
    Real.arcosh (Real.cosh z₁.rad * Real.cosh (γ t).1 * Real.cosh ε -
      Real.sinh z₁.rad * Real.sinh (γ t).1 * Real.cos (Real.sqrt (‖(γ t).2 - z₁.dir‖ ^ 2 + ε ^ 2)))
  have hstep : ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, Fε ε 1 - Fε ε 0 ≤ warpedCurveLength γ := by
    intro ε ⟨hε_pos, hε_lt⟩
    let Θ : ℝ → ℝ := fun t => Real.sqrt (‖(γ t).2 - z₁.dir‖ ^ 2 + ε ^ 2)
    let B : ℝ → ℝ := fun t => Real.cosh z₁.rad * Real.cosh (γ t).1 * Real.cosh ε -
      Real.sinh z₁.rad * Real.sinh (γ t).1 * Real.cos (Θ t)
    have hΘ_pos : ∀ t : ℝ, 0 < Θ t := fun t => Real.sqrt_pos.mpr (by positivity)
    have hB_gt1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 < B t := fun t ht => by
      have hr : 0 < (γ t).1 := (hγ.2.1 t ht).1
      have hcε : 1 < Real.cosh ε := by
        by_contra hle
        exact hε_pos.ne' (aux4 (le_antisymm (not_lt.mp hle) (Real.one_le_cosh ε)))
      have h1 : Real.cosh z₁.rad * Real.cosh (γ t).1 -
          Real.sinh z₁.rad * Real.sinh (γ t).1 * Real.cos (Θ t) ≥ 1 :=
        le_trans (Real.one_le_cosh _) (aux52 z₁.rad_pos.le hr.le)
      have h2 : 0 < Real.cosh z₁.rad * Real.cosh (γ t).1 * (Real.cosh ε - 1) :=
        mul_pos (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)) (sub_pos.mpr hcε)
      dsimp only [B]; linarith only [h1, h2]
    let dγ : ℝ → ℝ × Link k := fun t => derivWithin γ (Set.Icc 0 1) t
    have hdγ_within : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt γ (dγ t) (Set.Icc 0 1) t :=
      fun t ht => (hγ.1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hdγ_cont : ContinuousOn dγ (Set.Icc 0 1) :=
      hγ.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hdγ_eq_ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, dγ t = deriv γ t := fun t ht =>
      derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    let dΘ : ℝ → ℝ := fun t => inner ℝ ((γ t).2 - z₁.dir) (dγ t).2 / Θ t
    let dB : ℝ → ℝ := fun t =>
      (Real.cosh z₁.rad * Real.sinh (γ t).1 * Real.cosh ε -
        Real.sinh z₁.rad * Real.cosh (γ t).1 * Real.cos (Θ t)) * (dγ t).1 +
      (Real.sinh z₁.rad * Real.sinh (γ t).1 * Real.sin (Θ t)) * dΘ t
    let dF : ℝ → ℝ := fun t => dB t / Real.sqrt (B t ^ 2 - 1)
    have hF_hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (Fε ε) (dF t) (Set.Icc 0 1) t := by
      intro t ht
      have hdr : HasDerivWithinAt (fun x => (γ x).1) (dγ t).1 (Set.Icc 0 1) t :=
        (ContinuousLinearMap.fst ℝ ℝ (Link k)).hasFDerivAt.comp_hasDerivWithinAt t (hdγ_within t ht)
      have hdv : HasDerivWithinAt (fun x => (γ x).2 - z₁.dir) (dγ t).2 (Set.Icc 0 1) t :=
        ((ContinuousLinearMap.snd ℝ ℝ (Link k)).hasFDerivAt.comp_hasDerivWithinAt t
          (hdγ_within t ht)).sub_const z₁.dir
      have hnsq : HasDerivWithinAt (fun x => ‖(γ x).2 - z₁.dir‖ ^ 2 + ε ^ 2)
          (2 * inner ℝ ((γ t).2 - z₁.dir) (dγ t).2) (Set.Icc 0 1) t := by
        have hdi : HasDerivWithinAt (fun x => inner ℝ ((γ x).2 - z₁.dir) ((γ x).2 - z₁.dir))
            (inner ℝ ((γ t).2 - z₁.dir) (dγ t).2 + inner ℝ (dγ t).2 ((γ t).2 - z₁.dir))
            (Set.Icc 0 1) t :=
          HasFDerivAt.comp_hasDerivWithinAt (f := fun x => ((γ x).2 - z₁.dir, (γ x).2 - z₁.dir)) t
            ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Link k)).hasFDerivAt
              ((γ t).2 - z₁.dir, (γ t).2 - z₁.dir)) (p_hasDprodr hdv hdv)
        have hi := hdi.add_const (ε ^ 2)
        have hfn : (fun x => inner ℝ ((γ x).2 - z₁.dir) ((γ x).2 - z₁.dir) + ε ^ 2) =
            (fun x => ‖(γ x).2 - z₁.dir‖ ^ 2 + ε ^ 2) := by
          ext x; rw [real_inner_self_eq_norm_sq]
        rw [hfn, show inner ℝ ((γ t).2 - z₁.dir) (dγ t).2 +
          inner ℝ (dγ t).2 ((γ t).2 - z₁.dir) = 2 * inner ℝ ((γ t).2 - z₁.dir) (dγ t).2 by
            rw [real_inner_comm (dγ t).2]; ring] at hi
        exact hi
      have hdΘ : HasDerivWithinAt Θ (dΘ t) (Set.Icc 0 1) t := by
        have h := (aux0 (by positivity : 0 < ‖(γ t).2 - z₁.dir‖ ^ 2 + ε ^ 2))
          |>.comp_hasDerivWithinAt t hnsq
        exact h.congr_deriv (by dsimp only [dΘ, Θ]; field_simp [(hΘ_pos t).ne'])
      have hdB : HasDerivWithinAt B (dB t) (Set.Icc 0 1) t := by
        have h1 := (((Real.hasDerivAt_cosh (γ t).1).comp_hasDerivWithinAt t hdr).const_mul
          (Real.cosh z₁.rad)).mul_const (Real.cosh ε)
        have h2 := (((Real.hasDerivAt_sinh (γ t).1).comp_hasDerivWithinAt t hdr).const_mul
          (Real.sinh z₁.rad)).mul ((Real.hasDerivAt_cos (Θ t)).comp_hasDerivWithinAt t hdΘ)
        exact (h1.sub h2).congr_deriv (by dsimp only [dB, Function.comp_apply]; ring)
      have hgt := hB_gt1 t ht
      exact ((aux6 hgt).comp_hasDerivWithinAt t hdB).congr_deriv
        (by dsimp only [dF]; ring)
    have hdF_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, dF t ≤ warpedSpeed (γ t) (dγ t) := by
      intro t ht; have hsh : 0 < Real.sinh (γ t).1 := Real.sinh_pos_iff.mpr (hγ.2.1 t ht).1
      have hgt := hB_gt1 t ht
      have hden : 0 < Real.sqrt (B t ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith only [hgt])
      let P := Real.cosh z₁.rad * Real.sinh (γ t).1 * Real.cosh ε -
        Real.sinh z₁.rad * Real.cosh (γ t).1 * Real.cos (Θ t)
      let Qs := Real.sinh z₁.rad * Real.sin (Θ t)
      have hPQ : P ^ 2 + Qs ^ 2 ≤ B t ^ 2 - 1 := by
        have hid : (B t ^ 2 - 1) - (P ^ 2 + Qs ^ 2) = Real.cosh z₁.rad ^ 2 * Real.sinh ε ^ 2 := by
          dsimp only [B, P, Qs]
          linear_combination
            Real.cosh z₁.rad ^ 2 * Real.cosh ε ^ 2 * Real.cosh_sq_sub_sinh_sq (γ t).1 -
            Real.sinh z₁.rad ^ 2 * Real.cos (Θ t) ^ 2 * Real.cosh_sq_sub_sinh_sq (γ t).1 -
            Real.sinh z₁.rad ^ 2 * Real.cos_sq_add_sin_sq (Θ t) +
            Real.cosh z₁.rad ^ 2 * Real.cosh_sq_sub_sinh_sq ε +
            Real.cosh_sq_sub_sinh_sq z₁.rad
        nlinarith only [hid, sq_nonneg (Real.cosh z₁.rad * Real.sinh ε)]
      have hdΘ_sq : dΘ t ^ 2 ≤ ‖(dγ t).2‖ ^ 2 := by
        dsimp only [dΘ]; rw [div_pow, div_le_iff₀ (sq_pos_of_pos (hΘ_pos t))]
        have hcs : inner ℝ ((γ t).2 - z₁.dir) (dγ t).2 ^ 2 ≤
            ‖(γ t).2 - z₁.dir‖ ^ 2 * ‖(dγ t).2‖ ^ 2 := by
          rw [← sq_abs, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        have hΘsq : Θ t ^ 2 = ‖(γ t).2 - z₁.dir‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
        rw [hΘsq]; nlinarith only [hcs, sq_nonneg ε, sq_nonneg ‖(dγ t).2‖]
      have hdB_sq : dB t ^ 2 ≤ (B t ^ 2 - 1) * warpedMetric (γ t) (dγ t) (dγ t) := by
        have hrew : dB t = P * (dγ t).1 + Qs * (Real.sinh (γ t).1 * dΘ t) := by
          dsimp only [dB, P, Qs]; ring
        have hcs : dB t ^ 2 ≤ (P ^ 2 + Qs ^ 2) *
            ((dγ t).1 ^ 2 + (Real.sinh (γ t).1 * dΘ t) ^ 2) := by
          rw [hrew]; nlinarith only [sq_nonneg (P * (Real.sinh (γ t).1 * dΘ t) - Qs * (dγ t).1)]
        have hwm : (dγ t).1 ^ 2 + (Real.sinh (γ t).1 * dΘ t) ^ 2 ≤
            warpedMetric (γ t) (dγ t) (dγ t) := by
          unfold warpedMetric; rw [real_inner_self_eq_norm_sq]
          nlinarith only [hdΘ_sq, sq_nonneg (Real.sinh (γ t).1)]
        exact le_trans hcs (mul_le_mul hPQ hwm (by positivity) (by nlinarith only [hgt]))
      dsimp only [dF]; rw [div_le_iff₀ hden]
      by_cases hdBn : dB t ≤ 0
      · exact le_trans hdBn (mul_nonneg (Real.sqrt_nonneg _) hden.le)
      have hwm_nn : 0 ≤ warpedMetric (γ t) (dγ t) (dγ t) := by
        unfold warpedMetric; rw [real_inner_self_eq_norm_sq]
        nlinarith only [sq_nonneg (dγ t).1, sq_nonneg (Real.sinh (γ t).1), sq_nonneg ‖(dγ t).2‖]
      rw [← Real.sqrt_sq (not_le.mp hdBn).le]; unfold warpedSpeed
      rw [mul_comm, ← Real.sqrt_mul (by nlinarith only [hgt] : 0 ≤ B t ^ 2 - 1)]
      exact Real.sqrt_le_sqrt hdB_sq
    have hdF_cont : ContinuousOn dF (Set.Icc 0 1) := by
      have hg_c := hγ.1.continuousOn
      have hΘ_c : ContinuousOn Θ (Set.Icc 0 1) :=
        (((continuous_snd.comp_continuousOn hg_c).sub continuousOn_const).norm.pow 2 |>.add
          continuousOn_const).sqrt
      have hB_c : ContinuousOn B (Set.Icc 0 1) :=
        ((continuousOn_const.mul (Real.continuous_cosh.comp_continuousOn
          (continuous_fst.comp_continuousOn hg_c))).mul continuousOn_const).sub
          ((continuousOn_const.mul (Real.continuous_sinh.comp_continuousOn
            (continuous_fst.comp_continuousOn hg_c))).mul
            (Real.continuous_cos.comp_continuousOn hΘ_c))
      have hdΘ_c : ContinuousOn dΘ (Set.Icc 0 1) :=
        (aux9 ((continuous_snd.comp_continuousOn hg_c).sub continuousOn_const)
          (continuous_snd.comp_continuousOn hdγ_cont)).div hΘ_c (fun t _ => (hΘ_pos t).ne')
      have hdB_c : ContinuousOn dB (Set.Icc 0 1) :=
        ((((continuousOn_const.mul (Real.continuous_sinh.comp_continuousOn
          (continuous_fst.comp_continuousOn hg_c))).mul continuousOn_const).sub
          ((continuousOn_const.mul (Real.continuous_cosh.comp_continuousOn
            (continuous_fst.comp_continuousOn hg_c))).mul
            (Real.continuous_cos.comp_continuousOn hΘ_c))).mul
          (continuous_fst.comp_continuousOn hdγ_cont)).add
          (((continuousOn_const.mul (Real.continuous_sinh.comp_continuousOn
            (continuous_fst.comp_continuousOn hg_c))).mul
            (Real.continuous_sin.comp_continuousOn hΘ_c)).mul hdΘ_c)
      exact hdB_c.div (((hB_c.pow 2).sub continuousOn_const).sqrt) fun t ht =>
        (Real.sqrt_pos.mpr (by nlinarith only [hB_gt1 t ht])).ne'
    have hsp_cont : ContinuousOn (fun t => warpedSpeed (γ t) (dγ t)) (Set.Icc 0 1) := by
      have hg_c := hγ.1.continuousOn; have hc1 := continuous_fst.comp_continuousOn hdγ_cont
      have hc2 := continuous_snd.comp_continuousOn hdγ_cont
      exact ((hc1.mul hc1).add (((Real.continuous_sinh.comp_continuousOn
        (continuous_fst.comp_continuousOn hg_c)).pow 2).mul (aux9 hc2 hc2))).sqrt
    have hF_cont : ContinuousOn (Fε ε) (Set.Icc 0 1) := fun t ht => (hF_hd t ht).continuousWithinAt
    have hdF_int : IntervalIntegrable dF MeasureTheory.volume 0 1 :=
      (show ContinuousOn dF (Set.uIcc 0 1) by rwa [Set.uIcc_of_le zero_le_one]).intervalIntegrable
    have hsp_int : IntervalIntegrable (fun t =>
      warpedSpeed (γ t) (dγ t)) MeasureTheory.volume 0 1 :=
      (show ContinuousOn (fun t => warpedSpeed (γ t) (dγ t)) (Set.uIcc 0 1) by
        rwa [Set.uIcc_of_le zero_le_one]).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont
      (fun t ht => (hF_hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hdF_int
    have hint_le : (∫ t in (0 : ℝ)..1, dF t) ≤ ∫ t in (0 : ℝ)..1, warpedSpeed (γ t) (dγ t) :=
      intervalIntegral.integral_mono_on zero_le_one hdF_int hsp_int hdF_le
    have hint_eq : (∫ t in (0 : ℝ)..1, warpedSpeed (γ t) (dγ t)) = warpedCurveLength γ := by
      refine intervalIntegral.integral_congr_ae ?_
      have h1 : ∀ᵐ t : ℝ, t ≠ 1 := by rw [MeasureTheory.ae_iff]; simp
      filter_upwards [h1] with t hne ht
      rw [Set.uIoc_of_le zero_le_one] at ht; rw [hdγ_eq_ioo t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩]
    linarith only [hftc, hint_le, hint_eq]
  have hlim : Filter.Tendsto (fun ε => Fε ε 1 - Fε ε 0) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (dist z₁ z₂)) := by
    have hc : Continuous (fun ε => Fε ε 1 - Fε ε 0) := by
      have hc1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (fun ε => Fε ε t) := fun t ht =>
        aux5 (by fun_prop) fun ε =>
          by
            have h1 := le_trans (Real.one_le_cosh (z₁.rad - (γ t).1))
              (aux52 (θ := Real.sqrt (‖(γ t).2 - z₁.dir‖ ^ 2 + ε ^ 2))
                z₁.rad_pos.le (hγ.2.1 t ht).1.le)
            have hcc := mul_pos (Real.cosh_pos z₁.rad) (Real.cosh_pos (γ t).1)
            nlinarith only [h1, hcc, Real.one_le_cosh ε]
      exact (hc1 1 ⟨zero_le_one, le_rfl⟩).sub (hc1 0 ⟨le_rfl, zero_le_one⟩)
    have hval : Fε 0 1 - Fε 0 0 = dist z₁ z₂ := by
      dsimp only [Fε]; rw [hγ.2.2.1, hγ.2.2.2]
      simp only [HypCone.toProd, Real.cosh_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, sub_self, norm_zero, Real.sqrt_zero, Real.cos_zero,
        ← dist_eq_norm, dist_comm z₂.dir, Real.sqrt_sq dist_nonneg]
      have h0 : Real.cosh z₁.rad * Real.cosh z₁.rad - Real.sinh z₁.rad * Real.sinh z₁.rad = 1 := by
        linear_combination Real.cosh_sq_sub_sinh_sq z₁.rad
      rw [h0, arcosh_one, sub_zero]; rfl
    exact hval ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsGT_neBot 0
  exact le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT hε₀_pos) hstep)

private lemma aux_lc_uniq {k : ℕ} (Ω : AdmissibleLink k) (z₁ z₂ : HypCone Ω) :
    ∀ η : ℝ → ℝ × Link k,
    IsLeviCivitaGeodesic Ω.carrier η → η 0 = z₁.toProd → η 1 = z₂.toProd →
    (z₁.dir = z₂.dir → ∀ t ∈ Set.Icc (0 : ℝ) 1, η t = ((1 - t) * z₁.rad + t * z₂.rad, z₁.dir)) ∧
    (z₁.dir ≠ z₂.dir → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let d := dist z₁ z₂
      let L := dist z₁.dir z₂.dir
      Real.cosh (η t).1 = (Real.sinh ((1 - t) * d) * Real.cosh z₁.rad +
        Real.sinh (t * d) * Real.cosh z₂.rad) / Real.sinh d ∧
      ∃ s ∈ Set.Icc (0 : ℝ) L, (η t).2 = (1 - s / L) • z₁.dir + (s / L) • z₂.dir ∧
        Real.sinh (η t).1 * Real.cos s = (Real.sinh ((1 - t) * d) * Real.sinh z₁.rad +
          Real.sinh (t * d) * Real.sinh z₂.rad * Real.cos L) / Real.sinh d) := by
  have hode_uniq : ∀ (c : ℝ) (W W' : ℝ → ℝ), 0 < c → ContinuousOn W (Set.Icc 0 1) →
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt W (W' t) t ∧ HasDerivAt W' (c ^ 2 * W t) t) →
      W 0 = 0 → W 1 = 0 → ∀ t ∈ Set.Icc (0 : ℝ) 1, W t = 0 := by
    intro c W W' hc hWc hWd hW0 hW1
    have hle0 : ∀ f f' : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) →
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t ∧ HasDerivAt f' (c ^ 2 * f t) t) →
        f 0 = 0 → f 1 = 0 → ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ 0 := by
      intro f f' hfc hfd hf0 hf1 t ht
      obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hfc
      by_contra hpos
      have hfm : 0 < f tm := lt_of_lt_of_le (not_le.mp hpos) (hmax ht)
      have htm_ioo : tm ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne htm.1 fun h => hfm.ne' (h ▸ hf0),
          lt_of_le_of_ne htm.2 fun h => hfm.ne' (h.symm ▸ hf1)⟩
      have hmax_loc : IsLocalMax f tm := hmax.isLocalMax (Icc_mem_nhds htm_ioo.1 htm_ioo.2)
      have hfp0 : f' tm = 0 := hmax_loc.hasDerivAt_eq_zero (hfd tm htm_ioo).1
      have hfpp : 0 < c ^ 2 * f tm := mul_pos (sq_pos_of_pos hc) hfm
      have hsl : {s | (c ^ 2 * f tm) / 2 < slope f' tm s} ∈ nhdsWithin tm ({tm}ᶜ) :=
        hasDerivAt_iff_tendsto_slope.mp (hfd tm htm_ioo).2 (Ioi_mem_nhds (half_lt_self hfpp))
      rw [Metric.mem_nhdsWithin_iff] at hsl; obtain ⟨δ, hδ, hball⟩ := hsl
      let δ₁ : ℝ := min (δ / 2) ((1 - tm) / 2)
      have hδ₁ : 0 < δ₁ := lt_min (half_pos hδ) (half_pos (sub_pos.mpr htm_ioo.2))
      have hfp_pos : ∀ s ∈ Set.Ioo tm (tm + δ₁), 0 < f' s := fun s hs => by
        have hmem : s ∈ Metric.ball tm δ ∩ {tm}ᶜ :=
          ⟨Metric.mem_ball.mpr (by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
            linarith only [hs.2, min_le_left (δ / 2) ((1 - tm) / 2), hδ]), hs.1.ne'⟩
        have hgt : 0 < (f' s - f' tm) / (s - tm) := by
          have hb : (c ^ 2 * f tm) / 2 < slope f' tm s := hball hmem
          rw [slope_def_field] at hb; exact lt_trans (half_pos hfpp) hb
        rw [hfp0, sub_zero] at hgt; exact (div_pos_iff_of_pos_right (sub_pos.mpr hs.1)).mp hgt
      have hs_ioo : ∀ s ∈ Set.Icc tm (tm + δ₁), s ∈ Set.Ioo (0 : ℝ) 1 := fun s hs =>
        ⟨lt_of_lt_of_le htm_ioo.1 hs.1,
          by linarith only [hs.2, min_le_right (δ / 2) ((1 - tm) / 2), htm_ioo.2]⟩
      obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope f f' (by linarith only [hδ₁])
        (fun s hs => (hfd s (hs_ioo s hs)).1.continuousAt.continuousWithinAt)
        (fun s hs => (hfd s (hs_ioo s ⟨hs.1.le, hs.2.le⟩)).1)
      have hlt_f : f tm < f (tm + δ₁) := by
        have hp := hfp_pos ξ hξ; rw [hmvt, add_sub_cancel_left] at hp
        have := (div_pos_iff_of_pos_right hδ₁).mp hp; linarith only [this]
      have hmem1 := hs_ioo (tm + δ₁) ⟨by linarith only [hδ₁], le_rfl⟩
      exact hlt_f.not_ge (hmax ⟨hmem1.1.le, hmem1.2.le⟩)
    intro t ht; refine le_antisymm (hle0 W W' hWc hWd hW0 hW1 t ht) ?_
    have := hle0 (fun s => -W s) (fun s => -W' s) hWc.neg
      (fun s hs => ⟨(hWd s hs).1.neg, by exact ((hWd s hs).2.neg).congr_deriv (by ring)⟩)
      (by simp [hW0]) (by simp [hW1]) t ht
    linarith only [this]
  intro η hη hη0 hη1
  have hη_d1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt η (deriv η t) t := fun t ht =>
    ((hη.1.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by norm_num)).hasDerivAt
  have hη_d2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (deriv η) (deriv (deriv η) t) t := fun t ht =>
    ((((hη.1.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_num))
      |>.differentiableOn one_ne_zero).differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
  have hη_c : ContinuousOn η (Set.Icc 0 1) := hη.1.continuousOn
  let dη : ℝ → ℝ × Link k := fun t => derivWithin η (Set.Icc 0 1) t
  have hdη_c : ContinuousOn dη (Set.Icc 0 1) :=
    (hη.1.of_le (by norm_num)).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hdη_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, dη t = deriv η t := fun t ht =>
    derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  have hode : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (deriv (deriv η) t).1 = Real.sinh (η t).1 * Real.cosh (η t).1 * ‖(deriv η t).2‖ ^ 2 ∧
      (deriv (deriv η) t).2 =
        -(2 * (Real.cosh (η t).1 / Real.sinh (η t).1) * (deriv η t).1) • (deriv η t).2 := by
    intro t ht; have h0 := hη.2.2 t ht
    have h1 := congr_arg Prod.fst h0; have h2 := congr_arg Prod.snd h0
    simp only [warpedChristoffel, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
      real_inner_self_eq_norm_sq] at h1 h2
    refine ⟨by linarith only [h1], ?_⟩
    have h2' := eq_neg_of_add_eq_zero_left h2
    rw [h2', ← add_smul, smul_smul, ← neg_smul]; congr 1; ring
  let J : ℝ → Link k := fun t => (Real.sinh (η t).1 ^ 2) • (dη t).2
  have hJ_c : ContinuousOn J (Set.Icc 0 1) :=
    ((Real.continuous_sinh.comp_continuousOn (continuous_fst.comp_continuousOn hη_c)).pow 2).smul
      (continuous_snd.comp_continuousOn hdη_c)
  have hJ_d0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt J 0 t := by
    intro t ht
    have hsh_ne : Real.sinh (η t).1 ≠ 0 :=
      (Real.sinh_pos_iff.mpr (hη.2.1 t ⟨ht.1.le, ht.2.le⟩).1).ne'
    have hdr : HasDerivAt (fun x => (η x).1) (deriv η t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ (Link k)).hasFDerivAt.comp_hasDerivAt t (hη_d1 t ht)
    have hdv' : HasDerivAt (fun x => (deriv η x).2) (deriv (deriv η) t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ (Link k)).hasFDerivAt.comp_hasDerivAt t (hη_d2 t ht)
    have h1 := (((Real.hasDerivAt_sinh (η t).1).comp t hdr).pow 2).smul hdv'
    have hev : (fun x => (Real.sinh (η x).1 ^ 2) • (deriv η x).2) =ᶠ[nhds t] J := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx; simp [J, hdη_eq x hx]
    refine (h1.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [(hode t ht).2, smul_smul]
    have : Real.sinh (η t).1 ^ 2 *
        -(2 * (Real.cosh (η t).1 / Real.sinh (η t).1) * (deriv η t).1) +
        2 * Real.sinh (η t).1 ^ (2 - 1) * (Real.cosh (η t).1 * (deriv η t).1) = 0 := by
      field_simp [hsh_ne]; ring
    have h0s : (2 : ℝ) * (Real.sinh (η t).1) ^ (2 - 1) * (Real.cosh (η t).1 * (deriv η t).1) +
        Real.sinh (η t).1 ^ 2 * -(2 * (Real.cosh (η t).1 / Real.sinh (η t).1) * (deriv η t).1) =
        0 := by linarith only [this]
    dsimp only [Function.comp_apply, Pi.pow_apply]
    rw [add_comm, ← add_smul, Nat.cast_ofNat, h0s, zero_smul]
  have hconst_Icc : ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (g : ℝ → F),
      ContinuousOn g (Set.Icc 0 1) → (∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g 0 x) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = g 0 := fun {F} _ _ g hgc hgd t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | htp
    · rfl
    let L : ℝ → ℝ := fun x => inner ℝ (g t - g 0) (g x)
    have hLc : ContinuousOn L (Set.Icc 0 t) :=
      aux9 continuousOn_const (hgc.mono (Set.Icc_subset_Icc_right ht.2))
    have hLd : ∀ x ∈ Set.Ioo 0 t, HasDerivAt L 0 x := fun x hx =>
      (HasFDerivAt.comp_hasDerivAt (f := fun y => (g t - g 0, g y)) x
        ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := F)).hasFDerivAt (g t - g 0, g x))
        (aux8 (hasDerivAt_const x (g t - g 0))
          (hgd x ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩))).congr_deriv (by simp)
    obtain ⟨_, _, hsc⟩ := exists_hasDerivAt_eq_slope L (fun _ => (0 : ℝ)) htp hLc hLd
    dsimp only [L] at hsc
    rw [sub_zero, ← inner_sub_right, real_inner_self_eq_norm_sq, eq_div_iff htp.ne',
      zero_mul] at hsc
    have hsq0 : ‖g t - g 0‖ ^ 2 = 0 := hsc.symm
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  have hJ_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, J t = J 0 := hconst_Icc J hJ_c hJ_d0
  let E : ℝ → ℝ := fun t => warpedMetric (η t) (dη t) (dη t)
  have hE_c : ContinuousOn E (Set.Icc 0 1) := by
    have c1 := continuous_fst.comp_continuousOn hdη_c
    have c2 := continuous_snd.comp_continuousOn hdη_c
    exact (c1.mul c1).add (((Real.continuous_sinh.comp_continuousOn
      (continuous_fst.comp_continuousOn hη_c)).pow 2).mul (aux9 c2 c2))
  have hE_d0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt E 0 t := by
    intro t ht
    have hsh_ne : Real.sinh (η t).1 ≠ 0 :=
      (Real.sinh_pos_iff.mpr (hη.2.1 t ⟨ht.1.le, ht.2.le⟩).1).ne'
    have hdr := (ContinuousLinearMap.fst ℝ ℝ (Link k)).hasFDerivAt.comp_hasDerivAt t (hη_d1 t ht)
    have hdr' := (ContinuousLinearMap.fst ℝ ℝ (Link k)).hasFDerivAt.comp_hasDerivAt t (hη_d2 t ht)
    have hdv' := (ContinuousLinearMap.snd ℝ ℝ (Link k)).hasFDerivAt.comp_hasDerivAt t (hη_d2 t ht)
    have hdv_i : HasDerivAt (fun x => inner ℝ (deriv η x).2 (deriv η x).2)
        (inner ℝ (deriv η t).2 (deriv (deriv η) t).2 +
          inner ℝ (deriv (deriv η) t).2 (deriv η t).2) t :=
      HasFDerivAt.comp_hasDerivAt (f := fun x => ((deriv η x).2, (deriv η x).2)) t
        ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Link k)).hasFDerivAt
          ((deriv η t).2, (deriv η t).2)) (aux8 hdv' hdv')
    have h1 := (hdr'.mul hdr').add ((((Real.hasDerivAt_sinh (η t).1).comp t hdr).pow 2).mul hdv_i)
    refine (h1.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      simp [E, warpedMetric, hdη_eq x hx])).congr_deriv ?_
    dsimp only [Function.comp_apply, Pi.pow_apply, ContinuousLinearMap.coe_fst']
    rw [(hode t ht).1, (hode t ht).2]
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hsh_ne]; ring
  have hE_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, E t = E 0 := hconst_Icc E hE_c hE_d0
  let φ : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, (1 / Real.sinh (η τ).1 ^ 2)
  have hinv_c : ContinuousOn (fun τ => 1 / Real.sinh (η τ).1 ^ 2) (Set.Icc 0 1) :=
    continuousOn_const.div
      ((Real.continuous_sinh.comp_continuousOn (continuous_fst.comp_continuousOn hη_c)).pow 2)
      (fun τ hτ => (sq_pos_of_pos (Real.sinh_pos_iff.mpr (hη.2.1 τ hτ).1)).ne')
  have hinv_int : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun τ => 1 / Real.sinh (η τ).1 ^ 2) MeasureTheory.volume a b :=
    fun a ha b hb => (hinv_c.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hφ_dw : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt φ (1 / Real.sinh (η t).1 ^ 2) (Set.Icc 0 1) t := fun t ht => by
    let cl : ℝ → ℝ := fun u => max 0 (min 1 u)
    have hcl_mem : ∀ u, cl u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hcl_id : ∀ u ∈ Set.Icc (0 : ℝ) 1, cl u = u := fun u hu => by
      simp [cl, min_eq_right hu.2, max_eq_right hu.1]
    have hg_c : Continuous (fun u => 1 / Real.sinh (η (cl u)).1 ^ 2) :=
      hinv_c.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hcl_mem
    have hd := (intervalIntegral.integral_hasDerivAt_right
      (hg_c.intervalIntegrable 0 t) (hg_c.stronglyMeasurableAtFilter _ _) hg_c.continuousAt)
      |>.hasDerivWithinAt (s := Set.Icc 0 1)
    rw [hcl_id t ht] at hd
    refine hd.congr (fun s hs => intervalIntegral.integral_congr fun u hu => ?_)
      (intervalIntegral.integral_congr fun u hu => ?_)
    · rw [Set.uIcc_of_le hs.1] at hu; rw [hcl_id u ⟨hu.1, le_trans hu.2 hs.2⟩]
    · rw [Set.uIcc_of_le ht.1] at hu; rw [hcl_id u ⟨hu.1, le_trans hu.2 ht.2⟩]
  have hφ_d : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (1 / Real.sinh (η t).1 ^ 2) t :=
    fun t ht => (hφ_dw t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hφ_c : ContinuousOn φ (Set.Icc 0 1) := fun t ht => (hφ_dw t ht).continuousWithinAt
  have hv_form : ∀ t ∈ Set.Icc (0 : ℝ) 1, (η t).2 = z₁.dir + φ t • J 0 := by
    let diff : ℝ → Link k := fun t => (η t).2 - (z₁.dir + φ t • J 0)
    have hdc : ContinuousOn diff (Set.Icc 0 1) :=
      (continuous_snd.comp_continuousOn hη_c).sub (continuousOn_const.add (hφ_c.smul
        continuousOn_const))
    have hdd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt diff 0 t := fun t ht => by
      have hdv := (ContinuousLinearMap.snd ℝ ℝ (Link k)).hasFDerivAt.comp_hasDerivAt t (hη_d1 t
        ht)
      have h := hdv.sub (((hφ_d t ht).smul_const (J 0)).const_add z₁.dir); refine h.congr_deriv ?_
      rw [← hJ_const t ⟨ht.1.le, ht.2.le⟩]; dsimp only [J]; rw [hdη_eq t ht, smul_smul]
      have hne : Real.sinh (η t).1 ^ 2 ≠ 0 :=
        (sq_pos_of_pos (Real.sinh_pos_iff.mpr (hη.2.1 t ⟨ht.1.le, ht.2.le⟩).1)).ne'
      dsimp only [ContinuousLinearMap.coe_snd']; rw [one_div_mul_cancel hne, one_smul, sub_self]
    have hconst := hconst_Icc diff hdc hdd; intro t ht
    have h0 : diff 0 = 0 := by simp [diff, φ, hη0, HypCone.toProd]
    exact sub_eq_zero.mp ((hconst t ht).trans h0)
  have hφ1_pos : 0 < φ 1 := by
    obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
      (continuous_fst.comp_continuousOn hη_c)
    let M : ℝ := Real.sinh (η tm).1 ^ 2
    have hM_pos : 0 < M := sq_pos_of_pos (Real.sinh_pos_iff.mpr (hη.2.1 tm htm).1)
    have hle : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 1 / M ≤ 1 / Real.sinh (η τ).1 ^ 2 := fun τ hτ =>
      one_div_le_one_div_of_le (sq_pos_of_pos (Real.sinh_pos_iff.mpr (hη.2.1 τ hτ).1))
        (pow_le_pow_left₀ (Real.sinh_pos_iff.mpr (hη.2.1 τ hτ).1).le
          (Real.sinh_le_sinh.mpr (hmax hτ)) 2)
    have hint := intervalIntegral.integral_mono_on zero_le_one
      intervalIntegrable_const (hinv_int 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩) hle
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hint
    exact lt_of_lt_of_le (by positivity) hint
  constructor
  · intro hv_eq t ht
    have h1 := hv_form 1 ⟨zero_le_one, le_rfl⟩; rw [hη1] at h1; dsimp only [HypCone.toProd] at h1
    rw [← hv_eq] at h1
    have hJ0 : J 0 = 0 :=
      (smul_eq_zero.mp (add_eq_left.mp h1.symm)).resolve_left hφ1_pos.ne'
    have hv_t : (η t).2 = z₁.dir := by rw [hv_form t ht, hJ0, smul_zero, add_zero]
    have hdv0 : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, (deriv η τ).2 = 0 := fun τ hτ => by
      have h := hJ_const τ ⟨hτ.1.le, hτ.2.le⟩
      rw [hJ0] at h; dsimp only [J] at h; rw [hdη_eq τ hτ] at h
      exact (smul_eq_zero.mp h).resolve_left
        (sq_pos_of_pos (Real.sinh_pos_iff.mpr (hη.2.1 τ ⟨hτ.1.le, hτ.2.le⟩).1)).ne'
    have hdr'_const : ∀ τ ∈ Set.Icc (0 : ℝ) 1, (dη τ).1 = (dη 0).1 :=
      hconst_Icc (fun s => (dη s).1) (continuous_fst.comp_continuousOn hdη_c) fun x hx => by
        have hd : HasDerivAt (fun s => (deriv η s).1) (deriv (deriv η) x).1 x :=
          (ContinuousLinearMap.fst ℝ ℝ (Link k)).hasFDerivAt.comp_hasDerivAt x (hη_d2 x hx)
        have hev : (fun s => (dη s).1) =ᶠ[nhds x] (fun s => (deriv η s).1) := by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs; rw [hdη_eq s hs]
        exact (hd.congr_of_eventuallyEq hev).congr_deriv (by
          rw [(hode x hx).1, hdv0 x hx, norm_zero]; ring)
    let rlin : ℝ → ℝ := fun s => (η s).1 - (z₁.rad + s * (dη 0).1)
    have hrlin_const : ∀ s ∈ Set.Icc (0 : ℝ) 1, rlin s = 0 := fun s hs =>
      (hconst_Icc rlin ((continuous_fst.comp_continuousOn hη_c).sub
        (continuousOn_const.add (continuousOn_id.mul continuousOn_const))) (fun x hx => by
          have hdr : HasDerivAt (fun τ => (η τ).1) (deriv η x).1 x :=
            (ContinuousLinearMap.fst ℝ ℝ (Link k)).hasFDerivAt.comp_hasDerivAt x (hη_d1 x hx)
          exact (hdr.sub (((hasDerivAt_id x).mul_const (dη 0).1).const_add z₁.rad)).congr_deriv
            (by rw [← hdη_eq x hx, hdr'_const x ⟨hx.1.le, hx.2.le⟩]; simp)) s hs).trans
        (by simp [rlin, hη0, HypCone.toProd])
    have hd0_val : (dη 0).1 = z₂.rad - z₁.rad := by
      have := hrlin_const 1 ⟨zero_le_one, le_rfl⟩
      simp only [rlin, hη1, HypCone.toProd, one_mul] at this; linarith only [this]
    have hr_t : (η t).1 = (1 - t) * z₁.rad + t * z₂.rad := by
      have := hrlin_const t ht; dsimp only [rlin] at this; rw [hd0_val] at this
      linarith only [this]
    exact Prod.ext hr_t hv_t
  · intro hv_ne t ht d L
    have hL_pos : 0 < L := dist_pos.mpr hv_ne
    have hL_pi : L < Real.pi := Ω.diam_lt_pi z₁.dir z₁.dir_mem z₂.dir z₂.dir_mem
    have h1 := hv_form 1 ⟨zero_le_one, le_rfl⟩; rw [hη1] at h1; dsimp only [HypCone.toProd] at h1
    have hJ_eq : φ 1 • J 0 = z₂.dir - z₁.dir := eq_sub_of_add_eq' h1.symm
    have hJ_norm : ‖J 0‖ = L / φ 1 := by
      have := congr_arg norm hJ_eq
      rw [norm_smul, Real.norm_of_nonneg hφ1_pos.le, ← dist_eq_norm, dist_comm] at this
      exact eq_div_of_mul_eq hφ1_pos.ne' (mul_comm (φ 1) ‖J 0‖ ▸ this)
    have hJ_pos : 0 < ‖J 0‖ := hJ_norm ▸ div_pos hL_pos hφ1_pos
    let s : ℝ → ℝ := fun τ => ‖J 0‖ * φ τ
    have hs_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, s τ ∈ Set.Icc (0 : ℝ) L := fun τ hτ => by
      have hφ_nn : 0 ≤ φ τ := intervalIntegral.integral_nonneg hτ.1 fun u _ => by positivity
      have hφ_le : φ τ ≤ φ 1 := by
        have hadd := (intervalIntegral.integral_add_adjacent_intervals
          (hinv_int 0 ⟨le_rfl, zero_le_one⟩ τ hτ) (hinv_int τ hτ 1 ⟨zero_le_one, le_rfl⟩)).symm
        have hrem : 0 ≤ ∫ u in τ..1, (1 / Real.sinh (η u).1 ^ 2) :=
          intervalIntegral.integral_nonneg hτ.2 fun u _ => by positivity
        dsimp only [φ]; linarith only [hadd, hrem]
      refine ⟨mul_nonneg hJ_pos.le hφ_nn, ?_⟩
      calc ‖J 0‖ * φ τ ≤ ‖J 0‖ * φ 1 := mul_le_mul_of_nonneg_left hφ_le hJ_pos.le
        _ = L := by rw [hJ_norm, div_mul_cancel₀ _ hφ1_pos.ne']
    have hv_s : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        (η τ).2 = (1 - s τ / L) • z₁.dir + (s τ / L) • z₂.dir := fun τ hτ => by
      rw [hv_form τ hτ]
      have hsl : s τ / L = φ τ / φ 1 := by
        dsimp only [s]; rw [hJ_norm]; field_simp [hL_pos.ne', hφ1_pos.ne']
      have hJ_sub : φ τ • J 0 = (φ τ / φ 1) • (z₂.dir - z₁.dir) := by
        rw [← hJ_eq, ← mul_smul (φ τ / φ 1) (φ 1) (J 0), div_mul_cancel₀ _ hφ1_pos.ne']
      rw [hsl, hJ_sub, sub_smul, one_smul, smul_sub]; abel
    have hE_pos : 0 < E 0 := by
      unfold E warpedMetric; rw [real_inner_self_eq_norm_sq]
      have hne : (dη 0).2 ≠ 0 := fun h0 => hJ_pos.ne' (by simp [J, h0])
      have hsh0 : 0 < Real.sinh (η 0).1 :=
        Real.sinh_pos_iff.mpr (hη.2.1 0 ⟨le_rfl, zero_le_one⟩).1
      have := mul_pos (sq_pos_of_pos hsh0) (sq_pos_of_pos (norm_pos_iff.mpr hne))
      nlinarith only [this, sq_nonneg (dη 0).1]
    let c : ℝ := Real.sqrt (E 0); have hc_pos : 0 < c := Real.sqrt_pos.mpr hE_pos
    have hc_sq : c ^ 2 = E 0 := Real.sq_sqrt hE_pos.le
    let Z₀ : ℝ → ℝ := fun τ => Real.cosh (η τ).1
    let Z₁ : ℝ → ℝ := fun τ => Real.sinh (η τ).1 * Real.cos (s τ)
    let Z₂ : ℝ → ℝ := fun τ => Real.sinh (η τ).1 * Real.sin (s τ)
    have hsd : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt s (‖J 0‖ / Real.sinh (η τ).1 ^ 2) τ :=
      fun τ hτ => by simpa [s, div_eq_mul_inv] using (hφ_d τ hτ).const_mul ‖J 0‖
    have hsp_id : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
        (deriv η τ).1 ^ 2 + Real.sinh (η τ).1 ^ 2 * (‖J 0‖ / Real.sinh (η τ).1 ^ 2) ^ 2 = c ^ 2 ∧
        ‖(deriv η τ).2‖ = ‖J 0‖ / Real.sinh (η τ).1 ^ 2 := by
      intro τ hτ
      have hsh : 0 < Real.sinh (η τ).1 := Real.sinh_pos_iff.mpr (hη.2.1 τ ⟨hτ.1.le, hτ.2.le⟩).1
      have hJc := congr_arg norm (hJ_const τ ⟨hτ.1.le, hτ.2.le⟩); dsimp only [J] at hJc
      rw [hdη_eq τ hτ, norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at hJc
      have hnv : ‖(deriv η τ).2‖ = ‖J 0‖ / Real.sinh (η τ).1 ^ 2 :=
        eq_div_of_mul_eq (sq_pos_of_pos hsh).ne' (mul_comm _ ‖(deriv η τ).2‖ ▸ hJc)
      have hEc := hE_const τ ⟨hτ.1.le, hτ.2.le⟩
      have hEc' : (deriv η τ).1 ^ 2 + Real.sinh (η τ).1 ^ 2 * (‖J 0‖ / Real.sinh (η τ).1 ^ 2) ^ 2
        = c ^ 2 := by
        rw [hc_sq, ← hEc]; dsimp only [E, warpedMetric]
        rw [hdη_eq τ hτ, real_inner_self_eq_norm_sq, hnv, sq]
      exact ⟨hEc', hnv⟩
    have hsc_pos : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc_pos
    have hmatch : ∀ (f f' : ℝ → ℝ), ContinuousOn f (Set.Icc 0 1) →
        (∀ τ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' τ) τ ∧ HasDerivAt f' (c ^ 2 * f τ) τ) →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          f τ = (Real.sinh ((1 - τ) * c) * f 0 + Real.sinh (τ * c) * f 1) / Real.sinh c := by
      intro f f' hfc hfd τ hτ
      let g : ℝ → ℝ := fun x =>
        (Real.sinh ((1 - x) * c) * f 0 + Real.sinh (x * c) * f 1) / Real.sinh c
      let g' : ℝ → ℝ := fun x =>
        (-c * Real.cosh ((1 - x) * c) * f 0 + c * Real.cosh (x * c) * f 1) / Real.sinh c
      have hgd : ∀ x : ℝ, HasDerivAt g (g' x) x ∧ HasDerivAt g' (c ^ 2 * g x) x := fun x => by
        have h1 : HasDerivAt (fun y => (1 - y) * c) (-c) x :=
          (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul_const c).congr_deriv (by ring)
        have h2 : HasDerivAt (fun y => y * c) c x := by simpa using (hasDerivAt_id x).mul_const c
        exact ⟨((((Real.hasDerivAt_sinh _).comp x h1).mul_const (f 0) |>.add
            (((Real.hasDerivAt_sinh _).comp x h2).mul_const (f 1))).div_const
            (Real.sinh c)).congr_deriv (by dsimp only [g']; ring),
          (((((Real.hasDerivAt_cosh _).comp x h1).const_mul (-c)).mul_const (f 0) |>.add
            ((((Real.hasDerivAt_cosh _).comp x h2).const_mul c).mul_const (f 1))).div_const
            (Real.sinh c)).congr_deriv (by dsimp only [g]; ring)⟩
      have hgc : ContinuousOn g (Set.Icc 0 1) :=
        fun x _ => (hgd x).1.continuousAt.continuousWithinAt
      exact sub_eq_zero.mp (hode_uniq c (fun x => f x - g x) (fun x => f' x - g' x) hc_pos
        (hfc.sub hgc) (fun x hx => ⟨(hfd x hx).1.sub (hgd x).1,
          ((hfd x hx).2.sub (hgd x).2).congr_deriv (by ring)⟩)
        (by simp [g, hsc_pos.ne']) (by simp [g, hsc_pos.ne']) τ hτ)
    have hZang : ∀ (θ₀ : ℝ) (τ : ℝ), τ ∈ Set.Icc (0 : ℝ) 1 →
        Real.sinh (η τ).1 * Real.cos (s τ - θ₀) =
          (Real.sinh ((1 - τ) * c) * (Real.sinh z₁.rad * Real.cos (-θ₀)) +
            Real.sinh (τ * c) * (Real.sinh z₂.rad * Real.cos (L - θ₀))) / Real.sinh c := by
      intro θ₀ τ hτ
      let f : ℝ → ℝ := fun x => Real.sinh (η x).1 * Real.cos (s x - θ₀)
      let sp : ℝ → ℝ := fun x => ‖J 0‖ / Real.sinh (η x).1 ^ 2
      let f' : ℝ → ℝ := fun x => Real.cosh (η x).1 * (deriv η x).1 * Real.cos (s x - θ₀) -
        Real.sinh (η x).1 * Real.sin (s x - θ₀) * sp x
      have hfc : ContinuousOn f (Set.Icc 0 1) :=
        (Real.continuous_sinh.comp_continuousOn (continuous_fst.comp_continuousOn hη_c)).mul
          (Real.continuous_cos.comp_continuousOn
            ((continuousOn_const.mul hφ_c).sub continuousOn_const))
      have hfd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x ∧
          HasDerivAt f' (c ^ 2 * f x) x := fun x hx => by
        have hsh : Real.sinh (η x).1 ≠ 0 :=
          (Real.sinh_pos_iff.mpr (hη.2.1 x ⟨hx.1.le, hx.2.le⟩).1).ne'
        have hdr := (ContinuousLinearMap.fst ℝ ℝ (Link k)).hasFDerivAt.comp_hasDerivAt x (hη_d1 x
          hx)
        have hdr' := (ContinuousLinearMap.fst ℝ ℝ (Link k)).hasFDerivAt.comp_hasDerivAt x (hη_d2 x
          hx)
        have hsd' := (hsd x hx).sub_const θ₀
        have hspd : HasDerivAt sp
            (-2 * ‖J 0‖ * Real.cosh (η x).1 * (deriv η x).1 / Real.sinh (η x).1 ^ 3) x :=
          ((hasDerivAt_const x ‖J 0‖).div (((Real.hasDerivAt_sinh _).comp x hdr).pow 2)
            (pow_ne_zero 2 hsh)).congr_deriv
            (by dsimp only [Function.comp_apply, Pi.pow_apply,
              ContinuousLinearMap.coe_fst']; field_simp [hsh]; ring)
        refine ⟨(((Real.hasDerivAt_sinh _).comp x hdr).mul
            ((Real.hasDerivAt_cos _).comp x hsd')).congr_deriv
            (by dsimp only [f', sp, Function.comp_apply, ContinuousLinearMap.coe_fst']; ring),
          (((((Real.hasDerivAt_cosh _).comp x hdr).mul hdr').mul
            ((Real.hasDerivAt_cos _).comp x hsd')).sub
            ((((Real.hasDerivAt_sinh _).comp x hdr).mul
              ((Real.hasDerivAt_sin _).comp x hsd')).mul hspd)).congr_deriv ?_⟩
        obtain ⟨hsp1, hnv⟩ := hsp_id x hx
        dsimp only [f, sp, Function.comp_apply, Pi.mul_apply, ContinuousLinearMap.coe_fst']
        rw [(hode x hx).1, hnv]
        have hsp1' : Real.sinh (η x).1 ^ 2 * (deriv η x).1 ^ 2 + ‖J 0‖ ^ 2 =
            Real.sinh (η x).1 ^ 2 * c ^ 2 := by
          have := congr_arg (Real.sinh (η x).1 ^ 2 * ·) hsp1
          field_simp [hsh] at this; linarith only [this]
        field_simp [hsh]
        linear_combination Real.cos (s x - θ₀) *
          (‖J 0‖ ^ 2 * Real.cosh_sq_sub_sinh_sq (η x).1 + Real.sinh (η x).1 ^ 2 * hsp1')
      have hs0 : s 0 = 0 := by simp [s, φ]
      have hs1 : s 1 = L := by dsimp only [s]; rw [hJ_norm, div_mul_cancel₀ _ hφ1_pos.ne']
      simpa [f, hη0, hη1, HypCone.toProd, hs0, hs1] using hmatch f f' hfc hfd τ hτ
    have hZ₀_eq : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        Z₀ τ = (Real.sinh ((1 - τ) * c) * Real.cosh z₁.rad +
          Real.sinh (τ * c) * Real.cosh z₂.rad) / Real.sinh c := fun τ hτ => by
      simpa [Z₀, hη0, hη1, HypCone.toProd] using hmatch Z₀
        (fun x => Real.sinh (η x).1 * (deriv η x).1)
        (Real.continuous_cosh.comp_continuousOn (continuous_fst.comp_continuousOn hη_c))
        (fun x hx => by
          have hdr := (ContinuousLinearMap.fst ℝ ℝ (Link k)).hasFDerivAt.comp_hasDerivAt x (hη_d1
            x hx)
          have hdr' := (ContinuousLinearMap.fst ℝ ℝ (Link k)).hasFDerivAt.comp_hasDerivAt x (hη_d2
            x hx)
          obtain ⟨hsp1, hnv⟩ := hsp_id x hx
          exact ⟨(Real.hasDerivAt_cosh _).comp x hdr,
            (((Real.hasDerivAt_sinh _).comp x hdr).mul hdr').congr_deriv (by
              dsimp only [Z₀, Function.comp_apply, ContinuousLinearMap.coe_fst']
              rw [(hode x hx).1, hnv]
              have hsp1' : Real.sinh (η x).1 ^ 2 * (deriv η x).1 ^ 2 + ‖J 0‖ ^ 2 =
                  Real.sinh (η x).1 ^ 2 * c ^ 2 := by
                have hsh := (Real.sinh_pos_iff.mpr (hη.2.1 x ⟨hx.1.le, hx.2.le⟩).1).ne'
                have := congr_arg (Real.sinh (η x).1 ^ 2 * ·) hsp1
                field_simp [hsh] at this; linarith only [this]
              have hsh := (Real.sinh_pos_iff.mpr (hη.2.1 x ⟨hx.1.le, hx.2.le⟩).1).ne'
              field_simp [hsh]
              rw [show Real.sinh (η x).1 ^ 2 * c ^ 2 =
                Real.sinh (η x).1 ^ 2 * (deriv η x).1 ^ 2 + ‖J 0‖ ^ 2 from hsp1'.symm]
              ring)⟩) τ hτ
    have hZ₁_eq : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        Z₁ τ = (Real.sinh ((1 - τ) * c) * Real.sinh z₁.rad +
          Real.sinh (τ * c) * Real.sinh z₂.rad * Real.cos L) / Real.sinh c := fun τ hτ => by
      simpa [Z₁, mul_assoc] using hZang 0 τ hτ
    have hZ₂_half : Z₂ (1 / 2) =
        (Real.sinh ((1 / 2) * c) * Real.sinh z₂.rad * Real.sin L) / Real.sinh c := by
      simpa [Z₂, Real.cos_sub_pi_div_two, Real.cos_neg, Real.cos_pi_div_two, mul_assoc] using
        hZang (Real.pi / 2) (1 / 2) ⟨by norm_num, by norm_num⟩
    have hc_eq_d : c = d := by
      have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hsh1 : Z₀ (1 / 2) ^ 2 - Z₁ (1 / 2) ^ 2 - Z₂ (1 / 2) ^ 2 = 1 := by
        dsimp only [Z₀, Z₁, Z₂]
        linear_combination Real.cosh_sq_sub_sinh_sq (η (1 / 2)).1 -
          Real.sinh (η (1 / 2)).1 ^ 2 * Real.cos_sq_add_sin_sq (s (1 / 2))
      rw [hZ₀_eq _ h12, hZ₁_eq _ h12, hZ₂_half,
        show (1 - (1 / 2 : ℝ)) * c = c / 2 by ring,
        show (1 / 2 : ℝ) * c = c / 2 by ring] at hsh1
      have h2c : Real.sinh c = 2 * Real.sinh (c / 2) * Real.cosh (c / 2) := by
        conv_lhs => rw [show c = 2 * (c / 2) by ring, Real.sinh_two_mul]
      have hs2_ne : Real.sinh (c / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hc_pos)).ne'
      have hcd : Real.cosh d = Real.cosh z₁.rad * Real.cosh z₂.rad -
          Real.sinh z₁.rad * Real.sinh z₂.rad * Real.cos L :=
        aux53 z₁.rad_pos.le z₂.rad_pos.le
      have hcc : 2 + 2 * Real.cosh d = 4 * Real.cosh (c / 2) ^ 2 := by
        rw [h2c] at hsh1; field_simp [hs2_ne, (Real.cosh_pos (c / 2)).ne'] at hsh1; rw [hcd]
        linear_combination hsh1 - Real.cosh_sq_sub_sinh_sq z₁.rad -
          Real.cosh_sq_sub_sinh_sq z₂.rad +
          Real.sinh z₂.rad ^ 2 * Real.cos_sq_add_sin_sq L
      have h2ch : 2 * Real.cosh (c / 2) ^ 2 - 1 = Real.cosh c := by
        have h1 : Real.cosh c = Real.cosh (c / 2) ^ 2 + Real.sinh (c / 2) ^ 2 := by
          conv_lhs => rw [show c = 2 * (c / 2) by ring, Real.cosh_two_mul]
        linear_combination -h1 + Real.cosh_sq_sub_sinh_sq (c / 2)
      have hceq : Real.cosh c = Real.cosh d := by linarith only [hcc, h2ch]
      exact aux3 hc_pos.le dist_nonneg hceq
    rw [hc_eq_d] at hZ₀_eq hZ₁_eq; exact ⟨hZ₀_eq t ht, s t, hs_mem t ht, hv_s t ht, hZ₁_eq t ht⟩

private lemma aux72 {k : ℕ} {Ω : AdmissibleLink k} (z₁ z₂ : HypCone Ω) :
    (∃ γ : ℝ → ℝ × Link k,
      IsLeviCivitaGeodesic Ω.carrier γ ∧ IsAdmissibleCurve Ω.carrier z₁.toProd z₂.toProd γ ∧
      warpedCurveLength γ = dist z₁ z₂ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, warpedSpeed (γ t) (deriv γ t) = dist z₁ z₂) ∧
      (∀ η : ℝ → ℝ × Link k,
        IsLeviCivitaGeodesic Ω.carrier η → η 0 = z₁.toProd → η 1 = z₂.toProd →
          ∀ t ∈ Set.Icc (0 : ℝ) 1, η t = γ t)) ∧
    dist z₁ z₂ =
      sInf {L : ℝ | ∃ γ : ℝ → ℝ × Link k,
        IsAdmissibleCurve Ω.carrier z₁.toProd z₂.toProd γ ∧ L = warpedCurveLength γ} := by
  have hgeo_uniq_gen := aux_lc_uniq Ω z₁ z₂
  suffices hex : ∃ γ : ℝ → ℝ × Link k,
      IsLeviCivitaGeodesic Ω.carrier γ ∧ IsAdmissibleCurve Ω.carrier z₁.toProd z₂.toProd γ ∧
      warpedCurveLength γ = dist z₁ z₂ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, warpedSpeed (γ t) (deriv γ t) = dist z₁ z₂) ∧
      (∀ η : ℝ → ℝ × Link k,
        IsLeviCivitaGeodesic Ω.carrier η → η 0 = z₁.toProd → η 1 = z₂.toProd →
          ∀ t ∈ Set.Icc (0 : ℝ) 1, η t = γ t) by
    refine ⟨hex, ?_⟩
    rcases hex with ⟨γ, _, hadm, hlen, _, _⟩
    refine le_antisymm (le_csInf ⟨warpedCurveLength γ, γ, hadm, rfl⟩ ?_)
      (csInf_le ⟨0, ?_⟩ ⟨γ, hadm, hlen.symm⟩)
    · rintro _ ⟨η, hη, rfl⟩; exact aux71 z₁ z₂ hη
    · rintro _ ⟨η, hη, rfl⟩; exact le_trans dist_nonneg (aux71 z₁ z₂ hη)
  by_cases hv : z₁.dir = z₂.dir
  · let γ : ℝ → ℝ × Link k := fun t => ((1 - t) * z₁.rad + t * z₂.rad, z₁.dir)
    have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ ConeDomain Ω.carrier := fun t ht =>
      ⟨by rcases eq_or_lt_of_le ht.1 with rfl | htp
          · simpa [γ] using z₁.rad_pos
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) z₁.rad_pos.le)
              (mul_pos htp z₂.rad_pos),
        z₁.dir_mem⟩
    have hd1 : deriv γ = fun _ => (z₂.rad - z₁.rad, (0 : Link k)) := by
      ext t : 1
      have h : HasDerivAt γ (z₂.rad - z₁.rad, (0 : Link k)) t := by
        exact aux8
          (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const z₁.rad).add
            ((hasDerivAt_id t).mul_const z₂.rad)).congr_deriv (by simp; ring))
          (hasDerivAt_const t z₁.dir)
      exact h.deriv
    have hd2 : deriv (deriv γ) = fun _ => (0 : ℝ × Link k) := by rw [hd1]; ext t : 1; simp
    have hcd2 : ContDiffOn ℝ 2 γ (Set.Icc 0 1) :=
      ((((contDiff_const.sub contDiff_id).mul contDiff_const).add
        (contDiff_id.mul contDiff_const)).prodMk contDiff_const).contDiffOn
    have hlc : IsLeviCivitaGeodesic Ω.carrier γ :=
      ⟨hcd2, hmem, fun t _ => by rw [hd2, hd1]; simp [warpedChristoffel]⟩
    have hadm : IsAdmissibleCurve Ω.carrier z₁.toProd z₂.toProd γ :=
      ⟨hcd2.of_le one_le_two, hmem, by simp [γ, HypCone.toProd],
        by simp [γ, HypCone.toProd, hv]⟩
    have hdist_eq : dist z₁ z₂ = |z₂.rad - z₁.rad| := by
      refine aux3 dist_nonneg (abs_nonneg _) ?_
      change Real.cosh (hypConeDistFormula z₁.toProd z₂.toProd) = _
      rw [aux53 z₁.rad_pos.le z₂.rad_pos.le]
      simp [HypCone.toProd, hv, ← Real.cosh_sub, Real.cosh_abs, abs_sub_comm]
    have hsp : ∀ t ∈ Set.Icc (0 : ℝ) 1, warpedSpeed (γ t) (deriv γ t) = dist z₁ z₂ := fun t _ => by
      rw [hd1, hdist_eq]; unfold warpedSpeed warpedMetric; simp [← sq, Real.sqrt_sq_eq_abs]
    have hlen : warpedCurveLength γ = dist z₁ z₂ := by
      unfold warpedCurveLength
      rw [intervalIntegral.integral_congr fun t ht =>
        hsp t (by rwa [Set.uIcc_of_le zero_le_one] at ht)]
      simp
    refine ⟨γ, hlc, hadm, hlen, hsp, fun η hη h0 h1 t ht => (hgeo_uniq_gen η hη h0 h1).1 hv t ht⟩
  · let L : ℝ := dist z₁.dir z₂.dir; have hL_pos : 0 < L := dist_pos.mpr hv
    have hL_pi : L < Real.pi := Ω.diam_lt_pi z₁.dir z₁.dir_mem z₂.dir z₂.dir_mem
    have hsinL : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hL_pos hL_pi
    let d : ℝ := dist z₁ z₂
    have hd_pos : 0 < d := dist_pos.mpr fun h => hv (congr_arg HypCone.dir h)
    have hsinhd : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hd_pos
    have hcd : Real.cosh d = Real.cosh z₁.rad * Real.cosh z₂.rad -
        Real.sinh z₁.rad * Real.sinh z₂.rad * Real.cos L :=
      aux53 z₁.rad_pos.le z₂.rad_pos.le
    let Y₀ : ℝ → ℝ := fun t =>
      (Real.sinh ((1 - t) * d) * Real.cosh z₁.rad + Real.sinh (t * d) * Real.cosh z₂.rad) /
        Real.sinh d
    let Y₁ : ℝ → ℝ := fun t =>
      (Real.sinh ((1 - t) * d) * Real.sinh z₁.rad +
        Real.sinh (t * d) * Real.sinh z₂.rad * Real.cos L) / Real.sinh d
    let Y₂ : ℝ → ℝ := fun t => (Real.sinh (t * d) * Real.sinh z₂.rad * Real.sin L) / Real.sinh d
    have hshell : ∀ t : ℝ, Y₀ t ^ 2 - Y₁ t ^ 2 - Y₂ t ^ 2 = 1 := fun t => by
      dsimp only [Y₀, Y₁, Y₂]; field_simp [hsinhd.ne']
      have h1d : (1 - t) * d = d - t * d := by ring
      rw [h1d, Real.sinh_sub]
      have hsh_id : (Real.sinh d * Real.cosh (t * d) - Real.cosh d * Real.sinh (t * d)) ^ 2 +
          Real.sinh (t * d) ^ 2 +
          2 * (Real.sinh d * Real.cosh (t * d) - Real.cosh d * Real.sinh (t * d)) *
            Real.sinh (t * d) * Real.cosh d = Real.sinh d ^ 2 := by
        linear_combination Real.sinh d ^ 2 * Real.cosh_sq_sub_sinh_sq (t * d) -
          Real.sinh (t * d) ^ 2 * Real.cosh_sq_sub_sinh_sq d
      linear_combination
        (Real.sinh d * Real.cosh (t * d) - Real.cosh d * Real.sinh (t * d)) ^ 2 *
          Real.cosh_sq_sub_sinh_sq z₁.rad +
        Real.sinh (t * d) ^ 2 * Real.cosh_sq_sub_sinh_sq z₂.rad +
        -Real.sinh (t * d) ^ 2 * Real.sinh z₂.rad ^ 2 * Real.cos_sq_add_sin_sq L +
        2 * (Real.sinh d * Real.cosh (t * d) - Real.cosh d * Real.sinh (t * d)) *
          Real.sinh (t * d) * (-hcd) + hsh_id
    let S : ℝ → ℝ := fun t => Real.sqrt (Y₁ t ^ 2 + Y₂ t ^ 2)
    have hA_ang : ∀ t : ℝ,
        Y₁ t * ((d * Real.cosh (t * d) * Real.sinh z₂.rad * Real.sin L) / Real.sinh d) -
        Y₂ t * ((-d * Real.cosh ((1 - t) * d) * Real.sinh z₁.rad +
          d * Real.cosh (t * d) * Real.sinh z₂.rad * Real.cos L) / Real.sinh d) =
        d * Real.sinh z₁.rad * Real.sinh z₂.rad * Real.sin L / Real.sinh d := fun t => by
      dsimp only [Y₁, Y₂]
      rw [div_mul_div_comm, div_mul_div_comm, ← sub_div,
        div_eq_div_iff (mul_ne_zero hsinhd.ne' hsinhd.ne') hsinhd.ne']
      have hadd : Real.sinh ((1 - t) * d) * Real.cosh (t * d) +
          Real.cosh ((1 - t) * d) * Real.sinh (t * d) = Real.sinh d := by
        rw [← Real.sinh_add]; congr 1; ring
      linear_combination
        d * Real.sinh d * Real.sinh z₁.rad * Real.sinh z₂.rad * Real.sin L * hadd
    let Aang : ℝ := d * Real.sinh z₁.rad * Real.sinh z₂.rad * Real.sin L / Real.sinh d
    have hAang_pos : 0 < Aang := div_pos (mul_pos (mul_pos (mul_pos hd_pos
      (Real.sinh_pos_iff.mpr z₁.rad_pos)) (Real.sinh_pos_iff.mpr z₂.rad_pos)) hsinL) hsinhd
    have hnorm_pos : ∀ t : ℝ, 0 < Y₁ t ^ 2 + Y₂ t ^ 2 := fun t => by
      by_contra hle
      have h1 : Y₁ t = 0 := by nlinarith only [not_lt.mp hle, sq_nonneg (Y₁ t), sq_nonneg (Y₂ t)]
      have h2 : Y₂ t = 0 := by nlinarith only [not_lt.mp hle, sq_nonneg (Y₁ t), sq_nonneg (Y₂ t)]
      have ha := hA_ang t; rw [h1, h2] at ha; simp only [zero_mul, sub_self] at ha
      exact hAang_pos.ne' ha.symm
    have hS_pos : ∀ t : ℝ, 0 < S t := fun t => Real.sqrt_pos.mpr (hnorm_pos t)
    have hden_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < S t + Y₁ t := fun t ht => by
      rcases eq_or_lt_of_le ht.1 with rfl | htp
      · have h1 : 0 < Y₁ 0 := by
          simp [Y₁, hsinhd.ne', z₁.rad_pos]
        linarith only [hS_pos 0, h1]
      · have h2 : 0 < Y₂ t := div_pos (mul_pos (mul_pos
          (Real.sinh_pos_iff.mpr (mul_pos htp hd_pos)) (Real.sinh_pos_iff.mpr z₂.rad_pos)) hsinL)
          hsinhd
        have hlt : |Y₁ t| < S t := by
          have : |Y₁ t| ^ 2 < S t ^ 2 := by
            rw [sq_abs, Real.sq_sqrt (hnorm_pos t).le]; nlinarith only [sq_pos_of_pos h2]
          nlinarith only [this, abs_nonneg (Y₁ t), hS_pos t]
        linarith only [(abs_lt.mp hlt).1]
    have hY₀_gt1 : ∀ t : ℝ, 1 < Y₀ t := fun t => by
      have hsq : 1 < Y₀ t ^ 2 := by linarith only [hshell t, hnorm_pos t]
      by_contra hle
      have hneg : Y₀ t < -1 := by nlinarith only [hsq, not_lt.mp hle]
      have h0 : 0 < Y₀ 0 := by simp [Y₀, hsinhd.ne', Real.cosh_pos z₁.rad]
      have hY₀c : Continuous Y₀ := by dsimp only [Y₀]; fun_prop
      have hmem : (0 : ℝ) ∈ Set.uIcc (Y₀ t) (Y₀ 0) :=
        Set.mem_uIcc.mpr (Or.inl ⟨by linarith only [hneg], h0.le⟩)
      obtain ⟨ξ, _, hξ⟩ := intermediate_value_uIcc hY₀c.continuousOn hmem
      have := hshell ξ; rw [hξ] at this; nlinarith only [this, sq_nonneg (Y₁ ξ), sq_nonneg (Y₂ ξ)]
    let rfn : ℝ → ℝ := fun t => Real.log (Y₀ t + S t)
    have hr_eq : ∀ t : ℝ, rfn t = Real.arcosh (Y₀ t) := fun t => by
      dsimp only [rfn, Real.arcosh]; congr 2; dsimp only [S]; congr 1; linarith only [hshell t]
    have hr_pos : ∀ t : ℝ, 0 < rfn t := fun t => by
      rw [hr_eq t]; exact aux2 (hY₀_gt1 t)
    have hcr : ∀ t : ℝ, Real.cosh (rfn t) = Y₀ t := fun t => by
      rw [hr_eq t]; exact Real.cosh_arcosh (hY₀_gt1 t).le
    have hsr : ∀ t : ℝ, Real.sinh (rfn t) = S t := fun t => by
      have hcs := Real.cosh_sq_sub_sinh_sq (rfn t); rw [hcr t] at hcs
      have hsp := Real.sinh_pos_iff.mpr (hr_pos t)
      rw [← Real.sqrt_sq hsp.le]; dsimp only [S]; congr 1; linarith only [hcs, hshell t]
    let sfn : ℝ → ℝ := fun t => 2 * Real.arctan (Y₂ t / (S t + Y₁ t))
    have hsc_trig : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Real.cos (sfn t) = Y₁ t / S t ∧ Real.sin (sfn t) = Y₂ t / S t := by
      intro t ht
      let u := Y₂ t / (S t + Y₁ t); have hdp := hden_pos t ht; have hSp := hS_pos t
      have hSsq : S t ^ 2 = Y₁ t ^ 2 + Y₂ t ^ 2 := Real.sq_sqrt (hnorm_pos t).le
      have h1u : 1 + u ^ 2 = 2 * S t / (S t + Y₁ t) := by
        dsimp only [u]; field_simp [hdp.ne']; linarith only [hSsq]
      have hca := Real.cos_arctan u; have hsa := Real.sin_arctan u
      have hc2 : Real.cos (sfn t) = (1 - u ^ 2) / (1 + u ^ 2) := by
        dsimp only [sfn]; rw [Real.cos_two_mul', hca, hsa]
        rw [div_pow (1 : ℝ), div_pow u, Real.sq_sqrt (by positivity), one_pow, ← sub_div]
      have hs2 : Real.sin (sfn t) = 2 * u / (1 + u ^ 2) := by
        dsimp only [sfn]; rw [Real.sin_two_mul, hsa, hca]
        have : 2 * (u / Real.sqrt (1 + u ^ 2)) * (1 / Real.sqrt (1 + u ^ 2)) =
            2 * u / Real.sqrt (1 + u ^ 2) ^ 2 := by ring
        rw [this, Real.sq_sqrt (by positivity)]
      have h1m : 1 - u ^ 2 = 2 * Y₁ t / (S t + Y₁ t) := by
        dsimp only [u]; field_simp [hdp.ne']; linarith only [hSsq]
      refine ⟨?_, ?_⟩
      · rw [hc2, h1m, h1u]; field_simp [hdp.ne', hSp.ne']
      · rw [hs2, h1u]; dsimp only [u]; field_simp [hdp.ne', hSp.ne']
    have hs_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, sfn t ∈ Set.Icc (0 : ℝ) L := by
      intro t ht
      have hY₂_nn : 0 ≤ Y₂ t := div_nonneg (mul_nonneg (mul_nonneg
        (Real.sinh_nonneg_iff.mpr (mul_nonneg ht.1 hd_pos.le))
        (Real.sinh_pos_iff.mpr z₂.rad_pos).le) hsinL.le) hsinhd.le
      have hs_nn : 0 ≤ sfn t := mul_nonneg zero_le_two
        (Real.arctan_nonneg.mpr (div_nonneg hY₂_nn (hden_pos t ht).le))
      have hs_lt_pi : sfn t < Real.pi := by
        dsimp only [sfn]; linarith only [Real.arctan_lt_pi_div_two (Y₂ t / (S t + Y₁ t))]
      have hs_eq_arc : sfn t = Real.arccos (Y₁ t / S t) := by
        rw [← (hsc_trig t ht).1, Real.arccos_cos hs_nn hs_lt_pi.le]
      refine ⟨hs_nn, ?_⟩
      have hsub : S t * Real.sin (L - sfn t) =
          (Real.sinh ((1 - t) * d) * Real.sinh z₁.rad * Real.sin L) / Real.sinh d := by
        rw [Real.sin_sub, (hsc_trig t ht).1, (hsc_trig t ht).2]
        dsimp only [Y₁, Y₂]; field_simp [(hS_pos t).ne', hsinhd.ne']; ring
      have hnn : 0 ≤ Real.sin (L - sfn t) := nonneg_of_mul_nonneg_right
        (by rw [hsub]; exact div_nonneg (mul_nonneg (mul_nonneg
          (Real.sinh_nonneg_iff.mpr (mul_nonneg (sub_nonneg.mpr ht.2) hd_pos.le))
          (Real.sinh_pos_iff.mpr z₁.rad_pos).le) hsinL.le) hsinhd.le) (hS_pos t)
      by_contra hgt
      have hlt0 : L - sfn t < 0 := sub_neg.mpr (not_le.mp hgt)
      have hgt_pi : -Real.pi < L - sfn t := by linarith only [hL_pos, hs_lt_pi]
      have hpos : 0 < Real.sin (sfn t - L) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith only [hlt0]) (by linarith only [hgt_pi])
      have : Real.sin (L - sfn t) = -Real.sin (sfn t - L) := by
        rw [show L - sfn t = -(sfn t - L) by ring, Real.sin_neg]
      linarith only [hnn, hpos, this]
    let γ : ℝ → ℝ × Link k := fun t => (rfn t, (1 - sfn t / L) • z₁.dir + (sfn t / L) • z₂.dir)
    let Y₀' : ℝ → ℝ := fun t =>
      (-d * Real.cosh ((1 - t) * d) * Real.cosh z₁.rad +
        d * Real.cosh (t * d) * Real.cosh z₂.rad) / Real.sinh d
    let Y₁' : ℝ → ℝ := fun t =>
      (-d * Real.cosh ((1 - t) * d) * Real.sinh z₁.rad +
        d * Real.cosh (t * d) * Real.sinh z₂.rad * Real.cos L) / Real.sinh d
    let Y₂' : ℝ → ℝ := fun t =>
      (d * Real.cosh (t * d) * Real.sinh z₂.rad * Real.sin L) / Real.sinh d
    have hY_d : ∀ t : ℝ, HasDerivAt Y₀ (Y₀' t) t ∧ HasDerivAt Y₀' (d ^ 2 * Y₀ t) t ∧
        HasDerivAt Y₁ (Y₁' t) t ∧ HasDerivAt Y₂ (Y₂' t) t := fun t => by
      have h1 : HasDerivAt (fun x => (1 - x) * d) (-d) t := by
        exact (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const d).congr_deriv (by
          ring)
      have h2 : HasDerivAt (fun x => x * d) d t := by simpa using (hasDerivAt_id t).mul_const d
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (((((Real.hasDerivAt_sinh _).comp t h1).mul_const _).add
          (((Real.hasDerivAt_sinh _).comp t h2).mul_const _)).div_const _).congr_deriv
          (by dsimp only [Y₀']; ring)
      · exact ((((((Real.hasDerivAt_cosh _).comp t h1).const_mul (-d)).mul_const _).add
          ((((Real.hasDerivAt_cosh _).comp t h2).const_mul d).mul_const _)).div_const _).congr_deriv
          (by dsimp only [Y₀]; ring)
      · exact (((((Real.hasDerivAt_sinh _).comp t h1).mul_const _).add
          ((((Real.hasDerivAt_sinh _).comp t h2).mul_const _).mul_const _)).div_const _).congr_deriv
          (by dsimp only [Y₁']; ring)
      · exact (((((Real.hasDerivAt_sinh _).comp t h2).mul_const _).mul_const _).div_const
          _).congr_deriv (by dsimp only [Y₂']; ring)
    have hS_d : ∀ t : ℝ, HasDerivAt S ((Y₁ t * Y₁' t + Y₂ t * Y₂' t) / S t) t := fun t =>
      ((aux0 (hnorm_pos t)).comp t
        (((hY_d t).2.2.1.pow 2).add ((hY_d t).2.2.2.pow 2))).congr_deriv
        (by dsimp only [S]; field_simp [(hS_pos t).ne']; ring)
    have horth_Y : ∀ t : ℝ, Y₀ t * Y₀' t = Y₁ t * Y₁' t + Y₂ t * Y₂' t := fun t => by
      have hd : HasDerivAt (fun x => Y₀ x ^ 2 - Y₁ x ^ 2 - Y₂ x ^ 2)
          (2 * (Y₀ t * Y₀' t - Y₁ t * Y₁' t - Y₂ t * Y₂' t)) t :=
        ((((hY_d t).1.pow 2).sub ((hY_d t).2.2.1.pow 2)).sub ((hY_d t).2.2.2.pow 2)).congr_deriv
          (by ring)
      have h0 : HasDerivAt (fun x => Y₀ x ^ 2 - Y₁ x ^ 2 - Y₂ x ^ 2) 0 t := by
        simpa only [hshell] using hasDerivAt_const t (1 : ℝ)
      linarith only [hd.unique h0]
    have hr_d1 : ∀ t : ℝ, HasDerivAt rfn (Y₀' t / S t) t := fun t => by
      have hpos : 0 < Y₀ t + S t := by linarith only [hY₀_gt1 t, hS_pos t]
      have h := (aux1 hpos).comp t ((hY_d t).1.add (hS_d t)); refine h.congr_deriv ?_
      rw [← horth_Y t]; field_simp [hpos.ne', (hS_pos t).ne']; ring
    have hs_d1 : ∀ t : ℝ, 0 < S t + Y₁ t → HasDerivAt sfn (Aang / S t ^ 2) t := fun t hdp => by
      let u := fun x => Y₂ x / (S x + Y₁ x)
      have hu : HasDerivAt u
          ((Y₂' t * (S t + Y₁ t) - Y₂ t * ((Y₁ t * Y₁' t + Y₂ t * Y₂' t) / S t + Y₁' t)) /
            (S t + Y₁ t) ^ 2) t :=
        (hY_d t).2.2.2.div ((hS_d t).add (hY_d t).2.2.1) hdp.ne'
      refine (((Real.hasDerivAt_arctan (u t)).comp t hu).const_mul 2).congr_deriv ?_
      have hSp := hS_pos t
      have hSsq : S t ^ 2 = Y₁ t ^ 2 + Y₂ t ^ 2 := Real.sq_sqrt (hnorm_pos t).le
      have h1u : 1 + u t ^ 2 = 2 * S t / (S t + Y₁ t) := by
        dsimp only [u]; field_simp [hdp.ne']; linarith only [hSsq]
      have ha : Y₁ t * Y₂' t - Y₂ t * Y₁' t = Aang := hA_ang t
      have halg : ∀ (sv y1 y2 y1p y2p : ℝ), sv ≠ 0 → sv + y1 ≠ 0 → sv ^ 2 = y1 ^ 2 + y2 ^ 2 →
          2 * (1 / (2 * sv / (sv + y1)) * ((y2p * (sv + y1) -
            y2 * ((y1 * y1p + y2 * y2p) / sv + y1p)) / (sv + y1) ^ 2)) =
          (y1 * y2p - y2 * y1p) / sv ^ 2 := fun sv y1 y2 y1p y2p h1 h2 h3 => by
        field_simp [h1, h2]; linear_combination y2p * h3
      rw [h1u, ← ha]; exact halg (S t) (Y₁ t) (Y₂ t) (Y₁' t) (Y₂' t) hSp.ne' hdp.ne' hSsq
    have hspeed_sq : ∀ t : ℝ, (Y₀' t / S t) ^ 2 + Aang ^ 2 / S t ^ 2 = d ^ 2 := fun t => by
      have hSp := hS_pos t
      have hSsq : S t ^ 2 = Y₁ t ^ 2 + Y₂ t ^ 2 := Real.sq_sqrt (hnorm_pos t).le
      have hlag : (Y₁ t ^ 2 + Y₂ t ^ 2) * (Y₁' t ^ 2 + Y₂' t ^ 2) =
          (Y₁ t * Y₁' t + Y₂ t * Y₂' t) ^ 2 + Aang ^ 2 := by
        dsimp only [Aang]; rw [← hA_ang t]; dsimp only [Y₁', Y₂']; ring
      have hmink' : Y₀' t ^ 2 - Y₁' t ^ 2 - Y₂' t ^ 2 = -d ^ 2 := by
        have h1d : (1 - t) * d = d - t * d := by ring
        dsimp only [Y₀', Y₁', Y₂']
        rw [h1d, Real.cosh_sub, div_pow, div_pow, div_pow, ← sub_div, ← sub_div,
          div_eq_iff (pow_ne_zero 2 hsinhd.ne')]
        have hch_id : (-Real.cosh d * Real.cosh (t * d) + Real.sinh d * Real.sinh (t * d)) ^ 2 +
            Real.cosh (t * d) ^ 2 +
            2 * (-Real.cosh d * Real.cosh (t * d) + Real.sinh d * Real.sinh (t * d)) *
              Real.cosh (t * d) * Real.cosh d = -Real.sinh d ^ 2 := by
          linear_combination -Real.sinh d ^ 2 * Real.cosh_sq_sub_sinh_sq (t * d) -
            Real.cosh (t * d) ^ 2 * Real.cosh_sq_sub_sinh_sq d
        linear_combination
          d ^ 2 * ((-Real.cosh d * Real.cosh (t * d) + Real.sinh d * Real.sinh (t * d)) ^ 2 *
            Real.cosh_sq_sub_sinh_sq z₁.rad +
          Real.cosh (t * d) ^ 2 * Real.cosh_sq_sub_sinh_sq z₂.rad +
          -Real.cosh (t * d) ^ 2 * Real.sinh z₂.rad ^ 2 * Real.cos_sq_add_sin_sq L +
          2 * (-Real.cosh d * Real.cosh (t * d) + Real.sinh d * Real.sinh (t * d)) *
            Real.cosh (t * d) * (-hcd) + hch_id)
      field_simp [hSp.ne']; rw [hSsq]; have ho := horth_Y t
      linear_combination -hlag - (Y₁ t ^ 2 + Y₂ t ^ 2) * hmink' +
        (Y₀ t * Y₀' t + Y₁ t * Y₁' t + Y₂ t * Y₂' t) * ho - Y₀' t ^ 2 * hshell t
    have hr_d2 : ∀ t : ℝ, HasDerivAt (fun x => Y₀' x / S x) (Y₀ t * Aang ^ 2 / S t ^ 3) t := by
      intro t; have hSp := hS_pos t
      have h := (hY_d t).2.1.div (hS_d t) hSp.ne'; refine h.congr_deriv ?_
      rw [← horth_Y t]; have hsp := hspeed_sq t; field_simp [hSp.ne'] at hsp ⊢
      have hdY : d ^ 2 * Y₀ t * S t ^ 2 = Y₀ t * (S t ^ 2 * d ^ 2) := by ring
      linear_combination hdY - Y₀ t * hsp
    have hs_d2 : ∀ t : ℝ, HasDerivAt (fun x => Aang / S x ^ 2)
        (-2 * (Y₀ t / S t) * (Y₀' t / S t) * (Aang / S t ^ 2)) t := by
      intro t; have hSp := hS_pos t
      have h := (hasDerivAt_const t Aang).div ((hS_d t).pow 2) (pow_ne_zero 2 hSp.ne')
      refine h.congr_deriv ?_
      simp only [Pi.pow_apply]; rw [← horth_Y t]; field_simp [hSp.ne']; ring
    have hsh1_cd : ContDiff ℝ 2 (fun t : ℝ => Real.sinh ((1 - t) * d)) :=
      (Real.contDiff_sinh.of_le le_top).comp ((contDiff_const.sub contDiff_id).mul contDiff_const)
    have hsh2_cd : ContDiff ℝ 2 (fun t : ℝ => Real.sinh (t * d)) :=
      (Real.contDiff_sinh.of_le le_top).comp (contDiff_id.mul contDiff_const)
    have hY₀_cd : ContDiff ℝ 2 Y₀ :=
      ((hsh1_cd.mul contDiff_const).add (hsh2_cd.mul contDiff_const)).div_const _
    have hY₁_cd : ContDiff ℝ 2 Y₁ :=
      ((hsh1_cd.mul contDiff_const).add
        ((hsh2_cd.mul contDiff_const).mul contDiff_const)).div_const _
    have hY₂_cd : ContDiff ℝ 2 Y₂ :=
      ((hsh2_cd.mul contDiff_const).mul contDiff_const).div_const _
    have hch1_c : ContDiff ℝ 1 (fun t : ℝ => Real.cosh ((1 - t) * d)) :=
      (Real.contDiff_cosh.of_le le_top).comp ((contDiff_const.sub contDiff_id).mul contDiff_const)
    have hch2_c : ContDiff ℝ 1 (fun t : ℝ => Real.cosh (t * d)) :=
      (Real.contDiff_cosh.of_le le_top).comp (contDiff_id.mul contDiff_const)
    have hY₀'_c : ContDiff ℝ 1 Y₀' :=
      (((contDiff_const.mul hch1_c).mul contDiff_const).add
        ((contDiff_const.mul hch2_c).mul contDiff_const)).div_const _
    have hY₁'_c : ContDiff ℝ 1 Y₁' :=
      (((contDiff_const.mul hch1_c).mul contDiff_const).add
        (((contDiff_const.mul hch2_c).mul contDiff_const).mul contDiff_const)).div_const _
    have hY₂'_c : ContDiff ℝ 1 Y₂' :=
      (((contDiff_const.mul hch2_c).mul contDiff_const).mul contDiff_const).div_const _
    have hSd_eq : deriv S = fun t => (Y₁ t * Y₁' t + Y₂ t * Y₂' t) / S t :=
      funext fun t => (hS_d t).deriv
    have hS_c1 : ContDiff ℝ 1 S := contDiff_one_iff_deriv.mpr
      ⟨fun t => (hS_d t).differentiableAt, hSd_eq.symm ▸
        (((hY₁_cd.continuous.mul hY₁'_c.continuous).add
          (hY₂_cd.continuous.mul hY₂'_c.continuous)).div
          (((hY₁_cd.continuous.pow 2).add (hY₂_cd.continuous.pow 2)).sqrt)
          fun t => (hS_pos t).ne')⟩
    have hS_cd : ContDiff ℝ 2 S := (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨fun t => (hS_d t).differentiableAt, by simp, hSd_eq.symm ▸
        ((((hY₁_cd.of_le one_le_two).mul hY₁'_c).add
          ((hY₂_cd.of_le one_le_two).mul hY₂'_c)).div hS_c1 fun t => (hS_pos t).ne')⟩
    have hr_cd : ContDiffOn ℝ 2 rfn (Set.Icc 0 1) :=
      ((contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun t => (hr_d1 t).differentiableAt, by simp,
        (show deriv rfn = fun t => Y₀' t / S t from funext fun t => (hr_d1 t).deriv).symm ▸
          (hY₀'_c.div hS_c1 fun t => (hS_pos t).ne')⟩).contDiffOn
    have hs_cd : ContDiffOn ℝ 2 sfn (Set.Icc 0 1) :=
      contDiffOn_const.mul ((Real.contDiff_arctan.of_le le_top).comp_contDiffOn
        (hY₂_cd.contDiffOn.div (hS_cd.add hY₁_cd).contDiffOn fun t ht => (hden_pos t ht).ne'))
    have hv_cd : ContDiffOn ℝ 2
        (fun t => (1 - sfn t / L) • z₁.dir + (sfn t / L) • z₂.dir) (Set.Icc 0 1) := by
      have hq : ContDiffOn ℝ 2 (fun t => sfn t / L) (Set.Icc 0 1) := hs_cd.div_const L
      exact ((contDiffOn_const.sub hq).smul contDiffOn_const).add (hq.smul contDiffOn_const)
    have hγ_cd : ContDiffOn ℝ 2 γ (Set.Icc 0 1) := hr_cd.prodMk hv_cd
    have hγ_d1 : ∀ t : ℝ, 0 < S t + Y₁ t →
        HasDerivAt γ (Y₀' t / S t, ((Aang / S t ^ 2) / L) • (z₂.dir - z₁.dir)) t := fun t hdp => by
      refine aux8 (hr_d1 t) ?_
      have hsd := (hs_d1 t hdp).div_const L
      exact ((((hasDerivAt_const t (1 : ℝ)).sub hsd).smul_const z₁.dir).add
        (hsd.smul_const z₂.dir)).congr_deriv
        (by rw [zero_sub, neg_smul, smul_sub]; abel)
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ ConeDomain Ω.carrier := fun t ht =>
      ⟨hr_pos t, Ω.convex z₁.dir_mem z₂.dir_mem
        (sub_nonneg.mpr ((div_le_one hL_pos).mpr (hs_mem t ht).2))
        (div_nonneg (hs_mem t ht).1 hL_pos.le) (by ring)⟩
    have hγ_lc : IsLeviCivitaGeodesic Ω.carrier γ := by
      refine ⟨hγ_cd, hγ_mem, fun t ht => ?_⟩
      have hden_c : Continuous (fun x => S x + Y₁ x) := hS_cd.continuous.add hY₁_cd.continuous
      have hev : deriv γ =ᶠ[nhds t]
          fun x => (Y₀' x / S x, ((Aang / S x ^ 2) / L) • (z₂.dir - z₁.dir)) := by
        filter_upwards [(isOpen_lt continuous_const hden_c).mem_nhds
          (hden_pos t ⟨ht.1.le, ht.2.le⟩)] with x hx
        exact pderiv_eq (hγ_d1 x hx)
      have hd2t : HasDerivAt (deriv γ) (Y₀ t * Aang ^ 2 / S t ^ 3,
          ((-2 * (Y₀ t / S t) * (Y₀' t / S t) * (Aang / S t ^ 2)) / L) • (z₂.dir - z₁.dir)) t :=
        (aux8 (hr_d2 t)
          (((hs_d2 t).div_const L).smul_const _)).congr_of_eventuallyEq hev
      have hd1_eq := pderiv_eq (hγ_d1 t (hden_pos t ⟨ht.1.le, ht.2.le⟩))
      have hd2_eq := pderiv_eq hd2t
      have hwn : ‖z₂.dir - z₁.dir‖ = L := by rw [← dist_eq_norm, dist_comm]
      exact (congr_arg₂ (· + ·) hd2_eq
        (congr_arg₂ (warpedChristoffel (γ t)) hd1_eq hd1_eq)).trans
        (lc_ode_alg (z := γ t) (w := z₂.dir - z₁.dir) (y0 := Y₀ t) (y0p := Y₀' t)
          (a := Aang) (s := S t) (l := L) (hcr t) (hsr t) hwn (hS_pos t).ne' hL_pos.ne')
    have hγ0 : γ 0 = z₁.toProd := by
      have hr0 : rfn 0 = z₁.rad := by
        rw [hr_eq 0]; simp [Y₀, hsinhd.ne', Real.arcosh_cosh z₁.rad_pos.le]
      have hs0 : sfn 0 = 0 := by dsimp only [sfn, Y₂]; simp
      simp [γ, hr0, hs0, HypCone.toProd]
    have hγ1 : γ 1 = z₂.toProd := by
      have hr1 : rfn 1 = z₂.rad := by
        rw [hr_eq 1]; simp [Y₀, hsinhd.ne', Real.arcosh_cosh z₂.rad_pos.le]
      have hs1 : sfn 1 = L := by
        have hc1 := (hsc_trig 1 ⟨zero_le_one, le_rfl⟩).1
        have hS1 : S 1 = Real.sinh z₂.rad := by rw [← hsr 1, hr1]
        rw [hS1] at hc1
        have hY1 : Y₁ 1 / Real.sinh z₂.rad = Real.cos L := by
          dsimp only [Y₁]; field_simp [hsinhd.ne', (Real.sinh_pos_iff.mpr z₂.rad_pos).ne']; simp
        rw [hY1] at hc1; have hm := hs_mem 1 ⟨zero_le_one, le_rfl⟩
        rw [← Real.arccos_cos hm.1 (le_trans hm.2 hL_pi.le), hc1,
          Real.arccos_cos hL_pos.le hL_pi.le]
      simp [γ, hr1, hs1, hL_pos.ne', HypCone.toProd]
    have hwn : ‖z₂.dir - z₁.dir‖ = L := by rw [← dist_eq_norm, dist_comm]
    have hsp : ∀ t ∈ Set.Icc (0 : ℝ) 1, warpedSpeed (γ t) (deriv γ t) = d := fun t ht =>
      (congr_arg (warpedSpeed (γ t)) (pderiv_eq (hγ_d1 t (hden_pos t ht)))).trans
        (lc_speed_alg (z := γ t) (w := z₂.dir - z₁.dir) (a := Y₀' t) (s := S t) (b := Aang)
          (l := L) (hsr t) hwn (hS_pos t).ne' hL_pos.ne' hd_pos.le (hspeed_sq t))
    have hlen : warpedCurveLength γ = d := by
      refine (intervalIntegral.integral_congr fun t ht =>
        hsp t (by rwa [Set.uIcc_of_le zero_le_one] at ht)).trans ?_
      rw [intervalIntegral.integral_const, sub_zero, one_smul]
    refine ⟨γ, hγ_lc, ⟨hγ_cd.of_le one_le_two, hγ_mem, hγ0, hγ1⟩, hlen, hsp,
      fun η hη h0 h1 t ht => ?_⟩
    obtain ⟨hc_eq, st, hst_mem, hv_eq, hs_eq⟩ := (hgeo_uniq_gen η hη h0 h1).2 hv t ht
    have hr_t : (η t).1 = rfn t :=
      aux3 (hη.2.1 t ht).1.le (hr_pos t).le (hc_eq.trans (hcr t).symm)
    have hst_eq : st = sfn t := by
      rw [hr_t, hsr t] at hs_eq
      have hcos_eq : Real.cos st = Real.cos (sfn t) := by
        rw [(hsc_trig t ht).1]; field_simp [(hS_pos t).ne']; linarith only [hs_eq]
      rw [← Real.arccos_cos hst_mem.1 (le_trans hst_mem.2 hL_pi.le), hcos_eq,
        Real.arccos_cos (hs_mem t ht).1 (le_trans (hs_mem t ht).2 hL_pi.le)]
    exact Prod.ext hr_t (hv_eq.trans (by rw [hst_eq]))

private lemma aux73 {k m : ℕ} (Ω : AdmissibleLink k)
    (q : Fin m → ℝ × Link k) (w : Fin m → ℝ) (hw : IsProbWeights w)
    (hq : ∀ i : Fin m, q i ∈ ConeDomain Ω.carrier) {C : ℝ} (hC : 0 < C)
    (hcos : ∀ v ∈ Ω.carrier, directionalCosineSum (fun i => (q i).2) w (fun i => (q i).1) v ≤ -C) :
    (∀ z ∈ ConeDomain Ω.carrier,
      ∃ d' : ℝ, HasDerivAt (fun r => coordFrechetEnergy q w (r, z.2)) d' z.1 ∧ C + z.1 ≤ d') ∧
    (∀ z ∈ ConeDomain Ω.carrier, fderiv ℝ (coordFrechetEnergy q w) z ≠ 0) ∧
    (∀ z₀ ∈ ConeDomain Ω.carrier, ∀ (T : ℝ) (c : ℝ → ℝ × Link k),
      IsNegGradFlow Ω.carrier (coordFrechetEnergy q w) z₀ T c →
      T ≤ Real.log (1 + z₀.1 / C)) := by
  have hrad_d : ∀ z ∈ ConeDomain Ω.carrier,
      ∃ d' : ℝ, HasDerivAt (fun r => coordFrechetEnergy q w (r, z.2)) d' z.1 ∧ C + z.1 ≤ d' := by
    intro z ⟨hzr, hzv⟩
    have hpt : ∀ i : Fin m, ∃ di : ℝ,
        HasDerivAt (fun r => (1 / 2) * hypConeDistFormula (r, z.2) (q i) ^ 2) di z.1 ∧
        -(q i).1 * Real.cos (dist z.2 (q i).2) + z.1 ≤ di := fun i =>
      (aux67 (hq i).1
        ⟨dist_nonneg, (Ω.diam_lt_pi z.2 hzv (q i).2 (hq i).2).le⟩).2.2 z.1 hzr
    choose di hdi hdi_ge using hpt
    refine ⟨∑ i : Fin m, w i * di i, ?_, ?_⟩
    · have h := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hdi i).const_mul (w i)
      have hfn : (fun r => ∑ i : Fin m, w i * ((1 / 2) * hypConeDistFormula (r, z.2) (q i) ^ 2)) =
          (fun r => coordFrechetEnergy q w (r, z.2)) := by
        ext r; unfold coordFrechetEnergy; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      exact hfn ▸ h
    · have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hdi_ge i) (hw.1 i)
      have hlhs : ∑ i : Fin m, w i * (-(q i).1 * Real.cos (dist z.2 (q i).2) + z.1) =
          -directionalCosineSum (fun i => (q i).2) w (fun i => (q i).1) z.2 + z.1 := by
        unfold directionalCosineSum
        have : ∑ i : Fin m, w i * (-(q i).1 * Real.cos (dist z.2 (q i).2) + z.1) =
            -(∑ i, w i * (q i).1 * Real.cos (dist z.2 (q i).2)) + (∑ i, w i) * z.1 := by
          simp only [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, hw.2, one_mul]
      linarith only [hsum, hlhs, hcos z.2 hzv]
  have hno_crit : ∀ z ∈ ConeDomain Ω.carrier, fderiv ℝ (coordFrechetEnergy q w) z ≠ 0 := by
    intro z hz h0
    by_cases hdiff : DifferentiableAt ℝ (coordFrechetEnergy q w) z
    · obtain ⟨d', hd', hge⟩ := hrad_d z hz
      have hcomp : HasDerivAt (fun r => coordFrechetEnergy q w (r, z.2))
          (fderiv ℝ (coordFrechetEnergy q w) z (1, 0)) z.1 :=
        HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, z.2)) z.1 hdiff.hasFDerivAt
          (aux8 (hasDerivAt_id z.1) (hasDerivAt_const z.1 z.2))
      have hd0 : d' = 0 := by rw [hd'.unique hcomp, h0]; simp
      have hz1 : 0 < z.1 := hz.1; linarith only [hge, hd0, hC, hz1]
    · refine hdiff ?_
      have hpt_diff : ∀ i : Fin m,
          DifferentiableAt ℝ (fun p : ℝ × Link k => hypConeDistFormula p (q i) ^ 2) z := by
        intro i
        by_cases hpz : z = q i
        · rw [← hpz]
          refine (HasFDerivAt.differentiableAt (f' := (0 : ℝ × Link k →L[ℝ] ℝ))
            (hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_))
          refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
          have hM : 0 < 1 + Real.sinh z.1 ^ 2 := by positivity
          let δ : ℝ := min (z.1 / 2) (min 1 (ε / (4 * (1 + Real.cosh (2 * z.1) ^ 2))))
          have hδ : 0 < δ := lt_min (half_pos hz.1) (lt_min zero_lt_one (by positivity))
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ × Link k) hδ] with h hh
          have hnh : ‖h‖ < δ := by simpa using hh
          have h1_le : |h.1| ≤ ‖h‖ := norm_fst_le h
          have h2_le : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
          have hhr_pos : 0 < z.1 + h.1 := by
            have := lt_of_le_of_lt h1_le (lt_of_lt_of_le hnh (min_le_left _ _))
            have hzr : 0 < z.1 := hz.1; linarith only [(abs_lt.mp this).1, hzr]
          have hhr_hi : z.1 + h.1 ≤ 2 * z.1 := by
            have := lt_of_le_of_lt h1_le (lt_of_lt_of_le hnh (min_le_left _ _))
            have hzr : 0 < z.1 := hz.1; linarith only [(abs_lt.mp this).2, hzr]
          have harc_sq : ∀ x : ℝ, 0 ≤ x → Real.arcosh (1 + x) ^ 2 ≤ 2 * x := fun x hx => by
            let u := Real.arcosh (1 + x)
            have hu : 0 ≤ u := Real.arcosh_nonneg (by linarith only [hx])
            have hcu : Real.cosh u = 1 + x := Real.cosh_arcosh (by linarith only [hx])
            have h2 : Real.cosh u = 1 + 2 * Real.sinh (u / 2) ^ 2 := by
              have hch : Real.cosh u = Real.cosh (u / 2) ^ 2 + Real.sinh (u / 2) ^ 2 := by
                conv_lhs => rw [show u = 2 * (u / 2) by ring, Real.cosh_two_mul]
              rw [hch]; linear_combination Real.cosh_sq_sub_sinh_sq (u / 2)
            have hsh_ge : u / 2 ≤ Real.sinh (u / 2) := by
              have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := u / 2)
                (fun s _ => (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s))
                ((Real.continuous_cosh.sub continuous_const).continuousOn.intervalIntegrable)
              have hnn : 0 ≤ ∫ s in (0 : ℝ)..(u / 2), (Real.cosh s - 1) :=
                intervalIntegral.integral_nonneg (by positivity)
                (fun s _ => sub_nonneg.mpr (Real.one_le_cosh s))
              simp only [Pi.sub_apply, Real.sinh_zero, id_eq, sub_zero] at hint
              linarith only [hint, hnn]
            have : (u / 2) ^ 2 ≤ Real.sinh (u / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsh_ge 2
            dsimp only [u] at this h2 hcu; linarith only [this, h2, hcu]
          have hdiff_le : Real.cosh (z.1 + h.1) * Real.cosh z.1 -
              Real.sinh (z.1 + h.1) * Real.sinh z.1 * Real.cos ‖h.2‖ - 1 ≤
              2 * (1 + Real.cosh (2 * z.1) ^ 2) * ‖h‖ ^ 2 := by
            have hrew : Real.cosh (z.1 + h.1) * Real.cosh z.1 -
                Real.sinh (z.1 + h.1) * Real.sinh z.1 * Real.cos ‖h.2‖ - 1 =
                2 * Real.sinh (h.1 / 2) ^ 2 +
                  Real.sinh (z.1 + h.1) * Real.sinh z.1 * (1 - Real.cos ‖h.2‖) := by
              have hc1 : Real.cosh h.1 = 1 + 2 * Real.sinh (h.1 / 2) ^ 2 := by
                have hch : Real.cosh h.1 = Real.cosh (h.1 / 2) ^ 2 + Real.sinh (h.1 / 2) ^ 2 := by
                  conv_lhs => rw [show h.1 = 2 * (h.1 / 2) by ring, Real.cosh_two_mul]
                rw [hch]; linear_combination Real.cosh_sq_sub_sinh_sq (h.1 / 2)
              have hc2 : Real.cosh h.1 = Real.cosh (z.1 + h.1) * Real.cosh z.1 -
                  Real.sinh (z.1 + h.1) * Real.sinh z.1 := by
                rw [← Real.cosh_sub]; congr 1; ring
              linarith only [hc1, hc2]
            have h1_le1 : |h.1| ≤ 1 := le_trans h1_le
              (le_trans hnh.le (le_trans (min_le_right _ _) (min_le_left _ _)))
            have hsh_b : |Real.sinh (h.1 / 2)| ≤ |h.1| := by
              have has : |Real.sinh (h.1 / 2)| = Real.sinh (|h.1| / 2) := by
                rcases le_total 0 h.1 with hp | hn
                · rw [abs_of_nonneg hp, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
                · have hn2 : 0 ≤ -h.1 / 2 := by linarith only [hn]
                  have hsn : 0 ≤ Real.sinh (-h.1 / 2) := Real.sinh_nonneg_iff.mpr hn2
                  have heq : Real.sinh (h.1 / 2) = -Real.sinh (-h.1 / 2) := by
                    rw [← Real.sinh_neg]; congr 1; ring
                  rw [abs_of_nonpos hn, heq, abs_neg, abs_of_nonneg hsn]
              rw [has]
              have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0)
                (b := |h.1| / 2) (fun s _ => Real.hasDerivAt_sinh s)
                (Real.continuous_cosh.continuousOn.intervalIntegrable)
              have hup := intervalIntegral.integral_mono_on (a := 0) (b := |h.1| / 2)
                (μ := MeasureTheory.volume) (g := fun _ => (2 : ℝ)) (by positivity)
                (Real.continuous_cosh.continuousOn.intervalIntegrable)
                intervalIntegrable_const (fun s hs => by
                  have hcs : Real.cosh s ≤ Real.cosh (1 / 2) := Real.cosh_le_cosh.mpr (by
                    rw [abs_of_nonneg hs.1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
                    linarith only [hs.2, h1_le1])
                  have heh : Real.exp (1 / 2) ≤ 2 := by
                    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
                    have h2 : Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
                      rw [← Real.exp_add]; norm_num
                    have h3 := Real.exp_pos (1 / 2); nlinarith only [h1, h2, h3]
                  have hei : Real.exp (-(1 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
                  rw [Real.cosh_eq (1 / 2)] at hcs; linarith only [hcs, heh, hei])
              simp only [Real.sinh_zero, sub_zero, intervalIntegral.integral_const,
                smul_eq_mul] at hint hup
              linarith only [hint, hup]
            have hcos_b : 1 - Real.cos ‖h.2‖ ≤ ‖h.2‖ ^ 2 := by
              have : 1 - Real.cos ‖h.2‖ = 2 * Real.sin (‖h.2‖ / 2) ^ 2 := by
                have hc := Real.cos_two_mul' (‖h.2‖ / 2)
                rw [show 2 * (‖h.2‖ / 2) = ‖h.2‖ by ring] at hc
                rw [hc]; linear_combination -Real.cos_sq_add_sin_sq (‖h.2‖ / 2)
              have hs : |Real.sin (‖h.2‖ / 2)| ≤ ‖h.2‖ / 2 := by
                rcases eq_or_lt_of_le (show 0 ≤ ‖h.2‖ / 2 by positivity) with h0 | hp
                · simp [← h0]
                · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hp
                    Real.continuous_sin.continuousOn fun s _ => Real.hasDerivAt_sin s
                  rw [Real.sin_zero, sub_zero, sub_zero, eq_div_iff hp.ne'] at hξ
                  rw [← hξ, abs_mul, abs_of_pos hp]
                  exact mul_le_of_le_one_left hp.le (Real.abs_cos_le_one ξ)
              have hsq : Real.sin (‖h.2‖ / 2) ^ 2 ≤ (‖h.2‖ / 2) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
              have hq4 : (‖h.2‖ / 2) ^ 2 = ‖h.2‖ ^ 2 / 4 := by ring
              have hq0 : 0 ≤ ‖h.2‖ ^ 2 := sq_nonneg ‖h.2‖
              linarith only [this, hsq, hq4, hq0]
            have hs1 : Real.sinh (z.1 + h.1) ≤ Real.cosh (2 * z.1) :=
              le_trans (Real.sinh_le_sinh.mpr hhr_hi) (Real.sinh_lt_cosh _).le
            have hs2 : Real.sinh z.1 ≤ Real.cosh (2 * z.1) :=
              le_trans (Real.sinh_le_sinh.mpr (by have hzr : 0 < z.1 := hz.1; linarith only [hzr]))
                (Real.sinh_lt_cosh _).le
            have hsh_sq : Real.sinh (h.1 / 2) ^ 2 ≤ ‖h‖ ^ 2 := by
              have : |Real.sinh (h.1 / 2)| ≤ ‖h‖ := le_trans hsh_b h1_le
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
            have hc_sq : 1 - Real.cos ‖h.2‖ ≤ ‖h‖ ^ 2 :=
              le_trans hcos_b (pow_le_pow_left₀ (norm_nonneg _) h2_le 2)
            have hprod : Real.sinh (z.1 + h.1) * Real.sinh z.1 * (1 - Real.cos ‖h.2‖) ≤
                Real.cosh (2 * z.1) ^ 2 * ‖h‖ ^ 2 := by
              have hm : Real.sinh (z.1 + h.1) * Real.sinh z.1 ≤ Real.cosh (2 * z.1) ^ 2 := by
                rw [sq]; exact mul_le_mul hs1 hs2 (Real.sinh_pos_iff.mpr hz.1).le
                  (Real.cosh_pos _).le
              exact mul_le_mul hm hc_sq (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)
            have h2c : 0 ≤ Real.cosh (2 * z.1) ^ 2 * ‖h‖ ^ 2 := by positivity
            linarith only [hrew, hsh_sq, hprod, h2c]
          have hval : hypConeDistFormula (z + h) z ^ 2 ≤
              4 * (1 + Real.cosh (2 * z.1) ^ 2) * ‖h‖ ^ 2 := by
            unfold hypConeDistFormula
            have hge0 : 0 ≤ Real.cosh (z.1 + h.1) * Real.cosh z.1 -
                Real.sinh (z.1 + h.1) * Real.sinh z.1 * Real.cos ‖h.2‖ - 1 := by
              have := le_trans (Real.one_le_cosh _)
                (aux52 (θ := ‖h.2‖) hhr_pos.le hz.1.le)
              linarith only [this]
            have hd2 : dist (z + h).2 z.2 = ‖h.2‖ := by simp [dist_eq_norm]
            change Real.arcosh (Real.cosh (z.1 + h.1) * Real.cosh z.1 -
              Real.sinh (z.1 + h.1) * Real.sinh z.1 * Real.cos (dist (z + h).2 z.2)) ^ 2 ≤ _
            rw [hd2, show Real.cosh (z.1 + h.1) * Real.cosh z.1 -
                Real.sinh (z.1 + h.1) * Real.sinh z.1 * Real.cos ‖h.2‖ =
                1 + (Real.cosh (z.1 + h.1) * Real.cosh z.1 -
                  Real.sinh (z.1 + h.1) * Real.sinh z.1 * Real.cos ‖h.2‖ - 1) by ring]
            exact le_trans (harc_sq _ hge0) (by linarith only [hdiff_le])
          have hz0 : hypConeDistFormula z z ^ 2 = 0 := by
            unfold hypConeDistFormula
            simp only [dist_self, Real.cos_zero, mul_one,
              show Real.cosh z.1 * Real.cosh z.1 - Real.sinh z.1 * Real.sinh z.1 = 1 by
                linear_combination Real.cosh_sq_sub_sinh_sq z.1, arcosh_one, ne_eq,
              OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          simp only [hz0, sub_zero, zero_apply, Real.norm_of_nonneg
            (sq_nonneg _)]
          have hnh_eps : 4 * (1 + Real.cosh (2 * z.1) ^ 2) * ‖h‖ ≤ ε := by
            have := le_trans hnh.le (le_trans (min_le_right _ _) (min_le_right _ _))
            exact (le_div_iff₀' (by positivity)).mp this
          calc hypConeDistFormula (z + h) z ^ 2
              ≤ (4 * (1 + Real.cosh (2 * z.1) ^ 2) * ‖h‖) * ‖h‖ := by
                  linarith only [hval, show 4 * (1 + Real.cosh (2 * z.1) ^ 2) * ‖h‖ ^ 2 =
                    (4 * (1 + Real.cosh (2 * z.1) ^ 2) * ‖h‖) * ‖h‖ by ring]
            _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hnh_eps (norm_nonneg h)
        · have hcos_diff : DifferentiableAt ℝ (fun p : ℝ × Link k =>
              Real.cos (dist p.2 (q i).2)) z := by
            by_cases hv : z.2 = (q i).2
            · have hfd : HasFDerivAt (fun p : ℝ × Link k => Real.cos (dist p.2 (q i).2))
                  (0 : ℝ × Link k →L[ℝ] ℝ) z := by
                refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr
                  (Asymptotics.isLittleO_iff.mpr fun ε hε => ?_)
                filter_upwards [Metric.ball_mem_nhds (0 : ℝ × Link k) hε] with h hh
                have hnh : ‖h‖ < ε := by simpa using hh
                have h2 : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
                have hd : dist (z + h).2 (q i).2 = ‖h.2‖ := by simp [dist_eq_norm, hv]
                simp only [hd, hv, dist_self, Real.cos_zero, zero_apply,
                  sub_zero, Real.norm_eq_abs, abs_sub_comm (Real.cos ‖h.2‖) 1,
                  abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
                have hcb : 1 - Real.cos ‖h.2‖ ≤ ‖h.2‖ ^ 2 := by
                  have h1 : 1 - Real.cos ‖h.2‖ = 2 * Real.sin (‖h.2‖ / 2) ^ 2 := by
                    have hc := Real.cos_two_mul' (‖h.2‖ / 2)
                    rw [show 2 * (‖h.2‖ / 2) = ‖h.2‖ by ring] at hc
                    rw [hc]; linear_combination -Real.cos_sq_add_sin_sq (‖h.2‖ / 2)
                  have hsn : |Real.sin (‖h.2‖ / 2)| ≤ ‖h.2‖ / 2 := by
                    rcases eq_or_lt_of_le (show 0 ≤ ‖h.2‖ / 2 by positivity) with h0 | hp
                    · simp [← h0]
                    · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hp
                        Real.continuous_sin.continuousOn fun s _ => Real.hasDerivAt_sin s
                      rw [Real.sin_zero, sub_zero, sub_zero, eq_div_iff hp.ne'] at hξ
                      rw [← hξ, abs_mul, abs_of_pos hp]
                      exact mul_le_of_le_one_left hp.le (Real.abs_cos_le_one ξ)
                  have hs : Real.sin (‖h.2‖ / 2) ^ 2 ≤ (‖h.2‖ / 2) ^ 2 := by
                    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsn 2
                  have hq4 : (‖h.2‖ / 2) ^ 2 = ‖h.2‖ ^ 2 / 4 := by ring
                  have hq0 : 0 ≤ ‖h.2‖ ^ 2 := sq_nonneg ‖h.2‖
                  linarith only [h1, hs, hq4, hq0]
                calc 1 - Real.cos ‖h.2‖ ≤ ‖h‖ ^ 2 :=
                      le_trans hcb (pow_le_pow_left₀ (norm_nonneg _) h2 2)
                  _ ≤ ε * ‖h‖ := by rw [sq]; exact mul_le_mul_of_nonneg_right hnh.le (norm_nonneg h)
              exact hfd.differentiableAt
            · have hnsq : DifferentiableAt ℝ (fun p : ℝ × Link k => ‖p.2 - (q i).2‖ ^ 2) z := by
                have hfn : (fun p : ℝ × Link k => ‖p.2 - (q i).2‖ ^ 2) =
                    (fun p => inner ℝ (p.2 - (q i).2) (p.2 - (q i).2)) := by
                  ext p; rw [real_inner_self_eq_norm_sq]
                rw [hfn]
                have hs : DifferentiableAt ℝ (fun p : ℝ × Link k => p.2 - (q i).2) z :=
                  differentiableAt_snd.sub_const (q i).2
                exact DifferentiableAt.comp (g := fun p : Link k × Link k => inner ℝ p.1 p.2) z
                  ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Link k)).differentiableAt _)
                  (hs.prodMk hs)
              have hdist : DifferentiableAt ℝ (fun p : ℝ × Link k => dist p.2 (q i).2) z := by
                have hfn : (fun p : ℝ × Link k => dist p.2 (q i).2) =
                    (fun p => Real.sqrt (‖p.2 - (q i).2‖ ^ 2)) := by
                  ext p; rw [Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
                rw [hfn]
                exact (aux0 (sq_pos_of_pos (norm_pos_iff.mpr
                  (sub_ne_zero.mpr hv)))).differentiableAt.comp z hnsq
              exact Real.differentiable_cos.differentiableAt.comp z hdist
          let A : ℝ × Link k → ℝ := fun p =>
            Real.cosh p.1 * Real.cosh (q i).1 -
              Real.sinh p.1 * Real.sinh (q i).1 * Real.cos (dist p.2 (q i).2)
          have hA_diff : DifferentiableAt ℝ A z :=
            ((Real.differentiable_cosh.differentiableAt.comp z differentiableAt_fst).mul_const
              _).sub
              (((Real.differentiable_sinh.differentiableAt.comp z differentiableAt_fst).mul_const
                _).mul hcos_diff)
          have hAz : 1 < A z := by
            by_contra hle
            have heq1 : A z = 1 := le_antisymm (not_lt.mp hle)
              (le_trans (Real.one_le_cosh _) (aux52 hz.1.le (hq i).1.le))
            let zc : HypCone Ω := ⟨z.1, z.2, hz.1, hz.2⟩
            let qc : HypCone Ω := ⟨(q i).1, (q i).2, (hq i).1, (hq i).2⟩
            have hd0 : hypConeDistFormula zc.toProd qc.toProd = 0 := by
              unfold hypConeDistFormula HypCone.toProd; dsimp only [A] at heq1
              rw [heq1, arcosh_one]
            have hzeq := aux57 hd0
            exact hpz (Prod.ext (congr_arg HypCone.rad hzeq) (congr_arg HypCone.dir hzeq))
          have harc : DifferentiableAt ℝ Real.arcosh (A z) :=
            (aux6 hAz).differentiableAt
          exact (harc.comp z hA_diff).pow 2
      unfold coordFrechetEnergy
      exact (DifferentiableAt.fun_sum fun i _ => (hpt_diff i).const_mul (w i)).const_mul (1 / 2)
  have hF_diff : ∀ z ∈ ConeDomain Ω.carrier, DifferentiableAt ℝ (coordFrechetEnergy q w) z := by
    intro z hz
    by_contra hnd
    exact hno_crit z hz (fderiv_zero_of_not_differentiableAt hnd)
  refine ⟨hrad_d, hno_crit, fun z₀ hz₀ T c hc => ?_⟩
  let φ : ℝ → ℝ := fun t => Real.log (C + (c t).1) + t
  have hφ_c : ContinuousOn φ (Set.Ico 0 T) :=
    (ContinuousOn.log (continuousOn_const.add (continuous_fst.comp_continuousOn hc.2.2.2.1))
      fun t ht => (add_pos hC (hc.2.2.1 t ht).1).ne').add continuousOn_id
  have hφ_d : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∃ dφ : ℝ, HasDerivAt φ dφ t ∧ dφ ≤ 0 := by
    intro t ht; obtain ⟨hcd, hgrad⟩ := hc.2.2.2.2 t ht
    have hct := hc.2.2.1 t ⟨ht.1.le, ht.2⟩; obtain ⟨drF, hdrF, hge⟩ := hrad_d (c t) hct
    have hcomp : HasDerivAt (fun r => coordFrechetEnergy q w (r, (c t).2))
        (fderiv ℝ (coordFrechetEnergy q w) (c t) (1, 0)) (c t).1 :=
      HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, (c t).2)) (c t).1
        (hF_diff (c t) hct).hasFDerivAt
        ((hasDerivAt_id (c t).1).prodMk (hasDerivAt_const (c t).1 (c t).2))
    have heq_f : fderiv ℝ (coordFrechetEnergy q w) (c t) (1, 0) = drF := hcomp.unique hdrF
    have hg1 : (deriv c t).1 = -drF := by
      have hg := hgrad (1, 0)
      unfold warpedMetric at hg; simp only [mul_one, inner_zero_right, mul_zero, add_zero] at hg
      rw [hg, heq_f]
    have hpos : 0 < C + (c t).1 := add_pos hC hct.1
    have hrc : HasDerivAt (fun s => (c s).1) (deriv c t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ (Link k)).hasFDerivAt.comp_hasDerivAt t hcd.hasDerivAt
    have hd : HasDerivAt φ ((C + (c t).1)⁻¹ * (deriv c t).1 + 1) t :=
      (((aux1 hpos).comp t (hrc.const_add C)).add
        (hasDerivAt_id t)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    refine ⟨_, hd, ?_⟩
    rw [hg1]
    have : (C + (c t).1)⁻¹ * (-drF) + 1 = (C + (c t).1 - drF) / (C + (c t).1) := by
      field_simp [hpos.ne']; ring
    rw [this]; exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hge]) hpos.le
  have hall_s : ∀ s ∈ Set.Ioo (0 : ℝ) T, s ≤ Real.log (1 + z₀.1 / C) := by
    intro s hs
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope φ
      (fun t => deriv φ t) hs.1 (hφ_c.mono fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hs.2⟩)
      (fun t ht => by
        obtain ⟨dφ, hdφ, _⟩ := hφ_d t ⟨ht.1, lt_trans ht.2 hs.2⟩
        rwa [hdφ.deriv])
    obtain ⟨dφ, hdφ, hnp⟩ := hφ_d ξ ⟨hξ.1, lt_trans hξ.2 hs.2⟩; rw [hdφ.deriv] at hmvt
    have hle : φ s ≤ φ 0 := by
      rw [hmvt, sub_zero, div_le_iff₀ hs.1, zero_mul] at hnp; linarith only [hnp]
    dsimp only [φ] at hle; rw [hc.2.1, add_zero] at hle
    have hlog_lt : Real.log C < Real.log (C + (c s).1) :=
      Real.log_lt_log hC (by have hp : 0 < (c s).1 :=
        (hc.2.2.1 s ⟨hs.1.le, hs.2⟩).1; linarith only [hp])
    have hsub : Real.log (C + z₀.1) - Real.log C = Real.log (1 + z₀.1 / C) := by
      rw [← Real.log_div (add_pos hC hz₀.1).ne' hC.ne']
      congr 1; field_simp [hC.ne']
    linarith only [hle, hlog_lt, hsub]
  by_contra hgt
  have hlt : Real.log (1 + z₀.1 / C) < T := not_le.mp hgt
  have hpos_l : 0 < Real.log (1 + z₀.1 / C) :=
    Real.log_pos (by have : 0 < z₀.1 / C := div_pos hz₀.1 hC; linarith only [this])
  let s : ℝ := (Real.log (1 + z₀.1 / C) + T) / 2
  have := hall_s s ⟨by dsimp only [s]; linarith only [hpos_l, hlt],
    by dsimp only [s]; linarith only [hlt]⟩
  dsimp only [s] at this; linarith only [this, hlt]

/-- Complete Riemannian, metric, curvature, geodesic, and topological structure of the smooth
hyperbolic warped cone `X_Ω = (0, ∞) × Ω` (`g = dr² + sinh²(r) |dv|²`) over any admissible open
convex link `Ω ⊂ ℝ^k` of strict diameter `< π` (manifold dimension `n = k + 1 ≥ 1`). -/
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
  obtain ⟨hcat1, hcat0, hug, hlc, hcontr, hsc, hncomp⟩ := aux60 Ω
  refine ⟨isOpen_Ioi.prod Ω.isOpen, ⟨aux59 Ω, fun _ => rfl⟩, hlc, hcontr, hsc, hncomp,
    hcat1, hcat0, hug, fun z₁ z₂ => ?_, fun z hz => ?_⟩
  · obtain ⟨hgeo, harc⟩ := aux72 z₁ z₂
    exact ⟨harc, hgeo⟩
  · obtain ⟨htor, hmet, hsec, hrad_pl, hhor_pl⟩ := aux70 hz.1
    have hsh : 0 < Real.sinh z.1 := Real.sinh_pos_iff.mpr hz.1
    have hpd : ∀ u : ℝ × Link k, u ≠ 0 → 0 < warpedMetric z u u := by
      intro u hu; unfold warpedMetric; rw [real_inner_self_eq_norm_sq]
      by_cases h1 : u.1 = 0
      · have h2 : u.2 ≠ 0 := fun h => hu (Prod.ext h1 h)
        exact add_pos_of_nonneg_of_pos (mul_self_nonneg u.1)
          (mul_pos (sq_pos_of_pos hsh) (sq_pos_of_pos (norm_pos_iff.mpr h2)))
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h1) (by positivity)
    refine ⟨hpd, htor, hmet, fun u w hAg => ?_, fun hk1 => ?_, fun hk2 => ?_⟩
    · obtain ⟨_, hge, hle, heq1⟩ := hsec u w hAg
      exact ⟨hge, hle, by linarith only [hle], heq1⟩
    · let e₁ : Link k := EuclideanSpace.single ⟨0, hk1⟩ 1
      have he₁ : ‖e₁‖ = 1 := by simp [e₁]
      refine ⟨(1, 0), (0, e₁), ?_, hrad_pl e₁ he₁⟩
      simp [warpedMetric, he₁, sq_pos_of_pos hsh]
    · let e₁ : Link k := EuclideanSpace.single ⟨0, by omega⟩ 1
      let e₂ : Link k := EuclideanSpace.single ⟨1, hk2⟩ 1; have he₁ : ‖e₁‖ = 1 := by simp [e₁]
      have he₂ : ‖e₂‖ = 1 := by simp [e₂]
      have h12 : inner ℝ e₁ e₂ = 0 := by simp [e₁, e₂, EuclideanSpace.inner_single_left]
      refine ⟨(0, e₁), (0, e₂), ?_, hhor_pl e₁ e₂ he₁ he₂ h12⟩
      simp only [warpedMetric, real_inner_self_eq_norm_sq, he₁, he₂, h12]
      have : 0 < Real.sinh z.1 ^ 4 := by positivity
      linarith only [this]

/-! ### Section 5: Main Disproof, Circumradius Classification, and Support-Size Staircase -/

private lemma aux74 {m : ℕ} {w : Fin m → ℝ} (hw : IsProbWeights w) :
    ∃ (q : ℕ) (ι : Fin q → Fin m), 1 ≤ q ∧ q ≤ m ∧
      (∀ a : Fin q, 0 < w (ι a)) ∧ (∑ a : Fin q, w (ι a)) = 1 ∧
      ∀ f : Fin m → ℝ, (∑ a : Fin q, w (ι a) * f (ι a)) = ∑ i : Fin m, w i * f i := by
  let S : Finset (Fin m) := Finset.univ.filter (fun i => 0 < w i)
  have hS1 : 1 ≤ S.card := by
    by_contra h0
    have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hz : ∑ i : Fin m, w i = 0 := Finset.sum_eq_zero fun i _ =>
      le_antisymm (not_lt.mp fun h => by
        have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩; simp [he] at this) (hw.1 i)
    linarith only [hz, hw.2]
  have hw0 : ∀ i : Fin m, i ∉ S → w i = 0 := fun i hi =>
    le_antisymm (not_lt.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)) (hw.1 i)
  let es := S.equivFin.symm
  have hred : ∀ f : Fin m → ℝ,
      (∑ a : Fin S.card, w (es a).1 * f (es a).1) = ∑ i : Fin m, w i * f i := fun f => by
    have h1 : (∑ a : Fin S.card, w (es a).1 * f (es a).1) = ∑ x : S, w x.1 * f x.1 :=
      Equiv.sum_comp es (fun x : S => w x.1 * f x.1)
    rw [h1, Finset.sum_coe_sort S (fun i => w i * f i),
      Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [hw0 i hi]]
  exact ⟨S.card, fun a => (es a).1, hS1, (Finset.card_le_univ S).trans (by simp),
    fun a => (Finset.mem_filter.mp (es a).2).2,
    by simpa using (hred fun _ => 1).trans (by simp [hw.2]), hred⟩

private lemma aux75 {X : Type*} [MetricSpace X]
    (hX : HasCATZeroComparison X) : (∀ {m : ℕ} (p : Fin m → X) (w : Fin m → ℝ), IsProbWeights w →
      (∃ K : Set X, IsCompact K ∧ IsGeodesicallyConvex K ∧ ∀ i : Fin m, p i ∈ K) →
      ∃ x : X, IsFiniteBarycenter p w x) ∧
    (HasCompactConvexExhaustion X →
      ∀ S : Set X, IsCompact S → ∃ K : Set X, IsCompact K ∧ IsGeodesicallyConvex K ∧ S ⊆ K) := by
  refine ⟨fun {m} p w hw ⟨K, hKc, hKconv, hpK⟩ => ?_, fun ⟨K, hK, hunion⟩ S hSc => ?_⟩
  · by_cases hm : m = 0
    · subst hm; have h0 := hw.2; simp at h0
    have hK_ne : K.Nonempty := ⟨p ⟨0, Nat.pos_of_ne_zero hm⟩, hpK _⟩
    obtain ⟨x, ⟨_, hbar⟩, _⟩ := aux24 hX
      hKc.isComplete hKconv p hw (fun i _ => hpK i)
    exact ⟨x, hbar⟩
  · by_cases hSne : S.Nonempty
    · have hcov : S ⊆ ⋃ j : ℕ, interior (K (j + 1)) := fun x _ => by
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x)
        exact Set.mem_iUnion.mpr ⟨j, (hK j).2.2 hj⟩
      obtain ⟨F, hF⟩ := hSc.elim_finite_subcover (fun j : ℕ => interior (K (j + 1)))
        (fun _ => isOpen_interior) hcov
      have hmono : ∀ a b : ℕ, a ≤ b → K a ⊆ K b := by
        intro a b hab
        induction hab with
        | refl => exact Set.Subset.rfl
        | @step b _ ih => exact ih.trans ((hK b).2.2.trans interior_subset)
      let N : ℕ := F.sup (fun j => j + 1); refine ⟨K N, (hK N).1, (hK N).2.1, fun x hx => ?_⟩
      obtain ⟨j, hjF, hxj⟩ := Set.mem_iUnion₂.mp (hF hx)
      exact hmono (j + 1) N (Finset.le_sup (f := fun i => i + 1) hjF) (interior_subset hxj)
    · exact ⟨K 0, (hK 0).1, (hK 0).2.1, by rw [Set.not_nonempty_iff_eq_empty.mp hSne]; simp⟩

/-- Main Riemannian disproof of MathOverflow 277510 (for all manifold dimensions `n = k + 1 ≥ 3`):
for every `k ≥ 2`, every `m ∈ [3, k + 1]` (in particular `m = k + 1 = n` for all
`D ∈ (D_*(n), π)`, and `m = 3` in every dimension `n ≥ 3` for all `D ∈ ((√3 / 2) π, π)`), every
`D ∈ (jungCriticalDiam m, π)`, every `s ∈ (jungCriticalDiam m, D)`, and every `r₀ > 0`, there exist
an admissible open convex link `Ω ⊂ ℝ^k` of exact tight diameter `D` and a uniform `m`-point
configuration `p i = (r₀, u i)` on the smooth, contractible, simply connected, incomplete,
strictly negatively curved (`-coth² r ≤ K ≤ -1 < 0`), uniquely geodesic `CAT(-1)` warped cone
`X_Ω = HypCone Ω` such that:
1. the uniform measure `∑ᵢ (1 / m) δ_{pᵢ}` admits no finite barycenter in `HypCone Ω` (and its
   compactly supported Borel probability measure admits no `IsMeasureBarycenter`);
2. the smooth coordinate Frechet energy `F` has `inf F = (1 / 2) r₀²`, `F(z) > (1 / 2) r₀²`
   everywhere, no critical point (`fderiv ℝ F z ≠ 0`), and every negative Riemannian gradient-flow
   trajectory starting at `z₀ ∈ ConeDomain Ω` blows up in finite time
   `T ≤ log (1 + z₀.1 / (c₀ r₀))` with `c₀ = -(cos (s / 2)) ^ (m - 1) cos R > 0`;
3. `{p₁, …, pₘ}` is contained in no compact geodesically convex subset of `HypCone Ω`, and
   `HypCone Ω` admits no compact geodesically convex exhaustion. -/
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
  intro _ R c₀
  obtain ⟨Ω, u, hdiam, htight, h0Ω, huΩ, hudist, _, hR_gt, _, hneg, hcos_le⟩ :=
    aux40 hm (by omega : m - 1 ≤ k) hs_gt hs_lt hD_lt
  have hc₀_pos : 0 < c₀ := neg_pos.mpr hneg
  refine ⟨hc₀_pos, hR_gt, Ω, fun i => ⟨r₀, u i, hr₀, huΩ i⟩, ?_⟩
  intro w; have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hw_pos : ∀ i : Fin m, 0 < w i := fun _ => div_pos zero_lt_one hm_pos
  have hw_sum : ∑ i : Fin m, w i = 1 := by simp [w, hm_pos.ne']
  have hw : IsProbWeights w := ⟨fun i => (hw_pos i).le, hw_sum⟩
  let p : Fin m → HypCone Ω := fun i => ⟨r₀, u i, hr₀, huΩ i⟩
  have hG_le : ∀ v ∈ Ω.carrier,
      directionalCosineSum (fun i => (p i).dir) w (fun i => (p i).rad) v ≤ -(c₀ * r₀) := by
    intro v hv
    have heq : directionalCosineSum (fun i => (p i).dir) w (fun i => (p i).rad) v =
        r₀ * ((1 / (m : ℝ)) * ∑ i : Fin m, Real.cos (dist v (u i))) := by
      unfold directionalCosineSum; dsimp only [p, w]
      simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq]; have hm1 := mul_le_mul_of_nonneg_left (hcos_le v hv) hr₀.le
    dsimp only [c₀, R] at hm1 ⊢; linarith only [hm1]
  have hF_lo : ∀ z : HypCone Ω,
      (1 / 2) * r₀ ^ 2 + c₀ * r₀ * z.rad + (1 / 2) * z.rad ^ 2 ≤ frechetEnergy p w z := by
    intro z; have hl := (aux68 Ω (by omega) p w hw_pos hw_sum).1 z
    have hF0 : (1 / 2) * (∑ i : Fin m, w i * (p i).rad ^ 2) = (1 / 2) * r₀ ^ 2 := by
      simp [p, ← Finset.sum_mul, hw_sum]
    rw [hF0] at hl; have hGz := mul_le_mul_of_nonneg_left (hG_le z.dir z.dir_mem) z.rad_pos.le
    nlinarith only [hl, hGz]
  have hinf : sInf (Set.range (frechetEnergy p w)) = (1 / 2) * r₀ ^ 2 := by
    let z0 : HypCone Ω := ⟨1, 0, zero_lt_one, h0Ω⟩
    refine le_antisymm ?_ (le_csInf ⟨frechetEnergy p w z0, z0, rfl⟩ fun _ ⟨z, hz⟩ => by
      rw [← hz]; have h1 := hF_lo z; have h2 := mul_pos (mul_pos hc₀_pos hr₀) z.rad_pos
      nlinarith only [h1, h2, sq_nonneg z.rad])
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hc : Continuous (fun r : ℝ => (1 / 2) * ∑ i : Fin m,
        w i * hypConeDistFormula (max 0 r, (0 : Link k)) (p i).toProd ^ 2) := by
      unfold hypConeDistFormula
      refine continuous_const.mul (continuous_finsetSum _ fun i _ =>
        continuous_const.mul ((aux5 (by fun_prop) fun r =>
          le_trans (Real.one_le_cosh _) (aux52 (le_max_left 0 r)
            (p i).rad_pos.le)).pow 2))
    have h0v : (1 / 2) * (∑ i : Fin m,
        w i * hypConeDistFormula (max 0 (0 : ℝ),
          (0 : Link k)) (p i).toProd ^ 2) = (1 / 2) * r₀ ^ 2 := by
      unfold hypConeDistFormula HypCone.toProd
      simp [p, Real.arcosh_cosh hr₀.le, ← Finset.sum_mul, hw_sum]
    obtain ⟨δ, hδ, hlt⟩ := Metric.continuousAt_iff.mp hc.continuousAt ε hε
    let zr : HypCone Ω := ⟨δ / 2, 0, half_pos hδ, h0Ω⟩
    have hzr : frechetEnergy p w zr < (1 / 2) * r₀ ^ 2 + ε := by
      have h1 := hlt (x := δ / 2) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
      rw [h0v, Real.dist_eq] at h1
      have : frechetEnergy p w zr = (1 / 2) * ∑ i : Fin m,
          w i * hypConeDistFormula (max 0 (δ / 2), (0 : Link k)) (p i).toProd ^ 2 := by
        rw [max_eq_right (half_pos hδ).le]; rfl
      linarith only [(abs_lt.mp h1).2, this]
    exact lt_of_le_of_lt (csInf_le ⟨0, fun _ ⟨z, hz⟩ => hz ▸
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hw_pos i).le (sq_nonneg _))⟩ ⟨zr, rfl⟩) hzr
  have hno_bar : ¬ ∃ x : HypCone Ω, IsFiniteBarycenter p w x := by
    intro ⟨x, hx⟩
    have h1 : sInf (Set.range (frechetEnergy p w)) = frechetEnergy p w x :=
      le_antisymm (csInf_le ⟨0, fun _ ⟨z, hz⟩ => hz ▸ mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ => mul_nonneg (hw_pos i).le (sq_nonneg _))⟩ ⟨x, rfl⟩)
        (le_csInf ⟨_, x, rfl⟩ fun _ ⟨z, hz⟩ => hz ▸ hx (Set.mem_univ z))
    have h2 := hF_lo x; have h3 := mul_pos (mul_pos hc₀_pos hr₀) x.rad_pos
    nlinarith only [hinf, h1, h2, h3, sq_pos_of_pos x.rad_pos]
  have hcat0 := (aux60 Ω).2.1
  obtain ⟨henc, hexh⟩ := aux75 hcat0
  have hno_K : ¬ ∃ K : Set (HypCone Ω), IsCompact K ∧ IsGeodesicallyConvex K ∧
      ∀ i : Fin m, p i ∈ K := fun hK => hno_bar (henc p w hw hK)
  have hno_exh : ¬ HasCompactConvexExhaustion (HypCone Ω) := fun hh => by
    obtain ⟨K, hKc, hKconv, hsub⟩ := hexh hh (Set.range p) (Set.finite_range p).isCompact
    exact hno_K ⟨K, hKc, hKconv, fun i => hsub (Set.mem_range_self i)⟩
  have hmeas_part :
      let ms : MeasurableSpace (HypCone Ω) := borel (HypCone Ω)
      ∃ μ : @MeasureTheory.Measure (HypCone Ω) ms,
        @MeasureTheory.IsProbabilityMeasure (HypCone Ω) ms μ ∧
        (∃ S : Set (HypCone Ω), IsCompact S ∧ μ Sᶜ = 0) ∧
        ¬ ∃ x : HypCone Ω, @IsMeasureBarycenter (HypCone Ω) _ ms μ x := by
    let _ : MeasurableSpace (HypCone Ω) := borel (HypCone Ω)
    have hbo : BorelSpace (HypCone Ω) := ⟨rfl⟩
    let μ : MeasureTheory.Measure (HypCone Ω) :=
      ∑ i : Fin m, ENNReal.ofReal (w i) • MeasureTheory.Measure.dirac (p i)
    have hprob : MeasureTheory.IsProbabilityMeasure μ := ⟨by
      simp only [μ, MeasureTheory.Measure.coe_finsetSum, MeasureTheory.Measure.coe_smul,
        Finset.sum_apply, Pi.smul_apply, MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one,
        ← ENNReal.ofReal_sum_of_nonneg fun i _ => (hw_pos i).le, hw_sum, ENNReal.ofReal_one]⟩
    have hsupp : μ (Set.range p)ᶜ = 0 := by
      have hmc : MeasurableSet (Set.range p)ᶜ :=
        (Set.finite_range p).isCompact.isClosed.measurableSet.compl
      simp only [μ, MeasureTheory.Measure.coe_finsetSum, MeasureTheory.Measure.coe_smul,
        Finset.sum_apply, Pi.smul_apply, MeasureTheory.Measure.dirac_apply' _ hmc]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hni : p i ∉ (Set.range p)ᶜ := fun h => h (Set.mem_range_self i)
      rw [Set.indicator_of_notMem hni]; simp
    have hfeq : ∀ z : HypCone Ω, measureFrechetEnergy μ z = frechetEnergy p w z := fun z => by
      unfold measureFrechetEnergy frechetEnergy
      congr 1
      have hint_i : ∀ i : Fin m, MeasureTheory.Integrable (fun y : HypCone Ω => dist z y ^ 2)
          (ENNReal.ofReal (w i) • MeasureTheory.Measure.dirac (p i)) := fun i =>
        (MeasureTheory.integrable_dirac (f := fun y : HypCone Ω => dist z y ^ 2)
          (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
      rw [MeasureTheory.integral_finsetSum_measure (fun i _ => hint_i i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MeasureTheory.integral_smul_measure,
        MeasureTheory.integral_dirac' (fun y : HypCone Ω => dist z y ^ 2) (p i)
          (((continuous_const.dist continuous_id).pow 2).stronglyMeasurable),
        ENNReal.toReal_ofReal (hw_pos i).le, smul_eq_mul]
    refine ⟨μ, hprob, ⟨Set.range p, (Set.finite_range p).isCompact, hsupp⟩, fun ⟨x, hx⟩ =>
      hno_bar ⟨x, fun y hy => by simpa only [hfeq] using hx hy⟩⟩
  obtain ⟨_, hno_crit, hflow⟩ := aux73 Ω (fun i => (p i).toProd) w
    hw (fun i => ⟨hr₀, huΩ i⟩) (mul_pos hc₀_pos hr₀) hG_le
  exact ⟨hdiam, htight, hw, fun _ => rfl, hudist, hF_lo, hinf, hno_bar, hmeas_part, hno_K,
    hno_exh, hno_crit, hflow⟩

/-- Punctured Euclidean cone `C₀*(Ω)` structure and universal curvature-independent directional-
cosine barycenter equivalence between `HypCone Ω` (`K ≤ -1`) and `EucCone Ω` (`K = 0`). -/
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
  obtain ⟨hcat, hug, hlc, hcontr, hsc, hncomp⟩ := aux48 Ω
  refine ⟨hcat, hug, hlc, hcontr, hsc, hncomp, fun {m} hm u r w hu hr hw_pos hw_sum => ?_⟩
  let pH : Fin m → HypCone Ω := fun i => ⟨r i, u i, hr i, hu i⟩
  let pE : Fin m → EucCone Ω := fun i => ⟨r i, u i, hr i, hu i⟩
  have hH := (aux68 Ω hm pH w hw_pos hw_sum).2
  obtain ⟨_, hE, hchar⟩ := aux49 Ω hm pE w hw_pos hw_sum
  exact ⟨hH, hE, hH.trans hE.symm, hchar⟩

/-- Sharp `6`-way Euclidean circumradius classification (`circumradius Ω ≤ π / 2`) of finite-
barycenter existence, compact geodesically convex enclosure, and compact geodesically convex
exhaustion on both `HypCone Ω` and `EucCone Ω` for every `k ≥ 1` (`n = k + 1 ≥ 2`) and every
admissible open convex link `Ω ⊂ ℝ^k` of strict diameter `< π`, together with the sharp Radon--Helly
bound `m ≤ k + 1 = n` on counterexample support size when `circumradius Ω > π / 2`. -/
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
  have hgt_wit : Real.pi / 2 < circumradius Ω.carrier →
      ∀ (r₀ : ℝ) (hr₀ : 0 < r₀),
        ∃ (m : ℕ) (u : Fin m → Link k) (w : Fin m → ℝ) (c₀ : ℝ),
          1 ≤ m ∧ m ≤ k + 1 ∧ 0 < c₀ ∧ IsProbWeights w ∧
          ∃ hu : ∀ i : Fin m, u i ∈ Ω.carrier,
            (∀ v ∈ Ω.carrier, ∑ i : Fin m, w i * Real.cos (dist v (u i)) ≤ -c₀) ∧
            (¬ ∃ x : HypCone Ω, IsFiniteBarycenter (fun i => ⟨r₀, u i, hr₀, hu i⟩) w x) ∧
            (¬ ∃ x : EucCone Ω, IsFiniteBarycenter (fun i => ⟨r₀, u i, hr₀, hu i⟩) w x) := by
    intro hgt r₀ hr₀
    obtain ⟨m, u, Rstar, hm1, hmk, hu, hR, hcov⟩ :=
      aux36 Ω.nonempty hgt
    obtain ⟨w, c₀, hw, hc₀, hcos⟩ := aux38 hm1 u
      (fun i j => Ω.diam_lt_pi _ (hu i) _ (hu j)) hR hcov
    have hcos_Ω : ∀ v ∈ Ω.carrier, ∑ i : Fin m, w i * Real.cos (dist v (u i)) ≤ -c₀ :=
      fun v hv => hcos v fun i => (Ω.diam_lt_pi v hv _ (hu i)).le
    obtain ⟨q, ι, hq1, _, hw'_pos, hw'_sum, hred⟩ := aux74 hw
    have hno_G : ¬ ∃ v ∈ convexHull ℝ (Set.range fun a => u (ι a)),
        0 < directionalCosineSum (fun a => u (ι a)) (fun a => w (ι a)) (fun _ => r₀) v := by
      rintro ⟨v, hvP, hpos⟩
      have hvΩ := convexHull_min (by rintro _ ⟨a, rfl⟩; exact hu (ι a)) Ω.convex hvP
      have heq : directionalCosineSum (fun a => u (ι a)) (fun a => w (ι a)) (fun _ => r₀) v =
          r₀ * ∑ i : Fin m, w i * Real.cos (dist v (u i)) := by
        unfold directionalCosineSum; rw [← hred (fun i => Real.cos (dist v (u i))), Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      nlinarith only [hpos, heq, hcos_Ω v hvΩ, hr₀, hc₀]
    have hno_H : ¬ ∃ x : HypCone Ω, IsFiniteBarycenter (fun i => ⟨r₀, u i, hr₀, hu i⟩) w x := by
      rintro ⟨x, hx⟩
      refine hno_G (((aux68 Ω hq1 (fun a => ⟨r₀, u (ι a), hr₀, hu (ι a)⟩)
        (fun a => w (ι a)) hw'_pos hw'_sum).2).mp ⟨x, fun y hy => ?_⟩)
      change frechetEnergy _ _ x ≤ frechetEnergy _ _ y; unfold frechetEnergy
      rw [hred (fun i => dist x ⟨r₀, u i, hr₀, hu i⟩ ^ 2),
        hred (fun i => dist y ⟨r₀, u i, hr₀, hu i⟩ ^ 2)]; exact hx hy
    have hno_E : ¬ ∃ x : EucCone Ω, IsFiniteBarycenter (fun i => ⟨r₀, u i, hr₀, hu i⟩) w x := by
      rintro ⟨x, hx⟩
      refine hno_G (((aux49 Ω hq1 (fun a => ⟨r₀, u (ι a), hr₀, hu (ι a)⟩)
        (fun a => w (ι a)) hw'_pos hw'_sum).2.1).mp ⟨x, fun y hy => ?_⟩)
      change frechetEnergy _ _ x ≤ frechetEnergy _ _ y; unfold frechetEnergy
      rw [hred (fun i => dist x ⟨r₀, u i, hr₀, hu i⟩ ^ 2),
        hred (fun i => dist y ⟨r₀, u i, hr₀, hu i⟩ ^ 2)]; exact hx hy
    exact ⟨m, u, w, c₀, hm1, hmk, hc₀, hw, hu, hcos_Ω, hno_H, hno_E⟩
  have hcatH := (aux60 Ω).2.1; have hcatE := (aux48 Ω).1
  obtain ⟨hencH, hexhH⟩ := aux75 hcatH
  obtain ⟨hencE, hexhE⟩ := aux75 hcatE
  have hbarH_of_le : circumradius Ω.carrier ≤ Real.pi / 2 →
      ∀ (m : ℕ) (p : Fin m → HypCone Ω) (w : Fin m → ℝ), IsProbWeights w →
        ∃! x : HypCone Ω, IsFiniteBarycenter p w x := fun hle m p w hw => by
    obtain ⟨K, hKc, hKconv, hsub⟩ := hexhH (aux69 Ω hle)
      (Set.range p) (Set.finite_range p).isCompact
    obtain ⟨x, hx⟩ := hencH p w hw ⟨K, hKc, hKconv, fun i => hsub (Set.mem_range_self i)⟩
    refine ⟨x, hx, fun y hy => ?_⟩
    have hv := aux21 hcatH hw hx y
    have hle'' : frechetEnergy p w y ≤ frechetEnergy p w x := hy (Set.mem_univ x)
    have h0 : dist y x ^ 2 ≤ 0 := by linarith only [hv, hle'']
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
  have hbarE_of_le : circumradius Ω.carrier ≤ Real.pi / 2 →
      ∀ (m : ℕ) (p : Fin m → EucCone Ω) (w : Fin m → ℝ), IsProbWeights w →
        ∃! x : EucCone Ω, IsFiniteBarycenter p w x := fun hle m p w hw => by
    obtain ⟨K, hKc, hKconv, hsub⟩ := hexhE (aux51 Ω hle)
      (Set.range p) (Set.finite_range p).isCompact
    obtain ⟨x, hx⟩ := hencE p w hw ⟨K, hKc, hKconv, fun i => hsub (Set.mem_range_self i)⟩
    refine ⟨x, hx, fun y hy => ?_⟩
    have hv := aux21 hcatE hw hx y
    have hle'' : frechetEnergy p w y ≤ frechetEnergy p w x := hy (Set.mem_univ x)
    have h0 : dist y x ^ 2 ≤ 0 := by linarith only [hv, hle'']
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
  have hle_of_barH : (∀ (m : ℕ) (p : Fin m → HypCone Ω) (w : Fin m → ℝ), IsProbWeights w →
      ∃ x : HypCone Ω, IsFiniteBarycenter p w x) → circumradius Ω.carrier ≤ Real.pi / 2 := by
    intro hall; by_contra hgt
    obtain ⟨m, u, w, _, _, _, _, hw, hu, _, hno, _⟩ := hgt_wit (not_le.mp hgt) 1 zero_lt_one
    exact hno (hall m _ w hw)
  have hle_of_barE : (∀ (m : ℕ) (p : Fin m → EucCone Ω) (w : Fin m → ℝ), IsProbWeights w →
      ∃ x : EucCone Ω, IsFiniteBarycenter p w x) → circumradius Ω.carrier ≤ Real.pi / 2 := by
    intro hall; by_contra hgt
    obtain ⟨m, u, w, _, _, _, _, hw, hu, _, _, hno⟩ := hgt_wit (not_le.mp hgt) 1 zero_lt_one
    exact hno (hall m _ w hw)
  exact ⟨⟨fun hh => hle_of_barH fun m p w hw => (hencH p w hw (by
      obtain ⟨K, h1, h2, h3⟩ := hexhH hh (Set.range p) (Set.finite_range p).isCompact
      exact ⟨K, h1, h2, fun i => h3 (Set.mem_range_self i)⟩)),
      aux69 Ω⟩,
    ⟨fun hh => hle_of_barE fun m p w hw => (hencE p w hw (by
      obtain ⟨K, h1, h2, h3⟩ := hexhE hh (Set.range p) (Set.finite_range p).isCompact
      exact ⟨K, h1, h2, fun i => h3 (Set.mem_range_self i)⟩)),
      aux51 Ω⟩,
    ⟨fun hall => hle_of_barH fun m p w hw => (hall m p w hw).exists, hbarH_of_le⟩,
    ⟨fun hall => hle_of_barE fun m p w hw => (hall m p w hw).exists, hbarE_of_le⟩,
    ⟨fun hall => hle_of_barH fun m p w hw => hencH p w hw (by
      obtain ⟨K, h1, h2, h3⟩ := hall (Set.range p) (Set.finite_range p).isCompact
      exact ⟨K, h1, h2, fun i => h3 (Set.mem_range_self i)⟩),
      fun hle => hexhH (aux69 Ω hle)⟩,
    hgt_wit⟩

/-- Exact Jung critical link diameter `D_*(n) = jungCriticalDiam n = π √(n / (2 (n - 1)))`,
automatic dimension-`2` (`k = 1`, `K = -1`) exhaustion and barycenter existence up to `π`, and
infinite support-size threshold staircase across all `m ≥ 3` and `n = k + 1 ≥ m`: when
`D ∈ (D_*(m), D_*(m - 1)]` (with `D < π`), every measure of support size `≤ m - 1` on any link of
diameter `≤ D` has a unique barycenter on both `HypCone Ω` and `EucCone Ω`, whereas an explicit
admissible link of tight diameter `D` carries a uniform `m`-point measure with no barycenter on
either `HypCone Ω` or `EucCone Ω`. -/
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
  obtain ⟨h2, h3, hrange, hanti, hlim⟩ := aux39
  have hsub_jung : ∀ (k : ℕ), 1 ≤ k → ∀ (Ω : AdmissibleLink k) {D : ℝ},
      HasBoundedDiam Ω.carrier D → D ≤ jungCriticalDiam (k + 1) →
      circumradius Ω.carrier ≤ Real.pi / 2 := by
    intro k hk Ω D hdiam hDle; obtain ⟨v₀, hv₀⟩ := Ω.nonempty
    have hD_nn : 0 ≤ D := le_trans dist_nonneg (hdiam v₀ hv₀ v₀ hv₀)
    have hj := aux34 Ω.nonempty hD_nn hdiam
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hprod : Real.sqrt ((k : ℝ) / (2 * ((k : ℝ) + 1))) * jungCriticalDiam (k + 1) =
        Real.pi / 2 := by
      unfold jungCriticalDiam; push_cast; rw [add_sub_cancel_right]
      rw [← mul_assoc, mul_comm _ Real.pi, mul_assoc, ← Real.sqrt_mul (by positivity)]
      have : (k : ℝ) / (2 * ((k : ℝ) + 1)) * (((k : ℝ) + 1) / (2 * (k : ℝ))) = (1 / 2) ^ 2 := by
        field_simp [hk_pos.ne', hk1_pos.ne']
      rw [this, Real.sqrt_sq (by norm_num)]; ring
    exact le_trans hj (hprod ▸ mul_le_mul_of_nonneg_left hDle (Real.sqrt_nonneg _))
  have hjung_all : ∀ (k : ℕ), 1 ≤ k → ∀ (Ω : AdmissibleLink k) {D : ℝ},
      HasBoundedDiam Ω.carrier D → D ≤ jungCriticalDiam (k + 1) →
      circumradius Ω.carrier ≤ Real.pi / 2 ∧
      HasCompactConvexExhaustion (HypCone Ω) ∧
      HasCompactConvexExhaustion (EucCone Ω) ∧
      (∀ (m : ℕ) (p : Fin m → HypCone Ω) (w : Fin m → ℝ), IsProbWeights w →
        ∃! x : HypCone Ω, IsFiniteBarycenter p w x) ∧
      (∀ (m : ℕ) (p : Fin m → EucCone Ω) (w : Fin m → ℝ), IsProbWeights w →
        ∃! x : EucCone Ω, IsFiniteBarycenter p w x) := by
    intro k hk Ω D hdiam hDle; have hcr := hsub_jung k hk Ω hdiam hDle
    have hiff := circumradius_barycenter_exhaustion_iff Ω
    exact ⟨hcr, hiff.1.mpr hcr, hiff.2.1.mpr hcr, hiff.2.2.1.mpr hcr, hiff.2.2.2.1.mpr hcr⟩
  have hdim2 : ∀ Ω : AdmissibleLink 1, circumradius Ω.carrier ≤ Real.pi / 2 ∧
      HasCompactConvexExhaustion (HypCone Ω) ∧
      (∀ (m : ℕ) (p : Fin m → HypCone Ω) (w : Fin m → ℝ), IsProbWeights w →
        ∃! x : HypCone Ω, IsFiniteBarycenter p w x) := by
    intro Ω
    have hd : HasBoundedDiam Ω.carrier (jungCriticalDiam 2) := fun x hx y hy =>
      h2.symm ▸ (Ω.diam_lt_pi x hx y hy).le
    obtain ⟨h1, h2, _, h4, _⟩ := hjung_all 1 le_rfl Ω hd le_rfl; exact ⟨h1, h2, h4⟩
  refine ⟨h2, h3, hanti, hlim, hjung_all, hdim2, fun k m hm hmk D hDgt hDle hDpi => ⟨?_, ?_⟩⟩
  · intro Ω hdiam ℓ hℓ
    have hD_pos : 0 < D := lt_trans (by positivity) (lt_trans (hrange m hm).1 hDgt)
    have hpos_cos : ∀ (q : ℕ), 1 ≤ q → q ≤ m - 1 →
        ∀ (u : Fin q → Link k) (r w : Fin q → ℝ),
          (∀ i, u i ∈ Ω.carrier) → (∀ i, 0 < r i) → (∀ i, 0 < w i) → ∑ i, w i = 1 →
          ∃ v ∈ convexHull ℝ (Set.range u), 0 < directionalCosineSum u w r v := by
      intro q hq1 hqm u r w hu hr hw _
      let hi₀ : Fin q := ⟨0, lt_of_lt_of_le Nat.zero_lt_one hq1⟩
      by_cases hq_one : q = 1
      · refine ⟨u hi₀, subset_convexHull ℝ _ (Set.mem_range_self hi₀), ?_⟩
        subst hq_one; unfold directionalCosineSum; have h0eq : hi₀ = 0 := Subsingleton.elim _ _
        rw [Fin.sum_univ_one, h0eq, dist_self, Real.cos_zero, mul_one]; exact mul_pos (hw 0) (hr 0)
      have hq2 : 2 ≤ q := by omega
      let hne2 : (Finset.univ : Finset (Fin q × Fin q)).Nonempty := ⟨(hi₀, hi₀), Finset.mem_univ _⟩
      let D' : ℝ := Finset.univ.sup' hne2 (fun ij => dist (u ij.1) (u ij.2))
      have hD'_nn : 0 ≤ D' := le_trans dist_nonneg
        (Finset.le_sup' (f := fun ij : Fin q × Fin q => dist (u ij.1) (u ij.2))
          (Finset.mem_univ (hi₀, hi₀)))
      have hD'_lt : D' < D := (Finset.sup'_lt_iff hne2).mpr fun ij _ =>
        aux35 Ω.isOpen hD_pos hdiam (hu ij.1) (hu ij.2)
      have hD'_lt_jq : D' < jungCriticalDiam q := by
        refine lt_of_lt_of_le hD'_lt (le_trans hDle ?_)
        rcases eq_or_lt_of_le hqm with rfl | hlt
        · exact le_rfl
        · exact (hanti q (m - 1) hq2 hlt).le
      obtain ⟨c, hc, _⟩ := aux33 hq1 u hD'_nn fun i j =>
        Finset.le_sup' (f := fun ij : Fin q × Fin q => dist (u ij.1) (u ij.2))
          (Finset.mem_univ (i, j))
      have hR_lt : Real.sqrt (((q : ℝ) - 1) / (2 * (q : ℝ))) * D' < Real.pi / 2 := by
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
        have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
          linarith only [this]
        have hsp : 0 < Real.sqrt (((q : ℝ) - 1) / (2 * (q : ℝ))) :=
          Real.sqrt_pos.mpr (div_pos hq1_pos (by positivity))
        have hprod : Real.sqrt (((q : ℝ) - 1) / (2 * (q : ℝ))) * jungCriticalDiam q =
            Real.pi / 2 := by
          unfold jungCriticalDiam
          rw [← mul_assoc, mul_comm _ Real.pi, mul_assoc, ← Real.sqrt_mul (by positivity)]
          have : ((q : ℝ) - 1) / (2 * (q : ℝ)) * ((q : ℝ) / (2 * ((q : ℝ) - 1))) =
              (1 / 2) ^ 2 := by field_simp [hq_pos.ne', hq1_pos.ne']
          rw [this, Real.sqrt_sq (by norm_num)]; ring
        exact hprod ▸ mul_lt_mul_of_pos_left hD'_lt_jq hsp
      let P := convexHull ℝ (Set.range u)
      have hPc : IsCompact P := by
        obtain ⟨_, _, _, heq, _, hc, _, _⟩ := aux10 hq1 u
        change IsCompact (convexHull ℝ (Set.range u)); rwa [← heq]
      obtain ⟨c', hc'P, hqp⟩ := aux30
        ⟨u hi₀, subset_convexHull ℝ _ (Set.mem_range_self hi₀)⟩ hPc (convex_convexHull ℝ _) c
      refine ⟨c', hc'P, Finset.sum_pos (fun i _ => mul_pos (mul_pos (hw i) (hr i)) ?_)
        ⟨hi₀, Finset.mem_univ hi₀⟩⟩
      have hle_c : dist c' (u i) ≤ dist (u i) c := by
        have hp := hqp (u i) (subset_convexHull ℝ _ (Set.mem_range_self i)); rw [dist_comm (u i) c]
        nlinarith only [hp, sq_nonneg (dist c c'), dist_nonneg (x := c') (y := u i),
          dist_nonneg (x := c) (y := u i)]
      have hlt_pi2 : dist c' (u i) < Real.pi / 2 := lt_of_le_of_lt (le_trans hle_c (hc i)) hR_lt
      exact Real.cos_pos_of_mem_Ioo
        ⟨by linarith only [dist_nonneg (x := c') (y := u i), Real.pi_pos], hlt_pi2⟩
    have huniq_of : ∀ {X : Type} [MetricSpace X], HasCATZeroComparison X →
        ∀ (p : Fin ℓ → X) (w : Fin ℓ → ℝ), IsProbWeights w →
          (∃ x : X, IsFiniteBarycenter p w x) → ∃! x : X, IsFiniteBarycenter p w x :=
      fun hX p w hw ⟨x, hx⟩ => ⟨x, hx, fun y hy => (dist_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (by have h1 : frechetEnergy p w y ≤ frechetEnergy p w x := hy (Set.mem_univ x)
                         have h2 := aux21 hX hw hx y
                         rw [dist_comm y x] at h2; linarith only [h1, h2])
          (sq_nonneg _)))).symm⟩
    refine ⟨fun p w hw => huniq_of (aux60 Ω).2.1 p w hw ?_,
      fun p w hw => huniq_of (aux48 Ω).1 p w hw ?_⟩
    · obtain ⟨q, ι, hq1, hqℓ, hwp, hws, hred⟩ := aux74 hw
      obtain ⟨x, hx⟩ := ((aux68 Ω hq1 (fun a => p (ι a)) (fun a => w (ι a))
        hwp hws).2).mpr (hpos_cos q hq1 (hqℓ.trans hℓ) (fun a => (p (ι a)).dir)
          (fun a => (p (ι a)).rad) (fun a => w (ι a)) (fun a => (p (ι a)).dir_mem)
          (fun a => (p (ι a)).rad_pos) hwp hws)
      exact ⟨x, fun y hy => by
        change frechetEnergy p w x ≤ frechetEnergy p w y; unfold frechetEnergy
        rw [← hred (fun i => dist x (p i) ^ 2), ← hred (fun i => dist y (p i) ^ 2)]; exact hx hy⟩
    · obtain ⟨q, ι, hq1, hqℓ, hwp, hws, hred⟩ := aux74 hw
      obtain ⟨x, hx⟩ := ((aux49 Ω hq1 (fun a => p (ι a)) (fun a => w (ι a))
        hwp hws).2.1).mpr (hpos_cos q hq1 (hqℓ.trans hℓ) (fun a => (p (ι a)).dir)
          (fun a => (p (ι a)).rad) (fun a => w (ι a)) (fun a => (p (ι a)).dir_mem)
          (fun a => (p (ι a)).rad_pos) hwp hws)
      exact ⟨x, fun y hy => by
        change frechetEnergy p w x ≤ frechetEnergy p w y; unfold frechetEnergy
        rw [← hred (fun i => dist x (p i) ^ 2), ← hred (fun i => dist y (p i) ^ 2)]; exact hx hy⟩
  · let s : ℝ := (jungCriticalDiam m + D) / 2
    obtain ⟨Ω, u, hdiam, htight, _, hu, _, _, _, _, hneg, hcos_le⟩ :=
      aux40 hm (by omega : m - 1 ≤ k)
        (show jungCriticalDiam m < s by dsimp only [s]; linarith only [hDgt])
        (show s < D by dsimp only [s]; linarith only [hDgt]) hDpi
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hw_pos : ∀ _ : Fin m, (0 : ℝ) < 1 / (m : ℝ) := fun _ => div_pos zero_lt_one hm_pos
    have hw_sum : ∑ _ : Fin m, (1 : ℝ) / (m : ℝ) = 1 := by simp [hm_pos.ne']
    have hcrit := (euclidean_cone_and_cosine_criterion Ω).2.2.2.2.2.2 (by omega : 1 ≤ m)
      u (fun _ => 1) (fun _ => 1 / (m : ℝ)) hu (fun _ => zero_lt_one) hw_pos hw_sum
    have hno : ¬ ∃ v ∈ convexHull ℝ (Set.range u),
        0 < directionalCosineSum u (fun _ => 1 / (m : ℝ)) (fun _ => 1) v := by
      rintro ⟨v, hvP, hpos⟩
      have hvΩ : v ∈ Ω.carrier := convexHull_min (by rintro _ ⟨i, rfl⟩; exact hu i) Ω.convex hvP
      have heq : directionalCosineSum u (fun _ => 1 / (m : ℝ)) (fun _ => 1) v =
          (1 / (m : ℝ)) * ∑ i : Fin m, Real.cos (dist v (u i)) := by
        unfold directionalCosineSum; simp [Finset.mul_sum]
      linarith only [hpos, heq, hcos_le v hvΩ, hneg]
    exact ⟨Ω, u, hdiam, htight, hu, mt hcrit.1.mp hno, mt hcrit.2.1.mp hno⟩

/-! ### Section 6: Constant-Curvature `H^n` (`K = -1`) Counterpart via Beltrami--Klein -/

private def aux76 (n : ℕ) : Hyperboloid n ≃ₜ Metric.ball (0 : Link n) 1 where
  toFun x := ⟨x.time⁻¹ • x.space, by
    rw [Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr x.time_pos.le),
      inv_mul_lt_iff₀ x.time_pos, mul_one]
    have : ‖x.space‖ ^ 2 < x.time ^ 2 := by linarith only [x.on_shell]
    nlinarith only [this, norm_nonneg x.space, x.time_pos]⟩
  invFun ξ :=
    have hlt : ‖ξ.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using ξ.2
    have h1 : 0 < 1 - ‖ξ.1‖ ^ 2 := by nlinarith only [hlt, norm_nonneg ξ.1]
    have hs : 0 < Real.sqrt (1 - ‖ξ.1‖ ^ 2) := Real.sqrt_pos.mpr h1
    { time := (Real.sqrt (1 - ‖ξ.1‖ ^ 2))⁻¹, space := (Real.sqrt (1 - ‖ξ.1‖ ^ 2))⁻¹ • ξ.1
      time_pos := inv_pos.mpr hs
      on_shell := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow, inv_pow,
          Real.sq_sqrt h1.le]; field_simp [h1.ne'] }
  left_inv x := by
    have h1 : 1 - ‖x.time⁻¹ • x.space‖ ^ 2 = (x.time⁻¹) ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr x.time_pos.le), mul_pow]
      field_simp [x.time_pos.ne']; linarith only [x.on_shell]
    rcases x with ⟨t, s, ht, hs⟩
    simp only [h1, Real.sqrt_sq (inv_pos.mpr ht).le, inv_inv, smul_smul,
      mul_inv_cancel₀ ht.ne', one_smul]
  right_inv ξ := by
    ext1; dsimp
    have hlt : ‖ξ.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using ξ.2
    have hs : Real.sqrt (1 - ‖ξ.1‖ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by nlinarith only [hlt, norm_nonneg ξ.1])).ne'
    rw [inv_inv, smul_smul, mul_inv_cancel₀ hs, one_smul]
  continuous_toFun := by
    let o : Hyperboloid n := ⟨1, 0, zero_lt_one, by simp⟩
    have ht_eq : ∀ x : Hyperboloid n, x.time = Real.cosh (dist x o) := fun x => by
      change x.time = Real.cosh (Real.arcosh (x.time * 1 - inner ℝ x.space 0))
      rw [Real.cosh_arcosh (aux61 x o)]; simp [o]
    have ht_c : Continuous (fun x : Hyperboloid n => x.time) := by
      have : (fun x : Hyperboloid n => x.time) = fun x => Real.cosh (dist x o) := funext ht_eq
      rw [this]; exact Real.continuous_cosh.comp (continuous_id.dist continuous_const)
    have hs_c : Continuous (fun x : Hyperboloid n => x.space) := by
      refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε => ?_
      have hsq : ∀ y : Hyperboloid n, ‖y.space - x.space‖ ^ 2 =
          (y.time - x.time) ^ 2 + 2 * (Real.cosh (dist y x) - 1) := fun y => by
        have hc : Real.cosh (dist y x) = y.time * x.time - inner ℝ y.space x.space :=
          Real.cosh_arcosh (aux61 y x)
        rw [@norm_sub_sq_real (Link n), hc]
        linear_combination -y.on_shell - x.on_shell
      have hlim : Filter.Tendsto (fun y : Hyperboloid n =>
          Real.sqrt ((y.time - x.time) ^ 2 + 2 * (Real.cosh (dist y x) - 1))) (nhds x) (nhds 0) :=
            by
        have hc : Continuous (fun y : Hyperboloid n =>
            Real.sqrt ((y.time - x.time) ^ 2 + 2 * (Real.cosh (dist y x) - 1))) :=
          (((ht_c.sub continuous_const).pow 2).add (continuous_const.mul
            ((Real.continuous_cosh.comp (continuous_id.dist continuous_const)).sub
              continuous_const))).sqrt
        simpa using hc.tendsto x
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hlim (Metric.ball_mem_nhds 0 hε))
      exact ⟨δ, hδ, fun y hy => by
        have h1 : dist (Real.sqrt ((y.time - x.time) ^ 2 + 2 * (Real.cosh (dist y x) - 1))) 0 <
          ε :=
          Metric.mem_ball.mp (hsub hy)
        rwa [← hsq y, Real.sqrt_sq (norm_nonneg _), Real.dist_eq, sub_zero,
          abs_of_nonneg (norm_nonneg _), ← dist_eq_norm] at h1⟩
    exact Continuous.subtype_mk ((ht_c.inv₀ fun x => x.time_pos.ne').smul hs_c) _
  continuous_invFun := by
    refine continuous_iff_continuousAt.mpr fun ξ => Metric.continuousAt_iff.mpr fun ε hε => ?_
    let s : Metric.ball (0 : Link n) 1 → ℝ := fun η => Real.sqrt (1 - ‖η.1‖ ^ 2)
    have hs_pos : ∀ η : Metric.ball (0 : Link n) 1, 0 < s η := fun η => by
      have hlt : ‖η.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using η.2
      exact Real.sqrt_pos.mpr (by nlinarith only [hlt, norm_nonneg η.1])
    let g : Metric.ball (0 : Link n) 1 → ℝ := fun η =>
      Real.arcosh ((s η)⁻¹ * (s ξ)⁻¹ - inner ℝ ((s η)⁻¹ • η.1) ((s ξ)⁻¹ • ξ.1))
    have hs_c : Continuous s := (continuous_const.sub (continuous_subtype_val.norm.pow 2)).sqrt
    have hg_c : Continuous g := aux5
      (((hs_c.inv₀ fun η => (hs_pos η).ne').mul continuous_const).sub
        (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Link n) |>.continuous.comp
          (((hs_c.inv₀ fun η => (hs_pos η).ne').smul continuous_subtype_val).prodMk
            continuous_const)))
      (fun η => by
        let mkH : Metric.ball (0 : Link n) 1 → Hyperboloid n := fun a =>
          ⟨(s a)⁻¹, (s a)⁻¹ • a.1, inv_pos.mpr (hs_pos a), by
            have ha : ‖a.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using a.2
            have h1 : 0 < 1 - ‖a.1‖ ^ 2 := by nlinarith only [ha, norm_nonneg a.1]
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs_pos a).le), mul_pow, inv_pow,
              Real.sq_sqrt h1.le]; field_simp [h1.ne']⟩
        exact aux61 (mkH η) (mkH ξ))
    have hgξ : g ξ = 0 := by
      dsimp only [g]; rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hlt : ‖ξ.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using ξ.2
      have h1 : 0 < 1 - ‖ξ.1‖ ^ 2 := by nlinarith only [hlt, norm_nonneg ξ.1]
      have : (s ξ)⁻¹ * (s ξ)⁻¹ - (s ξ)⁻¹ * ((s ξ)⁻¹ * ‖ξ.1‖ ^ 2) = 1 := by
        have hsq : s ξ ^ 2 = 1 - ‖ξ.1‖ ^ 2 := Real.sq_sqrt h1.le
        field_simp [(hs_pos ξ).ne']; linarith only [hsq]
      rw [this, arcosh_one]
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hg_c.continuousAt ε hε
    refine ⟨δ, hδ, fun {η} hη => ?_⟩
    have hlt := h hη; rw [hgξ, Real.dist_eq, sub_zero, abs_of_nonneg] at hlt
    · exact hlt
    · exact Real.arcosh_nonneg (by
        let mkH : Metric.ball (0 : Link n) 1 → Hyperboloid n := fun a =>
          ⟨(s a)⁻¹, (s a)⁻¹ • a.1, inv_pos.mpr (hs_pos a), by
            have ha : ‖a.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using a.2
            have h1 : 0 < 1 - ‖a.1‖ ^ 2 := by nlinarith only [ha, norm_nonneg a.1]
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs_pos a).le), mul_pow, inv_pow,
              Real.sq_sqrt h1.le]; field_simp [h1.ne']⟩
        exact aux61 (mkH η) (mkH ξ))

/-- Constant-curvature `H^n` (`K = -1`) counterpart: for every dimension `n ≥ 0`, `Hyperboloid n`
is a locally compact, contractible, simply connected, uniquely geodesic `CAT(-1)` (and `CAT(0)`)
space, and EVERY nonempty open geodesically convex subset `U ⊆ Hyperboloid n` (including incomplete
subsets such as the open hyperbolic ball `{y | y.time < 2}`) admits a compact geodesically convex
exhaustion and unique finite barycenters for all finitely supported probability measures, as well
as a unique Borel barycenter for every compactly supported Borel probability measure on `U`. -/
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
  have hcat1 : HasCATNegOneComparison (Hyperboloid n) := fun x y => by
    obtain ⟨γ, h0, h1, hiso, hmid, _, _⟩ := aux63 x y
    exact ⟨γ, h0, h1, hiso, hmid⟩
  have hcat0 : HasCATZeroComparison (Hyperboloid n) := aux12 hcat1
  have hug : IsUniquelyGeodesic (Hyperboloid n) := (aux15 hcat0).1
  obtain ⟨bk, hbk⟩ : ∃ bk : Hyperboloid n ≃ₜ Metric.ball (0 : Link n) 1,
      ∀ x : Hyperboloid n, (bk x).1 = x.time⁻¹ • x.space :=
    ⟨aux76 n, fun _ => rfl⟩
  have hlc : LocallyCompactSpace (Hyperboloid n) :=
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp bk.isOpenEmbedding).locallyCompactSpace
  have hcontr_b : ContractibleSpace (Metric.ball (0 : Link n) 1) :=
    aux7 ⟨0, Metric.mem_ball_self zero_lt_one⟩ (convex_ball (0 : Link n) 1)
  have hcontr : ContractibleSpace (Hyperboloid n) :=
    @Homeomorph.contractibleSpace _ _ _ _ hcontr_b bk
  have hsc : SimplyConnectedSpace (Hyperboloid n) := @SimplyConnectedSpace.ofContractible _ _ hcontr
  have hbk_conv : ∀ K : Set (Hyperboloid n),
      IsGeodesicallyConvex K ↔ Convex ℝ (Subtype.val '' (bk '' K)) := by
    intro K; constructor
    · rintro hKc _ ⟨a, ⟨x, hxK, rfl⟩, rfl⟩ _ ⟨b, ⟨y, hyK, rfl⟩, rfl⟩ u v hu hv huv
      by_cases hv0 : v = 0
      · have hu1 : u = 1 := by linarith only [huv, hv0]
        subst hv0; subst hu1; simp only [one_smul, zero_smul, add_zero]
        exact ⟨bk x, ⟨x, hxK, rfl⟩, rfl⟩
      obtain ⟨γ, h0, h1, hiso, _, _, hseg⟩ := aux63 x y
      let f : ℝ → ℝ := fun t => inner ℝ ((bk (γ t)).1 - (bk x).1) ((bk y).1 - (bk x).1)
      have hγ_c : ContinuousOn γ (Set.Icc 0 1) := aux13 ⟨h0, h1, hiso⟩
      have hf_c : ContinuousOn f (Set.Icc 0 1) :=
        aux9
          (((continuous_subtype_val.comp bk.continuous).comp_continuousOn hγ_c).sub
            continuousOn_const)
          continuousOn_const
      have hu_eq : u = 1 - v := by linarith only [huv]
      have htar : v * ‖(bk y).1 - (bk x).1‖ ^ 2 ∈ Set.Icc (f 0) (f 1) := by
        simp only [f, h0, h1, sub_self, inner_zero_left, real_inner_self_eq_norm_sq]
        exact ⟨by positivity, mul_le_of_le_one_left (sq_nonneg _) (by linarith only [hu, huv])⟩
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf_c htar
      obtain ⟨lam, _, hlam⟩ := hseg t ht
      have hpt : (bk (γ t)).1 = (1 - v) • (bk x).1 + v • (bk y).1 := by
        by_cases hxy : (bk y).1 = (bk x).1
        · rw [hxy, ← add_smul, sub_add_cancel, one_smul]
          rw [hbk]; rw [hlam]; rw [← hbk x, ← hbk y]; rw [hxy, ← add_smul, sub_add_cancel, one_smul]
        · have hsub : (bk (γ t)).1 - (bk x).1 = lam • ((bk y).1 - (bk x).1) := by
            rw [hbk]; rw [hlam]; rw [← hbk x, ← hbk y]; rw [sub_smul, one_smul, smul_sub]; abel
          dsimp only [f] at hft; rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq] at hft
          have hlv : lam = v := mul_right_cancel₀ (sq_pos_of_pos
            (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))).ne' hft
          rw [hbk, hlam, hlv, ← hbk x, ← hbk y]
      rw [hu_eq, ← hpt]; exact ⟨bk (γ t), ⟨γ t, hKc hxK hyK γ ⟨h0, h1, hiso⟩ t ht, rfl⟩, rfl⟩
    · intro hconv x hxK y hyK γ hγ t ht
      obtain ⟨γ₀, h0, h1, hiso, _, _, hseg⟩ := aux63 x y
      rw [(hug x y).2 γ γ₀ hγ ⟨h0, h1, hiso⟩ t ht]; obtain ⟨lam, hlam, hpt⟩ := hseg t ht
      have hmem := hconv ⟨bk x, ⟨x, hxK, rfl⟩, rfl⟩ ⟨bk y, ⟨y, hyK, rfl⟩, rfl⟩
        (sub_nonneg.mpr hlam.2) hlam.1 (by ring)
      have hmem' : (bk (γ₀ t)).1 ∈ Subtype.val '' (bk '' K) := by
        rw [hbk, hpt, ← hbk x, ← hbk y]; exact hmem
      rcases hmem' with ⟨_, ⟨z, hzK, rfl⟩, heq⟩
      have : γ₀ t = z := bk.injective (Subtype.ext heq.symm); exact this ▸ hzK
  have hball_ex : let B : Set (Hyperboloid n) := {y | y.time < 2}
      B.Nonempty ∧ IsOpen B ∧ IsGeodesicallyConvex B ∧ (1 ≤ n → ¬ IsComplete B) := by
    intro B
    let o : Hyperboloid n := ⟨1, 0, zero_lt_one, by simp⟩
    have ho : o ∈ B := by change (1 : ℝ) < 2; norm_num
    have ht_eq : ∀ y : Hyperboloid n, y.time = Real.cosh (dist y o) := fun y => by
      change y.time = Real.cosh (Real.arcosh (y.time * o.time - inner ℝ y.space o.space))
      rw [Real.cosh_arcosh (aux61 y o)]; simp [o]
    have hBo : IsOpen B := isOpen_lt
      (by change Continuous fun y : Hyperboloid n => y.time
          simp_rw [ht_eq]
          exact Real.continuous_cosh.comp (continuous_id.dist continuous_const))
      continuous_const
    have hBc : IsGeodesicallyConvex B := fun x hx y hy γ hγ t ht => by
      have hd := aux16 hcat0 hγ (γ₂ := fun _ => o)
        ⟨rfl, rfl, fun _ _ _ _ => by simp only [dist_self, mul_zero]⟩ ht
      have hle : dist (γ t) o ≤ max (dist x o) (dist y o) := by
        rcases le_total (dist x o) (dist y o) with h | h
        · rw [max_eq_right h]; nlinarith only [hd, h, ht.1, ht.2]
        · rw [max_eq_left h]; nlinarith only [hd, h, ht.1, ht.2]
      change (γ t).time < 2; rw [ht_eq]
      have hlt_c : ∀ a : Hyperboloid n, dist (γ t) o ≤ dist a o → a ∈ B →
          Real.cosh (dist (γ t) o) < 2 := fun a hda ha =>
        lt_of_le_of_lt (Real.cosh_le_cosh.mpr
          (by rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]; exact hda))
          (ht_eq a ▸ show a.time < 2 from ha)
      rcases max_choice (dist x o) (dist y o) with hm | hm
      · exact hlt_c x (hm ▸ hle) hx
      · exact hlt_c y (hm ▸ hle) hy
    have hBinc : 1 ≤ n → ¬ IsComplete B := by
      intro hn1 hcomp
      let e₀ : Link n := EuclideanSpace.single ⟨0, hn1⟩ 1; have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      let seq : ℕ → Hyperboloid n := fun j =>
        let t : ℝ := 2 - 1 / ((j : ℝ) + 2)
        have ht1 : 1 < t := by
          have : 1 / ((j : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le zero_lt_two (by linarith only [Nat.cast_nonneg (α := ℝ) j])
          dsimp only [t]; linarith only [this]
        ⟨t, Real.sqrt (t ^ 2 - 1) • e₀, lt_trans zero_lt_one ht1, by
          rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (by nlinarith only [ht1])]; ring⟩
      let ylim : Hyperboloid n := ⟨2, Real.sqrt 3 • e₀, zero_lt_two, by
        rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (by norm_num)]; norm_num⟩
      have hconv_seq : Filter.Tendsto seq Filter.atTop (nhds ylim) := by
        have ht_lim : Filter.Tendsto (fun j : ℕ => 2 - 1 / ((j : ℝ) + 2)) Filter.atTop (nhds 2) :=
          by
          have h0 : Filter.Tendsto (fun j : ℕ => 1 / (((j + 1 : ℕ) : ℝ) + 1)) Filter.atTop
              (nhds 0) := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 :=
                ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
          have h1 : Filter.Tendsto (fun j : ℕ => 2 - 1 / ((j : ℝ) + 2)) Filter.atTop
              (nhds (2 - 0)) := tendsto_const_nhds.sub (h0.congr fun j => by push_cast; ring)
          simpa using h1
        have hxi_lim : Filter.Tendsto (fun j : ℕ => bk (seq j)) Filter.atTop (nhds (bk ylim)) := by
          refine tendsto_subtype_rng.mpr ?_
          have hs_lim : Filter.Tendsto (fun j : ℕ =>
              (2 - 1 / ((j : ℝ) + 2))⁻¹ * Real.sqrt ((2 - 1 / ((j : ℝ) + 2)) ^ 2 - 1))
              Filter.atTop (nhds (2⁻¹ * Real.sqrt 3)) := by
            have h3 : (2 : ℝ) ^ 2 - 1 = 3 := by norm_num
            exact (ht_lim.inv₀ two_ne_zero).mul
              (h3 ▸ Real.continuous_sqrt.continuousAt.tendsto.comp
                ((ht_lim.pow 2).sub tendsto_const_nhds))
          simpa [hbk, seq, ylim, smul_smul] using hs_lim.smul_const e₀
        rw [← bk.symm_apply_apply ylim]
        exact (bk.symm.continuous.continuousAt.tendsto.comp hxi_lim).congr
          fun j => bk.symm_apply_apply (seq j)
      have hzB : ylim ∈ B := hcomp.isClosed.mem_of_tendsto hconv_seq
          (Filter.Eventually.of_forall fun j => show 2 - 1 / ((j : ℝ) + 2) < 2 by
            have : 0 < 1 / ((j : ℝ) + 2) := by positivity
            linarith only [this])
      exact lt_irrefl (2 : ℝ) hzB
    exact ⟨⟨o, ho⟩, hBo, hBc, hBinc⟩
  refine ⟨hcat1, hcat0, hug, hlc, hcontr, hsc, hball_ex, fun U hUne hUo hUc => ?_⟩
  have hcat1U : HasCATNegOneComparison U := fun x y => by
    obtain ⟨γ, h0, h1, hiso, hmid⟩ := hcat1 x.1 y.1
    refine ⟨fun t => if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      ⟨γ t, hUc x.2 y.2 γ ⟨h0, h1, hiso⟩ t ht⟩ else x,
      by ext1; simp [h0], by ext1; simp [h1],
      fun s hs t ht => by simp only [Subtype.dist_eq, dif_pos hs, dif_pos ht]; exact hiso s hs t ht,
      fun z => by
        have hm : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
        simp only [Subtype.dist_eq, dif_pos hm]; exact hmid z.1⟩
  have hcat0U : HasCATZeroComparison U := aux12 hcat1U
  have hugU : IsUniquelyGeodesic U := (aux15 hcat0U).1
  let V : Set (Link n) := Subtype.val '' (bk '' U)
  have hVne : V.Nonempty := by obtain ⟨x, hx⟩ := hUne; exact ⟨(bk x).1, bk x, ⟨x, hx, rfl⟩, rfl⟩
  have hVo : IsOpen V := Metric.isOpen_ball.isOpenMap_subtype_val _ (bk.isOpenMap U hUo)
  have hVc : Convex ℝ V := (hbk_conv U).mp hUc
  have hVb : Bornology.IsBounded V :=
    Metric.isBounded_ball.subset (by rintro _ ⟨ξ, _, rfl⟩; exact ξ.2)
  obtain ⟨P, hP, hP_union⟩ := aux31 hVne hVo hVc hVb
  have hP_ball : ∀ j : ℕ, P j ⊆ Metric.ball (0 : Link n) 1 := fun j x hx => by
    rcases (hP j).2.2.2.1 hx with ⟨ξ, _, rfl⟩; exact ξ.2
  let KU : ℕ → Set U := fun j => {x : U | (bk x.1).1 ∈ P j}
  have hKU_exh : HasCompactConvexExhaustion U := by
    refine ⟨KU, fun j => ⟨?_, ?_, ?_⟩, ?_⟩
    · have hsub : ∀ x (hx : x ∈ P j), bk.symm ⟨x, hP_ball j hx⟩ ∈ U := fun x hx => by
        rcases (hP j).2.2.2.1 hx with ⟨_, ⟨y, hyU, rfl⟩, rfl⟩; simpa using hyU
      have himg : KU j = (fun p : P j =>
          (⟨bk.symm ⟨p.1, hP_ball j p.2⟩, hsub p.1 p.2⟩ : U)) '' Set.univ := by
        ext x; simp only [KU, Set.mem_image, Set.mem_univ, true_and]
        exact ⟨fun h => ⟨⟨(bk x.1).1, h⟩, by ext1; simp⟩, fun ⟨p, hp⟩ => by rw [← hp]; simp [p.2]⟩
      rw [himg]; exact (isCompact_iff_isCompact_univ.mp (hP j).2.1).image
        (Continuous.subtype_mk (bk.symm.continuous.comp (continuous_subtype_val.subtype_mk _)) _)
    · intro x hx y hy γ hγ t ht
      have hγ' : IsUnitGeodesic x.1 y.1 (fun s => (γ s).1) :=
        ⟨congr_arg Subtype.val hγ.1, congr_arg Subtype.val hγ.2.1, hγ.2.2⟩
      let Kbig : Set (Hyperboloid n) := {z | (bk z).1 ∈ P j}
      have hKb_eq : Subtype.val '' (bk '' Kbig) = P j := by
        ext ξ; simp only [Kbig, Set.mem_image]
        exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact hz,
          fun h => ⟨⟨ξ, hP_ball j h⟩, ⟨bk.symm ⟨ξ, hP_ball j h⟩, by simpa using h, by simp⟩, rfl⟩⟩
      exact ((hbk_conv Kbig).mpr (hKb_eq.symm ▸ (hP j).2.2.1)) hx hy _ hγ' t ht
    · intro x hx
      let W : Set U := {y : U | (bk y.1).1 ∈ interior (P (j + 1))}
      have hWo : IsOpen W := isOpen_interior.preimage
        (continuous_subtype_val.comp (bk.continuous.comp continuous_subtype_val))
      exact mem_interior.mpr ⟨W, fun _ hy => show _ ∈ P (j + 1) from interior_subset hy,
        hWo, (hP j).2.2.2.2 hx⟩
    · ext x; simp only [KU, Set.mem_iUnion, Set.mem_univ, iff_true]
      have : (bk x.1).1 ∈ ⋃ j : ℕ, P j := hP_union.symm ▸ ⟨bk x.1, ⟨x.1, x.2, rfl⟩, rfl⟩
      exact let ⟨j, hj⟩ := Set.mem_iUnion.mp this; ⟨j, hj⟩
  obtain ⟨hencU, hexhU⟩ := aux75 hcat0U
  refine ⟨hcat1U, hcat0U, hugU, hKU_exh, fun m p w hw => ?_, ?_⟩
  · obtain ⟨K, hKc, hKconv, hsub⟩ := hexhU hKU_exh (Set.range p) (Set.finite_range p).isCompact
    obtain ⟨x, hx⟩ := hencU p w hw ⟨K, hKc, hKconv, fun i => hsub (Set.mem_range_self i)⟩
    exact ⟨x, hx, fun y hy => (dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (by have h1 : frechetEnergy p w y ≤ frechetEnergy p w x := hy (Set.mem_univ x)
          have h2 := aux21 hcat0U hw hx y
          rw [dist_comm] at h2; linarith only [h1, h2])
      (sq_nonneg _)))).symm⟩
  · dsimp only; intro μ hprob hsupp; rcases hsupp with ⟨S, hSc, hS0⟩
    have hom : @OpensMeasurableSpace U _ (borel U) :=
      @BorelSpace.opensMeasurable U _ (borel U) (@BorelSpace.mk U _ (borel U) rfl)
    exact @(cat0_barycenter_theory hcat0U).2.2.2.2.2.1 hKU_exh (borel U) hom μ hprob S hSc hS0

end

end Mathoverflow277510

end
