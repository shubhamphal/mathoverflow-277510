# mathoverflow-277510

Lean 4 formalization resolving [MathOverflow question 277510](https://mathoverflow.net/questions/277510)
(posed by `seub` on July 29, 2017) in the negative, together with a complete
directional-cosine and circumradius classification of finite Frechet-Karcher
barycenters and compact geodesically convex exhaustions on incomplete hyperbolic
warped cones and punctured Euclidean cones, plus a positive counterpart on open
geodesically convex subsets of constant-curvature hyperbolic space.

## Main Results

All 37 public definitions/structures/abbreviations, 3 metric-space instances,
and 11 exported theorems live in namespace `Mathoverflow277510` in
`Mathoverflow277510.lean`:

- **Hyperbolic warped cones and Riemannian/exhaustion disproof**
  (`hypCone_metric_axioms`, `warped_cone_riemannian_and_cat_structure`,
  `riemannian_barycenter_and_exhaustion_disproof`): for every open convex link
  `Omega` in `R^k` of Euclidean diameter `< pi`, the open warped product
  `X_Omega = (0, infinity) x Omega` with metric `g = dr^2 + sinh^2(r) |dv|^2`
  is smooth, boundaryless, locally compact, contractible, simply connected,
  incomplete, globally uniquely geodesic with exact Levi-Civita distance
  `arcosh(cosh r_1 cosh r_2 - sinh r_1 sinh r_2 cos |v_1 - v_2|)`, globally
  `CAT(-1)` and `CAT(0)`, and has sectional curvature `-coth^2 r <= K <= -1 < 0`.
  For every manifold dimension `n = k + 1 >= 3` and every `3 <= m <= n`, links
  of diameter `D in (D_*(m), pi)` carry regular `(m - 1)`-simplex uniform
  measures with no discrete or Borel barycenter, no enclosing compact
  geodesically convex set, no compact geodesically convex exhaustion, no
  critical point, and strictly finite negative gradient-flow escape time
  `T <= log(1 + r_init / (c_0 * r_0))`.
- **Punctured Euclidean cones, locally compact `CAT(0)` disproof, and cosine
  criterion** (`eucCone_metric_axioms`, `mathoverflow_277510_cat0_disproof`,
  `euclidean_cone_and_cosine_criterion`): universe-polymorphic negative
  resolution for locally compact `CAT(0)` metric spaces via `C_0*(Omega)`, and
  equivalence of barycenter existence on both `X_Omega` and `C_0*(Omega)` with
  `max_{v in conv{u_1, ..., u_m}} sum_i w_i r_i cos |v - u_i| > 0`.
- **Sharp circumradius threshold and Jung support-size staircase**
  (`circumradius_barycenter_exhaustion_iff`,
  `jung_critical_diameter_and_support_staircase`): across all admissible links
  `Omega`, universal finite-barycenter existence, compact convex enclosure, and
  compact geodesically convex exhaustion are each equivalent to
  `rad(Omega) <= pi / 2`; Jung's inequality gives the exact critical diameter
  `D_*(m) = pi * sqrt(m / (2 * (m - 1)))`, an unconditional positive theorem in
  dimension `n = 2` (`K = -1`), and an infinite support-size staircase for
  `m >= 3`.
- **General `CAT(0)` barycenter theory and constant-curvature `H^n` counterpart**
  (`cat0_barycenter_theory`, `hyperboloid_metric_axioms`,
  `hyperbolic_convex_open_barycenter`): unique geodesicity, Cauchy-completion
  `CAT(0)` inheritance, variance inequality and completion-membership criterion
  for finite barycenters, and universal compact geodesically convex exhaustions
  and unique compactly supported barycenters on all nonempty open geodesically
  convex subsets of `H^n`.

The companion paper is in `paper/mathoverflow_277510.pdf` (source in
`paper/mathoverflow_277510.tex`), and metadata is in `formalization.yaml`.

## Building

Requires Lean `v4.35.0-rc2` (via `elan`) and Lake:

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
```

Challenge-solution checking is configured in `comparator.json` against
`Challenge.lean` and `Solution.lean`.

## Authors and License

Authors: Shubham Milind Phal and Gemini (Google DeepMind).
Licensed under Apache-2.0 (see `LICENSE`).
