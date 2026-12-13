# Spectral tests for the Yang–Mills mass-gap problem

This repository contains AI-assisted mathematical manuscripts for independent review and the code needed to check their examples and selected lemmas. **The four-dimensional Yang–Mills mass gap remains open in this work.** No peer review or machine verification of the full arguments is claimed.

## Manuscripts

[**Time reversal and the Maxwell limit of four-dimensional Wilson curvature**](papers/odd-arcs.pdf) · [TeX](papers/odd-arcs.tex) · [Lean](formal/OddArcs.lean) · [Odd arcs](tests/arc_sign.py) · [Endpoint derivatives](tests/arc_commutator.py) · [SU(3) projection](tests/projection_column.py)

The proposed comparison takes the curvature of the pure Wilson measure to a Gaussian random distribution on growing boxes up to lengths of order $\sqrt{\beta}$ divided by a fixed power of $\log\beta$. It gives local convergence in $H^{-2-\delta}$ for every $\delta>0$, and total variation on nonsingular finite lists of tests. Sections 6–17 apply a negative cross term to both the one-step observable and the error of joining consecutive intervals. Sections 24–29 and 38–41 handle the projection and a remaining product of random errors.

The conclusion concerns a common path frame at mesoscopic lengths. The physical continuum problem is open here. Two small counterexamples in Section 10 distinguish positivity of entries from positivity of an operator and show why an endpoint correction is required. The numerical appendix follows the earlier short SU(2) windows for longer and cools copies of the fields.

[**Local Maxwell fields and neutral energies on growing Wilson boxes**](papers/finite-range.pdf) · [TeX](papers/finite-range.tex) · [Lean](formal/FiniteRange.lean) · [Frame derivatives](tests/curvature_derivative.py) · [SU(2) measurements](numerics/coarse_faces.py)

For the usual four-dimensional Wilson lattice the paper gives a proposed upper estimate $\Delta_{\rm n}\le C\beta^{-3/4}(\log\beta)^A$ at spatial sides at least $C\beta^{3/4}/(\log\beta)^A$. It also compares smoothly smeared curvature in a common path frame with the Maxwell projection for growing test sizes $t\le\beta^{1/3-\eta}$. Section 41 gives a total variation argument for a fixed nondegenerate list of tests. The estimates use the preceding field-dependent variation paper. Sections 14–17, 23–31 and 44–49 are particularly important to review.

The bound concerns **upper energies in lattice units**. The two-form limit is at mesoscopic distances. Neither yields a positive physical mass gap. Sections 58–60 report small finite-volume diagnostics, including substantial start dependence on the larger of two lattices.

[**A field-dependent variation for low neutral energies in Wilson theory**](papers/ward-flow.pdf) · [TeX](papers/ward-flow.tex) · [Lean identities](formal/WardFlow.lean) · [Symbol](tests/ward_symbol.py) · [Score](tests/ward_score.py) · [Face action](tests/ward_face.py) · [Walk moments](tests/ward_moments.py) · [Frames](tests/ward_paths.py)

The draft proposes $\Delta_{\rm n}\le C\beta^{-2/3}$ for the ordinary four-dimensional Wilson transfer on an even spatial torus of side at least $C\beta^{2/3}$. It uses a local neutral trial, a field-dependent rotation in all four dimensions and an estimate of the averaged nonlinear part of the force. Sections 23–26 and 37–42 contain the principal estimates for review. Sections 53–56 discuss the transfer, state counting and weight away from the invariant component.

This is an **upper bound in lattice units**. The physical energy involves division by the lattice spacing. No positive continuum lower bound follows. The analytic arguments require independent scrutiny. The finite tests cover only the stated auxiliary calculations.

[**Random reflection counts for two-color Gaussian sampling**](papers/random-gap.pdf) · [TeX](papers/random-gap.tex) · [Lean](formal/RandomGap.lean) · [Count sampler](numerics/random_gap.py) · [Fourth moments](numerics/random_layer.py)

For a field-independent distribution of updates, one schedule must work at every plane angle from $a$ to $\pi/2$. We derive a hard-cap Chebyshev formula, a discrete minimum second moment of the count at $a=\pi/m$, and a different asymptotically optimal mean using the first eigenvalue of the killed Cauchy process on an interval. The paper treats all centered Gaussian observables for one random interval between heatbaths.

In the [Wilson setting](papers/color-schedule.pdf) the comparison is conditional on the static and dynamic estimates of the companion drafts. Different update choices can agree in the variance and lead to different fourth moments of paired measurements. We give the proposed limiting mixtures and finite SU(2) comparisons.

[**Scheduling heatbaths and reflections on a conditional Wilson layer**](papers/color-schedule.pdf) · [TeX](papers/color-schedule.tex) · [Lean](formal/ColorSchedule.lean) · [Schedule generator](tests/refresh_plan.py) · [CUDA comparison](numerics/dyadic_layer.py)

Start both copies from the same stationary draw. Each step updates one parity, alternating throughout. A heatbath at step one followed by heatbaths at gaps $1,2,4,\ldots,N/2$ with reflections in between gives the exact signed factor $\sin(N\theta)/(N\sin\theta)$ on each Gaussian plane. The draft derives a uniform comparison on linear tests for pinned Wilson layers using the [static estimates](papers/layer-screening.pdf). It treats the error of a paired measurement, with no guarantee of convergence from arbitrary exterior configurations. The Gaussian full-space norm estimate has a narrower nonlinear analogue here.

[**Screening of fluctuations on one conditional layer of Wilson theory**](papers/layer-screening.pdf) · [TeX](papers/layer-screening.tex) · [Lean](formal/LayerScreening.lean) · [Bond Hessian](tests/mass_hessian.py) · [Green function](tests/screen_green.py) · [Update bias](tests/sine_control.py) · [Paired samples](numerics/sine_layer.py)

For a compact connected semisimple group, freeze everything except one cube of parallel links in one time step, with the exterior drawn from the Wilson law. We propose a Dirichlet Green function comparison with a shift proportional to the adjoint Casimir, and a weak-coupling normal limit for spatial sine modes. In the defining SU(2) case the shift is approximately $0.47893424/\beta$.

This is a conditional fluctuation calculation. It gives no gap for the full four-dimensional transfer operator. The argument uses the preceding [two-slice estimates](papers/face-alignment.pdf). Sections 35–39 distinguish the analytic coefficients, finite update effects and simulation results.

[**Estimating an adjoint Wilson link from two neighboring spatial slices**](papers/face-alignment.pdf) · [TeX](papers/face-alignment.tex) · [Lean](formal/FaceAlignment.lean) · [Coefficients](tests/adjoint_constants.py) · [Momentum sums](tests/face_modes.py) · [Two copies](tests/replica_modes.py) · [SU(2) simulation](numerics/align.py)

We propose a spatial estimate of a hidden temporal link modulo the center, a central limit theorem for local quadratic observables and a two-copy face covariance calculation. For SU(2), the principal rotation angle times the square root of the number of sites has a proposed limiting mean of 5.77994 radians in the specified joint limit. A central sign remains invisible.

The large-volume runs had substantial sensitivity to starting conditions. Section 27 reports a continuation of the same chains with all starts retained. The estimates refer to an equilibrium Wilson measure. The finite chains provide diagnostics only.

[**A smaller error in the perimeter law for four-dimensional Wilson rectangles**](papers/tube-centers.pdf) · [TeX](papers/tube-centers.tex) · [Lean](formal/TubeCenters.lean) · [Contact identity](tests/contact_pairs.py) · [Path geometry](tests/tube_geometry.py) · [One-link heat](tests/link_heat.py)

For a coordinate rectangle with $1\le s\le t\le D/8$ we propose an absolute error of order $\sqrt t/\beta+t/\beta^{3/2}+st/\beta^{5/2}$ in the perimeter and Coulomb formula on page one. This gives a vanishing error for squares of side $o(\beta^{5/4})$. Two estimates concern a single link conditioned on a transverse cube and products of the resulting centers. Sections 24–26 also treat long lines.

The proof uses the earlier [perimeter](papers/perimeter.pdf), [stack](papers/stacks.pdf), [static charge](papers/static.pdf), [force](papers/coulomb.pdf), [column](papers/columns.pdf) and [grid](papers/grid-law.pdf) drafts. It gives no nonzero lower bound on the string tension or the mass gap.

[**Entry of magnetic flux in a symmetric multicomponent condensate**](papers/flux-entry.pdf) · [TeX](papers/flux-entry.tex) · [Lean](formal/FluxEntry.lean) · [Rational comparison](tests/branch_variance.py) · [Curvature trial](tests/projective_trial.py) · [Elliptic equation](tests/flux_entry.py)

At any fixed finite number of components $k\ge2$ we propose a lower critical field and a linear induction law for the planar model on page one. Its slope involves an infimum of curvature variance over translation-invariant laws of projective maps. We give a one-sided estimate on the cubic correction to the energy and bounds $0.0401<V_2<0.214586020080265$ for the two-component variance.

These main arguments do not use the external Fourier certificate hypotheses. The model assumes a common abelian gauge field, equal kinetic coefficients and an exactly symmetric potential. No microscopic fit or transition temperature for a material is asserted.

[**From imposed flux to a variable magnetic field in the large-component limit**](papers/flux-crossover.pdf) · [TeX](papers/flux-crossover.tex) · [Lean](formal/FluxCrossover.lean) · [Gaussian implication](formal/flux/MagneticShell.lean) · [Rational checks](tests/flux_oscillator.py) · [Field trial](tests/flux_cell.py)

A finite expansion of a magnetic inverse gives a proposed large-component formula for the minimum of a planar Ginzburg–Landau model. The estimate is uniform in two stiffness parameters. It includes prescribed flux, flexible induction and a bound on the variation of curvature for holomorphic projective maps. The sharp formula uses two external Fourier hypotheses. The paper gives a separate exponential bracket using a finite certificate.

The optional Lean development imports an external Gaussian proof and checks the resulting comparison for positive measures satisfying the stated Fourier identity. It does not formalize the magnetic overlap argument or the full asymptotic.

[**Magnetic response of a multicomponent Ginzburg–Landau condensate**](papers/gl-response.pdf) · [TeX](papers/gl-response.tex) · [Lean](formal/GLResponse.lean) · [Coefficients](tests/gl_coefficients.py) · [Field and energy](tests/gl_trial.py)

In two dimensions let both the order parameter and the magnetic field vary. We propose a bulk energy estimate near the linear instability of the normal state, for either fixed or free mean induction. The error is relative to the cost of a finite component count. We also estimate the variance of the magnetic field and its correlation with total condensate density on minimizing sequences.

The formula uses the variational Abrikosov ratio $\Gamma_k$. Its conditional identification with the triangular value uses [the preceding comparison](papers/magnetic-rank.pdf). The bounds in terms of $\Gamma_k$ and the finite trial calculations are separate from that identification. This continuum model does not specify a material or a transition temperature.

[**Unit-length spin fields in a magnetic flux and the cost of a finite component count**](papers/magnetic-rank.pdf) · [TeX](papers/magnetic-rank.tex) · [Lean](formal/LandauRank.lean) · [Rational lower bounds](tests/rank_minorant.py) · [Interval upper bound](tests/triangular_spin.py)

For constant abelian flux on an open square, optimizing over SU(2) vertex frames gives a unit spin in two complex components. In the weak-flux limit on large squares we obtain the proposed coefficient bounds $1.00243<e_2<1.013641$. The analytic argument uses rational sign certificates for the lower bound and an interval calculation on a triangular cell for the upper bound. It concerns a prescribed connection in two dimensions.

With $k$ components we give exponential bounds requiring no sharp external certificate. Under the two Fourier inputs stated in Section 4 we obtain a sharp vector Abrikosov comparison and a response formula for $e_k-1$ with exponentially small relative error at large $k$. The explicit values of that response at small $k$ carry no such error guarantee.

[**A sign change in the first correction to conditional Wilson link fluctuations**](papers/tube-response.pdf) · [TeX](papers/tube-response.tex) · [Lean](formal/TubeResponse.lean) · [Intervals](tests/tube_trace.py) · [Sampling](numerics/tube_replica.py)

Freeze all links except a spatial cube of parallel links in one time step. For compact connected matrix groups we propose a formula for the first correction to the scaled conditional variance of the center link. Its large-radius term is negative for nonabelian groups and vanishes for tori, whose correction stays positive. In the defining SU(2) case the first negative coefficient is at radius 10 for one link and 17 for attenuation along a line. These statements use a [local Maxwell estimate](papers/perimeter.pdf) and address a short-distance fluctuation.

The correction is a thermodynamic weak-coupling coefficient at each fixed radius. The interval calculation checks the finite formulas, while the Wilson simulations measure small cubes at finite coupling and volume.

[**A plaquette approximation and a sharp test for sparse Wilson observations**](papers/grid-information.pdf) · [TeX](papers/grid-information.tex) · [Lean](formal/GridInformation.lean) · [Gauge average](tests/gauge_density.py) · [First surfaces](tests/cube_support.py)

Observe the straight transports on an open four-dimensional grid of spacing $r$ inside the periodic lattice. We propose a relative entropy comparison to a small plaquette perturbation of independent Haar measure, uniform in the grid size. For SU(2) the comparison law is Wilson at parameter $4\exp(-6g(0)r/\beta)$. This description is specific to the retained straight products.

With $n$ observed squares and $\log n=o(\beta^{1/8})$, the proposed total variation profile for SU(2) is $2\Phi(\exp(-x/2))-1$, where $x=12g(0)r/\beta-\log n$. The [quantitative perimeter](papers/grid-law.pdf) estimate is essential. The GPU experiment tests a reference statistic on independent Haar grids. It does not simulate the original fine grid.

[**Joint holonomies on a Wilson grid and the leading perimeter coefficient**](papers/grid-law.pdf) · [TeX](papers/grid-law.tex) · [Lean](formal/GridHeat.lean) · [Shared edges](tests/grid_heat.py)

We propose a joint approximation for a fixed number of coordinate segments in four dimensions. The edge matrices are heat increments with correlated inputs on nearby parallel edges, together with independent vertex gauges. The theorem includes intersecting polygons and requires each grid span to fit within one eighth of the shortest period. For lengths at least a fixed positive multiple of $\beta$ the paper gives a uniform density comparison.

For a rectangle with short side $x\to\infty$, $x=o(\beta^{3/2})$, the proposed leading negative log expectation is $c_\rho g(0)(s+t)/\beta$. Additive accuracy on thin strips requires a separate Coulomb term. The proof uses the preceding Wilson estimates, including the [conditional diffusion](papers/columns.pdf) argument. This is a lattice weak-coupling statement.

[**A conditional diffusion limit for Wilson lines and a threshold for continuous paths**](papers/columns.pdf) · [TeX](papers/columns.tex) · [Lean](formal/ColumnProcess.lean) · [Time reversal](tests/antisymmetric_links.py) · [Two rates](tests/column_rates.py)

Consider several time lines with straight coordinate connectors to a common root in four-dimensional periodic Wilson theory. Observe $\lfloor\beta t\rfloor$ time steps. We propose a conditional approximation by relative group Brownian motions with spatial covariance given by the cubic lattice Green function. For maximum spatial reach $d=o(\beta)$ the approximation holds at any fixed number of times. The proposed condition for tightness of the entire interpolated path is $d\log\beta=o(\beta)$, with the volume and group assumptions in the paper.

The proof uses the [perimeter](papers/perimeter.pdf) and [transfer concentration](papers/stacks.pdf) estimates. In an SU(2) sampling diagnostic a small total clover charge initially concealed opposite local contributions. Sections 32–37 retain separate chain groups and a later window of the same runs.

[**A Coulomb force limit from the four-dimensional Wilson measure**](papers/coulomb.pdf) · [TeX](papers/coulomb.tex) · [Lean](formal/CoulombForce.lean) · [Overlaps](tests/coulomb_paths.py) · [Axis corrections](tests/coulomb_axis.py)

Let $V(s)$ be the long-time rate of a rectangular Wilson loop in a periodic infinite-volume limit. For $1\ll s\ll\sqrt\beta$ the proposed result is

$$
\beta s^2\big(V(s+1)-V(s)\big)\longrightarrow c_\rho/(4\pi).
$$

The Casimir uses the normalized real matrix metric. For SU(2) in the fundamental representation it is 3. The calculation retains the interaction in a two-source conditional estimate and in a trial state with intersecting paths. There is a version with finite time and volume errors. The earlier [path](papers/static.pdf), [concentration](papers/stacks.pdf) and [perimeter](papers/perimeter.pdf) arguments are dependencies. The Wilson result concerns short physical distances along an exponentially fine lattice trajectory.

[**Static charge energies and an upper bound on the Wilson area coefficient**](papers/static.pdf) · [TeX](papers/static.tex) · [Lean](formal/StaticSlope.lean) · [Exit flux](tests/exit_flux.py) · [Split rays](tests/ray_current.py)

For the four-dimensional periodic Wilson law at large $\beta$ with even periods at least $\beta$, we propose

$$
-\log W_\rho(s,t)\le C_\rho\left((s+t)/\beta+st/\beta^{5/2}\right).
$$

This would bound the lattice area coefficient by $C_\rho/\beta^{5/2}$ in every periodic limit. The proof estimates two separated charges from both sides. Their leading self energy cancels in a difference of potentials. The proof relies on the [joint fluctuation](papers/stacks.pdf) and [perimeter](papers/perimeter.pdf) estimates. It allows positive tension and gives no lower bound on the vacuum mass gap.

[**Simultaneous fluctuations of parallel rectangles in Wilson lattice theory**](papers/stacks.pdf) · [TeX](papers/stacks.tex) · [Lean](formal/StackTilt.lean) · [Tilt and turns](tests/stack_tilt.py)

For $m$ parallel translates of a rectangle with sides $s\ge t$, we propose a joint exponential moment for the sum of squared matrix defects at scale $s\exp(C\sqrt{\log(2t)})/\beta$ per copy. This bound allows neighboring planes. It requires $s\max(4,\log(2\beta))$ no larger than the shortest period. The proof uses ratios of positive polynomials in a periodic transfer and an average of lines with randomized turns. It also controls a spatial derivative of averaged adjoint transports uniformly in the path radius in the stated regime.

[**Logarithmic corrections and the law of a full-period loop in SU(2) lattice theory**](papers/torons.pdf) · [TeX](papers/torons.tex) · [Lean](formal/ToronMoments.lean) · [Finite parts](tests/toron_coefficients.py)

On a fixed periodic $L^4$ box, let $Y$ be $\beta$ times the trace loss of the commutator of two winding lines. The proposed limiting law as $\beta$ grows is the product of independent uniform $[0,1]$ and unit exponential variables. We derive the inverse logarithmic correction for its Laplace transform, the shift of that logarithm and the corresponding mean correction for rectangular loops. The first correction to the mean of $Y$ grows linearly with $L$.

The marginal character of SU(2) zero modes has been studied in earlier work. Here the finite parts are evaluated from the four-dimensional Wilson integral. The companion code includes a collective plane rotation to test sensitivity to initialization. No uniformity of the expansion in $L$ or mass-gap result is claimed.

[**A perimeter bound and a local Maxwell limit for four-dimensional Wilson loops**](papers/perimeter.pdf) · [TeX](papers/perimeter.tex) · [Lean](formal/RectangleForce.lean) · [Green kernel](tests/wilson_green.py)

For compact matrix groups on periodic four-dimensional lattices we propose $1-W(l,t)\le C(l+t)/\beta$ for a rectangular Wilson loop. The shorter side must be no greater than the shortest period. The proof uses a local Gaussian comparison, then four enlargements using averages of displaced open lines. In a periodic infinite-volume limit the upper bound on the area coefficient is $C/\beta^2$. It does not exclude confinement.

Sections 30–31 include direct SU(2) sampling diagnostics. Large loops showed start dependence even after a longer run. No pooled equilibrium inference or validation of the theorem is based on those data.

[**The electric-flux exponent and sector ratios in a periodic Wilson box**](papers/electric.pdf) · [TeX](papers/electric.tex) · [Lean](formal/ElectricPath.lean) · [Action integrals](tests/electric_action.py) · [Center process](tests/electric_chain.py)

For a fixed periodic spatial lattice and isotropic SU(N) Wilson transfer, the proposed result gives the limit of $-\beta^{-1/2}\log E_k$ for every nontrivial electric ground energy. It also bounds the error in $E_k/E_{(1,0,0)}$ relative to $\sum_i\sin^2(\pi k_i/N)/\sin^2(\pi/N)$ by an exponentially small quantity. On the corresponding time scale the winding holonomies have a finite-state random walk limit.

The proof uses the [fixed-size reduction](papers/periodic.pdf). The leading dependence is a known semiclassical prediction. We give estimates on the regulated transfer and a separate calculation of the coefficient. In the convention $\beta=4/g_0^2$ the SU(2) coefficient decreases strictly with spatial size and tends to $12.46372455483056\ldots$ after taking the weak-coupling exponent first. No exchange of limits is claimed.

[**The low spectrum of a periodic Wilson lattice at fixed spatial size**](papers/periodic.pdf) · [TeX](papers/periodic.tex) · [Lean](formal/SlowModes.lean) · [Quotient metric](tests/periodic_curl.py) · [Correction](tests/periodic_coefficient.py)

For the exact isotropic transfer of a compact connected semisimple matrix group on a fixed periodic $L^3$ section, put $\varepsilon=\beta^{-1/3}/L$. We propose an error bound $C_L(\varepsilon e_j)^2$ for the approximation of the energy in each electric sector by $\varepsilon(e_j-e_0)$. Here $e_j$ are the invariant levels of the constant-mode matrix Hamiltonian, and the estimate applies throughout a low band. For fixed indices the paper gives an asymptotic expansion to all orders, the first correction and two-sided exponential bounds for nontrivial electric ground energies.

The expansion and tunneling mechanism have a long history. The aim here is to justify error bounds at fixed regulator. The proof gives no uniform estimate as the spatial period increases. The coefficient of the first quadratic correction has opposite signs at period two and at every larger period. Its limit reproduces the corresponding one-loop value for SU(2).

[**Local neutral excitations at weak coupling in Wilson lattice gauge theory**](papers/neutral.pdf) · [TeX](papers/neutral.tex) · [Lean](formal/NeutralCost.lean) · [Observable](tests/neutral_transport.py)

For a fixed positive-dimensional compact matrix group with Wilson weight $\exp(\beta\,\mathrm{Re}\,\mathrm{Tr}(U_p)/N)$, we propose a volume-uniform upper bound $C_G\log(\beta)/\sqrt{\beta}$ on the first excited energy in the vacuum's center sector for large $\beta$ and sufficiently large even spatial periods. The bounded trial observable is supported on a contractible box. We also give neutral state counts, a lower bound on the normalized thermal trace, and a statement on the positive-energy part of a local spectral measure in infinite-volume limits.

These energies are in lattice units. The proof is offered for independent review and yields no positive lower bound on the continuum gap. The accompanying computations test specific identities and the evaluation of the observable.

[**Spatial rank at logarithmic time and a relativistic mass gap**](papers/log-rank.pdf) · [TeX](papers/log-rank.tex) · [Lean](formal/RankPressure.lean)

At spatial spacing $\pi L$ and time $L\log n$, the paper proposes an exact rank law for a positive Toeplitz matrix of unselected Wilson correlations. For the full family of words the fraction of eigenvalues above $1/n$ tends to $\sqrt{\max(0,1-L^2m^2)}$, where $m$ is the infimum of the phase gaps. A common positive gap is equivalent to a limiting value strictly below $1/2$ for $\log\det(I+nB_n)/(n\log n)$. We also obtain a one-sided prediction criterion using $O(\log n)$ spatial lags. The strict bound is open.

A warning for numerical applications follows from the canonical energy density of a massless free scalar. With the normalization in Section 15 the first eigenvalue above the raw threshold appears at matrix size 322,549,705,891. The proof uses Fourier bounds and rational enclosures. The smaller test threshold is diagnostic only.

[**A sharp sampling threshold for the Wilson stress trace**](papers/checkerboard.pdf) · [TeX](papers/checkerboard.tex) · [Lean](formal/ThetaOrder.lean)

At time separations $10t,11t,12t$ the vacuum-cancelling difference matrix in the [finite-loss gap test](papers/finite-loss.pdf) changes sign at a critical spatial spacing $a_c(t)t$. We obtain a uniform short-time limit $5.100855406611406<a_*<5.100855406611407$ in every reconstructed phase and the mixture. The sharp test is an alternating lattice sum. We derive the $1/(n+1)^2$ correction in a cube of side $n$ and the onset of a nonzero fraction of negative modes. These are spatial sampling results. They do not give a physical mass.

[**How many exceptions can a relativistic gap test tolerate?**](papers/finite-loss.pdf) · [TeX](papers/finite-loss.tex) · [Lean](formal/bridge/WilsonCriterion.lean)

Write $G_z(t)=\langle z,\exp(-tH)z\rangle$. A relativistic gap of at least $(\log 4)/t$ is equivalent to $G_z(t)-G_z(2t)\le (3/16)G_z(0)$ on the full field domain. The same conclusion holds if a single finite-dimensional quadratic correction is allowed. At short times the centered stress trace of the Wilson construction violates the uncorrected bound, uniformly in all phases and in the unselected mixture. Its normalized difference tends to $0.23393934\ldots$.

The [full Lean check](#check-the-spectral-and-wilson-theorems) connects these statements and an all-orders fixed-grid estimate to one witness from the pinned existence proof. The analytic part of the manuscript explains the point-vector interpretation. Among separated spatial translates of one filtered observation, a failure of the proposed gap in any phase forces a positive fraction of eigenvalues above a fixed threshold. The proof of this spatial statement is in Sections 9–16. No positive gap for the Wilson theory is asserted.

[**Eight low states on an anisotropic SU(2) Wilson lattice**](papers/anisotropic.pdf) · [TeX](papers/anisotropic.tex)

We study the three spatial center cuts of a periodic $L^3$ section, with $L$ even. Let the temporal coupling be $K\ge1.011$ and the spatial coupling be $\kappa$. If $\kappa/(L^2(1+\log L)^3)\to\infty$, all eight sector energies tend to zero in lattice units. The proposed argument also controls the static potential and finite-time sector weights. At fixed $K\ge0.9771$ and faster spatial growth, it bounds the lightest odd energy and a static pair energy by $(9/2)\log L+O(1)$. Section 26 includes an elementary bound when $K/L\to\infty$, including some isotropic boxes. These are nonlocal states detected by winding lines. The estimates do not settle the neutral or continuum gap.

[**Two rotation tests for magnetic order and spin stiffness**](papers/spin-response.pdf) · [TeX](papers/spin-response.tex)

For classical spins on even tori with nearest-neighbor weight $\exp(K s_x\cdot s_y)$ we propose a bound on each nonzero Fourier mode using the correlation of an isolated bond. Two coupled rotations give stronger order and stiffness bounds in 12 cases. The three-dimensional sufficient couplings include $0.4758$ for XY spins, $0.7255$ for Heisenberg spins and $0.9771$ for unit quaternions. A separate charge-shift argument gives a finite-size lower bound on the dimensionless helicity modulus. These thresholds are sufficient conditions. The argument does not identify a microscopic superconducting transition.

[**Electric flux in compact U(1) and the correlation length of the XY model**](papers/xy-transfer.pdf) · [TeX](papers/xy-transfer.tex)

Fix the temporal Wilson coupling $K$ and vary the spatial coupling $\kappa$. We propose that the best simultaneous area coefficient in free volume equals the axial inverse correlation length of the three-dimensional XY model. On cubic spatial tori the energy of a winding per unit length tends to that same number for **any** $\kappa_L\to\infty$. The statement includes the thermal sector weights at arbitrary time lengths. The analytic identities in Sections 1–14 are separate from the computer-assisted estimate of at least $\log(2001/2000)$ through $K=7/16$. The walk calculation also gives a simple cubic connective constant bound of $4.7267$. The compact Abelian result concerns charged sectors at fixed lattice spacing.

[**Open paths and winding loops in an SU(2) transfer**](papers/wires.pdf) · [TeX](papers/wires.tex)

Marking a path between two static colors, or a closed strand with odd winding, leaves an ordinary transfer with reduced temporal couplings. Positive operator comparison and a walk estimate yield a fundamental area law and an odd-flux energy bound for $0<\beta\le0.841$ at fixed spacing. Proposed area exponents include $\log(15/8)$ through $\beta=3/4$, $\log(73/50)$ through $4/5$ and $\log(103/100)$ through $0.841$. The result holds along any periodic limit. Section 14 gives a two-point estimate for the three-dimensional classical O(4) model. This argument does not extend the neutral gap to $0.841$.

[**Wilson measures with arbitrary exterior links**](papers/fixed-exterior.pdf) · [TeX](papers/fixed-exterior.tex)

In four dimensions we propose a heatbath gap of at least $1/100$ in boxes with arbitrary frozen exterior links and uniqueness of the infinite-volume Gibbs law. The coefficient ranges are $0\le b_p\le1/2$ for SU(2) and $0\le b_p\le6/5$ for SU(3), in the normalized-trace convention. At constant strength on spatial tori of minimum side 12, a pointwise slab estimate gives a full transfer gap of at least $2\log(13/8)$ and $\log(\operatorname{Tr} T^s/\lambda_1^s)\le2200 A (8/13)^{2s}$ for $s\ge12$ and section volume $A$. Sections 15–16 also derive an area bound using only this last trace estimate. The separate one-layer argument below gives a stronger area constant for these two models.

[**Static and winding energies from one temporal layer**](papers/one-layer.pdf) · [TeX](papers/one-layer.tex)

Conditioning on all spatial links reduces a confinement estimate to a single spin layer. In four dimensions a two-spin maximal correlation bound $c<1/6$ gives an area exponent $\operatorname{arcosh}(1/(2c)-2)$ for every loop representation with nontrivial central character. The same rate bounds the energy per length of an electric winding and the decay of the total charged trace fraction. This improves the earlier fixed-spacing area estimates to $\operatorname{arcosh}(2)$ for SU(3) through $\beta=6/5$ and $\operatorname{arcosh}(986/507)$ for SU(2) through $\beta=64/125$. Section 11 supplies a separate analytic estimate for all SU(N). The charged-sector bounds alone do not exclude low neutral states.

[**A two-link bound and an area law for SU(3) Wilson theory**](papers/su3-angle.pdf) · [TeX](papers/su3-angle.tex)

In four dimensions at fixed lattice spacing, with plaquette weight $\exp(\beta\operatorname{Re}\operatorname{Tr} U_p/3)$ and $0<\beta\le6/5$, the proposed transfer gap is at least $2\log(33/25)$ on spatial tori of minimum side ten. The corresponding fundamental string tension in the periodic limit is at least $61/52900$. The link heatbath gap bound of $3/50$ also allows nonconstant couplings in $[0,6/5]$. The argument reduces maximal correlation to single-link operators by a continuous choice of two shifts. It combines a finite interval certificate with the gauge cuts and the center-sector argument below.

[**From low thermal rank to an area law in pure Wilson theory**](papers/center-area.pdf) · [TeX](papers/center-area.tex)

For four-dimensional pure Wilson theory, success of the six-shape criterion would also give a Wilson area law in the periodic limit. The proposed result covers up to five allowed low states for the SU(2) fundamental loop and eight for SU(3). A second bound gives an area coefficient of at least $1/(280000 L^2)$ under the one-torus information test. The key steps use positivity of a partial Fourier transform of the center twists and one-sided Hermite interpolation. Sections 15–18 discuss a limit of electric flux energies for arbitrary fixed finite rank. The weak-coupling thermal hypotheses and continuum loop renormalization remain open.

[**Six tori and a bound on the number of vacuum phases**](papers/six-tori.pdf) · [TeX](papers/six-tori.tex)

For isotropic positive transfers in four dimensions a test of six partition functions can certify a gap above at most $k$ low states. The maximum measured length is $3L$ for every $k$. The proof uses an affine interpolation and a rounding argument before the exterior-power test. Under the stated limit and phase hypotheses, success at bounded physical size gives at most $k$ observable phases and a common positive gap. At rank two the curvature tolerance is about $1.65\times10^{-21}$. The required estimate at weak coupling is open. In a two-dimensional Ising check the largest measured length is 90.

[**A logarithmic-time test for a gap in a relativistic limit**](papers/log-time.pdf) · [TeX](papers/log-time.tex)

On a spatial cube of physical period $P$, compare two ordinary partition functions using $R_s=\mathcal Z(s)^2/\mathcal Z(2s)$. With the stated transfer, moment and reconstruction hypotheses, even polynomial growth of $R_s$ at $s=\lceil c\log P\rceil$ suffices for a common gap of at least $3/c$. The argument gives a quantitative lower bound on the count of low states if that gap fails. A massive scalar comparison attains the coefficient three. A [Lean corollary](formal/bridge/AllSeparated.lean) derives the required fixed-grid moment bound for arbitrary orders from named inputs of a Wilson construction. The thermal upper bound at weak coupling is open.

[**A loop bound for four-dimensional SU(2) Wilson theory**](papers/loop-frame.pdf) · [TeX](papers/loop-frame.tex)

For the pure isotropic Wilson action with weight $\exp(\beta\operatorname{Re}\operatorname{Tr}(U_p)/2)$ and $0<\beta\le3/4$, the proposed strong-coupling estimates are a transfer gap of at least $0.15$ on every rectangular spatial torus of minimum side six and a fundamental string tension of at least $0.003$ in the periodic infinite-volume limit. The calculation uses a $4^3$ spatial section, Haar pairings, a bound by closed walks and the propagation lemmas from the next note. It keeps the lattice spacing fixed. The bounds use no Monte Carlo inputs.

[**An information test on one Wilson torus**](papers/one-box.pdf) · [TeX](papers/one-box.tex)

In isotropic four-dimensional Wilson theory, an upper bound of 0.029 nats on the mutual information of opposite time slices of a single $L\times(2L)^3$ torus at even $L\ge256$ would give a transfer gap of at least $0.01/L$ on every spatial section with sides at least $2L$. The draft gives separate criteria for smaller boxes. For SU(2) it expresses the information through a heat integral of local force predictions, with an explicit bound on the tail. Control of the integral on the refining weak-coupling trajectory is open. Pages 14–17 describe separate, exploratory measurements of the rectangular partition ratio.

[**Exterior powers and gaps above a finite band**](papers/exterior.pdf) · [TeX](papers/exterior.tex)

For a positive trace family on rectangular tori, a finite set of partition functions can certify a gap above at most $k$ exceptional states without identifying a symmetry relating those states. The draft also gives an integer limit for the bulk-normalized partition function, an aspect-ratio growth alternative and a conditional implication for relativistic limits. A check in the ordered Ising model resolves the change of a sufficient test between lengths 112 and 113. The required input for the refining Wilson trajectory remains open.

[**A transfer gap with residual entropy**](papers/entropy.pdf) · [TeX](papers/entropy.tex)

We give a counterexample to the general implication asked about in Conjecture B of [research note 4, Section 5](https://rstation.ai/problems/yang_mills/papers/4), using its definition of a unique finite-section vacuum. A reflection-positive spin model with forbidden configurations has a uniform transfer gap but retains extensive slab entropy. We also give an equivalence under a sublinear pressure condition in every dimension. This counterexample does not apply to a strictly positive Wilson action.

[**A gap and static confinement for SU(2) rotors**](papers/rotor.pdf) · [TeX](papers/rotor.tex)

For the Kogut–Susskind Hamiltonian on three-dimensional spatial boxes or tori with continuous time, the proposed estimates are $2a\le\Delta_{\rm phys}\le 4a$ and $4al/7\le V_2(l)\le3al/4$ for $|b_p|/a\le1/6$ in the normalization on page 1. They include a spatial thermodynamic limit at fixed lattice spacing. The bounds through $1/8$ require only the second-order hand calculation. Pages 14–16 discuss spatial locality, the limit and shifted thermal traces.

[**One spatial translation as a test of a continuum gap**](papers/translations.pdf) · [TeX](papers/translations.tex)

The trace inequality relates translated local correlations to a partition function with shifted temporal gluing. It gives a conditional continuum criterion. A solvable anisotropic example rules out replacing a whole seam interpolation by its periodic endpoint. The isotropic simulations are exploratory measurements at finite lattice spacings.

[**Gauge cuts and the SU(2) Wilson measure**](papers/gauge-cuts.pdf) · [TeX](papers/gauge-cuts.tex)

The paper proposes volume-uniform heatbath and covariance bounds on four-dimensional rectangular tori of side lengths at least ten, with plaquette strengths up to 0.512 in the convention $w(U)=\operatorname{Re}\operatorname{Tr}(U)/2$. At constant coupling it gives a physical transfer gap of at least $2\log(31/30)$ in lattice units. It also gives a perturbed result up to 0.5. Page 13 identifies the unproved pressure matching needed for the continuum application. Page 14 gives a smaller range by an analytic proof without numerical certificates.

[**A sharp mass-gap test using the local energy density**](papers/energy-density.pdf) · [TeX](papers/energy-density.tex)

The proposed theorem compares the full positive energy threshold $\Delta$ with the threshold $M$ seen by a locally smeared energy density. Under the spectral, locality, domain and translation-generator hypotheses on page 1 it gives $\Delta\le M\le 2\Delta$. Pages 5–6 give the single-point Euclidean test and specify the input from the [Wilson reconstruction statements](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills). A uniform long-time estimate for that density is still needed.

Pages 7–9 give free-field examples with exactly matching finite stress data and different gaps. These examples illustrate an obstruction to inference from finite data in a general class of theories. They say nothing against the conjectured gap in pure Yang–Mills theory.

[**What finite energy-density data can say about a mass gap**](papers/finite-samples.pdf) · [TeX](papers/finite-samples.tex)

With the additional tensor covariance and conservation hypotheses of this paper, finitely many normalized time differences yield a sharp upper endpoint through generalized Gaussian quadrature. Attainability of all smaller gaps holds across a class allowing different field content and conserved improvements. This direction of the result does not apply within a specified microscopic gauge theory. The numerical examples use the free fields of the first note.

## Check time reversal and the longer SU(2) windows

```sh
python -I -B tests/arc_sign.py
python -I -B tests/arc_commutator.py
python -I -B tests/rectangle_average.py
python -I -B tests/arc_su2.py
python -I -B tests/projection_column.py
```

The CPU checks use NumPy and python-flint. They cover the finite trace identity, endpoint dependence in the polynomial commutator, signed sums of rectangles, temporal gauge in SU(2), the non-tangent insertion in SU(3) and a smooth partition. The Lean declarations address the indicated finite-dimensional steps.

```sh
python -I -B numerics/coarse_memory.py --check
python -I -B numerics/coarse_faces.py --repeat > repeat.json
python -I -B numerics/coarse_memory.py --long > long.json
python -I -B numerics/coarse_memory.py --second > second.json
python -I -B numerics/chill_summary.py repeat.json long.json second.json
```

These GPU runs require CuPy with CUDA, the earlier numerical sources and sufficient device memory. Use a shell that redirects stdout as UTF-8. The last script compares the first windows at all four lengths with the original repeat, recomputes standard errors from chain means, and checks the inequalities for the diagnostics at every cooling depth. The cooling sweeps never enter the sampling transitions. The finite examples address start dependence, and give no guarantee about equilibration. Different hardware and floating-point implementations may change trajectories.

## Check the finite-range comparison

```sh
python -I -B tests/finite_filter.py
python -I -B tests/visit_identity.py
python -I -B tests/frame_trace.py
python -I -B tests/curvature_derivative.py
python -I -B tests/maxwell_block.py
```

These use NumPy and python-flint. The tests cover exact Chebyshev polynomials, signed path visits, frame derivatives, three curvature tests and the free periodic covariance. The formal file checks seventeen auxiliary declarations. The probability estimates require separate mathematical review.

```sh
python -I -B numerics/coarse_faces.py --check
python -I -B numerics/coarse_faces.py --pilot
python -I -B numerics/coarse_faces.py --scan
python -I -B numerics/coarse_faces.py --repeat
```

The optional GPU check requires CuPy with CUDA and the other numerical sources in this repository. The first mode compares the CUDA implementation with complex matrices. The pilot is a short smoke test. The scan and repeat use 16 and 32 sites per side, respectively. The output gives second moments, fourth ratios, linear curl comparisons and separate starts. PASS means that calculation checks finished. The samples on the larger grid exhibit **initial-state dependence**, so the pooled moments cannot be relied on as equilibrium benchmarks.

## Check the field-dependent variation

```sh
python -I -B tests/ward_score.py
python -I -B tests/ward_face.py
python -I -B tests/ward_symbol.py
python -I -B tests/ward_moments.py
python -I -B tests/ward_paths.py
```

The first script compares rational Taylor coefficients of a one-link Haar integral. The second uses integer matrices for oriented plaquettes and a sign control. The third uses rational real blocks to compare the differentiated background with the face expression. The fourth checks a Brillouin-zone integral by a finite generating function and the existing interval enclosure of the Green function. The final script checks path couplings and a quaternion frame derivative. Dependencies include NumPy and python-flint. A negative integrand at individual momenta is compatible with the cancellation in the paper.

## Reproduce random reflection counts and fourth moments

```sh
python -I -B numerics/random_gap.py --m 12 --draws 5 --refresh
python -I -B numerics/random_gap.py --m 12 --cap 15 --draws 5
python -I -B tests/ising_gap.py
python -I -B tests/zero_gap.py
python -I -B tests/random_hermite.py
python -I -B tests/cauchy_cost.py
```

The first example samples an unbounded gap with endpoint heatbaths. The second uses the periodic sign sampler and reflections only. Pure reflections preserve the Gaussian radius and can fail completely for squared observables. The tests cover rational sign sums, residues and tail estimates, Hermite tensors, and an interval bound using python-flint. The floating-point sampler is a numerical implementation of the analytic law.

```sh
python -I -B numerics/random_layer.py --check
python -I -B numerics/random_layer.py --pilot
python -I -B numerics/random_layer.py --scan
python -I -B numerics/random_layer.py --repeat
```

These optional CuPy runs compare five treatments on the same exterior configurations. Only the shared-gap control reuses a random word between the two copies. The two deterministic schedules use separate heatbath draws. The output includes the first moment of squared length per component and the normalized fourth moment. The repeat uses independent seeds and a larger spatial volume.

## Reproduce the two-color schedules

```sh
python -I -B tests/refresh_plan.py --steps 16 --passes 2
python -I -B tests/refresh_plan.py
python -I -B tests/dyadic_gaussian.py
python -I -B tests/dyadic_bound.py
python -I -B tests/staple_reflection.py
```

The example spends 31 single-parity steps, with heatbaths at 1, 2, 4, 8, 16, 17, 19, 23 and 31. For general budgets the first heatbath is shared between successive passes. The tests use the Python standard library, NumPy, python-flint and SciPy. For the optional CUDA runs save the reference data by running the sine scan below, or use the saved sine scan from the screening check.

```sh
python -I -B numerics/sine_layer.py --scan > sine_scan.json
python -I -B numerics/dyadic_layer.py --pilot
python -I -B numerics/dyadic_layer.py --scan > dyadic_scan.json
python -I -B numerics/dyadic_layer.py --repeat > dyadic_repeat.json
python -I -B numerics/dyadic_summary.py dyadic_scan.json dyadic_repeat.json sine_scan.json
python -I -B numerics/dyadic_timing.py --bench
```

Use a UTF-8 shell for redirection. The fixed-schedule control reuses random streams from the screening calculation. Its summary is compared directly. The fresh repeat uses new seeds. The timing script measures one descendant with outer updates and measurement excluded. Timings vary with the local machine.

## Check the conditional screening calculation

```sh
python -I -B tests/mass_hessian.py
python -I -B tests/screen_green.py
python -I -B tests/sine_control.py
```

The first script multiplies noncommuting matrix polynomials with integer coefficients. The second uses python-flint and the existing Green function code. The third compares a two-color update formula against finite Dirichlet matrices. Optional CUDA checks use the SU(2) sampler and CuPy.

```sh
python -I -B numerics/sine_layer.py --check
python -I -B numerics/sine_layer.py --pilot
python -I -B numerics/sine_layer.py --scan > scan.json
python -I -B numerics/sine_layer.py --wide > wide.json
python -I -B numerics/sine_layer.py --repeat > repeat.json
python -I -B numerics/sine_report.py scan.json wide.json repeat.json
```

The full GPU runs may occupy the GPU for several minutes each. Each reports per-start chain means, standard errors and a comparison of observation windows. No tuning to the predicted variance is applied. The geometry of these small tori falls outside the volume separation assumed in the asymptotic result.

## Check the adjoint link and two-copy comparison

```sh
python -I -B tests/adjoint_constants.py
python -I -B tests/face_modes.py
python -I -B tests/replica_modes.py
```

The first requires python-flint and the existing Green function code. The next two use NumPy. The optional CUDA tests below use the quaternion and heatbath code in this repository and a compatible CuPy installation. The scripts write JSON to standard output. Use a UTF-8 console or binary redirection.

```sh
python -I -B numerics/align.py --check
python -I -B numerics/align.py --pilot
python -I -B numerics/align.py --scan > scan.json
python -I -B numerics/align.py --repeat > repeat.json
python -I -B numerics/align.py --audit > audit.json
python -I -B numerics/align.py --large > large.json
python -I -B numerics/align_windows.py --check
python -I -B numerics/align_windows.py --track > track.json
python -I -B numerics/align_summary.py scan.json repeat.json audit.json large.json track.json
```

The large runs and the continuation can take several minutes on a GPU. The continuation checks cooled copies without changing the underlying chain. The summary requires the first width-16 window to match exactly between the large run and its replay. Regenerate both in the same environment.

## Check the perimeter comparison

```sh
python -I -B tests/contact_pairs.py
python -I -B tests/tube_geometry.py
python -I -B tests/link_heat.py
```

The first test uses exact conditional means on a finite spin ring with rational quaternion products. Ignoring interactions with neighboring sites is a negative control. The second checks distances using integer intervals and exact close-encounter probabilities. The third uses python-flint for SU(2) at a flat exterior with one free link. The infinite-volume estimates in the paper require separate review.

## Check magnetic flux entry

Use Python 3.12, NumPy 2.5.5 and python-flint 0.9.0.

```sh
python -I -B tests/branch_variance.py
python -I -B tests/projective_trial.py
python -I -B tests/flux_entry.py
```

The first program verifies rational constants for the lower bound, including a tangent estimate for a disk multiplier. The second uses ball arithmetic to bound the variance of a particular triangular texture with a controlled Fourier tail and grid error. The third is a floating-point check of the nonlinear trial on two meshes. It does not minimize over textures.

## Check the crossover calculations

Use Python 3.12. The oscillator test uses standard-library fractions and the floating trial uses NumPy 2.5.5.

```sh
python -I -B tests/flux_oscillator.py
python -I -B tests/flux_cell.py
```

### Optional Gaussian comparison with external sources

The file [MagneticShell.lean](formal/flux/MagneticShell.lean) uses **Lean 4.34.1**. This is separate from the algebra checks below. Prepare an LF checkout of [openai/math at the specified revision](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) with the `lean/OAI/Analysis/Triangular` tree, and an LF checkout of [mathlib4 at this revision](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) with the matching Lake cache, including `Mathlib.olean`. The script needs Git, Lean on PATH and a new scratch directory. It reads the two source checkouts and writes to scratch. For example, from a parent directory containing the three repositories on Linux, with the pinned Lean version active, run

```sh
python3 -I -B yang-mills-spectral-tests/formal/flux/check.py math mathlib4 magnetic-build --jobs 2 --fresh
```

The checker verifies the upstream revision and the 227 source blobs required for the two Gaussian targets together. The bridge imports the energy target. The `--inspect` flag checks only the source graph. Omit `--fresh` to stop after compilation and inspection of the four axiom reports. The full command can take hours. Lean's own kernel replay is an additional check and uses the local toolchain. The external packing hypothesis requires separate treatment.

## Check the Ginzburg–Landau calculations

Use Python 3.12, NumPy 2.5.5 and python-flint 0.9.0. Keep [the rational signs](tests/rank_minorant.py) with the three scripts.

```sh
python -I -B tests/gl_coefficients.py
python -I -B tests/gl_trial.py
python -I -B tests/gl_coordinates.py
```

The coefficient and trial programs use ball arithmetic. The trial checks 24 energies by both the covariant gradient and the completed magnetic square. The coordinate examples are floating-point checks of curvature and phase conventions. None checks the full analytic theorem.

## Check the fixed-flux calculations

Use Python 3.12, NumPy 2.5.5 and python-flint 0.9.0. The first command checks three rational certificates. The second integrates a normalized trial with bounds on the omitted modes and grid error. The third computes independent magnetic-link differences and the fourth encloses the two explicit series.

```sh
python -I -B tests/rank_minorant.py
python -I -B tests/triangular_spin.py
python -I -B tests/landau_links.py
python -I -B tests/rank_response.py
```

The two external hypotheses are stated in full. For comparison see the pinned [Gaussian minorant](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Analysis/Triangular/GaussianMinorants.lean) and [packing](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Analysis/PlanarPacking/Main.lean) developments. Neither is required to run these checks.

## Check conditional variances

Use Python 3.12, NumPy 2.5.5, python-flint 0.9.0 and a Rust compiler on the path. The interval driver compiles [the integer contraction](tests/tube_trace.rs) in a temporary directory with overflow checks. The separate sine calculation needs SciPy 1.18.1 and roughly 5 GiB of available memory.

```sh
python -I -B tests/tube_green.py
python -I -B tests/tube_trace.py
python -I -B tests/tube_sine.py
```

The interval driver uses five high-precision Green integrals and a coordinate recursion. The table in Section 29 follows from the signs in Equation (38), checked before rounding. The test only requires three-dimensional Dirichlet inverses and scalar infinite-volume Green values.

With the optional CuPy setup described below, run the following at the repository root.

```sh
python -I -B numerics/tube_replica.py --check
python -I -B numerics/tube_replica.py --pilot
python -I -B numerics/tube_replica.py --series
python -I -B numerics/tube_replica.py --long
python -I -B numerics/tube_replica.py --repeat
```

The first command checks spatial frames, complex derivatives, gauge changes and frozen links. The series compares multiple starting fields and two conditional run lengths on one periodic lattice. The longer run is a separate experiment. The repeat uses fresh seeds on the settings singled out in Section 38. No finite run guarantees equilibrium or conditional independence.

## Check the sparse-grid calculation

```sh
python -I -B tests/gauge_density.py
python -I -B tests/cube_support.py
```

These two standard-library tests check the vertex integration over the permutation group on three letters, the first closed surfaces and the matrix-index factors. [GridInformation.lean](formal/GridInformation.lean) checks the finite entropy and oscillation arguments in part. For the optional reference experiment with the CuPy environment below, use

```sh
python -I -B numerics/haar_profile.py --check
python -I -B numerics/haar_profile.py --scan
```

The scan uses an approximation to the normalizer in the reference law. The finite-grid estimates include sampling error and can also differ from the limiting profile due to size and normalization.

## Check the grid calculations

```sh
python -I -B tests/grid_heat.py
```

The test uses the Wilson Green function code with `python-flint==0.9.0`. It also integrates quaternion words in rational arithmetic and checks bounds for a line of links with the exterior frozen. [GridHeat.lean](formal/GridHeat.lean) checks the product expansion and algebraic comparisons.

## Check conditional propagation and SU(2) moments

With Python 3.12, `numpy==2.5.5` and `python-flint==0.9.0`, run

```sh
python -I -B tests/antisymmetric_links.py
python -I -B tests/column_rates.py
```

The first command checks reversal and conditional drift exactly on a noncommuting finite example and includes a counterexample without spectral positivity. The second checks two invariant channels by integer matrices and encloses the limiting moments. [ColumnProcess.lean](formal/ColumnProcess.lean) checks ten algebraic and Hilbert space statements.

Optional GPU diagnostics use the CUDA packages listed below for periodic sampling. The two checks compare against independent complex matrix products and quantized fluxes. The last two commands repeat the longer ensembles with cooling diagnostics on copies and additional cycles. Allow time for these runs. Output is JSON and can differ between hardware or library versions.

```sh
python -I -B numerics/columns.py --check
python -I -B numerics/column_cooling.py --check
python -I -B numerics/columns.py --quick
python -I -B numerics/columns.py --series
python -I -B numerics/columns.py --long
python -I -B numerics/column_cooling.py --audit
python -I -B numerics/column_cooling.py --audit-long
```

## Check the Coulomb force calculations

```sh
python -I -B tests/coulomb_paths.py
python -I -B tests/coulomb_axis.py
```

The first command tests mixed profiles and signed derivatives with exact rational SU(2) inputs. The second uses `python-flint==0.9.0` to enclose differences of the lattice Green function and checks rational coefficients and tail estimates. [CoulombForce.lean](formal/CoulombForce.lean) includes the signed polarization identity and four tail comparisons.

## Check the two-source construction

With Python 3.12, `python-flint==0.9.0` and `numpy==2.5.5`, run from the repository root

```sh
python -I -B tests/exit_flux.py
python -I -B tests/ray_current.py
python -I -B tests/ray_current.py --large
```

The first program encloses the redistribution of exit flux using lattice Green functions and solid angles. The others compare split and unsplit transport by deterministic quadrature. The large option adds radii 10 and 16. [StaticSlope.lean](formal/StaticSlope.lean) checks finite sums and algebraic reductions.

## Check the polynomial tilt and the path construction

```sh
python -I -B tests/stack_tilt.py
```

The standard-library test checks Gaussian integrals by rational recurrence, trace inequalities for a projected quaternion-group link, squared edge counts and a coupled rounding distribution. [StackTilt.lean](formal/StackTilt.lean) proves finite kernel and scalar lemmas.

## Check the zero-mode calculation and the large-loop diagnostics

Use Python 3.12 with `numpy==2.5.5`. The first command uses only the standard library.

```sh
python -I -B tests/toron_moments.py
python -I -B tests/toron_hessian.py
python -I -B tests/toron_coefficients.py
python -I -B tests/toron_coefficients.py --large
```

The first command checks rational moments and partial fractions. The second compares the response directly with twisted site and face matrices. The third integrates over the singular flat measure, with a spherical finite part. The large option extends the sizes through 16. These integrals use floating-point quadrature. [ToronMoments.lean](formal/ToronMoments.lean) checks algebraic parts of the derivation.

With the optional CUDA environment from the next section, run

```sh
python -I -B numerics/plane_move.py --check
python -I -B numerics/plane_move.py --compare
python -I -B numerics/plane_move.py --long
python -I -B numerics/toron_sampling.py --check
python -I -B numerics/toron_sampling.py --series
python -I -B numerics/toron_sampling.py --fresh
```

The plane experiments compare local updates with additional rotations driven by unchanged transverse links. The full-period commutator runs use side 4. The output keeps identity, commuting and Haar starts separate. Use `--quick` with either program for a shorter control. Long simulations may take tens of minutes. Hardware and numerical libraries can affect the results.

## Check the perimeter estimate and its sampling diagnostics

Use Python 3.12, `python-flint==0.9.0` and `numpy==2.5.5` from the repository root.

```sh
python -I -B tests/wilson_green.py
python -I -B tests/loop_force.py
```

The first program encloses infinite-lattice Green functions and nine rectangular current energies. The second checks cochain identities on integer arrays and tests local frame calculations on deterministic matrix inputs. [RectangleForce.lean](formal/RectangleForce.lean) covers ten algebraic declarations.

Optional sampling requires an NVIDIA GPU and the CUDA packages below. Each command emits JSON on standard output. The two longer commands can take several minutes. The reported standard errors use separate chains within each initial state. Their dispersion does not include common initialization bias.

```sh
python -m pip install scipy==1.18.1 cupy-cuda12x==14.2.0 nvidia-cuda-runtime-cu12==12.9.79 nvidia-cuda-nvrtc-cu12==12.9.86
python -I -B numerics/periodic_loops.py --check
python -I -B numerics/periodic_loops.py --quick
python -I -B numerics/periodic_loops.py --scan
python -I -B numerics/periodic_loops.py --repeat
```

## Check the electric exponent and the center process

Use Python 3.12, `python-flint==0.9.0` and `numpy==2.5.5` from the repository root.

```sh
python -I -B tests/electric_action.py
python -I -B tests/electric_action.py --large
python -I -B tests/electric_chain.py
```

The first two commands enclose the limiting Bessel integral and the finite momentum integrals. The large option extends the finite table from period 9 through 12. The third program tests integer windings, the finite group generator through 512 states and a Schur complement on a separate block family. [ElectricPath.lean](formal/ElectricPath.lean) includes the winding lower bound for arbitrary integer lists. None of the finite programs computes a four-dimensional mass gap.

## Check the spectrum at fixed spatial size

Use Python 3.12 with `numpy==2.5.5` and `python-flint==0.9.0`. From the repository root run

```sh
python -I -B tests/periodic_coefficient.py
python -I -B tests/periodic_curl.py
```

The first command evaluates finite momentum sums in Arb, a rational majorant for all periods at least 16 and an infinite Bessel sum with tail bounds. The second is a floating-point diagnostic in real-space coordinates. It includes non-toral SO(3) holonomies, changes of local frame and a deliberately incorrect flat metric as a negative control. [SlowModes.lean](formal/SlowModes.lean) checks the block elimination algebra and selected estimates. These checks do not prove the full spectral expansion.

## Check the local neutral excitation estimates

Use Python 3.12 with `numpy==2.5.5` and `python-flint==0.9.0`. Run the commands from the repository root.

```sh
python -I -B tests/neutral_transport.py
python -I -B tests/neutral_transport.py --large
python -I -B tests/neutral_tilt.py
python -I -B tests/neutral_gaussian.py
```

The first two commands check ordered link products and the factorization into line projections for SU(2) and SU(3). The larger option goes through side 16 of the averaging cube. The tilt program recomputes axes after the change of variables, tests the inverse and compares the two signs against the action bound. The last script checks finite Gaussian inequalities with 16 coordinates using exact rational Taylor expansions and Arb enclosures. These examples are deterministic checks. They do not estimate Wilson ensemble averages. The [Lean file](formal/NeutralCost.lean) includes the normal ordering identity in a unital ring and finite inequalities used in the proof.

## Check the logarithmic-time rank laws and controls

Use Python 3.12. The first program uses the standard library. The other two require `python-flint==0.9.0`.

```sh
python -I -B tests/log_rank_bound.py
python -I -B tests/log_rank.py
python -I -B tests/log_rank_replay.py
python -I -B tests/log_rank.py --large
```

The first script checks rational bounds for the exact first detection. The second encloses the Fourier coefficients and checks every row of a triangular congruence by integer polynomial multiplication. The third uses a separate direct interval elimination for the first two sizes. The optional last command includes all six matrix sizes up to 2048 in Table 1. The field theory, prediction and limit arguments in the manuscript go beyond the selected Lean checks. No Wilson sampling is used for the numerical controls.

## Check the spatial threshold and the finite cubes

Use Python 3.12. The direct integer check uses only the standard library. The other two use `python-flint==0.9.0`. Run at the repository root.

```sh
python -I -B tests/checkerboard.py
python -I -B tests/checkerboard_direct.py
python -I -B tests/checkerboard_boxes.py
python -I -B tests/checkerboard_boxes.py --large
```

The first uses Arb and a tail estimate on the odd reciprocal lattice. The second groups 57,066,625 spatial points by squared radius and uses an alternating-series bound. The third checks signs for finite sections of the limiting profile up to side 256, with optional sides 512 and 1024. The last case has $1024^3$ indices and uses 2,400,328 radii in the trial-state computation. It never builds a dense matrix. The selected Lean inequalities cover finite product and single sign-change comparisons.

## Check the spatial path and transfer identities

```sh
python -I -B tests/spatial_paths.py
python -I -B tests/spatial_heat.py
```

Use Python 3.12 with the standard library. The first script checks the coupled rounding law, connector products and quaternion holonomies. The second checks real rotations, closed-walk traces and the scalar time inequality. They use deterministic algebraic examples. [SpatialModes.lean](formal/SpatialModes.lean) covers eleven finite statements. The asymptotic claims require the analytic arguments of the manuscript. Its lower threshold at $0.9771$ also uses the four-component case below.

## Check the spin order and stiffness bounds

Use Python 3.12 with its standard library.

```sh
python -I -B tests/spin_bounds.py
python -I -B tests/spin_replay.py
python -I -B tests/spin_triples.py
```

The first proves the Green integral ceilings by integer moments and checks the angular inequality by continued fractions, interval subdivision and a quadratic sign test. The second replays the original two rotation blocks with integer enclosures of the Bessel series. It uses a probability tail from degree 36. The third compares sphere contractions and checks the sign of three-spin terms at bounded degrees. The [Lean file](formal/SpinResponse.lean) covers 15 finite statements. Neither the numerical programs nor the analytic argument as a whole have been formalized.

## Check the XY current and compact U(1) estimates

Use Python 3.12 and Rust 1.95.0 with `rustc` on the path.

```sh
python -I -B tests/xy_tube.py
python -I -B tests/xy_detours.py
python -I -B tests/xy_walk.py
python -I -B tests/xy_walk.py --long --audit
```

The first checks two integer cycle bases and an exactly enumerable ladder. The second independently tests 992 detour placements against the proposed weights in the third. The default walk program covers $K\le0.437$ on fewer than 13 million states. The last command includes $7/16$ and the unweighted test. It reconstructs transitions for up to 229,530,080 states and compares short walk counts through length 18 with [A001412](https://oeis.org/A001412). Allow about 10 GiB of free RAM plus system overhead and several minutes. `--only 17` selects the two long cases. Omitting `--audit` retains the integer contraction test but omits the structural cross-check.

## Check SU(2) paths and winding loops

Use Python 3.12 with the standard library and `rustc` 1.95.0 on PATH.

```sh
python -I -B tests/wire_moments.py
python -I -B tests/wire_ratios.py
python -I -B tests/wires.py
python -I -B tests/wires.py --full --threads 3
```

The [moment test](tests/wire_moments.py) compares 12,699 coefficient identities, and the [ratio audit](tests/wire_ratios.py) checks 404 input entries by a longer series. The [runner](tests/wires.py) compiles one of two integer verifiers. The [prefix calculation](tests/wire_steps.rs) retains only recent positions that may still affect a short return. The [full alternative](tests/wire_full.rs) keeps every word, up to 362,797,056 per round. Allow about 4.2 GiB of available RAM and a few minutes for `--full`. Both should pass ten cases. Add `--case 9` to run only the last row. [Wire.lean](formal/Wire.lean) checks selected analytic and finite steps.

## Check boxes with fixed exterior links

Use Python 3.12 with the standard library. Run all three checks from the root of the checkout.

```sh
python -I -B tests/boundary_check.py
python -I -B tests/slab_check.py
python -I -B tests/boundary_replay.py
```

The first two programs read [box trees](tests/boundary_trees.json) and [slab trees](tests/slab_trees.json). The third uses the same data with an independent graph representation and a 120-term positive series with a remainder bound. It should report 1,283 trees, 19 classes and 30 box row patterns. [FixedExterior.lean](formal/FixedExterior.lean) checks algebraic lemmas. The conditional angular estimates use the SU(3) and SU(2) programs below.

## Check the one-layer formulas

```sh
python -I -B tests/one_layer.py
```

The [standard-library check](tests/one_layer.py) uses a quaternion group ring in two dimensions. It compares the projected kernel with the character formula, checks 960 two-site matrices and compares the ordered product with a direct enumeration of 262,144 configurations. It also calculates the three four-dimensional rates from the stated angular inputs. [OneLayer.lean](formal/OneLayer.lean) checks finite inequalities. For the angular certificates run the SU(3) programs below and the SU(2) gauge-cut checks.

## Check the SU(3) field bounds and rates

Use Python 3.12 and `rustc` 1.95.0 on PATH. The Python scripts use the standard library. The first command compiles Rust without third-party crates and checks the whole covering. Allow a few minutes on a recent four-core CPU with hardware fused multiply-add.

```sh
python -I -B tests/three_color.py --threads 4
python -I -B tests/su3_rates.py
```

The [runner](tests/three_color.py) creates a fresh table in temporary storage. [Direct Haar moments](tests/su3_tables.py) and an [independent Schur expansion](tests/su3_replay.py) check 2,373,480 coefficients. The [interval calculation](tests/su3_grid.rs) must finish with 13,756 covariance vertices, zero unresolved boxes and `PASS`. The review run accepted 5,106 boxes of width 1/2, 1,799 of width 1/4 and 45 of width 1/8. The runner requires ordinary IEEE binary64 operations as specified in Section 22. Pass `--baseline` to omit native CPU targeting.

The second command checks the scalar estimates and recalculates all tree weights from [the templates](tests/cut_templates.json). [ThreeColor.lean](formal/ThreeColor.lean) verifies selected analytic and arithmetic steps. No finite test here checks the weak-coupling extrapolation.

## Check the center and area estimates

Use Python 3.12 with only its standard library. Both commands should report `PASS`.

```sh
python -I -B tests/center_sectors.py
python -I -B tests/flux_scales.py
```

The first program checks twists on the quaternion and order-27 finite groups and two arrays saturating the counting step. It covers 64 and 729 twists respectively. The second checks the two scale recursions and 276 Hermite interpolation polynomials. The [Lean file](formal/CenterArea.lean) checks finite inequalities given their sign, weight and interpolation hypotheses. These checks do not estimate the thermal input at weak coupling.

## Check the six shapes

Use Python 3.12. The first program requires only the standard library. The second uses 384-bit Arb enclosures. Both should report `PASS`. The final two commands exercise the interval input reader with a successful two-dimensional example.

```sh
python -I -B tests/six_shapes.py
python -m pip install python-flint==0.9.0
python -I -B tests/six_models.py
python -I -B tests/six_models.py --ising-input > ising-input.json
python -I -B tests/six_shapes.py ising-input.json
```

The input is a UTF-8 JSON object with positive integer `rank` and `length`, integer `dimension` of at least two, and rigorous enclosures for log partition functions. Each enclosure is a pair of strings containing rational or decimal endpoints in increasing order. The list `corners` starts with all lengths equal to $L$, followed by the shapes with one through $d$ lengths equal to $3L$. The pair `center` is for the cube of side $2L$. A common bulk term may be subtracted. Optional `parameters` gives the integers $[r,m,b,h]$ of Section 1. The default examples use a finite search for ranks one to three, then the general parameter choice, which can be costly as rank grows.

`SUFFICIENT` is conditional on the trace hypotheses and certified inputs. `INCONCLUSIVE` makes no assertion against a gap. The Ising test is inconclusive at length 29 and sufficient at 30. The [Lean checks](formal/SixShapes.lean) include the cubic bound, error margins and the symmetric shift construction given the finite Hankel identities.

## Check the logarithmic-time test

The finite checks use Python 3.12. The first program uses the standard library. The second uses Arb at 166 bits. Both should give `PASS`.

```sh
python -I -B tests/folded.py
python -m pip install python-flint==0.9.0
python -I -B tests/cold_scalar.py
```

The first program checks 110,136 arrays, 2,040 window inequalities and two negative controls, plus displacements and reflected placements. The second gives 30 estimates for a massive Gaussian field and compares two convergent sums on nine cases. The local Lean checks include the finite real Gram inequality, the column estimates and a Jensen inequality with arbitrary remainder. See [the formal instructions](#check-selected-lean-lemmas) and the [optional Wilson build](#check-the-wilson-moment-implication).

## Check the four-dimensional loop estimate

Run with Python 3.12. The first three commands use only the standard library. The fourth program uses 288-bit Arb arithmetic, joins pairs of paths and sums the infinite walk series with a twisted determinant. The rational and interval programs implement the same analytical estimates. Each should give `PASS`.

```sh
python -I -B tests/loop_frame.py
python -I -B tests/haar_pairing.py
python -I -B tests/flux.py
python -m pip install python-flint==0.9.0
python -I -B tests/loop_replay.py
```

The first program fixes the first directed edge and should find 52,630 walks through length ten. The replay includes all six initial directions and should find 315,780. Both have 44 short classes. The third-power upper bound should be below 0.003322 in both implementations. The exact Haar test covers 168 integrals on small graphs. The flux script checks the eight changes of size on page 19 and the subsequent doubling margin. See [the Lean file](formal/LoopFrame.lean) for the finite inequalities it verifies. In particular the analytic projection, integration and transfer steps are open to independent review.

## Check the one-torus test

Use Python 3.12. The integer program checks the initial and terminal barriers and all rounded recurrence steps. The next two scripts use Arb for a separate numerical check and for an enclosure of the information in two dimensions. The last program tests both endpoint geometries, the mixed corners and the local fields. All four should report `PASS`.

```sh
python -I -B tests/one_box.py
python -m pip install python-flint==0.9.0 numpy==2.5.5
python -I -B tests/one_box_arb.py
python -I -B tests/slice_heat.py
python -I -B numerics/doubling_geometry.py
```

Optional simulations require the GPU packages under [shifted traces](#check-shifted-traces-and-the-numerical-protocol). Use empty output directories. Start with the exact layer controls. The same trajectory is used in each comparison of twelve and sixteen controls. The second layer batch uses distinct random keys. The simulation output has status `exploratory`, including when compared with an exact result.

```sh
python -I -B numerics/doubling.py layers layers_serial layers_thermal null --out output/ratios
python -I -B numerics/doubling.py pilot_12 pilot_15 pilot_18 pilot_22 w4_120 w4_130 w4_140 w4_130_serial w6_160 w6_180 w6_200 --out output/ratios
python -I -B numerics/control.py stack_plain stack_full test_plain test_full --out output/controls
python -I -B numerics/control.py iso4_120 iso4_130a iso4_130b iso4_140 iso6_160 iso6_180 iso6_190 iso6_200 --out output/controls
python -I -B numerics/control.py layer_all repeat_all --out output/controls
python -I -B numerics/summarize_controls.py output/controls layer repeat isotropic
```

The last three commands include 8 four-dimensional experiments and 320 two-dimensional controls. The reported error ratios compare estimates on the same held-out trajectories. They omit training and measurement costs.

## Check the finite-band test

Use Python 3.12. The first program uses standard-library rational arithmetic. The second uses 384-bit Arb enclosures and independently checks 32 small periodic spin matrices.

```sh
python -I -B tests/exterior.py
python -m pip install python-flint==0.9.0
python -I -B tests/ising.py
```

Both programs should give `PASS`. The Ising test at rank two should fail for widths 1,120 and 1,232 at base length 112, then pass at all eleven tested widths for both 113 and 128. The finite algebra in `formal/Exterior.lean` covers the order-two and order-three identities, the rank-two tail estimate, the largest-weight bound and the square comparison.

## Check the entropy example

Run `python -I -B tests/axes.py` with Python 3.12. The program uses only the standard library and should report `PASS` with 1,992,768 configurations and 12 slice checks. The Lean commands below include the transfer block and scalar inequalities.

## Check the Hamiltonian estimates

Use Python 3.12 and Rust 1.95.0 with no additional packages. The second implementation takes absolute values on every branch and rounds divisions upwards. The programs check the same upper table by different enumerations. They are expected to produce different intermediate sums. On Windows run `rotor_replay.exe`.

```sh
python -I -B tests/rotor.py
rustc --edition=2021 -O -C overflow-checks=yes tests/rotor_replay.rs -o rotor_replay
./rotor_replay
```

The Python result should give `PASS` and 28,487 collected fourth-order entries. The Rust result should give `PASS` and 12,762,592 fourth-order visits. The rational barriers conditional on the printed table can also be checked with the standalone command `lean formal/RotorBounds.lean` using Lean 4.32.0. The quaternion and rectangle identities use Mathlib as described below.

## Check the gauge-cut estimates

Use Python 3.12 from the repository root. The first two commands use exact arithmetic in the standard library. The third test uses Arb. The last two commands compile and run a separate interval calculation with Rust and no crates. Rust 1.95.0 was used. On Windows the executable is `angle_replay.exe`.

```sh
python -I -B tests/cut_check.py
python -I -B tests/pressure.py
python -m pip install python-flint==0.9.0
python -I -B tests/link_angle.py
rustc --edition=2021 -O -C overflow-checks=yes tests/angle_replay.rs -o angle_replay
./angle_replay
```

The compact [template table](tests/cut_templates.json) is an input to the verifier. The expected forced weight is `806880948203/500000000000`. The two angular checks must cover the full field interval. The expected accepted subinterval counts are 2,959 and 1,653 in Python, and 5,921 and 2,050 in Rust. The analytic reductions shared by the programs are on pages 5–8.

## Reproduce the finite examples

Run from the repository root with Python 3.12. The first check uses only the standard library. The second uses Arb in a separate implementation. Both must report `PASS`, for 3, 8 and 12 equal time samples. Their proof obligations are stated on page 9.

```sh
python -I -B tests/stress_rational.py
python -m pip install python-flint==0.9.0
python -I -B tests/stress_match.py
```

With the same python-flint installation, reproduce the ten quadrature rows and the direct sign checks on page 9 of the finite-samples note.

```sh
python -I -B tests/shell_bounds.py
python -I -B tests/shell_upper.py
python -I -B tests/shell_upper.py --help
```

The sign checker also accepts a JSON file. Supply `times` and `values` as equal-length lists of decimal strings, `lag` as 1 or 2, and `nodes` as the ordered list of a proposed lower bound and auxiliary masses. The tool reports `EXCLUDED` or `INCONCLUSIVE` for the proposed bound. It requires actual enclosures of the continuum correlator at positive times. An uncertain fit or a raw lattice measurement does not meet that hypothesis.

## Check shifted traces and the numerical protocol

The finite rational tests use the standard library. The character sum uses python-flint and the geometry checks use NumPy. No GPU is required for these three checks.

```sh
python -I -B tests/exact.py
python -m pip install python-flint==0.9.0 numpy==2.5.5
python -I -B numerics/stack_exact.py
python -I -B numerics/lattice.py
```

The optional simulations used an RTX 4090, Python 3.12, CuPy and CUDA 12 runtime libraries. Start with the small control before running a full table. The quoted errors are sampling diagnostics. Floating-point and sampling outcomes can vary across devices or software versions.

```sh
python -m pip install scipy==1.18.1 cupy-cuda12x==14.2.0 nvidia-cuda-runtime-cu12==12.9.79 nvidia-cuda-nvrtc-cu12==12.9.86
python -I -B numerics/device.py
python -I -B numerics/protocol.py stack_exchange
python -I -B numerics/protocol.py stack_direct stack_exchange stack_two stack_thermal early_wilson_23 cold_hot_pilot long_warmup seam_4 two_4 thermal_4 null_4 seam_6 --out output/runs
python -I -B numerics/endpoint.py
```

[The protocol](numerics/protocol.py) fixes the geometry, coupling, integration path, warmup, observation count and seeds for the table on page 9. Output files are never overwritten. The short pilot deliberately remains in the table because of its hot/cold discrepancy.

## Check selected Lean lemmas

[`DoubleCone.lean`](formal/DoubleCone.lean) verifies the segment placement and the covering of the closed ball on page 3 of the energy-density paper. [`GaugeWeights.lean`](formal/GaugeWeights.lean) verifies the pair algebra, diagonal comparison, cut summation, weighted summation, two scalar inequalities and two rational margins. The conditional laws, field theory, wave equation and limits are external to these checks. The following commands use Lean 4.32.0 with the indicated Mathlib revision. Use an installation of `elan` or an equivalent matching Lean toolchain. Run in a clean workspace, starting at the repository root.

```sh
git clone https://github.com/leanprover-community/mathlib4.git ../spectral-test-mathlib
git -C ../spectral-test-mathlib checkout 81a5d257c8e410db227a6665ed08f64fea08e997
cd ../spectral-test-mathlib
lake exe cache get Mathlib/Analysis/InnerProductSpace/Basic.lean Mathlib/Analysis/MeanInequalities.lean Mathlib/Analysis/MeanInequalitiesPow.lean Mathlib/Analysis/SpecialFunctions/Pow/Real.lean Mathlib/Analysis/Complex/Basic.lean Mathlib/Data/Real/Basic.lean Mathlib/Tactic/Linarith.lean Mathlib/Tactic/Ring.lean Mathlib/Tactic/Positivity.lean Mathlib/Tactic/NormNum.lean
lake exe cache get Mathlib/Analysis/SpecialFunctions/Exp.lean Mathlib/Tactic/FieldSimp.lean
lake env lean ../yang-mills-spectral-tests/formal/DoubleCone.lean
lake env lean ../yang-mills-spectral-tests/formal/GaugeWeights.lean
lake env lean ../yang-mills-spectral-tests/formal/ShiftEstimate.lean
lake env lean ../yang-mills-spectral-tests/formal/LoopRules.lean
lake env lean ../yang-mills-spectral-tests/formal/AxisBlocks.lean
lake env lean ../yang-mills-spectral-tests/formal/Exterior.lean
lake env lean ../yang-mills-spectral-tests/formal/OneBox.lean
lake env lean ../yang-mills-spectral-tests/formal/LoopFrame.lean
lake env lean ../yang-mills-spectral-tests/formal/ColdTrace.lean
lake env lean ../yang-mills-spectral-tests/formal/SixShapes.lean
lake env lean ../yang-mills-spectral-tests/formal/CenterArea.lean
lake env lean ../yang-mills-spectral-tests/formal/ThreeColor.lean
lake env lean ../yang-mills-spectral-tests/formal/OneLayer.lean
lake env lean ../yang-mills-spectral-tests/formal/FixedExterior.lean
lake env lean ../yang-mills-spectral-tests/formal/Wire.lean
lake env lean ../yang-mills-spectral-tests/formal/FluxXY.lean
lake env lean ../yang-mills-spectral-tests/formal/SpinResponse.lean
lake env lean ../yang-mills-spectral-tests/formal/SpatialModes.lean
lake exe cache get Mathlib/Algebra/Ring/GeomSum.lean Mathlib/MeasureTheory/Integral/Bochner/Basic.lean
lake env lean ../yang-mills-spectral-tests/formal/ThetaOrder.lean
lake exe cache get Mathlib/MeasureTheory/Integral/Bochner/Set.lean Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean Mathlib/Analysis/Real/Sqrt.lean
lake env lean ../yang-mills-spectral-tests/formal/RankPressure.lean
lake exe cache get Mathlib/Data/Nat/Choose/Basic.lean Mathlib/Data/Nat/Factorial/Basic.lean Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean
lake env lean ../yang-mills-spectral-tests/formal/NeutralCost.lean
lake env lean ../yang-mills-spectral-tests/formal/SlowModes.lean
lake env lean ../yang-mills-spectral-tests/formal/ElectricPath.lean
lake env lean ../yang-mills-spectral-tests/formal/RectangleForce.lean
lake env lean ../yang-mills-spectral-tests/formal/OddArcs.lean
lake env lean ../yang-mills-spectral-tests/formal/FiniteRange.lean
lake env lean ../yang-mills-spectral-tests/formal/WardFlow.lean
lake env lean ../yang-mills-spectral-tests/formal/RandomGap.lean
lake env lean ../yang-mills-spectral-tests/formal/ColorSchedule.lean
lake env lean ../yang-mills-spectral-tests/formal/LayerScreening.lean
lake env lean ../yang-mills-spectral-tests/formal/FaceAlignment.lean
lake env lean ../yang-mills-spectral-tests/formal/TubeCenters.lean
lake env lean ../yang-mills-spectral-tests/formal/FluxEntry.lean
lake env lean ../yang-mills-spectral-tests/formal/FluxCrossover.lean
lake env lean ../yang-mills-spectral-tests/formal/GLResponse.lean
lake env lean ../yang-mills-spectral-tests/formal/LandauRank.lean
lake env lean ../yang-mills-spectral-tests/formal/TubeResponse.lean
lake env lean ../yang-mills-spectral-tests/formal/GridInformation.lean
lake env lean ../yang-mills-spectral-tests/formal/GridHeat.lean
lake env lean ../yang-mills-spectral-tests/formal/ColumnProcess.lean
lake env lean ../yang-mills-spectral-tests/formal/CoulombForce.lean
lake env lean ../yang-mills-spectral-tests/formal/StaticSlope.lean
lake env lean ../yang-mills-spectral-tests/formal/StackTilt.lean
lake env lean ../yang-mills-spectral-tests/formal/ToronMoments.lean
```

The paths assume the default clone name. [`ShiftEstimate.lean`](formal/ShiftEstimate.lean) checks the finite complex-matrix estimate in the translation note. The files print the axioms of the main checked statements. No upstream Yang–Mills build is required for these local lemmas.

## Check the Wilson moment implication

This optional check imports 108 modules from [Wilson Yang–Mills comparators](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317) and uses the same pinned Mathlib checkout as above. Start again at the root of this repository. Use trusted source trees, LF endings in the Wilson clone, a fresh build directory and a Lean 4.32.0 executable available in all working directories. With elan, use `--lean` followed by the absolute path printed by `elan which lean` in the pinned Mathlib checkout.

```sh
git -c core.autocrlf=false clone https://github.com/yang-mills-group/OpenAI-YM-20261104.git ../OpenAI-YM-20261104
git -C ../OpenAI-YM-20261104 -c core.autocrlf=false checkout c1bb5a5566b2bad9d593980d470439f815895317
python -I -B formal/bridge/check.py --wilson ../OpenAI-YM-20261104 --roots
python -I -c "import subprocess as sp,sys; a=sp.check_output([sys.executable,'-I','-B','formal/bridge/check.py','--wilson','../OpenAI-YM-20261104','--roots'],text=True).splitlines(); sp.run(['lake','exe','cache','get',*a],cwd='../spectral-test-mathlib',check=True)"
python -I -B formal/bridge/check.py --wilson ../OpenAI-YM-20261104 --mathlib ../spectral-test-mathlib --scratch ../spectral-wilson-build --jobs 4
```

The script lists 73 direct Mathlib imports, checks source revisions and Wilson module hashes, builds the subset and elaborates `ColdTrace.allSeparated`, `ColdTrace.finiteMoments` and `ColdTrace.subgrid`. The third statement places the quantifier over arities inside the joint tail of the two regulators. Expect `PASS`. The program checks the implication from `Makes` and `Wcmain`. The upstream comparators and the derivation of those inputs are outside this replay. The upstream source is not bundled.

## Check the spectral and Wilson theorems

The elementary rational checks use just Python 3.12 and the standard library.

```sh
python -I -B tests/finite_loss.py
```

The [Lean launcher](formal/bridge/joint.py) has a short route with seven upstream modules and eight local modules. It proves the spectral and uniform short-time implications under their stated hypotheses. Use the pinned Mathlib and Wilson checkouts from the two preceding sections, with trusted Mathlib caches and LF endings in the Wilson checkout. Start at the root of this repository. Put the `bin` of Lean 4.32.0 on `PATH`, or supply absolute paths via `--lean` and `--kernel`. Use Python 3.12+. The short route needs 29 direct Mathlib imports.

```sh
python -I -B formal/bridge/joint.py --wilson ../OpenAI-YM-20261104 --roots
python -I -c "import subprocess as sp,sys; a=sp.check_output([sys.executable,'-I','-B','formal/bridge/joint.py','--wilson','../OpenAI-YM-20261104','--roots'],text=True).splitlines(); sp.run(['lake','exe','cache','get',*a],cwd='../spectral-test-mathlib',check=True)"
python -I -B formal/bridge/joint.py --wilson ../OpenAI-YM-20261104 --mathlib ../spectral-test-mathlib --scratch ../spectral-quick --kernel
```

The optional full route needs the entire Mathlib cache, a fresh scratch directory and substantial resources. Reserve at least 12 GiB free for the scratch tree alone, in addition to the upstream tree, Lean toolchain and Mathlib cache. For a long Linux build, put the sources and cache on a fast local filesystem with a high file descriptor limit. The upstream [notes](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/NOTES.md) describe their separate verification environment.

```sh
(cd ../spectral-test-mathlib && lake exe cache get Mathlib.lean)
python -I -B formal/bridge/joint.py --wilson ../OpenAI-YM-20261104 --mathlib ../spectral-test-mathlib --scratch ../spectral-full --full --jobs 5 --kernel
```

The launcher checks the source manifest and module hashes. It builds 9,997 upstream modules in the dependency graph of `Comparators.Existence.Solution`. A separate copy of the pinned proof is generated in the scratch directory, retaining the witness and adding the grid estimate. The final statement `ColdTrace.wilsonTests` includes `run.Realizes free` and `FixedGrids run.family` for the same construction and tests on each prescribed refinement. The full route checks 70 axiom lists across 12 local modules, allowing only `propext`, `Classical.choice` and `Quot.sound`. With `--kernel` it also replays the local modules over their imports with `leanchecker`. Expect `PASS 9997 upstream modules 12 extensions module replay`. If interrupted, use `--resume` only on your own unchanged build with trusted outputs. No upstream comparators, separate matching theorem or formal verification of the point-word and spatial arguments are included.

After a full build, an optional, memory-intensive replay imports `WilsonCriterion` and passes the imported constant map to the same Lean kernel in an empty environment. With the same Lean binaries on `PATH`, from the repository root run

```sh
python -I -B -c "import os,subprocess as sp; from pathlib import Path; p=Path('../spectral-full').resolve(); m=Path('../spectral-test-mathlib/.lake').resolve(); dirs=[p/'lib',m/'build/lib/lean',*[x/'.lake/build/lib/lean' for x in sorted((m/'packages').iterdir()) if x.is_dir()]]; sp.run(['leanchecker','-v','--fresh','WilsonCriterion'],cwd=p/'extensions',env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,dirs))),check=True)"
```

We reran the full build from public commit `b77ecfce` on Linux. The SHA-256 digests of all 9,997 upstream objects agreed with the first build using the same versions and caches. The additional `--fresh` replay exited successfully. This is a check of a particular formal dependency graph. It supplies neither an independent checker implementation nor a positive gap estimate.

## Typeset the manuscripts

The [build script](build_notes.py) uses Tectonic 0.17.0, ReportLab and pypdf. Run the following from the repository root. The first TeX run may fetch package resources. Generated copies go to `output/pdf` and scratch files to `tmp/pdfs`. Each of the two manuscripts on energy density has 9 pages. Font and PDF metadata may vary between installations.

```sh
python -m pip install reportlab==5.1.3 pypdf==7.3.1 fonttools==4.69.1
python -I -B build_notes.py
```
