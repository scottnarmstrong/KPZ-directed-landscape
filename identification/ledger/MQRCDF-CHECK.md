# `mqrCdf` against Matetski–Quastel–Remenik (2026-12-19)

Independent source check of `KPZDirectedLandscape.mqrCdf` against MQR arXiv:1701.00018v3, kernel by kernel (Airy contour, hypograph hitting kernels with variance-2 Brownian motion, the both-sided term of MQR (4.5), the heat term for i<j, det(I-K) series), together with the normalization against DOV and the totality of every integral and series. Verdict: PASS, no fix. Numerical notes from the check follow verbatim.

# mqrCdf audit: numerical results (2026-12-19)

Method: the Lean definitions evaluated by quadrature (scipy/numpy in a scratch venv, `python -I`).
- S_{r,x}(z,v) Airy closed form vs the Lean contour (airyRay/airyRayTangent, Re of the integral): agree to 1e-12
  at (r,x,z,v) = (1,0,.3,-.2),(1,.7,1.1,-.4),(1,-1.3,-.5,.8),(2,-.4,2,1),(.5,1.5,-2,.3). Imaginary part 0.
- Hitting kernels: exact Gaussian first-hit structure as in gridGaussian/gridBrownian (increment variance 2·Δ|x|),
  with quadrature grids split at the barrier heights. z-integral of mqrHeightIntegrand done numerically.
  orderedHeat subtracted for i<j. det(I−K) by Gauss–Legendre Nyström on (b_i, b_i+14), 70 nodes per point.

(a) Narrow wedge at 0, one point, vs F_GUE(r^{-1/3} b + r^{-4/3} ξ²):
  r=1 ξ=0 b=-2: 0.4132241425 (diff 1e-13); r=1 ξ=0 b=-1: 0.8072142420; r=1 ξ=0 b=0: 0.9693728284
  r=1 ξ=.7 b=-1.5, r=1 ξ=-1.2 b=-2, r=2 ξ=0 b=-1, r=2 ξ=.8 b=-1, r=.5 ξ=.3 b=.2: all |diff| < 1e-13.
  Wedge at site .6, height .4: matches F_GUE(b-.4+(ξ-.6)²) to 1e-14.
  Narrow wedge, two points vs extended Airy2 kernel with thresholds a_i+x_i²: 3 cases, |diff| ~ 2e-14.

(b) Several wedges on both sides of ξ, one point, vs the DL value
  P(max_k h_k + L(y_k,0;ξ,r) ≤ b) = P(A2(r^{-2/3}(y_k−ξ)) ≤ r^{-1/3}(b−h_k) + r^{-4/3}(y_k−ξ)² ∀k)
  (DOV Lemma 10.2 flip/stationarity/rescaling + A1(t)+t² = Airy2), with the k-point extended Airy2 kernel:
  sites {-1,1}, h (.3,-.2), ξ=.3, b=-.5: 0.9768656939 both
  sites {-1,1}, h (0,0), ξ=0, b=-1: 0.9409004827 both
  sites {-1,.5,1}, h (.3,-.6,-.2), ξ=.3, b=-.5: 0.9603501842 both
  sites {-1,0,1}, h (.3,-.4,.1), ξ=-.2, b=-.3: 0.9514633763 both (site at 0)
  sites {-1.5,-.4,.8}, h (.2,.5,-.3), ξ=.1, b=0: 0.9449144463 both
  r=2 sites {-1,.5,1}: 0.958135606 both (diff 1e-10); r=.6 sites {-.8,0,.7}: 0.982239218 both (diff 4e-15)
  Two wedges, two points: 0.9391956690; mirror image (sites, ξ negated, order reversed) agrees to 3e-15;
  b2→9 and b1→9 reduce to the single-point values exactly.
