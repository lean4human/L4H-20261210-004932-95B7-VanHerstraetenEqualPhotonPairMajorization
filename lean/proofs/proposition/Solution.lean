import Target
import PhotonMajorization

/-!
Proof of the Van Herstraeten–Cerf–Guha–Gagatsos majorization conjecture after equal photon
addition to both modes (arXiv:2312.02066v2, Section V and Appendix D).

For `k ≥ 2` the coefficients `r n ≥ 0` defined by `B · N₁ = N_k` give the lower-triangular
shifted-column matrix `D i j = (N₁ / N_k) r (i - j) λ^(i - j)` (`j ≤ i`), which is column
stochastic with row sums at most one and sends the one-photon spectrum to the `k`-photon
spectrum. The coefficient argument is adapted from the TrureTuring file
`D5/S3/Quantum/Entanglement/PhotonAddedMajorizationCoefficients.lean`
(the-omega-institute/trureturing at b253d330cf4d798996da941c53ba792e34f46e40, Apache-2.0).
-/

theorem wishpool_solution : wishpool_target_prop := by
  intro k lam hk h0 h1
  exact PhotonMaj.main k (by omega) lam h0 h1
