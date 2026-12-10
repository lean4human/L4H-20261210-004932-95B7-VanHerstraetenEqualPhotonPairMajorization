import Mathlib

/-- The unnormalized Schmidt probability from Appendix D, Eq. (D2). -/
noncomputable def photonPairWeight (k : ℕ) (lam : ℝ) (n : ℕ) : ℝ :=
  lam ^ n * ((n + k).choose k : ℝ) ^ 2

noncomputable def photonPairNormalization (k : ℕ) (lam : ℝ) : ℝ :=
  ∑' n : ℕ, photonPairWeight k lam n

/-- Schmidt probabilities for adding k photons to each mode of the TMSV. -/
noncomputable def photonPairSpectrum (k : ℕ) (lam : ℝ) (n : ℕ) : ℝ :=
  photonPairWeight k lam n / photonPairNormalization k lam

/-- Infinite probability-vector majorization in Section I of arXiv:2312.02066v2.
    The column-stochastic matrix acts on p and produces q. -/
def photonPairMajorizes (p q : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 ≤ p n) ∧ HasSum p 1 ∧
  (∀ n : ℕ, 0 ≤ q n) ∧ HasSum q 1 ∧
  ∃ D : ℕ → ℕ → ℝ,
    (∀ i j : ℕ, 0 ≤ D i j) ∧
    (∀ j : ℕ, HasSum (fun i : ℕ => D i j) 1) ∧
    (∀ i : ℕ, ∃ r : ℝ, HasSum (fun j : ℕ => D i j) r ∧ r ≤ 1) ∧
    (∀ i : ℕ, HasSum (fun j : ℕ => D i j * p j) (q i))

/-- The conjectured comparison in Section V, extending k = 2, …, 8 to k ≥ 9. -/
def wishpool_target_prop : Prop :=
  ∀ (k : ℕ) (lam : ℝ), 9 ≤ k → 0 ≤ lam → lam < 1 →
    photonPairMajorizes (photonPairSpectrum 1 lam) (photonPairSpectrum k lam)
