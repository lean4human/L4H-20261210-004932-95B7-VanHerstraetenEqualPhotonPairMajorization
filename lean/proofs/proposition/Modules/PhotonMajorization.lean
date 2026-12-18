import PhotonCoefficients
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
The lower-triangular shifted-column matrix of Appendix D of arXiv:2312.02066v2.

The definitions `PhotonMaj.weight`, `PhotonMaj.normalization`, `PhotonMaj.spectrum` and
`PhotonMaj.majorizes` repeat the frozen target's `photonPairWeight`,
`photonPairNormalization`, `photonPairSpectrum` and `photonPairMajorizes` word for word.

Write `N₁ = ∑ λⁿ (n+1)²`, `N_k = ∑ λⁿ C(n+k,k)²` and `a m = r m λᵐ`, where `r` are the
non-negative coefficients of `PhotonMaj.coeffs`. The Cauchy product of `∑ a m` with `N₁` is
`N_k`, so `D i j = (N₁ / N_k) a (i - j)` for `j ≤ i` (and `0` otherwise) has column sums
`1`, row sums the partial sums `(N₁ / N_k) ∑_{m ≤ i} a m ≤ 1`, and sends the one-photon
spectrum to the `k`-photon spectrum row by row.
-/

open Finset

/-- The target's `photonPairWeight`. -/
noncomputable def PhotonMaj.weight (k : ℕ) (lam : ℝ) (n : ℕ) : ℝ :=
  lam ^ n * ((n + k).choose k : ℝ) ^ 2

/-- The target's `photonPairNormalization`. -/
noncomputable def PhotonMaj.normalization (k : ℕ) (lam : ℝ) : ℝ :=
  ∑' n : ℕ, PhotonMaj.weight k lam n

/-- The target's `photonPairSpectrum`. -/
noncomputable def PhotonMaj.spectrum (k : ℕ) (lam : ℝ) (n : ℕ) : ℝ :=
  PhotonMaj.weight k lam n / PhotonMaj.normalization k lam

/-- The target's `photonPairMajorizes`. -/
def PhotonMaj.majorizes (p q : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 ≤ p n) ∧ HasSum p 1 ∧
  (∀ n : ℕ, 0 ≤ q n) ∧ HasSum q 1 ∧
  ∃ D : ℕ → ℕ → ℝ,
    (∀ i j : ℕ, 0 ≤ D i j) ∧
    (∀ j : ℕ, HasSum (fun i : ℕ => D i j) 1) ∧
    (∀ i : ℕ, ∃ r : ℝ, HasSum (fun j : ℕ => D i j) r ∧ r ≤ 1) ∧
    (∀ i : ℕ, HasSum (fun j : ℕ => D i j * p j) (q i))

theorem PhotonMaj.weight_nonneg (k : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (n : ℕ) :
    0 ≤ PhotonMaj.weight k lam n := by
  unfold PhotonMaj.weight
  positivity

/-- `C(n+k,k)² ≤ C(2k,k) C(n+2k,2k)`. -/
theorem PhotonMaj.choose_sq_le (n k : ℕ) :
    ((n + k).choose k) ^ 2 ≤ (2 * k).choose k * (n + 2 * k).choose (2 * k) := by
  have e1 := Nat.choose_mul (n := n + 2 * k) (k := n + k) (s := n) (by omega)
  rw [show n + 2 * k - n = 2 * k by omega, show n + k - n = k by omega] at e1
  have e2 : (n + 2 * k).choose (n + k) = (n + 2 * k).choose k := by
    rw [show n + 2 * k = (n + k) + k by omega, Nat.choose_symm_add]
  have e3 : (n + 2 * k).choose n = (n + 2 * k).choose (2 * k) := Nat.choose_symm_add
  have e4 : (n + k).choose n = (n + k).choose k := Nat.choose_symm_add
  have hle : (n + k).choose k ≤ (n + 2 * k).choose k := Nat.choose_le_choose k (by omega)
  rw [e2, e3, e4] at e1
  calc ((n + k).choose k) ^ 2 = (n + k).choose k * (n + k).choose k := sq _
    _ ≤ (n + 2 * k).choose k * (n + k).choose k := Nat.mul_le_mul_right _ hle
    _ = (2 * k).choose k * (n + 2 * k).choose (2 * k) := by rw [e1, Nat.mul_comm]

theorem PhotonMaj.summable_weight (k : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    Summable (PhotonMaj.weight k lam) := by
  have hs := summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) (2 * k) (r := lam)
    (by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
  refine Summable.of_nonneg_of_le (PhotonMaj.weight_nonneg k h0) (fun n => ?_)
    (hs.mul_left (((2 * k).choose k : ℕ) : ℝ))
  have hc : (((n + k).choose k : ℕ) : ℝ) ^ 2 ≤
      (((2 * k).choose k : ℕ) : ℝ) * (((n + 2 * k).choose (2 * k) : ℕ) : ℝ) := by
    exact_mod_cast PhotonMaj.choose_sq_le n k
  have hp : 0 ≤ lam ^ n := pow_nonneg h0 n
  unfold PhotonMaj.weight
  calc lam ^ n * (((n + k).choose k : ℕ) : ℝ) ^ 2
      ≤ lam ^ n * ((((2 * k).choose k : ℕ) : ℝ) * (((n + 2 * k).choose (2 * k) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hc hp
    _ = (((2 * k).choose k : ℕ) : ℝ) * ((((n + 2 * k).choose (2 * k) : ℕ) : ℝ) * lam ^ n) := by
        ring

theorem PhotonMaj.normalization_pos (k : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    0 < PhotonMaj.normalization k lam := by
  have h := (PhotonMaj.summable_weight k h0 h1).le_tsum 0
    (fun j _ => PhotonMaj.weight_nonneg k h0 j)
  have h0w : PhotonMaj.weight k lam 0 = 1 := by simp [PhotonMaj.weight]
  unfold PhotonMaj.normalization
  linarith

theorem PhotonMaj.spectrum_nonneg (k : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (n : ℕ) :
    0 ≤ PhotonMaj.spectrum k lam n :=
  div_nonneg (PhotonMaj.weight_nonneg k h0 n) (PhotonMaj.normalization_pos k h0 h1).le

theorem PhotonMaj.hasSum_spectrum (k : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    HasSum (PhotonMaj.spectrum k lam) 1 := by
  have h := (PhotonMaj.summable_weight k h0 h1).hasSum.div_const (PhotonMaj.normalization k lam)
  rw [← PhotonMaj.normalization, div_self (PhotonMaj.normalization_pos k h0 h1).ne'] at h
  exact h

theorem PhotonMaj.weight_one (lam : ℝ) (n : ℕ) :
    PhotonMaj.weight 1 lam n = lam ^ n * ((n : ℝ) + 1) ^ 2 := by
  simp [PhotonMaj.weight, Nat.choose_one_right]

/-- Symmetric photon addition is majorized by single-photon addition for every `k ≥ 2`. -/
theorem PhotonMaj.main (k : ℕ) (hk : 2 ≤ k) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    PhotonMaj.majorizes (PhotonMaj.spectrum 1 lam) (PhotonMaj.spectrum k lam) := by
  obtain ⟨r, hr0, hconv⟩ := PhotonMaj.coeffs k hk
  set a : ℕ → ℝ := fun m => r m * lam ^ m with ha
  have ha0 : ∀ m, 0 ≤ a m := fun m => mul_nonneg (hr0 m) (pow_nonneg h0 m)
  -- `r m ≤ C(m+k,k)²`: the `j = 0` term of the convolution
  have hrle : ∀ m, r m ≤ (((m + k).choose k : ℕ) : ℝ) ^ 2 := by
    intro m
    rw [← hconv m]
    have h := Finset.single_le_sum (f := fun j => r (m - j) * ((j : ℝ) + 1) ^ 2)
      (s := range (m + 1)) (fun j _ => mul_nonneg (hr0 _) (by positivity))
      (a := 0) (by simp)
    simpa using h
  have hale : ∀ m, a m ≤ PhotonMaj.weight k lam m := by
    intro m
    have hp : 0 ≤ lam ^ m := pow_nonneg h0 m
    simp only [ha, PhotonMaj.weight]
    rw [mul_comm (lam ^ m)]
    exact mul_le_mul_of_nonneg_right (hrle m) hp
  have hsa : Summable a :=
    Summable.of_nonneg_of_le ha0 hale (PhotonMaj.summable_weight k h0 h1)
  have hs1 : Summable (PhotonMaj.weight 1 lam) := PhotonMaj.summable_weight 1 h0 h1
  have hna : Summable fun m => ‖a m‖ :=
    (summable_congr fun m => (Real.norm_of_nonneg (ha0 m)).symm).mp hsa
  have hn1 : Summable fun m => ‖PhotonMaj.weight 1 lam m‖ :=
    (summable_congr fun m => (Real.norm_of_nonneg (PhotonMaj.weight_nonneg 1 h0 m)).symm).mp hs1
  -- the convolution of the one-photon weights with `a` is the `k`-photon weight
  have hinner : ∀ n, ∑ j ∈ range (n + 1), PhotonMaj.weight 1 lam j * a (n - j) =
      PhotonMaj.weight k lam n := by
    intro n
    have hterm : ∀ j ∈ range (n + 1), PhotonMaj.weight 1 lam j * a (n - j) =
        lam ^ n * (r (n - j) * ((j : ℝ) + 1) ^ 2) := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [PhotonMaj.weight_one]
      simp only [ha]
      rw [show lam ^ n = lam ^ j * lam ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' hjn]]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hconv n]
    rfl
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hn1 hna
  simp_rw [hinner] at hcauchy
  set N1 := PhotonMaj.normalization 1 lam with hN1
  set Nk := PhotonMaj.normalization k lam with hNk
  set A := ∑' m, a m with hA
  have hNkA : Nk = N1 * A := hcauchy.tsum_eq
  have hN1pos : 0 < N1 := PhotonMaj.normalization_pos 1 h0 h1
  have hNkpos : 0 < Nk := PhotonMaj.normalization_pos k h0 h1
  have hcA : N1 / Nk * A = 1 := by
    rw [hNkA]
    have hApos : 0 < A := by
      by_contra hA0
      have : N1 * A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN1pos.le (not_lt.mp hA0)
      linarith
    field_simp
  set D : ℕ → ℕ → ℝ := fun i j => if j ≤ i then N1 / Nk * a (i - j) else 0 with hD
  have hDz : ∀ i j, i < j → D i j = 0 := by
    intro i j hij
    simp [hD, show ¬ j ≤ i by omega]
  have hDle : ∀ i j, j ≤ i → D i j = N1 / Nk * a (i - j) := by
    intro i j hji
    simp [hD, hji]
  have hDrow : ∀ i, HasSum (fun j => D i j) (∑ j ∈ range (i + 1), D i j) :=
    fun i => hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) fun j hj =>
      hDz i j (by simpa using hj)
  refine ⟨PhotonMaj.spectrum_nonneg 1 h0 h1, PhotonMaj.hasSum_spectrum 1 h0 h1,
    PhotonMaj.spectrum_nonneg k h0 h1, PhotonMaj.hasSum_spectrum k h0 h1, D, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [hD]
    split_ifs
    · exact mul_nonneg (div_nonneg hN1pos.le hNkpos.le) (ha0 _)
    · exact le_rfl
  · intro j
    have hshift : HasSum (fun i => D (i + j) j) (1 - ∑ i ∈ range j, D i j) := by
      have hz : ∑ i ∈ range j, D i j = 0 :=
        Finset.sum_eq_zero fun i hi => hDz i j (Finset.mem_range.mp hi)
      rw [hz, sub_zero, ← hcA]
      have hfun : (fun i => D (i + j) j) = fun i => N1 / Nk * a i := by
        funext i
        rw [hDle (i + j) j (by omega), Nat.add_sub_cancel]
      rw [hfun]
      exact hsa.hasSum.mul_left (N1 / Nk)
    exact (hasSum_nat_add_iff' j).mp hshift
  · intro i
    refine ⟨_, hDrow i, ?_⟩
    have hsum : ∑ j ∈ range (i + 1), D i j = N1 / Nk * ∑ m ∈ range (i + 1), a m := by
      rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun m => N1 / Nk * a m) (i + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hDle i j hji, show i + 1 - 1 - j = i - j by omega]
    rw [hsum, ← hcA]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hN1pos.le hNkpos.le)
    exact hsa.sum_le_tsum _ fun m _ => ha0 m
  · intro i
    have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := range (i + 1))
      (f := fun j => D i j * PhotonMaj.spectrum 1 lam j)
      (fun j hj => by rw [hDz i j (by simpa using hj), zero_mul])
    convert h using 1
    have hterm : ∀ j ∈ range (i + 1), D i j * PhotonMaj.spectrum 1 lam j =
        PhotonMaj.weight 1 lam j * a (i - j) * Nk⁻¹ := by
      intro j hj
      have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hDle i j hji, PhotonMaj.spectrum, ← hN1]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hinner i, PhotonMaj.spectrum, div_eq_mul_inv]
